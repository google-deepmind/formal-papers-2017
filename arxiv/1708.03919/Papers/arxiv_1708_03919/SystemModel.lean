module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zahra Mobini, Mohammadali Mohammadi, Himal
   A. Suraweera, Zhiguo Ding, "Full-duplex Multi-Antenna Relay Assisted Cooperative
   Non-Orthogonal Multiple Access", arXiv:1708.03919 (v1), https://arxiv.org/abs/1708.03919.
   Original paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Mul

/-!
# System Model, Signal Equations, and Matrix MRC/TZF Beamforming for Full-Duplex NOMA

This module formalizes Section II of `arXiv:1708.03919v1` under standard Lean axioms: planar polar
geometry and user deployment zones, circular decode-and-forward relay deployment and minimum-
distance selection, downlink NOMA superposition coding and received signal equations, SINR/SNR
expressions, and matrix-level maximum-ratio combining (MRC) and transmit zero-forcing (TZF)
beamforming on `EuclideanSpace ℂ (Fin n)`.

## Main declarations

* `Papers.arxiv_1708_03919.polarPoint`, `Papers.arxiv_1708_03919.nearUserDisc`,
  `Papers.arxiv_1708_03919.farUserRing`: planar polar coordinates, near-user disc $D_n$, and
  far-user annulus $D_f$.
* `Papers.arxiv_1708_03919.relayUserDist`,
  `Papers.arxiv_1708_03919.dist_polarPoint_eq_relayUserDist`: Euclidean relay-to-user distance
  and planar law of cosines.
* `Papers.arxiv_1708_03919.circularRelayPoint`, `Papers.arxiv_1708_03919.minRelayDist`,
  `Papers.arxiv_1708_03919.dist_circularRelayPoint_eq_minRelayDist_iff_forall_cos_le`:
  symmetrically deployed circular relays and minimum-distance relay selection.
* `Papers.arxiv_1708_03919.nomaSuperposition`, `Papers.arxiv_1708_03919.relayTransmitSignal`,
  `Papers.arxiv_1708_03919.relayReceivedSignal`, `Papers.arxiv_1708_03919.relayCombinedSignal`,
  `Papers.arxiv_1708_03919.nearReceivedSignal`, `Papers.arxiv_1708_03919.farReceivedSignal`:
  full downlink NOMA signal models at the BS, FD relay, near user, and far user.
* `Papers.arxiv_1708_03919.relaySINR`, `Papers.arxiv_1708_03919.nearDecodeFarSINR`,
  `Papers.arxiv_1708_03919.nearDecodeOwnSINR`, `Papers.arxiv_1708_03919.farUserSNR`: SINR/SNR
  expressions and strict NOMA power-ratio ceilings.
* `Papers.arxiv_1708_03919.mrcBeamformer`, `Papers.arxiv_1708_03919.effectiveSIChannel`,
  `Papers.arxiv_1708_03919.tzfProjMatrix`, `Papers.arxiv_1708_03919.tzfProj`,
  `Papers.arxiv_1708_03919.tzfBeamformer`, `Papers.arxiv_1708_03919.tzfBeamformerOfMatrix`,
  `Papers.arxiv_1708_03919.tzfBeamformerOfMatrix_is_optimal`,
  `Papers.arxiv_1708_03919.relaySINR_mrc_tzf_matrix`: MRC receive and matrix TZF transmit
  beamformers, complete self-interference cancellation, feasibility for $N_T > 1$, and global
  optimality for the constrained beamforming problem.

## Source correspondence

* Section II (lines 346–365, Fig. 1): `polarPoint`, `nearUserDisc`, `farUserRing`,
  `circularRelayAngle`, `circularRelayPoint`.
* Section II-A, Eqs. (1)–(4) (lines 374–393): `nomaSuperposition`, `relayReceivedSignal`,
  `relayTransmitSignal`, `relayCombinedSignal`, `relayCombinedSignal_eq`.
* Section II-A, Eq. (5) (`\label{eq:gammaR}`, line 398): `relaySINR`, `relaySINR_lt_ratio`.
* Section II-A, Eq. (6) (`\label{eq:y_{1,i}}`, lines 406–411): `nearReceivedSignal`,
  `relayUserDistSq`, `relayUserDist`, `dist_polarPoint_eq_relayUserDist`.
* Section II-A, Eqs. (7)–(8) (`\label{eq:gamma12i}`, `\label{eq:gamma11i}`, lines 415–423):
  `nearDecodeFarSINR`, `nearDecodeFarSINR_lt_ratio`, `nearDecodeOwnSINR`.
* Section II-A, Eqs. (9)–(10) (`\label{eq:gamma22i}`, lines 430–437): `farReceivedSignal`,
  `farUserSNR`.
* Section II-B, Eq. (11) (`\label{eqn:wt}`, lines 444–458): `mrcBeamformer`,
  `effectiveSIChannel`, `tzfProjMatrix`, `tzfProj`, `tzfBeamformer`, `tzfBeamformerOfMatrix`,
  `inner_mrcBeamformer_H_RR_tzfBeamformerOfMatrix`, `tzfBeamformerOfMatrix_is_optimal`,
  `relaySINR_mrc_tzf_matrix`, `exists_unit_ortho_of_one_lt`.
* Section II-C, Eq. (12) (`\label{eq:reay:selec}`, lines 467–471): `minRelayDist`,
  `exists_relay_eq_minRelayDist`, `dist_circularRelayPoint_le_iff_cos_le`,
  `dist_circularRelayPoint_eq_minRelayDist_iff_forall_cos_le`.
-/

public section

namespace Papers.arxiv_1708_03919

open scoped Real InnerProductSpace ComplexConjugate Matrix

/-! ### Section 1: Planar Geometry, User Zones, and Relay Deployment -/

/-- Planar point in $\mathbb{R}^2$ given in polar coordinates $(r \cos \theta, r \sin \theta)$. -/
noncomputable def polarPoint (r θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![r * Real.cos θ, r * Real.sin θ]

theorem polarPoint_def (r θ : ℝ) :
    polarPoint r θ = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![r * Real.cos θ, r * Real.sin θ] := by
  rfl

@[simp, grind =]
theorem polarPoint_apply_zero (r θ : ℝ) : polarPoint r θ 0 = r * Real.cos θ := by rfl

@[simp, grind =]
theorem polarPoint_apply_one (r θ : ℝ) : polarPoint r θ 1 = r * Real.sin θ := by rfl

@[simp, grind =]
theorem polarPoint_zero (θ : ℝ) : polarPoint 0 θ = 0 := by
  ext i; fin_cases i <;> simp [polarPoint]

/-- The squared Euclidean norm of `polarPoint r θ` is $r^2$. -/
theorem norm_sq_polarPoint (r θ : ℝ) : ‖polarPoint r θ‖ ^ 2 = r ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, polarPoint_apply_zero, polarPoint_apply_one, Real.norm_eq_abs,
    sq_abs]
  calc
    (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 =
        r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- The Euclidean norm of `polarPoint r θ` equals $|r|$. -/
theorem norm_polarPoint_eq_abs (r θ : ℝ) : ‖polarPoint r θ‖ = |r| := by
  have h := congrArg Real.sqrt (norm_sq_polarPoint r θ)
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq_eq_abs] at h; exact h

/-- For nonnegative radius $r \ge 0$, the Euclidean norm of `polarPoint r θ` is $r$. -/
@[simp, grind =]
theorem norm_polarPoint {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖polarPoint r θ‖ = r := by
  rw [norm_polarPoint_eq_abs, abs_of_nonneg hr]

/-- Near-user deployment disc $D_n = \{x \in \mathbb{R}^2 : \|x\| \le R_1\}$. -/
noncomputable def nearUserDisc (R₁ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall 0 R₁

theorem nearUserDisc_def (R₁ : ℝ) : nearUserDisc R₁ = Metric.closedBall 0 R₁ := by rfl

@[simp, grind =]
theorem mem_nearUserDisc_iff (R₁ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ nearUserDisc R₁ ↔ ‖x‖ ≤ R₁ := by
  simp [nearUserDisc, Metric.mem_closedBall, dist_zero_right]

@[grind =]
theorem polarPoint_mem_nearUserDisc_iff {r R₁ : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    polarPoint r θ ∈ nearUserDisc R₁ ↔ r ≤ R₁ := by
  rw [mem_nearUserDisc_iff, norm_polarPoint hr]

/-- Far-user deployment annulus $D_f = \{x \in \mathbb{R}^2 : R_2 \le \|x\| \le R_3\}$. -/
def farUserRing (R₂ R₃ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) := {x | R₂ ≤ ‖x‖ ∧ ‖x‖ ≤ R₃}

theorem farUserRing_def (R₂ R₃ : ℝ) : farUserRing R₂ R₃ = {x | R₂ ≤ ‖x‖ ∧ ‖x‖ ≤ R₃} := by rfl

@[simp, grind =]
theorem mem_farUserRing_iff (R₂ R₃ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ farUserRing R₂ R₃ ↔ R₂ ≤ ‖x‖ ∧ ‖x‖ ≤ R₃ := by rfl

@[grind =]
theorem polarPoint_mem_farUserRing_iff {r R₂ R₃ : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    polarPoint r θ ∈ farUserRing R₂ R₃ ↔ R₂ ≤ r ∧ r ≤ R₃ := by
  rw [mem_farUserRing_iff, norm_polarPoint hr]

/-- When $R_1 < R_2$, the near-user disc $D_n$ and far-user ring $D_f$ are disjoint. -/
theorem disjoint_nearUserDisc_farUserRing {R₁ R₂ R₃ : ℝ} (hR : R₁ < R₂) :
    Disjoint (nearUserDisc R₁) (farUserRing R₂ R₃) := by
  rw [Set.disjoint_iff]; intro x ⟨hx₁, hx₂⟩
  rw [mem_nearUserDisc_iff] at hx₁; rw [mem_farUserRing_iff] at hx₂; linarith

/-- Squared Euclidean distance $R_1^2 + r^2 - 2 R_1 r \cos(\theta_r - \theta)$ between a relay at
polar coordinates $(R_1, \theta_r)$ and a user at polar coordinates $(r, \theta)$. -/
noncomputable def relayUserDistSq (R₁ r θ_r θ : ℝ) : ℝ :=
  R₁ ^ 2 + r ^ 2 - 2 * R₁ * r * Real.cos (θ_r - θ)

theorem relayUserDistSq_def (R₁ r θ_r θ : ℝ) :
    relayUserDistSq R₁ r θ_r θ = R₁ ^ 2 + r ^ 2 - 2 * R₁ * r * Real.cos (θ_r - θ) := by rfl

/-- Euclidean distance $\sqrt{R_1^2 + r^2 - 2 R_1 r \cos(\theta_r - \theta)}$ between a relay at
polar coordinates $(R_1, \theta_r)$ and a user at polar coordinates $(r, \theta)$. -/
noncomputable def relayUserDist (R₁ r θ_r θ : ℝ) : ℝ :=
  Real.sqrt (R₁ ^ 2 + r ^ 2 - 2 * R₁ * r * Real.cos (θ_r - θ))

theorem relayUserDist_def (R₁ r θ_r θ : ℝ) :
    relayUserDist R₁ r θ_r θ =
      Real.sqrt (R₁ ^ 2 + r ^ 2 - 2 * R₁ * r * Real.cos (θ_r - θ)) := by rfl

theorem relayUserDist_eq_sqrt_sq (R₁ r θ_r θ : ℝ) :
    relayUserDist R₁ r θ_r θ = Real.sqrt (relayUserDistSq R₁ r θ_r θ) := by rfl

/-- Planar law of cosines in squared form for two points in polar coordinates. -/
theorem dist_sq_polarPoint_eq_relayUserDistSq (R₁ r θ_r θ : ℝ) :
    dist (polarPoint R₁ θ_r) (polarPoint r θ) ^ 2 = relayUserDistSq R₁ r θ_r θ := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, PiLp.sub_apply, polarPoint_apply_zero, polarPoint_apply_one,
    Real.norm_eq_abs, sq_abs, relayUserDistSq, Real.cos_sub]
  calc
    (R₁ * Real.cos θ_r - r * Real.cos θ) ^ 2 + (R₁ * Real.sin θ_r - r * Real.sin θ) ^ 2 =
        R₁ ^ 2 * (Real.cos θ_r ^ 2 + Real.sin θ_r ^ 2) +
          r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) -
          2 * R₁ * r * (Real.cos θ_r * Real.cos θ + Real.sin θ_r * Real.sin θ) := by ring
    _ = R₁ ^ 2 + r ^ 2 -
          2 * R₁ * r * (Real.cos θ_r * Real.cos θ + Real.sin θ_r * Real.sin θ) := by
      rw [Real.cos_sq_add_sin_sq, Real.cos_sq_add_sin_sq, mul_one, mul_one]

/-- The squared relay-user distance is always nonnegative. -/
theorem relayUserDistSq_nonneg (R₁ r θ_r θ : ℝ) : 0 ≤ relayUserDistSq R₁ r θ_r θ := by
  rw [← dist_sq_polarPoint_eq_relayUserDistSq]; exact sq_nonneg _

/-- Planar law of cosines: the Euclidean distance between `polarPoint R₁ θ_r` and `polarPoint r θ`
equals `relayUserDist R₁ r θ_r θ`. -/
theorem dist_polarPoint_eq_relayUserDist (R₁ r θ_r θ : ℝ) :
    dist (polarPoint R₁ θ_r) (polarPoint r θ) = relayUserDist R₁ r θ_r θ := by
  rw [relayUserDist_eq_sqrt_sq, ← dist_sq_polarPoint_eq_relayUserDistSq, Real.sqrt_sq dist_nonneg]

/-- Sharp lower bound $(R_1 - r)^2 \le R_1^2 + r^2 - 2 R_1 r \cos(\theta_r - \theta)$ achieved
when $\cos(\theta_r - \theta) = 1$. -/
theorem sub_sq_le_relayUserDistSq {R₁ r : ℝ} (hR₁ : 0 ≤ R₁) (hr : 0 ≤ r) (θ_r θ : ℝ) :
    (R₁ - r) ^ 2 ≤ relayUserDistSq R₁ r θ_r θ := by
  unfold relayUserDistSq; nlinarith [Real.cos_le_one (θ_r - θ), mul_nonneg hR₁ hr]

/-- Sharp upper bound $R_1^2 + r^2 - 2 R_1 r \cos(\theta_r - \theta) \le (R_1 + r)^2$ achieved
when $\cos(\theta_r - \theta) = -1$. -/
theorem relayUserDistSq_le_add_sq {R₁ r : ℝ} (hR₁ : 0 ≤ R₁) (hr : 0 ≤ r) (θ_r θ : ℝ) :
    relayUserDistSq R₁ r θ_r θ ≤ (R₁ + r) ^ 2 := by
  unfold relayUserDistSq; nlinarith [Real.neg_one_le_cos (θ_r - θ), mul_nonneg hR₁ hr]

/-- Radial reverse triangle inequality $|R_1 - r| \le \mathrm{relayUserDist}(R_1, r, \theta_r,
\theta)$ for $R_1, r \ge 0$. -/
theorem abs_sub_le_relayUserDist {R₁ r : ℝ} (hR₁ : 0 ≤ R₁) (hr : 0 ≤ r) (θ_r θ : ℝ) :
    |R₁ - r| ≤ relayUserDist R₁ r θ_r θ := by
  rw [← Real.sqrt_sq_eq_abs, relayUserDist_eq_sqrt_sq]
  exact Real.sqrt_le_sqrt (sub_sq_le_relayUserDistSq hR₁ hr θ_r θ)

/-- Radial triangle inequality $\mathrm{relayUserDist}(R_1, r, \theta_r, \theta) \le R_1 + r$ for
$R_1, r \ge 0$. -/
theorem relayUserDist_le_add {R₁ r : ℝ} (hR₁ : 0 ≤ R₁) (hr : 0 ≤ r) (θ_r θ : ℝ) :
    relayUserDist R₁ r θ_r θ ≤ R₁ + r := by
  rw [← Real.sqrt_sq (add_nonneg hR₁ hr), relayUserDist_eq_sqrt_sq]
  exact Real.sqrt_le_sqrt (relayUserDistSq_le_add_sq hR₁ hr θ_r θ)

/-- For an interior near user with $0 \le r < R_1$, the relay-to-user distance is strictly
positive and bounded below by $R_1 - r > 0$. -/
theorem sub_pos_and_le_relayUserDist {R₁ r : ℝ} (hr : 0 ≤ r) (hlt : r < R₁) (θ_r θ : ℝ) :
    0 < R₁ - r ∧ R₁ - r ≤ relayUserDist R₁ r θ_r θ := by
  have hpos : 0 < R₁ - r := sub_pos.mpr hlt
  have habs := abs_sub_le_relayUserDist (le_trans hr (le_of_lt hlt)) hr θ_r θ
  rw [abs_of_pos hpos] at habs; exact ⟨hpos, habs⟩

/-- When $\theta_r = \theta$ (collinear on the same ray), the relay-to-user distance equals
$|R_1 - r|$. -/
@[simp, grind =]
theorem relayUserDist_self_angle (R₁ r θ : ℝ) : relayUserDist R₁ r θ θ = |R₁ - r| := by
  unfold relayUserDist; rw [sub_self, Real.cos_zero, mul_one]
  have h : R₁ ^ 2 + r ^ 2 - 2 * R₁ * r = (R₁ - r) ^ 2 := by ring
  rw [h, Real.sqrt_sq_eq_abs]

/-- When $\theta_r = \theta + \pi$ (antipodal rays), the relay-to-user distance equals $R_1 + r$
for $R_1, r \ge 0$. -/
@[simp, grind =]
theorem relayUserDist_opposite_angle {R₁ r : ℝ} (hR₁ : 0 ≤ R₁) (hr : 0 ≤ r) (θ : ℝ) :
    relayUserDist R₁ r (θ + Real.pi) θ = R₁ + r := by
  unfold relayUserDist; rw [add_sub_cancel_left, Real.cos_pi]
  have h : R₁ ^ 2 + r ^ 2 - 2 * R₁ * r * (-1) = (R₁ + r) ^ 2 := by ring
  rw [h, Real.sqrt_sq (add_nonneg hR₁ hr)]

/-- Angular coordinate $2 \pi k / K$ of the $k$-th symmetrically deployed relay on the circle of
radius $R_1$. -/
noncomputable def circularRelayAngle (K : ℕ) (k : Fin K) : ℝ := 2 * Real.pi * (k : ℝ) / (K : ℝ)

theorem circularRelayAngle_def (K : ℕ) (k : Fin K) :
    circularRelayAngle K k = 2 * Real.pi * (k : ℝ) / (K : ℝ) := by rfl

/-- Planar position of the $k$-th symmetrically deployed relay at radius $R_1$ and angle
$2 \pi k / K$. -/
noncomputable def circularRelayPoint (R₁ : ℝ) (K : ℕ) (k : Fin K) :
    EuclideanSpace ℝ (Fin 2) := polarPoint R₁ (circularRelayAngle K k)

theorem circularRelayPoint_def (R₁ : ℝ) (K : ℕ) (k : Fin K) :
    circularRelayPoint R₁ K k = polarPoint R₁ (circularRelayAngle K k) := by rfl

@[simp, grind =]
theorem norm_circularRelayPoint {R₁ : ℝ} (hR₁ : 0 ≤ R₁) (K : ℕ) (k : Fin K) :
    ‖circularRelayPoint R₁ K k‖ = R₁ := norm_polarPoint hR₁ (circularRelayAngle K k)

/-- Minimum Euclidean distance $\min_{k \in \{1, \dots, K\}} \ell(\mathbb{R}_k, u)$ from the $K$
circularly deployed relays at radius $R_1$ to a user location $u \in \mathbb{R}^2$. -/
noncomputable def minRelayDist (R₁ : ℝ) {K : ℕ} (hK : 0 < K) (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩
    (fun k : Fin K ↦ dist (circularRelayPoint R₁ K k) u)

theorem minRelayDist_def (R₁ : ℝ) {K : ℕ} (hK : 0 < K) (u : EuclideanSpace ℝ (Fin 2)) :
    minRelayDist R₁ hK u = Finset.univ.inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩
      (fun k : Fin K ↦ dist (circularRelayPoint R₁ K k) u) := by rfl

/-- The minimum relay distance is at most the distance from any individual relay $k$. -/
theorem minRelayDist_le (R₁ : ℝ) {K : ℕ} (hK : 0 < K) (u : EuclideanSpace ℝ (Fin 2)) (k : Fin K) :
    minRelayDist R₁ hK u ≤ dist (circularRelayPoint R₁ K k) u :=
  Finset.inf'_le _ (Finset.mem_univ k)

/-- There exists a relay index $k \in \mathrm{Fin}\ K$ attaining the minimum Euclidean distance to
$u$. -/
theorem exists_relay_eq_minRelayDist (R₁ : ℝ) {K : ℕ} (hK : 0 < K) (u : EuclideanSpace ℝ (Fin 2)) :
    ∃ k : Fin K, dist (circularRelayPoint R₁ K k) u = minRelayDist R₁ hK u := by
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩
    (fun k : Fin K ↦ dist (circularRelayPoint R₁ K k) u)
  exact ⟨k, hk.symm⟩

/-- For positive radii $R_1 > 0$ and $r > 0$, comparing relay distances to a user at
`polarPoint r θ'` is equivalent to comparing the alignment cosines $\cos(\theta_k - \theta')$
in reverse order. -/
theorem dist_circularRelayPoint_le_iff_cos_le {R₁ r : ℝ} (hR₁ : 0 < R₁) (hr : 0 < r)
    {K : ℕ} (k₁ k₂ : Fin K) (θ' : ℝ) :
    dist (circularRelayPoint R₁ K k₁) (polarPoint r θ') ≤
        dist (circularRelayPoint R₁ K k₂) (polarPoint r θ') ↔
      Real.cos (circularRelayAngle K k₂ - θ') ≤ Real.cos (circularRelayAngle K k₁ - θ') := by
  rw [circularRelayPoint, circularRelayPoint, dist_polarPoint_eq_relayUserDist,
    dist_polarPoint_eq_relayUserDist, relayUserDist_eq_sqrt_sq, relayUserDist_eq_sqrt_sq,
    Real.sqrt_le_sqrt_iff (relayUserDistSq_nonneg _ _ _ _)]
  unfold relayUserDistSq; have hmul : 0 < 2 * R₁ * r := by positivity
  constructor <;> intro h <;> nlinarith

/-- A relay $k$ minimizes the Euclidean distance to `polarPoint r θ'` (with $R_1, r > 0$) if and
only if it maximizes $\cos(\theta_k - \theta')$ among all $K$ relays. -/
theorem dist_circularRelayPoint_eq_minRelayDist_iff_forall_cos_le {R₁ r : ℝ}
    (hR₁ : 0 < R₁) (hr : 0 < r) {K : ℕ} (hK : 0 < K) (k : Fin K) (θ' : ℝ) :
    dist (circularRelayPoint R₁ K k) (polarPoint r θ') = minRelayDist R₁ hK (polarPoint r θ') ↔
      ∀ j : Fin K,
        Real.cos (circularRelayAngle K j - θ') ≤ Real.cos (circularRelayAngle K k - θ') := by
  refine ⟨fun hk j ↦ ?_, fun hall ↦ le_antisymm ?_ (minRelayDist_le R₁ hK (polarPoint r θ') k)⟩
  · rw [← dist_circularRelayPoint_le_iff_cos_le hR₁ hr k j θ', hk]
    exact minRelayDist_le R₁ hK (polarPoint r θ') j
  · exact Finset.le_inf' _ _ fun j _ ↦
      (dist_circularRelayPoint_le_iff_cos_le hR₁ hr k j θ').mpr (hall j)

/-! ### Section 2: NOMA Signal Models and SINR/SNR Expressions -/

/-- Superposition-coded base station transmit signal $s[n] = \sqrt{P_S a_1}\, x_1 +
\sqrt{P_S a_2}\, x_2$. -/
noncomputable def nomaSuperposition (P_S a₁ a₂ : ℝ) (x₁ x₂ : ℂ) : ℂ :=
  (Real.sqrt (P_S * a₁) : ℂ) * x₁ + (Real.sqrt (P_S * a₂) : ℂ) * x₂

theorem nomaSuperposition_def (P_S a₁ a₂ : ℝ) (x₁ x₂ : ℂ) :
    nomaSuperposition P_S a₁ a₂ x₁ x₂ =
      (Real.sqrt (P_S * a₁) : ℂ) * x₁ + (Real.sqrt (P_S * a₂) : ℂ) * x₂ := by rfl

/-- Under NOMA power allocation $a_1 + a_2 = 1$ with $0 < a_1 < a_2$, the near-user coefficient
satisfies $a_1 < 1/2 < a_2$ and the power ratio satisfies $1 < a_2 / a_1$. -/
theorem noma_power_allocation_bounds {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (hsum : a₁ + a₂ = 1)
    (hlt : a₁ < a₂) : a₁ < 1 / 2 ∧ 1 / 2 < a₂ ∧ 1 < a₂ / a₁ :=
  ⟨by linarith, by linarith, (one_lt_div ha₁).mpr hlt⟩

/-- Instantaneous power $\|s\|^2$ of the NOMA superposition signal for orthogonal unit-norm
constellation symbols ($\|x_1\| = \|x_2\| = 1$, $\mathrm{Re}(\overline{x_1} x_2) = 0$). -/
theorem norm_sq_nomaSuperposition_of_ortho {P_S a₁ a₂ : ℝ} (hP : 0 ≤ P_S)
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) {x₁ x₂ : ℂ} (hx₁ : ‖x₁‖ = 1) (hx₂ : ‖x₂‖ = 1)
    (hortho : (star x₁ * x₂).re = 0) :
    ‖nomaSuperposition P_S a₁ a₂ x₁ x₂‖ ^ 2 = P_S * (a₁ + a₂) := by
  unfold nomaSuperposition; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add]
  have h1 : Complex.normSq x₁ = 1 := by rw [Complex.normSq_eq_norm_sq, hx₁, one_pow]
  have h2 : Complex.normSq x₂ = 1 := by rw [Complex.normSq_eq_norm_sq, hx₂, one_pow]
  have hcross : x₁.re * x₂.re + x₁.im * x₂.im = 0 := by
    have hre : (star x₁ * x₂).re = x₁.re * x₂.re + x₁.im * x₂.im := by simp [Complex.mul_re]
    linarith
  have hsq1 := Real.mul_self_sqrt (mul_nonneg hP ha₁)
  have hsq2 := Real.mul_self_sqrt (mul_nonneg hP ha₂)
  simp only [Complex.normSq_ofReal, h1, h2, hsq1, hsq2, mul_one, map_mul, Complex.conj_ofReal,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
    Complex.conj_im]
  calc
    P_S * a₁ + P_S * a₂ + 2 * ((Real.sqrt (P_S * a₁) * x₁.re - 0 * x₁.im) *
            (Real.sqrt (P_S * a₂) * x₂.re - 0 * -x₂.im) -
          (Real.sqrt (P_S * a₁) * x₁.im + 0 * x₁.re) *
            (Real.sqrt (P_S * a₂) * -x₂.im + 0 * x₂.re)) = P_S * (a₁ + a₂) +
        2 * Real.sqrt (P_S * a₁) * Real.sqrt (P_S * a₂) * (x₁.re * x₂.re + x₁.im * x₂.im) := by ring
    _ = P_S * (a₁ + a₂) := by rw [hcross, mul_zero, add_zero]

/-- When $a_1 + a_2 = 1$ and $x_1, x_2$ are orthogonal unit-norm symbols, the NOMA superposition
signal has transmit power $P_S$. -/
theorem norm_sq_nomaSuperposition_eq_power {P_S a₁ a₂ : ℝ} (hP : 0 ≤ P_S)
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hsum : a₁ + a₂ = 1) {x₁ x₂ : ℂ}
    (hx₁ : ‖x₁‖ = 1) (hx₂ : ‖x₂‖ = 1) (hortho : (star x₁ * x₂).re = 0) :
    ‖nomaSuperposition P_S a₁ a₂ x₁ x₂‖ ^ 2 = P_S := by
  rw [norm_sq_nomaSuperposition_of_ortho hP ha₁ ha₂ hx₁ hx₂ hortho, hsum, mul_one]

/-- Parallelogram average power identity: for any unit-norm symbols $x_1, x_2 \in \mathbb{C}$,
averaging over antipodal phases $\pm x_2$ yields transmit power $P_S (a_1 + a_2)$. -/
theorem avg_norm_sq_nomaSuperposition {P_S a₁ a₂ : ℝ} (hP : 0 ≤ P_S)
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) {x₁ x₂ : ℂ} (hx₁ : ‖x₁‖ = 1) (hx₂ : ‖x₂‖ = 1) :
    (‖nomaSuperposition P_S a₁ a₂ x₁ x₂‖ ^ 2 +
      ‖nomaSuperposition P_S a₁ a₂ x₁ (-x₂)‖ ^ 2) / 2 = P_S * (a₁ + a₂) := by
  unfold nomaSuperposition
  rw [mul_neg, ← sub_eq_add_neg, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_add, Complex.normSq_sub]
  have h1 : Complex.normSq ((Real.sqrt (P_S * a₁) : ℂ) * x₁) = P_S * a₁ := by
    rw [Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq, hx₁, one_pow,
      mul_one, Real.mul_self_sqrt (mul_nonneg hP ha₁)]
  have h2 : Complex.normSq ((Real.sqrt (P_S * a₂) : ℂ) * x₂) = P_S * a₂ := by
    rw [Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq, hx₂, one_pow,
      mul_one, Real.mul_self_sqrt (mul_nonneg hP ha₂)]
  linarith

/-- Relay transmitted vector signal $r[n] = \sqrt{P_R}\, \mathbf{w}_{t,i}\, x_{2,i}[n - \delta]$
in $\mathbb{C}^{N_T}$. -/
noncomputable def relayTransmitSignal {N_T : ℕ} (P_R : ℝ)
    (w_t : EuclideanSpace ℂ (Fin N_T)) (x₂_delayed : ℂ) : EuclideanSpace ℂ (Fin N_T) :=
  ((Real.sqrt P_R : ℂ) * x₂_delayed) • w_t

theorem relayTransmitSignal_def {N_T : ℕ} (P_R : ℝ)
    (w_t : EuclideanSpace ℂ (Fin N_T)) (x₂_delayed : ℂ) :
    relayTransmitSignal P_R w_t x₂_delayed = ((Real.sqrt P_R : ℂ) * x₂_delayed) • w_t := by rfl

/-- For unit-norm transmit beamformer $\|\mathbf{w}_{t,i}\| = 1$ and unit-norm symbol
$\|x_{2,i}\| = 1$, the relay transmit signal power $\|r[n]\|^2$ equals $P_R \ge 0$. -/
theorem norm_sq_relayTransmitSignal {N_T : ℕ} {P_R : ℝ} (hP : 0 ≤ P_R)
    {w_t : EuclideanSpace ℂ (Fin N_T)} (hw : ‖w_t‖ = 1) {x₂ : ℂ} (hx₂ : ‖x₂‖ = 1) :
    ‖relayTransmitSignal P_R w_t x₂‖ ^ 2 = P_R := by
  unfold relayTransmitSignal
  rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg P_R),
    hx₂, hw, mul_one, mul_one, Real.sq_sqrt hP]

/-- Full-duplex relay received vector signal
$\mathbf{y}_R[n] = R_1^{-\alpha/2} \mathbf{h}_R s[n] + \mathbf{H}_{RR} r[n] + \mathbf{n}_R[n]$
in $\mathbb{C}^{N_R}$. -/
noncomputable def relayReceivedSignal {N_R N_T : ℕ} (R₁ α : ℝ)
    (h_R : EuclideanSpace ℂ (Fin N_R)) (s : ℂ)
    (H_RR : Matrix (Fin N_R) (Fin N_T) ℂ) (r_sig : EuclideanSpace ℂ (Fin N_T))
    (n_R : EuclideanSpace ℂ (Fin N_R)) : EuclideanSpace ℂ (Fin N_R) :=
  (((R₁ ^ (-α / 2) : ℝ) : ℂ) * s) • h_R + WithLp.toLp 2 (H_RR *ᵥ r_sig.ofLp) + n_R

theorem relayReceivedSignal_def {N_R N_T : ℕ} (R₁ α : ℝ)
    (h_R : EuclideanSpace ℂ (Fin N_R)) (s : ℂ)
    (H_RR : Matrix (Fin N_R) (Fin N_T) ℂ) (r_sig : EuclideanSpace ℂ (Fin N_T))
    (n_R : EuclideanSpace ℂ (Fin N_R)) :
    relayReceivedSignal R₁ α h_R s H_RR r_sig n_R =
      (((R₁ ^ (-α / 2) : ℝ) : ℂ) * s) • h_R + WithLp.toLp 2 (H_RR *ᵥ r_sig.ofLp) + n_R := by rfl

/-- Linearly combined scalar signal $\hat{s}[n] = \mathbf{w}_r^\dagger \mathbf{y}_R[n]$ at the
decode-and-forward relay. -/
noncomputable def relayCombinedSignal {N_R : ℕ}
    (w_r y_R : EuclideanSpace ℂ (Fin N_R)) : ℂ := inner ℂ w_r y_R

theorem relayCombinedSignal_def {N_R : ℕ} (w_r y_R : EuclideanSpace ℂ (Fin N_R)) :
    relayCombinedSignal w_r y_R = inner ℂ w_r y_R := by rfl

/-- Expansion of the combined relay estimate $\hat{s}[n] = R_1^{-\alpha/2}
(\mathbf{w}_r^\dagger \mathbf{h}_R) s[n] + \mathbf{w}_r^\dagger \mathbf{H}_{RR} r[n] +
\mathbf{w}_r^\dagger \mathbf{n}_R[n]$. -/
theorem relayCombinedSignal_eq {N_R N_T : ℕ} (R₁ α : ℝ)
    (w_r h_R n_R : EuclideanSpace ℂ (Fin N_R)) (s : ℂ)
    (H_RR : Matrix (Fin N_R) (Fin N_T) ℂ) (r_sig : EuclideanSpace ℂ (Fin N_T)) :
    relayCombinedSignal w_r (relayReceivedSignal R₁ α h_R s H_RR r_sig n_R) =
      (((R₁ ^ (-α / 2) : ℝ) : ℂ) * inner ℂ w_r h_R) * s +
        inner ℂ w_r (WithLp.toLp 2 (H_RR *ᵥ r_sig.ofLp)) + inner ℂ w_r n_R := by
  unfold relayCombinedSignal relayReceivedSignal
  rw [inner_add_right, inner_add_right, inner_smul_right]; ring

/-- Received scalar signal at the near user $U_{1,i}$:
$y_{1,i}[n] = r^{-\alpha/2} h_{1,i} s[n] + d^{-\alpha/2} \sqrt{P_R}
(\mathbf{f}_{1,i}^T \mathbf{w}_{t,i}) x_{2,i}[n - \delta] + n_{1,i}[n]$. -/
noncomputable def nearReceivedSignal {N_T : ℕ} (r d α P_R : ℝ)
    (h₁ s x₂_delayed n₁ : ℂ) (f₁ w_t : EuclideanSpace ℂ (Fin N_T)) : ℂ :=
  ((r ^ (-α / 2) : ℝ) : ℂ) * h₁ * s +
    ((d ^ (-α / 2) : ℝ) : ℂ) * (Real.sqrt P_R : ℂ) * (f₁.ofLp ⬝ᵥ w_t.ofLp) * x₂_delayed + n₁

theorem nearReceivedSignal_def {N_T : ℕ} (r d α P_R : ℝ)
    (h₁ s x₂_delayed n₁ : ℂ) (f₁ w_t : EuclideanSpace ℂ (Fin N_T)) :
    nearReceivedSignal r d α P_R h₁ s x₂_delayed n₁ f₁ w_t =
      ((r ^ (-α / 2) : ℝ) : ℂ) * h₁ * s +
        ((d ^ (-α / 2) : ℝ) : ℂ) * (Real.sqrt P_R : ℂ) * (f₁.ofLp ⬝ᵥ w_t.ofLp) * x₂_delayed +
        n₁ := by rfl

/-- Received scalar signal at the far user $U_{2,i}$:
$y_{2,i}[n] = \sqrt{P_R} d^{-\alpha/2} (\mathbf{f}_{2,i}^T \mathbf{w}_{t,i})
x_{2,i}[n - \delta] + n_{2,i}[n]$. -/
noncomputable def farReceivedSignal {N_T : ℕ} (d α P_R : ℝ)
    (x₂_delayed n₂ : ℂ) (f₂ w_t : EuclideanSpace ℂ (Fin N_T)) : ℂ :=
  (Real.sqrt P_R : ℂ) * ((d ^ (-α / 2) : ℝ) : ℂ) * (f₂.ofLp ⬝ᵥ w_t.ofLp) * x₂_delayed + n₂

theorem farReceivedSignal_def {N_T : ℕ} (d α P_R : ℝ)
    (x₂_delayed n₂ : ℂ) (f₂ w_t : EuclideanSpace ℂ (Fin N_T)) :
    farReceivedSignal d α P_R x₂_delayed n₂ f₂ w_t =
      (Real.sqrt P_R : ℂ) * ((d ^ (-α / 2) : ℝ) : ℂ) * (f₂.ofLp ⬝ᵥ w_t.ofLp) * x₂_delayed +
        n₂ := by rfl

/-- Received SINR $\gamma_R$ at the full-duplex decode-and-forward relay:
$\gamma_R = \frac{\rho_s a_2 R_1^{-\alpha} G_{\mathrm{sig}}}
{\rho_s a_1 R_1^{-\alpha} G_{\mathrm{sig}} + \rho_r G_{\mathrm{SI}} + 1}$. -/
noncomputable def relaySINR (ρ_s ρ_r a₁ a₂ R₁ α signalGain siGain : ℝ) : ℝ :=
  (ρ_s * a₂ * R₁ ^ (-α) * signalGain) /
    (ρ_s * a₁ * R₁ ^ (-α) * signalGain + ρ_r * siGain + 1)

theorem relaySINR_def (ρ_s ρ_r a₁ a₂ R₁ α signalGain siGain : ℝ) :
    relaySINR ρ_s ρ_r a₁ a₂ R₁ α signalGain siGain =
      (ρ_s * a₂ * R₁ ^ (-α) * signalGain) /
        (ρ_s * a₁ * R₁ ^ (-α) * signalGain + ρ_r * siGain + 1) := by rfl

/-- Received SINR $\gamma_{1,i}^{x_{2,i}}$ at the near user $U_{1,i}$ to decode the far-user
message $x_{2,i}$ before successive interference cancellation. -/
noncomputable def nearDecodeFarSINR (ρ_s ρ_r a₁ a₂ r d α Y₁ Y₀ : ℝ) : ℝ :=
  (ρ_s * a₂ * r ^ (-α) * Y₁) / (ρ_s * a₁ * r ^ (-α) * Y₁ + ρ_r * d ^ (-α) * Y₀ + 1)

theorem nearDecodeFarSINR_def (ρ_s ρ_r a₁ a₂ r d α Y₁ Y₀ : ℝ) :
    nearDecodeFarSINR ρ_s ρ_r a₁ a₂ r d α Y₁ Y₀ =
      (ρ_s * a₂ * r ^ (-α) * Y₁) /
        (ρ_s * a₁ * r ^ (-α) * Y₁ + ρ_r * d ^ (-α) * Y₀ + 1) := by rfl

/-- Received SINR $\gamma_{1,i}^{x_{1,i}}$ at the near user $U_{1,i}$ to decode its own symbol
$x_{1,i}$ after imperfect successive interference cancellation. -/
noncomputable def nearDecodeOwnSINR (ρ_s ρ_r a₁ r d α Y₁ Y₀ : ℝ) : ℝ :=
  (ρ_s * a₁ * r ^ (-α) * Y₁) / (ρ_r * d ^ (-α) * Y₀ + 1)

theorem nearDecodeOwnSINR_def (ρ_s ρ_r a₁ r d α Y₁ Y₀ : ℝ) :
    nearDecodeOwnSINR ρ_s ρ_r a₁ r d α Y₁ Y₀ =
      (ρ_s * a₁ * r ^ (-α) * Y₁) / (ρ_r * d ^ (-α) * Y₀ + 1) := by rfl

/-- Received SNR $\gamma_{2,i}^{x_{2,i}} = \rho_r d^{-\alpha} Y_3$ at the far user $U_{2,i}$ to
decode $x_{2,i}$ forwarded from the selected relay. -/
noncomputable def farUserSNR (ρ_r d α Y₃ : ℝ) : ℝ := ρ_r * d ^ (-α) * Y₃

theorem farUserSNR_def (ρ_r d α Y₃ : ℝ) : farUserSNR ρ_r d α Y₃ = ρ_r * d ^ (-α) * Y₃ := by rfl

/-- Nonnegativity of `relaySINR` under nonnegative powers, distances, and channel gains. -/
theorem relaySINR_nonneg {ρ_s ρ_r a₁ a₂ R₁ α signalGain siGain : ℝ}
    (hρs : 0 ≤ ρ_s) (hρr : 0 ≤ ρ_r) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hR₁ : 0 ≤ R₁) (hsig : 0 ≤ signalGain) (hsi : 0 ≤ siGain) :
    0 ≤ relaySINR ρ_s ρ_r a₁ a₂ R₁ α signalGain siGain := by
  unfold relaySINR; have hrpow : 0 ≤ R₁ ^ (-α) := Real.rpow_nonneg hR₁ (-α); positivity

/-- Nonnegativity of `nearDecodeFarSINR` under nonnegative powers, distances, and channel gains. -/
theorem nearDecodeFarSINR_nonneg {ρ_s ρ_r a₁ a₂ r d α Y₁ Y₀ : ℝ}
    (hρs : 0 ≤ ρ_s) (hρr : 0 ≤ ρ_r) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hr : 0 ≤ r) (hd : 0 ≤ d) (hY₁ : 0 ≤ Y₁) (hY₀ : 0 ≤ Y₀) :
    0 ≤ nearDecodeFarSINR ρ_s ρ_r a₁ a₂ r d α Y₁ Y₀ := by
  unfold nearDecodeFarSINR; have hrpow : 0 ≤ r ^ (-α) := Real.rpow_nonneg hr (-α)
  have hdpow : 0 ≤ d ^ (-α) := Real.rpow_nonneg hd (-α); positivity

/-- Nonnegativity of `nearDecodeOwnSINR` under nonnegative powers, distances, and channel gains. -/
theorem nearDecodeOwnSINR_nonneg {ρ_s ρ_r a₁ r d α Y₁ Y₀ : ℝ}
    (hρs : 0 ≤ ρ_s) (hρr : 0 ≤ ρ_r) (ha₁ : 0 ≤ a₁)
    (hr : 0 ≤ r) (hd : 0 ≤ d) (hY₁ : 0 ≤ Y₁) (hY₀ : 0 ≤ Y₀) :
    0 ≤ nearDecodeOwnSINR ρ_s ρ_r a₁ r d α Y₁ Y₀ := by
  unfold nearDecodeOwnSINR; have hrpow : 0 ≤ r ^ (-α) := Real.rpow_nonneg hr (-α)
  have hdpow : 0 ≤ d ^ (-α) := Real.rpow_nonneg hd (-α); positivity

/-- Nonnegativity of `farUserSNR` under nonnegative transmit SNR, distance, and channel gain. -/
theorem farUserSNR_nonneg {ρ_r d α Y₃ : ℝ} (hρr : 0 ≤ ρ_r) (hd : 0 ≤ d) (hY₃ : 0 ≤ Y₃) :
    0 ≤ farUserSNR ρ_r d α Y₃ := by
  unfold farUserSNR; have hdpow : 0 ≤ d ^ (-α) := Real.rpow_nonneg hd (-α); positivity

/-- Monotonicity of `farUserSNR` in the effective relay-to-far-user channel gain $Y_3$. -/
theorem farUserSNR_mono_Y₃ {ρ_r d α Y₃ Y₃' : ℝ} (hρr : 0 ≤ ρ_r) (hd : 0 ≤ d) (hY : Y₃ ≤ Y₃') :
    farUserSNR ρ_r d α Y₃ ≤ farUserSNR ρ_r d α Y₃' := by
  unfold farUserSNR; have hdpow : 0 ≤ d ^ (-α) := Real.rpow_nonneg hd (-α)
  exact mul_le_mul_of_nonneg_left hY (mul_nonneg hρr hdpow)

/-- Monotonicity of `nearDecodeOwnSINR` in the BS-to-near-user channel gain $Y_1$. -/
theorem nearDecodeOwnSINR_mono_Y₁ {ρ_s ρ_r a₁ r d α Y₁ Y₁' Y₀ : ℝ}
    (hρs : 0 ≤ ρ_s) (hρr : 0 ≤ ρ_r) (ha₁ : 0 ≤ a₁) (hr : 0 ≤ r) (hd : 0 ≤ d)
    (hY₀ : 0 ≤ Y₀) (hY₁ : Y₁ ≤ Y₁') :
    nearDecodeOwnSINR ρ_s ρ_r a₁ r d α Y₁ Y₀ ≤ nearDecodeOwnSINR ρ_s ρ_r a₁ r d α Y₁' Y₀ := by
  unfold nearDecodeOwnSINR; have hrpow : 0 ≤ r ^ (-α) := Real.rpow_nonneg hr (-α)
  have hdpow : 0 ≤ d ^ (-α) := Real.rpow_nonneg hd (-α)
  have hden : 0 ≤ ρ_r * d ^ (-α) * Y₀ + 1 := by positivity
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hY₁ (by positivity)) hden

/-- Antitonicity of `nearDecodeOwnSINR` in the inter-user interference gain $Y_0$. -/
theorem nearDecodeOwnSINR_antitone_Y₀ {ρ_s ρ_r a₁ r d α Y₁ Y₀ Y₀' : ℝ}
    (hρs : 0 ≤ ρ_s) (hρr : 0 ≤ ρ_r) (ha₁ : 0 ≤ a₁) (hr : 0 ≤ r) (hd : 0 ≤ d)
    (hY₁ : 0 ≤ Y₁) (hY₀ : 0 ≤ Y₀) (hle : Y₀ ≤ Y₀') :
    nearDecodeOwnSINR ρ_s ρ_r a₁ r d α Y₁ Y₀' ≤ nearDecodeOwnSINR ρ_s ρ_r a₁ r d α Y₁ Y₀ := by
  unfold nearDecodeOwnSINR; have hrpow : 0 ≤ r ^ (-α) := Real.rpow_nonneg hr (-α)
  have hdpow : 0 ≤ d ^ (-α) := Real.rpow_nonneg hd (-α)
  have hnum : 0 ≤ ρ_s * a₁ * r ^ (-α) * Y₁ := by positivity
  have hden : 0 < ρ_r * d ^ (-α) * Y₀ + 1 := by positivity
  have hden_le : ρ_r * d ^ (-α) * Y₀ + 1 ≤ ρ_r * d ^ (-α) * Y₀' + 1 := by
    linarith [mul_le_mul_of_nonneg_left hle (mul_nonneg hρr hdpow)]
  exact div_le_div_of_nonneg_left hnum hden hden_le

/-- Monotonicity of `nearDecodeFarSINR` in the BS-to-near-user channel gain $Y_1$. -/
theorem nearDecodeFarSINR_mono_Y₁ {ρ_s ρ_r a₁ a₂ r d α Y₁ Y₁' Y₀ : ℝ}
    (hρs : 0 ≤ ρ_s) (hρr : 0 ≤ ρ_r) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hr : 0 ≤ r) (hd : 0 ≤ d) (hY₁ : 0 ≤ Y₁) (hY₀ : 0 ≤ Y₀) (hle : Y₁ ≤ Y₁') :
    nearDecodeFarSINR ρ_s ρ_r a₁ a₂ r d α Y₁ Y₀ ≤ nearDecodeFarSINR ρ_s ρ_r a₁ a₂ r d α Y₁' Y₀ := by
  unfold nearDecodeFarSINR; have hrpow : 0 ≤ r ^ (-α) := Real.rpow_nonneg hr (-α)
  have hdpow : 0 ≤ d ^ (-α) := Real.rpow_nonneg hd (-α); have hY₁' : 0 ≤ Y₁' := le_trans hY₁ hle
  have hden1 : 0 < ρ_s * a₁ * r ^ (-α) * Y₁ + ρ_r * d ^ (-α) * Y₀ + 1 := by positivity
  have hden2 : 0 < ρ_s * a₁ * r ^ (-α) * Y₁' + ρ_r * d ^ (-α) * Y₀ + 1 := by positivity
  rw [div_le_div_iff₀ hden1 hden2]
  have hcoef : 0 ≤ ρ_s * a₂ * r ^ (-α) * (ρ_r * d ^ (-α) * Y₀ + 1) := by positivity
  nlinarith

/-- Antitonicity of `nearDecodeFarSINR` in the residual inter-user interference gain $Y_0$. -/
theorem nearDecodeFarSINR_antitone_Y₀ {ρ_s ρ_r a₁ a₂ r d α Y₁ Y₀ Y₀' : ℝ}
    (hρs : 0 ≤ ρ_s) (hρr : 0 ≤ ρ_r) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hr : 0 ≤ r) (hd : 0 ≤ d) (hY₁ : 0 ≤ Y₁) (hY₀ : 0 ≤ Y₀) (hle : Y₀ ≤ Y₀') :
    nearDecodeFarSINR ρ_s ρ_r a₁ a₂ r d α Y₁ Y₀' ≤ nearDecodeFarSINR ρ_s ρ_r a₁ a₂ r d α Y₁ Y₀ := by
  unfold nearDecodeFarSINR; have hrpow : 0 ≤ r ^ (-α) := Real.rpow_nonneg hr (-α)
  have hdpow : 0 ≤ d ^ (-α) := Real.rpow_nonneg hd (-α)
  have hnum : 0 ≤ ρ_s * a₂ * r ^ (-α) * Y₁ := by positivity
  have hden : 0 < ρ_s * a₁ * r ^ (-α) * Y₁ + ρ_r * d ^ (-α) * Y₀ + 1 := by positivity
  have hden_le :
      ρ_s * a₁ * r ^ (-α) * Y₁ + ρ_r * d ^ (-α) * Y₀ + 1 ≤
        ρ_s * a₁ * r ^ (-α) * Y₁ + ρ_r * d ^ (-α) * Y₀' + 1 := by
    linarith [mul_le_mul_of_nonneg_left hle (mul_nonneg hρr hdpow)]
  exact div_le_div_of_nonneg_left hnum hden hden_le

/-- Strict ceiling inequality $\gamma_{1,i}^{x_{2,i}} < a_2 / a_1$ due to own-signal interference
plus AWGN noise, so outage occurs deterministically whenever $\tau_2 \ge a_2 / a_1$. -/
theorem nearDecodeFarSINR_lt_ratio {ρ_s ρ_r a₁ a₂ r d α Y₁ Y₀ : ℝ}
    (hρs : 0 ≤ ρ_s) (hρr : 0 ≤ ρ_r) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hr : 0 ≤ r) (hd : 0 ≤ d) (hY₁ : 0 ≤ Y₁) (hY₀ : 0 ≤ Y₀) :
    nearDecodeFarSINR ρ_s ρ_r a₁ a₂ r d α Y₁ Y₀ < a₂ / a₁ := by
  unfold nearDecodeFarSINR; have hrpow : 0 ≤ r ^ (-α) := Real.rpow_nonneg hr (-α)
  have hdpow : 0 ≤ d ^ (-α) := Real.rpow_nonneg hd (-α)
  have hden : 0 < ρ_s * a₁ * r ^ (-α) * Y₁ + ρ_r * d ^ (-α) * Y₀ + 1 := by positivity
  rw [div_lt_div_iff₀ hden ha₁]
  have hrem : 0 < a₂ * (ρ_r * d ^ (-α) * Y₀ + 1) := by positivity
  linarith

/-- Strict ceiling inequality $\gamma_R < a_2 / a_1$ at the full-duplex relay. -/
theorem relaySINR_lt_ratio {ρ_s ρ_r a₁ a₂ R₁ α signalGain siGain : ℝ}
    (hρs : 0 ≤ ρ_s) (hρr : 0 ≤ ρ_r) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hR₁ : 0 ≤ R₁) (hsig : 0 ≤ signalGain) (hsi : 0 ≤ siGain) :
    relaySINR ρ_s ρ_r a₁ a₂ R₁ α signalGain siGain < a₂ / a₁ := by
  unfold relaySINR; have hrpow : 0 ≤ R₁ ^ (-α) := Real.rpow_nonneg hR₁ (-α)
  have hden : 0 < ρ_s * a₁ * R₁ ^ (-α) * signalGain + ρ_r * siGain + 1 := by positivity
  rw [div_lt_div_iff₀ hden ha₁]
  have hrem : 0 < a₂ * (ρ_r * siGain + 1) := by positivity
  linarith

/-! ### Section 3: Matrix-Level MRC and Transmit Zero-Forcing (TZF) Beamforming -/

/-- Maximum-ratio combining (MRC) receive beamformer $\mathbf{w}_r^{\mathrm{MRC}} = \mathbf{h}_R /
\|\mathbf{h}_R\|$ on `EuclideanSpace ℂ (Fin N_R)`. -/
noncomputable def mrcBeamformer {N_R : ℕ}
    (h_R : EuclideanSpace ℂ (Fin N_R)) : EuclideanSpace ℂ (Fin N_R) := ((‖h_R‖ : ℂ)⁻¹) • h_R

theorem mrcBeamformer_def {N_R : ℕ} (h_R : EuclideanSpace ℂ (Fin N_R)) :
    mrcBeamformer h_R = ((‖h_R‖ : ℂ)⁻¹) • h_R := by rfl

/-- For any nonzero receive channel vector $\mathbf{h}_R \ne 0$, the MRC beamformer has unit
Euclidean norm $\|\mathbf{w}_r^{\mathrm{MRC}}\| = 1$. -/
@[simp, grind =]
theorem norm_mrcBeamformer {N_R : ℕ} {h_R : EuclideanSpace ℂ (Fin N_R)}
    (hh : h_R ≠ 0) : ‖mrcBeamformer h_R‖ = 1 := by
  unfold mrcBeamformer
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hh)]

/-- The inner product $\langle \mathbf{w}_r^{\mathrm{MRC}}, \mathbf{h}_R \rangle =
(\mathbf{w}_r^{\mathrm{MRC}})^\dagger \mathbf{h}_R$ equals $\|\mathbf{h}_R\|$. -/
@[simp, grind =]
theorem inner_mrcBeamformer_self {N_R : ℕ} (h_R : EuclideanSpace ℂ (Fin N_R)) :
    inner ℂ (mrcBeamformer h_R) h_R = (‖h_R‖ : ℂ) := by
  by_cases hh : h_R = 0
  · simp [mrcBeamformer, hh]
  · unfold mrcBeamformer
    have hself : inner ℂ h_R h_R = (‖h_R‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K h_R
    rw [inner_smul_left, hself, map_inv₀, Complex.conj_ofReal]
    have hne : (‖h_R‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hh)
    rw [sq, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- The effective MRC receive channel power gain $|\langle \mathbf{w}_r^{\mathrm{MRC}},
\mathbf{h}_R \rangle|^2$ equals $\|\mathbf{h}_R\|^2$. -/
@[grind =]
theorem norm_inner_mrcBeamformer_sq {N_R : ℕ} (h_R : EuclideanSpace ℂ (Fin N_R)) :
    ‖inner ℂ (mrcBeamformer h_R) h_R‖ ^ 2 = ‖h_R‖ ^ 2 := by
  rw [inner_mrcBeamformer_self, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]

/-- Cauchy-Schwarz optimality of MRC among all unit-norm receive combining vectors. -/
theorem mrcBeamformer_is_optimal {N_R : ℕ} (h_R w_r : EuclideanSpace ℂ (Fin N_R)) (hw : ‖w_r‖ = 1) :
    ‖inner ℂ w_r h_R‖ ^ 2 ≤ ‖inner ℂ (mrcBeamformer h_R) h_R‖ ^ 2 := by
  rw [norm_inner_mrcBeamformer_sq]
  have hcs : ‖inner ℂ w_r h_R‖ ≤ ‖w_r‖ * ‖h_R‖ := norm_inner_le_norm w_r h_R
  rw [hw, one_mul] at hcs; exact pow_le_pow_left₀ (norm_nonneg _) hcs 2

/-- Effective self-interference vector $\mathbf{v} = \mathbf{H}_{RR}^\dagger \mathbf{h}_R \in
\mathbb{C}^{N_T}$ induced by the $N_R \times N_T$ residual self-interference matrix
$\mathbf{H}_{RR}$ and source-to-relay channel $\mathbf{h}_R$. -/
noncomputable def effectiveSIChannel {N_R N_T : ℕ}
    (H_RR : Matrix (Fin N_R) (Fin N_T) ℂ) (h_R : EuclideanSpace ℂ (Fin N_R)) :
    EuclideanSpace ℂ (Fin N_T) :=
  WithLp.toLp 2 (H_RRᴴ *ᵥ h_R.ofLp)

theorem effectiveSIChannel_def {N_R N_T : ℕ}
    (H_RR : Matrix (Fin N_R) (Fin N_T) ℂ) (h_R : EuclideanSpace ℂ (Fin N_R)) :
    effectiveSIChannel H_RR h_R = WithLp.toLp 2 (H_RRᴴ *ᵥ h_R.ofLp) := by rfl

/-- Adjoint identity $\langle \mathbf{H}_{RR}^\dagger \mathbf{h}_R, \mathbf{w} \rangle =
\langle \mathbf{h}_R, \mathbf{H}_{RR} \mathbf{w} \rangle =
\mathbf{h}_R^\dagger \mathbf{H}_{RR} \mathbf{w}$. -/
theorem inner_effectiveSIChannel_eq {N_R N_T : ℕ}
    (H_RR : Matrix (Fin N_R) (Fin N_T) ℂ) (h_R : EuclideanSpace ℂ (Fin N_R))
    (w : EuclideanSpace ℂ (Fin N_T)) :
    inner ℂ (effectiveSIChannel H_RR h_R) w =
      inner ℂ h_R (WithLp.toLp 2 (H_RR *ᵥ w.ofLp)) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  unfold effectiveSIChannel
  simp only [Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct, Pi.star_apply,
    star_sum, star_mul', star_star]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Transpose bilinear form $\mathbf{f}^T \mathbf{w} = \langle \mathbf{f}^*, \mathbf{w} \rangle$
linking the paper's notation $\mathbf{f}_{2,i}^T \mathbf{w}_{t,i}$ to the Hermitian inner product
on `EuclideanSpace ℂ (Fin N_T)`. -/
theorem dotProduct_eq_inner_star {N_T : ℕ} (f w : EuclideanSpace ℂ (Fin N_T)) :
    f.ofLp ⬝ᵥ w.ofLp = inner ℂ (WithLp.toLp 2 (star f.ofLp)) w := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]

/-- Transmit zero-forcing (TZF) orthogonal projection operator $\mathbf{B} \mathbf{x} = \mathbf{x}
- \frac{\langle \mathbf{v}, \mathbf{x} \rangle}{\|\mathbf{v}\|^2} \mathbf{v}$ onto the orthogonal
complement of $\mathbf{v} \in \mathbb{C}^{N_T}$. -/
noncomputable def tzfProj {N_T : ℕ}
    (v x : EuclideanSpace ℂ (Fin N_T)) : EuclideanSpace ℂ (Fin N_T) :=
  x - (inner ℂ v x / ((‖v‖ : ℂ) ^ 2)) • v

theorem tzfProj_def {N_T : ℕ} (v x : EuclideanSpace ℂ (Fin N_T)) :
    tzfProj v x = x - (inner ℂ v x / ((‖v‖ : ℂ) ^ 2)) • v := by rfl

/-- Explicit $N_T \times N_T$ TZF projection matrix
$\mathbf{B} = \mathbf{I}_{N_T} - \frac{\mathbf{H}_{RR}^\dagger \mathbf{h}_R
\mathbf{h}_R^\dagger \mathbf{H}_{RR}}{\|\mathbf{h}_R^\dagger \mathbf{H}_{RR}\|^2}$. -/
noncomputable def tzfProjMatrix {N_R N_T : ℕ}
    (H_RR : Matrix (Fin N_R) (Fin N_T) ℂ) (h_R : EuclideanSpace ℂ (Fin N_R)) :
    Matrix (Fin N_T) (Fin N_T) ℂ :=
  let v := effectiveSIChannel H_RR h_R
  (1 : Matrix (Fin N_T) (Fin N_T) ℂ) -
    (((‖v‖ : ℂ) ^ 2)⁻¹) • Matrix.vecMulVec v.ofLp (star v.ofLp)

theorem tzfProjMatrix_def {N_R N_T : ℕ}
    (H_RR : Matrix (Fin N_R) (Fin N_T) ℂ) (h_R : EuclideanSpace ℂ (Fin N_R)) :
    tzfProjMatrix H_RR h_R =
      (1 : Matrix (Fin N_T) (Fin N_T) ℂ) -
        (((‖effectiveSIChannel H_RR h_R‖ : ℂ) ^ 2)⁻¹) •
          Matrix.vecMulVec (effectiveSIChannel H_RR h_R).ofLp
            (star (effectiveSIChannel H_RR h_R).ofLp) := by rfl

/-- Matrix-vector action of `tzfProjMatrix H_RR h_R` coincides identically with
`tzfProj (effectiveSIChannel H_RR h_R)`. -/
theorem toLp_tzfProjMatrix_mulVec {N_R N_T : ℕ}
    (H_RR : Matrix (Fin N_R) (Fin N_T) ℂ) (h_R : EuclideanSpace ℂ (Fin N_R))
    (x : EuclideanSpace ℂ (Fin N_T)) :
    WithLp.toLp 2 (tzfProjMatrix H_RR h_R *ᵥ x.ofLp) =
      tzfProj (effectiveSIChannel H_RR h_R) x := by
  unfold tzfProjMatrix tzfProj
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  ext i
  simp only [PiLp.sub_apply, PiLp.smul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    EuclideanSpace.inner_eq_star_dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct,
    Pi.star_apply]
  have hsum :
      (∑ j : Fin N_T, (effectiveSIChannel H_RR h_R).ofLp i *
          star ((effectiveSIChannel H_RR h_R).ofLp j) * x.ofLp j) =
        (effectiveSIChannel H_RR h_R).ofLp i *
          ∑ j : Fin N_T, x.ofLp j * star ((effectiveSIChannel H_RR h_R).ofLp j) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  rw [hsum, div_eq_mul_inv]
  ring

/-- Complete self-interference zero-forcing property: $\langle \mathbf{v}, \mathbf{B} \mathbf{x}
\rangle = 0$. -/
@[simp, grind =]
theorem inner_tzfProj_left {N_T : ℕ} (v x : EuclideanSpace ℂ (Fin N_T)) :
    inner ℂ v (tzfProj v x) = 0 := by
  by_cases hv : v = 0
  · simp [tzfProj, hv]
  · unfold tzfProj
    have hself : inner ℂ v v = (‖v‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K v
    rw [inner_sub_right, inner_smul_right, hself]
    have hne : ((‖v‖ : ℂ) ^ 2) ≠ 0 :=
      pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv))
    rw [div_mul_cancel₀ _ hne, sub_self]

/-- Conjugate zero-forcing identity $\langle \mathbf{B} \mathbf{x}, \mathbf{v} \rangle = 0$. -/
@[simp, grind =]
theorem inner_tzfProj_right {N_T : ℕ} (v x : EuclideanSpace ℂ (Fin N_T)) :
    inner ℂ (tzfProj v x) v = 0 := by
  rw [← inner_conj_symm, inner_tzfProj_left, map_zero]

/-- Any vector $\mathbf{w}$ orthogonal to $\mathbf{v}$ is fixed by `tzfProj v`. -/
theorem tzfProj_eq_self_of_ortho {N_T : ℕ} {v w : EuclideanSpace ℂ (Fin N_T)}
    (hw : inner ℂ v w = 0) : tzfProj v w = w := by
  unfold tzfProj; rw [hw, zero_div, zero_smul, sub_zero]

/-- The TZF projection operator $\mathbf{B}$ is idempotent. -/
@[simp, grind =]
theorem tzfProj_idempotent {N_T : ℕ} (v x : EuclideanSpace ℂ (Fin N_T)) :
    tzfProj v (tzfProj v x) = tzfProj v x := tzfProj_eq_self_of_ortho (inner_tzfProj_left v x)

/-- The TZF projection operator $\mathbf{B}$ is self-adjoint. -/
theorem inner_tzfProj_symm {N_T : ℕ} (v x y : EuclideanSpace ℂ (Fin N_T)) :
    inner ℂ (tzfProj v x) y = inner ℂ x (tzfProj v y) := by
  unfold tzfProj; rw [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right]
  simp only [map_div₀, map_pow, Complex.conj_ofReal, inner_conj_symm]; ring

/-- Orthogonal projection norm identity $\langle \mathbf{x}, \mathbf{B} \mathbf{x} \rangle =
\|\mathbf{B} \mathbf{x}\|^2$. -/
theorem inner_tzfProj_self_eq_norm_sq {N_T : ℕ} (v x : EuclideanSpace ℂ (Fin N_T)) :
    inner ℂ x (tzfProj v x) = ((‖tzfProj v x‖ : ℂ) ^ 2) := by
  calc
    inner ℂ x (tzfProj v x) = inner ℂ x (tzfProj v (tzfProj v x)) := by rw [tzfProj_idempotent]
    _ = inner ℂ (tzfProj v x) (tzfProj v x) := (inner_tzfProj_symm v x (tzfProj v x)).symm
    _ = ((‖tzfProj v x‖ : ℂ) ^ 2) := inner_self_eq_norm_sq_to_K (tzfProj v x)

/-- Transmit zero-forcing (TZF) beamformer $\mathbf{w}_{t,i}^{\mathrm{ZF}} = \frac{\mathbf{B}
\mathbf{f}}{\|\mathbf{B} \mathbf{f}\|}$ for effective self-interference vector $\mathbf{v}$ and
target vector $\mathbf{f} = \mathbf{f}_{2,i}^*$. -/
noncomputable def tzfBeamformer {N_T : ℕ}
    (v f : EuclideanSpace ℂ (Fin N_T)) : EuclideanSpace ℂ (Fin N_T) :=
  ((‖tzfProj v f‖ : ℂ)⁻¹) • tzfProj v f

theorem tzfBeamformer_def {N_T : ℕ} (v f : EuclideanSpace ℂ (Fin N_T)) :
    tzfBeamformer v f = ((‖tzfProj v f‖ : ℂ)⁻¹) • tzfProj v f := by rfl

/-- Matrix-level TZF transmit beamformer $\mathbf{w}_{t,i}^{\mathrm{ZF}} =
\frac{\mathbf{B} \mathbf{f}_{2,i}^*}{\|\mathbf{B} \mathbf{f}_{2,i}^*\|}$ constructed directly
from the $N_R \times N_T$ self-interference matrix $\mathbf{H}_{RR}$, source-to-relay channel
$\mathbf{h}_R$, and relay-to-far-user channel $\mathbf{f}_{2,i}$. -/
noncomputable def tzfBeamformerOfMatrix {N_R N_T : ℕ}
    (H_RR : Matrix (Fin N_R) (Fin N_T) ℂ) (h_R : EuclideanSpace ℂ (Fin N_R))
    (f₂ : EuclideanSpace ℂ (Fin N_T)) : EuclideanSpace ℂ (Fin N_T) :=
  tzfBeamformer (effectiveSIChannel H_RR h_R) (WithLp.toLp 2 (star f₂.ofLp))

theorem tzfBeamformerOfMatrix_def {N_R N_T : ℕ}
    (H_RR : Matrix (Fin N_R) (Fin N_T) ℂ) (h_R : EuclideanSpace ℂ (Fin N_R))
    (f₂ : EuclideanSpace ℂ (Fin N_T)) :
    tzfBeamformerOfMatrix H_RR h_R f₂ =
      tzfBeamformer (effectiveSIChannel H_RR h_R) (WithLp.toLp 2 (star f₂.ofLp)) := by rfl

/-- Explicit matrix formula $\mathbf{w}_{t,i}^{\mathrm{ZF}} = \frac{\mathbf{B} \mathbf{f}_{2,i}^*}
{\|\mathbf{B} \mathbf{f}_{2,i}^*\|}$ in terms of `tzfProjMatrix`. -/
theorem tzfBeamformerOfMatrix_eq_matrix {N_R N_T : ℕ}
    (H_RR : Matrix (Fin N_R) (Fin N_T) ℂ) (h_R : EuclideanSpace ℂ (Fin N_R))
    (f₂ : EuclideanSpace ℂ (Fin N_T)) :
    tzfBeamformerOfMatrix H_RR h_R f₂ =
      ((‖WithLp.toLp 2 (tzfProjMatrix H_RR h_R *ᵥ star f₂.ofLp)‖ : ℂ)⁻¹) •
        WithLp.toLp 2 (tzfProjMatrix H_RR h_R *ᵥ star f₂.ofLp) := by
  unfold tzfBeamformerOfMatrix tzfBeamformer
  rw [← toLp_tzfProjMatrix_mulVec H_RR h_R (WithLp.toLp 2 (star f₂.ofLp))]

/-- When $\mathbf{B} \mathbf{f} \ne 0$, the TZF transmit beamformer has unit norm. -/
@[simp, grind =]
theorem norm_tzfBeamformer {N_T : ℕ} {v f : EuclideanSpace ℂ (Fin N_T)}
    (hf : tzfProj v f ≠ 0) : ‖tzfBeamformer v f‖ = 1 := by
  unfold tzfBeamformer
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hf)]

/-- The TZF transmit beamformer completely cancels $\langle \mathbf{v},
\mathbf{w}_{t,i}^{\mathrm{ZF}} \rangle = 0$. -/
@[simp, grind =]
theorem inner_tzfBeamformer_zero {N_T : ℕ} (v f : EuclideanSpace ℂ (Fin N_T)) :
    inner ℂ v (tzfBeamformer v f) = 0 := by
  unfold tzfBeamformer; rw [inner_smul_right, inner_tzfProj_left, mul_zero]

/-- Complete matrix self-interference cancellation:
$\mathbf{h}_R^\dagger \mathbf{H}_{RR} \mathbf{w}_{t,i}^{\mathrm{ZF}} = 0$. -/
@[simp, grind =]
theorem inner_hR_H_RR_tzfBeamformerOfMatrix {N_R N_T : ℕ}
    (H_RR : Matrix (Fin N_R) (Fin N_T) ℂ) (h_R : EuclideanSpace ℂ (Fin N_R))
    (f₂ : EuclideanSpace ℂ (Fin N_T)) :
    inner ℂ h_R (WithLp.toLp 2 (H_RR *ᵥ (tzfBeamformerOfMatrix H_RR h_R f₂).ofLp)) = 0 := by
  rw [← inner_effectiveSIChannel_eq]; exact inner_tzfBeamformer_zero _ _

/-- Complete residual self-interference cancellation after MRC receive combining and TZF transmit
beamforming: $(\mathbf{w}_r^{\mathrm{MRC}})^\dagger \mathbf{H}_{RR}
\mathbf{w}_{t,i}^{\mathrm{ZF}} = 0$. -/
@[simp, grind =]
theorem inner_mrcBeamformer_H_RR_tzfBeamformerOfMatrix {N_R N_T : ℕ}
    (H_RR : Matrix (Fin N_R) (Fin N_T) ℂ) (h_R : EuclideanSpace ℂ (Fin N_R))
    (f₂ : EuclideanSpace ℂ (Fin N_T)) :
    inner ℂ (mrcBeamformer h_R)
      (WithLp.toLp 2 (H_RR *ᵥ (tzfBeamformerOfMatrix H_RR h_R f₂).ofLp)) = 0 := by
  unfold mrcBeamformer
  rw [inner_smul_left, inner_hR_H_RR_tzfBeamformerOfMatrix, mul_zero]

/-- Directional response $\langle \mathbf{f}, \mathbf{w}_{t,i}^{\mathrm{ZF}} \rangle =
\|\mathbf{B} \mathbf{f}\|$. -/
@[simp, grind =]
theorem inner_f_tzfBeamformer {N_T : ℕ} (v f : EuclideanSpace ℂ (Fin N_T)) :
    inner ℂ f (tzfBeamformer v f) = (‖tzfProj v f‖ : ℂ) := by
  by_cases hf : tzfProj v f = 0
  · simp [tzfBeamformer, hf]
  · unfold tzfBeamformer
    rw [inner_smul_right, inner_tzfProj_self_eq_norm_sq]
    have hne : (‖tzfProj v f‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hf)
    rw [sq, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- The squared magnitude of the far-user effective channel gain under TZF beamforming equals
$\|\mathbf{B} \mathbf{f}\|^2$. -/
@[grind =]
theorem norm_inner_tzfBeamformer_sq {N_T : ℕ} (v f : EuclideanSpace ℂ (Fin N_T)) :
    ‖inner ℂ f (tzfBeamformer v f)‖ ^ 2 = ‖tzfProj v f‖ ^ 2 := by
  rw [inner_f_tzfBeamformer, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]

/-- Global optimality of the TZF beamformer in vector form. -/
theorem tzfBeamformer_is_optimal {N_T : ℕ}
    (v f w : EuclideanSpace ℂ (Fin N_T)) (hw_norm : ‖w‖ = 1) (hw_zf : inner ℂ v w = 0) :
    ‖inner ℂ f w‖ ^ 2 ≤ ‖inner ℂ f (tzfBeamformer v f)‖ ^ 2 := by
  rw [norm_inner_tzfBeamformer_sq]
  have hproj : inner ℂ f w = inner ℂ (tzfProj v f) w := by
    rw [inner_tzfProj_symm, tzfProj_eq_self_of_ortho hw_zf]
  rw [hproj]
  have hcs : ‖inner ℂ (tzfProj v f) w‖ ≤ ‖tzfProj v f‖ * ‖w‖ := norm_inner_le_norm (tzfProj v f) w
  rw [hw_norm, mul_one] at hcs; exact pow_le_pow_left₀ (norm_nonneg _) hcs 2

/-- Global optimality of the matrix-level TZF beamformer `tzfBeamformerOfMatrix` for the
constrained optimization problem: among all unit-norm transmit vectors $\mathbf{w} \in
\mathbb{C}^{N_T}$ satisfying $\mathbf{h}_R^\dagger \mathbf{H}_{RR} \mathbf{w} = 0$,
`tzfBeamformerOfMatrix H_RR h_R f₂` maximizes $|\mathbf{f}_{2,i}^T \mathbf{w}|^2$. -/
theorem tzfBeamformerOfMatrix_is_optimal {N_R N_T : ℕ}
    (H_RR : Matrix (Fin N_R) (Fin N_T) ℂ) (h_R : EuclideanSpace ℂ (Fin N_R))
    (f₂ w : EuclideanSpace ℂ (Fin N_T)) (hw_norm : ‖w‖ = 1)
    (hw_zf : inner ℂ h_R (WithLp.toLp 2 (H_RR *ᵥ w.ofLp)) = 0) :
    ‖f₂.ofLp ⬝ᵥ w.ofLp‖ ^ 2 ≤ ‖f₂.ofLp ⬝ᵥ (tzfBeamformerOfMatrix H_RR h_R f₂).ofLp‖ ^ 2 := by
  rw [dotProduct_eq_inner_star, dotProduct_eq_inner_star]
  have hv : inner ℂ (effectiveSIChannel H_RR h_R) w = 0 := by
    rw [inner_effectiveSIChannel_eq]; exact hw_zf
  exact tzfBeamformer_is_optimal (effectiveSIChannel H_RR h_R)
    (WithLp.toLp 2 (star f₂.ofLp)) w hw_norm hv

/-- Substituting the MRC receive beamformer $\mathbf{w}_r^{\mathrm{MRC}}$ and vector TZF transmit
beamformer $\mathbf{w}_{t,i}^{\mathrm{ZF}}$ into `relaySINR` eliminates self-interference. -/
theorem relaySINR_mrc_tzf {N_R N_T : ℕ} (ρ_s ρ_r a₁ a₂ R₁ α : ℝ)
    (h_R : EuclideanSpace ℂ (Fin N_R)) (v f : EuclideanSpace ℂ (Fin N_T)) :
    relaySINR ρ_s ρ_r a₁ a₂ R₁ α (‖inner ℂ (mrcBeamformer h_R) h_R‖ ^ 2)
        (‖inner ℂ v (tzfBeamformer v f)‖ ^ 2) =
      (a₂ * (ρ_s * R₁ ^ (-α) * ‖h_R‖ ^ 2)) /
        (a₁ * (ρ_s * R₁ ^ (-α) * ‖h_R‖ ^ 2) + 1) := by
  unfold relaySINR; rw [norm_inner_mrcBeamformer_sq, inner_tzfBeamformer_zero, norm_zero]; ring

/-- Substituting the MRC receive beamformer $\mathbf{w}_r^{\mathrm{MRC}}$ and matrix TZF transmit
beamformer $\mathbf{w}_{t,i}^{\mathrm{ZF}}$ with self-interference matrix $\mathbf{H}_{RR}$ into
`relaySINR` eliminates the residual self-interference term and reduces $\gamma_R$ to
$\frac{a_2 Y_2}{a_1 Y_2 + 1}$ where $Y_2 = \rho_s R_1^{-\alpha} \|\mathbf{h}_R\|^2$. -/
theorem relaySINR_mrc_tzf_matrix {N_R N_T : ℕ} (ρ_s ρ_r a₁ a₂ R₁ α : ℝ)
    (H_RR : Matrix (Fin N_R) (Fin N_T) ℂ) (h_R : EuclideanSpace ℂ (Fin N_R))
    (f₂ : EuclideanSpace ℂ (Fin N_T)) :
    relaySINR ρ_s ρ_r a₁ a₂ R₁ α (‖inner ℂ (mrcBeamformer h_R) h_R‖ ^ 2)
        (‖inner ℂ (mrcBeamformer h_R)
          (WithLp.toLp 2 (H_RR *ᵥ (tzfBeamformerOfMatrix H_RR h_R f₂).ofLp))‖ ^ 2) =
      (a₂ * (ρ_s * R₁ ^ (-α) * ‖h_R‖ ^ 2)) /
        (a₁ * (ρ_s * R₁ ^ (-α) * ‖h_R‖ ^ 2) + 1) := by
  unfold relaySINR
  rw [norm_inner_mrcBeamformer_sq, inner_mrcBeamformer_H_RR_tzfBeamformerOfMatrix, norm_zero]
  ring

/-- Feasibility of transmit zero-forcing for multiple transmit antennas ($N_T > 1$): for any
effective self-interference vector $\mathbf{v} \in \mathbb{C}^{N_T}$, there exists a unit-norm
transmit vector $\mathbf{w} \in \mathbb{C}^{N_T}$ satisfying $\langle \mathbf{v}, \mathbf{w}
\rangle = 0$. -/
theorem exists_unit_ortho_of_one_lt {N_T : ℕ} (hNT : 1 < N_T)
    (v : EuclideanSpace ℂ (Fin N_T)) :
    ∃ w : EuclideanSpace ℂ (Fin N_T), ‖w‖ = 1 ∧ inner ℂ v w = 0 := by
  let S : Submodule ℂ (EuclideanSpace ℂ (Fin N_T)) := Submodule.span ℂ {v}
  have hdim_le : Module.finrank ℂ S ≤ 1 := by
    have h1 := finrank_span_le_card (R := ℂ) ({v} : Set (EuclideanSpace ℂ (Fin N_T)))
    simpa [S] using h1
  have hdim_tot : Module.finrank ℂ (EuclideanSpace ℂ (Fin N_T)) = N_T :=
    finrank_euclideanSpace_fin
  have hsum : Module.finrank ℂ S + Module.finrank ℂ Sᗮ =
      Module.finrank ℂ (EuclideanSpace ℂ (Fin N_T)) :=
    Submodule.finrank_add_finrank_orthogonal S
  have horth_pos : 0 < Module.finrank ℂ Sᗮ := by omega
  have hne_bot : Sᗮ ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot ℂ (EuclideanSpace ℂ (Fin N_T))] at horth_pos
    exact lt_irrefl 0 horth_pos
  obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  refine ⟨((‖u‖ : ℂ)⁻¹) • u, ?_, ?_⟩
  · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu_ne)]
  · rw [inner_smul_right]
    have hv_mem : v ∈ S := Submodule.subset_span (Set.mem_singleton v)
    have hzero : inner ℂ v u = 0 := (Submodule.mem_orthogonal S u).mp hu_mem v hv_mem
    rw [hzero, mul_zero]

end Papers.arxiv_1708_03919
