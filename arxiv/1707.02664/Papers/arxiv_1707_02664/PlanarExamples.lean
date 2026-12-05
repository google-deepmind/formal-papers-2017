module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anderson L. A. de Araujo, Abílio Lemos,
   Alexandre M. Alves, "Conditions to the existence of center in planar systems and center for
   Abel equations", arXiv:1707.02664 (v1), https://arxiv.org/abs/1707.02664. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1707_02664.PlanarCenter

import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.ODE.Gronwall

/-!
# Vanishing-Mean Focus Criterion, Planar Examples, and Center–Focus Benchmarks

This module formalizes under standard Lean axioms the mutual exclusion between planar centers and
foci at the origin, the vanishing-mean necessary condition and spiral-focus criterion for
homogeneous perturbations of the linear center, and the explicit polynomial families, converse
counterexamples, and benchmark systems studied by de Araujo, Lemos, and Alves.

## Main declarations

* `Papers.arxiv_1707_02664.not_isClosedPlanarOrbit_const`,
  `Papers.arxiv_1707_02664.not_isClosedPlanarOrbit_const_equilibrium`,
  `Papers.arxiv_1707_02664.not_hasPlanarCenterAtOrigin_zero_field`,
  `Papers.arxiv_1707_02664.not_hasPlanarCenterAtOrigin_of_hasPlanarFocusAtOrigin`:
  non-degeneracy benchmarks ruling out constant curves and stationary vector fields as closed
  orbits or centers, together with mutual exclusion between `HasPlanarFocusAtOrigin` and
  `HasPlanarCenterAtOrigin`.
* `Papers.arxiv_1707_02664.integral_polarA_eq_zero_of_hasAbelCenterIcc`,
  `Papers.arxiv_1707_02664.hasPlanarFocusAtOrigin_of_integral_polarA_ne_zero`,
  `Papers.arxiv_1707_02664.not_hasPlanarCenterAtOrigin_of_integral_polarA_ne_zero`,
  `Papers.arxiv_1707_02664.integral_polarA_eq_zero_of_hasPlanarCenterAtOrigin`:
  vanishing of $\int_0^{2\pi} A(\theta)\, d\theta$ for Cherkas Abel centers and planar centers, and
  existence of a stable or unstable spiral focus at $(0, 0)$ whenever
  $\int_0^{2\pi} A(\theta)\, d\theta \neq 0$ ($n \ge 2$).
* `Papers.arxiv_1707_02664.hasPlanarCenterAtOrigin_monomial`,
  `Papers.arxiv_1707_02664.hasPlanarCenterAtOrigin_monomial_of_pos_even`,
  `Papers.arxiv_1707_02664.IsPoincareYAxisReversible`,
  `Papers.arxiv_1707_02664.isPoincareYAxisReversible_x_sq_xy`,
  `Papers.arxiv_1707_02664.not_isPoincareYAxisReversible_monomial_of_N2_eq_zero`:
  monomial center family and comparison against Poincaré reversibility across the $y$-axis.
* `Papers.arxiv_1707_02664.hasPlanarCenterAtOrigin_mul_X1_neg_mul_X0`,
  `Papers.arxiv_1707_02664.example1_3_converse_counterexample`:
  center property for systems $(y R, -x R)$ and explicit opposite-parity counterexample showing the
  parity sufficient condition is not necessary.
* `Papers.arxiv_1707_02664.hasPlanarCenterAtOrigin_ex1`,
  `Papers.arxiv_1707_02664.hasPlanarCenterAtOrigin_repairedEx1_and_not_llz`,
  `Papers.arxiv_1707_02664.hasPlanarFocusAtOrigin_cubic_damping`,
  `Papers.arxiv_1707_02664.not_hasPlanarCenterAtOrigin_cubic_damping`:
  center proofs for the cubic examples and intended-domain spiral focus and non-center benchmarks on
  the cubic-damping system $\dot{x} = -y - x^3$, $\dot{y} = x - y^3$.

## Source correspondence

* Section 1.1 (lines 136–146 of `arXiv:1707.02664v1`):
  `not_isClosedPlanarOrbit_const`, `not_isClosedPlanarOrbit_const_equilibrium`,
  `not_hasPlanarCenterAtOrigin_zero_field`,
  `not_hasPlanarCenterAtOrigin_of_hasPlanarFocusAtOrigin`.
* Section 1.2, Example 1.2 (Equation (1.9), lines 235–244):
  `hasPlanarCenterAtOrigin_monomial`, `hasPlanarCenterAtOrigin_monomial_of_pos_even`,
  `IsPoincareYAxisReversible`, `isPoincareYAxisReversible_x_sq_xy`,
  `not_isPoincareYAxisReversible_monomial_of_N2_eq_zero`.
* Section 1.2, Example 1.3 (Equations (1.10)–(1.12), lines 246–269):
  `hasPlanarCenterAtOrigin_mul_X1_neg_mul_X0`, `example1_3_converse_counterexample`.
* Section 1.2, Example 1.4 (Equations (1.13)–(1.14), lines 271–298):
  `hasPlanarCenterAtOrigin_ex1`, `hasPlanarCenterAtOrigin_repairedEx1_and_not_llz`.
* Section 1.2, Remark 1.5 (lines 300–303):
  `integral_polarA_eq_zero_of_hasAbelCenterIcc`,
  `hasPlanarFocusAtOrigin_of_integral_polarA_ne_zero`,
  `not_hasPlanarCenterAtOrigin_of_integral_polarA_ne_zero`,
  `integral_polarA_eq_zero_of_hasPlanarCenterAtOrigin`,
  `hasPlanarFocusAtOrigin_cubic_damping`, `not_hasPlanarCenterAtOrigin_cubic_damping`.

## Formalization notes

* Example 1.2 and Remark 1.5 are formalized under the nonlinear degree hypothesis $n \ge 2$; in
  Example 1.2, non-reversibility at $N_2 = 0$ is formalized for $y$-axis Poincaré reversibility
  (`IsPoincareYAxisReversible`) under $b \neq 0$ (while $x$-axis reversibility holds
  unconditionally).
* In Example 1.4 (`arXiv:1707.02664v1`, lines 281–298), the cubic system with
  $P(x, y) = 2 x^2 y$ and $Q(x, y) = x y^2$ satisfies `HasPlanarCenterAtOrigin ex1P ex1Q`
  (`hasPlanarCenterAtOrigin_ex1`), but its Cherkas Wronskian satisfies
  $f'(\theta) g(\theta) - f(\theta) g'(\theta) = \frac{2}{9} g(\theta)^3$ identically
  (`example1_4_satisfies_llz_condition` in `PlanarSystem`). Replacing the coefficient $2$ by $3$,
  namely $P(x, y) = 3 x^2 y$ and $Q(x, y) = x y^2$ (`repairedEx1P`, `repairedEx1Q`), retains a
  center at the origin while violating $f' g - f g' = a g^3$ for every $a \in \mathbb{R}$
  (`hasPlanarCenterAtOrigin_repairedEx1_and_not_llz`).
* See `README.md` (`## Formalization Notes`) for full details.
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_1707_02664

/-! ### 1. Orbit and Center Negative Benchmarks and Focus–Center Mutual Exclusion -/

/-- Local Lipschitz property of `planarSystemField P Q` on any bounded subset of
$\mathbb{R} \times \mathbb{R}$. -/
private lemma exists_lipschitzOnWith_planarSystemField (P Q : MvPolynomial (Fin 2) ℝ)
    {s : Set (ℝ × ℝ)} (hs : Bornology.IsBounded s) :
    ∃ K : NNReal, LipschitzOnWith K (planarSystemField P Q) s := by
  obtain ⟨KP, hKP⟩ := exists_lipschitzOnWith_planarEval P hs
  obtain ⟨KQ, hKQ⟩ := exists_lipschitzOnWith_planarEval Q hs
  refine ⟨1 + max KP KQ, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rw [lipschitzOnWith_iff_norm_sub_le] at hKP hKQ
  rw [dist_eq_norm, Prod.norm_def]
  simp only [Prod.fst_sub, Prod.snd_sub, planarSystemField_fst, planarSystemField_snd]
  refine max_le ?_ ?_
  · have hsub1 : (-x.2 + planarEval P x) - (-y.2 + planarEval P y) =
        -(x.2 - y.2) + (planarEval P x - planarEval P y) := by ring
    calc ‖(-x.2 + planarEval P x) - (-y.2 + planarEval P y)‖
        ≤ ‖-(x.2 - y.2)‖ + ‖planarEval P x - planarEval P y‖ := by
          rw [hsub1]; exact norm_add_le _ _
      _ ≤ ‖x - y‖ + (KP : ℝ) * ‖x - y‖ := by
          rw [norm_neg]; exact add_le_add (norm_snd_le (x - y)) (hKP hx hy)
      _ ≤ ((1 + max KP KQ : NNReal) : ℝ) * ‖x - y‖ := by
          push_cast; nlinarith [le_max_left (KP : ℝ) (KQ : ℝ), norm_nonneg (x - y)]
  · have hsub2 : (x.1 + planarEval Q x) - (y.1 + planarEval Q y) =
        (x.1 - y.1) + (planarEval Q x - planarEval Q y) := by ring
    calc ‖(x.1 + planarEval Q x) - (y.1 + planarEval Q y)‖
        ≤ ‖(x - y).1‖ + ‖planarEval Q x - planarEval Q y‖ := by
          rw [hsub2]; exact norm_add_le _ _
      _ ≤ ‖x - y‖ + (KQ : ℝ) * ‖x - y‖ := add_le_add (norm_fst_le (x - y)) (hKQ hx hy)
      _ ≤ ((1 + max KP KQ : NNReal) : ℝ) * ‖x - y‖ := by
          push_cast; nlinarith [le_max_right (KP : ℝ) (KQ : ℝ), norm_nonneg (x - y)]

/-- Grönwall uniqueness on a compact interval $[a, b]$ for curves solving `planarSystemField P Q`
within $[a, b]$ and agreeing at a point $c \in [a, b]$. -/
private lemma eq_on_Icc_of_hasDerivWithinAt_planarSystemField
    (P Q : MvPolynomial (Fin 2) ℝ) {γ₁ γ₂ : ℝ → ℝ × ℝ} {a b c : ℝ}
    (hc : c ∈ Set.Icc a b)
    (hγ₁ : ∀ s ∈ Set.Icc a b,
      HasDerivWithinAt γ₁ (planarSystemField P Q (γ₁ s)) (Set.Icc a b) s)
    (hγ₂ : ∀ s ∈ Set.Icc a b,
      HasDerivWithinAt γ₂ (planarSystemField P Q (γ₂ s)) (Set.Icc a b) s)
    (heq : γ₁ c = γ₂ c) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    γ₁ t = γ₂ t := by
  have hc₁ : ContinuousOn γ₁ (Set.Icc a b) := fun s hs ↦ (hγ₁ s hs).continuousWithinAt
  have hc₂ : ContinuousOn γ₂ (Set.Icc a b) := fun s hs ↦ (hγ₂ s hs).continuousWithinAt
  have hbdd : Bornology.IsBounded (γ₁ '' Set.Icc a b ∪ γ₂ '' Set.Icc a b) :=
    (isCompact_Icc.image_of_continuousOn hc₁).isBounded.union
      (isCompact_Icc.image_of_continuousOn hc₂).isBounded
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_planarSystemField P Q hbdd
  rw [lipschitzOnWith_iff_norm_sub_le] at hK
  exact sub_eq_zero.mp <| TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc
    (f := fun s ↦ γ₁ s - γ₂ s)
    (f' := fun s ↦ planarSystemField P Q (γ₁ s) - planarSystemField P Q (γ₂ s))
    (K := K) (a := a) (b := b) (c := c)
    (fun s hs ↦ (hγ₁ s hs).sub (hγ₂ s hs))
    (fun s hs ↦ hK (Set.mem_union_left _ ⟨s, hs, rfl⟩) (Set.mem_union_right _ ⟨s, hs, rfl⟩))
    hc (sub_eq_zero.mpr heq) t ht

/-- A constant map $t \mapsto z_0$ is never a closed planar orbit surrounding the origin. -/
theorem not_isClosedPlanarOrbit_const (P Q : MvPolynomial (Fin 2) ℝ) (z₀ : ℝ × ℝ) :
    ¬ IsClosedPlanarOrbit P Q (fun _ ↦ z₀) := by
  intro h
  obtain ⟨_, ⟨_, ht⟩, _⟩ := isClosedPlanarOrbit_iff.mp h
  exact ht rfl

/-- Non-origin equilibrium benchmark: for $\dot{x} = -y + y^2$, $\dot{y} = x - x y$, the stationary
curve $t \mapsto (0, 1)$ is a global trajectory avoiding $(0, 0)$ at all times, yet is not a closed
planar orbit surrounding $(0, 0)$. -/
theorem not_isClosedPlanarOrbit_const_equilibrium :
    IsPlanarTrajectory (MvPolynomial.X 1 ^ 2) (-MvPolynomial.X 0 * MvPolynomial.X 1)
      (fun _ ↦ (0, 1)) ∧
    (∀ t : ℝ, (fun _ : ℝ ↦ ((0 : ℝ), (1 : ℝ))) t ≠ (0, 0)) ∧
    ¬ IsClosedPlanarOrbit (MvPolynomial.X 1 ^ 2) (-MvPolynomial.X 0 * MvPolynomial.X 1)
      (fun _ ↦ (0, 1)) := by
  refine ⟨isPlanarTrajectory_iff.mpr fun t ↦ ?_, fun _ h ↦ ?_,
    not_isClosedPlanarOrbit_const _ _ _⟩
  · have hfield : planarSystemField (MvPolynomial.X 1 ^ 2) (-MvPolynomial.X 0 * MvPolynomial.X 1)
        (0, 1) = (0, 0) := by
      ext <;> simp
    rw [hfield]
    exact hasDerivAt_const t ((0 : ℝ), (1 : ℝ))
  · exact one_ne_zero (congrArg Prod.snd h)

/-- Stationary-field benchmark: when $P(x, y) = y$ and $Q(x, y) = -x$, the perturbed vector field
vanishes identically on $\mathbb{R}^2$, so every trajectory is constant and the system does not
have a center at the origin. -/
theorem not_hasPlanarCenterAtOrigin_zero_field :
    ¬ HasPlanarCenterAtOrigin (MvPolynomial.X 1) (-MvPolynomial.X 0) := by
  intro hcen
  obtain ⟨δ, hδ, horb⟩ := (hasPlanarCenterAtOrigin_iff.mp hcen).2 1 zero_lt_one
  let z₀ : ℝ × ℝ := (δ / 2, 0)
  have hz₀ : z₀ ≠ (0, 0) := fun h ↦ (half_pos hδ).ne' (congrArg Prod.fst h)
  have hz₀_norm : z₀.1 ^ 2 + z₀.2 ^ 2 < δ ^ 2 := by dsimp [z₀]; nlinarith
  obtain ⟨γ, hγ_orb, hγ_0, _⟩ := horb z₀ hz₀ hz₀_norm
  have hγ_traj : IsPlanarTrajectory (MvPolynomial.X 1) (-MvPolynomial.X 0) γ :=
    (isClosedPlanarOrbit_iff.mp hγ_orb).1
  have hconst_traj : IsPlanarTrajectory (MvPolynomial.X 1) (-MvPolynomial.X 0) (fun _ ↦ z₀) := by
    rw [isPlanarTrajectory_iff]
    intro t
    have hzero : planarSystemField (MvPolynomial.X 1) (-MvPolynomial.X 0) z₀ = (0, 0) := by
      ext <;> simp
    rw [hzero]
    exact hasDerivAt_const t z₀
  have heq : γ = fun _ ↦ z₀ := eq_of_isPlanarTrajectory_of_eq_at hγ_traj hconst_traj hγ_0
  exact not_isClosedPlanarOrbit_const _ _ z₀ (heq ▸ hγ_orb)

/-- Mutual exclusion of foci and centers: if the planar polynomial system
$\dot{x} = -y + P(x, y)$, $\dot{y} = x + Q(x, y)$ has a focus at the origin, then it cannot have a
center at the origin. -/
theorem not_hasPlanarCenterAtOrigin_of_hasPlanarFocusAtOrigin
    {P Q : MvPolynomial (Fin 2) ℝ} (hfoc : HasPlanarFocusAtOrigin P Q) :
    ¬ HasPlanarCenterAtOrigin P Q := by
  intro hcen
  obtain ⟨_, δ_f, hδ_f, hfoc_cases⟩ := hasPlanarFocusAtOrigin_iff.mp hfoc
  obtain ⟨δ_c, hδ_c, hcen_orb⟩ := (hasPlanarCenterAtOrigin_iff.mp hcen).2 1 zero_lt_one
  let r₀ : ℝ := min (δ_f / 2) (δ_c / 2)
  have hr₀_pos : 0 < r₀ := by positivity
  let z₀ : ℝ × ℝ := (r₀, 0)
  have hz₀ : z₀ ≠ (0, 0) := fun h ↦ hr₀_pos.ne' (congrArg Prod.fst h)
  have hz₀_f : z₀.1 ^ 2 + z₀.2 ^ 2 < δ_f ^ 2 := by
    have hr : r₀ < δ_f := (min_le_left _ _).trans_lt (by linarith)
    dsimp [z₀]; nlinarith
  have hz₀_c : z₀.1 ^ 2 + z₀.2 ^ 2 < δ_c ^ 2 := by
    have hr : r₀ < δ_c := (min_le_right _ _).trans_lt (by linarith)
    dsimp [z₀]; nlinarith
  obtain ⟨γ_c, hγ_c_orb, hγ_c_0, _⟩ := hcen_orb z₀ hz₀ hz₀_c
  obtain ⟨hγ_c_traj, _, T, hT_pos, hγ_c_per, _⟩ := isClosedPlanarOrbit_iff.mp hγ_c_orb
  have hr_eq_of_polar : ∀ {rv θ : ℝ}, 0 < rv →
      (rv * Real.cos θ, rv * Real.sin θ) = z₀ → rv = r₀ := by
    intro rv θ hrv hp
    have h1 : rv * Real.cos θ = r₀ := congrArg Prod.fst hp
    have h2 : rv * Real.sin θ = 0 := congrArg Prod.snd hp
    have hsq : rv ^ 2 = r₀ ^ 2 := by
      calc rv ^ 2 = rv ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by
            rw [Real.sin_sq_add_cos_sq, mul_one]
        _ = (rv * Real.cos θ) ^ 2 + (rv * Real.sin θ) ^ 2 := by ring
        _ = r₀ ^ 2 := by rw [h1, h2]; ring
    exact (sq_eq_sq₀ hrv.le hr₀_pos.le).mp hsq
  have hmul_top : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) * T) Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_mul_const hT_pos tendsto_natCast_atTop_atTop
  rcases hfoc_cases with hpos | hneg
  · obtain ⟨γ_f, r, Θ, _, _, hγ_f_d, hγ_f_0, hpolar, hr_lim, _⟩ := hpos z₀ hz₀ hz₀_f
    have hr_const : (fun m : ℕ ↦ r ((m : ℝ) * T)) = fun _ ↦ r₀ := by
      ext m
      let tm : ℝ := (m : ℝ) * T
      have htm : 0 ≤ tm := by positivity
      have hγ_eq : γ_f tm = γ_c tm :=
        eq_on_Icc_of_hasDerivWithinAt_planarSystemField P Q ⟨le_rfl, htm⟩
          (fun s hs ↦ (hγ_f_d s hs.1).mono fun _ hu ↦ hu.1)
          (fun s _ ↦ ((isPlanarTrajectory_iff.mp hγ_c_traj) s).hasDerivWithinAt)
          (hγ_f_0.trans hγ_c_0.symm) ⟨htm, le_rfl⟩
      have hγ_c_tm : γ_c tm = z₀ := by simpa [tm, hγ_c_0] using hγ_c_per.nat_mul m 0
      exact hr_eq_of_polar (hpolar tm htm).1 ((hpolar tm htm).2.symm.trans (hγ_eq.trans hγ_c_tm))
    have hlim0 : Filter.Tendsto (fun m : ℕ ↦ r ((m : ℝ) * T)) Filter.atTop (nhds 0) :=
      hr_lim.comp hmul_top
    rw [hr_const] at hlim0
    exact hr₀_pos.ne' (tendsto_nhds_unique tendsto_const_nhds hlim0)
  · obtain ⟨γ_f, r, Θ, _, _, hγ_f_d, hγ_f_0, hpolar, hr_lim, _⟩ := hneg z₀ hz₀ hz₀_f
    have hr_const : (fun m : ℕ ↦ r (-((m : ℝ) * T))) = fun _ ↦ r₀ := by
      ext m
      let tm : ℝ := -((m : ℝ) * T)
      have htm : tm ≤ 0 := neg_nonpos.mpr (by positivity)
      have hγ_eq : γ_f tm = γ_c tm :=
        eq_on_Icc_of_hasDerivWithinAt_planarSystemField P Q ⟨htm, le_rfl⟩
          (fun s hs ↦ (hγ_f_d s hs.2).mono fun _ hu ↦ hu.2)
          (fun s _ ↦ ((isPlanarTrajectory_iff.mp hγ_c_traj) s).hasDerivWithinAt)
          (hγ_f_0.trans hγ_c_0.symm) ⟨le_rfl, htm⟩
      have hγ_c_tm : γ_c tm = z₀ := by simpa [tm, hγ_c_0, neg_mul] using hγ_c_per.int_mul (-m) 0
      exact hr_eq_of_polar (hpolar tm htm).1 ((hpolar tm htm).2.symm.trans (hγ_eq.trans hγ_c_tm))
    have hlim0 : Filter.Tendsto (fun m : ℕ ↦ r (-((m : ℝ) * T))) Filter.atTop (nhds 0) :=
      hr_lim.comp (Filter.tendsto_neg_atTop_atBot.comp hmul_top)
    rw [hr_const] at hlim0
    exact hr₀_pos.ne' (tendsto_nhds_unique tendsto_const_nhds hlim0)

/-! ### 2. Vanishing-Mean Condition and Spiral Focus Criterion -/

/-- If the Cherkas Abel equation associated with degree-$n$ polynomials $P, Q$ ($n \ge 2$) has a
center at $0$ on $[0, 2\pi]$, then $\int_0^{2\pi} A(\theta)\, d\theta = 0$. -/
theorem integral_polarA_eq_zero_of_hasAbelCenterIcc {n : ℕ} {P Q : MvPolynomial (Fin 2) ℝ}
    (hn : 2 ≤ n) (hcenter : HasAbelCenterIcc (cherkasFIcc n P Q) (cherkasGIcc n P Q)) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), polarA P Q θ = 0 := by
  have hg_zero := ((hasAbelCenterIcc_iff_exists_integral_eq_zero Real.two_pi_pos
      (cherkasFIcc n P Q) (cherkasGIcc n P Q)).mp hcenter).1
  have hcongr : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        Set.IccExtend Real.two_pi_pos.le (cherkasGIcc n P Q) θ) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), cherkasG n P Q θ := by
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [Set.uIcc_of_le Real.two_pi_pos.le] at hθ
    rw [Set.IccExtend_of_mem Real.two_pi_pos.le _ hθ, cherkasGIcc_apply]
  rw [hcongr, integral_cherkasG_two_pi] at hg_zero
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have h2n : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  exact (mul_eq_zero.mp hg_zero).resolve_left hn1

/-- Quantitative Poincaré return step for the Cherkas Abel equation when $\int_0^{2\pi} g < 0$:
for sufficiently small $0 < \rho \le \rho_0$, the unique Abel solution on $[0, 2\pi]$ starting at
$\rho$ stays in $(0, 2\rho]$ and its reciprocal at $2\pi$ increases by at least $(-I_G) / 2$. -/
private lemma abel_return_step_of_integral_neg {n : ℕ} {P Q : MvPolynomial (Fin 2) ℝ}
    {IG δ_uniq ρ₀ : ℝ}
    (hIG_eq : IG = ∫ θ in (0 : ℝ)..(2 * Real.pi), cherkasG n P Q θ)
    (hIG_neg : IG < 0) (hρ₀_uniq : ρ₀ < δ_uniq) (h2ρ₀_lt : 2 * ρ₀ < 1)
    (h4ρ₀_C : 4 * (2 * Real.pi - 0) * (‖cherkasFIcc n P Q‖ + ‖cherkasGIcc n P Q‖) * ρ₀ < 1)
    (hρ₀_IG : 4 * (2 * Real.pi) * (‖cherkasFIcc n P Q‖ + 1) * ρ₀ ≤ -IG)
    (huniq : ∀ ρ : ℝ, |ρ| < δ_uniq →
      ∃! x : C(Set.Icc 0 (2 * Real.pi), ℝ),
        IsAbelSolIcc (cherkasFIcc n P Q) (cherkasGIcc n P Q) x ∧
          x ⟨0, Set.left_mem_Icc.mpr Real.two_pi_pos.le⟩ = ρ)
    (solPos : ℝ → C(Set.Icc 0 (2 * Real.pi), ℝ))
    (hsolPos : ∀ ρ : ℝ, (h : |ρ| < δ_uniq) → solPos ρ = (huniq ρ h).exists.choose)
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ ρ₀) :
    IsAbelSolIcc (cherkasFIcc n P Q) (cherkasGIcc n P Q) (solPos ρ) ∧
      solPos ρ ⟨0, Set.left_mem_Icc.mpr Real.two_pi_pos.le⟩ = ρ ∧
      (∀ θ : Set.Icc 0 (2 * Real.pi), 0 < solPos ρ θ ∧ solPos ρ θ ≤ 2 * ρ) ∧
      0 < solPos ρ ⟨2 * Real.pi, Set.right_mem_Icc.mpr Real.two_pi_pos.le⟩ ∧
      solPos ρ ⟨2 * Real.pi, Set.right_mem_Icc.mpr Real.two_pi_pos.le⟩ < ρ ∧
      ρ⁻¹ + (-IG) / 2 ≤ (solPos ρ ⟨2 * Real.pi, Set.right_mem_Icc.mpr Real.two_pi_pos.le⟩)⁻¹ := by
  let f := cherkasFIcc n P Q
  let g := cherkasGIcc n P Q
  have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
  have hρ_abs : |ρ| = ρ := abs_of_pos hρ_pos
  have hρ_lt : |ρ| < δ_uniq := by rw [hρ_abs]; exact hρ_le.trans_lt hρ₀_uniq
  let x := (huniq ρ hρ_lt).exists.choose
  have hch : IsAbelSolIcc f g x ∧ x ⟨0, Set.left_mem_Icc.mpr h2pi.le⟩ = ρ :=
    (huniq ρ hρ_lt).exists.choose_spec
  rw [hsolPos ρ hρ_lt]
  have hnorm : ‖x‖ ≤ 2 * ρ := by
    have hC_nn : 0 ≤ 4 * (2 * Real.pi - 0) * (‖f‖ + ‖g‖) := by
      have := h2pi; have := norm_nonneg f; have := norm_nonneg g; positivity
    simpa [hρ_abs] using norm_le_two_abs_of_isAbelSolIcc h2pi.le hch.1 hch.2 (by linarith)
      (by rw [hρ_abs]; exact (mul_le_mul_of_nonneg_left hρ_le hC_nn).trans_lt h4ρ₀_C)
  have hIntEq := (isAbelSolIcc_and_init_iff_integral_eq h2pi.le f g x ρ).mp hch
  refine ⟨hch.1, hch.2, fun θ ↦ ?_, ?_⟩
  · obtain ⟨hD_pos, hx_eq⟩ := hIntEq θ
    have hle := (x.norm_coe_le_norm θ).trans hnorm
    rw [Real.norm_eq_abs] at hle
    exact ⟨by rw [hx_eq]; exact div_pos hρ_pos hD_pos, (le_abs_self _).trans hle⟩
  · let t2 : Set.Icc 0 (2 * Real.pi) := ⟨2 * Real.pi, Set.right_mem_Icc.mpr h2pi.le⟩
    obtain ⟨hD_pos, hx_eq⟩ := hIntEq t2
    have hbnd_fx : ∀ s ∈ Set.uIoc 0 (2 * Real.pi),
        ‖Set.IccExtend h2pi.le f s * Set.IccExtend h2pi.le x s‖ ≤ ‖f‖ * (2 * ρ₀) := fun s _ ↦ by
      let p := Set.projIcc 0 (2 * Real.pi) h2pi.le s
      calc ‖f p * x p‖ = ‖f p‖ * ‖x p‖ := norm_mul _ _
        _ ≤ ‖f‖ * (2 * ρ₀) := mul_le_mul (f.norm_coe_le_norm p)
            ((x.norm_coe_le_norm p).trans (hnorm.trans (by linarith)))
            (norm_nonneg _) (norm_nonneg _)
    have hI_fx := intervalIntegral.norm_integral_le_of_norm_le_const hbnd_fx
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos h2pi] at hI_fx
    have hfx_half : |∫ s in (0 : ℝ)..(2 * Real.pi),
        Set.IccExtend h2pi.le f s * Set.IccExtend h2pi.le x s| ≤ -IG / 2 := by
      have h2 : ‖f‖ * (2 * ρ₀) * (2 * Real.pi) ≤ (4 * (2 * Real.pi) * (‖f‖ + 1) * ρ₀) / 2 := by
        nlinarith [h2pi, norm_nonneg f, hρ_pos, hρ_le]
      linarith
    have hg_eq : (∫ s in (0 : ℝ)..(2 * Real.pi), Set.IccExtend h2pi.le g s) = IG := by
      rw [hIG_eq]; refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le h2pi.le] at hs
      rw [Set.IccExtend_of_mem h2pi.le g hs, cherkasGIcc_apply]
    have hadd := intervalIntegral.integral_add
      (((f.continuous.Icc_extend' (h := h2pi.le)).mul
        (x.continuous.Icc_extend' (h := h2pi.le))).intervalIntegrable
        (μ := volume) 0 (2 * Real.pi))
      ((g.continuous.Icc_extend' (h := h2pi.le)).intervalIntegrable (μ := volume) 0 (2 * Real.pi))
    dsimp only [Pi.mul_apply] at hadd
    let J : ℝ := ∫ s in (0 : ℝ)..(2 * Real.pi),
      (Set.IccExtend h2pi.le f s * Set.IccExtend h2pi.le x s + Set.IccExtend h2pi.le g s)
    have hJ_le : J ≤ IG / 2 := by
      change J = _ at hadd
      rw [hadd, hg_eq]; linarith [(abs_le.mp hfx_half).2]
    have hD_gt_one : 1 < abelIntegralDenom h2pi.le f g ρ x t2 := by
      rw [abelIntegralDenom_def]
      linarith [mul_neg_of_pos_of_neg hρ_pos (hJ_le.trans_lt (by linarith))]
    have hinv_eq : (x t2)⁻¹ = ρ⁻¹ - J := by
      rw [hx_eq, inv_div, abelIntegralDenom_def]
      change (1 - ρ * J) / ρ = ρ⁻¹ - J
      field_simp [hρ_pos.ne']
    exact ⟨by rw [hx_eq]; exact div_pos hρ_pos hD_pos,
      by rw [hx_eq]; exact div_lt_self hρ_pos hD_gt_one,
      by rw [hinv_eq]; linarith [hJ_le]⟩

private lemma mem_Icc_two_pi_sub (t : Set.Icc 0 (2 * Real.pi)) :
    2 * Real.pi - (t : ℝ) ∈ Set.Icc 0 (2 * Real.pi) := ⟨by linarith [t.2.2], by linarith [t.2.1]⟩

/-- Existence of a backward Abel solution on $[0, 2\pi]$ terminating at $x(2\pi) = \rho$ for
small $|\rho| < \delta_{\mathrm{rev}}$. -/
private lemma exists_abel_sol_ending_at {n : ℕ} {P Q : MvPolynomial (Fin 2) ℝ} :
    ∃ δ_rev > 0, ∀ ρ : ℝ, |ρ| < δ_rev →
      ∃ x : C(Set.Icc 0 (2 * Real.pi), ℝ),
        IsAbelSolIcc (cherkasFIcc n P Q) (cherkasGIcc n P Q) x ∧
          x ⟨2 * Real.pi, Set.right_mem_Icc.mpr Real.two_pi_pos.le⟩ = ρ := by
  have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
  let f := cherkasFIcc n P Q
  let g := cherkasGIcc n P Q
  let f_rev : C(Set.Icc 0 (2 * Real.pi), ℝ) :=
    ⟨fun s ↦ -cherkasF n P Q (2 * Real.pi - (s : ℝ)),
      ((contDiff_cherkasF n P Q).continuous.comp (continuous_const.sub continuous_subtype_val)).neg⟩
  let g_rev : C(Set.Icc 0 (2 * Real.pi), ℝ) :=
    ⟨fun s ↦ -cherkasG n P Q (2 * Real.pi - (s : ℝ)),
      ((contDiff_cherkasG n P Q).continuous.comp (continuous_const.sub continuous_subtype_val)).neg⟩
  obtain ⟨δ_rev, hδ_rev, hrev⟩ := exists_isAbelSolIcc_of_small_init h2pi.le f_rev g_rev
  refine ⟨δ_rev, hδ_rev, fun ρ hρ ↦ ?_⟩
  obtain ⟨z_neg, hz_neg_sol, hz_neg_init⟩ := hrev ρ hρ
  let x_neg : C(Set.Icc 0 (2 * Real.pi), ℝ) :=
    ⟨fun t ↦ z_neg ⟨2 * Real.pi - (t : ℝ), mem_Icc_two_pi_sub t⟩,
      z_neg.continuous.comp (Continuous.subtype_mk
        (f := fun t : Set.Icc 0 (2 * Real.pi) ↦ 2 * Real.pi - (t : ℝ))
        (continuous_const.sub continuous_subtype_val) mem_Icc_two_pi_sub)⟩
  refine ⟨x_neg, ?_, ?_⟩
  · rw [isAbelSolIcc_iff_hasDerivWithinAt_iccExtend h2pi.le] at hz_neg_sol
    rw [isAbelSolIcc_iff]
    refine ⟨fun t ↦ Set.IccExtend h2pi.le z_neg (2 * Real.pi - t), fun t ↦ ?_, fun t ↦ ?_⟩
    · simp only [x_neg, ContinuousMap.coe_mk]
      exact Set.IccExtend_of_mem h2pi.le z_neg (mem_Icc_two_pi_sub t)
    · let t' : Set.Icc 0 (2 * Real.pi) := ⟨2 * Real.pi - (t : ℝ), mem_Icc_two_pi_sub t⟩
      have hsh : HasDerivWithinAt (fun s : ℝ ↦ 2 * Real.pi - s) (-1) (Set.Icc 0 (2 * Real.pi))
          (t : ℝ) := by
        simpa using ((hasDerivAt_id _).const_sub (2 * Real.pi)).hasDerivWithinAt
      have hm : Set.MapsTo (fun s : ℝ ↦ 2 * Real.pi - s) (Set.Icc 0 (2 * Real.pi))
          (Set.Icc 0 (2 * Real.pi)) := fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have hd := (hz_neg_sol t').scomp (t : ℝ) hsh hm
      have hx_eq : x_neg t = z_neg t' := rfl
      have hsub_t : 2 * Real.pi - (2 * Real.pi - (t : ℝ)) = t := by ring
      have hval : (-1 : ℝ) • (f_rev t' * z_neg t' ^ 3 + g_rev t' * z_neg t' ^ 2) =
          f t * x_neg t ^ 3 + g t * x_neg t ^ 2 := by
        rw [hx_eq]; dsimp only [f_rev, g_rev, f, g, ContinuousMap.coe_mk, t']
        rw [cherkasFIcc_apply, cherkasGIcc_apply, smul_eq_mul, hsub_t]
        ring
      simpa only [Function.comp_def, hval] using hd
  · simpa [x_neg] using hz_neg_init

/-- Forward-time stable spiral focus when $\int_0^{2\pi} A(\theta)\, d\theta < 0$: there exists
$\delta_f > 0$ such that every nonzero initial state inside the open disk of radius $\delta_f$
lies on a trajectory on $[0, \infty)$ spiraling to $(0, 0)$ with unbounded polar angle as
$t \to +\infty$. -/
private lemma hasPlanarFocusAtOrigin_left_of_integral_polarA_lt_zero
    {n : ℕ} {P Q : MvPolynomial (Fin 2) ℝ} (hn : 2 ≤ n)
    (hP : P.IsHomogeneous n) (hQ : Q.IsHomogeneous n)
    (hIA : ∫ θ in (0 : ℝ)..(2 * Real.pi), polarA P Q θ < 0) :
    ∃ δ > 0, ∀ z₀ : ℝ × ℝ, z₀ ≠ (0, 0) → z₀.1 ^ 2 + z₀.2 ^ 2 < δ ^ 2 →
      ∃ γ : ℝ → ℝ × ℝ, ∃ r Θ : ℝ → ℝ,
        Continuous r ∧ Continuous Θ ∧
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt γ (planarSystemField P Q (γ t)) (Set.Ici 0) t) ∧
        γ 0 = z₀ ∧
        (∀ t ∈ Set.Ici (0 : ℝ),
          0 < r t ∧ γ t = (r t * Real.cos (Θ t), r t * Real.sin (Θ t))) ∧
        Filter.Tendsto r Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun t ↦ |Θ t|) Filter.atTop Filter.atTop := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have h2n : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  let IG : ℝ := ∫ θ in (0 : ℝ)..(2 * Real.pi), cherkasG n P Q θ
  have hIG_neg : IG < 0 := by
    dsimp [IG]; rw [integral_cherkasG_two_pi]; exact mul_neg_of_pos_of_neg hn1_pos hIA
  let f := cherkasFIcc n P Q
  let g := cherkasGIcc n P Q
  have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
  obtain ⟨δ_uniq, hδ_uniq, huniq⟩ := existsUnique_isAbelSolIcc_of_small_init h2pi.le f g
  obtain ⟨δ_rev, hδ_rev, hrev⟩ := exists_abel_sol_ending_at (n := n) (P := P) (Q := Q)
  obtain ⟨M_B, hMB_pos, hMB_bnd⟩ :=
    exists_pos_bound_of_continuous_periodic (contDiff_polarB P Q).continuous (periodic_polarB P Q)
  let C_bnd : ℝ := 4 * (2 * Real.pi) * (‖f‖ + ‖g‖ + 1)
  let C_int : ℝ := 4 * (2 * Real.pi) * (‖f‖ + 1)
  have hC_bnd : 0 < C_bnd := by positivity
  have hC_int : 0 < C_int := by positivity
  let ρ₀ : ℝ := min (δ_uniq / 2) (min (δ_rev / 2)
      (min (1 / 4) (min (1 / (2 * C_bnd)) (min (1 / (8 * M_B)) (-IG / C_int)))))
  have hρ₀_pos : 0 < ρ₀ := by
    have hneg_pos : 0 < -IG := neg_pos.mpr hIG_neg
    positivity
  have hρ₀_uniq : ρ₀ < δ_uniq := (min_le_left _ _).trans_lt (by linarith)
  have hρ₀_rev : ρ₀ < δ_rev :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hρ₀_quarter : ρ₀ ≤ 1 / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h4ρ₀_C : 4 * (2 * Real.pi - 0) * (‖f‖ + ‖g‖) * ρ₀ < 1 := by
    have hle : ρ₀ ≤ 1 / (2 * C_bnd) := (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
    have hm : C_bnd * ρ₀ ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left hle hC_bnd.le).trans_eq (by field_simp [hC_bnd.ne'])
    dsimp [C_bnd] at hm; have := h2pi; have := norm_nonneg f; have := norm_nonneg g; nlinarith
  have hMB_prod : M_B * (2 * ρ₀) < 1 / 2 := by
    have hle : ρ₀ ≤ 1 / (8 * M_B) := (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    have hm : M_B * ρ₀ ≤ 1 / 8 :=
      (mul_le_mul_of_nonneg_left hle hMB_pos.le).trans_eq (by field_simp [hMB_pos.ne'])
    linarith
  have hρ₀_IG_mul : C_int * ρ₀ ≤ -IG := by
    have hle : ρ₀ ≤ -IG / C_int := (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    exact (mul_le_mul_of_nonneg_left hle hC_int.le).trans_eq (mul_div_cancel₀ _ hC_int.ne')
  let δ_f : ℝ := min 1 (min (1 / (2 * M_B)) (ρ₀ / 4))
  have hδ_f : 0 < δ_f := by positivity
  refine ⟨δ_f, hδ_f, fun z₀ hz₀ hz₀_norm ↦ ?_⟩
  obtain ⟨r₀, hr₀_pos, θ₀, hθ₀_mem, hr₀_def, hz₀_polar⟩ := exists_polar_Icc_of_ne_zero hz₀
  have hr₀_lt : r₀ < δ_f := by rw [hr₀_def]; exact (Real.sqrt_lt' hδ_f).mpr hz₀_norm
  obtain ⟨hD₀_gt, hγ_init_pos, hγ_init_le⟩ :=
    polar_init_gamma_bound hn hMB_pos (hMB_bnd θ₀) hr₀_pos
      (hr₀_lt.trans_le (min_le_left _ _))
      (hr₀_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hr₀_ρ : r₀ < ρ₀ / 4 := hr₀_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let γ_init : ℝ := r₀ ^ (n - 1) / (1 + polarB P Q θ₀ * r₀ ^ (n - 1))
  obtain ⟨ρ_start, hρ_start_mem, γ₀, hγ₀_sol, hγ₀_init, hγ₀_θ₀, _⟩ :=
    exists_isAbelSolIcc_hitting_at hρ₀_pos hρ₀_uniq (by linarith) h4ρ₀_C
      (fun ρ hρ ↦ (huniq ρ hρ).exists) hθ₀_mem (by linarith : γ_init < (2 / 3) * ρ₀) hγ_init_pos
  classical
  let solPos : ℝ → C(Set.Icc 0 (2 * Real.pi), ℝ) := fun ρ ↦
    if h : |ρ| < δ_uniq then (huniq ρ h).exists.choose else 0
  let t0 : Set.Icc 0 (2 * Real.pi) := ⟨0, Set.left_mem_Icc.mpr h2pi.le⟩
  let t2 : Set.Icc 0 (2 * Real.pi) := ⟨2 * Real.pi, Set.right_mem_Icc.mpr h2pi.le⟩
  have hstep : ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ → IsAbelSolIcc f g (solPos ρ) ∧
      solPos ρ t0 = ρ ∧
      (∀ θ : Set.Icc 0 (2 * Real.pi), 0 < solPos ρ θ ∧ solPos ρ θ ≤ 2 * ρ) ∧
      0 < solPos ρ t2 ∧ solPos ρ t2 < ρ ∧ ρ⁻¹ + (-IG) / 2 ≤ (solPos ρ t2)⁻¹ := fun ρ hp hl ↦
    abel_return_step_of_integral_neg rfl hIG_neg hρ₀_uniq (by linarith) h4ρ₀_C hρ₀_IG_mul
      huniq solPos (fun _ _ ↦ by dsimp [solPos]; split_ifs; rfl) hp hl
  let ρ_seq : ℕ → ℝ := Nat.rec ρ_start (fun _ ρ_prev ↦ solPos ρ_prev t2)
  have hρ_seq_spec : ∀ m : ℕ, 0 < ρ_seq m ∧ ρ_seq m ≤ ρ₀ ∧
      ρ_start⁻¹ + (m : ℝ) * ((-IG) / 2) ≤ (ρ_seq m)⁻¹ := by
    intro m
    induction m with
    | zero =>
      simp only [ρ_seq, Nat.cast_zero, zero_mul, add_zero]
      exact ⟨hρ_start_mem.1, hρ_start_mem.2, le_rfl⟩
    | succ m ih =>
      obtain ⟨_, _, _, hp, hl, hinv⟩ := hstep (ρ_seq m) ih.1 ih.2.1
      refine ⟨hp, hl.le.trans ih.2.1, ?_⟩
      change ρ_start⁻¹ + ((m + 1 : ℕ) : ℝ) * ((-IG) / 2) ≤ (solPos (ρ_seq m) t2)⁻¹
      push_cast; linarith [ih.2.2]
  obtain ⟨x_neg, hx_neg_sol, hx_neg_end⟩ :=
    hrev ρ_start (by rw [abs_of_pos hρ_start_mem.1]; exact hρ_start_mem.2.trans_lt hρ₀_rev)
  let solZ : ℤ → C(Set.Icc 0 (2 * Real.pi), ℝ) := fun j ↦
    match j with | Int.ofNat m => solPos (ρ_seq m) | Int.negSucc _ => x_neg
  let γ_ray : ℝ → ℝ := glueTwoPi solZ
  have hγ_ray_deriv : ∀ θ : ℝ, 0 ≤ θ →
      HasDerivAt γ_ray (cherkasF n P Q θ * γ_ray θ ^ 3 + cherkasG n P Q θ * γ_ray θ ^ 2) θ := by
    intro θ hθ
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (Int.floor_nonneg.mpr (div_nonneg hθ h2pi.le))
    have hms (k : ℕ) := hstep (ρ_seq k) (hρ_seq_spec k).1 (hρ_seq_spec k).2.1
    refine hasDerivAt_glueTwoPi solZ (by rw [hm]; exact (hms m).1)
      (by rcases m with _ | m
          · rw [hm]; exact hx_neg_sol
          · have hm1 : ⌊θ / (2 * Real.pi)⌋ - 1 = (m : ℤ) := by rw [hm]; omega
            rw [hm1]; exact (hms m).1)
      (by have hm1 : (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) := by omega
          rw [hm, hm1]; exact (hms (m + 1)).2.1.symm)
      (by rcases m with _ | m
          · rw [hm]; exact hx_neg_end.trans (hms 0).2.1.symm
          · have hm1 : ⌊θ / (2 * Real.pi)⌋ - 1 = (m : ℤ) := by rw [hm]; omega
            rw [hm1, hm]; exact (hms (m + 1)).2.1.symm)
  have hγ_ray_bounds : ∀ θ : ℝ, 0 ≤ θ → 0 < γ_ray θ ∧ γ_ray θ ≤ 2 * ρ₀ := by
    intro θ hθ
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (Int.floor_nonneg.mpr (div_nonneg hθ h2pi.le))
    have hms := hstep (ρ_seq m) (hρ_seq_spec m).1 (hρ_seq_spec m).2.1
    change 0 < glueTwoPi solZ θ ∧ glueTwoPi solZ θ ≤ 2 * ρ₀
    rw [glueTwoPi_def, hm]
    obtain ⟨hp, hle⟩ := hms.2.2.1
      (Set.projIcc 0 (2 * Real.pi) h2pi.le (θ - ((m : ℤ) : ℝ) * (2 * Real.pi)))
    exact ⟨hp, hle.trans (by linarith [(hρ_seq_spec m).2.1])⟩
  have hγ_ray_θ₀ : γ_ray θ₀ = γ_init := by
    have hsol0_eq : solPos (ρ_seq 0) = γ₀ :=
      eq_of_isAbelSolIcc_of_eq_at h2pi.le
        (hstep (ρ_seq 0) (hρ_seq_spec 0).1 (hρ_seq_spec 0).2.1).1 hγ₀_sol
        ((hstep (ρ_seq 0) (hρ_seq_spec 0).1 (hρ_seq_spec 0).2.1).2.1.trans hγ₀_init.symm)
    have hmatch0 : solZ 0 t2 = solZ (0 + 1) t0 :=
      (hstep (ρ_seq 1) (hρ_seq_spec 1).1 (hρ_seq_spec 1).2.1).2.1.symm
    have heq := glueTwoPi_eq_on_interval solZ 0 hmatch0 (by simpa using hθ₀_mem)
    change γ_ray θ₀ = Set.IccExtend h2pi.le (solPos (ρ_seq 0)) (θ₀ - (0 : ℤ) * (2 * Real.pi))
      at heq
    rw [hsol0_eq, Int.cast_zero, zero_mul, sub_zero, Set.IccExtend_of_mem h2pi.le γ₀ hθ₀_mem]
      at heq
    exact heq.trans hγ₀_θ₀
  have hγ_ray_lim : Filter.Tendsto γ_ray Filter.atTop (nhds 0) := by
    let U : ℝ → ℝ := fun θ ↦ 2 * (ρ_start⁻¹ + (θ / (2 * Real.pi) - 1) * ((-IG) / 2))⁻¹
    have hU_inner : Filter.Tendsto
        (fun θ : ℝ ↦ ρ_start⁻¹ + (θ / (2 * Real.pi) - 1) * ((-IG) / 2))
        Filter.atTop Filter.atTop := by
      have h1 : Filter.Tendsto (fun θ : ℝ ↦ θ / (2 * Real.pi) - 1) Filter.atTop Filter.atTop :=
        (tendsto_id.atTop_div_const h2pi).atTop_add tendsto_const_nhds
      exact tendsto_const_nhds.add_atTop (h1.atTop_mul_const (by linarith))
    have hU_lim : Filter.Tendsto U Filter.atTop (nhds 0) := by
      simpa [U, mul_zero] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hU_inner)
    refine squeeze_zero' (Filter.eventually_ge_atTop (2 * Real.pi) |>.mono fun θ hθ ↦
      (hγ_ray_bounds θ (by linarith)).1.le)
      (Filter.eventually_ge_atTop (2 * Real.pi) |>.mono fun θ hθ ↦ ?_) hU_lim
    have hθ0 : 0 ≤ θ := by linarith
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (Int.floor_nonneg.mpr (div_nonneg hθ0 h2pi.le))
    have hfl_gt : θ / (2 * Real.pi) - 1 ≤ (m : ℝ) := by
      have hlt := (Int.sub_one_lt_floor (θ / (2 * Real.pi))).le
      rw [hm, Int.cast_natCast] at hlt
      exact hlt
    have hdiv_ge : 0 ≤ θ / (2 * Real.pi) - 1 := by
      have h1 : 1 ≤ θ / (2 * Real.pi) := (le_div_iff₀ h2pi).mpr (by linarith)
      linarith
    have hms := hstep (ρ_seq m) (hρ_seq_spec m).1 (hρ_seq_spec m).2.1
    have hγ_le_2ρm : γ_ray θ ≤ 2 * ρ_seq m := by
      change glueTwoPi solZ θ ≤ 2 * ρ_seq m
      rw [glueTwoPi_def, hm]
      exact (hms.2.2.1
        (Set.projIcc 0 (2 * Real.pi) h2pi.le (θ - ((m : ℤ) : ℝ) * (2 * Real.pi)))).2
    have hdenom_pos : 0 < ρ_start⁻¹ + (θ / (2 * Real.pi) - 1) * ((-IG) / 2) := by
      have hpos_inv : 0 < ρ_start⁻¹ := inv_pos.mpr hρ_start_mem.1
      have hnonneg_mul : 0 ≤ (θ / (2 * Real.pi) - 1) * ((-IG) / 2) :=
        mul_nonneg hdiv_ge (by linarith)
      linarith
    have hdenom_le : ρ_start⁻¹ + (θ / (2 * Real.pi) - 1) * ((-IG) / 2) ≤ (ρ_seq m)⁻¹ := by
      have hm_mul : (θ / (2 * Real.pi) - 1) * ((-IG) / 2) ≤ (m : ℝ) * ((-IG) / 2) :=
        mul_le_mul_of_nonneg_right hfl_gt (by linarith)
      linarith [(hρ_seq_spec m).2.2]
    have hρm_le : ρ_seq m ≤ (ρ_start⁻¹ + (θ / (2 * Real.pi) - 1) * ((-IG) / 2))⁻¹ := by
      simpa only [inv_inv] using inv_anti₀ hdenom_pos hdenom_le
    dsimp only [U]
    linarith [hγ_le_2ρm, hρm_le]
  have hγ_ray_contOn : ContinuousOn γ_ray (Set.Ici 0) :=
    fun θ hθ ↦ (hγ_ray_deriv θ hθ).continuousAt.continuousWithinAt
  let w : ℝ → ℝ := fun φ ↦ 1 - polarB P Q (max φ 0) * γ_ray (max φ 0)
  have hw_cont : Continuous w := continuous_const.sub
    (((contDiff_polarB P Q).continuous.comp (continuous_id.max continuous_const)).mul
      (hγ_ray_contOn.comp_continuous (continuous_id.max continuous_const)
        fun φ ↦ le_max_right φ 0))
  have hw_bounds : ∀ φ : ℝ, 1 / 2 < w φ ∧ w φ < 3 / 2 := fun φ ↦ by
    obtain ⟨hpos, hle⟩ := hγ_ray_bounds (max φ 0) (le_max_right φ 0)
    have hB_bnd : |polarB P Q (max φ 0) * γ_ray (max φ 0)| < 1 / 2 := by
      rw [abs_mul, abs_of_pos hpos]
      exact (mul_le_mul (hMB_bnd (max φ 0)) hle hpos.le hMB_pos.le).trans_lt hMB_prod
    dsimp [w]
    exact ⟨by linarith [(abs_lt.mp hB_bnd).2], by linarith [(abs_lt.mp hB_bnd).1]⟩
  obtain ⟨Θ, hΘ_cont, hΘ_mono, hΘ_0, _, hτΘ, hreg, hc_deriv⟩ :=
    exists_cherkas_lift_on hn hP hQ θ₀ (fun u ↦ 0 ≤ u) hMB_pos hMB_bnd hMB_prod
      hγ_ray_bounds hγ_ray_deriv hw_cont (fun φ ↦ (hw_bounds φ).1)
      (fun φ hφ ↦ by dsimp [w]; rw [max_eq_left hφ])
      (fun Θ' hm h0 t ht ↦ hθ₀_mem.1.trans (h0 ▸ hm.monotone ht))
  have hΘ_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ Θ t :=
    fun t ht ↦ hθ₀_mem.1.trans (hΘ_0 ▸ hΘ_mono.monotone ht)
  let r_ext : ℝ → ℝ := fun t ↦ (cherkasInv n P Q (γ_ray (max (Θ t) 0), max (Θ t) 0)).1
  let γ_ext : ℝ → ℝ × ℝ := fun t ↦ (r_ext t * Real.cos (Θ t), r_ext t * Real.sin (Θ t))
  have hr_ext_cont : Continuous r_ext := by
    have hu_cont : Continuous (fun t ↦ max (Θ t) 0) := hΘ_cont.max continuous_const
    exact continuous_fst.comp <| (contDiffOn_cherkasInv n P Q).continuousOn.comp_continuous
      ((hγ_ray_contOn.comp_continuous hu_cont fun t ↦ le_max_right (Θ t) 0).prodMk hu_cont)
      fun t ↦ (hreg (max (Θ t) 0) (le_max_right (Θ t) 0)).1
  have hr_ext_0 : r_ext 0 = r₀ := by
    have hp₀ : (r₀, θ₀) ∈ polarRegion n P Q := mem_polarRegion_iff.mpr ⟨hr₀_pos, by linarith⟩
    have hmap : cherkasMap n P Q (r₀, θ₀) = (γ_ray θ₀, θ₀) := by
      ext <;> simp [cherkasMap_fst, cherkasMap_snd, hγ_ray_θ₀, γ_init]
    have hinv := congrArg Prod.fst (cherkasInv_cherkasMap hn hp₀)
    dsimp only [r_ext]
    rw [hΘ_0, max_eq_left hθ₀_mem.1, ← hmap, hinv]
  have hΘ_atTop : Filter.Tendsto Θ Filter.atTop Filter.atTop := by
    have hlin : Filter.Tendsto (fun t : ℝ ↦ θ₀ + (2 / 3) * t) Filter.atTop Filter.atTop :=
      tendsto_const_nhds.add_atTop (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2 / 3))
    refine Filter.tendsto_atTop_mono' Filter.atTop
      (Filter.eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ ?_) hlin
    have hθ₀_le : θ₀ ≤ Θ t := hΘ_0 ▸ hΘ_mono.monotone ht
    have hm := intervalIntegral.integral_mono_on hθ₀_le
      (hw_cont.intervalIntegrable (μ := volume) θ₀ (Θ t))
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ (3 / 2 : ℝ)) volume θ₀ (Θ t))
      fun φ _ ↦ (hw_bounds φ).2.le
    rw [hτΘ t, intervalIntegral.integral_const, smul_eq_mul] at hm
    linarith
  have hr_ext_lim : Filter.Tendsto r_ext Filter.atTop (nhds 0) := by
    let q_ray : ℝ → ℝ := fun u ↦ γ_ray u / (1 - polarB P Q u * γ_ray u)
    have hq_lim : Filter.Tendsto q_ray Filter.atTop (nhds 0) := by
      have h2γ : Filter.Tendsto (fun u ↦ 2 * γ_ray u) Filter.atTop (nhds 0) := by
        simpa [mul_zero] using tendsto_const_nhds.mul hγ_ray_lim
      refine squeeze_zero'
        (Filter.eventually_ge_atTop (0 : ℝ) |>.mono fun u hu ↦ ?_)
        (Filter.eventually_ge_atTop (0 : ℝ) |>.mono fun u hu ↦ ?_) h2γ
      · have hpos := (hγ_ray_bounds u hu).1
        have hw_u : 1 / 2 < 1 - polarB P Q u * γ_ray u := by
          simpa [w, max_eq_left hu] using (hw_bounds u).1
        exact (div_pos hpos (by linarith)).le
      · have hpos := (hγ_ray_bounds u hu).1
        have hw_u : 1 / 2 < 1 - polarB P Q u * γ_ray u := by
          simpa [w, max_eq_left hu] using (hw_bounds u).1
        calc γ_ray u / (1 - polarB P Q u * γ_ray u) ≤ γ_ray u / (1 / 2) :=
              div_le_div_of_nonneg_left hpos.le (by norm_num) hw_u.le
          _ = 2 * γ_ray u := by ring
    let p : ℝ := 1 / ((n : ℝ) - 1)
    have hp_pos : 0 < p := one_div_pos.mpr hn1_pos
    have hrpow_lim : Filter.Tendsto (fun u ↦ (q_ray u) ^ p) Filter.atTop (nhds 0) := by
      have hc := (Real.continuous_rpow_const hp_pos.le).tendsto 0
      rw [Real.zero_rpow hp_pos.ne'] at hc
      exact hc.comp hq_lim
    have hmax_top : Filter.Tendsto (fun t ↦ max (Θ t) 0) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono (fun t ↦ le_max_left (Θ t) 0) hΘ_atTop
    simpa only [r_ext, cherkasInv_fst, Function.comp_def, q_ray, p] using hrpow_lim.comp hmax_top
  refine ⟨γ_ext, r_ext, Θ, hr_ext_cont, hΘ_cont, fun t ht ↦ ?_,
    by simp only [γ_ext, hr_ext_0, hΘ_0, hz₀_polar], fun t ht ↦ ?_, hr_ext_lim,
    Filter.tendsto_atTop_mono (fun t ↦ le_abs_self (Θ t)) hΘ_atTop⟩
  · have hraw := (hc_deriv t ht).hasDerivWithinAt (s := Set.Ici 0)
    have heq_on : ∀ s ∈ Set.Ici (0 : ℝ), γ_ext s =
        ((cherkasInv n P Q (γ_ray (Θ s), Θ s)).1 * Real.cos (Θ s),
          (cherkasInv n P Q (γ_ray (Θ s), Θ s)).1 * Real.sin (Θ s)) := by
      intro s hs
      dsimp only [γ_ext, r_ext]
      rw [max_eq_left (hΘ_nonneg s hs)]
    rw [← heq_on t ht] at hraw
    exact hraw.congr heq_on (heq_on t ht)
  · refine ⟨?_, rfl⟩
    dsimp only [r_ext]
    rw [max_eq_left (hΘ_nonneg t ht)]
    exact (hreg (Θ t) (hΘ_nonneg t ht)).2.2

/-- Reflection of a bivariate polynomial across the $x$-axis: $R \mapsto R(x, -y)$. -/
private noncomputable def reflectY (R : MvPolynomial (Fin 2) ℝ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.aeval (![MvPolynomial.X 0, -MvPolynomial.X 1] : Fin 2 → MvPolynomial (Fin 2) ℝ) R

private lemma isHomogeneous_reflectY {n : ℕ} {R : MvPolynomial (Fin 2) ℝ}
    (hR : R.IsHomogeneous n) : (reflectY R).IsHomogeneous n := by
  have hg : ∀ i : Fin 2,
      ((![MvPolynomial.X 0, -MvPolynomial.X 1] : Fin 2 → MvPolynomial (Fin 2) ℝ) i).IsHomogeneous
        1 := fun i ↦ by
    fin_cases i
    · exact MvPolynomial.isHomogeneous_X ℝ 0
    · exact (MvPolynomial.isHomogeneous_X ℝ 1).neg
  simpa only [reflectY, one_mul] using hR.aeval _ hg

private lemma planarEval_reflectY (R : MvPolynomial (Fin 2) ℝ) (z : ℝ × ℝ) :
    planarEval (reflectY R) z = planarEval R (z.1, -z.2) := by
  dsimp only [reflectY]
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, planarEval_add, hp, hq]
  | mul_X p i hp => fin_cases i <;> simp [hp]

private lemma trigEval_reflectY (R : MvPolynomial (Fin 2) ℝ) (θ : ℝ) :
    trigEval (reflectY R) θ = trigEval R (-θ) := by
  rw [trigEval_eq_planarEval, planarEval_reflectY, ← Real.cos_neg θ, ← Real.sin_neg θ,
    ← trigEval_eq_planarEval]

/-- **Non-Vanishing Mean Focus Criterion**: for $n \ge 2$ and homogeneous degree-$n$ polynomials
$P, Q$, if $\int_0^{2\pi} A(\theta)\, d\theta \neq 0$, then the planar polynomial system
$\dot{x} = -y + P(x, y)$, $\dot{y} = x + Q(x, y)$ has a focus at the origin. -/
theorem hasPlanarFocusAtOrigin_of_integral_polarA_ne_zero
    {n : ℕ} {P Q : MvPolynomial (Fin 2) ℝ} (hn : 2 ≤ n)
    (hP : P.IsHomogeneous n) (hQ : Q.IsHomogeneous n)
    (hI : ∫ θ in (0 : ℝ)..(2 * Real.pi), polarA P Q θ ≠ 0) :
    HasPlanarFocusAtOrigin P Q := by
  rw [hasPlanarFocusAtOrigin_iff]
  refine ⟨planarSystemField_zero_of_isHomogeneous (by omega) hP hQ, ?_⟩
  rcases lt_or_gt_of_ne hI with hlt | hgt
  · obtain ⟨δ, hδ, hfoc⟩ := hasPlanarFocusAtOrigin_left_of_integral_polarA_lt_zero hn hP hQ hlt
    exact ⟨δ, hδ, Or.inl hfoc⟩
  · let P' : MvPolynomial (Fin 2) ℝ := -reflectY P
    let Q' : MvPolynomial (Fin 2) ℝ := reflectY Q
    have hP' : P'.IsHomogeneous n := (isHomogeneous_reflectY hP).neg
    have hQ' : Q'.IsHomogeneous n := isHomogeneous_reflectY hQ
    have hA_refl : ∀ θ : ℝ, polarA P' Q' θ = -polarA P Q (-θ) := fun θ ↦ by
      simp only [P', Q', polarA_def, trigEval_neg, trigEval_reflectY, Real.cos_neg, Real.sin_neg]
      ring
    have hint_eq : (∫ θ in (0 : ℝ)..(2 * Real.pi), polarA P' Q' θ) =
        -∫ θ in (0 : ℝ)..(2 * Real.pi), polarA P Q θ := by
      simp_rw [hA_refl, intervalIntegral.integral_neg]
      congr 1
      rw [intervalIntegral.integral_comp_neg (polarA P Q), neg_zero]
      simpa [periodic_polarA P Q _] using intervalIntegral.integral_comp_add_right (polarA P Q)
        (2 * Real.pi) (a := -(2 * Real.pi)) (b := 0)
    obtain ⟨δ, hδ, hfoc'⟩ :=
      hasPlanarFocusAtOrigin_left_of_integral_polarA_lt_zero hn hP' hQ' (by linarith [hint_eq])
    refine ⟨δ, hδ, Or.inr fun z₀ hz₀ hz₀_norm ↦ ?_⟩
    let z₀' : ℝ × ℝ := (z₀.1, -z₀.2)
    have hz₀' : z₀' ≠ (0, 0) := fun h ↦ hz₀ (Prod.ext (by simpa [z₀'] using congrArg Prod.fst h)
      (neg_eq_zero.mp (by simpa [z₀'] using congrArg Prod.snd h)))
    obtain ⟨γ, r, Θ, hr_cont, hΘ_cont, hγ_deriv, hγ_0, hpolar, hr_lim, hΘ_lim⟩ :=
      hfoc' z₀' hz₀' (by simpa [z₀'] using hz₀_norm)
    let γ' : ℝ → ℝ × ℝ := fun t ↦ ((γ (-t)).1, -(γ (-t)).2)
    let r' : ℝ → ℝ := fun t ↦ r (-t)
    let Θ' : ℝ → ℝ := fun t ↦ -Θ (-t)
    refine ⟨γ', r', Θ', hr_cont.comp continuous_neg, (hΘ_cont.comp continuous_neg).neg,
      fun t ht ↦ ?_, by simp [γ', hγ_0, z₀'], fun t ht ↦ ?_,
      hr_lim.comp Filter.tendsto_neg_atBot_atTop, ?_⟩
    · have hnt : -t ∈ Set.Ici (0 : ℝ) := neg_nonneg.mpr ht
      have hneg_d : HasDerivWithinAt (fun s : ℝ ↦ -s) (-1) (Set.Iic 0) t :=
        (hasDerivAt_neg t).hasDerivWithinAt
      have hmaps : Set.MapsTo (fun s : ℝ ↦ -s) (Set.Iic 0) (Set.Ici 0) :=
        fun s hs ↦ neg_nonneg.mpr hs
      have hcomp := (hγ_deriv (-t) hnt).scomp t hneg_d hmaps
      have h1 : HasDerivWithinAt (fun s ↦ (γ (-s)).1)
          (((-1 : ℝ) • planarSystemField P' Q' (γ (-t))).1) (Set.Iic 0) t := hcomp.fst
      have h2_pos : HasDerivWithinAt (fun s ↦ (γ (-s)).2)
          (((-1 : ℝ) • planarSystemField P' Q' (γ (-t))).2) (Set.Iic 0) t := hcomp.snd
      have h2 := h2_pos.fun_neg
      have hv1 : ((-1 : ℝ) • planarSystemField P' Q' (γ (-t))).1 =
          (planarSystemField P Q (γ' t)).1 := by
        simp only [Prod.smul_fst, smul_eq_mul, planarSystemField_fst, P', γ', planarEval_neg,
          planarEval_reflectY, neg_neg]
        ring
      have hv2 : -((-1 : ℝ) • planarSystemField P' Q' (γ (-t))).2 =
          (planarSystemField P Q (γ' t)).2 := by
        simp only [Prod.smul_snd, smul_eq_mul, planarSystemField_snd, Q', γ', planarEval_reflectY]
        ring
      rw [hv1] at h1
      rw [hv2] at h2
      exact h1.prodMk h2
    · obtain ⟨hr_pos, hγ_pol⟩ := hpolar (-t) (neg_nonneg.mpr ht)
      refine ⟨hr_pos, ?_⟩
      dsimp only [γ', r', Θ']
      rw [hγ_pol, Real.cos_neg, Real.sin_neg, mul_neg]
    · have habs : (fun t : ℝ ↦ |Θ' t|) = fun t ↦ |Θ (-t)| := by
        ext t; exact abs_neg (Θ (-t))
      rw [habs]
      exact hΘ_lim.comp Filter.tendsto_neg_atBot_atTop

/-- Contrapositive vanishing-mean exclusion: for $n \ge 2$ and homogeneous degree-$n$ polynomials
$P, Q$, if $\int_0^{2\pi} A(\theta)\, d\theta \neq 0$, then the planar system has no center at the
origin. -/
theorem not_hasPlanarCenterAtOrigin_of_integral_polarA_ne_zero
    {n : ℕ} {P Q : MvPolynomial (Fin 2) ℝ} (hn : 2 ≤ n)
    (hP : P.IsHomogeneous n) (hQ : Q.IsHomogeneous n)
    (hI : ∫ θ in (0 : ℝ)..(2 * Real.pi), polarA P Q θ ≠ 0) :
    ¬ HasPlanarCenterAtOrigin P Q :=
  not_hasPlanarCenterAtOrigin_of_hasPlanarFocusAtOrigin
    (hasPlanarFocusAtOrigin_of_integral_polarA_ne_zero hn hP hQ hI)

/-- **Necessary Integral Condition**: if a homogeneous degree-$n$ planar system ($n \ge 2$) has a
center at the origin, then $\int_0^{2\pi} A(\theta)\, d\theta = 0$. -/
theorem integral_polarA_eq_zero_of_hasPlanarCenterAtOrigin {n : ℕ} {P Q : MvPolynomial (Fin 2) ℝ}
    (hn : 2 ≤ n) (hP : P.IsHomogeneous n) (hQ : Q.IsHomogeneous n)
    (hcenter : HasPlanarCenterAtOrigin P Q) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), polarA P Q θ = 0 := by
  by_contra hI
  exact not_hasPlanarCenterAtOrigin_of_integral_polarA_ne_zero hn hP hQ hI hcenter

/-! ### 3. Monomial Family, Opposite-Parity Counterexample, Cubic Systems, and Focus Benchmarks -/

/-- **Monomial Center Family**: for $N_1 + M_1 = N_2 + M_2 \ge 2$ with $M_1$ odd and $M_2$ even,
the planar system $\dot{x} = -y + a x^{N_1} y^{M_1}$, $\dot{y} = x + b x^{N_2} y^{M_2}$ has a
center at the origin. -/
theorem hasPlanarCenterAtOrigin_monomial (a b : ℝ) {N₁ M₁ N₂ M₂ : ℕ}
    (hdeg : N₁ + M₁ = N₂ + M₂) (hn : 2 ≤ N₁ + M₁) (hM₁ : Odd M₁) (hM₂ : Even M₂) :
    HasPlanarCenterAtOrigin
      (MvPolynomial.C a * MvPolynomial.X 0 ^ N₁ * MvPolynomial.X 1 ^ M₁)
      (MvPolynomial.C b * MvPolynomial.X 0 ^ N₂ * MvPolynomial.X 1 ^ M₂) :=
  hasPlanarCenterAtOrigin_of_odd_even hn
    ((MvPolynomial.isHomogeneous_C_mul_X_pow a (0 : Fin 2) N₁).mul
      (MvPolynomial.isHomogeneous_X_pow (1 : Fin 2) M₁))
    (hdeg ▸ (MvPolynomial.isHomogeneous_C_mul_X_pow b (0 : Fin 2) N₂).mul
      (MvPolynomial.isHomogeneous_X_pow (1 : Fin 2) M₂))
    (odd_trigEval_C_mul_X0_pow_mul_X1_pow a N₁ hM₁)
    (even_trigEval_C_mul_X0_pow_mul_X1_pow b N₂ hM₂)

/-- Variant of the monomial center theorem assuming $0 < M_2$ (which together with `Even M₂`
forces $2 \le N_1 + M_1$). -/
theorem hasPlanarCenterAtOrigin_monomial_of_pos_even (a b : ℝ) {N₁ M₁ N₂ M₂ : ℕ}
    (hdeg : N₁ + M₁ = N₂ + M₂) (hM₁ : Odd M₁) (hM₂ : Even M₂) (hM₂_pos : 0 < M₂) :
    HasPlanarCenterAtOrigin
      (MvPolynomial.C a * MvPolynomial.X 0 ^ N₁ * MvPolynomial.X 1 ^ M₁)
      (MvPolynomial.C b * MvPolynomial.X 0 ^ N₂ * MvPolynomial.X 1 ^ M₂) := by
  obtain ⟨k, rfl⟩ := hM₂
  have hn : 2 ≤ N₁ + M₁ := by omega
  exact hasPlanarCenterAtOrigin_monomial a b hdeg hn hM₁ ⟨k, rfl⟩

/-- Poincaré time-reversibility of $\dot{x} = -y + P(x, y)$, $\dot{y} = x + Q(x, y)$ with respect
to reflection across the $y$-axis $(x, y, t) \mapsto (-x, y, -t)$: $P(-x, y) = P(x, y)$ and
$Q(-x, y) = -Q(x, y)$ for all $x, y \in \mathbb{R}$. -/
def IsPoincareYAxisReversible (P Q : MvPolynomial (Fin 2) ℝ) : Prop :=
  (∀ x y : ℝ, planarEval P (-x, y) = planarEval P (x, y)) ∧
    ∀ x y : ℝ, planarEval Q (-x, y) = -planarEval Q (x, y)

/-- Definitional unfolding of `IsPoincareYAxisReversible`. -/
theorem isPoincareYAxisReversible_def (P Q : MvPolynomial (Fin 2) ℝ) :
    IsPoincareYAxisReversible P Q = ((∀ x y : ℝ, planarEval P (-x, y) = planarEval P (x, y)) ∧
      ∀ x y : ℝ, planarEval Q (-x, y) = -planarEval Q (x, y)) := by rfl

/-- Characterization of `IsPoincareYAxisReversible`. -/
@[simp, grind =]
theorem isPoincareYAxisReversible_iff (P Q : MvPolynomial (Fin 2) ℝ) :
    IsPoincareYAxisReversible P Q ↔ (∀ x y : ℝ, planarEval P (-x, y) = planarEval P (x, y)) ∧
      ∀ x y : ℝ, planarEval Q (-x, y) = -planarEval Q (x, y) := Iff.rfl

/-- Non-degenerate benchmark demonstrating `IsPoincareYAxisReversible` holds on $(x^2, x y)$. -/
theorem isPoincareYAxisReversible_x_sq_xy :
    IsPoincareYAxisReversible (MvPolynomial.X 0 ^ 2) (MvPolynomial.X 0 * MvPolynomial.X 1) := by
  rw [isPoincareYAxisReversible_iff]
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩ <;> simp

/-- When $N_2 = 0$ and $b \neq 0$, the monomial system $\dot{x} = -y + a x^{N_1} y^{M_1}$,
$\dot{y} = x + b y^{M_2}$ is not Poincaré reversible with respect to the $y$-axis. -/
theorem not_isPoincareYAxisReversible_monomial_of_N2_eq_zero
    (a b : ℝ) (N₁ M₁ M₂ : ℕ) (hb : b ≠ 0) :
    ¬ IsPoincareYAxisReversible
      (MvPolynomial.C a * MvPolynomial.X 0 ^ N₁ * MvPolynomial.X 1 ^ M₁)
      (MvPolynomial.C b * MvPolynomial.X 1 ^ M₂) := by
  intro hrev
  have hQ := ((isPoincareYAxisReversible_iff _ _).mp hrev).2 0 1
  simp only [neg_zero, planarEval_mul, planarEval_C, planarEval_pow, planarEval_X_one,
    one_pow, mul_one] at hQ
  exact hb (by linarith)

/-- **Opposite-Parity Center Family**: for $n \ge 2$ and any homogeneous polynomial $R$ of degree
$n - 1$, the planar system with $P(x, y) = y R(x, y)$ and $Q(x, y) = -x R(x, y)$ has a center at
the origin. -/
theorem hasPlanarCenterAtOrigin_mul_X1_neg_mul_X0 {n : ℕ} (hn : 2 ≤ n)
    {R : MvPolynomial (Fin 2) ℝ} (hR : R.IsHomogeneous (n - 1)) :
    HasPlanarCenterAtOrigin (MvPolynomial.X 1 * R) (-MvPolynomial.X 0 * R) := by
  let P := MvPolynomial.X 1 * R
  let Q := -MvPolynomial.X 0 * R
  have hn_eq : 1 + (n - 1) = n := by omega
  have hP : P.IsHomogeneous n := hn_eq ▸ (MvPolynomial.isHomogeneous_X ℝ 1).mul hR
  have hQ : Q.IsHomogeneous n := hn_eq ▸ (MvPolynomial.isHomogeneous_X ℝ 0).neg.mul hR
  let σ : ℝ → ℝ := polarB P Q
  refine hasPlanarCenterAtOrigin_of_hasAbelCenterIcc hn hP hQ (hasAbelCenterIcc_of_composition
    Real.two_pi_pos (0 : C(ℝ, ℝ)) (-1 : C(ℝ, ℝ))
    ((contDiff_polarB P Q).continuous_deriv (by simp)).continuousOn
    (fun t _ ↦ ((contDiff_polarB P Q).differentiable (by simp) t).hasDerivAt.hasDerivWithinAt)
    (by simpa [σ] using (periodic_polarB P Q 0).symm) (fun t ↦ ?_) (fun t ↦ ?_))
  · simp only [cherkasFIcc_apply, P, Q, cherkasF_mul_X1_neg_mul_X0, ContinuousMap.zero_apply,
      zero_mul]
  · simp only [cherkasGIcc_apply, cherkasG_def, P, Q, polarA_mul_X1_neg_mul_X0, mul_zero,
      zero_sub, ContinuousMap.neg_apply, ContinuousMap.one_apply]
    ring

/-- **Converse Counterexample**: there exist homogeneous degree-$n$ polynomials ($n \ge 2$) such
that the planar system has a center at the origin, while $P(\cos\theta, \sin\theta)$ is even and
non-odd and $Q(\cos\theta, \sin\theta)$ is odd and non-even. -/
theorem example1_3_converse_counterexample :
    ∃ (n : ℕ) (P Q : MvPolynomial (Fin 2) ℝ),
      2 ≤ n ∧ P.IsHomogeneous n ∧ Q.IsHomogeneous n ∧ HasPlanarCenterAtOrigin P Q ∧
      Function.Even (trigEval P) ∧ Function.Odd (trigEval Q) ∧
      ¬ Function.Odd (trigEval P) ∧ ¬ Function.Even (trigEval Q) := by
  let R : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1
  let P : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1 * R
  let Q : MvPolynomial (Fin 2) ℝ := -MvPolynomial.X 0 * R
  obtain ⟨-, hP_even, hQ_odd⟩ := odd_trigEval_of_odd_y_support (R := R) fun m hm ↦ by
    dsimp [R] at hm
    rw [MvPolynomial.support_X, Finset.mem_singleton] at hm
    subst hm
    simp
  refine ⟨2, P, Q, le_rfl, (MvPolynomial.isHomogeneous_X ℝ 1).mul
      (MvPolynomial.isHomogeneous_X ℝ 1),
    (MvPolynomial.isHomogeneous_X ℝ 0).neg.mul (MvPolynomial.isHomogeneous_X ℝ 1),
    hasPlanarCenterAtOrigin_mul_X1_neg_mul_X0 le_rfl (MvPolynomial.isHomogeneous_X ℝ 1),
    hP_even, hQ_odd, fun hodd ↦ ?_, fun heven ↦ ?_⟩
  · have hval := hodd (Real.pi / 2)
    simp only [P, R, trigEval_mul, trigEval_X_one, Real.sin_neg, Real.sin_pi_div_two] at hval
    norm_num at hval
  · have hval := heven (Real.pi / 4)
    simp only [Q, R, trigEval_mul, trigEval_neg, trigEval_X_zero, trigEval_X_one,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four] at hval
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith

/-- The cubic system $\dot{x} = -y + 2 x^2 y$, $\dot{y} = x + x y^2$ has a center at the origin. -/
theorem hasPlanarCenterAtOrigin_ex1 : HasPlanarCenterAtOrigin ex1P ex1Q :=
  hasPlanarCenterAtOrigin_of_odd_even (by norm_num) isHomogeneous_ex1P isHomogeneous_ex1Q
    odd_trigEval_ex1P even_trigEval_ex1Q

/-- The repaired cubic system $\dot{x} = -y + 3 x^2 y$, $\dot{y} = x + x y^2$ has a center at
the origin while violating the proportionality condition $f' g - f g' = a g^3$ for every
$a \in \mathbb{R}$. -/
theorem hasPlanarCenterAtOrigin_repairedEx1_and_not_llz :
    HasPlanarCenterAtOrigin repairedEx1P repairedEx1Q ∧
      ∀ a : ℝ, ∃ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        deriv (cherkasF 3 repairedEx1P repairedEx1Q) θ *
            cherkasG 3 repairedEx1P repairedEx1Q θ -
          cherkasF 3 repairedEx1P repairedEx1Q θ *
            deriv (cherkasG 3 repairedEx1P repairedEx1Q) θ ≠
          a * (cherkasG 3 repairedEx1P repairedEx1Q θ) ^ 3 :=
  ⟨hasPlanarCenterAtOrigin_of_odd_even (by norm_num)
      isHomogeneous_repairedEx1P isHomogeneous_repairedEx1Q
      odd_trigEval_repairedEx1P even_trigEval_repairedEx1Q,
    repaired_example1_4_not_llz⟩

/-- Intended-domain focus benchmark: the cubic-damping system $\dot{x} = -y - x^3$,
$\dot{y} = x - y^3$ has a focus at the origin, since
$\int_0^{2\pi} A(\theta)\, d\theta = -\int_0^{2\pi} (\cos^4\theta + \sin^4\theta)\, d\theta < 0$. -/
theorem hasPlanarFocusAtOrigin_cubic_damping :
    HasPlanarFocusAtOrigin (-MvPolynomial.X 0 ^ 3) (-MvPolynomial.X 1 ^ 3) := by
  let P : MvPolynomial (Fin 2) ℝ := -MvPolynomial.X 0 ^ 3
  let Q : MvPolynomial (Fin 2) ℝ := -MvPolynomial.X 1 ^ 3
  have hm := intervalIntegral.integral_mono_on Real.two_pi_pos.le
    ((contDiff_polarA P Q).continuous.intervalIntegrable 0 (2 * Real.pi))
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ -(1 / 2 : ℝ)) volume 0
      (2 * Real.pi)) fun θ _ ↦ by
    have hA : polarA P Q θ = -(Real.cos θ ^ 4 + Real.sin θ ^ 4) := by
      simp only [polarA_def, P, Q, trigEval_neg, trigEval_pow, trigEval_X_zero, trigEval_X_one]
      ring
    have hsq : (Real.cos θ ^ 2 + Real.sin θ ^ 2) ^ 2 = 1 := by
      rw [add_comm, Real.sin_sq_add_cos_sq, one_pow]
    nlinarith [sq_nonneg (Real.cos θ ^ 2 - Real.sin θ ^ 2)]
  rw [intervalIntegral.integral_const, smul_eq_mul] at hm
  exact hasPlanarFocusAtOrigin_of_integral_polarA_ne_zero (by norm_num)
    (MvPolynomial.isHomogeneous_X_pow 0 3).neg (MvPolynomial.isHomogeneous_X_pow 1 3).neg
    (by linarith [Real.pi_pos])

/-- Negative center benchmark: the cubic-damping system $\dot{x} = -y - x^3$, $\dot{y} = x - y^3$
does not have a center at the origin. -/
theorem not_hasPlanarCenterAtOrigin_cubic_damping :
    ¬ HasPlanarCenterAtOrigin (-MvPolynomial.X 0 ^ 3) (-MvPolynomial.X 1 ^ 3) :=
  not_hasPlanarCenterAtOrigin_of_hasPlanarFocusAtOrigin hasPlanarFocusAtOrigin_cubic_damping

end Papers.arxiv_1707_02664
