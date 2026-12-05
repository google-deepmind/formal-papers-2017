module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Can Zhang, "Quantitative unique
   continuation for the heat equation with Coulomb potentials", arXiv:1707.07744v1,
   https://arxiv.org/abs/1707.07744. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1707_07744.ConvexDomain
public import Papers.arxiv_1707_07744.InteriorBallChain

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Quantitative Unique Continuation on $C^2$-Smooth Domains (Theorem 2, `Eq. (1.2)`, Remark 2)

Formalizes the remainder of Section 3.2, Theorem 2 (`Eq. (1.4)`), Section 1
equation `Eq. (1.2)`, and Remark 2 (doubling property and space-like strong unique continuation) in
Can Zhang's *Quantitative unique continuation for the heat equation with Coulomb potentials*
(`arXiv:1707.07744v1`, `main.tex:117–195`, `main.tex:699–708`, `main.tex:1225–1246`) on
`EuclideanSpace ℝ (Fin n)` (`3 ≤ n`) under standard Lean axioms:

* **Star-shaped boundary covering (`exists_finite_starConvex_boundary_cover`)**: every bounded
  `C²`-smooth domain `Ω ⊂ ℝⁿ` admits a finite cover of `∂Ω` by balls `B_{r_x}(x)` (`x ∈ Ω`,
  `0 < r_x ≤ 1`, `0 < ρ_x < r_x`, `B_{2 ρ_x}(x) ⊆ Ω`) such that `Ω ∩ B_{2 r_x}(x)` is
  star-shaped with respect to `x`.
* **Boundary neighborhood interpolation (`boundary_neighborhood_interpolation`)**: chaining Lemma 6
  (`interpolation_upto_boundary`) on each boundary star-shaped domain with
  `interior_ball_chain_interpolation` to control a boundary neighborhood `Γ = Ω ∩ U` by `ω`.
* **Theorem 2 and `Eq. (1.2)` (`global`, `global_of_isCoulombHeatSolution`,
  `quantitative_ucp_eq_6172`, `eq_zero_of_isCoulombHeatSolutionOn_integral_eq_zero_of_c2`,
  `eq_zero_of_isCoulombHeatSolutionOn_ae_zero_of_c2`)**: combining `Γ` with the compact
  interior `K₁ = closure Ω \ U` (`compact_interior_interpolation`) to prove `Eq. (1.4)`
  and `Eq. (1.2)`.
* **Remark 2 (`doubling_ball_of_isCoulombHeatSolutionOn`,
  `eq_zero_of_isCoulombHeatSolutionOn_vanishes_of_infinite_order`)**: EFV-style ball doubling
  property independent of `r, x₀` from Lemma 4 (`peiweightestimate`) and space-like strong unique
  continuation for solutions vanishing of infinite order.
* **Non-vacuity witness (`exists_global_c2_witness`)**: realization on `Ω = B₂(0) ⊂ ℝ³` and
  `ω = B₁(0)`.
-/

public section

noncomputable section

namespace Papers.arxiv_1707_07744

open Asymptotics Bornology Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped InnerProductSpace Topology

/-! ### Star-Shaped Boundary Covering for Bounded $C^2$ Domains (`AEWZ` Theorem 8) -/

section BoundaryCover

private lemma integrableOn_sq_of_lp_smooth {n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    IntegrableOn (fun x ↦ (g x) ^ 2) (Ω : Set (EuclideanSpace ℝ (Fin n))) volume := by
  have h := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
  exact h.congr (.of_forall fun x ↦ by dsimp only; rw [Real.norm_eq_abs, sq_abs])

private lemma norm_sq_eq_setIntegral_sq_smooth {n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    ‖g‖ ^ 2 = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (g x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp [sq]

private lemma norm_fderiv_profile_sub_le {n : ℕ}
    {ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {M : ℝ}
    (hcd : ContDiff ℝ 2 ψ)
    (hbd2 : ∀ y', ‖iteratedFDeriv ℝ 2 ψ y'‖ ≤ M)
    (y' : EuclideanSpace ℝ (Fin (n - 1))) :
    ‖fderiv ℝ ψ y' - fderiv ℝ ψ 0‖ ≤ M * ‖y'‖ := by
  have hdiff1 : Differentiable ℝ (iteratedFDeriv ℝ 1 ψ) :=
    hcd.differentiable_iteratedFDeriv (by decide : ((1 : ℕ) : WithTop ℕ∞) < 2)
  have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun x _ ↦ hdiff1 x)
    (fun x _ ↦ by rw [norm_fderiv_iteratedFDeriv]; exact hbd2 x)
    (mem_univ (0 : EuclideanSpace ℝ (Fin (n - 1)))) (mem_univ y')
  rw [sub_zero] at hmv
  have heq : fderiv ℝ ψ y' - fderiv ℝ ψ 0 =
      (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin (n - 1))) ℝ)
        (iteratedFDeriv ℝ 1 ψ y' - iteratedFDeriv ℝ 1 ψ 0) := by
    ext u
    rw [sub_apply, map_sub, sub_apply,
      continuousMultilinearCurryFin1_apply, continuousMultilinearCurryFin1_apply,
      iteratedFDeriv_one_apply, iteratedFDeriv_one_apply]
    simp [Fin.snoc]
  rw [heq, LinearIsometryEquiv.norm_map]
  exact hmv

private lemma profile_err_bounds {n : ℕ}
    {ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {M ρ : ℝ}
    (h0 : ψ 0 = 0) (hcd : ContDiff ℝ 2 ψ)
    (hbd2 : ∀ y', ‖iteratedFDeriv ℝ 2 ψ y'‖ ≤ M) (hρ : 0 ≤ ρ) :
    let φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun u ↦ ψ u - fderiv ℝ ψ 0 u
    (∀ u ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) ρ,
      ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) ρ,
      |φ v - φ u| ≤ (M * ρ) * ‖v - u‖) ∧
    (∀ u ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) ρ,
      |φ u| ≤ M * ρ ^ 2) := by
  intro φ
  have hdiffψ : Differentiable ℝ ψ :=
    (hcd.of_le (by decide : ((1 : ℕ) : WithTop ℕ∞) ≤ 2)).differentiable one_ne_zero
  let L := fderiv ℝ ψ 0
  have hdiffφ : ∀ w, HasFDerivAt φ (fderiv ℝ ψ w - L) w := fun w ↦
    (hdiffψ w).hasFDerivAt.sub L.hasFDerivAt
  have hLip : ∀ u ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) ρ,
      ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) ρ,
      |φ v - φ u| ≤ (M * ρ) * ‖v - u‖ := by
    intro u hu v hv
    have hbd_seg : ∀ w ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) ρ,
        ‖fderiv ℝ φ w‖ ≤ M * ρ := fun w hw ↦ by
      rw [(hdiffφ w).fderiv]
      refine (norm_fderiv_profile_sub_le hcd hbd2 w).trans ?_
      have hwρ : ‖w‖ ≤ ρ := mem_closedBall_zero_iff.mp hw
      have hM : 0 ≤ M := (norm_nonneg _).trans (hbd2 0)
      exact mul_le_mul_of_nonneg_left hwρ hM
    simpa only [Real.norm_eq_abs] using
      (convex_closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) ρ).norm_image_sub_le_of_norm_fderiv_le
        (fun w _ ↦ (hdiffφ w).differentiableAt) hbd_seg hu hv
  refine ⟨hLip, fun u hu ↦ ?_⟩
  have hφ0 : φ 0 = 0 := by simp [φ, h0]
  have h1 := hLip 0 (mem_closedBall_self hρ) u hu
  rw [hφ0, sub_zero, sub_zero] at h1
  have huρ : ‖u‖ ≤ ρ := mem_closedBall_zero_iff.mp hu
  have hM : 0 ≤ M := (norm_nonneg _).trans (hbd2 0)
  calc |φ u| ≤ (M * ρ) * ‖u‖ := h1
    _ ≤ (M * ρ) * ρ := mul_le_mul_of_nonneg_left huρ (mul_nonneg hM hρ)
    _ = M * ρ ^ 2 := by ring

private lemma toCoord_convex_comb {n : ℕ} (C : BoundaryGraphChart n)
    {a b : ℝ} (hab : a + b = 1) (x w : EuclideanSpace ℝ (Fin n)) :
    C.toCoord (a • x + b • w) = a • C.toCoord x + b • C.toCoord w := by
  rw [BoundaryGraphChart.toCoord_apply, BoundaryGraphChart.toCoord_apply,
    BoundaryGraphChart.toCoord_apply]
  have hsub : (a • x + b • w) - C.center = a • (x - C.center) + b • (w - C.center) := by
    calc (a • x + b • w) - C.center
        = (a • x + b • w) - (a + b) • C.center := by rw [hab, one_smul]
      _ = a • (x - C.center) + b • (w - C.center) := by module
  rw [hsub, map_add, map_smul, map_smul]

private lemma inner_euclideanSplitJoin {n : ℕ} (hn : 0 < n)
    (v u : EuclideanSpace ℝ (Fin (n - 1))) (a b : ℝ) :
    ⟪@euclideanSplitJoin n v a, @euclideanSplitJoin n u b⟫_ℝ = ⟪v, u⟫_ℝ + a * b := by
  rcases Nat.exists_eq_succ_of_ne_zero hn.ne' with ⟨m, rfl⟩
  have h1 : ⟪@euclideanSplitJoin (m + 1) v a, @euclideanSplitJoin (m + 1) u b⟫_ℝ =
      ∑ i : Fin (m + 1), (@euclideanSplitJoin (m + 1) u b) i *
        (@euclideanSplitJoin (m + 1) v a) i := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [h1, Fin.sum_univ_castSucc]
  have hlast : (@euclideanSplitJoin (m + 1) u b) (Fin.last m) *
      (@euclideanSplitJoin (m + 1) v a) (Fin.last m) = a * b := by
    simp [euclideanSplitJoin_apply]; ring
  have hinit : ∑ i : Fin m, (@euclideanSplitJoin (m + 1) u b) (Fin.castSucc i) *
      (@euclideanSplitJoin (m + 1) v a) (Fin.castSucc i) = ⟪v, u⟫_ℝ := by
    have h0 : ⟪v, u⟫_ℝ = ∑ i : Fin (m.succ - 1), u i * v i := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [h0]
    refine Fintype.sum_equiv (finCongr (Nat.succ_sub_one m).symm) _ _ fun i ↦ ?_
    simp [euclideanSplitJoin_apply, i.isLt]
  rw [hinit, hlast]

private lemma local_starConvex_ball_of_ck2_chart {n : ℕ} (hn : 0 < n)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {z : EuclideanSpace ℝ (Fin n)}
    (C : BoundaryGraphChart n)
    (hcent : C.center = z) (h0 : C.profile 0 = 0) (hcd : ContDiff ℝ 2 C.profile)
    (hbd : ∀ m ≤ 2, ∀ y' : EuclideanSpace ℝ (Fin (n - 1)),
      ‖iteratedFDeriv ℝ m C.profile y'‖ ≤ M)
    (hmatch : C.MatchesCylinder r₀ M Ω) :
    ∃ x : EuclideanSpace ℝ (Fin n), ∃ r ρ : ℝ,
      x ∈ Ω ∧ 0 < ρ ∧ ρ < r ∧ r ≤ 1 ∧ z ∈ ball x r ∧
      ball x (2 * ρ) ⊆ Ω ∧
      StarConvex ℝ x (Ω ∩ ball x ((1 + 2 * (1 / 2 : ℝ)) * r)) := by
  let L : EuclideanSpace ℝ (Fin (n - 1)) →L[ℝ] ℝ := fderiv ℝ C.profile 0
  let v : EuclideanSpace ℝ (Fin (n - 1)) := (InnerProductSpace.toDual ℝ _).symm L
  have hv_inner : ∀ u, ⟪v, u⟫_ℝ = L u := fun u ↦ InnerProductSpace.toDual_symm_apply
  have hv_norm : ‖v‖ ≤ M := by
    have hL : ‖L‖ ≤ M := by
      rw [← norm_iteratedFDeriv_one]; exact hbd 1 (by decide) 0
    simpa only [v, LinearIsometryEquiv.norm_map] using hL
  let w₀ : EuclideanSpace ℝ (Fin n) := @euclideanSplitJoin n (-v) 1
  have hw₀_sq : ‖w₀‖ ^ 2 = 1 + ‖v‖ ^ 2 := by
    have h := norm_sq_euclideanSplitJoin hn (-v) 1
    rw [norm_neg, one_pow, add_comm] at h
    exact h
  have hw₀_ge1 : 1 ≤ ‖w₀‖ := by
    have hsq1 : (1 : ℝ) ^ 2 ≤ ‖w₀‖ ^ 2 := by rw [hw₀_sq]; linarith [sq_nonneg ‖v‖]
    nlinarith [norm_nonneg w₀]
  have hw₀_le : ‖w₀‖ ≤ 1 + M := by
    have hsq : ‖w₀‖ ^ 2 ≤ (1 + M) ^ 2 := by
      rw [hw₀_sq]
      have hv2 : ‖v‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv_norm 2
      nlinarith [norm_nonneg v, hM]
    nlinarith [norm_nonneg w₀, hM]
  let s : ℝ := min (1 / (48 * M)) (min (r₀ / (5 * (1 + M))) (1 / (2 * (1 + M))))
  have hs_pos : 0 < s := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hs_48 : 48 * M * s ≤ 1 := by
    have h1 : s ≤ 1 / (48 * M) := min_le_left _ _
    have h2 : 48 * M * s ≤ 48 * M * (1 / (48 * M)) := mul_le_mul_of_nonneg_left h1 (by positivity)
    exact h2.trans_eq (by field_simp [hM.ne'])
  have hs_r₀ : 4 * s * (1 + M) < r₀ := by
    have h1 : s ≤ r₀ / (5 * (1 + M)) := (min_le_right _ _).trans (min_le_left _ _)
    have hpos : 0 < (1 + M) := by linarith
    calc 4 * s * (1 + M) ≤ 4 * (r₀ / (5 * (1 + M))) * (1 + M) := by gcongr
      _ = 4 / 5 * r₀ := by field_simp [hpos.ne']
      _ < r₀ := by linarith
  have hs_1 : (3 / 2 : ℝ) * s * (1 + M) ≤ 1 := by
    have h1 : s ≤ 1 / (2 * (1 + M)) := (min_le_right _ _).trans (min_le_right _ _)
    have hpos : 0 < (1 + M) := by linarith
    calc (3 / 2 : ℝ) * s * (1 + M) ≤ (3 / 2 : ℝ) * (1 / (2 * (1 + M))) * (1 + M) := by gcongr
      _ = 3 / 4 := by field_simp [hpos.ne']; ring
      _ ≤ 1 := by norm_num
  let y₀ : EuclideanSpace ℝ (Fin n) := s • w₀
  let x : EuclideanSpace ℝ (Fin n) := C.fromCoord y₀
  let r : ℝ := (3 / 2 : ℝ) * s * ‖w₀‖
  let ρ_in : ℝ := r / 6
  let R_bd : ℝ := 4 * s * ‖w₀‖
  have hr_pos : 0 < r := by positivity
  have hρ_in_pos : 0 < ρ_in := by dsimp only [ρ_in]; positivity
  have hρ_in_lt : ρ_in < r := by dsimp only [ρ_in]; linarith
  have hr_le1 : r ≤ 1 := by
    have h1 : r ≤ (3 / 2 : ℝ) * s * (1 + M) := by dsimp only [r]; gcongr
    exact h1.trans hs_1
  have hR_bd_lt : R_bd < r₀ := by
    have h1 : R_bd ≤ 4 * s * (1 + M) := by dsimp only [R_bd]; gcongr
    exact h1.trans_lt hs_r₀
  have hy₀_norm : ‖y₀‖ = s * ‖w₀‖ := by
    rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
  let h_lin : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y ↦ verticalCoord y - L (tangentialCoord y)
  have hh_eq : ∀ y : EuclideanSpace ℝ (Fin n), h_lin y = ⟪w₀, y⟫_ℝ := fun y ↦ by
    have hy : y = @euclideanSplitJoin n (tangentialCoord y) (verticalCoord y) :=
      (euclideanSplitJoin_tangentialCoord_verticalCoord y).symm
    conv_rhs => rw [hy]
    dsimp only [w₀, h_lin]
    rw [inner_euclideanSplitJoin hn (-v) (tangentialCoord y) 1 (verticalCoord y),
      inner_neg_left, hv_inner, one_mul]
    ring
  have hh_y₀ : h_lin y₀ = s * ‖w₀‖ ^ 2 := by
    rw [hh_eq y₀, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hh_comb : ∀ (a b : ℝ) (u₁ u₂ : EuclideanSpace ℝ (Fin n)),
      h_lin (a • u₁ + b • u₂) = a * h_lin u₁ + b * h_lin u₂ := fun a b u₁ u₂ ↦ by
    rw [hh_eq, hh_eq, hh_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hmem_Ω_iff : ∀ w ∈ ball x (2 * r),
      (w ∈ Ω ↔ C.profile (tangentialCoord (C.toCoord w)) < verticalCoord (C.toCoord w)) ∧
      ‖tangentialCoord (C.toCoord w)‖ < R_bd := by
    intro w hw
    have hdist_xz : dist x z = s * ‖w₀‖ := by
      dsimp only [x]
      rw [dist_eq_norm, ← hcent, BoundaryGraphChart.fromCoord_apply, add_sub_cancel_left,
        C.rotation.symm.norm_map, hy₀_norm]
    have hwz : dist w z < R_bd := by
      have hwx : dist w x < 2 * r := mem_ball.mp hw
      have h1 : 2 * r + s * ‖w₀‖ = R_bd := by dsimp only [r, R_bd]; ring
      linarith [dist_triangle w x z]
    have hw_r₀ : w ∈ ball C.center r₀ := by
      rw [hcent, mem_ball]; exact hwz.trans hR_bd_lt
    have hcyl : C.toCoord w ∈ boundaryCylinder n r₀ M :=
      C.toCoord_mem_boundaryCylinder_of_mem_ball hr₀ hM.le hw_r₀
    have htang : ‖tangentialCoord (C.toCoord w)‖ < R_bd := by
      have h1 : ‖C.toCoord w‖ = dist w z := by
        rw [BoundaryGraphChart.toCoord_apply, C.rotation.norm_map, hcent, dist_eq_norm]
      exact (norm_tangentialCoord_le _).trans_lt (h1 ▸ hwz)
    have hiff : w ∈ Ω ↔
        C.profile (tangentialCoord (C.toCoord w)) < verticalCoord (C.toCoord w) := by
      have h1 : C.toCoord w ∈ C.toCoord '' Ω ∩ boundaryCylinder n r₀ M ↔
          C.toCoord w ∈ {y | y ∈ boundaryCylinder n r₀ M ∧
            C.profile (tangentialCoord y) < verticalCoord y} := by
        rw [(BoundaryGraphChart.matchesCylinder_iff.mp hmatch).1]
      simp only [mem_inter_iff, C.mem_image_toCoord, C.fromCoord_toCoord, mem_ofPred_eq] at h1
      exact ⟨fun h ↦ (h1.mp ⟨h, hcyl⟩).2, fun h ↦ (h1.mpr ⟨hcyl, h⟩).1⟩
    exact ⟨hiff, htang⟩
  obtain ⟨hφ_lip, hφ_bd⟩ := profile_err_bounds h0 hcd (hbd 2 le_rfl) (by positivity : 0 ≤ R_bd)
  let φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun u ↦ C.profile u - L u
  have hx_ball : x ∈ ball x (2 * r) := mem_ball_self (by positivity)
  have hx_mem : x ∈ Ω := by
    obtain ⟨hx_iff, hx_tang⟩ := hmem_Ω_iff x hx_ball
    rw [hx_iff]
    dsimp only [x] at hx_tang ⊢
    rw [C.toCoord_fromCoord] at hx_tang ⊢
    have hy₀_mem : tangentialCoord y₀ ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) R_bd := by
      rw [mem_closedBall_zero_iff]
      exact hx_tang.le
    have hφ_y₀ : |φ (tangentialCoord y₀)| ≤ M * R_bd ^ 2 := hφ_bd _ hy₀_mem
    have h1 : M * R_bd ^ 2 = 16 * M * s ^ 2 * ‖w₀‖ ^ 2 := by dsimp only [R_bd]; ring
    have h2 : 16 * M * s ^ 2 * ‖w₀‖ ^ 2 < s * ‖w₀‖ ^ 2 := by
      have h16 : 16 * M * s < 1 := by linarith
      have hw2 : 0 < ‖w₀‖ ^ 2 := by positivity
      nlinarith
    have hdiff : 0 < h_lin y₀ - φ (tangentialCoord y₀) := by
      linarith [(abs_le.mp hφ_y₀).2]
    dsimp only [h_lin, φ] at hdiff
    linarith
  have hz_ball : z ∈ ball x r := by
    dsimp only [x]
    rw [mem_ball, dist_comm, dist_eq_norm, ← hcent, BoundaryGraphChart.fromCoord_apply,
      add_sub_cancel_left, C.rotation.symm.norm_map, hy₀_norm]
    dsimp only [r]; linarith [mul_pos hs_pos (lt_of_lt_of_le zero_lt_one hw₀_ge1)]
  have h2ρ_sub : ball x (2 * ρ_in) ⊆ Ω := by
    intro w hw
    have hw_2r : w ∈ ball x (2 * r) := ball_subset_ball (by dsimp only [ρ_in]; linarith) hw
    obtain ⟨hw_iff, hw_tang⟩ := hmem_Ω_iff w hw_2r
    rw [hw_iff]
    let y : EuclideanSpace ℝ (Fin n) := C.toCoord w
    have hy_diff : ‖y - y₀‖ < (s / 2) * ‖w₀‖ := by
      have hdist_wx : dist w x < 2 * ρ_in := mem_ball.mp hw
      have h_eq : 2 * ρ_in = (s / 2) * ‖w₀‖ := by dsimp only [ρ_in, r]; ring
      have h_sub_rot : y - y₀ = C.rotation (w - x) := by
        dsimp only [y, x]
        rw [BoundaryGraphChart.toCoord_apply, BoundaryGraphChart.fromCoord_apply, map_sub]
        simp [sub_sub]
      rw [h_sub_rot, C.rotation.norm_map, ← dist_eq_norm]
      simpa only [h_eq] using hdist_wx
    have hh_diff : |h_lin (y - y₀)| ≤ ‖w₀‖ * ‖y - y₀‖ := by
      have hlin_sub : h_lin (y - y₀) = ⟪w₀, y - y₀⟫_ℝ := hh_eq (y - y₀)
      rw [hlin_sub]
      exact abs_real_inner_le_norm _ _
    have hh_y_lb : (s / 2) * ‖w₀‖ ^ 2 < h_lin y := by
      have hh_split : h_lin y = h_lin y₀ + h_lin (y - y₀) := by
        rw [hh_eq, hh_eq, hh_eq, ← inner_add_right, add_sub_cancel]
      have h_mul : ‖w₀‖ * ‖y - y₀‖ < (s / 2) * ‖w₀‖ ^ 2 := by
        nlinarith [hw₀_ge1, hy_diff]
      have h_abs : |h_lin (y - y₀)| < (s / 2) * ‖w₀‖ ^ 2 := hh_diff.trans_lt h_mul
      linarith [(abs_lt.mp h_abs).1, hh_y₀]
    have hy_mem : tangentialCoord y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) R_bd := by
      rw [mem_closedBall_zero_iff]; exact hw_tang.le
    have hφ_y : |φ (tangentialCoord y)| ≤ M * R_bd ^ 2 := hφ_bd _ hy_mem
    have hMR : M * R_bd ^ 2 < (s / 2) * ‖w₀‖ ^ 2 := by
      have h1 : M * R_bd ^ 2 = 16 * M * s ^ 2 * ‖w₀‖ ^ 2 := by dsimp only [R_bd]; ring
      have h16 : 16 * M * s < 1 / 2 := by linarith
      have hw2 : 0 < ‖w₀‖ ^ 2 := by positivity
      nlinarith
    have hpos : 0 < h_lin y - φ (tangentialCoord y) := by
      linarith [(abs_le.mp hφ_y).2]
    dsimp only [h_lin, φ, y] at hpos
    linarith
  have hstar : StarConvex ℝ x (Ω ∩ ball x ((1 + 2 * (1 / 2 : ℝ)) * r)) := by
    have h2r_eq : (1 + 2 * (1 / 2 : ℝ)) * r = 2 * r := by ring
    rw [h2r_eq]
    intro w ⟨hwΩ, hw_ball⟩ a b ha hb hab
    have hwt_ball : a • x + b • w ∈ ball x (2 * r) :=
      (convex_ball x (2 * r)) hx_ball hw_ball ha hb hab
    refine ⟨?_, hwt_ball⟩
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      simpa [hb1] using hwΩ
    have hwt_iff := (hmem_Ω_iff (a • x + b • w) hwt_ball).1
    have hw_tang := (hmem_Ω_iff w hw_ball).2
    have hwt_tang := (hmem_Ω_iff (a • x + b • w) hwt_ball).2
    have hw_prof : C.profile (tangentialCoord (C.toCoord w)) < verticalCoord (C.toCoord w) :=
      (hmem_Ω_iff w hw_ball).1.mp hwΩ
    rw [hwt_iff]
    let y : EuclideanSpace ℝ (Fin n) := C.toCoord w
    let y_t : EuclideanSpace ℝ (Fin n) := C.toCoord (a • x + b • w)
    have hyt_eq : y_t = a • y₀ + b • y := by
      dsimp only [y_t, y, x]
      rw [toCoord_convex_comb C hab, C.toCoord_fromCoord]
    have hdiff_yt : tangentialCoord y - tangentialCoord y_t =
        a • (tangentialCoord y - tangentialCoord y₀) := by
      rw [hyt_eq]
      have h1 : tangentialCoord (a • y₀ + b • y) =
          a • tangentialCoord y₀ + b • tangentialCoord y := by
        ext i; simp
      rw [h1]
      have hb1 : b = 1 - a := by linarith
      rw [hb1]
      module
    have hnorm_diff : ‖tangentialCoord y - tangentialCoord y_t‖ ≤ a * R_bd := by
      rw [hdiff_yt, norm_smul, Real.norm_of_nonneg ha_pos.le]
      refine mul_le_mul_of_nonneg_left ?_ ha_pos.le
      have h1 : ‖tangentialCoord (y - y₀)‖ ≤ ‖y - y₀‖ := norm_tangentialCoord_le _
      have h2 : tangentialCoord y - tangentialCoord y₀ = tangentialCoord (y - y₀) := by
        ext i; simp
      have h3 : ‖y - y₀‖ < 2 * r := by
        have h_sub_rot : y - y₀ = C.rotation (w - x) := by
          dsimp only [y, x]
          rw [BoundaryGraphChart.toCoord_apply, BoundaryGraphChart.fromCoord_apply, map_sub]
          simp [sub_sub]
        rw [h_sub_rot, C.rotation.norm_map, ← dist_eq_norm]
        exact mem_ball.mp hw_ball
      have h4 : 2 * r ≤ R_bd := by dsimp only [r, R_bd]; nlinarith [hw₀_ge1, hs_pos]
      rw [h2]; exact h1.trans (h3.le.trans h4)
    have hφ_diff : |φ (tangentialCoord y) - φ (tangentialCoord y_t)| ≤ a * (M * R_bd ^ 2) := by
      have h1 := hφ_lip (tangentialCoord y_t) (by rw [mem_closedBall_zero_iff]; exact hwt_tang.le)
        (tangentialCoord y) (by rw [mem_closedBall_zero_iff]; exact hw_tang.le)
      have hMR_nn : 0 ≤ M * R_bd := by positivity
      exact h1.trans ((mul_le_mul_of_nonneg_left hnorm_diff hMR_nn).trans_eq (by ring))
    have hφ_y : |φ (tangentialCoord y)| ≤ M * R_bd ^ 2 :=
      hφ_bd _ (by rw [mem_closedBall_zero_iff]; exact hw_tang.le)
    have hfy_pos : 0 < h_lin y - φ (tangentialCoord y) := by
      dsimp only [h_lin, φ, y]; linarith
    have hh_yt : h_lin y_t = a * h_lin y₀ + b * h_lin y := by
      rw [hyt_eq]; exact hh_comb a b y₀ y
    have hb1 : b = 1 - a := by linarith
    have h_alg : h_lin y_t - φ (tangentialCoord y_t) =
        a * (h_lin y₀ - 2 * (M * R_bd ^ 2)) + b * (h_lin y - φ (tangentialCoord y)) +
          ((φ (tangentialCoord y) - φ (tangentialCoord y_t)) + a * (M * R_bd ^ 2)) +
          (a * (M * R_bd ^ 2) - a * φ (tangentialCoord y)) := by
      rw [hh_yt, hb1]; ring
    have ht1 : 0 < a * (h_lin y₀ - 2 * (M * R_bd ^ 2)) := by
      have h_eq : 2 * (M * R_bd ^ 2) = 32 * M * s ^ 2 * ‖w₀‖ ^ 2 := by dsimp only [R_bd]; ring
      have h16 : 0 < 16 * M * s := mul_pos (mul_pos (by norm_num) hM) hs_pos
      have h32 : 32 * M * s < 1 := by
        calc 32 * M * s < 32 * M * s + 16 * M * s := lt_add_of_pos_right _ h16
          _ = 48 * M * s := by ring
          _ ≤ 1 := hs_48
      have hw0_pos : 0 < ‖w₀‖ := lt_of_lt_of_le zero_lt_one hw₀_ge1
      have hpos_alg : 0 < s * ‖w₀‖ ^ 2 - 32 * M * s ^ 2 * ‖w₀‖ ^ 2 := by
        have hfac : s * ‖w₀‖ ^ 2 - 32 * M * s ^ 2 * ‖w₀‖ ^ 2 =
            s * ‖w₀‖ ^ 2 * (1 - 32 * M * s) := by ring
        rw [hfac]
        exact mul_pos (mul_pos hs_pos (pow_pos hw0_pos 2)) (sub_pos.mpr h32)
      have hpos : 0 < h_lin y₀ - 2 * (M * R_bd ^ 2) := by rw [hh_y₀, h_eq]; exact hpos_alg
      exact mul_pos ha_pos hpos
    have ht2 : 0 ≤ b * (h_lin y - φ (tangentialCoord y)) := mul_nonneg hb hfy_pos.le
    have ht3 : 0 ≤ (φ (tangentialCoord y) - φ (tangentialCoord y_t)) + a * (M * R_bd ^ 2) := by
      linarith [(abs_le.mp hφ_diff).1]
    have ht4 : 0 ≤ a * (M * R_bd ^ 2) - a * φ (tangentialCoord y) := by
      have h1 : φ (tangentialCoord y) ≤ M * R_bd ^ 2 := (abs_le.mp hφ_y).2
      have h1' : 0 ≤ M * R_bd ^ 2 - φ (tangentialCoord y) := sub_nonneg.mpr h1
      calc 0 ≤ a * (M * R_bd ^ 2 - φ (tangentialCoord y)) := mul_nonneg ha h1'
        _ = a * (M * R_bd ^ 2) - a * φ (tangentialCoord y) := by ring
    have hsum_pos : 0 < a * (h_lin y₀ - 2 * (M * R_bd ^ 2)) +
        b * (h_lin y - φ (tangentialCoord y)) +
        ((φ (tangentialCoord y) - φ (tangentialCoord y_t)) + a * (M * R_bd ^ 2)) +
        (a * (M * R_bd ^ 2) - a * φ (tangentialCoord y)) :=
      add_pos_of_pos_of_nonneg
        (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg ht1 ht2) ht3) ht4
    have hfinal : 0 < h_lin y_t - φ (tangentialCoord y_t) := h_alg ▸ hsum_pos
    dsimp only [h_lin, φ] at hfinal
    have hsub_eq : verticalCoord y_t - L (tangentialCoord y_t) -
        (C.profile (tangentialCoord y_t) - L (tangentialCoord y_t)) =
        verticalCoord y_t - C.profile (tangentialCoord y_t) := by ring
    rw [hsub_eq] at hfinal
    exact sub_pos.mp hfinal
  exact ⟨x, r, ρ_in, hx_mem, hρ_in_pos, hρ_in_lt, hr_le1, hz_ball, h2ρ_sub, hstar⟩

private lemma frontier_nonempty_of_isBoundedCkHolder {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hck : TauCeti.PDE.IsBoundedCkHolderDomain 2 0 (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hclosed : IsClosed (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [← frontier_subset_iff_isClosed, hempty]; exact empty_subset _
  rcases isClopen_iff.mp ⟨hclosed, Ω.isOpen⟩ with heq | heq
  · exact hck.nonempty.ne_empty heq
  · obtain ⟨R, hR⟩ := hck.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
    let p : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 fun _ : Fin n ↦ max R 0 + 1
    have hp_mem : p ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R := by
      rw [heq] at hR; exact hR (mem_univ p)
    rw [mem_closedBall_zero_iff] at hp_mem
    have hcoord : max R 0 + 1 ≤ ‖p‖ := by
      have hle := PiLp.norm_apply_le p ⟨0, by omega⟩
      have hval : p ⟨0, by omega⟩ = max R 0 + 1 := rfl
      rw [hval, Real.norm_of_nonneg (by positivity)] at hle
      exact hle
    linarith [le_max_left R 0]

/-- **Star-shaped boundary covering (`AEWZ` Theorem 8)**: every bounded `C²`-smooth domain
`Ω ⊂ ℝⁿ` (`3 ≤ n`) has a finite nonempty set `Λ ⊆ Ω` and radii `0 < ρ_x < r_x ≤ 1` such that
`∂Ω ⊆ ⋃ x ∈ Λ, B_{r_x}(x)`, `B_{2 ρ_x}(x) ⊆ Ω`, and `Ω ∩ B_{2 r_x}(x)` is star-shaped with
center `x`. -/
theorem exists_finite_starConvex_boundary_cover {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hck : TauCeti.PDE.IsBoundedCkHolderDomain 2 0 (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ (Λ : Finset (EuclideanSpace ℝ (Fin n)))
      (r ρ : EuclideanSpace ℝ (Fin n) → ℝ),
      Λ.Nonempty ∧
      frontier (Ω : Set (EuclideanSpace ℝ (Fin n))) ⊆ ⋃ x ∈ Λ, ball x (r x) ∧
      (∀ x ∈ Λ, x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
        0 < ρ x ∧ ρ x < r x ∧ r x ≤ 1 ∧
        ball x (2 * ρ x) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
        StarConvex ℝ x ((Ω : Set (EuclideanSpace ℝ (Fin n))) ∩
          ball x ((1 + 2 * (1 / 2 : ℝ)) * r x))) := by
  classical
  obtain ⟨_, _, _, r₀, M, hC2⟩ := TauCeti.PDE.isBoundedCkHolderDomain_iff.mp hck
  rcases hasCkHolderBoundary_iff.mp hC2 with ⟨hn0, _, _, _, hr₀, hM, _, hcharts⟩
  have hlocal : ∀ z : EuclideanSpace ℝ (Fin n),
      ∃ x : EuclideanSpace ℝ (Fin n), ∃ r ρ : ℝ,
        (z ∈ frontier (Ω : Set _) →
          x ∈ (Ω : Set _) ∧ 0 < ρ ∧ ρ < r ∧ r ≤ 1 ∧ z ∈ ball x r ∧
          ball x (2 * ρ) ⊆ (Ω : Set _) ∧
          StarConvex ℝ x ((Ω : Set _) ∩ ball x ((1 + 2 * (1 / 2 : ℝ)) * r))) := by
    intro z
    by_cases hz : z ∈ frontier (Ω : Set _)
    · obtain ⟨C, hcent, h0, hcd, hbd, _, hmatch⟩ := hcharts z hz
      obtain ⟨x, r, ρ, hx, hρ0, hρr, hr1, hz_ball, h2ρ, hstar⟩ :=
        local_starConvex_ball_of_ck2_chart hn0 hr₀ hM C hcent h0 hcd hbd hmatch
      exact ⟨x, r, ρ, fun _ ↦ ⟨hx, hρ0, hρr, hr1, hz_ball, h2ρ, hstar⟩⟩
    · exact ⟨0, 1, 1 / 2, fun h ↦ (hz h).elim⟩
  choose x_fn r_fn ρ_fn h_spec using hlocal
  obtain ⟨R, hR⟩ := hck.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  have hK : IsCompact (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).of_isClosed_subset isClosed_frontier
      (frontier_subset_closure.trans (closure_minimal hR isClosed_closedBall))
  have hcov : frontier (Ω : Set (EuclideanSpace ℝ (Fin n))) ⊆
      ⋃ z ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))), ball (x_fn z) (r_fn z) :=
    fun z hz ↦ mem_iUnion₂.mpr ⟨z, hz, (h_spec z hz).2.2.2.2.1⟩
  obtain ⟨t_set, ht_sub, ht_fin, ht_cov⟩ := hK.elim_finite_subcover_image
    (fun z _ ↦ isOpen_ball) hcov
  let t : Finset (EuclideanSpace ℝ (Fin n)) := ht_fin.toFinset
  have ht_front : ∀ z ∈ t, z ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))) := fun z hz ↦
    ht_sub (ht_fin.mem_toFinset.mp hz)
  have ht_cov' : frontier (Ω : Set (EuclideanSpace ℝ (Fin n))) ⊆
      ⋃ z ∈ t, ball (x_fn z) (r_fn z) := by
    intro z hz
    obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.mp (ht_cov hz)
    exact mem_iUnion₂.mpr ⟨w, ht_fin.mem_toFinset.mpr hw, hzw⟩
  let Λ : Finset (EuclideanSpace ℝ (Fin n)) := t.image x_fn
  have hΛ_ne : Λ.Nonempty := by
    obtain ⟨z₀, hz₀⟩ := frontier_nonempty_of_isBoundedCkHolder hn hck
    obtain ⟨w, hw, _⟩ := mem_iUnion₂.mp (ht_cov' hz₀)
    exact ⟨x_fn w, Finset.mem_image.mpr ⟨w, hw, rfl⟩⟩
  have hmax : ∀ x : EuclideanSpace ℝ (Fin n),
      ∃ z : EuclideanSpace ℝ (Fin n),
        (x ∈ Λ → z ∈ t ∧ x_fn z = x ∧ ∀ w ∈ t, x_fn w = x → r_fn w ≤ r_fn z) := by
    intro x
    by_cases hx : x ∈ Λ
    · have hfx_ne : (t.filter fun z ↦ x_fn z = x).Nonempty := by
        obtain ⟨z, hzt, hzx⟩ := Finset.mem_image.mp hx
        exact ⟨z, Finset.mem_filter.mpr ⟨hzt, hzx⟩⟩
      obtain ⟨z, hz_fil, hz_max⟩ := Finset.exists_max_image _ r_fn hfx_ne
      rw [Finset.mem_filter] at hz_fil
      refine ⟨z, fun _ ↦ ⟨hz_fil.1, hz_fil.2, fun w hwt hwx ↦ ?_⟩⟩
      exact hz_max w (Finset.mem_filter.mpr ⟨hwt, hwx⟩)
    · exact ⟨0, fun h ↦ (hx h).elim⟩
  choose z_star hz_star using hmax
  let r_map : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ r_fn (z_star x)
  let ρ_map : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ρ_fn (z_star x)
  refine ⟨Λ, r_map, ρ_map, hΛ_ne, ?_, ?_⟩
  · intro z hz
    obtain ⟨w, hwt, hzw⟩ := mem_iUnion₂.mp (ht_cov' hz)
    let x := x_fn w
    have hxΛ : x ∈ Λ := Finset.mem_image.mpr ⟨w, hwt, rfl⟩
    obtain ⟨_, hxz, hw_le⟩ := hz_star x hxΛ
    have hball_sub : ball (x_fn w) (r_fn w) ⊆ ball x (r_map x) := by
      dsimp only [x, r_map]
      exact ball_subset_ball (hw_le w hwt rfl)
    exact mem_iUnion₂.mpr ⟨x, hxΛ, hball_sub hzw⟩
  · intro x hx
    obtain ⟨hzt, hxz, _⟩ := hz_star x hx
    have hsp := h_spec (z_star x) (ht_front (z_star x) hzt)
    rw [hxz] at hsp
    exact ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2.2.1, hsp.2.2.2.2.2.2⟩

end BoundaryCover

/-! ### Boundary Neighborhood Interpolation and Theorem 2 (`Eq. (1.4)`, `Eq. (1.2)`) -/

section GlobalTheorem

/-- **Boundary neighborhood interpolation (`Theorem 2`, `main.tex:1231–1241`)**: for a bounded
`C²`-smooth connected open set `Ω ⊂ ℝⁿ` (`3 ≤ n`) and nonempty open `ω ⊆ Ω`, there exist an
open neighborhood `U` of `∂Ω`, `N₂ ≥ 1`, and `α₂ ∈ (0, 1)` such that on `Γ = Ω ∩ U` every
Coulomb heat solution `u` satisfies the quantitative boundary interpolation inequality from `ω`. -/
theorem boundary_neighborhood_interpolation {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hck : TauCeti.PDE.IsBoundedCkHolderDomain 2 0 (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (k : ℝ) {ω : Set (EuclideanSpace ℝ (Fin n))}
    (hω_open : IsOpen ω) (hω_ne : ω.Nonempty)
    (hω_sub : ω ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin n))),
      IsOpen U ∧ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))) ⊆ U ∧
      ∃ N₂ : ℝ, 1 ≤ N₂ ∧ ∃ α₂ : ℝ, α₂ ∈ Ioo (0 : ℝ) 1 ∧
        ∀ {T : ℝ}, 0 < T → T ≤ 1 →
          ∀ {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))},
            IsCoulombHeatSolutionOn hn Ω k T u →
            ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))) ∩ U, (u T x) ^ 2 ≤
              (N₂ * Real.exp (N₂ / T) * ∫ x in (Ω : Set _), (u 0 x) ^ 2) ^ (1 - α₂) *
                (∫ x in ω, (u T x) ^ 2) ^ α₂ := by
  classical
  obtain ⟨x₀, hx₀⟩ := hω_ne
  obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := Metric.isOpen_iff.mp hω_open x₀ hx₀
  have hball₀_Ω : ball x₀ r₀ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) := hr₀_ball.trans hω_sub
  obtain ⟨Λ, r, ρ, hΛ_ne, hcov, hΛ_prop⟩ := exists_finite_starConvex_boundary_cover hn hck
  let U : Set (EuclideanSpace ℝ (Fin n)) := ⋃ x ∈ Λ, ball x (r x)
  have hU_open : IsOpen U := isOpen_biUnion fun _ _ ↦ isOpen_ball
  have h_each : ∀ x : EuclideanSpace ℝ (Fin n),
      ∃ N_x : ℝ, 1 ≤ N_x ∧ ∃ α_x : ℝ, α_x ∈ Ioo (0 : ℝ) 1 ∧
        (x ∈ Λ → ∀ {T : ℝ}, 0 < T → T ≤ 1 →
          ∀ {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))},
            IsCoulombHeatSolutionOn hn Ω k T u →
            ∫ y in (Ω : Set _) ∩ ball x (r x), (u T y) ^ 2 ≤
              (N_x * Real.exp (N_x / T) * ∫ y in (Ω : Set _), (u 0 y) ^ 2) ^ (1 - α_x) *
                (∫ y in ω, (u T y) ^ 2) ^ α_x) := by
    intro x
    by_cases hxΛ : x ∈ Λ
    · obtain ⟨hx_mem, hρ_pos, hρr, hr1, h2ρ_sub, hstar⟩ := hΛ_prop x hxΛ
      obtain ⟨Na, hNa, hbd_all⟩ := interpolation_upto_boundary hn hck.isBounded k
        (R := r x) (δ := 1 / 2) (hρ_pos.trans hρr) hr1 (by norm_num) (by norm_num)
      obtain ⟨θ, hθ, hbd⟩ := hbd_all hρ_pos hρr
      obtain ⟨Nb, hNb, αb, hαb, hchain⟩ := interior_ball_chain_interpolation hn hck.isBounded
        hconn k hr₀_pos hρ_pos (hρr.le.trans hr1) hball₀_Ω h2ρ_sub
      let Nx : ℝ := max Na Nb
      have hNx : 1 ≤ Nx := hNa.trans (le_max_left _ _)
      let αx : ℝ := (1 - θ) * αb
      have h1θ : 1 - θ ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hθ.2, sub_lt_self _ hθ.1⟩
      have hαx : αx ∈ Ioo (0 : ℝ) 1 :=
        ⟨mul_pos h1θ.1 hαb.1, by nlinarith [h1θ.1, h1θ.2, hαb.1, hαb.2]⟩
      refine ⟨Nx, hNx, αx, hαx, fun _ {T} hT0 hT1 {u} hu ↦ ?_⟩
      have hball_ρ : ball x (ρ x) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
        (ball_subset_ball (by linarith)).trans h2ρ_sub
      have h1 := hbd hx_mem hball_ρ hstar hT0 hT1 hu
      have h2 := hchain hT0 hT1 hu
      have hE₀_nn : 0 ≤ ∫ y in (Ω : Set _), (u 0 y) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
      have hNa_le : Na ≤ Nx := le_max_left _ _
      have hNb_le : Nb ≤ Nx := le_max_right _ _
      have hlift1 : (Na * Real.exp (Na / T) * ∫ y in (Ω : Set _), (u 0 y) ^ 2) ^ θ ≤
          (Nx * Real.exp (Nx / T) * ∫ y in (Ω : Set _), (u 0 y) ^ 2) ^ θ := by
        have hexp : Real.exp (Na / T) ≤ Real.exp (Nx / T) :=
          Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hNa_le hT0.le)
        have hNa0 : 0 ≤ Na := by linarith
        refine Real.rpow_le_rpow (by positivity) (by gcongr) hθ.1.le
      have hlift2 : (Nb * Real.exp (Nb / T) * ∫ y in (Ω : Set _), (u 0 y) ^ 2) ^ (1 - αb) ≤
          (Nx * Real.exp (Nx / T) * ∫ y in (Ω : Set _), (u 0 y) ^ 2) ^ (1 - αb) := by
        have hexp : Real.exp (Nb / T) ≤ Real.exp (Nx / T) :=
          Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hNb_le hT0.le)
        have hNb0 : 0 ≤ Nb := by linarith
        refine Real.rpow_le_rpow (by positivity) (by gcongr) (sub_nonneg.mpr hαb.2.le)
      have h1' : ∫ y in (Ω : Set _) ∩ ball x (r x), (u T y) ^ 2 ≤
          (Nx * Real.exp (Nx / T) * ∫ y in (Ω : Set _), (u 0 y) ^ 2) ^ (1 - (1 - θ)) *
            (∫ y in ball x (ρ x), (u T y) ^ 2) ^ (1 - θ) := by
        rw [show 1 - (1 - θ) = θ by ring]
        exact h1.trans (mul_le_mul_of_nonneg_right hlift1
          (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _))
      have h2' : ∫ y in ball x (ρ x), (u T y) ^ 2 ≤
          (Nx * Real.exp (Nx / T) * ∫ y in (Ω : Set _), (u 0 y) ^ 2) ^ (1 - αb) *
            (∫ y in ball x₀ r₀, (u T y) ^ 2) ^ αb :=
        h2.trans (mul_le_mul_of_nonneg_right hlift2
          (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _))
      have hNx0 : 0 ≤ Nx := by linarith
      have hE_nn : 0 ≤ Nx * Real.exp (Nx / T) * ∫ y in (Ω : Set _), (u 0 y) ^ 2 := by positivity
      have hch := interpolation_chain_step (integral_nonneg fun _ ↦ sq_nonneg _)
        (integral_nonneg fun _ ↦ sq_nonneg _) hE_nn hαb h1θ h1' h2'
      have hmono_ω : ∫ y in ball x₀ r₀, (u T y) ^ 2 ≤ ∫ y in ω, (u T y) ^ 2 :=
        setIntegral_mono_set ((integrableOn_sq_of_lp_smooth Ω (u T)).mono_set hω_sub)
          (.of_forall fun _ ↦ sq_nonneg _) hr₀_ball.eventuallySubset
      have hrpow_ω : (∫ y in ball x₀ r₀, (u T y) ^ 2) ^ αx ≤
          (∫ y in ω, (u T y) ^ 2) ^ αx :=
        Real.rpow_le_rpow (integral_nonneg fun _ ↦ sq_nonneg _) hmono_ω hαx.1.le
      exact hch.trans (mul_le_mul_of_nonneg_left hrpow_ω (Real.rpow_nonneg hE_nn _))
    · exact ⟨1, le_rfl, 1 / 2, ⟨by norm_num, by norm_num⟩, fun h ↦ (hxΛ h).elim⟩
  choose N_i hN_i α_i hα_i h_each_est using h_each
  have hcov_U : (Ω : Set _) ∩ U ⊆ ⋃ x ∈ Λ, ((Ω : Set _) ∩ ball x (r x)) := by
    intro y ⟨hyΩ, hyU⟩
    obtain ⟨x, hxΛ, hyx⟩ := mem_iUnion₂.mp hyU
    exact mem_iUnion₂.mpr ⟨x, hxΛ, hyΩ, hyx⟩
  obtain ⟨N₂, hN₂, α₂, hα₂, hcomb⟩ := interpolation_combine_finset hn k Λ hΛ_ne N_i α_i
    (fun x _ ↦ le_trans zero_le_one (hN_i x)) (fun x _ ↦ hα_i x)
    (fun T u ↦ ∫ y in (Ω : Set _) ∩ U, (u T y) ^ 2)
    (fun x T u ↦ ∫ y in (Ω : Set _) ∩ ball x (r x), (u T y) ^ 2)
    (fun T u ↦ ∫ y in ω, (u T y) ^ 2)
    (fun {T} _ _ {u} _ ↦ setIntegral_sq_le_sum_finset_of_subset Λ
      (fun x ↦ (Ω : Set _) ∩ ball x (r x)) hcov_U
      (fun _ _ ↦ ⟨inter_subset_left, Ω.isOpen.measurableSet.inter measurableSet_ball⟩) (u T))
    (fun {_} _ _ {_} _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (fun {T} _ _ {u} _ ↦ setIntegral_mono_set (integrableOn_sq_of_lp_smooth Ω (u T))
      (.of_forall fun _ ↦ sq_nonneg _) hω_sub.eventuallySubset)
    (fun x hx {T} hT0 hT1 {u} hu ↦ h_each_est x hx hT0 hT1 hu)
  exact ⟨U, hU_open, hcov, N₂, hN₂, α₂, hα₂, hcomb⟩

/-- **Theorem 2 (`Eq. (1.4)`, `main.tex:185–195`)**: for `3 ≤ n`, any bounded
`C²`-smooth connected open domain `Ω ⊂ ℝⁿ`, any nonempty open subset `ω ⊆ Ω`, and `k : ℝ`, there
exist `N ≥ 1` and `α ∈ (0, 1)` independent of `T ∈ (0, 1]` and the solution `u` such that
`∫_Ω |u(x, T)|² dx ≤ (∫_ω |u(x, T)|² dx)^α (N exp(N / T) ∫_Ω |u(x, 0)|² dx)^{1 - α}`. -/
theorem global {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hck : TauCeti.PDE.IsBoundedCkHolderDomain 2 0 (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (k : ℝ) {ω : Set (EuclideanSpace ℝ (Fin n))}
    (hω_open : IsOpen ω) (hω_ne : ω.Nonempty)
    (hω_sub : ω ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ N : ℝ, 1 ≤ N ∧ ∃ α : ℝ, α ∈ Ioo (0 : ℝ) 1 ∧
      ∀ {T : ℝ}, 0 < T → T ≤ 1 →
        ∀ {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))},
          IsCoulombHeatSolutionOn hn Ω k T u →
          ∫ x in (Ω : Set _), (u T x) ^ 2 ≤
            (∫ x in ω, (u T x) ^ 2) ^ α *
              (N * Real.exp (N / T) * ∫ x in (Ω : Set _), (u 0 x) ^ 2) ^ (1 - α) := by
  obtain ⟨U, hU_open, hU_cov, N₂, hN₂, α₂, hα₂, hbd_est⟩ :=
    boundary_neighborhood_interpolation hn hck hconn k hω_open hω_ne hω_sub
  let Γ : Set (EuclideanSpace ℝ (Fin n)) := (Ω : Set _) ∩ U
  let K₁ : Set (EuclideanSpace ℝ (Fin n)) := closure (Ω : Set _) \ U
  obtain ⟨R, hR⟩ := hck.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  have hcl_comp : IsCompact (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).of_isClosed_subset isClosed_closure
      (closure_minimal hR isClosed_closedBall)
  have hK₁_comp : IsCompact K₁ := hcl_comp.diff hU_open
  have hK₁_sub : K₁ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
    intro y ⟨hy_cl, hy_nU⟩
    have hy_nfr : y ∉ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
      fun h ↦ hy_nU (hU_cov h)
    rw [← closure_sdiff_interior, Ω.isOpen.interior_eq, Set.mem_sdiff] at hy_nfr
    by_contra hy_nΩ
    exact hy_nfr ⟨hy_cl, hy_nΩ⟩
  obtain ⟨N₁, hN₁, α₁, hα₁, hint_est⟩ := compact_interior_interpolation hn hck.isBounded hconn k
    hK₁_comp hK₁_sub hω_sub (by rwa [hω_open.interior_eq])
  let A : Fin 2 → Set (EuclideanSpace ℝ (Fin n)) := fun i ↦ if i = 0 then Γ else K₁
  let N_i : Fin 2 → ℝ := fun i ↦ if i = 0 then N₂ else N₁
  let α_i : Fin 2 → ℝ := fun i ↦ if i = 0 then α₂ else α₁
  have hcov_Ω : (Ω : Set _) ⊆ ⋃ i ∈ (Finset.univ : Finset (Fin 2)), A i := by
    intro y hyΩ
    by_cases hyU : y ∈ U
    · exact mem_iUnion₂.mpr ⟨0, Finset.mem_univ 0, by simp [A, Γ, hyΩ, hyU]⟩
    · exact mem_iUnion₂.mpr ⟨1, Finset.mem_univ 1, by simp [A, K₁, subset_closure hyΩ, hyU]⟩
  have hA_meas : ∀ i ∈ (Finset.univ : Finset (Fin 2)),
      A i ⊆ (Ω : Set _) ∧ MeasurableSet (A i) := by
    intro i _
    fin_cases i
    · exact ⟨inter_subset_left, (Ω.isOpen.inter hU_open).measurableSet⟩
    · exact ⟨hK₁_sub, (isClosed_closure.sdiff hU_open).measurableSet⟩
  obtain ⟨N, hN, α, hα, hcomb⟩ := interpolation_combine_finset hn k Finset.univ Finset.univ_nonempty
    N_i α_i
    (fun i _ ↦ by fin_cases i <;> [exact le_trans zero_le_one hN₂; exact le_trans zero_le_one hN₁])
    (fun i _ ↦ by fin_cases i <;> [exact hα₂; exact hα₁])
    (fun T u ↦ ∫ x in (Ω : Set _), (u T x) ^ 2)
    (fun i T u ↦ ∫ x in A i, (u T x) ^ 2)
    (fun T u ↦ ∫ x in ω, (u T x) ^ 2)
    (fun {T} _ _ {u} _ ↦ setIntegral_sq_le_sum_finset_of_subset Finset.univ A hcov_Ω hA_meas (u T))
    (fun {_} _ _ {_} _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (fun {T} _ _ {u} _ ↦ setIntegral_mono_set (integrableOn_sq_of_lp_smooth Ω (u T))
      (.of_forall fun _ ↦ sq_nonneg _) hω_sub.eventuallySubset)
    (fun i _ {T} hT0 hT1 {u} hu ↦ by
      fin_cases i
      · exact hbd_est hT0 hT1 hu
      · exact hint_est hT0 hT1 hu)
  refine ⟨N, hN, α, hα, fun {T} hT0 hT1 {u} hu ↦ ?_⟩
  simpa only [mul_comm] using hcomb hT0 hT1 hu

/-- Global-solution specialization of **Theorem 2 (`Eq. (1.4)`)** for
`IsCoulombHeatSolution hn Ω k u` and `0 < T ≤ 1`. -/
theorem global_of_isCoulombHeatSolution {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hck : TauCeti.PDE.IsBoundedCkHolderDomain 2 0 (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (k : ℝ) {ω : Set (EuclideanSpace ℝ (Fin n))}
    (hω_open : IsOpen ω) (hω_ne : ω.Nonempty)
    (hω_sub : ω ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ N : ℝ, 1 ≤ N ∧ ∃ α : ℝ, α ∈ Ioo (0 : ℝ) 1 ∧
      ∀ {T : ℝ}, 0 < T → T ≤ 1 →
        ∀ {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))},
          IsCoulombHeatSolution hn Ω k u →
          ∫ x in (Ω : Set _), (u T x) ^ 2 ≤
            (∫ x in ω, (u T x) ^ 2) ^ α *
              (N * Real.exp (N / T) * ∫ x in (Ω : Set _), (u 0 x) ^ 2) ^ (1 - α) := by
  obtain ⟨N, hN, α, hα, hmain⟩ := global hn hck hconn k hω_open hω_ne hω_sub
  exact ⟨N, hN, α, hα, fun {T} hT0 hT1 {u} hu ↦ hmain hT0 hT1 (hu.on hT0)⟩

/-- **Equation `Eq. (1.2)` (`main.tex:131–137`)**: `L²`-norm quantitative unique
continuation on a bounded `C²`-smooth connected domain `Ω ⊂ ℝⁿ` (`3 ≤ n`) with
`α = α(Ω, ω, k, n) ∈ (0, 1)` and `N = N(Ω, ω, k, n, T) ≥ 1`. -/
theorem quantitative_ucp_eq_6172 {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hck : TauCeti.PDE.IsBoundedCkHolderDomain 2 0 (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (k : ℝ) {ω : Set (EuclideanSpace ℝ (Fin n))}
    (hω_open : IsOpen ω) (hω_ne : ω.Nonempty)
    (hω_sub : ω ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ α : ℝ, α ∈ Ioo (0 : ℝ) 1 ∧
      ∀ {T : ℝ}, 0 < T → T ≤ 1 →
        ∃ N : ℝ, 1 ≤ N ∧
          ∀ {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))},
            IsCoulombHeatSolutionOn hn Ω k T u →
            ‖u T‖ ≤ (Real.sqrt (∫ x in ω, (u T x) ^ 2)) ^ α * (N * ‖u 0‖) ^ (1 - α) := by
  obtain ⟨N₀, hN₀, α, hα, hglob⟩ := global hn hck hconn k hω_open hω_ne hω_sub
  refine ⟨α, hα, fun {T} hT0 hT1 ↦ ?_⟩
  let N : ℝ := Real.sqrt (N₀ * Real.exp (N₀ / T))
  have hNT_ge1 : 1 ≤ N := by
    have h1 : 1 ≤ N₀ * Real.exp (N₀ / T) := by
      have hexp : 1 ≤ Real.exp (N₀ / T) := Real.one_le_exp (div_nonneg (by linarith) hT0.le)
      nlinarith
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (N₀ * Real.exp (N₀ / T)) := Real.sqrt_le_sqrt h1
  refine ⟨N, hNT_ge1, fun {u} hu ↦ ?_⟩
  have h_est := hglob hT0 hT1 hu
  rw [← norm_sq_eq_setIntegral_sq_smooth Ω (u T), ← norm_sq_eq_setIntegral_sq_smooth Ω (u 0)]
    at h_est
  let Y : ℝ := Real.sqrt (∫ x in ω, (u T x) ^ 2)
  have hY_nn : 0 ≤ Y := Real.sqrt_nonneg _
  have hY_sq : ∫ x in ω, (u T x) ^ 2 = Y ^ 2 :=
    (Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)).symm
  have hN_sq : N₀ * Real.exp (N₀ / T) = N ^ 2 := by
    have hnn : 0 ≤ N₀ * Real.exp (N₀ / T) := by positivity
    exact (Real.sq_sqrt hnn).symm
  have hrpow_sq : ∀ {a p : ℝ}, 0 ≤ a → (a ^ 2) ^ p = (a ^ p) ^ 2 := fun {a p} ha ↦ by
    rw [← Real.rpow_natCast a 2, ← Real.rpow_mul ha, mul_comm, Real.rpow_mul ha, Real.rpow_natCast]
  have h_rhs_eq : (∫ x in ω, (u T x) ^ 2) ^ α *
        (N₀ * Real.exp (N₀ / T) * ‖u 0‖ ^ 2) ^ (1 - α) =
      (Y ^ α * (N * ‖u 0‖) ^ (1 - α)) ^ 2 := by
    rw [hY_sq, hN_sq, ← mul_pow, hrpow_sq hY_nn, hrpow_sq (by positivity), ← mul_pow]
  rw [h_rhs_eq] at h_est
  have h_out : ‖u T‖ ≤ Y ^ α * (N * ‖u 0‖) ^ (1 - α) :=
    (sq_le_sq₀ (norm_nonneg (u T)) (mul_nonneg (Real.rpow_nonneg hY_nn α)
      (Real.rpow_nonneg (mul_nonneg (zero_le_one.trans hNT_ge1) (norm_nonneg (u 0)))
        (1 - α)))).mp h_est
  exact h_out

/-- Unique continuation on a bounded `C²`-smooth connected domain `Ω ⊂ ℝⁿ` (`3 ≤ n`): if
`∫_ω (u T)² = 0` on a nonempty open subset `ω ⊆ Ω`, then `u t = 0` for all `t ∈ [0, T]`. -/
theorem eq_zero_of_isCoulombHeatSolutionOn_integral_eq_zero_of_c2 {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hck : TauCeti.PDE.IsBoundedCkHolderDomain 2 0 (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {k T : ℝ} (hT0 : 0 < T) (hT1 : T ≤ 1) {ω : Set (EuclideanSpace ℝ (Fin n))}
    (hω_open : IsOpen ω) (hω_ne : ω.Nonempty)
    (hω_sub : ω ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hu : IsCoulombHeatSolutionOn hn Ω k T u)
    (hzero : ∫ x in ω, (u T x) ^ 2 = 0) :
    ∀ t ∈ Icc 0 T, u t = 0 := by
  obtain ⟨N, _, α, hα, hglob⟩ := global hn hck hconn k hω_open hω_ne hω_sub
  have h_est := hglob hT0 hT1 hu
  rw [hzero, Real.zero_rpow hα.1.ne', zero_mul, ← norm_sq_eq_setIntegral_sq_smooth Ω (u T)]
    at h_est
  have huT : u T = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h_est (sq_nonneg _)))
  obtain ⟨_, _, _, _, _, _, _, _, _, hback⟩ :=
    isCoulombHeatSolutionOn_smoothing_and_bounds hck.isBounded hu
  exact hback huT

/-- Almost-everywhere open-subset unique continuation on a bounded `C²`-smooth connected domain
`Ω ⊂ ℝⁿ` (`3 ≤ n`). -/
theorem eq_zero_of_isCoulombHeatSolutionOn_ae_zero_of_c2 {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hck : TauCeti.PDE.IsBoundedCkHolderDomain 2 0 (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {k T : ℝ} (hT0 : 0 < T) (hT1 : T ≤ 1) {ω : Set (EuclideanSpace ℝ (Fin n))}
    (hω_open : IsOpen ω) (hω_ne : ω.Nonempty)
    (hω_sub : ω ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hu : IsCoulombHeatSolutionOn hn Ω k T u)
    (hzero : u T =ᵐ[volume.restrict ω] 0) :
    ∀ t ∈ Icc 0 T, u t = 0 := by
  refine eq_zero_of_isCoulombHeatSolutionOn_integral_eq_zero_of_c2 hn hck hconn hT0 hT1
    hω_open hω_ne hω_sub hu (integral_eq_zero_of_ae ?_)
  filter_upwards [hzero] with x hx
  simp [hx]

end GlobalTheorem

/-! ### Remark 2 (`main.tex:699–708`): EFV Doubling Property and Infinite-Order Vanishing UCP -/

section Remark2Doubling

/-- **Remark 2 (EFV doubling property, `main.tex:699–707`)**: on a bounded convex domain `Ω ⊂ ℝⁿ`
(`3 ≤ n`), for any Coulomb heat solution `u` on `[0, T]` (`0 < T ≤ 1`), there exists `C > 0`
independent of `r` and `x₀` such that `∫_{B_{2r}(x₀)} (u T)² ≤ C ∫_{B_r(x₀)} (u T)²` for all
`r > 0` and `x₀` with `B_{2r}(x₀) ⊆ Ω`. -/
theorem doubling_ball_of_isCoulombHeatSolutionOn {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hconv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {k T : ℝ} (hT0 : 0 < T) (hT1 : T ≤ 1)
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hu : IsCoulombHeatSolutionOn hn Ω k T u) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {x₀ : EuclideanSpace ℝ (Fin n)} {r : ℝ},
        0 < r → ball x₀ (2 * r) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
        ∫ x in ball x₀ (2 * r), (u T x) ^ 2 ≤ C * ∫ x in ball x₀ r, (u T x) ^ 2 := by
  by_cases hu0 : u 0 = 0
  · refine ⟨1, zero_lt_one, fun {x₀ r} _ hball2 ↦ ?_⟩
    have hle := norm_sq_le_exp_mul_of_isCoulombHeatSolutionOn hu le_rfl hT0.le le_rfl
    rw [hu0, norm_zero, zero_pow two_ne_zero, mul_zero] at hle
    have huT : u T = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
    have hae : (u T : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] 0 := by
      rw [huT]; exact Lp.coeFn_zero ℝ 2 _
    have hzero : ∫ x in ball x₀ (2 * r), (u T x) ^ 2 = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae.filter_mono (ae_mono (Measure.restrict_mono hball2 le_rfl))] with x hx
      simp [hx]
    rw [hzero, one_mul]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  · have hne_T : u T ≠ 0 :=
      ne_zero_of_isCoulombHeatSolutionOn_initial_ne_zero hΩ hu hu0 ⟨hT0.le, le_rfl⟩
    let RΩ : ℝ := Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n)))
    let D : ℝ := Real.log (‖u 0‖ ^ 2 / ‖u T‖ ^ 2) + convexConstantC n RΩ k T
    have hμ : 0 < hardyMuStar n := hardyMuStar_pos hn
    have hnorm0_pos : 0 < ‖u 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu0)
    have hnormT_pos : 0 < ‖u T‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne_T)
    have hfwd := norm_sq_le_exp_mul_of_isCoulombHeatSolutionOn hu le_rfl hT0.le le_rfl
    have hexp_fwd : Real.exp (k ^ 2 / hardyMuStar n * (T - 0)) ≤ Real.exp (4 * k ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      have hk_le : k ^ 2 / hardyMuStar n ≤ 4 * k ^ 2 := by
        calc k ^ 2 / hardyMuStar n = k ^ 2 * (1 / hardyMuStar n) := by ring
          _ ≤ k ^ 2 * 4 := mul_le_mul_of_nonneg_left (inv_hardyMuStar_le_four hn) (sq_nonneg k)
          _ = 4 * k ^ 2 := by ring
      calc k ^ 2 / hardyMuStar n * (T - 0)
          ≤ (4 * k ^ 2) * 1 := mul_le_mul hk_le (by linarith) (by linarith) (by positivity)
        _ = 4 * k ^ 2 := mul_one _
    have hlog_lb : -(4 * k ^ 2) ≤ Real.log (‖u 0‖ ^ 2 / ‖u T‖ ^ 2) := by
      have h1 : ‖u T‖ ^ 2 ≤ Real.exp (4 * k ^ 2) * ‖u 0‖ ^ 2 :=
        hfwd.trans (mul_le_mul_of_nonneg_right hexp_fwd hnorm0_pos.le)
      have h2 : Real.exp (-(4 * k ^ 2)) ≤ ‖u 0‖ ^ 2 / ‖u T‖ ^ 2 := by
        rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) hnormT_pos]
        linarith
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h2
    have hCk_pos : 0 < MeasureTheory.improvedHardyConst (2 * |k|) 1 :=
      MeasureTheory.improvedHardyConst_pos (by positivity) ⟨zero_lt_one, one_lt_two⟩
    have hD_lb : RΩ ^ 2 / (2 * T) + 1 ≤ D := by
      dsimp only [D]
      rw [convexConstantC_apply, convexConstantK_apply]
      nlinarith [Nat.cast_nonneg (α := ℝ) n, div_nonneg (sq_nonneg k) hμ.le]
    have hD_pos : 0 < D := by
      have : 0 ≤ RΩ ^ 2 / (2 * T) := by positivity
      linarith
    let C : ℝ := 2 * Real.exp (128 * Real.exp (k ^ 2 / hardyMuStar n) * D)
    refine ⟨C, by positivity, fun {x₀ r} hr hball2 ↦ ?_⟩
    have hx₀ : x₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) := hball2 (mem_ball_self (by positivity))
    have hball_r : ball x₀ r ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
      (ball_subset_ball (by linarith)).trans hball2
    have hdiam : 2 * (2 * r) ≤ RΩ :=
      two_mul_le_diam_of_ball_subset hn hΩ (by positivity) hball2
    have h16r : 16 * r ^ 2 ≤ RΩ ^ 2 := by nlinarith
    let lam₀ : ℝ := (r ^ 2 / 128) * Real.exp (-(k ^ 2 / hardyMuStar n)) / D
    have hlam₀_pos : 0 < lam₀ := by positivity
    have hlam₀_le : lam₀ ≤ T := by
      have hexp_le : Real.exp (-(k ^ 2 / hardyMuStar n)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      have h2r_le_D : 8 * r ^ 2 / T ≤ D := by
        calc 8 * r ^ 2 / T = (16 * r ^ 2) / (2 * T) := by ring
          _ ≤ RΩ ^ 2 / (2 * T) := div_le_div_of_nonneg_right h16r (by positivity)
          _ ≤ D := by linarith
      calc lam₀ ≤ (r ^ 2 / 128) * 1 / (8 * r ^ 2 / T) := by dsimp only [lam₀]; gcongr
        _ = T / 1024 := by field_simp [hr.ne', hT0.ne']; ring
        _ ≤ T := by linarith
    have hpei := peiweightestimate hn hΩ hconv hx₀ hlam₀_pos hlam₀_le hT1 hr hball_r hu
    have hhalf_coef : (64 * lam₀ / r ^ 2) * Real.exp (k ^ 2 / hardyMuStar n) * D = 1 / 2 := by
      dsimp only [lam₀]
      rw [Real.exp_neg]
      field_simp [hr.ne', hD_pos.ne', (Real.exp_pos (k ^ 2 / hardyMuStar n)).ne']
      ring
    change ∫ x in (Ω : Set _), (u T x) ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam₀)) ≤
      (∫ x in ball x₀ r, (u T x) ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam₀))) +
        (64 * lam₀ / r ^ 2) * Real.exp (k ^ 2 / hardyMuStar n) * D *
          ∫ x in (Ω : Set _), (u T x) ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam₀)) at hpei
    rw [hhalf_coef] at hpei
    have hJ_le : ∫ x in (Ω : Set _), (u T x) ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam₀)) ≤
        2 * ∫ x in ball x₀ r, (u T x) ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam₀)) := by
      linarith
    let E : ℝ := 128 * Real.exp (k ^ 2 / hardyMuStar n) * D
    have hE_eq : (2 * r) ^ 2 / (4 * lam₀) = E := by
      dsimp only [lam₀, E]
      rw [Real.exp_neg]
      field_simp [hr.ne', hD_pos.ne', (Real.exp_pos (k ^ 2 / hardyMuStar n)).ne']
      ring
    have hi_sqΩ := integrableOn_sq_of_lp_smooth Ω (u T)
    have hi_expΩ : IntegrableOn
        (fun x ↦ (u T x) ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam₀)))
        (Ω : Set _) volume := by
      refine hi_sqΩ.mono' (hi_sqΩ.aestronglyMeasurable.mul
        (Real.continuous_exp.comp (((continuous_id.sub continuous_const).norm.pow 2).neg.div_const
          (4 * lam₀))).aestronglyMeasurable) (.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
      exact mul_le_of_le_one_right (sq_nonneg _) (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
    have hJ2r_lb : Real.exp (-E) * ∫ x in ball x₀ (2 * r), (u T x) ^ 2 ≤
        ∫ x in ball x₀ (2 * r), (u T x) ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam₀)) := by
      rw [← integral_const_mul]
      refine integral_mono_ae ((hi_sqΩ.mono_set hball2).const_mul _)
        (hi_expΩ.mono_set hball2) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      have hx_norm : ‖x - x₀‖ < 2 * r := by simpa [dist_eq_norm] using hx
      have hx_sq : ‖x - x₀‖ ^ 2 ≤ (2 * r) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx_norm.le 2
      have harg : -E ≤ -‖x - x₀‖ ^ 2 / (4 * lam₀) := by
        rw [← hE_eq, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_right hx_sq (by positivity)
      exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr harg) (sq_nonneg _)).trans_eq
        (mul_comm _ _)
    have hJ2r_ub : ∫ x in ball x₀ (2 * r), (u T x) ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam₀)) ≤
        ∫ x in (Ω : Set _), (u T x) ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam₀)) :=
      setIntegral_mono_set hi_expΩ (.of_forall fun _ ↦ mul_nonneg (sq_nonneg _)
        (Real.exp_pos _).le) hball2.eventuallySubset
    have hJr_ub : ∫ x in ball x₀ r, (u T x) ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam₀)) ≤
        ∫ x in ball x₀ r, (u T x) ^ 2 := by
      refine integral_mono (hi_expΩ.mono_set hball_r) (hi_sqΩ.mono_set hball_r) fun x ↦ ?_
      exact mul_le_of_le_one_right (sq_nonneg _) (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
    have h1 : Real.exp (-E) * ∫ x in ball x₀ (2 * r), (u T x) ^ 2 ≤
        2 * ∫ x in ball x₀ r, (u T x) ^ 2 :=
      hJ2r_lb.trans (hJ2r_ub.trans (hJ_le.trans (mul_le_mul_of_nonneg_left hJr_ub zero_le_two)))
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos E).le
    calc ∫ x in ball x₀ (2 * r), (u T x) ^ 2
        = (Real.exp E * Real.exp (-E)) * ∫ x in ball x₀ (2 * r), (u T x) ^ 2 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp E * (2 * ∫ x in ball x₀ r, (u T x) ^ 2) := by
          simpa only [mul_assoc] using h2
      _ = C * ∫ x in ball x₀ r, (u T x) ^ 2 := by dsimp only [C, E]; ring

/-- **Remark 2 (space-like strong unique continuation via infinite-order vanishing,
`main.tex:117–122`, `main.tex:707–708`)**: if a Coulomb heat solution `u` on a bounded convex domain
`Ω ⊂ ℝⁿ` (`3 ≤ n`) vanishes of infinite order at some `x₀ ∈ Ω` at time `T ∈ (0, 1]`, then
`u t = 0` for all `t ∈ [0, T]`. -/
theorem eq_zero_of_isCoulombHeatSolutionOn_vanishes_of_infinite_order {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hconv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {k T : ℝ} (hT0 : 0 < T) (hT1 : T ≤ 1)
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hu : IsCoulombHeatSolutionOn hn Ω k T u)
    (hvan : ∀ m : ℕ, (fun r : ℝ ↦ ∫ x in ball x₀ r, (u T x) ^ 2) =o[𝓝[>] 0] fun r ↦ r ^ m) :
    ∀ t ∈ Icc 0 T, u t = 0 := by
  by_contra hne
  have hu0 : u 0 ≠ 0 := by
    intro hz
    have hle := norm_sq_le_exp_mul_of_isCoulombHeatSolutionOn hu le_rfl hT0.le le_rfl
    rw [hz, norm_zero, zero_pow two_ne_zero, mul_zero] at hle
    have huT : u T = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
    obtain ⟨_, _, _, _, _, _, _, _, _, hback⟩ :=
      isCoulombHeatSolutionOn_smoothing_and_bounds hΩ hu
    exact hne (hback huT)
  obtain ⟨R, hR_pos, hR_ball⟩ := Metric.isOpen_iff.mp Ω.isOpen x₀ hx₀
  have hI_R_pos : 0 < ∫ x in ball x₀ R, (u T x) ^ 2 :=
    setIntegral_ball_pos_of_initial_ne_zero hn hΩ hconv hx₀ hR_pos hR_ball hT1 hu hu0
  obtain ⟨C, hC_pos, hdoub⟩ := doubling_ball_of_isCoulombHeatSolutionOn hn hΩ hconv hT0 hT1 hu
  obtain ⟨m, hm⟩ := exists_nat_gt C
  have hiter : ∀ j : ℕ,
      ∫ x in ball x₀ R, (u T x) ^ 2 ≤ C ^ j * ∫ x in ball x₀ (R / 2 ^ j), (u T x) ^ 2 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hj_pos : 0 < R / 2 ^ (j + 1) := by positivity
      have h2j_eq : 2 * (R / 2 ^ (j + 1)) = R / 2 ^ j := by ring
      have hball2 : ball x₀ (2 * (R / 2 ^ (j + 1))) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
        rw [h2j_eq]
        refine (ball_subset_ball ?_).trans hR_ball
        exact div_le_self hR_pos.le (one_le_pow₀ one_le_two)
      have hstep := hdoub hj_pos hball2
      rw [h2j_eq] at hstep
      calc ∫ x in ball x₀ R, (u T x) ^ 2
          ≤ C ^ j * ∫ x in ball x₀ (R / 2 ^ j), (u T x) ^ 2 := ih
        _ ≤ C ^ j * (C * ∫ x in ball x₀ (R / 2 ^ (j + 1)), (u T x) ^ 2) :=
            mul_le_mul_of_nonneg_left hstep (pow_nonneg hC_pos.le j)
        _ = C ^ (j + 1) * ∫ x in ball x₀ (R / 2 ^ (j + 1)), (u T x) ^ 2 := by ring
  have hlittle := (Asymptotics.isLittleO_iff.mp (hvan m)) zero_lt_one
  rw [eventually_nhdsWithin_iff] at hlittle
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hlittle
  have h_tendsto : Tendsto (fun j : ℕ ↦ R / 2 ^ j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  obtain ⟨J₀, hJ₀⟩ := (Metric.tendsto_atTop.mp h_tendsto) δ hδ_pos
  have hm2 : C < (2 : ℝ) ^ m := hm.trans (by exact_mod_cast Nat.lt_two_pow_self)
  have hbase_lt : C / (2 : ℝ) ^ m < 1 := (div_lt_one (by positivity)).mpr hm2
  have h_pow_tendsto : Tendsto (fun j : ℕ ↦ R ^ m * (C / (2 : ℝ) ^ m) ^ j) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hbase_lt)
  obtain ⟨J₁, hJ₁⟩ := (Metric.tendsto_atTop.mp h_pow_tendsto)
    (∫ x in ball x₀ R, (u T x) ^ 2) hI_R_pos
  let j : ℕ := max J₀ J₁
  have hrj_pos : 0 < R / 2 ^ j := by positivity
  have hrj_dist : dist (R / 2 ^ j) 0 < δ := hJ₀ j (le_max_left J₀ J₁)
  have hbd_rj : ∫ x in ball x₀ (R / 2 ^ j), (u T x) ^ 2 ≤ (R / 2 ^ j) ^ m := by
    have h := hδ hrj_dist hrj_pos
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _), one_mul,
      Real.norm_of_nonneg (pow_nonneg hrj_pos.le m)] at h
    exact h
  have hI_le : ∫ x in ball x₀ R, (u T x) ^ 2 ≤ R ^ m * (C / (2 : ℝ) ^ m) ^ j := by
    have hpow_eq : C ^ j * (R / 2 ^ j) ^ m = R ^ m * (C / (2 : ℝ) ^ m) ^ j := by
      rw [div_pow, ← pow_mul, mul_comm j m, pow_mul, div_pow]; ring
    calc ∫ x in ball x₀ R, (u T x) ^ 2
        ≤ C ^ j * ∫ x in ball x₀ (R / 2 ^ j), (u T x) ^ 2 := hiter j
      _ ≤ C ^ j * (R / 2 ^ j) ^ m := mul_le_mul_of_nonneg_left hbd_rj (pow_nonneg hC_pos.le j)
      _ = R ^ m * (C / (2 : ℝ) ^ m) ^ j := hpow_eq
  have hI_lt : R ^ m * (C / (2 : ℝ) ^ m) ^ j < ∫ x in ball x₀ R, (u T x) ^ 2 := by
    have h := hJ₁ j (le_max_right J₀ J₁)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h
  linarith

end Remark2Doubling

/-! ### Intended-Domain Non-Vacuity Witness -/

section Witness

/-- Joint non-vacuity witness on `Ω = B₂(0) ⊂ ℝ³`, `ω = B₁(0) ⊆ Ω`, `k = 1`, `T = 1`, showing
all hypotheses of `global`, `quantitative_ucp_eq_6172`, and
`doubling_ball_of_isCoulombHeatSolutionOn` hold simultaneously on a nonzero global solution. -/
theorem exists_global_c2_witness :
    let Ω : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨ball 0 2, isOpen_ball⟩
    let ω : Set (EuclideanSpace ℝ (Fin 3)) := ball 0 1
    ∃ (N α C : ℝ) (u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))),
      1 ≤ N ∧ α ∈ Ioo (0 : ℝ) 1 ∧ 0 < C ∧
      IsOpen ω ∧ ω.Nonempty ∧ ω ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 3))) ∧
      IsCoulombHeatSolution (by decide : 3 ≤ 3) Ω 1 u ∧ u 0 ≠ 0 ∧ u 1 ≠ 0 ∧
      ∫ x in (Ω : Set _), (u 1 x) ^ 2 ≤
        (∫ x in ω, (u 1 x) ^ 2) ^ α *
          (N * Real.exp (N / 1) * ∫ x in (Ω : Set _), (u 0 x) ^ 2) ^ (1 - α) ∧
      (∀ {x₀ : EuclideanSpace ℝ (Fin 3)} {r : ℝ},
        0 < r → ball x₀ (2 * r) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 3))) →
        ∫ x in ball x₀ (2 * r), (u 1 x) ^ 2 ≤ C * ∫ x in ball x₀ r, (u 1 x) ^ 2) := by
  let Ω : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨ball 0 2, isOpen_ball⟩
  let ω : Set (EuclideanSpace ℝ (Fin 3)) := ball 0 1
  obtain ⟨hbdd, hconv, hck, hconn, _, u, hu, hu0, hu1⟩ :=
    exists_nontrivial_coulombHeatSolution_ball3
  have hω_open : IsOpen ω := isOpen_ball
  have hω_ne : ω.Nonempty := ⟨0, mem_ball_self zero_lt_one⟩
  have hω_sub : ω ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 3))) := ball_subset_ball (by norm_num)
  obtain ⟨N, hN, α, hα, hglob⟩ := global_of_isCoulombHeatSolution (by decide : 3 ≤ 3)
    hck hconn 1 hω_open hω_ne hω_sub
  obtain ⟨C, hC, hdoub⟩ := doubling_ball_of_isCoulombHeatSolutionOn (by decide : 3 ≤ 3)
    hbdd hconv zero_lt_one le_rfl (hu.on zero_lt_one)
  exact ⟨N, α, C, u, hN, hα, hC, hω_open, hω_ne, hω_sub, hu, hu0, hu1,
    hglob zero_lt_one le_rfl hu, hdoub⟩

end Witness

end Papers.arxiv_1707_07744

end
