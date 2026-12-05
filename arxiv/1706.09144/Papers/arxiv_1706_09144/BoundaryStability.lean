module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Absos Ali Shaikh, Harekrishna Das, and
   Nijamuddin Ali, "Study of LG-Holling type III predator-prey model with disease in predator",
   arXiv:1706.09144 (v1, 2017-06-28), https://arxiv.org/abs/1706.09144. Original paper copyright
   (c) 2017 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.ODE.LocalStability
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Papers.arxiv_1706_09144.Equilibria

import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.Analysis.ODE.SpectralInstability
import Papers.arxiv_1706_09144.ExistenceBoundedness

/-!
# Boundary Equilibrium Jacobians, Instability, and Local Asymptotic Stability

Exact Jacobian matrices, characteristic polynomial factorizations, eigenvalue root evaluations,
nonlinear Lyapunov instability, positive-orthant escape, Hurwitz stability, and local exponential
asymptotic stability for the seven boundary equilibria `E₀`–`E₆` of the Leslie–Gower Holling
type-III eco-epidemiological model (Shaikh, Das, and Ali, `arXiv:1706.09144`, Section 4).

## Main declarations

* **`E₀`–`E₄`**: `jacobian_eqZero`–`jacobian_eqFour`, `charpoly_jacobian_eqZero`–
  `charpoly_jacobian_eqFour`, eigenvalue roots, `not_isLyapunovStable_eqZero`–
  `not_isLyapunovStable_eqFour`, and positive-orthant escape `exists_posOrthant_exit_eqZero`–
  `exists_posOrthant_exit_eqFour`.
* **`E₅(x₅, y₅, 0)`**: `eqFiveJacobian`, `jacobian_eqFive`, `charpoly_eqFiveJacobian`,
  `charpoly_jacobian_eqFive`, `isHurwitzStable_jacobian_eqFive`,
  `isLocallyAsymptoticallyStable_eqFive`, `exists_ball_localExpDecay_eqFive`, and instability
  converses `not_isLyapunovStable_eqFive_of_m₃₃_pos`,
  `not_isLyapunovStable_eqFive_of_block_det_neg`, `not_isLyapunovStable_eqFive_of_block_trace_pos`.
* **`E₆(x₆, 0, z₆)`**: `eqSixJacobian`, `jacobian_eqSix`, `charpoly_eqSixJacobian`,
  `charpoly_jacobian_eqSix`, `isHurwitzStable_jacobian_eqSix`,
  `isLocallyAsymptoticallyStable_eqSix`, `exists_ball_localExpDecay_eqSix`, and instability
  converses `not_isLyapunovStable_eqSix_of_m₂₂_pos`,
  `not_isLyapunovStable_eqSix_of_block_det_neg`, `not_isLyapunovStable_eqSix_of_block_trace_pos`.

## Source correspondence

Anchored to `AASK_HKD_NA.tex`:
- Section 4.1–4.5 (`E₀`–`E₄`, L247–298): `jacobian_eqZero`–`jacobian_eqFour`,
  `charpoly_jacobian_eqZero`–`charpoly_jacobian_eqFour`, eigenvalue root evaluations,
  `not_isLyapunovStable_eqZero`–`not_isLyapunovStable_eqFour`,
  `exists_posOrthant_exit_eqZero`–`exists_posOrthant_exit_eqFour`.
- Section 4.6 (`E₅`, `\label{E_5}`, L300–315): `eqFiveJacobian`–`charpoly_jacobian_eqFive`,
  `isHurwitzStable_jacobian_eqFive`–`not_isLyapunovStable_eqFive_of_block_trace_pos`.
- Section 4.7 (`E₆`, `\label{E_6}`, L317–333): `eqSixJacobian`–`charpoly_jacobian_eqSix`,
  `isHurwitzStable_jacobian_eqSix`–`not_isLyapunovStable_eqSix_of_block_trace_pos`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Matrix Metric Polynomial Set Topology

namespace Papers.arxiv_1706_09144

/-! ### 1. General Matrix Factorization and Stability Helpers -/

private lemma charpoly_fin_three_of_row0_zero (M : Matrix (Fin 3) (Fin 3) ℝ)
    (h01 : M 0 1 = 0) (h02 : M 0 2 = 0) :
    M.charpoly = (X - C (M 0 0)) *
      (X ^ 2 - C (M 1 1 + M 2 2) * X + C (M 1 1 * M 2 2 - M 1 2 * M 2 1)) := by
  rw [Matrix.charpoly_fin_three_eq, Matrix.trace_fin_three, Matrix.det_fin_three, h01, h02]
  simp only [zero_mul, sub_zero, add_zero, map_add, map_sub, map_mul]; ring

private lemma charpoly_fin_three_of_row1_zero (M : Matrix (Fin 3) (Fin 3) ℝ)
    (h10 : M 1 0 = 0) (h12 : M 1 2 = 0) :
    M.charpoly = (X - C (M 1 1)) *
      (X ^ 2 - C (M 0 0 + M 2 2) * X + C (M 0 0 * M 2 2 - M 2 0 * M 0 2)) := by
  rw [Matrix.charpoly_fin_three_eq, Matrix.trace_fin_three, Matrix.det_fin_three, h10, h12]
  simp only [mul_zero, zero_mul, sub_zero, add_zero, map_add, map_sub, map_mul]; ring

private lemma charpoly_fin_three_of_row2_zero (M : Matrix (Fin 3) (Fin 3) ℝ)
    (h20 : M 2 0 = 0) (h21 : M 2 1 = 0) :
    M.charpoly = (X - C (M 2 2)) *
      (X ^ 2 - C (M 0 0 + M 1 1) * X + C (M 0 0 * M 1 1 - M 1 0 * M 0 1)) := by
  rw [Matrix.charpoly_fin_three_eq, Matrix.trace_fin_three, Matrix.det_fin_three, h20, h21]
  simp only [mul_zero, sub_zero, add_zero, map_add, map_sub, map_mul]; ring

private lemma aeval_sub_C_eq_zero (r : ℝ) : aeval (r : ℂ) (X - C r) = 0 := by simp

private lemma isHurwitzStable_of_charpoly_eq_linear_mul_quad {M : Matrix (Fin 3) (Fin 3) ℝ}
    {r a b c d : ℝ}
    (hchar : M.charpoly = (X - C r) * (X ^ 2 - C (a + d) * X + C (a * d - b * c)))
    (hr : r < 0) (htr : a + d < 0) (hdet : 0 < a * d - b * c) : M.IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff]; intro z hz; rw [hchar, map_mul, mul_eq_zero] at hz
  rcases hz with hlin | hquad
  · have hzr : z = (r : ℂ) := by
      simpa only [map_sub, aeval_X, aeval_C, Complex.coe_algebraMap, sub_eq_zero] using hlin
    simpa only [hzr, Complex.ofReal_re] using hr
  · refine (ODE.forall_re_neg_of_isPlanarCharRoot_iff a b c d).mpr ⟨htr, hdet⟩ z ?_
    rw [ODE.isPlanarCharRoot_iff]
    simpa only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, Complex.coe_algebraMap,
      Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul] using hquad

private lemma exists_charpoly_re_pos_of_planar_trace_pos {a b c d : ℝ} (htr : 0 < a + d) :
    ∃ μ : ℂ, ODE.IsPlanarCharRoot a b c d μ ∧ 0 < μ.re := by
  let tr : ℝ := a + d; let dt : ℝ := a * d - b * c
  by_cases hdisc : 0 ≤ tr ^ 2 - 4 * dt
  · let s : ℝ := Real.sqrt (tr ^ 2 - 4 * dt); have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
    have hs_sq : s ^ 2 = tr ^ 2 - 4 * dt := Real.sq_sqrt hdisc
    refine ⟨((tr + s) / 2 : ℝ), ?_,
      by simpa only [Complex.ofReal_re] using (by linarith : 0 < (tr + s) / 2)⟩
    rw [ODE.isPlanarCharRoot_iff]
    exact_mod_cast (by linear_combination (1 / 4 : ℝ) * hs_sq :
      ((tr + s) / 2) ^ 2 - tr * ((tr + s) / 2) + dt = 0)
  · have hdisc_pos : 0 < 4 * dt - tr ^ 2 := by linarith
    let y : ℝ := Real.sqrt (4 * dt - tr ^ 2) / 2
    have hy_sq : y ^ 2 = dt - tr ^ 2 / 4 := by
      dsimp [y]; rw [div_pow, Real.sq_sqrt hdisc_pos.le]; ring
    refine ⟨⟨tr / 2, y⟩, ?_, by simpa using half_pos htr⟩
    rw [ODE.isPlanarCharRoot_iff]; apply Complex.ext
    · simp only [sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.zero_re, sub_zero, zero_mul]
      dsimp [tr, dt] at hy_sq ⊢; linarith [hy_sq]
    · simp only [sq, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.zero_im, zero_mul, add_zero]
      dsimp [tr]; ring

private lemma exists_charpoly_re_pos_of_quad_factor {M : Matrix (Fin 3) (Fin 3) ℝ}
    {r a b c d : ℝ}
    (hchar : M.charpoly = (X - C r) * (X ^ 2 - C (a + d) * X + C (a * d - b * c)))
    (hquad : ∃ μ : ℂ, ODE.IsPlanarCharRoot a b c d μ ∧ 0 < μ.re) :
    ∃ μ : ℂ, aeval μ M.charpoly = 0 ∧ 0 < μ.re := by
  obtain ⟨μ, hμ_root, hμ_pos⟩ := hquad; refine ⟨μ, ?_, hμ_pos⟩
  rw [hchar, map_mul, mul_eq_zero]; right; rw [ODE.isPlanarCharRoot_iff] at hμ_root
  simpa only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, Complex.coe_algebraMap,
    Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul] using hμ_root

private lemma lt_barrier_Icc_of_hasDerivWithinAt_nonpos {V V' : ℝ → ℝ} {T B : ℝ}
    (hV : ContinuousOn V (Icc 0 T)) (hVd : ∀ s ∈ Ico 0 T, HasDerivWithinAt V (V' s) (Ici s) s)
    (hV0 : V 0 < B) (hdec : ∀ s ∈ Ico 0 T, V s ≤ B → V' s ≤ 0) :
    ∀ t ∈ Icc 0 T, V t < B := fun t ht ↦ by
  by_contra hnot; push Not at hnot
  let S : Set ℝ := {s ∈ Icc 0 t | B ≤ V s}; have hV_sub := hV.mono (Icc_subset_Icc_right ht.2)
  have hmem : sInf S ∈ S :=
    (hV_sub.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem
      ⟨t, ⟨ht.1, le_rfl⟩, hnot⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
  have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
    (hV_sub.mono (Icc_subset_Icc_right hmem.1.2))
    (fun s hs ↦ hVd s ⟨hs.1, hs.2.trans_le (hmem.1.2.trans ht.2)⟩) (fun s hs ↦ by
      have hlt : V s < B := by_contra fun hge ↦ not_le_of_gt hs.2
        (csInf_le ⟨0, fun _ hr ↦ hr.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, not_lt.mp hge⟩)
      simpa using hdec s ⟨hs.1, hs.2.trans_le (hmem.1.2.trans ht.2)⟩ hlt.le) ⟨hmem.1.1, le_rfl⟩
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hle; linarith [hmem.2]

private lemma isLyapunovStable_innerProductSpace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {g : H → H} {y₀ : H} {B : H →L[ℝ] H}
    (hg0 : g y₀ = 0) (hgderiv : HasFDerivAt g B y₀) (hB : B.IsHurwitzStable) :
    ODE.IsLyapunovStable g y₀ := by
  let c₁ : ℝ := 1 / (2 * (‖B‖ + 1)); have hc₁ : 0 < c₁ := by positivity
  have hlow := hB.le_lyapunovQuadratic; obtain ⟨c₂, hc₂, hub⟩ := hB.exists_abs_lyapunovBilinForm_le
  have hup : ∀ u : H, B.lyapunovQuadratic u ≤ c₂ * ‖u‖ ^ 2 := fun u ↦
    (le_abs_self _).trans ((hub u u).trans_eq (by ring))
  obtain ⟨ρ₁, hρ₁, hrem⟩ := Metric.eventually_nhds_iff.mp
    (Asymptotics.isLittleO_iff.mp hgderiv.isLittleO (by positivity : (0 : ℝ) < 1 / (4 * c₂)))
  refine ⟨hg0, fun ε hε ↦ ?_⟩
  let r : ℝ := min ε ρ₁; have hr : 0 < r := lt_min hε hρ₁
  let Bbar : ℝ := c₁ * (r / 2) ^ 2; have hBbar : 0 < Bbar := by positivity
  refine ⟨Real.sqrt (Bbar / c₂), Real.sqrt_pos.mpr (div_pos hBbar hc₂),
    fun T _ y hy hy0 t ht ↦ ?_⟩
  let V : ℝ → ℝ := fun s ↦ B.lyapunovQuadratic (y s - y₀)
  let V' : ℝ → ℝ := fun s ↦ 2 * B.lyapunovBilinForm (y s - y₀) (g (y s))
  have hV0 : V 0 < Bbar := by
    have hsq := sq_lt_sq' (by linarith [norm_nonneg (y 0 - y₀)]) hy0
    rw [Real.sq_sqrt (div_pos hBbar hc₂).le] at hsq
    exact (hup _).trans_lt ((mul_lt_mul_of_pos_left hsq hc₂).trans_eq (mul_div_cancel₀ _ hc₂.ne'))
  have hdec : ∀ s ∈ Ico 0 T, V s ≤ Bbar → V' s ≤ 0 := fun s _ hVs ↦ by
    set u : H := y s - y₀
    have hu_lt : dist (y s) y₀ < ρ₁ := (dist_eq_norm (y s) y₀).symm ▸
      (le_of_sq_le_sq (le_of_mul_le_mul_left ((hlow u).trans hVs) hc₁) (by positivity)).trans_lt
        ((half_lt_self hr).trans_le (min_le_right ε ρ₁))
    have hrem_s : ‖g (y s) - B u‖ ≤ (1 / (4 * c₂)) * ‖u‖ := by
      simpa only [hg0, sub_zero, u] using hrem hu_lt
    set w : H := g (y s) - B u
    have hV's : V' s = -(‖u‖ ^ 2) + 2 * B.lyapunovBilinForm u w := by
      dsimp only [V']
      rw [show g (y s) = B u + w by simp [w], hB.lyapunovBilinForm_add_right, mul_add,
        hB.two_mul_lyapunovBilinForm_apply]
    have hpert : 2 * B.lyapunovBilinForm u w ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
      have h1 := (le_abs_self _).trans (hub u w)
      have h2 := mul_le_mul_of_nonneg_left hrem_s (by positivity : 0 ≤ c₂ * ‖u‖)
      linarith [show c₂ * ‖u‖ * ((1 / (4 * c₂)) * ‖u‖) = (1 / 4 : ℝ) * ‖u‖ ^ 2 by
        field_simp [hc₂.ne']]
    linarith [sq_nonneg ‖u‖]
  have hVt := lt_barrier_Icc_of_hasDerivWithinAt_nonpos
    (hB.continuous_lyapunovQuadratic.comp_continuousOn (hy.continuousOn.sub continuousOn_const))
    (fun s hs ↦ hB.hasDerivWithinAt_lyapunovQuadratic_comp
      ((hy.hasDerivWithinAt_Ici hs).sub_const y₀)) hV0 hdec t ht
  exact (lt_of_pow_lt_pow_left₀ 2 (by positivity)
    (lt_of_mul_lt_mul_left ((hlow _).trans_lt hVt) hc₁.le)).trans_le
    ((half_le_self hr.le).trans (min_le_left ε ρ₁))

private lemma isLocallyAsymptoticallyStable_of_hasFDerivAt_matrix_isHurwitzStable
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → (ι → ℝ)} {x₀ : ι → ℝ} {J : Matrix ι ι ℝ}
    (hf0 : f x₀ = 0) (hfderiv : HasFDerivAt f (LinearMap.toContinuousLinearMap J.mulVecLin) x₀)
    (hJ : J.IsHurwitzStable) : ODE.IsLocallyAsymptoticallyStable f x₀ := by
  let H := EuclideanSpace ℝ ι
  let e : (ι → ℝ) ≃L[ℝ] H := (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toContinuousLinearEquiv
  let g : H → H := fun y ↦ e (f (e.symm y)); let y₀ : H := e x₀
  let B : H →L[ℝ] H := (e : (ι → ℝ) →L[ℝ] H).comp
    ((LinearMap.toContinuousLinearMap J.mulVecLin).comp (e.symm : H →L[ℝ] (ι → ℝ)))
  have hgderiv : HasFDerivAt g B y₀ := (e : (ι → ℝ) →L[ℝ] H).hasFDerivAt.comp y₀
    ((by simpa [y₀] using hfderiv :
      HasFDerivAt f (LinearMap.toContinuousLinearMap J.mulVecLin) (e.symm y₀)).comp y₀
        (e.symm : H →L[ℝ] (ι → ℝ)).hasFDerivAt)
  have hB : B.IsHurwitzStable := (ContinuousLinearMap.isHurwitzStable_conj_iff e _).mpr
    ((Matrix.isHurwitzStable_toContinuousLinearMap_mulVecLin_iff J).mpr hJ)
  have hstab_f : ODE.IsLyapunovStable f x₀ := by
    simpa only [g, y₀, ContinuousLinearEquiv.symm_apply_apply] using
      (ODE.isLyapunovStable_conj_iff e f x₀).mp
        (isLyapunovStable_innerProductSpace (by simp [hf0]) hgderiv hB)
  obtain ⟨δ, hδ, K, _, α, hα, hdec⟩ :=
    ODE.exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable one_pos hf0 hfderiv hJ
  refine ⟨hstab_f, δ, hδ.1, fun x hx hx0 ↦ ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hexp : Tendsto (fun t : ℝ ↦ K * Real.exp (-α * t) * ‖x 0 - x₀‖) atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ Real.exp (-(α * t))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hα)
    simpa only [mul_zero, zero_mul, neg_mul] using (tendsto_const_nhds.mul h0).mul_const ‖x 0 - x₀‖
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦
      (hdec x hx.continuousOn (fun s hs ↦ hx.hasDerivWithinAt hs) hx0 t ht).2)

namespace LeslieGowerParams

private lemma not_isLyapunovStable_of_charpoly_re_pos (P : LeslieGowerParams)
    (hk₁ : 0 < P.k₁) {s₀ : Fin 3 → ℝ} (hs₀ : s₀ ∈ P.domainStrip) (hvf : P.vectorField s₀ = 0)
    (heig : ∃ μ : ℂ, aeval μ (P.jacobian s₀).charpoly = 0 ∧ 0 < μ.re) :
    ¬ ODE.IsLyapunovStable P.vectorField s₀ :=
  ODE.not_isLyapunovStable_of_contDiffAt_matrix_exists_charpoly_re_pos hvf
    (P.contDiffAt_vectorField hk₁ hs₀ 1) (P.hasFDerivAt_vectorField hk₁ hs₀) heig

private lemma not_isLyapunovStable_of_pos_eigenvalue (P : LeslieGowerParams)
    (hk₁ : 0 < P.k₁) {s₀ : Fin 3 → ℝ} (hs₀ : s₀ ∈ P.domainStrip) (hvf : P.vectorField s₀ = 0)
    {lam : ℝ} (hlam : 0 < lam) (hroot : aeval (lam : ℂ) (P.jacobian s₀).charpoly = 0) :
    ¬ ODE.IsLyapunovStable P.vectorField s₀ :=
  ODE.not_isLyapunovStable_of_contDiffAt_matrix_exists_pos_eigenvalue hvf
    (P.contDiffAt_vectorField hk₁ hs₀ 1) (P.hasFDerivAt_vectorField hk₁ hs₀) ⟨lam, hlam, hroot⟩

private lemma norm_sub_le_coord {s E : Fin 3 → ℝ} {ε : ℝ} (h : ‖s - E‖ ≤ ε) (i : Fin 3) :
    s i ≤ E i + ε := by
  have hi := norm_le_pi_norm (s - E) i; simp only [Pi.sub_apply, Real.norm_eq_abs] at hi
  linarith [(abs_le.mp (hi.trans h)).2]

private lemma exists_posOrthant_exit_of_lower_growth (P : LeslieGowerParams) (hP : P.IsPositive)
    {E : Fin 3 → ℝ} {k : Fin 3} {r ε₀ : ℝ} (hr : 0 < r) (hε₀ : 0 < ε₀)
    (hgrowth : ∀ s ∈ nonnegOrthant, ‖s - E‖ ≤ ε₀ → r * s k ≤ P.vectorField s k)
    (s₀ : ℝ → Fin 3 → ℝ) (hs₀_pos : ∀ c > 0, s₀ c ∈ posOrthant)
    (hs₀_norm : ∀ c > 0, ‖s₀ c - E‖ = c) (hs₀_coord : ∀ c > 0, s₀ c k = c) :
    ∃ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ s ∈ posOrthant, ‖s - E‖ < δ ∧
      ∃ T > (0 : ℝ), ∃ x : ℝ → Fin 3 → ℝ,
        ODE.IsGlobalForwardODESol P.vectorField posOrthant s x ∧ ε ≤ ‖x T - E‖ := by
  refine ⟨ε₀, hε₀, fun δ hδ ↦ ?_⟩
  let c : ℝ := min (δ / 2) (ε₀ / 2); have hc : 0 < c := lt_min (half_pos hδ) (half_pos hε₀)
  have hc_lt_δ : c < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hc_lt_ε : c < ε₀ := (min_le_right _ _).trans_lt (half_lt_self hε₀)
  have hs_pos := hs₀_pos c hc; have hs_nn := posOrthant_subset_nonnegOrthant hs_pos
  let x : ℝ → Fin 3 → ℝ := P.globalSol hP (s₀ c) hs_nn
  have hx_sol : ODE.IsGlobalForwardODESol P.vectorField posOrthant (s₀ c) x :=
    ⟨P.globalSol_zero hP hs_nn, fun _ ht ↦ P.globalSol_mem_posOrthant hP hs_pos ht,
      fun _ ht ↦ P.globalSol_hasDerivWithinAt hP hs_nn ht⟩
  refine ⟨s₀ c, hs_pos, by rwa [hs₀_norm c hc], ?_⟩
  by_contra hstay; push Not at hstay
  have hstay' : ∀ t ≥ 0, ‖x t - E‖ < ε₀ := fun t ht ↦
    ht.eq_or_lt.elim (fun h0 ↦ by rw [← h0, hx_sol.apply_zero, hs₀_norm c hc]; exact hc_lt_ε)
      (fun ht_pos ↦ hstay t ht_pos x hx_sol)
  let T : ℝ := (max 0 (E k) + ε₀) / (c * r) + 1; have hT_nn : 0 ≤ T := by dsimp [T]; positivity
  have hVk_deriv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun τ ↦ -x τ k) (-P.vectorField (x t) k) (Ici t) t := fun t ht ↦ by
    have h0 : HasDerivWithinAt (fun τ ↦ x τ k) (P.vectorField (x t) k) (Ici t) t := by
      simpa only [Function.comp_def, ContinuousLinearMap.proj_apply] using
        (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 3 ↦ ℝ) k (x t)).comp_hasDerivWithinAt
          t ((hx_sol.hasDerivWithinAt ht).mono (Ici_subset_Ici.mpr ht))
    exact h0.neg
  have hgron := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
    (V := fun τ ↦ -x τ k) (V' := fun t ↦ -P.vectorField (x t) k) (lam := -r)
    (((continuous_apply k).comp_continuousOn hx_sol.continuousOn).neg) hVk_deriv (fun t ht ↦ by
      linarith [hgrowth (x t) (posOrthant_subset_nonnegOrthant (hx_sol.mem_domain ht))
        (hstay' t ht).le]) hT_nn
  rw [sub_zero, neg_neg, hx_sol.apply_zero, hs₀_coord c hc] at hgron
  have hlow : E k + ε₀ < c * Real.exp (r * T) := by
    have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (r * T)) hc.le
    have h2 : c * (r * T + 1) = max 0 (E k) + ε₀ + c * r + c := by
      dsimp [T]; field_simp [hc.ne', hr.ne']
    nlinarith [mul_pos hc hr, le_max_right (0 : ℝ) (E k)]
  have hpi := norm_le_pi_norm (x T - E) k; simp only [Pi.sub_apply, Real.norm_eq_abs] at hpi
  linarith [(abs_lt.mp (hpi.trans_lt (hstay' T hT_nn))).2]

private lemma div_add_sq_le {c x y k ε Y : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hk : 0 < k) (hxε : x ≤ ε) (hyY : y ≤ Y) (hε : 0 ≤ ε) :
    c * x * y / (k + x ^ 2) ≤ c * Y / k * ε :=
  (div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg hc hx) hy) hk
    (by linarith [sq_nonneg x])).trans ((div_le_div_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left hxε hc) hyY hy (mul_nonneg hc hε)) hk.le).trans_eq
        (by ring))

private lemma exists_posOrthant_exit_prey_zero (P : LeslieGowerParams) (hP : P.IsPositive)
    {E : Fin 3 → ℝ} (hE : E ∈ nonnegOrthant) (hE0 : E 0 = 0) :
    ∃ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ s ∈ posOrthant, ‖s - E‖ < δ ∧
      ∃ T > (0 : ℝ), ∃ x : ℝ → Fin 3 → ℝ,
        ODE.IsGlobalForwardODESol P.vectorField posOrthant s x ∧ ε ≤ ‖x T - E‖ := by
  let M : ℝ := P.b₁ + P.c₁ * (E 1 + 1) / P.k₁ + P.p * P.c₁ * (E 2 + 1) / P.k₁ + 1
  have hE1 : 0 ≤ E 1 := hE 1; have hE2 : 0 ≤ E 2 := hE 2
  have hM : 0 < M := by
    dsimp [M]; have := hP.b₁_pos; have := hP.c₁_nonneg; have := hP.k₁_pos; have := hP.p_nonneg
    positivity
  let ε₀ : ℝ := min 1 (P.a₁ / (2 * M))
  have hε₀ : 0 < ε₀ := lt_min one_pos (div_pos hP.a₁_pos (mul_pos (by norm_num) hM))
  refine exists_posOrthant_exit_of_lower_growth P hP (k := 0) (half_pos hP.a₁_pos) hε₀
    (fun s hs hsnorm ↦ ?_) (fun c ↦ ![c, E 1 + c, E 2 + c])
    (fun c hc ↦ by rw [mem_posOrthant_iff]; intro i; fin_cases i <;> dsimp <;> linarith)
    (fun c hc ↦ by
      have heq : (![c, E 1 + c, E 2 + c] : Fin 3 → ℝ) - E = fun _ ↦ c := by
        ext i; fin_cases i <;> simp [hE0]
      rw [heq]; exact le_antisymm ((pi_norm_le_iff_of_nonneg hc.le).mpr fun _ ↦ by
        simp [abs_of_nonneg hc.le])
        (by simpa only [Real.norm_eq_abs, abs_of_nonneg hc.le] using
          norm_le_pi_norm (fun _ : Fin 3 ↦ c) 0))
    (fun c _ ↦ by simp)
  have hs0_le : s 0 ≤ ε₀ := by simpa [hE0] using norm_sub_le_coord hsnorm 0
  have hs1_le : s 1 ≤ E 1 + 1 :=
    (norm_sub_le_coord hsnorm 1).trans (by linarith [min_le_left 1 (P.a₁ / (2 * M))])
  have hs2_le : s 2 ≤ E 2 + 1 :=
    (norm_sub_le_coord hsnorm 2).trans (by linarith [min_le_left 1 (P.a₁ / (2 * M))])
  have h2 := div_add_sq_le hP.c₁_nonneg (hs 0) (hs 1) hP.k₁_pos hs0_le hs1_le hε₀.le
  have h3 := div_add_sq_le (mul_nonneg hP.p_nonneg hP.c₁_nonneg) (hs 0) (hs 2)
    hP.k₁_pos hs0_le hs2_le hε₀.le
  have hMε := (mul_le_mul_of_nonneg_left (min_le_right 1 (P.a₁ / (2 * M))) hM.le).trans_eq
    (by field_simp [hM.ne'] : M * (P.a₁ / (2 * M)) = P.a₁ / 2)
  have h1 := mul_le_mul_of_nonneg_left hs0_le hP.b₁_pos.le
  have hsum : P.b₁ * ε₀ + P.c₁ * (E 1 + 1) / P.k₁ * ε₀ +
      P.p * P.c₁ * (E 2 + 1) / P.k₁ * ε₀ ≤ M * ε₀ := by dsimp [M]; nlinarith
  have hmul := mul_le_mul_of_nonneg_left (by linarith : P.a₁ / 2 ≤ P.a₁ - P.b₁ * s 0 -
    P.c₁ * s 0 * s 1 / (P.k₁ + s 0 ^ 2) - P.p * P.c₁ * s 0 * s 2 / (P.k₁ + s 0 ^ 2)) (hs 0)
  rw [vectorField_apply_zero]
  linarith [show s 0 * (P.a₁ - P.b₁ * s 0 - P.c₁ * s 0 * s 1 / (P.k₁ + s 0 ^ 2) -
    P.p * P.c₁ * s 0 * s 2 / (P.k₁ + s 0 ^ 2)) = P.a₁ * s 0 - P.b₁ * s 0 ^ 2 -
      P.c₁ * s 0 ^ 2 * s 1 / (P.k₁ + s 0 ^ 2) - P.p * P.c₁ * s 0 ^ 2 * s 2 / (P.k₁ + s 0 ^ 2)
    by ring]

/-! ### 2. Boundary Equilibria `E₀`, `E₁`, `E₂`, `E₃`, `E₄` (Section 4.1–4.5) -/

/-- Exact Jacobian matrix `J₀` at `E₀ = (0, 0, 0)`. -/
theorem jacobian_eqZero (P : LeslieGowerParams) :
    P.jacobian eqZero = Matrix.of fun i j ↦
      match i, j with | 0, 0 => P.a₁ | 1, 1 => P.a₂ | 2, 2 => P.a₃ | _, _ => 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Exact characteristic polynomial of `P.jacobian eqZero`. -/
theorem charpoly_jacobian_eqZero (P : LeslieGowerParams) :
    (P.jacobian eqZero).charpoly = (X - C P.a₁) * (X - C P.a₂) * (X - C P.a₃) := by
  rw [P.jacobian_eqZero, charpoly_fin_three_of_row0_zero _ rfl rfl]
  simp only [Matrix.of_apply, map_add, map_mul, mul_zero, sub_zero]; ring

/-- `P.a₁` is a root of `(P.jacobian eqZero).charpoly`. -/
theorem aeval_a₁_charpoly_jacobian_eqZero (P : LeslieGowerParams) :
    aeval (P.a₁ : ℂ) (P.jacobian eqZero).charpoly = 0 := by
  rw [P.charpoly_jacobian_eqZero, map_mul, map_mul, aeval_sub_C_eq_zero, zero_mul, zero_mul]

/-- `P.a₂` is a root of `(P.jacobian eqZero).charpoly`. -/
theorem aeval_a₂_charpoly_jacobian_eqZero (P : LeslieGowerParams) :
    aeval (P.a₂ : ℂ) (P.jacobian eqZero).charpoly = 0 := by
  rw [P.charpoly_jacobian_eqZero, map_mul, map_mul, aeval_sub_C_eq_zero, mul_zero, zero_mul]

/-- `P.a₃` is a root of `(P.jacobian eqZero).charpoly`. -/
theorem aeval_a₃_charpoly_jacobian_eqZero (P : LeslieGowerParams) :
    aeval (P.a₃ : ℂ) (P.jacobian eqZero).charpoly = 0 := by
  rw [P.charpoly_jacobian_eqZero, map_mul, aeval_sub_C_eq_zero, mul_zero]

/-- Nonlinear Lyapunov instability of `E₀` whenever `0 < P.k₁`, `0 < P.k₂`, and at least one
intrinsic growth rate `a₁`, `a₂`, or `a₃` is strictly positive. -/
theorem not_isLyapunovStable_eqZero (P : LeslieGowerParams) (hk₁ : 0 < P.k₁) (hk₂ : 0 < P.k₂)
    (ha : 0 < P.a₁ ∨ 0 < P.a₂ ∨ 0 < P.a₃) : ¬ ODE.IsLyapunovStable P.vectorField eqZero := by
  have hstrip := P.nonnegOrthant_subset_domainStrip hk₂ eqZero_mem_nonnegOrthant
  rcases ha with ha₁ | ha₂ | ha₃
  · exact P.not_isLyapunovStable_of_pos_eigenvalue hk₁ hstrip P.vectorField_eqZero_eq ha₁
      P.aeval_a₁_charpoly_jacobian_eqZero
  · exact P.not_isLyapunovStable_of_pos_eigenvalue hk₁ hstrip P.vectorField_eqZero_eq ha₂
      P.aeval_a₂_charpoly_jacobian_eqZero
  · exact P.not_isLyapunovStable_of_pos_eigenvalue hk₁ hstrip P.vectorField_eqZero_eq ha₃
      P.aeval_a₃_charpoly_jacobian_eqZero

/-- Direct positive-orthant escape from arbitrarily small neighborhoods of `E₀`. -/
theorem exists_posOrthant_exit_eqZero (P : LeslieGowerParams) (hP : P.IsPositive) :
    ∃ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ s ∈ posOrthant, ‖s - eqZero‖ < δ ∧
      ∃ T > (0 : ℝ), ∃ x : ℝ → Fin 3 → ℝ,
        ODE.IsGlobalForwardODESol P.vectorField posOrthant s x ∧ ε ≤ ‖x T - eqZero‖ :=
  exists_posOrthant_exit_prey_zero P hP eqZero_mem_nonnegOrthant eqZero_apply_zero

/-- Exact Jacobian matrix `J₁` at `E₁ = (0, 0, a₃ k₂ / c₃)` when `P.c₃ ≠ 0` and `P.k₂ ≠ 0`. -/
theorem jacobian_eqOne (P : LeslieGowerParams) (hc₃ : P.c₃ ≠ 0) (hk₂ : P.k₂ ≠ 0) :
    P.jacobian P.eqOne = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => P.a₁ | 1, 1 => (P.a₂ * P.c₃ - P.a₃ * (P.c₂ + P.k₂ * P.theta)) / P.c₃
      | 2, 0 => P.a₃ ^ 2 / P.c₃ | 2, 1 => P.a₃ * (-1 + P.k₂ * P.theta / P.c₃)
      | 2, 2 => -P.a₃ | _, _ => 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> field_simp [hc₃, hk₂] <;> ring

/-- Exact characteristic polynomial of `P.jacobian P.eqOne` when `P.c₃ ≠ 0` and `P.k₂ ≠ 0`. -/
theorem charpoly_jacobian_eqOne (P : LeslieGowerParams) (hc₃ : P.c₃ ≠ 0) (hk₂ : P.k₂ ≠ 0) :
    (P.jacobian P.eqOne).charpoly =
      (X - C P.a₁) *
        (X - C ((P.a₂ * P.c₃ - P.a₃ * (P.c₂ + P.k₂ * P.theta)) / P.c₃)) * (X + C P.a₃) := by
  rw [P.jacobian_eqOne hc₃ hk₂, charpoly_fin_three_of_row0_zero _ rfl rfl]
  simp only [Matrix.of_apply, map_add, map_mul, map_neg, zero_mul, sub_zero]; ring

/-- `P.a₁` is a root of `(P.jacobian P.eqOne).charpoly` when `P.c₃ ≠ 0` and `P.k₂ ≠ 0`. -/
theorem aeval_a₁_charpoly_jacobian_eqOne (P : LeslieGowerParams) (hc₃ : P.c₃ ≠ 0) (hk₂ : P.k₂ ≠ 0) :
    aeval (P.a₁ : ℂ) (P.jacobian P.eqOne).charpoly = 0 := by
  rw [P.charpoly_jacobian_eqOne hc₃ hk₂, map_mul, map_mul, aeval_sub_C_eq_zero, zero_mul, zero_mul]

/-- Nonlinear Lyapunov instability of `E₁` whenever `0 < P.k₁`, `0 < P.k₂`, `P.c₃ ≠ 0`, and
`0 < P.a₁`. -/
theorem not_isLyapunovStable_eqOne (P : LeslieGowerParams) (hk₁ : 0 < P.k₁) (hk₂ : 0 < P.k₂)
    (hc₃ : P.c₃ ≠ 0) (ha₁ : 0 < P.a₁) : ¬ ODE.IsLyapunovStable P.vectorField P.eqOne :=
  P.not_isLyapunovStable_of_pos_eigenvalue hk₁
    (by rw [mem_domainStrip_iff, eqOne_apply_zero]; exact neg_lt_zero.mpr hk₂)
    (P.vectorField_eqOne_eq hc₃ hk₂.ne') ha₁ (P.aeval_a₁_charpoly_jacobian_eqOne hc₃ hk₂.ne')

/-- Direct positive-orthant escape from arbitrarily small neighborhoods of `E₁`. -/
theorem exists_posOrthant_exit_eqOne (P : LeslieGowerParams) (hP : P.IsPositive) :
    ∃ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ s ∈ posOrthant, ‖s - P.eqOne‖ < δ ∧
      ∃ T > (0 : ℝ), ∃ x : ℝ → Fin 3 → ℝ,
        ODE.IsGlobalForwardODESol P.vectorField posOrthant s x ∧ ε ≤ ‖x T - P.eqOne‖ :=
  exists_posOrthant_exit_prey_zero P hP
    (P.eqOne_mem_nonnegOrthant hP.a₃_pos.le hP.k₂_pos.le hP.c₃_pos) P.eqOne_apply_zero

/-- Exact Jacobian matrix `J₂` at `E₂ = (0, a₂ k₂ / c₂, 0)` when `P.c₂ ≠ 0` and `P.k₂ ≠ 0`. -/
theorem jacobian_eqTwo (P : LeslieGowerParams) (hc₂ : P.c₂ ≠ 0) (hk₂ : P.k₂ ≠ 0) :
    P.jacobian P.eqTwo = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => P.a₁ | 1, 0 => P.a₂ ^ 2 / P.c₂ | 1, 1 => -P.a₂
      | 1, 2 => -P.a₂ - P.a₂ * P.k₂ * P.theta / P.c₂
      | 2, 2 => P.a₃ - P.a₂ * P.c₃ / P.c₂ + P.a₂ * P.k₂ * P.theta / P.c₂ | _, _ => 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> field_simp [hc₂, hk₂] <;> ring

/-- Exact characteristic polynomial of `P.jacobian P.eqTwo` when `P.c₂ ≠ 0` and `P.k₂ ≠ 0`. -/
theorem charpoly_jacobian_eqTwo (P : LeslieGowerParams) (hc₂ : P.c₂ ≠ 0) (hk₂ : P.k₂ ≠ 0) :
    (P.jacobian P.eqTwo).charpoly = (X - C P.a₁) * (X + C P.a₂) *
      (X - C (P.a₃ - P.a₂ * P.c₃ / P.c₂ + P.a₂ * P.k₂ * P.theta / P.c₂)) := by
  rw [P.jacobian_eqTwo hc₂ hk₂, charpoly_fin_three_of_row0_zero _ rfl rfl]
  simp only [Matrix.of_apply, map_add, map_sub, map_mul, map_neg, mul_zero, sub_zero]; ring

/-- `P.a₁` is a root of `(P.jacobian P.eqTwo).charpoly` when `P.c₂ ≠ 0` and `P.k₂ ≠ 0`. -/
theorem aeval_a₁_charpoly_jacobian_eqTwo (P : LeslieGowerParams) (hc₂ : P.c₂ ≠ 0) (hk₂ : P.k₂ ≠ 0) :
    aeval (P.a₁ : ℂ) (P.jacobian P.eqTwo).charpoly = 0 := by
  rw [P.charpoly_jacobian_eqTwo hc₂ hk₂, map_mul, map_mul, aeval_sub_C_eq_zero, zero_mul, zero_mul]

/-- Nonlinear Lyapunov instability of `E₂` whenever `0 < P.k₁`, `0 < P.k₂`, `P.c₂ ≠ 0`, and
`0 < P.a₁`. -/
theorem not_isLyapunovStable_eqTwo (P : LeslieGowerParams) (hk₁ : 0 < P.k₁) (hk₂ : 0 < P.k₂)
    (hc₂ : P.c₂ ≠ 0) (ha₁ : 0 < P.a₁) : ¬ ODE.IsLyapunovStable P.vectorField P.eqTwo :=
  P.not_isLyapunovStable_of_pos_eigenvalue hk₁
    (by rw [mem_domainStrip_iff, eqTwo_apply_zero]; exact neg_lt_zero.mpr hk₂)
    (P.vectorField_eqTwo_eq hc₂ hk₂.ne') ha₁ (P.aeval_a₁_charpoly_jacobian_eqTwo hc₂ hk₂.ne')

/-- Direct positive-orthant escape from arbitrarily small neighborhoods of `E₂`. -/
theorem exists_posOrthant_exit_eqTwo (P : LeslieGowerParams) (hP : P.IsPositive) :
    ∃ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ s ∈ posOrthant, ‖s - P.eqTwo‖ < δ ∧
      ∃ T > (0 : ℝ), ∃ x : ℝ → Fin 3 → ℝ,
        ODE.IsGlobalForwardODESol P.vectorField posOrthant s x ∧ ε ≤ ‖x T - P.eqTwo‖ :=
  exists_posOrthant_exit_prey_zero P hP
    (P.eqTwo_mem_nonnegOrthant hP.a₂_pos.le hP.k₂_pos.le hP.c₂_pos) P.eqTwo_apply_zero

/-- Exact Jacobian matrix `J₃` at `E₃ = (0, y₃, z₃)`. -/
theorem jacobian_eqThree (P : LeslieGowerParams) :
    P.jacobian P.eqThree = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => P.a₁ | 1, 0 => P.c₂ * P.eqThreeY * (P.eqThreeY + P.eqThreeZ) / P.k₂ ^ 2
      | 1, 1 => P.a₂ - P.c₂ * (2 * P.eqThreeY + P.eqThreeZ) / P.k₂ - P.theta * P.eqThreeZ
      | 1, 2 => -(P.c₂ * P.eqThreeY / P.k₂) - P.theta * P.eqThreeY
      | 2, 0 => P.c₃ * P.eqThreeZ * (P.eqThreeY + P.eqThreeZ) / P.k₂ ^ 2
      | 2, 1 => P.theta * P.eqThreeZ - P.c₃ * P.eqThreeZ / P.k₂
      | 2, 2 => P.theta * P.eqThreeY + P.a₃ - P.c₃ * (P.eqThreeY + 2 * P.eqThreeZ) / P.k₂
      | _, _ => 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Exact characteristic polynomial factorization of `P.jacobian P.eqThree`. -/
theorem charpoly_jacobian_eqThree (P : LeslieGowerParams) :
    (P.jacobian P.eqThree).charpoly =
      (X - C P.a₁) * (X ^ 2 - C (P.jacobian P.eqThree 1 1 + P.jacobian P.eqThree 2 2) * X +
        C (P.jacobian P.eqThree 1 1 * P.jacobian P.eqThree 2 2 -
          P.jacobian P.eqThree 1 2 * P.jacobian P.eqThree 2 1)) := by
  simpa only [show P.jacobian P.eqThree 0 0 = P.a₁ by simp [jacobian_apply_zero_zero]] using
    charpoly_fin_three_of_row0_zero (P.jacobian P.eqThree)
      (by simp [jacobian_apply_zero_one]) (by simp [jacobian_apply_zero_two])

/-- `P.a₁` is a root of `(P.jacobian P.eqThree).charpoly`. -/
theorem aeval_a₁_charpoly_jacobian_eqThree (P : LeslieGowerParams) :
    aeval (P.a₁ : ℂ) (P.jacobian P.eqThree).charpoly = 0 := by
  rw [P.charpoly_jacobian_eqThree, map_mul, aeval_sub_C_eq_zero, zero_mul]

/-- Nonlinear Lyapunov instability of `E₃` whenever `0 < P.k₁`, `0 < P.k₂`, `P.theta ≠ 0`,
`P.k₂ * P.theta + P.c₂ - P.c₃ ≠ 0`, and `0 < P.a₁`. -/
theorem not_isLyapunovStable_eqThree (P : LeslieGowerParams) (hk₁ : 0 < P.k₁) (hk₂ : 0 < P.k₂)
    (hθ : P.theta ≠ 0) (hden : P.k₂ * P.theta + P.c₂ - P.c₃ ≠ 0) (ha₁ : 0 < P.a₁) :
    ¬ ODE.IsLyapunovStable P.vectorField P.eqThree :=
  P.not_isLyapunovStable_of_pos_eigenvalue hk₁
    (by rw [mem_domainStrip_iff, eqThree_apply_zero]; exact neg_lt_zero.mpr hk₂)
    (P.vectorField_eqThree_eq hθ hk₂.ne' hden) ha₁ P.aeval_a₁_charpoly_jacobian_eqThree

/-- Direct positive-orthant escape from arbitrarily small neighborhoods of `E₃` whenever
`0 ≤ P.eqThreeY` and `0 ≤ P.eqThreeZ`. -/
theorem exists_posOrthant_exit_eqThree (P : LeslieGowerParams) (hP : P.IsPositive)
    (hy₃ : 0 ≤ P.eqThreeY) (hz₃ : 0 ≤ P.eqThreeZ) :
    ∃ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ s ∈ posOrthant, ‖s - P.eqThree‖ < δ ∧
      ∃ T > (0 : ℝ), ∃ x : ℝ → Fin 3 → ℝ,
        ODE.IsGlobalForwardODESol P.vectorField posOrthant s x ∧ ε ≤ ‖x T - P.eqThree‖ :=
  exists_posOrthant_exit_prey_zero P hP (by
    rw [mem_nonnegOrthant_iff]; intro i; fin_cases i <;> simp [hy₃, hz₃]) P.eqThree_apply_zero

private lemma eqFour_div_aux (a b c k : ℝ) (hb : b ≠ 0) :
    c * (a / b) ^ 2 / ((a / b) ^ 2 + k) = a ^ 2 * c / (b ^ 2 * (a ^ 2 / b ^ 2 + k)) := by
  by_cases hden : (a / b) ^ 2 + k = 0
  · have hden' : a ^ 2 / b ^ 2 + k = 0 := by simpa only [div_pow] using hden
    simp [hden, hden']
  · have hden' : a ^ 2 / b ^ 2 + k ≠ 0 := by simpa only [div_pow] using hden
    field_simp [hb, hden, hden']

/-- Exact Jacobian matrix `J₄` at `E₄ = (a₁ / b₁, 0, 0)` when `P.b₁ ≠ 0`. -/
theorem jacobian_eqFour (P : LeslieGowerParams) (hb₁ : P.b₁ ≠ 0) :
    P.jacobian P.eqFour = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => -P.a₁
      | 0, 1 => -(P.a₁ ^ 2 * P.c₁ / (P.b₁ ^ 2 * (P.a₁ ^ 2 / P.b₁ ^ 2 + P.k₁)))
      | 0, 2 => -(P.a₁ ^ 2 * P.c₁ * P.p / (P.b₁ ^ 2 * (P.a₁ ^ 2 / P.b₁ ^ 2 + P.k₁)))
      | 1, 1 => P.a₂ | 2, 2 => P.a₃ | _, _ => 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> try (simp; done)
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.of_apply, jacobian_apply_zero_zero,
      eqFour_apply_zero, eqFour_apply_one, eqFour_apply_two, mul_zero, zero_div, sub_zero,
      add_zero]
    field_simp [hb₁]; ring
  · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, jacobian_apply_zero_one, eqFour_apply_zero,
      Matrix.of_apply, neg_inj]
    exact eqFour_div_aux P.a₁ P.b₁ P.c₁ P.k₁ hb₁
  · simp only [Fin.zero_eta, Fin.isValue, Fin.reduceFinMk, jacobian_apply_zero_two,
      eqFour_apply_zero, Matrix.of_apply, neg_inj]
    simpa only [mul_assoc, mul_left_comm, mul_comm] using
      eqFour_div_aux P.a₁ P.b₁ (P.p * P.c₁) P.k₁ hb₁

/-- Exact characteristic polynomial of `P.jacobian P.eqFour` when `P.b₁ ≠ 0`. -/
theorem charpoly_jacobian_eqFour (P : LeslieGowerParams) (hb₁ : P.b₁ ≠ 0) :
    (P.jacobian P.eqFour).charpoly = (X + C P.a₁) * (X - C P.a₂) * (X - C P.a₃) := by
  rw [P.jacobian_eqFour hb₁, charpoly_fin_three_of_row1_zero _ rfl rfl]
  simp only [Matrix.of_apply, map_add, map_mul, map_neg, zero_mul, sub_zero]; ring

/-- `P.a₂` is a root of `(P.jacobian P.eqFour).charpoly` when `P.b₁ ≠ 0`. -/
theorem aeval_a₂_charpoly_jacobian_eqFour (P : LeslieGowerParams) (hb₁ : P.b₁ ≠ 0) :
    aeval (P.a₂ : ℂ) (P.jacobian P.eqFour).charpoly = 0 := by
  rw [P.charpoly_jacobian_eqFour hb₁, map_mul, map_mul, aeval_sub_C_eq_zero, mul_zero, zero_mul]

/-- `P.a₃` is a root of `(P.jacobian P.eqFour).charpoly` when `P.b₁ ≠ 0`. -/
theorem aeval_a₃_charpoly_jacobian_eqFour (P : LeslieGowerParams) (hb₁ : P.b₁ ≠ 0) :
    aeval (P.a₃ : ℂ) (P.jacobian P.eqFour).charpoly = 0 := by
  rw [P.charpoly_jacobian_eqFour hb₁, map_mul, aeval_sub_C_eq_zero, mul_zero]

/-- Nonlinear Lyapunov instability of `E₄` whenever `0 < P.k₁`, `0 < P.k₂`, `0 < P.b₁`, `0 ≤ P.a₁`,
and either `0 < P.a₂` or `0 < P.a₃`. -/
theorem not_isLyapunovStable_eqFour (P : LeslieGowerParams) (hk₁ : 0 < P.k₁) (hk₂ : 0 < P.k₂)
    (hb₁ : 0 < P.b₁) (ha₁ : 0 ≤ P.a₁) (ha : 0 < P.a₂ ∨ 0 < P.a₃) :
    ¬ ODE.IsLyapunovStable P.vectorField P.eqFour := by
  have hstrip := P.nonnegOrthant_subset_domainStrip hk₂ (P.eqFour_mem_nonnegOrthant ha₁ hb₁)
  rcases ha with ha₂ | ha₃
  · exact P.not_isLyapunovStable_of_pos_eigenvalue hk₁ hstrip
      (P.vectorField_eqFour_eq hb₁.ne') ha₂ (P.aeval_a₂_charpoly_jacobian_eqFour hb₁.ne')
  · exact P.not_isLyapunovStable_of_pos_eigenvalue hk₁ hstrip
      (P.vectorField_eqFour_eq hb₁.ne') ha₃ (P.aeval_a₃_charpoly_jacobian_eqFour hb₁.ne')

/-- Direct positive-orthant escape from arbitrarily small neighborhoods of `E₄`. -/
theorem exists_posOrthant_exit_eqFour (P : LeslieGowerParams) (hP : P.IsPositive) :
    ∃ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ s ∈ posOrthant, ‖s - P.eqFour‖ < δ ∧
      ∃ T > (0 : ℝ), ∃ x : ℝ → Fin 3 → ℝ,
        ODE.IsGlobalForwardODESol P.vectorField posOrthant s x ∧ ε ≤ ‖x T - P.eqFour‖ := by
  let M : ℝ := 2 * P.c₂ / P.k₂ + P.theta + 1
  have hM : 0 < M := by
    dsimp [M]; have := hP.c₂_pos; have := hP.k₂_pos; have := hP.theta_pos; positivity
  let ε₀ : ℝ := P.a₂ / (2 * M); have hε₀ : 0 < ε₀ := div_pos hP.a₂_pos (mul_pos (by norm_num) hM)
  have hE4_pos : 0 < P.a₁ / P.b₁ := div_pos hP.a₁_pos hP.b₁_pos
  refine exists_posOrthant_exit_of_lower_growth P hP (k := 1) (half_pos hP.a₂_pos) hε₀
    (fun s hs hsnorm ↦ ?_) (fun c ↦ ![P.a₁ / P.b₁, c, c])
    (fun c hc ↦ by rw [mem_posOrthant_iff]; intro i; fin_cases i <;> dsimp <;> linarith)
    (fun c hc ↦ by
      have heq : (![P.a₁ / P.b₁, c, c] : Fin 3 → ℝ) - P.eqFour = ![0, c, c] := by
        ext i; fin_cases i <;> simp
      rw [heq]; exact le_antisymm ((pi_norm_le_iff_of_nonneg hc.le).mpr fun i ↦ by
        fin_cases i <;> simp [abs_of_nonneg hc.le, hc.le])
        (by simpa only [Matrix.cons_val_one, Matrix.cons_val_zero, Real.norm_eq_abs,
          abs_of_nonneg hc.le] using norm_le_pi_norm (![(0 : ℝ), c, c] : Fin 3 → ℝ) 1))
    (fun c _ ↦ by simp)
  have hs1_le : s 1 ≤ ε₀ := by simpa using norm_sub_le_coord hsnorm 1
  have hs2_le : s 2 ≤ ε₀ := by simpa using norm_sub_le_coord hsnorm 2
  have hden_ge : P.k₂ ≤ P.k₂ + s 0 := by linarith [hs 0]
  have h1 := (div_le_div_of_nonneg_left (mul_nonneg hP.c₂_pos.le (add_nonneg (hs 1) (hs 2)))
    hP.k₂_pos hden_ge).trans ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith : s 1 + s 2 ≤ 2 * ε₀) hP.c₂_pos.le)
      hP.k₂_pos.le).trans_eq (by ring : P.c₂ * (2 * ε₀) / P.k₂ = (2 * P.c₂ / P.k₂) * ε₀))
  have h2 := mul_le_mul_of_nonneg_left hs2_le hP.theta_pos.le
  have hMε : M * ε₀ = P.a₂ / 2 := by dsimp [ε₀]; field_simp [hM.ne']
  have hsum : (2 * P.c₂ / P.k₂) * ε₀ + P.theta * ε₀ ≤ M * ε₀ := by dsimp [M]; nlinarith
  have hmul := mul_le_mul_of_nonneg_left
    (by linarith : P.a₂ / 2 ≤ P.a₂ - P.c₂ * (s 1 + s 2) / (P.k₂ + s 0) - P.theta * s 2) (hs 1)
  rw [vectorField_apply_one]
  linarith [show s 1 * (P.a₂ - P.c₂ * (s 1 + s 2) / (P.k₂ + s 0) - P.theta * s 2) =
    P.a₂ * s 1 - P.c₂ * s 1 * (s 1 + s 2) / (P.k₂ + s 0) - P.theta * s 1 * s 2 by ring]

/-! ### 3. Disease-Free Planar Equilibrium `E₅(x₅, y₅, 0)` (Section 4.6) -/

/-- Simplified Jacobian matrix `J₅` at `E₅(x₅, y₅, 0)` matching Section 4.6, with `y₅ = P.eqFiveY
x₅`. -/
noncomputable def eqFiveJacobian (P : LeslieGowerParams) (x₅ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -P.b₁ * x₅ - P.c₁ * x₅ * P.eqFiveY x₅ / (x₅ ^ 2 + P.k₁) +
        2 * P.c₁ * x₅ ^ 3 * P.eqFiveY x₅ / (x₅ ^ 2 + P.k₁) ^ 2
    | 0, 1 => -(P.c₁ * x₅ ^ 2 / (x₅ ^ 2 + P.k₁))
    | 0, 2 => -(P.p * P.c₁ * x₅ ^ 2 / (x₅ ^ 2 + P.k₁))
    | 1, 0 => P.c₂ * P.eqFiveY x₅ ^ 2 / (x₅ + P.k₂) ^ 2
    | 1, 1 => -(P.c₂ * P.eqFiveY x₅ / (x₅ + P.k₂))
    | 1, 2 => -(P.c₂ * P.eqFiveY x₅ / (x₅ + P.k₂)) - P.theta * P.eqFiveY x₅
    | 2, 0 => 0 | 2, 1 => 0
    | 2, 2 => P.theta * P.eqFiveY x₅ + P.a₃ - P.c₃ * P.eqFiveY x₅ / (x₅ + P.k₂)

/-- Definitional equality for `LeslieGowerParams.eqFiveJacobian`. -/
theorem eqFiveJacobian_def (P : LeslieGowerParams) (x₅ : ℝ) :
    P.eqFiveJacobian x₅ = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => -P.b₁ * x₅ - P.c₁ * x₅ * P.eqFiveY x₅ / (x₅ ^ 2 + P.k₁) +
          2 * P.c₁ * x₅ ^ 3 * P.eqFiveY x₅ / (x₅ ^ 2 + P.k₁) ^ 2
      | 0, 1 => -(P.c₁ * x₅ ^ 2 / (x₅ ^ 2 + P.k₁))
      | 0, 2 => -(P.p * P.c₁ * x₅ ^ 2 / (x₅ ^ 2 + P.k₁))
      | 1, 0 => P.c₂ * P.eqFiveY x₅ ^ 2 / (x₅ + P.k₂) ^ 2
      | 1, 1 => -(P.c₂ * P.eqFiveY x₅ / (x₅ + P.k₂))
      | 1, 2 => -(P.c₂ * P.eqFiveY x₅ / (x₅ + P.k₂)) - P.theta * P.eqFiveY x₅
      | 2, 0 => 0 | 2, 1 => 0
      | 2, 2 => P.theta * P.eqFiveY x₅ + P.a₃ - P.c₃ * P.eqFiveY x₅ / (x₅ + P.k₂) := rfl

@[simp, grind =] theorem eqFiveJacobian_apply_zero_zero (P : LeslieGowerParams) (x₅ : ℝ) :
    P.eqFiveJacobian x₅ 0 0 = -P.b₁ * x₅ - P.c₁ * x₅ * P.eqFiveY x₅ / (x₅ ^ 2 + P.k₁) +
      2 * P.c₁ * x₅ ^ 3 * P.eqFiveY x₅ / (x₅ ^ 2 + P.k₁) ^ 2 := rfl
@[simp, grind =] theorem eqFiveJacobian_apply_zero_one (P : LeslieGowerParams) (x₅ : ℝ) :
    P.eqFiveJacobian x₅ 0 1 = -(P.c₁ * x₅ ^ 2 / (x₅ ^ 2 + P.k₁)) := rfl
@[simp, grind =] theorem eqFiveJacobian_apply_zero_two (P : LeslieGowerParams) (x₅ : ℝ) :
    P.eqFiveJacobian x₅ 0 2 = -(P.p * P.c₁ * x₅ ^ 2 / (x₅ ^ 2 + P.k₁)) := rfl
@[simp, grind =] theorem eqFiveJacobian_apply_one_zero (P : LeslieGowerParams) (x₅ : ℝ) :
    P.eqFiveJacobian x₅ 1 0 = P.c₂ * P.eqFiveY x₅ ^ 2 / (x₅ + P.k₂) ^ 2 := rfl
@[simp, grind =] theorem eqFiveJacobian_apply_one_one (P : LeslieGowerParams) (x₅ : ℝ) :
    P.eqFiveJacobian x₅ 1 1 = -(P.c₂ * P.eqFiveY x₅ / (x₅ + P.k₂)) := rfl
@[simp, grind =] theorem eqFiveJacobian_apply_one_two (P : LeslieGowerParams) (x₅ : ℝ) :
    P.eqFiveJacobian x₅ 1 2 = -(P.c₂ * P.eqFiveY x₅ / (x₅ + P.k₂)) - P.theta * P.eqFiveY x₅ := rfl
@[simp, grind =] theorem eqFiveJacobian_apply_two_zero (P : LeslieGowerParams) (x₅ : ℝ) :
    P.eqFiveJacobian x₅ 2 0 = 0 := rfl
@[simp, grind =] theorem eqFiveJacobian_apply_two_one (P : LeslieGowerParams) (x₅ : ℝ) :
    P.eqFiveJacobian x₅ 2 1 = 0 := rfl
@[simp, grind =] theorem eqFiveJacobian_apply_two_two (P : LeslieGowerParams) (x₅ : ℝ) :
    P.eqFiveJacobian x₅ 2 2 =
      P.theta * P.eqFiveY x₅ + P.a₃ - P.c₃ * P.eqFiveY x₅ / (x₅ + P.k₂) := rfl

/-- Exact Jacobian matrix `J₅` at `E₅(x₅, y₅, 0)` when `P.c₂ ≠ 0`, `x₅ ≠ 0`, `x₅ + P.k₂ ≠ 0`, and
`P.vectorField (P.eqFive x₅) = 0`. -/
theorem jacobian_eqFive (P : LeslieGowerParams) {x₅ : ℝ}
    (hc₂ : P.c₂ ≠ 0) (hx₅ : x₅ ≠ 0) (hk₂x : x₅ + P.k₂ ≠ 0)
    (hvf : P.vectorField (P.eqFive x₅) = 0) : P.jacobian (P.eqFive x₅) = P.eqFiveJacobian x₅ := by
  have heq0 : P.a₁ - P.b₁ * x₅ - P.c₁ * x₅ * P.eqFiveY x₅ / (x₅ ^ 2 + P.k₁) = 0 := by
    have hvf0 : P.a₁ * x₅ - P.b₁ * x₅ ^ 2 -
        P.c₁ * x₅ ^ 2 * P.eqFiveY x₅ / (P.k₁ + x₅ ^ 2) = 0 := by
      simpa [vectorField_apply_zero] using congrFun hvf 0
    apply mul_left_cancel₀ hx₅
    rw [mul_zero, mul_sub, mul_sub, ← mul_div_assoc, add_comm (x₅ ^ 2) P.k₁]
    linear_combination (norm := ring) hvf0
  ext i j; fin_cases i <;> fin_cases j <;> try (simp; done)
  · simp only [Fin.zero_eta, Fin.isValue, jacobian_apply_zero_zero, eqFive_apply_zero,
      eqFive_apply_one, eqFive_apply_two, mul_zero, zero_div, sub_zero,
      eqFiveJacobian_apply_zero_zero]
    linear_combination heq0
  · simp only [Fin.mk_one, Fin.isValue, Fin.zero_eta, jacobian_apply_one_zero, eqFive_apply_one,
      eqFive_apply_two, add_zero, eqFive_apply_zero, eqFiveJacobian_apply_one_zero]
    ring
  · simp only [Fin.mk_one, Fin.isValue, jacobian_apply_one_one, eqFive_apply_one, eqFive_apply_two,
      add_zero, eqFive_apply_zero, mul_zero, sub_zero, eqFiveJacobian_apply_one_one]
    rw [eqFiveY_def]; field_simp [hc₂, hk₂x]; ring

/-- Exact factored characteristic polynomial of `P.eqFiveJacobian x₅`. -/
theorem charpoly_eqFiveJacobian (P : LeslieGowerParams) (x₅ : ℝ) :
    (P.eqFiveJacobian x₅).charpoly = (X - C (P.eqFiveJacobian x₅ 2 2)) *
      (X ^ 2 - C (P.eqFiveJacobian x₅ 0 0 + P.eqFiveJacobian x₅ 1 1) * X +
        C (P.eqFiveJacobian x₅ 0 0 * P.eqFiveJacobian x₅ 1 1 -
          P.eqFiveJacobian x₅ 1 0 * P.eqFiveJacobian x₅ 0 1)) := by
  simpa only [mul_comm (P.eqFiveJacobian x₅ 1 0) (P.eqFiveJacobian x₅ 0 1)] using
    charpoly_fin_three_of_row2_zero (P.eqFiveJacobian x₅)
      (P.eqFiveJacobian_apply_two_zero x₅) (P.eqFiveJacobian_apply_two_one x₅)

/-- Exact factored characteristic polynomial of `P.jacobian (P.eqFive x₅)` when `P.c₂ ≠ 0`,
`x₅ ≠ 0`, `x₅ + P.k₂ ≠ 0`, and `P.vectorField (P.eqFive x₅) = 0`. -/
theorem charpoly_jacobian_eqFive (P : LeslieGowerParams) {x₅ : ℝ}
    (hc₂ : P.c₂ ≠ 0) (hx₅ : x₅ ≠ 0) (hk₂x : x₅ + P.k₂ ≠ 0)
    (hvf : P.vectorField (P.eqFive x₅) = 0) :
    (P.jacobian (P.eqFive x₅)).charpoly = (X - C (P.eqFiveJacobian x₅ 2 2)) *
      (X ^ 2 - C (P.eqFiveJacobian x₅ 0 0 + P.eqFiveJacobian x₅ 1 1) * X +
        C (P.eqFiveJacobian x₅ 0 0 * P.eqFiveJacobian x₅ 1 1 -
          P.eqFiveJacobian x₅ 1 0 * P.eqFiveJacobian x₅ 0 1)) := by
  rw [P.jacobian_eqFive hc₂ hx₅ hk₂x hvf, P.charpoly_eqFiveJacobian]

/-- Hurwitz stability of `P.jacobian (P.eqFive x₅)` under `P.IsPositive`, `0 < x₅`, equilibrium
vanishing, and stability conditions (i) (`m₁₁ < 0`) and (ii) (`m₃₃ < 0`) of Section 4.6. -/
theorem isHurwitzStable_jacobian_eqFive (P : LeslieGowerParams) (hP : P.IsPositive)
    {x₅ : ℝ} (hx₅ : 0 < x₅) (hvf : P.vectorField (P.eqFive x₅) = 0)
    (hi : 2 * P.c₁ * x₅ ^ 3 * P.eqFiveY x₅ / (x₅ ^ 2 + P.k₁) ^ 2 <
      P.b₁ * x₅ + P.c₁ * x₅ * P.eqFiveY x₅ / (x₅ ^ 2 + P.k₁))
    (hii : P.theta * P.eqFiveY x₅ + P.a₃ < P.c₃ * P.eqFiveY x₅ / (x₅ + P.k₂)) :
    (P.jacobian (P.eqFive x₅)).IsHurwitzStable := by
  have hk₂x : x₅ + P.k₂ ≠ 0 := (add_pos hx₅ hP.k₂_pos).ne'
  have hm₁₁ : P.eqFiveJacobian x₅ 0 0 < 0 := by rw [eqFiveJacobian_apply_zero_zero]; linarith
  have hm₂₂ : P.eqFiveJacobian x₅ 1 1 < 0 := by
    rw [eqFiveJacobian_apply_one_one, eqFiveY_def,
      show -(P.c₂ * (P.a₂ * (x₅ + P.k₂) / P.c₂) / (x₅ + P.k₂)) = -P.a₂ by
        field_simp [hP.c₂_pos.ne', hk₂x]]
    exact neg_lt_zero.mpr hP.a₂_pos
  have hm₃₃ : P.eqFiveJacobian x₅ 2 2 < 0 := by rw [eqFiveJacobian_apply_two_two]; linarith
  have hm₁₂ : P.eqFiveJacobian x₅ 0 1 ≤ 0 := neg_nonpos.mpr
    (div_nonneg (mul_nonneg hP.c₁_nonneg (sq_nonneg x₅)) (add_nonneg (sq_nonneg x₅) hP.k₁_pos.le))
  have hm₂₁ : 0 ≤ P.eqFiveJacobian x₅ 1 0 :=
    div_nonneg (mul_nonneg hP.c₂_pos.le (sq_nonneg _)) (sq_nonneg _)
  have hdet : 0 < P.eqFiveJacobian x₅ 0 0 * P.eqFiveJacobian x₅ 1 1 -
      P.eqFiveJacobian x₅ 0 1 * P.eqFiveJacobian x₅ 1 0 := by
    nlinarith [mul_pos_of_neg_of_neg hm₁₁ hm₂₂, mul_nonpos_of_nonneg_of_nonpos hm₂₁ hm₁₂]
  have hchar := P.charpoly_jacobian_eqFive hP.c₂_pos.ne' hx₅.ne' hk₂x hvf
  rw [mul_comm (P.eqFiveJacobian x₅ 1 0) (P.eqFiveJacobian x₅ 0 1)] at hchar
  exact isHurwitzStable_of_charpoly_eq_linear_mul_quad hchar hm₃₃ (add_neg hm₁₁ hm₂₂) hdet

/-- Local asymptotic stability of `E₅(x₅, y₅, 0)` under `P.IsPositive`, `0 < x₅`, equilibrium
vanishing, and conditions (i)–(ii) of Section 4.6. -/
theorem isLocallyAsymptoticallyStable_eqFive (P : LeslieGowerParams) (hP : P.IsPositive)
    {x₅ : ℝ} (hx₅ : 0 < x₅) (hvf : P.vectorField (P.eqFive x₅) = 0)
    (hi : 2 * P.c₁ * x₅ ^ 3 * P.eqFiveY x₅ / (x₅ ^ 2 + P.k₁) ^ 2 <
      P.b₁ * x₅ + P.c₁ * x₅ * P.eqFiveY x₅ / (x₅ ^ 2 + P.k₁))
    (hii : P.theta * P.eqFiveY x₅ + P.a₃ < P.c₃ * P.eqFiveY x₅ / (x₅ + P.k₂)) :
    ODE.IsLocallyAsymptoticallyStable P.vectorField (P.eqFive x₅) :=
  isLocallyAsymptoticallyStable_of_hasFDerivAt_matrix_isHurwitzStable hvf
    (P.hasFDerivAt_vectorField hP.k₁_pos
      (by rw [mem_domainStrip_iff, eqFive_apply_zero]; linarith [hP.k₂_pos]))
    (P.isHurwitzStable_jacobian_eqFive hP hx₅ hvf hi hii)

/-- Local exponential stability in an arbitrary prescribed ball of radius `r > 0` around
`E₅(x₅, y₅, 0)` under `P.IsPositive`, `0 < x₅`, equilibrium vanishing, and conditions (i)–(ii). -/
theorem exists_ball_localExpDecay_eqFive (P : LeslieGowerParams) (hP : P.IsPositive)
    {x₅ r : ℝ} (hr : 0 < r) (hx₅ : 0 < x₅) (hvf : P.vectorField (P.eqFive x₅) = 0)
    (hi : 2 * P.c₁ * x₅ ^ 3 * P.eqFiveY x₅ / (x₅ ^ 2 + P.k₁) ^ 2 <
      P.b₁ * x₅ + P.c₁ * x₅ * P.eqFiveY x₅ / (x₅ ^ 2 + P.k₁))
    (hii : P.theta * P.eqFiveY x₅ + P.a₃ < P.c₃ * P.eqFiveY x₅ / (x₅ + P.k₂)) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → Fin 3 → ℝ, ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (P.vectorField (x t)) (Set.Ici 0) t) →
        ‖x 0 - P.eqFive x₅‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖x t - P.eqFive x₅‖ < r ∧
          ‖x t - P.eqFive x₅‖ ≤ K * Real.exp (-α * t) * ‖x 0 - P.eqFive x₅‖ :=
  ODE.exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable hr hvf
    (P.hasFDerivAt_vectorField hP.k₁_pos
      (by rw [mem_domainStrip_iff, eqFive_apply_zero]; linarith [hP.k₂_pos]))
    (P.isHurwitzStable_jacobian_eqFive hP hx₅ hvf hi hii)

/-- Instability converse for `E₅`: if `m₃₃ = P.eqFiveJacobian x₅ 2 2 > 0`, then `P.eqFive x₅` is
not Lyapunov stable. -/
theorem not_isLyapunovStable_eqFive_of_m₃₃_pos (P : LeslieGowerParams) {x₅ : ℝ}
    (hk₁ : 0 < P.k₁) (hx₅_strip : -P.k₂ < x₅) (hvf : P.vectorField (P.eqFive x₅) = 0)
    (hm₃₃ : 0 < P.eqFiveJacobian x₅ 2 2) :
    ¬ ODE.IsLyapunovStable P.vectorField (P.eqFive x₅) :=
  P.not_isLyapunovStable_of_pos_eigenvalue hk₁
    (by simpa only [mem_domainStrip_iff, eqFive_apply_zero] using hx₅_strip) hvf hm₃₃ (by
      rw [charpoly_fin_three_of_row2_zero (P.jacobian (P.eqFive x₅))
          (by simp [jacobian_apply_two_zero]) (by simp [jacobian_apply_two_one]),
        show P.jacobian (P.eqFive x₅) 2 2 = P.eqFiveJacobian x₅ 2 2 by
          simp [jacobian_apply_two_two], map_mul, aeval_sub_C_eq_zero, zero_mul])

private lemma not_isLyapunovStable_eqFive_of_block (P : LeslieGowerParams) {x₅ : ℝ}
    (hk₁ : 0 < P.k₁) (hc₂ : P.c₂ ≠ 0) (hx₅ : x₅ ≠ 0) (hx₅_strip : -P.k₂ < x₅)
    (hvf : P.vectorField (P.eqFive x₅) = 0)
    (hquad : ∃ μ : ℂ, ODE.IsPlanarCharRoot (P.eqFiveJacobian x₅ 0 0) (P.eqFiveJacobian x₅ 0 1)
      (P.eqFiveJacobian x₅ 1 0) (P.eqFiveJacobian x₅ 1 1) μ ∧ 0 < μ.re) :
    ¬ ODE.IsLyapunovStable P.vectorField (P.eqFive x₅) := by
  have hchar := P.charpoly_jacobian_eqFive hc₂ hx₅ (by linarith) hvf
  rw [mul_comm (P.eqFiveJacobian x₅ 1 0) (P.eqFiveJacobian x₅ 0 1)] at hchar
  exact P.not_isLyapunovStable_of_charpoly_re_pos hk₁
    (by simpa only [mem_domainStrip_iff, eqFive_apply_zero] using hx₅_strip) hvf
    (exists_charpoly_re_pos_of_quad_factor hchar hquad)

/-- Instability converse for `E₅`: if the `(x, y)` block determinant `m₁₁ * m₂₂ - m₂₁ * m₁₂ < 0`,
then `P.eqFive x₅` is not Lyapunov stable. -/
theorem not_isLyapunovStable_eqFive_of_block_det_neg (P : LeslieGowerParams) {x₅ : ℝ}
    (hk₁ : 0 < P.k₁) (hc₂ : P.c₂ ≠ 0) (hx₅ : x₅ ≠ 0) (hx₅_strip : -P.k₂ < x₅)
    (hvf : P.vectorField (P.eqFive x₅) = 0)
    (hdet : P.eqFiveJacobian x₅ 0 0 * P.eqFiveJacobian x₅ 1 1 -
      P.eqFiveJacobian x₅ 1 0 * P.eqFiveJacobian x₅ 0 1 < 0) :
    ¬ ODE.IsLyapunovStable P.vectorField (P.eqFive x₅) :=
  P.not_isLyapunovStable_eqFive_of_block hk₁ hc₂ hx₅ hx₅_strip hvf (by
    rw [mul_comm (P.eqFiveJacobian x₅ 1 0) (P.eqFiveJacobian x₅ 0 1)] at hdet
    obtain ⟨μ, h1, h2⟩ := ODE.exists_pos_of_isPlanarCharRoot_of_det_neg hdet
    exact ⟨μ, h2, by simpa using h1⟩)

/-- Instability converse for `E₅`: if the `(x, y)` block trace `m₁₁ + m₂₂ > 0`, then `P.eqFive x₅`
is not Lyapunov stable. -/
theorem not_isLyapunovStable_eqFive_of_block_trace_pos (P : LeslieGowerParams) {x₅ : ℝ}
    (hk₁ : 0 < P.k₁) (hc₂ : P.c₂ ≠ 0) (hx₅ : x₅ ≠ 0) (hx₅_strip : -P.k₂ < x₅)
    (hvf : P.vectorField (P.eqFive x₅) = 0)
    (htr : 0 < P.eqFiveJacobian x₅ 0 0 + P.eqFiveJacobian x₅ 1 1) :
    ¬ ODE.IsLyapunovStable P.vectorField (P.eqFive x₅) :=
  P.not_isLyapunovStable_eqFive_of_block hk₁ hc₂ hx₅ hx₅_strip hvf
    (exists_charpoly_re_pos_of_planar_trace_pos htr)

/-! ### 4. Susceptible-Predator-Free Planar Equilibrium `E₆(x₆, 0, z₆)` (Section 4.7) -/

/-- Simplified Jacobian matrix `J₆` at `E₆(x₆, 0, z₆)` matching Section 4.7, with `z₆ = P.eqSixZ
x₆`. -/
noncomputable def eqSixJacobian (P : LeslieGowerParams) (x₆ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -P.b₁ * x₆ - P.p * P.c₁ * x₆ * P.eqSixZ x₆ / (x₆ ^ 2 + P.k₁) +
        2 * P.p * P.c₁ * x₆ ^ 3 * P.eqSixZ x₆ / (x₆ ^ 2 + P.k₁) ^ 2
    | 0, 1 => -(P.c₁ * x₆ ^ 2 / (x₆ ^ 2 + P.k₁))
    | 0, 2 => -(P.p * P.c₁ * x₆ ^ 2 / (x₆ ^ 2 + P.k₁))
    | 1, 0 => 0 | 1, 1 => P.a₂ - P.c₂ * P.eqSixZ x₆ / (x₆ + P.k₂) - P.theta * P.eqSixZ x₆
    | 1, 2 => 0 | 2, 0 => P.c₃ * P.eqSixZ x₆ ^ 2 / (x₆ + P.k₂) ^ 2
    | 2, 1 => P.theta * P.eqSixZ x₆ - P.c₃ * P.eqSixZ x₆ / (x₆ + P.k₂)
    | 2, 2 => -(P.c₃ * P.eqSixZ x₆ / (x₆ + P.k₂))

/-- Definitional equality for `LeslieGowerParams.eqSixJacobian`. -/
theorem eqSixJacobian_def (P : LeslieGowerParams) (x₆ : ℝ) :
    P.eqSixJacobian x₆ = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => -P.b₁ * x₆ - P.p * P.c₁ * x₆ * P.eqSixZ x₆ / (x₆ ^ 2 + P.k₁) +
          2 * P.p * P.c₁ * x₆ ^ 3 * P.eqSixZ x₆ / (x₆ ^ 2 + P.k₁) ^ 2
      | 0, 1 => -(P.c₁ * x₆ ^ 2 / (x₆ ^ 2 + P.k₁))
      | 0, 2 => -(P.p * P.c₁ * x₆ ^ 2 / (x₆ ^ 2 + P.k₁))
      | 1, 0 => 0 | 1, 1 => P.a₂ - P.c₂ * P.eqSixZ x₆ / (x₆ + P.k₂) - P.theta * P.eqSixZ x₆
      | 1, 2 => 0 | 2, 0 => P.c₃ * P.eqSixZ x₆ ^ 2 / (x₆ + P.k₂) ^ 2
      | 2, 1 => P.theta * P.eqSixZ x₆ - P.c₃ * P.eqSixZ x₆ / (x₆ + P.k₂)
      | 2, 2 => -(P.c₃ * P.eqSixZ x₆ / (x₆ + P.k₂)) := rfl

@[simp, grind =] theorem eqSixJacobian_apply_zero_zero (P : LeslieGowerParams) (x₆ : ℝ) :
    P.eqSixJacobian x₆ 0 0 = -P.b₁ * x₆ - P.p * P.c₁ * x₆ * P.eqSixZ x₆ / (x₆ ^ 2 + P.k₁) +
      2 * P.p * P.c₁ * x₆ ^ 3 * P.eqSixZ x₆ / (x₆ ^ 2 + P.k₁) ^ 2 := rfl
@[simp, grind =] theorem eqSixJacobian_apply_zero_one (P : LeslieGowerParams) (x₆ : ℝ) :
    P.eqSixJacobian x₆ 0 1 = -(P.c₁ * x₆ ^ 2 / (x₆ ^ 2 + P.k₁)) := rfl
@[simp, grind =] theorem eqSixJacobian_apply_zero_two (P : LeslieGowerParams) (x₆ : ℝ) :
    P.eqSixJacobian x₆ 0 2 = -(P.p * P.c₁ * x₆ ^ 2 / (x₆ ^ 2 + P.k₁)) := rfl
@[simp, grind =] theorem eqSixJacobian_apply_one_zero (P : LeslieGowerParams) (x₆ : ℝ) :
    P.eqSixJacobian x₆ 1 0 = 0 := rfl
@[simp, grind =] theorem eqSixJacobian_apply_one_one (P : LeslieGowerParams) (x₆ : ℝ) :
    P.eqSixJacobian x₆ 1 1 =
      P.a₂ - P.c₂ * P.eqSixZ x₆ / (x₆ + P.k₂) - P.theta * P.eqSixZ x₆ := rfl
@[simp, grind =] theorem eqSixJacobian_apply_one_two (P : LeslieGowerParams) (x₆ : ℝ) :
    P.eqSixJacobian x₆ 1 2 = 0 := rfl
@[simp, grind =] theorem eqSixJacobian_apply_two_zero (P : LeslieGowerParams) (x₆ : ℝ) :
    P.eqSixJacobian x₆ 2 0 = P.c₃ * P.eqSixZ x₆ ^ 2 / (x₆ + P.k₂) ^ 2 := rfl
@[simp, grind =] theorem eqSixJacobian_apply_two_one (P : LeslieGowerParams) (x₆ : ℝ) :
    P.eqSixJacobian x₆ 2 1 = P.theta * P.eqSixZ x₆ - P.c₃ * P.eqSixZ x₆ / (x₆ + P.k₂) := rfl
@[simp, grind =] theorem eqSixJacobian_apply_two_two (P : LeslieGowerParams) (x₆ : ℝ) :
    P.eqSixJacobian x₆ 2 2 = -(P.c₃ * P.eqSixZ x₆ / (x₆ + P.k₂)) := rfl

/-- Exact Jacobian matrix `J₆` at `E₆(x₆, 0, z₆)` when `P.c₃ ≠ 0`, `x₆ ≠ 0`, `x₆ + P.k₂ ≠ 0`, and
`P.vectorField (P.eqSix x₆) = 0`. -/
theorem jacobian_eqSix (P : LeslieGowerParams) {x₆ : ℝ}
    (hc₃ : P.c₃ ≠ 0) (hx₆ : x₆ ≠ 0) (hk₂x : x₆ + P.k₂ ≠ 0)
    (hvf : P.vectorField (P.eqSix x₆) = 0) : P.jacobian (P.eqSix x₆) = P.eqSixJacobian x₆ := by
  have heq0 : P.a₁ - P.b₁ * x₆ - P.p * P.c₁ * x₆ * P.eqSixZ x₆ / (x₆ ^ 2 + P.k₁) = 0 := by
    have hvf0 : P.a₁ * x₆ - P.b₁ * x₆ ^ 2 -
        P.p * P.c₁ * x₆ ^ 2 * P.eqSixZ x₆ / (P.k₁ + x₆ ^ 2) = 0 := by
      simpa [vectorField_apply_zero] using congrFun hvf 0
    apply mul_left_cancel₀ hx₆
    rw [mul_zero, mul_sub, mul_sub, ← mul_div_assoc, add_comm (x₆ ^ 2) P.k₁]
    linear_combination (norm := ring) hvf0
  ext i j; fin_cases i <;> fin_cases j <;> try (simp; done)
  · simp only [Fin.zero_eta, Fin.isValue, jacobian_apply_zero_zero, eqSix_apply_zero,
      eqSix_apply_one, eqSix_apply_two, mul_zero, zero_div, sub_zero,
      eqSixJacobian_apply_zero_zero]
    linear_combination heq0
  · simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.isValue, jacobian_apply_two_zero,
      eqSix_apply_two, eqSix_apply_one, zero_add, eqSix_apply_zero, eqSixJacobian_apply_two_zero]
    ring
  · simp only [Fin.reduceFinMk, jacobian_apply_two_two, Fin.isValue, eqSix_apply_one, mul_zero,
      zero_add, eqSix_apply_two, eqSix_apply_zero, eqSixJacobian_apply_two_two]
    rw [eqSixZ_def]; field_simp [hc₃, hk₂x]; ring

/-- Exact factored characteristic polynomial of `P.eqSixJacobian x₆`. -/
theorem charpoly_eqSixJacobian (P : LeslieGowerParams) (x₆ : ℝ) :
    (P.eqSixJacobian x₆).charpoly = (X - C (P.eqSixJacobian x₆ 1 1)) *
      (X ^ 2 - C (P.eqSixJacobian x₆ 0 0 + P.eqSixJacobian x₆ 2 2) * X +
        C (P.eqSixJacobian x₆ 0 0 * P.eqSixJacobian x₆ 2 2 -
          P.eqSixJacobian x₆ 2 0 * P.eqSixJacobian x₆ 0 2)) := by
  simpa only [mul_comm (P.eqSixJacobian x₆ 2 0) (P.eqSixJacobian x₆ 0 2)] using
    charpoly_fin_three_of_row1_zero (P.eqSixJacobian x₆)
      (P.eqSixJacobian_apply_one_zero x₆) (P.eqSixJacobian_apply_one_two x₆)

/-- Exact factored characteristic polynomial of `P.jacobian (P.eqSix x₆)` when `P.c₃ ≠ 0`,
`x₆ ≠ 0`, `x₆ + P.k₂ ≠ 0`, and `P.vectorField (P.eqSix x₆) = 0`. -/
theorem charpoly_jacobian_eqSix (P : LeslieGowerParams) {x₆ : ℝ}
    (hc₃ : P.c₃ ≠ 0) (hx₆ : x₆ ≠ 0) (hk₂x : x₆ + P.k₂ ≠ 0)
    (hvf : P.vectorField (P.eqSix x₆) = 0) :
    (P.jacobian (P.eqSix x₆)).charpoly = (X - C (P.eqSixJacobian x₆ 1 1)) *
      (X ^ 2 - C (P.eqSixJacobian x₆ 0 0 + P.eqSixJacobian x₆ 2 2) * X +
        C (P.eqSixJacobian x₆ 0 0 * P.eqSixJacobian x₆ 2 2 -
          P.eqSixJacobian x₆ 2 0 * P.eqSixJacobian x₆ 0 2)) := by
  rw [P.jacobian_eqSix hc₃ hx₆ hk₂x hvf, P.charpoly_eqSixJacobian]

/-- Hurwitz stability of `P.jacobian (P.eqSix x₆)` under `P.IsPositive`, `0 < x₆`, equilibrium
vanishing, and stability conditions (i) (`m₁₁ < 0`) and (ii) (`m₂₂ < 0`) of Section 4.7. -/
theorem isHurwitzStable_jacobian_eqSix (P : LeslieGowerParams) (hP : P.IsPositive)
    {x₆ : ℝ} (hx₆ : 0 < x₆) (hvf : P.vectorField (P.eqSix x₆) = 0)
    (hi : 2 * P.p * P.c₁ * x₆ ^ 3 * P.eqSixZ x₆ / (x₆ ^ 2 + P.k₁) ^ 2 <
      P.b₁ * x₆ + P.p * P.c₁ * x₆ * P.eqSixZ x₆ / (x₆ ^ 2 + P.k₁))
    (hii : P.a₂ < P.c₂ * P.eqSixZ x₆ / (x₆ + P.k₂) + P.theta * P.eqSixZ x₆) :
    (P.jacobian (P.eqSix x₆)).IsHurwitzStable := by
  have hk₂x : x₆ + P.k₂ ≠ 0 := (add_pos hx₆ hP.k₂_pos).ne'
  have hm₁₁ : P.eqSixJacobian x₆ 0 0 < 0 := by rw [eqSixJacobian_apply_zero_zero]; linarith
  have hm₃₃ : P.eqSixJacobian x₆ 2 2 < 0 := by
    rw [eqSixJacobian_apply_two_two, eqSixZ_def,
      show -(P.c₃ * (P.a₃ * (x₆ + P.k₂) / P.c₃) / (x₆ + P.k₂)) = -P.a₃ by
        field_simp [hP.c₃_pos.ne', hk₂x]]
    exact neg_lt_zero.mpr hP.a₃_pos
  have hm₂₂ : P.eqSixJacobian x₆ 1 1 < 0 := by rw [eqSixJacobian_apply_one_one]; linarith
  have hm₁₃ : P.eqSixJacobian x₆ 0 2 ≤ 0 := neg_nonpos.mpr (div_nonneg
    (mul_nonneg (mul_nonneg hP.p_nonneg hP.c₁_nonneg) (sq_nonneg x₆))
    (add_nonneg (sq_nonneg x₆) hP.k₁_pos.le))
  have hm₃₁ : 0 ≤ P.eqSixJacobian x₆ 2 0 :=
    div_nonneg (mul_nonneg hP.c₃_pos.le (sq_nonneg _)) (sq_nonneg _)
  have hdet : 0 < P.eqSixJacobian x₆ 0 0 * P.eqSixJacobian x₆ 2 2 -
      P.eqSixJacobian x₆ 0 2 * P.eqSixJacobian x₆ 2 0 := by
    nlinarith [mul_pos_of_neg_of_neg hm₁₁ hm₃₃, mul_nonpos_of_nonneg_of_nonpos hm₃₁ hm₁₃]
  have hchar := P.charpoly_jacobian_eqSix hP.c₃_pos.ne' hx₆.ne' hk₂x hvf
  rw [mul_comm (P.eqSixJacobian x₆ 2 0) (P.eqSixJacobian x₆ 0 2)] at hchar
  exact isHurwitzStable_of_charpoly_eq_linear_mul_quad hchar hm₂₂ (add_neg hm₁₁ hm₃₃) hdet

/-- Local asymptotic stability of `E₆(x₆, 0, z₆)` under `P.IsPositive`, `0 < x₆`, equilibrium
vanishing, and conditions (i)–(ii) of Section 4.7. -/
theorem isLocallyAsymptoticallyStable_eqSix (P : LeslieGowerParams) (hP : P.IsPositive)
    {x₆ : ℝ} (hx₆ : 0 < x₆) (hvf : P.vectorField (P.eqSix x₆) = 0)
    (hi : 2 * P.p * P.c₁ * x₆ ^ 3 * P.eqSixZ x₆ / (x₆ ^ 2 + P.k₁) ^ 2 <
      P.b₁ * x₆ + P.p * P.c₁ * x₆ * P.eqSixZ x₆ / (x₆ ^ 2 + P.k₁))
    (hii : P.a₂ < P.c₂ * P.eqSixZ x₆ / (x₆ + P.k₂) + P.theta * P.eqSixZ x₆) :
    ODE.IsLocallyAsymptoticallyStable P.vectorField (P.eqSix x₆) :=
  isLocallyAsymptoticallyStable_of_hasFDerivAt_matrix_isHurwitzStable hvf
    (P.hasFDerivAt_vectorField hP.k₁_pos
      (by rw [mem_domainStrip_iff, eqSix_apply_zero]; linarith [hP.k₂_pos]))
    (P.isHurwitzStable_jacobian_eqSix hP hx₆ hvf hi hii)

/-- Local exponential stability in an arbitrary prescribed ball of radius `r > 0` around
`E₆(x₆, 0, z₆)` under `P.IsPositive`, `0 < x₆`, equilibrium vanishing, and conditions (i)–(ii). -/
theorem exists_ball_localExpDecay_eqSix (P : LeslieGowerParams) (hP : P.IsPositive)
    {x₆ r : ℝ} (hr : 0 < r) (hx₆ : 0 < x₆) (hvf : P.vectorField (P.eqSix x₆) = 0)
    (hi : 2 * P.p * P.c₁ * x₆ ^ 3 * P.eqSixZ x₆ / (x₆ ^ 2 + P.k₁) ^ 2 <
      P.b₁ * x₆ + P.p * P.c₁ * x₆ * P.eqSixZ x₆ / (x₆ ^ 2 + P.k₁))
    (hii : P.a₂ < P.c₂ * P.eqSixZ x₆ / (x₆ + P.k₂) + P.theta * P.eqSixZ x₆) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → Fin 3 → ℝ, ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (P.vectorField (x t)) (Set.Ici 0) t) →
        ‖x 0 - P.eqSix x₆‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖x t - P.eqSix x₆‖ < r ∧
          ‖x t - P.eqSix x₆‖ ≤ K * Real.exp (-α * t) * ‖x 0 - P.eqSix x₆‖ :=
  ODE.exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable hr hvf
    (P.hasFDerivAt_vectorField hP.k₁_pos
      (by rw [mem_domainStrip_iff, eqSix_apply_zero]; linarith [hP.k₂_pos]))
    (P.isHurwitzStable_jacobian_eqSix hP hx₆ hvf hi hii)

/-- Instability converse for `E₆`: if `m₂₂ = P.eqSixJacobian x₆ 1 1 > 0`, then `P.eqSix x₆` is
not Lyapunov stable. -/
theorem not_isLyapunovStable_eqSix_of_m₂₂_pos (P : LeslieGowerParams) {x₆ : ℝ}
    (hk₁ : 0 < P.k₁) (hx₆_strip : -P.k₂ < x₆) (hvf : P.vectorField (P.eqSix x₆) = 0)
    (hm₂₂ : 0 < P.eqSixJacobian x₆ 1 1) :
    ¬ ODE.IsLyapunovStable P.vectorField (P.eqSix x₆) :=
  P.not_isLyapunovStable_of_pos_eigenvalue hk₁
    (by simpa only [mem_domainStrip_iff, eqSix_apply_zero] using hx₆_strip) hvf hm₂₂ (by
      rw [charpoly_fin_three_of_row1_zero (P.jacobian (P.eqSix x₆))
          (by simp [jacobian_apply_one_zero]) (by simp [jacobian_apply_one_two]),
        show P.jacobian (P.eqSix x₆) 1 1 = P.eqSixJacobian x₆ 1 1 by simp,
        map_mul, aeval_sub_C_eq_zero, zero_mul])

private lemma not_isLyapunovStable_eqSix_of_block (P : LeslieGowerParams) {x₆ : ℝ}
    (hk₁ : 0 < P.k₁) (hc₃ : P.c₃ ≠ 0) (hx₆ : x₆ ≠ 0) (hx₆_strip : -P.k₂ < x₆)
    (hvf : P.vectorField (P.eqSix x₆) = 0)
    (hquad : ∃ μ : ℂ, ODE.IsPlanarCharRoot (P.eqSixJacobian x₆ 0 0) (P.eqSixJacobian x₆ 0 2)
      (P.eqSixJacobian x₆ 2 0) (P.eqSixJacobian x₆ 2 2) μ ∧ 0 < μ.re) :
    ¬ ODE.IsLyapunovStable P.vectorField (P.eqSix x₆) := by
  have hchar := P.charpoly_jacobian_eqSix hc₃ hx₆ (by linarith) hvf
  rw [mul_comm (P.eqSixJacobian x₆ 2 0) (P.eqSixJacobian x₆ 0 2)] at hchar
  exact P.not_isLyapunovStable_of_charpoly_re_pos hk₁
    (by simpa only [mem_domainStrip_iff, eqSix_apply_zero] using hx₆_strip) hvf
    (exists_charpoly_re_pos_of_quad_factor hchar hquad)

/-- Instability converse for `E₆`: if the `(x, z)` block determinant `m₁₁ * m₃₃ - m₃₁ * m₁₃ < 0`,
then `P.eqSix x₆` is not Lyapunov stable. -/
theorem not_isLyapunovStable_eqSix_of_block_det_neg (P : LeslieGowerParams) {x₆ : ℝ}
    (hk₁ : 0 < P.k₁) (hc₃ : P.c₃ ≠ 0) (hx₆ : x₆ ≠ 0) (hx₆_strip : -P.k₂ < x₆)
    (hvf : P.vectorField (P.eqSix x₆) = 0)
    (hdet : P.eqSixJacobian x₆ 0 0 * P.eqSixJacobian x₆ 2 2 -
      P.eqSixJacobian x₆ 2 0 * P.eqSixJacobian x₆ 0 2 < 0) :
    ¬ ODE.IsLyapunovStable P.vectorField (P.eqSix x₆) :=
  P.not_isLyapunovStable_eqSix_of_block hk₁ hc₃ hx₆ hx₆_strip hvf (by
    rw [mul_comm (P.eqSixJacobian x₆ 2 0) (P.eqSixJacobian x₆ 0 2)] at hdet
    obtain ⟨μ, h1, h2⟩ := ODE.exists_pos_of_isPlanarCharRoot_of_det_neg hdet
    exact ⟨μ, h2, by simpa using h1⟩)

/-- Instability converse for `E₆`: if the `(x, z)` block trace `m₁₁ + m₃₃ > 0`, then `P.eqSix x₆`
is not Lyapunov stable. -/
theorem not_isLyapunovStable_eqSix_of_block_trace_pos (P : LeslieGowerParams) {x₆ : ℝ}
    (hk₁ : 0 < P.k₁) (hc₃ : P.c₃ ≠ 0) (hx₆ : x₆ ≠ 0) (hx₆_strip : -P.k₂ < x₆)
    (hvf : P.vectorField (P.eqSix x₆) = 0)
    (htr : 0 < P.eqSixJacobian x₆ 0 0 + P.eqSixJacobian x₆ 2 2) :
    ¬ ODE.IsLyapunovStable P.vectorField (P.eqSix x₆) :=
  P.not_isLyapunovStable_eqSix_of_block hk₁ hc₃ hx₆ hx₆_strip hvf
    (exists_charpoly_re_pos_of_planar_trace_pos htr)

end LeslieGowerParams

end Papers.arxiv_1706_09144
