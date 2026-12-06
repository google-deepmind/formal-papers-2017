module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sheng Chen, Jie Shen, Li-Lian Wang,
   "Laguerre Functions and Their Applications to Tempered Fractional Differential Equations on
   Infinite Intervals", arXiv:1703.04942 (v1), https://arxiv.org/abs/1703.04942. Original paper
   copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1703_04942.Approximation.WeightedSobolev

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Model Tempered Fractional Problem: Exact Solution, Petrov–Galerkin Scheme, and Orthogonality

Formalizes the exact solution representation, kernel annihilation, Petrov–Galerkin scheme, and
weighted orthogonal projection equivalences from Section 3.3 (`L1542–L1606`) of Chen–Shen–Wang
(`arXiv:1703.04942v1`):

* Exact solution operator `temperedModelExactSol` (${}_0\mathrm{I}_x^{s,\lambda} f$), both kernel
  representations Eq. `(3.31)`, homogeneous initial behavior, kernel annihilation
  of $\sum c_i x^{s - i} e^{-\lambda x}$, and left inversion Eq. `(3.30)`.
* Unconditional $L^2(\mathbb{R}^+) \to L^2_{\omega^{-s}}(\mathbb{R}^+)$ boundedness of
  `temperedModelExactSol` via Hölder + Tonelli (`memLp_temperedModelExactSol`), together with the
  exact GLF coefficient identity `glfCoeff_temperedModelExactSol`.
* Repaired Petrov–Galerkin scheme `modelGalerkinApprox` / `IsModelPetrovGalerkinSol`
  (Eqs. `(3.32)–(3.33)`), existence/uniqueness (`isModelPetrovGalerkinSol_iff`),
  `L²` residual identity, right-sided GLF formula (`L1602`), and orthogonality identities
  Eqs. `(3.34)–(3.35)`.

## Main declarations

* `temperedModelExactSol`, `temperedModelExactSol_eq_integral_Ioo`,
  `temperedModelExactSol_eq_rpow_mul_integral_Ioo_zero_one`,
  `temperedDerivLeft_rpow_mul_exp_neg_eq_zero`, `intervalIntegrable_of_memLp_laguerreWeight_zero`,
  `temperedDerivLeft_temperedModelExactSol`, `temperedModelExactSol_zero`,
  `tendsto_temperedModelExactSol_nhdsWithin_zero`,
  `tendsto_iteratedDeriv_temperedModelExactSol_nhdsWithin_zero`.
* `temperedDerivLeft_congr_ae_Ioi`, `modelGalerkinApprox`, `modelGalerkinApproxLp`,
  `temperedDerivLeft_modelGalerkinApprox`, `IsModelPetrovGalerkinSol`,
  `isModelPetrovGalerkinSol_iff`, `weightedL2Norm_temperedDerivLeft_modelGalerkinApprox_sub`.
* `temperedDerivRightInf_genLaguerreFun_zero`, `memLp_temperedModelExactSol`,
  `weightedL2Norm_temperedModelExactSol_le`, `glfCoeff_temperedModelExactSol`,
  `modelGalerkinApproxLp_eq_glfProjNeg`, `inner_modelGalerkinApproxLp_sub_exact_eq_zero`,
  `inner_modelGalerkinApprox_sub_exact_temperedDerivRightInf_eq_zero`.

## Source correspondence (`final_submitted.tex`, `arXiv:1703.04942v1`)

* Section 3.3 (`L1542–L1606`):
  - Eqs. `(3.30)–(3.31)` (`L1545–L1561`): `temperedModelExactSol`,
    `temperedModelExactSol_eq_integral_Ioo`,
    `temperedModelExactSol_eq_rpow_mul_integral_Ioo_zero_one`,
    `temperedDerivLeft_rpow_mul_exp_neg_eq_zero`, `temperedDerivLeft_temperedModelExactSol`,
    `tendsto_temperedModelExactSol_nhdsWithin_zero`,
    `tendsto_iteratedDeriv_temperedModelExactSol_nhdsWithin_zero`.
  - Eqs. `(3.32)–(3.33)` (`L1563–L1578`): `modelGalerkinApprox`,
    `IsModelPetrovGalerkinSol`, `isModelPetrovGalerkinSol_iff`,
    `temperedDerivLeft_modelGalerkinApprox`,
    `weightedL2Norm_temperedDerivLeft_modelGalerkinApprox_sub`.
  - Eqs. `(3.34)–(3.35)`, `L1602` (`L1580–L1604`):
    `temperedDerivRightInf_genLaguerreFun_zero`, `memLp_temperedModelExactSol`,
    `glfCoeff_temperedModelExactSol`, `modelGalerkinApproxLp_eq_glfProjNeg`,
    `inner_modelGalerkinApproxLp_sub_exact_eq_zero`,
    `inner_modelGalerkinApprox_sub_exact_temperedDerivRightInf_eq_zero`.

## Formalization notes

* Eqs. `(3.32)–(3.33)` (`L1564–L1573`) print $\mathcal{L}_n^{(s,\lambda)}$ in the expansion of
  $u_N$ and include an extraneous factor $\gamma_n^{0,\lambda}$ in $\hat{u}_n$ (`L1573`). We
  formalize the consistent scheme on $\mathcal{L}_n^{(-s,\lambda)}$ with coefficients
  $\hat{f}_n / h_n^{s,s}$; see `Errata.lean` (`erratum_model_petrov_galerkin_3_32_3_33`) for the
  counterexample to the printed formulas.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Polynomial Set
open scoped ENNReal InnerProductSpace Nat Real Topology

namespace Papers.arxiv_1703_04942

section Helpers

private lemma laguerreWeight_zero_eq_restrict_Ioi :
    laguerreWeight 0 = volume.restrict (Ioi (0 : ℝ)) := by
  ext s hs
  rw [laguerreWeight_apply hs, Measure.restrict_apply hs]
  rw [show (fun x : ℝ ↦ ENNReal.ofReal (laguerreWeightDensity 0 x)) =
      (Ioi (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ≥0∞)) from funext fun x ↦ by
        by_cases hx : 0 < x <;> simp [laguerreWeightDensity_apply, hx],
    setLIntegral_indicator measurableSet_Ioi]
  simp [inter_comm]

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {l : Filter ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 0)) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 0) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

end Helpers

section ExactSolutionAndInversion

/-- Exact solution operator for the model tempered fractional equation Eq. `(3.30)`:
$u(x) = ({}_0\mathrm{I}_x^{s,\lambda} f)(x)$. -/
def temperedModelExactSol (s lam : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  temperedIntegralLeft s lam 0 f x

/-- Unapplied definitional expansion of `temperedModelExactSol`. -/
theorem temperedModelExactSol_def (s lam : ℝ) (f : ℝ → ℝ) :
    temperedModelExactSol s lam f = temperedIntegralLeft s lam 0 f := by rfl

/-- Pointwise definitional expansion of `temperedModelExactSol`. -/
@[simp]
theorem temperedModelExactSol_apply (s lam : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    temperedModelExactSol s lam f x = temperedIntegralLeft s lam 0 f x := by rfl

/-- Vanishing of `temperedModelExactSol` at `x ≤ 0`. -/
theorem temperedModelExactSol_of_nonpos (s lam : ℝ) (f : ℝ → ℝ) {x : ℝ} (hx : x ≤ 0) :
    temperedModelExactSol s lam f x = 0 :=
  temperedIntegralLeft_of_le hx f

/-- Vanishing of `temperedModelExactSol` at `x = 0`. -/
theorem temperedModelExactSol_zero (s lam : ℝ) (f : ℝ → ℝ) :
    temperedModelExactSol s lam f 0 = 0 :=
  temperedIntegralLeft_same s lam 0 f

/-- First integral representation in Eq. `(3.31)`:
$u(x) = \frac{e^{-\lambda x}}{\Gamma(s)} \int_0^x (x - \tau)^{s - 1} e^{\lambda\tau}
f(\tau)\,d\tau$. -/
theorem temperedModelExactSol_eq_integral_Ioo (s lam : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    temperedModelExactSol s lam f x =
      (Real.exp (-lam * x) / Real.Gamma s) *
        ∫ τ in Set.Ioo (0 : ℝ) x, (x - τ) ^ (s - 1) * (Real.exp (lam * τ) * f τ) := by
  simp only [temperedModelExactSol_apply, temperedIntegralLeft_def, riemannLiouvilleIntegral_def,
    smul_eq_mul, neg_mul]
  rw [← integral_const_mul (Real.exp (-(lam * x))),
    ← integral_const_mul (Real.exp (-(lam * x)) / Real.Gamma s)]
  exact setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ by ring

/-- Rescaled unit-interval representation in Eq. `(3.31)`, exhibiting
`u(x) = x^s F(x)` for $x > 0$:
$u(x) = \frac{x^s}{\Gamma(s)} \int_0^1 (1 - t)^{s - 1} e^{-\lambda(1 - t) x} f(xt)\,dt$. -/
theorem temperedModelExactSol_eq_rpow_mul_integral_Ioo_zero_one (s lam : ℝ)
    (f : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    temperedModelExactSol s lam f x =
      (x ^ s / Real.Gamma s) *
        ∫ t in Set.Ioo (0 : ℝ) 1,
          (1 - t) ^ (s - 1) * Real.exp (-lam * (1 - t) * x) * f (x * t) := by
  rw [temperedModelExactSol_apply, temperedIntegralLeft_eq_integral,
    ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
  let g : ℝ → ℝ := (Set.Ioo (0 : ℝ) x).indicator fun τ ↦
    (((x - τ) ^ (s - 1) / Real.Gamma s) * Real.exp (-(lam * (x - τ)))) * f τ
  have hcomp := Measure.integral_comp_mul_left g x
  rw [smul_eq_mul, abs_of_pos (inv_pos.mpr hx)] at hcomp
  have hg_eq : (fun t : ℝ ↦ g (x * t)) = fun t : ℝ ↦
      (x ^ (s - 1) / Real.Gamma s) *
        ((Set.Ioo (0 : ℝ) 1).indicator
          (fun u ↦ (1 - u) ^ (s - 1) * Real.exp (-lam * (1 - u) * x) * f (x * u)) t) := by
    ext t
    by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1
    · have hxt : x * t ∈ Set.Ioo (0 : ℝ) x :=
        ⟨mul_pos hx ht.1, by simpa [mul_one] using mul_lt_mul_of_pos_left ht.2 hx⟩
      simp only [g, indicator_of_mem hxt, indicator_of_mem ht]
      have hsub : x - x * t = x * (1 - t) := by ring
      rw [hsub, Real.mul_rpow hx.le (sub_pos.mpr ht.2).le,
        show -(lam * (x * (1 - t))) = -lam * (1 - t) * x by ring]
      ring
    · have hxt : x * t ∉ Set.Ioo (0 : ℝ) x := fun h ↦
        ht ⟨pos_of_mul_pos_right h.1 hx.le,
          lt_of_mul_lt_mul_left (by simpa [mul_one] using h.2) hx.le⟩
      simp only [g, indicator_of_notMem hxt, indicator_of_notMem ht, mul_zero]
  change (∫ τ : ℝ, g τ) = _
  have hmul := congrArg (fun z : ℝ ↦ x * z) hcomp
  rw [← mul_assoc, mul_inv_cancel₀ hx.ne', one_mul, hg_eq, integral_const_mul, ← mul_assoc] at hmul
  have hpow : x * x ^ (s - 1) = x ^ s := by
    calc x * x ^ (s - 1) = x ^ (1 : ℝ) * x ^ (s - 1) := by rw [Real.rpow_one]
      _ = x ^ (1 + (s - 1)) := (Real.rpow_add hx 1 (s - 1)).symm
      _ = x ^ s := by ring_nf
  rw [← hmul, ← mul_div_assoc, hpow]

/-- Homogeneous kernel annihilation for the model problem (`L1553`, between Eqs. `(3.30)` and
`(3.31)`): for $1 \le i \le k$, $(i : \mathbb{R}) - 1 < s
< k$, and $x > 0$,
${}_0\mathrm{D}_x^{k, s, \lambda} \{t^{s - i} e^{-\lambda t}\}(x) = 0$. -/
theorem temperedDerivLeft_rpow_mul_exp_neg_eq_zero {k i : ℕ} (hi : 1 ≤ i) (hik : i ≤ k)
    {s lam x : ℝ} (hsi : (i : ℝ) - 1 < s) (hsk : s < (k : ℝ)) (hx : 0 < x) :
    temperedDerivLeft k s lam 0
        (fun t ↦ t ^ (s - (i : ℝ)) * Real.exp (-lam * t)) x = 0 := by
  simp only [temperedDerivLeft_def, smul_eq_mul, riemannLiouvilleDerivOrder_def]
  have hev : (riemannLiouvilleIntegral ((k : ℝ) - s) 0
      (fun t ↦ Real.exp (lam * t) * (t ^ (s - (i : ℝ)) * Real.exp (-lam * t)))) =ᶠ[𝓝 x]
      fun y : ℝ ↦ (Real.Gamma (s - (i : ℝ) + 1) /
        Real.Gamma (((k - i : ℕ) : ℝ) + 1)) * y ^ (k - i) := by
    filter_upwards [Ioi_mem_nhds hx] with y (hy : 0 < y)
    have hcongr : Set.EqOn
        (fun t ↦ Real.exp (lam * t) * (t ^ (s - (i : ℝ)) * Real.exp (-lam * t)))
        (fun t ↦ (t - 0) ^ (s - (i : ℝ))) (Set.Ioo (0 : ℝ) y) := fun t _ ↦ by
      dsimp only
      rw [sub_zero, ← mul_assoc, mul_comm (Real.exp (lam * t)), mul_assoc, ← Real.exp_add,
        show lam * t + -lam * t = 0 by ring, Real.exp_zero, mul_one]
    rw [riemannLiouvilleIntegral_congr hcongr,
      riemannLiouvilleIntegral_sub_rpow (sub_pos.mpr hsk) (by linarith) hy, sub_zero]
    have hexp : (k : ℝ) - s + (s - (i : ℝ)) = ((k - i : ℕ) : ℝ) := by
      rw [Nat.cast_sub hik]; ring
    rw [hexp, Real.rpow_natCast]
  rw [hev.iteratedDeriv_eq k, iteratedDeriv_const_mul_field, iteratedDeriv_pow (k - i) k,
    Nat.descFactorial_of_lt (by omega), Nat.cast_zero, zero_mul, mul_zero, mul_zero]

/-- Any $f \in L^2(\mathbb{R}^+)$ is interval-integrable on `[0, b]` for all `b ≥ 0`. -/
theorem intervalIntegrable_of_memLp_laguerreWeight_zero {f : ℝ → ℝ}
    (hf : MemLp f 2 (laguerreWeight 0)) {b : ℝ} (hb : 0 ≤ b) :
    IntervalIntegrable f volume 0 b := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hsub : MemLp f 2 (volume.restrict (Set.Ioo (0 : ℝ) b)) := by
    have h1 : volume.restrict (Set.Ioo (0 : ℝ) b) =
        (laguerreWeight 0).restrict (Set.Ioo (0 : ℝ) b) := by
      rw [laguerreWeight_zero_eq_restrict_Ioi, Measure.restrict_restrict measurableSet_Ioo,
        Set.inter_eq_left.mpr Set.Ioo_subset_Ioi_self]
    rw [h1]; exact hf.restrict _
  have hint : Integrable f (volume.restrict (Set.Ioo (0 : ℝ) b)) :=
    MeasureTheory.MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2) hsub
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hb).mpr hint

/-- Left inversion for Eq. `(3.30)`: for $1 \le k$, $k - 1 < s < k$, $f \in
L^2(\mathbb{R}^+) \cap C(\mathbb{R}^+)$, and $x > 0$,
${}_0\mathrm{D}_x^{k, s, \lambda} ({}_0\mathrm{I}_x^{s, \lambda} f)(x) = f(x)$. -/
theorem temperedDerivLeft_temperedModelExactSol {k : ℕ} (hk : 1 ≤ k) {s lam : ℝ}
    (hs_lo : (k : ℝ) - 1 < s) (hs_hi : s < (k : ℝ)) {f : ℝ → ℝ}
    (hf_mem : MemLp f 2 (laguerreWeight 0)) (hf_cont : ContinuousOn f (Ioi 0))
    {x : ℝ} (hx : 0 < x) :
    temperedDerivLeft k s lam 0 (temperedModelExactSol s lam f) x = f x :=
  temperedDerivLeft_temperedIntegralLeft hk hs_lo hs_hi
    (hf_cont.mono Ioo_subset_Ioi_self)
    (intervalIntegrable_of_memLp_laguerreWeight_zero hf_mem (by linarith : 0 ≤ x + 1))
    ⟨hx, by linarith⟩

private lemma tendsto_temperedIntegralLeft_nhdsWithin_zero {σ : ℝ} (hσ : 0 < σ) (lam : ℝ)
    {g : ℝ → ℝ} (hbdd : ∃ δ > 0, ∃ M : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) δ, |g t| ≤ M) :
    Tendsto (temperedIntegralLeft σ lam 0 g) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨δ, hδ, M, hM⟩ := hbdd
  have hM' : 0 ≤ max M 0 := le_max_right M 0
  let C : ℝ := Real.exp (|lam| * δ) * max M 0 / Real.Gamma (σ + 1)
  have hbound : ∀ x ∈ Set.Ioo (0 : ℝ) δ, |temperedIntegralLeft σ lam 0 g x| ≤ C * x ^ σ := by
    intro x hx
    rw [temperedIntegralLeft_eq_integral]
    simp_rw [smul_eq_mul]
    have hG_pos : 0 < Real.Gamma σ := Real.Gamma_pos_of_pos hσ
    let K : ℝ := Real.exp (|lam| * δ) * max M 0 / Real.Gamma σ
    have hK_nn : 0 ≤ K := by positivity
    have hint_dom : IntegrableOn (fun τ : ℝ ↦ K * (x - τ) ^ (σ - 1)) (Set.Ioo (0 : ℝ) x) := by
      have hr0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (σ - 1)) volume 0 x :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < σ - 1)
      have hr : IntervalIntegrable (fun τ : ℝ ↦ (x - τ) ^ (σ - 1)) volume 0 x := by
        simpa [sub_zero, sub_self] using (hr0.comp_sub_left x).symm
      exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1.le).mp hr).const_mul K
    have hint_val : ∫ τ in Set.Ioo (0 : ℝ) x, K * (x - τ) ^ (σ - 1) = C * x ^ σ := by
      rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hx.1.le, intervalIntegral.integral_comp_sub_left
          (fun u : ℝ ↦ u ^ (σ - 1)) x, sub_self, sub_zero,
        integral_rpow (Or.inl (by linarith : -1 < σ - 1)), Real.zero_rpow (by linarith), sub_zero]
      dsimp only [K, C]
      rw [show (σ - 1) + 1 = σ by ring, Real.Gamma_add_one hσ.ne']; ring
    by_cases hInt : IntegrableOn
        (fun τ : ℝ ↦ (((x - τ) ^ (σ - 1) / Real.Gamma σ) * Real.exp (-(lam * (x - τ)))) * g τ)
        (Set.Ioo (0 : ℝ) x)
    · have hle_dom : ∀ τ ∈ Set.Ioo (0 : ℝ) x,
          ‖(((x - τ) ^ (σ - 1) / Real.Gamma σ) * Real.exp (-(lam * (x - τ)))) * g τ‖ ≤
            K * (x - τ) ^ (σ - 1) := fun τ hτ ↦ by
        have hsub : 0 < x - τ := sub_pos.mpr hτ.2
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div,
          abs_of_nonneg (Real.rpow_nonneg hsub.le _),
          abs_of_pos hG_pos, abs_of_pos (Real.exp_pos _)]
        have hexp_le : Real.exp (-(lam * (x - τ))) ≤ Real.exp (|lam| * δ) := by
          refine Real.exp_le_exp.mpr ?_
          calc -(lam * (x - τ)) ≤ |-(lam * (x - τ))| := le_abs_self _
            _ = |lam| * |x - τ| := by rw [abs_neg, abs_mul]
            _ ≤ |lam| * δ := mul_le_mul_of_nonneg_left (by
                rw [abs_of_pos hsub]; linarith [hτ.1, hx.2]) (abs_nonneg lam)
        have hfg : |g τ| ≤ max M 0 := (hM τ ⟨hτ.1, hτ.2.trans hx.2⟩).trans (le_max_left M 0)
        have hfac : 0 ≤ (x - τ) ^ (σ - 1) / Real.Gamma σ :=
          div_nonneg (Real.rpow_nonneg hsub.le _) hG_pos.le
        calc ((x - τ) ^ (σ - 1) / Real.Gamma σ) * Real.exp (-(lam * (x - τ))) * |g τ|
            ≤ ((x - τ) ^ (σ - 1) / Real.Gamma σ) * Real.exp (|lam| * δ) * max M 0 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hexp_le hfac) hfg (abs_nonneg _)
                (mul_nonneg hfac (Real.exp_pos _).le)
          _ = K * (x - τ) ^ (σ - 1) := by dsimp only [K]; ring
      rw [← Real.norm_eq_abs]
      calc ‖∫ τ in Set.Ioo (0 : ℝ) x, (((x - τ) ^ (σ - 1) / Real.Gamma σ) *
              Real.exp (-(lam * (x - τ)))) * g τ‖
          ≤ ∫ τ in Set.Ioo (0 : ℝ) x, ‖(((x - τ) ^ (σ - 1) / Real.Gamma σ) *
              Real.exp (-(lam * (x - τ)))) * g τ‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ τ in Set.Ioo (0 : ℝ) x, K * (x - τ) ^ (σ - 1) :=
            setIntegral_mono_on hInt.norm hint_dom measurableSet_Ioo hle_dom
        _ = C * x ^ σ := hint_val
    · rw [integral_undef hInt, abs_zero]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg hx.1.le σ)
  have hlim : Tendsto (fun x : ℝ ↦ C * x ^ σ) (𝓝[>] 0) (𝓝 0) := by
    have hrp : Tendsto (fun x : ℝ ↦ x ^ σ) (𝓝[>] 0) (𝓝 0) := by
      have hc := (Real.continuousAt_rpow_const (0 : ℝ) σ (Or.inr hσ.le)).tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
      simpa [Real.zero_rpow hσ.ne'] using hc
    simpa [mul_zero] using hrp.const_mul C
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with x hx
  simpa only [Real.norm_eq_abs] using hbound x hx

/-- Homogeneous zero limit $\lim_{x \to 0^+} u(x) = 0$ for $s > 0$ when $f$ is locally bounded on
$(0, \delta)$. -/
theorem tendsto_temperedModelExactSol_nhdsWithin_zero {s : ℝ} (hs : 0 < s) (lam : ℝ)
    {f : ℝ → ℝ} (hbdd : ∃ δ > 0, ∃ M : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) δ, |f t| ≤ M) :
    Tendsto (temperedModelExactSol s lam f) (𝓝[>] 0) (𝓝 0) :=
  tendsto_temperedIntegralLeft_nhdsWithin_zero hs lam hbdd

private lemma contDiffAt_and_iteratedDeriv_riemannLiouvilleIntegral_nat
    {F : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hF : ContinuousOn F (Icc 0 δ)) :
    ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Set.Ioo (0 : ℝ) δ,
      ContDiffAt ℝ n (riemannLiouvilleIntegral (n : ℝ) 0 F) x ∧
        iteratedDeriv n (riemannLiouvilleIntegral (n : ℝ) 0 F) x = F x := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ m ih =>
    intro hm x hx
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have hderiv : ∀ y ∈ Set.Ioo (0 : ℝ) δ,
          HasDerivAt (riemannLiouvilleIntegral ((0 + 1 : ℕ) : ℝ) 0 F) (F y) y := by
        intro y hy
        have hint : IntervalIntegrable F volume 0 δ := hF.intervalIntegrable_of_Icc hδ.le
        have hy_u : y ∈ uIcc 0 δ := by rw [uIcc_of_le hδ.le]; exact Ioo_subset_Icc_self hy
        have hd := intervalIntegral.integral_hasDerivAt_right
          (hint.mono_set (uIcc_subset_uIcc_left hy_u))
          ((hF.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo y hy)
          (hF.continuousAt (Icc_mem_nhds hy.1 hy.2))
        refine hd.congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
        rw [Nat.zero_add, Nat.cast_one, riemannLiouvilleIntegral_one,
          ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hz.1.le]
      have hcd1 : ContDiffAt ℝ 1 (riemannLiouvilleIntegral ((0 + 1 : ℕ) : ℝ) 0 F) x := by
        change ContDiffAt ℝ (((0 : ℕ) : WithTop ℕ∞) + 1)
          (riemannLiouvilleIntegral ((0 + 1 : ℕ) : ℝ) 0 F) x
        rw [contDiffAt_succ_iff_hasFDerivAt]
        refine ⟨fun y ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (F y),
          ⟨Set.Ioo (0 : ℝ) δ, Ioo_mem_nhds hx.1 hx.2, fun y hy ↦ (hderiv y hy).hasFDerivAt⟩, ?_⟩
        rw [Nat.cast_zero]
        exact contDiffAt_const.smulRight (contDiffAt_zero.mpr
          ⟨Set.Ioo (0 : ℝ) δ, Ioo_mem_nhds hx.1 hx.2, hF.mono Ioo_subset_Icc_self⟩)
      refine ⟨hcd1, ?_⟩
      rw [Nat.zero_add, Nat.cast_one, iteratedDeriv_one]
      simpa using (hderiv x hx).deriv
    · have hcont_m : ContinuousOn (riemannLiouvilleIntegral (m : ℝ) 0 F) (Icc 0 δ) :=
        continuousOn_riemannLiouvilleIntegral (by exact_mod_cast hm_pos) hδ.le hF
      have hderiv : ∀ y ∈ Set.Ioo (0 : ℝ) δ,
          HasDerivAt (riemannLiouvilleIntegral ((m + 1 : ℕ) : ℝ) 0 F)
            (riemannLiouvilleIntegral (m : ℝ) 0 F y) y := by
        intro y hy
        have hint : IntervalIntegrable (riemannLiouvilleIntegral (m : ℝ) 0 F) volume 0 δ :=
          hcont_m.intervalIntegrable_of_Icc hδ.le
        have hy_u : y ∈ uIcc 0 δ := by rw [uIcc_of_le hδ.le]; exact Ioo_subset_Icc_self hy
        have hd := intervalIntegral.integral_hasDerivAt_right
          (hint.mono_set (uIcc_subset_uIcc_left hy_u))
          ((hcont_m.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo y hy)
          (hcont_m.continuousAt (Icc_mem_nhds hy.1 hy.2))
        refine hd.congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
        have hsemi := riemannLiouvilleIntegral_riemannLiouvilleIntegral (a := (0 : ℝ)) (b := δ)
          (α := 1) (β := (m : ℝ)) one_pos (by exact_mod_cast hm_pos) hF (Ioo_subset_Icc_self hz)
        rw [Nat.cast_add, Nat.cast_one, add_comm (m : ℝ) 1, ← hsemi,
          riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hz.1.le]
      have hcd : ContDiffAt ℝ (m + 1 : ℕ) (riemannLiouvilleIntegral ((m + 1 : ℕ) : ℝ) 0 F) x := by
        change ContDiffAt ℝ (((m : ℕ) : WithTop ℕ∞) + 1)
          (riemannLiouvilleIntegral ((m + 1 : ℕ) : ℝ) 0 F) x
        rw [contDiffAt_succ_iff_hasFDerivAt]
        refine ⟨fun y ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
            (riemannLiouvilleIntegral (m : ℝ) 0 F y),
          ⟨Set.Ioo (0 : ℝ) δ, Ioo_mem_nhds hx.1 hx.2, fun y hy ↦ (hderiv y hy).hasFDerivAt⟩, ?_⟩
        exact contDiffAt_const.smulRight (ih hm_pos x hx).1
      refine ⟨hcd, ?_⟩
      have hev : deriv (riemannLiouvilleIntegral ((m + 1 : ℕ) : ℝ) 0 F) =ᶠ[𝓝 x]
          riemannLiouvilleIntegral (m : ℝ) 0 F :=
        Filter.Eventually.mono (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦ (hderiv y hy).deriv
      rw [iteratedDeriv_succ', hev.iteratedDeriv_eq m]
      exact (ih hm_pos x hx).2

/-- Homogeneous higher-order initial conditions for Eq. `(3.30)`: for every $j \in
\mathbb{N}$ with $j < s$ (in particular $0 \le j \le k - 1$ when $k - 1 < s$), if $f$ is
continuous on $[0, \delta]$ for some $\delta > 0$, then
$\lim_{x \to 0^+} u^{(j)}(x) = 0$. -/
theorem tendsto_iteratedDeriv_temperedModelExactSol_nhdsWithin_zero {s : ℝ} (hs : 0 < s)
    (lam : ℝ) {j : ℕ} (hjs : (j : ℝ) < s) {f : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hf_cont : ContinuousOn f (Icc 0 δ)) :
    Tendsto (iteratedDeriv j (temperedModelExactSol s lam f)) (𝓝[>] 0) (𝓝 0) := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (lam * t) * f t
  have hg_cont : ContinuousOn g (Icc 0 δ) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hf_cont
  have hg_bdd : ∃ M : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) δ, |g t| ≤ M := by
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hg_cont.norm
    exact ⟨M, fun t ht ↦ hM ⟨t, Ioo_subset_Icc_self ht, rfl⟩⟩
  have hrl_lim : ∀ r : ℕ, r ≤ j →
      Tendsto (iteratedDeriv r (riemannLiouvilleIntegral s 0 g)) (𝓝[>] 0) (𝓝 0) := by
    intro r hrj
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · rw [show riemannLiouvilleIntegral s 0 g = temperedIntegralLeft s 0 0 g from
        funext fun x ↦ (temperedIntegralLeft_zero_lam s 0 g x).symm]
      simpa only [iteratedDeriv_zero] using
        tendsto_temperedIntegralLeft_nhdsWithin_zero hs 0 ⟨δ, hδ, hg_bdd⟩
    · have hsr : 0 < s - (r : ℝ) := by
        have : (r : ℝ) ≤ (j : ℝ) := by exact_mod_cast hrj
        linarith
      let h : ℝ → ℝ := riemannLiouvilleIntegral (s - (r : ℝ)) 0 g
      have hh_cont : ContinuousOn h (Icc 0 δ) :=
        continuousOn_riemannLiouvilleIntegral hsr hδ.le hg_cont
      have h_eq : ∀ x ∈ Set.Ioo (0 : ℝ) δ,
          iteratedDeriv r (riemannLiouvilleIntegral s 0 g) x = h x := by
        intro x hx
        have hev : riemannLiouvilleIntegral s 0 g =ᶠ[𝓝 x]
            riemannLiouvilleIntegral (r : ℝ) 0 h := by
          filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
          have hsemi := riemannLiouvilleIntegral_riemannLiouvilleIntegral (a := (0 : ℝ)) (b := δ)
            (α := (r : ℝ)) (β := s - (r : ℝ)) (by exact_mod_cast hr_pos) hsr hg_cont
            (Ioo_subset_Icc_self hy)
          rw [show (r : ℝ) + (s - (r : ℝ)) = s by ring] at hsemi
          exact hsemi.symm
        rw [hev.iteratedDeriv_eq r]
        exact (contDiffAt_and_iteratedDeriv_riemannLiouvilleIntegral_nat hδ hh_cont r hr_pos x hx).2
      have hh_lim : Tendsto h (𝓝[>] 0) (𝓝 0) := by
        rw [show h = temperedIntegralLeft (s - (r : ℝ)) 0 0 g from
          funext fun x ↦ (temperedIntegralLeft_zero_lam (s - (r : ℝ)) 0 g x).symm]
        exact tendsto_temperedIntegralLeft_nhdsWithin_zero hsr 0 ⟨δ, hδ, hg_bdd⟩
      exact hh_lim.congr'
        (Filter.Eventually.mono (Ioo_mem_nhdsGT hδ) fun x hx ↦ (h_eq x hx).symm)
  have hrl_cd : ∀ x ∈ Set.Ioo (0 : ℝ) δ, ContDiffAt ℝ j (riemannLiouvilleIntegral s 0 g) x := by
    intro x hx
    rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · exact contDiffAt_zero.mpr ⟨Set.Ioo (0 : ℝ) δ, Ioo_mem_nhds hx.1 hx.2,
        (continuousOn_riemannLiouvilleIntegral hs hδ.le hg_cont).mono Ioo_subset_Icc_self⟩
    · have hsj : 0 < s - (j : ℝ) := sub_pos.mpr hjs
      let h : ℝ → ℝ := riemannLiouvilleIntegral (s - (j : ℝ)) 0 g
      have hh_cont : ContinuousOn h (Icc 0 δ) :=
        continuousOn_riemannLiouvilleIntegral hsj hδ.le hg_cont
      have hev : riemannLiouvilleIntegral s 0 g =ᶠ[𝓝 x]
          riemannLiouvilleIntegral (j : ℝ) 0 h := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
        have hsemi := riemannLiouvilleIntegral_riemannLiouvilleIntegral (a := (0 : ℝ)) (b := δ)
          (α := (j : ℝ)) (β := s - (j : ℝ)) (by exact_mod_cast hj_pos) hsj hg_cont
          (Ioo_subset_Icc_self hy)
        rw [show (j : ℝ) + (s - (j : ℝ)) = s by ring] at hsemi
        exact hsemi.symm
      exact (contDiffAt_and_iteratedDeriv_riemannLiouvilleIntegral_nat
        hδ hh_cont j hj_pos x hx).1.congr_of_eventuallyEq hev
  have heq_sol : ∀ x ∈ Set.Ioo (0 : ℝ) δ,
      iteratedDeriv j (temperedModelExactSol s lam f) x =
        Real.exp (-lam * x) * ∑ r ∈ Finset.range (j + 1),
          ((j.choose r : ℝ) * (-lam) ^ (j - r)) *
            iteratedDeriv r (riemannLiouvilleIntegral s 0 g) x := by
    intro x hx
    have hfun : temperedModelExactSol s lam f =
        fun t ↦ Real.exp (-lam * t) • riemannLiouvilleIntegral s 0 g t := by
      ext t
      simp only [temperedModelExactSol_apply, temperedIntegralLeft_def, g, smul_eq_mul, neg_mul]
    rw [hfun, iteratedDeriv_exp_mul_smul j (-lam) (hrl_cd x hx)]
    simp only [smul_eq_mul]
  have hsum_lim : Tendsto (fun x : ℝ ↦
      Real.exp (-lam * x) * ∑ r ∈ Finset.range (j + 1),
        ((j.choose r : ℝ) * (-lam) ^ (j - r)) *
          iteratedDeriv r (riemannLiouvilleIntegral s 0 g) x) (𝓝[>] 0) (𝓝 0) := by
    have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-lam * x)) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous (fun x : ℝ ↦ Real.exp (-lam * x)) := by fun_prop
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hsum : Tendsto (fun x : ℝ ↦ ∑ r ∈ Finset.range (j + 1),
        ((j.choose r : ℝ) * (-lam) ^ (j - r)) *
          iteratedDeriv r (riemannLiouvilleIntegral s 0 g) x) (𝓝[>] 0) (𝓝 0) :=
      tendsto_finset_sum_zero (Finset.range (j + 1)) fun r hr ↦ by
        simpa only [mul_zero] using
          (hrl_lim r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))).const_mul _
    simpa only [mul_zero] using hexp.mul hsum
  exact hsum_lim.congr' (Filter.Eventually.mono (Ioo_mem_nhdsGT hδ) fun x hx ↦ (heq_sol x hx).symm)

end ExactSolutionAndInversion

section PetrovGalerkinAndOrthogonality

/-- Invariance of `temperedDerivLeft` on `(0, ∞)` under `Ioi 0`-a.e. equality. -/
theorem temperedDerivLeft_congr_ae_Ioi (k : ℕ) (s lam : ℝ) {u v : ℝ → ℝ}
    (huv : u =ᵐ[volume.restrict (Ioi 0)] v) {x : ℝ} (hx : 0 < x) :
    temperedDerivLeft k s lam 0 u x = temperedDerivLeft k s lam 0 v x := by
  simp only [temperedDerivLeft_def, smul_eq_mul, riemannLiouvilleDerivOrder_def]
  congr 1
  refine Filter.EventuallyEq.iteratedDeriv_eq (𝕜 := ℝ) k ?_
  filter_upwards [Ioi_mem_nhds hx] with y (hy : 0 < y)
  simp only [riemannLiouvilleIntegral_def, smul_eq_mul]
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp huv] with t ht ht_ioo
  rw [ht ht_ioo.1]

/-- Repaired Petrov–Galerkin approximate solution (Eqs. `(3.32)–(3.33)`, `L1570–L1573`):
$u_N(x) = \sum_{n = 0}^N \frac{\hat{f}_n}{h_n^{s, s}} \mathcal{L}_n^{(-s, \lambda)}(x)$. -/
def modelGalerkinApprox (s lam : ℝ) (hlam : 0 < lam) (N : ℕ)
    (f_lp : Lp ℝ 2 (laguerreWeight 0)) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), (glfCoeff ℝ 0 hlam f_lp n / hnab s s n) *
    genLaguerreFun (-s) lam n x

/-- Unapplied definitional expansion of `modelGalerkinApprox`. -/
theorem modelGalerkinApprox_def (s lam : ℝ) (hlam : 0 < lam) (N : ℕ)
    (f_lp : Lp ℝ 2 (laguerreWeight 0)) :
    modelGalerkinApprox s lam hlam N f_lp = fun x ↦
      ∑ n ∈ Finset.range (N + 1), (glfCoeff ℝ 0 hlam f_lp n / hnab s s n) *
        genLaguerreFun (-s) lam n x := by rfl

/-- Pointwise definitional expansion of `modelGalerkinApprox`. -/
@[simp]
theorem modelGalerkinApprox_apply (s lam : ℝ) (hlam : 0 < lam) (N : ℕ)
    (f_lp : Lp ℝ 2 (laguerreWeight 0)) (x : ℝ) :
    modelGalerkinApprox s lam hlam N f_lp x =
      ∑ n ∈ Finset.range (N + 1), (glfCoeff ℝ 0 hlam f_lp n / hnab s s n) *
        genLaguerreFun (-s) lam n x := by rfl

/-- Weighted $L^2_{\omega^{-s}}(\mathbb{R}^+)$ membership of `modelGalerkinApprox`. -/
theorem memLp_modelGalerkinApprox (s lam : ℝ) (hlam : 0 < lam) (N : ℕ)
    (f_lp : Lp ℝ 2 (laguerreWeight 0)) :
    MemLp (modelGalerkinApprox s lam hlam N f_lp) 2 (laguerreWeight (-s)) :=
  memLp_finset_sum_fun _ fun n _ ↦ (memLp_genLaguerreFun ℝ (-s) hlam n).const_mul _

/-- `Lp` element representing `modelGalerkinApprox` in $L^2_{\omega^{-s}}(\mathbb{R}^+)$. -/
def modelGalerkinApproxLp (s lam : ℝ) (hlam : 0 < lam) (N : ℕ)
    (f_lp : Lp ℝ 2 (laguerreWeight 0)) : Lp ℝ 2 (laguerreWeight (-s)) :=
  (memLp_modelGalerkinApprox s lam hlam N f_lp).toLp (modelGalerkinApprox s lam hlam N f_lp)

/-- Unapplied definitional expansion of `modelGalerkinApproxLp`. -/
theorem modelGalerkinApproxLp_def (s lam : ℝ) (hlam : 0 < lam) (N : ℕ)
    (f_lp : Lp ℝ 2 (laguerreWeight 0)) :
    modelGalerkinApproxLp s lam hlam N f_lp =
      (memLp_modelGalerkinApprox s lam hlam N f_lp).toLp
        (modelGalerkinApprox s lam hlam N f_lp) := by rfl

/-- Almost-everywhere agreement of `modelGalerkinApproxLp` with `modelGalerkinApprox`. -/
theorem coeFn_modelGalerkinApproxLp (s lam : ℝ) (hlam : 0 < lam) (N : ℕ)
    (f_lp : Lp ℝ 2 (laguerreWeight 0)) :
    (modelGalerkinApproxLp s lam hlam N f_lp : ℝ → ℝ) =ᵐ[laguerreWeight (-s)]
      modelGalerkinApprox s lam hlam N f_lp :=
  (memLp_modelGalerkinApprox s lam hlam N f_lp).coeFn_toLp

/-- Finite-subspace membership
`modelGalerkinApproxLp s lam hlam N f_lp ∈ glfSubspace ℝ (-s) hlam N`. -/
theorem modelGalerkinApproxLp_mem_glfSubspace (s lam : ℝ) (hlam : 0 < lam) (N : ℕ)
    (f_lp : Lp ℝ 2 (laguerreWeight 0)) :
    modelGalerkinApproxLp s lam hlam N f_lp ∈ glfSubspace ℝ (-s) hlam N := by
  have hsum : modelGalerkinApproxLp s lam hlam N f_lp =
      ∑ n ∈ Finset.range (N + 1), (glfCoeff ℝ 0 hlam f_lp n / hnab s s n) •
        genLaguerreFunLp ℝ (-s) hlam n :=
    Lp.ext ((coeFn_modelGalerkinApproxLp s lam hlam N f_lp).trans
      (coeFn_sum_smul_genLaguerreFunLp (-s) hlam _ _))
  rw [hsum]
  exact Submodule.sum_mem _ fun n hn ↦ Submodule.smul_mem _ _
    (genLaguerreFunLp_mem_glfSubspace ℝ (-s) hlam (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)))

private lemma temperedDerivLeft_sum_genLaguerreFun_order {s lam : ℝ} (hs : 0 < s) (hlam : 0 < lam)
    (S : Finset ℕ) (c : ℕ → ℝ) {x : ℝ} (hx : 0 < x) :
    temperedDerivLeft (⌊s⌋₊ + 1) s lam 0
        (fun t ↦ ∑ n ∈ S, c n * genLaguerreFun (-s) lam n t) x =
      ∑ n ∈ S, c n * hnab s s n * genLaguerreFun 0 lam n x := by
  simpa only [add_zero, Nat.cast_zero, pow_zero, one_mul, Nat.sub_zero, sub_self,
    ite_true, zero_le] using temperedDerivLeft_sum_genLaguerreFun hs hlam 0 S c hx

/-- Fractional derivative identity `{}_0 D_x^{s,\lambda} u_N = \pi_N^{0,\lambda} f` on
`(0, ∞)` (`L1575`). -/
theorem temperedDerivLeft_modelGalerkinApprox {s lam : ℝ} (hs : 0 < s) (hlam : 0 < lam) (N : ℕ)
    (f_lp : Lp ℝ 2 (laguerreWeight 0)) {x : ℝ} (hx : 0 < x) :
    temperedDerivLeft (⌊s⌋₊ + 1) s lam 0 (modelGalerkinApprox s lam hlam N f_lp) x =
      glfProjPosFun 0 lam hlam N f_lp x := by
  rw [modelGalerkinApprox_def, temperedDerivLeft_sum_genLaguerreFun_order hs hlam _ _ hx,
    glfProjPosFun_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hh_ne : hnab s s n ≠ 0 := by
    rw [hnab_self]
    exact (div_pos (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n]))
      (Nat.cast_pos.mpr (Nat.factorial_pos n))).ne'
  rw [div_mul_cancel₀ _ hh_ne]

/-- Variational Petrov–Galerkin predicate (Eq. `(3.32)`): $u_N \in
\mathcal{F}_N^{s,\lambda}(\mathbb{R}^+)$ such that
$({}_0\mathrm{D}_x^{s,\lambda} u_N, v_N) = (f, v_N)$ for all
$v_N \in \mathcal{F}_N^{0,\lambda}(\mathbb{R}^+)$. -/
def IsModelPetrovGalerkinSol (s lam : ℝ) (hlam : 0 < lam) (N : ℕ)
    (f_lp : Lp ℝ 2 (laguerreWeight 0)) (u_N : Lp ℝ 2 (laguerreWeight (-s))) : Prop :=
  u_N ∈ glfSubspace ℝ (-s) hlam N ∧
    ∃ hu : MemLp (fun x ↦ temperedDerivLeft (⌊s⌋₊ + 1) s lam 0 (u_N : ℝ → ℝ) x)
        2 (laguerreWeight 0),
      ∀ v_N ∈ glfSubspace ℝ 0 hlam N,
        ⟪hu.toLp (fun x ↦ temperedDerivLeft (⌊s⌋₊ + 1) s lam 0 (u_N : ℝ → ℝ) x), v_N⟫_ℝ =
          ⟪f_lp, v_N⟫_ℝ

/-- Unapplied definitional expansion of `IsModelPetrovGalerkinSol`. -/
theorem isModelPetrovGalerkinSol_def (s lam : ℝ) (hlam : 0 < lam) (N : ℕ)
    (f_lp : Lp ℝ 2 (laguerreWeight 0)) :
    IsModelPetrovGalerkinSol s lam hlam N f_lp = fun u_N ↦
      u_N ∈ glfSubspace ℝ (-s) hlam N ∧
        ∃ hu : MemLp (fun x ↦ temperedDerivLeft (⌊s⌋₊ + 1) s lam 0 (u_N : ℝ → ℝ) x)
            2 (laguerreWeight 0),
          ∀ v_N ∈ glfSubspace ℝ 0 hlam N,
            ⟪hu.toLp (fun x ↦ temperedDerivLeft (⌊s⌋₊ + 1) s lam 0 (u_N : ℝ → ℝ) x), v_N⟫_ℝ =
              ⟪f_lp, v_N⟫_ℝ := by rfl

/-- Well-posedness of Eq. `(3.32)`: `u_N` solves the Petrov–Galerkin scheme if and only if
`u_N = modelGalerkinApproxLp s lam hlam N f_lp`. -/
theorem isModelPetrovGalerkinSol_iff {s lam : ℝ} (hs : 0 < s) (hlam : 0 < lam) (N : ℕ)
    (f_lp : Lp ℝ 2 (laguerreWeight 0)) (u_N : Lp ℝ 2 (laguerreWeight (-s))) :
    IsModelPetrovGalerkinSol s lam hlam N f_lp u_N ↔
      u_N = modelGalerkinApproxLp s lam hlam N f_lp := by
  have hh_pos : ∀ n : ℕ, 0 < hnab s s n := fun n ↦ by
    rw [hnab_self]
    exact div_pos (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n]))
      (Nat.cast_pos.mpr (Nat.factorial_pos n))
  have hγ_pos : ∀ n : ℕ, 0 < laguerreNormConst 0 lam n := fun n ↦
    laguerreNormConst_pos (by norm_num) hlam n
  have hderiv_proj : ∀ (v : Lp ℝ 2 (laguerreWeight (-s))), v ∈ glfSubspace ℝ (-s) hlam N →
      (∀ x > 0, temperedDerivLeft (⌊s⌋₊ + 1) s lam 0 (v : ℝ → ℝ) x =
        ∑ n ∈ Finset.range (N + 1), (glfCoeff ℝ (-s) hlam v n * hnab s s n) *
          genLaguerreFun 0 lam n x) ∧
      MemLp (fun x ↦ temperedDerivLeft (⌊s⌋₊ + 1) s lam 0 (v : ℝ → ℝ) x) 2 (laguerreWeight 0) := by
    intro v hv
    have hv_eq : v = glfProjNeg ℝ s hlam N v := by
      rw [glfProjNeg_apply]
      exact ((glfOrthogonalProj_eq_self_iff ℝ (-s) hlam N).mpr hv).symm
    have hv_ae : (v : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)]
        glfProjNegFun s lam hlam N v := by
      rw [ae_restrict_Ioi_iff_ae_laguerreWeight (-s)]
      filter_upwards [coeFn_glfProjNegFun s lam hlam N v] with x hx
      rw [hx, ← hv_eq]
    have hpt : ∀ x > 0, temperedDerivLeft (⌊s⌋₊ + 1) s lam 0 (v : ℝ → ℝ) x =
        ∑ n ∈ Finset.range (N + 1), (glfCoeff ℝ (-s) hlam v n * hnab s s n) *
          genLaguerreFun 0 lam n x := fun x hx ↦ by
      rw [temperedDerivLeft_congr_ae_Ioi (⌊s⌋₊ + 1) s lam hv_ae hx, glfProjNegFun_def,
        temperedDerivLeft_sum_genLaguerreFun_order hs hlam _ _ hx]
    refine ⟨hpt, ?_⟩
    have hmem_sum : MemLp (fun x ↦ ∑ n ∈ Finset.range (N + 1),
        (glfCoeff ℝ (-s) hlam v n * hnab s s n) * genLaguerreFun 0 lam n x)
        2 (laguerreWeight 0) :=
      memLp_finset_sum_fun _ fun n _ ↦ (memLp_genLaguerreFun ℝ 0 hlam n).const_mul _
    refine hmem_sum.ae_eq ?_
    filter_upwards [ae_pos_laguerreWeight 0] with x hx
    exact (hpt x hx).symm
  constructor
  · rintro ⟨hu_mem, hu_der, horth⟩
    obtain ⟨hpt, _⟩ := hderiv_proj u_N hu_mem
    have hu_sum : u_N = ∑ n ∈ Finset.range (N + 1),
        glfCoeff ℝ (-s) hlam u_N n • genLaguerreFunLp ℝ (-s) hlam n := by
      have := (glfOrthogonalProj_eq_self_iff ℝ (-s) hlam N).mpr hu_mem
      nth_rw 1 [← this]
      rw [glfOrthogonalProj_eq_sum]
    have hma_sum : modelGalerkinApproxLp s lam hlam N f_lp = ∑ n ∈ Finset.range (N + 1),
        (glfCoeff ℝ 0 hlam f_lp n / hnab s s n) • genLaguerreFunLp ℝ (-s) hlam n :=
      Lp.ext ((coeFn_modelGalerkinApproxLp s lam hlam N f_lp).trans
        (coeFn_sum_smul_genLaguerreFunLp (-s) hlam _ _))
    rw [hu_sum, hma_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hnN : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have ht_eq := horth (genLaguerreFunLp ℝ 0 hlam n)
      (genLaguerreFunLp_mem_glfSubspace ℝ 0 hlam hnN)
    have hdu_lp : hu_der.toLp (fun x ↦ temperedDerivLeft (⌊s⌋₊ + 1) s lam 0 (u_N : ℝ → ℝ) x) =
        ∑ m ∈ Finset.range (N + 1), (glfCoeff ℝ (-s) hlam u_N m * hnab s s m) •
          genLaguerreFunLp ℝ 0 hlam m := by
      apply Lp.ext
      filter_upwards [hu_der.coeFn_toLp, ae_pos_laguerreWeight 0,
        coeFn_sum_smul_genLaguerreFunLp 0 hlam (Finset.range (N + 1))
          (fun m ↦ glfCoeff ℝ (-s) hlam u_N m * hnab s s m)] with x h1 hx h2
      rw [h1, hpt x hx, ← h2]
    rw [hdu_lp, sum_inner] at ht_eq
    have hlhs : (∑ m ∈ Finset.range (N + 1),
        ⟪(glfCoeff ℝ (-s) hlam u_N m * hnab s s m) • genLaguerreFunLp ℝ 0 hlam m,
          genLaguerreFunLp ℝ 0 hlam n⟫_ℝ) =
        (glfCoeff ℝ (-s) hlam u_N n * hnab s s n) * laguerreNormConst 0 lam n := by
      rw [Finset.sum_congr rfl fun m _ ↦ by
          rw [inner_smul_left, starRingEnd_apply, star_trivial, inner_genLaguerreFunLp,
            Algebra.algebraMap_self, RingHom.id_apply, abs_zero, mul_ite, mul_zero],
        Finset.sum_ite_eq' _ _ _, ite_eq_left hn]
    rw [hlhs] at ht_eq
    have hrhs : ⟪f_lp, genLaguerreFunLp ℝ 0 hlam n⟫_ℝ =
        glfCoeff ℝ 0 hlam f_lp n * laguerreNormConst 0 lam n := by
      rw [glfCoeff_real_eq_inner, abs_zero, div_mul_cancel₀ _ (hγ_pos n).ne']
    rw [hrhs] at ht_eq
    have hcn := mul_right_cancel₀ (hγ_pos n).ne' ht_eq
    rw [← hcn, mul_div_cancel_right₀ _ (hh_pos n).ne']
  · rintro rfl
    refine ⟨modelGalerkinApproxLp_mem_glfSubspace s lam hlam N f_lp, ?_⟩
    obtain ⟨_, hmem⟩ := hderiv_proj _ (modelGalerkinApproxLp_mem_glfSubspace s lam hlam N f_lp)
    refine ⟨hmem, fun v_N hv_N ↦ ?_⟩
    have hdu_lp : hmem.toLp (fun x ↦ temperedDerivLeft (⌊s⌋₊ + 1) s lam 0
          (modelGalerkinApproxLp s lam hlam N f_lp : ℝ → ℝ) x) =
        glfProjPos ℝ 0 hlam N f_lp := by
      apply Lp.ext
      filter_upwards [hmem.coeFn_toLp, ae_pos_laguerreWeight 0,
        coeFn_glfProjPosFun 0 lam hlam N f_lp] with x h1 hx h2
      have hae_u : (modelGalerkinApproxLp s lam hlam N f_lp : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)]
          modelGalerkinApprox s lam hlam N f_lp := by
        rw [ae_restrict_Ioi_iff_ae_laguerreWeight (-s)]
        exact coeFn_modelGalerkinApproxLp s lam hlam N f_lp
      rw [h1, temperedDerivLeft_congr_ae_Ioi (⌊s⌋₊ + 1) s lam hae_u hx,
        temperedDerivLeft_modelGalerkinApprox hs hlam N f_lp hx, h2]
    rw [hdu_lp, glfProjPos_apply]
    have horth := inner_glfOrthogonalProj_sub_self ℝ 0 hlam N f_lp hv_N
    rw [inner_sub_left] at horth
    linarith

/-- Residual norm identity `‖_0 D_x^{s,λ} u_N - f‖ = ‖Π_N^{0,λ} f - f‖` (`L1577`). -/
theorem weightedL2Norm_temperedDerivLeft_modelGalerkinApprox_sub {s lam : ℝ} (hs : 0 < s)
    (hlam : 0 < lam) (N : ℕ) {f : ℝ → ℝ} (hf : MemLp f 2 (laguerreWeight 0)) :
    weightedL2Norm 0 (fun x ↦ temperedDerivLeft (⌊s⌋₊ + 1) s lam 0
        (modelGalerkinApprox s lam hlam N (hf.toLp f)) x - f x) =
      ‖glfProjPos ℝ 0 hlam N (hf.toLp f) - hf.toLp f‖ := by
  set f_lp := hf.toLp f
  have hmem_proj := memLp_glfProjPosFun 0 lam hlam N f_lp
  have hcongr : (fun x ↦ temperedDerivLeft (⌊s⌋₊ + 1) s lam 0
        (modelGalerkinApprox s lam hlam N f_lp) x - f x) =ᵐ[laguerreWeight 0]
      fun x ↦ glfProjPosFun 0 lam hlam N f_lp x - f x := by
    filter_upwards [ae_pos_laguerreWeight 0] with x hx
    rw [temperedDerivLeft_modelGalerkinApprox hs hlam N f_lp hx]
  have hproj_lp : hmem_proj.toLp (glfProjPosFun 0 lam hlam N f_lp) = glfProjPos ℝ 0 hlam N f_lp :=
    Lp.ext (hmem_proj.coeFn_toLp.trans (coeFn_glfProjPosFun 0 lam hlam N f_lp))
  rw [weightedL2Norm_congr_ae hcongr, weightedL2Norm_sub_eq_norm_toLp_sub hmem_proj hf, hproj_lp]

/-- Right-sided tempered fractional derivative formula (`L1602`):
for $s > 0$, $\lambda > 0$, $n \in \mathbb{N}$, and $x > 0$,
${}_x\mathrm{D}_\infty^{s,\lambda} \mathcal{L}_n^{(0,\lambda)}(x) =
(2\lambda)^s x^{-s} \mathcal{L}_n^{(-s,\lambda)}(x)$. -/
theorem temperedDerivRightInf_genLaguerreFun_zero {s lam : ℝ} (hs : 0 < s) (hlam : 0 < lam)
    (n : ℕ) {x : ℝ} (hx : 0 < x) :
    temperedDerivRightInf (⌊s⌋₊ + 1) s lam (genLaguerreFun 0 lam n) x =
      (2 * lam) ^ s * x ^ (-s) * genLaguerreFun (-s) lam n x := by
  rw [temperedDerivRightInf_genLaguerreFun (⌊s⌋₊ + 1) hs
      (by exact_mod_cast Nat.lt_floor_add_one s) le_rfl hlam n x,
    add_zero, genLaguerreFun_neg_eq_rpow_mul hs.le]
  have hx_pow : x ^ s * x ^ (-s) = 1 := by
    rw [← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero]
  calc (2 * lam) ^ s * genLaguerreFun s lam n x
      = (2 * lam) ^ s * (x ^ s * x ^ (-s)) * genLaguerreFun s lam n x := by rw [hx_pow, mul_one]
    _ = (2 * lam) ^ s * x ^ (-s) * (x ^ s * genLaguerreFun s lam n x) := by ring

private lemma lintegral_enorm_kernel_le {s lam : ℝ} (hs : 0 < s) (hlam : 0 < lam)
    (f : ℝ → ℝ) (hf_sm : StronglyMeasurable f) :
    ∫⁻ x in Ioi (0 : ℝ),
        (ENNReal.ofReal ((Real.Gamma s)⁻¹) * ∫⁻ τ in Set.Ioo (0 : ℝ) x,
          ENNReal.ofReal ((x - τ) ^ (s - 1) * Real.exp (-(lam * (x - τ)))) * ‖f τ‖ₑ) ^ (2 : ℝ) *
          ENNReal.ofReal (x ^ (-s)) ≤
      ENNReal.ofReal (1 / (Real.Gamma (s + 1) * (2 * lam) ^ s)) *
        ∫⁻ τ in Ioi (0 : ℝ), ‖f τ‖ₑ ^ (2 : ℝ) := by
  have hG_pos : 0 < Real.Gamma s := Real.Gamma_pos_of_pos hs
  let μ₀ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let k : ℝ → ℝ → ℝ≥0∞ := fun x τ ↦ if τ < x then
    ENNReal.ofReal ((x - τ) ^ (s - 1) * Real.exp (-(2 * lam * (x - τ)))) * ‖f τ‖ₑ ^ (2 : ℝ) else 0
  have hk_meas : Measurable (Function.uncurry k) := by
    refine Measurable.ite (measurableSet_lt measurable_snd measurable_fst) ?_ measurable_const
    have h1 : Measurable (fun p : ℝ × ℝ ↦
        ENNReal.ofReal ((p.1 - p.2) ^ (s - 1) * Real.exp (-(2 * lam * (p.1 - p.2))))) :=
      (((measurable_fst.sub measurable_snd).pow_const (s - 1)).mul
        ((measurable_const.mul (measurable_fst.sub measurable_snd)).neg.exp)).ennreal_ofReal
    exact h1.mul ((hf_sm.measurable.comp measurable_snd).eNorm.pow_const 2)
  have hpt : ∀ x ∈ Ioi (0 : ℝ),
      (ENNReal.ofReal (Real.Gamma s)⁻¹ * ∫⁻ τ in Set.Ioo (0 : ℝ) x,
          ENNReal.ofReal ((x - τ) ^ (s - 1) * Real.exp (-(lam * (x - τ)))) * ‖f τ‖ₑ) ^ (2 : ℝ) *
          ENNReal.ofReal (x ^ (-s)) ≤
        ENNReal.ofReal (1 / (s * Real.Gamma s ^ 2)) * ∫⁻ τ, k x τ ∂μ₀ := by
    intro x (hx : 0 < x)
    have hcs : (∫⁻ τ in Set.Ioo (0 : ℝ) x,
          ENNReal.ofReal ((x - τ) ^ (s - 1) * Real.exp (-(lam * (x - τ)))) * ‖f τ‖ₑ) ^ (2 : ℝ) ≤
        ENNReal.ofReal (x ^ s / s) *
          ∫⁻ τ in Set.Ioo (0 : ℝ) x,
            ENNReal.ofReal ((x - τ) ^ (s - 1) * Real.exp (-(2 * lam * (x - τ)))) *
              ‖f τ‖ₑ ^ (2 : ℝ) := by
      let A : ℝ → ℝ≥0∞ := fun τ ↦ ENNReal.ofReal ((x - τ) ^ ((s - 1) / 2))
      let B : ℝ → ℝ≥0∞ := fun τ ↦
        ENNReal.ofReal ((x - τ) ^ ((s - 1) / 2) * Real.exp (-(lam * (x - τ)))) * ‖f τ‖ₑ
      have hA_meas : AEMeasurable A (volume.restrict (Set.Ioo (0 : ℝ) x)) :=
        ((measurable_const.sub measurable_id).pow_const _).ennreal_ofReal.aemeasurable
      have hB_meas : AEMeasurable B (volume.restrict (Set.Ioo (0 : ℝ) x)) :=
        ((((measurable_const.sub measurable_id).pow_const _).mul
          ((measurable_const.mul (measurable_const.sub measurable_id)).neg.exp)).ennreal_ofReal.mul
          hf_sm.measurable.eNorm).aemeasurable
      have hprod_eq : ∫⁻ τ in Set.Ioo (0 : ℝ) x,
            ENNReal.ofReal ((x - τ) ^ (s - 1) * Real.exp (-(lam * (x - τ)))) * ‖f τ‖ₑ =
          ∫⁻ τ in Set.Ioo (0 : ℝ) x, (A * B) τ := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
        have hsub : 0 < x - τ := sub_pos.mpr hτ.2
        dsimp only [Pi.mul_apply, A, B]
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hsub.le _),
          ← mul_assoc, ← Real.rpow_add hsub, show (s - 1) / 2 + (s - 1) / 2 = s - 1 by ring]
      have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Set.Ioo (0 : ℝ) x))
        Real.HolderConjugate.two_two hA_meas hB_meas
      have hhol_sq := ENNReal.rpow_le_rpow hhol (by norm_num : (0 : ℝ) ≤ 2)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), ← ENNReal.rpow_mul,
        ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one] at hhol_sq
      have hA_int : ∫⁻ τ in Set.Ioo (0 : ℝ) x, A τ ^ (2 : ℝ) = ENNReal.ofReal (x ^ s / s) := by
        have hint_a : IntervalIntegrable (fun τ : ℝ ↦ (x - τ) ^ (s - 1)) volume 0 x := by
          have hr0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (s - 1)) volume 0 x :=
            intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < s - 1)
          simpa [sub_zero, sub_self] using (hr0.comp_sub_left x).symm
        have hint_ioo := (intervalIntegrable_iff_integrableOn_Ioo_of_le hx.le).mp hint_a
        have hval : ∫ τ in Set.Ioo (0 : ℝ) x, (x - τ) ^ (s - 1) = x ^ s / s := by
          rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx.le,
            intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (s - 1)) x, sub_self,
            sub_zero, integral_rpow (Or.inl (by linarith : -1 < s - 1)),
            Real.zero_rpow (by linarith), sub_zero, show s - 1 + 1 = s by ring]
        rw [← hval, ofReal_integral_eq_lintegral_ofReal hint_ioo
          ((ae_restrict_iff' measurableSet_Ioo).mpr
            (.of_forall fun τ hτ ↦ Real.rpow_nonneg (sub_pos.mpr hτ.2).le _))]
        refine setLIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
        have hsub : 0 < x - τ := sub_pos.mpr hτ.2
        dsimp only [A]
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hsub.le _) (by norm_num),
          ← Real.rpow_mul hsub.le, show (s - 1) / 2 * 2 = s - 1 by ring]
      have hB_int : ∫⁻ τ in Set.Ioo (0 : ℝ) x, B τ ^ (2 : ℝ) =
          ∫⁻ τ in Set.Ioo (0 : ℝ) x,
            ENNReal.ofReal ((x - τ) ^ (s - 1) * Real.exp (-(2 * lam * (x - τ)))) *
              ‖f τ‖ₑ ^ (2 : ℝ) := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
        have hsub : 0 < x - τ := sub_pos.mpr hτ.2
        dsimp only [B]
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
          ENNReal.ofReal_rpow_of_nonneg
            (mul_nonneg (Real.rpow_nonneg hsub.le _) (Real.exp_pos _).le) (by norm_num),
          Real.mul_rpow (Real.rpow_nonneg hsub.le _) (Real.exp_pos _).le,
          ← Real.rpow_mul hsub.le, show (s - 1) / 2 * 2 = s - 1 by ring,
          show (Real.exp (-(lam * (x - τ)))) ^ (2 : ℝ) = Real.exp (-(2 * lam * (x - τ))) by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq,
              ← Real.exp_add]; congr 1; ring]
      rw [hprod_eq]
      exact hhol_sq.trans_eq (by rw [hA_int, hB_int, ENNReal.rpow_one])
    have hk_eq : ∫⁻ τ in Set.Ioo (0 : ℝ) x,
          ENNReal.ofReal ((x - τ) ^ (s - 1) * Real.exp (-(2 * lam * (x - τ)))) * ‖f τ‖ₑ ^ (2 : ℝ) =
        ∫⁻ τ, k x τ ∂μ₀ := by
      dsimp only [μ₀]
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr_ae (.of_forall fun τ ↦ ?_)
      by_cases hτ0 : (0 : ℝ) < τ
      · by_cases hτx : τ < x
        · rw [indicator_of_mem (Set.mem_Ioi.mpr hτ0),
            indicator_of_mem (Set.mem_Ioo.mpr ⟨hτ0, hτx⟩)]
          dsimp only [k]; rw [ite_eq_left hτx]
        · rw [indicator_of_mem (Set.mem_Ioi.mpr hτ0),
            indicator_of_notMem (show τ ∉ Set.Ioo (0 : ℝ) x from fun h ↦ hτx h.2)]
          dsimp only [k]; rw [ite_eq_right hτx]
      · rw [indicator_of_notMem (show τ ∉ Ioi (0 : ℝ) from hτ0),
          indicator_of_notMem (show τ ∉ Set.Ioo (0 : ℝ) x from fun h ↦ hτ0 h.1)]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr hG_pos.le) (by norm_num)]
    calc (ENNReal.ofReal ((Real.Gamma s)⁻¹ ^ (2 : ℝ)) *
            (∫⁻ τ in Set.Ioo (0 : ℝ) x, _) ^ (2 : ℝ)) * ENNReal.ofReal (x ^ (-s))
        ≤ (ENNReal.ofReal ((Real.Gamma s)⁻¹ ^ (2 : ℝ)) *
            (ENNReal.ofReal (x ^ s / s) * ∫⁻ τ, k x τ ∂μ₀)) * ENNReal.ofReal (x ^ (-s)) := by
          gcongr; rw [← hk_eq]; exact hcs
      _ = (ENNReal.ofReal ((Real.Gamma s)⁻¹ ^ (2 : ℝ)) * ENNReal.ofReal (x ^ s / s) *
            ENNReal.ofReal (x ^ (-s))) * ∫⁻ τ, k x τ ∂μ₀ := by ring
      _ = ENNReal.ofReal (1 / (s * Real.Gamma s ^ 2)) * ∫⁻ τ, k x τ ∂μ₀ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          have hx_pow : x ^ s * x ^ (-s) = 1 := by
            rw [← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero]
          have hsq_r : (Real.Gamma s)⁻¹ ^ (2 : ℝ) = (Real.Gamma s ^ 2)⁻¹ := by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_pow]
          rw [hsq_r, div_eq_mul_inv]
          calc ((Real.Gamma s ^ 2)⁻¹ * (x ^ s * s⁻¹)) * x ^ (-s)
              = (s * Real.Gamma s ^ 2)⁻¹ * (x ^ s * x ^ (-s)) := by ring
            _ = 1 / (s * Real.Gamma s ^ 2) := by rw [hx_pow, mul_one, one_div]
  have hint_swap : ∫⁻ x, (∫⁻ τ, k x τ ∂μ₀) ∂μ₀ = ∫⁻ τ, (∫⁻ x, k x τ ∂μ₀) ∂μ₀ :=
    lintegral_lintegral_swap hk_meas.aemeasurable
  have hinner : ∀ τ ∈ Ioi (0 : ℝ),
      ∫⁻ x, k x τ ∂μ₀ = ENNReal.ofReal (Real.Gamma s / (2 * lam) ^ s) * ‖f τ‖ₑ ^ (2 : ℝ) := by
    intro τ (hτ : 0 < τ)
    have hlhs : ∫⁻ x, k x τ ∂μ₀ = ∫⁻ x in Ioi τ,
        ENNReal.ofReal ((x - τ) ^ (s - 1) * Real.exp (-(2 * lam * (x - τ)))) *
          ‖f τ‖ₑ ^ (2 : ℝ) := by
      dsimp only [μ₀]
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
      have h2 : (Ioi (0 : ℝ)).indicator (fun y ↦ k y τ) =
          (Ioi (max 0 τ)).indicator (fun x ↦ ENNReal.ofReal
            ((x - τ) ^ (s - 1) * Real.exp (-(2 * lam * (x - τ)))) * ‖f τ‖ₑ ^ (2 : ℝ)) := by
        ext x
        by_cases hx0 : 0 < x
        · by_cases hxt : τ < x
          · rw [indicator_of_mem (Set.mem_Ioi.mpr hx0),
              indicator_of_mem (Set.mem_Ioi.mpr (max_lt hx0 hxt))]
            dsimp only [k]; rw [ite_eq_left hxt]
          · rw [indicator_of_mem (Set.mem_Ioi.mpr hx0),
              indicator_of_notMem (show x ∉ Ioi (max 0 τ) from fun h ↦
                hxt (lt_of_le_of_lt (le_max_right _ _) h))]
            dsimp only [k]; rw [ite_eq_right hxt]
        · rw [indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from hx0),
            indicator_of_notMem (show x ∉ Ioi (max 0 τ) from fun h ↦
              hx0 (lt_of_le_of_lt (le_max_left _ _) h))]
      rw [h2, max_eq_right hτ.le]
    rw [hlhs, lintegral_mul_const' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by simp))]
    congr 1
    rw [← lintegral_indicator measurableSet_Ioi]
    have hshift : (fun u : ℝ ↦ (Ioi τ).indicator
        (fun x ↦ ENNReal.ofReal ((x - τ) ^ (s - 1) * Real.exp (-(2 * lam * (x - τ))))) (u + τ)) =
        (Ioi (0 : ℝ)).indicator
          (fun u ↦ ENNReal.ofReal (u ^ (s - 1) * Real.exp (-(2 * lam * u)))) := by
      ext u; by_cases hu : 0 < u <;> simp [indicator, hu, add_sub_cancel_right]
    rw [← lintegral_add_right_eq_self _ τ, hshift, lintegral_indicator measurableSet_Ioi]
    have hint_lap := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hs (by positivity : 0 < 2 * lam)
    have hval := Real.integral_rpow_mul_exp_neg_mul_Ioi hs (by positivity : 0 < 2 * lam)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_lap
      ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun u hu ↦
        mul_nonneg (Real.rpow_nonneg (le_of_lt hu) _) (Real.exp_pos _).le)), hval,
      one_div, Real.inv_rpow (by positivity), ← div_eq_inv_mul]
  calc ∫⁻ x in Ioi (0 : ℝ), _
      ≤ ∫⁻ x, ENNReal.ofReal (1 / (s * Real.Gamma s ^ 2)) * ∫⁻ τ, k x τ ∂μ₀ ∂μ₀ :=
        setLIntegral_mono_ae' measurableSet_Ioi (.of_forall hpt)
    _ = ENNReal.ofReal (1 / (s * Real.Gamma s ^ 2)) * ∫⁻ x, (∫⁻ τ, k x τ ∂μ₀) ∂μ₀ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (1 / (s * Real.Gamma s ^ 2)) * ∫⁻ τ, (∫⁻ x, k x τ ∂μ₀) ∂μ₀ := by
        rw [hint_swap]
    _ = ENNReal.ofReal (1 / (s * Real.Gamma s ^ 2)) *
          ∫⁻ τ, ENNReal.ofReal (Real.Gamma s / (2 * lam) ^ s) * ‖f τ‖ₑ ^ (2 : ℝ) ∂μ₀ := by
        congr 1; exact setLIntegral_congr_fun measurableSet_Ioi hinner
    _ = (ENNReal.ofReal (1 / (s * Real.Gamma s ^ 2)) *
            ENNReal.ofReal (Real.Gamma s / (2 * lam) ^ s)) *
          ∫⁻ τ in Ioi (0 : ℝ), ‖f τ‖ₑ ^ (2 : ℝ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_assoc]
    _ = ENNReal.ofReal (1 / (Real.Gamma (s + 1) * (2 * lam) ^ s)) *
          ∫⁻ τ in Ioi (0 : ℝ), ‖f τ‖ₑ ^ (2 : ℝ) := by
        congr 1
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [Real.Gamma_add_one hs.ne']
        field_simp [hs.ne', hG_pos.ne', (Real.rpow_pos_of_pos (by positivity : 0 < 2 * lam) s).ne']

private lemma temperedModelExactSol_ae_eq_of_ae_Ioi {s lam : ℝ} {f g : ℝ → ℝ}
    (hfg : f =ᵐ[volume.restrict (Ioi 0)] g) {x : ℝ} :
    temperedModelExactSol s lam f x = temperedModelExactSol s lam g x := by
  rw [temperedModelExactSol_eq_integral_Ioo, temperedModelExactSol_eq_integral_Ioo]
  congr 1
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hfg] with τ hτ hτ_ioo
  rw [hτ hτ_ioo.1]

/-- Exact $L^2(\mathbb{R}^+) \to L^2_{\omega^{-s}}(\mathbb{R}^+)$ membership and norm estimate for
`temperedModelExactSol s lam f`, valid unconditionally for all $s > 0$, $\lambda > 0$, and
$f \in L^2(\mathbb{R}^+)$. -/
theorem memLp_temperedModelExactSol {s lam : ℝ} (hs : 0 < s) (hlam : 0 < lam)
    {f : ℝ → ℝ} (hf : MemLp f 2 (laguerreWeight 0)) :
    MemLp (temperedModelExactSol s lam f) 2 (laguerreWeight (-s)) ∧
      weightedL2Norm (-s) (temperedModelExactSol s lam f) ≤
        Real.sqrt (1 / (Real.Gamma (s + 1) * (2 * lam) ^ s)) * weightedL2Norm 0 f := by
  let f_sm : ℝ → ℝ := fun t ↦ if 0 < t then (hf.aestronglyMeasurable.mk f) t else 0
  have hf_sm : StronglyMeasurable f_sm :=
    StronglyMeasurable.ite measurableSet_Ioi hf.aestronglyMeasurable.stronglyMeasurable_mk
      stronglyMeasurable_const
  have hf_ae : f =ᵐ[volume.restrict (Ioi 0)] f_sm := by
    rw [ae_restrict_Ioi_iff_ae_laguerreWeight 0]
    filter_upwards [hf.aestronglyMeasurable.ae_eq_mk, ae_pos_laguerreWeight 0] with t ht ht0
    rw [ht]; simp [f_sm, ht0]
  let K₀ : ℝ → ℝ → ℝ := fun x τ ↦
    if 0 < τ ∧ τ < x then
      (((x - τ) ^ (s - 1) / Real.Gamma s) * Real.exp (-(lam * (x - τ)))) * f_sm τ else 0
  have hK₀_sm : StronglyMeasurable (Function.uncurry K₀) := by
    have hset : MeasurableSet {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1} :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_fst)
    refine StronglyMeasurable.ite hset ?_ stronglyMeasurable_const
    have hker : StronglyMeasurable (fun p : ℝ × ℝ ↦
        ((p.1 - p.2) ^ (s - 1) / Real.Gamma s) * Real.exp (-(lam * (p.1 - p.2)))) :=
      (((((measurable_fst.sub measurable_snd).pow_const (s - 1)).div_const _).mul
        ((measurable_const.mul (measurable_fst.sub measurable_snd)).neg.exp))).stronglyMeasurable
    exact hker.mul (hf_sm.comp_measurable measurable_snd)
  have hu_sm : StronglyMeasurable (fun x : ℝ ↦ ∫ τ : ℝ, K₀ x τ) :=
    hK₀_sm.integral_prod_right
  have hu_ae : temperedModelExactSol s lam f =ᵐ[laguerreWeight (-s)]
      fun x : ℝ ↦ ∫ τ : ℝ, K₀ x τ := by
    filter_upwards [ae_pos_laguerreWeight (-s)] with x _
    rw [temperedModelExactSol_ae_eq_of_ae_Ioi hf_ae, temperedModelExactSol_apply,
      temperedIntegralLeft_eq_integral, ← integral_indicator measurableSet_Ioo]
    congr 1; ext τ
    by_cases hτ : τ ∈ Ioo (0 : ℝ) x
    · simp [K₀, hτ.1, hτ.2]
    · simp [K₀, not_and.mpr fun h1 h2 ↦ hτ ⟨h1, h2⟩]
  have hu_aesm : AEStronglyMeasurable (temperedModelExactSol s lam f) (laguerreWeight (-s)) :=
    hu_sm.aestronglyMeasurable.congr hu_ae.symm
  have hG_pos : 0 < Real.Gamma s := Real.Gamma_pos_of_pos hs
  have hbound_int :
      ∫⁻ x : ℝ, ‖temperedModelExactSol s lam f x‖ₑ ^ (2 : ℝ) ∂(laguerreWeight (-s)) ≤
        ENNReal.ofReal (1 / (Real.Gamma (s + 1) * (2 * lam) ^ s)) *
          ∫⁻ τ : ℝ, ‖f τ‖ₑ ^ (2 : ℝ) ∂(laguerreWeight 0) := by
    have hL : ∫⁻ x : ℝ, ‖temperedModelExactSol s lam f x‖ₑ ^ (2 : ℝ) ∂(laguerreWeight (-s)) =
        ∫⁻ x in Ioi (0 : ℝ), ‖temperedModelExactSol s lam f_sm x‖ₑ ^ (2 : ℝ) *
          ENNReal.ofReal (x ^ (-s)) := by
      have hu_aesm' : AEStronglyMeasurable (temperedModelExactSol s lam f)
          ((volume.restrict (Ioi (0 : ℝ))).withDensity
            (fun x ↦ ENNReal.ofReal (laguerreWeightDensity (-s) x))) :=
        laguerreWeight_eq_Ioi_withDensity (-s) ▸ hu_aesm
      rw [laguerreWeight_eq_Ioi_withDensity,
        lintegral_withDensity_eq_lintegral_mul₀'
          (measurable_laguerreWeightDensity (-s)).ennreal_ofReal.aemeasurable
          (hu_aesm'.eNorm.pow_const (2 : ℝ))]
      refine setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
      dsimp only [Pi.mul_apply]
      rw [laguerreWeightDensity_apply, ite_eq_left hx,
        temperedModelExactSol_ae_eq_of_ae_Ioi hf_ae, mul_comm]
    have hR : ∫⁻ τ : ℝ, ‖f τ‖ₑ ^ (2 : ℝ) ∂(laguerreWeight 0) =
        ∫⁻ τ in Ioi (0 : ℝ), ‖f_sm τ‖ₑ ^ (2 : ℝ) := by
      rw [laguerreWeight_zero_eq_restrict_Ioi]
      refine lintegral_congr_ae ?_
      filter_upwards [hf_ae] with τ hτ
      rw [hτ]
    have hpt_u : ∀ x ∈ Ioi (0 : ℝ),
        ‖temperedModelExactSol s lam f_sm x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (x ^ (-s)) ≤
          (ENNReal.ofReal (Real.Gamma s)⁻¹ * ∫⁻ τ in Set.Ioo (0 : ℝ) x,
            ENNReal.ofReal ((x - τ) ^ (s - 1) * Real.exp (-(lam * (x - τ)))) * ‖f_sm τ‖ₑ) ^
            (2 : ℝ) * ENNReal.ofReal (x ^ (-s)) := fun x _ ↦ by
      gcongr
      rw [temperedModelExactSol_apply, temperedIntegralLeft_eq_integral]
      calc ‖∫ τ in Set.Ioo (0 : ℝ) x, (((x - τ) ^ (s - 1) / Real.Gamma s) *
              Real.exp (-(lam * (x - τ)))) • f_sm τ‖ₑ
          ≤ ∫⁻ τ in Set.Ioo (0 : ℝ) x, ‖(((x - τ) ^ (s - 1) / Real.Gamma s) *
              Real.exp (-(lam * (x - τ)))) • f_sm τ‖ₑ := eNorm_integral_le_lintegral_eNorm _
        _ = ENNReal.ofReal (Real.Gamma s)⁻¹ * ∫⁻ τ in Set.Ioo (0 : ℝ) x,
              ENNReal.ofReal ((x - τ) ^ (s - 1) * Real.exp (-(lam * (x - τ)))) * ‖f_sm τ‖ₑ := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine setLIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
            have hnn : 0 ≤ (x - τ) ^ (s - 1) / Real.Gamma s * Real.exp (-(lam * (x - τ))) :=
              mul_nonneg (div_nonneg (Real.rpow_nonneg (sub_pos.mpr hτ.2).le _) hG_pos.le)
                (Real.exp_pos _).le
            rw [smul_eq_mul, eNorm_mul, Real.eNorm_of_nonneg hnn, ← mul_assoc,
              ← ENNReal.ofReal_mul (inv_nonneg.mpr hG_pos.le)]
            congr 1; ring
    rw [hL, hR]
    exact (setLIntegral_mono_ae' measurableSet_Ioi (.of_forall hpt_u)).trans
      (lintegral_enorm_kernel_le hs hlam f_sm hf_sm)
  have hf_lt : ∫⁻ τ : ℝ, ‖f τ‖ₑ ^ (2 : ℝ) ∂(laguerreWeight 0) < ⊤ :=
    lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (by norm_num) ENNReal.coe_ne_top hf.eLpNorm_lt_top
  have hu_lt : ∫⁻ x : ℝ, ‖temperedModelExactSol s lam f x‖ₑ ^ (2 : ℝ) ∂(laguerreWeight (-s)) < ⊤ :=
    lt_of_le_of_lt hbound_int (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf_lt)
  have hu_mem : MemLp (temperedModelExactSol s lam f) 2 (laguerreWeight (-s)) :=
    (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
      (by norm_num) ENNReal.coe_ne_top hu_aesm).mpr hu_lt
  refine ⟨hu_mem, ?_⟩
  rw [weightedL2Norm_apply, weightedL2Norm_apply,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hu_aesm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  have hpow_le := ENNReal.rpow_le_rpow hbound_int (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ← Real.sqrt_eq_rpow] at hpow_le
  have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hf_lt.ne)) hpow_le
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at hto

/-- $L^2_{\omega^{-s}}$ norm bound for `temperedModelExactSol s lam f`. -/
theorem weightedL2Norm_temperedModelExactSol_le {s lam : ℝ} (hs : 0 < s) (hlam : 0 < lam)
    {f : ℝ → ℝ} (hf : MemLp f 2 (laguerreWeight 0)) :
    weightedL2Norm (-s) (temperedModelExactSol s lam f) ≤
      Real.sqrt (1 / (Real.Gamma (s + 1) * (2 * lam) ^ s)) * weightedL2Norm 0 f :=
  (memLp_temperedModelExactSol hs hlam hf).2

/-- Exact GLF coefficient identity for `u = temperedModelExactSol s lam f`:
for all $s > 0$, $\lambda > 0$, $f \in L^2(\mathbb{R}^+)$, and $n \in \mathbb{N}$,
$\hat{u}_n = \frac{\hat{f}_n}{h_n^{s, s}}$. -/
theorem glfCoeff_temperedModelExactSol {s lam : ℝ} (hs : 0 < s) (hlam : 0 < lam)
    {f : ℝ → ℝ} (hf : MemLp f 2 (laguerreWeight 0)) (n : ℕ) :
    glfCoeff ℝ (-s) hlam
        ((memLp_temperedModelExactSol hs hlam hf).1.toLp (temperedModelExactSol s lam f)) n =
      glfCoeff ℝ 0 hlam (hf.toLp f) n / hnab s s n := by
  have hu := (memLp_temperedModelExactSol hs hlam hf).1
  set u_lp := hu.toLp (temperedModelExactSol s lam f)
  set f_lp := hf.toLp f
  have hG_pos : 0 < Real.Gamma s := Real.Gamma_pos_of_pos hs
  let f_sm : ℝ → ℝ := fun t ↦ if 0 < t then (hf.aestronglyMeasurable.mk f) t else 0
  have hf_sm : StronglyMeasurable f_sm :=
    StronglyMeasurable.ite measurableSet_Ioi hf.aestronglyMeasurable.stronglyMeasurable_mk
      stronglyMeasurable_const
  have hf_ae : f =ᵐ[volume.restrict (Ioi 0)] f_sm := by
    rw [ae_restrict_Ioi_iff_ae_laguerreWeight 0]
    filter_upwards [hf.aestronglyMeasurable.ae_eq_mk, ae_pos_laguerreWeight 0] with t ht ht0
    rw [ht]; simp [f_sm, ht0]
  have hflp_ae : (f_lp : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)] f_sm :=
    ((ae_restrict_Ioi_iff_ae_laguerreWeight 0).mpr hf.coeFn_toLp).trans hf_ae
  let μ₀ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let K : ℝ → ℝ → ℝ := fun x τ ↦ if τ < x then
    (((x - τ) ^ (s - 1) / Real.Gamma s) * Real.exp (-(lam * (x - τ)))) * f_sm τ *
      genLaguerreFun s lam n x else 0
  have hK_sm : StronglyMeasurable (Function.uncurry K) := by
    refine StronglyMeasurable.ite (measurableSet_lt measurable_snd measurable_fst) ?_
      stronglyMeasurable_const
    have h1 : StronglyMeasurable (fun p : ℝ × ℝ ↦
        ((p.1 - p.2) ^ (s - 1) / Real.Gamma s) * Real.exp (-(lam * (p.1 - p.2)))) :=
      (((((measurable_fst.sub measurable_snd).pow_const (s - 1)).div_const _).mul
        ((measurable_const.mul (measurable_fst.sub measurable_snd)).neg.exp))).stronglyMeasurable
    have h2 : StronglyMeasurable (fun p : ℝ × ℝ ↦ genLaguerreFun s lam n p.1) := by
      have hm : Measurable (genLaguerreFun s lam n) := by
        have hfun : genLaguerreFun s lam n = fun x : ℝ ↦
            Real.exp (-lam * x) * (Polynomial.genLaguerre ℝ s n).eval (2 * lam * x) := by
          ext x; exact genLaguerreFun_of_nonneg hs.le lam n x
        rw [hfun]
        exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
          ((Polynomial.genLaguerre ℝ s n).continuous.comp
            (continuous_const.mul continuous_id)).measurable
      exact (hm.comp measurable_fst).stronglyMeasurable
    exact (h1.mul (hf_sm.comp_measurable measurable_snd)).mul h2
  have hK_int : Integrable (Function.uncurry K) (μ₀.prod μ₀) := by
    refine ⟨hK_sm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hK_sm.measurable.eNorm.aemeasurable]
    let A : ℝ → ℝ≥0∞ := fun x ↦ ‖genLaguerreFun (-s) lam n x‖ₑ * ENNReal.ofReal (x ^ (-s / 2))
    let B : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (x ^ (-s / 2)) *
      (ENNReal.ofReal (Real.Gamma s)⁻¹ * ∫⁻ τ in Set.Ioo (0 : ℝ) x,
        ENNReal.ofReal ((x - τ) ^ (s - 1) * Real.exp (-(lam * (x - τ)))) * ‖f_sm τ‖ₑ)
    have hgen_meas : Measurable (genLaguerreFun (-s) lam n) := by
      have hfun : genLaguerreFun (-s) lam n = fun x : ℝ ↦
          x ^ s * Real.exp (-lam * x) * (Polynomial.genLaguerre ℝ s n).eval (2 * lam * x) := by
        ext x; exact genLaguerreFun_neg_of_pos hs lam n x
      rw [hfun]
      exact ((measurable_id.pow_const s).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable).mul
        ((Polynomial.genLaguerre ℝ s n).continuous.comp
          (continuous_const.mul continuous_id)).measurable
    have hA_m : AEMeasurable A μ₀ :=
      (hgen_meas.eNorm.mul (measurable_id.pow_const _).ennreal_ofReal).aemeasurable
    have hB_m : AEMeasurable B μ₀ := by
      have hker_m : Measurable (fun p : ℝ × ℝ ↦
          if p.2 ∈ Set.Ioo (0 : ℝ) p.1 then
            ENNReal.ofReal ((p.1 - p.2) ^ (s - 1) * Real.exp (-(lam * (p.1 - p.2)))) *
              ‖f_sm p.2‖ₑ
          else 0) :=
        Measurable.ite ((measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_lt measurable_snd measurable_fst))
          ((((measurable_fst.sub measurable_snd).pow_const (s - 1)).mul
            ((measurable_const.mul (measurable_fst.sub measurable_snd)).neg.exp)).ennreal_ofReal.mul
            (hf_sm.measurable.comp measurable_snd).eNorm)
          measurable_const
      have heq_Ioo : (fun x : ℝ ↦ ∫⁻ τ in Set.Ioo (0 : ℝ) x,
            ENNReal.ofReal ((x - τ) ^ (s - 1) * Real.exp (-(lam * (x - τ)))) * ‖f_sm τ‖ₑ) =
          fun x : ℝ ↦ ∫⁻ τ : ℝ, (if τ ∈ Set.Ioo (0 : ℝ) x then
            ENNReal.ofReal ((x - τ) ^ (s - 1) * Real.exp (-(lam * (x - τ)))) *
              ‖f_sm τ‖ₑ else 0) := by
        ext x; rw [← lintegral_indicator measurableSet_Ioo]
        exact lintegral_congr fun τ ↦ by simp [Set.indicator]
      refine ((measurable_id.pow_const _).ennreal_ofReal.mul ?_).aemeasurable
      refine measurable_const.mul ?_
      rw [heq_Ioo]
      exact hker_m.lintegral_prod_right'
    have hle_AB : ∫⁻ x, (∫⁻ τ, ‖Function.uncurry K (x, τ)‖ₑ ∂μ₀) ∂μ₀ ≤ ∫⁻ x, (A * B) x ∂μ₀ := by
      refine setLIntegral_mono_ae' measurableSet_Ioi (.of_forall fun x (hx : 0 < x) ↦ ?_)
      have hglf_eq : ‖genLaguerreFun s lam n x‖ₑ =
          ‖genLaguerreFun (-s) lam n x‖ₑ * ENNReal.ofReal (x ^ (-s)) := by
        rw [genLaguerreFun_neg_eq_rpow_mul hs.le, eNorm_mul,
          Real.eNorm_of_nonneg (Real.rpow_nonneg hx.le s), mul_comm (ENNReal.ofReal (x ^ s)),
          mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hx.le _),
          ← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one, mul_one]
      have hx_split : ENNReal.ofReal (x ^ (-s)) =
          ENNReal.ofReal (x ^ (-s / 2)) * ENNReal.ofReal (x ^ (-s / 2)) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hx.le _), ← Real.rpow_add hx,
          show -s / 2 + -s / 2 = -s by ring]
      have hK_rw : ∫⁻ τ, ‖Function.uncurry K (x, τ)‖ₑ ∂μ₀ =
          ‖genLaguerreFun s lam n x‖ₑ * (ENNReal.ofReal (Real.Gamma s)⁻¹ *
            ∫⁻ τ in Set.Ioo (0 : ℝ) x,
              ENNReal.ofReal ((x - τ) ^ (s - 1) * Real.exp (-(lam * (x - τ)))) * ‖f_sm τ‖ₑ) := by
        dsimp only [μ₀]
        rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← lintegral_const_mul' _ _ (by simp)]
        refine lintegral_congr_ae (.of_forall fun τ ↦ ?_)
        by_cases hτ0 : 0 < τ
        · by_cases hτx : τ < x
          · dsimp only
            rw [indicator_of_mem (Set.mem_Ioi.mpr hτ0),
              indicator_of_mem (Set.mem_Ioo.mpr ⟨hτ0, hτx⟩)]
            dsimp only [Function.uncurry_apply_pair, K]
            rw [ite_eq_left hτx, eNorm_mul, eNorm_mul,
              show ((x - τ) ^ (s - 1) / Real.Gamma s * Real.exp (-(lam * (x - τ)))) =
                (Real.Gamma s)⁻¹ * ((x - τ) ^ (s - 1) * Real.exp (-(lam * (x - τ)))) by ring,
              Real.eNorm_of_nonneg (mul_nonneg (inv_nonneg.mpr hG_pos.le)
                (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hτx).le _) (Real.exp_pos _).le)),
              ENNReal.ofReal_mul (inv_nonneg.mpr hG_pos.le)]
            ring
          · dsimp only
            rw [indicator_of_mem (Set.mem_Ioi.mpr hτ0),
              indicator_of_notMem (show τ ∉ Set.Ioo (0 : ℝ) x from fun h ↦ hτx h.2)]
            dsimp only [Function.uncurry_apply_pair, K]
            rw [ite_eq_right hτx, eNorm_zero, mul_zero, mul_zero]
        · dsimp only
          rw [indicator_of_notMem (show τ ∉ Ioi (0 : ℝ) from hτ0),
            indicator_of_notMem (show τ ∉ Set.Ioo (0 : ℝ) x from fun h ↦ hτ0 h.1),
            mul_zero, mul_zero]
      rw [hK_rw, hglf_eq, hx_split]
      exact le_of_eq (by simp only [Pi.mul_apply, A, B, mul_assoc])
    have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq μ₀ Real.HolderConjugate.two_two hA_m hB_m
    have hA_fin : ∫⁻ x, A x ^ (2 : ℝ) ∂μ₀ < ⊤ := by
      have h_eq : ∫⁻ x, A x ^ (2 : ℝ) ∂μ₀ =
          ∫⁻ x, ‖genLaguerreFun (-s) lam n x‖ₑ ^ (2 : ℝ) ∂(laguerreWeight (-s)) := by
        rw [laguerreWeight_eq_Ioi_withDensity,
          lintegral_withDensity_eq_lintegral_mul₀'
            (measurable_laguerreWeightDensity (-s)).ennreal_ofReal.aemeasurable
            (hgen_meas.eNorm.pow_const _).aemeasurable]
        refine setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
        dsimp only [A, Pi.mul_apply]
        rw [laguerreWeightDensity_apply, ite_eq_left hx,
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
          ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hx.le _) (by norm_num),
          ← Real.rpow_mul hx.le, show -s / 2 * 2 = -s by ring, mul_comm]
      rw [h_eq]
      exact lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (by norm_num) ENNReal.coe_ne_top
        (memLp_genLaguerreFun ℝ (-s) hlam n).eLpNorm_lt_top
    have hB_fin : ∫⁻ x, B x ^ (2 : ℝ) ∂μ₀ < ⊤ := by
      have h_eq : ∫⁻ x, B x ^ (2 : ℝ) ∂μ₀ =
          ∫⁻ x in Ioi (0 : ℝ),
            (ENNReal.ofReal (Real.Gamma s)⁻¹ * ∫⁻ τ in Set.Ioo (0 : ℝ) x,
              ENNReal.ofReal ((x - τ) ^ (s - 1) * Real.exp (-(lam * (x - τ)))) * ‖f_sm τ‖ₑ) ^
              (2 : ℝ) * ENNReal.ofReal (x ^ (-s)) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
        dsimp only [B]
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
          ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hx.le _) (by norm_num),
          ← Real.rpow_mul hx.le, show -s / 2 * 2 = -s by ring, mul_comm]
      rw [h_eq]
      have hf_sm_lt : ∫⁻ τ in Ioi (0 : ℝ), ‖f_sm τ‖ₑ ^ (2 : ℝ) < ⊤ := by
        have h1 : ∫⁻ τ in Ioi (0 : ℝ), ‖f_sm τ‖ₑ ^ (2 : ℝ) =
            ∫⁻ τ, ‖f τ‖ₑ ^ (2 : ℝ) ∂(laguerreWeight 0) := by
          rw [laguerreWeight_zero_eq_restrict_Ioi]
          refine lintegral_congr_ae ?_
          filter_upwards [hf_ae] with τ hτ
          rw [hτ]
        rw [h1]
        exact lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (by norm_num) ENNReal.coe_ne_top
          hf.eLpNorm_lt_top
      exact (lintegral_enorm_kernel_le hs hlam f_sm hf_sm).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf_sm_lt)
    exact lt_of_le_of_lt (hle_AB.trans hhol)
      (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hA_fin.ne)
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) hB_fin.ne))
  have hswap := integral_integral_swap hK_int
  have hK_left : (∫ x in Ioi (0 : ℝ), ∫ τ in Ioi (0 : ℝ), K x τ) =
      ∫ x in Ioi (0 : ℝ), u_lp x * (genLaguerreFun (-s) lam n x * x ^ (-s)) := by
    have hK_prod := (integrable_prod_iff hK_sm.aestronglyMeasurable).mp hK_int
    refine setIntegral_congr_ae measurableSet_Ioi ?_
    have huae : (u_lp : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)] temperedModelExactSol s lam f := by
      rw [ae_restrict_Ioi_iff_ae_laguerreWeight (-s)]
      exact hu.coeFn_toLp
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp huae,
      (ae_restrict_iff' measurableSet_Ioi).mp hK_prod.1] with x hx_u _ (hx : 0 < x)
    rw [hx_u hx, temperedModelExactSol_ae_eq_of_ae_Ioi hf_ae, temperedModelExactSol_apply,
      temperedIntegralLeft_eq_integral, genLaguerreFun_neg_eq_rpow_mul hs.le,
      show x ^ s * genLaguerreFun s lam n x * x ^ (-s) = genLaguerreFun s lam n x by
        rw [mul_comm (x ^ s), mul_assoc, ← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero,
          mul_one]]
    rw [← integral_mul_const (genLaguerreFun s lam n x)]
    have hcongr_τ : (fun τ : ℝ ↦ (Ioi (0 : ℝ)).indicator (K x) τ) =
        (Set.Ioo (0 : ℝ) x).indicator (fun τ ↦ (((x - τ) ^ (s - 1) / Real.Gamma s) *
          Real.exp (-(lam * (x - τ)))) • f_sm τ * genLaguerreFun s lam n x) := by
      ext τ
      by_cases hτ0 : 0 < τ
      · by_cases hτx : τ < x
        · rw [indicator_of_mem (Set.mem_Ioi.mpr hτ0),
            indicator_of_mem (Set.mem_Ioo.mpr ⟨hτ0, hτx⟩)]
          dsimp only [K]; rw [ite_eq_left hτx, smul_eq_mul]
        · rw [indicator_of_mem (Set.mem_Ioi.mpr hτ0),
            indicator_of_notMem (show τ ∉ Set.Ioo (0 : ℝ) x from fun h ↦ hτx h.2)]
          dsimp only [K]; rw [ite_eq_right hτx]
      · rw [indicator_of_notMem (show τ ∉ Set.Ioi (0 : ℝ) from hτ0),
          indicator_of_notMem (show τ ∉ Set.Ioo (0 : ℝ) x from fun h ↦ hτ0 h.1)]
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo, hcongr_τ]
  have hK_right : (∫ τ in Ioi (0 : ℝ), ∫ x in Ioi (0 : ℝ), K x τ) =
      (2 * lam) ^ (-s) * ∫ τ in Ioi (0 : ℝ), f_lp τ * (genLaguerreFun 0 lam n τ * τ ^ (0 : ℝ)) := by
    have h1 : ∀ τ ∈ Ioi (0 : ℝ), ∫ x in Ioi (0 : ℝ), K x τ =
        f_sm τ * ((2 * lam) ^ (-s) * genLaguerreFun 0 lam n τ) := fun τ (hτ : 0 < τ) ↦ by
      have hcongr_x : (Ioi (0 : ℝ)).indicator (fun x ↦ K x τ) =
          (Ioi τ).indicator (fun x ↦ f_sm τ * ((((x - τ) ^ (s - 1) / Real.Gamma s) *
            Real.exp (-(lam * (x - τ)))) * genLaguerreFun s lam n x)) := by
        ext x
        by_cases hx0 : 0 < x
        · by_cases hτx : τ < x
          · rw [indicator_of_mem (Set.mem_Ioi.mpr hx0), indicator_of_mem (Set.mem_Ioi.mpr hτx)]
            dsimp only [K]; rw [ite_eq_left hτx]; ring
          · rw [indicator_of_mem (Set.mem_Ioi.mpr hx0),
              indicator_of_notMem (show x ∉ Ioi τ from hτx)]
            dsimp only [K]; rw [ite_eq_right hτx]
        · simp [indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from hx0),
            indicator_of_notMem (show x ∉ Ioi τ from fun h ↦ hx0 (hτ.trans h))]
      have hint_eq : (∫ a in Ioi τ, (((a - τ) ^ (s - 1) / Real.Gamma s) *
            Real.exp (-(lam * (a - τ)))) * genLaguerreFun s lam n a) =
          temperedIntegralRightInf s lam (genLaguerreFun s lam n) τ := by
        rw [temperedIntegralRightInf_eq_integral]
        exact setIntegral_congr_fun measurableSet_Ioi fun a _ ↦ (smul_eq_mul _ _).symm
      rw [← integral_indicator measurableSet_Ioi, hcongr_x, integral_indicator measurableSet_Ioi,
        integral_const_mul, hint_eq, temperedIntegralRightInf_genLaguerreFun hs le_rfl hlam n τ,
        sub_self]
    rw [setIntegral_congr_fun measurableSet_Ioi h1, ← integral_const_mul]
    refine setIntegral_congr_ae measurableSet_Ioi ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hflp_ae] with τ hτ (hτ0 : 0 < τ)
    rw [hτ hτ0, Real.rpow_zero, mul_one]; ring
  rw [glfCoeff_eq_setIntegral ℝ (-s) hlam u_lp n, glfCoeff_eq_setIntegral ℝ 0 hlam f_lp n]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, abs_neg, abs_of_pos hs, abs_zero]
  rw [← hK_left, hswap, hK_right]
  have h2lam : 0 < 2 * lam := by positivity
  have hG_s : Real.Gamma ((n : ℝ) + s + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])).ne'
  rw [laguerreNormConst_def, laguerreNormConst_def, hnab_self,
    show (n : ℝ) + 1 + s = (n : ℝ) + s + 1 by ring, zero_add,
    Real.rpow_add h2lam, Real.rpow_one, Real.rpow_neg h2lam.le]
  simp only [Real.Gamma_nat_eq_factorial, add_zero]
  field_simp [hG_s, h2lam.ne', (Real.rpow_pos_of_pos h2lam s).ne',
    (Nat.cast_pos.mpr (Nat.factorial_pos n)).ne']

/-- Equivalence of `modelGalerkinApproxLp` with the orthogonal projection
`glfProjNeg ℝ s hlam N u_lp` onto $\mathcal{F}_N^{s,\lambda}(\mathbb{R}^+)$. -/
theorem modelGalerkinApproxLp_eq_glfProjNeg {s lam : ℝ} (hs : 0 < s) (hlam : 0 < lam) (N : ℕ)
    {f : ℝ → ℝ} (hf : MemLp f 2 (laguerreWeight 0)) :
    modelGalerkinApproxLp s lam hlam N (hf.toLp f) =
      glfProjNeg ℝ s hlam N
        ((memLp_temperedModelExactSol hs hlam hf).1.toLp (temperedModelExactSol s lam f)) := by
  apply Lp.ext
  have hu := (memLp_temperedModelExactSol hs hlam hf).1
  filter_upwards [coeFn_modelGalerkinApproxLp s lam hlam N (hf.toLp f),
    coeFn_glfProjNegFun s lam hlam N (hu.toLp (temperedModelExactSol s lam f))] with x h1 h2
  rw [h1, ← h2, modelGalerkinApprox_apply, glfProjNegFun_apply]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [glfCoeff_temperedModelExactSol hs hlam hf n]

/-- Exact $L^2_{\omega^{-s}}$ orthogonality (Eq. `(3.34)`):
$(u_N - u, w_N)_{\omega^{-s}} = 0$ for all $w_N \in \mathcal{F}_N^{s,\lambda}(\mathbb{R}^+)$. -/
theorem inner_modelGalerkinApproxLp_sub_exact_eq_zero {s lam : ℝ} (hs : 0 < s) (hlam : 0 < lam)
    (N : ℕ) {f : ℝ → ℝ} (hf : MemLp f 2 (laguerreWeight 0))
    {w_N : Lp ℝ 2 (laguerreWeight (-s))} (hw : w_N ∈ glfSubspace ℝ (-s) hlam N) :
    ⟪modelGalerkinApproxLp s lam hlam N (hf.toLp f) -
        (memLp_temperedModelExactSol hs hlam hf).1.toLp (temperedModelExactSol s lam f),
      w_N⟫_ℝ = 0 := by
  rw [modelGalerkinApproxLp_eq_glfProjNeg hs hlam N hf, glfProjNeg_apply]
  exact inner_glfOrthogonalProj_sub_self ℝ (-s) hlam N _ hw

/-- Right-derivative orthogonality (Eq. `(3.35)`): for any
$v_N(x) = \sum_{n=0}^N c_n \mathcal{L}_n^{(0,\lambda)}(x)$,
$(u_N - u, {}_x\mathrm{D}_\infty^{s,\lambda} v_N)_{L^2(\mathbb{R}^+)} = 0$. -/
theorem inner_modelGalerkinApprox_sub_exact_temperedDerivRightInf_eq_zero {s lam : ℝ}
    (hs : 0 < s) (hlam : 0 < lam) (N : ℕ) {f : ℝ → ℝ} (hf : MemLp f 2 (laguerreWeight 0))
    (c : ℕ → ℝ) :
    ∫ x in Ioi (0 : ℝ),
        (modelGalerkinApprox s lam hlam N (hf.toLp f) x - temperedModelExactSol s lam f x) *
          (∑ n ∈ Finset.range (N + 1),
            c n * temperedDerivRightInf (⌊s⌋₊ + 1) s lam (genLaguerreFun 0 lam n) x) = 0 := by
  have hu := (memLp_temperedModelExactSol hs hlam hf).1
  set u_lp := hu.toLp (temperedModelExactSol s lam f)
  set w_N : Lp ℝ 2 (laguerreWeight (-s)) :=
    ∑ n ∈ Finset.range (N + 1), ((2 * lam) ^ s * c n) • genLaguerreFunLp ℝ (-s) hlam n
  have hw_mem : w_N ∈ glfSubspace ℝ (-s) hlam N :=
    Submodule.sum_mem _ fun n hn ↦ Submodule.smul_mem _ _
      (genLaguerreFunLp_mem_glfSubspace ℝ (-s) hlam (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)))
  have horth := inner_modelGalerkinApproxLp_sub_exact_eq_zero hs hlam N hf hw_mem
  rw [MeasureTheory.L2.inner_def] at horth
  have horth_wd : (∫ x : ℝ,
        ⟪((modelGalerkinApproxLp s lam hlam N (hf.toLp f) - u_lp :
            Lp ℝ 2 (laguerreWeight (-s))) : ℝ → ℝ) x, (w_N : ℝ → ℝ) x⟫_ℝ
          ∂(volume.restrict (Ioi (0 : ℝ))).withDensity
            (fun x ↦ ENNReal.ofReal (laguerreWeightDensity (-s) x))) = 0 := by
    simpa only [← laguerreWeight_eq_Ioi_withDensity] using horth
  rw [integral_withDensity_eq_integral_toReal_smul
    (measurable_laguerreWeightDensity (-s)).ennreal_ofReal
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at horth_wd
  have hcongr : (fun x : ℝ ↦
        (modelGalerkinApprox s lam hlam N (hf.toLp f) x - temperedModelExactSol s lam f x) *
          (∑ n ∈ Finset.range (N + 1),
            c n * temperedDerivRightInf (⌊s⌋₊ + 1) s lam (genLaguerreFun 0 lam n) x)) =ᵐ[
        volume.restrict (Ioi 0)]
      fun x : ℝ ↦ (ENNReal.ofReal (laguerreWeightDensity (-s) x)).toReal •
        ⟪((modelGalerkinApproxLp s lam hlam N (hf.toLp f) - u_lp : Lp ℝ 2 (laguerreWeight (-s))) :
            ℝ → ℝ) x,
          (w_N : ℝ → ℝ) x⟫_ℝ := by
    have h1 : ⇑(modelGalerkinApproxLp s lam hlam N (hf.toLp f) - u_lp) =ᵐ[
        volume.restrict (Ioi 0)]
        fun x ↦ modelGalerkinApprox s lam hlam N (hf.toLp f) x -
          temperedModelExactSol s lam f x := by
      rw [ae_restrict_Ioi_iff_ae_laguerreWeight (-s)]
      filter_upwards [Lp.coeFn_sub (modelGalerkinApproxLp s lam hlam N (hf.toLp f)) u_lp,
        coeFn_modelGalerkinApproxLp s lam hlam N (hf.toLp f), hu.coeFn_toLp] with x hsub hma hu_x
      rw [hsub, Pi.sub_apply, hma, hu_x]
    have h2 : ⇑w_N =ᵐ[volume.restrict (Ioi 0)]
        fun x ↦ ∑ n ∈ Finset.range (N + 1),
          ((2 * lam) ^ s * c n) * genLaguerreFun (-s) lam n x := by
      rw [ae_restrict_Ioi_iff_ae_laguerreWeight (-s)]
      exact (coeFn_sum_smul_genLaguerreFunLp (-s) hlam (Finset.range (N + 1)) _).symm
    filter_upwards [ae_restrict_mem measurableSet_Ioi, h1, h2] with x (hx : 0 < x) hx1 hx2
    rw [ENNReal.toReal_ofReal (laguerreWeightDensity_nonneg _ x), laguerreWeightDensity_apply,
      ite_eq_left hx, smul_eq_mul, RCLike.inner_apply, conj_trivial,
      mul_comm (⇑w_N x), hx1, hx2]
    have hsum : ∑ n ∈ Finset.range (N + 1),
          c n * temperedDerivRightInf (⌊s⌋₊ + 1) s lam (genLaguerreFun 0 lam n) x =
        x ^ (-s) * ∑ n ∈ Finset.range (N + 1),
          ((2 * lam) ^ s * c n) * genLaguerreFun (-s) lam n x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [temperedDerivRightInf_genLaguerreFun_zero hs hlam n hx]; ring
    rw [hsum]; ring
  rw [integral_congr_ae hcongr, horth_wd]

end PetrovGalerkinAndOrthogonality

end Papers.arxiv_1703_04942
