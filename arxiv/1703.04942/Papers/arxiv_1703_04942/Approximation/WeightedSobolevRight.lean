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

public import Papers.arxiv_1703_04942.Approximation.WeightedSobolevDefs

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Right-Sided Generalized Laguerre Approximation Theorems (`arXiv:1703.04942`, §3.2.2)

Formalizes the right-sided approximation theorems (Theorem 3.4, Eq. `(3.29)`,
Section 3.2.2 `L1461–L1513`) of Chen–Shen–Wang (`arXiv:1703.04942v1`):

* Direct derivation of the spectral differentiation coefficient identity
  `glfCoeff_temperedDerivRightInf_eq` from `MemBNuLam ν lam r u` and `LocallyTemperedSmoothRight`
  for all $0 \le s \le r$, using $k$-fold integration by parts and Fubini's theorem.
* Exact Gamma-ratio and asymptotic $L^2_{\omega^{\nu + s}}$ error estimates (`thm_app_II_exact`,
  `thm_app_II_asymptotic`), plus concrete infinite-tail witness `witness_thm_app_II`.

## Main declarations

* `glfCoeff_temperedDerivRightInf_eq`, `thm_app_II_exact`, `thm_app_II_asymptotic`,
  `witness_thm_app_II`.

## Source correspondence (`final_submitted.tex`, `arXiv:1703.04942v1`)

* Section 3.2.2 (`L1477–L1513`, Theorem 3.4, Eq. `(3.29)`): `thm_app_II_exact`,
  `thm_app_II_asymptotic`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Polynomial Set
open scoped ContDiff ENNReal InnerProductSpace Nat Real Topology

namespace Papers.arxiv_1703_04942

section RightApproximationTheorem

private lemma integrableOn_Ioi_comp_mul_pos {f : ℝ → ℝ} {a c : ℝ} (hc : 0 < c)
    (hf : IntegrableOn f (Ioi (c * a))) :
    IntegrableOn (fun t ↦ f (c * t)) (Ioi a) := by
  rw [← integrable_indicator_iff measurableSet_Ioi] at hf ⊢
  rw [show (Ioi a).indicator (fun t ↦ f (c * t)) = fun t ↦ (Ioi (c * a)).indicator f (c * t) from
    _root_.funext fun t ↦ by simp [Set.indicator, mul_lt_mul_iff_right₀ hc]]
  exact hf.comp_mul_left' hc.ne'

private lemma rl_rightInf_integrable_and_contDiffAt_laguerre (ord : ℕ) {μ ν lam : ℝ}
    (hμ_lt : μ < ord) (hν : 0 ≤ ν) (hlam : 0 < lam) (n : ℕ) (x : ℝ) :
    (∀ᶠ y in 𝓝 x, IntegrableOn (fun t : ℝ ↦
        ((t - y) ^ ((ord : ℝ) - μ - 1) / Real.Gamma ((ord : ℝ) - μ)) *
          (Real.exp (-(lam * t)) * genLaguerreFun ν lam n t)) (Ioi y)) ∧
    ContDiffAt ℝ ord (riemannLiouvilleIntegralRightInf ((ord : ℝ) - μ)
      (fun t ↦ Real.exp (-(lam * t)) * genLaguerreFun ν lam n t)) x := by
  have h2lam : 0 < 2 * lam := by positivity
  have hσ : 0 < (ord : ℝ) - μ := sub_pos.mpr hμ_lt
  have hfn : (fun t : ℝ ↦ Real.exp (-(lam * t)) * genLaguerreFun ν lam n t) =
      fun t : ℝ ↦ (fun u : ℝ ↦ Real.exp (-u) * (Polynomial.genLaguerre ℝ ν n).eval u)
        (2 * lam * t) := by
    ext t; rw [genLaguerreFun_of_nonneg hν, ← mul_assoc, ← Real.exp_add]; congr 2; ring
  refine ⟨Filter.Eventually.of_forall fun y ↦ ?_, ?_⟩
  · have him := integrableOn_Ioi_comp_mul_pos h2lam
      (Polynomial.integrableOn_Ioi_sub_rpow_mul_exp_neg_genLaguerre hσ ν n (2 * lam * y))
    refine IntegrableOn.congr_fun (him.const_mul ((2 * lam) ^ (-((ord : ℝ) - μ - 1))))
      (fun t (ht : y < t) ↦ ?_) measurableSet_Ioi
    rw [show 2 * lam * t - 2 * lam * y = 2 * lam * (t - y) by ring,
      Real.mul_rpow h2lam.le (sub_pos.mpr ht).le, genLaguerreFun_of_nonneg hν]
    have hp1 : (2 * lam) ^ (-((ord : ℝ) - μ - 1)) * (2 * lam) ^ ((ord : ℝ) - μ - 1) = 1 := by
      rw [← Real.rpow_add h2lam, neg_add_cancel, Real.rpow_zero]
    have hexp : Real.exp (-(lam * t)) * Real.exp (-lam * t) = Real.exp (-(2 * lam * t)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc _ = ((2 * lam) ^ (-((ord : ℝ) - μ - 1)) * (2 * lam) ^ ((ord : ℝ) - μ - 1)) *
            ((t - y) ^ ((ord : ℝ) - μ - 1) / Real.Gamma ((ord : ℝ) - μ)) *
            (Real.exp (-(2 * lam * t)) * (Polynomial.genLaguerre ℝ ν n).eval (2 * lam * t)) := by
          ring
      _ = _ := by rw [hp1, ← hexp]; ring
  · have h_eval : riemannLiouvilleIntegralRightInf ((ord : ℝ) - μ)
        (fun t ↦ Real.exp (-(lam * t)) * genLaguerreFun ν lam n t) = fun y ↦
        (2 * lam) ^ (-((ord : ℝ) - μ)) * (Real.exp (-(2 * lam * y)) *
          (Polynomial.genLaguerre ℝ (ν - ((ord : ℝ) - μ)) n).eval (2 * lam * y)) := by
      ext y
      rw [hfn, riemannLiouvilleIntegralRightInf_comp_mul h2lam
          (fun u ↦ Real.exp (-u) * (Polynomial.genLaguerre ℝ ν n).eval u),
        smul_eq_mul, riemannLiouvilleIntegralRightInf_def]
      simp only [smul_eq_mul]
      rw [Polynomial.integral_Ioi_sub_rpow_mul_exp_neg_genLaguerre hσ ν n (2 * lam * y)]
    rw [h_eval]
    have hpoly : ContDiff ℝ ⊤
        (fun y : ℝ ↦ (Polynomial.genLaguerre ℝ (ν - ((ord : ℝ) - μ)) n).eval (2 * lam * y)) := by
      simp_rw [Polynomial.eval_eq_sum_range]; fun_prop
    exact contDiffAt_const.mul
      (((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id).neg).mul
        hpoly).of_le le_top).contDiffAt

private lemma rl_rightInf_sum_laguerre (ord : ℕ) {μ ν lam : ℝ} (hμ_lt : μ < ord)
    (hν : 0 ≤ ν) (hlam : 0 < lam) (S : Finset ℕ) (c : ℕ → ℝ) (x : ℝ) :
    (∀ᶠ y in 𝓝 x, IntegrableOn (fun t : ℝ ↦
        ((t - y) ^ ((ord : ℝ) - μ - 1) / Real.Gamma ((ord : ℝ) - μ)) *
          (Real.exp (-(lam * t)) * ∑ n ∈ S, c n * genLaguerreFun ν lam n t)) (Ioi y)) ∧
    (riemannLiouvilleIntegralRightInf ((ord : ℝ) - μ)
        (fun t ↦ Real.exp (-(lam * t)) * ∑ n ∈ S, c n * genLaguerreFun ν lam n t) =ᶠ[𝓝 x]
      fun y ↦ ∑ n ∈ S, c n * riemannLiouvilleIntegralRightInf ((ord : ℝ) - μ)
        (fun t ↦ Real.exp (-(lam * t)) * genLaguerreFun ν lam n t) y) ∧
    ContDiffAt ℝ ord (fun y ↦ ∑ n ∈ S, c n * riemannLiouvilleIntegralRightInf
      ((ord : ℝ) - μ) (fun t ↦ Real.exp (-(lam * t)) * genLaguerreFun ν lam n t) y) x := by
  let g : ℕ → ℝ → ℝ := fun n t ↦ c n * (Real.exp (-(lam * t)) * genLaguerreFun ν lam n t)
  have hall : ∀ᶠ y in 𝓝 x, ∀ n ∈ S, IntegrableOn (fun t : ℝ ↦
      ((t - y) ^ ((ord : ℝ) - μ - 1) / Real.Gamma ((ord : ℝ) - μ)) * g n t) (Ioi y) :=
    (Filter.eventually_all_finset S).mpr fun n _ ↦ by
      filter_upwards [(rl_rightInf_integrable_and_contDiffAt_laguerre ord hμ_lt hν hlam n x).1]
        with y hy
      exact IntegrableOn.congr_fun (hy.const_mul (c n))
        (fun t _ ↦ by dsimp only [g]; ring) measurableSet_Ioi
  have heq : (fun t : ℝ ↦ Real.exp (-(lam * t)) * ∑ n ∈ S, c n * genLaguerreFun ν lam n t) =
      fun t ↦ ∑ n ∈ S, g n t := by
    ext t; simp only [g, Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by ring
  refine ⟨hall.mono fun y hy ↦ ?_, hall.mono fun y hy ↦ ?_, ?_⟩
  · have hmul : (fun t ↦ ((t - y) ^ ((ord : ℝ) - μ - 1) / Real.Gamma ((ord : ℝ) - μ)) *
          (Real.exp (-(lam * t)) * ∑ n ∈ S, c n * genLaguerreFun ν lam n t)) =
        fun t ↦ ∑ n ∈ S,
          ((t - y) ^ ((ord : ℝ) - μ - 1) / Real.Gamma ((ord : ℝ) - μ)) * g n t := by
      ext t; rw [congrFun heq t, Finset.mul_sum]
    exact hmul ▸ integrable_finsetSum S fun n hn ↦ hy n hn
  · rw [heq, riemannLiouvilleIntegralRightInf_def]; simp only [smul_eq_mul, Finset.mul_sum]
    change ∫ t in Ioi y, (∑ i ∈ S,
      (t - y) ^ ((ord : ℝ) - μ - 1) / Real.Gamma ((ord : ℝ) - μ) * g i t) = _
    rw [integral_finsetSum S fun n hn ↦ hy n hn]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [riemannLiouvilleIntegralRightInf_def, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by simp only [g, smul_eq_mul]; ring
  · exact ContDiffAt.sum fun n _ ↦ contDiffAt_const.mul
      (rl_rightInf_integrable_and_contDiffAt_laguerre ord hμ_lt hν hlam n x).2

private lemma temperedDerivRightInf_genLaguerreFun_of_nonneg (k : ℕ) {μ ν lam : ℝ}
    (hμ0 : 0 ≤ μ) (hμk : μ < k) (hν : 0 ≤ ν) (hlam : 0 < lam) (n : ℕ) (x : ℝ) :
    temperedDerivRightInf k μ lam (genLaguerreFun ν lam n) x =
      (2 * lam) ^ μ * genLaguerreFun (μ + ν) lam n x := by
  rcases hμ0.eq_or_lt with rfl | hμ_pos
  · have h2lam : 0 < 2 * lam := by positivity
    have heq : (fun t : ℝ ↦ Real.exp (-(lam * t)) * genLaguerreFun ν lam n t) =
        fun t ↦ (fun s ↦ Real.exp (-s) * (Polynomial.genLaguerre ℝ ν n).eval s)
          (2 * lam * t) := by
      ext t; rw [genLaguerreFun_of_nonneg hν, ← mul_assoc, ← Real.exp_add]; congr 2; ring
    simp only [temperedDerivRightInf_def, smul_eq_mul, Real.rpow_zero, zero_add, one_mul]
    rw [heq, riemannLiouvilleDerivRightInfOrder_comp_mul h2lam
        (fun s ↦ Real.exp (-s) * (Polynomial.genLaguerre ℝ ν n).eval s),
      smul_eq_mul, riemannLiouvilleDerivRightInfOrder_exp_neg_mul_genLaguerre k hμk ν n
        (2 * lam * x),
      add_zero, Real.rpow_zero, one_mul, genLaguerreFun_of_nonneg hν, ← mul_assoc,
      ← Real.exp_add, show lam * x + -(2 * lam * x) = -lam * x by ring]
  · exact temperedDerivRightInf_genLaguerreFun k hμ_pos hμk hν hlam n x

private lemma temperedDerivRightInf_sum_genLaguerreFun (ord : ℕ) {μ ν lam : ℝ} (hμ0 : 0 ≤ μ)
    (hμ_lt : μ < ord) (hν : 0 ≤ ν) (hlam : 0 < lam) (s : Finset ℕ) (c : ℕ → ℝ) (x : ℝ) :
    temperedDerivRightInf ord μ lam (fun t ↦ ∑ n ∈ s, c n * genLaguerreFun ν lam n t) x =
      ∑ n ∈ s, c n * ((2 * lam) ^ μ * genLaguerreFun (μ + ν) lam n x) := by
  obtain ⟨_, hev, _⟩ := rl_rightInf_sum_laguerre ord hμ_lt hν hlam s c x
  have hcd : ∀ n ∈ s, ContDiffAt ℝ ord (fun y ↦ c n * riemannLiouvilleIntegralRightInf
      ((ord : ℝ) - μ) (fun t ↦ Real.exp (-(lam * t)) * genLaguerreFun ν lam n t) y) x :=
    fun n _ ↦ contDiffAt_const.mul
      (rl_rightInf_integrable_and_contDiffAt_laguerre ord hμ_lt hν hlam n x).2
  rw [temperedDerivRightInf_def, smul_eq_mul, riemannLiouvilleDerivRightInfOrder_def, smul_eq_mul]
  change Real.exp (lam * x) * ((-1 : ℝ) ^ ord * iteratedDeriv ord
    (riemannLiouvilleIntegralRightInf ((ord : ℝ) - μ)
      (fun t ↦ Real.exp (-(lam * t)) * ∑ n ∈ s, c n * genLaguerreFun ν lam n t)) x) = _
  rw [hev.iteratedDeriv_eq ord, iteratedDeriv_fun_sum hcd, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [iteratedDeriv_const_mul_field,
    ← temperedDerivRightInf_genLaguerreFun_of_nonneg ord hμ0 hμ_lt hν hlam n x,
    temperedDerivRightInf_def, smul_eq_mul, riemannLiouvilleDerivRightInfOrder_def, smul_eq_mul]
  simp_rw [smul_eq_mul]; ring

/-- Spectral differentiation coefficient identity for any finite linear combination of
nonnegative-index generalized Laguerre functions $\sum_{n \in s} c_n \mathcal{L}_n^{(\nu,
\lambda)}$ with $\nu \ge 0$ and $s \ge 0$. -/
private lemma glfCoeff_temperedDerivRightInf_sum {ν lam s : ℝ} (hν : 0 ≤ ν) (hlam : 0 < lam)
    (hs : 0 ≤ s) (S : Finset ℕ) (c : ℕ → ℝ)
    (hu0 : MemLp (fun x ↦ ∑ n ∈ S, c n * genLaguerreFun ν lam n x) 2 (laguerreWeight ν))
    (hus : MemLp (fun x ↦ temperedDerivRightInf (⌊s⌋₊ + 1) s lam
      (fun t ↦ ∑ n ∈ S, c n * genLaguerreFun ν lam n t) x) 2 (laguerreWeight (ν + s)))
    (n : ℕ) :
    glfCoeff ℝ (ν + s) hlam (hus.toLp _) n = (2 * lam) ^ s * glfCoeff ℝ ν hlam (hu0.toLp _) n := by
  have hu_lp : hu0.toLp _ = ∑ j ∈ S, c j • genLaguerreFunLp ℝ ν hlam j :=
    Lp.ext (hu0.coeFn_toLp.trans (coeFn_sum_smul_genLaguerreFunLp ν hlam S c))
  have hds_lp : hus.toLp _ =
      ∑ j ∈ S, (c j * (2 * lam) ^ s) • genLaguerreFunLp ℝ (ν + s) hlam j := by
    apply Lp.ext
    filter_upwards [hus.coeFn_toLp,
      coeFn_sum_smul_genLaguerreFunLp (ν + s) hlam S (fun j ↦ c j * (2 * lam) ^ s)]
      with x h1 h2
    have hs_lt : s < ((⌊s⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_floor_add_one s
    rw [h1]
    change temperedDerivRightInf (⌊s⌋₊ + 1) s lam
      (fun t ↦ ∑ n ∈ S, c n * genLaguerreFun ν lam n t) x = _
    rw [temperedDerivRightInf_sum_genLaguerreFun (⌊s⌋₊ + 1) hs hs_lt hν hlam S c x, ← h2]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [add_comm s ν]; ring
  rw [hu_lp, hds_lp, glfCoeff_sum_smul_genLaguerreFunLp, glfCoeff_sum_smul_genLaguerreFunLp]
  split_ifs
  · ring
  · simp

private lemma locallyTemperedSmoothRight_of_glfSubspace {ν lam : ℝ} (hν : 0 ≤ ν) (hlam : 0 < lam)
    {s : ℝ} (S : Finset ℕ) (c : ℕ → ℝ) :
    LocallyTemperedSmoothRight lam s (fun x ↦ ∑ n ∈ S, c n * genLaguerreFun ν lam n x) := by
  rw [locallyTemperedSmoothRight_iff]
  intro x _
  have hs_lt : s < ((⌊s⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_floor_add_one s
  obtain ⟨hint, hev, hcd⟩ := rl_rightInf_sum_laguerre (⌊s⌋₊ + 1) hs_lt hν hlam S c x
  exact ⟨hint, hcd.congr_of_eventuallyEq hev⟩

private lemma thm_app_II_sub_eq {ν lam s : ℝ} (hν : 0 < ν) (hlam : 0 < lam) (N : ℕ)
    (u_lp : Lp ℝ 2 (laguerreWeight ν)) {u : ℝ → ℝ} (hsmooth : LocallyTemperedSmoothRight lam s u)
    {x : ℝ} (hx : 0 < x) :
    temperedDerivRightInf (⌊s⌋₊ + 1) s lam
        (fun t ↦ glfProjPosFun ν lam hlam N u_lp t - u t) x =
      temperedDerivRightInf (⌊s⌋₊ + 1) s lam (glfProjPosFun ν lam hlam N u_lp) x -
        temperedDerivRightInf (⌊s⌋₊ + 1) s lam u x := by
  obtain ⟨hp_int, hp_cd⟩ := locallyTemperedSmoothRight_iff.mp
    (locallyTemperedSmoothRight_of_glfSubspace hν.le hlam (s := s) (Finset.range (N + 1))
      (glfCoeff ℝ ν hlam u_lp)) x hx
  obtain ⟨hu_int, hu_cd⟩ := locallyTemperedSmoothRight_iff.mp hsmooth x hx
  simp only [glfProjPosFun_def, temperedDerivRightInf_def, smul_eq_mul,
    riemannLiouvilleDerivRightInfOrder_def]
  have hsub_rl : riemannLiouvilleIntegralRightInf (((⌊s⌋₊ + 1 : ℕ) : ℝ) - s)
        ((fun t ↦ Real.exp (-(lam * t)) *
          ∑ n ∈ Finset.range (N + 1), glfCoeff ℝ ν hlam u_lp n * genLaguerreFun ν lam n t) -
        (fun t ↦ Real.exp (-(lam * t)) * u t)) =ᶠ[𝓝 x]
      riemannLiouvilleIntegralRightInf (((⌊s⌋₊ + 1 : ℕ) : ℝ) - s)
          (fun t ↦ Real.exp (-(lam * t)) *
            ∑ n ∈ Finset.range (N + 1), glfCoeff ℝ ν hlam u_lp n * genLaguerreFun ν lam n t) -
        riemannLiouvilleIntegralRightInf (((⌊s⌋₊ + 1 : ℕ) : ℝ) - s)
          (fun t ↦ Real.exp (-(lam * t)) * u t) := by
    filter_upwards [hp_int, hu_int] with y hpy huy
    exact riemannLiouvilleIntegralRightInf_sub hpy huy
  rw [show (fun t : ℝ ↦ Real.exp (-(lam * t)) *
        ((∑ n ∈ Finset.range (N + 1), glfCoeff ℝ ν hlam u_lp n * genLaguerreFun ν lam n t) -
          u t)) =
      (fun t ↦ Real.exp (-(lam * t)) *
        ∑ n ∈ Finset.range (N + 1), glfCoeff ℝ ν hlam u_lp n * genLaguerreFun ν lam n t) -
      (fun t ↦ Real.exp (-(lam * t)) * u t) from _root_.funext fun t ↦ by simp [mul_sub],
    hsub_rl.iteratedDeriv_eq (⌊s⌋₊ + 1),
    iteratedDeriv_sub (hp_cd.of_le le_rfl) (hu_cd.of_le le_rfl)]
  ring

private lemma right_floor_sub_eq {s : ℝ} (hs : 0 ≤ s) {m : ℕ} (hm1 : 1 ≤ m)
    (hmk : m ≤ ⌊s⌋₊ + 1) :
    let k : ℕ := ⌊s⌋₊ + 1
    let s_m : ℝ := s - ((k - m : ℕ) : ℝ)
    0 ≤ s_m ∧ s_m ≤ s ∧ ⌊s_m⌋₊ + 1 = m ∧ ((⌊s_m⌋₊ + 1 : ℕ) : ℝ) - s_m = (k : ℝ) - s := by
  intro k s_m
  have hfl_le : (⌊s⌋₊ : ℝ) ≤ s := Nat.floor_le hs
  have hs_lt : s < (k : ℝ) := by exact_mod_cast Nat.lt_floor_add_one s
  have hkm_le : k - m ≤ ⌊s⌋₊ := by dsimp only [k]; omega
  have hs_m_ge : ((m - 1 : ℕ) : ℝ) ≤ s_m := by
    have h1 : (m - 1 : ℕ) + (k - m) = ⌊s⌋₊ := by dsimp only [k]; omega
    have h2 : ((m - 1 : ℕ) : ℝ) + ((k - m : ℕ) : ℝ) = (⌊s⌋₊ : ℝ) := by exact_mod_cast h1
    dsimp only [s_m]; linarith
  have hs_m_lt : s_m < ((m - 1 : ℕ) : ℝ) + 1 := by
    have h1 : (m - 1 : ℕ) + 1 + (k - m) = k := by omega
    have h2 : (((m - 1 : ℕ) : ℝ) + 1) + ((k - m : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast h1
    dsimp only [s_m]; linarith
  have hs_m_nn : 0 ≤ s_m := (Nat.cast_nonneg (α := ℝ) (m - 1)).trans hs_m_ge
  have hs_m_le : s_m ≤ s := by dsimp only [s_m]; linarith [Nat.cast_nonneg (α := ℝ) (k - m)]
  have hfl_eq : ⌊s_m⌋₊ = m - 1 := Nat.floor_eq_iff hs_m_nn |>.mpr ⟨hs_m_ge, hs_m_lt⟩
  have hfl_succ : ⌊s_m⌋₊ + 1 = m := by omega
  have hσ_eq : ((⌊s_m⌋₊ + 1 : ℕ) : ℝ) - s_m = (k : ℝ) - s := by
    rw [hfl_succ]; dsimp only [s_m]
    have h1 : ((k - m : ℕ) : ℝ) = (k : ℝ) - (m : ℝ) := Nat.cast_sub hmk
    rw [h1]; ring
  exact ⟨hs_m_nn, hs_m_le, hfl_succ, hσ_eq⟩

private lemma memLp_exp_mul_iteratedDeriv_rlRightInf {ν lam s r : ℝ} (_hlam : 0 < lam)
    (hs : 0 ≤ s) (hsr : s ≤ r) {u : ℝ → ℝ} (hu : MemBNuLam ν lam r u)
    {m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ ⌊s⌋₊ + 1) :
    let k : ℕ := ⌊s⌋₊ + 1
    let σ : ℝ := (k : ℝ) - s
    let s_m : ℝ := s - ((k - m : ℕ) : ℝ)
    let G : ℝ → ℝ := riemannLiouvilleIntegralRightInf σ (fun t ↦ Real.exp (-(lam * t)) * u t)
    MemLp (fun x ↦ Real.exp (lam * x) * iteratedDeriv m G x) 2 (laguerreWeight (ν + s_m)) := by
  intro k σ s_m G
  obtain ⟨hs_m_nn, hs_m_le, hfl_succ, hσ_eq⟩ := right_floor_sub_eq hs hm1 hmk
  have hmem := (hu.memDeriv s_m hs_m_nn (hs_m_le.trans hsr)).const_mul ((-1 : ℝ) ^ m)
  refine hmem.ae_eq (.of_forall fun x ↦ ?_)
  have hsign : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  change (-1 : ℝ) ^ m * temperedDerivRightInf (⌊s_m⌋₊ + 1) s_m lam u x = _
  rw [temperedDerivRightInf_def, riemannLiouvilleDerivRightInfOrder_def]
  simp_rw [smul_eq_mul]
  rw [hσ_eq, hfl_succ]
  change (-1 : ℝ) ^ m * (Real.exp (lam * x) * ((-1 : ℝ) ^ m * iteratedDeriv m G x)) = _
  calc (-1 : ℝ) ^ m * (Real.exp (lam * x) * ((-1 : ℝ) ^ m * iteratedDeriv m G x))
      = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) * (Real.exp (lam * x) * iteratedDeriv m G x) := by ring
    _ = Real.exp (lam * x) * iteratedDeriv m G x := by rw [hsign, one_mul]

private lemma integrableOn_iteratedDeriv_rlRightInf_mul_rpow_poly {ν lam a : ℝ} (hlam : 0 < lam)
    {F : ℝ → ℝ} (hF : MemLp (fun x ↦ Real.exp (lam * x) * F x) 2 (laguerreWeight ν))
    (hνa : ν / 2 ≤ a) (Q : ℝ[X]) :
    IntegrableOn (fun x : ℝ ↦ F x * (x ^ a * Q.eval (2 * lam * x))) (Ioi 0) := by
  let A : ℝ → ℝ := fun x ↦ (Real.exp (lam * x) * F x) * x ^ (ν / 2)
  let B : ℝ → ℝ := fun x ↦ x ^ (a - ν / 2) * Real.exp (-lam * x) * Q.eval (2 * lam * x)
  have hA_ae : (fun x ↦ Real.exp (lam * x) * F x) =ᵐ[volume.restrict (Ioi 0)]
      hF.aestronglyMeasurable.mk (fun x ↦ Real.exp (lam * x) * F x) :=
    (ae_restrict_Ioi_iff_ae_laguerreWeight ν).mpr hF.aestronglyMeasurable.ae_eq_mk
  have hA_meas : AEStronglyMeasurable A (volume.restrict (Ioi 0)) :=
    (hF.aestronglyMeasurable.stronglyMeasurable_mk.aestronglyMeasurable.congr hA_ae.symm).mul
      (measurable_id.pow_const _).aestronglyMeasurable
  have hA_sq : IntegrableOn (fun x : ℝ ↦ ‖A x‖ ^ 2) (Ioi 0) := by
    have hmem := (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF
    rw [laguerreWeight_eq_Ioi_withDensity,
      integrable_withDensity_iff (measurable_laguerreWeightDensity ν).ennreal_ofReal
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hmem
    refine IntegrableOn.congr_fun
      (show IntegrableOn _ (Ioi (0 : ℝ)) volume from ⟨hmem.1, hmem.2⟩)
      (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
    have hxp : (x ^ (ν / 2)) ^ 2 = x ^ ν := by
      rw [← Real.rpow_natCast (x ^ (ν / 2)) 2, ← Real.rpow_mul hx.le,
        show ν / 2 * ((2 : ℕ) : ℝ) = ν by push_cast; ring]
    dsimp only [A]
    rw [ENNReal.toReal_ofReal (laguerreWeightDensity_nonneg _ x), laguerreWeightDensity_apply,
      ite_eq_left hx, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow, mul_pow, hxp]
    ring
  have hA : MemLp A 2 (volume.restrict (Ioi 0)) :=
    (memLp_two_iff_integrable_sq_norm hA_meas).mpr hA_sq
  have hB : MemLp B 2 (volume.restrict (Ioi 0)) :=
    memLp_rpow_mul_exp_neg_mul_poly (sub_nonneg.mpr hνa) hlam Q
  refine IntegrableOn.congr_fun
    (show IntegrableOn (fun x ↦ A x * B x) (Ioi (0 : ℝ)) volume from hA.integrable_mul hB)
    (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
  dsimp only [A, B]
  have hxpow : x ^ (ν / 2) * x ^ (a - ν / 2) = x ^ a := by rw [← Real.rpow_add hx, add_sub_cancel]
  have hexp : Real.exp (lam * x) * Real.exp (-lam * x) = 1 := by
    rw [← Real.exp_add, show lam * x + -lam * x = 0 by ring, Real.exp_zero]
  calc (Real.exp (lam * x) * F x) * x ^ (ν / 2) *
        (x ^ (a - ν / 2) * Real.exp (-lam * x) * Q.eval (2 * lam * x))
      = (Real.exp (lam * x) * Real.exp (-lam * x)) * F x *
          ((x ^ (ν / 2) * x ^ (a - ν / 2)) * Q.eval (2 * lam * x)) := by ring
    _ = F x * (x ^ a * Q.eval (2 * lam * x)) := by rw [hexp, hxpow, one_mul]

private lemma integrableOn_rlRightInf_kernel_prod {ν lam σ a : ℝ} (_hν : 0 < ν) (hlam : 0 < lam)
    (hσ : 0 < σ) (ha : -1 < a) (hνa : ν / 2 ≤ a + σ) {u : ℝ → ℝ}
    (hu : MemLp u 2 (laguerreWeight ν)) (Q : ℝ[X]) :
    let u_sm : ℝ → ℝ := fun t ↦ if 0 < t then (hu.aestronglyMeasurable.mk u) t else 0
    let K : ℝ → ℝ → ℝ := fun x t ↦ if x < t then
      ((t - x) ^ (σ - 1) / Real.Gamma σ) * (Real.exp (-(lam * t)) * u_sm t) *
        (x ^ a * Q.eval (2 * lam * x)) else 0
    u =ᵐ[volume.restrict (Ioi 0)] u_sm ∧
      Integrable (Function.uncurry K)
        ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  intro u_sm K
  let μ₀ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have h2lam : 0 < 2 * lam := by positivity
  have hu_sm : StronglyMeasurable u_sm :=
    StronglyMeasurable.ite measurableSet_Ioi hu.aestronglyMeasurable.stronglyMeasurable_mk
      stronglyMeasurable_const
  have hu_ae : u =ᵐ[μ₀] u_sm := by
    rw [ae_restrict_Ioi_iff_ae_laguerreWeight ν]
    filter_upwards [hu.aestronglyMeasurable.ae_eq_mk, ae_pos_laguerreWeight ν] with t ht ht0
    rw [ht]; simp [u_sm, ht0]
  have hK_sm : StronglyMeasurable (Function.uncurry K) := by
    refine StronglyMeasurable.ite (measurableSet_lt measurable_fst measurable_snd) ?_
      stronglyMeasurable_const
    have hk1 : Measurable (fun p : ℝ × ℝ ↦
        ((p.2 - p.1) ^ (σ - 1) / Real.Gamma σ) * (Real.exp (-(lam * p.2)) * u_sm p.2)) :=
      ((((measurable_snd.sub measurable_fst).pow_const (σ - 1)).div_const _).mul
        (((measurable_const.mul measurable_snd).neg.exp).mul
          (hu_sm.measurable.comp measurable_snd)))
    have hk2 : Measurable (fun p : ℝ × ℝ ↦ p.1 ^ a * Q.eval (2 * lam * p.1)) :=
      (measurable_fst.pow_const a).mul
        (Q.continuous.comp (continuous_const.mul continuous_fst)).measurable
    exact (hk1.mul hk2).stronglyMeasurable
  have hG_pos : 0 < Real.Gamma σ := Real.Gamma_pos_of_pos hσ
  have hK_int : Integrable (Function.uncurry K) (μ₀.prod μ₀) := by
    refine ⟨hK_sm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod_symm _ hK_sm.measurable.eNorm.aemeasurable]
    have h_inner_le : ∀ t : ℝ, 0 < t →
        (∫⁻ x in Ioi (0 : ℝ), ‖K x t‖ₑ) ≤
          ∑ d ∈ Finset.range (Q.natDegree + 1),
            ENNReal.ofReal (|Q.coeff d| * (2 * lam) ^ d *
              (Real.Gamma (a + (d : ℝ) + 1) / Real.Gamma (σ + (a + (d : ℝ)) + 1))) *
            (ENNReal.ofReal (Real.exp (-(lam * t))) * ‖u_sm t‖ₑ *
              ENNReal.ofReal (t ^ (σ + (a + (d : ℝ))))) := fun t ht ↦ by
      have h_eq : (∫⁻ x in Ioi (0 : ℝ), ‖K x t‖ₑ) =
          ∫⁻ x in Set.Ioo (0 : ℝ) t,
            ENNReal.ofReal (((t - x) ^ (σ - 1) / Real.Gamma σ) * |x ^ a * Q.eval (2 * lam * x)|) *
              (ENNReal.ofReal (Real.exp (-(lam * t))) * ‖u_sm t‖ₑ) := by
        rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
        refine lintegral_congr fun x ↦ ?_
        by_cases hx0 : 0 < x
        · by_cases hxt : x < t
          · rw [indicator_of_mem (Set.mem_Ioi.mpr hx0),
              indicator_of_mem (Set.mem_Ioo.mpr ⟨hx0, hxt⟩)]
            dsimp only [K]
            rw [ite_eq_left hxt, eNorm_mul, eNorm_mul, eNorm_mul,
              Real.eNorm_of_nonneg (div_nonneg (Real.rpow_nonneg (sub_pos.mpr hxt).le _)
                hG_pos.le),
              Real.eNorm_of_nonneg (Real.exp_pos _).le,
              ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg (sub_pos.mpr hxt).le _)
                hG_pos.le),
              ← Real.eNorm_eq_ofReal_abs]; ring
          · rw [indicator_of_mem (Set.mem_Ioi.mpr hx0),
              indicator_of_notMem (show x ∉ Set.Ioo (0 : ℝ) t from fun h ↦ hxt h.2)]
            dsimp only [K]; rw [ite_eq_right hxt, eNorm_zero]
        · rw [indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from hx0),
            indicator_of_notMem (show x ∉ Set.Ioo (0 : ℝ) t from fun h ↦ hx0 h.1)]
      rw [h_eq, lintegral_mul_const' _ _
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top eNorm_ne_top)]
      have h_poly_le : ∀ x ∈ Set.Ioo (0 : ℝ) t,
          ENNReal.ofReal (((t - x) ^ (σ - 1) / Real.Gamma σ) * |x ^ a * Q.eval (2 * lam * x)|) ≤
            ∑ d ∈ Finset.range (Q.natDegree + 1),
              ENNReal.ofReal (|Q.coeff d| * (2 * lam) ^ d) *
                ENNReal.ofReal (((t - x) ^ (σ - 1) / Real.Gamma σ) *
                  (x - 0) ^ (a + (d : ℝ))) := fun x hx ↦ by
        have hx_pos : 0 < x := hx.1
        have hxt : x < t := hx.2
        have hk_nn : 0 ≤ (t - x) ^ (σ - 1) / Real.Gamma σ :=
          div_nonneg (Real.rpow_nonneg (sub_pos.mpr hxt).le _) hG_pos.le
        have hbd : |x ^ a * Q.eval (2 * lam * x)| ≤
            ∑ d ∈ Finset.range (Q.natDegree + 1),
              (|Q.coeff d| * (2 * lam) ^ d) * (x - 0) ^ (a + (d : ℝ)) := by
          rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx_pos a), Polynomial.eval_eq_sum_range]
          refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
            (Real.rpow_pos_of_pos hx_pos a).le).trans ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun d _ ↦ ?_
          rw [abs_mul, abs_pow, abs_mul, abs_of_pos h2lam, abs_of_pos hx_pos, sub_zero,
            Real.rpow_add hx_pos, Real.rpow_natCast]
          exact le_of_eq (by ring)
        refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hbd hk_nn)).trans ?_
        rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun d _ ↦ by positivity]
        refine Finset.sum_le_sum fun d _ ↦ ?_
        rw [show ((t - x) ^ (σ - 1) / Real.Gamma σ) *
            ((|Q.coeff d| * (2 * lam) ^ d) * (x - 0) ^ (a + (d : ℝ))) =
            (|Q.coeff d| * (2 * lam) ^ d) *
              (((t - x) ^ (σ - 1) / Real.Gamma σ) * (x - 0) ^ (a + (d : ℝ))) by ring,
          ENNReal.ofReal_mul (by positivity)]
      have hterm_meas : ∀ d : ℕ, Measurable (fun x : ℝ ↦
          ENNReal.ofReal (|Q.coeff d| * (2 * lam) ^ d) *
            ENNReal.ofReal (((t - x) ^ (σ - 1) / Real.Gamma σ) * (x - 0) ^ (a + (d : ℝ)))) :=
        fun d ↦ measurable_const.mul
          ((((((measurable_const.sub measurable_id).pow_const (σ - 1)).div_const _).mul
            ((measurable_id.sub measurable_const).pow_const (a + (d : ℝ)))).ennreal_ofReal))
      have hint_mono : (∫⁻ x in Set.Ioo (0 : ℝ) t,
            ENNReal.ofReal (((t - x) ^ (σ - 1) / Real.Gamma σ) * |x ^ a * Q.eval (2 * lam * x)|)) ≤
          ∑ d ∈ Finset.range (Q.natDegree + 1), ∫⁻ x in Set.Ioo (0 : ℝ) t,
            ENNReal.ofReal (|Q.coeff d| * (2 * lam) ^ d) *
              ENNReal.ofReal (((t - x) ^ (σ - 1) / Real.Gamma σ) * (x - 0) ^ (a + (d : ℝ))) :=
        (setLIntegral_mono_ae' measurableSet_Ioo (.of_forall h_poly_le)).trans_eq
          (lintegral_finsetSum (Finset.range (Q.natDegree + 1)) fun d _ ↦ hterm_meas d)
      refine (mul_le_mul_of_nonneg_right hint_mono zero_le).trans_eq ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      have had_gt : -1 < a + (d : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) d]
      have hint_sub : RiemannLiouvilleIntegrable σ 0 (fun x ↦ (x - 0) ^ (a + (d : ℝ))) t :=
        riemannLiouvilleIntegrable_sub_rpow hσ had_gt 0 t
      have h_int_eq : ∫⁻ x in Set.Ioo (0 : ℝ) t,
            ENNReal.ofReal (((t - x) ^ (σ - 1) / Real.Gamma σ) * (x - 0) ^ (a + (d : ℝ))) =
          ENNReal.ofReal
            ((Real.Gamma (a + (d : ℝ) + 1) / Real.Gamma (σ + (a + (d : ℝ)) + 1)) *
              t ^ (σ + (a + (d : ℝ)))) := by
        change ∫⁻ x in Set.Ioo (0 : ℝ) t,
            ENNReal.ofReal (((t - x) ^ (σ - 1) / Real.Gamma σ) • (x - 0) ^ (a + (d : ℝ))) = _
        rw [← ofReal_integral_eq_lintegral_ofReal hint_sub ((ae_restrict_iff' measurableSet_Ioo).mpr
          (.of_forall fun x hx ↦ mul_nonneg
            (div_nonneg (Real.rpow_nonneg (sub_pos.mpr hx.2).le _) hG_pos.le)
            (Real.rpow_nonneg (sub_pos.mpr hx.1).le _)))]
        congr 1
        simpa [smul_eq_mul, riemannLiouvilleIntegral_def, sub_zero] using
          riemannLiouvilleIntegral_sub_rpow hσ had_gt ht
      have hsub_meas : Measurable (fun x : ℝ ↦
          ENNReal.ofReal (((t - x) ^ (σ - 1) / Real.Gamma σ) * (x - 0) ^ (a + (d : ℝ)))) :=
        ((((measurable_const.sub measurable_id).pow_const (σ - 1)).div_const _).mul
          ((measurable_id.sub measurable_const).pow_const (a + (d : ℝ)))).ennreal_ofReal
      have hG1_nn : 0 ≤ |Q.coeff d| * (2 * lam) ^ d *
          (Real.Gamma (a + (d : ℝ) + 1) / Real.Gamma (σ + (a + (d : ℝ)) + 1)) :=
        mul_nonneg (by positivity) (div_nonneg
          (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) d])).le
          (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) d])).le)
      rw [lintegral_const_mul _ hsub_meas, h_int_eq, ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity),
        show |Q.coeff d| * (2 * lam) ^ d *
            (Real.Gamma (a + (d : ℝ) + 1) / Real.Gamma (σ + (a + (d : ℝ)) + 1) *
              t ^ (σ + (a + (d : ℝ)))) =
            (|Q.coeff d| * (2 * lam) ^ d *
              (Real.Gamma (a + (d : ℝ) + 1) / Real.Gamma (σ + (a + (d : ℝ)) + 1))) *
              t ^ (σ + (a + (d : ℝ))) by ring,
        ENNReal.ofReal_mul hG1_nn]; ring
    have hu_A_meas : AEStronglyMeasurable (fun t : ℝ ↦ u_sm t * t ^ (ν / 2)) μ₀ :=
      hu_sm.aestronglyMeasurable.mul (measurable_id.pow_const _).aestronglyMeasurable
    have hu_A_sq : IntegrableOn (fun t : ℝ ↦ ‖u_sm t * t ^ (ν / 2)‖ ^ 2) (Ioi 0) := by
      have hmem := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
      rw [laguerreWeight_eq_Ioi_withDensity,
        integrable_withDensity_iff (measurable_laguerreWeightDensity ν).ennreal_ofReal
          (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hmem
      refine (show IntegrableOn _ (Ioi (0 : ℝ)) volume from ⟨hmem.1, hmem.2⟩).congr_fun_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun t (ht : 0 < t) ↦ ht),
        hu_ae] with t ht htu
      rw [← htu, ENNReal.toReal_ofReal (laguerreWeightDensity_nonneg _ t),
        laguerreWeightDensity_apply, ite_eq_left ht, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs, mul_pow, ← Real.rpow_natCast (t ^ (ν / 2)) 2,
        ← Real.rpow_mul ht.le, show ν / 2 * ((2 : ℕ) : ℝ) = ν by push_cast; ring]
    have hu_A : MemLp (fun t : ℝ ↦ u_sm t * t ^ (ν / 2)) 2 μ₀ :=
      (memLp_two_iff_integrable_sq_norm hu_A_meas).mpr hu_A_sq
    have h_outer_lt : ∀ d : ℕ,
        (∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (-(lam * t))) * ‖u_sm t‖ₑ *
            ENNReal.ofReal (t ^ (σ + (a + (d : ℝ))))) < ⊤ := fun d ↦ by
      have hνd : 0 ≤ σ + (a + (d : ℝ)) - ν / 2 := by linarith [Nat.cast_nonneg (α := ℝ) d]
      have hB : MemLp (fun t : ℝ ↦ t ^ (σ + (a + (d : ℝ)) - ν / 2) * Real.exp (-lam * t)) 2 μ₀ :=
        memLp_rpow_mul_exp_neg_mul_poly hνd hlam 1 |>.ae_eq (.of_forall fun t ↦ by simp)
      have hint_prod := hu_A.integrable_mul hB
      refine lt_of_eq_of_lt (setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_)
        hint_prod.hasFiniteIntegral
      change ENNReal.ofReal (Real.exp (-(lam * t))) * ‖u_sm t‖ₑ *
          ENNReal.ofReal (t ^ (σ + (a + (d : ℝ)))) =
        ‖(u_sm t * t ^ (ν / 2)) * (t ^ (σ + (a + (d : ℝ)) - ν / 2) * Real.exp (-lam * t))‖ₑ
      rw [eNorm_mul, eNorm_mul, eNorm_mul, Real.eNorm_of_nonneg (Real.exp_pos _).le,
        Real.eNorm_of_nonneg (Real.rpow_nonneg ht.le _),
        Real.eNorm_of_nonneg (Real.rpow_nonneg ht.le _), neg_mul,
        mul_assoc (‖u_sm t‖ₑ), ← mul_assoc (ENNReal.ofReal (t ^ (ν / 2))),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), ← Real.rpow_add ht,
        show ν / 2 + (σ + (a + (d : ℝ)) - ν / 2) = σ + (a + (d : ℝ)) by ring]; ring
    refine (setLIntegral_mono_ae' measurableSet_Ioi (.of_forall h_inner_le)).trans_lt ?_
    have hinner_meas : ∀ d : ℕ, Measurable (fun t : ℝ ↦
        ENNReal.ofReal (Real.exp (-(lam * t))) * ‖u_sm t‖ₑ *
          ENNReal.ofReal (t ^ (σ + (a + (d : ℝ))))) := fun d ↦
      ((Real.continuous_exp.comp
          (continuous_const.mul continuous_id).neg).measurable.ennreal_ofReal.mul
        hu_sm.measurable.eNorm).mul (measurable_id.pow_const _).ennreal_ofReal
    have hs_meas : ∀ d : ℕ, Measurable (fun t : ℝ ↦
        ENNReal.ofReal (|Q.coeff d| * (2 * lam) ^ d *
          (Real.Gamma (a + (d : ℝ) + 1) / Real.Gamma (σ + (a + (d : ℝ)) + 1))) *
        (ENNReal.ofReal (Real.exp (-(lam * t))) * ‖u_sm t‖ₑ *
          ENNReal.ofReal (t ^ (σ + (a + (d : ℝ)))))) := fun d ↦
      measurable_const.mul (hinner_meas d)
    rw [lintegral_finsetSum (Finset.range (Q.natDegree + 1)) fun d _ ↦ hs_meas d]
    refine ENNReal.sum_lt_top.mpr fun d _ ↦ ?_
    rw [lintegral_const_mul _ (hinner_meas d)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (h_outer_lt d)
  exact ⟨hu_ae, hK_int⟩

private lemma integrableOn_rlRightInf_mul_rpow_poly {ν lam σ a : ℝ} (hν : 0 < ν) (hlam : 0 < lam)
    (hσ : 0 < σ) (ha : -1 < a) (hνa : ν / 2 ≤ a + σ) {u : ℝ → ℝ}
    (hu : MemLp u 2 (laguerreWeight ν)) (Q : ℝ[X])
    (hG_meas : AEStronglyMeasurable
      (fun x ↦ riemannLiouvilleIntegralRightInf σ (fun t ↦ Real.exp (-(lam * t)) * u t) x)
      (volume.restrict (Ioi 0))) :
    IntegrableOn (fun x : ℝ ↦
        riemannLiouvilleIntegralRightInf σ (fun t ↦ Real.exp (-(lam * t)) * u t) x *
          (x ^ a * Q.eval (2 * lam * x)))
      (Ioi 0) := by
  obtain ⟨hu_ae, hK_int⟩ := integrableOn_rlRightInf_kernel_prod hν hlam hσ ha hνa hu Q
  let u_sm : ℝ → ℝ := fun t ↦ if 0 < t then (hu.aestronglyMeasurable.mk u) t else 0
  let K : ℝ → ℝ → ℝ := fun x t ↦ if x < t then
    ((t - x) ^ (σ - 1) / Real.Gamma σ) * (Real.exp (-(lam * t)) * u_sm t) *
      (x ^ a * Q.eval (2 * lam * x)) else 0
  have hK_norm_outer : IntegrableOn (fun x ↦ ∫ t in Ioi (0 : ℝ), ‖K x t‖) (Ioi 0) :=
    ((integrable_prod_iff hK_int.aestronglyMeasurable).mp hK_int).2
  have hf_meas : AEStronglyMeasurable (fun x : ℝ ↦
      riemannLiouvilleIntegralRightInf σ (fun t ↦ Real.exp (-(lam * t)) * u t) x *
        (x ^ a * Q.eval (2 * lam * x))) (volume.restrict (Ioi 0)) :=
    hG_meas.mul ((measurable_id.pow_const a).mul
      (Q.continuous.comp (continuous_const.mul continuous_id)).measurable).aestronglyMeasurable
  refine hK_norm_outer.mono' hf_meas ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun x (hx : 0 < x) ↦ ?_)
  have hu_ae_x : (fun t ↦ ((t - x) ^ (σ - 1) / Real.Gamma σ) * (Real.exp (-(lam * t)) * u t))
      =ᵐ[volume.restrict (Ioi x)]
      fun t ↦ ((t - x) ^ (σ - 1) / Real.Gamma σ) * (Real.exp (-(lam * t)) * u_sm t) := by
    filter_upwards [ae_mono (Measure.restrict_mono (Ioi_subset_Ioi hx.le) le_rfl) hu_ae]
      with t ht
    rw [ht]
  have hG_eq : riemannLiouvilleIntegralRightInf σ (fun t ↦ Real.exp (-(lam * t)) * u t) x *
        (x ^ a * Q.eval (2 * lam * x)) =
      ∫ t in Ioi (0 : ℝ), K x t := by
    rw [riemannLiouvilleIntegralRightInf_def]
    simp_rw [smul_eq_mul]
    rw [integral_congr_ae hu_ae_x, ← integral_mul_const, ← integral_indicator measurableSet_Ioi,
      ← integral_indicator measurableSet_Ioi]
    congr 1; ext t
    by_cases ht0 : 0 < t
    · by_cases hxt : x < t
      · simp [Set.indicator_of_mem, ht0, hxt, K]
      · simp [Set.indicator_of_notMem, hxt, Set.indicator_of_mem, ht0, K]
    · simp [Set.indicator_of_notMem, ht0, show ¬ x < t from fun h ↦ ht0 (hx.trans h)]
  rw [hG_eq]
  exact norm_integral_le_integral_norm _

/-- **Direct Derivation of the Right-Sided GLF Spectral Differentiation Identity**:
for $\nu > 0$, $\lambda > 0$, $0 \le s \le r$, $u \in B_{\nu, \lambda}^r(\mathbb{R}^+)$, and
`hsmooth : LocallyTemperedSmoothRight lam s u`, the $(ν + s)$-th GLF coefficient of
${}_x\mathrm{D}_\infty^{s, \lambda} u$ equals $(2\lambda)^s$ times the $\nu$-th GLF coefficient
of $u$. -/
theorem glfCoeff_temperedDerivRightInf_eq {ν lam s r : ℝ} (hν : 0 < ν) (hlam : 0 < lam)
    (hs : 0 ≤ s) (hsr : s ≤ r) (n : ℕ) {u : ℝ → ℝ}
    (hu : MemBNuLam ν lam r u) (hsmooth : LocallyTemperedSmoothRight lam s u) :
    glfCoeff ℝ (ν + s) hlam
        ((hu.memDeriv s hs hsr).toLp (fun x ↦ temperedDerivRightInf (⌊s⌋₊ + 1) s lam u x)) n =
      (2 * lam) ^ s * glfCoeff ℝ ν hlam (hu.memBase.toLp u) n := by
  set k : ℕ := ⌊s⌋₊ + 1
  set σ : ℝ := (k : ℝ) - s
  have hk_pos : 1 ≤ k := Nat.succ_pos _
  have hσ_pos : 0 < σ := sub_pos.mpr (by exact_mod_cast Nat.lt_floor_add_one s)
  have hσ_le : σ ≤ 1 := by
    have hfl : (⌊s⌋₊ : ℝ) ≤ s := Nat.floor_le hs
    dsimp only [σ, k]; push_cast; linarith
  have h2lam : 0 < 2 * lam := by positivity
  let G : ℝ → ℝ := riemannLiouvilleIntegralRightInf σ (fun t ↦ Real.exp (-(lam * t)) * u t)
  let ψ : ℝ → ℝ := fun x ↦ x ^ (ν + s) * (Polynomial.genLaguerre ℝ (ν + s) n).eval (2 * lam * x)
  have hG_cd : ∀ x > 0, ContDiffAt ℝ k G x := fun x hx ↦
    (locallyTemperedSmoothRight_iff.mp hsmooth x hx).2
  have hG_meas : AEStronglyMeasurable G (volume.restrict (Ioi 0)) := by
    have hcont : ContinuousOn G (Ioi 0) := fun x (hx : 0 < x) ↦
      ((hG_cd x hx).continuousAt).continuousWithinAt
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hψ_cd : ∀ x > 0, ContDiffAt ℝ ⊤ ψ x := fun x (hx : 0 < x) ↦ by
    have hpoly : ContDiff ℝ ⊤ (fun t : ℝ ↦
        (Polynomial.genLaguerre ℝ (ν + s) n).eval (2 * lam * t)) := by
      simp_rw [Polynomial.eval_eq_sum_range]; fun_prop
    exact (Real.contDiffAt_rpow_const_of_ne hx.ne').mul hpoly.contDiffAt
  have hψ_deriv : ∀ j ≤ k, ∀ x > 0,
      iteratedDeriv j ψ x =
        (Real.Gamma (ν + s + (n : ℝ) + 1) / Real.Gamma (ν + s + (n : ℝ) - (j : ℝ) + 1)) *
          x ^ (ν + s - (j : ℝ)) *
            (Polynomial.genLaguerre ℝ (ν + s - (j : ℝ)) n).eval (2 * lam * x) := by
    intro j hjk x hx
    let φ₀ : ℝ → ℝ := fun y ↦ y ^ (ν + s) * (Polynomial.genLaguerre ℝ (ν + s) n).eval y
    have hev : ψ =ᶠ[𝓝 x] fun t ↦ (2 * lam) ^ (-(ν + s)) * φ₀ (2 * lam * t) := by
      filter_upwards [Ioi_mem_nhds hx] with t (ht : 0 < t)
      dsimp only [ψ, φ₀]
      rw [Real.mul_rpow h2lam.le ht.le, ← mul_assoc, ← mul_assoc, ← Real.rpow_add h2lam,
        neg_add_cancel, Real.rpow_zero, one_mul]
    have hj_lt : (j : ℝ) - 1 < ν + s := by
      have hjk' : (j : ℝ) - 1 ≤ (⌊s⌋₊ : ℝ) := by
        have h1 : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
        dsimp only [k] at h1; push_cast at h1; linarith
      linarith [Nat.floor_le hs]
    rw [hev.iteratedDeriv_eq j, iteratedDeriv_const_mul_field,
      iteratedDeriv_comp_mul_left j (2 * lam) φ₀ x, smul_eq_mul,
      Polynomial.iteratedDeriv_rpow_mul_genLaguerre_eq_gamma_div j n hj_lt (mul_pos h2lam hx),
      Real.mul_rpow h2lam.le hx.le]
    have hpow : (2 * lam) ^ (-(ν + s)) * (2 * lam) ^ j * (2 * lam) ^ (ν + s - (j : ℝ)) = 1 := by
      rw [← Real.rpow_natCast (2 * lam) j, ← Real.rpow_add h2lam, ← Real.rpow_add h2lam,
        show -(ν + s) + (j : ℝ) + (ν + s - (j : ℝ)) = 0 by ring, Real.rpow_zero]
    calc (2 * lam) ^ (-(ν + s)) * ((2 * lam) ^ j *
          (Real.Gamma (ν + s + (n : ℝ) + 1) / Real.Gamma (ν + s + (n : ℝ) - (j : ℝ) + 1) *
            ((2 * lam) ^ (ν + s - (j : ℝ)) * x ^ (ν + s - (j : ℝ))) *
            (Polynomial.genLaguerre ℝ (ν + s - (j : ℝ)) n).eval (2 * lam * x)))
        = ((2 * lam) ^ (-(ν + s)) * (2 * lam) ^ j * (2 * lam) ^ (ν + s - (j : ℝ))) *
            (Real.Gamma (ν + s + (n : ℝ) + 1) / Real.Gamma (ν + s + (n : ℝ) - (j : ℝ) + 1)) *
            x ^ (ν + s - (j : ℝ)) *
            (Polynomial.genLaguerre ℝ (ν + s - (j : ℝ)) n).eval (2 * lam * x) := by ring
      _ = _ := by rw [hpow, one_mul]
  have hG_int_deriv : ∀ {m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k) (j : ℕ) (hjm : j ≤ k),
      let s_m : ℝ := s - ((k - m : ℕ) : ℝ)
      (ν + s_m) / 2 ≤ ν + s - (j : ℝ) →
      IntegrableOn (fun x ↦ iteratedDeriv m G x * iteratedDeriv j ψ x) (Ioi 0) := by
    intro m hm1 hmk j hjm s_m hbd
    have hmem := memLp_exp_mul_iteratedDeriv_rlRightInf hlam hs hsr hu hm1 hmk
    let c : ℝ := Real.Gamma (ν + s + (n : ℝ) + 1) / Real.Gamma (ν + s + (n : ℝ) - (j : ℝ) + 1)
    have hint := integrableOn_iteratedDeriv_rlRightInf_mul_rpow_poly hlam hmem hbd
      (c • Polynomial.genLaguerre ℝ (ν + s - (j : ℝ)) n)
    refine IntegrableOn.congr_fun
      (show IntegrableOn _ (Ioi (0 : ℝ)) volume from hint)
      (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
    rw [hψ_deriv j hjm x hx, Polynomial.eval_smul, smul_eq_mul]
    dsimp only [c]; ring
  have hG_int_zero : ∀ {j : ℕ} (hj_ge : j = k - 1 ∨ j = k),
      IntegrableOn (fun x ↦ G x * iteratedDeriv j ψ x) (Ioi 0) := by
    intro j hj_ge
    have hjm : j ≤ k := by rcases hj_ge with rfl | rfl <;> omega
    have ha_gt : -1 < ν + s - (j : ℝ) := by
      rcases hj_ge with rfl | rfl
      · have h1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          rw [Nat.cast_sub hk_pos, Nat.cast_one]
        rw [h1]; linarith [show ν + s - ((k : ℝ) - 1) = ν - σ + 1 by dsimp only [σ]; ring]
      · linarith [show ν + s - (k : ℝ) = ν - σ by dsimp only [σ]; ring]
    have hνa : ν / 2 ≤ (ν + s - (j : ℝ)) + σ := by
      have hk1 : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjm
      linarith [show (ν + s - (j : ℝ)) + σ = ν + ((k : ℝ) - (j : ℝ)) by dsimp only [σ]; ring]
    let c : ℝ := Real.Gamma (ν + s + (n : ℝ) + 1) / Real.Gamma (ν + s + (n : ℝ) - (j : ℝ) + 1)
    have hint := integrableOn_rlRightInf_mul_rpow_poly hν hlam hσ_pos ha_gt hνa hu.memBase
      (c • Polynomial.genLaguerre ℝ (ν + s - (j : ℝ)) n) hG_meas
    refine IntegrableOn.congr_fun
      (show IntegrableOn _ (Ioi (0 : ℝ)) volume from hint)
      (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
    rw [hψ_deriv j hjm x hx, Polynomial.eval_smul, smul_eq_mul]
    dsimp only [c]; ring
  have hstep : ∀ d ≤ k,
      ∫ x in Ioi (0 : ℝ), iteratedDeriv k G x * ψ x =
        (-1 : ℝ) ^ d * ∫ x in Ioi (0 : ℝ), iteratedDeriv (k - d) G x * iteratedDeriv d ψ x := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd1
      have ih_eq := ih (Nat.le_of_succ_le hd1)
      set p : ℕ := k - (d + 1)
      have hp1 : p + 1 ≤ k := by omega
      have hkp_eq : k - d = p + 1 := by omega
      have hd_cast : (d : ℝ) = (k : ℝ) - ((p : ℝ) + 1) := by
        have hd_eq : d = k - (p + 1) := by omega
        rw [hd_eq, Nat.cast_sub hp1]; push_cast; ring
      have hkp_cast : ((k - p : ℕ) : ℝ) = (k : ℝ) - (p : ℝ) :=
        Nat.cast_sub (Nat.le_of_succ_le hp1)
      have hp_int_G : IntegrableOn (fun x ↦ iteratedDeriv p G x * iteratedDeriv d ψ x) (Ioi 0) := by
        rcases Nat.eq_zero_or_pos p with hp0 | hp_pos
        · rw [hp0, iteratedDeriv_zero]; exact hG_int_zero (Or.inl (by omega))
        · have hsm : ν + s - (d : ℝ) = ν + (s - ((k - p : ℕ) : ℝ)) + 1 := by
            rw [hd_cast, hkp_cast]; ring
          have hsn : 0 ≤ s - ((k - p : ℕ) : ℝ) :=
            (right_floor_sub_eq hs hp_pos (Nat.le_of_succ_le hp1)).1
          exact hG_int_deriv hp_pos (Nat.le_of_succ_le hp1) d (Nat.le_of_succ_le hd1)
            (by rw [hsm]; linarith)
      have h_inv_int : IntegrableOn
          (fun x ↦ x⁻¹ * (iteratedDeriv p G x * iteratedDeriv d ψ x)) (Set.Ioo 0 1) := by
        refine IntegrableOn.mono_set ?_ Ioo_subset_Ioi_self
        rcases Nat.eq_zero_or_pos p with hp0 | hp_pos
        · have hd_eq : d = k - 1 := by omega
          have hd_m1 : (d : ℝ) = (k : ℝ) - 1 := by rw [hd_eq, Nat.cast_sub hk_pos, Nat.cast_one]
          have ha_gt : -1 < ν + s - (d : ℝ) - 1 := by
            rw [hd_m1]; linarith [show ν + s - ((k : ℝ) - 1) - 1 = ν - σ by dsimp only [σ]; ring]
          have hνa : ν / 2 ≤ (ν + s - (d : ℝ) - 1) + σ := by
            rw [hd_m1]
            linarith [show ν + s - ((k : ℝ) - 1) - 1 + σ = ν by dsimp only [σ]; ring]
          let c : ℝ := Real.Gamma (ν + s + (n : ℝ) + 1) /
            Real.Gamma (ν + s + (n : ℝ) - (d : ℝ) + 1)
          have hint := integrableOn_rlRightInf_mul_rpow_poly hν hlam hσ_pos ha_gt hνa hu.memBase
            (c • Polynomial.genLaguerre ℝ (ν + s - (d : ℝ)) n) hG_meas
          refine IntegrableOn.congr_fun
            (show IntegrableOn _ (Ioi (0 : ℝ)) volume from hint)
            (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
          rw [hp0, iteratedDeriv_zero, hψ_deriv d (Nat.le_of_succ_le hd1) x hx,
            Polynomial.eval_smul, smul_eq_mul, Real.rpow_sub hx, Real.rpow_one]
          dsimp only [c]; ring
        · have hmem := memLp_exp_mul_iteratedDeriv_rlRightInf hlam hs hsr hu hp_pos
            (Nat.le_of_succ_le hp1)
          have hsm : ν + s - (d : ℝ) - 1 = ν + (s - ((k - p : ℕ) : ℝ)) := by
            rw [hd_cast, hkp_cast]; ring
          have hsn : 0 ≤ s - ((k - p : ℕ) : ℝ) :=
            (right_floor_sub_eq hs hp_pos (Nat.le_of_succ_le hp1)).1
          have hbd : (ν + (s - ((k - p : ℕ) : ℝ))) / 2 ≤ ν + s - (d : ℝ) - 1 := by
            rw [hsm]; linarith
          let c : ℝ := Real.Gamma (ν + s + (n : ℝ) + 1) /
            Real.Gamma (ν + s + (n : ℝ) - (d : ℝ) + 1)
          have hint := integrableOn_iteratedDeriv_rlRightInf_mul_rpow_poly hlam hmem hbd
            (c • Polynomial.genLaguerre ℝ (ν + s - (d : ℝ)) n)
          refine IntegrableOn.congr_fun
            (show IntegrableOn _ (Ioi (0 : ℝ)) volume from hint)
            (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
          rw [hψ_deriv d (Nat.le_of_succ_le hd1) x hx, Polynomial.eval_smul, smul_eq_mul,
            Real.rpow_sub hx, Real.rpow_one]
          dsimp only [c]; ring
      have hp1_int : IntegrableOn (fun x ↦ iteratedDeriv (p + 1) G x * iteratedDeriv d ψ x)
          (Ioi 0) := by
        have hsm : ν + s - (d : ℝ) = ν + (s - ((k - (p + 1) : ℕ) : ℝ)) := by
          have h2 : ((k - (p + 1) : ℕ) : ℝ) = (k : ℝ) - ((p : ℝ) + 1) := by
            rw [Nat.cast_sub hp1]; push_cast; ring
          rw [hd_cast, h2]; ring
        have hsn : 0 ≤ s - ((k - (p + 1) : ℕ) : ℝ) :=
          (right_floor_sub_eq hs (Nat.succ_pos p) hp1).1
        exact hG_int_deriv (Nat.succ_pos p) hp1 d (Nat.le_of_succ_le hd1) (by rw [hsm]; linarith)
      have hd1_int : IntegrableOn (fun x ↦ iteratedDeriv p G x * iteratedDeriv (d + 1) ψ x)
          (Ioi 0) := by
        rcases Nat.eq_zero_or_pos p with hp0 | hp_pos
        · rw [hp0, iteratedDeriv_zero]; exact hG_int_zero (Or.inr (by omega))
        · have hsm : ν + s - ((d + 1 : ℕ) : ℝ) = ν + (s - ((k - p : ℕ) : ℝ)) := by
            have h1 : ((d + 1 : ℕ) : ℝ) = (k : ℝ) - (p : ℝ) := by
              have hd_eq : d + 1 = k - p := by omega
              rw [hd_eq, Nat.cast_sub (Nat.le_of_succ_le hp1)]
            rw [h1, hkp_cast]; ring
          have hsn : 0 ≤ s - ((k - p : ℕ) : ℝ) :=
            (right_floor_sub_eq hs hp_pos (Nat.le_of_succ_le hp1)).1
          exact hG_int_deriv hp_pos (Nat.le_of_succ_le hp1) (d + 1) hd1 (by rw [hsm]; linarith)
      have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt
          (fun t ↦ iteratedDeriv p G t * iteratedDeriv d ψ t)
          (iteratedDeriv (p + 1) G x * iteratedDeriv d ψ x +
            iteratedDeriv p G x * iteratedDeriv (d + 1) ψ x) x := fun x (hx : 0 < x) ↦ by
        have hdG : HasDerivAt (iteratedDeriv p G) (iteratedDeriv (p + 1) G x) x := by
          rw [iteratedDeriv_succ]
          exact (differentiableAt_iteratedDeriv_of_contDiffAt
            ((hG_cd x hx).of_le (by exact_mod_cast hp1))).hasDerivAt
        have hdψ : HasDerivAt (iteratedDeriv d ψ) (iteratedDeriv (d + 1) ψ x) x := by
          rw [iteratedDeriv_succ]
          exact (differentiableAt_iteratedDeriv_of_contDiffAt
            ((hψ_cd x hx).of_le (by simp))).hasDerivAt
        exact hdG.mul hdψ
      have hlim0 : Tendsto (fun x ↦ iteratedDeriv p G x * iteratedDeriv d ψ x) (𝓝[>] 0) (𝓝 0) :=
        tendsto_nhdsWithin_zero_of_integrableOn_inv_mul hderiv
          ((hp1_int.add hd1_int).mono_set Ioo_subset_Ioi_self) h_inv_int
      have hint_zero := integral_Ioi_deriv_eq_zero hderiv hp_int_G (hp1_int.add hd1_int) hlim0
      rw [integral_add hp1_int hd1_int] at hint_zero
      have h_eq : ∫ x in Ioi (0 : ℝ), iteratedDeriv (p + 1) G x * iteratedDeriv d ψ x =
          -(∫ x in Ioi (0 : ℝ), iteratedDeriv p G x * iteratedDeriv (d + 1) ψ x) := by
        linarith
      rw [ih_eq, hkp_eq, h_eq, pow_succ]; ring
  have hibp : ∫ x in Ioi (0 : ℝ), iteratedDeriv k G x * ψ x =
      (-1 : ℝ) ^ k * ∫ x in Ioi (0 : ℝ), G x * iteratedDeriv k ψ x := by
    simpa only [Nat.sub_self, iteratedDeriv_zero] using hstep k le_rfl
  let C_k : ℝ := Real.Gamma (ν + s + (n : ℝ) + 1) / Real.Gamma (ν - σ + (n : ℝ) + 1)
  have hψk_eq : ∀ x > 0, iteratedDeriv k ψ x =
      C_k * (x ^ (ν - σ) * (Polynomial.genLaguerre ℝ (ν - σ) n).eval (2 * lam * x)) :=
    fun x hx ↦ by
      rw [hψ_deriv k le_rfl x hx, show ν + s - (k : ℝ) = ν - σ by dsimp only [σ]; ring,
        show ν + s + (n : ℝ) - (k : ℝ) + 1 = ν - σ + (n : ℝ) + 1 by dsimp only [σ]; ring]
      dsimp only [C_k]; ring
  have hF_swap : ∫ x in Ioi (0 : ℝ), G x * iteratedDeriv k ψ x =
      (Real.Gamma (ν + s + (n : ℝ) + 1) / Real.Gamma (ν + (n : ℝ) + 1)) *
        ∫ t in Ioi (0 : ℝ), (hu.memBase.toLp u : ℝ → ℝ) t *
          (genLaguerreFun ν lam n t * t ^ ν) := by
    have ha_gt : -1 < ν - σ := by linarith
    have hνa : ν / 2 ≤ (ν - σ) + σ := by linarith
    obtain ⟨hu_ae, hK_int⟩ := integrableOn_rlRightInf_kernel_prod hν hlam hσ_pos ha_gt hνa
      hu.memBase (C_k • Polynomial.genLaguerre ℝ (ν - σ) n)
    let u_sm : ℝ → ℝ := fun t ↦ if 0 < t then (hu.memBase.aestronglyMeasurable.mk u) t else 0
    let K : ℝ → ℝ → ℝ := fun x t ↦ if x < t then
      ((t - x) ^ (σ - 1) / Real.Gamma σ) * (Real.exp (-(lam * t)) * u_sm t) *
        (x ^ (ν - σ) * (C_k • Polynomial.genLaguerre ℝ (ν - σ) n).eval (2 * lam * x)) else 0
    have hK_left : (∫ x in Ioi (0 : ℝ), G x * iteratedDeriv k ψ x) =
        ∫ x in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), K x t := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
      have hu_ae_x : (fun t ↦ ((t - x) ^ (σ - 1) / Real.Gamma σ) * (Real.exp (-(lam * t)) * u t))
          =ᵐ[volume.restrict (Ioi x)]
          fun t ↦ ((t - x) ^ (σ - 1) / Real.Gamma σ) * (Real.exp (-(lam * t)) * u_sm t) := by
        filter_upwards [ae_mono (Measure.restrict_mono (Ioi_subset_Ioi hx.le) le_rfl) hu_ae]
          with t ht
        rw [ht]
      rw [hψk_eq x hx, show G x = riemannLiouvilleIntegralRightInf σ
          (fun t ↦ Real.exp (-(lam * t)) * u t) x from rfl,
        riemannLiouvilleIntegralRightInf_def]
      simp_rw [smul_eq_mul]
      rw [integral_congr_ae hu_ae_x, ← integral_mul_const, ← integral_indicator measurableSet_Ioi,
        ← integral_indicator measurableSet_Ioi]
      congr 1; ext t
      by_cases ht0 : 0 < t
      · by_cases hxt : x < t
        · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hxt),
            Set.indicator_of_mem (Set.mem_Ioi.mpr ht0)]
          dsimp only [K]
          rw [ite_eq_left hxt, Polynomial.eval_smul, smul_eq_mul]; ring
        · simp [Set.indicator_of_notMem, hxt, Set.indicator_of_mem, ht0, K]
      · simp [Set.indicator_of_notMem, ht0, show ¬ x < t from fun h ↦ ht0 (hx.trans h)]
    have hK_right : (∫ t in Ioi (0 : ℝ), ∫ x in Ioi (0 : ℝ), K x t) =
        (Real.Gamma (ν + s + (n : ℝ) + 1) / Real.Gamma (ν + (n : ℝ) + 1)) *
          ∫ t in Ioi (0 : ℝ), (hu.memBase.toLp u : ℝ → ℝ) t *
            (genLaguerreFun ν lam n t * t ^ ν) := by
      have h_inner_t : ∀ t ∈ Ioi (0 : ℝ), ∫ x in Ioi (0 : ℝ), K x t =
          (Real.Gamma (ν + s + (n : ℝ) + 1) / Real.Gamma (ν + (n : ℝ) + 1)) *
            (u_sm t * (genLaguerreFun ν lam n t * t ^ ν)) := fun t (ht : 0 < t) ↦ by
        have hcongr : (Ioi (0 : ℝ)).indicator (fun x ↦ K x t) =
            (Set.Ioo (0 : ℝ) t).indicator (fun x ↦
              ((Real.exp (-(lam * t)) * u_sm t) * C_k * (2 * lam) ^ (-(ν - σ))) *
                (((t - x) ^ (σ - 1) / Real.Gamma σ) *
                  ((fun y : ℝ ↦ y ^ (ν - σ) * (Polynomial.genLaguerre ℝ (ν - σ) n).eval y)
                    (2 * lam * x)))) := by
          ext x
          by_cases hx0 : 0 < x
          · by_cases hxt : x < t
            · rw [indicator_of_mem (Set.mem_Ioi.mpr hx0),
                indicator_of_mem (Set.mem_Ioo.mpr ⟨hx0, hxt⟩)]
              dsimp only [K]
              rw [ite_eq_left hxt, Polynomial.eval_smul, smul_eq_mul,
                Real.mul_rpow h2lam.le hx0.le]
              have hpow : (2 * lam) ^ (-(ν - σ)) * (2 * lam) ^ (ν - σ) = 1 := by
                rw [← Real.rpow_add h2lam, neg_add_cancel, Real.rpow_zero]
              calc ((t - x) ^ (σ - 1) / Real.Gamma σ) * (Real.exp (-(lam * t)) * u_sm t) *
                    (x ^ (ν - σ) * (C_k * (Polynomial.genLaguerre ℝ (ν - σ) n).eval (2 * lam * x)))
                  = ((Real.exp (-(lam * t)) * u_sm t) * C_k * 1) *
                      (((t - x) ^ (σ - 1) / Real.Gamma σ) * (x ^ (ν - σ) *
                        (Polynomial.genLaguerre ℝ (ν - σ) n).eval (2 * lam * x))) := by ring
                _ = _ := by rw [← hpow]; ring
            · rw [indicator_of_mem (Set.mem_Ioi.mpr hx0),
                indicator_of_notMem (show x ∉ Set.Ioo (0 : ℝ) t from fun h ↦ hxt h.2)]
              dsimp only [K]; rw [ite_eq_right hxt]
          · rw [indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from hx0),
              indicator_of_notMem (show x ∉ Set.Ioo (0 : ℝ) t from fun h ↦ hx0 h.1)]
        rw [← integral_indicator measurableSet_Ioi, hcongr, integral_indicator measurableSet_Ioo,
          integral_const_mul]
        have hrl_eval : (∫ x in Set.Ioo (0 : ℝ) t, ((t - x) ^ (σ - 1) / Real.Gamma σ) *
              ((fun y : ℝ ↦ y ^ (ν - σ) * (Polynomial.genLaguerre ℝ (ν - σ) n).eval y)
                (2 * lam * x))) =
            (2 * lam) ^ (-σ) *
              (Real.Gamma (ν - σ + (n : ℝ) + 1) / Real.Gamma (ν + (n : ℝ) + 1)) *
                (2 * lam * t) ^ ν * (Polynomial.genLaguerre ℝ ν n).eval (2 * lam * t) := by
          have h1 := MeasureTheory.riemannLiouvilleIntegral_comp_mul (α := σ) (a := 0) (x := t)
            h2lam (fun y : ℝ ↦ y ^ (ν - σ) * (Polynomial.genLaguerre ℝ (ν - σ) n).eval y)
          rw [mul_zero, smul_eq_mul,
            Polynomial.riemannLiouvilleIntegral_rpow_mul_genLaguerre hσ_pos ha_gt n
              (mul_pos h2lam ht),
            show ν - σ + σ = ν by ring, show ν - σ + (n : ℝ) + σ + 1 = ν + (n : ℝ) + 1 by ring,
            riemannLiouvilleIntegral_def] at h1
          simp_rw [smul_eq_mul] at h1
          exact h1.trans (by ring)
        rw [hrl_eval, Real.mul_rpow h2lam.le ht.le, genLaguerreFun_of_nonneg hν.le]
        have hpow : (2 * lam) ^ (-(ν - σ)) * (2 * lam) ^ (-σ) * (2 * lam) ^ ν = 1 := by
          rw [← Real.rpow_add h2lam, ← Real.rpow_add h2lam,
            show -(ν - σ) + -σ + ν = 0 by ring, Real.rpow_zero]
        have hGne : Real.Gamma (ν - σ + (n : ℝ) + 1) ≠ 0 :=
          (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])).ne'
        have hC_mul : C_k * (Real.Gamma (ν - σ + (n : ℝ) + 1) / Real.Gamma (ν + (n : ℝ) + 1)) =
            Real.Gamma (ν + s + (n : ℝ) + 1) / Real.Gamma (ν + (n : ℝ) + 1) := by
          dsimp only [C_k]; rw [div_mul_div_cancel₀ hGne]
        calc (Real.exp (-(lam * t)) * u_sm t) * C_k * (2 * lam) ^ (-(ν - σ)) *
              ((2 * lam) ^ (-σ) *
                (Real.Gamma (ν - σ + (n : ℝ) + 1) / Real.Gamma (ν + (n : ℝ) + 1)) *
                ((2 * lam) ^ ν * t ^ ν) * (Polynomial.genLaguerre ℝ ν n).eval (2 * lam * t))
            = (C_k * (Real.Gamma (ν - σ + (n : ℝ) + 1) / Real.Gamma (ν + (n : ℝ) + 1))) *
                ((2 * lam) ^ (-(ν - σ)) * (2 * lam) ^ (-σ) * (2 * lam) ^ ν) *
                (u_sm t * (Real.exp (-lam * t) *
                  (Polynomial.genLaguerre ℝ ν n).eval (2 * lam * t) * t ^ ν)) := by
                rw [neg_mul]; ring
          _ = _ := by rw [hC_mul, hpow, mul_one]
      rw [setIntegral_congr_fun measurableSet_Ioi h_inner_t, integral_const_mul]
      congr 1
      have huae : (hu.memBase.toLp u : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)] u_sm :=
        ((ae_restrict_Ioi_iff_ae_laguerreWeight ν).mpr hu.memBase.coeFn_toLp).trans hu_ae
      exact integral_congr_ae (huae.symm.mono fun t ht ↦ by dsimp only; rw [ht])
    rw [hK_left, integral_integral_swap hK_int, hK_right]
  have hLHS_eq : ∫ x in Ioi (0 : ℝ),
        ((hu.memDeriv s hs hsr).toLp (fun x ↦ temperedDerivRightInf k s lam u x) : ℝ → ℝ) x *
          (genLaguerreFun (ν + s) lam n x * x ^ (ν + s)) =
      (-1 : ℝ) ^ k * ∫ x in Ioi (0 : ℝ), iteratedDeriv k G x * ψ x := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    have hae : ((hu.memDeriv s hs hsr).toLp
          (fun x ↦ temperedDerivRightInf k s lam u x) : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)]
        fun x ↦ temperedDerivRightInf k s lam u x :=
      (ae_restrict_Ioi_iff_ae_laguerreWeight (ν + s)).mpr (hu.memDeriv s hs hsr).coeFn_toLp
    filter_upwards [hae] with x hx
    rw [hx, temperedDerivRightInf_def, smul_eq_mul, riemannLiouvilleDerivRightInfOrder_def,
      smul_eq_mul, genLaguerreFun_of_nonneg (by linarith)]
    have hexp : Real.exp (lam * x) * Real.exp (-lam * x) = 1 := by
      rw [← Real.exp_add, show lam * x + -lam * x = 0 by ring, Real.exp_zero]
    dsimp only [ψ, G, σ]
    calc Real.exp (lam * x) * ((-1 : ℝ) ^ k * iteratedDeriv k G x) *
          (Real.exp (-lam * x) * (Polynomial.genLaguerre ℝ (ν + s) n).eval (2 * lam * x) *
            x ^ (ν + s))
        = (-1 : ℝ) ^ k * ((Real.exp (lam * x) * Real.exp (-lam * x)) *
            (iteratedDeriv k G x *
              (x ^ (ν + s) * (Polynomial.genLaguerre ℝ (ν + s) n).eval (2 * lam * x)))) := by ring
      _ = _ := by rw [hexp, one_mul]
  rw [glfCoeff_eq_setIntegral ℝ (ν + s) hlam _ n, glfCoeff_eq_setIntegral ℝ ν hlam _ n]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, abs_of_nonneg (by linarith : 0 ≤ ν + s),
    abs_of_pos hν]
  rw [hLHS_eq, hibp, hF_swap]
  have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hGν : Real.Gamma ((n : ℝ) + ν + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])).ne'
  have hGνs : Real.Gamma ((n : ℝ) + (ν + s) + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])).ne'
  rw [laguerreNormConst_def, laguerreNormConst_def,
    show (n : ℝ) + (ν + s) + 1 = ν + s + (n : ℝ) + 1 by ring,
    show (n : ℝ) + ν + 1 = ν + (n : ℝ) + 1 by ring,
    show ν + s + 1 = (ν + 1) + s by ring, Real.rpow_add h2lam]
  have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have h2ν_ne : (2 * lam) ^ (ν + 1) ≠ 0 := (Real.rpow_pos_of_pos h2lam _).ne'
  have h2s_ne : (2 * lam) ^ s ≠ 0 := (Real.rpow_pos_of_pos h2lam _).ne'
  calc (-1 : ℝ) ^ k * ((-1 : ℝ) ^ k *
          (Real.Gamma (ν + s + (n : ℝ) + 1) / Real.Gamma (ν + (n : ℝ) + 1) *
            ∫ t in Ioi (0 : ℝ), (hu.memBase.toLp u : ℝ → ℝ) t *
              (genLaguerreFun ν lam n t * t ^ ν))) /
        (Real.Gamma (ν + s + (n : ℝ) + 1) / ((2 * lam) ^ (ν + 1) * (2 * lam) ^ s * ↑n !))
      = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) *
          ((Real.Gamma (ν + s + (n : ℝ) + 1) / Real.Gamma (ν + (n : ℝ) + 1) *
            ∫ t in Ioi (0 : ℝ), (hu.memBase.toLp u : ℝ → ℝ) t *
              (genLaguerreFun ν lam n t * t ^ ν)) /
          (Real.Gamma (ν + s + (n : ℝ) + 1) / ((2 * lam) ^ (ν + 1) * (2 * lam) ^ s * ↑n !))) := by
          ring
    _ = (2 * lam) ^ s *
          ((∫ t in Ioi (0 : ℝ), (hu.memBase.toLp u : ℝ → ℝ) t *
              (genLaguerreFun ν lam n t * t ^ ν)) /
            (Real.Gamma (ν + (n : ℝ) + 1) / ((2 * lam) ^ (ν + 1) * ↑n !))) := by
          rw [hsign, one_mul]
          field_simp [hGν, hGνs, hn_ne, h2ν_ne, h2s_ne]

private lemma glfOrthogonalProj_right_deriv_eq {ν lam s r : ℝ} (hν : 0 < ν) (hlam : 0 < lam)
    (hs : 0 ≤ s) (hsr : s ≤ r) (N : ℕ) {u : ℝ → ℝ}
    (hu : MemBNuLam ν lam r u) (hsmooth_s : LocallyTemperedSmoothRight lam s u)
    (hmem_proj : MemLp
      (fun x ↦ temperedDerivRightInf (⌊s⌋₊ + 1) s lam
        (glfProjPosFun ν lam hlam N (hu.memBase.toLp u)) x)
      2 (laguerreWeight (ν + s))) :
    glfOrthogonalProj ℝ (ν + s) hlam N
        ((hu.memDeriv s hs hsr).toLp
          (fun x ↦ temperedDerivRightInf (⌊s⌋₊ + 1) s lam u x)) =
      hmem_proj.toLp
        (fun x ↦ temperedDerivRightInf (⌊s⌋₊ + 1) s lam
          (glfProjPosFun ν lam hlam N (hu.memBase.toLp u)) x) := by
  set u_lp := hu.memBase.toLp u
  set ds_u := (hu.memDeriv s hs hsr).toLp
    (fun x ↦ temperedDerivRightInf (⌊s⌋₊ + 1) s lam u x)
  have hproj0 : MemLp (fun x ↦ ∑ n ∈ Finset.range (N + 1),
      glfCoeff ℝ ν hlam u_lp n * genLaguerreFun ν lam n x) 2 (laguerreWeight ν) :=
    memLp_finset_sum_fun _ fun n _ ↦ (memLp_genLaguerreFun ℝ ν hlam n).const_mul _
  have hmem_proj' : MemLp (fun x ↦ temperedDerivRightInf (⌊s⌋₊ + 1) s lam
      (fun t ↦ ∑ n ∈ Finset.range (N + 1), glfCoeff ℝ ν hlam u_lp n * genLaguerreFun ν lam n t)
      x) 2 (laguerreWeight (ν + s)) := by
    simpa only [glfProjPosFun_def] using hmem_proj
  have hmem_lp_eq : hmem_proj.toLp _ = hmem_proj'.toLp _ :=
    Lp.ext (hmem_proj.coeFn_toLp.trans (by
      simpa only [glfProjPosFun_def] using hmem_proj'.coeFn_toLp.symm))
  refine (eq_glfOrthogonalProj_of_mem_of_inner_eq_zero ℝ (ν + s) hlam N ?_ ?_).symm
  · rw [glfSubspace_def]
    have hsum_lp : hmem_proj.toLp _ = ∑ n ∈ Finset.range (N + 1),
        (glfCoeff ℝ ν hlam u_lp n * (2 * lam) ^ s) • genLaguerreFunLp ℝ (ν + s) hlam n := by
      apply Lp.ext
      filter_upwards [hmem_proj.coeFn_toLp,
        coeFn_sum_smul_genLaguerreFunLp (ν + s) hlam (Finset.range (N + 1))
          (fun n ↦ glfCoeff ℝ ν hlam u_lp n * (2 * lam) ^ s)] with x h1 h2
      rw [h1, glfProjPosFun_def]
      have hs_lt : s < ((⌊s⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_floor_add_one s
      rw [temperedDerivRightInf_sum_genLaguerreFun (⌊s⌋₊ + 1) hs hs_lt hν.le hlam _ _ x, ← h2]
      exact Finset.sum_congr rfl fun n _ ↦ by rw [add_comm s ν]; ring
    rw [hsum_lp]
    exact Submodule.sum_mem _ fun n hn ↦ Submodule.smul_mem _ _ (by
      rw [← glfSubspace_def]
      exact genLaguerreFunLp_mem_glfSubspace ℝ (ν + s) hlam
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)))
  · intro ϕ hϕ
    rw [glfSubspace_def] at hϕ
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hx hy ↦ by
      rw [inner_add_right, hx, hy, add_zero]) (fun _ _ _ hx ↦ by
      rw [inner_smul_right, hx, mul_zero]) hϕ
    rintro v ⟨n, hn, rfl⟩
    have hnN : n ≤ N := Finset.mem_Iic.mp (Finset.mem_coe.mp hn)
    have hγ : 0 < laguerreNormConst |ν + s| lam n :=
      laguerreNormConst_pos (by linarith [abs_nonneg (ν + s)]) hlam n
    have hc1 := glfCoeff_temperedDerivRightInf_sum hν.le hlam hs
      (Finset.range (N + 1)) (glfCoeff ℝ ν hlam u_lp) hproj0 hmem_proj' n
    have hc2 := glfCoeff_temperedDerivRightInf_eq hν hlam hs hsr n hu hsmooth_s
    have hcu_eq : glfCoeff ℝ ν hlam (hproj0.toLp
          (fun x ↦ ∑ j ∈ Finset.range (N + 1),
            glfCoeff ℝ ν hlam u_lp j * genLaguerreFun ν lam j x)) n =
        glfCoeff ℝ ν hlam u_lp n := by
      rw [glfCoeff_toLp_sum, ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_of_le hnN))]
    have heq_c : glfCoeff ℝ (ν + s) hlam (hmem_proj.toLp _) n =
        glfCoeff ℝ (ν + s) hlam ds_u n := by
      rw [hmem_lp_eq, hc1, hcu_eq, hc2]
    rw [glfCoeff_real_eq_inner, glfCoeff_real_eq_inner, div_left_inj₀ hγ.ne'] at heq_c
    rw [inner_sub_left, heq_c, sub_self]

private lemma thm_app_II_tail_sq_le {ν lam s r : ℝ} (hν : 0 < ν) (hlam : 0 < lam) (hs : 0 ≤ s)
    (hsr : s ≤ r) (N : ℕ) (u_lp : Lp ℝ 2 (laguerreWeight ν))
    (ds_u : Lp ℝ 2 (laguerreWeight (ν + s))) (dr_u : Lp ℝ 2 (laguerreWeight (ν + r)))
    {sn : ℝ} (hsn : ‖dr_u‖ = sn)
    (hcs : ∀ n, glfCoeff ℝ (ν + s) hlam ds_u n = (2 * lam) ^ s * glfCoeff ℝ ν hlam u_lp n)
    (hcr : ∀ n, glfCoeff ℝ (ν + r) hlam dr_u n = (2 * lam) ^ r * glfCoeff ℝ ν hlam u_lp n) :
    ‖glfOrthogonalProj ℝ (ν + s) hlam N ds_u - ds_u‖ ^ 2 ≤
      ((2 * lam) ^ (s - r) * Real.Gamma ((N : ℝ) + ν + s + 2) /
        Real.Gamma ((N : ℝ) + ν + r + 2)) * sn ^ 2 := by
  have h2lam : 0 < 2 * lam := by positivity
  set R : ℝ := (2 * lam) ^ (s - r) *
    Real.Gamma ((N : ℝ) + ν + s + 2) / Real.Gamma ((N : ℝ) + ν + r + 2)
  have hR_nn : 0 ≤ R := div_nonneg (mul_nonneg (Real.rpow_pos_of_pos h2lam _).le
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) N])).le)
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) N])).le
  have htail := hasSum_norm_glfCoeff_sq_tail ℝ (ν + s) hlam N ds_u
  rw [abs_of_nonneg (by linarith : 0 ≤ ν + s)] at htail
  have hfull := hasSum_norm_glfCoeff_sq ℝ (ν + r) hlam dr_u
  rw [abs_of_nonneg (by linarith : 0 ≤ ν + r), hsn] at hfull
  have hshift := (_root_.hasSum_nat_add_iff' (N + 1)).mpr hfull
  have hle : ∀ m : ℕ,
      ‖glfCoeff ℝ (ν + s) hlam ds_u (N + 1 + m)‖ ^ 2 *
          laguerreNormConst (ν + s) lam (N + 1 + m) ≤
        R * (‖glfCoeff ℝ (ν + r) hlam dr_u (N + 1 + m)‖ ^ 2 *
          laguerreNormConst (ν + r) lam (N + 1 + m)) := fun m ↦ by
    rw [Real.norm_eq_abs, sq_abs, hcs, Real.norm_eq_abs, sq_abs, hcr]
    have hpow : ((2 * lam) ^ s) ^ 2 / ((2 * lam) ^ r) ^ 2 = (2 * lam) ^ (2 * s - 2 * r) := by
      rw [← Real.rpow_natCast ((2 * lam) ^ s) 2, ← Real.rpow_natCast ((2 * lam) ^ r) 2,
        ← Real.rpow_mul h2lam.le, ← Real.rpow_mul h2lam.le, ← Real.rpow_sub h2lam]
      congr 1; push_cast; ring
    have hγr : 0 < laguerreNormConst (ν + r) lam (N + 1 + m) :=
      laguerreNormConst_pos (by linarith) hlam _
    have hrat := (div_le_iff₀
      (mul_pos (sq_pos_of_pos (Real.rpow_pos_of_pos h2lam r)) hγr)).mp (by
        have hrew : (((2 * lam) ^ s) ^ 2 * laguerreNormConst (ν + s) lam (N + 1 + m)) /
              (((2 * lam) ^ r) ^ 2 * laguerreNormConst (ν + r) lam (N + 1 + m)) =
            (2 * lam) ^ (2 * s - 2 * r) * (laguerreNormConst (ν + s) lam (N + 1 + m) /
              laguerreNormConst (ν + r) lam (N + 1 + m)) := by rw [← hpow]; ring
        exact hrew ▸ right_ratio_pos_le (by linarith : -1 < ν) hlam hs hsr (N := N)
          (Nat.le_add_right (N + 1) m))
    nlinarith [sq_nonneg (glfCoeff ℝ ν hlam u_lp (N + 1 + m))]
  have hsum_le :=
    hasSum_le hle htail ((hshift.congr_fun fun m ↦ by rw [add_comm m (N + 1)]).mul_left R)
  have hS_nn : 0 ≤ ∑ j ∈ Finset.range (N + 1),
      ‖glfCoeff ℝ (ν + r) hlam dr_u j‖ ^ 2 * laguerreNormConst (ν + r) lam j :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _)
      (laguerreNormConst_pos (by linarith) hlam j).le
  nlinarith

private lemma sqrt_gamma_asymptotic_le {c a b A B : ℝ} (hc : 1 < c) (hA : 0 < A) (hN : 0 < B)
    (hgam : Real.Gamma (B + a) / Real.Gamma (B + b) ≤ c ^ 2 * B ^ (a - b)) :
    Real.sqrt (A ^ (a - b) * Real.Gamma (B + a) / Real.Gamma (B + b)) ≤
      c * (A * B) ^ ((a - b) / 2) := by
  rw [Real.sqrt_le_iff]
  refine ⟨mul_nonneg (by linarith) (Real.rpow_nonneg (by positivity) _), ?_⟩
  have hsq : (c * (A * B) ^ ((a - b) / 2)) ^ 2 = c ^ 2 * (A ^ (a - b) * B ^ (a - b)) := by
    rw [mul_pow, ← Real.rpow_natCast ((A * B) ^ ((a - b) / 2)) 2, ← Real.rpow_mul (by positivity),
      show (a - b) / 2 * ((2 : ℕ) : ℝ) = a - b by push_cast; ring, Real.mul_rpow hA.le hN.le]
  rw [hsq, mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left hgam (Real.rpow_nonneg hA.le _)).trans_eq (by ring)

private lemma memLp_temperedDerivRightInf_glfProjPosFun {ν lam s : ℝ} (hν : 0 < ν)
    (hlam : 0 < lam) (hs : 0 ≤ s) (N : ℕ) (u_lp : Lp ℝ 2 (laguerreWeight ν)) :
    MemLp (fun x ↦ temperedDerivRightInf (⌊s⌋₊ + 1) s lam
      (glfProjPosFun ν lam hlam N u_lp) x) 2 (laguerreWeight (ν + s)) := by
  have hmem : MemLp (fun x ↦ ∑ n ∈ Finset.range (N + 1),
        (glfCoeff ℝ ν hlam u_lp n * (2 * lam) ^ s) * genLaguerreFun (s + ν) lam n x)
      2 (laguerreWeight (ν + s)) := by
    rw [add_comm ν s]
    exact memLp_finset_sum_fun _ fun n _ ↦ (memLp_genLaguerreFun ℝ (s + ν) hlam n).const_mul _
  refine hmem.ae_eq (.of_forall fun x ↦ ?_)
  have hs_lt : s < ((⌊s⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_floor_add_one s
  rw [glfProjPosFun_def]
  dsimp only
  rw [temperedDerivRightInf_sum_genLaguerreFun (⌊s⌋₊ + 1) hs hs_lt hν.le hlam]
  exact Finset.sum_congr rfl fun n _ ↦ by ring

/-- **Theorem 3.4 (Right-Sided GLF Approximation Theorem — Exact Gamma-Ratio Estimate,
Eq. (3.29), `final_submitted.tex:1477–1484`)**:
for $\nu > 0$, $\lambda > 0$, $0 \le s \le r$, $N \in \mathbb{N}$, and any $u \in
B_{\nu, \lambda}^r(\mathbb{R}^+)$ satisfying `LocallyTemperedSmoothRight lam s u` and
`LocallyTemperedSmoothRight lam r u`,
$\|{}_x\mathrm{D}_\infty^{s, \lambda}(\Pi_N^{\nu, \lambda} u - u)\|_{\omega^{\nu + s}} \le
\big((2\lambda)^{s - r}
\frac{\Gamma(N + \nu + s + 2)}{\Gamma(N + \nu + r + 2)}\big)^{1/2}
|u|_{B_{\nu, \lambda}^r}$. -/
theorem thm_app_II_exact {ν lam s r : ℝ} (hν : 0 < ν) (hlam : 0 < lam) (hs : 0 ≤ s)
    (hsr : s ≤ r) (N : ℕ) {u : ℝ → ℝ} (hu : MemBNuLam ν lam r u)
    (hsmooth_s : LocallyTemperedSmoothRight lam s u)
    (hsmooth_r : LocallyTemperedSmoothRight lam r u) :
    weightedL2Norm (ν + s)
        (fun x ↦ temperedDerivRightInf (⌊s⌋₊ + 1) s lam
          (fun t ↦ glfProjPosFun ν lam hlam N (hu.memBase.toLp u) t - u t) x) ≤
      Real.sqrt ((2 * lam) ^ (s - r) *
        Real.Gamma ((N : ℝ) + ν + s + 2) / Real.Gamma ((N : ℝ) + ν + r + 2)) *
        seminormBNuLam ν lam r u := by
  have hr : 0 ≤ r := hs.trans hsr
  set u_lp := hu.memBase.toLp u
  set ds_u := (hu.memDeriv s hs hsr).toLp
    (fun x ↦ temperedDerivRightInf (⌊s⌋₊ + 1) s lam u x)
  set dr_u := (hu.memDeriv r hr le_rfl).toLp
    (fun x ↦ temperedDerivRightInf (⌊r⌋₊ + 1) r lam u x)
  have hmem_proj := memLp_temperedDerivRightInf_glfProjPosFun hν hlam hs N u_lp
  have hproj_eq_orth := glfOrthogonalProj_right_deriv_eq hν hlam hs hsr N hu hsmooth_s hmem_proj
  have hnorm_lhs : weightedL2Norm (ν + s)
      (fun x ↦ temperedDerivRightInf (⌊s⌋₊ + 1) s lam
        (fun t ↦ glfProjPosFun ν lam hlam N u_lp t - u t) x) =
      ‖glfOrthogonalProj ℝ (ν + s) hlam N ds_u - ds_u‖ := by
    have hae : (fun x ↦ temperedDerivRightInf (⌊s⌋₊ + 1) s lam
          (fun t ↦ glfProjPosFun ν lam hlam N u_lp t - u t) x) =ᵐ[laguerreWeight (ν + s)]
        fun x ↦ temperedDerivRightInf (⌊s⌋₊ + 1) s lam (glfProjPosFun ν lam hlam N u_lp) x -
          temperedDerivRightInf (⌊s⌋₊ + 1) s lam u x := by
      filter_upwards [ae_pos_laguerreWeight (ν + s)] with x hx
      exact thm_app_II_sub_eq hν hlam N u_lp hsmooth_s hx
    rw [weightedL2Norm_congr_ae hae,
      weightedL2Norm_sub_eq_norm_toLp_sub hmem_proj (hu.memDeriv s hs hsr)]
    exact congrArg (fun z ↦ ‖z - ds_u‖) hproj_eq_orth.symm
  have hR_nn : 0 ≤ (2 * lam) ^ (s - r) *
      Real.Gamma ((N : ℝ) + ν + s + 2) / Real.Gamma ((N : ℝ) + ν + r + 2) :=
    div_nonneg (mul_nonneg (Real.rpow_pos_of_pos (by positivity) _).le
      (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) N])).le)
      (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) N])).le
  have hsq := thm_app_II_tail_sq_le hν hlam hs hsr N u_lp ds_u dr_u
    (seminormBNuLam_apply ν lam r u ▸
      weightedL2Norm_eq_norm_toLp (hu.memDeriv r hr le_rfl)).symm
    (fun n ↦ glfCoeff_temperedDerivRightInf_eq hν hlam hs hsr n hu hsmooth_s)
    (fun n ↦ glfCoeff_temperedDerivRightInf_eq hν hlam hr le_rfl n hu hsmooth_r)
  rw [hnorm_lhs]; refine (Real.le_sqrt_of_sq_le hsq).trans_eq ?_
  rw [Real.sqrt_mul hR_nn, seminormBNuLam_apply, Real.sqrt_sq (weightedL2Norm_nonneg _ _)]

/-- **Theorem 3.4 (Right-Sided GLF Approximation Theorem — Asymptotic Estimate,
Eq. (3.29), `final_submitted.tex:1477–1484`)**:
for $\nu > 0$, $\lambda > 0$, $0 \le s \le r$, and every $c > 1$, there exists $N_0 \in \mathbb{N}$
such that for all $N \ge N_0$ and any $u \in B_{\nu, \lambda}^r(\mathbb{R}^+)$ satisfying
`LocallyTemperedSmoothRight lam s u` and `LocallyTemperedSmoothRight lam r u`,
$\|{}_x\mathrm{D}_\infty^{s, \lambda}(\Pi_N^{\nu, \lambda} u - u)\|_{\omega^{\nu + s}} \le
c (2\lambda N)^{(s - r) / 2} |u|_{B_{\nu, \lambda}^r}$. -/
theorem thm_app_II_asymptotic {ν lam s r : ℝ} (hν : 0 < ν) (hlam : 0 < lam) (hs : 0 ≤ s)
    (hsr : s ≤ r) {c : ℝ} (hc : 1 < c) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ {u : ℝ → ℝ} (hu : MemBNuLam ν lam r u)
        (_hsmooth_s : LocallyTemperedSmoothRight lam s u)
        (_hsmooth_r : LocallyTemperedSmoothRight lam r u),
        weightedL2Norm (ν + s)
            (fun x ↦ temperedDerivRightInf (⌊s⌋₊ + 1) s lam
              (fun t ↦ glfProjPosFun ν lam hlam N (hu.memBase.toLp u) t - u t) x) ≤
          c * (2 * lam * (N : ℝ)) ^ ((s - r) / 2) * seminormBNuLam ν lam r u := by
  obtain ⟨N₀, hN₀⟩ :=
    exists_gamma_ratio_le_rpow (ν + s + 2) (ν + r + 2) (c := c ^ 2) (by nlinarith)
  refine ⟨max N₀ 1, fun N hN {u} hu hsmooth_s hsmooth_r ↦ ?_⟩
  obtain ⟨hN_pos, hgam⟩ := hN₀ N ((le_max_left N₀ 1).trans hN)
  have h2lam : 0 < 2 * lam := by positivity
  refine (thm_app_II_exact hν hlam hs hsr N hu hsmooth_s hsmooth_r).trans
    (mul_le_mul_of_nonneg_right ?_
      (seminormBNuLam_apply ν lam r u ▸ weightedL2Norm_nonneg _ _))
  rw [show (2 * lam) ^ (s - r) * Real.Gamma ((N : ℝ) + ν + s + 2) /
        Real.Gamma ((N : ℝ) + ν + r + 2) =
      (2 * lam) ^ ((ν + s + 2) - (ν + r + 2)) *
        Real.Gamma ((N : ℝ) + (ν + s + 2)) / Real.Gamma ((N : ℝ) + (ν + r + 2)) by
    rw [show (ν + s + 2) - (ν + r + 2) = s - r by ring,
      show (N : ℝ) + ν + s + 2 = (N : ℝ) + (ν + s + 2) by ring,
      show (N : ℝ) + ν + r + 2 = (N : ℝ) + (ν + r + 2) by ring],
    show (s - r) / 2 = ((ν + s + 2) - (ν + r + 2)) / 2 by ring]
  exact sqrt_gamma_asymptotic_le hc h2lam hN_pos hgam

private lemma not_eq_ae_Ioi_exp_neg_mul_eq_poly {a C : ℝ} (ha : 0 < a) (hC : C ≠ 0) (P : ℝ[X]) :
    ¬ (fun x : ℝ ↦ C * Real.exp (-a * x)) =ᵐ[volume.restrict (Ioi 0)]
        fun x : ℝ ↦ P.eval x := by
  intro hae
  have hdiff_cont : Continuous (fun x : ℝ ↦ C * Real.exp (-a * x) - P.eval x) :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).sub
      P.continuous
  have hpt : ∀ x > 0, C * Real.exp (-a * x) = P.eval x := fun x (hx : 0 < x) ↦ by
    by_contra hne
    have hsub_ne : C * Real.exp (-a * x) - P.eval x ≠ 0 := sub_ne_zero.mpr hne
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp (hdiff_cont.continuousAt (x := x))
      |C * Real.exp (-a * x) - P.eval x| (abs_pos.mpr hsub_ne)
    set ε : ℝ := min (x / 2) δ
    have hε : 0 < ε := lt_min (half_pos hx) hδ
    have hε1 : ε ≤ x / 2 := min_le_left _ _
    have hε2 : ε ≤ δ := min_le_right _ _
    have hsub_Ioo : Set.Ioo (x - ε) (x + ε) ⊆
        {y ∈ Ioi (0 : ℝ) | C * Real.exp (-a * y) ≠ P.eval y} := fun y hy ↦ by
      refine ⟨Set.mem_Ioi.mpr (by linarith [hy.1, hε1]), ?_⟩
      have hy_dist : dist y x < δ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hy.1, hε2], by linarith [hy.2, hε2]⟩
      have hbd := hδ_ball hy_dist
      rw [Real.dist_eq] at hbd
      intro heq
      rw [heq, sub_self, zero_sub, abs_neg] at hbd
      exact lt_irrefl _ hbd
    have hmeas0 : volume {y ∈ Ioi (0 : ℝ) | C * Real.exp (-a * y) ≠ P.eval y} = 0 := by
      have h1 := ae_iff.mp ((ae_restrict_iff' measurableSet_Ioi).mp hae)
      simpa [not_imp, and_comm] using h1
    have hIoo_pos : 0 < volume (Set.Ioo (x - ε) (x + ε)) := by
      rw [Real.volume_Ioo]; simp [hε]
    exact hIoo_pos.ne' (measure_mono_null hsub_Ioo hmeas0)
  have hev : (fun x : ℝ ↦ C * Real.exp (-a * x)) =ᶠ[𝓝 (1 : ℝ)] fun x ↦ P.eval x := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with x hx
    exact hpt x hx
  set k : ℕ := P.natDegree + 1
  have hexp_deriv : ∀ (j : ℕ) (x : ℝ),
      iteratedDeriv j (fun t : ℝ ↦ Real.exp (-a * t)) x = (-a) ^ j * Real.exp (-a * x) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro x
      rw [iteratedDeriv_succ, show iteratedDeriv j (fun t : ℝ ↦ Real.exp (-a * t)) =
          fun y ↦ (-a) ^ j * Real.exp (-a * y) from _root_.funext ih]
      have hd : HasDerivAt (fun y : ℝ ↦ (-a) ^ j * Real.exp (-a * y))
          ((-a) ^ j * (-a * Real.exp (-a * x))) x := by
        simpa [mul_comm (-a)] using (((hasDerivAt_id x).const_mul (-a)).exp).const_mul ((-a) ^ j)
      rw [hd.deriv, pow_succ]; ring
  have hpoly_deriv : ∀ (j : ℕ) (Q : ℝ[X]) (y : ℝ),
      iteratedDeriv j (fun t ↦ Q.eval t) y = (Polynomial.derivative^[j] Q).eval y := by
    intro j
    induction j with
    | zero => intros; simp
    | succ j ih =>
      intro Q y
      rw [iteratedDeriv_succ, _root_.funext (ih Q), Polynomial.deriv,
        Function.iterate_succ_apply' Polynomial.derivative j Q]
  have h_lhs : iteratedDeriv k (fun x : ℝ ↦ C * Real.exp (-a * x)) 1 =
      C * (-a) ^ k * Real.exp (-a * 1) := by
    rw [iteratedDeriv_const_mul_field, hexp_deriv k 1]; ring
  have h_rhs : iteratedDeriv k (fun x : ℝ ↦ P.eval x) 1 = 0 := by
    rw [hpoly_deriv, Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_self _),
      Polynomial.eval_zero]
  have h_eq := hev.iteratedDeriv_eq k
  rw [h_lhs, h_rhs] at h_eq
  have hne : C * (-a) ^ k * Real.exp (-a * 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hC (pow_ne_zero k (neg_ne_zero.mpr ha.ne'))) (Real.exp_pos _).ne'
  exact hne h_eq

/-- Non-vacuity witness for `MemBNuLam`, `LocallyTemperedSmoothRight`, and `thm_app_II_exact`:
for any $\nu, \lambda > 0$ and $0 \le s \le r$, the non-polynomial infinite-tail function
$u(x) = e^{-3\lambda x}$ lies in $B_{\nu, \lambda}^r(\mathbb{R}^+)$, satisfies both local
smoothness conditions, has $u \notin \mathcal{F}_N^{\nu, \lambda}$ with strictly positive
$L^2_{\omega^{\nu+s}}$ derivative residual, and satisfies `thm_app_II_exact`. -/
theorem witness_thm_app_II {ν lam s r : ℝ} (hν : 0 < ν) (hlam : 0 < lam) (hs : 0 ≤ s)
    (hsr : s ≤ r) (N : ℕ) :
    ∃ (u : ℝ → ℝ) (hu : MemBNuLam ν lam r u),
      u ≠ 0 ∧ hu.memBase.toLp u ∉ glfSubspace ℝ ν hlam N ∧
      LocallyTemperedSmoothRight lam s u ∧ LocallyTemperedSmoothRight lam r u ∧
      0 < weightedL2Norm (ν + s)
          (fun x ↦ temperedDerivRightInf (⌊s⌋₊ + 1) s lam
            (fun t ↦ glfProjPosFun ν lam hlam N (hu.memBase.toLp u) t - u t) x) ∧
      weightedL2Norm (ν + s)
          (fun x ↦ temperedDerivRightInf (⌊s⌋₊ + 1) s lam
            (fun t ↦ glfProjPosFun ν lam hlam N (hu.memBase.toLp u) t - u t) x) ≤
        Real.sqrt ((2 * lam) ^ (s - r) *
          Real.Gamma ((N : ℝ) + ν + s + 2) / Real.Gamma ((N : ℝ) + ν + r + 2)) *
          seminormBNuLam ν lam r u := by
  let u : ℝ → ℝ := fun x ↦ Real.exp (-3 * lam * x)
  have hu_base : MemLp u 2 (laguerreWeight ν) := by
    have hm : AEStronglyMeasurable u (laguerreWeight ν) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq_norm hm, laguerreWeight_eq_Ioi_withDensity,
      integrable_withDensity_iff (measurable_laguerreWeightDensity ν).ennreal_ofReal
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine IntegrableOn.congr_fun
      (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := ν + 1) (r := 6 * lam)
        (by linarith) (by positivity))
      (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
    dsimp only [u]
    rw [ENNReal.toReal_ofReal (laguerreWeightDensity_nonneg _ x), laguerreWeightDensity_apply,
      ite_eq_left hx, Real.norm_eq_abs, sq_abs, sq, ← Real.exp_add,
      show ν + 1 - 1 = ν by ring,
      show -3 * lam * x + -3 * lam * x = -(6 * lam * x) by ring, mul_comm]
  have hu_deriv_eval : ∀ s' : ℝ, 0 ≤ s' → ∀ x : ℝ,
      temperedDerivRightInf (⌊s'⌋₊ + 1) s' lam u x = (4 * lam) ^ s' * Real.exp (-3 * lam * x) := by
    intro s' hs' x
    have hs'_lt : s' < ((⌊s'⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_floor_add_one s'
    have h4lam : 0 < 4 * lam := by positivity
    have heq : (fun t : ℝ ↦ Real.exp (-(lam * t)) * u t) =
        fun t ↦ Real.exp (-(4 * lam * t)) • (1 : ℝ) := by
      ext t; dsimp only [u]; rw [smul_eq_mul, mul_one, ← Real.exp_add]; congr 1; ring
    rw [temperedDerivRightInf_def, smul_eq_mul]
    simp_rw [smul_eq_mul]
    rw [heq,
      riemannLiouvilleDerivRightInfOrder_exp_neg_mul (⌊s'⌋₊ + 1) hs'_lt h4lam (1 : ℝ) x,
      smul_eq_mul, mul_one, ← mul_assoc, mul_comm (Real.exp (lam * x)), mul_assoc,
      ← Real.exp_add, show lam * x + -(4 * lam * x) = -3 * lam * x by ring]
  have hu_deriv : ∀ s' : ℝ, 0 ≤ s' → s' ≤ r →
      MemLp (fun x ↦ temperedDerivRightInf (⌊s'⌋₊ + 1) s' lam u x) 2 (laguerreWeight (ν + s')) :=
    fun s' hs' _ ↦ by
      have hm : MemLp (fun x ↦ (4 * lam) ^ s' * u x) 2 (laguerreWeight (ν + s')) := by
        refine MemLp.const_mul ?_ _
        have hm0 : AEStronglyMeasurable u (laguerreWeight (ν + s')) :=
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
        rw [memLp_two_iff_integrable_sq_norm hm0, laguerreWeight_eq_Ioi_withDensity,
          integrable_withDensity_iff (measurable_laguerreWeightDensity (ν + s')).ennreal_ofReal
            (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
        refine IntegrableOn.congr_fun
          (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := ν + s' + 1) (r := 6 * lam)
            (by linarith) (by positivity))
          (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
        dsimp only [u]
        rw [ENNReal.toReal_ofReal (laguerreWeightDensity_nonneg _ x), laguerreWeightDensity_apply,
          ite_eq_left hx, Real.norm_eq_abs, sq_abs, sq, ← Real.exp_add,
          show ν + s' + 1 - 1 = ν + s' by ring,
          show -3 * lam * x + -3 * lam * x = -(6 * lam * x) by ring, mul_comm]
      exact hm.ae_eq (.of_forall fun x ↦ (hu_deriv_eval s' hs' x).symm)
  have hu : MemBNuLam ν lam r u := ⟨hu_base, hu_deriv⟩
  have hsmooth_all : ∀ s' : ℝ, 0 ≤ s' → LocallyTemperedSmoothRight lam s' u := by
    intro s' hs'
    rw [locallyTemperedSmoothRight_iff]
    intro x _
    have h4lam : 0 < 4 * lam := by positivity
    have hσ' : 0 < ((⌊s'⌋₊ + 1 : ℕ) : ℝ) - s' :=
      sub_pos.mpr (by exact_mod_cast Nat.lt_floor_add_one s')
    have heq : (fun t : ℝ ↦ Real.exp (-(lam * t)) * u t) =
        fun t ↦ Real.exp (-(4 * lam * t)) • (1 : ℝ) := by
      ext t; dsimp only [u]; rw [smul_eq_mul, mul_one, ← Real.exp_add]; congr 1; ring
    refine ⟨Filter.Eventually.of_forall fun y ↦ ?_, ?_⟩
    · have h_int := (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hσ' h4lam).const_mul
        (Real.exp (-(4 * lam * y)) / Real.Gamma (((⌊s'⌋₊ + 1 : ℕ) : ℝ) - s'))
      have h_ind : Integrable ((Ioi (0 : ℝ)).indicator fun w : ℝ ↦
          (Real.exp (-(4 * lam * y)) / Real.Gamma (((⌊s'⌋₊ + 1 : ℕ) : ℝ) - s')) *
            (w ^ (((⌊s'⌋₊ + 1 : ℕ) : ℝ) - s' - 1) * Real.exp (-(4 * lam * w)))) volume :=
        (integrable_indicator_iff measurableSet_Ioi).mpr h_int
      have h_shift := h_ind.comp_add_left (-y)
      have h_congr : (fun t : ℝ ↦ (Ioi (0 : ℝ)).indicator (fun w : ℝ ↦
            (Real.exp (-(4 * lam * y)) / Real.Gamma (((⌊s'⌋₊ + 1 : ℕ) : ℝ) - s')) *
              (w ^ (((⌊s'⌋₊ + 1 : ℕ) : ℝ) - s' - 1) * Real.exp (-(4 * lam * w)))) (-y + t)) =
          (Ioi y).indicator fun t : ℝ ↦
            ((t - y) ^ (((⌊s'⌋₊ + 1 : ℕ) : ℝ) - s' - 1) /
              Real.Gamma (((⌊s'⌋₊ + 1 : ℕ) : ℝ) - s')) * (Real.exp (-(lam * t)) * u t) := by
        ext t
        by_cases ht : y < t
        · have hw : 0 < -y + t := sub_pos.mpr ht |>.trans_eq (by ring)
          rw [indicator_of_mem (Set.mem_Ioi.mpr hw), indicator_of_mem (Set.mem_Ioi.mpr ht)]
          dsimp only [u]
          rw [show -y + t = t - y by ring, ← Real.exp_add (-(lam * t)),
            show -(lam * t) + -3 * lam * t = -(4 * lam * y) + -(4 * lam * (t - y)) by ring,
            Real.exp_add]
          ring
        · have hw : ¬ 0 < -y + t := fun h ↦ ht (by linarith)
          rw [indicator_of_notMem hw, indicator_of_notMem ht]
      rw [h_congr] at h_shift
      exact (integrable_indicator_iff measurableSet_Ioi).mp h_shift
    · have hrl_eq : riemannLiouvilleIntegralRightInf (((⌊s'⌋₊ + 1 : ℕ) : ℝ) - s')
          (fun t ↦ Real.exp (-(lam * t)) * u t) =
          fun y ↦ (4 * lam) ^ (-(((⌊s'⌋₊ + 1 : ℕ) : ℝ) - s')) * Real.exp (-(4 * lam * y)) := by
        ext y
        rw [heq, riemannLiouvilleIntegralRightInf_exp_neg_mul hσ' h4lam (1 : ℝ) y, smul_eq_mul,
          mul_one]
      rw [hrl_eq]
      exact (contDiff_const.mul (Real.contDiff_exp.comp
        (contDiff_const.mul contDiff_id).neg)).contDiffAt
  have hsmooth_s := hsmooth_all s hs
  have hsmooth_r := hsmooth_all r (hs.trans hsr)
  have hu_ne : u ≠ 0 := fun h0 ↦ (Real.exp_pos 0).ne' (by simpa [u] using congrFun h0 0)
  have hu_not_mem : hu.memBase.toLp u ∉ glfSubspace ℝ ν hlam N := by
    intro hmem
    obtain ⟨p, _, hp_ae⟩ := (mem_glfSubspace_of_nonneg_iff ℝ hν.le hlam N (hu.memBase.toLp u)).mp
      hmem
    have hae : (fun x : ℝ ↦ 1 * Real.exp (-(2 * lam) * x)) =ᵐ[volume.restrict (Ioi 0)]
        fun x : ℝ ↦ p.eval x := by
      have hae1 := (ae_restrict_Ioi_iff_ae_laguerreWeight ν).mpr
        (hu.memBase.coeFn_toLp.symm.trans hp_ae)
      filter_upwards [hae1] with x hx
      dsimp only [u] at hx
      have hmul := congrArg (fun y ↦ Real.exp (lam * x) * y) hx
      simp only [smul_eq_mul] at hmul
      calc 1 * Real.exp (-(2 * lam) * x)
          = Real.exp (lam * x) * Real.exp (-3 * lam * x) := by
            rw [one_mul, ← Real.exp_add]; congr 1; ring
        _ = Real.exp (lam * x) * (Real.exp (-lam * x) * p.eval x) := hmul
        _ = p.eval x := by
            rw [← mul_assoc, ← Real.exp_add, show lam * x + -lam * x = 0 by ring,
              Real.exp_zero, one_mul]
    exact not_eq_ae_Ioi_exp_neg_mul_eq_poly (by positivity) one_ne_zero p hae
  have hres_pos : 0 < weightedL2Norm (ν + s)
      (fun x ↦ temperedDerivRightInf (⌊s⌋₊ + 1) s lam
        (fun t ↦ glfProjPosFun ν lam hlam N (hu.memBase.toLp u) t - u t) x) := by
    by_contra hle
    have hzero : weightedL2Norm (ν + s)
        (fun x ↦ temperedDerivRightInf (⌊s⌋₊ + 1) s lam
          (fun t ↦ glfProjPosFun ν lam hlam N (hu.memBase.toLp u) t - u t) x) = 0 :=
      le_antisymm (not_lt.mp hle) (weightedL2Norm_nonneg _ _)
    have hmem_proj := memLp_temperedDerivRightInf_glfProjPosFun hν hlam hs N (hu.memBase.toLp u)
    have hae_sub : (fun x ↦ temperedDerivRightInf (⌊s⌋₊ + 1) s lam
          (fun t ↦ glfProjPosFun ν lam hlam N (hu.memBase.toLp u) t - u t) x)
        =ᵐ[laguerreWeight (ν + s)]
        fun x ↦ temperedDerivRightInf (⌊s⌋₊ + 1) s lam
          (glfProjPosFun ν lam hlam N (hu.memBase.toLp u)) x -
          temperedDerivRightInf (⌊s⌋₊ + 1) s lam u x := by
      filter_upwards [ae_pos_laguerreWeight (ν + s)] with x hx
      exact thm_app_II_sub_eq hν hlam N (hu.memBase.toLp u) hsmooth_s hx
    rw [weightedL2Norm_congr_ae hae_sub,
      weightedL2Norm_sub_eq_norm_toLp_sub hmem_proj (hu.memDeriv s hs hsr)] at hzero
    have heq_lp : hmem_proj.toLp _ =
        (hu.memDeriv s hs hsr).toLp (fun x ↦ temperedDerivRightInf (⌊s⌋₊ + 1) s lam u x) :=
      sub_eq_zero.mp (norm_eq_zero.mp hzero)
    have hproj_eq := glfOrthogonalProj_right_deriv_eq hν hlam hs hsr N hu hsmooth_s hmem_proj
    have hds_mem : (hu.memDeriv s hs hsr).toLp
          (fun x ↦ temperedDerivRightInf (⌊s⌋₊ + 1) s lam u x) ∈
        glfSubspace ℝ (ν + s) hlam N := by
      rw [← heq_lp, ← hproj_eq]
      exact glfOrthogonalProj_mem ℝ (ν + s) hlam N _
    obtain ⟨p, _, hp_ae⟩ := (mem_glfSubspace_of_nonneg_iff ℝ (by linarith) hlam N _).mp hds_mem
    have hae : (fun x : ℝ ↦ (4 * lam) ^ s * Real.exp (-(2 * lam) * x)) =ᵐ[
        volume.restrict (Ioi 0)] fun x : ℝ ↦ p.eval x := by
      have hae1 := (ae_restrict_Ioi_iff_ae_laguerreWeight (ν + s)).mpr
        ((hu.memDeriv s hs hsr).coeFn_toLp.symm.trans hp_ae)
      filter_upwards [hae1] with x hx
      rw [hu_deriv_eval s hs x] at hx
      have hmul := congrArg (fun y ↦ Real.exp (lam * x) * y) hx
      simp only [smul_eq_mul] at hmul
      calc (4 * lam) ^ s * Real.exp (-(2 * lam) * x)
          = Real.exp (lam * x) * ((4 * lam) ^ s * Real.exp (-3 * lam * x)) := by
            rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
        _ = Real.exp (lam * x) * (Real.exp (-lam * x) * p.eval x) := hmul
        _ = p.eval x := by
            rw [← mul_assoc, ← Real.exp_add, show lam * x + -lam * x = 0 by ring,
              Real.exp_zero, one_mul]
    exact not_eq_ae_Ioi_exp_neg_mul_eq_poly (by positivity)
      (Real.rpow_pos_of_pos (by positivity) s).ne' p hae
  exact ⟨u, hu, hu_ne, hu_not_mem, hsmooth_s, hsmooth_r, hres_pos,
    thm_app_II_exact hν hlam hs hsr N hu hsmooth_s hsmooth_r⟩

end RightApproximationTheorem

end Papers.arxiv_1703_04942
