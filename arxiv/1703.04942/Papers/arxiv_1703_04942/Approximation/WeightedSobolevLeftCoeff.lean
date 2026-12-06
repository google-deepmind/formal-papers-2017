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

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Left-Sided GLF Spectral Differentiation Identities (`arXiv:1703.04942`, §3.2.1)

Proves termwise left-sided tempered differentiation of finite negative-index GLF linear
combinations (`temperedDerivLeft_sum_genLaguerreFun`), unconditional local regularity on
`glfSubspace` (`locallyTemperedSmoothLeft_of_glfSubspace`), and the direct derivation of the
spectral differentiation coefficient identity `glfCoeff_temperedDerivLeft_eq` for
$u \in A_{\nu, \lambda}^m(\mathbb{R}^+)$ satisfying `LocallyTemperedSmoothLeft` and origin
vanishing of `temperedPrimitiveLeft` (`\label{ThmAppI}`, Section 3.2.1 `L1322–L1460`).

## Main declarations

* `temperedDerivLeft_sum_genLaguerreFun`, `glfCoeff_temperedDerivLeft_sum`,
  `locallyTemperedSmoothLeft_of_glfSubspace`, `glfCoeff_temperedDerivLeft_eq`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Polynomial Set
open scoped ContDiff ENNReal InnerProductSpace Nat Real Topology

namespace Papers.arxiv_1703_04942

section LeftSpectralDifferentiation

private lemma exp_mul_genLaguerreFun_neg {ν lam x : ℝ} (hν : 0 ≤ ν) (hlam : 0 < lam)
    (hx : 0 < x) (n : ℕ) :
    Real.exp (lam * x) * genLaguerreFun (-ν) lam n x = (2 * lam) ^ (-ν) *
      ((2 * lam * x) ^ ν * (Polynomial.genLaguerre ℝ ν n).eval (2 * lam * x)) := by
  have h2lam : 0 < 2 * lam := by positivity
  rw [genLaguerreFun_neg_eq_rpow_mul hν, genLaguerreFun_of_nonneg hν]
  have hpow : x ^ ν = (2 * lam) ^ (-ν) * (2 * lam * x) ^ ν := by
    rw [Real.mul_rpow h2lam.le hx.le, ← mul_assoc, ← Real.rpow_add h2lam, neg_add_cancel,
      Real.rpow_zero, one_mul]
  rw [hpow, ← mul_assoc (Real.exp (lam * x)), mul_comm (Real.exp (lam * x)),
    mul_assoc _ (Real.exp _), ← mul_assoc (Real.exp (lam * x)), ← Real.exp_add,
    show lam * x + -lam * x = 0 by ring, Real.exp_zero, one_mul]; ring

private lemma temperedDerivLeft_genLaguerreFun_zero_of_lt (m k : ℕ) {μ lam : ℝ} (hμ : 0 < μ)
    (hm : μ + (k : ℝ) < m) (hlam : 0 < lam) {n : ℕ} (hnk : n < k) {x : ℝ} (hx : 0 < x) :
    temperedDerivLeft m (μ + (k : ℝ)) lam 0 (genLaguerreFun (-μ) lam n) x = 0 := by
  obtain ⟨m₀, hm₀⟩ :=
    Nat.exists_eq_add_of_lt (by exact_mod_cast (by linarith : (k : ℝ) < (m : ℝ)))
  have hm_eq : m = m₀ + 1 + k := by omega
  have hm_cast : (m : ℝ) = ((m₀ + 1 : ℕ) : ℝ) + (k : ℝ) := by exact_mod_cast hm_eq
  simp only [temperedDerivLeft_def, smul_eq_mul, riemannLiouvilleDerivOrder_def]
  rw [show (m : ℝ) - (μ + (k : ℝ)) = ((m₀ + 1 : ℕ) : ℝ) - μ by linarith [hm_cast],
    hm_eq, add_comm (m₀ + 1) k, iteratedDeriv_eq_iterate, Function.iterate_add_apply,
    ← iteratedDeriv_eq_iterate, ← iteratedDeriv_eq_iterate]
  have hev : (iteratedDeriv (m₀ + 1) (riemannLiouvilleIntegral ((m₀ + 1 : ℕ) - μ) 0
        (fun t : ℝ ↦ Real.exp (lam * t) * genLaguerreFun (-μ) lam n t))) =ᶠ[𝓝 x]
      fun y : ℝ ↦ hnab μ μ n * (Polynomial.genLaguerre ℝ 0 n).eval (2 * lam * y) := by
    filter_upwards [Ioi_mem_nhds hx] with y (hy : 0 < y)
    have hstep := temperedDerivLeft_genLaguerreFun (m₀ + 1) hμ (by linarith [hm, hm_cast])
      le_rfl hlam n hy
    simp only [temperedDerivLeft_def, smul_eq_mul, riemannLiouvilleDerivOrder_def, sub_self,
      genLaguerreFun_of_nonneg le_rfl] at hstep
    have hmul := congrArg (fun z : ℝ ↦ Real.exp (lam * y) * z) hstep
    rw [← mul_assoc, ← Real.exp_add, show lam * y + -(lam * y) = 0 by ring, Real.exp_zero,
      one_mul] at hmul
    rw [hmul, ← mul_assoc (Real.exp (lam * y)), mul_comm (Real.exp (lam * y)) (hnab μ μ n),
      mul_assoc (hnab μ μ n), ← mul_assoc (Real.exp (lam * y)), ← Real.exp_add,
      show lam * y + -lam * y = 0 by ring, Real.exp_zero, one_mul]
  rw [hev.iteratedDeriv_eq k, iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_mul_left k (2 * lam) (fun y ↦ (Polynomial.genLaguerre ℝ 0 n).eval y) x,
    smul_eq_mul, Polynomial.iteratedDeriv_eval_genLaguerre_of_lt 0 hnk]; ring

private lemma riemannLiouvilleIntegrable_finset_sum {σ a y : ℝ} (s : Finset ℕ)
    {g : ℕ → ℝ → ℝ} (hg : ∀ n ∈ s, RiemannLiouvilleIntegrable σ a (g n) y) :
    RiemannLiouvilleIntegrable σ a (fun t ↦ ∑ n ∈ s, g n t) y := by
  classical
  induction s using Finset.induction with
  | empty => simp [riemannLiouvilleIntegrable_iff]
  | @insert a' s' ha ih =>
    have hadd := (hg a' (Finset.mem_insert_self a' s')).add
      (ih fun n hn ↦ hg n (Finset.mem_insert_of_mem hn))
    rw [riemannLiouvilleIntegrable_iff] at hadd ⊢
    exact IntegrableOn.congr_fun hadd (fun t _ ↦ by simp [Finset.sum_insert ha])
      measurableSet_Ioo

private lemma riemannLiouvilleIntegral_finset_sum {σ a y : ℝ} (s : Finset ℕ)
    {g : ℕ → ℝ → ℝ} (hg : ∀ n ∈ s, RiemannLiouvilleIntegrable σ a (g n) y) :
    riemannLiouvilleIntegral σ a (fun t ↦ ∑ n ∈ s, g n t) y =
      ∑ n ∈ s, riemannLiouvilleIntegral σ a (g n) y := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact riemannLiouvilleIntegral_zero (E := ℝ) σ a y
  | @insert a' s' ha ih =>
    rw [show (fun t ↦ ∑ n ∈ insert a' s', g n t) = g a' + fun t ↦ ∑ n ∈ s', g n t from
        _root_.funext fun t ↦ by simp [Finset.sum_insert ha],
      riemannLiouvilleIntegral_add (hg a' (Finset.mem_insert_self a' s'))
        (riemannLiouvilleIntegrable_finset_sum s' fun n hn ↦ hg n (Finset.mem_insert_of_mem hn)),
      Finset.sum_insert ha, ih fun n hn ↦ hg n (Finset.mem_insert_of_mem hn)]

private lemma rl_integrable_and_contDiffAt_laguerre {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam)
    (k n : ℕ) {x : ℝ} (hx : 0 < x) :
    (∀ᶠ y in 𝓝 x, RiemannLiouvilleIntegrable
        ((⌊ν + (k : ℝ)⌋₊ + 1 : ℕ) - (ν + (k : ℝ))) 0
        (fun t ↦ Real.exp (lam * t) * genLaguerreFun (-ν) lam n t) y) ∧
    ContDiffAt ℝ (⌊ν + (k : ℝ)⌋₊ + 1)
      (riemannLiouvilleIntegral ((⌊ν + (k : ℝ)⌋₊ + 1 : ℕ) - (ν + (k : ℝ))) 0
        (fun t ↦ Real.exp (lam * t) * genLaguerreFun (-ν) lam n t)) x := by
  set ord : ℕ := ⌊ν + (k : ℝ)⌋₊ + 1
  set g : ℝ → ℝ := fun t ↦ Real.exp (lam * t) * genLaguerreFun (-ν) lam n t
  have hσ : 0 < (ord : ℝ) - (ν + (k : ℝ)) :=
    sub_pos.mpr (by exact_mod_cast Nat.lt_floor_add_one (ν + (k : ℝ)))
  have h2lam : 0 < 2 * lam := by positivity
  refine ⟨Filter.Eventually.mono (Ioi_mem_nhds hx) fun y _ ↦ ?_, ?_⟩
  · have heq : Set.EqOn g
        (fun t : ℝ ↦ t ^ ν * (Polynomial.genLaguerre ℝ ν n).eval (2 * lam * t)) (Icc 0 y) := by
      intro t ht; rcases ht.1.eq_or_lt with rfl | ht_pos
      · simp [g, Real.zero_rpow hν.ne', genLaguerreFun_neg_of_pos hν]
      · rw [show g t = Real.exp (lam * t) * genLaguerreFun (-ν) lam n t from rfl,
          exp_mul_genLaguerreFun_neg hν.le hlam ht_pos n, Real.mul_rpow h2lam.le ht_pos.le,
          ← mul_assoc, ← mul_assoc, ← Real.rpow_add h2lam, neg_add_cancel, Real.rpow_zero, one_mul]
    exact (ContinuousOn.congr ((continuousOn_id.rpow_const fun _ _ ↦ Or.inr hν.le).mul
      ((Polynomial.genLaguerre ℝ ν n).continuous.comp
        (continuous_const.mul continuous_id)).continuousOn) heq).riemannLiouvilleIntegrable hσ
  · have hev : riemannLiouvilleIntegral ((ord : ℝ) - (ν + (k : ℝ))) 0 g =ᶠ[𝓝 x]
        fun y ↦ ((2 * lam) ^ (-ν) * (2 * lam) ^ (-((ord : ℝ) - (ν + (k : ℝ))))) *
          riemannLiouvilleIntegral ((ord : ℝ) - (ν + (k : ℝ))) 0
            (fun u ↦ u ^ ν * (Polynomial.genLaguerre ℝ ν n).eval u) (2 * lam * y) := by
      filter_upwards [Ioi_mem_nhds hx] with y _
      rw [riemannLiouvilleIntegral_congr
          (fun t ht ↦ exp_mul_genLaguerreFun_neg hν.le hlam ht.1 n : Set.EqOn g _ (Ioo 0 y))]
      change riemannLiouvilleIntegral _ 0 ((2 * lam) ^ (-ν) • fun t ↦
          (fun u : ℝ ↦ u ^ ν * (Polynomial.genLaguerre ℝ ν n).eval u) (2 * lam * t)) y = _
      rw [riemannLiouvilleIntegral_const_smul, riemannLiouvilleIntegral_comp_mul h2lam
          (fun u ↦ u ^ ν * (Polynomial.genLaguerre ℝ ν n).eval u),
        mul_zero, smul_eq_mul, smul_eq_mul]; ring
    exact (contDiffAt_const.mul ((Polynomial.contDiffAt_riemannLiouvilleIntegral_rpow_mul_poly
      hσ (by linarith) (Polynomial.genLaguerre ℝ ν n) (mul_pos h2lam hx)).comp x
      (contDiffAt_const.mul contDiffAt_id))).congr_of_eventuallyEq hev

/-- Termwise left-sided tempered differentiation of a finite linear combination of negative-index
generalized Laguerre functions. -/
theorem temperedDerivLeft_sum_genLaguerreFun {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam)
    (k : ℕ) (s : Finset ℕ) (c : ℕ → ℝ) {x : ℝ} (hx : 0 < x) :
    temperedDerivLeft (⌊ν + (k : ℝ)⌋₊ + 1) (ν + (k : ℝ)) lam 0
        (fun t ↦ ∑ n ∈ s, c n * genLaguerreFun (-ν) lam n t) x =
      ∑ n ∈ s, if k ≤ n then
        c n * ((-2 * lam) ^ k * hnab ν ν n) * genLaguerreFun (k : ℝ) lam (n - k) x else 0 := by
  set ord : ℕ := ⌊ν + (k : ℝ)⌋₊ + 1
  have hord : ν + (k : ℝ) < (ord : ℝ) := by exact_mod_cast Nat.lt_floor_add_one (ν + (k : ℝ))
  simp only [temperedDerivLeft_def, smul_eq_mul]
  let g : ℕ → ℝ → ℝ := fun n t ↦ c n * (Real.exp (lam * t) * genLaguerreFun (-ν) lam n t)
  have heq : Set.EqOn
      (fun t : ℝ ↦ Real.exp (lam * t) * ∑ n ∈ s, c n * genLaguerreFun (-ν) lam n t)
      (fun t : ℝ ↦ ∑ n ∈ s, g n t) (Ioo 0 (x + 1)) := fun t _ ↦ by
    simp only [g, Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by ring
  have hint : ∀ n ∈ s, ∀ᶠ y in 𝓝 x,
      RiemannLiouvilleIntegrable ((ord : ℝ) - (ν + (k : ℝ))) 0 (g n) y := fun n _ ↦
    (rl_integrable_and_contDiffAt_laguerre hν hlam k n hx).1.mono fun _ hy ↦ hy.smul (c n)
  have hcd : ∀ n ∈ s,
      ContDiffAt ℝ ord (riemannLiouvilleIntegral ((ord : ℝ) - (ν + (k : ℝ))) 0 (g n)) x :=
    fun n _ ↦ by
      rw [show riemannLiouvilleIntegral ((ord : ℝ) - (ν + (k : ℝ))) 0 (g n) =
          c n • riemannLiouvilleIntegral ((ord : ℝ) - (ν + (k : ℝ))) 0
            (fun t ↦ Real.exp (lam * t) * genLaguerreFun (-ν) lam n t) from
        _root_.funext fun y ↦ riemannLiouvilleIntegral_const_smul _ 0 (c n) _ y]
      exact (rl_integrable_and_contDiffAt_laguerre hν hlam k n hx).2.const_smul (c n)
  rw [riemannLiouvilleDerivOrder_congr (b := x + 1) ⟨hx, by linarith⟩ heq,
    riemannLiouvilleDerivOrder_sum s hint hcd, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  change Real.exp (-(lam * x)) * riemannLiouvilleDerivOrder ord (ν + (k : ℝ)) 0
      (c n • fun t ↦ Real.exp (lam * t) * genLaguerreFun (-ν) lam n t) x = _
  rw [riemannLiouvilleDerivOrder_smul, smul_eq_mul, mul_left_comm]
  change c n * temperedDerivLeft ord (ν + (k : ℝ)) lam 0 (genLaguerreFun (-ν) lam n) x = _
  by_cases hkn : k ≤ n
  · rw [ite_eq_left hkn, temperedDerivLeft_add_nat_genLaguerreFun ord k hν hord hlam hkn hx]; ring
  · rw [ite_eq_right hkn, temperedDerivLeft_genLaguerreFun_zero_of_lt ord k hν hord hlam
      (lt_of_not_ge hkn) hx, mul_zero]

/-- Spectral differentiation coefficient identity for any finite linear combination of
negative-index generalized Laguerre functions $\sum_{j \in S} c_j \mathcal{L}_j^{(-\nu,\lambda)}$
with $\nu > 0$ and $k \le n$. -/
theorem glfCoeff_temperedDerivLeft_sum {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam)
    (k : ℕ) (S : Finset ℕ) (c : ℕ → ℝ)
    (hu0 : MemLp (fun x ↦ ∑ j ∈ S, c j * genLaguerreFun (-ν) lam j x) 2 (laguerreWeight (-ν)))
    (huk : MemLp (fun x ↦ temperedDerivLeft (⌊ν + (k : ℝ)⌋₊ + 1) (ν + (k : ℝ)) lam 0
        (fun t ↦ ∑ j ∈ S, c j * genLaguerreFun (-ν) lam j t) x) 2 (laguerreWeight (k : ℝ)))
    {n : ℕ} (hkn : k ≤ n) :
    glfCoeff ℝ (k : ℝ) hlam (huk.toLp _) (n - k) =
      (-2 * lam) ^ k * hnab ν ν n * glfCoeff ℝ (-ν) hlam (hu0.toLp _) n := by
  have hu_lp : hu0.toLp _ = ∑ j ∈ S, c j • genLaguerreFunLp ℝ (-ν) hlam j :=
    Lp.ext (hu0.coeFn_toLp.trans (coeFn_sum_smul_genLaguerreFunLp (-ν) hlam S c))
  set s' : Finset ℕ := (S.filter (fun j ↦ k ≤ j)).image (fun j ↦ j - k)
  let d : ℕ → ℝ := fun r ↦ c (r + k) * ((-2 * lam) ^ k * hnab ν ν (r + k))
  have hdk_lp : huk.toLp _ = ∑ r ∈ s', d r • genLaguerreFunLp ℝ (k : ℝ) hlam r := by
    apply Lp.ext
    filter_upwards [huk.coeFn_toLp, ae_pos_laguerreWeight (k : ℝ),
      coeFn_sum_smul_genLaguerreFunLp (k : ℝ) hlam s' d] with x h1 hx h2
    rw [h1, temperedDerivLeft_sum_genLaguerreFun hν hlam k S c hx, ← h2, ← Finset.sum_filter,
      Finset.sum_image (fun a ha b hb _ ↦ by
        have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega)]
    exact Finset.sum_congr rfl fun j hj ↦ by
      simp only [d, Nat.sub_add_cancel (Finset.mem_filter.mp hj).2]
  rw [hu_lp, hdk_lp, glfCoeff_sum_smul_genLaguerreFunLp, glfCoeff_sum_smul_genLaguerreFunLp]
  have hmem_iff : n - k ∈ s' ↔ n ∈ S := by
    simp only [s', Finset.mem_image, Finset.mem_filter]
    exact ⟨fun ⟨j, ⟨hjs, _⟩, hjk⟩ ↦ by rwa [show n = j by omega],
      fun hns ↦ ⟨n, ⟨hns, hkn⟩, rfl⟩⟩
  by_cases hns : n ∈ S
  · rw [ite_eq_left (hmem_iff.mpr hns), ite_eq_left hns]
    simp only [d, Nat.sub_add_cancel hkn]; ring
  · rw [ite_eq_right (mt hmem_iff.mp hns), ite_eq_right hns, mul_zero]

/-- Unconditional local Riemann–Liouville integrability and smoothness for finite negative-index
GLF combinations. -/
theorem locallyTemperedSmoothLeft_of_glfSubspace {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam)
    (m : ℕ) (s : Finset ℕ) (c : ℕ → ℝ) :
    LocallyTemperedSmoothLeft ν lam m (fun x ↦ ∑ n ∈ s, c n * genLaguerreFun (-ν) lam n x) := by
  rw [locallyTemperedSmoothLeft_iff]
  intro k _ x hx
  set ord : ℕ := ⌊ν + (k : ℝ)⌋₊ + 1
  let g : ℕ → ℝ → ℝ := fun n t ↦ c n * (Real.exp (lam * t) * genLaguerreFun (-ν) lam n t)
  have hall : ∀ᶠ y in 𝓝 x, ∀ n ∈ s,
      RiemannLiouvilleIntegrable ((ord : ℝ) - (ν + (k : ℝ))) 0 (g n) y :=
    (Filter.eventually_all_finset s).mpr fun n _ ↦
      (rl_integrable_and_contDiffAt_laguerre hν hlam k n hx).1.mono fun _ hy ↦ hy.smul (c n)
  have hmul_sum : (fun t ↦ Real.exp (lam * t) * ∑ n ∈ s, c n * genLaguerreFun (-ν) lam n t) =
      fun t ↦ ∑ n ∈ s, g n t := _root_.funext fun t ↦ by
    simp only [g, Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by ring
  refine ⟨hall.mono fun y hy ↦ hmul_sum ▸ riemannLiouvilleIntegrable_finset_sum s hy, ?_⟩
  have hev : riemannLiouvilleIntegral ((ord : ℝ) - (ν + (k : ℝ))) 0
      (fun t ↦ Real.exp (lam * t) * ∑ n ∈ s, c n * genLaguerreFun (-ν) lam n t) =ᶠ[𝓝 x]
      fun y ↦ ∑ n ∈ s, c n • riemannLiouvilleIntegral ((ord : ℝ) - (ν + (k : ℝ))) 0
        (fun t ↦ Real.exp (lam * t) * genLaguerreFun (-ν) lam n t) y := by
    filter_upwards [hall] with y hy
    rw [riemannLiouvilleIntegral_congr (fun t _ ↦ congrFun hmul_sum t),
      riemannLiouvilleIntegral_finset_sum s hy]
    exact Finset.sum_congr rfl fun n _ ↦ riemannLiouvilleIntegral_const_smul _ 0 (c n) _ y
  exact (ContDiffAt.sum fun n _ ↦ (rl_integrable_and_contDiffAt_laguerre
    hν hlam k n hx).2.const_smul (c n)).congr_of_eventuallyEq hev

private lemma norm_iteratedDeriv_temperedPrimitiveLeft_le {ν lam : ℝ} (_hν : 0 < ν) (hlam : 0 < lam)
    {m : ℕ} {u : ℝ → ℝ} (hu : MemANuLam ν lam m u) (hsmooth : LocallyTemperedSmoothLeft ν lam m u)
    (hzero : ∀ r < ⌊ν⌋₊ + 1,
      Tendsto (iteratedDeriv r (temperedPrimitiveLeft ν lam u)) (𝓝[>] 0) (𝓝 0)) :
    ∀ q : ℕ, 1 ≤ q → q ≤ ⌊ν⌋₊ + 1 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x > 0,
        |iteratedDeriv (⌊ν⌋₊ + 1 - q) (temperedPrimitiveLeft ν lam u) x| ≤
          C * (1 + x) ^ q * Real.exp (lam * x) := by
  set K : ℕ := ⌊ν⌋₊ + 1
  set H : ℝ → ℝ := temperedPrimitiveLeft ν lam u
  have hH_cd : ∀ x > 0, ContDiffAt ℝ K H x := fun x hx ↦ by
    simpa only [Nat.cast_zero, add_zero, H, temperedPrimitiveLeft_def, K, Nat.cast_add,
      Nat.cast_one] using (locallyTemperedSmoothLeft_iff.mp hsmooth 0 (Nat.zero_le m) x hx).2
  have hH_on : ContDiffOn ℝ K H (Ioi 0) := fun x hx ↦ (hH_cd x hx).contDiffWithinAt
  have hH_cont : ∀ r ≤ K, ContinuousOn (iteratedDeriv r H) (Ioi 0) := fun r hr ↦
    (hH_on.continuousOn_iteratedDerivWithin (by exact_mod_cast hr)
      isOpen_Ioi.uniqueDiffOn).congr fun x hx ↦ (iteratedDerivWithin_of_isOpen isOpen_Ioi hx).symm
  have hH_deriv : ∀ r < K, ∀ t > 0, HasDerivAt (iteratedDeriv r H) (iteratedDeriv (r + 1) H t) t :=
    fun r hr t ht ↦ by
      rw [iteratedDeriv_succ]
      exact (differentiableAt_iteratedDeriv_of_contDiffAt
        ((hH_cd t ht).of_le (by exact_mod_cast (by omega : r + 1 ≤ K)))).hasDerivAt
  have h_a_lim : ∀ x > 0, Tendsto (fun n : ℕ ↦ x / ((n : ℝ) + 2)) atTop (𝓝[>] 0) := fun x hx ↦ by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, .of_forall fun n ↦ div_pos hx (by positivity)⟩
    simpa only [div_eq_mul_inv, Function.comp_apply, mul_zero] using
      (tendsto_const_nhds (x := x)).mul (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
  intro q
  induction q with
  | zero => intro h; omega
  | succ q ih =>
    intro _ hqK
    rcases Nat.eq_zero_or_pos q with rfl | hq_pos
    · set g : ℝ → ℝ := fun t ↦ temperedDerivLeft (⌊ν + (0 : ℝ)⌋₊ + 1) (ν + (0 : ℝ)) lam 0 u t
      have hg_mem : MemLp g 2 (laguerreWeight 0) := by
        simpa only [Nat.cast_zero] using hu.memDeriv 0 (Nat.zero_le m)
      have hg_sq : IntegrableOn (fun t : ℝ ↦ g t ^ 2) (Ioi 0) := by
        have hm := (memLp_two_iff_integrable_sq_norm hg_mem.aestronglyMeasurable).mp hg_mem
        rw [laguerreWeight_eq_Ioi_withDensity,
          integrable_withDensity_iff (measurable_laguerreWeightDensity 0).ennreal_ofReal
            (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hm
        refine IntegrableOn.congr_fun ⟨hm.1, hm.2⟩ (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
        rw [ENNReal.toReal_ofReal (laguerreWeightDensity_nonneg _ t), laguerreWeightDensity_apply,
          ite_eq_left ht, Real.rpow_zero, mul_one, Real.norm_eq_abs, sq_abs]
      have hg_eq : ∀ t : ℝ, iteratedDeriv K H t = Real.exp (lam * t) * g t := fun t ↦ by
        have h1 : g t = Real.exp (-(lam * t)) * iteratedDeriv K H t := by
          simp only [g, temperedDerivLeft_def, smul_eq_mul, riemannLiouvilleDerivOrder_def,
            add_zero, K, H, temperedPrimitiveLeft_def]
        rw [h1, ← mul_assoc, ← Real.exp_add, show lam * t + -(lam * t) = 0 by ring,
          Real.exp_zero, one_mul]
      set M : ℝ := ∫ t in Ioi (0 : ℝ), g t ^ 2
      have hM_nn : 0 ≤ M := setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ sq_nonneg _
      refine ⟨M / 2 + 1 / 2, by positivity, fun x hx ↦ ?_⟩
      have h_bnd : ∀ n : ℕ, |iteratedDeriv (K - 1) H x -
          iteratedDeriv (K - 1) H (x / ((n : ℝ) + 2))| ≤
          (M / 2 + 1 / 2) * (1 + x) ^ 1 * Real.exp (lam * x) := fun n ↦ by
        set a : ℝ := x / ((n : ℝ) + 2)
        have ha : 0 < a := div_pos hx (by positivity)
        have ha_x : a < x := div_lt_self hx (by linarith [Nat.cast_nonneg (α := ℝ) n])
        have hint_ax : IntervalIntegrable (iteratedDeriv K H) volume a x :=
          ((hH_cont K le_rfl).mono (by
            rw [Set.uIcc_of_le ha_x.le]; exact fun _ ht ↦ ha.trans_le ht.1)).intervalIntegrable
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := x)
          (fun t ht ↦ by
            have ht0 : 0 < t := lt_of_lt_of_le ha (Set.uIcc_of_le ha_x.le ▸ ht).1
            have hd := hH_deriv (K - 1) (by omega) t ht0
            rwa [show K - 1 + 1 = K by omega] at hd) hint_ax
        have hdom_ioc : IntegrableOn (fun t ↦ Real.exp (lam * x) * (g t ^ 2 / 2 + 1 / 2))
            (Set.Ioc a x) :=
          ((hg_sq.mono_set (show Set.Ioc a x ⊆ Ioi 0 from
              fun _ ht ↦ ha.trans ht.1)).div_const 2 |>.add
            (integrableOn_const (C := (1 / 2 : ℝ)) (hs := measure_Ioc_lt_top.ne))).const_mul _
        have hle_int : |∫ t in a..x, iteratedDeriv K H t| ≤
            ∫ t in Set.Ioc a x, Real.exp (lam * x) * (g t ^ 2 / 2 + 1 / 2) := by
          refine (intervalIntegral.abs_integral_le_integral_abs ha_x.le).trans ?_
          rw [intervalIntegral.integral_of_le ha_x.le]
          refine setIntegral_mono_on
            (by simpa [uIoc_of_le ha_x.le] using hint_ax.abs.def')
            hdom_ioc measurableSet_Ioc fun t ht ↦ ?_
          have hsq : |g t| ≤ g t ^ 2 / 2 + 1 / 2 := by
            nlinarith [sq_nonneg (|g t| - 1), sq_abs (g t)]
          have hexp : Real.exp (lam * t) ≤ Real.exp (lam * x) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hlam.le)
          rw [hg_eq t, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul hexp hsq (abs_nonneg _) (Real.exp_pos _).le
        have h_eval : ∫ t in Set.Ioc a x, Real.exp (lam * x) * (g t ^ 2 / 2 + 1 / 2) =
            Real.exp (lam * x) * ((∫ t in Set.Ioc a x, g t ^ 2) / 2 + (x - a) / 2) := by
          have hg_ioc : IntegrableOn (fun t ↦ g t ^ 2 / 2) (Set.Ioc a x) :=
            (hg_sq.mono_set (show Set.Ioc a x ⊆ Ioi 0 from
              fun _ ht ↦ ha.trans ht.1)).div_const 2
          have hc_ioc : IntegrableOn (fun _ : ℝ ↦ (1 / 2 : ℝ)) (Set.Ioc a x) :=
            integrableOn_const (hs := measure_Ioc_lt_top.ne)
          rw [integral_const_mul, integral_add hg_ioc hc_ioc, integral_div,
            setIntegral_const, Measure.real_def, Real.volume_Ioc,
            ENNReal.toReal_ofReal (sub_pos.mpr ha_x).le, smul_eq_mul]; ring
        have hM_le : ∫ t in Set.Ioc a x, g t ^ 2 ≤ M :=
          setIntegral_mono_set hg_sq (.of_forall fun _ ↦ sq_nonneg _)
            (show Set.Ioc a x ⊆ Ioi 0 from fun _ ht ↦ ha.trans ht.1).eventuallySubset
        rw [← hftc]
        refine hle_int.trans (h_eval.le.trans ?_)
        have hmid : (∫ t in Set.Ioc a x, g t ^ 2) / 2 + (x - a) / 2 ≤
            (M / 2 + 1 / 2) * (1 + x) := by nlinarith
        calc Real.exp (lam * x) * ((∫ t in Set.Ioc a x, g t ^ 2) / 2 + (x - a) / 2)
            ≤ Real.exp (lam * x) * ((M / 2 + 1 / 2) * (1 + x)) :=
              mul_le_mul_of_nonneg_left hmid (Real.exp_pos _).le
          _ = (M / 2 + 1 / 2) * (1 + x) ^ 1 * Real.exp (lam * x) := by ring
      have hlim : Tendsto (fun n : ℕ ↦ |iteratedDeriv (K - 1) H x -
          iteratedDeriv (K - 1) H (x / ((n : ℝ) + 2))|) atTop (𝓝 |iteratedDeriv (K - 1) H x|) := by
        simpa only [sub_zero, Function.comp_def] using
          (tendsto_const_nhds.sub ((hzero (K - 1) (by omega)).comp (h_a_lim x hx))).abs
      exact le_of_tendsto hlim (.of_forall h_bnd)
    · obtain ⟨C, hC_nn, hC_bd⟩ := ih hq_pos (by omega)
      set p : ℕ := K - (q + 1)
      have hp1_eq : p + 1 = K - q := by omega
      refine ⟨C, hC_nn, fun x hx ↦ ?_⟩
      have h_bnd : ∀ n : ℕ, |iteratedDeriv p H x - iteratedDeriv p H (x / ((n : ℝ) + 2))| ≤
          C * (1 + x) ^ (q + 1) * Real.exp (lam * x) := fun n ↦ by
        set a : ℝ := x / ((n : ℝ) + 2)
        have ha : 0 < a := div_pos hx (by positivity)
        have ha_x : a < x := div_lt_self hx (by linarith [Nat.cast_nonneg (α := ℝ) n])
        have hint_ax : IntervalIntegrable (iteratedDeriv (p + 1) H) volume a x :=
          ((hH_cont (p + 1) (by omega)).mono (by
            rw [Set.uIcc_of_le ha_x.le]; exact fun _ ht ↦ ha.trans_le ht.1)).intervalIntegrable
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := x)
          (fun t ht ↦ hH_deriv p (by omega) t (lt_of_lt_of_le ha (Set.uIcc_of_le ha_x.le ▸ ht).1))
          hint_ax
        have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := x)
          (f := iteratedDeriv (p + 1) H) (C := C * (1 + x) ^ q * Real.exp (lam * x))
          fun t ht ↦ by
            rw [uIoc_of_le ha_x.le] at ht
            have ht0 : 0 < t := ha.trans ht.1
            rw [Real.norm_eq_abs, hp1_eq]
            refine (hC_bd t ht0).trans ?_
            exact mul_le_mul (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) (by linarith [ht.2]) q) hC_nn)
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hlam.le))
              (Real.exp_pos _).le (by positivity)
        rw [hftc, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ha_x)] at hnorm
        refine hnorm.trans ?_
        have hxa : x - a ≤ 1 + x := by linarith
        calc C * (1 + x) ^ q * Real.exp (lam * x) * (x - a)
            ≤ C * (1 + x) ^ q * Real.exp (lam * x) * (1 + x) :=
              mul_le_mul_of_nonneg_left hxa (by positivity)
          _ = C * (1 + x) ^ (q + 1) * Real.exp (lam * x) := by rw [pow_succ]; ring
      have hlim : Tendsto (fun n : ℕ ↦ |iteratedDeriv p H x -
          iteratedDeriv p H (x / ((n : ℝ) + 2))|) atTop (𝓝 |iteratedDeriv p H x|) := by
        simpa only [sub_zero, Function.comp_def] using
          (tendsto_const_nhds.sub ((hzero p (by omega)).comp (h_a_lim x hx))).abs
      exact le_of_tendsto hlim (.of_forall h_bnd)

private lemma psi_contDiff {lam : ℝ} (k n : ℕ) :
    ContDiff ℝ ⊤ (fun t : ℝ ↦ (2 * lam * t) ^ k * Real.exp (-(2 * lam * t)) *
      (Polynomial.genLaguerre ℝ (k : ℝ) (n - k)).eval (2 * lam * t)) := by
  have hpoly : ContDiff ℝ ⊤ (fun t : ℝ ↦
      (Polynomial.genLaguerre ℝ (k : ℝ) (n - k)).eval (2 * lam * t)) := by
    simp_rw [Polynomial.eval_eq_sum_range]; fun_prop
  exact ((((contDiff_const : ContDiff ℝ ⊤ fun _ : ℝ ↦ 2 * lam).mul contDiff_id).pow k).mul
    (Real.contDiff_exp.comp
      ((contDiff_const : ContDiff ℝ ⊤ fun _ : ℝ ↦ 2 * lam).mul contDiff_id).neg)).mul hpoly

private lemma psi_iteratedDeriv_le {lam : ℝ} (hlam : 0 < lam) {k n : ℕ} (_hkn : k ≤ n)
    {r : ℕ} (hrk : r ≤ k) {x : ℝ} (hx : 0 < x) :
    let ψ : ℝ → ℝ := fun t ↦ (2 * lam * t) ^ k * Real.exp (-(2 * lam * t)) *
      (Polynomial.genLaguerre ℝ (k : ℝ) (n - k)).eval (2 * lam * t)
    iteratedDeriv r ψ x =
      ((2 * lam) ^ k * ((Nat.factorial (n - k + r) : ℝ) / (Nat.factorial (n - k) : ℝ))) *
        x ^ (k - r) * Real.exp (-(2 * lam * x)) *
          (Polynomial.genLaguerre ℝ ((k - r : ℕ) : ℝ) (n - k + r)).eval (2 * lam * x) := by
  intro ψ
  have h2lam : 0 < 2 * lam := by positivity
  let φ₀ : ℝ → ℝ := fun y ↦ y ^ (k : ℝ) * Real.exp (-y) *
    (Polynomial.genLaguerre ℝ (k : ℝ) (n - k)).eval y
  have hev : ψ =ᶠ[𝓝 x] fun t : ℝ ↦ φ₀ (2 * lam * t) := by
    filter_upwards [Ioi_mem_nhds hx] with t _
    dsimp only [ψ, φ₀]; rw [Real.rpow_natCast]
  rw [hev.iteratedDeriv_eq r, iteratedDeriv_comp_mul_left r (2 * lam) φ₀ x, smul_eq_mul,
    Polynomial.iteratedDeriv_rpow_mul_exp_neg_mul_genLaguerre r (n - k) (k : ℝ) (mul_pos h2lam hx),
    ← Nat.cast_sub hrk, Real.rpow_natCast,
    show (2 * lam * x) ^ (k - r) = (2 * lam) ^ (k - r) * x ^ (k - r) by rw [mul_pow]]
  have hpow : (2 * lam) ^ r * (2 * lam) ^ (k - r) = (2 * lam) ^ k := by
    rw [← pow_add, Nat.add_sub_cancel' hrk]
  calc (2 * lam) ^ r * (((n - k + r)! : ℝ) / ((n - k)! : ℝ) *
          ((2 * lam) ^ (k - r) * x ^ (k - r)) * Real.exp (-(2 * lam * x)) *
          (Polynomial.genLaguerre ℝ ↑(k - r) (n - k + r)).eval (2 * lam * x))
      = ((2 * lam) ^ r * (2 * lam) ^ (k - r)) * (((n - k + r)! : ℝ) / ((n - k)! : ℝ)) *
          x ^ (k - r) * Real.exp (-(2 * lam * x)) *
          (Polynomial.genLaguerre ℝ ↑(k - r) (n - k + r)).eval (2 * lam * x) := by ring
    _ = _ := by rw [hpow]

private lemma psi_iteratedDeriv_add {lam : ℝ} (hlam : 0 < lam) {k n : ℕ} (hkn : k ≤ n)
    (s : ℕ) {x : ℝ} (hx : 0 < x) :
    let ψ : ℝ → ℝ := fun t ↦ (2 * lam * t) ^ k * Real.exp (-(2 * lam * t)) *
      (Polynomial.genLaguerre ℝ (k : ℝ) (n - k)).eval (2 * lam * t)
    iteratedDeriv (k + s) ψ x =
      ((-1 : ℝ) ^ s * (2 * lam) ^ (k + s) * ((n ! : ℝ) / ((n - k)! : ℝ))) *
        Real.exp (-(2 * lam * x)) * (Polynomial.genLaguerre ℝ (s : ℝ) n).eval (2 * lam * x) := by
  intro ψ
  let phi : ℝ → ℝ := fun u ↦ Real.exp (-u) * (Polynomial.genLaguerre ℝ 0 n).eval u
  have hev : iteratedDeriv k ψ =ᶠ[𝓝 x] fun y : ℝ ↦
      ((2 * lam) ^ k * ((n ! : ℝ) / ((n - k)! : ℝ))) * phi (2 * lam * y) := by
    filter_upwards [Ioi_mem_nhds hx] with y (hy : 0 < y)
    have h1 := psi_iteratedDeriv_le hlam hkn le_rfl hy
    simp only [Nat.sub_self, Nat.cast_zero, pow_zero, mul_one, Nat.sub_add_cancel hkn] at h1
    exact h1.trans (by dsimp only [phi]; ring)
  rw [add_comm k s, iteratedDeriv_eq_iterate, Function.iterate_add_apply,
    ← iteratedDeriv_eq_iterate, ← iteratedDeriv_eq_iterate, hev.iteratedDeriv_eq s,
    iteratedDeriv_const_mul_field, iteratedDeriv_comp_mul_left s (2 * lam) phi x, smul_eq_mul]
  have hexp := Polynomial.iteratedDeriv_exp_neg_mul_genLaguerre s 0 n (2 * lam * x)
  have hsign : (-1 : ℝ) ^ s * (-1 : ℝ) ^ s = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hid := congrArg ((-1 : ℝ) ^ s * ·) hexp
  rw [← mul_assoc, hsign, one_mul, zero_add] at hid
  dsimp only [phi] at hid ⊢
  rw [hid, pow_add]; ring

private lemma integrableOn_exp_neg_mul_rpow_poly {lam : ℝ} (hlam : 0 < lam) (q : ℕ) (Q : ℝ[X]) :
    IntegrableOn (fun x : ℝ ↦ (1 + x) ^ q * Real.exp (-lam * x) * |Q.eval (2 * lam * x)|)
      (Ioi 0) := by
  let P : ℝ[X] := (1 + Polynomial.C (2 * lam)⁻¹ * Polynomial.X) ^ q * Q
  let P₂ : ℝ[X] := P.comp (Polynomial.C 2 * Polynomial.X)
  have hlam2 : 0 < lam / 2 := half_pos hlam
  have hA : MemLp (fun x : ℝ ↦ x ^ (0 : ℝ) * Real.exp (-(lam / 2) * x) * (1 : ℝ[X]).eval
      (2 * (lam / 2) * x)) 2 (volume.restrict (Ioi 0)) :=
    memLp_rpow_mul_exp_neg_mul_poly le_rfl hlam2 1
  have hB : MemLp (fun x : ℝ ↦ x ^ (0 : ℝ) * Real.exp (-(lam / 2) * x) * P₂.eval
      (2 * (lam / 2) * x)) 2 (volume.restrict (Ioi 0)) :=
    memLp_rpow_mul_exp_neg_mul_poly le_rfl hlam2 P₂
  refine IntegrableOn.congr_fun_ae (hA.integrable_mul hB).norm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  have hP₂ : P₂.eval (2 * (lam / 2) * x) = (1 + x) ^ q * Q.eval (2 * lam * x) := by
    dsimp only [P₂, P]
    simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X,
      show (2 : ℝ) * (2 * (lam / 2) * x) = 2 * lam * x by ring,
      show (2 * lam)⁻¹ * (2 * lam * x) = x by field_simp [hlam.ne']]
  dsimp only [Pi.mul_apply]
  rw [Real.norm_eq_abs, Real.rpow_zero, one_mul, Polynomial.eval_one, mul_one, hP₂, abs_mul,
    abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (pow_nonneg (by linarith : 0 ≤ 1 + x) q)]
  have hexp : Real.exp (-(lam / 2) * x) * Real.exp (-(lam / 2) * x) = Real.exp (-lam * x) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (-(lam / 2) * x) * (Real.exp (-(lam / 2) * x) *
          ((1 + x) ^ q * |Q.eval (2 * lam * x)|))
      = (1 + x) ^ q * (Real.exp (-(lam / 2) * x) * Real.exp (-(lam / 2) * x)) *
          |Q.eval (2 * lam * x)| := by ring
    _ = (1 + x) ^ q * Real.exp (-lam * x) * |Q.eval (2 * lam * x)| := by rw [hexp]

private lemma integrableOn_iteratedDeriv_H_mul_psi_ge {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam)
    {k m n : ℕ} (_hkm : k ≤ m) (hkn : k ≤ n) {u : ℝ → ℝ} (hu : MemANuLam ν lam m u)
    {j r : ℕ} (hjm : j ≤ m) (hrk : r ≤ k) (hjkr : j ≤ k - r) :
    let H : ℝ → ℝ := temperedPrimitiveLeft ν lam u
    let ψ : ℝ → ℝ := fun t ↦ (2 * lam * t) ^ k * Real.exp (-(2 * lam * t)) *
      (Polynomial.genLaguerre ℝ (k : ℝ) (n - k)).eval (2 * lam * t)
    IntegrableOn (fun x ↦ iteratedDeriv (⌊ν⌋₊ + 1 + j) H x * iteratedDeriv r ψ x) (Ioi 0) := by
  intro H ψ
  set K : ℕ := ⌊ν⌋₊ + 1
  let g : ℝ → ℝ := fun x ↦ temperedDerivLeft (⌊ν + (j : ℝ)⌋₊ + 1) (ν + (j : ℝ)) lam 0 u x
  have hg_mem : MemLp g 2 (laguerreWeight (j : ℝ)) := hu.memDeriv j hjm
  let A : ℝ → ℝ := fun x ↦ g x * x ^ ((j : ℝ) / 2)
  let Q : ℝ[X] := Polynomial.genLaguerre ℝ ((k - r : ℕ) : ℝ) (n - k + r)
  let B : ℝ → ℝ := fun x ↦ x ^ ((k - r : ℕ) - (j : ℝ) / 2) * Real.exp (-lam * x) *
    Q.eval (2 * lam * x)
  have hA_ae : g =ᵐ[volume.restrict (Ioi 0)] hg_mem.aestronglyMeasurable.mk g :=
    (ae_restrict_Ioi_iff_ae_laguerreWeight (j : ℝ)).mpr hg_mem.aestronglyMeasurable.ae_eq_mk
  have hA_meas : AEStronglyMeasurable A (volume.restrict (Ioi 0)) :=
    (hg_mem.aestronglyMeasurable.stronglyMeasurable_mk.aestronglyMeasurable.congr hA_ae.symm).mul
      (measurable_id.pow_const _).aestronglyMeasurable
  have hA_sq : IntegrableOn (fun x : ℝ ↦ ‖A x‖ ^ 2) (Ioi 0) := by
    have hm := (memLp_two_iff_integrable_sq_norm hg_mem.aestronglyMeasurable).mp hg_mem
    rw [laguerreWeight_eq_Ioi_withDensity,
      integrable_withDensity_iff (measurable_laguerreWeightDensity (j : ℝ)).ennreal_ofReal
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hm
    refine IntegrableOn.congr_fun ⟨hm.1, hm.2⟩ (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
    dsimp only [A]
    rw [ENNReal.toReal_ofReal (laguerreWeightDensity_nonneg _ x), laguerreWeightDensity_apply,
      ite_eq_left hx, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow,
      ← Real.rpow_natCast (x ^ ((j : ℝ) / 2)) 2, ← Real.rpow_mul hx.le,
      show (j : ℝ) / 2 * ((2 : ℕ) : ℝ) = (j : ℝ) by push_cast; ring]
  have hA : MemLp A 2 (volume.restrict (Ioi 0)) :=
    (memLp_two_iff_integrable_sq_norm hA_meas).mpr hA_sq
  have hB : MemLp B 2 (volume.restrict (Ioi 0)) :=
    memLp_rpow_mul_exp_neg_mul_poly (by
      have : (j : ℝ) ≤ ((k - r : ℕ) : ℝ) := by exact_mod_cast hjkr
      linarith [Nat.cast_nonneg (α := ℝ) j]) hlam Q
  set c_r : ℝ := (2 * lam) ^ k * ((Nat.factorial (n - k + r) : ℝ) / (Nat.factorial (n - k) : ℝ))
  refine IntegrableOn.congr_fun ((hA.integrable_mul hB).const_mul c_r) ?_ measurableSet_Ioi
  intro x (hx : 0 < x)
  have h_eq_deriv : iteratedDeriv (K + j) H x = Real.exp (lam * x) * g x := by
    have h1 : g x = Real.exp (-(lam * x)) * iteratedDeriv (K + j) H x := by
      simp only [g, temperedDerivLeft_def, smul_eq_mul, riemannLiouvilleDerivOrder_def]
      rw [floor_add_nat_sub_eq hν.le j, Nat.floor_add_natCast hν.le,
        show ⌊ν⌋₊ + j + 1 = K + j by omega,
        show riemannLiouvilleIntegral (((⌊ν⌋₊ + 1 : ℕ) : ℝ) - ν) 0
          (fun t ↦ Real.exp (lam * t) * u t) = H from (temperedPrimitiveLeft_def ν lam u).symm]
    rw [h1, ← mul_assoc, ← Real.exp_add, show lam * x + -(lam * x) = 0 by ring,
      Real.exp_zero, one_mul]
  have hxpow : x ^ ((j : ℝ) / 2) * x ^ (((k - r : ℕ) : ℝ) - (j : ℝ) / 2) = x ^ (k - r) := by
    rw [← Real.rpow_add hx, add_sub_cancel, Real.rpow_natCast]
  have hexp2 : Real.exp (lam * x) * Real.exp (-(2 * lam * x)) = Real.exp (-lam * x) := by
    rw [← Real.exp_add, show lam * x + -(2 * lam * x) = -lam * x by ring]
  dsimp only
  rw [h_eq_deriv, psi_iteratedDeriv_le hlam hkn hrk hx]
  dsimp only [A, B, Q, c_r]
  calc c_r * (g x * x ^ ((j : ℝ) / 2) *
        (x ^ (((k - r : ℕ) : ℝ) - (j : ℝ) / 2) * Real.exp (-lam * x) *
          (Polynomial.genLaguerre ℝ ↑(k - r) (n - k + r)).eval (2 * lam * x)))
      = c_r * g x * (x ^ ((j : ℝ) / 2) * x ^ (((k - r : ℕ) : ℝ) - (j : ℝ) / 2)) *
          Real.exp (-lam * x) *
          (Polynomial.genLaguerre ℝ ↑(k - r) (n - k + r)).eval (2 * lam * x) := by ring
    _ = Real.exp (lam * x) * g x * (c_r * x ^ (k - r) * Real.exp (-(2 * lam * x)) *
          (Polynomial.genLaguerre ℝ ↑(k - r) (n - k + r)).eval (2 * lam * x)) := by
        rw [hxpow, ← hexp2]; ring

/-- **Direct Derivation of the Left-Sided GLF Spectral Differentiation Identity**:
for $\nu > 0$, $\lambda > 0$, $k \le m$, $k \le n$, $u \in A_{\nu, \lambda}^m(\mathbb{R}^+)$
satisfying `LocallyTemperedSmoothLeft ν lam m u` and origin-vanishing of `iteratedDeriv r
(temperedPrimitiveLeft ν lam u)` for $r < \lfloor \nu \rfloor_+ + 1$, the $k$-th GLF coefficient
of ${}_0\mathrm{D}_x^{\nu + k, \lambda} u$ satisfies
$\widehat{({}_0\mathrm{D}_x^{\nu + k, \lambda} u)}_{n - k} =
(-2\lambda)^k h_n^{\nu, \nu} \hat{u}_n$. -/
theorem glfCoeff_temperedDerivLeft_eq {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam)
    {k m : ℕ} (hkm : k ≤ m) {n : ℕ} (hkn : k ≤ n) {u : ℝ → ℝ}
    (hu : MemANuLam ν lam m u) (hsmooth : LocallyTemperedSmoothLeft ν lam m u)
    (hzero : ∀ r < ⌊ν⌋₊ + 1,
      Tendsto (iteratedDeriv r (temperedPrimitiveLeft ν lam u)) (𝓝[>] 0) (𝓝 0)) :
    glfCoeff ℝ (k : ℝ) hlam
        ((hu.memDeriv k hkm).toLp
          (fun x ↦ temperedDerivLeft (⌊ν + (k : ℝ)⌋₊ + 1) (ν + (k : ℝ)) lam 0 u x)) (n - k) =
      (-2 * lam) ^ k * hnab ν ν n * glfCoeff ℝ (-ν) hlam (hu.memBase.toLp u) n := by
  set K : ℕ := ⌊ν⌋₊ + 1
  set σ : ℝ := (K : ℝ) - ν
  have hk_pos : 1 ≤ K := Nat.succ_pos _
  have hσ_pos : 0 < σ := sub_pos.mpr (by exact_mod_cast Nat.lt_floor_add_one ν)
  have h2lam : 0 < 2 * lam := by positivity
  set H : ℝ → ℝ := temperedPrimitiveLeft ν lam u
  let ψ : ℝ → ℝ := fun t ↦ (2 * lam * t) ^ k * Real.exp (-(2 * lam * t)) *
    (Polynomial.genLaguerre ℝ (k : ℝ) (n - k)).eval (2 * lam * t)
  have hψ_cd : ContDiff ℝ ⊤ ψ := psi_contDiff k n
  have hH_cd_k : ∀ x > 0, ContDiffAt ℝ (K + k : ℕ) H x := fun x hx ↦ by
    have h1 := (locallyTemperedSmoothLeft_iff.mp hsmooth k hkm x hx).2
    have hord : ((⌊ν + (k : ℝ)⌋₊ : ℕ∞ω) + 1) = ((K + k : ℕ) : ℕ∞ω) := by
      rw [Nat.floor_add_natCast hν.le]; dsimp [K]; norm_cast; omega
    have hH_def : riemannLiouvilleIntegral (((⌊ν⌋₊ + 1 : ℕ) : ℝ) - ν) 0
        (fun t ↦ Real.exp (lam * t) * u t) = H := (temperedPrimitiveLeft_def ν lam u).symm
    rw [floor_add_nat_sub_eq hν.le k, hord, hH_def] at h1
    exact h1
  have hH_on : ContDiffOn ℝ K H (Ioi 0) := fun x hx ↦
    ((hH_cd_k x hx).of_le (by exact_mod_cast Nat.le_add_right K k)).contDiffWithinAt
  have hH_cont : ∀ p ≤ K, ContinuousOn (iteratedDeriv p H) (Ioi 0) := fun p hp ↦
    (hH_on.continuousOn_iteratedDerivWithin (by exact_mod_cast hp)
      isOpen_Ioi.uniqueDiffOn).congr fun x hx ↦ (iteratedDerivWithin_of_isOpen isOpen_Ioi hx).symm
  have h_bd := norm_iteratedDeriv_temperedPrimitiveLeft_le hν hlam hu hsmooth hzero
  have h_int_lt : ∀ p < K, ∀ s : ℕ,
      IntegrableOn (fun x ↦ iteratedDeriv p H x * iteratedDeriv (k + s) ψ x) (Ioi 0) := by
    intro p hp s
    obtain ⟨C, hC_nn, hC_bd⟩ := h_bd (K - p) (by omega) (by omega)
    rw [show K - (K - p) = p by omega] at hC_bd
    let C_s : ℝ := (-1 : ℝ) ^ s * (2 * lam) ^ (k + s) * ((n ! : ℝ) / ((n - k)! : ℝ))
    have hdom := (integrableOn_exp_neg_mul_rpow_poly hlam (K - p)
      (Polynomial.genLaguerre ℝ (s : ℝ) n)).const_mul (C * |C_s|)
    have hm_H : AEStronglyMeasurable (iteratedDeriv p H) (volume.restrict (Ioi 0)) :=
      (hH_cont p hp.le).aestronglyMeasurable measurableSet_Ioi
    have hm_ψ : AEStronglyMeasurable (iteratedDeriv (k + s) ψ) (volume.restrict (Ioi 0)) :=
      (hψ_cd.continuous_iteratedDeriv (k + s) (by simp)).aestronglyMeasurable
    refine hdom.mono' (hm_H.mul hm_ψ) ((ae_restrict_iff' measurableSet_Ioi).mpr
      (.of_forall fun x (hx : 0 < x) ↦ ?_))
    rw [Real.norm_eq_abs, abs_mul, psi_iteratedDeriv_add hlam hkn s hx]
    have hψ_abs : |C_s * Real.exp (-(2 * lam * x)) *
          (Polynomial.genLaguerre ℝ (s : ℝ) n).eval (2 * lam * x)| =
        |C_s| * Real.exp (-(2 * lam * x)) *
          |(Polynomial.genLaguerre ℝ (s : ℝ) n).eval (2 * lam * x)| := by
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    rw [show ((-1 : ℝ) ^ s * (2 * lam) ^ (k + s) * ((n ! : ℝ) / ((n - k)! : ℝ))) = C_s from rfl,
      hψ_abs]
    have hexp_eq : Real.exp (lam * x) * Real.exp (-(2 * lam * x)) = Real.exp (-lam * x) := by
      rw [← Real.exp_add]; congr 1; ring
    calc |iteratedDeriv p H x| * (|C_s| * Real.exp (-(2 * lam * x)) *
            |(Polynomial.genLaguerre ℝ (s : ℝ) n).eval (2 * lam * x)|)
        ≤ (C * (1 + x) ^ (K - p) * Real.exp (lam * x)) * (|C_s| * Real.exp (-(2 * lam * x)) *
            |(Polynomial.genLaguerre ℝ (s : ℝ) n).eval (2 * lam * x)|) :=
          mul_le_mul_of_nonneg_right (hC_bd x hx) (by positivity)
      _ = C * |C_s| * ((1 + x) ^ (K - p) * Real.exp (-lam * x) *
            |(Polynomial.genLaguerre ℝ (s : ℝ) n).eval (2 * lam * x)|) := by
          rw [← hexp_eq]; ring
  have hstep : ∀ d ≤ K + k,
      ∫ x in Ioi (0 : ℝ), iteratedDeriv (K + k) H x * ψ x =
        (-1 : ℝ) ^ d *
          ∫ x in Ioi (0 : ℝ), iteratedDeriv (K + k - d) H x * iteratedDeriv d ψ x := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd1
      have ih_eq := ih (Nat.le_of_succ_le hd1)
      set p : ℕ := K + k - (d + 1)
      have h_sub_eq : K + k - d = p + 1 := by omega
      have hp_int : IntegrableOn (fun x ↦ iteratedDeriv p H x * iteratedDeriv d ψ x) (Ioi 0) := by
        by_cases hpK : p < K
        · have hd_eq : d = k + (K - 1 - p) := by omega
          rw [hd_eq]; exact h_int_lt p hpK (K - 1 - p)
        · set j : ℕ := p - K
          have hp_eq : p = K + j := by omega
          rw [hp_eq]
          exact integrableOn_iteratedDeriv_H_mul_psi_ge hν hlam hkm hkn hu (by omega)
            (by omega) (by omega)
      have hp1_int : IntegrableOn (fun x ↦ iteratedDeriv (p + 1) H x * iteratedDeriv d ψ x)
          (Ioi 0) := by
        by_cases hp1K : p + 1 < K
        · have hd_eq : d = k + (K - 1 - p) := by omega
          rw [hd_eq]; exact h_int_lt (p + 1) hp1K (K - 1 - p)
        · set j : ℕ := p + 1 - K
          have hp1_eq : p + 1 = K + j := by omega
          rw [hp1_eq]
          exact integrableOn_iteratedDeriv_H_mul_psi_ge hν hlam hkm hkn hu (by omega)
            (by omega) (by omega)
      have hd1_int : IntegrableOn (fun x ↦ iteratedDeriv p H x * iteratedDeriv (d + 1) ψ x)
          (Ioi 0) := by
        by_cases hpK : p < K
        · have hd1_eq : d + 1 = k + (K - p) := by omega
          rw [hd1_eq]; exact h_int_lt p hpK (K - p)
        · set j : ℕ := p - K
          have hp_eq : p = K + j := by omega
          rw [hp_eq]
          exact integrableOn_iteratedDeriv_H_mul_psi_ge hν hlam hkm hkn hu (by omega)
            (by omega) (by omega)
      have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt
          (fun t ↦ iteratedDeriv p H t * iteratedDeriv d ψ t)
          (iteratedDeriv (p + 1) H x * iteratedDeriv d ψ x +
            iteratedDeriv p H x * iteratedDeriv (d + 1) ψ x) x := fun x (hx : 0 < x) ↦ by
        have hdH : HasDerivAt (iteratedDeriv p H) (iteratedDeriv (p + 1) H x) x := by
          rw [iteratedDeriv_succ]
          exact (differentiableAt_iteratedDeriv_of_contDiffAt
            ((hH_cd_k x hx).of_le (by exact_mod_cast (by omega : p + 1 ≤ K + k)))).hasDerivAt
        have hdψ : HasDerivAt (iteratedDeriv d ψ) (iteratedDeriv (d + 1) ψ x) x := by
          rw [iteratedDeriv_succ]
          exact (hψ_cd.differentiable_iteratedDeriv d (by simp)).differentiableAt.hasDerivAt
        exact hdH.mul hdψ
      have hlim0 : Tendsto (fun x ↦ iteratedDeriv p H x * iteratedDeriv d ψ x) (𝓝[>] 0) (𝓝 0) := by
        by_cases hpK : p < K
        · have hd_eq : d = k + (K - 1 - p) := by omega
          set s : ℕ := K - 1 - p
          let C_s : ℝ := (-1 : ℝ) ^ s * (2 * lam) ^ (k + s) * ((n ! : ℝ) / ((n - k)! : ℝ))
          let L_ψ : ℝ := C_s * (Polynomial.genLaguerre ℝ (s : ℝ) n).eval 0
          have hψ_lim : Tendsto (iteratedDeriv d ψ) (𝓝[>] 0) (𝓝 L_ψ) := by
            have hcont : Continuous (fun x : ℝ ↦ C_s * Real.exp (-(2 * lam * x)) *
                (Polynomial.genLaguerre ℝ (s : ℝ) n).eval (2 * lam * x)) :=
              (continuous_const.mul (Real.continuous_exp.comp
                (continuous_const.mul continuous_id).neg)).mul
                ((Polynomial.genLaguerre ℝ (s : ℝ) n).continuous.comp
                  (continuous_const.mul continuous_id))
            have h0 : C_s * Real.exp (-(2 * lam * 0)) *
                (Polynomial.genLaguerre ℝ (s : ℝ) n).eval (2 * lam * 0) = L_ψ := by
              simp [L_ψ]
            refine ((h0 ▸ (hcont.continuousAt (x := 0)).tendsto).mono_left
              nhdsWithin_le_nhds).congr' ?_
            filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
            rw [hd_eq, psi_iteratedDeriv_add hlam hkn s hx]
          simpa only [zero_mul] using (hzero p hpK).mul hψ_lim
        · set j : ℕ := p - K
          have hp_eq : p = K + j := by omega
          have hd_lt : d < k := by omega
          have h_inv_int : IntegrableOn
              (fun x ↦ x⁻¹ * (iteratedDeriv p H x * iteratedDeriv d ψ x)) (Set.Ioo 0 1) := by
            refine IntegrableOn.mono_set ?_ Set.Ioo_subset_Ioi_self
            let A : ℝ → ℝ := fun x ↦
              temperedDerivLeft (⌊ν + (j : ℝ)⌋₊ + 1) (ν + (j : ℝ)) lam 0 u x *
                x ^ ((j : ℝ) / 2)
            let Q : ℝ[X] := Polynomial.genLaguerre ℝ ((k - d : ℕ) : ℝ) (n - k + d)
            let B : ℝ → ℝ := fun x ↦ x ^ ((j : ℝ) - (j : ℝ) / 2) * Real.exp (-lam * x) *
              Q.eval (2 * lam * x)
            have hg_mem := hu.memDeriv j (by omega : j ≤ m)
            have hA_ae := (ae_restrict_Ioi_iff_ae_laguerreWeight (j : ℝ)).mpr
              hg_mem.aestronglyMeasurable.ae_eq_mk
            have hA_meas : AEStronglyMeasurable A (volume.restrict (Ioi 0)) :=
              (hg_mem.aestronglyMeasurable.stronglyMeasurable_mk.aestronglyMeasurable.congr
                hA_ae.symm).mul (measurable_id.pow_const _).aestronglyMeasurable
            have hA_sq : IntegrableOn (fun x : ℝ ↦ ‖A x‖ ^ 2) (Ioi 0) := by
              have hm := (memLp_two_iff_integrable_sq_norm hg_mem.aestronglyMeasurable).mp hg_mem
              rw [laguerreWeight_eq_Ioi_withDensity,
                integrable_withDensity_iff (measurable_laguerreWeightDensity (j : ℝ)).ennreal_ofReal
                  (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hm
              refine IntegrableOn.congr_fun ⟨hm.1, hm.2⟩
                (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
              dsimp only [A]
              rw [ENNReal.toReal_ofReal (laguerreWeightDensity_nonneg _ x),
                laguerreWeightDensity_apply, ite_eq_left hx, Real.norm_eq_abs, Real.norm_eq_abs,
                sq_abs, sq_abs, mul_pow, ← Real.rpow_natCast (x ^ ((j : ℝ) / 2)) 2,
                ← Real.rpow_mul hx.le,
                show (j : ℝ) / 2 * ((2 : ℕ) : ℝ) = (j : ℝ) by push_cast; ring]
            have hA : MemLp A 2 (volume.restrict (Ioi 0)) :=
              (memLp_two_iff_integrable_sq_norm hA_meas).mpr hA_sq
            have hB : MemLp B 2 (volume.restrict (Ioi 0)) :=
              memLp_rpow_mul_exp_neg_mul_poly (by linarith [Nat.cast_nonneg (α := ℝ) j]) hlam Q
            set c_d : ℝ := (2 * lam) ^ k *
              ((Nat.factorial (n - k + d) : ℝ) / (Nat.factorial (n - k) : ℝ))
            refine IntegrableOn.congr_fun ((hA.integrable_mul hB).const_mul c_d) ?_
              measurableSet_Ioi
            intro x (hx : 0 < x)
            have h_eq_deriv : iteratedDeriv p H x = Real.exp (lam * x) *
                temperedDerivLeft (⌊ν + (j : ℝ)⌋₊ + 1) (ν + (j : ℝ)) lam 0 u x := by
              have h1 : temperedDerivLeft (⌊ν + (j : ℝ)⌋₊ + 1) (ν + (j : ℝ)) lam 0 u x =
                  Real.exp (-(lam * x)) * iteratedDeriv p H x := by
                simp only [temperedDerivLeft_def, smul_eq_mul, riemannLiouvilleDerivOrder_def]
                rw [floor_add_nat_sub_eq hν.le j, Nat.floor_add_natCast hν.le,
                  show ⌊ν⌋₊ + j + 1 = p by omega,
                  show riemannLiouvilleIntegral (((⌊ν⌋₊ + 1 : ℕ) : ℝ) - ν) 0
                    (fun t ↦ Real.exp (lam * t) * u t) = H from
                    (temperedPrimitiveLeft_def ν lam u).symm]
              rw [h1, ← mul_assoc, ← Real.exp_add, show lam * x + -(lam * x) = 0 by ring,
                Real.exp_zero, one_mul]
            have hkd_eq : k - d = j + 1 := by omega
            have hxinv : x⁻¹ * x ^ (k - d) = x ^ j := by
              rw [hkd_eq, pow_succ', ← mul_assoc, inv_mul_cancel₀ hx.ne', one_mul]
            have hxpow : x ^ ((j : ℝ) / 2) * x ^ ((j : ℝ) - (j : ℝ) / 2) = x ^ j := by
              rw [← Real.rpow_add hx, add_sub_cancel, Real.rpow_natCast]
            have hexp2 : Real.exp (lam * x) * Real.exp (-(2 * lam * x)) = Real.exp (-lam * x) := by
              rw [← Real.exp_add, show lam * x + -(2 * lam * x) = -lam * x by ring]
            dsimp only
            rw [h_eq_deriv, psi_iteratedDeriv_le hlam hkn hd_lt.le hx]
            dsimp only [A, B, Q, c_d]
            calc c_d * (temperedDerivLeft (⌊ν + (j : ℝ)⌋₊ + 1) (ν + (j : ℝ)) lam 0 u x *
                  x ^ ((j : ℝ) / 2) * (x ^ ((j : ℝ) - (j : ℝ) / 2) * Real.exp (-lam * x) *
                    (Polynomial.genLaguerre ℝ ↑(k - d) (n - k + d)).eval (2 * lam * x)))
                = c_d * temperedDerivLeft (⌊ν + (j : ℝ)⌋₊ + 1) (ν + (j : ℝ)) lam 0 u x *
                    (x ^ ((j : ℝ) / 2) * x ^ ((j : ℝ) - (j : ℝ) / 2)) * Real.exp (-lam * x) *
                    (Polynomial.genLaguerre ℝ ↑(k - d) (n - k + d)).eval (2 * lam * x) := by ring
              _ = x⁻¹ * (Real.exp (lam * x) *
                    temperedDerivLeft (⌊ν + (j : ℝ)⌋₊ + 1) (ν + (j : ℝ)) lam 0 u x *
                    (c_d * x ^ (k - d) * Real.exp (-(2 * lam * x)) *
                      (Polynomial.genLaguerre ℝ ↑(k - d) (n - k + d)).eval (2 * lam * x))) := by
                  rw [hxpow, ← hxinv, ← hexp2]; ring
          exact tendsto_nhdsWithin_zero_of_integrableOn_inv_mul hderiv
            ((hp1_int.add hd1_int).mono_set Set.Ioo_subset_Ioi_self) h_inv_int
      have hint_zero := integral_Ioi_deriv_eq_zero hderiv hp_int (hp1_int.add hd1_int) hlim0
      rw [integral_add hp1_int hd1_int] at hint_zero
      have h_eq : ∫ x in Ioi (0 : ℝ), iteratedDeriv (p + 1) H x * iteratedDeriv d ψ x =
          -(∫ x in Ioi (0 : ℝ), iteratedDeriv p H x * iteratedDeriv (d + 1) ψ x) := by
        linarith
      rw [ih_eq, h_sub_eq, h_eq, pow_succ]; ring
  have hibp : ∫ x in Ioi (0 : ℝ), iteratedDeriv (K + k) H x * ψ x =
      (-1 : ℝ) ^ (K + k) * ∫ x in Ioi (0 : ℝ), H x * iteratedDeriv (K + k) ψ x := by
    simpa only [Nat.sub_self, iteratedDeriv_zero] using hstep (K + k) le_rfl
  set C_star : ℝ := (-1 : ℝ) ^ K * (2 * lam) ^ (K + k) * ((n ! : ℝ) / ((n - k)! : ℝ))
  let Q : ℝ[X] := Polynomial.genLaguerre ℝ (K : ℝ) n
  have hψ_Kk : ∀ x > 0, iteratedDeriv (K + k) ψ x =
      C_star * Real.exp (-(2 * lam * x)) * Q.eval (2 * lam * x) := fun x hx ↦ by
    have h1 := psi_iteratedDeriv_add hlam hkn K hx
    dsimp only at h1
    rw [add_comm K k, h1]
    dsimp only [C_star, Q]; ring
  let μ₀ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let u_sm : ℝ → ℝ := fun t ↦ if 0 < t then (hu.memBase.aestronglyMeasurable.mk u) t else 0
  have hu_sm : StronglyMeasurable u_sm :=
    StronglyMeasurable.ite measurableSet_Ioi
      hu.memBase.aestronglyMeasurable.stronglyMeasurable_mk stronglyMeasurable_const
  have hu_ae : u =ᵐ[μ₀] u_sm := by
    rw [ae_restrict_Ioi_iff_ae_laguerreWeight (-ν)]
    filter_upwards [hu.memBase.aestronglyMeasurable.ae_eq_mk,
      ae_pos_laguerreWeight (-ν)] with t ht ht0
    rw [ht]; simp [u_sm, ht0]
  let K₂ : ℝ → ℝ → ℝ := fun t x ↦ if t < x then
    ((x - t) ^ (σ - 1) / Real.Gamma σ) * (Real.exp (lam * t) * u_sm t) *
      (C_star * Real.exp (-(2 * lam * x)) * Q.eval (2 * lam * x)) else 0
  have hK₂_sm : StronglyMeasurable (Function.uncurry K₂) := by
    refine StronglyMeasurable.ite (measurableSet_lt measurable_fst measurable_snd) ?_
      stronglyMeasurable_const
    have hk1 : Measurable (fun p : ℝ × ℝ ↦
        ((p.2 - p.1) ^ (σ - 1) / Real.Gamma σ) * (Real.exp (lam * p.1) * u_sm p.1)) :=
      ((((measurable_snd.sub measurable_fst).pow_const (σ - 1)).div_const _).mul
        (((measurable_const.mul measurable_fst).exp).mul
          (hu_sm.measurable.comp measurable_fst)))
    have hk2 : Measurable (fun p : ℝ × ℝ ↦
        C_star * Real.exp (-(2 * lam * p.2)) * Q.eval (2 * lam * p.2)) :=
      (measurable_const.mul (measurable_const.mul measurable_snd).neg.exp).mul
        (Q.continuous.comp (continuous_const.mul continuous_snd)).measurable
    exact (hk1.mul hk2).stronglyMeasurable
  have hG_pos : 0 < Real.Gamma σ := Real.Gamma_pos_of_pos hσ_pos
  have hK₂_int : Integrable (Function.uncurry K₂) (μ₀.prod μ₀) := by
    refine ⟨hK₂_sm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hK₂_sm.measurable.eNorm.aemeasurable]
    let c₁ : ℝ := ∫ w in Ioi (0 : ℝ), (w ^ (σ - 1) / Real.Gamma σ) * Real.exp (-(2 * lam * w))
    let c₂ : ℕ → ℝ := fun d ↦
      ∫ w in Ioi (0 : ℝ), (w ^ (σ + (d : ℝ) - 1) / Real.Gamma σ) * Real.exp (-(2 * lam * w))
    have hc₁_int : IntegrableOn
        (fun w : ℝ ↦ (w ^ (σ - 1) / Real.Gamma σ) * Real.exp (-(2 * lam * w))) (Ioi 0) :=
      IntegrableOn.congr_fun
        ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hσ_pos h2lam).div_const (Real.Gamma σ))
        (fun w _ ↦ by rw [show 2 * lam * w = w * (lam * 2) by ring]; ring) measurableSet_Ioi
    have hc₁_nn : 0 ≤ c₁ := setIntegral_nonneg measurableSet_Ioi fun w hw ↦
      mul_nonneg (div_nonneg (Real.rpow_nonneg hw.le _) hG_pos.le) (Real.exp_pos _).le
    have hc₂_int : ∀ d : ℕ, IntegrableOn
        (fun w : ℝ ↦ (w ^ (σ + (d : ℝ) - 1) / Real.Gamma σ) * Real.exp (-(2 * lam * w)))
        (Ioi 0) := fun d ↦
      IntegrableOn.congr_fun
        ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi
          (by linarith [Nat.cast_nonneg (α := ℝ) d] : 0 < σ + (d : ℝ)) h2lam).div_const
          (Real.Gamma σ))
        (fun w _ ↦ by rw [show 2 * lam * w = w * (lam * 2) by ring]; ring) measurableSet_Ioi
    have hc₂_nn : ∀ d : ℕ, 0 ≤ c₂ d := fun d ↦ setIntegral_nonneg measurableSet_Ioi fun w hw ↦
      mul_nonneg (div_nonneg (Real.rpow_nonneg hw.le _) hG_pos.le) (Real.exp_pos _).le
    have h_inner_le : ∀ t : ℝ, 0 < t →
        (∫⁻ x in Ioi (0 : ℝ), ‖K₂ t x‖ₑ) ≤
          ∑ d ∈ Finset.range (Q.natDegree + 1),
            ENNReal.ofReal (|C_star| * |Q.coeff d| * (4 * lam) ^ d) *
              (‖u_sm t‖ₑ * ENNReal.ofReal (Real.exp (-lam * t) * (c₁ * t ^ d + c₂ d))) := by
      intro t ht
      have h_eq : (∫⁻ x in Ioi (0 : ℝ), ‖K₂ t x‖ₑ) =
          (ENNReal.ofReal (Real.exp (lam * t)) * ‖u_sm t‖ₑ) *
            ∫⁻ x in Ioi t, ENNReal.ofReal (|C_star| *
              (((x - t) ^ (σ - 1) / Real.Gamma σ) * Real.exp (-(2 * lam * x)) *
                |Q.eval (2 * lam * x)|)) := by
        rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi,
          ← lintegral_const_mul _ ((by fun_prop : Measurable fun x : ℝ ↦ ENNReal.ofReal (|C_star| *
            (((x - t) ^ (σ - 1) / Real.Gamma σ) * Real.exp (-(2 * lam * x)) *
              |Q.eval (2 * lam * x)|))).indicator measurableSet_Ioi)]
        refine lintegral_congr fun x ↦ ?_
        by_cases hx0 : 0 < x
        · by_cases htx : t < x
          · rw [indicator_of_mem (Set.mem_Ioi.mpr hx0), indicator_of_mem (Set.mem_Ioi.mpr htx)]
            dsimp only [K₂]
            rw [ite_eq_left htx]
            simp_rw [eNorm_mul]
            rw [Real.eNorm_of_nonneg (div_nonneg (Real.rpow_nonneg (sub_pos.mpr htx).le _)
                hG_pos.le),
              Real.eNorm_of_nonneg (Real.exp_pos _).le,
              Real.eNorm_eq_ofReal_abs C_star, Real.eNorm_of_nonneg (Real.exp_pos _).le,
              Real.eNorm_eq_ofReal_abs (Q.eval (2 * lam * x)),
              ENNReal.ofReal_mul (abs_nonneg C_star),
              ENNReal.ofReal_mul (mul_nonneg
                (div_nonneg (Real.rpow_nonneg (sub_pos.mpr htx).le _) hG_pos.le)
                (Real.exp_pos _).le),
              ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg (sub_pos.mpr htx).le _)
                hG_pos.le)]; ring
          · rw [indicator_of_mem (Set.mem_Ioi.mpr hx0),
              indicator_of_notMem (show x ∉ Ioi t from htx), mul_zero]
            dsimp only [K₂]; rw [ite_eq_right htx, eNorm_zero]
        · rw [indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from hx0),
            indicator_of_notMem (show x ∉ Ioi t from fun h ↦ hx0 (ht.trans h)), mul_zero]
      have h_poly : ∀ x ∈ Ioi t, ENNReal.ofReal (|C_star| *
            (((x - t) ^ (σ - 1) / Real.Gamma σ) * Real.exp (-(2 * lam * x)) *
              |Q.eval (2 * lam * x)|)) ≤
          ∑ d ∈ Finset.range (Q.natDegree + 1),
            ENNReal.ofReal (|C_star| * |Q.coeff d| * (4 * lam) ^ d) *
              ENNReal.ofReal (((x - t) ^ (σ - 1) / Real.Gamma σ) * Real.exp (-(2 * lam * x)) *
                (t ^ d + (x - t) ^ d)) := fun x (htx : t < x) ↦ by
        have hbd_Q : |Q.eval (2 * lam * x)| ≤ ∑ d ∈ Finset.range (Q.natDegree + 1),
            |Q.coeff d| * (4 * lam) ^ d * (t ^ d + (x - t) ^ d) := by
          rw [Polynomial.eval_eq_sum_range]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_)
          rw [abs_mul, abs_pow, abs_mul, abs_of_pos h2lam, abs_of_pos (ht.trans htx), mul_pow]
          have hx_pow : x ^ d ≤ 2 ^ d * (t ^ d + (x - t) ^ d) := by
            have hmax : x ≤ 2 * max t (x - t) := by
              linarith [le_max_left t (x - t), le_max_right t (x - t)]
            calc x ^ d ≤ (2 * max t (x - t)) ^ d :=
                  pow_le_pow_left₀ (ht.trans htx).le hmax d
              _ = 2 ^ d * (max t (x - t)) ^ d := mul_pow 2 _ d
              _ ≤ 2 ^ d * (t ^ d + (x - t) ^ d) := mul_le_mul_of_nonneg_left (by
                  rcases le_total t (x - t) with h1 | h1
                  · rw [max_eq_right h1]; linarith [pow_nonneg ht.le d]
                  · rw [max_eq_left h1]
                    linarith [pow_nonneg (sub_pos.mpr htx).le d]) (by positivity)
          calc |Q.coeff d| * ((2 * lam) ^ d * x ^ d)
              ≤ |Q.coeff d| * ((2 * lam) ^ d * (2 ^ d * (t ^ d + (x - t) ^ d))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx_pow (by positivity))
                  (abs_nonneg _)
            _ = |Q.coeff d| * (4 * lam) ^ d * (t ^ d + (x - t) ^ d) := by
                rw [show (4 * lam) ^ d = 2 ^ d * (2 * lam) ^ d by rw [← mul_pow]; ring]; ring
        have hk_nn : 0 ≤ |C_star| * (((x - t) ^ (σ - 1) / Real.Gamma σ) *
            Real.exp (-(2 * lam * x))) :=
          mul_nonneg (abs_nonneg _) (mul_nonneg
            (div_nonneg (Real.rpow_nonneg (sub_pos.mpr htx).le _) hG_pos.le) (Real.exp_pos _).le)
        refine (ENNReal.ofReal_le_ofReal (by
          calc |C_star| * (((x - t) ^ (σ - 1) / Real.Gamma σ) * Real.exp (-(2 * lam * x)) *
                |Q.eval (2 * lam * x)|)
              = (|C_star| * (((x - t) ^ (σ - 1) / Real.Gamma σ) * Real.exp (-(2 * lam * x)))) *
                  |Q.eval (2 * lam * x)| := by ring
            _ ≤ (|C_star| * (((x - t) ^ (σ - 1) / Real.Gamma σ) * Real.exp (-(2 * lam * x)))) *
                  ∑ d ∈ Finset.range (Q.natDegree + 1),
                    |Q.coeff d| * (4 * lam) ^ d * (t ^ d + (x - t) ^ d) :=
                mul_le_mul_of_nonneg_left hbd_Q hk_nn)).trans ?_
        rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun d _ ↦ mul_nonneg hk_nn (by positivity)]
        refine Finset.sum_le_sum fun d _ ↦ ?_
        rw [show (|C_star| * (((x - t) ^ (σ - 1) / Real.Gamma σ) * Real.exp (-(2 * lam * x)))) *
              (|Q.coeff d| * (4 * lam) ^ d * (t ^ d + (x - t) ^ d)) =
            (|C_star| * |Q.coeff d| * (4 * lam) ^ d) *
              (((x - t) ^ (σ - 1) / Real.Gamma σ) * Real.exp (-(2 * lam * x)) *
                (t ^ d + (x - t) ^ d)) by ring,
          ENNReal.ofReal_mul (by positivity)]
      have hterm_meas : ∀ d : ℕ, Measurable (fun x : ℝ ↦
          ENNReal.ofReal (|C_star| * |Q.coeff d| * (4 * lam) ^ d) *
            ENNReal.ofReal (((x - t) ^ (σ - 1) / Real.Gamma σ) * Real.exp (-(2 * lam * x)) *
              (t ^ d + (x - t) ^ d))) := fun d ↦ by fun_prop
      have hint_sum : (∫⁻ x in Ioi t, ENNReal.ofReal (|C_star| *
            (((x - t) ^ (σ - 1) / Real.Gamma σ) * Real.exp (-(2 * lam * x)) *
              |Q.eval (2 * lam * x)|))) ≤
          ∑ d ∈ Finset.range (Q.natDegree + 1),
            ENNReal.ofReal (|C_star| * |Q.coeff d| * (4 * lam) ^ d) *
              ENNReal.ofReal (Real.exp (-(2 * lam * t)) * (c₁ * t ^ d + c₂ d)) := by
        refine (setLIntegral_mono_ae' measurableSet_Ioi (.of_forall h_poly)).trans ?_
        rw [lintegral_finsetSum _ fun d _ ↦ hterm_meas d]
        refine Finset.sum_le_sum fun d _ ↦ ?_
        have hm1 : Measurable (fun x : ℝ ↦ ENNReal.ofReal (((x - t) ^ (σ - 1) / Real.Gamma σ) *
            Real.exp (-(2 * lam * x)) * (t ^ d + (x - t) ^ d))) := by fun_prop
        rw [lintegral_const_mul _ hm1]
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        have hcongr : Set.EqOn
            (fun w : ℝ ↦ ((t + w - t) ^ (σ - 1) / Real.Gamma σ) *
              Real.exp (-(2 * lam * (t + w))) * (t ^ d + (t + w - t) ^ d))
            (fun w : ℝ ↦ (Real.exp (-(2 * lam * t)) * t ^ d) *
                ((w ^ (σ - 1) / Real.Gamma σ) * Real.exp (-(2 * lam * w))) +
              Real.exp (-(2 * lam * t)) *
                ((w ^ (σ + (d : ℝ) - 1) / Real.Gamma σ) * Real.exp (-(2 * lam * w))))
            (Ioi 0) := fun w (hw : 0 < w) ↦ by
          dsimp only
          rw [add_sub_cancel_left, show -(2 * lam * (t + w)) = -(2 * lam * t) + -(2 * lam * w) by
              ring,
            Real.exp_add, show σ + (d : ℝ) - 1 = (σ - 1) + (d : ℝ) by ring,
            Real.rpow_add hw, Real.rpow_natCast]; ring
        have hint_0 : IntegrableOn
            (fun w : ℝ ↦ ((t + w - t) ^ (σ - 1) / Real.Gamma σ) *
              Real.exp (-(2 * lam * (t + w))) * (t ^ d + (t + w - t) ^ d)) (Ioi 0) :=
          IntegrableOn.congr_fun ((hc₁_int.const_mul _).add ((hc₂_int d).const_mul _))
            hcongr.symm measurableSet_Ioi
        have heq_ind : (Ioi t).indicator (fun x : ℝ ↦ ((x - t) ^ (σ - 1) / Real.Gamma σ) *
              Real.exp (-(2 * lam * x)) * (t ^ d + (x - t) ^ d)) =
            fun x ↦ (Ioi (0 : ℝ)).indicator (fun w : ℝ ↦ ((t + w - t) ^ (σ - 1) / Real.Gamma σ) *
              Real.exp (-(2 * lam * (t + w))) * (t ^ d + (t + w - t) ^ d)) (-t + x) := by
          ext x
          by_cases htx : t < x
          · have h0 : 0 < -t + x := by linarith
            rw [Set.indicator_of_mem htx, Set.indicator_of_mem h0,
              show t + (-t + x) = x by ring]
          · have h0 : ¬ 0 < -t + x := by linarith
            rw [Set.indicator_of_notMem htx, Set.indicator_of_notMem h0]
        have hint_x : IntegrableOn (fun x : ℝ ↦ ((x - t) ^ (σ - 1) / Real.Gamma σ) *
            Real.exp (-(2 * lam * x)) * (t ^ d + (x - t) ^ d)) (Ioi t) := by
          rw [← integrable_indicator_iff measurableSet_Ioi, heq_ind]
          exact ((integrable_indicator_iff measurableSet_Ioi).mpr hint_0).comp_add_left (-t)
        have heval_x : ∫ x in Ioi t, ((x - t) ^ (σ - 1) / Real.Gamma σ) *
            Real.exp (-(2 * lam * x)) * (t ^ d + (x - t) ^ d) =
            Real.exp (-(2 * lam * t)) * (c₁ * t ^ d + c₂ d) := by
          rw [← integral_indicator measurableSet_Ioi, heq_ind,
            integral_add_left_eq_self _ (-t), integral_indicator measurableSet_Ioi,
            setIntegral_congr_fun measurableSet_Ioi hcongr,
            integral_add (hc₁_int.const_mul _) ((hc₂_int d).const_mul _),
            integral_const_mul, integral_const_mul]
          dsimp only [c₁, c₂]; ring
        rw [← ofReal_integral_eq_lintegral_ofReal hint_x ((ae_restrict_iff' measurableSet_Ioi).mpr
          (.of_forall fun x (htx : t < x) ↦ mul_nonneg (mul_nonneg
            (div_nonneg (Real.rpow_nonneg (sub_pos.mpr htx).le _) hG_pos.le)
            (Real.exp_pos _).le) (by positivity))), heval_x]
      rw [h_eq]
      refine (mul_le_mul_of_nonneg_left hint_sum zero_le).trans_eq ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      have hexp_t : Real.exp (lam * t) * Real.exp (-(2 * lam * t)) = Real.exp (-lam * t) := by
        rw [← Real.exp_add]; congr 1; ring
      calc ENNReal.ofReal (Real.exp (lam * t)) * ‖u_sm t‖ₑ *
            (ENNReal.ofReal (|C_star| * |Q.coeff d| * (4 * lam) ^ d) *
              ENNReal.ofReal (Real.exp (-(2 * lam * t)) * (c₁ * t ^ d + c₂ d)))
          = ENNReal.ofReal (|C_star| * |Q.coeff d| * (4 * lam) ^ d) * (‖u_sm t‖ₑ *
              (ENNReal.ofReal (Real.exp (lam * t)) *
                ENNReal.ofReal (Real.exp (-(2 * lam * t)) * (c₁ * t ^ d + c₂ d)))) := by ring
        _ = _ := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc (Real.exp (lam * t)),
              hexp_t]
    have hu_A_meas : AEStronglyMeasurable (fun t : ℝ ↦ u_sm t * t ^ (-ν / 2)) μ₀ :=
      hu_sm.aestronglyMeasurable.mul (measurable_id.pow_const _).aestronglyMeasurable
    have hu_A_sq : IntegrableOn (fun t : ℝ ↦ ‖u_sm t * t ^ (-ν / 2)‖ ^ 2) (Ioi 0) := by
      have hm := (memLp_two_iff_integrable_sq_norm hu.memBase.aestronglyMeasurable).mp hu.memBase
      rw [laguerreWeight_eq_Ioi_withDensity,
        integrable_withDensity_iff (measurable_laguerreWeightDensity (-ν)).ennreal_ofReal
          (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hm
      refine IntegrableOn.congr_fun_ae ⟨hm.1, hm.2⟩ ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun t (ht : 0 < t) ↦ ht),
        hu_ae] with t ht htu
      rw [← htu, ENNReal.toReal_ofReal (laguerreWeightDensity_nonneg _ t),
        laguerreWeightDensity_apply, ite_eq_left ht, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs, mul_pow, ← Real.rpow_natCast (t ^ (-ν / 2)) 2,
        ← Real.rpow_mul ht.le, show -ν / 2 * ((2 : ℕ) : ℝ) = -ν by push_cast; ring]
    have hu_A : MemLp (fun t : ℝ ↦ u_sm t * t ^ (-ν / 2)) 2 μ₀ :=
      (memLp_two_iff_integrable_sq_norm hu_A_meas).mpr hu_A_sq
    have h_outer_lt : ∀ d : ℕ,
        (∫⁻ t in Ioi (0 : ℝ),
          ‖u_sm t‖ₑ * ENNReal.ofReal (Real.exp (-lam * t) * (c₁ * t ^ d + c₂ d))) < ⊤ :=
      fun d ↦ by
        let R_d : ℝ[X] := Polynomial.C c₁ * ((2 * lam)⁻¹ • Polynomial.X) ^ d + Polynomial.C (c₂ d)
        have hR_eval : ∀ t : ℝ, R_d.eval (2 * lam * t) = c₁ * t ^ d + c₂ d := fun t ↦ by
          dsimp only [R_d]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_smul, Polynomial.eval_X, smul_eq_mul,
            show (2 * lam)⁻¹ * (2 * lam * t) = t by field_simp [h2lam.ne']]
        have hB : MemLp (fun t : ℝ ↦ t ^ (ν / 2) * Real.exp (-lam * t) * R_d.eval (2 * lam * t))
            2 μ₀ := memLp_rpow_mul_exp_neg_mul_poly (by positivity) hlam R_d
        have hint_prod := hu_A.integrable_mul hB
        refine lt_of_eq_of_lt (setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_)
          hint_prod.hasFiniteIntegral
        change ‖u_sm t‖ₑ * ENNReal.ofReal (Real.exp (-lam * t) * (c₁ * t ^ d + c₂ d)) =
          ‖(u_sm t * t ^ (-ν / 2)) *
            (t ^ (ν / 2) * Real.exp (-lam * t) * R_d.eval (2 * lam * t))‖ₑ
        have hR_nn : 0 ≤ R_d.eval (2 * lam * t) := by
          rw [hR_eval t]; exact add_nonneg (mul_nonneg hc₁_nn (pow_nonneg ht.le d)) (hc₂_nn d)
        have h_pow : t ^ (-ν / 2) * t ^ (ν / 2) = 1 := by
          rw [← Real.rpow_add ht, show -ν / 2 + ν / 2 = 0 by ring, Real.rpow_zero]
        simp_rw [eNorm_mul]
        rw [Real.eNorm_of_nonneg (Real.rpow_nonneg ht.le _),
          Real.eNorm_of_nonneg (Real.rpow_nonneg ht.le _),
          Real.eNorm_of_nonneg (Real.exp_pos _).le, Real.eNorm_of_nonneg hR_nn]
        calc ‖u_sm t‖ₑ * ENNReal.ofReal (Real.exp (-lam * t) * (c₁ * t ^ d + c₂ d))
            = ‖u_sm t‖ₑ * (ENNReal.ofReal (t ^ (-ν / 2)) * ENNReal.ofReal (t ^ (ν / 2)) *
                ENNReal.ofReal (Real.exp (-lam * t) * (c₁ * t ^ d + c₂ d))) := by
              rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), h_pow, ENNReal.ofReal_one,
                one_mul]
          _ = ‖u_sm t‖ₑ * ENNReal.ofReal (t ^ (-ν / 2)) *
                (ENNReal.ofReal (t ^ (ν / 2)) * ENNReal.ofReal (Real.exp (-lam * t)) *
                  ENNReal.ofReal (R_d.eval (2 * lam * t))) := by
              rw [ENNReal.ofReal_mul (Real.exp_pos _).le, hR_eval t]; ring
    refine (setLIntegral_mono_ae' measurableSet_Ioi (.of_forall h_inner_le)).trans_lt ?_
    have hs_meas : ∀ d : ℕ, Measurable (fun t : ℝ ↦
        ENNReal.ofReal (|C_star| * |Q.coeff d| * (4 * lam) ^ d) *
          (‖u_sm t‖ₑ * ENNReal.ofReal (Real.exp (-lam * t) * (c₁ * t ^ d + c₂ d)))) := fun d ↦
      measurable_const.mul (hu_sm.measurable.eNorm.mul (by fun_prop))
    rw [lintegral_finsetSum (Finset.range (Q.natDegree + 1)) fun d _ ↦ hs_meas d]
    refine ENNReal.sum_lt_top.mpr fun d _ ↦ ?_
    have hm_d : Measurable (fun t : ℝ ↦
        ‖u_sm t‖ₑ * ENNReal.ofReal (Real.exp (-lam * t) * (c₁ * t ^ d + c₂ d))) :=
      hu_sm.measurable.eNorm.mul (by fun_prop)
    rw [lintegral_const_mul _ hm_d]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (h_outer_lt d)
  have hF_swap : ∫ x in Ioi (0 : ℝ), H x * iteratedDeriv (K + k) ψ x =
      C_star * (2 * lam) ^ (-σ) * ∫ t in Ioi (0 : ℝ), (hu.memBase.toLp u : ℝ → ℝ) t *
        (genLaguerreFun (-ν) lam n t * t ^ (-ν)) := by
    have hK_left : (∫ x in Ioi (0 : ℝ), H x * iteratedDeriv (K + k) ψ x) =
        ∫ x in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), K₂ t x := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
      have hu_ae_x : (fun t ↦ ((x - t) ^ (σ - 1) / Real.Gamma σ) * (Real.exp (lam * t) * u t))
          =ᵐ[volume.restrict (Ioo 0 x)]
          fun t ↦ ((x - t) ^ (σ - 1) / Real.Gamma σ) * (Real.exp (lam * t) * u_sm t) := by
        filter_upwards [ae_mono (Measure.restrict_mono Set.Ioo_subset_Ioi_self le_rfl) hu_ae]
          with t ht
        rw [ht]
      dsimp only [H]
      rw [hψ_Kk x hx, temperedPrimitiveLeft_apply, riemannLiouvilleIntegral_def]
      simp_rw [smul_eq_mul]
      rw [integral_congr_ae hu_ae_x, ← integral_mul_const, ← integral_indicator measurableSet_Ioo,
        ← integral_indicator measurableSet_Ioi]
      congr 1; ext t
      by_cases ht0 : 0 < t
      · by_cases htx : t < x
        · rw [indicator_of_mem (Set.mem_Ioo.mpr ⟨ht0, htx⟩), indicator_of_mem (Set.mem_Ioi.mpr ht0)]
          dsimp only [K₂]; rw [ite_eq_left htx]
        · rw [indicator_of_notMem (show t ∉ Set.Ioo (0 : ℝ) x from fun h ↦ htx h.2),
            indicator_of_mem (Set.mem_Ioi.mpr ht0)]
          dsimp only [K₂]; rw [ite_eq_right htx]
      · rw [indicator_of_notMem (show t ∉ Set.Ioo (0 : ℝ) x from fun h ↦ ht0 h.1),
          indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht0)]
    have hK_right : (∫ t in Ioi (0 : ℝ), ∫ x in Ioi (0 : ℝ), K₂ t x) =
        C_star * (2 * lam) ^ (-σ) * ∫ t in Ioi (0 : ℝ), (hu.memBase.toLp u : ℝ → ℝ) t *
          (genLaguerreFun (-ν) lam n t * t ^ (-ν)) := by
      have h_inner_t : ∀ t ∈ Ioi (0 : ℝ), ∫ x in Ioi (0 : ℝ), K₂ t x =
          (C_star * (2 * lam) ^ (-σ)) * (u_sm t * (genLaguerreFun (-ν) lam n t * t ^ (-ν))) :=
        fun t (ht : 0 < t) ↦ by
          have hcongr : (Ioi (0 : ℝ)).indicator (fun x ↦ K₂ t x) =
              (Ioi t).indicator (fun x ↦ ((Real.exp (lam * t) * u_sm t) * C_star) *
                (((x - t) ^ (σ - 1) / Real.Gamma σ) *
                  ((fun y : ℝ ↦ Real.exp (-y) * Q.eval y) (2 * lam * x)))) := by
            ext x
            by_cases hx0 : 0 < x
            · by_cases htx : t < x
              · rw [indicator_of_mem (Set.mem_Ioi.mpr hx0), indicator_of_mem (Set.mem_Ioi.mpr htx)]
                dsimp only [K₂]; rw [ite_eq_left htx]; ring
              · rw [indicator_of_mem (Set.mem_Ioi.mpr hx0),
                  indicator_of_notMem (show x ∉ Ioi t from htx)]
                dsimp only [K₂]; rw [ite_eq_right htx]
            · rw [indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from hx0),
                indicator_of_notMem (show x ∉ Ioi t from fun h ↦ hx0 (ht.trans h))]
          rw [← integral_indicator measurableSet_Ioi, hcongr, integral_indicator measurableSet_Ioi,
            integral_const_mul]
          have hrl_eval : (∫ x in Ioi t, ((x - t) ^ (σ - 1) / Real.Gamma σ) *
                ((fun y : ℝ ↦ Real.exp (-y) * Q.eval y) (2 * lam * x))) =
              (2 * lam) ^ (-σ) * (Real.exp (-(2 * lam * t)) *
                (Polynomial.genLaguerre ℝ ν n).eval (2 * lam * t)) := by
            have h1 := riemannLiouvilleIntegralRightInf_comp_mul (α := σ) (x := t) h2lam
              (fun y : ℝ ↦ Real.exp (-y) * Q.eval y)
            rw [smul_eq_mul, riemannLiouvilleIntegralRightInf_def] at h1
            simp_rw [smul_eq_mul] at h1
            rw [h1, riemannLiouvilleIntegralRightInf_def]
            simp_rw [smul_eq_mul]
            rw [Polynomial.integral_Ioi_sub_rpow_mul_exp_neg_genLaguerre hσ_pos (K : ℝ) n
              (2 * lam * t), show (K : ℝ) - σ = ν by dsimp only [σ]; ring]
          rw [hrl_eval, genLaguerreFun_neg_eq_rpow_mul hν.le, genLaguerreFun_of_nonneg hν.le]
          have hxpow : t ^ ν * t ^ (-ν) = 1 := by
            rw [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]
          have hexp : Real.exp (lam * t) * Real.exp (-(2 * lam * t)) = Real.exp (-lam * t) := by
            rw [← Real.exp_add]; congr 1; ring
          calc Real.exp (lam * t) * u_sm t * C_star * ((2 * lam) ^ (-σ) *
                  (Real.exp (-(2 * lam * t)) *
                    (Polynomial.genLaguerre ℝ ν n).eval (2 * lam * t)))
              = (C_star * (2 * lam) ^ (-σ)) * (u_sm t * ((Real.exp (lam * t) *
                  Real.exp (-(2 * lam * t))) *
                    (Polynomial.genLaguerre ℝ ν n).eval (2 * lam * t) * 1)) := by ring
            _ = _ := by rw [← hxpow, hexp]; ring
      rw [setIntegral_congr_fun measurableSet_Ioi h_inner_t, integral_const_mul]
      congr 1
      have huae : (hu.memBase.toLp u : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)] u_sm :=
        ((ae_restrict_Ioi_iff_ae_laguerreWeight (-ν)).mpr hu.memBase.coeFn_toLp).trans hu_ae
      exact integral_congr_ae (huae.symm.mono fun t ht ↦ by dsimp only; rw [ht])
    rw [hK_left, ← integral_integral_swap hK₂_int, hK_right]
  have hLHS_eq : ∫ x in Ioi (0 : ℝ),
        ((hu.memDeriv k hkm).toLp
          (fun x ↦ temperedDerivLeft (⌊ν + (k : ℝ)⌋₊ + 1) (ν + (k : ℝ)) lam 0 u x) : ℝ → ℝ) x *
          (genLaguerreFun (k : ℝ) lam (n - k) x * x ^ (k : ℝ)) =
      (2 * lam) ^ (-(k : ℝ)) * ∫ x in Ioi (0 : ℝ), iteratedDeriv (K + k) H x * ψ x := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    have hae : ((hu.memDeriv k hkm).toLp
          (fun x ↦ temperedDerivLeft (⌊ν + (k : ℝ)⌋₊ + 1) (ν + (k : ℝ)) lam 0 u x) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioi 0)]
        fun x ↦ temperedDerivLeft (⌊ν + (k : ℝ)⌋₊ + 1) (ν + (k : ℝ)) lam 0 u x :=
      (ae_restrict_Ioi_iff_ae_laguerreWeight (k : ℝ)).mpr (hu.memDeriv k hkm).coeFn_toLp
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hae] with x (hx : 0 < x) hx1
    have h_deriv_eq : temperedDerivLeft (⌊ν + (k : ℝ)⌋₊ + 1) (ν + (k : ℝ)) lam 0 u x =
        Real.exp (-(lam * x)) * iteratedDeriv (K + k) H x := by
      simp only [temperedDerivLeft_def, smul_eq_mul, riemannLiouvilleDerivOrder_def]
      rw [floor_add_nat_sub_eq hν.le k, Nat.floor_add_natCast hν.le,
        show ⌊ν⌋₊ + k + 1 = K + k by omega,
        show riemannLiouvilleIntegral (((⌊ν⌋₊ + 1 : ℕ) : ℝ) - ν) 0
          (fun t ↦ Real.exp (lam * t) * u t) = H from (temperedPrimitiveLeft_def ν lam u).symm]
    dsimp only [ψ]
    rw [hx1, h_deriv_eq, genLaguerreFun_of_nonneg (Nat.cast_nonneg k), Real.rpow_natCast,
      mul_pow, ← Real.rpow_natCast (2 * lam) k]
    have hpow : (2 * lam) ^ (-(k : ℝ)) * (2 * lam) ^ (k : ℝ) = 1 := by
      rw [← Real.rpow_add h2lam, neg_add_cancel, Real.rpow_zero]
    have hexp : Real.exp (-(lam * x)) * Real.exp (-lam * x) = Real.exp (-(2 * lam * x)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-(lam * x)) * iteratedDeriv (K + k) H x *
          (Real.exp (-lam * x) * (Polynomial.genLaguerre ℝ (k : ℝ) (n - k)).eval (2 * lam * x) *
            x ^ k)
        = 1 * (iteratedDeriv (K + k) H x * (x ^ k *
            (Real.exp (-(lam * x)) * Real.exp (-lam * x)) *
            (Polynomial.genLaguerre ℝ (k : ℝ) (n - k)).eval (2 * lam * x))) := by ring
      _ = _ := by rw [← hpow, hexp]; ring
  rw [glfCoeff_eq_setIntegral ℝ (k : ℝ) hlam _ (n - k), glfCoeff_eq_setIntegral ℝ (-ν) hlam _ n]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k),
    abs_neg, abs_of_pos hν]
  rw [hLHS_eq, hibp, hF_swap]
  have hG_n : Real.Gamma (((n - k : ℕ) : ℝ) + (k : ℝ) + 1) = (n ! : ℝ) := by
    rw [Nat.cast_sub hkn, sub_add_cancel, Real.Gamma_nat_eq_factorial]
  have hG_ν : Real.Gamma ((n : ℝ) + ν + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])).ne'
  have hnk_ne : ((n - k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hsign : (-1 : ℝ) ^ (K + k) * (-1 : ℝ) ^ K = (-1 : ℝ) ^ k := by
    rw [← pow_add, show K + k + K = 2 * K + k by ring, pow_add, pow_mul, neg_one_sq, one_pow,
      one_mul]
  have hpow_lam : (2 * lam) ^ (-(k : ℝ)) * (2 * lam) ^ (K + k) * (2 * lam) ^ (-σ) =
      (2 * lam) ^ ν := by
    rw [← Real.rpow_natCast (2 * lam) (K + k), ← Real.rpow_add h2lam, ← Real.rpow_add h2lam]
    congr 1; dsimp only [σ]; push_cast; ring
  rw [hnab_self, laguerreNormConst_def, laguerreNormConst_def, hG_n,
    Real.rpow_add h2lam, Real.rpow_natCast, Real.rpow_one, Real.rpow_add h2lam, Real.rpow_one,
    show (-2 * lam) ^ k = (-1 : ℝ) ^ k * (2 * lam) ^ k by rw [← mul_pow]; ring]
  calc (2 * lam) ^ (-(k : ℝ)) * ((-1 : ℝ) ^ (K + k) * (C_star * (2 * lam) ^ (-σ) *
          ∫ t in Ioi (0 : ℝ), (hu.memBase.toLp u : ℝ → ℝ) t *
            (genLaguerreFun (-ν) lam n t * t ^ (-ν)))) /
        ((n ! : ℝ) / ((2 * lam) ^ k * (2 * lam) * ((n - k)! : ℝ)))
      = (((-1 : ℝ) ^ (K + k) * (-1 : ℝ) ^ K) *
          ((2 * lam) ^ (-(k : ℝ)) * (2 * lam) ^ (K + k) * (2 * lam) ^ (-σ)) *
          ((n ! : ℝ) / ((n - k)! : ℝ)) /
          ((n ! : ℝ) / ((2 * lam) ^ k * (2 * lam) * ((n - k)! : ℝ)))) *
          ∫ t in Ioi (0 : ℝ), (hu.memBase.toLp u : ℝ → ℝ) t *
            (genLaguerreFun (-ν) lam n t * t ^ (-ν)) := by
          dsimp only [C_star]; ring
    _ = (-1 : ℝ) ^ k * (2 * lam) ^ k * (Real.Gamma ((n : ℝ) + ν + 1) / (n ! : ℝ)) *
          ((∫ t in Ioi (0 : ℝ), (hu.memBase.toLp u : ℝ → ℝ) t *
              (genLaguerreFun (-ν) lam n t * t ^ (-ν))) /
            (Real.Gamma ((n : ℝ) + ν + 1) / ((2 * lam) ^ ν * (2 * lam) * (n ! : ℝ)))) := by
          rw [hsign, hpow_lam]
          field_simp [h2lam.ne', hG_ν, hnk_ne, hn_ne, (Real.rpow_pos_of_pos h2lam ν).ne']
    _ = _ := by rw [show (n : ℝ) + 1 + ν = (n : ℝ) + ν + 1 by ring]

end LeftSpectralDifferentiation

end Papers.arxiv_1703_04942
