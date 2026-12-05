module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Pedregosa, Rémi Leblond, Simon
   Lacoste-Julien, "Breaking the Nonsmooth Barrier: A Scalable Parallel Method for Composite
   Optimization", arXiv:1707.06468v3, https://arxiv.org/abs/1707.06468v3. Original paper copyright
   (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1707_06468.AsyncBounds

import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Ring.GeomSum

/-!
# Asynchronous Sparse Proximal SAGA (ProxASAGA): Theorem 2 and Corollary 1

Formalization of §3.3 and Appendix C.2 of *Breaking the Nonsmooth Barrier: A Scalable
Parallel Method for Composite Optimization* (`arXiv:1707.06468v3`):

* Appendix C.2 master inequality (`eq_master_ineq`, Eq. (57)) and contracted Lyapunov
  recursion (`eq_rec_lyapunov`, Eqs. (60) and (74)).
* Theorem 2 (`prox_asaga_convergence`) and constant comparison (`tildeC0_le_mul_C0`).
* Corollary 1 / Appendix C.2 Corollary 3 (`prox_asaga_speedup_ill_cond`,
  `prox_asaga_speedup_big_data`, `prox_asaga_speedup_universal`).

## Source correspondence

Read against `arXiv:1707.06468v3`:

* Appendix C.2 Eq. (57): `eq_master_ineq`.
* Appendix C.2 Eqs. (60) and (74): `eq_rec_lyapunov`.
* §3.3 Theorem 2: `prox_asaga_convergence`, `tildeC0_le_mul_C0`.
* §3.3 Corollary 1 (restated in Appendix C.2 as Corollary 3): `prox_asaga_speedup_ill_cond`,
  `prox_asaga_speedup_big_data`, `prox_asaga_speedup_universal`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_1707_06468

section DelayAndSeriesHelpers

private lemma pos_L_and_kappa_ge {n p : ℕ} (hn : 0 < n) (hp : 0 < p) {L μ : ℝ} (hμ : 0 < μ)
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hstrong : StrongConvexOn Set.univ μ (TauCeti.finiteSumObj f)) : 0 < L ∧ 1 ≤ L / μ := by
  have : Nontrivial (EuclideanSpace ℝ (Fin p)) := ⟨⟨WithLp.toLp 2 (fun _ : Fin p ↦ 1), 0,
    fun h ↦ by have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin p) ↦ z ⟨0, hp⟩) h; simp at h0⟩⟩
  have hle := hstrong.le_of_hasLipschitzGrad (TauCeti.hasLipschitzGrad_finiteSumObj hn hsmooth)
  exact ⟨hμ.trans_le hle, (one_le_div hμ).2 hle⟩

private lemma tau_bounds_of_sparsity {n p τ : ℕ} (hn : 0 < n) (hp : 0 < p)
    (P : Finpartition (Finset.univ : Finset (Fin p)))
    {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hcnt : ∀ B ∈ P.parts, 0 < blockCount P g B)
    (hτ : (τ : ℝ) ≤ 1 / (10 * Real.sqrt (sparsityDelta P g))) :
    0 < sparsityDelta P g ∧ (τ : ℝ) ≤ (n : ℝ) / 10 ∧ (n < 10 → τ = 0) := by
  have hinv_le := inv_le_sparsityDelta hn hp P g hcnt
  have hΔ_pos : 0 < sparsityDelta P g :=
    lt_of_lt_of_le (inv_pos.2 (Nat.cast_pos.2 hn)) hinv_le
  have hsqrt_inv : (Real.sqrt (n : ℝ))⁻¹ ≤ Real.sqrt (sparsityDelta P g) := by
    rw [← Real.sqrt_inv]; exact Real.sqrt_le_sqrt hinv_le
  have hτ_sqrt : (τ : ℝ) ≤ Real.sqrt (n : ℝ) / 10 := by
    refine hτ.trans ?_
    have h2 := (inv_le_inv₀ (by positivity) (by positivity)).2
      (mul_le_mul_of_nonneg_left hsqrt_inv (by norm_num : (0 : ℝ) ≤ 10))
    rw [one_div]; refine h2.trans_eq ?_; rw [mul_inv, inv_inv, div_eq_mul_inv]; ring
  have hsqrt_le_n : Real.sqrt (n : ℝ) ≤ n :=
    Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg n, le_self_pow₀ (by exact_mod_cast hn) two_ne_zero⟩
  have hsmall : n < 10 → τ = 0 := fun hlt ↦ by
    have hn_lt : (n : ℝ) < 10 := by exact_mod_cast hlt
    have hsqrt_lt : Real.sqrt (n : ℝ) < 10 := (Real.sqrt_lt' (by norm_num)).2 (by nlinarith)
    have : τ < 1 := by exact_mod_cast (hτ_sqrt.trans_lt (by linarith) : (τ : ℝ) < 1)
    omega
  exact ⟨hΔ_pos, hτ_sqrt.trans (by linarith), hsmall⟩

private lemma inv_one_sub_rho_pow_le {n τ k : ℕ} (hn : 0 < n) (hk : k ≤ 2)
    (hτ_le : (τ : ℝ) ≤ (n : ℝ) / 10) (hsmall : n < 10 → τ = 0) :
    ((1 - 1 / (4 * (n : ℝ))) ^ (k * τ + 1))⁻¹ ≤ 4 / 3 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set ρ : ℝ := 1 / (4 * (n : ℝ))
  have hρ_le : ρ ≤ 1 / 4 := by
    dsimp [ρ]; rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have hbase : (3 / 4 : ℝ) ≤ (1 - ρ) ^ (k * τ + 1) := by
    rcases lt_or_ge n 10 with hlt | hge
    · simp only [hsmall hlt, mul_zero, zero_add, pow_one]; linarith
    · have hm_le : ((k * τ + 1 : ℕ) : ℝ) ≤ n := by
        have hk_le : (k : ℝ) ≤ 2 := by exact_mod_cast hk
        have hn10 : (10 : ℝ) ≤ n := by exact_mod_cast hge
        push_cast; linarith [mul_le_mul hk_le hτ_le (Nat.cast_nonneg τ) (by norm_num)]
      have hbern := one_add_mul_le_pow (show (-2 : ℝ) ≤ -ρ by linarith) (k * τ + 1)
      have hmul := mul_le_mul_of_nonneg_right hm_le (by dsimp [ρ]; positivity : 0 ≤ ρ)
      have hnρ : (n : ℝ) * ρ = 1 / 4 := by dsimp [ρ]; field_simp [hn_pos.ne']
      rw [show (1 + (-ρ)) = 1 - ρ by ring] at hbern; linarith
  linarith [(inv_le_inv₀ (pow_pos (by linarith : 0 < 1 - ρ) _)
    (by norm_num : (0 : ℝ) < 3 / 4)).2 hbase]

private lemma inv_one_sub_q_le {n : ℕ} (hn : 0 < n) :
    let ρ : ℝ := 1 / (4 * (n : ℝ))
    let q : ℝ := (1 - (n : ℝ)⁻¹) / (1 - ρ)
    0 ≤ q ∧ q < 1 ∧ (1 - q)⁻¹ ≤ 4 * (n : ℝ) / 3 := by
  intro ρ q
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hρ_le : ρ ≤ 1 / 4 := by
    dsimp [ρ]; rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have h1ρ_pos : 0 < 1 - ρ := by dsimp [ρ]; linarith
  have h1q_eq : 1 - q = (3 / (4 * (n : ℝ))) / (1 - ρ) := by
    dsimp [q]; rw [one_sub_div h1ρ_pos.ne']; congr 1
    dsimp [ρ]; rw [inv_eq_one_div (n : ℝ)]; field_simp [hn_pos.ne']; ring
  have h1q_ge : 3 / (4 * (n : ℝ)) ≤ 1 - q := by
    rw [h1q_eq]; exact (le_div_iff₀ h1ρ_pos).2
      (mul_le_of_le_one_right (by positivity) (by dsimp [ρ]; linarith [show 0 < ρ by positivity]))
  have h1q_pos : 0 < 1 - q := lt_of_lt_of_le (by positivity) h1q_ge
  refine ⟨div_nonneg (sub_nonneg.2 (inv_le_one_of_one_le₀ hn1)) h1ρ_pos.le,
    sub_pos.1 h1q_pos, ((inv_le_inv₀ h1q_pos (by positivity :
      0 < 3 / (4 * (n : ℝ)))).2 h1q_ge).trans_eq (by field_simp [hn_pos.ne'])⟩

private lemma geom_sum_le_inv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    ∑ k ∈ Finset.range m, r ^ k ≤ (1 - r)⁻¹ := by
  rw [← one_div, le_div_iff₀ (sub_pos.2 hr1), geom_sum_mul_neg]; linarith [pow_nonneg hr0 m]

private lemma sum_ico_geom_ratio_le {n : ℕ} (hn : 0 < n) (a₀ d t : ℕ) (had : a₀ ≤ d) :
    let ρ : ℝ := 1 / (4 * (n : ℝ))
    let q : ℝ := (1 - (n : ℝ)⁻¹) / (1 - ρ)
    ∑ u ∈ Finset.Ico a₀ (t + 1), (1 - ρ) ^ (t - u) * (1 - (n : ℝ)⁻¹) ^ (u - d) ≤
      (1 - ρ) ^ (t + 1) * ((1 - ρ) ^ (d + 1))⁻¹ * (((d - a₀ : ℕ) : ℝ) + (1 - q)⁻¹) := by
  intro ρ q
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hρ_le : ρ ≤ 1 / 4 := by
    dsimp [ρ]; rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have h1ρ_pos : 0 < 1 - ρ := by linarith
  have h1ρ_le : 1 - ρ ≤ 1 := by dsimp [ρ]; linarith [show 0 < ρ by positivity]
  obtain ⟨hq_nn, hq_lt, _⟩ := inv_one_sub_q_le hn
  set C : ℝ := (1 - ρ) ^ (t + 1) * ((1 - ρ) ^ (d + 1))⁻¹
  have hC_nn : 0 ≤ C := by positivity
  have h_lt (u : ℕ) (hu1 : u ≤ t) (hu2 : u < d) :
      (1 - ρ) ^ (t - u) * (1 - (n : ℝ)⁻¹) ^ (u - d) ≤ C := by
    rw [Nat.sub_eq_zero_of_le hu2.le, pow_zero, mul_one]
    dsimp [C]; rw [le_mul_inv_iff₀ (pow_pos h1ρ_pos _), ← pow_add]
    exact pow_le_pow_of_le_one h1ρ_pos.le h1ρ_le (by omega)
  have h_ge (u : ℕ) (hu1 : d ≤ u) (hu2 : u ≤ t) :
      (1 - ρ) ^ (t - u) * (1 - (n : ℝ)⁻¹) ^ (u - d) = C * q ^ (u - d) := by
    dsimp [C, q]
    have hpow : (1 - ρ) ^ (t + 1) =
        (1 - ρ) ^ (t - u) * (1 - ρ) ^ (d + 1) * (1 - ρ) ^ (u - d) := by
      rw [← pow_add, ← pow_add, show t - u + (d + 1) + (u - d) = t + 1 by omega]
    rw [hpow, div_pow, inv_eq_one_div (n : ℝ), one_sub_div hn_pos.ne']
    field_simp [h1ρ_pos.ne', hn_pos.ne']
  rcases le_or_gt (t + 1) d with hle | hlt
  · have h1 : ∑ u ∈ Finset.Ico a₀ (t + 1), (1 - ρ) ^ (t - u) * (1 - (n : ℝ)⁻¹) ^ (u - d) ≤
        ((t + 1 - a₀ : ℕ) : ℝ) * C :=
      (Finset.sum_le_sum fun u hu ↦
        h_lt u (Nat.lt_succ_iff.1 (Finset.mem_Ico.1 hu).2) ((Finset.mem_Ico.1 hu).2.trans_le hle))
        |>.trans_eq (by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul])
    have hcard : ((t + 1 - a₀ : ℕ) : ℝ) ≤ ((d - a₀ : ℕ) : ℝ) + (1 - q)⁻¹ := by
      have : 0 ≤ (1 - q)⁻¹ := inv_nonneg.2 (sub_pos.2 hq_lt).le
      have : ((t + 1 - a₀ : ℕ) : ℝ) ≤ ((d - a₀ : ℕ) : ℝ) := by
        exact_mod_cast (by omega : t + 1 - a₀ ≤ d - a₀)
      linarith
    exact h1.trans ((mul_le_mul_of_nonneg_right hcard hC_nn).trans_eq (mul_comm _ _))
  · rw [← Finset.sum_Ico_consecutive _ had hlt.le]
    have hleft : ∑ u ∈ Finset.Ico a₀ d, (1 - ρ) ^ (t - u) * (1 - (n : ℝ)⁻¹) ^ (u - d) ≤
        C * ((d - a₀ : ℕ) : ℝ) :=
      (Finset.sum_le_sum fun u hu ↦
        h_lt u (Nat.lt_succ_iff.1 ((Finset.mem_Ico.1 hu).2.trans hlt)) (Finset.mem_Ico.1 hu).2)
        |>.trans_eq (by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_comm])
    have hright : ∑ u ∈ Finset.Ico d (t + 1), (1 - ρ) ^ (t - u) * (1 - (n : ℝ)⁻¹) ^ (u - d) ≤
        C * (1 - q)⁻¹ := by
      rw [Finset.sum_Ico_eq_sum_range]
      have heq : ∑ k ∈ Finset.range (t + 1 - d),
          (1 - ρ) ^ (t - (d + k)) * (1 - (n : ℝ)⁻¹) ^ (d + k - d) =
          C * ∑ k ∈ Finset.range (t + 1 - d), q ^ k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkd : d + k ≤ t := by have := Finset.mem_range.1 hk; omega
        exact (h_ge (d + k) (Nat.le_add_right d k) hkd).trans (by rw [Nat.add_sub_cancel_left])
      rw [heq]; exact mul_le_mul_of_nonneg_left (geom_sum_le_inv hq_nn hq_lt _) hC_nn
    exact (add_le_add hleft hright).trans_eq (by ring)

private lemma sum_delay_e0_le {n τ : ℕ} (hn : 0 < n) (t : ℕ) :
    let ρ : ℝ := 1 / (4 * (n : ℝ))
    let q : ℝ := (1 - (n : ℝ)⁻¹) / (1 - ρ)
    ∑ u ∈ Finset.range (t + 1), (1 - ρ) ^ (t - u) * (1 - (n : ℝ)⁻¹) ^ (u - τ) ≤
      (1 - ρ) ^ (t + 1) * ((1 - ρ) ^ (τ + 1))⁻¹ * ((τ : ℝ) + 1 + (1 - q)⁻¹) := by
  intro ρ q; rw [← Nat.Ico_zero_eq_range]
  have h := sum_ico_geom_ratio_le hn 0 τ t (Nat.zero_le τ); simp only [Nat.sub_zero] at h
  have h1ρ_pos : 0 < 1 - ρ := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have : ρ ≤ 1 / 4 := by
      dsimp [ρ]; rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    linarith
  exact h.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

private lemma sum_weighted_delay_window_le {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (τ t : ℕ)
    {G : ℕ → ℝ} (hG : ∀ u, 0 ≤ G u) :
    ∑ u ∈ Finset.range (t + 1), (1 - ρ) ^ (t - u) * ∑ v ∈ Finset.Ico (u - τ) u, G v ≤
      (τ : ℝ) * ((1 - ρ) ^ (τ + 1))⁻¹ * ∑ v ∈ Finset.range (t + 1), (1 - ρ) ^ (t - v) * G v := by
  have h1ρ_pos : 0 < 1 - ρ := sub_pos.2 hρ1
  have h1ρ_le : 1 - ρ ≤ 1 := sub_le_self 1 hρ0.le
  have hsub (u : ℕ) (hu : u ∈ Finset.range (t + 1)) :
      ∑ v ∈ Finset.Ico (u - τ) u, G v =
        ∑ v ∈ Finset.range (t + 1), if v ∈ Finset.Ico (u - τ) u then G v else 0 := by
    rw [← Finset.sum_filter]; congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_range]
    have := Finset.mem_range.1 hu
    exact ⟨fun h ↦ ⟨by have := Finset.mem_Ico.1 h; omega, h⟩, (·.2)⟩
  have hswap :
      ∑ u ∈ Finset.range (t + 1), (1 - ρ) ^ (t - u) * ∑ v ∈ Finset.Ico (u - τ) u, G v =
        ∑ v ∈ Finset.range (t + 1), (∑ u ∈ Finset.range (t + 1),
          if v ∈ Finset.Ico (u - τ) u then (1 - ρ) ^ (t - u) else 0) * G v := by
    calc ∑ u ∈ Finset.range (t + 1), (1 - ρ) ^ (t - u) * ∑ v ∈ Finset.Ico (u - τ) u, G v
        = ∑ u ∈ Finset.range (t + 1), ∑ v ∈ Finset.range (t + 1),
            if v ∈ Finset.Ico (u - τ) u then (1 - ρ) ^ (t - u) * G v else 0 :=
          Finset.sum_congr rfl fun u hu ↦ by
            rw [hsub u hu, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
      _ = ∑ v ∈ Finset.range (t + 1), ∑ u ∈ Finset.range (t + 1),
            if v ∈ Finset.Ico (u - τ) u then (1 - ρ) ^ (t - u) * G v else 0 := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun v _ ↦ by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  rw [hswap, Finset.mul_sum]; refine Finset.sum_le_sum fun v _ ↦ ?_
  have hcoeff : ∑ u ∈ Finset.range (t + 1),
        (if v ∈ Finset.Ico (u - τ) u then (1 - ρ) ^ (t - u) else 0) ≤
      (τ : ℝ) * ((1 - ρ) ^ (τ + 1))⁻¹ * (1 - ρ) ^ (t - v) := by
    rw [← Finset.sum_filter]
    have hterm : ∀ u ∈ (Finset.range (t + 1)).filter (fun u ↦ v ∈ Finset.Ico (u - τ) u),
        (1 - ρ) ^ (t - u) ≤ ((1 - ρ) ^ (τ + 1))⁻¹ * (1 - ρ) ^ (t - v) := fun u hu ↦ by
      rw [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hu
      rw [le_inv_mul_iff₀ (pow_pos h1ρ_pos _), mul_comm, ← pow_add]
      exact pow_le_pow_of_le_one h1ρ_pos.le h1ρ_le (by omega)
    have hsub_ioc : (Finset.range (t + 1)).filter (fun u ↦ v ∈ Finset.Ico (u - τ) u) ⊆
        Finset.Ioc v (v + τ) := fun u hu ↦ by
      rw [Finset.mem_filter, Finset.mem_Ico] at hu; exact Finset.mem_Ioc.2 ⟨hu.2.2, by omega⟩
    have hcard : (((Finset.range (t + 1)).filter
        (fun u ↦ v ∈ Finset.Ico (u - τ) u)).card : ℝ) ≤ (τ : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub_ioc).trans (by simp [Nat.card_Ioc])
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcoeff (hG v)

private lemma sum_weighted_stale_bregman_le {n τ : ℕ} (hn : 0 < n) (t : ℕ)
    {b : ℕ → ℝ} (hb : ∀ u, 0 ≤ b u) :
    let ρ : ℝ := 1 / (4 * (n : ℝ))
    let q : ℝ := (1 - (n : ℝ)⁻¹) / (1 - ρ)
    ∑ u ∈ Finset.range (t + 1), (1 - ρ) ^ (t - u) *
        ∑ v ∈ Finset.range u, (1 - (n : ℝ)⁻¹) ^ (u - 2 * τ - v - 1) * b v ≤
      ((1 - ρ) ^ (2 * τ + 1))⁻¹ * (2 * (τ : ℝ) + (1 - q)⁻¹) *
        ∑ v ∈ Finset.range t, (1 - ρ) ^ (t - v) * b v := by
  intro ρ q
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1ρ_pos : 0 < 1 - ρ := by
    have : ρ ≤ 1 / 4 := by
      dsimp [ρ]; rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    linarith
  have hsub (u : ℕ) (hu : u ∈ Finset.range (t + 1)) :
      ∑ v ∈ Finset.range u, (1 - (n : ℝ)⁻¹) ^ (u - 2 * τ - v - 1) * b v =
        ∑ v ∈ Finset.range t,
          if v < u then (1 - (n : ℝ)⁻¹) ^ (u - 2 * τ - v - 1) * b v else 0 := by
    rw [← Finset.sum_filter]; congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_range]
    have := Finset.mem_range.1 hu; exact ⟨fun h ↦ ⟨by omega, h⟩, (·.2)⟩
  have hswap :
      ∑ u ∈ Finset.range (t + 1), (1 - ρ) ^ (t - u) *
          ∑ v ∈ Finset.range u, (1 - (n : ℝ)⁻¹) ^ (u - 2 * τ - v - 1) * b v =
        ∑ v ∈ Finset.range t, (∑ u ∈ Finset.Ico (v + 1) (t + 1),
          (1 - ρ) ^ (t - u) * (1 - (n : ℝ)⁻¹) ^ (u - (v + 2 * τ + 1))) * b v := by
    calc ∑ u ∈ Finset.range (t + 1), (1 - ρ) ^ (t - u) *
            ∑ v ∈ Finset.range u, (1 - (n : ℝ)⁻¹) ^ (u - 2 * τ - v - 1) * b v
        = ∑ u ∈ Finset.range (t + 1), ∑ v ∈ Finset.range t,
            if v < u then (1 - ρ) ^ (t - u) * (1 - (n : ℝ)⁻¹) ^ (u - 2 * τ - v - 1) * b v
            else 0 := Finset.sum_congr rfl fun u hu ↦ by
          rw [hsub u hu, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
      _ = ∑ v ∈ Finset.range t, ∑ u ∈ Finset.range (t + 1),
            if v < u then (1 - ρ) ^ (t - u) * (1 - (n : ℝ)⁻¹) ^ (u - 2 * τ - v - 1) * b v
            else 0 := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun v _ ↦ by
          rw [← Finset.sum_filter,
            show (Finset.range (t + 1)).filter (v < ·) = Finset.Ico (v + 1) (t + 1) by
              ext u; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega,
            Finset.sum_mul]
          exact Finset.sum_congr rfl fun u _ ↦ by
            rw [show u - 2 * τ - v - 1 = u - (v + 2 * τ + 1) by omega]
  rw [hswap, Finset.mul_sum]; refine Finset.sum_le_sum fun v hv ↦ ?_
  have hv_lt : v < t := Finset.mem_range.1 hv
  have hinner := sum_ico_geom_ratio_le hn (v + 1) (v + 2 * τ + 1) t (by omega)
  dsimp only at hinner
  have hpow_eq : (1 - ρ) ^ (t + 1) * ((1 - ρ) ^ (v + 2 * τ + 1 + 1))⁻¹ =
      ((1 - ρ) ^ (2 * τ + 1))⁻¹ * (1 - ρ) ^ (t - v) := by
    have h1 : (1 - ρ) ^ (t + 1) = (1 - ρ) ^ (t - v) * (1 - ρ) ^ (v + 1) := by
      rw [← pow_add, show t - v + (v + 1) = t + 1 by omega]
    have h2 : (1 - ρ) ^ (v + 2 * τ + 1 + 1) = (1 - ρ) ^ (2 * τ + 1) * (1 - ρ) ^ (v + 1) := by
      rw [← pow_add, show 2 * τ + 1 + (v + 1) = v + 2 * τ + 1 + 1 by omega]
    rw [h1, h2]; field_simp [h1ρ_pos.ne']
  have hdiff : ((v + 2 * τ + 1 - (v + 1) : ℕ) : ℝ) = 2 * (τ : ℝ) := by
    rw [show v + 2 * τ + 1 - (v + 1) = 2 * τ by omega, Nat.cast_mul, Nat.cast_ofNat]
  rw [hpow_eq, hdiff] at hinner; rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hinner.trans_eq (by ring)) (hb v)

private lemma half_strong_mul_norm_sq_le_bregman {n p : ℕ} (hn : 0 < n) {L μ : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hstrong : StrongConvexOn Set.univ μ (TauCeti.finiteSumObj f))
    (x xStar : EuclideanSpace ℝ (Fin p)) :
    μ / 2 * ‖x - xStar‖ ^ 2 ≤ bregmanDivergence (TauCeti.finiteSumObj f) x xStar := by
  have hF := (TauCeti.hasLipschitzGrad_finiteSumObj hn hsmooth).hasFDerivAt xStar
  have hsc := hstrong.add_inner_add_half_le_of_hasFDerivAt hF x
  have hbd := hF.bregmanDivergence_eq x; rw [innerSL_apply_apply] at hbd; linarith

private lemma bregmanDivergence_finiteSumObj_nonneg {n p : ℕ} (hn : 0 < n) {L : ℝ} (hL : 0 < L)
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hf_conv : ∀ i : Fin n, ConvexOn ℝ Set.univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i))
    (x xStar : EuclideanSpace ℝ (Fin p)) :
    0 ≤ bregmanDivergence (TauCeti.finiteSumObj f) x xStar := by
  have := lemma_l_smooth_ineq hn hf_conv hsmooth x xStar
  nlinarith [show 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x - g i xStar‖ ^ 2 by positivity]

end DelayAndSeriesHelpers

section MasterInequality

/-- **Appendix C.2 Master Inequality (Eq. (57)).** One-step recursion for the virtual iterate
variance `a_t := 𝔼 ‖x_t - x*‖ ^ 2` in terms of past gradient mappings and past Bregman
divergences. -/
theorem eq_master_ineq {Ω : Type*} {mΩ : MeasurableSpace Ω} {μM : Measure Ω} {n p τ : ℕ}
    (hn : 0 < n) (hp : 0 < p) (sched : AsyncSchedule Ω μM n p τ)
    (P : Finpartition (Finset.univ : Finset (Fin p))) {L μ β : ℝ} (hμ : 0 < μ) (hβ : 0 < β)
    (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hf_conv : ∀ i : Fin n, ConvexOn ℝ Set.univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hstrong : StrongConvexOn Set.univ μ (TauCeti.finiteSumObj f))
    {hBlock : ∀ B : Finset (Fin p), EuclideanSpace ℝ B → EReal}
    (hprop : ∀ B ∈ P.parts, TauCeti.IsProper (hBlock B))
    (hlsc : ∀ B ∈ P.parts, LowerSemicontinuous (hBlock B))
    (hconv : ∀ B ∈ P.parts, Convex ℝ {q : EuclideanSpace ℝ B × ℝ | hBlock B q.1 ≤ q.2})
    (γNN : ℝ≥0) (x₀ : EuclideanSpace ℝ (Fin p)) {α₀ : Fin n → EuclideanSpace ℝ (Fin p)}
    (hα₀_supp : ∀ i : Fin n, ∀ b : Fin p, b ∉ gradSupport g i → α₀ i b = 0) (t : ℕ) :
    let xStar := optMinimizer f (blockSepFun P hBlock)
    let γ : ℝ := (γNN : ℝ)
    let a := fun k ↦ ∫ ω, ‖asyncVirtualIterate sched P g hBlock γNN x₀ α₀ ω k - xStar‖ ^ 2 ∂μM
    let b := fun k ↦ ∫ ω, bregmanDivergence (TauCeti.finiteSumObj f)
      (asyncReadIterate sched P g hBlock γNN x₀ α₀ ω k) xStar ∂μM
    let G := fun k ↦ ∫ ω, ‖asyncGradMapping sched P g hBlock γNN x₀ α₀ ω k‖ ^ 2 ∂μM
    let H := ∑ u ∈ Finset.range t, (1 - (n : ℝ)⁻¹) ^ (t - 2 * τ - u - 1) * b u
    let eTilde0 : ℝ := (2 * L)⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖α₀ i - g i xStar‖ ^ 2)
    a (t + 1) ≤ (1 - γ * μ / 2) * a t +
      (4 * γ ^ 2 * L / β) * (1 - (n : ℝ)⁻¹) ^ (t - τ) * eTilde0 +
      γ ^ 2 * (β - 1 + Real.sqrt (sparsityDelta P g) * (τ : ℝ)) * G t +
      (γ ^ 2 * Real.sqrt (sparsityDelta P g) +
        γ ^ 3 * μ * (1 + Real.sqrt (sparsityDelta P g) * (τ : ℝ))) *
          ∑ u ∈ Finset.Ico (t - τ) t, G u -
      2 * γ * b t + (4 * γ ^ 2 * L / β) * b t + (4 * γ ^ 2 * L / (β * (n : ℝ))) * H := by
  intro xStar γ a b G H eTilde0
  have := sched.isProbabilityMeasure_of_pos hn
  have hL : 0 < L := (pos_L_and_kappa_ge hn hp hμ hsmooth hstrong).1
  rcases eq_or_ne γNN 0 with rfl | hγ0
  · have ha_eq : a (t + 1) = a t := by
      dsimp [a]; refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      simp [asyncVirtualIterate_succ]
    simp [ha_eq, show γ = 0 from rfl]
  · have hγ_pos : 0 < γNN := pos_iff_ne_zero.2 hγ0
    have hγ_real : 0 < γ := NNReal.coe_pos.2 hγ_pos
    have hcnt : ∀ B ∈ P.parts, 0 < blockCount P g B := fun _ hB ↦
      blockCount_pos_of_strongConvex hμ (fun i ↦ (hsmooth i).hasFDerivAt) hstrong hB
    obtain ⟨hxStar_dom, hxStar_min⟩ := optMinimizer_spec
      (existsUnique_opt_minimizer hn hsmooth hμ hstrong (isProper_blockSepFun P hprop)
        (lowerSemicontinuous_blockSepFun P (fun B hB _ ↦ (hprop B hB).ne_bot _) hlsc)
        (convex_epigraph_blockSepFun P (fun B hB _ ↦ (hprop B hB).ne_bot _) hconv)).exists
    have hderiv : ∀ i z, HasFDerivAt (f i) (innerSL ℝ (g i z)) z :=
      fun i ↦ (hsmooth i).hasFDerivAt
    have hα₀ : ∀ i : Fin n, blockProj (extSupport P g i) (α₀ i) = α₀ i :=
      blockProj_extSupport_of_gradSupport P g α₀ hα₀_supp
    let xHat := asyncReadIterate sched P g hBlock γNN x₀ α₀
    let aRead := asyncAlphaRead sched P g hBlock γNN x₀ α₀
    let xVirt := asyncVirtualIterate sched P g hBlock γNN x₀ α₀
    let gm := asyncGradMapping sched P g hBlock γNN x₀ α₀
    let vHat := asyncGradEst sched P g hBlock γNN x₀ α₀
    let wStar := fun ω ↦ reweightedBlockMap P g (sched.idx t ω) (TauCeti.finiteSumGrad g xStar)
    let T₁ (ω : Ω) := (1 - γ * μ / 2) * ‖xVirt ω t - xStar‖ ^ 2
    let T₂ (ω : Ω) := 2 * γ * ⟪gm ω t, xHat ω t - xVirt ω t⟫_ℝ
    let T₃ (ω : Ω) := γ ^ 2 * (β - 1) * ‖gm ω t‖ ^ 2
    let T₄ (ω : Ω) := γ ^ 2 / β * ‖vHat ω t - wStar ω‖ ^ 2
    let T₅ (ω : Ω) := γ * μ * ‖xHat ω t - xVirt ω t‖ ^ 2
    let T₆ (ω : Ω) := 2 * γ *
      (⟪vHat ω t - wStar ω, xHat ω t - xStar⟫_ℝ - μ / 2 * ‖xHat ω t - xStar‖ ^ 2)
    have hpt (ω : Ω) : ‖xVirt ω (t + 1) - xStar‖ ^ 2 ≤
        T₁ ω + T₂ ω + T₃ ω + T₄ ω + T₅ ω - T₆ ω := by
      have hid : ‖xVirt ω (t + 1) - xStar‖ ^ 2 = ‖xVirt ω t - xStar‖ ^ 2 +
          γ ^ 2 * ‖gm ω t‖ ^ 2 - 2 * γ * ⟪gm ω t, xHat ω t - xStar⟫_ℝ +
          2 * γ * ⟪gm ω t, xHat ω t - xVirt ω t⟫_ℝ := by
        rw [show xVirt ω (t + 1) - xStar = (xVirt ω t - xStar) - γ • gm ω t by
            dsimp [xVirt]; rw [asyncVirtualIterate_succ]; abel,
          norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hγ_real.le, mul_pow,
          real_inner_smul_right, show ⟪xVirt ω t - xStar, gm ω t⟫_ℝ =
            ⟪gm ω t, xHat ω t - xStar⟫_ℝ - ⟪gm ω t, xHat ω t - xVirt ω t⟫_ℝ by
            rw [real_inner_comm, ← inner_sub_right]; congr 1; abel]
        ring
      have hgm_ge := lemma_gradient_mapping_1 hn P f g hcnt hf_conv hderiv hprop hlsc hconv
        hxStar_dom hxStar_min hγ_pos hβ (sched.idx t ω) (xHat ω t) (vHat ω t)
      dsimp only at hgm_ge
      rw [← asyncGradMapping_apply sched P g hBlock γNN x₀ α₀ ω t] at hgm_ge
      have hgm_mul := mul_le_mul_of_nonneg_left hgm_ge (by positivity : 0 ≤ 2 * γ)
      have htri : ‖xVirt ω t - xStar‖ ^ 2 ≤
          2 * ‖xHat ω t - xVirt ω t‖ ^ 2 + 2 * ‖xHat ω t - xStar‖ ^ 2 := by
        have hsub : xVirt ω t - xStar = (xVirt ω t - xHat ω t) + (xHat ω t - xStar) := by abel
        rw [hsub, norm_sub_rev (xHat ω t) (xVirt ω t)]
        linarith [norm_add_sq_real (xVirt ω t - xHat ω t) (xHat ω t - xStar),
          norm_sub_sq_real (xVirt ω t - xHat ω t) (xHat ω t - xStar),
          sq_nonneg ‖(xVirt ω t - xHat ω t) - (xHat ω t - xStar)‖]
      have htri_mul := mul_le_mul_of_nonneg_left htri (by positivity : 0 ≤ γ * μ / 2)
      have h_alg : 2 * γ * (-(γ : ℝ) / 2 * (β - 2) * ‖gm ω t‖ ^ 2 -
          γ / (2 * β) * ‖vHat ω t - wStar ω‖ ^ 2 + ⟪vHat ω t - wStar ω, xHat ω t - xStar⟫_ℝ) =
          -(γ ^ 2 * (β - 2) * ‖gm ω t‖ ^ 2) - γ ^ 2 / β * ‖vHat ω t - wStar ω‖ ^ 2 +
            2 * γ * ⟪vHat ω t - wStar ω, xHat ω t - xStar⟫_ℝ := by
        field_simp [hβ.ne']
      dsimp only [T₁, T₂, T₃, T₄, T₅, T₆, wStar] at hgm_mul ⊢; linarith
    have hi0 := integrable_comp_asyncPre sched P g hBlock γNN x₀ α₀ (fun _ _ x ↦ ‖x - xStar‖ ^ 2)
      (t + 1)
    have hi1 : Integrable T₁ μM := (integrable_comp_asyncPre sched P g hBlock γNN x₀ α₀
      (fun _ _ x ↦ ‖x - xStar‖ ^ 2) t).const_mul (1 - γ * μ / 2)
    have hi2 : Integrable T₂ μM := (integrable_comp_asyncPost sched P g hBlock γNN x₀ α₀
      (fun xr _ xv g_m _ ↦ ⟪g_m, xr - xv⟫_ℝ) t).const_mul (2 * γ)
    have hi3 : Integrable T₃ μM := (integrable_comp_asyncPost sched P g hBlock γNN x₀ α₀
      (fun _ _ _ g_m _ ↦ ‖g_m‖ ^ 2) t).const_mul (γ ^ 2 * (β - 1))
    have hi4 : Integrable T₄ μM := ((integrable_comp_asyncPost sched P g hBlock γNN x₀ α₀
      (fun xr ar _ _ i ↦ ‖sparseGradEst P g i xr ar -
        reweightedBlockMap P g i (TauCeti.finiteSumGrad g xStar)‖ ^ 2) t).const_mul
      (γ ^ 2 / β)).congr (ae_of_all _ fun ω ↦ by
        dsimp [T₄, wStar, xHat, aRead, vHat]; rw [asyncGradEst_apply])
    have hi5 : Integrable T₅ μM := (integrable_comp_asyncPre sched P g hBlock γNN x₀ α₀
      (fun xr _ xv ↦ ‖xr - xv‖ ^ 2) t).const_mul (γ * μ)
    have hi6 : Integrable T₆ μM := ((integrable_comp_asyncPost sched P g hBlock γNN x₀ α₀
      (fun xr ar _ _ i ↦ ⟪sparseGradEst P g i xr ar -
        reweightedBlockMap P g i (TauCeti.finiteSumGrad g xStar), xr - xStar⟫_ℝ -
        μ / 2 * ‖xr - xStar‖ ^ 2) t).const_mul (2 * γ)).congr (ae_of_all _ fun ω ↦ by
        dsimp [T₆, wStar, xHat, aRead, vHat]; rw [asyncGradEst_apply])
    have hi12 : Integrable (fun ω ↦ T₁ ω + T₂ ω) μM := hi1.add hi2
    have hi123 : Integrable (fun ω ↦ T₁ ω + T₂ ω + T₃ ω) μM := hi12.add hi3
    have hi1234 : Integrable (fun ω ↦ T₁ ω + T₂ ω + T₃ ω + T₄ ω) μM := hi123.add hi4
    have hi12345 : Integrable (fun ω ↦ T₁ ω + T₂ ω + T₃ ω + T₄ ω + T₅ ω) μM := hi1234.add hi5
    have hi_sum : Integrable (fun ω ↦ T₁ ω + T₂ ω + T₃ ω + T₄ ω + T₅ ω - T₆ ω) μM :=
      hi12345.sub hi6
    have hint_pt : a (t + 1) ≤ (∫ ω, T₁ ω ∂μM) + (∫ ω, T₂ ω ∂μM) + (∫ ω, T₃ ω ∂μM) +
        (∫ ω, T₄ ω ∂μM) + (∫ ω, T₅ ω ∂μM) - (∫ ω, T₆ ω ∂μM) := by
      refine (integral_mono hi0 hi_sum hpt).trans_eq ?_
      rw [integral_sub hi12345 hi6, integral_add hi1234 hi5, integral_add hi123 hi4,
        integral_add hi12 hi3, integral_add hi1 hi2]
    have hT₁ : ∫ ω, T₁ ω ∂μM = (1 - γ * μ / 2) * a t := integral_const_mul _ _
    have hT₂ : ∫ ω, T₂ ω ∂μM = 2 * γ * ∫ ω, ⟪gm ω t, xHat ω t - xVirt ω t⟫_ℝ ∂μM :=
      integral_const_mul _ _
    have hT₃ : ∫ ω, T₃ ω ∂μM = γ ^ 2 * (β - 1) * G t := integral_const_mul _ _
    have hT₄ : ∫ ω, T₄ ω ∂μM = (γ ^ 2 / β) * ∫ ω, ‖vHat ω t - wStar ω‖ ^ 2 ∂μM :=
      integral_const_mul _ _
    have hT₅ : ∫ ω, T₅ ω ∂μM = (γ * μ) * ∫ ω, ‖xHat ω t - xVirt ω t‖ ^ 2 ∂μM :=
      integral_const_mul _ _
    have hT₆ : ∫ ω, T₆ ω ∂μM = 2 * γ * ∫ ω, (⟪vHat ω t - wStar ω, xHat ω t - xStar⟫_ℝ -
        μ / 2 * ‖xHat ω t - xStar‖ ^ 2) ∂μM := integral_const_mul _ _
    have hv_raw (ω : Ω) : sparseGradEst P g (sched.idx t ω)
        (asyncReadIterate sched P g hBlock γNN x₀ α₀ ω t)
        (asyncAlphaRead sched P g hBlock γNN x₀ α₀ ω t) = vHat ω t :=
      (asyncGradEst_apply sched P g hBlock γNN x₀ α₀ ω t).symm
    have h_unb_eq : b t ≤ ∫ ω, (⟪vHat ω t - wStar ω, xHat ω t - xStar⟫_ℝ -
        μ / 2 * ‖xHat ω t - xStar‖ ^ 2) ∂μM := by
      have heq := integral_comp_asyncPre_idx_eq sched P g hBlock γNN x₀ α₀
        (fun xr ar _ i ↦ ⟪sparseGradEst P g i xr ar -
          reweightedBlockMap P g i (TauCeti.finiteSumGrad g xStar), xr - xStar⟫_ℝ -
          μ / 2 * ‖xr - xStar‖ ^ 2) t
      simp_rw [hv_raw] at heq; dsimp only [xHat, wStar]; rw [heq]
      refine integral_mono
        (integrable_comp_asyncPre sched P g hBlock γNN x₀ α₀
          (fun xr _ _ ↦ bregmanDivergence (TauCeti.finiteSumObj f) xr xStar) t)
        (integrable_comp_asyncPre sched P g hBlock γNN x₀ α₀ (fun xr ar _ ↦
          (n : ℝ)⁻¹ * ∑ i : Fin n, (⟪sparseGradEst P g i xr ar -
            reweightedBlockMap P g i (TauCeti.finiteSumGrad g xStar), xr - xStar⟫_ℝ -
            μ / 2 * ‖xr - xStar‖ ^ 2)) t) fun ω ↦ ?_
      have havg : (n : ℝ)⁻¹ * ∑ i : Fin n, (⟪sparseGradEst P g i (xHat ω t) (aRead ω t) -
          reweightedBlockMap P g i (TauCeti.finiteSumGrad g xStar), xHat ω t - xStar⟫_ℝ -
          μ / 2 * ‖xHat ω t - xStar‖ ^ 2) =
          ⟪TauCeti.finiteSumGrad g (xHat ω t) - TauCeti.finiteSumGrad g xStar,
            xHat ω t - xStar⟫_ℝ - μ / 2 * ‖xHat ω t - xStar‖ ^ 2 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_pos.2 hn).ne', one_mul,
          ← sum_inner, ← real_inner_smul_left, Finset.sum_sub_distrib, smul_sub,
          sparseGradEst_avg_eq hn P g hcnt (xHat ω t) (aRead ω t),
          lemma_unbiasedness_map hn P g hcnt (TauCeti.finiteSumGrad g xStar)]
      rw [havg]
      have hnes := lemma_nesterov_ineq
        (TauCeti.hasLipschitzGrad_finiteSumObj hn hsmooth).hasFDerivAt hstrong (xHat ω t) xStar
      rw [norm_sub_rev xStar (xHat ω t),
        ← neg_sub (TauCeti.finiteSumGrad g (xHat ω t)) (TauCeti.finiteSumGrad g xStar),
        ← neg_sub (xHat ω t) xStar, inner_neg_neg] at hnes
      linarith
    have h_var_le : ∫ ω, ‖vHat ω t - wStar ω‖ ^ 2 ∂μM ≤
        4 * L * b t + 2 * ((2 * L / (n : ℝ)) * H +
          (1 - (n : ℝ)⁻¹) ^ (t - τ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖α₀ i - g i xStar‖ ^ 2)) := by
      have heq1 := integral_comp_asyncPre_idx_eq sched P g hBlock γNN x₀ α₀
        (fun xr ar _ i ↦ ‖sparseGradEst P g i xr ar -
          reweightedBlockMap P g i (TauCeti.finiteSumGrad g xStar)‖ ^ 2) t
      simp_rw [hv_raw] at heq1
      have hiA : Integrable (fun ω ↦ 4 * L * bregmanDivergence (TauCeti.finiteSumObj f)
          (xHat ω t) xStar) μM := (integrable_comp_asyncPre sched P g hBlock γNN x₀ α₀
        (fun xr _ _ ↦ bregmanDivergence (TauCeti.finiteSumObj f) xr xStar) t).const_mul (4 * L)
      have hiB : Integrable (fun ω ↦ 2 * ((n : ℝ)⁻¹ *
          ∑ i : Fin n, ‖aRead ω t i - g i xStar‖ ^ 2)) μM :=
        (integrable_comp_asyncPre sched P g hBlock γNN x₀ α₀
          (fun _ ar _ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖ar i - g i xStar‖ ^ 2) t).const_mul 2
      have hiAB : Integrable (fun ω ↦ 4 * L * bregmanDivergence (TauCeti.finiteSumObj f)
          (xHat ω t) xStar + 2 * ((n : ℝ)⁻¹ *
          ∑ i : Fin n, ‖aRead ω t i - g i xStar‖ ^ 2)) μM := hiA.add hiB
      have hvar_int : ∫ ω, (n : ℝ)⁻¹ * ∑ i : Fin n, ‖sparseGradEst P g i (xHat ω t) (aRead ω t) -
          reweightedBlockMap P g i (TauCeti.finiteSumGrad g xStar)‖ ^ 2 ∂μM ≤
          4 * L * b t + 2 * ∫ ω, (n : ℝ)⁻¹ * ∑ i : Fin n, ‖aRead ω t i - g i xStar‖ ^ 2 ∂μM := by
        have hm := integral_mono (integrable_comp_asyncPre sched P g hBlock γNN x₀ α₀
          (fun xr ar _ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖sparseGradEst P g i xr ar -
            reweightedBlockMap P g i (TauCeti.finiteSumGrad g xStar)‖ ^ 2) t)
          hiAB fun ω ↦ lemma_variance hn P hcnt hf_conv hsmooth
            (asyncAlphaRead_mem_extSupport sched P g hBlock γNN x₀ α₀ hα₀_supp ω t)
            (xHat ω t) xStar
        have hA_eq : ∫ ω, 4 * L * bregmanDivergence (TauCeti.finiteSumObj f)
            (xHat ω t) xStar ∂μM = 4 * L * b t := integral_const_mul _ _
        have hB_eq : ∫ ω, 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖aRead ω t i - g i xStar‖ ^ 2) ∂μM =
            2 * ∫ ω, (n : ℝ)⁻¹ * ∑ i : Fin n, ‖aRead ω t i - g i xStar‖ ^ 2 ∂μM :=
          integral_const_mul _ _
        rw [integral_add hiA hiB, hA_eq, hB_eq] at hm; exact hm
      have heq2 := integral_comp_asyncPre_idx_eq sched P g hBlock γNN x₀ α₀
        (fun _ ar _ i ↦ ‖ar i - g i xStar‖ ^ 2) t
      have h1080 := eq_1080_bound sched P f g hf_conv hsmooth hBlock γNN x₀ hα₀_supp xStar t
      dsimp only [wStar]; rw [heq1]; rw [← heq2] at hvar_int; linarith
    have hu1 := mul_le_mul_of_nonneg_left h_unb_eq (by positivity : 0 ≤ 2 * γ)
    have hu2 : γ ^ 2 / β * ∫ ω, ‖vHat ω t - wStar ω‖ ^ 2 ∂μM ≤ (4 * γ ^ 2 * L / β) * b t +
        (4 * γ ^ 2 * L / (β * (n : ℝ))) * H +
        (4 * γ ^ 2 * L / β) * (1 - (n : ℝ)⁻¹) ^ (t - τ) * eTilde0 :=
      (mul_le_mul_of_nonneg_left h_var_le (by positivity : 0 ≤ γ ^ 2 / β)).trans_eq (by
        dsimp [eTilde0]; field_simp [hL.ne', hβ.ne', (Nat.cast_pos.2 hn).ne']; ring)
    have h1074 := eq_1074_bound sched P g hBlock γNN x₀ α₀ hprop hlsc hconv hα₀ t
    have h1075 := eq_1075_bound sched P g hBlock γNN x₀ α₀ hprop hlsc hconv hα₀ t
    have hu3 : γ * μ * ∫ ω, ‖xHat ω t - xVirt ω t‖ ^ 2 ∂μM ≤
        γ ^ 3 * μ * (1 + Real.sqrt (sparsityDelta P g) * (τ : ℝ)) *
          ∑ u ∈ Finset.Ico (t - τ) t, G u :=
      (mul_le_mul_of_nonneg_left h1074 (by positivity : 0 ≤ γ * μ)).trans_eq (by
        dsimp [γ, G]; ring)
    have hu4 : 2 * γ * ∫ ω, ⟪gm ω t, xHat ω t - xVirt ω t⟫_ℝ ∂μM ≤
        γ ^ 2 * Real.sqrt (sparsityDelta P g) * ∑ u ∈ Finset.Ico (t - τ) t, G u +
        γ ^ 2 * (Real.sqrt (sparsityDelta P g) * (τ : ℝ)) * G t :=
      (mul_le_mul_of_nonneg_left h1075 (by positivity : 0 ≤ 2 * γ)).trans_eq (by
        dsimp [γ, G]; ring)
    dsimp only [a, b, G, H, xHat, xVirt, gm, vHat, wStar] at *
    linarith [hint_pt, hT₁, hT₂, hT₃, hT₄, hT₅, hT₆, hu1, hu2, hu3, hu4]

end MasterInequality

section LyapunovRecursion

/-- **Appendix C.2 Lyapunov Recursion (Eqs. (60) and (74)).** Under the delay and step-size
hypotheses of Theorem 2, the auxiliary Lyapunov sequence `L_t` satisfies a geometric contraction
with an additional `γ * b_t` Bregman term on the left-hand side and `A ≤ γ * n`. -/
theorem eq_rec_lyapunov {Ω : Type*} {mΩ : MeasurableSpace Ω} {μM : Measure Ω} {n p τ : ℕ}
    (hn : 0 < n) (hp : 0 < p) (sched : AsyncSchedule Ω μM n p τ)
    (P : Finpartition (Finset.univ : Finset (Fin p))) {L μ a : ℝ} (hμ : 0 < μ)
    (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hf_conv : ∀ i : Fin n, ConvexOn ℝ Set.univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hstrong : StrongConvexOn Set.univ μ (TauCeti.finiteSumObj f))
    {hBlock : ∀ B : Finset (Fin p), EuclideanSpace ℝ B → EReal}
    (hprop : ∀ B ∈ P.parts, TauCeti.IsProper (hBlock B))
    (hlsc : ∀ B ∈ P.parts, LowerSemicontinuous (hBlock B))
    (hconv : ∀ B ∈ P.parts, Convex ℝ {q : EuclideanSpace ℝ B × ℝ | hBlock B q.1 ≤ q.2})
    (hτ : (τ : ℝ) ≤ 1 / (10 * Real.sqrt (sparsityDelta P g)))
    (ha_pos : 0 < a) (ha_le : a ≤ 1 / 36) (ha_tau : a * (τ : ℝ) ≤ (L / μ) / 6)
    (γNN : ℝ≥0) (hγ : (γNN : ℝ) = a / L)
    (x₀ : EuclideanSpace ℝ (Fin p)) {α₀ : Fin n → EuclideanSpace ℝ (Fin p)}
    (hα₀_supp : ∀ i : Fin n, ∀ b : Fin p, b ∉ gradSupport g i → α₀ i b = 0) (t : ℕ) :
    let xStar := optMinimizer f (blockSepFun P hBlock)
    let γ : ℝ := (γNN : ℝ)
    let ρ : ℝ := 1 / (4 * (n : ℝ))
    let q : ℝ := (1 - (n : ℝ)⁻¹) / (1 - ρ)
    let aSeq := fun k ↦ ∫ ω, ‖asyncVirtualIterate sched P g hBlock γNN x₀ α₀ ω k - xStar‖ ^ 2 ∂μM
    let bSeq := fun k ↦ ∫ ω, bregmanDivergence (TauCeti.finiteSumObj f)
      (asyncReadIterate sched P g hBlock γNN x₀ α₀ ω k) xStar ∂μM
    let Lfn := fun k ↦ ∑ u ∈ Finset.range (k + 1), (1 - ρ) ^ (k - u) * aSeq u
    let A : ℝ := 8 * γ ^ 2 * L * ((1 - ρ) ^ (τ + 1))⁻¹ * ((τ : ℝ) + 1 + (1 - q)⁻¹)
    let eTilde0 : ℝ := (2 * L)⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖α₀ i - g i xStar‖ ^ 2)
    0 ≤ A ∧ A ≤ γ * (n : ℝ) ∧
      γ * bSeq t + Lfn (t + 1) ≤
        (1 - ρ) ^ (t + 1) * (aSeq 0 + A * eTilde0) + (1 - γ * μ / 2) * Lfn t := by
  intro xStar γ ρ q aSeq bSeq Lfn A eTilde0
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hL : 0 < L := (pos_L_and_kappa_ge hn hp hμ hsmooth hstrong).1
  have hγ_pos : 0 < γ := by dsimp [γ]; rw [hγ]; positivity
  have hcnt : ∀ B ∈ P.parts, 0 < blockCount P g B := fun _ hB ↦
    blockCount_pos_of_strongConvex hμ (fun i ↦ (hsmooth i).hasFDerivAt) hstrong hB
  obtain ⟨hΔ_pos, hτ_le_n, hsmall⟩ := tau_bounds_of_sparsity hn hp P hcnt hτ
  have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hρ_le : ρ ≤ 1 / 4 := by
    dsimp [ρ]; rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have h1ρ_pos : 0 < 1 - ρ := by linarith
  obtain ⟨_, hq_lt, h1q_le⟩ := inv_one_sub_q_le hn
  have h1q : (1 - q)⁻¹ ≤ 4 * (n : ℝ) / 3 := by dsimp [q, ρ]; exact h1q_le
  have h1q_nn : 0 ≤ (1 - q)⁻¹ := inv_nonneg.2 (by dsimp [q, ρ]; linarith [hq_lt])
  have hpow1 : ((1 - ρ) ^ (τ + 1))⁻¹ ≤ 4 / 3 := by
    have := inv_one_sub_rho_pow_le hn (k := 1) (by omega) hτ_le_n hsmall; rwa [one_mul] at this
  have hpow2 : ((1 - ρ) ^ (2 * τ + 1))⁻¹ ≤ 4 / 3 :=
    inv_one_sub_rho_pow_le hn (k := 2) (by omega) hτ_le_n hsmall
  have hA_le : A ≤ γ * (n : ℝ) := by
    have hbr : (τ : ℝ) + 1 + (1 - q)⁻¹ ≤ 7 * (n : ℝ) / 3 := by
      rcases lt_or_ge n 10 with hlt | hge
      · simp only [hsmall hlt, Nat.cast_zero, zero_add]; linarith
      · have : (10 : ℝ) ≤ n := by exact_mod_cast hge
        linarith
    have h8_le : 8 * ((1 - ρ) ^ (τ + 1))⁻¹ ≤ 8 * (4 / 3) :=
      mul_le_mul_of_nonneg_left hpow1 (by norm_num)
    have h8 : 8 * ((1 - ρ) ^ (τ + 1))⁻¹ * ((τ : ℝ) + 1 + (1 - q)⁻¹) ≤ 26 * (n : ℝ) := by
      linarith [mul_le_mul h8_le hbr (by positivity) (by norm_num)]
    have hγL : γ * L = a := by dsimp [γ]; rw [hγ]; field_simp [hL.ne']
    have h26 : 26 * γ ^ 2 * L * (n : ℝ) ≤ γ * (n : ℝ) := by
      rw [show 26 * γ ^ 2 * L * (n : ℝ) = (26 * (γ * L)) * (γ * (n : ℝ)) by ring, hγL]
      nlinarith [mul_nonneg hγ_pos.le hn_pos.le]
    have hA_eq : A = γ ^ 2 * L * (8 * ((1 - ρ) ^ (τ + 1))⁻¹ * ((τ : ℝ) + 1 + (1 - q)⁻¹)) := by
      dsimp [A]; ring
    nlinarith [mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ γ ^ 2 * L)]
  refine ⟨by dsimp [A]; positivity, hA_le, ?_⟩
  let GSeq := fun k ↦ ∫ ω, ‖asyncGradMapping sched P g hBlock γNN x₀ α₀ ω k‖ ^ 2 ∂μM
  have hb_nn (k : ℕ) : 0 ≤ bSeq k := integral_nonneg fun _ ↦
    bregmanDivergence_finiteSumObj_nonneg hn hL hf_conv hsmooth _ xStar
  have hG_nn (k : ℕ) : 0 ≤ GSeq k := integral_nonneg fun _ ↦ sq_nonneg _
  have he0_nn : 0 ≤ eTilde0 := by dsimp [eTilde0]; positivity
  have hL_split : Lfn (t + 1) = (1 - ρ) ^ (t + 1) * aSeq 0 +
      ∑ u ∈ Finset.range (t + 1), (1 - ρ) ^ (t - u) * aSeq (u + 1) := by
    dsimp [Lfn]; rw [Finset.sum_range_succ', Nat.sub_zero, add_comm]
    congr 1; exact Finset.sum_congr rfl fun u _ ↦ by rw [Nat.succ_sub_succ_eq_sub]
  have hmaster (u : ℕ) : aSeq (u + 1) ≤ (1 - γ * μ / 2) * aSeq u +
      (8 * γ ^ 2 * L) * (1 - (n : ℝ)⁻¹) ^ (u - τ) * eTilde0 +
      γ ^ 2 * (-1 / 2 + Real.sqrt (sparsityDelta P g) * (τ : ℝ)) * GSeq u +
      (γ ^ 2 * Real.sqrt (sparsityDelta P g) +
        γ ^ 3 * μ * (1 + Real.sqrt (sparsityDelta P g) * (τ : ℝ))) *
          ∑ v ∈ Finset.Ico (u - τ) u, GSeq v +
      (-2 * γ + 8 * γ ^ 2 * L) * bSeq u +
      (8 * γ ^ 2 * L / (n : ℝ)) *
        ∑ v ∈ Finset.range u, (1 - (n : ℝ)⁻¹) ^ (u - 2 * τ - v - 1) * bSeq v := by
    have hm := eq_master_ineq hn hp sched P hμ (by norm_num : (0 : ℝ) < 1 / 2) f g hf_conv
      hsmooth hstrong hprop hlsc hconv γNN x₀ hα₀_supp u
    have h4 : 4 * γ ^ 2 * L / (1 / 2 : ℝ) = 8 * γ ^ 2 * L := by ring
    have h4n : 4 * γ ^ 2 * L / (1 / 2 * (n : ℝ)) = 8 * γ ^ 2 * L / (n : ℝ) := by
      field_simp [hn_pos.ne']; ring
    have hbc : (1 / 2 : ℝ) - 1 + Real.sqrt (sparsityDelta P g) * (τ : ℝ) =
        -1 / 2 + Real.sqrt (sparsityDelta P g) * (τ : ℝ) := by ring
    dsimp only [aSeq, bSeq, GSeq, γ, eTilde0, xStar] at hm h4 h4n ⊢
    rw [h4, h4n, hbc] at hm; linarith
  have hsum_master :
      ∑ u ∈ Finset.range (t + 1), (1 - ρ) ^ (t - u) * aSeq (u + 1) ≤
        (1 - γ * μ / 2) * Lfn t +
        (8 * γ ^ 2 * L * eTilde0) *
          ∑ u ∈ Finset.range (t + 1), (1 - ρ) ^ (t - u) * (1 - (n : ℝ)⁻¹) ^ (u - τ) +
        γ ^ 2 * (-1 / 2 + Real.sqrt (sparsityDelta P g) * (τ : ℝ)) *
          ∑ u ∈ Finset.range (t + 1), (1 - ρ) ^ (t - u) * GSeq u +
        (γ ^ 2 * Real.sqrt (sparsityDelta P g) +
          γ ^ 3 * μ * (1 + Real.sqrt (sparsityDelta P g) * (τ : ℝ))) *
          ∑ u ∈ Finset.range (t + 1), (1 - ρ) ^ (t - u) * ∑ v ∈ Finset.Ico (u - τ) u, GSeq v +
        (-2 * γ + 8 * γ ^ 2 * L) *
          ∑ u ∈ Finset.range (t + 1), (1 - ρ) ^ (t - u) * bSeq u +
        (8 * γ ^ 2 * L / (n : ℝ)) *
          ∑ u ∈ Finset.range (t + 1), (1 - ρ) ^ (t - u) *
            ∑ v ∈ Finset.range u, (1 - (n : ℝ)⁻¹) ^ (u - 2 * τ - v - 1) * bSeq v := by
    refine (Finset.sum_le_sum fun u (_ : u ∈ Finset.range (t + 1)) ↦
      mul_le_mul_of_nonneg_left (hmaster u) (pow_nonneg h1ρ_pos.le (t - u))).trans_eq ?_
    simp_rw [show ∀ u, (1 - ρ) ^ (t - u) * ((1 - γ * μ / 2) * aSeq u +
        (8 * γ ^ 2 * L) * (1 - (n : ℝ)⁻¹) ^ (u - τ) * eTilde0 +
        γ ^ 2 * (-1 / 2 + Real.sqrt (sparsityDelta P g) * (τ : ℝ)) * GSeq u +
        (γ ^ 2 * Real.sqrt (sparsityDelta P g) +
          γ ^ 3 * μ * (1 + Real.sqrt (sparsityDelta P g) * (τ : ℝ))) *
            ∑ v ∈ Finset.Ico (u - τ) u, GSeq v +
        (-2 * γ + 8 * γ ^ 2 * L) * bSeq u + (8 * γ ^ 2 * L / (n : ℝ)) *
          ∑ v ∈ Finset.range u, (1 - (n : ℝ)⁻¹) ^ (u - 2 * τ - v - 1) * bSeq v) =
      (1 - γ * μ / 2) * ((1 - ρ) ^ (t - u) * aSeq u) +
      (8 * γ ^ 2 * L * eTilde0) * ((1 - ρ) ^ (t - u) * (1 - (n : ℝ)⁻¹) ^ (u - τ)) +
      γ ^ 2 * (-1 / 2 + Real.sqrt (sparsityDelta P g) * (τ : ℝ)) * ((1 - ρ) ^ (t - u) * GSeq u) +
      (γ ^ 2 * Real.sqrt (sparsityDelta P g) +
        γ ^ 3 * μ * (1 + Real.sqrt (sparsityDelta P g) * (τ : ℝ))) *
          ((1 - ρ) ^ (t - u) * ∑ v ∈ Finset.Ico (u - τ) u, GSeq v) +
      (-2 * γ + 8 * γ ^ 2 * L) * ((1 - ρ) ^ (t - u) * bSeq u) +
      (8 * γ ^ 2 * L / (n : ℝ)) * ((1 - ρ) ^ (t - u) * ∑ v ∈ Finset.range u,
        (1 - (n : ℝ)⁻¹) ^ (u - 2 * τ - v - 1) * bSeq v) from fun u ↦ by ring]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
  have he0_term := mul_le_mul_of_nonneg_left (sum_delay_e0_le hn (τ := τ) t)
    (by positivity : 0 ≤ 8 * γ ^ 2 * L * eTilde0)
  have he0_eq : 8 * γ ^ 2 * L * eTilde0 *
      ((1 - ρ) ^ (t + 1) * ((1 - ρ) ^ (τ + 1))⁻¹ * ((τ : ℝ) + 1 + (1 - q)⁻¹)) =
      (1 - ρ) ^ (t + 1) * (A * eTilde0) := by dsimp [A]; ring
  have hG_win := mul_le_mul_of_nonneg_left
    (sum_weighted_delay_window_le hρ_pos (by linarith) τ t hG_nn)
    (by positivity : 0 ≤ γ ^ 2 * Real.sqrt (sparsityDelta P g) +
      γ ^ 3 * μ * (1 + Real.sqrt (sparsityDelta P g) * (τ : ℝ)))
  have hs_coeff : γ ^ 2 * (-1 / 2 + Real.sqrt (sparsityDelta P g) * (τ : ℝ)) +
      (γ ^ 2 * Real.sqrt (sparsityDelta P g) +
        γ ^ 3 * μ * (1 + Real.sqrt (sparsityDelta P g) * (τ : ℝ))) *
        ((τ : ℝ) * ((1 - ρ) ^ (τ + 1))⁻¹) ≤ 0 := by
    have hsqrt_pos : 0 < Real.sqrt (sparsityDelta P g) := Real.sqrt_pos.2 hΔ_pos
    have hst : Real.sqrt (sparsityDelta P g) * (τ : ℝ) ≤ 1 / 10 :=
      (mul_le_mul_of_nonneg_left hτ hsqrt_pos.le).trans_eq (by field_simp [hsqrt_pos.ne'])
    have hγμτ : γ * μ * (τ : ℝ) ≤ 1 / 6 := by
      have h1 : γ * μ * (τ : ℝ) = a * (τ : ℝ) / (L / μ) := by
        dsimp [γ]; rw [hγ]; field_simp [hL.ne', hμ.ne']
      rw [h1, div_le_iff₀ (div_pos hL hμ)]; linarith
    have hprod_le : (γ ^ 2 * Real.sqrt (sparsityDelta P g) +
          γ ^ 3 * μ * (1 + Real.sqrt (sparsityDelta P g) * (τ : ℝ))) *
          ((τ : ℝ) * ((1 - ρ) ^ (τ + 1))⁻¹) ≤
        γ ^ 2 * ((4 / 3 : ℝ) * (Real.sqrt (sparsityDelta P g) * (τ : ℝ) +
          γ * μ * (τ : ℝ) * (1 + Real.sqrt (sparsityDelta P g) * (τ : ℝ)))) := by
      calc (γ ^ 2 * Real.sqrt (sparsityDelta P g) +
            γ ^ 3 * μ * (1 + Real.sqrt (sparsityDelta P g) * (τ : ℝ))) *
            ((τ : ℝ) * ((1 - ρ) ^ (τ + 1))⁻¹)
          ≤ (γ ^ 2 * Real.sqrt (sparsityDelta P g) +
              γ ^ 3 * μ * (1 + Real.sqrt (sparsityDelta P g) * (τ : ℝ))) *
              ((τ : ℝ) * (4 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hpow1 (Nat.cast_nonneg τ)) (by positivity)
        _ = γ ^ 2 * ((4 / 3 : ℝ) * (Real.sqrt (sparsityDelta P g) * (τ : ℝ) +
              γ * μ * (τ : ℝ) * (1 + Real.sqrt (sparsityDelta P g) * (τ : ℝ)))) := by ring
    have hmul_st : γ * μ * (τ : ℝ) * (1 + Real.sqrt (sparsityDelta P g) * (τ : ℝ)) ≤
        (1 / 6 : ℝ) * (1 + 1 / 10) :=
      mul_le_mul hγμτ (by linarith [hst]) (by positivity) (by norm_num)
    have hinner : -1 / 2 + Real.sqrt (sparsityDelta P g) * (τ : ℝ) +
        (4 / 3 : ℝ) * (Real.sqrt (sparsityDelta P g) * (τ : ℝ) +
          γ * μ * (τ : ℝ) * (1 + Real.sqrt (sparsityDelta P g) * (τ : ℝ))) ≤ 0 := by
      linarith [hst, hmul_st]
    have hinner_mul : γ ^ 2 * (-1 / 2 + Real.sqrt (sparsityDelta P g) * (τ : ℝ)) +
        γ ^ 2 * ((4 / 3 : ℝ) * (Real.sqrt (sparsityDelta P g) * (τ : ℝ) +
          γ * μ * (τ : ℝ) * (1 + Real.sqrt (sparsityDelta P g) * (τ : ℝ)))) ≤ 0 := by
      have h := mul_le_mul_of_nonneg_left hinner (sq_nonneg γ)
      linarith
    exact (add_le_add le_rfl hprod_le).trans hinner_mul
  have hG_drop : γ ^ 2 * (-1 / 2 + Real.sqrt (sparsityDelta P g) * (τ : ℝ)) *
        ∑ u ∈ Finset.range (t + 1), (1 - ρ) ^ (t - u) * GSeq u +
      (γ ^ 2 * Real.sqrt (sparsityDelta P g) +
        γ ^ 3 * μ * (1 + Real.sqrt (sparsityDelta P g) * (τ : ℝ))) * ∑ u ∈ Finset.range (t + 1),
          (1 - ρ) ^ (t - u) * ∑ v ∈ Finset.Ico (u - τ) u, GSeq v ≤ 0 := by
    set S_G := ∑ u ∈ Finset.range (t + 1), (1 - ρ) ^ (t - u) * GSeq u
    have hsum_nn : 0 ≤ S_G :=
      Finset.sum_nonneg fun u _ ↦ mul_nonneg (pow_nonneg h1ρ_pos.le _) (hG_nn u)
    calc γ ^ 2 * (-1 / 2 + Real.sqrt (sparsityDelta P g) * (τ : ℝ)) * S_G +
          (γ ^ 2 * Real.sqrt (sparsityDelta P g) +
            γ ^ 3 * μ * (1 + Real.sqrt (sparsityDelta P g) * (τ : ℝ))) *
            ∑ u ∈ Finset.range (t + 1), (1 - ρ) ^ (t - u) * ∑ v ∈ Finset.Ico (u - τ) u, GSeq v
        ≤ γ ^ 2 * (-1 / 2 + Real.sqrt (sparsityDelta P g) * (τ : ℝ)) * S_G +
          (γ ^ 2 * Real.sqrt (sparsityDelta P g) +
            γ ^ 3 * μ * (1 + Real.sqrt (sparsityDelta P g) * (τ : ℝ))) *
            ((τ : ℝ) * ((1 - ρ) ^ (τ + 1))⁻¹ * S_G) := add_le_add le_rfl hG_win
      _ = (γ ^ 2 * (-1 / 2 + Real.sqrt (sparsityDelta P g) * (τ : ℝ)) +
            (γ ^ 2 * Real.sqrt (sparsityDelta P g) +
              γ ^ 3 * μ * (1 + Real.sqrt (sparsityDelta P g) * (τ : ℝ))) *
              ((τ : ℝ) * ((1 - ρ) ^ (τ + 1))⁻¹)) * S_G := by ring
      _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hs_coeff hsum_nn
  have hb_stale := mul_le_mul_of_nonneg_left (sum_weighted_stale_bregman_le hn (τ := τ) t hb_nn)
    (by positivity : 0 ≤ 8 * γ ^ 2 * L / (n : ℝ))
  have hr_coeff : -2 * γ + 8 * γ ^ 2 * L +
      8 * γ ^ 2 * L / (n : ℝ) * (((1 - ρ) ^ (2 * τ + 1))⁻¹ * (2 * (τ : ℝ) + (1 - q)⁻¹)) ≤ 0 := by
    have hbr : 2 * (τ : ℝ) + (1 - q)⁻¹ ≤ 23 * (n : ℝ) / 15 := by
      rcases lt_or_ge n 10 with hlt | hge
      · simp only [hsmall hlt, Nat.cast_zero, mul_zero, zero_add]; linarith
      · have : (10 : ℝ) ≤ n := by exact_mod_cast hge
        linarith
    have hmul2 : 8 * γ ^ 2 * L / (n : ℝ) *
        (((1 - ρ) ^ (2 * τ + 1))⁻¹ * (2 * (τ : ℝ) + (1 - q)⁻¹)) ≤ (736 / 45 : ℝ) * γ ^ 2 * L :=
      calc 8 * γ ^ 2 * L / (n : ℝ) *
            (((1 - ρ) ^ (2 * τ + 1))⁻¹ * (2 * (τ : ℝ) + (1 - q)⁻¹))
          ≤ 8 * γ ^ 2 * L / (n : ℝ) * ((4 / 3 : ℝ) * (23 * (n : ℝ) / 15)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hpow2 hbr (by positivity) (by norm_num)) (by positivity)
        _ = (736 / 45 : ℝ) * γ ^ 2 * L := by field_simp [hn_pos.ne']; ring
    have hγL : γ * L = a := by dsimp [γ]; rw [hγ]; field_simp [hL.ne']
    have hcoeff_neg : -2 + (1096 / 45 : ℝ) * (γ * L) ≤ 0 := by rw [hγL]; linarith
    have h1 : -2 * γ + 8 * γ ^ 2 * L + (736 / 45 : ℝ) * γ ^ 2 * L ≤ 0 := by
      rw [show -2 * γ + 8 * γ ^ 2 * L + (736 / 45 : ℝ) * γ ^ 2 * L =
          γ * (-2 + (1096 / 45 : ℝ) * (γ * L)) by ring]
      exact mul_nonpos_of_nonneg_of_nonpos hγ_pos.le hcoeff_neg
    linarith [hmul2, h1]
  have hr_last : γ + (-2 * γ + 8 * γ ^ 2 * L) ≤ 0 := by
    have hγL : γ * L = a := by dsimp [γ]; rw [hγ]; field_simp [hL.ne']
    have hneg : -1 + 8 * (γ * L) ≤ 0 := by rw [hγL]; linarith
    rw [show γ + (-2 * γ + 8 * γ ^ 2 * L) = γ * (-1 + 8 * (γ * L)) by ring]
    exact mul_nonpos_of_nonneg_of_nonpos hγ_pos.le hneg
  have hb_split : ∑ u ∈ Finset.range (t + 1), (1 - ρ) ^ (t - u) * bSeq u =
      (∑ u ∈ Finset.range t, (1 - ρ) ^ (t - u) * bSeq u) + bSeq t := by
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
  have hb_drop : γ * bSeq t + (-2 * γ + 8 * γ ^ 2 * L) *
        ∑ u ∈ Finset.range (t + 1), (1 - ρ) ^ (t - u) * bSeq u +
      (8 * γ ^ 2 * L / (n : ℝ)) *
        ∑ u ∈ Finset.range (t + 1), (1 - ρ) ^ (t - u) *
          ∑ v ∈ Finset.range u, (1 - (n : ℝ)⁻¹) ^ (u - 2 * τ - v - 1) * bSeq v ≤ 0 := by
    rw [hb_split]
    set S_b := ∑ u ∈ Finset.range t, (1 - ρ) ^ (t - u) * bSeq u
    have hSb_nn : 0 ≤ S_b :=
      Finset.sum_nonneg fun u _ ↦ mul_nonneg (pow_nonneg h1ρ_pos.le _) (hb_nn u)
    calc γ * bSeq t + (-2 * γ + 8 * γ ^ 2 * L) * (S_b + bSeq t) +
          (8 * γ ^ 2 * L / (n : ℝ)) *
            ∑ u ∈ Finset.range (t + 1), (1 - ρ) ^ (t - u) *
              ∑ v ∈ Finset.range u, (1 - (n : ℝ)⁻¹) ^ (u - 2 * τ - v - 1) * bSeq v
        ≤ γ * bSeq t + (-2 * γ + 8 * γ ^ 2 * L) * (S_b + bSeq t) +
          (8 * γ ^ 2 * L / (n : ℝ)) *
            (((1 - ρ) ^ (2 * τ + 1))⁻¹ * (2 * (τ : ℝ) + (1 - q)⁻¹) * S_b) :=
          add_le_add le_rfl hb_stale
      _ = (-2 * γ + 8 * γ ^ 2 * L +
            8 * γ ^ 2 * L / (n : ℝ) * (((1 - ρ) ^ (2 * τ + 1))⁻¹ * (2 * (τ : ℝ) + (1 - q)⁻¹))) *
            S_b + (γ + (-2 * γ + 8 * γ ^ 2 * L)) * bSeq t := by ring
      _ ≤ 0 + 0 := add_le_add (mul_nonpos_of_nonpos_of_nonneg hr_coeff hSb_nn)
          (mul_nonpos_of_nonpos_of_nonneg hr_last (hb_nn t))
      _ = 0 := add_zero 0
  have hT_e0 : 8 * γ ^ 2 * L * eTilde0 *
      ∑ u ∈ Finset.range (t + 1), (1 - ρ) ^ (t - u) * (1 - (n : ℝ)⁻¹) ^ (u - τ) ≤
      (1 - ρ) ^ (t + 1) * (A * eTilde0) := he0_term.trans_eq he0_eq
  calc γ * bSeq t + Lfn (t + 1)
      = (1 - ρ) ^ (t + 1) * aSeq 0 + γ * bSeq t +
          ∑ u ∈ Finset.range (t + 1), (1 - ρ) ^ (t - u) * aSeq (u + 1) := by
          rw [hL_split]; ring
    _ ≤ (1 - ρ) ^ (t + 1) * aSeq 0 + γ * bSeq t +
          ((1 - γ * μ / 2) * Lfn t +
            8 * γ ^ 2 * L * eTilde0 *
              ∑ u ∈ Finset.range (t + 1), (1 - ρ) ^ (t - u) * (1 - (n : ℝ)⁻¹) ^ (u - τ) +
            (γ ^ 2 * (-1 / 2 + Real.sqrt (sparsityDelta P g) * (τ : ℝ)) *
              ∑ u ∈ Finset.range (t + 1), (1 - ρ) ^ (t - u) * GSeq u +
              (γ ^ 2 * Real.sqrt (sparsityDelta P g) +
                γ ^ 3 * μ * (1 + Real.sqrt (sparsityDelta P g) * (τ : ℝ))) *
                ∑ u ∈ Finset.range (t + 1), (1 - ρ) ^ (t - u) *
                  ∑ v ∈ Finset.Ico (u - τ) u, GSeq v) +
            ((-2 * γ + 8 * γ ^ 2 * L) *
              ∑ u ∈ Finset.range (t + 1), (1 - ρ) ^ (t - u) * bSeq u +
              (8 * γ ^ 2 * L / (n : ℝ)) *
                ∑ u ∈ Finset.range (t + 1), (1 - ρ) ^ (t - u) *
                  ∑ v ∈ Finset.range u, (1 - (n : ℝ)⁻¹) ^ (u - 2 * τ - v - 1) * bSeq v)) := by
          refine add_le_add le_rfl (hsum_master.trans_eq ?_); ring
    _ = ((1 - ρ) ^ (t + 1) * aSeq 0 +
            8 * γ ^ 2 * L * eTilde0 *
              ∑ u ∈ Finset.range (t + 1), (1 - ρ) ^ (t - u) * (1 - (n : ℝ)⁻¹) ^ (u - τ)) +
          (1 - γ * μ / 2) * Lfn t +
          (γ ^ 2 * (-1 / 2 + Real.sqrt (sparsityDelta P g) * (τ : ℝ)) *
            ∑ u ∈ Finset.range (t + 1), (1 - ρ) ^ (t - u) * GSeq u +
            (γ ^ 2 * Real.sqrt (sparsityDelta P g) +
              γ ^ 3 * μ * (1 + Real.sqrt (sparsityDelta P g) * (τ : ℝ))) *
              ∑ u ∈ Finset.range (t + 1), (1 - ρ) ^ (t - u) *
                ∑ v ∈ Finset.Ico (u - τ) u, GSeq v) +
          (γ * bSeq t + (-2 * γ + 8 * γ ^ 2 * L) *
            ∑ u ∈ Finset.range (t + 1), (1 - ρ) ^ (t - u) * bSeq u +
            (8 * γ ^ 2 * L / (n : ℝ)) *
              ∑ u ∈ Finset.range (t + 1), (1 - ρ) ^ (t - u) *
                ∑ v ∈ Finset.range u,
                  (1 - (n : ℝ)⁻¹) ^ (u - 2 * τ - v - 1) * bSeq v) := by
          ring
    _ ≤ ((1 - ρ) ^ (t + 1) * aSeq 0 + (1 - ρ) ^ (t + 1) * (A * eTilde0)) +
          (1 - γ * μ / 2) * Lfn t + 0 + 0 :=
          add_le_add (add_le_add (add_le_add (add_le_add le_rfl hT_e0) le_rfl) hG_drop) hb_drop
    _ = (1 - ρ) ^ (t + 1) * (aSeq 0 + A * eTilde0) + (1 - γ * μ / 2) * Lfn t := by ring

end LyapunovRecursion

section MainTheorems

private lemma conv_sum_shift {r₁ r₂ D₀ : ℝ} (m : ℕ) :
    r₁ ^ (m + 1) * D₀ + r₂ * ((∑ j ∈ Finset.range (m + 1), r₁ ^ j * r₂ ^ (m - j)) * D₀) =
      (∑ j ∈ Finset.range (m + 2), r₁ ^ j * r₂ ^ (m + 1 - j)) * D₀ := by
  have hsum : r₁ ^ (m + 1) + r₂ * ∑ j ∈ Finset.range (m + 1), r₁ ^ j * r₂ ^ (m - j) =
      ∑ j ∈ Finset.range (m + 2), r₁ ^ j * r₂ ^ (m + 1 - j) := by
    conv_rhs => rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, add_comm]
    congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [show m + 1 - j = (m - j) + 1 by omega, pow_succ']; ring
  rw [← hsum, add_mul]; ring

/-- **§3.3 Theorem 2.** Geometric convergence in expectation of the inconsistent
read iterates `asyncReadIterate` (`x̂_t`) of ProxASAGA under bounded delay `τ ≤ 1 / (10 √Δ)` and
step size `γ = a / L` with `a ≤ (1 / 36) * min 1 (6 * κ / τ)`. -/
theorem prox_asaga_convergence {Ω : Type*} {mΩ : MeasurableSpace Ω} {μM : Measure Ω}
    {n p τ : ℕ} (hn : 0 < n) (hp : 0 < p) (sched : AsyncSchedule Ω μM n p τ)
    (P : Finpartition (Finset.univ : Finset (Fin p))) {L μ a : ℝ} (hμ : 0 < μ)
    (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hf_conv : ∀ i : Fin n, ConvexOn ℝ Set.univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hstrong : StrongConvexOn Set.univ μ (TauCeti.finiteSumObj f))
    {hBlock : ∀ B : Finset (Fin p), EuclideanSpace ℝ B → EReal}
    (hprop : ∀ B ∈ P.parts, TauCeti.IsProper (hBlock B))
    (hlsc : ∀ B ∈ P.parts, LowerSemicontinuous (hBlock B))
    (hconv : ∀ B ∈ P.parts, Convex ℝ {q : EuclideanSpace ℝ B × ℝ | hBlock B q.1 ≤ q.2})
    (hτ : (τ : ℝ) ≤ 1 / (10 * Real.sqrt (sparsityDelta P g)))
    (ha_pos : 0 < a) (ha_le : a ≤ 1 / 36) (ha_tau : a * (τ : ℝ) ≤ (L / μ) / 6)
    (γNN : ℝ≥0) (hγ : (γNN : ℝ) = a / L)
    (x₀ : EuclideanSpace ℝ (Fin p)) {α₀ : Fin n → EuclideanSpace ℝ (Fin p)}
    (hα₀_supp : ∀ i : Fin n, ∀ b : Fin p, b ∉ gradSupport g i → α₀ i b = 0) (t : ℕ) :
    let xStar := optMinimizer f (blockSepFun P hBlock)
    let κ : ℝ := L / μ
    let ρ : ℝ := (1 / 5 : ℝ) * min ((n : ℝ)⁻¹) (a / κ)
    let Ctilde₀ : ℝ := (42 * (n : ℝ) * κ / a) *
      (‖x₀ - xStar‖ ^ 2 + (a / (2 * L ^ 2)) * ∑ i : Fin n, ‖α₀ i - g i xStar‖ ^ 2)
    ∫ ω, ‖asyncReadIterate sched P g hBlock γNN x₀ α₀ ω t - xStar‖ ^ 2 ∂μM ≤
      (1 - ρ) ^ t * Ctilde₀ := by
  intro xStar κ ρ Ctilde₀
  have := sched.isProbabilityMeasure_of_pos hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨hL, hκ_ge⟩ := pos_L_and_kappa_ge hn hp hμ hsmooth hstrong
  have hκ_pos : 0 < κ := by positivity
  let γ : ℝ := (γNN : ℝ)
  have hγ_pos : 0 < γ := by dsimp [γ]; rw [hγ]; positivity
  let ρ₁ : ℝ := 1 / (4 * (n : ℝ))
  let q : ℝ := (1 - (n : ℝ)⁻¹) / (1 - ρ₁)
  let η : ℝ := γ * μ / 2
  let aSeq := fun k ↦ ∫ ω, ‖asyncVirtualIterate sched P g hBlock γNN x₀ α₀ ω k - xStar‖ ^ 2 ∂μM
  let bSeq := fun k ↦ ∫ ω, bregmanDivergence (TauCeti.finiteSumObj f)
    (asyncReadIterate sched P g hBlock γNN x₀ α₀ ω k) xStar ∂μM
  let Lfn := fun k ↦ ∑ u ∈ Finset.range (k + 1), (1 - ρ₁) ^ (k - u) * aSeq u
  let A : ℝ := 8 * γ ^ 2 * L * ((1 - ρ₁) ^ (τ + 1))⁻¹ * ((τ : ℝ) + 1 + (1 - q)⁻¹)
  let eTilde0 : ℝ := (2 * L)⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖α₀ i - g i xStar‖ ^ 2)
  let D₀ : ℝ := aSeq 0 + A * eTilde0
  have ha₀_eq : aSeq 0 = ‖x₀ - xStar‖ ^ 2 := by
    dsimp [aSeq]; simp_rw [asyncVirtualIterate_zero, integral_const, smul_eq_mul,
      Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul]
  have hrec := fun k ↦ eq_rec_lyapunov hn hp sched P hμ f g hf_conv hsmooth hstrong hprop hlsc
    hconv hτ ha_pos ha_le ha_tau γNN hγ x₀ hα₀_supp k
  have hA_nn : 0 ≤ A := (hrec 0).1
  have hA_le : A ≤ γ * (n : ℝ) := (hrec 0).2.1
  have ha_nn (k : ℕ) : 0 ≤ aSeq k := integral_nonneg fun _ ↦ sq_nonneg _
  have hb_nn (k : ℕ) : 0 ≤ bSeq k := integral_nonneg fun _ ↦
    bregmanDivergence_finiteSumObj_nonneg hn hL hf_conv hsmooth _ xStar
  have he0_nn : 0 ≤ eTilde0 := by dsimp [eTilde0]; positivity
  have hD₀_nn : 0 ≤ D₀ := add_nonneg (ha_nn 0) (mul_nonneg hA_nn he0_nn)
  have h1ρ₁_nn : 0 ≤ 1 - ρ₁ := by
    have : ρ₁ ≤ 1 / 4 := by
      dsimp [ρ₁]; rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    linarith
  have hL_nn (k : ℕ) : 0 ≤ Lfn k :=
    Finset.sum_nonneg fun u _ ↦ mul_nonneg (pow_nonneg h1ρ₁_nn _) (ha_nn u)
  have hη_eq : η = a / (2 * κ) := by dsimp [η, γ, κ]; rw [hγ]; field_simp [hL.ne', hμ.ne']
  have h1η_nn : 0 ≤ 1 - η := by
    have h1 := div_le_div_of_nonneg_right ha_le (by positivity : 0 ≤ 2 * κ)
    have h2 : (1 / 36 : ℝ) / (2 * κ) ≤ (1 / 36) / 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    rw [hη_eq]; linarith
  have hL_unroll (k : ℕ) :
      Lfn k ≤ (∑ j ∈ Finset.range (k + 1), (1 - ρ₁) ^ j * (1 - η) ^ (k - j)) * D₀ := by
    induction k with
    | zero => dsimp [Lfn, D₀]; simp [le_add_of_nonneg_right (mul_nonneg hA_nn he0_nn)]
    | succ m ih =>
      have hm := (hrec m).2.2; dsimp only at hm
      have hdrop : Lfn (m + 1) ≤ (1 - ρ₁) ^ (m + 1) * D₀ + (1 - η) * Lfn m := by
        have := mul_nonneg hγ_pos.le (hb_nn m); dsimp [D₀, η]; linarith
      exact hdrop.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left ih h1η_nn)).trans_eq
        (conv_sum_shift m))
  have hγb_le :
      γ * bSeq t ≤ (∑ j ∈ Finset.range (t + 2), (1 - ρ₁) ^ j * (1 - η) ^ (t + 1 - j)) * D₀ := by
    have hm := (hrec t).2.2; dsimp only at hm
    have hdrop : γ * bSeq t ≤ (1 - ρ₁) ^ (t + 1) * D₀ + (1 - η) * Lfn t := by
      have := hL_nn (t + 1); dsimp [D₀, η]; linarith
    exact hdrop.trans ((add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (hL_unroll t) h1η_nn)).trans_eq (conv_sum_shift t))
  let ρStar : ℝ := min (1 / (5 * (n : ℝ))) (2 * a / (5 * κ))
  have hρStar_le_inv : ρStar ≤ 1 / (5 * (n : ℝ)) := min_le_left _ _
  have hρStar_le_η : ρStar ≤ η := by
    rw [hη_eq]; refine (min_le_right _ _).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith [mul_pos ha_pos hκ_pos]
  have hρStar_lt_one : ρStar < 1 :=
    hρStar_le_inv.trans_lt ((div_lt_one (by positivity)).2 (by linarith))
  have h1ρStar_nn : 0 ≤ 1 - ρStar := sub_nonneg.2 hρStar_lt_one.le
  have h1ρStar_le : 1 - ρStar ≤ 1 := by
    have : 0 ≤ ρStar := le_min (by positivity) (by positivity); linarith
  let r : ℝ := 1 - 1 / (20 * (n : ℝ))
  have hr_nn : 0 ≤ r := by
    have : 1 / (20 * (n : ℝ)) ≤ 1 / 20 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    dsimp [r]; linarith
  have hr_lt : r < 1 := by dsimp [r]; linarith [show 0 < 1 / (20 * (n : ℝ)) by positivity]
  have h1ρ₁_le_prod : 1 - ρ₁ ≤ r * (1 - ρStar) := by
    have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_left hρStar_le_inv 1) hr_nn
    have hid : r * (1 - 1 / (5 * (n : ℝ))) = 1 - ρ₁ + 1 / (100 * (n : ℝ) ^ 2) := by
      dsimp [r, ρ₁]; field_simp [hn_pos.ne']; ring
    have hsq : 0 ≤ 1 / (100 * (n : ℝ) ^ 2) := by positivity
    linarith
  have hsum_geom : ∑ j ∈ Finset.range (t + 2), (1 - ρ₁) ^ j * (1 - η) ^ (t + 1 - j) ≤
      (1 - ρStar) ^ (t + 1) * (21 * (n : ℝ)) := by
    have hterm_le (j : ℕ) (hj : j ∈ Finset.range (t + 2)) :
        (1 - ρ₁) ^ j * (1 - η) ^ (t + 1 - j) ≤ r ^ j * (1 - ρStar) ^ (t + 1) := by
      have hjt : j ≤ t + 1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      calc (1 - ρ₁) ^ j * (1 - η) ^ (t + 1 - j)
          ≤ (r * (1 - ρStar)) ^ j * (1 - ρStar) ^ (t + 1 - j) :=
            mul_le_mul (pow_le_pow_left₀ h1ρ₁_nn h1ρ₁_le_prod j)
              (pow_le_pow_left₀ h1η_nn (sub_le_sub_left hρStar_le_η 1) _)
              (pow_nonneg h1η_nn _) (pow_nonneg (mul_nonneg hr_nn h1ρStar_nn) _)
        _ = r ^ j * (1 - ρStar) ^ (t + 1) := by
            rw [mul_pow, mul_assoc, ← pow_add, Nat.add_sub_cancel' hjt]
    have h1 := Finset.sum_le_sum hterm_le
    rw [← Finset.sum_mul, mul_comm _ ((1 - ρStar) ^ (t + 1))] at h1
    have hgeom : ∑ j ∈ Finset.range (t + 2), r ^ j ≤ 21 * (n : ℝ) :=
      (geom_sum_le_inv hr_nn hr_lt (t + 2)).trans (by
        have h1r : (1 - r)⁻¹ = 20 * (n : ℝ) := by dsimp [r]; field_simp [hn_pos.ne']; ring
        linarith)
    exact h1.trans (mul_le_mul_of_nonneg_left hgeom (pow_nonneg h1ρStar_nn _))
  have h_b_bound : bSeq t ≤ γ⁻¹ * ((1 - ρStar) ^ (t + 1) * (21 * (n : ℝ)) * D₀) := by
    rw [le_inv_mul_iff₀ hγ_pos]
    exact hγb_le.trans ((mul_le_mul_of_nonneg_right hsum_geom hD₀_nn).trans_eq (by ring))
  have h_norm_le_b : (μ / 2) *
      ∫ ω, ‖asyncReadIterate sched P g hBlock γNN x₀ α₀ ω t - xStar‖ ^ 2 ∂μM ≤ bSeq t := by
    rw [← integral_const_mul]
    exact integral_mono ((integrable_comp_asyncPre sched P g hBlock γNN x₀ α₀
        (fun xr _ _ ↦ ‖xr - xStar‖ ^ 2) t).const_mul _)
      (integrable_comp_asyncPre sched P g hBlock γNN x₀ α₀
        (fun xr _ _ ↦ bregmanDivergence (TauCeti.finiteSumObj f) xr xStar) t)
      fun ω ↦ half_strong_mul_norm_sq_le_bregman hn hsmooth hstrong _ xStar
  have hD₀_le : D₀ ≤ ‖x₀ - xStar‖ ^ 2 +
      (a / (2 * L ^ 2)) * ∑ i : Fin n, ‖α₀ i - g i xStar‖ ^ 2 := by
    have hAe : A * eTilde0 ≤ (a / (2 * L ^ 2)) * ∑ i : Fin n, ‖α₀ i - g i xStar‖ ^ 2 := by
      refine (mul_le_mul_of_nonneg_right hA_le he0_nn).trans_eq ?_
      dsimp [γ, eTilde0]; rw [hγ]; field_simp [hn_pos.ne', hL.ne']
    dsimp [D₀]; linarith [ha₀_eq]
  have hρ_le_ρStar : ρ ≤ ρStar := by
    dsimp [ρ, ρStar]; rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 5)]
    refine le_min ((min_le_left _ _).trans_eq (by ring)) ((min_le_right _ _).trans ?_)
    rw [show (1 / 5 : ℝ) * (a / κ) = a / (5 * κ) by ring]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hpow_le : (1 - ρStar) ^ (t + 1) ≤ (1 - ρ) ^ t :=
    ((pow_succ (1 - ρStar) t).symm ▸
      mul_le_of_le_one_right (pow_nonneg h1ρStar_nn _) h1ρStar_le).trans
      (pow_le_pow_left₀ h1ρStar_nn (sub_le_sub_left hρ_le_ρStar 1) t)
  have hcoeff_eq : (2 / μ) * γ⁻¹ * (21 * (n : ℝ)) = 42 * (n : ℝ) * κ / a := by
    dsimp [γ, κ]; rw [hγ]; field_simp [hμ.ne', hL.ne', ha_pos.ne']; ring
  have hnorm_div : ∫ ω, ‖asyncReadIterate sched P g hBlock γNN x₀ α₀ ω t - xStar‖ ^ 2 ∂μM ≤
      (2 / μ) * bSeq t := by
    rw [← mul_le_mul_iff_of_pos_left (by positivity : 0 < μ / 2)]
    refine h_norm_le_b.trans_eq ?_; field_simp [hμ.ne']
  calc ∫ ω, ‖asyncReadIterate sched P g hBlock γNN x₀ α₀ ω t - xStar‖ ^ 2 ∂μM
      ≤ (2 / μ) * bSeq t := hnorm_div
    _ ≤ (2 / μ) * (γ⁻¹ * ((1 - ρStar) ^ (t + 1) * (21 * (n : ℝ)) * D₀)) :=
        mul_le_mul_of_nonneg_left h_b_bound (by positivity)
    _ = (1 - ρStar) ^ (t + 1) * (((2 / μ) * γ⁻¹ * (21 * (n : ℝ))) * D₀) := by ring
    _ ≤ (1 - ρ) ^ t * (((2 / μ) * γ⁻¹ * (21 * (n : ℝ))) * D₀) :=
        mul_le_mul_of_nonneg_right hpow_le (mul_nonneg (by positivity) hD₀_nn)
    _ ≤ (1 - ρ) ^ t * Ctilde₀ := by
        rw [hcoeff_eq]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD₀_le (by positivity))
          (pow_nonneg (sub_nonneg.2 (hρ_le_ρStar.trans hρStar_lt_one.le)) t)

/-- Constant comparison between Theorem 2's `C̃₀` and Theorem 1's `C₀`: since `a ≤ 1 / 36`,
`C̃₀ ≤ (42 * n * κ / a) * C₀`. -/
theorem tildeC0_le_mul_C0 {n p : ℕ} {L μ a : ℝ} (hL : 0 < L) (hμ : 0 < μ)
    (ha_pos : 0 < a) (ha_le : a ≤ 1 / 36)
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (x₀ xStar : EuclideanSpace ℝ (Fin p)) (α₀ : Fin n → EuclideanSpace ℝ (Fin p)) :
    let κ : ℝ := L / μ
    let Ctilde₀ : ℝ := (42 * (n : ℝ) * κ / a) *
      (‖x₀ - xStar‖ ^ 2 + (a / (2 * L ^ 2)) * ∑ i : Fin n, ‖α₀ i - g i xStar‖ ^ 2)
    let C₀ : ℝ := ‖x₀ - xStar‖ ^ 2 + (5 * L ^ 2)⁻¹ * ∑ i : Fin n, ‖α₀ i - g i xStar‖ ^ 2
    Ctilde₀ ≤ (42 * (n : ℝ) * κ / a) * C₀ := by
  intro κ Ctilde₀ C₀
  have h1 : a / (2 * L ^ 2) ≤ (5 * L ^ 2)⁻¹ := by
    rw [div_le_iff₀ (by positivity), show (5 * L ^ 2)⁻¹ * (2 * L ^ 2) = 2 / 5 by
      field_simp [hL.ne']]
    linarith
  have hsum_nn : 0 ≤ ∑ i : Fin n, ‖α₀ i - g i xStar‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2 : ‖x₀ - xStar‖ ^ 2 + (a / (2 * L ^ 2)) * ∑ i : Fin n, ‖α₀ i - g i xStar‖ ^ 2 ≤ C₀ := by
    dsimp [C₀]; linarith [mul_le_mul_of_nonneg_right h1 hsum_nn]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-- **§3.3 Corollary 1 (Appendix C.2 Corollary 3), ill-conditioned regime (`κ ≥ n`).** With step
size `γ = 1 / (36 * L)` (independent of `τ`), ProxASAGA converges at geometric rate
`1 / (180 * κ)`. -/
theorem prox_asaga_speedup_ill_cond {Ω : Type*} {mΩ : MeasurableSpace Ω} {μM : Measure Ω}
    {n p τ : ℕ} (hn : 0 < n) (hp : 0 < p) (sched : AsyncSchedule Ω μM n p τ)
    (P : Finpartition (Finset.univ : Finset (Fin p))) {L μ : ℝ} (hμ : 0 < μ)
    (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hf_conv : ∀ i : Fin n, ConvexOn ℝ Set.univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hstrong : StrongConvexOn Set.univ μ (TauCeti.finiteSumObj f))
    {hBlock : ∀ B : Finset (Fin p), EuclideanSpace ℝ B → EReal}
    (hprop : ∀ B ∈ P.parts, TauCeti.IsProper (hBlock B))
    (hlsc : ∀ B ∈ P.parts, LowerSemicontinuous (hBlock B))
    (hconv : ∀ B ∈ P.parts, Convex ℝ {q : EuclideanSpace ℝ B × ℝ | hBlock B q.1 ≤ q.2})
    (hτ : (τ : ℝ) ≤ 1 / (10 * Real.sqrt (sparsityDelta P g)))
    (hκ : (n : ℝ) ≤ L / μ) (γNN : ℝ≥0) (hγ : (γNN : ℝ) = 1 / (36 * L))
    (x₀ : EuclideanSpace ℝ (Fin p)) {α₀ : Fin n → EuclideanSpace ℝ (Fin p)}
    (hα₀_supp : ∀ i : Fin n, ∀ b : Fin p, b ∉ gradSupport g i → α₀ i b = 0) (t : ℕ) :
    let xStar := optMinimizer f (blockSepFun P hBlock)
    let κ : ℝ := L / μ
    let a : ℝ := 1 / 36
    let Ctilde₀ : ℝ := (42 * (n : ℝ) * κ / a) *
      (‖x₀ - xStar‖ ^ 2 + (a / (2 * L ^ 2)) * ∑ i : Fin n, ‖α₀ i - g i xStar‖ ^ 2)
    ∫ ω, ‖asyncReadIterate sched P g hBlock γNN x₀ α₀ ω t - xStar‖ ^ 2 ∂μM ≤
      (1 - 1 / (180 * κ)) ^ t * Ctilde₀ := by
  intro xStar κ a Ctilde₀
  have hcnt : ∀ B ∈ P.parts, 0 < blockCount P g B := fun _ hB ↦
    blockCount_pos_of_strongConvex hμ (fun i ↦ (hsmooth i).hasFDerivAt) hstrong hB
  obtain ⟨_, hτ_le_n, _⟩ := tau_bounds_of_sparsity hn hp P hcnt hτ
  have ha_tau : a * (τ : ℝ) ≤ κ / 6 := by
    have : (τ : ℝ) ≤ κ := hτ_le_n.trans (by linarith [show (0 : ℝ) ≤ n by positivity])
    dsimp [a]; linarith
  have hγ' : (γNN : ℝ) = a / L := by rw [hγ]; dsimp [a]; ring
  have hconv_thm := prox_asaga_convergence hn hp sched P hμ f g hf_conv hsmooth hstrong hprop hlsc
    hconv hτ (by norm_num : (0 : ℝ) < a) (by norm_num : a ≤ 1 / 36) ha_tau γNN hγ' x₀ hα₀_supp t
  have hκ_pos : 0 < κ := (Nat.cast_pos.2 hn).trans_le hκ
  have hrate : (1 / 5 : ℝ) * min ((n : ℝ)⁻¹) (a / κ) = 1 / (180 * κ) := by
    have hinv : κ⁻¹ ≤ (n : ℝ)⁻¹ := inv_anti₀ (Nat.cast_pos.2 hn) hκ
    have hle : a / κ ≤ (n : ℝ)⁻¹ := by
      dsimp [a]; rw [show (1 / 36 : ℝ) / κ = (1 / 36) * κ⁻¹ by ring]
      linarith [inv_pos.2 hκ_pos]
    rw [min_eq_right hle]; dsimp [a]; ring
  exact hconv_thm.trans_eq (by dsimp only [xStar, κ, a, Ctilde₀]; rw [hrate])

/-- **§3.3 Corollary 1 (Appendix C.2 Corollary 3), big-data regime (`κ < n`).** With step size
`γ = 1 / (36 * n * μ)` (independent of `τ`), ProxASAGA converges at geometric rate
`1 / (180 * n)`. -/
theorem prox_asaga_speedup_big_data {Ω : Type*} {mΩ : MeasurableSpace Ω} {μM : Measure Ω}
    {n p τ : ℕ} (hn : 0 < n) (hp : 0 < p) (sched : AsyncSchedule Ω μM n p τ)
    (P : Finpartition (Finset.univ : Finset (Fin p))) {L μ : ℝ} (hμ : 0 < μ)
    (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hf_conv : ∀ i : Fin n, ConvexOn ℝ Set.univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hstrong : StrongConvexOn Set.univ μ (TauCeti.finiteSumObj f))
    {hBlock : ∀ B : Finset (Fin p), EuclideanSpace ℝ B → EReal}
    (hprop : ∀ B ∈ P.parts, TauCeti.IsProper (hBlock B))
    (hlsc : ∀ B ∈ P.parts, LowerSemicontinuous (hBlock B))
    (hconv : ∀ B ∈ P.parts, Convex ℝ {q : EuclideanSpace ℝ B × ℝ | hBlock B q.1 ≤ q.2})
    (hτ : (τ : ℝ) ≤ 1 / (10 * Real.sqrt (sparsityDelta P g)))
    (hκ : L / μ < (n : ℝ)) (γNN : ℝ≥0) (hγ : (γNN : ℝ) = 1 / (36 * (n : ℝ) * μ))
    (x₀ : EuclideanSpace ℝ (Fin p)) {α₀ : Fin n → EuclideanSpace ℝ (Fin p)}
    (hα₀_supp : ∀ i : Fin n, ∀ b : Fin p, b ∉ gradSupport g i → α₀ i b = 0) (t : ℕ) :
    let xStar := optMinimizer f (blockSepFun P hBlock)
    let κ : ℝ := L / μ
    let a : ℝ := κ / (36 * (n : ℝ))
    let Ctilde₀ : ℝ := (42 * (n : ℝ) * κ / a) *
      (‖x₀ - xStar‖ ^ 2 + (a / (2 * L ^ 2)) * ∑ i : Fin n, ‖α₀ i - g i xStar‖ ^ 2)
    ∫ ω, ‖asyncReadIterate sched P g hBlock γNN x₀ α₀ ω t - xStar‖ ^ 2 ∂μM ≤
      (1 - 1 / (180 * (n : ℝ))) ^ t * Ctilde₀ := by
  intro xStar κ a Ctilde₀
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hL : 0 < L := (pos_L_and_kappa_ge hn hp hμ hsmooth hstrong).1
  have hκ_pos : 0 < κ := div_pos hL hμ
  have hcnt : ∀ B ∈ P.parts, 0 < blockCount P g B := fun _ hB ↦
    blockCount_pos_of_strongConvex hμ (fun i ↦ (hsmooth i).hasFDerivAt) hstrong hB
  obtain ⟨_, hτ_le_n, _⟩ := tau_bounds_of_sparsity hn hp P hcnt hτ
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have ha_le : a ≤ 1 / 36 := by
    dsimp [a]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have ha_tau : a * (τ : ℝ) ≤ κ / 6 := by
    have hτn : (τ : ℝ) ≤ n := hτ_le_n.trans (by linarith)
    have h1 := mul_le_mul_of_nonneg_left hτn ha_pos.le
    have h2 : a * (n : ℝ) = κ / 36 := by dsimp [a]; field_simp [hn_pos.ne']
    linarith
  have hγ' : (γNN : ℝ) = a / L := by
    rw [hγ]; dsimp [a, κ]; field_simp [hL.ne', hμ.ne', hn_pos.ne']
  have hconv_thm := prox_asaga_convergence hn hp sched P hμ f g hf_conv hsmooth hstrong hprop hlsc
    hconv hτ ha_pos ha_le ha_tau γNN hγ' x₀ hα₀_supp t
  have hrate : (1 / 5 : ℝ) * min ((n : ℝ)⁻¹) (a / κ) = 1 / (180 * (n : ℝ)) := by
    rw [show a / κ = 1 / (36 * (n : ℝ)) by dsimp [a]; field_simp [hκ_pos.ne'],
      min_eq_right (by rw [one_div]; exact inv_anti₀ hn_pos (by linarith))]
    ring
  exact hconv_thm.trans_eq (by dsimp only [xStar, κ, a, Ctilde₀]; rw [hrate])

/-- **§3.3 Corollary 1 (Appendix C.2 Corollary 3), universal step-size regime (`τ ≤ 6 * κ`).**
With step size `γ = 1 / (36 * L)` independent of `κ` and `τ`, ProxASAGA converges at geometric rate
`(1 / 180) * min (n⁻¹) (κ⁻¹)`. -/
theorem prox_asaga_speedup_universal {Ω : Type*} {mΩ : MeasurableSpace Ω} {μM : Measure Ω}
    {n p τ : ℕ} (hn : 0 < n) (hp : 0 < p) (sched : AsyncSchedule Ω μM n p τ)
    (P : Finpartition (Finset.univ : Finset (Fin p))) {L μ : ℝ} (hμ : 0 < μ)
    (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hf_conv : ∀ i : Fin n, ConvexOn ℝ Set.univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hstrong : StrongConvexOn Set.univ μ (TauCeti.finiteSumObj f))
    {hBlock : ∀ B : Finset (Fin p), EuclideanSpace ℝ B → EReal}
    (hprop : ∀ B ∈ P.parts, TauCeti.IsProper (hBlock B))
    (hlsc : ∀ B ∈ P.parts, LowerSemicontinuous (hBlock B))
    (hconv : ∀ B ∈ P.parts, Convex ℝ {q : EuclideanSpace ℝ B × ℝ | hBlock B q.1 ≤ q.2})
    (hτ : (τ : ℝ) ≤ 1 / (10 * Real.sqrt (sparsityDelta P g))) (hτ_univ : (τ : ℝ) ≤ 6 * (L / μ))
    (γNN : ℝ≥0) (hγ : (γNN : ℝ) = 1 / (36 * L))
    (x₀ : EuclideanSpace ℝ (Fin p)) {α₀ : Fin n → EuclideanSpace ℝ (Fin p)}
    (hα₀_supp : ∀ i : Fin n, ∀ b : Fin p, b ∉ gradSupport g i → α₀ i b = 0) (t : ℕ) :
    let xStar := optMinimizer f (blockSepFun P hBlock)
    let κ : ℝ := L / μ
    let a : ℝ := 1 / 36
    let ρ : ℝ := (1 / 180 : ℝ) * min ((n : ℝ)⁻¹) κ⁻¹
    let Ctilde₀ : ℝ := (42 * (n : ℝ) * κ / a) *
      (‖x₀ - xStar‖ ^ 2 + (a / (2 * L ^ 2)) * ∑ i : Fin n, ‖α₀ i - g i xStar‖ ^ 2)
    ∫ ω, ‖asyncReadIterate sched P g hBlock γNN x₀ α₀ ω t - xStar‖ ^ 2 ∂μM ≤
      (1 - ρ) ^ t * Ctilde₀ := by
  intro xStar κ a ρ Ctilde₀
  have ha_tau : a * (τ : ℝ) ≤ κ / 6 := by dsimp [a]; linarith
  have hγ' : (γNN : ℝ) = a / L := by rw [hγ]; dsimp [a]; ring
  have hconv_thm := prox_asaga_convergence hn hp sched P hμ f g hf_conv hsmooth hstrong hprop hlsc
    hconv hτ (by norm_num : (0 : ℝ) < a) (by norm_num : a ≤ 1 / 36) ha_tau γNN hγ' x₀ hα₀_supp t
  let ρ_thm : ℝ := (1 / 5 : ℝ) * min ((n : ℝ)⁻¹) (a / κ)
  have hρ_le : ρ ≤ ρ_thm := by
    have h1 : ρ ≤ (1 / 5 : ℝ) * (n : ℝ)⁻¹ := by
      have := mul_le_mul_of_nonneg_left (min_le_left ((n : ℝ)⁻¹) κ⁻¹)
        (by norm_num : (0 : ℝ) ≤ 1 / 180)
      dsimp [ρ]; linarith [show 0 ≤ (n : ℝ)⁻¹ by positivity]
    have h2 : ρ ≤ (1 / 5 : ℝ) * (a / κ) := by
      have := mul_le_mul_of_nonneg_left (min_le_right ((n : ℝ)⁻¹) κ⁻¹)
        (by norm_num : (0 : ℝ) ≤ 1 / 180)
      dsimp [ρ, a]; linarith [show (1 / 5 : ℝ) * ((1 / 36 : ℝ) / κ) = (1 / 180 : ℝ) * κ⁻¹ by ring]
    dsimp [ρ_thm]; rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 5)]; exact le_min h1 h2
  have hρ_thm_le : ρ_thm ≤ 1 := by
    have : min ((n : ℝ)⁻¹) (a / κ) ≤ 1 :=
      (min_le_left _ _).trans (inv_le_one_of_one_le₀ (by exact_mod_cast hn))
    dsimp [ρ_thm]; linarith
  have hpow : (1 - ρ_thm) ^ t ≤ (1 - ρ) ^ t :=
    pow_le_pow_left₀ (sub_nonneg.2 hρ_thm_le) (sub_le_sub_left hρ_le 1) t
  have hL : 0 < L := (pos_L_and_kappa_ge hn hp hμ hsmooth hstrong).1
  have hC_nn : 0 ≤ Ctilde₀ := by dsimp [Ctilde₀, a, κ]; positivity
  exact hconv_thm.trans (mul_le_mul_of_nonneg_right hpow hC_nn)

end MainTheorems

end Papers.arxiv_1707_06468
