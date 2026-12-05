module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Berriochoa, A. Cachafeiro, J. M. García
   Amor, "About Nodal systems for Lagrange interpolation on the circle", arXiv:1705.06802 (v1),
   https://arxiv.org/abs/1705.06802. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_1705_06802.GarciaIdentities
public import Papers.arxiv_1705_06802.GarciaIdentityMu4
public import Papers.arxiv_1705_06802.IntervalInterpolation

import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Uniform Convergence of Lagrange Interpolation on `[-1, 1]` for Szegő Weights

Formalization of Corollary 2 and Theorem 5 (items (i), (ii), and (iii)) of `arXiv:1705.06802v1`:
- `corollary_2_szego_interval_convergence`: uniform convergence on `[-1, 1]` of Lagrange
  interpolation at the zeros of the orthogonal polynomials `P_n(x)` for `dμ(x) = w(x) dx`
  when `w(x) √(1 - x^2)` is positive and analytic on an open neighborhood of `[-1, 1]`.
- `theorem_5_modified_szego_interval_convergence_i`: uniform convergence on `[-1, 1]` at the
  zeros of `P_n(x, μ₂)` adjoined with `±1`, where `dμ₂(x) = (1 - x^2) dμ₁(x)`.
- `theorem_5_modified_szego_interval_convergence_ii`: uniform convergence on `[-1, 1]` at the
  zeros of `P_n(x, μ₃)` adjoined with `1`, where `dμ₃(x) = (1 - x) dμ₁(x)`.
- `theorem_5_modified_szego_interval_convergence_iii`: uniform convergence on `[-1, 1]` at the
  zeros of `P_n(x, μ₄)` adjoined with `-1`, where `dμ₄(x) = (1 + x) dμ₁(x)`.
-/

public section
noncomputable section

open Complex MeasureTheory Filter Polynomial
open scoped Real NNReal ENNReal Topology

namespace Papers.arxiv_1705_06802

private lemma exists_circle_exp (z : Circle) : ∃ θ : ℝ, Circle.exp θ = z := by
  refine ⟨Complex.arg (z : ℂ), Subtype.ext ?_⟩
  rw [Circle.coe_exp]
  simpa [Circle.norm_coe] using Complex.norm_mul_exp_arg_mul_I (z : ℂ)

private lemma re_circle_exp (θ : ℝ) : (Circle.exp θ : ℂ).re = Real.cos θ := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

private lemma re_circle_inv (z : Circle) : (((z⁻¹ : Circle) : ℂ)).re = (z : ℂ).re := by
  rw [Circle.coe_inv_eq_conj, Complex.conj_re]

private lemma re_upperCircleLift_inv (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (((upperCircleLift x hx)⁻¹ : Circle) : ℂ).re = x := by
  rw [re_circle_inv]
  exact re_upperCircleLift x hx

private lemma re_pairedCircleNodes {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ j : Fin n, x j ∈ Set.Ioo (-1 : ℝ) 1) (k : Fin (n + n)) :
    (pairedCircleNodes x hx k : ℂ).re = x (Fin.addCases (fun j ↦ j) (fun j ↦ j) k) := by
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) k
  · rw [pairedCircleNodes_left, Fin.addCases_left]
    exact re_upperCircleLift _ _
  · rw [pairedCircleNodes_right, Fin.addCases_right]
    exact re_upperCircleLift_inv _ _

/-! ### Factorization and Fallback Root Tuples for Para-Orthogonal Polynomials -/

private lemma norm_one_add_mul_conj_alpha_pos {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) {m : ℕ} (hm : 1 ≤ m) (τ : Circle) :
    0 < ‖1 + (τ : ℂ) * starRingEnd ℂ (verblunskyAlpha μ m)‖ := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, by omega⟩
  have halpha_lt : ‖verblunskyAlpha μ (k + 1)‖ < 1 := norm_verblunskyAlpha_lt_one hsupp k
  have hprod_norm :
      ‖(τ : ℂ) * starRingEnd ℂ (verblunskyAlpha μ (k + 1))‖ = ‖verblunskyAlpha μ (k + 1)‖ := by
    rw [norm_mul, Circle.norm_coe, one_mul, Complex.norm_conj]
  have hlow := norm_sub_norm_le (1 : ℂ) (-((τ : ℂ) * starRingEnd ℂ (verblunskyAlpha μ (k + 1))))
  rw [sub_neg_eq_add, norm_one, norm_neg, hprod_norm] at hlow
  linarith

private lemma paraOrthog_eq_C_mul_nodalPoly_of_roots {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) {m : ℕ} (hm : 1 ≤ m) (τ : Circle)
    {z_nodes : Fin m → Circle} (hz_inj : Function.Injective z_nodes)
    (hz_roots : ∀ j : Fin m, (paraOrthogPoly μ m τ).eval (z_nodes j : ℂ) = 0) :
    paraOrthogPoly μ m τ =
      C (1 + (τ : ℂ) * starRingEnd ℂ (verblunskyAlpha μ m)) * nodalPoly z_nodes := by
  obtain ⟨w, _, hw_split⟩ := exists_paraOrthogPoly_nodes hsupp hm τ
  have hc_ne : 1 + (τ : ℂ) * starRingEnd ℂ (verblunskyAlpha μ m) ≠ 0 :=
    norm_ne_zero_iff.mp (norm_one_add_mul_conj_alpha_pos hsupp hm τ).ne'
  have hmatch : ∀ j : Fin m, ∃ i : Fin m, w i = z_nodes j := by
    intro j
    have hr := hz_roots j
    rw [hw_split, eval_mul, eval_C, nodalPoly_def, eval_prod, mul_eq_zero] at hr
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp (hr.resolve_left hc_ne)
    rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hi
    exact ⟨i, Subtype.ext hi.symm⟩
  let σ : Fin m → Fin m := fun j ↦ Classical.choose (hmatch j)
  have hσ_spec : ∀ j : Fin m, w (σ j) = z_nodes j := fun j ↦ Classical.choose_spec (hmatch j)
  have hσ_inj : Function.Injective σ := by
    intro j₁ j₂ h
    exact hz_inj (by rw [← hσ_spec j₁, ← hσ_spec j₂, h])
  have hσ_bij : Function.Bijective σ :=
    (Fintype.bijective_iff_injective_and_card σ).mpr ⟨hσ_inj, rfl⟩
  have hnodal_eq : nodalPoly w = nodalPoly z_nodes := by
    rw [nodalPoly_def, nodalPoly_def]
    refine (Fintype.prod_bijective σ hσ_bij (fun i ↦ X - C (w (σ i) : ℂ))
      (fun i ↦ X - C (w i : ℂ)) (fun _ ↦ rfl)).symm.trans ?_
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    congr 2
    exact Subtype.ext_iff.mp (hσ_spec i)
  rw [hw_split, hnodal_eq]

private def fallbackParaOrthogNodes {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (τ : Circle) (m : ℕ) : Fin m → Circle :=
  if hm : 1 ≤ m then
    Classical.choose (exists_paraOrthogPoly_nodes hsupp hm τ)
  else
    rotatedRootsOfUnity 1 m

private lemma fallbackParaOrthogNodes_injective {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (τ : Circle) {m : ℕ} (hm : 1 ≤ m) :
    Function.Injective (fallbackParaOrthogNodes hsupp τ m) := by
  dsimp only [fallbackParaOrthogNodes]
  rw [dite_eq_left hm]
  exact (Classical.choose_spec (exists_paraOrthogPoly_nodes hsupp hm τ)).1

private lemma fallbackParaOrthogNodes_roots {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (τ : Circle) {m : ℕ} (hm : 1 ≤ m) (j : Fin m) :
    (paraOrthogPoly μ m τ).eval (fallbackParaOrthogNodes hsupp τ m j : ℂ) = 0 := by
  dsimp only [fallbackParaOrthogNodes]
  rw [dite_eq_left hm]
  have hsplit := (Classical.choose_spec (exists_paraOrthogPoly_nodes hsupp hm τ)).2
  conv_lhs => arg 2; rw [hsplit]
  rw [eval_mul, nodalPoly_def, eval_prod, mul_eq_zero]
  right
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [eval_sub, eval_X, eval_C, sub_self])

/-! ### Corollary 2: Convergence at Orthogonal Polynomial Zeros -/

/-- **Corollary 2**: let `f` be continuous on `[-1, 1]` with modulus of
continuity `λ(f, δ) = o(δ^{1/2})`, let `dμ(x) = w(x) dx` be a Borel measure on `[-1, 1]` such
that `g(x) = w(x) √(1 - x^2)` is positive on `[-1, 1]` and analytic on an open neighborhood of
`[-1, 1]`, and let `{x_j}_{j=1}^n` be the zeros in `(-1, 1)` of the monic orthogonal polynomial
`P_n(x)` with respect to `μ`. Then the Lagrange interpolation polynomials `l_{n-1}(f, x)`
converge uniformly to `f(x)` on `[-1, 1]`. -/
theorem corollary_2_szego_interval_convergence
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Icc (-1 : ℝ) 1))
    (hf_mod : IsLittleOHalf (intervalModulus (fun x : ℝ ↦ (f x : ℂ))))
    {g : ℝ → ℝ} (hsz : IsAnalyticPositiveSzegoWeight g)
    {P₁ : ℕ → ℝ[X]} (hP₁ : IsIntervalMOPS g (fun _ ↦ 1) P₁)
    (x_nodes : ∀ n : ℕ, Fin n → ℝ)
    (hx_inj : ∀ n : ℕ, 1 ≤ n → Function.Injective (x_nodes n))
    (hx_mem : ∀ n : ℕ, 1 ≤ n → ∀ j : Fin n, x_nodes n j ∈ Set.Ioo (-1 : ℝ) 1)
    (hx_roots : ∀ n : ℕ, 1 ≤ n → ∀ j : Fin n, (P₁ n).eval (x_nodes n j) = 0) :
    Tendsto (fun n : ℕ ↦
      sSup ((fun x : ℝ ↦
        |(polyLagrangeInterp (x_nodes n) (fun j ↦ f (x_nodes n j))).eval x - f x|) ''
        Set.Icc (-1 : ℝ) 1))
      atTop (nhds 0) := by
  let ν := szegoCircleMeasure g
  have hsz_nu : IsSzegoAnalyticNonvanishing ν := isSzegoAnalyticNonvanishing_szegoCircleMeasure hsz
  have hfin : IsFiniteMeasure ν := isFiniteMeasure_of_isSzegoAnalyticNonvanishing hsz_nu
  have hsupp : ν.support.Infinite := infinite_support_of_isSzegoAnalyticNonvanishing hsz_nu
  let z_sys : ∀ m : ℕ, Fin m → Circle := fun m ↦
    if hm : 2 ≤ m ∧ m % 2 = 0 then
      fun idx ↦ pairedCircleNodes (x_nodes (m / 2)) (hx_mem (m / 2) (by omega))
        (Fin.cast (by omega) idx)
    else fallbackParaOrthogNodes hsupp 1 m
  have hz_sys_even : ∀ {n : ℕ} (hn : 1 ≤ n),
      z_sys (n + n) = pairedCircleNodes (x_nodes n) (hx_mem n hn) := by
    intro n hn
    have hcond : 2 ≤ n + n ∧ (n + n) % 2 = 0 := ⟨by omega, by omega⟩
    dsimp only [z_sys]
    rw [dite_eq_left hcond]
    have h1 : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkeq : k = n),
        (fun idx : Fin (n + n) ↦ pairedCircleNodes (x_nodes k) (hx_mem k hk1)
          (Fin.cast (by omega) idx)) =
        pairedCircleNodes (x_nodes n) (hx_mem n hn) := by
      rintro k hk1 rfl; rfl
    exact h1 ((n + n) / 2) (by omega) (by omega)
  have hz_inj_all : ∀ m : ℕ, 1 ≤ m → Function.Injective (z_sys m) := by
    intro m hm
    by_cases hcond : 2 ≤ m ∧ m % 2 = 0
    · dsimp only [z_sys]
      rw [dite_eq_left hcond]
      exact (pairedCircleNodes_injective (hx_inj (m / 2) (by omega))
        (hx_mem (m / 2) (by omega))).comp (Fin.cast_injective _)
    · dsimp only [z_sys]
      rw [dite_eq_right hcond]
      exact fallbackParaOrthogNodes_injective hsupp 1 hm
  have hz_roots_all : ∀ m : ℕ, 1 ≤ m → ∀ j : Fin m,
      (paraOrthogPoly ν m 1).eval (z_sys m j : ℂ) = 0 := by
    intro m hm j
    by_cases hcond : 2 ≤ m ∧ m % 2 = 0
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n + n := ⟨m / 2, by omega⟩
      have hn1 : 1 ≤ n := by omega
      rw [hz_sys_even hn1]
      have hid := szego_identity_mu1 hsz hP₁ n
        (pairedCircleNodes (x_nodes n) (hx_mem n hn1) j)
      rw [re_pairedCircleNodes, hx_roots n hn1, Complex.ofReal_zero] at hid
      have hden_ne : (1 / ((2 : ℂ) ^ n * (1 + (opucPhi ν (2 * n)).eval 0) *
          (pairedCircleNodes (x_nodes n) (hx_mem n hn1) j : ℂ) ^ n)) ≠ 0 := by
        refine one_div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_)
          (pow_ne_zero _ (Circle.coe_ne_zero _)))
        have hb := (opucPhi_szego_eval_zero_bounds hsz (2 * n)).1
        intro h0
        have hre0 := congrArg Complex.re h0
        rw [Complex.add_re, Complex.one_re, Complex.zero_re] at hre0
        linarith
      rw [show 2 * n = n + n by omega] at hid hden_ne
      exact (mul_eq_zero.mp hid.symm).resolve_left hden_ne
    · dsimp only [z_sys]
      rw [dite_eq_right hcond]
      exact fallbackParaOrthogNodes_roots hsupp 1 hm j
  obtain ⟨B₁, L₁, hB₁, hL₁, N₁, hbounds⟩ :=
    isAdmissibleCircleNodes_paraOrthog hsz_nu 1 z_sys hz_inj_all hz_roots_all
  refine theorem_4_interval_lagrange_convergence hf_cont hf_mod x_nodes hx_inj hx_mem
    (B := B₁) (L := L₁) (N := max 1 N₁) hB₁ hL₁ (le_max_left 1 N₁) ?_
  intro n hn z
  have hn1 : 1 ≤ n := (le_max_left 1 N₁).trans hn
  have h2n_ge : N₁ ≤ n + n := ((le_max_right 1 N₁).trans hn).trans (by omega)
  have hb := hbounds (n := n + n) h2n_ge z
  rw [hz_sys_even hn1, nodalPoly_pairedCircleNodes (hx_mem n hn1)] at hb
  have hsum_eq : (∑ k : Fin (n + n),
      1 / ‖(z : ℂ) - (pairedCircleNodes (x_nodes n) (hx_mem n hn1) k : ℂ)‖ ^ 2) =
      ∑ j : Fin n,
        (1 / ‖(z : ℂ) - (upperCircleLift (x_nodes n j)
            ⟨(hx_mem n hn1 j).1.le, (hx_mem n hn1 j).2.le⟩ : ℂ)‖ ^ 2 +
          1 / ‖(z : ℂ) - starRingEnd ℂ (upperCircleLift (x_nodes n j)
            ⟨(hx_mem n hn1 j).1.le, (hx_mem n hn1 j).2.le⟩ : ℂ)‖ ^ 2) := by
    rw [Fin.sum_univ_add]
    simp only [pairedCircleNodes_def, Fin.addCases_left, Fin.addCases_right, Circle.coe_inv_eq_conj,
      Finset.sum_add_distrib]
  rw [hsum_eq] at hb
  have h2n_cast : ((n + n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; ring
  rw [h2n_cast] at hb
  refine ⟨hb.1, ?_⟩
  have hpos2n : (0 : ℝ) < (2 * (n : ℝ)) ^ 2 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    positivity
  have hb2 : (‖(∏ j : Fin n,
      (X - C (upperCircleLift (x_nodes n j)
        ⟨(hx_mem n hn1 j).1.le, (hx_mem n hn1 j).2.le⟩ : ℂ)) *
      (X - C (starRingEnd ℂ (upperCircleLift (x_nodes n j)
        ⟨(hx_mem n hn1 j).1.le, (hx_mem n hn1 j).2.le⟩ : ℂ)))).eval (z : ℂ)‖ ^ 2 *
      ∑ j : Fin n,
        (1 / ‖(z : ℂ) - (upperCircleLift (x_nodes n j)
            ⟨(hx_mem n hn1 j).1.le, (hx_mem n hn1 j).2.le⟩ : ℂ)‖ ^ 2 +
          1 / ‖(z : ℂ) - starRingEnd ℂ (upperCircleLift (x_nodes n j)
            ⟨(hx_mem n hn1 j).1.le, (hx_mem n hn1 j).2.le⟩ : ℂ)‖ ^ 2)) /
      (2 * (n : ℝ)) ^ 2 ≤ L₁ := by
    rw [← div_mul_eq_mul_div]
    exact hb.2
  exact (div_le_iff₀ hpos2n).mp hb2

/-! ### Symmetrization of Laurent Polynomials to Real Polynomials on `[-1, 1]` -/

/-- Upper degree bound `deg(T_n) ≤ n` for Chebyshev polynomials of the first kind. -/
private lemma degree_chebyshev_T_le (n : ℕ) :
    (Chebyshev.T ℝ (n : ℤ)).degree ≤ (n : WithBot ℕ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp [Polynomial.Chebyshev.T_zero]
    · rw [Nat.cast_add, Nat.cast_zero, zero_add, Nat.cast_one, Polynomial.Chebyshev.T_one]
      exact degree_X_le
    · have hrec : Chebyshev.T ℝ ((m + 2 : ℕ) : ℤ) =
          2 * X * Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ) - Chebyshev.T ℝ (m : ℤ) := by
        simp [Nat.cast_add, Chebyshev.T_add_two (R := ℝ) (m : ℤ)]
      rw [hrec]
      refine (degree_sub_le _ _).trans (max_le ?_ ?_)
      · refine (degree_mul_le _ _).trans ?_
        have h2X : (2 * X : ℝ[X]).degree ≤ (1 : WithBot ℕ) := by
          rw [← C_ofNat]
          exact (degree_mul_le _ _).trans (add_le_add degree_C_le degree_X_le)
        have h1 := ih (m + 1) (by omega)
        calc (2 * X : ℝ[X]).degree + (Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ)).degree
            ≤ (1 : WithBot ℕ) + ((m + 1 : ℕ) : WithBot ℕ) := add_le_add h2X h1
          _ = ((1 + (m + 1) : ℕ) : WithBot ℕ) := by rw [← Nat.cast_one]; rfl
          _ = ((m + 2 : ℕ) : WithBot ℕ) := congrArg Nat.cast (by omega)
      · exact (ih m (by omega)).trans (WithBot.coe_le_coe.mpr (Nat.le_add_right m 2))

/-- The real polynomial `p(x) = Re(c_0) + ∑_{k=1}^n Re(c_k + c_{-k}) T_k(x) ∈ ℝ[X]` representing
`Re((L(z) + L(z⁻¹)) / 2)` for `x = (z + z⁻¹) / 2`. -/
def symmRealPolyOfLaurent (n : ℕ) (L : LaurentPolynomial ℂ) : ℝ[X] :=
  C (L.coeff 0).re +
    ∑ k ∈ Finset.Icc 1 n,
      C (L.coeff (k : ℤ) + L.coeff (-(k : ℤ))).re * Chebyshev.T ℝ (k : ℤ)

private lemma degree_symmRealPolyOfLaurent_le (n : ℕ) (L : LaurentPolynomial ℂ) :
    (symmRealPolyOfLaurent n L).degree ≤ (n : WithBot ℕ) := by
  dsimp [symmRealPolyOfLaurent]
  refine (degree_add_le _ _).trans (max_le
    (degree_C_le.trans (WithBot.coe_le_coe.mpr (Nat.zero_le n)))
    ((degree_sum_le _ _).trans (Finset.sup_le fun k hk ↦ ?_)))
  have hk_le : k ≤ n := (Finset.mem_Icc.mp hk).2
  refine (degree_mul_le _ _).trans ?_
  calc (C (L.coeff (k : ℤ) + L.coeff (-(k : ℤ))).re).degree + (Chebyshev.T ℝ (k : ℤ)).degree
      ≤ 0 + (k : WithBot ℕ) := add_le_add degree_C_le (degree_chebyshev_T_le k)
    _ ≤ (n : WithBot ℕ) := by rw [zero_add]; exact WithBot.coe_le_coe.mpr hk_le

private lemma eval_symmRealPolyOfLaurent_re {n : ℕ} {L : LaurentPolynomial ℂ}
    (hL : L ∈ laurentSpan n n) (z : Circle) :
    (symmRealPolyOfLaurent n L).eval (z : ℂ).re =
      ((evalCircle L z + evalCircle L z⁻¹) / 2).re := by
  obtain ⟨θ, rfl⟩ := exists_circle_exp z
  have hcos_θ : (Circle.exp θ : ℂ).re = Real.cos θ := re_circle_exp θ
  rw [hcos_θ]
  dsimp [symmRealPolyOfLaurent]
  have h_eval_sum : ∀ (s : Finset ℕ) (f : ℕ → ℝ[X]) (x : ℝ),
      (∑ k ∈ s, f k).eval x = ∑ k ∈ s, (f k).eval x := fun s f x ↦
    Finset.induction_on s (by simp) (fun a s ha ih ↦ by simp [Finset.sum_insert ha, ih])
  rw [eval_add, eval_C, h_eval_sum]
  simp only [eval_mul, eval_C, Chebyshev.T_real_cos]
  have hcoeff_T : ∀ (k j : ℤ),
      (LaurentPolynomial.T k : LaurentPolynomial ℂ).coeff j = if k = j then 1 else 0 :=
    fun k j ↦ by
      change (Finsupp.single k (1 : ℂ)) j = if k = j then 1 else 0
      exact Finsupp.single_apply
  have hL_sum : ∀ ζ : Circle, evalCircle L ζ =
      ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), L.coeff j * (ζ : ℂ) ^ j := by
    intro ζ
    rw [laurentSpan_def] at hL
    refine Submodule.span_induction (fun y hy ↦ ?_) (by simp [evalCircle_def])
      (fun y₁ y₂ _ _ ih1 ih2 ↦ by
        rw [evalCircle_add, ih1, ih2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change y₁.coeff j * (ζ : ℂ) ^ j + y₂.coeff j * (ζ : ℂ) ^ j =
          (y₁.coeff j + y₂.coeff j) * (ζ : ℂ) ^ j
        ring)
      (fun c y _ ih ↦ by
        rw [LaurentPolynomial.smul_eq_C_mul, evalCircle_mul, evalCircle_C, ih, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← LaurentPolynomial.smul_eq_C_mul]
        change c * (y.coeff j * (ζ : ℂ) ^ j) = (c * y.coeff j) * (ζ : ℂ) ^ j
        ring) hL
    rcases hy with ⟨k, hk, rfl⟩
    simp only [Finset.coe_Icc, Set.mem_Icc] at hk
    rw [evalCircle_T, Finset.sum_eq_single k]
    · simp [hcoeff_T]
    · intro j _ hjk
      simp [hcoeff_T, hjk.symm]
    · intro hnot
      exfalso
      exact hnot (Finset.mem_Icc.mpr hk)
  rw [hL_sum (Circle.exp θ), hL_sum (Circle.exp θ)⁻¹, ← Finset.sum_add_distrib]
  have hsplit_int : ∀ (N : ℕ) (f : ℤ → ℂ),
      (∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f j) =
        f 0 + ∑ k ∈ Finset.Icc 1 N, (f (k : ℤ) + f (-(k : ℤ))) := by
    intro N f
    induction N with
    | zero => simp
    | succ m ih =>
      have h1 : Finset.Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ) =
          insert (-((m + 1 : ℕ) : ℤ))
            (insert ((m + 1 : ℕ) : ℤ) (Finset.Icc (-(m : ℤ)) (m : ℤ))) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have h2 : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [h1, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp),
        ih, h2, Finset.sum_insert (by simp)]
      ring
  have hpair : (∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
      (L.coeff j * (Circle.exp θ : ℂ) ^ j +
        L.coeff j * (((Circle.exp θ)⁻¹ : Circle) : ℂ) ^ j)) =
      2 * L.coeff 0 +
        ∑ k ∈ Finset.Icc 1 n,
          (L.coeff (k : ℤ) + L.coeff (-(k : ℤ))) *
            (2 * (Real.cos ((k : ℝ) * θ) : ℂ)) := by
    rw [hsplit_int n]
    simp only [zpow_zero, mul_one]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hinv : (((Circle.exp θ)⁻¹ : Circle) : ℂ) = ((Circle.exp θ : ℂ))⁻¹ := Circle.coe_inv _
      have hp1 : ((Circle.exp θ : ℂ)) ^ (k : ℤ) = (Circle.exp θ : ℂ) ^ k := zpow_natCast _ _
      have hp2 : (((Circle.exp θ)⁻¹ : Circle) : ℂ) ^ (k : ℤ) = ((Circle.exp θ : ℂ) ^ k)⁻¹ := by
        rw [hinv, zpow_natCast, inv_pow]
      have hp3 : ((Circle.exp θ : ℂ)) ^ (-(k : ℤ)) = ((Circle.exp θ : ℂ) ^ k)⁻¹ := by
        rw [zpow_neg, zpow_natCast]
      have hp4 : (((Circle.exp θ)⁻¹ : Circle) : ℂ) ^ (-(k : ℤ)) = (Circle.exp θ : ℂ) ^ k := by
        rw [hinv, zpow_neg, zpow_natCast, inv_pow, inv_inv]
      rw [hp1, hp2, hp3, hp4]
      have hcos_eq : (Circle.exp θ : ℂ) ^ k + ((Circle.exp θ : ℂ) ^ k)⁻¹ =
          2 * (Real.cos ((k : ℝ) * θ) : ℂ) := by
        rw [Circle.coe_exp, ← Complex.exp_nat_mul, ← Complex.exp_neg, Complex.ofReal_cos,
          Complex.cos, Complex.ofReal_mul, Complex.ofReal_natCast, neg_mul]
        have h1 : (k : ℂ) * ((θ : ℂ) * Complex.I) = ((k : ℂ) * (θ : ℂ)) * Complex.I := by ring
        rw [h1]
        ring
      calc L.coeff (k : ℤ) * (Circle.exp θ : ℂ) ^ k +
            L.coeff (k : ℤ) * ((Circle.exp θ : ℂ) ^ k)⁻¹ +
            (L.coeff (-(k : ℤ)) * ((Circle.exp θ : ℂ) ^ k)⁻¹ +
              L.coeff (-(k : ℤ)) * (Circle.exp θ : ℂ) ^ k)
          = (L.coeff (k : ℤ) + L.coeff (-(k : ℤ))) *
              ((Circle.exp θ : ℂ) ^ k + ((Circle.exp θ : ℂ) ^ k)⁻¹) := by ring
        _ = (L.coeff (k : ℤ) + L.coeff (-(k : ℤ))) *
              (2 * (Real.cos ((k : ℝ) * θ) : ℂ)) := by rw [hcos_eq]
  rw [hpair, add_div, mul_div_cancel_left₀ _ (by norm_num), Complex.add_re,
    Finset.sum_div, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hdiv : (L.coeff (k : ℤ) + L.coeff (-(k : ℤ))) *
      (2 * (Real.cos ((k : ℝ) * θ) : ℂ)) / 2 =
      (Real.cos ((k : ℝ) * θ) : ℂ) * (L.coeff (k : ℤ) + L.coeff (-(k : ℤ))) := by
    ring
  rw [hdiv, Complex.re_ofReal_mul, Complex.add_re, Int.cast_natCast, mul_comm]

private lemma symmRealPolyOfLaurent_eq_polyLagrangeInterp {m : ℕ} (hm : 1 ≤ m)
    {x : Fin m → ℝ} (hx_inj : Function.Injective x) (f : ℝ → ℝ)
    {L : LaurentPolynomial ℂ} (hL : L ∈ laurentSpan (m - 1) (m - 1))
    (hinterp : ∀ j : Fin m, ∃ ζ : Circle,
      (ζ : ℂ).re = x j ∧ evalCircle L ζ = (f (x j) : ℂ) ∧ evalCircle L ζ⁻¹ = (f (x j) : ℂ)) :
    symmRealPolyOfLaurent (m - 1) L = polyLagrangeInterp x (fun j ↦ f (x j)) := by
  rw [polyLagrangeInterp_def]
  refine (Lagrange.eq_interpolate hx_inj.injOn ?_).trans
    (congrArg (Lagrange.interpolate Finset.univ x) (funext fun j ↦ ?_))
  · have hdeg := degree_symmRealPolyOfLaurent_le (m - 1) L
    rw [Finset.card_univ, Fintype.card_fin]
    exact hdeg.trans_lt (WithBot.coe_lt_coe.mpr (Nat.sub_lt (by omega) zero_lt_one))
  · obtain ⟨ζ, hre, hval1, hval2⟩ := hinterp j
    rw [← hre, eval_symmRealPolyOfLaurent_re hL ζ, hre, hval1, hval2]
    have havg : (((f (x j) : ℂ) + (f (x j) : ℂ)) / 2) = (f (x j) : ℂ) := by ring
    rw [havg, Complex.ofReal_re]

private lemma abs_eval_symmRealPolyOfLaurent_sub_le {n : ℕ} {L : LaurentPolynomial ℂ}
    (hL : L ∈ laurentSpan n n) (f : ℝ → ℝ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(symmRealPolyOfLaurent n L).eval x - f x| ≤
      (‖evalCircle L (upperCircleLift x hx) - (f x : ℂ)‖ +
        ‖evalCircle L (upperCircleLift x hx)⁻¹ - (f x : ℂ)‖) / 2 := by
  let z := upperCircleLift x hx
  have hre : (z : ℂ).re = x := re_upperCircleLift x hx
  have heval := eval_symmRealPolyOfLaurent_re hL z
  rw [hre] at heval
  rw [heval]
  have hdiff : ((evalCircle L z + evalCircle L z⁻¹) / 2).re - f x =
      (((evalCircle L z - (f x : ℂ)) + (evalCircle L z⁻¹ - (f x : ℂ))) / 2).re := by
    have h1 : (evalCircle L z + evalCircle L z⁻¹) / 2 - (f x : ℂ) =
        ((evalCircle L z - (f x : ℂ)) + (evalCircle L z⁻¹ - (f x : ℂ))) / 2 := by ring
    calc ((evalCircle L z + evalCircle L z⁻¹) / 2).re - f x
        = ((evalCircle L z + evalCircle L z⁻¹) / 2 - (f x : ℂ)).re := by
          rw [Complex.sub_re, Complex.ofReal_re]
      _ = (((evalCircle L z - (f x : ℂ)) + (evalCircle L z⁻¹ - (f x : ℂ))) / 2).re := by rw [h1]
  rw [hdiff]
  calc |(((evalCircle L z - (f x : ℂ)) + (evalCircle L z⁻¹ - (f x : ℂ))) / 2).re|
      ≤ ‖((evalCircle L z - (f x : ℂ)) + (evalCircle L z⁻¹ - (f x : ℂ))) / 2‖ :=
        Complex.abs_re_le_norm _
    _ = ‖(evalCircle L z - (f x : ℂ)) + (evalCircle L z⁻¹ - (f x : ℂ))‖ / 2 := by
        rw [norm_div, Complex.norm_ofNat]
    _ ≤ (‖evalCircle L z - (f x : ℂ)‖ + ‖evalCircle L z⁻¹ - (f x : ℂ)‖) / 2 :=
        div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)

/-! ### Shared Symmetrized Convergence Lemma for Theorem 5 -/

private lemma symm_paraOrthog_interval_convergence
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Icc (-1 : ℝ) 1))
    (hf_mod : IsLittleOHalf (intervalModulus (fun x : ℝ ↦ (f x : ℂ))))
    {g : ℝ → ℝ} (hsz : IsAnalyticPositiveSzegoWeight g) (τ : Circle)
    {m M : ℕ → ℕ} (hm_ge : ∀ n : ℕ, 1 ≤ n → 1 ≤ m n)
    (hM_ge : ∀ n : ℕ, 1 ≤ n → 2 ≤ M n)
    (hdeg_rel : ∀ n : ℕ, 1 ≤ n → M n - 1 ≤ 2 * (m n - 1))
    (x_int : ∀ n : ℕ, Fin (m n) → ℝ)
    (hx_inj : ∀ n : ℕ, 1 ≤ n → Function.Injective (x_int n))
    (_hx_mem : ∀ n : ℕ, 1 ≤ n → ∀ j : Fin (m n), x_int n j ∈ Set.Icc (-1 : ℝ) 1)
    (z_circ : ∀ n : ℕ, Fin (M n) → Circle)
    (hz_inj : ∀ n : ℕ, 1 ≤ n → Function.Injective (z_circ n))
    (hz_roots : ∀ n : ℕ, 1 ≤ n → ∀ i : Fin (M n),
      (paraOrthogPoly (szegoCircleMeasure g) (M n) τ).eval (z_circ n i : ℂ) = 0)
    (hcover : ∀ n : ℕ, 1 ≤ n → ∀ j : Fin (m n), ∃ ζ : Circle,
      (ζ : ℂ).re = x_int n j ∧
      (∃ i₁ : Fin (M n), z_circ n i₁ = ζ) ∧
      (∃ i₂ : Fin (M n), z_circ n i₂ = ζ⁻¹))
    (hM_ge_n : ∀ n : ℕ, 1 ≤ n → n ≤ M n) :
    Tendsto (fun n : ℕ ↦
      sSup ((fun x : ℝ ↦
        |(polyLagrangeInterp (x_int n) (fun j ↦ f (x_int n j))).eval x - f x|) ''
        Set.Icc (-1 : ℝ) 1))
      atTop (nhds 0) := by
  let ν := szegoCircleMeasure g
  have hsz_nu : IsSzegoAnalyticNonvanishing ν := isSzegoAnalyticNonvanishing_szegoCircleMeasure hsz
  have hfin : IsFiniteMeasure ν := isFiniteMeasure_of_isSzegoAnalyticNonvanishing hsz_nu
  have hsupp : ν.support.Infinite := infinite_support_of_isSzegoAnalyticNonvanishing hsz_nu
  let F_fn : Circle → ℂ := fun z ↦ (f (z : ℂ).re : ℂ)
  have hre_mem : ∀ z : Circle, (z : ℂ).re ∈ Set.Icc (-1 : ℝ) 1 := by
    intro z
    have h1 := Complex.abs_re_le_norm (z : ℂ)
    rw [Circle.norm_coe, abs_le] at h1
    exact h1
  have hF_cont : Continuous F_fn :=
    Complex.continuous_ofReal.comp
      (hf_cont.comp_continuous (Complex.continuous_re.comp continuous_subtype_val) hre_mem)
  let F : C(Circle, ℂ) := ⟨F_fn, hF_cont⟩
  have hF_mod_le : ∀ {δ : ℝ}, 0 < δ →
      circleModulus F δ ≤ intervalModulus (fun x : ℝ ↦ (f x : ℂ)) δ := by
    intro δ hδ
    rw [circleModulus_def, intervalModulus_def]
    refine csSup_le ?_ ?_
    · refine ⟨‖F 1 - F 1‖, 1, 1, ?_, rfl⟩
      simpa using hδ
    · rintro _ ⟨z₁, z₂, hdist, rfl⟩
      have hre_dist : dist (z₁ : ℂ).re (z₂ : ℂ).re < δ := by
        rw [Real.dist_eq]
        exact (Complex.abs_re_le_norm ((z₁ : ℂ) - (z₂ : ℂ))).trans_lt hdist
      refine le_csSup ?_ ⟨(z₁ : ℂ).re, hre_mem z₁, (z₂ : ℂ).re, hre_mem z₂, hre_dist, rfl⟩
      have hcont_diff : ContinuousOn (fun p : ℝ × ℝ ↦ ‖(f p.1 : ℂ) - (f p.2 : ℂ)‖)
          (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) :=
        (((Complex.continuous_ofReal.comp_continuousOn hf_cont).comp
            (continuous_fst (X := ℝ) (Y := ℝ)).continuousOn
            (fun (p : ℝ × ℝ) (hp : p ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) ↦ hp.1)).sub
          ((Complex.continuous_ofReal.comp_continuousOn hf_cont).comp
            (continuous_snd (X := ℝ) (Y := ℝ)).continuousOn
            (fun (p : ℝ × ℝ) (hp : p ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) ↦ hp.2))).norm
      obtain ⟨B₀, hB₀⟩ :=
        (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcont_diff
      refine ⟨B₀, ?_⟩
      rintro _ ⟨x₁, hx₁, x₂, hx₂, _, rfl⟩
      have hb := hB₀ (x₁, x₂) ⟨hx₁, hx₂⟩
      rwa [Real.norm_of_nonneg (norm_nonneg _)] at hb
  have hcircleMod_nonneg : ∀ δ : ℝ, 0 ≤ circleModulus F δ := by
    intro δ
    by_cases hδ : 0 < δ
    · obtain ⟨B₀, hB₀⟩ := isCompact_univ.exists_bound_of_continuousOn hF_cont.norm.continuousOn
      refine le_csSup ?_ ⟨1, 1, by simpa using hδ, by simp⟩
      refine ⟨2 * B₀, ?_⟩
      rintro _ ⟨z₁, z₂, _, rfl⟩
      have h1 := hB₀ z₁ (Set.mem_univ _)
      have h2 := hB₀ z₂ (Set.mem_univ _)
      rw [Real.norm_of_nonneg (norm_nonneg _)] at h1 h2
      calc ‖F z₁ - F z₂‖ ≤ ‖F z₁‖ + ‖F z₂‖ := norm_sub_le _ _
        _ ≤ B₀ + B₀ := add_le_add h1 h2
        _ = 2 * B₀ := by ring
    · have hemp :
          {r : ℝ | ∃ z₁ z₂ : Circle, ‖(z₁ : ℂ) - (z₂ : ℂ)‖ < δ ∧ r = ‖F z₁ - F z₂‖} = ∅ := by
        ext r
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro z₁ z₂ hlt _
        linarith [norm_nonneg ((z₁ : ℂ) - (z₂ : ℂ))]
      rw [circleModulus_def, hemp, Real.sSup_empty]
  have hF_mod : IsLittleOHalf (circleModulus F) := by
    rw [IsLittleOHalf_iff, Asymptotics.isLittleO_iff] at hf_mod ⊢
    intro c hc
    filter_upwards [hf_mod hc, self_mem_nhdsWithin] with δ hδ hδ_pos
    have hmod_le := hF_mod_le (Set.mem_Ioi.mp hδ_pos)
    rw [Real.norm_of_nonneg ((hcircleMod_nonneg δ).trans hmod_le)] at hδ
    rw [Real.norm_of_nonneg (hcircleMod_nonneg δ)]
    exact hmod_le.trans hδ
  classical
  let z_full : ∀ k : ℕ, Fin k → Circle := fun k ↦
    if hk : ∃ n : ℕ, 1 ≤ n ∧ M n = k then
      fun idx ↦ z_circ (Classical.choose hk) (Fin.cast (Classical.choose_spec hk).2.symm idx)
    else fallbackParaOrthogNodes hsupp τ k
  have hz_full_inj : ∀ k : ℕ, 1 ≤ k → Function.Injective (z_full k) := by
    intro k hk
    by_cases hex : ∃ n : ℕ, 1 ≤ n ∧ M n = k
    · dsimp only [z_full]
      rw [dite_eq_left hex]
      exact (hz_inj _ (Classical.choose_spec hex).1).comp (Fin.cast_injective _)
    · dsimp only [z_full]
      rw [dite_eq_right hex]
      exact fallbackParaOrthogNodes_injective hsupp τ hk
  have hz_full_roots : ∀ k : ℕ, 1 ≤ k → ∀ i : Fin k,
      (paraOrthogPoly ν k τ).eval (z_full k i : ℂ) = 0 := by
    intro k hk i
    by_cases hex : ∃ n : ℕ, 1 ≤ n ∧ M n = k
    · dsimp only [z_full]
      rw [dite_eq_left hex]
      have hspec := Classical.choose_spec hex
      have hr := hz_roots (Classical.choose hex) hspec.1 (Fin.cast hspec.2.symm i)
      conv_lhs at hr => arg 2; rw [hspec.2]
      exact hr
    · dsimp only [z_full]
      rw [dite_eq_right hex]
      exact fallbackParaOrthogNodes_roots hsupp τ hk i
  let p : ℕ → ℕ := fun k ↦ k / 2
  let q : ℕ → ℕ := fun k ↦ k - 1 - k / 2
  have hpq : ∀ k ≥ 2, p k + q k = k - 1 := fun k hk ↦ by dsimp [p, q]; omega
  have hpr : Tendsto (fun k : ℕ ↦ (p k : ℝ) / ((k : ℝ) - 1)) atTop (nhds (1 / 2)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨Nat.ceil (2 / ε) + 3, fun k hk ↦ ?_⟩
    have hk3 : 3 ≤ k := (Nat.le_add_left 3 _).trans hk
    have hk_pos : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
      linarith
    have hpk_bounds : (k : ℝ) - 1 ≤ 2 * (p k : ℝ) ∧ 2 * (p k : ℝ) ≤ (k : ℝ) := by
      have hdiv := Nat.div_add_mod k 2
      dsimp [p]
      have hcast : ((2 * (k / 2) + k % 2 : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast hdiv
      push_cast at hcast
      have hmod_le : ((k % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (show k % 2 ≤ 1 by omega)
      have hmod_nonneg : (0 : ℝ) ≤ ((k % 2 : ℕ) : ℝ) := Nat.cast_nonneg (k % 2)
      constructor <;> linarith
    have habs : |(p k : ℝ) / ((k : ℝ) - 1) - 1 / 2| ≤ 1 / (2 * ((k : ℝ) - 1)) := by
      have heq : (p k : ℝ) / ((k : ℝ) - 1) - 1 / 2 =
          (2 * (p k : ℝ) - ((k : ℝ) - 1)) / (2 * ((k : ℝ) - 1)) := by
        field_simp [hk_pos.ne']
      rw [heq, abs_div, abs_of_pos (by positivity : 0 < 2 * ((k : ℝ) - 1))]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [abs_le]
      constructor <;> linarith
    have hk_large : 2 / ε ≤ (k : ℝ) - 1 := by
      have h1 : Nat.ceil (2 / ε) ≤ k - 3 := by omega
      have h2 : 2 / ε ≤ (Nat.ceil (2 / ε) : ℝ) := Nat.le_ceil _
      have h2' : (Nat.ceil (2 / ε) : ℝ) ≤ ((k - 3 : ℕ) : ℝ) := by exact_mod_cast h1
      have h3 : ((k - 3 : ℕ) : ℝ) ≤ (k : ℝ) - 1 := by
        rw [Nat.cast_sub hk3]
        push_cast
        linarith
      linarith
    have hlt : 1 / (2 * ((k : ℝ) - 1)) < ε := by
      have hmul : 2 ≤ ((k : ℝ) - 1) * ε := (div_le_iff₀ hε).mp hk_large
      rw [div_lt_iff₀ (by positivity)]
      linarith
    rw [Real.dist_eq]
    exact habs.trans_lt hlt
  have hconv := corollary_1_para_orthogonal_convergence F hF_mod p q hpq
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hpr
    hsz_nu τ z_full hz_full_inj hz_full_roots
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := hconv (ε / 2) (half_pos hε)
  refine ⟨max 1 N₀, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left 1 N₀).trans hn
  have hn_ge : N₀ ≤ n := (le_max_right 1 N₀).trans hn
  have hMn_ge : N₀ ≤ M n := hn_ge.trans (hM_ge_n n hn1)
  have hMn2 : 2 ≤ M n := hM_ge n hn1
  have hm1 : 1 ≤ m n := hm_ge n hn1
  have hdeg := hdeg_rel n hn1
  let Ln : LaurentPolynomial ℂ :=
    laurentLagrangeInterp (p (M n)) (z_full (M n)) (fun i ↦ F (z_full (M n) i))
  have hLn_span : Ln ∈ laurentSpan (m n - 1) (m n - 1) := by
    have h1 := laurentLagrangeInterp_mem_laurentSpan (q := M n - 1 - p (M n))
      (by change M n / 2 + (M n - 1 - M n / 2) = M n - 1; omega)
      (hz_full_inj (M n) (by omega)) (fun i ↦ F (z_full (M n) i))
    have hp_le : p (M n) ≤ m n - 1 := by change M n / 2 ≤ m n - 1; omega
    have hq_le : M n - 1 - p (M n) ≤ m n - 1 := by change M n - 1 - M n / 2 ≤ m n - 1; omega
    exact laurentSpan_mono hp_le hq_le h1
  have hcirc_err : ∀ ζ : Circle, ‖evalCircle Ln ζ - F_fn ζ‖ < ε / 2 := fun ζ ↦ hN₀ (M n) hMn_ge ζ
  have hLn_interp : ∀ i : Fin (M n), evalCircle Ln (z_circ n i) = F_fn (z_circ n i) := by
    intro i
    have hmem_roots : (paraOrthogPoly ν (M n) τ).eval (z_circ n i : ℂ) = 0 := hz_roots n hn1 i
    have hP_split := paraOrthog_eq_C_mul_nodalPoly_of_roots hsupp (by omega : 1 ≤ M n) τ
      (hz_full_inj (M n) (by omega)) (hz_full_roots (M n) (by omega))
    rw [hP_split, eval_mul, eval_C, nodalPoly_def, eval_prod, mul_eq_zero] at hmem_roots
    have hc_ne : 1 + (τ : ℂ) * starRingEnd ℂ (verblunskyAlpha ν (M n)) ≠ 0 :=
      norm_ne_zero_iff.mp (norm_one_add_mul_conj_alpha_pos hsupp (by omega : 1 ≤ M n) τ).ne'
    have hprod_zero := hmem_roots.resolve_left hc_ne
    rw [Finset.prod_eq_zero_iff] at hprod_zero
    obtain ⟨k, _, hk_eq⟩ := hprod_zero
    rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hk_eq
    have hz_eq_k : z_circ n i = z_full (M n) k := Subtype.ext hk_eq
    rw [hz_eq_k]
    exact evalCircle_laurentLagrangeInterp_node (p (M n))
      (hz_full_inj (M n) (by omega)) (fun idx ↦ F (z_full (M n) idx)) k
  let pn : ℝ[X] := symmRealPolyOfLaurent (m n - 1) Ln
  have hpn_eq : pn = polyLagrangeInterp (x_int n) (fun j ↦ f (x_int n j)) := by
    refine symmRealPolyOfLaurent_eq_polyLagrangeInterp hm1 (hx_inj n hn1) f hLn_span ?_
    intro j
    obtain ⟨ζ, hre, ⟨i₁, hi₁⟩, ⟨i₂, hi₂⟩⟩ := hcover n hn1 j
    refine ⟨ζ, hre, ?_, ?_⟩
    · rw [← hi₁, hLn_interp i₁]
      change (f (z_circ n i₁ : ℂ).re : ℂ) = (f (x_int n j) : ℂ)
      rw [hi₁, hre]
    · rw [← hi₂, hLn_interp i₂]
      change (f (z_circ n i₂ : ℂ).re : ℂ) = (f (x_int n j) : ℂ)
      rw [hi₂, re_circle_inv, hre]
  have hsup_le : sSup ((fun x : ℝ ↦
      |(polyLagrangeInterp (x_int n) (fun j ↦ f (x_int n j))).eval x - f x|) ''
      Set.Icc (-1 : ℝ) 1) ≤ ε / 2 := by
    rw [← hpn_eq]
    refine csSup_le ?_ ?_
    · exact ⟨|pn.eval 0 - f 0|, 0, ⟨by norm_num, by norm_num⟩, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      have hbound := abs_eval_symmRealPolyOfLaurent_sub_le hLn_span f hx
      have h1 := (hcirc_err (upperCircleLift x hx)).le
      have h2 := (hcirc_err (upperCircleLift x hx)⁻¹).le
      change ‖evalCircle Ln (upperCircleLift x hx) - (f (upperCircleLift x hx : ℂ).re : ℂ)‖ ≤ ε / 2
        at h1
      change ‖evalCircle Ln (upperCircleLift x hx)⁻¹ -
        (f (((upperCircleLift x hx)⁻¹ : Circle) : ℂ).re : ℂ)‖ ≤ ε / 2 at h2
      rw [re_upperCircleLift] at h1
      rw [re_upperCircleLift_inv] at h2
      linarith
  have hsup_nonneg : 0 ≤ sSup ((fun x : ℝ ↦
      |(polyLagrangeInterp (x_int n) (fun j ↦ f (x_int n j))).eval x - f x|) ''
      Set.Icc (-1 : ℝ) 1) :=
    le_csSup_of_le (by
      let ln := polyLagrangeInterp (x_int n) (fun j ↦ f (x_int n j))
      obtain ⟨Mf, hMf⟩ :=
        (isCompact_Icc : IsCompact (Set.Icc (-1 : ℝ) 1)).exists_bound_of_continuousOn hf_cont.norm
      refine ⟨(∑ i ∈ ln.support, |ln.coeff i|) + Mf, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      have hx_abs : |x| ≤ 1 := abs_le.mpr hx
      have hln_le : |ln.eval x| ≤ ∑ i ∈ ln.support, |ln.coeff i| := by
        rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [abs_mul, abs_pow]
        exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hx_abs)
      have hf_le : |f x| ≤ Mf := by
        have hb := hMf x hx
        rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs] at hb
        exact hb
      calc |ln.eval x - f x| ≤ |ln.eval x| + |f x| := abs_sub _ _
        _ ≤ (∑ i ∈ ln.support, |ln.coeff i|) + Mf := add_le_add hln_le hf_le)
      ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩ (abs_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nonneg]
  linarith

/-! ### Nodal Adjoining Helpers for Theorem 5 -/

/-- Adjoin two endpoints `a, b : ℝ` to `x : Fin n → ℝ`. -/
def adjoinTwoIntervalNodes (a b : ℝ) {n : ℕ} (x : Fin n → ℝ) : Fin (n + 2) → ℝ :=
  Fin.cases a (Fin.cases b x)

/-- Adjoin one endpoint `a : ℝ` to `x : Fin n → ℝ`. -/
def adjoinOneIntervalNodes (a : ℝ) {n : ℕ} (x : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.cases a x

private lemma adjoinTwoIntervalNodes_injective {a b : ℝ} (hab : a ≠ b) {n : ℕ} {x : Fin n → ℝ}
    (hx_inj : Function.Injective x) (hxa : ∀ j : Fin n, x j ≠ a) (hxb : ∀ j : Fin n, x j ≠ b) :
    Function.Injective (adjoinTwoIntervalNodes a b x) := by
  intro i j hij
  rcases i with ⟨_ | _ | i', hi'⟩ <;> rcases j with ⟨_ | _ | j', hj'⟩
  · rfl
  · exact absurd hij hab
  · exact absurd hij.symm (hxa ⟨j', by omega⟩)
  · exact absurd hij hab.symm
  · rfl
  · exact absurd hij.symm (hxb ⟨j', by omega⟩)
  · exact absurd hij (hxa ⟨i', by omega⟩)
  · exact absurd hij (hxb ⟨i', by omega⟩)
  · have hidx := congrArg Fin.val (hx_inj hij)
    dsimp only [Fin.val] at hidx
    exact Fin.ext (by dsimp only; omega)

private lemma adjoinOneIntervalNodes_injective {a : ℝ} {n : ℕ} {x : Fin n → ℝ}
    (hx_inj : Function.Injective x) (hxa : ∀ j : Fin n, x j ≠ a) :
    Function.Injective (adjoinOneIntervalNodes a x) := by
  intro i j hij
  rcases i with ⟨_ | i', hi'⟩ <;> rcases j with ⟨_ | j', hj'⟩
  · rfl
  · exact absurd hij.symm (hxa ⟨j', by omega⟩)
  · exact absurd hij (hxa ⟨i', by omega⟩)
  · have hidx := congrArg Fin.val (hx_inj hij)
    dsimp only [Fin.val] at hidx
    exact Fin.ext (by dsimp only; omega)

private def adjoinTwoCircleNodes (ζ₁ ζ₂ : Circle) {n : ℕ} (x : Fin n → ℝ)
    (hx : ∀ j : Fin n, x j ∈ Set.Ioo (-1 : ℝ) 1) : Fin (2 * n + 2) → Circle :=
  fun idx ↦
    if h0 : idx.val = 0 then ζ₁
    else if h1 : idx.val = 1 then ζ₂
    else pairedCircleNodes x hx ⟨idx.val - 2, by omega⟩

private def adjoinOneCircleNodes (ζ₁ : Circle) {n : ℕ} (x : Fin n → ℝ)
    (hx : ∀ j : Fin n, x j ∈ Set.Ioo (-1 : ℝ) 1) : Fin (2 * n + 1) → Circle :=
  fun idx ↦
    if h0 : idx.val = 0 then ζ₁
    else pairedCircleNodes x hx ⟨idx.val - 1, by omega⟩

private lemma adjoinTwoCircleNodes_add_two (ζ₁ ζ₂ : Circle) {n : ℕ} (x : Fin n → ℝ)
    (hx : ∀ j : Fin n, x j ∈ Set.Ioo (-1 : ℝ) 1) (k : Fin (n + n)) :
    adjoinTwoCircleNodes ζ₁ ζ₂ x hx ⟨k.val + 2, by omega⟩ = pairedCircleNodes x hx k := by
  dsimp only [adjoinTwoCircleNodes]
  rw [dite_eq_right (by omega), dite_eq_right (by omega)]
  rfl

private lemma adjoinOneCircleNodes_add_one (ζ₁ : Circle) {n : ℕ} (x : Fin n → ℝ)
    (hx : ∀ j : Fin n, x j ∈ Set.Ioo (-1 : ℝ) 1) (k : Fin (n + n)) :
    adjoinOneCircleNodes ζ₁ x hx ⟨k.val + 1, by omega⟩ = pairedCircleNodes x hx k := by
  dsimp only [adjoinOneCircleNodes]
  rw [dite_eq_right (by omega)]
  rfl

private lemma im_pairedCircleNodes_ne_zero {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ j : Fin n, x j ∈ Set.Ioo (-1 : ℝ) 1) (k : Fin (n + n)) :
    (pairedCircleNodes x hx k : ℂ).im ≠ 0 := by
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) k
  · simp only [pairedCircleNodes, Fin.addCases_left]
    exact (Real.sqrt_pos.mpr (by nlinarith [(hx j).1, (hx j).2])).ne'
  · simp only [pairedCircleNodes, Fin.addCases_right, Circle.coe_inv_eq_conj, Complex.conj_im]
    exact neg_ne_zero.mpr (Real.sqrt_pos.mpr (by nlinarith [(hx j).1, (hx j).2])).ne'

private lemma adjoinTwoCircleNodes_injective {ζ₁ ζ₂ : Circle} (hζ : ζ₁ ≠ ζ₂)
    (him₁ : (ζ₁ : ℂ).im = 0) (him₂ : (ζ₂ : ℂ).im = 0)
    {n : ℕ} {x : Fin n → ℝ} (hx_inj : Function.Injective x)
    (hx : ∀ j : Fin n, x j ∈ Set.Ioo (-1 : ℝ) 1) :
    Function.Injective (adjoinTwoCircleNodes ζ₁ ζ₂ x hx) := by
  intro i j hij
  dsimp only [adjoinTwoCircleNodes] at hij
  by_cases hi0 : i.val = 0
  · rw [dite_eq_left hi0] at hij
    by_cases hj0 : j.val = 0
    · exact Fin.ext (by omega)
    · rw [dite_eq_right hj0] at hij
      by_cases hj1 : j.val = 1
      · rw [dite_eq_left hj1] at hij; exact absurd hij hζ
      · rw [dite_eq_right hj1] at hij
        have him := congrArg (fun z : Circle ↦ (z : ℂ).im) hij
        rw [him₁] at him; exact absurd him.symm (im_pairedCircleNodes_ne_zero hx _)
  · rw [dite_eq_right hi0] at hij
    by_cases hi1 : i.val = 1
    · rw [dite_eq_left hi1] at hij
      by_cases hj0 : j.val = 0
      · rw [dite_eq_left hj0] at hij; exact absurd hij hζ.symm
      · rw [dite_eq_right hj0] at hij
        by_cases hj1 : j.val = 1
        · exact Fin.ext (by omega)
        · rw [dite_eq_right hj1] at hij
          have him := congrArg (fun z : Circle ↦ (z : ℂ).im) hij
          rw [him₂] at him; exact absurd him.symm (im_pairedCircleNodes_ne_zero hx _)
    · rw [dite_eq_right hi1] at hij
      by_cases hj0 : j.val = 0
      · rw [dite_eq_left hj0] at hij
        have him := congrArg (fun z : Circle ↦ (z : ℂ).im) hij
        rw [him₁] at him; exact absurd him (im_pairedCircleNodes_ne_zero hx _)
      · rw [dite_eq_right hj0] at hij
        by_cases hj1 : j.val = 1
        · rw [dite_eq_left hj1] at hij
          have him := congrArg (fun z : Circle ↦ (z : ℂ).im) hij
          rw [him₂] at him; exact absurd him (im_pairedCircleNodes_ne_zero hx _)
        · rw [dite_eq_right hj1] at hij
          have hidx := congrArg Fin.val (pairedCircleNodes_injective hx_inj hx hij)
          dsimp only at hidx
          exact Fin.ext (by omega)

private lemma adjoinOneCircleNodes_injective {ζ₁ : Circle} (him₁ : (ζ₁ : ℂ).im = 0)
    {n : ℕ} {x : Fin n → ℝ} (hx_inj : Function.Injective x)
    (hx : ∀ j : Fin n, x j ∈ Set.Ioo (-1 : ℝ) 1) :
    Function.Injective (adjoinOneCircleNodes ζ₁ x hx) := by
  intro i j hij
  dsimp only [adjoinOneCircleNodes] at hij
  by_cases hi0 : i.val = 0
  · rw [dite_eq_left hi0] at hij
    by_cases hj0 : j.val = 0
    · exact Fin.ext (by omega)
    · rw [dite_eq_right hj0] at hij
      have him := congrArg (fun z : Circle ↦ (z : ℂ).im) hij
      rw [him₁] at him; exact absurd him.symm (im_pairedCircleNodes_ne_zero hx _)
  · rw [dite_eq_right hi0] at hij
    by_cases hj0 : j.val = 0
    · rw [dite_eq_left hj0] at hij
      have him := congrArg (fun z : Circle ↦ (z : ℂ).im) hij
      rw [him₁] at him; exact absurd him (im_pairedCircleNodes_ne_zero hx _)
    · rw [dite_eq_right hj0] at hij
      have hidx := congrArg Fin.val (pairedCircleNodes_injective hx_inj hx hij)
      dsimp only at hidx
      exact Fin.ext (by omega)

private lemma pairedCircleNodes_exists_exp_cos {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ j : Fin n, x j ∈ Set.Ioo (-1 : ℝ) 1) (idx : Fin (n + n)) :
    ∃ θ : ℝ, Circle.exp θ = pairedCircleNodes x hx idx ∧
      Real.cos θ = x (Fin.addCases (fun j ↦ j) (fun j ↦ j) idx) := by
  obtain ⟨θ, hθ⟩ := exists_circle_exp (pairedCircleNodes x hx idx)
  refine ⟨θ, hθ, ?_⟩
  have hre := congrArg (fun z : Circle ↦ (z : ℂ).re) hθ
  rw [re_circle_exp] at hre
  rw [hre, re_pairedCircleNodes]

/-! ### Theorem 5 (Items (i), (ii), (iii)) -/

/-- **Theorem 5 (item (i))**: for `dμ₂(x) = (1 - x^2) dμ₁(x)`, Lagrange
interpolation at the zeros of `P_n(x, μ₂)` adjoined with `±1` converges uniformly to `f(x)` on
`[-1, 1]` whenever `λ(f, δ) = o(δ^{1/2})`. -/
theorem theorem_5_modified_szego_interval_convergence_i
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Icc (-1 : ℝ) 1))
    (hf_mod : IsLittleOHalf (intervalModulus (fun x : ℝ ↦ (f x : ℂ))))
    {g : ℝ → ℝ} (hsz : IsAnalyticPositiveSzegoWeight g)
    {P₂ : ℕ → ℝ[X]} (hP₂ : IsIntervalMOPS g (fun x : ℝ ↦ 1 - x ^ 2) P₂)
    (x_nodes : ∀ n : ℕ, Fin n → ℝ)
    (hx_inj : ∀ n : ℕ, 1 ≤ n → Function.Injective (x_nodes n))
    (hx_mem : ∀ n : ℕ, 1 ≤ n → ∀ j : Fin n, x_nodes n j ∈ Set.Ioo (-1 : ℝ) 1)
    (hx_roots : ∀ n : ℕ, 1 ≤ n → ∀ j : Fin n, (P₂ n).eval (x_nodes n j) = 0) :
    Tendsto (fun n : ℕ ↦
      sSup ((fun x : ℝ ↦
        |(polyLagrangeInterp (adjoinTwoIntervalNodes 1 (-1) (x_nodes n))
          (fun j ↦ f (adjoinTwoIntervalNodes 1 (-1) (x_nodes n) j))).eval x - f x|) ''
        Set.Icc (-1 : ℝ) 1))
      atTop (nhds 0) := by
  let ν := szegoCircleMeasure g
  refine symm_paraOrthog_interval_convergence hf_cont hf_mod hsz (-1)
    (m := fun n ↦ n + 2) (M := fun n ↦ 2 * n + 2)
    (fun _ _ ↦ by omega) (fun _ _ ↦ by omega) (fun _ _ ↦ by omega)
    (fun n ↦ adjoinTwoIntervalNodes 1 (-1) (x_nodes n))
    (fun n hn ↦ adjoinTwoIntervalNodes_injective (by norm_num) (hx_inj n hn)
      (fun j ↦ (hx_mem n hn j).2.ne) (fun j ↦ (hx_mem n hn j).1.ne'))
    (fun n hn j ↦ by
      dsimp only [adjoinTwoIntervalNodes]
      refine Fin.cases (by rw [Fin.cases_zero]; exact ⟨by norm_num, by norm_num⟩) (fun j' ↦ ?_) j
      refine Fin.cases (by rw [Fin.cases_succ, Fin.cases_zero]; exact ⟨by norm_num, by norm_num⟩)
        (fun j'' ↦ ?_) j'
      rw [Fin.cases_succ, Fin.cases_succ]
      exact ⟨(hx_mem n hn j'').1.le, (hx_mem n hn j'').2.le⟩)
    (fun n ↦ if hn : 1 ≤ n then adjoinTwoCircleNodes 1 (-1) (x_nodes n) (hx_mem n hn)
      else rotatedRootsOfUnity 1 (2 * n + 2))
    (fun n hn ↦ by
      rw [dite_eq_left hn]
      have h1ne : (1 : Circle) ≠ -1 := by
        intro h
        have hre := congrArg (fun z : Circle ↦ (z : ℂ).re) h
        rw [Circle.coe_one, Circle.coe_neg, Circle.coe_one, Complex.one_re, Complex.neg_re] at hre
        norm_num at hre
      have him1 : ((1 : Circle) : ℂ).im = 0 := by rw [Circle.coe_one, Complex.one_im]
      have him2 : ((-1 : Circle) : ℂ).im = 0 := by
        rw [Circle.coe_neg, Circle.coe_one, Complex.neg_im, Complex.one_im, neg_zero]
      exact adjoinTwoCircleNodes_injective h1ne him1 him2 (hx_inj n hn) (hx_mem n hn))
    (fun n hn i ↦ by
      rw [dite_eq_left hn]
      have heval_theta : ∀ θ : ℝ, Real.sin θ * (P₂ n).eval (Real.cos θ) = 0 →
          (paraOrthogPoly ν (2 * n + 2) (-1)).eval (Circle.exp θ : ℂ) = 0 := by
        intro θ hzero
        have hid := garcia_identity_mu2 hsz hP₂ n θ
        rw [hzero, Complex.ofReal_zero] at hid
        have hden_ne : (1 / ((2 : ℂ) ^ (n + 1) * Complex.I *
            (1 - (opucPhi ν (2 * n + 2)).eval 0) * (Circle.exp θ : ℂ) ^ (n + 1))) ≠ 0 := by
          refine one_div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
            (pow_ne_zero _ (by norm_num)) Complex.I_ne_zero) ?_)
            (pow_ne_zero _ (Circle.coe_ne_zero _)))
          have hb := (opucPhi_szego_eval_zero_bounds hsz (2 * n + 2)).2 (by omega)
          intro h0
          have hre0 := congrArg Complex.re h0
          rw [Complex.sub_re, Complex.one_re, Complex.zero_re] at hre0
          linarith
        exact (mul_eq_zero.mp hid.symm).resolve_left hden_ne
      rcases i with ⟨_ | _ | k, hk⟩
      · have h1 : (1 : Circle) = Circle.exp 0 := Subtype.ext (by
          rw [Circle.coe_exp, Complex.ofReal_zero, zero_mul, Complex.exp_zero, Circle.coe_one])
        change (paraOrthogPoly ν (2 * n + 2) (-1)).eval ((1 : Circle) : ℂ) = 0
        conv_lhs => arg 1; arg 1; rw [h1]
        exact heval_theta 0 (by simp)
      · have h1 : (-1 : Circle) = Circle.exp Real.pi := Subtype.ext (by
          rw [Circle.coe_exp, Complex.exp_pi_mul_I, Circle.coe_neg, Circle.coe_one])
        change (paraOrthogPoly ν (2 * n + 2) (-1)).eval ((-1 : Circle) : ℂ) = 0
        conv_lhs => arg 1; arg 1; rw [h1]
        exact heval_theta Real.pi (by simp)
      · obtain ⟨θ, hθ, hcos⟩ := pairedCircleNodes_exists_exp_cos (hx_mem n hn) ⟨k, by omega⟩
        change (paraOrthogPoly ν (2 * n + 2) (-1)).eval
          (pairedCircleNodes (x_nodes n) (hx_mem n hn) ⟨k, by omega⟩ : ℂ) = 0
        rw [← hθ]
        exact heval_theta θ (by rw [hcos, hx_roots n hn, mul_zero]))
    (fun n hn j ↦ by
      rw [dite_eq_left hn]
      dsimp only [adjoinTwoIntervalNodes]
      refine Fin.cases ?_ (fun j' ↦ ?_) j
      · refine ⟨1, by rw [Fin.cases_zero, Circle.coe_one, Complex.one_re],
          ⟨⟨0, by omega⟩, rfl⟩, ⟨⟨0, by omega⟩, inv_one.symm⟩⟩
      · refine Fin.cases ?_ (fun j'' ↦ ?_) j'
        · refine ⟨-1, by rw [Fin.cases_succ, Fin.cases_zero, Circle.coe_neg, Circle.coe_one,
              Complex.neg_re, Complex.one_re],
            ⟨⟨1, by omega⟩, rfl⟩, ⟨⟨1, by omega⟩, by rw [inv_neg, inv_one]; rfl⟩⟩
        · let ζ := upperCircleLift (x_nodes n j'')
            ⟨(hx_mem n hn j'').1.le, (hx_mem n hn j'').2.le⟩
          have hre_ζ : (ζ : ℂ).re = Fin.cases 1 (Fin.cases (-1) (x_nodes n))
              (Fin.succ (Fin.succ j'')) := by
            rw [Fin.cases_succ, Fin.cases_succ]
            exact re_upperCircleLift _ _
          exact ⟨ζ, hre_ζ,
            ⟨⟨j''.val + 2, by omega⟩,
              (adjoinTwoCircleNodes_add_two 1 (-1) (x_nodes n) (hx_mem n hn)
                (Fin.castAdd n j'')).trans (pairedCircleNodes_left (x_nodes n) (hx_mem n hn) j'')⟩,
            ⟨⟨n + j''.val + 2, by omega⟩,
              (adjoinTwoCircleNodes_add_two 1 (-1) (x_nodes n) (hx_mem n hn)
                (Fin.natAdd n j'')).trans (pairedCircleNodes_right (x_nodes n) (hx_mem n hn) j'')⟩⟩)
    (fun _ _ ↦ by omega)

/-- **Theorem 5 (item (ii))**: for `dμ₃(x) = (1 - x) dμ₁(x)`, Lagrange
interpolation at the zeros of `P_n(x, μ₃)` adjoined with `1` converges uniformly to `f(x)` on
`[-1, 1]` whenever `λ(f, δ) = o(δ^{1/2})`. -/
theorem theorem_5_modified_szego_interval_convergence_ii
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Icc (-1 : ℝ) 1))
    (hf_mod : IsLittleOHalf (intervalModulus (fun x : ℝ ↦ (f x : ℂ))))
    {g : ℝ → ℝ} (hsz : IsAnalyticPositiveSzegoWeight g)
    {P₃ : ℕ → ℝ[X]} (hP₃ : IsIntervalMOPS g (fun x : ℝ ↦ 1 - x) P₃)
    (x_nodes : ∀ n : ℕ, Fin n → ℝ)
    (hx_inj : ∀ n : ℕ, 1 ≤ n → Function.Injective (x_nodes n))
    (hx_mem : ∀ n : ℕ, 1 ≤ n → ∀ j : Fin n, x_nodes n j ∈ Set.Ioo (-1 : ℝ) 1)
    (hx_roots : ∀ n : ℕ, 1 ≤ n → ∀ j : Fin n, (P₃ n).eval (x_nodes n j) = 0) :
    Tendsto (fun n : ℕ ↦
      sSup ((fun x : ℝ ↦
        |(polyLagrangeInterp (adjoinOneIntervalNodes 1 (x_nodes n))
          (fun j ↦ f (adjoinOneIntervalNodes 1 (x_nodes n) j))).eval x - f x|) ''
        Set.Icc (-1 : ℝ) 1))
      atTop (nhds 0) := by
  let ν := szegoCircleMeasure g
  refine symm_paraOrthog_interval_convergence hf_cont hf_mod hsz (-1)
    (m := fun n ↦ n + 1) (M := fun n ↦ 2 * n + 1)
    (fun _ _ ↦ by omega) (fun _ _ ↦ by omega) (fun _ _ ↦ by omega)
    (fun n ↦ adjoinOneIntervalNodes 1 (x_nodes n))
    (fun n hn ↦ adjoinOneIntervalNodes_injective (hx_inj n hn)
      (fun j ↦ (hx_mem n hn j).2.ne))
    (fun n hn j ↦ by
      dsimp only [adjoinOneIntervalNodes]
      refine Fin.cases (by rw [Fin.cases_zero]; exact ⟨by norm_num, by norm_num⟩) (fun j' ↦ ?_) j
      rw [Fin.cases_succ]
      exact ⟨(hx_mem n hn j').1.le, (hx_mem n hn j').2.le⟩)
    (fun n ↦ if hn : 1 ≤ n then adjoinOneCircleNodes 1 (x_nodes n) (hx_mem n hn)
      else rotatedRootsOfUnity 1 (2 * n + 1))
    (fun n hn ↦ by
      rw [dite_eq_left hn]
      have him1 : ((1 : Circle) : ℂ).im = 0 := by rw [Circle.coe_one, Complex.one_im]
      exact adjoinOneCircleNodes_injective him1 (hx_inj n hn) (hx_mem n hn))
    (fun n hn i ↦ by
      rw [dite_eq_left hn]
      have heval_theta : ∀ θ : ℝ,
          Real.sqrt 2 * Real.sin (θ / 2) * (P₃ n).eval (Real.cos θ) = 0 →
          (paraOrthogPoly ν (2 * n + 1) (-1)).eval (Circle.exp θ : ℂ) = 0 := by
        intro θ hzero
        have hid := garcia_identity_mu3 hsz hP₃ n θ
        rw [hzero, Complex.ofReal_zero] at hid
        have hsqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
          exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
        have hden_ne : (1 / ((2 : ℂ) ^ n * (Real.sqrt 2 : ℂ) * Complex.I *
            (1 - (opucPhi ν (2 * n + 1)).eval 0) *
            (Circle.exp (θ / 2) : ℂ) ^ (2 * n + 1))) ≠ 0 := by
          refine one_div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
            (pow_ne_zero _ (by norm_num)) hsqrt2_ne) Complex.I_ne_zero) ?_)
            (pow_ne_zero _ (Circle.coe_ne_zero _)))
          have hb := (opucPhi_szego_eval_zero_bounds hsz (2 * n + 1)).2 (by omega)
          intro h0
          have hre0 := congrArg Complex.re h0
          rw [Complex.sub_re, Complex.one_re, Complex.zero_re] at hre0
          linarith
        exact (mul_eq_zero.mp hid.symm).resolve_left hden_ne
      rcases i with ⟨_ | k, hk⟩
      · have h1 : (1 : Circle) = Circle.exp 0 := Subtype.ext (by
          rw [Circle.coe_exp, Complex.ofReal_zero, zero_mul, Complex.exp_zero, Circle.coe_one])
        change (paraOrthogPoly ν (2 * n + 1) (-1)).eval ((1 : Circle) : ℂ) = 0
        conv_lhs => arg 1; arg 1; rw [h1]
        exact heval_theta 0 (by simp)
      · obtain ⟨θ, hθ, hcos⟩ := pairedCircleNodes_exists_exp_cos (hx_mem n hn) ⟨k, by omega⟩
        change (paraOrthogPoly ν (2 * n + 1) (-1)).eval
          (pairedCircleNodes (x_nodes n) (hx_mem n hn) ⟨k, by omega⟩ : ℂ) = 0
        rw [← hθ]
        exact heval_theta θ (by rw [hcos, hx_roots n hn, mul_zero]))
    (fun n hn j ↦ by
      rw [dite_eq_left hn]
      dsimp only [adjoinOneIntervalNodes]
      refine Fin.cases ?_ (fun j' ↦ ?_) j
      · refine ⟨1, by rw [Fin.cases_zero, Circle.coe_one, Complex.one_re],
          ⟨⟨0, by omega⟩, rfl⟩, ⟨⟨0, by omega⟩, inv_one.symm⟩⟩
      · let ζ := upperCircleLift (x_nodes n j')
          ⟨(hx_mem n hn j').1.le, (hx_mem n hn j').2.le⟩
        have hre_ζ : (ζ : ℂ).re = Fin.cases 1 (x_nodes n) (Fin.succ j') := by
          rw [Fin.cases_succ]
          exact re_upperCircleLift _ _
        exact ⟨ζ, hre_ζ,
          ⟨⟨j'.val + 1, by omega⟩,
            (adjoinOneCircleNodes_add_one 1 (x_nodes n) (hx_mem n hn)
              (Fin.castAdd n j')).trans (pairedCircleNodes_left (x_nodes n) (hx_mem n hn) j')⟩,
          ⟨⟨n + j'.val + 1, by omega⟩,
            (adjoinOneCircleNodes_add_one 1 (x_nodes n) (hx_mem n hn)
              (Fin.natAdd n j')).trans (pairedCircleNodes_right (x_nodes n) (hx_mem n hn) j')⟩⟩)
    (fun _ _ ↦ by omega)

/-- **Theorem 5 (item (iii))**: for `dμ₄(x) = (1 + x) dμ₁(x)`, Lagrange
interpolation at the zeros of `P_n(x, μ₄)` adjoined with `-1` converges uniformly to `f(x)` on
`[-1, 1]` whenever `λ(f, δ) = o(δ^{1/2})`. -/
theorem theorem_5_modified_szego_interval_convergence_iii
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Icc (-1 : ℝ) 1))
    (hf_mod : IsLittleOHalf (intervalModulus (fun x : ℝ ↦ (f x : ℂ))))
    {g : ℝ → ℝ} (hsz : IsAnalyticPositiveSzegoWeight g)
    {P₄ : ℕ → ℝ[X]} (hP₄ : IsIntervalMOPS g (fun x : ℝ ↦ 1 + x) P₄)
    (x_nodes : ∀ n : ℕ, Fin n → ℝ)
    (hx_inj : ∀ n : ℕ, 1 ≤ n → Function.Injective (x_nodes n))
    (hx_mem : ∀ n : ℕ, 1 ≤ n → ∀ j : Fin n, x_nodes n j ∈ Set.Ioo (-1 : ℝ) 1)
    (hx_roots : ∀ n : ℕ, 1 ≤ n → ∀ j : Fin n, (P₄ n).eval (x_nodes n j) = 0) :
    Tendsto (fun n : ℕ ↦
      sSup ((fun x : ℝ ↦
        |(polyLagrangeInterp (adjoinOneIntervalNodes (-1) (x_nodes n))
          (fun j ↦ f (adjoinOneIntervalNodes (-1) (x_nodes n) j))).eval x - f x|) ''
        Set.Icc (-1 : ℝ) 1))
      atTop (nhds 0) := by
  let ν := szegoCircleMeasure g
  refine symm_paraOrthog_interval_convergence hf_cont hf_mod hsz 1
    (m := fun n ↦ n + 1) (M := fun n ↦ 2 * n + 1)
    (fun _ _ ↦ by omega) (fun _ _ ↦ by omega) (fun _ _ ↦ by omega)
    (fun n ↦ adjoinOneIntervalNodes (-1) (x_nodes n))
    (fun n hn ↦ adjoinOneIntervalNodes_injective (hx_inj n hn)
      (fun j ↦ (hx_mem n hn j).1.ne'))
    (fun n hn j ↦ by
      dsimp only [adjoinOneIntervalNodes]
      refine Fin.cases (by rw [Fin.cases_zero]; exact ⟨by norm_num, by norm_num⟩) (fun j' ↦ ?_) j
      rw [Fin.cases_succ]
      exact ⟨(hx_mem n hn j').1.le, (hx_mem n hn j').2.le⟩)
    (fun n ↦ if hn : 1 ≤ n then adjoinOneCircleNodes (-1) (x_nodes n) (hx_mem n hn)
      else rotatedRootsOfUnity 1 (2 * n + 1))
    (fun n hn ↦ by
      rw [dite_eq_left hn]
      have him1 : ((-1 : Circle) : ℂ).im = 0 := by
        rw [Circle.coe_neg, Circle.coe_one, Complex.neg_im, Complex.one_im, neg_zero]
      exact adjoinOneCircleNodes_injective him1 (hx_inj n hn) (hx_mem n hn))
    (fun n hn i ↦ by
      rw [dite_eq_left hn]
      have heval_theta : ∀ θ : ℝ,
          Real.sqrt 2 * Real.cos (θ / 2) * (P₄ n).eval (Real.cos θ) = 0 →
          (paraOrthogPoly ν (2 * n + 1) 1).eval (Circle.exp θ : ℂ) = 0 := by
        intro θ hzero
        have hid := garcia_identity_mu4 hsz hP₄ n θ
        rw [hzero, Complex.ofReal_zero] at hid
        have hsqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
          exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
        have hden_ne : (1 / ((2 : ℂ) ^ n * (Real.sqrt 2 : ℂ) *
            (1 + (opucPhi ν (2 * n + 1)).eval 0) *
            (Circle.exp (θ / 2) : ℂ) ^ (2 * n + 1))) ≠ 0 := by
          refine one_div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
            (pow_ne_zero _ (by norm_num)) hsqrt2_ne) ?_)
            (pow_ne_zero _ (Circle.coe_ne_zero _)))
          have hb := (opucPhi_szego_eval_zero_bounds hsz (2 * n + 1)).1
          intro h0
          have hre0 := congrArg Complex.re h0
          rw [Complex.add_re, Complex.one_re, Complex.zero_re] at hre0
          linarith
        exact (mul_eq_zero.mp hid.symm).resolve_left hden_ne
      rcases i with ⟨_ | k, hk⟩
      · have h1 : (-1 : Circle) = Circle.exp Real.pi := Subtype.ext (by
          rw [Circle.coe_exp, Complex.exp_pi_mul_I, Circle.coe_neg, Circle.coe_one])
        change (paraOrthogPoly ν (2 * n + 1) 1).eval ((-1 : Circle) : ℂ) = 0
        conv_lhs => arg 1; arg 1; rw [h1]
        exact heval_theta Real.pi (by simp)
      · obtain ⟨θ, hθ, hcos⟩ := pairedCircleNodes_exists_exp_cos (hx_mem n hn) ⟨k, by omega⟩
        change (paraOrthogPoly ν (2 * n + 1) 1).eval
          (pairedCircleNodes (x_nodes n) (hx_mem n hn) ⟨k, by omega⟩ : ℂ) = 0
        rw [← hθ]
        exact heval_theta θ (by rw [hcos, hx_roots n hn, mul_zero]))
    (fun n hn j ↦ by
      rw [dite_eq_left hn]
      dsimp only [adjoinOneIntervalNodes]
      refine Fin.cases ?_ (fun j' ↦ ?_) j
      · refine ⟨-1, by rw [Fin.cases_zero, Circle.coe_neg, Circle.coe_one, Complex.neg_re,
            Complex.one_re],
          ⟨⟨0, by omega⟩, rfl⟩, ⟨⟨0, by omega⟩, by rw [inv_neg, inv_one]; rfl⟩⟩
      · let ζ := upperCircleLift (x_nodes n j')
          ⟨(hx_mem n hn j').1.le, (hx_mem n hn j').2.le⟩
        have hre_ζ : (ζ : ℂ).re = Fin.cases (-1) (x_nodes n) (Fin.succ j') := by
          rw [Fin.cases_succ]
          exact re_upperCircleLift _ _
        exact ⟨ζ, hre_ζ,
          ⟨⟨j'.val + 1, by omega⟩,
            (adjoinOneCircleNodes_add_one (-1) (x_nodes n) (hx_mem n hn)
              (Fin.castAdd n j')).trans (pairedCircleNodes_left (x_nodes n) (hx_mem n hn) j')⟩,
          ⟨⟨n + j'.val + 1, by omega⟩,
            (adjoinOneCircleNodes_add_one (-1) (x_nodes n) (hx_mem n hn)
              (Fin.natAdd n j')).trans (pairedCircleNodes_right (x_nodes n) (hx_mem n hn) j')⟩⟩)
    (fun _ _ ↦ by omega)

end Papers.arxiv_1705_06802
