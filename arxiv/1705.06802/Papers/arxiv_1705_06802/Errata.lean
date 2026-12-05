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

public import PaperLib.Analysis.OrthogonalPolynomials.UnitCircle
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_1705_06802.ParaOrthogonal

import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Boundary-Zero Counterexample for `arXiv:1705.06802v1`

Formal counterexample on the genuine unit-circle density measure
`dν(θ) = |1 - e^{iθ}|^2 dθ / (2π)` demonstrating that Theorem 3 in `arXiv:1705.06802v1`
requires the analytic extension of the Szegő function `D(z)` to be non-vanishing on `Circle`
(and not merely analytic across `Circle`).

## Main declarations

* `szegoBoundaryZeroWeight`, `szegoBoundaryZeroMeasure`: the weight `φ(z) = ‖1 - z‖^2` and
  corresponding `TauCeti.circleDensityMeasure φ` on `Circle` with entire Szegő function
  `D(z) = 1 - z`.
* `opucPhi_szegoBoundaryZeroMeasure`, `paraOrthogPoly_szegoBoundaryZeroMeasure_one`: exact
  polynomial formulas `Φ_n(z) = ∑_{k=0}^n ((k + 1)/(n + 1)) z^k` and
  `ω_n(z, 1) = ((n + 2)/(n + 1)) ∑_{k=0}^n z^k`.
* `theorem_3_szego_boundary_zero_counterexample`: proof that `‖ω_n(1, 1)‖ = n + 2` is unbounded
  as `n → ∞`, refuting conclusion (i) of Theorem 3 when `D` is allowed to vanish on `Circle`.

## Source correspondence

* `main.tex` (`arXiv:1705.06802v1`), Section 2, Theorem 3
  (lines 167–175).
-/

@[expose] public section
noncomputable section

open Filter Finset MeasureTheory Metric Polynomial
open scoped Topology

namespace Papers.arxiv_1705_06802

/-- The weight `φ(z) = ‖1 - z‖ ^ 2` on `ℂ`, whose restriction to `Circle` has entire Szegő
function `D(z) = 1 - z` vanishing at `z = 1`. -/
def szegoBoundaryZeroWeight (z : ℂ) : ℝ :=
  ‖1 - z‖ ^ 2

/-- The finite positive Borel measure `dν(θ) = |1 - e^{iθ}|^2 dθ / (2π)` on `Circle`. -/
def szegoBoundaryZeroMeasure : Measure Circle :=
  TauCeti.circleDensityMeasure szegoBoundaryZeroWeight

private lemma continuous_szegoBoundaryZeroWeight : Continuous szegoBoundaryZeroWeight :=
  (continuous_const.sub continuous_id).norm.pow 2

private lemma nonneg_szegoBoundaryZeroWeight (z : ℂ) : 0 ≤ szegoBoundaryZeroWeight z :=
  sq_nonneg _

/-- `szegoBoundaryZeroMeasure` is a finite measure on `Circle`. -/
theorem isFiniteMeasure_szegoBoundaryZeroMeasure :
    IsFiniteMeasure szegoBoundaryZeroMeasure :=
  TauCeti.isFiniteMeasure_circleDensityMeasure
    ((continuous_szegoBoundaryZeroWeight.comp (continuous_circleMap 0 1)).intervalIntegrable
      0 (2 * Real.pi))

/-- `szegoBoundaryZeroMeasure` has infinite topological support (`Circle \ {1} ⊆ support`). -/
theorem infinite_support_szegoBoundaryZeroMeasure :
    szegoBoundaryZeroMeasure.support.Infinite := by
  have hsub : ({1}ᶜ : Set Circle) ⊆ szegoBoundaryZeroMeasure.support := by
    intro z hz
    have hz1 : (1 : ℂ) - (z : ℂ) ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ hz (Set.mem_singleton_iff.mpr (Subtype.ext h.symm))
    exact mem_support_circleDensityMeasure_of_pos continuous_szegoBoundaryZeroWeight
      (fun w _ ↦ nonneg_szegoBoundaryZeroWeight w)
      (pow_pos (norm_pos_iff.mpr hz1) 2)
  have hinf_univ : (Set.univ : Set Circle).Infinite := by
    refine Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ ↦ Circle.exp (1 / ((n : ℝ) + 2))) ?_ (fun _ ↦ Set.mem_univ _)
    intro m n hmn
    rw [Circle.exp_eq_exp] at hmn
    obtain ⟨k, hk⟩ := hmn
    have hm_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hm_lt : 1 / ((m : ℝ) + 2) < 1 := by rw [div_lt_one hm_pos]; linarith
    have hn_lt : 1 / ((n : ℝ) + 2) < 1 := by rw [div_lt_one hn_pos]; linarith
    have hpi : (2 : ℝ) < 2 * Real.pi := by linarith [Real.two_le_pi]
    have hk0 : k = 0 := by
      by_contra hk_ne
      rcases lt_or_gt_of_ne hk_ne with hk_neg | hk_pos
      · have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk_neg
        nlinarith [div_pos zero_lt_one hm_pos, div_pos zero_lt_one hn_pos]
      · have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
        nlinarith [div_pos zero_lt_one hm_pos, div_pos zero_lt_one hn_pos]
    subst hk0
    simp only [Int.cast_zero, zero_mul, add_zero, one_div, inv_inj] at hk
    have : (m : ℝ) = (n : ℝ) := by linarith
    exact_mod_cast this
  rw [Set.compl_eq_univ_sdiff] at hsub
  exact (hinf_univ.sdiff (Set.finite_singleton (1 : Circle))).mono hsub

private lemma circleIntegrable_zpow_errata (c : ℂ) (k : ℤ) :
    CircleIntegrable (fun ζ : ℂ ↦ c * (ζ - 0) ^ k) 0 1 := by
  have hcont : Continuous (fun θ : ℝ ↦ c * (circleMap 0 1 θ - 0) ^ k) :=
    continuous_const.mul ((continuous_circleMap 0 1).sub continuous_const |>.zpow₀ k
      fun θ ↦ by simp)
  exact hcont.intervalIntegrable 0 (2 * Real.pi)

private lemma circleAverage_three_zpow_errata (a b c : ℂ) (i j k : ℤ) :
    Real.circleAverage (fun ζ : ℂ ↦ a * (ζ - 0) ^ i + b * (ζ - 0) ^ j + c * (ζ - 0) ^ k) 0 1 =
      (if i = 0 then a else 0) + (if j = 0 then b else 0) + (if k = 0 then c else 0) := by
  have ha := circleIntegrable_zpow_errata a i
  have hb := circleIntegrable_zpow_errata b j
  have hc := circleIntegrable_zpow_errata c k
  rw [Real.circleAverage_fun_add
      (f₁ := fun ζ ↦ a * (ζ - 0) ^ i + b * (ζ - 0) ^ j)
      (f₂ := fun ζ ↦ c * (ζ - 0) ^ k) (ha.add hb) hc,
    Real.circleAverage_fun_add
      (f₁ := fun ζ ↦ a * (ζ - 0) ^ i)
      (f₂ := fun ζ ↦ b * (ζ - 0) ^ j) ha hb]
  simp only [show ∀ (d : ℂ) (m : ℤ), (fun ζ : ℂ ↦ d * (ζ - 0) ^ m) = d • fun ζ ↦ (ζ - 0) ^ m
    from fun _ _ ↦ rfl, Real.circleAverage_smul, TauCeti.circleAverage_sub_zpow, smul_eq_mul,
    mul_ite, mul_one, mul_zero]

private lemma circlePolyInner_szegoBoundaryZeroMeasure_X_pow (k m : ℕ) :
    circlePolyInner szegoBoundaryZeroMeasure (X ^ k) (X ^ m) =
      (if k = m then (2 : ℂ) else 0) +
        (if (k : ℤ) + 1 - (m : ℤ) = 0 then (-1 : ℂ) else 0) +
        (if (k : ℤ) - 1 - (m : ℤ) = 0 then (-1 : ℂ) else 0) := by
  rw [circlePolyInner_def, szegoBoundaryZeroMeasure]
  have havg : ∫ z : Circle, (X ^ k).eval (z : ℂ) * starRingEnd ℂ ((X ^ m).eval (z : ℂ))
      ∂TauCeti.circleDensityMeasure szegoBoundaryZeroWeight =
      Real.circleAverage (fun ζ : ℂ ↦
        ((szegoBoundaryZeroWeight ζ : ℝ) : ℂ) * ((X ^ k).eval ζ * starRingEnd ℂ ((X ^ m).eval ζ)))
        0 1 := by
    simpa [Complex.real_smul, mul_assoc] using TauCeti.integral_circleDensityMeasure (E := ℂ)
      (continuous_szegoBoundaryZeroWeight.comp (continuous_circleMap 0 1)).aestronglyMeasurable
      (fun w _ ↦ nonneg_szegoBoundaryZeroWeight w)
      (fun ζ : ℂ ↦ (X ^ k).eval ζ * starRingEnd ℂ ((X ^ m).eval ζ))
  rw [havg]
  have heq : Set.EqOn
      (fun ζ : ℂ ↦ ((szegoBoundaryZeroWeight ζ : ℝ) : ℂ) *
        ((X ^ k).eval ζ * starRingEnd ℂ ((X ^ m).eval ζ)))
      (fun ζ : ℂ ↦ (2 : ℂ) * (ζ - 0) ^ ((k : ℤ) - (m : ℤ)) +
        (-1 : ℂ) * (ζ - 0) ^ ((k : ℤ) + 1 - (m : ℤ)) +
        (-1 : ℂ) * (ζ - 0) ^ ((k : ℤ) - 1 - (m : ℤ)))
      (Metric.sphere (0 : ℂ) |1|) := by
    intro ζ hζ
    rw [abs_one, mem_sphere_zero_iff_norm] at hζ
    have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ]; exact one_ne_zero)
    have hconj : starRingEnd ℂ ζ = ζ⁻¹ := by
      rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hζ]; simp
    have hw_eq : ((szegoBoundaryZeroWeight ζ : ℝ) : ℂ) = 2 - ζ - ζ⁻¹ := by
      dsimp only [szegoBoundaryZeroWeight]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, map_sub, map_one, hconj]
      have hzz : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ hζ_ne
      linear_combination hzz
    dsimp only
    rw [hw_eq, eval_pow, eval_X, eval_pow, eval_X, map_pow, hconj, sub_zero, inv_pow,
      ← zpow_natCast ζ, ← zpow_natCast ζ, ← zpow_neg]
    have h1 : ζ * (ζ ^ (k : ℤ) * ζ ^ (-(m : ℤ))) = ζ ^ ((k : ℤ) + 1 - (m : ℤ)) := by
      rw [← zpow_add₀ hζ_ne, ← zpow_one_add₀ hζ_ne]
      congr 1; ring
    have h2 : ζ⁻¹ * (ζ ^ (k : ℤ) * ζ ^ (-(m : ℤ))) = ζ ^ ((k : ℤ) - 1 - (m : ℤ)) := by
      have hneg1 : ζ⁻¹ = ζ ^ (-1 : ℤ) := (zpow_neg_one ζ).symm
      rw [hneg1, ← zpow_add₀ hζ_ne, ← zpow_add₀ hζ_ne]
      congr 1; ring
    have h0 : ζ ^ (k : ℤ) * ζ ^ (-(m : ℤ)) = ζ ^ ((k : ℤ) - (m : ℤ)) := by
      rw [← zpow_add₀ hζ_ne, ← sub_eq_add_neg]
    calc (2 - ζ - ζ⁻¹) * (ζ ^ (k : ℤ) * ζ ^ (-(m : ℤ)))
        = 2 * (ζ ^ (k : ℤ) * ζ ^ (-(m : ℤ))) +
            (-1) * (ζ * (ζ ^ (k : ℤ) * ζ ^ (-(m : ℤ)))) +
            (-1) * (ζ⁻¹ * (ζ ^ (k : ℤ) * ζ ^ (-(m : ℤ)))) := by ring
      _ = (2 : ℂ) * ζ ^ ((k : ℤ) - (m : ℤ)) +
            (-1 : ℂ) * ζ ^ ((k : ℤ) + 1 - (m : ℤ)) +
            (-1 : ℂ) * ζ ^ ((k : ℤ) - 1 - (m : ℤ)) := by rw [h1, h2, h0]
  rw [Real.circleAverage_congr_sphere heq, circleAverage_three_zpow_errata]
  simp [sub_eq_zero]

/-- Exact formula for the `n`-th monic orthogonal polynomial of `szegoBoundaryZeroMeasure`:
`Φ_n(z) = ∑_{k=0}^n ((k + 1)/(n + 1)) z^k`. -/
theorem opucPhi_szegoBoundaryZeroMeasure (n : ℕ) :
    opucPhi szegoBoundaryZeroMeasure n =
      ∑ k ∈ Finset.range (n + 1), C (((k : ℂ) + 1) / ((n : ℂ) + 1)) * X ^ k := by
  have : IsFiniteMeasure szegoBoundaryZeroMeasure := isFiniteMeasure_szegoBoundaryZeroMeasure
  have hsupp := infinite_support_szegoBoundaryZeroMeasure
  let q : ℂ[X] := ∑ k ∈ Finset.range (n + 1), C (((k : ℂ) + 1) / ((n : ℂ) + 1)) * X ^ k
  have hdeg_le : q.degree ≤ (n : WithBot ℕ) := by
    refine (degree_sum_le _ _).trans ((Finset.sup_le_iff).mpr fun k hk ↦ ?_)
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    calc (C (((k : ℂ) + 1) / ((n : ℂ) + 1)) * X ^ k).degree
        ≤ (C (((k : ℂ) + 1) / ((n : ℂ) + 1))).degree + (X ^ k : ℂ[X]).degree := degree_mul_le _ _
      _ ≤ 0 + (k : WithBot ℕ) := add_le_add degree_C_le (by rw [degree_X_pow])
      _ = (k : WithBot ℕ) := zero_add _
      _ ≤ (n : WithBot ℕ) := WithBot.coe_le_coe.mpr hk_le
  have hcoeff_n : q.coeff n = 1 := by
    have hn_ne : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    simp [q, coeff_C_mul, coeff_X_pow, div_self hn_ne]
  have hq_ne : q ≠ 0 := by
    intro h0
    rw [h0, coeff_zero] at hcoeff_n
    exact zero_ne_one hcoeff_n
  have hdeg : q.degree = (n : WithBot ℕ) := by
    refine le_antisymm hdeg_le ?_
    rw [degree_eq_natDegree hq_ne, Nat.cast_le]
    exact Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff_n]; exact one_ne_zero)
  have hmon : q.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_eq_of_degree_eq_some hdeg, hcoeff_n]
  refine (opucPhi_unique hsupp hmon hdeg fun m hm ↦ ?_).symm
  dsimp only [q]
  rw [circlePolyInner_sum_left]
  simp_rw [circlePolyInner_C_mul_left, circlePolyInner_szegoBoundaryZeroMeasure_X_pow]
  have hn_ne : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  by_cases hm0 : m = 0
  · subst hm0
    have hsplit : Finset.range (n + 1) = insert 0 (insert 1 (Finset.Ico 2 (n + 1))) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have hrest : ∑ k ∈ Finset.Ico 2 (n + 1),
        (((k : ℂ) + 1) / ((n : ℂ) + 1)) *
          ((if k = 0 then (2 : ℂ) else 0) +
            (if (k : ℤ) + 1 - (0 : ℕ) = 0 then (-1 : ℂ) else 0) +
            (if (k : ℤ) - 1 - (0 : ℕ) = 0 then (-1 : ℂ) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      simp only [Nat.cast_zero, sub_zero]
      have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
      have h1 : k ≠ 0 := by omega
      have h2 : (k : ℤ) + 1 ≠ 0 := by omega
      have h3 : (k : ℤ) - 1 ≠ 0 := by omega
      simp [h1, h2, h3]
    rw [hrest, add_zero]
    simp only [Nat.cast_zero, sub_zero, zero_add, zero_sub, ite_true, Nat.cast_one, one_ne_zero,
      ite_false, neg_eq_zero]
    have hc1 : ((1 : ℤ) + 1 = 0) ↔ False := by norm_num
    have hc2 : ((1 : ℤ) - 1 = 0) ↔ True := by norm_num
    simp only [hc1, hc2, ite_true, ite_false]
    field_simp [hn_ne]
    ring
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    have hmem1 : m - 1 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    have hmem2 : m ∈ (Finset.range (n + 1)).erase (m - 1) :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    have hmem3 : m + 1 ∈ ((Finset.range (n + 1)).erase (m - 1)).erase m :=
      Finset.mem_erase.mpr
        ⟨by omega, Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩⟩
    rw [← Finset.add_sum_erase _ _ hmem1, ← Finset.add_sum_erase _ _ hmem2,
      ← Finset.add_sum_erase _ _ hmem3]
    have hrest : ∑ k ∈ (((Finset.range (n + 1)).erase (m - 1)).erase m).erase (m + 1),
        (((k : ℂ) + 1) / ((n : ℂ) + 1)) *
          ((if k = m then (2 : ℂ) else 0) +
            (if (k : ℤ) + 1 - (m : ℤ) = 0 then (-1 : ℂ) else 0) +
            (if (k : ℤ) - 1 - (m : ℤ) = 0 then (-1 : ℂ) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk1 : k ≠ m + 1 := (Finset.mem_erase.mp hk).1
      have hk2 : k ≠ m := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      have hk3 : k ≠ m - 1 :=
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2).1
      have hc1 : (k : ℤ) + 1 - (m : ℤ) ≠ 0 := by omega
      have hc2 : (k : ℤ) - 1 - (m : ℤ) ≠ 0 := by omega
      simp [hk2, hc1, hc2]
    rw [hrest, add_zero]
    have hsub_cast : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
    have h_a1 : m - 1 ≠ m := by omega
    have h_a2 : ((m - 1 : ℕ) : ℤ) + 1 - (m : ℤ) = 0 := by omega
    have h_a3 : ((m - 1 : ℕ) : ℤ) - 1 - (m : ℤ) ≠ 0 := by omega
    have h_b2 : (m : ℤ) + 1 - (m : ℤ) ≠ 0 := by omega
    have h_b3 : (m : ℤ) - 1 - (m : ℤ) ≠ 0 := by omega
    have h_c1 : m + 1 ≠ m := by omega
    have h_c2 : ((m + 1 : ℕ) : ℤ) + 1 - (m : ℤ) ≠ 0 := by omega
    have h_c3 : ((m + 1 : ℕ) : ℤ) - 1 - (m : ℤ) = 0 := by omega
    simp only [h_a1, h_a2, h_a3, h_b2, h_b3, h_c1, h_c2, h_c3, ite_true, ite_false, add_zero,
      zero_add]
    have hm_sub_c : ((m - 1 : ℕ) : ℂ) = (m : ℂ) - 1 := by
      rw [Nat.cast_sub hm1, Nat.cast_one]
    rw [hm_sub_c]
    push_cast
    field_simp [hn_ne]
    ring

/-- Exact formula for `paraOrthogPoly szegoBoundaryZeroMeasure n 1`:
`ω_n(z, 1) = ((n + 2)/(n + 1)) ∑_{k=0}^n z^k`. -/
theorem paraOrthogPoly_szegoBoundaryZeroMeasure_one (n : ℕ) :
    paraOrthogPoly szegoBoundaryZeroMeasure n 1 =
      C (((n : ℂ) + 2) / ((n : ℂ) + 1)) * ∑ k ∈ Finset.range (n + 1), X ^ k := by
  have hphi := opucPhi_szegoBoundaryZeroMeasure n
  have hstar : opucPhiStar szegoBoundaryZeroMeasure n =
      ∑ k ∈ Finset.range (n + 1), C (((n : ℂ) - (k : ℂ) + 1) / ((n : ℂ) + 1)) * X ^ k := by
    rw [opucPhiStar_def, hphi, circleStar_def]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hnk_le : n - k ≤ n := Nat.sub_le n k
    simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff.mpr hnk_le, ite_true, map_div₀,
      map_add, map_one, map_natCast]
    rw [Nat.cast_sub hk_le]
  rw [paraOrthogPoly_def, hphi, hstar, Circle.coe_one, C_1, one_mul, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← add_mul, ← map_add]
  congr 2
  have hn_ne : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp [hn_ne]
  ring

/-- **Counterexample to Theorem 3 without non-vanishing on `Circle`**:
for `szegoBoundaryZeroMeasure` (`dν(θ) = |1 - e^{iθ}|^2 dθ / (2π)`, whose Szegő function
`D(z) = 1 - z` extends analytically to all of `ℂ`), `‖ω_n(1, 1)‖ = n + 2 → ∞`, violating
conclusion (i) of Theorem 3. -/
theorem theorem_3_szego_boundary_zero_counterexample :
    IsFiniteMeasure szegoBoundaryZeroMeasure ∧
    szegoBoundaryZeroMeasure.support.Infinite ∧
    (Differentiable ℂ (fun z : ℂ ↦ 1 - z) ∧
      ∀ z : Circle, szegoBoundaryZeroWeight (z : ℂ) = ‖(1 : ℂ) - (z : ℂ)‖ ^ 2) ∧
    (∀ n : ℕ, ‖(paraOrthogPoly szegoBoundaryZeroMeasure n 1).eval 1‖ = (n : ℝ) + 2) ∧
    (∀ A : ℝ, ∀ N₀ : ℕ, ∃ n ≥ N₀, ∃ z : Circle,
      A < ‖(paraOrthogPoly szegoBoundaryZeroMeasure n 1).eval (z : ℂ)‖) := by
  refine ⟨isFiniteMeasure_szegoBoundaryZeroMeasure, infinite_support_szegoBoundaryZeroMeasure,
    ⟨(differentiable_const 1).sub differentiable_id, fun _ ↦ rfl⟩, ?_, ?_⟩
  · intro n
    rw [paraOrthogPoly_szegoBoundaryZeroMeasure_one n, eval_mul, eval_C, eval_finsetSum]
    simp only [eval_pow, eval_X, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one, norm_mul, norm_div]
    have hnum : ‖(n : ℂ) + 2‖ = (n : ℝ) + 2 := by
      have : (n : ℂ) + 2 = (((n : ℝ) + 2 : ℝ) : ℂ) := by norm_cast
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hden : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
      have : (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) := by norm_cast
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hden_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    rw [hnum, hden]
    exact div_mul_cancel₀ _ hden_ne
  · intro A N₀
    refine ⟨max N₀ (Nat.ceil A), le_max_left _ _, 1, ?_⟩
    rw [Circle.coe_one, paraOrthogPoly_szegoBoundaryZeroMeasure_one]
    simp only [eval_mul, eval_C, eval_finsetSum, eval_pow, eval_X, one_pow, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one, norm_mul, norm_div]
    have hnum : ‖((max N₀ (Nat.ceil A) : ℕ) : ℂ) + 2‖ = (max N₀ (Nat.ceil A) : ℕ) + 2 := by
      have : ((max N₀ (Nat.ceil A) : ℕ) : ℂ) + 2 =
          ((((max N₀ (Nat.ceil A) : ℕ) : ℝ) + 2 : ℝ) : ℂ) := by norm_cast
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hden : ‖((max N₀ (Nat.ceil A) : ℕ) : ℂ) + 1‖ = (max N₀ (Nat.ceil A) : ℕ) + 1 := by
      have : ((max N₀ (Nat.ceil A) : ℕ) : ℂ) + 1 =
          ((((max N₀ (Nat.ceil A) : ℕ) : ℝ) + 1 : ℝ) : ℂ) := by norm_cast
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hden_ne : ((max N₀ (Nat.ceil A) : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    rw [hnum, hden, div_mul_cancel₀ _ hden_ne]
    have hceil : A ≤ ((max N₀ (Nat.ceil A) : ℕ) : ℝ) :=
      (Nat.le_ceil A).trans (by exact_mod_cast le_max_right N₀ (Nat.ceil A))
    linarith

end Papers.arxiv_1705_06802
