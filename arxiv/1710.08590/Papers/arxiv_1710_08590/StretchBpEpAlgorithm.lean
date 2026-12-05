module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weijie Yuan, Nan Wu, Qinghua Guo, Yonghui
   Li, Chengwen Xing, Jingming Kuang, "Iterative Receivers for Downlink MIMO-SCMA: Message
   Passing and Distributed Cooperative Detection", arXiv:1710.08590 (v1),
   https://arxiv.org/abs/1710.08590. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1710_08590.GaussianBeliefPropagation
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# Stretched Factor Graph BP Derivations and Stretch-BP-EP Algorithm

Continuous Lebesgue integral derivations of Gaussian BP updates on the stretched factor graph,
reconciliation of the $2 N_0$ vs. $N_0$ complex Gaussian variance conventions in Eqs. (6), (28),
and (30), LLR-to-prior and Gaussian-to-LLR conversions, infinite-variance initialization limits,
multi-step Algorithm 1 (`Stretch-BP-EP`) execution, and non-degenerate QPSK witnesses from
Section III.B (`MIMO-SCMA_wu.tex:204–297`, `arXiv:1710.08590v1`) under standard Lean axioms.
-/

public section

open scoped BigOperators
open MeasureTheory Filter

namespace Papers.arxiv_1710_08590

/-! ### Continuous Lebesgue Integral Derivations of Gaussian BP Update Rules -/

private lemma complexGaussianPDF_add_left_eq (m₀ a : ℂ) (v₀ : ℝ) (b : ℂ) :
    complexGaussianPDF m₀ v₀ (a + b) = complexGaussianPDF 0 v₀ ((m₀ - a) - b) := by
  simp only [complexGaussianPDF_def, complexGaussianKernel_def, sub_zero, norm_sub_rev]
  rw [show m₀ - (a + b) = -(b - (m₀ - a)) by ring, norm_neg]

private lemma complexGaussianPDF_zero_sub_eq (a : ℂ) (v : ℝ) (m b : ℂ) :
    complexGaussianPDF a v (m - b) = complexGaussianPDF (m - a) v b := by
  simp only [complexGaussianPDF_def, complexGaussianKernel_def]
  rw [show (m - b) - a = -(b - (m - a)) by ring, norm_neg]

private lemma sum_erase_eq_sum_succAbove {n : ℕ} {M : Type*} [AddCommMonoid M]
    [IsLeftCancelAdd M] (k : Fin (n + 1)) (f : Fin (n + 1) → M) :
    ∑ j ∈ Finset.univ.erase k, f j = ∑ j : Fin n, f (k.succAbove j) := by
  apply add_left_cancel (a := f k)
  rw [Finset.add_sum_erase Finset.univ f (Finset.mem_univ k), Fin.sum_univ_succAbove]

private lemma integrable_fin_prod_complexGaussianPDF (n : ℕ) (m : Fin n → ℂ) (v : Fin n → ℝ)
    (hv : ∀ i, 0 < v i) :
    Integrable (fun x : Fin n → ℂ ↦ ∏ i : Fin n, complexGaussianPDF (m i) (v i) (x i)) := by
  induction n with
  | zero =>
    have : IsProbabilityMeasure (volume : Measure (Fin 0 → ℂ)) := by
      rw [Measure.volume_pi_eq_dirac 0]; infer_instance
    exact integrable_const 1
  | succ n ih =>
    have hprod : Integrable (fun p : ℂ × (Fin n → ℂ) ↦ complexGaussianPDF (m 0) (v 0) p.1 *
        ∏ i : Fin n, complexGaussianPDF (m i.succ) (v i.succ) (p.2 i)) := by
      rw [Measure.volume_eq_prod]
      exact (integrable_complexGaussianPDF (m 0) (hv 0).le).mul_prod (ih _ _ fun i ↦ hv i.succ)
    convert (MeasureTheory.volume_preserving_piFinSuccAbove
      (fun _ : Fin (n + 1) ↦ ℂ) 0).integrable_comp_of_integrable hprod using 1
    ext x; simp only [Function.comp_apply]; rw [Fin.prod_univ_succ]; rfl

/-- Multi-variable linear-combination convolution of complex circular Gaussians over `Fin n`. -/
theorem integral_complexGaussianPDF_linear_sum_eq :
    ∀ (n : ℕ) (c m : Fin n → ℂ) (v : Fin n → ℝ) (_hv : ∀ i, 0 < v i)
      (m₀ : ℂ) (v₀ : ℝ) (_hv₀ : 0 < v₀) (r : ℂ),
      ∫ x : Fin n → ℂ, (∏ i : Fin n, complexGaussianPDF (m i) (v i) (x i)) *
          complexGaussianPDF m₀ v₀ (r - ∑ i : Fin n, c i * x i) =
        complexGaussianPDF (m₀ + ∑ i : Fin n, c i * m i)
          (v₀ + ∑ i : Fin n, ‖c i‖ ^ 2 * v i) r := by
  intro n; induction n with
  | zero =>
    intro c m v hv m₀ v₀ hv₀ r
    have : IsProbabilityMeasure (volume : Measure (Fin 0 → ℂ)) := by
      rw [Measure.volume_pi_eq_dirac 0]; infer_instance
    simp [MeasureTheory.integral_unique]
  | succ n ih =>
    intro c m v hv m₀ v₀ hv₀ r
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℂ) 0
    set c' : Fin n → ℂ := fun i ↦ c i.succ; set m' : Fin n → ℂ := fun i ↦ m i.succ
    set v' : Fin n → ℝ := fun i ↦ v i.succ
    let g : (Fin (n + 1) → ℂ) → ℝ := fun x ↦
      (∏ i : Fin (n + 1), complexGaussianPDF (m i) (v i) (x i)) *
        complexGaussianPDF m₀ v₀ (r - ∑ i : Fin (n + 1), c i * x i)
    let F : ℂ × (Fin n → ℂ) → ℝ := fun p ↦ complexGaussianPDF (m 0) (v 0) p.1 *
      ((∏ i : Fin n, complexGaussianPDF (m' i) (v' i) (p.2 i)) *
        complexGaussianPDF m₀ v₀ ((r - c 0 * p.1) - ∑ i : Fin n, c' i * p.2 i))
    have hcomp_pt : ∀ p : ℂ × (Fin n → ℂ), g (e.symm p) = F p := fun p ↦ by
      have hx0 : (e.symm p) 0 = p.1 := by simp [e]
      have hxs : ∀ i : Fin n, (e.symm p) i.succ = p.2 i := congrFun (by simp [e])
      dsimp only [g, F, c', m', v']; simp_rw [Fin.prod_univ_succ, Fin.sum_univ_succ, hx0, hxs]
      rw [sub_add_eq_sub_sub, mul_assoc]
    have hF_meas : AEStronglyMeasurable F volume := Continuous.aestronglyMeasurable
      (by dsimp only [F]; simp_rw [complexGaussianPDF_def, complexGaussianKernel_def]; fun_prop)
    have hF_int : Integrable F volume := by
      have hdom : Integrable (fun p : ℂ × (Fin n → ℂ) ↦
          (Real.pi * v₀)⁻¹ * (complexGaussianPDF (m 0) (v 0) p.1 *
            ∏ i : Fin n, complexGaussianPDF (m' i) (v' i) (p.2 i))) volume := by
        rw [Measure.volume_eq_prod]
        exact ((integrable_complexGaussianPDF (m 0) (hv 0).le).mul_prod
          (integrable_fin_prod_complexGaussianPDF n m' v' fun i ↦ hv _)).const_mul _
      refine Integrable.mono' hdom hF_meas (Filter.Eventually.of_forall fun p ↦ ?_)
      have hprod_nn : 0 ≤ ∏ i : Fin n, complexGaussianPDF (m' i) (v' i) (p.2 i) :=
        Finset.prod_nonneg fun i _ ↦ complexGaussianPDF_nonneg _ (hv _).le _
      rw [Real.norm_of_nonneg (mul_nonneg (complexGaussianPDF_nonneg _ (hv 0).le _)
        (mul_nonneg hprod_nn (complexGaussianPDF_nonneg _ hv₀.le _)))]
      exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (complexGaussianPDF_le_prefactor m₀ hv₀.le _) hprod_nn)
        (complexGaussianPDF_nonneg _ (hv 0).le _)) (le_of_eq (by ring))
    change ∫ x : Fin (n + 1) → ℂ, g x = _
    rw [← (MeasureTheory.volume_preserving_piFinSuccAbove
        (fun _ : Fin (n + 1) ↦ ℂ) 0).symm.integral_comp',
      integral_congr_ae (Filter.Eventually.of_forall hcomp_pt),
      Measure.volume_eq_prod, MeasureTheory.integral_prod F (by rwa [← Measure.volume_eq_prod])]
    set M₀ : ℂ := m₀ + ∑ i : Fin n, c' i * m' i
    set V₀ : ℝ := v₀ + ∑ i : Fin n, ‖c' i‖ ^ 2 * v' i
    simp_rw [show ∀ y : ℂ, ∫ z : Fin n → ℂ, F (y, z) =
        complexGaussianPDF (m 0) (v 0) y * complexGaussianPDF M₀ V₀ (r - c 0 * y) from fun y ↦ by
      dsimp [F]; rw [integral_const_mul, ih c' m' v' (fun i ↦ hv _) m₀ v₀ hv₀ (r - c 0 * y)]]
    have hV₀ : 0 < V₀ := add_pos_of_pos_of_nonneg hv₀
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (hv _).le)
    rw [show m₀ + ∑ i : Fin (n + 1), c i * m i = c 0 * m 0 + M₀ by
        rw [Fin.sum_univ_succ]; simp only [M₀, c', m']; ring,
      show v₀ + ∑ i : Fin (n + 1), ‖c i‖ ^ 2 * v i = ‖c 0‖ ^ 2 * v 0 + V₀ by
        rw [Fin.sum_univ_succ]; simp only [V₀, c', v']; ring]
    by_cases hc0 : c 0 = 0
    · simp only [hc0, zero_mul, sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_add]
      rw [integral_mul_const, integral_complexGaussianPDF (m 0) (hv 0), one_mul]
    · simp_rw [show ∀ y : ℂ, complexGaussianPDF (m 0) (v 0) y *
          complexGaussianPDF M₀ V₀ (r - c 0 * y) = ‖c 0‖ ^ 2 *
            (complexGaussianPDF (c 0 * m 0) (‖c 0‖ ^ 2 * v 0) (c 0 * y) *
              complexGaussianPDF M₀ V₀ (r - c 0 * y)) from fun y ↦ by
        have h1 := complexGaussianPDF_inv_mul (m := m 0) (v := v 0) hc0 (c 0 * y)
        rw [← mul_assoc, inv_mul_cancel₀ hc0, one_mul] at h1; rw [h1, mul_assoc]]
      rw [integral_const_mul, integral_complex_comp_mul hc0 (fun y ↦
          complexGaussianPDF (c 0 * m 0) (‖c 0‖ ^ 2 * v 0) y * complexGaussianPDF M₀ V₀ (r - y)),
        ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hc0)), one_mul]
      exact integral_complexGaussianPDF_mul_sub (c 0 * m 0)
        (mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hc0)) (hv 0)) M₀ hV₀ r

/-- Multi-variable unweighted sum convolution of complex circular Gaussians over `Fin n`. -/
theorem integral_complexGaussianPDF_sum_eq (n : ℕ) (m : Fin n → ℂ) (v : Fin n → ℝ)
    (hv : ∀ i, 0 < v i) (m₀ : ℂ) (v₀ : ℝ) (hv₀ : 0 < v₀) (s : ℂ) :
    ∫ x : Fin n → ℂ, (∏ i : Fin n, complexGaussianPDF (m i) (v i) (x i)) *
          complexGaussianPDF m₀ v₀ (s - ∑ i : Fin n, x i) =
        complexGaussianPDF (m₀ + ∑ i : Fin n, m i) (v₀ + ∑ i : Fin n, v i) s := by
  simpa using integral_complexGaussianPDF_linear_sum_eq n (fun _ ↦ 1) m v hv m₀ v₀ hv₀ s

/-- Continuous Lebesgue integral derivation of `bpPhiToSMean` and `bpPhiToSVar`. -/
theorem integral_bpPhiToS_complex {n : ℕ} (m : Fin (n + 1) → ℂ) (v : Fin (n + 1) → ℝ)
    (hv : ∀ k, 0 < v k) (k : Fin (n + 1)) (s : ℂ) :
    ∫ x_rem : Fin n → ℂ,
        (∏ i : Fin n, complexGaussianPDF (m (k.succAbove i)) (v (k.succAbove i)) (x_rem i)) *
          complexGaussianPDF (m k) (v k) (s - ∑ i : Fin n, x_rem i) =
      complexGaussianPDF (bpPhiToSMean m) (bpPhiToSVar v) s := by
  rw [integral_complexGaussianPDF_sum_eq n _ _ (fun i ↦ hv (k.succAbove i)) (m k) (v k) (hv k) s,
    bpPhiToSMean_apply, bpPhiToSVar_apply, Fin.sum_univ_succAbove m k, Fin.sum_univ_succAbove v k]

/-- Continuous Lebesgue integral derivation of `bpPhiToXMean` and `bpPhiToXVar`. -/
theorem integral_bpPhiToX_complex {n : ℕ} (m_s : ℂ) {v_s : ℝ} (hv_s : 0 < v_s)
    (m_x : Fin (n + 1) → ℂ) (v_x : Fin (n + 1) → ℝ) (hv_x : ∀ k', 0 < v_x k')
    (k : Fin (n + 1)) (x_k : ℂ) :
    ∫ x_rem : Fin n → ℂ,
        (∏ i : Fin n, complexGaussianPDF (m_x (k.succAbove i)) (v_x (k.succAbove i)) (x_rem i)) *
          complexGaussianPDF m_s v_s (x_k + ∑ i : Fin n, x_rem i) =
      complexGaussianPDF (bpPhiToXMean m_s m_x k) (bpPhiToXVar v_s v_x k) x_k := by
  simp_rw [complexGaussianPDF_add_left_eq m_s x_k v_s]
  rw [integral_complexGaussianPDF_sum_eq n _ _ (fun i ↦ hv_x (k.succAbove i)) 0 v_s hv_s
    (m_s - x_k), zero_add, complexGaussianPDF_zero_sub_eq,
    ← sum_erase_eq_sum_succAbove k m_x, ← sum_erase_eq_sum_succAbove k v_x,
    bpPhiToXMean_apply, bpPhiToXVar_apply]

/-- Continuous Lebesgue integral derivation of `bpPsiToRMean` and `bpPsiToRVar`. -/
theorem integral_bpPsiToR_complex {n : ℕ} (h_kj : Fin (n + 1) → ℂ)
    (m_s : Fin (n + 1) → ℂ) (v_s : Fin (n + 1) → ℝ) (hv_s : ∀ l, 0 < v_s l)
    {l₀ : Fin (n + 1)} (hl₀ : h_kj l₀ ≠ 0) (r : ℂ) :
    ∫ s_rem : Fin n → ℂ,
        (∏ i : Fin n, complexGaussianPDF (m_s (l₀.succAbove i)) (v_s (l₀.succAbove i)) (s_rem i)) *
          ((‖h_kj l₀‖ ^ 2)⁻¹ * complexGaussianPDF (m_s l₀) (v_s l₀)
              ((h_kj l₀)⁻¹ * (r - ∑ i : Fin n, h_kj (l₀.succAbove i) * s_rem i))) =
      complexGaussianPDF (bpPsiToRMean h_kj m_s) (bpPsiToRVar h_kj v_s) r := by
  simp_rw [show ∀ z : ℂ, (‖h_kj l₀‖ ^ 2)⁻¹ * complexGaussianPDF (m_s l₀) (v_s l₀)
      ((h_kj l₀)⁻¹ * z) = complexGaussianPDF (h_kj l₀ * m_s l₀) (‖h_kj l₀‖ ^ 2 * v_s l₀) z from
    fun z ↦ by rw [complexGaussianPDF_inv_mul hl₀ z, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hl₀)), one_mul]]
  rw [integral_complexGaussianPDF_linear_sum_eq n (fun i ↦ h_kj (l₀.succAbove i))
    (fun i ↦ m_s (l₀.succAbove i)) (fun i ↦ v_s (l₀.succAbove i))
    (fun i ↦ hv_s (l₀.succAbove i)) (h_kj l₀ * m_s l₀) (‖h_kj l₀‖ ^ 2 * v_s l₀)
    (mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hl₀)) (hv_s l₀)) r,
    bpPsiToRMean_apply, bpPsiToRVar_apply, Fin.sum_univ_succAbove (fun l ↦ h_kj l * m_s l) l₀,
    Fin.sum_univ_succAbove (fun l ↦ ‖h_kj l‖ ^ 2 * v_s l) l₀]

/-- Continuous Lebesgue integral derivation of `bpPsiToSMean` and `bpPsiToSVar`. -/
theorem integral_bpPsiToS_complex {n : ℕ} (h_kj : Fin (n + 1) → ℂ)
    (m_r : ℂ) {v_r : ℝ} (hv_r : 0 < v_r) (m_s : Fin (n + 1) → ℂ) (v_s : Fin (n + 1) → ℝ)
    (hv_s : ∀ l', 0 < v_s l') {l : Fin (n + 1)} (hl : h_kj l ≠ 0) (s_l : ℂ) :
    ∫ s_rem : Fin n → ℂ,
        (∏ i : Fin n, complexGaussianPDF (m_s (l.succAbove i)) (v_s (l.succAbove i)) (s_rem i)) *
          complexGaussianPDF m_r v_r
            (h_kj l * s_l + ∑ i : Fin n, h_kj (l.succAbove i) * s_rem i) =
      (‖h_kj l‖ ^ 2)⁻¹ *
        complexGaussianPDF (bpPsiToSMean h_kj m_r m_s l) (bpPsiToSVar h_kj v_r v_s l) s_l := by
  simp_rw [complexGaussianPDF_add_left_eq m_r (h_kj l * s_l) v_r]
  rw [integral_complexGaussianPDF_linear_sum_eq n (fun i ↦ h_kj (l.succAbove i))
    (fun i ↦ m_s (l.succAbove i)) (fun i ↦ v_s (l.succAbove i))
    (fun i ↦ hv_s (l.succAbove i)) 0 v_r hv_r (m_r - h_kj l * s_l), zero_add,
    complexGaussianPDF_zero_sub_eq _ _ m_r,
    ← sum_erase_eq_sum_succAbove l (fun l' ↦ h_kj l' * m_s l'),
    ← sum_erase_eq_sum_succAbove l (fun l' ↦ ‖h_kj l'‖ ^ 2 * v_s l'),
    complexGaussianPDF_mul hl s_l, bpPsiToSMean_apply, bpPsiToSVar_apply, div_eq_inv_mul]

/-- Completing-the-square identity for a finite product of circular complex Gaussian kernels. -/
theorem prod_complexGaussianKernel_eq {ι : Type*} (T : Finset ι) (m : ι → ℂ) (v : ι → ℝ)
    (hv : ∀ i ∈ T, v i ≠ 0) (hp : ∑ i ∈ T, (v i)⁻¹ ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, ∏ i ∈ T, complexGaussianKernel (m i) (v i) s =
      C * complexGaussianKernel
        ((((∑ i ∈ T, (v i)⁻¹)⁻¹ : ℝ) : ℂ) * ∑ i ∈ T, m i / (v i : ℂ))
        (∑ i ∈ T, (v i)⁻¹)⁻¹ s := by
  let P : ℝ := ∑ i ∈ T, (v i)⁻¹
  let M : ℂ := ((P⁻¹ : ℝ) : ℂ) * ∑ i ∈ T, m i / (v i : ℂ)
  refine ⟨Real.exp (- ((∑ i ∈ T, ‖m i‖ ^ 2 / v i) - P * ‖M‖ ^ 2)), Real.exp_pos _, fun s ↦ ?_⟩
  simp only [complexGaussianKernel_def, ← Real.exp_sum, ← Real.exp_add]; congr 1
  have hsum_re : ∑ i ∈ T, (m i).re / v i = P * M.re := by
    simp only [M, Complex.re_ofReal_mul, Complex.re_sum, Complex.div_ofReal_re]
    rw [← mul_assoc, mul_inv_cancel₀ hp, one_mul]
  have hsum_im : ∑ i ∈ T, (m i).im / v i = P * M.im := by
    simp only [M, Complex.im_ofReal_mul, Complex.im_sum, Complex.div_ofReal_im]
    rw [← mul_assoc, mul_inv_cancel₀ hp, one_mul]
  rw [Finset.sum_congr rfl fun i hi ↦ show - ‖s - m i‖ ^ 2 / v i =
      - (v i)⁻¹ * (s.re ^ 2 + s.im ^ 2) + 2 * s.re * ((m i).re / v i) +
        2 * s.im * ((m i).im / v i) - ‖m i‖ ^ 2 / v i by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    field_simp [hv i hi]; ring]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, Finset.sum_neg_distrib, hsum_re, hsum_im,
    Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, div_inv_eq_mul]
  dsimp only [P, M]; ring

/-- Variable-node BP derivation of `bpSToPsiMean` and `bpSToPsiVar`. -/
theorem complexGaussianKernel_bpSToPsi_eq {L : ℕ} (m_phi : ℂ) {v_phi : ℝ} (hv_phi : 0 < v_phi)
    (m_psi : Fin L → ℂ) (v_psi : Fin L → ℝ) (hv_psi : ∀ l, 0 < v_psi l) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ,
      complexGaussianKernel m_phi v_phi s *
          ∏ l ∈ Finset.univ.filter (fun l : Fin L ↦ 0 < l.val),
            complexGaussianKernel (m_psi l) (v_psi l) s =
        C * complexGaussianKernel
          (bpSToPsiMean m_phi v_phi m_psi v_psi) (bpSToPsiVar v_phi v_psi) s := by
  let S := Finset.univ.filter (fun l : Fin L ↦ 0 < l.val)
  let T : Finset (Option (Fin L)) := insert none (S.map ⟨some, Option.some_injective _⟩)
  let m' : Option (Fin L) → ℂ := fun o ↦ Option.elim o m_phi m_psi
  let v' : Option (Fin L) → ℝ := fun o ↦ Option.elim o v_phi v_psi
  have hnot : none ∉ S.map ⟨some, Option.some_injective _⟩ := by simp
  have hsum_v : ∑ o ∈ T, (v' o)⁻¹ = (bpSToPsiVar v_phi v_psi)⁻¹ := by
    rw [Finset.sum_insert hnot, Finset.sum_map, inv_bpSToPsiVar]; rfl
  obtain ⟨C, hC_pos, hC⟩ := prod_complexGaussianKernel_eq T m' v'
    (fun o _ ↦ match o with | none => hv_phi.ne' | some l => (hv_psi l).ne')
    (by rw [hsum_v, inv_bpSToPsiVar]; exact ne_of_gt (add_pos_of_pos_of_nonneg (inv_pos.mpr hv_phi)
      (Finset.sum_nonneg fun l _ ↦ (inv_pos.mpr (hv_psi l)).le)))
  refine ⟨C, hC_pos, fun s ↦ ?_⟩
  rw [← show ∏ o ∈ T, complexGaussianKernel (m' o) (v' o) s = complexGaussianKernel m_phi v_phi s *
      ∏ l ∈ S, complexGaussianKernel (m_psi l) (v_psi l) s by
    rw [Finset.prod_insert hnot, Finset.prod_map]; rfl, hC s,
    show ((((∑ o ∈ T, (v' o)⁻¹)⁻¹ : ℝ) : ℂ)) * ∑ o ∈ T, m' o / (v' o : ℂ) =
      bpSToPsiMean m_phi v_phi m_psi v_psi by
      rw [hsum_v, inv_inv, bpSToPsiMean_def]; congr 1; rw [Finset.sum_insert hnot, Finset.sum_map]
      rfl,
    show (∑ o ∈ T, (v' o)⁻¹)⁻¹ = bpSToPsiVar v_phi v_psi by rw [hsum_v, inv_inv]]

/-- Continuous Lebesgue integral derivation of `bpFToRMean` and `bpFToRVar` under the
per-real-dimension variance convention: `stretchedObservationFactor` carries exponent
$-\|y - \sum r\|^2 / (2 N_0)$ (total complex noise variance $2 N_0$, i.e. per-real-dimension
variance $N_0$), so marginalizing against complex Gaussian densities of total complex variance
$2 v_r$ (per-real-dimension variance $v_r$) yields total complex variance
$2 (N_0 + \sum_{j' \neq j} v_{r,j'}) = 2 \cdot \mathrm{bpFToRVar}(N_0, v_r, j)$, matching the
additive update $v = N_0 + \sum_{j' \neq j} v_r$. -/
theorem integral_bpFToR_complex_perDim {n : ℕ} (N₀ : ℝ) (hN₀ : 0 < N₀) (y_kn : ℂ)
    (m_r : Fin (n + 1) → ℂ) (v_r : Fin (n + 1) → ℝ) (hv_r : ∀ j', 0 < v_r j')
    (j : Fin (n + 1)) (r_j : ℂ) :
    ∫ r_rem : Fin n → ℂ, stretchedObservationFactor N₀ y_kn (j.insertNth r_j r_rem) *
        ∏ i : Fin n, complexGaussianPDF (m_r (j.succAbove i)) (2 * v_r (j.succAbove i))
          (r_rem i) =
      (2 * Real.pi * N₀) *
        complexGaussianPDF (bpFToRMean y_kn m_r j) (2 * bpFToRVar N₀ v_r j) r_j := by
  have hobs : ∀ r_rem : Fin n → ℂ, stretchedObservationFactor N₀ y_kn (j.insertNth r_j r_rem) =
      (2 * Real.pi * N₀) * complexGaussianPDF 0 (2 * N₀) ((y_kn - r_j) - ∑ i : Fin n, r_rem i) :=
    fun r_rem ↦ by
      rw [stretchedObservationFactor_def, complexGaussianPDF_def, complexGaussianKernel_def,
        show ∑ j' : Fin (n + 1), j.insertNth r_j r_rem j' = r_j + ∑ i : Fin n, r_rem i by
          rw [Fin.sum_univ_succAbove _ j, Fin.insertNth_apply_same]; congr 1
          exact Finset.sum_congr rfl fun i _ ↦ by rw [Fin.insertNth_apply_succAbove],
        sub_zero, show y_kn - (r_j + ∑ i : Fin n, r_rem i) = (y_kn - r_j) - ∑ i : Fin n, r_rem i
          by ring, ← mul_assoc,
        show (2 * Real.pi * N₀) * (Real.pi * (2 * N₀))⁻¹ = 1 by
          field_simp [Real.pi_ne_zero, hN₀.ne'], one_mul]
  simp_rw [show ∀ r_rem : Fin n → ℂ, stretchedObservationFactor N₀ y_kn (j.insertNth r_j r_rem) *
      (∏ i : Fin n, complexGaussianPDF (m_r (j.succAbove i)) (2 * v_r (j.succAbove i))
        (r_rem i)) = (2 * Real.pi * N₀) * ((∏ i : Fin n, complexGaussianPDF (m_r (j.succAbove i))
        (2 * v_r (j.succAbove i)) (r_rem i)) *
        complexGaussianPDF 0 (2 * N₀) ((y_kn - r_j) - ∑ i : Fin n, r_rem i)) from fun r_rem ↦ by
    rw [hobs r_rem]; ring, integral_const_mul]
  rw [integral_complexGaussianPDF_sum_eq n _ _ (fun i ↦ by linarith [hv_r (j.succAbove i)])
    0 (2 * N₀) (by linarith) (y_kn - r_j), zero_add, complexGaussianPDF_zero_sub_eq,
    ← sum_erase_eq_sum_succAbove j m_r, bpFToRMean_apply, bpFToRVar_apply,
    show 2 * N₀ + ∑ i : Fin n, 2 * v_r (j.succAbove i) =
      2 * (N₀ + ∑ i ∈ Finset.univ.erase j, v_r i) by
      rw [← Finset.mul_sum, ← sum_erase_eq_sum_succAbove j v_r]; ring]

/-- Continuous Lebesgue integral derivation of `bpFToRMean` and `bpFToRVar` under the total
complex variance convention: integrating `stretchedObservationFactor` (which has denominator
$2 N_0$ in the complex exponent) against densities of total complex variance $v_r$ yields total
complex variance $2 N_0 + \sum_{j' \neq j} v_{r,j'} = \mathrm{bpFToRVar}(2 N_0, v_r, j)$. -/
theorem integral_bpFToR_complex {n : ℕ} (N₀ : ℝ) (hN₀ : 0 < N₀) (y_kn : ℂ)
    (m_r : Fin (n + 1) → ℂ) (v_r : Fin (n + 1) → ℝ) (hv_r : ∀ j', 0 < v_r j')
    (j : Fin (n + 1)) (r_j : ℂ) :
    ∫ r_rem : Fin n → ℂ, stretchedObservationFactor N₀ y_kn (j.insertNth r_j r_rem) *
        ∏ i : Fin n, complexGaussianPDF (m_r (j.succAbove i)) (v_r (j.succAbove i)) (r_rem i) =
      (2 * Real.pi * N₀) *
        complexGaussianPDF (bpFToRMean y_kn m_r j) (bpFToRVar (2 * N₀) v_r j) r_j := by
  have h := integral_bpFToR_complex_perDim N₀ hN₀ y_kn m_r (fun j' ↦ v_r j' / 2)
    (fun j' ↦ by linarith [hv_r j']) j r_j
  rw [show 2 * bpFToRVar N₀ (fun j' ↦ v_r j' / 2) j = bpFToRVar (2 * N₀) v_r j by
    rw [bpFToRVar_apply, bpFToRVar_apply, mul_add, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun j' _ ↦ by ring] at h
  simpa only [show ∀ x, 2 * (v_r x / 2) = v_r x from fun x ↦ by ring] using h

/-- Exact algebraic link between the per-real-dimension variance convention (`bpFToRVar N₀ v_r j`)
and the total complex variance convention (`bpFToRVar (2 * N₀) (2 * v_r) j`). -/
theorem bpFToRVar_total_eq_two_mul_perDim {J : ℕ} (N₀ : ℝ) (v_r : Fin J → ℝ) (j : Fin J) :
    2 * bpFToRVar N₀ v_r j = bpFToRVar (2 * N₀) (fun j' ↦ 2 * v_r j') j := by
  simp only [bpFToRVar_apply, mul_add, Finset.mul_sum]

/-! ### LLR ↔ Bit/Symbol Prior Conversions -/

/-- Convert a bit log-likelihood ratio $L = \log(P(b = 0) / P(b = 1))$ to
$P(b = 0) = (1 + e^{-L})^{-1}$. -/
noncomputable def llrToBitProb (L : ℝ) : ℝ := (1 + Real.exp (-L))⁻¹
theorem llrToBitProb_def (L : ℝ) : llrToBitProb L = (1 + Real.exp (-L))⁻¹ := by rfl
theorem llrToBitProb_pos (L : ℝ) : 0 < llrToBitProb L := by rw [llrToBitProb_def]; positivity
theorem llrToBitProb_lt_one (L : ℝ) : llrToBitProb L < 1 := by
  rw [llrToBitProb_def, inv_lt_one_iff₀]; right; linarith [Real.exp_pos (-L)]
theorem llrToBitProb_add_neg_eq_one (L : ℝ) : llrToBitProb L + llrToBitProb (-L) = 1 := by
  rw [llrToBitProb_def, llrToBitProb_def, neg_neg, Real.exp_neg]
  have he : 0 < Real.exp L := Real.exp_pos L
  have h1 : 0 < 1 + Real.exp L := by positivity
  have h2 : 0 < 1 + (Real.exp L)⁻¹ := by positivity
  field_simp [he.ne', h1.ne', h2.ne']; ring

/-- Convert a bit probability $p = P(b = 0) \in (0, 1)$ to its LLR $\log(p / (1 - p))$. -/
noncomputable def bitProbToLlr (p : ℝ) : ℝ := Real.log (p / (1 - p))
theorem bitProbToLlr_def (p : ℝ) : bitProbToLlr p = Real.log (p / (1 - p)) := by rfl

/-- Left inverse: converting a bit LLR to a probability and back recovers the LLR. -/
theorem bitProbToLlr_llrToBitProb (L : ℝ) : bitProbToLlr (llrToBitProb L) = L := by
  rw [bitProbToLlr_def, show 1 - llrToBitProb L = llrToBitProb (-L) by
      linarith [llrToBitProb_add_neg_eq_one L],
    llrToBitProb_def, llrToBitProb_def, neg_neg, Real.exp_neg]
  have he : 0 < Real.exp L := Real.exp_pos L
  have h1 : 0 < 1 + Real.exp L := by positivity
  have h2 : 0 < 1 + (Real.exp L)⁻¹ := by positivity
  rw [show (1 + (Real.exp L)⁻¹)⁻¹ / (1 + Real.exp L)⁻¹ = Real.exp L by
    field_simp [he.ne', h1.ne', h2.ne']; ring, Real.log_exp]

/-- Right inverse: converting a probability $p \in (0, 1)$ to an LLR and back recovers $p$. -/
theorem llrToBitProb_bitProbToLlr {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    llrToBitProb (bitProbToLlr p) = p := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  rw [llrToBitProb_def, bitProbToLlr_def, Real.exp_neg, Real.exp_log (div_pos hp0 h1p)]
  field_simp [hp0.ne', h1p.ne']; ring

/-- Discrete constellation symbol prior $p_i$ from independent coded-bit LLRs `L` under bit
labeling `bits : Fin M → Fin B → Bool` (`false` = bit 0, `true` = bit 1). -/
noncomputable def symbolPriorFromLlrs {M B : ℕ} (bits : Fin M → Fin B → Bool)
    (L : Fin B → ℝ) (i : Fin M) : ℝ :=
  ∏ b : Fin B, if bits i b then llrToBitProb (-L b) else llrToBitProb (L b)
theorem symbolPriorFromLlrs_def {M B : ℕ} (bits : Fin M → Fin B → Bool) (L : Fin B → ℝ)
    (i : Fin M) : symbolPriorFromLlrs bits L i =
      ∏ b : Fin B, if bits i b then llrToBitProb (-L b) else llrToBitProb (L b) := by rfl
theorem symbolPriorFromLlrs_pos {M B : ℕ} (bits : Fin M → Fin B → Bool) (L : Fin B → ℝ)
    (i : Fin M) : 0 < symbolPriorFromLlrs bits L i :=
  Finset.prod_pos fun b _ ↦ by split_ifs <;> exact llrToBitProb_pos _

/-- Under any bijective bit labeling, `symbolPriorFromLlrs` sums to `1`. -/
theorem symbolPriorFromLlrs_sum_eq_one {M B : ℕ} {bits : Fin M → Fin B → Bool}
    (hbij : Function.Bijective bits) (L : Fin B → ℝ) :
    ∑ i : Fin M, symbolPriorFromLlrs bits L i = 1 := by
  let f : Fin B → Bool → ℝ := fun b c ↦ if c then llrToBitProb (-L b) else llrToBitProb (L b)
  simp_rw [symbolPriorFromLlrs_def]
  rw [Fintype.sum_bijective bits hbij _ (fun c ↦ ∏ b : Fin B, f b (c b)) (fun _ ↦ rfl),
    ← Fintype.prod_sum f]
  refine Finset.prod_eq_one fun b _ ↦ ?_
  simp only [f, Fintype.sum_bool, ite_true]
  rw [add_comm]; exact llrToBitProb_add_neg_eq_one (L b)

/-- Outgoing circular complex Gaussian message to bit LLR via the log ratio of summed Gaussian
likelihoods over `b = 0` (`false`) versus `b = 1` (`true`) constellation points. -/
noncomputable def gaussianMsgToBitLlr {M B : ℕ} (χ : Fin M → ℂ)
    (bits : Fin M → Fin B → Bool) (msg : GaussianMsg) (b : Fin B) : ℝ :=
  Real.log ((∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ bits i b = false),
      complexGaussianKernel msg.mean msg.var (χ i)) /
    (∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ bits i b = true),
      complexGaussianKernel msg.mean msg.var (χ i)))
theorem gaussianMsgToBitLlr_def {M B : ℕ} (χ : Fin M → ℂ) (bits : Fin M → Fin B → Bool)
    (msg : GaussianMsg) (b : Fin B) : gaussianMsgToBitLlr χ bits msg b =
      Real.log ((∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ bits i b = false),
          complexGaussianKernel msg.mean msg.var (χ i)) /
        (∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ bits i b = true),
          complexGaussianKernel msg.mean msg.var (χ i))) := by rfl

/-- Positivity of the likelihood ratio inside `gaussianMsgToBitLlr` when both bit values occur. -/
theorem gaussianMsgToBitLlr_ratio_pos {M B : ℕ} (χ : Fin M → ℂ) (bits : Fin M → Fin B → Bool)
    (msg : GaussianMsg) (b : Fin B) (h0 : ∃ i, bits i b = false) (h1 : ∃ i, bits i b = true) :
    0 < (∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ bits i b = false),
          complexGaussianKernel msg.mean msg.var (χ i)) /
        (∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ bits i b = true),
          complexGaussianKernel msg.mean msg.var (χ i)) := by
  obtain ⟨i₀, hi₀⟩ := h0; obtain ⟨i₁, hi₁⟩ := h1
  exact div_pos (Finset.sum_pos (fun i _ ↦ complexGaussianKernel_pos _ _ _) ⟨i₀, by simp [hi₀]⟩)
    (Finset.sum_pos (fun i _ ↦ complexGaussianKernel_pos _ _ _) ⟨i₁, by simp [hi₁]⟩)

/-- Gray-coded QPSK verification of `gaussianMsgToBitLlr` and `symbolPriorFromLlrs`: for
`χ = ![1, I, -1, -I]` and message `⟨1, 1⟩`, both bit LLRs equal `2 > 0`, and the resulting
symbol prior is strictly positive and sums to `1`. -/
theorem gaussianMsgToBitLlr_qpsk_witness :
    let χ : Fin 4 → ℂ := ![1, Complex.I, -1, -Complex.I]
    let bits : Fin 4 → Fin 2 → Bool :=
      ![![false, false], ![false, true], ![true, true], ![true, false]]
    let L : Fin 2 → ℝ := fun b ↦ gaussianMsgToBitLlr χ bits ⟨1, 1⟩ b
    (∀ b, L b = 2) ∧ (∀ i, 0 < symbolPriorFromLlrs bits L i) ∧
      ∑ i : Fin 4, symbolPriorFromLlrs bits L i = 1 := by
  intro χ bits L
  have h0 : complexGaussianKernel 1 1 (χ 0) = 1 := by
    rw [show χ 0 = 1 from rfl, complexGaussianKernel_self]
  have h1 : complexGaussianKernel 1 1 (χ 1) = Real.exp (-2) := by
    rw [show χ 1 = Complex.I from rfl, complexGaussianKernel_def, Complex.sq_norm,
      Complex.normSq_apply]; norm_num
  have h2 : complexGaussianKernel 1 1 (χ 2) = Real.exp (-4) := by
    rw [show χ 2 = -1 from rfl, complexGaussianKernel_def, Complex.sq_norm,
      Complex.normSq_apply]; norm_num
  have h3 : complexGaussianKernel 1 1 (χ 3) = Real.exp (-2) := by
    rw [show χ 3 = -Complex.I from rfl, complexGaussianKernel_def, Complex.sq_norm,
      Complex.normSq_apply]; norm_num
  have hratio : (1 + Real.exp (-2)) / (Real.exp (-4) + Real.exp (-2)) = Real.exp 2 := by
    have hpos : 0 < 1 + Real.exp (-2) := by positivity
    have hden : Real.exp (-4) + Real.exp (-2) = (1 + Real.exp (-2)) * Real.exp (-2) := by
      rw [add_mul, one_mul, ← Real.exp_add]; ring_nf
    rw [hden, div_mul_eq_div_div, div_self hpos.ne', one_div, ← Real.exp_neg]; norm_num
  have hL : ∀ b : Fin 2, L b = 2 := fun b ↦ by
    fin_cases b
    · change gaussianMsgToBitLlr χ bits ⟨1, 1⟩ 0 = 2
      rw [gaussianMsgToBitLlr_def,
        show Finset.univ.filter (fun i : Fin 4 ↦ bits i 0 = false) = {0, 1} by decide,
        show Finset.univ.filter (fun i : Fin 4 ↦ bits i 0 = true) = {2, 3} by decide]
      simp only [Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1),
        Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3), h0, h1, h2, h3, hratio, Real.log_exp]
    · change gaussianMsgToBitLlr χ bits ⟨1, 1⟩ 1 = 2
      rw [gaussianMsgToBitLlr_def,
        show Finset.univ.filter (fun i : Fin 4 ↦ bits i 1 = false) = {0, 3} by decide,
        show Finset.univ.filter (fun i : Fin 4 ↦ bits i 1 = true) = {1, 2} by decide]
      simp only [Finset.sum_pair (by decide : (0 : Fin 4) ≠ 3),
        Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2), h0, h1, h2, h3, add_comm (Real.exp (-2)),
        hratio, Real.log_exp]
  have hbij : Function.Bijective bits := by
    refine ⟨fun i j hij ↦ ?_, fun g ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> first
        | rfl
        | exact absurd (congrFun hij 0) (by decide)
        | exact absurd (congrFun hij 1) (by decide)
    · cases hg0 : g 0 <;> cases hg1 : g 1
      · exact ⟨0, by ext b; fin_cases b <;> simp [bits, hg0, hg1]⟩
      · exact ⟨1, by ext b; fin_cases b <;> simp [bits, hg0, hg1]⟩
      · exact ⟨3, by ext b; fin_cases b <;> simp [bits, hg0, hg1]⟩
      · exact ⟨2, by ext b; fin_cases b <;> simp [bits, hg0, hg1]⟩
  exact ⟨hL, fun i ↦ symbolPriorFromLlrs_pos bits L i, symbolPriorFromLlrs_sum_eq_one hbij L⟩

/-! ### Infinite-Variance Initialization Limits -/

/-- Uninformative flat-prior limit: $\exp(-\|x - m\|^2 / v) \to 1$ as $v \to +\infty$. -/
theorem tendsto_complexGaussianKernel_atTop_var (m x : ℂ) :
    Tendsto (fun v : ℝ ↦ complexGaussianKernel m v x) atTop (nhds 1) := by
  simpa [complexGaussianKernel_def, Real.exp_zero, Function.comp_def] using
    (Real.continuous_exp.tendsto 0).comp
      ((tendsto_const_nhds (x := -‖x - m‖ ^ 2)).div_atTop tendsto_id)

/-- Initialization limit for `bpSToPsiVar`: as initial incoming variances tend to $+\infty$,
`bpSToPsiVar v_phi (fun _ ↦ v_init)` converges to `v_phi`. -/
theorem tendsto_bpSToPsiVar_atTop_init {L : ℕ} {v_phi : ℝ} (hv_phi : 0 < v_phi) :
    Tendsto (fun v_init : ℝ ↦ bpSToPsiVar v_phi (fun _ : Fin L ↦ v_init)) atTop (nhds v_phi) := by
  have hsum : Tendsto
      (fun v_init : ℝ ↦ ∑ _l ∈ Finset.univ.filter (fun l : Fin L ↦ 0 < l.val), v_init⁻¹)
      atTop (nhds 0) := by
    simpa using tendsto_finsetSum _ fun _ _ ↦ tendsto_inv_atTop_zero (𝕜 := ℝ)
  have hadd : Tendsto
      (fun v_init : ℝ ↦
        v_phi⁻¹ + ∑ _l ∈ Finset.univ.filter (fun l : Fin L ↦ 0 < l.val), v_init⁻¹)
      atTop (nhds v_phi⁻¹) := by simpa using tendsto_const_nhds.add hsum
  simpa [bpSToPsiVar_def, inv_inv] using hadd.inv₀ (inv_ne_zero hv_phi.ne')

/-- Initialization limit for EP extrinsic variance: `epExtrinsicVar v_bel v_fx → v_bel` as
$v_{\phi \to x} \to +\infty$. -/
theorem tendsto_epExtrinsicVar_atTop (v_bel : ℝ) :
    Tendsto (fun v_fx : ℝ ↦ epExtrinsicVar v_bel v_fx) atTop (nhds v_bel) := by
  have hlim : Tendsto (fun v_fx : ℝ ↦ v_bel / (1 - v_bel / v_fx)) atTop (nhds v_bel) := by
    have hden : Tendsto (fun v_fx : ℝ ↦ 1 - v_bel / v_fx) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub
        ((tendsto_const_nhds (x := v_bel)).div_atTop
          (tendsto_id : Tendsto (fun v_fx : ℝ ↦ v_fx) atTop atTop))
    simpa [Pi.div_def] using (tendsto_const_nhds (x := v_bel)).div hden one_ne_zero
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 v_bel)] with v_fx hv
  have hv0 : v_fx ≠ 0 := (lt_of_le_of_lt (le_max_left 0 v_bel) hv).ne'
  have hsub : v_fx - v_bel ≠ 0 :=
    (sub_pos.mpr (lt_of_le_of_lt (le_max_right 0 v_bel) hv)).ne'
  rw [epExtrinsicVar_apply]; field_simp [hv0, hsub]

/-! ### Iterative Stretched BP-EP Message Passing, Multi-Step Loop, and QPSK Witness -/

/-- State of all Gaussian messages exchanged in one iteration of stretched BP-EP message passing
over discrete time $n \in \mathbb{Z}$. -/
structure StretchBpEpMessages (J K L : ℕ) where
  /-- Incoming $\mu_{x \to \phi}$. -/ xToPhi : ℤ → Fin K → Fin J → GaussianMsg
  /-- Downward $\mu_{\phi \to s}$. -/ phiToS : ℤ → Fin J → GaussianMsg
  /-- Downward $\mu_{s \to \psi}$. -/ sToPsi : ℤ → Fin K → Fin J → GaussianMsg
  /-- Downward $\mu_{\psi \to r}$. -/ psiToR : ℤ → Fin K → Fin J → GaussianMsg
  /-- Observation $\mu_{f \to r}$. -/ fToR : ℤ → Fin K → Fin J → GaussianMsg
  /-- Upward $\mu_{\psi \to s}$. -/ psiToS : ℤ → Fin K → Fin J → Fin L → GaussianMsg
  /-- Upward $\mu_{s \to \phi}$. -/ sToPhi : ℤ → Fin K → Fin J → GaussianMsg
  /-- Upward $\mu_{\phi \to x}$. -/ phiToX : ℤ → Fin K → Fin J → GaussianMsg
  /-- EP discrete posterior moments. -/ xBelief : ℤ → Fin K → Fin J → GaussianMsg

/-- Initialization with zero-mean messages and initial variance `v_init`. -/
def initStretchBpEpMessages (J K L : ℕ) (v_init : ℝ) : StretchBpEpMessages J K L :=
  { xToPhi := fun _ _ _ ↦ ⟨0, v_init⟩, phiToS := fun _ _ ↦ ⟨0, v_init⟩
    sToPsi := fun _ _ _ ↦ ⟨0, v_init⟩, psiToR := fun _ _ _ ↦ ⟨0, v_init⟩
    fToR := fun _ _ _ ↦ ⟨0, v_init⟩, psiToS := fun _ _ _ _ ↦ ⟨0, v_init⟩
    sToPhi := fun _ _ _ ↦ ⟨0, v_init⟩, phiToX := fun _ _ _ ↦ ⟨0, v_init⟩
    xBelief := fun _ _ _ ↦ ⟨0, v_init⟩ }

/-- One full message-passing iteration of stretched BP-EP given channel taps `h`, observations
`y`, noise variance `N₀`, constellation `χ`, and prior weights `p`. -/
noncomputable def stretchBpEpIteration {J K L M : ℕ} (h : Fin L → Fin J → Fin K → ℂ)
    (y : ℤ → Fin K → ℂ) (N₀ : ℝ) (χ : Fin M → ℂ) (p : ℤ → Fin K → Fin J → Fin M → ℝ)
    (msg : StretchBpEpMessages J K L) : StretchBpEpMessages J K L :=
  let phiToS' n j : GaussianMsg :=
    ⟨bpPhiToSMean (fun k ↦ (msg.xToPhi n k j).mean), bpPhiToSVar (fun k ↦ (msg.xToPhi n k j).var)⟩
  let sToPsi' n k j : GaussianMsg :=
    ⟨bpSToPsiMean (phiToS' n j).mean (phiToS' n j).var
        (fun l ↦ (msg.psiToS (n + l.val) k j l).mean)
        (fun l ↦ (msg.psiToS (n + l.val) k j l).var),
      bpSToPsiVar (phiToS' n j).var (fun l ↦ (msg.psiToS (n + l.val) k j l).var)⟩
  let psiToR' n k j : GaussianMsg :=
    ⟨bpPsiToRMean (fun l ↦ h l j k) (fun l ↦ (sToPsi' (n - l.val) k j).mean),
      bpPsiToRVar (fun l ↦ h l j k) (fun l ↦ (sToPsi' (n - l.val) k j).var)⟩
  let fToR' n k j : GaussianMsg := ⟨bpFToRMean (y n k) (fun j' ↦ (psiToR' n k j').mean) j,
    bpFToRVar N₀ (fun j' ↦ (psiToR' n k j').var) j⟩
  let psiToS' n k j l : GaussianMsg :=
    ⟨bpPsiToSMean (fun l' ↦ h l' j k) (fToR' n k j).mean
        (fun l' ↦ (sToPsi' (n - l'.val) k j).mean) l,
      bpPsiToSVar (fun l' ↦ h l' j k) (fToR' n k j).var
        (fun l' ↦ (sToPsi' (n - l'.val) k j).var) l⟩
  let sToPhi' n k j : GaussianMsg :=
    ⟨bpSToPhiMean (fun l ↦ (psiToS' (n + l.val) k j l).mean)
        (fun l ↦ (psiToS' (n + l.val) k j l).var),
      bpSToPhiVar (fun l ↦ (psiToS' (n + l.val) k j l).var)⟩
  let phiToX' n k j : GaussianMsg :=
    ⟨bpPhiToXMean (sToPhi' n k j).mean (fun k' ↦ (msg.xToPhi n k' j).mean) k,
      bpPhiToXVar (sToPhi' n k j).var (fun k' ↦ (msg.xToPhi n k' j).var) k⟩
  let xBelief' n k j : GaussianMsg :=
    ⟨epBeliefMean χ (p n k j) (phiToX' n k j).mean (phiToX' n k j).var,
      epBeliefVar χ (p n k j) (phiToX' n k j).mean (phiToX' n k j).var⟩
  let xToPhi' n k j : GaussianMsg :=
    ⟨epExtrinsicMean (xBelief' n k j).mean (xBelief' n k j).var
        (phiToX' n k j).mean (phiToX' n k j).var,
      epExtrinsicVar (xBelief' n k j).var (phiToX' n k j).var⟩
  { xToPhi := xToPhi', phiToS := phiToS', sToPsi := sToPsi', psiToR := psiToR',
    fToR := fToR', psiToS := psiToS', sToPhi := sToPhi', phiToX := phiToX',
    xBelief := xBelief' }

/-- Multi-step execution of stretched BP-EP message passing for `N_iter` iterations starting from
zero-mean messages with initial variance `v_init`. -/
noncomputable def stretchBpEpRun {J K L M : ℕ} (h : Fin L → Fin J → Fin K → ℂ)
    (y : ℤ → Fin K → ℂ) (N₀ : ℝ) (χ : Fin M → ℂ) (p : ℤ → Fin K → Fin J → Fin M → ℝ)
    (v_init : ℝ) (N_iter : ℕ) : StretchBpEpMessages J K L :=
  (stretchBpEpIteration h y N₀ χ p)^[N_iter] (initStretchBpEpMessages J K L v_init)
theorem stretchBpEpRun_def {J K L M : ℕ} (h : Fin L → Fin J → Fin K → ℂ) (y : ℤ → Fin K → ℂ)
    (N₀ : ℝ) (χ : Fin M → ℂ) (p : ℤ → Fin K → Fin J → Fin M → ℝ) (v_init : ℝ) (N_iter : ℕ) :
    stretchBpEpRun h y N₀ χ p v_init N_iter =
      (stretchBpEpIteration h y N₀ χ p)^[N_iter] (initStretchBpEpMessages J K L v_init) := by rfl
@[simp, grind =] theorem stretchBpEpRun_zero {J K L M : ℕ} (h : Fin L → Fin J → Fin K → ℂ)
    (y : ℤ → Fin K → ℂ) (N₀ : ℝ) (χ : Fin M → ℂ) (p : ℤ → Fin K → Fin J → Fin M → ℝ)
    (v_init : ℝ) :
    stretchBpEpRun h y N₀ χ p v_init 0 = initStretchBpEpMessages J K L v_init := by
  rw [stretchBpEpRun_def, Function.iterate_zero_apply]
@[simp, grind =] theorem stretchBpEpRun_succ {J K L M : ℕ} (h : Fin L → Fin J → Fin K → ℂ)
    (y : ℤ → Fin K → ℂ) (N₀ : ℝ) (χ : Fin M → ℂ) (p : ℤ → Fin K → Fin J → Fin M → ℝ)
    (v_init : ℝ) (n : ℕ) : stretchBpEpRun h y N₀ χ p v_init (n + 1) =
      stretchBpEpIteration h y N₀ χ p (stretchBpEpRun h y N₀ χ p v_init n) :=
  Function.iterate_succ_apply' _ n _
@[grind =] theorem stretchBpEpRun_one {J K L M : ℕ} (h : Fin L → Fin J → Fin K → ℂ)
    (y : ℤ → Fin K → ℂ) (N₀ : ℝ) (χ : Fin M → ℂ) (p : ℤ → Fin K → Fin J → Fin M → ℝ)
    (v_init : ℝ) : stretchBpEpRun h y N₀ χ p v_init 1 =
      stretchBpEpIteration h y N₀ χ p (initStretchBpEpMessages J K L v_init) := by
  rw [stretchBpEpRun_def, Function.iterate_one]

/-- Non-degenerate QPSK witness for stretched BP-EP: for $J = K = L = 2$, unit-norm QPSK
constellation `![1, I, -1, -I]`, uniform prior, $N_0 = 1$, and nonzero complex multipath taps,
every updated BP/EP message variance and posterior weight is strictly positive. -/
theorem stretchBpEp_qpsk_witness :
    ∃ (h : Fin 2 → Fin 2 → Fin 2 → ℂ) (y : ℤ → Fin 2 → ℂ) (χ : Fin 4 → ℂ)
      (p : ℤ → Fin 2 → Fin 2 → Fin 4 → ℝ),
      (∀ n k j i, 0 < p n k j i) ∧ (∀ n k j, ∑ i, p n k j i = 1) ∧
      (∀ i, ‖χ i‖ = 1) ∧ (∀ l j k, h l j k ≠ 0) ∧
      let next := stretchBpEpIteration h y 1 χ p (initStretchBpEpMessages 2 2 2 1)
      (∀ n j, 0 < (next.phiToS n j).var) ∧ (∀ n k j, 0 < (next.sToPsi n k j).var) ∧
      (∀ n k j, 0 < (next.psiToR n k j).var) ∧ (∀ n k j, 0 < (next.fToR n k j).var) ∧
      (∀ n k j l, 0 < (next.psiToS n k j l).var) ∧ (∀ n k j, 0 < (next.sToPhi n k j).var) ∧
      (∀ n k j, 0 < (next.phiToX n k j).var) ∧ (∀ n k j, 0 < (next.xBelief n k j).var) ∧
      (∀ n k j, 0 < (next.xToPhi n k j).var) ∧
      (∀ n k j i, 0 < epPosteriorWeight χ (p n k j)
        (next.phiToX n k j).mean (next.phiToX n k j).var i) := by
  let h : Fin 2 → Fin 2 → Fin 2 → ℂ := fun l _ _ ↦ if l.val = 0 then 1 else Complex.I
  let y : ℤ → Fin 2 → ℂ := fun _ _ ↦ 1
  let χ : Fin 4 → ℂ := ![1, Complex.I, -1, -Complex.I]
  let p : ℤ → Fin 2 → Fin 2 → Fin 4 → ℝ := fun _ _ _ _ ↦ 1 / 4
  have hp_pos : ∀ n k j i, 0 < p n k j i := fun _ _ _ _ ↦ by norm_num [p]
  have hchi : ∀ i : Fin 4, ‖χ i‖ = 1 := fun i ↦ by fin_cases i <;> simp [χ]
  have hh : ∀ l j k, h l j k ≠ 0 := fun l _ _ ↦ by fin_cases l <;> simp [h, Complex.I_ne_zero]
  refine ⟨h, y, χ, p, hp_pos, fun _ _ _ ↦ by norm_num [p], hchi, hh, ?_⟩
  dsimp only; set msg₀ := initStretchBpEpMessages 2 2 2 1
  set next := stretchBpEpIteration h y 1 χ p msg₀
  have hphiToS : ∀ n j, 0 < (next.phiToS n j).var := fun _ _ ↦
    bpPhiToSVar_pos (by decide) fun _ ↦ zero_lt_one
  have hsToPsi : ∀ n k j, 0 < (next.sToPsi n k j).var := fun n k j ↦
    bpSToPsiVar_pos (hphiToS n j) fun _ ↦ zero_lt_one
  have hpsiToR : ∀ n k j, 0 < (next.psiToR n k j).var := fun n k j ↦
    bpPsiToRVar_pos _ (fun l ↦ hsToPsi (n - l.val) k j) ⟨0, hh 0 j k⟩
  have hfToR : ∀ n k j, 0 < (next.fToR n k j).var := fun n k j ↦
    bpFToRVar_pos zero_lt_one (fun j' ↦ (hpsiToR n k j').le) j
  have hpsiToS : ∀ n k j l, 0 < (next.psiToS n k j l).var := fun n k j l ↦
    bpPsiToSVar_pos _ (hfToR n k j) (fun l' ↦ (hsToPsi (n - l'.val) k j).le) (hh l j k)
  have hsToPhi : ∀ n k j, 0 < (next.sToPhi n k j).var := fun n k j ↦
    bpSToPhiVar_pos (by decide) fun l ↦ hpsiToS (n + l.val) k j l
  have hphiToX : ∀ n k j, 0 < (next.phiToX n k j).var := fun n k j ↦
    bpPhiToXVar_pos (hsToPhi n k j) (fun _ ↦ zero_le_one) k
  have hphiToX_gt_one : ∀ n k j, 1 < (next.phiToX n k j).var := fun n k j ↦ by
    change 1 < bpPhiToXVar (next.sToPhi n k j).var (fun k' ↦ (msg₀.xToPhi n k' j).var) k
    rw [bpPhiToXVar_apply, show ∑ i ∈ Finset.univ.erase k, (msg₀.xToPhi n i j).var = 1 by
      fin_cases k <;> simp [msg₀, initStretchBpEpMessages]]
    linarith [hsToPhi n k j]
  have hw_pos : ∀ n k j i, 0 < epPosteriorWeight χ (p n k j)
      (next.phiToX n k j).mean (next.phiToX n k j).var i := fun n k j i ↦ by
    rw [epPosteriorWeight_def]; exact mul_pos (hp_pos n k j i) (complexGaussianKernel_pos _ _ _)
  have hxBelief_pos : ∀ n k j, 0 < (next.xBelief n k j).var := fun n k j ↦ by
    set z := (next.phiToX n k j).mean; set u := (next.phiToX n k j).var
    have hZpos := epPosteriorPartition_pos (fun i ↦ (hp_pos n k j i).le) ⟨0, hp_pos n k j 0⟩ χ z u
    change 0 < epBeliefVar χ (p n k j) z u
    rw [epBeliefVar_eq_centered_sum _ _ _ _ hZpos.ne']; refine div_pos ?_ hZpos
    set μ := epBeliefMean χ (p n k j) z u; set w := epPosteriorWeight χ (p n k j) z u
    have h02 : 2 ≤ ‖χ 0 - μ‖ ^ 2 + ‖χ 2 - μ‖ ^ 2 := by
      rw [show χ 0 = 1 from rfl, show χ 2 = -1 from rfl]
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im]
      nlinarith [sq_nonneg μ.re, sq_nonneg μ.im]
    rw [Fin.sum_univ_four]
    rcases le_total 1 (‖χ 0 - μ‖ ^ 2) with h0 | h0 <;> nlinarith [hw_pos n k j 0, hw_pos n k j 1,
      hw_pos n k j 2, hw_pos n k j 3, sq_nonneg ‖χ 0 - μ‖, sq_nonneg ‖χ 1 - μ‖,
      sq_nonneg ‖χ 2 - μ‖, sq_nonneg ‖χ 3 - μ‖]
  have hxBelief_le_one : ∀ n k j, (next.xBelief n k j).var ≤ 1 := fun n k j ↦ by
    set z := (next.phiToX n k j).mean; set u := (next.phiToX n k j).var
    have hZpos := epPosteriorPartition_pos (fun i ↦ (hp_pos n k j i).le) ⟨0, hp_pos n k j 0⟩ χ z u
    change epBeliefVar χ (p n k j) z u ≤ 1
    rw [epBeliefVar_def, show (∑ i : Fin 4, epPosteriorWeight χ (p n k j) z u i * ‖χ i‖ ^ 2) /
        epPosteriorPartition χ (p n k j) z u = 1 by
      simp_rw [hchi, one_pow, mul_one, ← epPosteriorPartition_def]; exact div_self hZpos.ne']
    linarith [sq_nonneg ‖epBeliefMean χ (p n k j) z u‖]
  exact ⟨hphiToS, hsToPsi, hpsiToR, hfToR, hpsiToS, hsToPhi, hphiToX, hxBelief_pos,
    fun n k j ↦ epExtrinsicVar_pos (hxBelief_pos n k j)
      (lt_of_le_of_lt (hxBelief_le_one n k j) (hphiToX_gt_one n k j)), hw_pos⟩

/-- One-step `stretchBpEpRun` QPSK witness directly instantiating `stretchBpEp_qpsk_witness`. -/
theorem stretchBpEpRun_qpsk_witness :
    ∃ (h : Fin 2 → Fin 2 → Fin 2 → ℂ) (y : ℤ → Fin 2 → ℂ) (χ : Fin 4 → ℂ)
      (p : ℤ → Fin 2 → Fin 2 → Fin 4 → ℝ),
      (∀ n k j i, 0 < p n k j i) ∧ (∀ n k j, ∑ i, p n k j i = 1) ∧
      (∀ i, ‖χ i‖ = 1) ∧ (∀ l j k, h l j k ≠ 0) ∧
      let next := stretchBpEpRun h y 1 χ p 1 1
      (∀ n j, 0 < (next.phiToS n j).var) ∧ (∀ n k j, 0 < (next.sToPsi n k j).var) ∧
      (∀ n k j, 0 < (next.psiToR n k j).var) ∧ (∀ n k j, 0 < (next.fToR n k j).var) ∧
      (∀ n k j l, 0 < (next.psiToS n k j l).var) ∧ (∀ n k j, 0 < (next.sToPhi n k j).var) ∧
      (∀ n k j, 0 < (next.phiToX n k j).var) ∧ (∀ n k j, 0 < (next.xBelief n k j).var) ∧
      (∀ n k j, 0 < (next.xToPhi n k j).var) ∧
      (∀ n k j i, 0 < epPosteriorWeight χ (p n k j)
        (next.phiToX n k j).mean (next.phiToX n k j).var i) := by
  simpa only [stretchBpEpRun_one] using stretchBpEp_qpsk_witness

end Papers.arxiv_1710_08590
