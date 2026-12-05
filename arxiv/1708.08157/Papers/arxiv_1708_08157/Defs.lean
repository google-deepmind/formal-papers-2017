module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zoltán Szabó and Bharath K. Sriperumbudur,
   "Characteristic and Universal Tensor Product Kernels", Journal of Machine Learning Research
   18(233):1-29, 2018 (Submitted 8/17; Revised 6/18; Published 7/18; arXiv:1708.08157,
   https://arxiv.org/abs/1708.08157). Original paper copyright (c) 2018 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.CharacteristicKernel
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.VectorMeasure.Operations
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Problem Formulation and Measure Classes for Tensor Product Kernels

This module formalizes Section 2 of Szab\'o and Sriperumbudur,
*Characteristic and Universal Tensor Product Kernels* (*Journal of Machine Learning Research*
18(233):1--29, 2018; `arXiv:1708.08157`, published revision `17-492.tex`), providing the carriers
and identities used for Section 3 and Section 5.1 in `Papers.arxiv_1708_08157.MeasureClasses`.

## Main declarations

* `Papers.arxiv_1708_08157.IsBoundedMeasurableKernel`: bounded, jointly measurable, positive
  semidefinite real kernel $k : X \times X \to \mathbb{R}$, with `kernelQuadForm_nonneg`.
* `Papers.arxiv_1708_08157.IsC0Kernel`: $c_0$-kernel whose sections $k(\cdot, x)$ belong to
  $C_0(X, \mathbb{R})$.
* `Papers.arxiv_1708_08157.tensorProductKernel`: the tensor product kernel
  $\bigotimes_{m=1}^M k_m$ on $\prod_{m=1}^M X_m$, with positive-semidefiniteness, boundedness,
  measurability, and $c_0$-kernel closure lemmas (Remark 2(i)).
* `Papers.arxiv_1708_08157.signedMeasureProd`: the finite signed product measure
  $\bigotimes_{m=1}^M s_m$ on $\prod_{m=1}^M X_m$, with total-mass and factored kernel
  quadratic-form identity (Equation (7)).
-/

public section

namespace Papers.arxiv_1708_08157

open MeasureTheory Filter Topology
open scoped ENNReal ZeroAtInfty

/-! ### Section 2: Bounded measurable kernels, $c_0$-kernels, and tensor products -/

/-- Standing kernel regularity from Section 2: `k` is positive semidefinite, jointly measurable,
and uniformly bounded on `X × X`. -/
structure IsBoundedMeasurableKernel {X : Type*} [MeasurableSpace X] (k : X → X → ℝ) : Prop where
  posSemidef : Matrix.PosSemidef k
  measurable : Measurable (Function.uncurry k)
  bounded : ∃ C : ℝ, ∀ x y : X, |k x y| ≤ C

/-- Section 2: a kernel `k : X → X → ℝ` is a $c_0$-kernel if each section `y ↦ k y x` belongs to
$C_0(X, \mathbb{R})$, i.e., is continuous and vanishes at infinity (`cocompact X`). -/
structure IsC0Kernel {X : Type*} [TopologicalSpace X] (k : X → X → ℝ) : Prop where
  continuous_left : ∀ x : X, Continuous fun y ↦ k y x
  tendsto_cocompact : ∀ x : X, Tendsto (fun y ↦ k y x) (cocompact X) (𝓝 0)

/-- View the section `y ↦ k y x` of a $c_0$-kernel as an element of `C₀(X, ℝ)`. -/
def IsC0Kernel.sectionC0 {X : Type*} [TopologicalSpace X] {k : X → X → ℝ}
    (hk : IsC0Kernel k) (x : X) : C₀(X, ℝ) where
  toFun y := k y x
  continuous_toFun := hk.continuous_left x
  zero_at_infty' := hk.tendsto_cocompact x

@[simp]
lemma IsC0Kernel.sectionC0_apply {X : Type*} [TopologicalSpace X] {k : X → X → ℝ}
    (hk : IsC0Kernel k) (x y : X) :
    hk.sectionC0 x y = k y x := by
  rw [IsC0Kernel.sectionC0]
  rfl

/-- Nonnegativity of the signed-measure kernel quadratic form for any bounded measurable
positive-semidefinite kernel, proved via Radon--Nikodym density representation with respect to
the normalized reference probability measure `(s⁺ + s⁻) / (s⁺ + s⁻)(X)` and the exact empirical
Gram-sum identity on `Fin N → X`. -/
theorem IsBoundedMeasurableKernel.kernelQuadForm_nonneg {X : Type*} [MeasurableSpace X]
    {k : X → X → ℝ} (hk : IsBoundedMeasurableKernel k) (s : SignedMeasure X) :
    0 ≤ SignedMeasure.kernelQuadForm k s := by
  classical
  obtain ⟨C, hC⟩ := hk.bounded
  set j := s.toJordanDecomposition
  let μ : Measure X := j.posPart + j.negPart
  by_cases hμ0 : μ Set.univ = 0
  · have hpos0 : j.posPart = 0 := by
      rw [← Measure.measure_univ_eq_zero]
      exact le_antisymm ((Measure.le_add_right le_rfl (s := Set.univ)).trans hμ0.le) bot_le
    have hneg0 : j.negPart = 0 := by
      rw [← Measure.measure_univ_eq_zero]
      exact le_antisymm ((Measure.le_add_left le_rfl (s := Set.univ)).trans hμ0.le) bot_le
    rw [SignedMeasure.kernelQuadForm_def]
    dsimp only
    rw [hpos0, hneg0]
    simp
  have hM_fin : μ Set.univ ≠ ∞ := measure_ne_top μ Set.univ
  have hM_pos : 0 < μ.real Set.univ := ENNReal.toReal_pos hμ0 hM_fin
  have hpos_ac : j.posPart ≪ μ := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hneg_ac : j.negPart ≪ μ := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  have hrn_le (ν : Measure X) [IsFiniteMeasure ν] (hle : ν ≤ μ) :
      ∀ᵐ x ∂μ, ν.rnDeriv μ x ≤ 1 := Measure.rnDeriv_le_one_of_le hle
  let f₀ : X → ℝ := fun x ↦ (j.posPart.rnDeriv μ x).toReal - (j.negPart.rnDeriv μ x).toReal
  let f : X → ℝ := fun x ↦ max (-1) (min 1 (f₀ x))
  have hf_meas : Measurable f :=
    measurable_const.max <| measurable_const.min <|
      (Measure.measurable_rnDeriv j.posPart μ).ennreal_toReal.sub
        (Measure.measurable_rnDeriv j.negPart μ).ennreal_toReal
  have hf_abs : ∀ x, |f x| ≤ 1 := fun x ↦ by
    dsimp only [f]
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hf_ae : f =ᵐ[μ] f₀ := by
    filter_upwards [hrn_le j.posPart (Measure.le_add_right le_rfl),
      hrn_le j.negPart (Measure.le_add_left le_rfl)] with x hp hn
    have hp1 : (j.posPart.rnDeriv μ x).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top hp
    have hn1 : (j.negPart.rnDeriv μ x).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top hn
    have hp0 : 0 ≤ (j.posPart.rnDeriv μ x).toReal := ENNReal.toReal_nonneg
    have hn0 : 0 ≤ (j.negPart.rnDeriv μ x).toReal := ENNReal.toReal_nonneg
    dsimp only [f, f₀]
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  have hinner_rn (ν : Measure X) [IsFiniteMeasure ν] (hac : ν ≪ μ) (hle : ν ≤ μ) (x : X) :
      (∫ y, k x y ∂ν) = ∫ y, (ν.rnDeriv μ y).toReal * k x y ∂μ := by
    have hwd := Measure.withDensity_rnDeriv_eq ν μ hac
    conv_lhs => rw [← hwd]
    have hlt : ∀ᵐ y ∂μ, ν.rnDeriv μ y < ∞ :=
      (hrn_le ν hle).mono fun y hy ↦ lt_of_le_of_lt hy ENNReal.one_lt_top
    rw [integral_withDensity_eq_integral_toReal_smul₀
      (Measure.measurable_rnDeriv ν μ).aemeasurable hlt (fun y ↦ k x y)]
    simp_rw [smul_eq_mul]
  have houter_rn (α β : Measure X) [IsFiniteMeasure α] [IsFiniteMeasure β]
      (hacα : α ≪ μ) (hleα : α ≤ μ) (hacβ : β ≪ μ) (hleβ : β ≤ μ) :
      (∫ x, ∫ y, k x y ∂β ∂α) =
        ∫ x, ∫ y, (α.rnDeriv μ x).toReal * (β.rnDeriv μ y).toReal * k x y ∂μ ∂μ := by
    have hwd := Measure.withDensity_rnDeriv_eq α μ hacα
    conv_lhs => rw [← hwd]
    have hlt : ∀ᵐ x ∂μ, α.rnDeriv μ x < ∞ :=
      (hrn_le α hleα).mono fun x hx ↦ lt_of_le_of_lt hx ENNReal.one_lt_top
    rw [integral_withDensity_eq_integral_toReal_smul₀
      (Measure.measurable_rnDeriv α μ).aemeasurable hlt (fun x ↦ ∫ y, k x y ∂β)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [smul_eq_mul, hinner_rn β hacβ hleβ x, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only; ring
  have hquad_f : SignedMeasure.kernelQuadForm k s =
      ∫ x, ∫ y, f x * f y * k x y ∂μ ∂μ := by
    rw [SignedMeasure.kernelQuadForm_def]
    dsimp only
    rw [houter_rn j.posPart j.posPart hpos_ac (Measure.le_add_right le_rfl)
          hpos_ac (Measure.le_add_right le_rfl),
        houter_rn j.posPart j.negPart hpos_ac (Measure.le_add_right le_rfl)
          hneg_ac (Measure.le_add_left le_rfl),
        houter_rn j.negPart j.posPart hneg_ac (Measure.le_add_left le_rfl)
          hpos_ac (Measure.le_add_right le_rfl),
        houter_rn j.negPart j.negPart hneg_ac (Measure.le_add_left le_rfl)
          hneg_ac (Measure.le_add_left le_rfl)]
    have hint_term (α β : Measure X) [IsFiniteMeasure α] [IsFiniteMeasure β]
        (hleα : α ≤ μ) (hleβ : β ≤ μ) :
        Integrable (fun p : X × X ↦
          (α.rnDeriv μ p.1).toReal * (β.rnDeriv μ p.2).toReal * k p.1 p.2) (μ.prod μ) := by
      refine Integrable.of_bound ?_ (max C 0) ?_
      · exact (((Measure.measurable_rnDeriv α μ).ennreal_toReal.comp measurable_fst).mul
          ((Measure.measurable_rnDeriv β μ).ennreal_toReal.comp measurable_snd) |>.mul
          hk.measurable).aestronglyMeasurable
      · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hrn_le α hleα),
            Measure.quasiMeasurePreserving_snd.ae (hrn_le β hleβ)] with p hp1 hp2
        have h1 : |(α.rnDeriv μ p.1).toReal| ≤ 1 := by
          rw [abs_of_nonneg ENNReal.toReal_nonneg]
          exact ENNReal.toReal_mono ENNReal.one_ne_top hp1
        have h2 : |(β.rnDeriv μ p.2).toReal| ≤ 1 := by
          rw [abs_of_nonneg ENNReal.toReal_nonneg]
          exact ENNReal.toReal_mono ENNReal.one_ne_top hp2
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        calc |(α.rnDeriv μ p.1).toReal| * |(β.rnDeriv μ p.2).toReal| * |k p.1 p.2|
            ≤ 1 * 1 * max C 0 := by
              refine mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one)
                ((hC p.1 p.2).trans (le_max_left _ _)) (abs_nonneg _) (by positivity)
          _ = max C 0 := by ring
    have h1 := (hint_term j.posPart j.posPart (Measure.le_add_right le_rfl)
      (Measure.le_add_right le_rfl)).integral_prod_left
    have h2 := (hint_term j.posPart j.negPart (Measure.le_add_right le_rfl)
      (Measure.le_add_left le_rfl)).integral_prod_left
    have h3 := (hint_term j.negPart j.posPart (Measure.le_add_left le_rfl)
      (Measure.le_add_right le_rfl)).integral_prod_left
    have h4 := (hint_term j.negPart j.negPart (Measure.le_add_left le_rfl)
      (Measure.le_add_left le_rfl)).integral_prod_left
    have hc1 := integral_sub h1 h2
    have hc2 := integral_sub (h1.sub h2) h3
    have hc3 := integral_add ((h1.sub h2).sub h3) h4
    dsimp only [Pi.sub_apply, Pi.add_apply] at hc1 hc2 hc3
    rw [← hc1, ← hc2, ← hc3]
    refine integral_congr_ae (hf_ae.mono fun x hx ↦ ?_)
    dsimp only
    have hy (α β : Measure X) [IsFiniteMeasure β] (hleβ : β ≤ μ) :
        Integrable (fun y : X ↦ (α.rnDeriv μ x).toReal * (β.rnDeriv μ y).toReal * k x y) μ := by
      refine Integrable.of_bound ?_ (|(α.rnDeriv μ x).toReal| * max C 0) ?_
      · exact ((measurable_const.mul (Measure.measurable_rnDeriv β μ).ennreal_toReal).mul
          (hk.measurable.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
      · filter_upwards [hrn_le β hleβ] with y hy_le
        have hb : |(β.rnDeriv μ y).toReal| ≤ 1 := by
          rw [abs_of_nonneg ENNReal.toReal_nonneg]
          exact ENNReal.toReal_mono ENNReal.one_ne_top hy_le
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        calc |(α.rnDeriv μ x).toReal| * |(β.rnDeriv μ y).toReal| * |k x y|
            ≤ |(α.rnDeriv μ x).toReal| * 1 * max C 0 := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hb (abs_nonneg _))
                ((hC x y).trans (le_max_left _ _)) (abs_nonneg _) (by positivity)
          _ = |(α.rnDeriv μ x).toReal| * max C 0 := by ring
    have hy1 := hy j.posPart j.posPart (Measure.le_add_right le_rfl)
    have hy2 := hy j.posPart j.negPart (Measure.le_add_left le_rfl)
    have hy3 := hy j.negPart j.posPart (Measure.le_add_right le_rfl)
    have hy4 := hy j.negPart j.negPart (Measure.le_add_left le_rfl)
    have hd1 := integral_sub hy1 hy2
    have hd2 := integral_sub (hy1.sub hy2) hy3
    have hd3 := integral_add ((hy1.sub hy2).sub hy3) hy4
    dsimp only [Pi.sub_apply, Pi.add_apply] at hd1 hd2 hd3
    rw [← hd1, ← hd2, ← hd3]
    refine integral_congr_ae (hf_ae.mono fun y hy_eq ↦ ?_)
    dsimp only
    rw [hx, hy_eq]
    dsimp only [f₀]
    ring
  -- Normalize `μ` to the probability measure `P = (μ univ)⁻¹ • μ`
  let P : Measure X := (μ Set.univ)⁻¹ • μ
  have : IsProbabilityMeasure P := ⟨by simp [P, ENNReal.inv_mul_cancel hμ0 hM_fin]⟩
  have hμ_eq : μ = μ Set.univ • P := by
    ext E _
    simp [P, smul_smul, ENNReal.mul_inv_cancel hμ0 hM_fin]
  have hquad_P : (∫ x, ∫ y, f x * f y * k x y ∂μ ∂μ) =
      (μ.real Set.univ) ^ 2 * ∫ x, ∫ y, f x * f y * k x y ∂P ∂P := by
    conv_lhs => rw [hμ_eq]
    rw [integral_smul_measure]
    simp_rw [integral_smul_measure, smul_eq_mul, integral_const_mul]
    rw [measureReal_def]
    ring
  rw [hquad_f, hquad_P]
  refine mul_nonneg (sq_nonneg _) ?_
  set Q := ∫ x, ∫ y, f x * f y * k x y ∂P ∂P
  set D := ∫ x, f x ^ 2 * k x x ∂P
  -- For every `N ≥ 2`, `0 ≤ N * (N - 1) * Q + N * D`
  have hN_ineq (n : ℕ) : 0 ≤ ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * Q + ((n + 2 : ℕ) : ℝ) * D := by
    let NN := n + 2
    let PN : Measure (Fin NN → X) := Measure.pi fun _ : Fin NN ↦ P
    have hterm_int (a b : Fin NN) :
        Integrable (fun z : Fin NN → X ↦ f (z a) * f (z b) * k (z a) (z b)) PN := by
      refine Integrable.of_bound ?_ (max C 0) ?_
      · have hmk : Measurable (fun z : Fin NN → X ↦ k (z a) (z b)) := by
          change Measurable (Function.uncurry k ∘ fun z : Fin NN → X ↦ (z a, z b))
          exact hk.measurable.comp ((measurable_pi_apply a).prodMk (measurable_pi_apply b))
        exact (((hf_meas.comp (measurable_pi_apply a)).mul
          (hf_meas.comp (measurable_pi_apply b))).mul hmk).aestronglyMeasurable
      · filter_upwards with z
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        calc |f (z a)| * |f (z b)| * |k (z a) (z b)|
            ≤ 1 * 1 * max C 0 := by
              refine mul_le_mul (mul_le_mul (hf_abs _) (hf_abs _) (abs_nonneg _) zero_le_one)
                ((hC _ _).trans (le_max_left _ _)) (abs_nonneg _) (by positivity)
          _ = max C 0 := by ring
    have hpt_nonneg (z : Fin NN → X) :
        0 ≤ ∑ a : Fin NN, ∑ b : Fin NN, f (z a) * f (z b) * k (z a) (z b) := by
      have hpsd := (TauCeti.posSemidef_iff_finite_sum.mp hk.posSemidef).2 z (fun a ↦ f (z a))
      refine hpsd.trans_eq ?_
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [star_trivial]; ring
    have hint_nonneg :
        0 ≤ ∫ z : Fin NN → X,
          (∑ a : Fin NN, ∑ b : Fin NN, f (z a) * f (z b) * k (z a) (z b)) ∂PN :=
      integral_nonneg hpt_nonneg
    have hsum_int :
        (∫ z : Fin NN → X,
          (∑ a : Fin NN, ∑ b : Fin NN, f (z a) * f (z b) * k (z a) (z b)) ∂PN) =
        ∑ a : Fin NN, ∑ b : Fin NN,
          ∫ z : Fin NN → X, f (z a) * f (z b) * k (z a) (z b) ∂PN := by
      rw [integral_finsetSum Finset.univ fun a _ ↦
        integrable_finsetSum Finset.univ fun b _ ↦ hterm_int a b]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      exact integral_finsetSum Finset.univ fun b _ ↦ hterm_int a b
    have hdiag_eval (a : Fin NN) :
        (∫ z : Fin NN → X, f (z a) * f (z a) * k (z a) (z a) ∂PN) = D := by
      have mp := measurePreserving_eval (fun _ : Fin NN ↦ P) a
      have hg_meas : AEStronglyMeasurable (fun x : X ↦ f x ^ 2 * k x x) P := by
        have hkk : Measurable (fun x : X ↦ k x x) := by
          change Measurable (Function.uncurry k ∘ fun x : X ↦ (x, x))
          exact hk.measurable.comp (measurable_id.prodMk measurable_id)
        exact ((hf_meas.pow_const 2).mul hkk).aestronglyMeasurable
      change (∫ z : Fin NN → X, f (z a) * f (z a) * k (z a) (z a) ∂PN) =
        ∫ x : X, f x ^ 2 * k x x ∂P
      rw [← mp.map_eq]
      symm
      convert integral_map (measurable_pi_apply a).aemeasurable
        (by rw [mp.map_eq]; exact hg_meas) using 1
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      dsimp only [Function.eval]
      ring
    have hoff_eval {a b : Fin NN} (hab : a ≠ b) :
        (∫ z : Fin NN → X, f (z a) * f (z b) * k (z a) (z b) ∂PN) = Q := by
      have mp := TauCeti.measurePreserving_eval_pair (fun _ : Fin NN ↦ P) hab
      let G : X × X → ℝ := fun p ↦ f p.1 * f p.2 * k p.1 p.2
      have hG_int : Integrable G (P.prod P) := by
        refine Integrable.of_bound ?_ (max C 0) ?_
        · exact (((hf_meas.comp measurable_fst).mul (hf_meas.comp measurable_snd)).mul
            hk.measurable).aestronglyMeasurable
        · filter_upwards with p
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          calc |f p.1| * |f p.2| * |k p.1 p.2|
              ≤ 1 * 1 * max C 0 := by
                refine mul_le_mul (mul_le_mul (hf_abs _) (hf_abs _) (abs_nonneg _) zero_le_one)
                  ((hC _ _).trans (le_max_left _ _)) (abs_nonneg _) (by positivity)
            _ = max C 0 := by ring
      have h1 : (∫ z : Fin NN → X, G (z a, z b) ∂PN) = ∫ p : X × X, G p ∂(P.prod P) := by
        have hm_pair : Measurable (fun z : Fin NN → X ↦ (z a, z b)) :=
          (measurable_pi_apply a).prodMk (measurable_pi_apply b)
        rw [← mp.map_eq]
        exact (integral_map hm_pair.aemeasurable
          (by rw [mp.map_eq]; exact hG_int.1)).symm
      rw [h1, integral_prod G hG_int]
    have hinner_sum (a : Fin NN) :
        (∑ b : Fin NN, ∫ z : Fin NN → X, f (z a) * f (z b) * k (z a) (z b) ∂PN) =
          D + ((n + 1 : ℕ) : ℝ) * Q := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a), hdiag_eval a]
      congr 1
      have hcongr : ∑ b ∈ Finset.univ.erase a,
          (∫ z : Fin NN → X, f (z a) * f (z b) * k (z a) (z b) ∂PN) =
          ∑ _b ∈ Finset.univ.erase a, Q := by
        refine Finset.sum_congr rfl fun b hb ↦ ?_
        exact hoff_eval (Finset.mem_erase.mp hb).1.symm
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
        Finset.card_univ, Fintype.card_fin]
      dsimp [NN]
      simp
    rw [hsum_int] at hint_nonneg
    simp_rw [hinner_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hint_nonneg
    dsimp [NN] at hint_nonneg
    simp only [nsmul_eq_mul] at hint_nonneg
    linarith
  by_contra! hQ_neg
  -- Choose `n` large enough that `(n + 1) * (-Q) > D`
  obtain ⟨n, hn⟩ := exists_nat_gt (D / (-Q))
  have hpos_negQ : 0 < -Q := neg_pos.mpr hQ_neg
  have hgt : D < (n : ℝ) * (-Q) := (div_lt_iff₀ hpos_negQ).mp hn
  have hgt' : ((n + 1 : ℕ) : ℝ) * Q + D < 0 := by
    push_cast
    linarith
  have hmul_neg : ((n + 2 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) * Q + D) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) hgt'
  have hineq := hN_ineq n
  linarith

/-! ### Rest of Defs.lean -/

/-- Section 2: the tensor product kernel $\bigotimes_{m \in \iota} k_m$ on the product space
`∀ m, X m`, defined pointwise by `(tensorProductKernel k) x x' = ∏ m, k m (x m) (x' m)`. -/
def tensorProductKernel {ι : Type*} [Fintype ι] {X : ι → Type*}
    (k : ∀ m, X m → X m → ℝ) (x x' : ∀ m, X m) : ℝ :=
  ∏ m, k m (x m) (x' m)

@[simp]
lemma tensorProductKernel_apply {ι : Type*} [Fintype ι] {X : ι → Type*}
    (k : ∀ m, X m → X m → ℝ) (x x' : ∀ m, X m) :
    tensorProductKernel k x x' = ∏ m, k m (x m) (x' m) := by
  rw [tensorProductKernel]

lemma tensorProductKernel_def {ι : Type*} [Fintype ι] {X : ι → Type*}
    (k : ∀ m, X m → X m → ℝ) :
    tensorProductKernel k = fun x x' ↦ ∏ m, k m (x m) (x' m) := by
  ext x x'
  rw [tensorProductKernel]

/-- Tensor product of positive-semidefinite kernels is positive semidefinite (Schur product). -/
theorem posSemidef_tensorProductKernel {ι : Type*} [Fintype ι] {X : ι → Type*}
    {k : ∀ m, X m → X m → ℝ} (hk : ∀ m, Matrix.PosSemidef (k m)) :
    Matrix.PosSemidef (tensorProductKernel k) := by
  rw [tensorProductKernel_def]
  refine TauCeti.posSemidef_schur_finset_prod (s := Finset.univ)
    (K := fun m (x x' : ∀ j, X j) ↦ k m (x m) (x' m)) fun m _ ↦ ?_
  exact (hk m).submatrix fun x : ∀ j, X j ↦ x m

/-- Tensor product of bounded measurable kernels is a bounded measurable kernel. -/
theorem isBoundedMeasurableKernel_tensorProductKernel {ι : Type*} [Fintype ι]
    {X : ι → Type*} [∀ m, MeasurableSpace (X m)] {k : ∀ m, X m → X m → ℝ}
    (hk : ∀ m, IsBoundedMeasurableKernel (k m)) :
    IsBoundedMeasurableKernel (tensorProductKernel k) where
  posSemidef := posSemidef_tensorProductKernel fun m ↦ (hk m).posSemidef
  measurable := by
    have heq : Function.uncurry (tensorProductKernel k) =
        fun p : (∀ m, X m) × (∀ m, X m) ↦ ∏ m, Function.uncurry (k m) (p.1 m, p.2 m) := by
      ext p; simp [Function.uncurry]
    rw [heq]
    refine Finset.measurable_prod Finset.univ fun m _ ↦ ?_
    exact (hk m).measurable.comp
      (((measurable_pi_apply m).comp measurable_fst).prodMk
        ((measurable_pi_apply m).comp measurable_snd))
  bounded := by
    choose C hC using fun m ↦ (hk m).bounded
    refine ⟨∏ m, max (C m) 0, fun x y ↦ ?_⟩
    rw [tensorProductKernel_apply, Finset.abs_prod]
    gcongr with m
    exact (hC m (x m) (y m)).trans (le_max_left _ _)

/-- Remark 2(i): if each `k m` is a $c_0$-kernel on `X m` (for finite index `ι`) with bounded
sections, then `tensorProductKernel k` is a $c_0$-kernel on `∀ m, X m`. -/
theorem isC0Kernel_tensorProductKernel {ι : Type*} [Fintype ι]
    {X : ι → Type*} [∀ m, TopologicalSpace (X m)] {k : ∀ m, X m → X m → ℝ}
    (hk : ∀ m, IsC0Kernel (k m)) (hbdd : ∀ m x, ∃ C : ℝ, ∀ y, |k m y x| ≤ C) :
    IsC0Kernel (tensorProductKernel k) where
  continuous_left x := by
    have heq : (fun y : ∀ m, X m ↦ tensorProductKernel k y x) =
        fun y ↦ ∏ m, k m (y m) (x m) := by ext y; simp
    rw [heq]
    exact continuous_finsetProd Finset.univ fun m _ ↦
      ((hk m).continuous_left (x m)).comp (continuous_apply m)
  tendsto_cocompact x := by
    classical
    rw [Metric.tendsto_nhds]
    intro ε hε
    choose C hC using fun m ↦ hbdd m (x m)
    let M : ι → ℝ := fun m ↦ max (C m) 1
    have hM_pos : ∀ m, 0 < M m := fun m ↦ lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hη : ∀ m, 0 < ε / (∏ j ∈ Finset.univ.erase m, M j) := fun m ↦
      div_pos hε (Finset.prod_pos fun j _ ↦ hM_pos j)
    have hcocomp : ∀ m, ∃ K : Set (X m), IsCompact K ∧
        ∀ z ∉ K, |k m z (x m)| < ε / (∏ j ∈ Finset.univ.erase m, M j) := by
      intro m
      have ht := (Metric.tendsto_nhds.mp ((hk m).tendsto_cocompact (x m))) _ (hη m)
      rw [Filter.Eventually, mem_cocompact] at ht
      obtain ⟨K, hK, hsub⟩ := ht
      refine ⟨K, hK, fun z hz ↦ ?_⟩
      simpa [Real.dist_eq] using hsub hz
    choose K hK_comp hK_lt using hcocomp
    rw [Filter.Eventually, mem_cocompact]
    refine ⟨Set.univ.pi K, isCompact_univ_pi hK_comp, fun y hy ↦ ?_⟩
    rw [Set.mem_compl_iff, Set.mem_univ_pi, not_forall] at hy
    obtain ⟨m₀, hm₀⟩ := hy
    change dist (tensorProductKernel k y x) 0 < ε
    rw [Real.dist_eq, sub_zero, tensorProductKernel_apply, Finset.abs_prod,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m₀)]
    have hrest : (∏ j ∈ Finset.univ.erase m₀, |k j (y j) (x j)|) ≤
        ∏ j ∈ Finset.univ.erase m₀, M j := by
      gcongr with j
      exact (hC j (y j)).trans (le_max_left _ _)
    have hpos_erase : 0 < ∏ j ∈ Finset.univ.erase m₀, M j :=
      Finset.prod_pos fun j _ ↦ hM_pos j
    calc |k m₀ (y m₀) (x m₀)| * (∏ j ∈ Finset.univ.erase m₀, |k j (y j) (x j)|)
        ≤ |k m₀ (y m₀) (x m₀)| * (∏ j ∈ Finset.univ.erase m₀, M j) :=
          mul_le_mul_of_nonneg_left hrest (abs_nonneg _)
      _ < (ε / ∏ j ∈ Finset.univ.erase m₀, M j) * (∏ j ∈ Finset.univ.erase m₀, M j) :=
          mul_lt_mul_of_pos_right (hK_lt m₀ (y m₀) hm₀) hpos_erase
      _ = ε := div_mul_cancel₀ ε hpos_erase.ne'

/-! ### Product of finite signed measures and Equation (7) -/

private noncomputable def jordanPart {X : Type*} [MeasurableSpace X]
    (s : SignedMeasure X) : Bool → Measure X
  | true => s.toJordanDecomposition.posPart
  | false => s.toJordanDecomposition.negPart

private instance instIsFiniteMeasureJordanPart {X : Type*} [MeasurableSpace X]
    (s : SignedMeasure X) (b : Bool) : IsFiniteMeasure (jordanPart s b) := by
  cases b <;> dsimp [jordanPart] <;> infer_instance

private def signSign {ι : Type*} [Fintype ι] (σ : ι → Bool) : ℝ :=
  ∏ m, if σ m then (1 : ℝ) else -1

/-- Product $\bigotimes_{m \in \iota} s_m$ of a finite family of finite signed measures on the
product measurable space `∀ m, X m`, defined via multilinear expansion over the Jordan
decompositions $s_m = s_m^+ - s_m^-$. -/
noncomputable def signedMeasureProd {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ m, MeasurableSpace (X m)] (s : ∀ m, SignedMeasure (X m)) :
    SignedMeasure (∀ m, X m) := by
  classical
  exact ∑ σ : ι → Bool,
    signSign σ • (Measure.pi fun m ↦ jordanPart (s m) (σ m)).toSignedMeasure

/-- Value of `signedMeasureProd s` on any measurable rectangle `Set.univ.pi A` equals
`∏ m, s m (A m)`. -/
theorem signedMeasureProd_univ_pi {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ m, MeasurableSpace (X m)] (s : ∀ m, SignedMeasure (X m))
    {A : ∀ m, Set (X m)} (hA : ∀ m, MeasurableSet (A m)) :
    signedMeasureProd s (Set.univ.pi A) = ∏ m, s m (A m) := by
  classical
  have hrect_meas : MeasurableSet (Set.univ.pi A) := MeasurableSet.univ_pi hA
  have hsum_apply (S : Finset (ι → Bool)) :
      (∑ σ ∈ S, signSign σ •
        (Measure.pi fun m ↦ jordanPart (s m) (σ m)).toSignedMeasure) (Set.univ.pi A) =
      ∑ σ ∈ S, signSign σ *
        ((Measure.pi fun m ↦ jordanPart (s m) (σ m)).toSignedMeasure (Set.univ.pi A)) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a T ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        add_apply, smul_apply, smul_eq_mul, ih]
  rw [signedMeasureProd]
  convert (hsum_apply Finset.univ).trans ?_
  have hpi_term (σ : ι → Bool) :
      (Measure.pi fun m ↦ jordanPart (s m) (σ m)).toSignedMeasure (Set.univ.pi A) =
        ∏ m, (jordanPart (s m) (σ m)).real (A m) := by
    rw [Measure.toSignedMeasure_apply_measurable hrect_meas, measureReal_def, Measure.pi_pi]
    simp_rw [measureReal_def]
    exact ENNReal.toReal_prod _ _
  simp_rw [hpi_term, signSign, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (f := fun m (b : Bool) ↦
    (if b then (1 : ℝ) else -1) * (jordanPart (s m) b).real (A m))]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  rw [Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul, ← sub_eq_add_neg]
  have hj := (s m).toSignedMeasure_toJordanDecomposition
  have hjA : (s m).toJordanDecomposition.posPart.toSignedMeasure (A m) -
      (s m).toJordanDecomposition.negPart.toSignedMeasure (A m) = s m (A m) := by
    rw [← sub_apply]
    exact congrArg (fun ν : SignedMeasure (X m) ↦ ν (A m)) hj
  simpa [jordanPart, Measure.toSignedMeasure_apply_measurable (hA m)] using hjA

/-- Total mass of a product signed measure factorizes as the product of factor total masses:
$(\bigotimes_m s_m)(\prod_m X_m) = \prod_m s_m(X_m)$. -/
theorem totalMass_signedMeasureProd {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ m, MeasurableSpace (X m)] (s : ∀ m, SignedMeasure (X m)) :
    (signedMeasureProd s).totalMass = ∏ m, (s m).totalMass := by
  have huniv : (Set.univ : Set (∀ m, X m)) = Set.univ.pi fun _ ↦ Set.univ := by simp
  rw [SignedMeasure.totalMass_def, huniv,
    signedMeasureProd_univ_pi s (fun _ ↦ MeasurableSet.univ)]
  simp_rw [SignedMeasure.totalMass_def]

/-- Product of finite nonnegative measures embeds into `signedMeasureProd` via `toSignedMeasure`. -/
theorem signedMeasureProd_toSignedMeasure {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ m, MeasurableSpace (X m)] (μ : ∀ m, Measure (X m)) [∀ m, IsFiniteMeasure (μ m)] :
    signedMeasureProd (fun m ↦ (μ m).toSignedMeasure) = (Measure.pi μ).toSignedMeasure := by
  set L := signedMeasureProd (fun m ↦ (μ m).toSignedMeasure)
  set R := (Measure.pi μ).toSignedMeasure
  set jL := L.toJordanDecomposition
  have hjL : jL.posPart.toSignedMeasure - jL.negPart.toSignedMeasure = L :=
    L.toSignedMeasure_toJordanDecomposition
  have hrect : ∀ s : ∀ m, Set (X m), (∀ m, MeasurableSet (s m)) →
      jL.posPart (Set.univ.pi s) = (jL.negPart + Measure.pi μ) (Set.univ.pi s) := by
    intro s hs
    have hm : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
    have hL_eq : L (Set.univ.pi s) = R (Set.univ.pi s) := by
      rw [signedMeasureProd_univ_pi _ hs, Measure.toSignedMeasure_apply_measurable hm,
        measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
      refine Finset.prod_congr rfl fun m _ ↦ ?_
      rw [Measure.toSignedMeasure_apply_measurable (hs m), measureReal_def]
    have hsub : jL.posPart.real (Set.univ.pi s) - jL.negPart.real (Set.univ.pi s) =
        (Measure.pi μ).real (Set.univ.pi s) := by
      have h1 : (jL.posPart.toSignedMeasure - jL.negPart.toSignedMeasure) (Set.univ.pi s) =
          R (Set.univ.pi s) := by rw [hjL, hL_eq]
      rw [sub_apply, Measure.toSignedMeasure_apply_measurable hm,
        Measure.toSignedMeasure_apply_measurable hm] at h1
      rwa [Measure.toSignedMeasure_apply_measurable hm] at h1
    have hadd : jL.posPart.real (Set.univ.pi s) =
        jL.negPart.real (Set.univ.pi s) + (Measure.pi μ).real (Set.univ.pi s) := by linarith
    rw [add_apply]
    have hfin1 : jL.posPart (Set.univ.pi s) ≠ ∞ := measure_ne_top _ _
    have hfin2 : jL.negPart (Set.univ.pi s) + Measure.pi μ (Set.univ.pi s) ≠ ∞ :=
      ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩
    rw [← ENNReal.toReal_eq_toReal_iff' hfin1 hfin2, ENNReal.toReal_add (measure_ne_top _ _)
      (measure_ne_top _ _)]
    exact hadd
  have hmeas_eq : jL.posPart = jL.negPart + Measure.pi μ := Measure.ext_pi hrect
  ext E hE
  have hE1 : L E = jL.posPart.real E - jL.negPart.real E := by
    rw [← hjL, sub_apply, Measure.toSignedMeasure_apply_measurable hE,
      Measure.toSignedMeasure_apply_measurable hE]
  rw [hE1, hmeas_eq, measureReal_def, add_apply,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    Measure.toSignedMeasure_apply_measurable hE, measureReal_def, measureReal_def]
  ring

/-- A product of finite signed measures is zero iff at least one factor is the zero signed
measure. -/
theorem signedMeasureProd_eq_zero_iff {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ m, MeasurableSpace (X m)] {s : ∀ m, SignedMeasure (X m)} :
    signedMeasureProd s = 0 ↔ ∃ m, s m = 0 := by
  constructor
  · intro h0
    by_contra! hne
    have hex : ∀ m, ∃ A : Set (X m), MeasurableSet A ∧ s m A ≠ 0 := by
      intro m
      by_contra! hall
      apply hne m
      ext A hA
      simpa using hall A hA
    choose A hA_meas hA_ne using hex
    have hrect := signedMeasureProd_univ_pi s hA_meas
    rw [h0, zero_apply] at hrect
    exact (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_ne m) hrect.symm
  · rintro ⟨m₀, hm₀⟩
    set L := signedMeasureProd s
    set jL := L.toJordanDecomposition
    have hjL : jL.posPart.toSignedMeasure - jL.negPart.toSignedMeasure = L :=
      L.toSignedMeasure_toJordanDecomposition
    have hrect : ∀ A : ∀ m, Set (X m), (∀ m, MeasurableSet (A m)) →
        jL.posPart (Set.univ.pi A) = jL.negPart (Set.univ.pi A) := by
      intro A hA
      have hm : MeasurableSet (Set.univ.pi A) := MeasurableSet.univ_pi hA
      have hLA : L (Set.univ.pi A) = 0 := by
        rw [signedMeasureProd_univ_pi s hA]
        refine Finset.prod_eq_zero (Finset.mem_univ m₀) ?_
        rw [hm₀, zero_apply]
      have hsub : jL.posPart.real (Set.univ.pi A) - jL.negPart.real (Set.univ.pi A) = 0 := by
        have h1 : (jL.posPart.toSignedMeasure - jL.negPart.toSignedMeasure) (Set.univ.pi A) = 0 :=
          by rw [hjL, hLA]
        simpa [sub_apply, Measure.toSignedMeasure_apply_measurable hm] using h1
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
        (sub_eq_zero.mp hsub)
    have hmeas_eq : jL.posPart = jL.negPart := Measure.ext_pi hrect
    ext E hE
    rw [← hjL, sub_apply, zero_apply, Measure.toSignedMeasure_apply_measurable hE,
      Measure.toSignedMeasure_apply_measurable hE, hmeas_eq, sub_self]

/-- **Equation (7).** For bounded measurable kernels `k m` and finite signed
measures `s m`, the kernel quadratic form of `tensorProductKernel k` on `signedMeasureProd s`
factorizes as the product of the marginal kernel quadratic forms:
$\|\mu_{\otimes k}(\bigotimes_m s_m)\|^2 = \prod_m \|\mu_{k_m}(s_m)\|^2$. -/
theorem kernelQuadForm_tensorProductKernel_signedMeasureProd {ι : Type*} [Fintype ι]
    {X : ι → Type*} [∀ m, MeasurableSpace (X m)] {k : ∀ m, X m → X m → ℝ}
    (hk : ∀ m, IsBoundedMeasurableKernel (k m)) (s : ∀ m, SignedMeasure (X m)) :
    SignedMeasure.kernelQuadForm (tensorProductKernel k) (signedMeasureProd s) =
      ∏ m, SignedMeasure.kernelQuadForm (k m) (s m) := by
  classical
  let P_set : Finset (ι → Bool) := Finset.univ.filter fun σ ↦ signSign σ = 1
  let N_set : Finset (ι → Bool) := Finset.univ.filter fun σ ↦ signSign σ = -1
  let μP : Measure (∀ m, X m) := ∑ σ ∈ P_set, Measure.pi fun m ↦ jordanPart (s m) (σ m)
  let μN : Measure (∀ m, X m) := ∑ σ ∈ N_set, Measure.pi fun m ↦ jordanPart (s m) (σ m)
  have hfin_sum (S : Finset (ι → Bool)) :
      IsFiniteMeasure (∑ σ ∈ S, Measure.pi fun m ↦ jordanPart (s m) (σ m)) := by
    induction S using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; infer_instance
    | @insert a T ha ih =>
      rw [Finset.sum_insert ha]
      exact MeasureTheory.isFiniteMeasureAdd
  have : IsFiniteMeasure μP := hfin_sum P_set
  have : IsFiniteMeasure μN := hfin_sum N_set
  have htoSM_sum (S : Finset (ι → Bool)) :
      @Measure.toSignedMeasure _ _ (∑ σ ∈ S, Measure.pi fun m ↦ jordanPart (s m) (σ m))
        (hfin_sum S) =
      ∑ σ ∈ S, (Measure.pi fun m ↦ jordanPart (s m) (σ m)).toSignedMeasure := by
    induction S using Finset.induction_on with
    | empty =>
      ext E _
      simp
    | @insert a T ha ih =>
      have : IsFiniteMeasure (∑ σ ∈ T, Measure.pi fun m ↦ jordanPart (s m) (σ m)) := hfin_sum T
      ext E hE
      have h1 : @Measure.toSignedMeasure _ _
          (∑ σ ∈ insert a T, Measure.pi fun m ↦ jordanPart (s m) (σ m)) (hfin_sum (insert a T)) E =
          ((Measure.pi fun m ↦ jordanPart (s m) (a m)).toSignedMeasure +
            @Measure.toSignedMeasure _ _ (∑ σ ∈ T, Measure.pi fun m ↦ jordanPart (s m) (σ m))
              (hfin_sum T)) E := by
        rw [Measure.toSignedMeasure_apply_measurable hE, add_apply,
          Measure.toSignedMeasure_apply_measurable hE,
          Measure.toSignedMeasure_apply_measurable hE,
          Finset.sum_insert ha, measureReal_def, add_apply,
          ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
          measureReal_def, measureReal_def]
      rw [h1, add_apply, ih, Finset.sum_insert ha, add_apply]
  have hsign_dichot (σ : ι → Bool) : signSign σ = 1 ∨ signSign σ = -1 := by
    dsimp [signSign]
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => left; simp
    | @insert m T hm ih =>
      rw [Finset.prod_insert hm]
      rcases ih with h1 | h1 <;> cases σ m <;> simp [h1]
  have hunion : P_set ∪ N_set = Finset.univ := by
    ext σ
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
      P_set, N_set]
    exact hsign_dichot σ
  have hdisj : Disjoint P_set N_set := by
    rw [Finset.disjoint_left]
    intro σ h1 h2
    linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
  have hs_decomp : signedMeasureProd s = μP.toSignedMeasure - μN.toSignedMeasure := by
    change signedMeasureProd s =
      @Measure.toSignedMeasure _ _ μP (hfin_sum P_set) -
      @Measure.toSignedMeasure _ _ μN (hfin_sum N_set)
    rw [htoSM_sum P_set, htoSM_sum N_set, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    have hP : ∑ σ ∈ P_set, (Measure.pi fun m ↦ jordanPart (s m) (σ m)).toSignedMeasure =
        ∑ σ ∈ P_set, signSign σ • (Measure.pi fun m ↦ jordanPart (s m) (σ m)).toSignedMeasure := by
      refine Finset.sum_congr rfl fun σ hσ ↦ ?_
      rw [(Finset.mem_filter.mp hσ).2, one_smul]
    have hN : ∑ σ ∈ N_set, -(Measure.pi fun m ↦ jordanPart (s m) (σ m)).toSignedMeasure =
        ∑ σ ∈ N_set, signSign σ • (Measure.pi fun m ↦ jordanPart (s m) (σ m)).toSignedMeasure := by
      refine Finset.sum_congr rfl fun σ hσ ↦ ?_
      rw [(Finset.mem_filter.mp hσ).2, neg_one_smul]
    rw [hP, hN, ← Finset.sum_union hdisj, hunion, signedMeasureProd]
  have hktens := isBoundedMeasurableKernel_tensorProductKernel hk
  obtain ⟨Ctens, hCtens⟩ := hktens.bounded
  rw [hs_decomp,
    SignedMeasure.kernelQuadForm_toSignedMeasure_sub hktens.measurable hCtens μP μN]
  have hint_right_pi (ν : Measure (∀ m, X m)) [IsFiniteMeasure ν] (x : ∀ m, X m) :
      Integrable (fun x' ↦ tensorProductKernel k x x') ν := by
    refine Integrable.of_bound
      (hktens.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      Ctens ?_
    filter_upwards with x'
    exact hCtens x x'
  have hint_outer_pi (α β : Measure (∀ m, X m)) [IsFiniteMeasure α] [IsFiniteMeasure β] :
      Integrable (fun x ↦ ∫ x', tensorProductKernel k x x' ∂β) α := by
    have hprod : Integrable (Function.uncurry (tensorProductKernel k)) (α.prod β) := by
      refine Integrable.of_bound hktens.measurable.aestronglyMeasurable Ctens ?_
      filter_upwards with p
      exact hCtens p.1 p.2
    exact hprod.integral_prod_left
  have hsum_meas_right (x : ∀ m, X m) (S : Finset (ι → Bool)) :
      (∫ x', tensorProductKernel k x x'
        ∂(∑ σ ∈ S, Measure.pi fun m ↦ jordanPart (s m) (σ m))) =
      ∑ σ ∈ S, ∫ x', tensorProductKernel k x x'
        ∂(Measure.pi fun m ↦ jordanPart (s m) (σ m)) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a T ha ih =>
      have : IsFiniteMeasure (∑ σ ∈ T, Measure.pi fun m ↦ jordanPart (s m) (σ m)) := hfin_sum T
      rw [Finset.sum_insert ha,
        integral_add_measure (hint_right_pi _ x) (hint_right_pi _ x), ih, Finset.sum_insert ha]
  have hsum_meas_double (S₁ S₂ : Finset (ι → Bool)) :
      (∫ x, ∫ x', tensorProductKernel k x x'
        ∂(∑ τ ∈ S₂, Measure.pi fun m ↦ jordanPart (s m) (τ m))
        ∂(∑ σ ∈ S₁, Measure.pi fun m ↦ jordanPart (s m) (σ m))) =
      ∑ σ ∈ S₁, ∑ τ ∈ S₂,
        ∫ x, ∫ x', tensorProductKernel k x x'
          ∂(Measure.pi fun m ↦ jordanPart (s m) (τ m))
          ∂(Measure.pi fun m ↦ jordanPart (s m) (σ m)) := by
    induction S₁ using Finset.induction_on with
    | empty => simp
    | @insert a T ha ih =>
      have : IsFiniteMeasure (∑ σ ∈ T, Measure.pi fun m ↦ jordanPart (s m) (σ m)) := hfin_sum T
      have : IsFiniteMeasure (∑ τ ∈ S₂, Measure.pi fun m ↦ jordanPart (s m) (τ m)) := hfin_sum S₂
      rw [Finset.sum_insert ha,
        integral_add_measure (hint_outer_pi _ _) (hint_outer_pi _ _), ih, Finset.sum_insert ha]
      congr 1
      simp_rw [hsum_meas_right _ S₂]
      exact integral_finsetSum S₂ fun τ _ ↦ hint_outer_pi _ _
  have hpi_double (σ τ : ι → Bool) :
      (∫ x, ∫ x', tensorProductKernel k x x'
        ∂(Measure.pi fun m ↦ jordanPart (s m) (τ m))
        ∂(Measure.pi fun m ↦ jordanPart (s m) (σ m))) =
      ∏ m, ∫ x_m, ∫ x'_m, k m x_m x'_m
        ∂(jordanPart (s m) (τ m)) ∂(jordanPart (s m) (σ m)) := by
    have hinner_eq (x : ∀ m, X m) :
        (∫ x', tensorProductKernel k x x' ∂(Measure.pi fun m ↦ jordanPart (s m) (τ m))) =
        ∏ m, ∫ x'_m, k m (x m) x'_m ∂(jordanPart (s m) (τ m)) := by
      simp_rw [tensorProductKernel_apply]
      exact integral_fintype_prod_eq_prod fun m x'_m ↦ k m (x m) x'_m
    simp_rw [hinner_eq]
    exact integral_fintype_prod_eq_prod fun m x_m ↦
      ∫ x'_m, k m x_m x'_m ∂(jordanPart (s m) (τ m))
  dsimp only [μP, μN]
  rw [hsum_meas_double P_set P_set, hsum_meas_double P_set N_set,
    hsum_meas_double N_set P_set, hsum_meas_double N_set N_set]
  simp_rw [hpi_double]
  have hfull :
      (∑ σ ∈ P_set, ∑ τ ∈ P_set, ∏ m, ∫ x_m, ∫ x'_m, k m x_m x'_m
          ∂(jordanPart (s m) (τ m)) ∂(jordanPart (s m) (σ m))) -
      (∑ σ ∈ P_set, ∑ τ ∈ N_set, ∏ m, ∫ x_m, ∫ x'_m, k m x_m x'_m
          ∂(jordanPart (s m) (τ m)) ∂(jordanPart (s m) (σ m))) -
      (∑ σ ∈ N_set, ∑ τ ∈ P_set, ∏ m, ∫ x_m, ∫ x'_m, k m x_m x'_m
          ∂(jordanPart (s m) (τ m)) ∂(jordanPart (s m) (σ m))) +
      (∑ σ ∈ N_set, ∑ τ ∈ N_set, ∏ m, ∫ x_m, ∫ x'_m, k m x_m x'_m
          ∂(jordanPart (s m) (τ m)) ∂(jordanPart (s m) (σ m))) =
      ∑ σ : ι → Bool, ∑ τ : ι → Bool,
        signSign σ * signSign τ *
          ∏ m, ∫ x_m, ∫ x'_m, k m x_m x'_m
            ∂(jordanPart (s m) (τ m)) ∂(jordanPart (s m) (σ m)) := by
    rw [← hunion, Finset.sum_union hdisj]
    simp_rw [Finset.sum_union hdisj]
    have hPP : ∑ σ ∈ P_set, ∑ τ ∈ P_set,
        signSign σ * signSign τ * ∏ m, ∫ x_m, ∫ x'_m, k m x_m x'_m
          ∂(jordanPart (s m) (τ m)) ∂(jordanPart (s m) (σ m)) =
        ∑ σ ∈ P_set, ∑ τ ∈ P_set, ∏ m, ∫ x_m, ∫ x'_m, k m x_m x'_m
          ∂(jordanPart (s m) (τ m)) ∂(jordanPart (s m) (σ m)) :=
      Finset.sum_congr rfl fun σ hσ ↦ Finset.sum_congr rfl fun τ hτ ↦ by
        rw [(Finset.mem_filter.mp hσ).2, (Finset.mem_filter.mp hτ).2, one_mul, one_mul]
    have hPN : ∑ σ ∈ P_set, ∑ τ ∈ N_set,
        signSign σ * signSign τ * ∏ m, ∫ x_m, ∫ x'_m, k m x_m x'_m
          ∂(jordanPart (s m) (τ m)) ∂(jordanPart (s m) (σ m)) =
        -(∑ σ ∈ P_set, ∑ τ ∈ N_set, ∏ m, ∫ x_m, ∫ x'_m, k m x_m x'_m
          ∂(jordanPart (s m) (τ m)) ∂(jordanPart (s m) (σ m))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun σ hσ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun τ hτ ↦ ?_
      rw [(Finset.mem_filter.mp hσ).2, (Finset.mem_filter.mp hτ).2]; ring
    have hNP : ∑ σ ∈ N_set, ∑ τ ∈ P_set,
        signSign σ * signSign τ * ∏ m, ∫ x_m, ∫ x'_m, k m x_m x'_m
          ∂(jordanPart (s m) (τ m)) ∂(jordanPart (s m) (σ m)) =
        -(∑ σ ∈ N_set, ∑ τ ∈ P_set, ∏ m, ∫ x_m, ∫ x'_m, k m x_m x'_m
          ∂(jordanPart (s m) (τ m)) ∂(jordanPart (s m) (σ m))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun σ hσ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun τ hτ ↦ ?_
      rw [(Finset.mem_filter.mp hσ).2, (Finset.mem_filter.mp hτ).2]; ring
    have hNN : ∑ σ ∈ N_set, ∑ τ ∈ N_set,
        signSign σ * signSign τ * ∏ m, ∫ x_m, ∫ x'_m, k m x_m x'_m
          ∂(jordanPart (s m) (τ m)) ∂(jordanPart (s m) (σ m)) =
        ∑ σ ∈ N_set, ∑ τ ∈ N_set, ∏ m, ∫ x_m, ∫ x'_m, k m x_m x'_m
          ∂(jordanPart (s m) (τ m)) ∂(jordanPart (s m) (σ m)) :=
      Finset.sum_congr rfl fun σ hσ ↦ Finset.sum_congr rfl fun τ hτ ↦ by
        rw [(Finset.mem_filter.mp hσ).2, (Finset.mem_filter.mp hτ).2]; ring
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hPP, hPN, hNP, hNN]
    ring
  rw [hfull]
  simp_rw [signSign, ← Finset.prod_mul_distrib]
  let gTerm : ∀ m, Bool × Bool → ℝ := fun m q ↦
    ((if q.1 then (1 : ℝ) else -1) * if q.2 then (1 : ℝ) else -1) *
      ∫ x_m, ∫ x'_m, k m x_m x'_m ∂(jordanPart (s m) q.2) ∂(jordanPart (s m) q.1)
  have hpair :
      (∑ σ : ι → Bool, ∑ τ : ι → Bool, ∏ m, gTerm m (σ m, τ m)) =
      ∑ p : ι → Bool × Bool, ∏ m, gTerm m (p m) := by
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv
      (Equiv.arrowProdEquivProdArrow ι (fun _ ↦ Bool) (fun _ ↦ Bool)).symm _ _ fun _ ↦ rfl
  change (∑ σ : ι → Bool, ∑ τ : ι → Bool, ∏ m, gTerm m (σ m, τ m)) = _
  rw [hpair, ← Fintype.prod_sum]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  dsimp [gTerm]
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true, jordanPart]
  rw [SignedMeasure.kernelQuadForm_def]
  ring

end Papers.arxiv_1708_08157
