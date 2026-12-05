module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Absos Ali Shaikh, Haradhan Kundu, Musavvir
   Ali, Zafar Ahsan, "Curvature properties of a special type of pure radiation metrics",
   arXiv:1703.10734 (v1), https://arxiv.org/abs/1703.10734. Original paper copyright (c) 2017 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1703_10734.PpWaveSymmetry
public import Papers.arxiv_1703_10734.PureRadiationTypeFluid

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Section 1 & Section 4 Counterexamples on Canonical Carriers

Formalizes explicit counterexamples and exact obstruction proofs for source discrepancies in
Section 1 (L114), Abstract (L59), and Section 4 (L468–483, L503, L514, L516, L518, L536, L549) of
`arXiv:1703.10734v1` on the generalized pp-wave metric `gppWaveMetric` and pure radiation type
metric `gprmMetric`:

* **`main.tex` L114 (`gppWaveMetric` Ricci recurrency claim vs L586 `ppWaveMetric`)**:
  `erratum_L114_gppWave_not_ricciRecurrent` (`h = u x² / 2`, `F = 1 + x²` at `(0, 0, 2, 0)`).
* **`main.tex` L59 & L468–483 (Abstract `$Ein(3)$` and Theorem 4.1(iii) printed `S⁴` RHS)**:
  `gprmS4PrintedRHS` and `erratum_L59_L468_ein3_and_S4_printed` (`constOneZeroBaseFun, a = 1,
  b = 2` at `gprmWitnessPt = (0, 1, 1, 0)`).
* **`main.tex` L503 (`Rank(S - α g) = 0` prose for 2-quasi-Einstein)**:
  `erratum_L503_twoQuasiEinstein_not_einstein` (`ex4_7_baseFun, a = 0, b = -2`).
* **`main.tex` L514 (Theorem 4.3(iii) printed PDE `-f₃² + f₄² + f(f₃₃ + f₄₄) = 0`)**:
  `erratum_L514_printed_pde_not_ricciSimple` (`w = x² / 2`, `f = exp(-x² + y)`, `a = b = 0`).
* **`main.tex` L516 & L518 (Theorem 4.3(v), (vii) printed `b - 2 = 0` instead of `b + 2 = 0`)**:
  `erratum_L516_L518_b_minus_two` (`constOneZeroBaseFun, a = 1, b = 2`).
* **`main.tex` L536 & L549 (Theorem 4.4(ii) sign/slot distinction and L549 prose)**:
  `erratum_L536_L549_fluid_pureRadiation`.

All declarations hold under standard Lean axioms.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold Set TauCeti.Manifold
open TopologicalSpace (Opens)
open TopologicalSpace.Opens
open scoped BigOperators ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_1703_10734

/-! ### 1. Section 1 L114: Generalized pp-Wave Not Ricci Recurrent -/

section ErratumL114

/-- Profile `h(u, r, x, y) = u x² / 2` for the `gppWaveMetric` Ricci-recurrency counterexample. -/
def gppErrH (z : Coord4) : ℝ := z 0 * z 2 ^ 2 / 2

theorem gppErrH_def (z : Coord4) : gppErrH z = z 0 * z 2 ^ 2 / 2 := by rfl

theorem gppErrH_contDiffOn : ContDiffOn ℝ ∞ gppErrH halfSpace4 :=
  (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 0).contDiff.mul
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 2).contDiff.pow 2)).div_const 2).contDiffOn

theorem gppErrH_indep_r (z₁ z₂ : Coord4) (h0 : z₁ 0 = z₂ 0) (h2 : z₁ 2 = z₂ 2)
    (_ : z₁ 3 = z₂ 3) : gppErrH z₁ = gppErrH z₂ := by simp [gppErrH, h0, h2]

/-- Profile `F(x, y) = 1 + x² > 0` for the `gppWaveMetric` Ricci-recurrency counterexample. -/
def gppErrF (z : Coord4) : ℝ := 1 + z 2 ^ 2

theorem gppErrF_def (z : Coord4) : gppErrF z = 1 + z 2 ^ 2 := by rfl

theorem gppErrF_contDiffOn : ContDiffOn ℝ ∞ gppErrF halfSpace4 :=
  (contDiff_const.add ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 2).contDiff.pow 2)).contDiffOn

theorem gppErrF_indep_ur (z₁ z₂ : Coord4) (h2 : z₁ 2 = z₂ 2) (_ : z₁ 3 = z₂ 3) :
    gppErrF z₁ = gppErrF z₂ := by simp [gppErrF, h2]

theorem gppErrF_pos (z : Coord4) : 0 < gppErrF z := by
  simp only [gppErrF]; positivity

theorem gppErrF_ne_zero (z : Coord4) (_ : z ∈ halfSpace4) : gppErrF z ≠ 0 :=
  ne_of_gt (gppErrF_pos z)

/-- Base functions `w = -2 h / x`, `f = -(1 + x²) / 2` for
`erratum_L114_gppWave_not_ricciRecurrent`. -/
def gppErrBaseFun : PrmBaseFun :=
  gppWaveBaseFun gppErrH gppErrF gppErrH_contDiffOn gppErrF_contDiffOn
    gppErrH_indep_r gppErrF_indep_ur gppErrF_ne_zero

theorem gppErrBaseFun_w_eq {z : Coord4} (hz : z ∈ halfSpace4) :
    gppErrBaseFun.w z = -(z 0 * z 2) := by
  have hx0 : z 2 ≠ 0 := ne_of_gt (mem_halfSpace4_iff.mp hz)
  simp only [gppErrBaseFun, gppWaveBaseFun_w, gppErrH_def]
  field_simp [hx0]

theorem gppErrBaseFun_f_eq (z : Coord4) :
    gppErrBaseFun.f z = -(1 / 2 : ℝ) * (1 + z 2 ^ 2) := by
  simp only [gppErrBaseFun, gppWaveBaseFun_f, gppErrF_def]

private theorem gppErr_pd_w {z : Coord4} (hz : z ∈ halfSpace4) (k : Fin 4) :
    partialDeriv k gppErrBaseFun.w z =
      -((if k = 0 then (1 : ℝ) else 0) * z 2 + z 0 * (if k = 2 then (1 : ℝ) else 0)) := by
  rw [partialDeriv_congr_on hz (differentiableAt_w gppErrBaseFun hz)
    (fun y hy ↦ gppErrBaseFun_w_eq hy) k,
    partialDeriv_neg ((differentiableAt_proj 0 z).fun_mul (differentiableAt_proj 2 z)) k,
    partialDeriv_mul (differentiableAt_proj 0 z) (differentiableAt_proj 2 z) k,
    partialDeriv_proj k 0 z, partialDeriv_proj k 2 z]

private theorem gppErr_pdd_w_22 {z : Coord4} (hz : z ∈ halfSpace4) :
    partialDeriv 2 (partialDeriv 2 gppErrBaseFun.w) z = 0 := by
  have heq : ∀ y ∈ halfSpace4, partialDeriv 2 gppErrBaseFun.w y = -y 0 := fun y hy ↦ by
    rw [gppErr_pd_w hy 2]; simp
  rw [partialDeriv_congr_on hz (differentiableAt_dw gppErrBaseFun 2 hz) heq 2,
    partialDeriv_neg (differentiableAt_proj 0 z) 2, partialDeriv_proj]
  simp

private theorem gppErr_pdd_w_33 {z : Coord4} (hz : z ∈ halfSpace4) :
    partialDeriv 3 (partialDeriv 3 gppErrBaseFun.w) z = 0 := by
  have heq : ∀ y ∈ halfSpace4, partialDeriv 3 gppErrBaseFun.w y = 0 := fun y hy ↦ by
    rw [gppErr_pd_w hy 3]; simp
  rw [partialDeriv_congr_on hz (differentiableAt_dw gppErrBaseFun 3 hz) heq 3, partialDeriv_const]

private theorem gppErr_pd_f (z : Coord4) (k : Fin 4) :
    partialDeriv k gppErrBaseFun.f z = if k = 2 then -z 2 else 0 := by
  have heq : gppErrBaseFun.f = fun y : Coord4 ↦ -(1 / 2 : ℝ) * (1 + y 2 ^ 2) :=
    funext gppErrBaseFun_f_eq
  rw [heq, partialDeriv_const_mul ((differentiableAt_const (1 : ℝ)).fun_add
      (differentiableAt_pow_proj 2 2 z)),
    partialDeriv_add (differentiableAt_const (1 : ℝ)) (differentiableAt_pow_proj 2 2 z),
    partialDeriv_const, partialDeriv_pow_two (differentiableAt_proj 2 z), partialDeriv_proj]
  split_ifs <;> ring

private theorem gppErr_pdd_f_22 (z : Coord4) :
    partialDeriv 2 (partialDeriv 2 gppErrBaseFun.f) z = -1 := by
  have heq : partialDeriv 2 gppErrBaseFun.f = fun y : Coord4 ↦ -y 2 := funext fun y ↦ by
    rw [gppErr_pd_f y 2]; simp
  rw [heq, partialDeriv_neg (differentiableAt_proj 2 z) 2, partialDeriv_proj]; simp

private theorem gppErr_pdd_f_33 (z : Coord4) :
    partialDeriv 3 (partialDeriv 3 gppErrBaseFun.f) z = 0 := by
  have heq : partialDeriv 3 gppErrBaseFun.f = fun _ : Coord4 ↦ (0 : ℝ) := funext fun y ↦ by
    rw [gppErr_pd_f y 3]; simp
  rw [heq, partialDeriv_const]

private def gppErrRicciFormula (y : Coord4) (i j : Fin 4) : ℝ :=
  match i, j with
  | 0, 0 => 2 * y 0 / (1 + y 2 ^ 2)
  | 2, 2 | 3, 3 => (1 - y 2 ^ 2) / (1 + y 2 ^ 2) ^ 2
  | _, _ => 0

private theorem gppErr_ricciCoord_eq {y : Coord4} (hy : y ∈ halfSpace4) (i j : Fin 4) :
    gprmRicciCoord gppErrBaseFun 0 0 y i j = gppErrRicciFormula y i j := by
  have hx0 : y 2 ≠ 0 := ne_of_gt (mem_halfSpace4_iff.mp hy)
  have h1x : 1 + y 2 ^ 2 ≠ 0 := by positivity
  have hw2 : partialDeriv 2 gppErrBaseFun.w y = -y 0 := by rw [gppErr_pd_w hy 2]; simp
  have hw22 : partialDeriv 2 (partialDeriv 2 gppErrBaseFun.w) y = 0 := gppErr_pdd_w_22 hy
  have hw33 : partialDeriv 3 (partialDeriv 3 gppErrBaseFun.w) y = 0 := gppErr_pdd_w_33 hy
  have hf2 : partialDeriv 2 gppErrBaseFun.f y = -y 2 := by rw [gppErr_pd_f y 2]; simp
  have hf3 : partialDeriv 3 gppErrBaseFun.f y = 0 := by rw [gppErr_pd_f y 3]; simp
  have hf22 : partialDeriv 2 (partialDeriv 2 gppErrBaseFun.f) y = -1 := gppErr_pdd_f_22 y
  have hf33 : partialDeriv 3 (partialDeriv 3 gppErrBaseFun.f) y = 0 := gppErr_pdd_f_33 y
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, gprmRicciCoord_def, gprmS00_def,
      gprmS01_def, gprmS02_def, gprmS22_def, gprmS23_def, gprmS33_def, gppErrRicciFormula,
      gppErrBaseFun_f_eq, hw2, hw22, hw33, hf2, hf3, hf22, hf33] <;>
    (field_simp [hx0, h1x]; ring)

private theorem gppErrRicciFormula_diff (z : Coord4) (i j : Fin 4) :
    DifferentiableAt ℝ (fun y ↦ gppErrRicciFormula y i j) z := by
  have hden1 : 1 + z 2 ^ 2 ≠ 0 := by positivity
  have hden2 : (1 + z 2 ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hden1
  have hd1 : DifferentiableAt ℝ (fun y : Coord4 ↦ 1 + y 2 ^ 2) z :=
    (differentiableAt_const (1 : ℝ)).add (differentiableAt_pow_proj 2 2 z)
  fin_cases i <;> fin_cases j <;> simp only [gppErrRicciFormula]
  · exact differentiableAt_div ((differentiableAt_proj 0 z).const_mul 2) hd1 hden1
  all_goals try exact differentiableAt_const (0 : ℝ)
  all_goals
    exact differentiableAt_div ((differentiableAt_const (1 : ℝ)).sub
      (differentiableAt_pow_proj 2 2 z)) (hd1.pow 2) hden2

/-- Source discrepancy note (`main.tex` L114 vs Section 4 Dissimilarity 2 at L586): for
`h(u, r, x, y) = u x² / 2` and `F(x, y) = 1 + x² > 0`, the generalized pp-wave metric
`gppWaveMetric` is Lorentzian (under negation) and has `S(z₀) ≠ 0` at `z₀ = (0, 0, 2, 0)`, yet
`(∇_{e₀} S)(e₀, e₀)(z₀) = 2/5 ≠ 0` while `S(z₀)(e₀, e₀) = 0`, so `gppWaveMetric` is not Ricci
recurrent (whereas `ppWaveMetric` with `h` is unconditionally Ricci recurrent). -/
theorem erratum_L114_gppWave_not_ricciRecurrent :
    let g_gpp := gppWaveMetric gppErrH gppErrF gppErrH_contDiffOn gppErrF_contDiffOn
      gppErrH_indep_r gppErrF_indep_ur gppErrF_ne_zero
    let g_pp := ppWaveMetric gppErrH gppErrH_contDiffOn gppErrH_indep_r
    let z₀ : halfSpace4 := ⟨2 • coordVec 2, by simp [mem_halfSpace4_iff, coordVec_apply]⟩
    IsLorentzianMetric 3 (negNondegenerateMetric g_gpp) ∧
    ricciTensor02 g_gpp z₀ (coordField4 2 z₀) (coordField4 2 z₀) = -(3 / 25 : ℝ) ∧
    ricciTensor02 g_gpp z₀ ≠ 0 ∧
    covDeriv02 g_gpp (ricciTensor02 g_gpp) z₀
      (coordField4 0 z₀) (coordField4 0 z₀) (coordField4 0 z₀) = 2 / 5 ∧
    ¬ IsRicciRecurrent g_gpp ∧
    IsRicciRecurrent g_pp := by
  dsimp only
  let g_gpp := gppWaveMetric gppErrH gppErrF gppErrH_contDiffOn gppErrF_contDiffOn
    gppErrH_indep_r gppErrF_indep_ur gppErrF_ne_zero
  let g_pp := ppWaveMetric gppErrH gppErrH_contDiffOn gppErrH_indep_r
  let z₀ : halfSpace4 := ⟨2 • coordVec 2, by simp [mem_halfSpace4_iff, coordVec_apply]⟩
  have hg_eq : g_gpp = gprmMetric gppErrBaseFun 0 0 :=
    gppWaveMetric_def gppErrH gppErrF gppErrH_contDiffOn gppErrF_contDiffOn
      gppErrH_indep_r gppErrF_indep_ur gppErrF_ne_zero
  have hlor : IsLorentzianMetric 3 (negNondegenerateMetric g_gpp) := by
    rw [hg_eq]
    exact isLorentzianMetric_neg_gprmMetric_of_neg gppErrBaseFun 0 0 fun z ↦ by
      have hF := gppErrF_pos z.1
      rw [gppErrF_def] at hF
      rw [gppErrBaseFun_f_eq]; linarith
  have hz0_0 : z₀.1 0 = 0 := by simp [z₀, coordVec_apply]
  have hz0_2 : z₀.1 2 = 2 := by simp [z₀, coordVec_apply]
  have hS22 : ricciTensor02 g_gpp z₀ (coordField4 2 z₀) (coordField4 2 z₀) = -(3 / 25 : ℝ) := by
    rw [hg_eq, ricciTensor02_gprmMetric_eq, gppErr_ricciCoord_eq z₀.2]
    simp [gppErrRicciFormula, hz0_2]; norm_num
  have hS_ne : ricciTensor02 g_gpp z₀ ≠ 0 := fun h0 ↦ by
    have hv := congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe h0)
      (coordField4 2 z₀))) (coordField4 2 z₀)
    rw [hS22] at hv; norm_num at hv
  have hdiff : ∀ i j : Fin 4, DifferentiableAt ℝ (fun y ↦ gprmRicciCoord gppErrBaseFun 0 0 y i j)
      z₀.1 := fun i j ↦
    (gppErrRicciFormula_diff z₀.1 i j).congr_of_eventuallyEq
      (Filter.eventually_of_mem (halfSpace4.isOpen.mem_nhds z₀.2) fun y hy ↦
        gppErr_ricciCoord_eq hy i j)
  have hSk0 : ∀ k : Fin 4, gprmRicciCoord gppErrBaseFun 0 0 z₀.1 k 0 = 0 := fun k ↦ by
    rw [gppErr_ricciCoord_eq z₀.2]
    fin_cases k <;> simp [gppErrRicciFormula, hz0_0]
  have hS0k : ∀ k : Fin 4, gprmRicciCoord gppErrBaseFun 0 0 z₀.1 0 k = 0 := fun k ↦ by
    rw [gppErr_ricciCoord_eq z₀.2]
    fin_cases k <;> simp [gppErrRicciFormula, hz0_0]
  have hpd00 : partialDeriv 0 (fun y ↦ gprmRicciCoord gppErrBaseFun 0 0 y 0 0) z₀.1 = 2 / 5 := by
    have hev : ∀ y ∈ halfSpace4, gprmRicciCoord gppErrBaseFun 0 0 y 0 0 =
        2 * y 0 / (1 + y 2 ^ 2) := fun y hy ↦ by
      rw [gppErr_ricciCoord_eq hy]; rfl
    have hden : 1 + z₀.1 2 ^ 2 ≠ 0 := by positivity
    have hd1 : DifferentiableAt ℝ (fun y : Coord4 ↦ 1 + y 2 ^ 2) z₀.1 :=
      (differentiableAt_const (1 : ℝ)).add (differentiableAt_pow_proj 2 2 z₀.1)
    rw [partialDeriv_congr_on z₀.2 (hdiff 0 0) hev 0,
      partialDeriv_div ((differentiableAt_proj 0 z₀.1).const_mul 2) hd1 hden 0,
      partialDeriv_const_mul (differentiableAt_proj 0 z₀.1) 2 0,
      partialDeriv_add (differentiableAt_const (1 : ℝ)) (differentiableAt_pow_proj 2 2 z₀.1) 0,
      partialDeriv_const, partialDeriv_pow_two (differentiableAt_proj 2 z₀.1) 0,
      partialDeriv_proj, partialDeriv_proj]
    simp [hz0_0, hz0_2]; norm_num
  have hnab : covDeriv02 g_gpp (ricciTensor02 g_gpp) z₀
      (coordField4 0 z₀) (coordField4 0 z₀) (coordField4 0 z₀) = 2 / 5 := by
    rw [hg_eq, covDeriv02_gprm_coordField4 gppErrBaseFun 0 0
        (ricciTensor02 (gprmMetric gppErrBaseFun 0 0)) (gprmRicciCoord gppErrBaseFun 0 0)
        (fun y i j ↦ ricciTensor02_gprmMetric_eq _ 0 0 y i j) hdiff 0 0 0, hpd00]
    have hsum1 : ∑ k : Fin 4, gprmChristoffelCoeff gppErrBaseFun 0 0 z₀.1 k 0 0 *
        gprmRicciCoord gppErrBaseFun 0 0 z₀.1 k 0 = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [hSk0 k, mul_zero]
    have hsum2 : ∑ k : Fin 4, gprmChristoffelCoeff gppErrBaseFun 0 0 z₀.1 k 0 0 *
        gprmRicciCoord gppErrBaseFun 0 0 z₀.1 0 k = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [hS0k k, mul_zero]
    rw [hsum1, hsum2]; norm_num
  have hnot : ¬ IsRicciRecurrent g_gpp := by
    rw [isRicciRecurrent_iff]
    rintro ⟨π₀, hπ⟩
    have h00 := hπ z₀ hS_ne (coordField4 0 z₀) (coordField4 0 z₀) (coordField4 0 z₀)
    have hS00 : ricciTensor02 g_gpp z₀ (coordField4 0 z₀) (coordField4 0 z₀) = 0 := by
      rw [hg_eq, ricciTensor02_gprmMetric_eq, hSk0 0]
    rw [hnab, hS00, mul_zero] at h00
    norm_num at h00
  exact ⟨hlor, hS22, hS_ne, hnab, hnot, isRicciRecurrent_ppWaveMetric gppErrH gppErrH_contDiffOn
    gppErrH_indep_r⟩

end ErratumL114

/-! ### 2. Abstract L59 & Theorem 4.1(iii) L468–483: `¬ IsEin3` and Printed `S⁴` RHS -/

section ErratumL59_L468

/-- Literal right-hand side of the printed `S⁴ = ...` expansion in `main.tex` lines 468–483
(`arXiv:1703.10734v1`), which carries opposite overall signs to the exact `Ein(4)` relation. -/
def gprmS4PrintedRHS (P : PrmBaseFun) (a b : ℝ) (z : halfSpace4) :
    LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, Coord4) z) :=
  let x := z.1 2
  let f := P.f z.1
  let f3 := partialDeriv 2 P.f z.1
  let f4 := partialDeriv 3 P.f z.1
  let f33 := partialDeriv 2 (partialDeriv 2 P.f) z.1
  let f44 := partialDeriv 3 (partialDeriv 3 P.f) z.1
  let fsq := f3 ^ 2 + f4 ^ 2
  let lap := f33 + f44
  let q := -2 * a * f + b ^ 2 + b
  let k0 := (q ^ 2 / (16 * f ^ 8 * x ^ 7)) *
    (b * (b + 2) * f ^ 3 * (lap * x - b * f3) +
      f ^ 2 * x * (lap ^ 2 * x ^ 2 - 2 * b * (b + 1) * fsq) -
      2 * fsq * lap * f * x ^ 3 + fsq ^ 2 * x ^ 3)
  let k1 := -(q / (8 * f ^ 7 * x ^ 6)) *
    (f ^ 4 * (b ^ 2 * (b + 1) * (b + 2) - 4 * a * lap * x ^ 2) +
      2 * f ^ 3 * x * (x * (2 * a * f4 ^ 2 + b * (2 * b + 3) * lap) + 2 * a * f3 ^ 2 * x -
        (b + 2) * b ^ 2 * f3) -
      2 * a * b * (b + 2) * f ^ 5 +
      2 * f ^ 2 * x ^ 2 * (lap ^ 2 * x ^ 2 - 3 * b * (b + 1) * fsq) -
      4 * fsq * lap * f * x ^ 4 + 2 * fsq ^ 2 * x ^ 4)
  let k2 := (1 / (4 * f ^ 6 * x ^ 4)) *
    (4 * a ^ 2 * f ^ 6 + f ^ 4 * (b ^ 2 * (b + 1) * (3 * b + 5) - 8 * a * lap * x ^ 2) +
      f ^ 3 * x * (x * (8 * a * f4 ^ 2 + b * (5 * b + 6) * lap) + 8 * a * f3 ^ 2 * x -
        (b + 2) * b ^ 2 * f3) -
      4 * a * b * (2 * b + 3) * f ^ 5 +
      f ^ 2 * x ^ 2 * (lap ^ 2 * x ^ 2 - 6 * b * (b + 1) * fsq) -
      2 * fsq * lap * f * x ^ 4 + fsq ^ 2 * x ^ 4)
  let k3 := (1 / (2 * f ^ 3 * x ^ 2)) *
    (f ^ 2 * (4 * a * f - b * (3 * b + 4)) + 2 * (fsq - f * lap) * x ^ 2)
  k0 • (gprmMetric P a b z).toBilinForm + k1 • ricciTensor02 (gprmMetric P a b) z +
    k2 • tensorLevel (gprmMetric P a b) z (ricciTensor02 (gprmMetric P a b) z) 2 +
    k3 • tensorLevel (gprmMetric P a b) z (ricciTensor02 (gprmMetric P a b) z) 3

theorem gprmS4PrintedRHS_def (P : PrmBaseFun) (a b : ℝ) (z : halfSpace4) :
    gprmS4PrintedRHS P a b z =
      let x := z.1 2; let f := P.f z.1
      let f3 := partialDeriv 2 P.f z.1; let f4 := partialDeriv 3 P.f z.1
      let f33 := partialDeriv 2 (partialDeriv 2 P.f) z.1
      let f44 := partialDeriv 3 (partialDeriv 3 P.f) z.1
      let fsq := f3 ^ 2 + f4 ^ 2; let lap := f33 + f44; let q := -2 * a * f + b ^ 2 + b
      let k0 := (q ^ 2 / (16 * f ^ 8 * x ^ 7)) *
        (b * (b + 2) * f ^ 3 * (lap * x - b * f3) +
          f ^ 2 * x * (lap ^ 2 * x ^ 2 - 2 * b * (b + 1) * fsq) -
          2 * fsq * lap * f * x ^ 3 + fsq ^ 2 * x ^ 3)
      let k1 := -(q / (8 * f ^ 7 * x ^ 6)) *
        (f ^ 4 * (b ^ 2 * (b + 1) * (b + 2) - 4 * a * lap * x ^ 2) +
          2 * f ^ 3 * x * (x * (2 * a * f4 ^ 2 + b * (2 * b + 3) * lap) +
            2 * a * f3 ^ 2 * x - (b + 2) * b ^ 2 * f3) -
          2 * a * b * (b + 2) * f ^ 5 +
          2 * f ^ 2 * x ^ 2 * (lap ^ 2 * x ^ 2 - 3 * b * (b + 1) * fsq) -
          4 * fsq * lap * f * x ^ 4 + 2 * fsq ^ 2 * x ^ 4)
      let k2 := (1 / (4 * f ^ 6 * x ^ 4)) *
        (4 * a ^ 2 * f ^ 6 + f ^ 4 * (b ^ 2 * (b + 1) * (3 * b + 5) - 8 * a * lap * x ^ 2) +
          f ^ 3 * x * (x * (8 * a * f4 ^ 2 + b * (5 * b + 6) * lap) + 8 * a * f3 ^ 2 * x -
            (b + 2) * b ^ 2 * f3) -
          4 * a * b * (2 * b + 3) * f ^ 5 +
          f ^ 2 * x ^ 2 * (lap ^ 2 * x ^ 2 - 6 * b * (b + 1) * fsq) -
          2 * fsq * lap * f * x ^ 4 + fsq ^ 2 * x ^ 4)
      let k3 := (1 / (2 * f ^ 3 * x ^ 2)) *
        (f ^ 2 * (4 * a * f - b * (3 * b + 4)) + 2 * (fsq - f * lap) * x ^ 2)
      k0 • (gprmMetric P a b z).toBilinForm + k1 • ricciTensor02 (gprmMetric P a b) z +
        k2 • tensorLevel (gprmMetric P a b) z (ricciTensor02 (gprmMetric P a b) z) 2 +
        k3 • tensorLevel (gprmMetric P a b) z (ricciTensor02 (gprmMetric P a b) z) 3 := by rfl

private theorem tensorLevel_gprm_pow (P : PrmBaseFun) (a b : ℝ) (z : halfSpace4) (k : ℕ)
    (u v : TangentSpace 𝓘(ℝ, Coord4) z) :
    tensorLevel (gprmMetric P a b) z (ricciTensor02 (gprmMetric P a b) z) k u v =
      gprmMetric P a b z ((ricciEndo (gprmMetric P a b) z ^ k) u) v := by
  cases k with
  | zero => simp
  | succ m =>
    rw [pow_succ', mul_apply_eq_comp, apply_ricciEndo_apply, tensorLevel_succ,
      LinearMap.BilinForm.compLeft_apply, metricEndo_ricciTensor02]

private theorem witness_z1 : gprmWitnessPt.1 1 = 1 := by
  rw [congrArg Subtype.val gprmWitnessPt_def]; simp [coordVec_apply]

private theorem witness_z2 : gprmWitnessPt.1 2 = 1 := by
  rw [congrArg Subtype.val gprmWitnessPt_def]; simp [coordVec_apply]

private theorem witness_f : constOneZeroBaseFun.f gprmWitnessPt.1 = 1 :=
  congrFun constOneZeroBaseFun_f gprmWitnessPt.1

private theorem witness_w : constOneZeroBaseFun.w gprmWitnessPt.1 = 0 :=
  congrFun constOneZeroBaseFun_w gprmWitnessPt.1

private theorem witness_df (k : Fin 4) :
    partialDeriv k constOneZeroBaseFun.f gprmWitnessPt.1 = 0 :=
  partialDeriv_f_eq_zero_of_const constOneZeroBaseFun 1
    (fun y _ ↦ congrFun constOneZeroBaseFun_f y) k gprmWitnessPt.2

private theorem witness_ddf (k l : Fin 4) :
    partialDeriv k (partialDeriv l constOneZeroBaseFun.f) gprmWitnessPt.1 = 0 :=
  partialDeriv_ddf_eq_zero_of_const constOneZeroBaseFun 1
    (fun y _ ↦ congrFun constOneZeroBaseFun_f y) k l gprmWitnessPt.2

private theorem witness_dw (k : Fin 4) :
    partialDeriv k constOneZeroBaseFun.w gprmWitnessPt.1 = 0 := by
  rw [constOneZeroBaseFun_w]; exact partialDeriv_const k 0 gprmWitnessPt.1

private theorem witness_ddw (k l : Fin 4) :
    partialDeriv k (partialDeriv l constOneZeroBaseFun.w) gprmWitnessPt.1 = 0 := by
  have hp : partialDeriv l constOneZeroBaseFun.w = fun _ ↦ 0 := funext fun y ↦ by
    rw [constOneZeroBaseFun_w]; exact partialDeriv_const l 0 y
  rw [hp]; exact partialDeriv_const k 0 gprmWitnessPt.1

private theorem witness_S0 :
    ricciEndo (gprmMetric constOneZeroBaseFun 1 2) gprmWitnessPt (coordField4 0 gprmWitnessPt) =
      (2 : ℝ) • coordField4 0 gprmWitnessPt + (6 : ℝ) • coordField4 1 gprmWitnessPt +
        (4 : ℝ) • coordField4 2 gprmWitnessPt := by
  have h := ricciEndo_gprm_coordField4 constOneZeroBaseFun 1 2 gprmWitnessPt 0
  simp only [gprmS00_def, gprmS01_def, gprmS02_def, witness_f, witness_w, witness_dw,
    witness_ddw, witness_z1, witness_z2] at h
  convert h using 1; norm_num

private theorem witness_S1 :
    ricciEndo (gprmMetric constOneZeroBaseFun 1 2) gprmWitnessPt (coordField4 1 gprmWitnessPt) =
      (2 : ℝ) • coordField4 1 gprmWitnessPt := by
  have h := ricciEndo_gprm_coordField4 constOneZeroBaseFun 1 2 gprmWitnessPt 1
  simp only [gprmS01_def, witness_f, witness_z2] at h
  convert h using 1; norm_num

private theorem witness_S2 :
    ricciEndo (gprmMetric constOneZeroBaseFun 1 2) gprmWitnessPt (coordField4 2 gprmWitnessPt) =
      (4 : ℝ) • coordField4 2 gprmWitnessPt := by
  have h := ricciEndo_gprm_coordField4 constOneZeroBaseFun 1 2 gprmWitnessPt 2
  simp only [gprmS02_def, gprmS22_def, gprmS23_def, witness_f, witness_df, witness_ddf,
    witness_z1, witness_z2] at h
  convert h using 1; norm_num

private theorem witness_S3 :
    ricciEndo (gprmMetric constOneZeroBaseFun 1 2) gprmWitnessPt (coordField4 3 gprmWitnessPt) =
      0 := by
  have h := ricciEndo_gprm_coordField4 constOneZeroBaseFun 1 2 gprmWitnessPt 3
  simp only [gprmS23_def, gprmS33_def, witness_f, witness_df, witness_ddf,
    witness_z1, witness_z2] at h
  convert h using 1; norm_num

private theorem witness_S2_pow (k : ℕ) :
    (ricciEndo (gprmMetric constOneZeroBaseFun 1 2) gprmWitnessPt ^ k)
        (coordField4 2 gprmWitnessPt) =
      ((4 : ℝ) ^ k) • coordField4 2 gprmWitnessPt := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, witness_S2, smul_smul]; congr 1

private theorem witness_g_val (i j : Fin 4) :
    gprmMetric constOneZeroBaseFun 1 2 gprmWitnessPt
        (coordField4 i gprmWitnessPt) (coordField4 j gprmWitnessPt) =
      match i, j with
      | 0, 0 | 0, 1 | 1, 0 | 2, 2 | 3, 3 => 1
      | 0, 2 | 2, 0 => 2
      | _, _ => 0 := by
  rw [gprmMetric_coordField4, gprmBilin_coordVec_eq]
  fin_cases i <;> fin_cases j <;>
    simp [witness_f, witness_w, witness_z1, witness_z2]

private theorem witness_not_isEin3 :
    ¬ IsEin3 (gprmMetric constOneZeroBaseFun 1 2) := by
  have hS0_2 :
      (ricciEndo (gprmMetric constOneZeroBaseFun 1 2) gprmWitnessPt ^ 2)
          (coordField4 0 gprmWitnessPt) =
        (4 : ℝ) • coordField4 0 gprmWitnessPt + (24 : ℝ) • coordField4 1 gprmWitnessPt +
          (24 : ℝ) • coordField4 2 gprmWitnessPt := by
    rw [sq, mul_apply_eq_comp, witness_S0, map_add, map_add, map_smul, map_smul, map_smul,
      witness_S0, witness_S1, witness_S2]
    simp only [smul_add, smul_smul]; norm_num; module
  have hS0_3 :
      (ricciEndo (gprmMetric constOneZeroBaseFun 1 2) gprmWitnessPt ^ 3)
          (coordField4 0 gprmWitnessPt) =
        (8 : ℝ) • coordField4 0 gprmWitnessPt + (72 : ℝ) • coordField4 1 gprmWitnessPt +
          (112 : ℝ) • coordField4 2 gprmWitnessPt := by
    rw [pow_succ', mul_apply_eq_comp, hS0_2, map_add, map_add, map_smul, map_smul, map_smul,
      witness_S0, witness_S1, witness_S2]
    simp only [smul_add, smul_smul]; norm_num; module
  have hS1_2 :
      (ricciEndo (gprmMetric constOneZeroBaseFun 1 2) gprmWitnessPt ^ 2)
          (coordField4 1 gprmWitnessPt) =
        (4 : ℝ) • coordField4 1 gprmWitnessPt := by
    rw [sq, mul_apply_eq_comp, witness_S1, map_smul, witness_S1, smul_smul]; norm_num
  have hS1_3 :
      (ricciEndo (gprmMetric constOneZeroBaseFun 1 2) gprmWitnessPt ^ 3)
          (coordField4 1 gprmWitnessPt) =
        (8 : ℝ) • coordField4 1 gprmWitnessPt := by
    rw [pow_succ', mul_apply_eq_comp, hS1_2, map_smul, witness_S1, smul_smul]; norm_num
  have hS3_2 :
      (ricciEndo (gprmMetric constOneZeroBaseFun 1 2) gprmWitnessPt ^ 2)
          (coordField4 3 gprmWitnessPt) = 0 := by
    rw [sq, mul_apply_eq_comp, witness_S3, map_zero]
  have hS3_3 :
      (ricciEndo (gprmMetric constOneZeroBaseFun 1 2) gprmWitnessPt ^ 3)
          (coordField4 3 gprmWitnessPt) = 0 := by
    rw [pow_succ', mul_apply_eq_comp, hS3_2, map_zero]
  rw [isEin3_iff]
  rintro ⟨c₃, c₄, c₅, hc⟩
  have eval_eq : ∀ i j : Fin 4,
      gprmMetric constOneZeroBaseFun 1 2 gprmWitnessPt
          ((ricciEndo (gprmMetric constOneZeroBaseFun 1 2) gprmWitnessPt ^ 3)
            (coordField4 i gprmWitnessPt)) (coordField4 j gprmWitnessPt) +
        c₃ gprmWitnessPt * gprmMetric constOneZeroBaseFun 1 2 gprmWitnessPt
          ((ricciEndo (gprmMetric constOneZeroBaseFun 1 2) gprmWitnessPt ^ 2)
            (coordField4 i gprmWitnessPt)) (coordField4 j gprmWitnessPt) +
        c₄ gprmWitnessPt * gprmMetric constOneZeroBaseFun 1 2 gprmWitnessPt
          (ricciEndo (gprmMetric constOneZeroBaseFun 1 2) gprmWitnessPt
            (coordField4 i gprmWitnessPt)) (coordField4 j gprmWitnessPt) +
        c₅ gprmWitnessPt * gprmMetric constOneZeroBaseFun 1 2 gprmWitnessPt
          (coordField4 i gprmWitnessPt) (coordField4 j gprmWitnessPt) = 0 := fun i j ↦ by
    have h := congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe (hc gprmWitnessPt))
      (coordField4 i gprmWitnessPt))) (coordField4 j gprmWitnessPt)
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      ContinuousLinearMap.toBilinForm_apply, LinearMap.zero_apply] at h
    rw [tensorLevel_gprm_pow, tensorLevel_gprm_pow, ← apply_ricciEndo_apply] at h
    exact h
  have e33 := eval_eq 3 3
  simp only [hS3_3, hS3_2, witness_S3, map_zero, zero_apply, witness_g_val 3 3] at e33
  have e10 := eval_eq 1 0
  simp only [hS1_3, hS1_2, witness_S1, map_smul, smul_apply, smul_eq_mul, witness_g_val 1 0] at e10
  have e22 := eval_eq 2 2
  simp only [witness_S2_pow 3, witness_S2_pow 2, witness_S2, map_smul, smul_apply, smul_eq_mul,
    witness_g_val 2 2] at e22
  have e00 := eval_eq 0 0
  simp only [hS0_3, hS0_2, witness_S0, map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
    witness_g_val 0 0, witness_g_val 1 0, witness_g_val 2 0] at e00
  norm_num at e22 e00
  linarith

private theorem witness_S4_printed_val :
    gprmS4PrintedRHS constOneZeroBaseFun 1 2 gprmWitnessPt
      (coordField4 2 gprmWitnessPt) (coordField4 2 gprmWitnessPt) = -256 := by
  let g := gprmMetric constOneZeroBaseFun 1 2
  let z := gprmWitnessPt
  have hT1 : ricciTensor02 g z (coordField4 2 z) (coordField4 2 z) = 4 := by
    rw [← apply_ricciEndo_apply, witness_S2, map_smul, smul_apply, smul_eq_mul, witness_g_val 2 2]
    norm_num
  have hT2 : tensorLevel g z (ricciTensor02 g z) 2 (coordField4 2 z) (coordField4 2 z) = 16 := by
    rw [tensorLevel_gprm_pow, witness_S2_pow 2, map_smul, smul_apply, smul_eq_mul,
      witness_g_val 2 2]
    norm_num
  have hT3 : tensorLevel g z (ricciTensor02 g z) 3 (coordField4 2 z) (coordField4 2 z) = 64 := by
    rw [tensorLevel_gprm_pow, witness_S2_pow 3, map_smul, smul_apply, smul_eq_mul,
      witness_g_val 2 2]
    norm_num
  simp only [gprmS4PrintedRHS_def, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    ContinuousLinearMap.toBilinForm_apply]
  change _ * g z (coordField4 2 z) (coordField4 2 z) +
      _ * ricciTensor02 g z (coordField4 2 z) (coordField4 2 z) +
      _ * tensorLevel g z (ricciTensor02 g z) 2 (coordField4 2 z) (coordField4 2 z) +
      _ * tensorLevel g z (ricciTensor02 g z) 3 (coordField4 2 z) (coordField4 2 z) = -256
  rw [witness_g_val 2 2, hT1, hT2, hT3]
  simp only [witness_f, witness_df, witness_ddf, witness_z2]
  norm_num

/-- Source discrepancy note (`main.tex` L59, Abstract `$Ein(3)$`, and L468–483, Theorem 4.1(iii)
printed `S⁴`): on `gprmMetric constOneZeroBaseFun 1 2` (`w ≡ 0, f ≡ 1, a = 1, b = 2`), the metric
is `Ein(4)` (`isEin4_gprmMetric`) but not `Ein(3)` (the minimal polynomial of `𝒮` at
`gprmWitnessPt = (0, 1, 1, 0)` has degree 4), and at `gprmWitnessPt` the exact `(2, 2)` entry of
`S⁴` is `256` whereas the printed `gprmS4PrintedRHS` formula evaluates to `-256`. -/
theorem erratum_L59_L468_ein3_and_S4_printed :
    let g := gprmMetric constOneZeroBaseFun 1 2
    let z := gprmWitnessPt
    IsEin4 g ∧
    ¬ IsEin3 g ∧
    tensorLevel g z (ricciTensor02 g z) 4 (coordField4 2 z) (coordField4 2 z) = 256 ∧
    gprmS4PrintedRHS constOneZeroBaseFun 1 2 z (coordField4 2 z) (coordField4 2 z) = -256 ∧
    tensorLevel g z (ricciTensor02 g z) 4 ≠ gprmS4PrintedRHS constOneZeroBaseFun 1 2 z := by
  dsimp only
  let g := gprmMetric constOneZeroBaseFun 1 2
  let z := gprmWitnessPt
  have hLHS : tensorLevel g z (ricciTensor02 g z) 4 (coordField4 2 z) (coordField4 2 z) = 256 := by
    rw [tensorLevel_gprm_pow, witness_S2_pow 4, map_smul, smul_apply, smul_eq_mul,
      witness_g_val 2 2]
    norm_num
  have hRHS := witness_S4_printed_val
  have hneq : tensorLevel g z (ricciTensor02 g z) 4 ≠ gprmS4PrintedRHS constOneZeroBaseFun 1 2 z :=
    fun h ↦ by
      have h0 := congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe h)
        (coordField4 2 z))) (coordField4 2 z)
      rw [hLHS, hRHS] at h0; norm_num at h0
  exact ⟨isEin4_gprmMetric constOneZeroBaseFun 1 2, witness_not_isEin3, hLHS, hRHS, hneq⟩

end ErratumL59_L468

/-! ### 3. Section 4 L503: 2-Quasi-Einstein vs `Rank(S - α g) = 0` (Einstein) -/

section ErratumL503

/-- Source discrepancy note (`main.tex` L503, `Rank(S - α g) = 0` prose for 2-quasi-Einstein):
`gprmMetric ex4_7_baseFun 0 (-2)` is quasi-Einstein (hence 2-quasi-Einstein), yet at
`z₀ = (0, 0, 1, 0)` every `α : ℝ` gives `bilinRank (S - α g) ≠ 0`, and the spacetime is not
Einstein. -/
theorem erratum_L503_twoQuasiEinstein_not_einstein :
    let g := gprmMetric ex4_7_baseFun 0 (-2)
    let z₀ : halfSpace4 := ⟨coordVec 2, by simp [mem_halfSpace4_iff, coordVec_apply]⟩
    IsTwoQuasiEinstein g ∧
    (∀ α : ℝ, bilinRank (ricciTensor02 g z₀ - α • (g z₀).toBilinForm) ≠ 0) ∧
    ¬ IsEinstein g := by
  dsimp only
  let g := gprmMetric ex4_7_baseFun 0 (-2)
  let z₀ : halfSpace4 := ⟨coordVec 2, by simp [mem_halfSpace4_iff, coordVec_apply]⟩
  have h2q : IsTwoQuasiEinstein g := by
    rw [isTwoQuasiEinstein_iff]; intro z
    obtain ⟨α, hα⟩ := (isQuasiEinstein_iff g).mp isQuasiEinstein_ex4_7 z
    exact ⟨α, hα.trans (by decide)⟩
  have hgap : gprmS33 ex4_7_baseFun (-2) z₀.1 -
      gprmS01 ex4_7_baseFun 0 (-2) z₀.1 * ex4_5_f z₀.1 = 2 / 3 := by
    have hx0 : z₀.1 2 ≠ 0 := halfSpace4_x_ne_zero z₀
    have hf0 : ex4_5_f z₀.1 ≠ 0 := ne_of_gt (ex4_5_f_pos z₀.2)
    have h4 : partialDeriv 3 ex4_5_f z₀.1 = 0 := partialDeriv_ex4_5_f_3 z₀.2
    have h44 : partialDeriv 3 (partialDeriv 3 ex4_5_f) z₀.1 = 0 := by
      have h := partialDeriv_df_eq_zero_of_eq ex4_7_baseFun 3 3
        (fun _ hy ↦ by rw [ex4_7_baseFun_f]; exact partialDeriv_ex4_5_f_3 hy) z₀.2
      rwa [ex4_7_baseFun_f] at h
    have hx1 : z₀.1 2 = 1 := by simp [z₀, coordVec_apply]
    simp only [gprmS33_def, gprmS01_def, ex4_7_baseFun_f, h4, h44,
      partialDeriv_ex4_5_f_2 z₀.2, partialDeriv_ex4_5_f_22 z₀.2, hx1]
    field_simp [hf0]; ring
  have hne : ∀ α : ℝ, ricciTensor02 g z₀ ≠ α • (g z₀).toBilinForm := fun α hα ↦ by
    have h01 := congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe hα)
      (coordField4 0 z₀))) (coordField4 1 z₀)
    have h33 := congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe hα)
      (coordField4 3 z₀))) (coordField4 3 z₀)
    simp only [LinearMap.smul_apply, smul_eq_mul, ContinuousLinearMap.toBilinForm_apply, g,
      ricciTensor02_gprmMetric_eq, gprmMetric_coordField4, gprmBilin_coordVec_eq] at h01 h33
    simp only [gprmRicciCoord_def, mul_one] at h01 h33
    have h33' : gprmS33 ex4_7_baseFun (-2) z₀.1 =
        gprmS01 ex4_7_baseFun 0 (-2) z₀.1 * ex4_5_f z₀.1 := by
      rw [ex4_7_baseFun_f] at h33
      rw [h33, ← h01]
    linarith [hgap, h33']
  have hrank : ∀ α : ℝ, bilinRank (ricciTensor02 g z₀ - α • (g z₀).toBilinForm) ≠ 0 := by
    intro α h0
    rw [bilinRank_def, Submodule.finrank_eq_zero] at h0
    have hzero : ricciTensor02 g z₀ - α • (g z₀).toBilinForm = 0 := by
      ext u v
      have hm : (ricciTensor02 g z₀ - α • (g z₀).toBilinForm) u ∈
          LinearMap.range (ricciTensor02 g z₀ - α • (g z₀).toBilinForm) := ⟨u, rfl⟩
      rw [h0, Submodule.mem_bot] at hm
      simp [hm]
    exact hne α (sub_eq_zero.mp hzero)
  have hnotEin : ¬ IsEinstein g := by
    rw [isEinstein_iff]
    rintro ⟨α, hα⟩
    exact hne (α z₀) (hα z₀)
  exact ⟨h2q, hrank, hnotEin⟩

end ErratumL503

/-! ### 4. Section 4 L514, L516, L518: Theorem 4.3(iii), (v), (vii) Counterexamples -/

section DiscrepancyL514_L516_L518

/-- Metric factor `f(x, y) = exp(-x² + y)` solving the printed Theorem 4.3(iii) PDE
`-f₃² + f₄² + f (f₃₃ + f₄₄) = 0` while failing the repaired Ricci-simple PDE. -/
def printedCond3F (z : Coord4) : ℝ := Real.exp (-(z 2 ^ 2) + z 3)

theorem printedCond3F_def (z : Coord4) : printedCond3F z = Real.exp (-(z 2 ^ 2) + z 3) := by rfl

theorem printedCond3F_contDiffOn : ContDiffOn ℝ ∞ printedCond3F halfSpace4 :=
  (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 2).contDiff.pow 2).neg.add
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 3).contDiff).exp.contDiffOn

/-- Base function `w(u, r, x, y) = x² / 2` for `erratum_L514_printed_pde_not_ricciSimple`. -/
def halfXSqW (z : Coord4) : ℝ := z 2 ^ 2 / 2

theorem halfXSqW_def (z : Coord4) : halfXSqW z = z 2 ^ 2 / 2 := by rfl

theorem halfXSqW_contDiffOn : ContDiffOn ℝ ∞ halfXSqW halfSpace4 :=
  (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 2).contDiff.pow 2).div_const 2).contDiffOn

/-- `PrmBaseFun` package with `w = x² / 2` and `f = exp(-x² + y)` (`main.tex` line 514). -/
def printedCond3BaseFun : PrmBaseFun where
  w := halfXSqW
  f := printedCond3F
  hw_smooth := halfXSqW_contDiffOn
  hf_smooth := printedCond3F_contDiffOn
  hw_indep_r := fun _ _ _ h2 _ ↦ by simp [halfXSqW, h2]
  hf_indep_ur := fun _ _ h2 h3 ↦ by simp [printedCond3F, h2, h3]
  hf_ne_zero := fun _ _ ↦ Real.exp_ne_zero _

private theorem printedCond3F_pd (z : Coord4) (k : Fin 4) :
    partialDeriv k printedCond3F z =
      ((if k = 2 then -2 * z 2 else 0) + if k = 3 then (1 : ℝ) else 0) * printedCond3F z := by
  have he : DifferentiableAt ℝ (fun y : Coord4 ↦ -(y 2 ^ 2) + y 3) z :=
    (differentiableAt_pow_proj 2 2 z).fun_neg.fun_add (differentiableAt_proj 3 z)
  have hfd : HasFDerivAt printedCond3F
      (printedCond3F z • fderiv ℝ (fun y : Coord4 ↦ -(y 2 ^ 2) + y 3) z) z :=
    (Real.hasDerivAt_exp (-(z 2 ^ 2) + z 3)).comp_hasFDerivAt z he.hasFDerivAt
  rw [partialDeriv_eq_fderiv hfd.differentiableAt k, hfd.fderiv, smul_apply, smul_eq_mul,
    ← partialDeriv_eq_fderiv he k,
    partialDeriv_add (differentiableAt_pow_proj 2 2 z).fun_neg (differentiableAt_proj 3 z) k,
    partialDeriv_neg (differentiableAt_pow_proj 2 2 z) k,
    partialDeriv_pow_two (differentiableAt_proj 2 z) k,
    partialDeriv_proj k 2 z, partialDeriv_proj k 3 z]
  split_ifs <;> ring

private theorem printedCond3F_pdd_22 (z : Coord4) :
    partialDeriv 2 (partialDeriv 2 printedCond3F) z = (-2 + 4 * z 2 ^ 2) * printedCond3F z := by
  have heq : partialDeriv 2 printedCond3F = fun y : Coord4 ↦ (-2 * y 2) * printedCond3F y :=
    funext fun y ↦ by rw [printedCond3F_pd y 2]; simp
  have hdiff_f : DifferentiableAt ℝ printedCond3F z :=
    ((Real.hasDerivAt_exp (-(z 2 ^ 2) + z 3)).comp_hasFDerivAt z
      ((differentiableAt_pow_proj 2 2 z).fun_neg.fun_add
        (differentiableAt_proj 3 z)).hasFDerivAt).differentiableAt
  rw [heq, partialDeriv_mul ((differentiableAt_proj 2 z).const_mul (-2)) hdiff_f 2,
    partialDeriv_const_mul (differentiableAt_proj 2 z) (-2) 2, partialDeriv_proj,
    printedCond3F_pd z 2]
  simp; ring

private theorem printedCond3F_pdd_33 (z : Coord4) :
    partialDeriv 3 (partialDeriv 3 printedCond3F) z = printedCond3F z := by
  have heq : partialDeriv 3 printedCond3F = printedCond3F := funext fun y ↦ by
    rw [printedCond3F_pd y 3]; simp
  rw [heq, printedCond3F_pd z 3]; simp

private theorem halfXSqW_pd (z : Coord4) (k : Fin 4) :
    partialDeriv k halfXSqW z = if k = 2 then z 2 else 0 := by
  have heq : halfXSqW = fun y : Coord4 ↦ (1 / 2 : ℝ) * y 2 ^ 2 := funext fun y ↦ by
    rw [halfXSqW_def]; ring
  rw [heq, partialDeriv_const_mul (differentiableAt_pow_proj 2 2 z),
    partialDeriv_pow_two (differentiableAt_proj 2 z), partialDeriv_proj]
  split_ifs <;> ring

private theorem halfXSqW_pdd_22 (z : Coord4) :
    partialDeriv 2 (partialDeriv 2 halfXSqW) z = 1 := by
  have heq : partialDeriv 2 halfXSqW = fun y : Coord4 ↦ y 2 := funext fun y ↦ by
    rw [halfXSqW_pd y 2]; simp
  rw [heq, partialDeriv_proj]; simp

private theorem halfXSqW_pdd_33 (z : Coord4) :
    partialDeriv 3 (partialDeriv 3 halfXSqW) z = 0 := by
  have heq : partialDeriv 3 halfXSqW = fun _ : Coord4 ↦ (0 : ℝ) := funext fun y ↦ by
    rw [halfXSqW_pd y 3]; simp
  rw [heq, partialDeriv_const]

/-- Source discrepancy note (`main.tex` L514, Theorem 4.3(iii)): `w = x² / 2` and
`f = exp(-x² + y)` (`a = b = 0`) satisfy the printed PDE `-f₃² + f₄² + f (f₃₃ + f₄₄) = 0`
everywhere on `halfSpace4`, and the metric is 2-quasi-Einstein
(`isTwoQuasiEinstein_gprmMetric_of_zero`), yet at `z₀ = (0, 0, 1, 0)` its Ricci tensor has
rank `≥ 3` (`S₀₀ = 3 e / 2`, `S₂₂ = S₃₃ = -1`), so the metric is not Ricci simple. -/
theorem erratum_L514_printed_pde_not_ricciSimple :
    let g := gprmMetric printedCond3BaseFun 0 0
    let z₀ : halfSpace4 := ⟨coordVec 2, by simp [mem_halfSpace4_iff, coordVec_apply]⟩
    (∀ z ∈ halfSpace4,
      -(partialDeriv 2 printedCond3BaseFun.f z ^ 2) +
        partialDeriv 3 printedCond3BaseFun.f z ^ 2 +
        printedCond3BaseFun.f z * (partialDeriv 2 (partialDeriv 2 printedCond3BaseFun.f) z +
          partialDeriv 3 (partialDeriv 3 printedCond3BaseFun.f) z) = 0) ∧
    IsTwoQuasiEinstein g ∧
    3 ≤ bilinRank (ricciTensor02 g z₀) ∧
    ¬ IsRicciSimple g := by
  dsimp only
  let g := gprmMetric printedCond3BaseFun 0 0
  let z₀ : halfSpace4 := ⟨coordVec 2, by simp [mem_halfSpace4_iff, coordVec_apply]⟩
  have hpde : ∀ z ∈ halfSpace4,
      -(partialDeriv 2 printedCond3BaseFun.f z ^ 2) +
        partialDeriv 3 printedCond3BaseFun.f z ^ 2 +
        printedCond3BaseFun.f z * (partialDeriv 2 (partialDeriv 2 printedCond3BaseFun.f) z +
          partialDeriv 3 (partialDeriv 3 printedCond3BaseFun.f) z) = 0 := fun z _ ↦ by
    change -(partialDeriv 2 printedCond3F z ^ 2) + partialDeriv 3 printedCond3F z ^ 2 +
      printedCond3F z * (partialDeriv 2 (partialDeriv 2 printedCond3F) z +
        partialDeriv 3 (partialDeriv 3 printedCond3F) z) = 0
    rw [printedCond3F_pd z 2, printedCond3F_pd z 3, printedCond3F_pdd_22 z, printedCond3F_pdd_33 z]
    simp; ring
  have hz0_2 : z₀.1 2 = 1 := by simp [z₀, coordVec_apply]
  have hz0_3 : z₀.1 3 = 0 := by simp [z₀, coordVec_apply]
  have hf_pos : 0 < printedCond3F z₀.1 := Real.exp_pos _
  have hf0 : printedCond3F z₀.1 ≠ 0 := ne_of_gt hf_pos
  have hS : ∀ i j : Fin 4,
      ricciTensor02 g z₀ (coordField4 i z₀) (coordField4 j z₀) =
        match i, j with
        | 0, 0 => 3 / (2 * printedCond3F z₀.1)
        | 2, 2 | 3, 3 => -1
        | _, _ => 0 := fun i j ↦ by
    rw [ricciTensor02_gprmMetric_eq]
    have hf_val : printedCond3BaseFun.f z₀.1 = printedCond3F z₀.1 := rfl
    have hf2 : partialDeriv 2 printedCond3BaseFun.f z₀.1 = -2 * printedCond3F z₀.1 := by
      change partialDeriv 2 printedCond3F z₀.1 = _; rw [printedCond3F_pd z₀.1 2]; simp [hz0_2]
    have hf3 : partialDeriv 3 printedCond3BaseFun.f z₀.1 = printedCond3F z₀.1 := by
      change partialDeriv 3 printedCond3F z₀.1 = _; rw [printedCond3F_pd z₀.1 3]; simp
    have hf22 : partialDeriv 2 (partialDeriv 2 printedCond3BaseFun.f) z₀.1 =
        2 * printedCond3F z₀.1 := by
      change partialDeriv 2 (partialDeriv 2 printedCond3F) z₀.1 = _
      rw [printedCond3F_pdd_22 z₀.1, hz0_2]; ring
    have hf33 : partialDeriv 3 (partialDeriv 3 printedCond3BaseFun.f) z₀.1 = printedCond3F z₀.1 :=
      printedCond3F_pdd_33 z₀.1
    have hw2 : partialDeriv 2 printedCond3BaseFun.w z₀.1 = 1 := by
      change partialDeriv 2 halfXSqW z₀.1 = 1; rw [halfXSqW_pd z₀.1 2]; simp [hz0_2]
    have hw22 : partialDeriv 2 (partialDeriv 2 printedCond3BaseFun.w) z₀.1 = 1 :=
      halfXSqW_pdd_22 z₀.1
    have hw33 : partialDeriv 3 (partialDeriv 3 printedCond3BaseFun.w) z₀.1 = 0 :=
      halfXSqW_pdd_33 z₀.1
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, gprmRicciCoord_def, gprmS00_def,
        gprmS01_def, gprmS02_def, gprmS22_def, gprmS23_def, gprmS33_def, hf_val,
        hf2, hf3, hf22, hf33, hw2, hw22, hw33, hz0_2] <;>
      (field_simp [hf0]; ring)
  have hrk : 3 ≤ bilinRank (ricciTensor02 g z₀) := by
    refine three_le_bilinRank_of_linIndep
      (fun k : Fin 3 ↦ match k with
        | 0 => coordField4 0 z₀
        | 1 => coordField4 2 z₀
        | 2 => coordField4 3 z₀) ?_
    intro c hc
    have h0 := hc (coordField4 0 z₀)
    have h2 := hc (coordField4 2 z₀)
    have h3 := hc (coordField4 3 z₀)
    simp only [Fin.sum_univ_three, hS] at h0 h2 h3
    have hc0 : c 0 = 0 := by
      have hm : c 0 * (3 / (2 * printedCond3F z₀.1)) = 0 := by linarith
      exact (mul_eq_zero.mp hm).resolve_right
        (div_ne_zero (by norm_num) (mul_ne_zero two_ne_zero hf0))
    have hc1 : c 1 = 0 := by linarith
    have hc2 : c 2 = 0 := by linarith
    intro k; fin_cases k <;> assumption
  have hnotSimple : ¬ IsRicciSimple g := fun h ↦ by
    have h1 := (isRicciSimple_iff g).mp h z₀
    omega
  exact ⟨hpde, isTwoQuasiEinstein_gprmMetric_of_zero printedCond3BaseFun, hrk, hnotSimple⟩

/-- Source discrepancy note (`main.tex` L516 & L518, Theorem 4.3(v), (vii)): `constOneZeroBaseFun`
(`w ≡ 0, f ≡ 1`) with `a = 1, b = 2` satisfies every printed condition of both `(v)` (`f₄ = b - 2
= 2 a f² / x + x f₃₃ - 2 f₃ - x f₃² / f - 2 f / x = 0`) and `(vii)` (`b - 2 = w₃₃ + w₄₄ = 0`)
across `halfSpace4`, yet fails `IsTwoQuasiEinstein`. -/
theorem erratum_L516_L518_b_minus_two :
    let a : ℝ := 1
    let b : ℝ := 2
    let P := constOneZeroBaseFun
    (b - 2 = 0) ∧
    (∀ z ∈ halfSpace4,
      partialDeriv 3 P.f z = 0 ∧
      2 * a * P.f z ^ 2 / z 2 + z 2 * partialDeriv 2 (partialDeriv 2 P.f) z -
        2 * partialDeriv 2 P.f z - z 2 * partialDeriv 2 P.f z ^ 2 / P.f z -
        2 * P.f z / z 2 = 0 ∧
      partialDeriv 2 (partialDeriv 2 P.w) z + partialDeriv 3 (partialDeriv 3 P.w) z = 0) ∧
    ¬ IsTwoQuasiEinstein (gprmMetric P a b) := by
  dsimp only
  refine ⟨by norm_num, fun z hz ↦ ?_, not_isTwoQuasiEinstein_gprmMetric_witness⟩
  have hpd_f : ∀ k, partialDeriv k constOneZeroBaseFun.f z = 0 := fun k ↦
    partialDeriv_f_eq_zero_of_const constOneZeroBaseFun 1
      (fun y _ ↦ congrFun constOneZeroBaseFun_f y) k hz
  have hpdd_f : ∀ k l, partialDeriv k (partialDeriv l constOneZeroBaseFun.f) z = 0 := fun k l ↦
    partialDeriv_ddf_eq_zero_of_const constOneZeroBaseFun 1
      (fun y _ ↦ congrFun constOneZeroBaseFun_f y) k l hz
  have hpdd_w : ∀ k l, partialDeriv k (partialDeriv l constOneZeroBaseFun.w) z = 0 := fun k l ↦ by
    have h : partialDeriv l constOneZeroBaseFun.w = fun _ ↦ 0 := funext fun y ↦ by
      rw [constOneZeroBaseFun_w]; exact partialDeriv_const l 0 y
    rw [h]; exact partialDeriv_const k 0 z
  have hf1 : constOneZeroBaseFun.f z = 1 := congrFun constOneZeroBaseFun_f z
  refine ⟨hpd_f 3, ?_, ?_⟩
  · simp only [hpd_f, hpdd_f, hf1]; ring
  · simp [hpdd_w]

end DiscrepancyL514_L516_L518

/-! ### 5. Section 4 L536 & L549: Theorem 4.4(ii) Sign Distinction & L549 Prose -/

section DiscrepancyL536_L549

/-- `PrmBaseFun` package with `w ≡ 0` and `f(x, y) = x²` solving the `+ 2 f₃` sign variant of
Theorem 4.4(ii) (killing `β₄ = D₃₃`) while leaving `β₃ = D₂₂ ≠ 0`. -/
def fSqBaseFun : PrmBaseFun where
  w := fun _ ↦ 0
  f := fun z ↦ z 2 ^ 2
  hw_smooth := contDiffOn_const
  hf_smooth := ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 2).contDiff.pow 2).contDiffOn
  hw_indep_r := fun _ _ _ _ _ ↦ rfl
  hf_indep_ur := fun _ _ h2 _ ↦ by simp [h2]
  hf_ne_zero := fun _ hz ↦ pow_ne_zero 2 (ne_of_gt (mem_halfSpace4_iff.mp hz))

private theorem fSqBaseFun_pd_f (z : Coord4) (k : Fin 4) :
    partialDeriv k fSqBaseFun.f z = if k = 2 then 2 * z 2 else 0 := by
  change partialDeriv k (fun y : Coord4 ↦ y 2 ^ 2) z = _
  rw [partialDeriv_pow_two (differentiableAt_proj 2 z) k, partialDeriv_proj]
  split_ifs <;> ring

private theorem fSqBaseFun_pdd_f_22 (z : Coord4) :
    partialDeriv 2 (partialDeriv 2 fSqBaseFun.f) z = 2 := by
  have h : partialDeriv 2 fSqBaseFun.f = fun y : Coord4 ↦ 2 * y 2 := funext fun y ↦ by
    rw [fSqBaseFun_pd_f y 2]; simp
  rw [h, partialDeriv_const_mul (differentiableAt_proj 2 z) 2 2, partialDeriv_proj]; simp

private theorem fSqBaseFun_pdd_w (k l : Fin 4) (z : Coord4) :
    partialDeriv k (partialDeriv l fSqBaseFun.w) z = 0 := by
  have h : partialDeriv l fSqBaseFun.w = fun _ ↦ 0 := funext fun y ↦ partialDeriv_const l 0 y
  rw [h]; exact partialDeriv_const k 0 z

/-- Source discrepancy note (`main.tex` L536, Theorem 4.4(ii), and L549, pure radiation prose):
1. `ex4_7_baseFun` (`a = 0, b = -2`) satisfies the printed `- 2 f₃` PDE (L536), eliminating `D₂₂`
   (`β₃`) while `D₃₃(z₀) = 2/3 ≠ 0` (`β₄ ≠ 0`), and represents a perfect fluid with `η = dy`.
2. `fSqBaseFun` (`w ≡ 0, f = x², a = 0, b = -2`) satisfies the `+ 2 f₃` PDE, fails the printed
   `- 2 f₃` PDE at `z₀ = (0, 0, 1, 0)`, eliminates `D₃₃` (`β₄`) while `D₂₂(z₀) = -4 ≠ 0`
   (`β₃ ≠ 0`), and represents a perfect fluid with `η = dx`.
3. When `f ≡ 1/a` (`a ≠ 0`) and `b = -2`, `gprmMetric` has `T₀₁ = 0` and `D₀₂ = D₂₂ = D₂₃ = D₃₃
   = 0` (`α = β₃ = β₄ = σ₁ = σ₂ = 0`), with null 1-form `du` and pure radiation energy-momentum
   tensor (`Theorem 4.5`, clarifying the L549 "perfect fluid" slip). -/
theorem erratum_L536_L549_fluid_pureRadiation (c G_grav : ℝ) :
    let z₀ : halfSpace4 := ⟨coordVec 2, by simp [mem_halfSpace4_iff, coordVec_apply]⟩
    ((∀ z ∈ halfSpace4,
      -(z 2 ^ 2 * partialDeriv 2 ex4_7_baseFun.f z ^ 2) +
        z 2 * ex4_7_baseFun.f z * (z 2 * partialDeriv 2 (partialDeriv 2 ex4_7_baseFun.f) z -
          2 * partialDeriv 2 ex4_7_baseFun.f z) - 2 * ex4_7_baseFun.f z ^ 2 = 0) ∧
      (∀ z : halfSpace4, gprmS22 ex4_7_baseFun (-2) z.1 -
        gprmS01 ex4_7_baseFun 0 (-2) z.1 * ex4_7_baseFun.f z.1 = 0) ∧
      (gprmS33 ex4_7_baseFun (-2) z₀.1 -
        gprmS01 ex4_7_baseFun 0 (-2) z₀.1 * ex4_7_baseFun.f z₀.1 = 2 / 3) ∧
      RepresentsPerfectFluid (gprmMetric ex4_7_baseFun 0 (-2)) c G_grav) ∧
    ((∀ z ∈ halfSpace4,
      -(z 2 ^ 2 * partialDeriv 2 fSqBaseFun.f z ^ 2) +
        z 2 * fSqBaseFun.f z * (z 2 * partialDeriv 2 (partialDeriv 2 fSqBaseFun.f) z +
          2 * partialDeriv 2 fSqBaseFun.f z) - 2 * fSqBaseFun.f z ^ 2 = 0) ∧
      (-(z₀.1 2 ^ 2 * partialDeriv 2 fSqBaseFun.f z₀.1 ^ 2) +
        z₀.1 2 * fSqBaseFun.f z₀.1 * (z₀.1 2 * partialDeriv 2 (partialDeriv 2 fSqBaseFun.f) z₀.1 -
          2 * partialDeriv 2 fSqBaseFun.f z₀.1) - 2 * fSqBaseFun.f z₀.1 ^ 2 = -8) ∧
      (∀ z : halfSpace4, gprmS33 fSqBaseFun (-2) z.1 -
        gprmS01 fSqBaseFun 0 (-2) z.1 * fSqBaseFun.f z.1 = 0) ∧
      (gprmS22 fSqBaseFun (-2) z₀.1 - gprmS01 fSqBaseFun 0 (-2) z₀.1 * fSqBaseFun.f z₀.1 = -4) ∧
      RepresentsPerfectFluid (gprmMetric fSqBaseFun 0 (-2)) c G_grav) ∧
    (∀ (P : PrmBaseFun) {a : ℝ}, a ≠ 0 → (∀ z ∈ halfSpace4, P.f z = 1 / a) →
      (∀ z : halfSpace4, gprmT01 P (-2) c G_grav z.1 = 0 ∧
        IsNullOneForm (gprmMetric P a (-2)) z (coordOneForm4 0 z)) ∧
      RepresentsPureRadiation (gprmMetric P a (-2)) c G_grav) := by
  dsimp only
  let z₀ : halfSpace4 := ⟨coordVec 2, by simp [mem_halfSpace4_iff, coordVec_apply]⟩
  have hz0_2 : z₀.1 2 = 1 := by simp [z₀, coordVec_apply]
  have h1_pde : ∀ z ∈ halfSpace4,
      -(z 2 ^ 2 * partialDeriv 2 ex4_7_baseFun.f z ^ 2) +
        z 2 * ex4_7_baseFun.f z * (z 2 * partialDeriv 2 (partialDeriv 2 ex4_7_baseFun.f) z -
          2 * partialDeriv 2 ex4_7_baseFun.f z) - 2 * ex4_7_baseFun.f z ^ 2 = 0 := by
    intro z hz
    have hx0 : z 2 ≠ 0 := ne_of_gt (mem_halfSpace4_iff.mp hz)
    have hf0 : ex4_5_f z ≠ 0 := ne_of_gt (ex4_5_f_pos hz)
    rw [ex4_7_baseFun_f, partialDeriv_ex4_5_f_2 hz, partialDeriv_ex4_5_f_22 hz]
    field_simp [hx0, hf0]; ring
  have h1_d22 : ∀ z : halfSpace4, gprmS22 ex4_7_baseFun (-2) z.1 -
      gprmS01 ex4_7_baseFun 0 (-2) z.1 * ex4_7_baseFun.f z.1 = 0 := fun z ↦ by
    have hx0 := halfSpace4_x_ne_zero z
    have hf0 : ex4_5_f z.1 ≠ 0 := ne_of_gt (ex4_5_f_pos z.2)
    have h4 : partialDeriv 3 ex4_5_f z.1 = 0 := partialDeriv_ex4_5_f_3 z.2
    have h44 : partialDeriv 3 (partialDeriv 3 ex4_5_f) z.1 = 0 := by
      have h := partialDeriv_df_eq_zero_of_eq ex4_7_baseFun 3 3
        (fun _ hy ↦ by rw [ex4_7_baseFun_f]; exact partialDeriv_ex4_5_f_3 hy) z.2
      rwa [ex4_7_baseFun_f] at h
    simp only [gprmS22_def, gprmS01_def, ex4_7_baseFun_f, h4, h44,
      partialDeriv_ex4_5_f_2 z.2, partialDeriv_ex4_5_f_22 z.2]
    field_simp [hx0, hf0]; ring
  have h1_d33 : gprmS33 ex4_7_baseFun (-2) z₀.1 -
      gprmS01 ex4_7_baseFun 0 (-2) z₀.1 * ex4_7_baseFun.f z₀.1 = 2 / 3 := by
    have hf0 : ex4_5_f z₀.1 ≠ 0 := ne_of_gt (ex4_5_f_pos z₀.2)
    have h4 : partialDeriv 3 ex4_5_f z₀.1 = 0 := partialDeriv_ex4_5_f_3 z₀.2
    have h44 : partialDeriv 3 (partialDeriv 3 ex4_5_f) z₀.1 = 0 := by
      have h := partialDeriv_df_eq_zero_of_eq ex4_7_baseFun 3 3
        (fun _ hy ↦ by rw [ex4_7_baseFun_f]; exact partialDeriv_ex4_5_f_3 hy) z₀.2
      rwa [ex4_7_baseFun_f] at h
    simp only [gprmS33_def, gprmS01_def, ex4_7_baseFun_f, h4, h44,
      partialDeriv_ex4_5_f_2 z₀.2, partialDeriv_ex4_5_f_22 z₀.2, hz0_2]
    field_simp [hf0]; ring
  have h2_pde : ∀ z ∈ halfSpace4,
      -(z 2 ^ 2 * partialDeriv 2 fSqBaseFun.f z ^ 2) +
        z 2 * fSqBaseFun.f z * (z 2 * partialDeriv 2 (partialDeriv 2 fSqBaseFun.f) z +
          2 * partialDeriv 2 fSqBaseFun.f z) - 2 * fSqBaseFun.f z ^ 2 = 0 := fun z _ ↦ by
    have hf2 : partialDeriv 2 fSqBaseFun.f z = 2 * z 2 := by
      rw [fSqBaseFun_pd_f z 2]; simp
    rw [hf2, fSqBaseFun_pdd_f_22 z]
    change -(z 2 ^ 2 * (2 * z 2) ^ 2) +
      z 2 * z 2 ^ 2 * (z 2 * 2 + 2 * (2 * z 2)) - 2 * (z 2 ^ 2) ^ 2 = 0
    ring
  have h2_fail : -(z₀.1 2 ^ 2 * partialDeriv 2 fSqBaseFun.f z₀.1 ^ 2) +
      z₀.1 2 * fSqBaseFun.f z₀.1 *
        (z₀.1 2 * partialDeriv 2 (partialDeriv 2 fSqBaseFun.f) z₀.1 -
          2 * partialDeriv 2 fSqBaseFun.f z₀.1) - 2 * fSqBaseFun.f z₀.1 ^ 2 = -8 := by
    have hf2 : partialDeriv 2 fSqBaseFun.f z₀.1 = 2 * z₀.1 2 := by
      rw [fSqBaseFun_pd_f z₀.1 2]; simp
    rw [hf2, fSqBaseFun_pdd_f_22 z₀.1]
    change -(z₀.1 2 ^ 2 * (2 * z₀.1 2) ^ 2) +
      z₀.1 2 * z₀.1 2 ^ 2 * (z₀.1 2 * 2 - 2 * (2 * z₀.1 2)) - 2 * (z₀.1 2 ^ 2) ^ 2 = -8
    rw [hz0_2]; norm_num
  have hf_val : ∀ y : Coord4, fSqBaseFun.f y = y 2 ^ 2 := fun _ ↦ rfl
  have h2_d33 : ∀ z : halfSpace4, gprmS33 fSqBaseFun (-2) z.1 -
      gprmS01 fSqBaseFun 0 (-2) z.1 * fSqBaseFun.f z.1 = 0 := fun z ↦ by
    have hx0 := halfSpace4_x_ne_zero z
    have hf2 : partialDeriv 2 fSqBaseFun.f z.1 = 2 * z.1 2 := by
      rw [fSqBaseFun_pd_f z.1 2]; simp
    have hf3 : partialDeriv 3 fSqBaseFun.f z.1 = 0 := by
      rw [fSqBaseFun_pd_f z.1 3]; simp
    have hf33 : partialDeriv 3 (partialDeriv 3 fSqBaseFun.f) z.1 = 0 :=
      partialDeriv_df_eq_zero_of_eq fSqBaseFun 3 3
        (fun y _ ↦ by rw [fSqBaseFun_pd_f y 3]; simp) z.2
    simp only [gprmS33_def, gprmS01_def, hf_val, hf2, hf3, hf33, fSqBaseFun_pdd_f_22 z.1]
    field_simp [hx0]; ring
  have h2_d22 : gprmS22 fSqBaseFun (-2) z₀.1 -
      gprmS01 fSqBaseFun 0 (-2) z₀.1 * fSqBaseFun.f z₀.1 = -4 := by
    have hf2 : partialDeriv 2 fSqBaseFun.f z₀.1 = 2 * z₀.1 2 := by
      rw [fSqBaseFun_pd_f z₀.1 2]; simp
    have hf3 : partialDeriv 3 fSqBaseFun.f z₀.1 = 0 := by
      rw [fSqBaseFun_pd_f z₀.1 3]; simp
    have hf33 : partialDeriv 3 (partialDeriv 3 fSqBaseFun.f) z₀.1 = 0 :=
      partialDeriv_df_eq_zero_of_eq fSqBaseFun 3 3
        (fun y _ ↦ by rw [fSqBaseFun_pd_f y 3]; simp) z₀.2
    simp only [gprmS22_def, gprmS01_def, hf_val, hf2, hf3, hf33, fSqBaseFun_pdd_f_22 z₀.1, hz0_2]
    norm_num
  have h2_pf : RepresentsPerfectFluid (gprmMetric fSqBaseFun 0 (-2)) c G_grav :=
    representsPerfectFluid_gprmMetric_cond2_plus fSqBaseFun 0 c G_grav
      (fun z _ ↦ by rw [fSqBaseFun_pd_f z 3]; simp)
      (fun z _ ↦ by rw [fSqBaseFun_pdd_w, fSqBaseFun_pdd_w, add_zero])
      (fun z hz ↦ by have h := h2_pde z hz; linarith)
  have h3_pr : ∀ (P : PrmBaseFun) {a : ℝ}, a ≠ 0 → (∀ z ∈ halfSpace4, P.f z = 1 / a) →
      (∀ z : halfSpace4, gprmT01 P (-2) c G_grav z.1 = 0 ∧
        IsNullOneForm (gprmMetric P a (-2)) z (coordOneForm4 0 z)) ∧
      RepresentsPureRadiation (gprmMetric P a (-2)) c G_grav := fun P a ha hf ↦ by
    refine ⟨fun z ↦ ⟨?_, isNullOneForm_gprm_du P a (-2) z⟩,
      representsPureRadiation_gprmMetric_of_inv P ha c G_grav hf⟩
    have hx0 := halfSpace4_x_ne_zero z
    by_cases hG : G_grav = 0
    · simp [gprmT01_def, hG]
    · simp only [gprmT01_def, hf z.1 z.2, partialDeriv_f_eq_zero_of_const P (1 / a) hf _ z.2,
        partialDeriv_ddf_eq_zero_of_const P (1 / a) hf _ _ z.2]
      field_simp [hx0, ha, Real.pi_ne_zero, hG]; ring
  exact ⟨⟨h1_pde, h1_d22, h1_d33, representsPerfectFluid_ex4_7 c G_grav⟩,
    ⟨h2_pde, h2_fail, h2_d33, h2_d22, h2_pf⟩, h3_pr⟩

end DiscrepancyL536_L549

end Papers.arxiv_1703_10734
