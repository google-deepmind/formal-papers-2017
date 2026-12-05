module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zoltán Léka, "Rearrangements and
   Leibniz-type rules of mean oscillations", arXiv:1708.09263 (v1),
   https://arxiv.org/abs/1708.09263. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.MeasureTheory.Function.DecreasingRearrangement
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import PaperLib.MeasureTheory.Function.Equimeasurable
import TauCeti.MeasureTheory.Integral.LayerCake
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Section 3: A Rearrangement Inequality for Mean Oscillations

This module formalizes Section 3 of Zoltán Léka, *Rearrangements and Leibniz-type rules of mean
oscillations* (`arXiv:1708.09263v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1708_09263.supportSet`: the strict support set `{x | f x ≠ 0}` of a real
  function, with `supportSet_def`, `mem_supportSet_iff`, `measurableSet_supportSet`, and
  `nullMeasurableSet_supportSet`.
* `Papers.arxiv_1708_09263.supportGrid`: the symmetric grid indicator `1_{f x ≠ 0 ∨ f y ≠ 0}`,
  with `supportGrid_def`, `supportGrid_apply`, `supportGrid_symm`, `supportGrid_nonneg`,
  `supportGrid_le_one`, and `measurable_supportGrid`.
* `Papers.arxiv_1708_09263.oscIntegral`: the bilinear oscillation integral
  `∫ y in A, ∫ x in B, (f x + f y) * (g x - g y) * h y ∂μ ∂μ`, with `oscIntegral_def` and
  `oscIntegral_congr_ae`.
* `Papers.arxiv_1708_09263.oscIntegral_compl_add_le`: the cross-support estimate on `Gᶜ × G` and
  `G × Gᶜ` for `f` taking values a.e. in `{-1, 0, 1}`, `g ∈ L¹(μ)` with zero mean, and `|h| ≤ 1`
  a.e.
* `Papers.arxiv_1708_09263.integrable_decreasingRearrangement_mul_of_memLp_top`,
  `Papers.arxiv_1708_09263.integrable_decreasingRearrangement_mul_of_memLp_top_right`, and
  `Papers.arxiv_1708_09263.integrable_decreasingRearrangement_mul_of_integrableOn_mul`:
  integrability on `(0, ∞)` of the triple product of decreasing rearrangements `|f|* * |g|* * |h|*`.
* `Papers.arxiv_1708_09263.oscIntegral_univ_le_two_mul_decreasingRearrangement` and
  `Papers.arxiv_1708_09263.integral_prod_add_mul_sub_le_two_mul_decreasingRearrangement`: the
  main rearrangement inequality on a probability space for `f, g ∈ L∞(μ)` with `∫ g dμ = 0` and
  `h ∈ L¹(μ)`, in iterated (`oscIntegral`) and product-measure (`μ.prod μ`) forms, together with
  the `Lp`-element version `oscIntegral_univ_le_two_mul_decreasingRearrangement_lp`, the
  bounded-`(f, h)` / integrable-`g` layer-cake version
  `oscIntegral_univ_le_two_mul_decreasingRearrangement_of_integrable`, and the unbounded-`(f, g)`
  versions `oscIntegral_univ_le_two_mul_decreasingRearrangement_of_integrable_mul` and
  `integral_prod_add_mul_sub_le_two_mul_decreasingRearrangement_of_integrable_mul`.

## Source correspondence

Corresponds to Section 3 (`\section{Main result: a rearrangement inequality}`) of `main.tex`
(`arXiv:1708.09263v1`):

* Support, grid indicator, and oscillation integral (lines 223–230):
  `supportSet`, `supportGrid`, `oscIntegral`.
* Lemma 3.1 (lines 233–262): `oscIntegral_compl_add_le`.
* Theorem 3.2 (lines 266–403): `integrable_decreasingRearrangement_mul_of_memLp_top`,
  `integrable_decreasingRearrangement_mul_of_memLp_top_right`,
  `integrable_decreasingRearrangement_mul_of_integrableOn_mul`,
  `oscIntegral_univ_le_two_mul_decreasingRearrangement`,
  `integral_prod_add_mul_sub_le_two_mul_decreasingRearrangement`,
  `oscIntegral_univ_le_two_mul_decreasingRearrangement_of_integrable`,
  `oscIntegral_univ_le_two_mul_decreasingRearrangement_lp`,
  `oscIntegral_univ_le_two_mul_decreasingRearrangement_of_integrable_mul`, and
  `integral_prod_add_mul_sub_le_two_mul_decreasingRearrangement_of_integrable_mul`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Papers.arxiv_1708_09263

section SupportAndGrid

variable {Ω : Type*}

/-- The support set `{x | f x ≠ 0}` of a real-valued function `f : Ω → ℝ`. -/
def supportSet (f : Ω → ℝ) : Set Ω := {x | f x ≠ 0}

/-- Definitional unfolding of `supportSet`. -/
theorem supportSet_def (f : Ω → ℝ) : supportSet f = {x | f x ≠ 0} := rfl

/-- Membership characterization for `supportSet`. -/
@[simp, grind =]
theorem mem_supportSet_iff (f : Ω → ℝ) (x : Ω) : x ∈ supportSet f ↔ f x ≠ 0 := Iff.rfl

/-- The support set of a measurable function `Ω → ℝ` is measurable. -/
theorem measurableSet_supportSet [MeasurableSpace Ω] {f : Ω → ℝ} (hf : Measurable f) :
    MeasurableSet (supportSet f) :=
  (measurableSet_singleton (0 : ℝ)).preimage hf |>.compl

/-- The support set of an almost everywhere strongly measurable function `Ω → ℝ` is null
measurable. -/
theorem nullMeasurableSet_supportSet [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ}
    (hf : AEStronglyMeasurable f μ) :
    NullMeasurableSet (supportSet f) μ :=
  hf.aemeasurable.nullMeasurable (measurableSet_singleton (0 : ℝ)).compl

/-- The symmetric grid indicator `1_{f x ≠ 0 ∨ f y ≠ 0}` associated to a real-valued function
`f : Ω → ℝ`. -/
def supportGrid (f : Ω → ℝ) : Ω → Ω → ℝ :=
  fun x y ↦ if f x ≠ 0 ∨ f y ≠ 0 then 1 else 0

/-- Definitional unfolding of `supportGrid`. -/
theorem supportGrid_def (f : Ω → ℝ) :
    supportGrid f = fun x y ↦ if f x ≠ 0 ∨ f y ≠ 0 then 1 else 0 := rfl

/-- Evaluation of `supportGrid`. -/
@[simp, grind =]
theorem supportGrid_apply (f : Ω → ℝ) (x y : Ω) :
    supportGrid f x y = if f x ≠ 0 ∨ f y ≠ 0 then 1 else 0 := rfl

/-- Symmetry of `supportGrid`. -/
theorem supportGrid_symm (f : Ω → ℝ) (x y : Ω) : supportGrid f x y = supportGrid f y x := by
  simp only [supportGrid_apply, or_comm]

/-- Nonnegativity of `supportGrid`. -/
theorem supportGrid_nonneg (f : Ω → ℝ) (x y : Ω) : 0 ≤ supportGrid f x y := by
  rw [supportGrid_apply]; split_ifs <;> norm_num

/-- Upper bound `supportGrid f x y ≤ 1`. -/
theorem supportGrid_le_one (f : Ω → ℝ) (x y : Ω) : supportGrid f x y ≤ 1 := by
  rw [supportGrid_apply]; split_ifs <;> norm_num

/-- Joint measurability of `Function.uncurry (supportGrid f)` when `f` is measurable. -/
@[fun_prop]
theorem measurable_supportGrid [MeasurableSpace Ω] {f : Ω → ℝ} (hf : Measurable f) :
    Measurable (Function.uncurry (supportGrid f)) :=
  Measurable.ite ((((measurableSet_singleton 0).preimage (hf.comp measurable_fst)).compl).union
    (((measurableSet_singleton 0).preimage (hf.comp measurable_snd)).compl))
    measurable_const measurable_const

end SupportAndGrid

section OscIntegral

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The bilinear oscillation integral `∫ y in A, ∫ x in B, (f x + f y) * (g x - g y) * h y ∂μ ∂μ`
over measurable or arbitrary subsets `A, B ⊆ Ω`. -/
def oscIntegral (μ : Measure Ω) (A B : Set Ω) (f g h : Ω → ℝ) : ℝ :=
  ∫ y in A, ∫ x in B, (f x + f y) * (g x - g y) * h y ∂μ ∂μ

/-- Definitional unfolding of `oscIntegral`. -/
theorem oscIntegral_def (μ : Measure Ω) (A B : Set Ω) (f g h : Ω → ℝ) :
    oscIntegral μ A B f g h =
      ∫ y in A, ∫ x in B, (f x + f y) * (g x - g y) * h y ∂μ ∂μ := rfl

/-- `oscIntegral` is invariant under replacing `f`, `g`, and `h` by `μ`-almost everywhere equal
functions. -/
theorem oscIntegral_congr_ae {μ : Measure Ω} {A B : Set Ω} {f f' g g' h h' : Ω → ℝ}
    (hf : f =ᵐ[μ] f') (hg : g =ᵐ[μ] g') (hh : h =ᵐ[μ] h') :
    oscIntegral μ A B f g h = oscIntegral μ A B f' g' h' := by
  rw [oscIntegral_def, oscIntegral_def]; refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae hf, ae_restrict_of_ae hg, ae_restrict_of_ae hh] with
    y hfy hgy hhy
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae hf, ae_restrict_of_ae hg] with x hfx hgx
  rw [hfx, hfy, hgx, hgy, hhy]

end OscIntegral

section CrossSupportLemma

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem abs_sub_add_abs_add_eq_two_mul_supportGrid {a b : ℝ}
    (ha : a ∈ ({-1, 0, 1} : Set ℝ)) (hb : b ∈ ({-1, 0, 1} : Set ℝ)) :
    |a - b| + |a + b| = 2 * if a ≠ 0 ∨ b ≠ 0 then (1 : ℝ) else 0 := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> norm_num

private theorem abs_sub_add_abs_mul_le {a b c d : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hd : |d| ≤ 1) : ‖(a - b) * c * d‖ ≤ 2 * |c| := by
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right ((abs_sub a b).trans (by linarith)) (abs_nonneg c))
    hd (abs_nonneg d) (by positivity)).trans_eq (mul_one _)

private theorem abs_add_mul_le {a b c d : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hd : |d| ≤ 1) : ‖(a + b) * c * d‖ ≤ 2 * |c| := by
  simpa only [sub_neg_eq_add] using
    abs_sub_add_abs_mul_le ha (b := -b) (by simpa only [abs_neg] using hb) hd

private theorem abs_add_mul_grid_le {a b c d : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) : ‖|a + b| * |c| * d‖ ≤ 2 * |c| := by
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hd0)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right ((abs_add_le a b).trans (by linarith))
    (abs_nonneg c)) hd1 hd0 (by positivity)).trans_eq (mul_one _)

private theorem abs_sub_mul_grid_le {a b c d : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) : ‖|a - b| * |c| * d‖ ≤ 2 * |c| := by
  simpa only [sub_eq_add_neg, abs_neg] using
    abs_add_mul_grid_le ha (by simpa only [abs_neg] using hb) hd0 hd1

private theorem abs_le_one_of_mem_values {x : ℝ} (hx : x ∈ ({-1, 0, 1} : Set ℝ)) : |x| ≤ 1 := by
  rcases hx with rfl | rfl | rfl <;> norm_num

private theorem oscIntegral_compl_left_le_of_measurable {μ : Measure Ω} [IsFiniteMeasure μ]
    {f g h : Ω → ℝ} (hf : Measurable f) (hg_meas : Measurable g) (hh : Measurable h)
    (hg : Integrable g μ) (hg_mean : ∫ x, g x ∂μ = 0)
    (hf_bd : ∀ x, |f x| ≤ 1) (hh_bd : ∀ x, |h x| ≤ 1) :
    oscIntegral μ (supportSet g)ᶜ (supportSet g) f g h ≤
      ∫ y in supportSet g, ∫ x in (supportSet g)ᶜ,
        |f x - f y| * |g y| * supportGrid h x y ∂μ ∂μ := by
  let G := supportSet g
  have hG : MeasurableSet G := measurableSet_supportSet hg_meas
  have hgG : ∫ x in G, g x ∂μ = 0 := by
    rw [← integral_indicator hG, show G.indicator g = g from by
      ext x; by_cases hx : x ∈ G <;> simp_all [G], hg_mean]
  have h_grid_meas : Measurable (Function.uncurry (supportGrid h)) := measurable_supportGrid hh
  have h_sub_prod_int :
      Integrable (Function.uncurry fun x y ↦ |f x - f y| * |g x| * supportGrid h x y)
        ((μ.restrict G).prod (μ.restrict Gᶜ)) :=
    Integrable.mono' ((hg.abs.const_mul 2).comp_fst (μ.restrict Gᶜ) |>.mono_measure
      (Measure.prod_mono Measure.restrict_le_self le_rfl))
      (by fun_prop : Measurable _).aestronglyMeasurable
      (ae_of_all _ fun p ↦ abs_sub_mul_grid_le (hf_bd p.1) (hf_bd p.2)
        (supportGrid_nonneg h p.1 p.2) (supportGrid_le_one h p.1 p.2))
  have h_raw_int :
      Integrable (Function.uncurry fun x y ↦ (f x - f y) * g x * h y)
        ((μ.restrict G).prod (μ.restrict Gᶜ)) :=
    Integrable.mono' ((hg.abs.const_mul 2).comp_fst (μ.restrict Gᶜ) |>.mono_measure
      (Measure.prod_mono Measure.restrict_le_self le_rfl))
      (by fun_prop : Measurable _).aestronglyMeasurable
      (ae_of_all _ fun p ↦ abs_sub_add_abs_mul_le (hf_bd p.1) (hf_bd p.2) (hh_bd p.2))
  rw [oscIntegral_def]
  have h1 : (∫ y in Gᶜ, ∫ x in G, (f x + f y) * (g x - g y) * h y ∂μ ∂μ) =
      ∫ y in Gᶜ, ∫ x in G, (f x - f y) * g x * h y ∂μ ∂μ := by
    refine setIntegral_congr_fun hG.compl fun y hy ↦ ?_
    have hgy : g y = 0 := by simpa only [G, mem_compl_iff, mem_supportSet_iff, not_not] using hy
    have hsub : (fun x ↦ (f x + f y) * (g x - g y) * h y) =
        fun x ↦ (f x - f y) * g x * h y + (2 * f y * h y) * g x := by ext x; rw [hgy]; ring
    rw [hsub, integral_add
      ((hg.abs.restrict.const_mul 2).mono' (by fun_prop : Measurable _).aestronglyMeasurable
        (ae_of_all _ fun x ↦ abs_sub_add_abs_mul_le (hf_bd x) (hf_bd y) (hh_bd y)))
      (hg.restrict.const_mul _), integral_const_mul, hgG, mul_zero, add_zero]
  rw [h1]
  have h2 : (∫ y in Gᶜ, ∫ x in G, (f x - f y) * g x * h y ∂μ ∂μ) ≤
      ∫ y in Gᶜ, ∫ x in G, |f x - f y| * |g x| * supportGrid h x y ∂μ ∂μ := by
    refine setIntegral_mono_on h_raw_int.integral_prod_right h_sub_prod_int.integral_prod_right
      hG.compl fun y _ ↦ (le_abs_self _).trans (abs_integral_le_integral_abs.trans ?_)
    refine setIntegral_mono_on
      ((hg.abs.restrict.const_mul 2).mono' (by fun_prop : Measurable _).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          simpa only [Real.norm_eq_abs, abs_abs] using
            abs_sub_add_abs_mul_le (hf_bd x) (hf_bd y) (hh_bd y)))
      ((hg.abs.restrict.const_mul 2).mono'
        (((by fun_prop : Measurable fun x ↦ |f x - f y| * |g x|).mul
          (h_grid_meas.comp measurable_prodMk_right)).aestronglyMeasurable)
        (ae_of_all _ fun x ↦ abs_sub_mul_grid_le (hf_bd x) (hf_bd y)
          (supportGrid_nonneg h x y) (supportGrid_le_one h x y)))
      hG fun x _ ↦ ?_
    rw [abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    rw [supportGrid_apply]; split_ifs with hxy <;>
      [exact hh_bd y; simp [not_not.mp (not_or.mp hxy).2]]
  have h_swap : Integrable (Function.uncurry fun y x ↦ |f x - f y| * |g x| * supportGrid h x y)
      ((μ.restrict Gᶜ).prod (μ.restrict G)) := h_sub_prod_int.swap
  refine h2.trans_eq ((integral_integral_swap h_swap).trans ?_)
  exact setIntegral_congr_fun hG fun y _ ↦ setIntegral_congr_fun hG.compl fun x _ ↦ by
    rw [supportGrid_symm, abs_sub_comm]

private theorem oscIntegral_compl_add_le_of_measurable {μ : Measure Ω} [IsFiniteMeasure μ]
    {f g h : Ω → ℝ} (hf : Measurable f) (hg_meas : Measurable g) (hh : Measurable h)
    (hg : Integrable g μ) (hg_mean : ∫ x, g x ∂μ = 0)
    (hf_ran : ∀ x, f x ∈ ({-1, 0, 1} : Set ℝ)) (hh_bd : ∀ x, |h x| ≤ 1) :
    oscIntegral μ (supportSet g)ᶜ (supportSet g) f g h +
        oscIntegral μ (supportSet g) (supportSet g)ᶜ f g h ≤
      2 * ∫ y in supportSet g, ∫ x in (supportSet g)ᶜ,
        |g y| * supportGrid f x y * supportGrid h x y ∂μ ∂μ := by
  let G := supportSet g
  have hG : MeasurableSet G := measurableSet_supportSet hg_meas
  have hf_bd : ∀ x, |f x| ≤ 1 := fun x ↦ abs_le_one_of_mem_values (hf_ran x)
  have h_h_le : ∀ x y, |h y| ≤ supportGrid h x y := fun x y ↦ by
    rw [supportGrid_apply]; split_ifs with hxy <;>
      [exact hh_bd y; simp [not_not.mp (not_or.mp hxy).2]]
  have h_prod_int : ∀ (φ : Ω → Ω → ℝ),
      Measurable (Function.uncurry φ) → (∀ y x, ‖φ y x‖ ≤ 2 * |g y|) →
      Integrable (Function.uncurry φ) ((μ.restrict G).prod (μ.restrict Gᶜ)) := fun φ hφ hle ↦
    Integrable.mono' ((hg.abs.const_mul 2).comp_fst (μ.restrict Gᶜ) |>.mono_measure
      (Measure.prod_mono Measure.restrict_le_self le_rfl)) hφ.aestronglyMeasurable
      (ae_of_all _ fun p ↦ hle p.1 p.2)
  have h_grid_meas : Measurable (Function.uncurry (supportGrid h)) := measurable_supportGrid hh
  have h_sub_symm_int := h_prod_int (fun y x ↦ |f x - f y| * |g y| * supportGrid h x y)
    ((by fun_prop : Measurable fun p : Ω × Ω ↦ |f p.2 - f p.1| * |g p.1|).mul
      (h_grid_meas.comp measurable_swap)) fun y x ↦ by
      rw [abs_sub_comm]; exact abs_sub_mul_grid_le (hf_bd y) (hf_bd x)
        (supportGrid_nonneg h x y) (supportGrid_le_one h x y)
  have h_add_prod_int := h_prod_int (fun y x ↦ |f x + f y| * |g y| * supportGrid h x y)
    ((by fun_prop : Measurable fun p : Ω × Ω ↦ |f p.2 + f p.1| * |g p.1|).mul
      (h_grid_meas.comp measurable_swap)) fun y x ↦
      abs_add_mul_grid_le (hf_bd x) (hf_bd y) (supportGrid_nonneg h x y) (supportGrid_le_one h x y)
  have hI1 : oscIntegral μ Gᶜ G f g h ≤
      ∫ y in G, ∫ x in Gᶜ, |f x - f y| * |g y| * supportGrid h x y ∂μ ∂μ :=
    oscIntegral_compl_left_le_of_measurable hf hg_meas hh hg hg_mean hf_bd hh_bd
  have hI2 : oscIntegral μ G Gᶜ f g h ≤
      ∫ y in G, ∫ x in Gᶜ, |f x + f y| * |g y| * supportGrid h x y ∂μ ∂μ := by
    rw [oscIntegral_def]
    have h_raw_int := h_prod_int (fun y x ↦ -(f x + f y) * g y * h y) (by fun_prop) fun y x ↦ by
      simpa only [neg_mul, norm_neg] using abs_add_mul_le (hf_bd x) (hf_bd y) (hh_bd y)
    have h_eq : (∫ y in G, ∫ x in Gᶜ, (f x + f y) * (g x - g y) * h y ∂μ ∂μ) =
        ∫ y in G, ∫ x in Gᶜ, -(f x + f y) * g y * h y ∂μ ∂μ :=
      setIntegral_congr_fun hG fun y _ ↦ setIntegral_congr_fun hG.compl fun x hx ↦ by
        have hgx : g x = 0 := by simpa only [G, mem_compl_iff, mem_supportSet_iff, not_not] using hx
        rw [hgx]; ring
    rw [h_eq]
    refine setIntegral_mono_on h_raw_int.integral_prod_left h_add_prod_int.integral_prod_left
      hG fun y _ ↦ setIntegral_mono_on
        ((integrableOn_const (C := 2 * |g y|)).mono'
          (by fun_prop : Measurable _).aestronglyMeasurable
          (ae_of_all _ fun x ↦ by
            simpa only [neg_mul, norm_neg] using abs_add_mul_le (hf_bd x) (hf_bd y) (hh_bd y)))
        ((integrableOn_const (C := 2 * |g y|)).mono'
          (((by fun_prop : Measurable fun x ↦ |f x + f y| * |g y|).mul
            (h_grid_meas.comp measurable_prodMk_right)).aestronglyMeasurable)
          (ae_of_all _ fun x ↦ abs_add_mul_grid_le (hf_bd x) (hf_bd y)
            (supportGrid_nonneg h x y) (supportGrid_le_one h x y)))
        hG.compl fun x _ ↦ ?_
    rw [neg_mul, neg_mul]
    exact (neg_le_abs _).trans (by
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (h_h_le x y) (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
  refine (add_le_add hI1 hI2).trans_eq ?_
  have hL1 : Integrable (fun y ↦ ∫ x in Gᶜ, |f x - f y| * |g y| * supportGrid h x y ∂μ)
      (μ.restrict G) := h_sub_symm_int.integral_prod_left
  have hL2 : Integrable (fun y ↦ ∫ x in Gᶜ, |f x + f y| * |g y| * supportGrid h x y ∂μ)
      (μ.restrict G) := h_add_prod_int.integral_prod_left
  rw [← integral_add hL1 hL2, ← integral_const_mul]
  refine setIntegral_congr_fun hG fun y _ ↦ ?_
  have hK1 : IntegrableOn (fun x ↦ |f x - f y| * |g y| * supportGrid h x y) Gᶜ μ :=
    (integrableOn_const (C := 2 * |g y|)).mono'
      (((by fun_prop : Measurable fun x ↦ |f x - f y| * |g y|).mul
        (h_grid_meas.comp measurable_prodMk_right)).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ abs_sub_mul_grid_le (hf_bd x) (hf_bd y)
        (supportGrid_nonneg h x y) (supportGrid_le_one h x y))
  have hK2 : IntegrableOn (fun x ↦ |f x + f y| * |g y| * supportGrid h x y) Gᶜ μ :=
    (integrableOn_const (C := 2 * |g y|)).mono'
      (((by fun_prop : Measurable fun x ↦ |f x + f y| * |g y|).mul
        (h_grid_meas.comp measurable_prodMk_right)).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ abs_add_mul_grid_le (hf_bd x) (hf_bd y)
        (supportGrid_nonneg h x y) (supportGrid_le_one h x y))
  rw [← integral_add hK1 hK2, ← integral_const_mul]
  refine setIntegral_congr_fun hG.compl fun x _ ↦ ?_
  have hid := abs_sub_add_abs_add_eq_two_mul_supportGrid (hf_ran x) (hf_ran y)
  rw [← supportGrid_apply f x y] at hid
  calc |f x - f y| * |g y| * supportGrid h x y + |f x + f y| * |g y| * supportGrid h x y
      = (|f x - f y| + |f x + f y|) * |g y| * supportGrid h x y := by ring
    _ = (2 * supportGrid f x y) * |g y| * supportGrid h x y := by rw [hid]
    _ = 2 * (|g y| * supportGrid f x y * supportGrid h x y) := by ring

/-- Cross-support bound for the bilinear oscillation integral when `f` takes values almost
everywhere in `{-1, 0, 1}`, `g ∈ L¹(μ)` has mean zero, and `|h| ≤ 1` almost everywhere. -/
theorem oscIntegral_compl_add_le {μ : Measure Ω} [IsFiniteMeasure μ] {f g h : Ω → ℝ}
    (hf_meas : AEStronglyMeasurable f μ) (hg : Integrable g μ)
    (hh_meas : AEStronglyMeasurable h μ) (hg_mean : ∫ x, g x ∂μ = 0)
    (hf_ran : ∀ᵐ x ∂μ, f x ∈ ({-1, 0, 1} : Set ℝ))
    (hh_bd : ∀ᵐ x ∂μ, |h x| ≤ 1) :
    oscIntegral μ (supportSet g)ᶜ (supportSet g) f g h +
        oscIntegral μ (supportSet g) (supportSet g)ᶜ f g h ≤
      2 * ∫ y in supportSet g, ∫ x in (supportSet g)ᶜ,
        |g y| * supportGrid f x y * supportGrid h x y ∂μ ∂μ := by
  let f₀ := hf_meas.mk f; let g₀ := hg.1.mk g; let h₀ := hh_meas.mk h
  let f₁ : Ω → ℝ := fun x ↦ if f₀ x = 1 then 1 else if f₀ x = -1 then -1 else 0
  let h₁ : Ω → ℝ := fun x ↦ if |h₀ x| ≤ 1 then h₀ x else 0
  have hf₁_meas : Measurable f₁ :=
    Measurable.ite ((measurableSet_singleton 1).preimage hf_meas.measurable_mk) measurable_const
      (Measurable.ite ((measurableSet_singleton (-1)).preimage hf_meas.measurable_mk)
        measurable_const measurable_const)
  have hh₁_meas : Measurable h₁ :=
    Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
      hh_meas.measurable_mk measurable_const
  have hf_eq : f =ᵐ[μ] f₁ := by
    filter_upwards [hf_meas.ae_eq_mk, hf_ran] with x hx hrx
    rw [hx] at hrx; simp only [mem_insert_iff, mem_singleton_iff] at hrx
    rcases hrx with hrx | hrx | hrx <;> simp [f₁, f₀, hx, hrx]
  have hg_eq : g =ᵐ[μ] g₀ := hg.1.ae_eq_mk
  have hh_eq : h =ᵐ[μ] h₁ := by
    filter_upwards [hh_meas.ae_eq_mk, hh_bd] with x hx hbx
    rw [hx] at hbx; simp [h₁, h₀, hx, hbx]
  have hG_ae : (supportSet g : Set Ω) =ᵐ[μ] supportSet g₀ :=
    hg_eq.mono fun x hx ↦ by simp [supportSet, hx]
  have hmain := oscIntegral_compl_add_le_of_measurable hf₁_meas hg.1.measurable_mk hh₁_meas
    (hg.congr hg_eq) ((integral_congr_ae hg_eq).symm.trans hg_mean)
    (fun x ↦ by simp only [f₁, mem_insert_iff, mem_singleton_iff]; split_ifs <;> norm_num)
    (fun x ↦ by dsimp [h₁]; split_ifs with hx <;> [exact hx; norm_num])
  have hLHS : oscIntegral μ (supportSet g)ᶜ (supportSet g) f g h +
        oscIntegral μ (supportSet g) (supportSet g)ᶜ f g h =
      oscIntegral μ (supportSet g₀)ᶜ (supportSet g₀) f₁ g₀ h₁ +
        oscIntegral μ (supportSet g₀) (supportSet g₀)ᶜ f₁ g₀ h₁ := by
    rw [oscIntegral_congr_ae hf_eq hg_eq hh_eq, oscIntegral_congr_ae hf_eq hg_eq hh_eq,
      oscIntegral_def, oscIntegral_def, oscIntegral_def, oscIntegral_def,
      Measure.restrict_congr_set hG_ae, Measure.restrict_congr_set hG_ae.compl]
  have hRHS : (∫ y in supportSet g, ∫ x in (supportSet g)ᶜ,
        |g y| * supportGrid f x y * supportGrid h x y ∂μ ∂μ) =
      ∫ y in supportSet g₀, ∫ x in (supportSet g₀)ᶜ,
        |g₀ y| * supportGrid f₁ x y * supportGrid h₁ x y ∂μ ∂μ := by
    rw [Measure.restrict_congr_set hG_ae, Measure.restrict_congr_set hG_ae.compl]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hf_eq, ae_restrict_of_ae hg_eq,
      ae_restrict_of_ae hh_eq] with y hfy hgy hhy
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hf_eq, ae_restrict_of_ae hh_eq] with x hfx hhx
    simp only [supportGrid_apply, hfx, hfy, hhx, hhy, hgy]
  rwa [hLHS, hRHS]

end CrossSupportLemma

section NineCellShift

private def cellVal : Fin 3 → ℝ := ![-1, 0, 1]

private theorem cellVal_rev (i : Fin 3) : cellVal (Fin.rev i) = -cellVal i := by
  fin_cases i <;> simp [cellVal]

private theorem sum_fin3_rev (f : Fin 3 → ℝ) : ∑ i : Fin 3, f (Fin.rev i) = ∑ i : Fin 3, f i := by
  simp only [Fin.sum_univ_three]
  change f 2 + f 1 + f 0 = f 0 + f 1 + f 2; ring

private def grid3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℝ) (i j : Fin 3) : ℝ :=
  if i = 0 then if j = 0 then a00 else if j = 1 then a01 else a02
  else if i = 1 then if j = 0 then a10 else if j = 1 then a11 else a12
  else if j = 0 then a20 else if j = 1 then a21 else a22

private theorem sum_grid3_le {p f c : Fin 3 → Fin 3 → ℝ} {B rem k : ℝ}
    (hp : ∀ i j, 0 ≤ p i j) (hsum : ∑ i, ∑ j, p i j = 1)
    (hle : ∀ i j, f i j ≤ c i j) (hrem : 0 ≤ rem)
    (hid : B - (∑ i, ∑ j, p i j * c i j) - rem = k * ((∑ i, ∑ j, p i j) - 1)) :
    ∑ i, ∑ j, p i j * f i j ≤ B := by
  have h1 : ∑ i, ∑ j, p i j * f i j ≤ ∑ i, ∑ j, p i j * c i j :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (hle i j) (hp i j)
  rw [hsum, sub_self, mul_zero, sub_eq_zero] at hid
  linarith

private theorem abs_cell_shift_F_le_two {α β : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (i j : Fin 3) :
    |(β * cellVal i - α * cellVal j - cellVal i * cellVal j) - max (α + β - 1) (-α)| ≤ 2 := by
  rw [abs_le]; rcases le_or_gt (2 * α + β) 1 with h | h
  · rw [max_eq_right (by linarith)]; fin_cases i <;> fin_cases j <;> dsimp [cellVal] <;>
      constructor <;> linarith
  · rw [max_eq_left (by linarith)]; fin_cases i <;> fin_cases j <;> dsimp [cellVal] <;>
      constructor <;> linarith

private theorem abs_cell_shift_H_le_two {α β : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (i j : Fin 3) :
    |(β * cellVal i - α * cellVal j - cellVal i * cellVal j) - min (1 + α - β) β| ≤ 2 := by
  rw [abs_le]; rcases le_or_gt (2 * β - α) 1 with h | h
  · rw [min_eq_right (by linarith)]; fin_cases i <;> fin_cases j <;> dsimp [cellVal] <;>
      constructor <;> linarith
  · rw [min_eq_left (by linarith)]; fin_cases i <;> fin_cases j <;> dsimp [cellVal] <;>
      constructor <;> linarith

private theorem row_col_le_one (p : Fin 3 → Fin 3 → ℝ) (hp : ∀ i j, 0 ≤ p i j)
    (hsum : ∑ i, ∑ j, p i j = 1) :
    (∑ i, ∑ j, p i j * cellVal i) ≤ 1 ∧ (∑ i, ∑ j, p i j * cellVal j) ≤ 1 := by
  have hs : p 0 0 + p 0 1 + p 0 2 + p 1 0 + p 1 1 + p 1 2 + p 2 0 + p 2 1 + p 2 2 = 1 := by
    simpa [Fin.sum_univ_three, add_assoc] using hsum
  have hp00 := hp 0 0; have hp01 := hp 0 1; have hp02 := hp 0 2
  have hp10 := hp 1 0; have hp11 := hp 1 1; have hp12 := hp 1 2
  have hp20 := hp 2 0; have hp21 := hp 2 1; have hp22 := hp 2 2
  simp only [Fin.sum_univ_three, cellVal, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  constructor <;> linarith

private theorem exists_shift_F_of_nonneg (p : Fin 3 → Fin 3 → ℝ)
    (hp : ∀ i j, 0 ≤ p i j) (hsum : ∑ i : Fin 3, ∑ j : Fin 3, p i j = 1)
    (hα0 : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, p i j * cellVal i)
    (hβ0 : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, p i j * cellVal j) :
    let α := ∑ i : Fin 3, ∑ j : Fin 3, p i j * cellVal i
    let β := ∑ i : Fin 3, ∑ j : Fin 3, p i j * cellVal j
    let ψ := fun i j ↦ β * cellVal i - α * cellVal j - cellVal i * cellVal j
    let μF := ∑ j : Fin 3, (p 0 j + p 2 j)
    ∃ γ : ℝ, (∀ i j, |ψ i j - γ| ≤ 2) ∧
      ∑ i : Fin 3, ∑ j : Fin 3, p i j * |ψ i j - γ| ≤ 2 * μF := by
  intro α β ψ μF
  obtain ⟨hα1, hβ1⟩ := row_col_le_one p hp hsum
  have hp00 := hp 0 0; have hp01 := hp 0 1; have hp02 := hp 0 2
  have hp10 := hp 1 0; have hp11 := hp 1 1; have hp21 := hp 2 1; have hp22 := hp 2 2
  refine ⟨max (α + β - 1) (-α), abs_cell_shift_F_le_two hα0 hα1 hβ0 hβ1, ?_⟩
  rcases le_or_gt (2 * α + β) 1 with h_branch | h_branch
  · rw [max_eq_right (by linarith)]
    refine sum_grid3_le hp hsum (c := grid3 (1 + β - 2 * α) (α + β) (1 - β)
      (2 * α) α 0 (1 + 2 * α + β) (α + β) (1 - β))
      (rem := (2 * (1 - β) + 4 * α) * p 0 0 + (3 - 2 * β) * p 0 1 +
        2 * p 0 2 + p 2 1 + 2 * β * p 2 2)
      (k := p 0 0 + p 0 1 + p 0 2 - p 2 0 - p 2 1 - p 2 2)
      (fun i j ↦ by
        fin_cases i <;> fin_cases j <;> dsimp [ψ, cellVal, grid3] <;>
          rw [abs_le] <;> constructor <;> linarith)
      (by
        have : 0 ≤ 1 - β := by linarith
        have : 0 ≤ 3 - 2 * β := by linarith
        positivity)
      (by dsimp [μF, α, β]; simp [Fin.sum_univ_three, grid3, cellVal]; ring)
  · rw [max_eq_left (by linarith)]
    rcases le_or_gt (α + β) 1 with h_ab | h_ab
    · refine sum_grid3_le hp hsum (c := grid3 (2 * β) (1 - α) (2 - 2 * α - 2 * β)
        (1 - β) (1 - α - β) (2 * α + β - 1) 2 (1 - α) (2 * α))
        (rem := (4 - 3 * β) * p 0 0 + (2 + 2 * α) * p 0 1 + (4 * α + 3 * β) * p 0 2 +
          2 * α * p 2 1 + β * (3 * p 0 0 + 2 * p 1 0 + 2 * p 0 1 + p 1 1 + p 0 2) +
          (2 * α + β - 1) * p 1 1)
        (k := 2 * p 0 0 + p 0 1 + p 1 0 - p 1 2 - p 2 1 - 2 * p 2 2)
        (fun i j ↦ by
          fin_cases i <;> fin_cases j <;> dsimp [ψ, cellVal, grid3] <;>
            rw [abs_le] <;> constructor <;> linarith)
        (by
          have : 0 ≤ 4 - 3 * β := by linarith
          have : 0 ≤ 2 * α + β - 1 := by linarith
          positivity)
        (by dsimp [μF, α, β]; simp [Fin.sum_univ_three, grid3, cellVal]; ring)
    · refine sum_grid3_le hp hsum (c := grid3 (2 * β) (α + 2 * β - 1) (2 * α + 2 * β - 2)
        (1 - β) (α + β - 1) (2 * α + β - 1) 2 (1 - α) (2 * α))
        (rem := (4 - 3 * β) * p 0 0 + (4 - 2 * β) * p 0 1 + (4 - β) * p 0 2 + 2 * α * p 2 1 +
          β * (3 * p 0 0 + 2 * p 1 0 + 2 * p 0 1 + p 1 1 + p 0 2) + (1 - β) * p 1 1)
        (k := 2 * p 0 0 + p 0 1 + p 1 0 - p 1 2 - p 2 1 - 2 * p 2 2)
        (fun i j ↦ by
          fin_cases i <;> fin_cases j <;> dsimp [ψ, cellVal, grid3] <;>
            rw [abs_le] <;> constructor <;> linarith)
        (by
          have : 0 ≤ 4 - 3 * β := by linarith
          have : 0 ≤ 4 - 2 * β := by linarith
          have : 0 ≤ 4 - β := by linarith
          have : 0 ≤ 1 - β := by linarith
          positivity)
        (by dsimp [μF, α, β]; simp [Fin.sum_univ_three, grid3, cellVal]; ring)

private theorem exists_shift_H_of_nonneg (p : Fin 3 → Fin 3 → ℝ)
    (hp : ∀ i j, 0 ≤ p i j) (hsum : ∑ i : Fin 3, ∑ j : Fin 3, p i j = 1)
    (hα0 : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, p i j * cellVal i)
    (hβ0 : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, p i j * cellVal j) :
    let α := ∑ i : Fin 3, ∑ j : Fin 3, p i j * cellVal i
    let β := ∑ i : Fin 3, ∑ j : Fin 3, p i j * cellVal j
    let ψ := fun i j ↦ β * cellVal i - α * cellVal j - cellVal i * cellVal j
    let μH := ∑ i : Fin 3, (p i 0 + p i 2)
    ∃ γ : ℝ, (∀ i j, |ψ i j - γ| ≤ 2) ∧
      ∑ i : Fin 3, ∑ j : Fin 3, p i j * |ψ i j - γ| ≤ 2 * μH := by
  intro α β ψ μH
  obtain ⟨hα1, hβ1⟩ := row_col_le_one p hp hsum
  have hp00 := hp 0 0; have hp02 := hp 0 2; have hp10 := hp 1 0
  have hp11 := hp 1 1; have hp12 := hp 1 2; have hp20 := hp 2 0
  have hp21 := hp 2 1; have hp22 := hp 2 2
  refine ⟨min (1 + α - β) β, abs_cell_shift_H_le_two hα0 hα1 hβ0 hβ1, ?_⟩
  rcases le_or_gt (2 * β - α) 1 with h_branch | h_branch
  · rw [min_eq_right (by linarith)]
    have h32a : 0 ≤ 3 - 2 * α := by linarith
    have h22a : 0 ≤ 2 - 2 * α := by linarith
    rcases le_or_gt (α + 2 * β) 1 with h_ab | h_ab
    · refine sum_grid3_le hp hsum (c := grid3 (1 + 2 * β - α) (2 * β) (1 - α - 2 * β)
        (α + β) β (α + β) (1 + α) 0 (1 + α))
        (rem := 2 * p 0 0 + (2 * α + 4 * β) * p 0 2 + (3 - 2 * α) * p 1 0 +
          p 1 2 + (2 - 2 * α) * p 2 0)
        (k := p 0 0 + p 1 0 + p 2 0 - p 0 2 - p 1 2 - p 2 2)
        (fun i j ↦ by
          fin_cases i <;> fin_cases j <;> dsimp [ψ, cellVal, grid3] <;>
            rw [abs_le] <;> constructor <;> linarith)
        (by positivity)
        (by dsimp [μH, α, β]; simp [Fin.sum_univ_three, grid3, cellVal]; ring)
    · refine sum_grid3_le hp hsum (c := grid3 (1 + 2 * β - α) (2 * β) (α + 2 * β - 1)
        (α + β) β (α + β) (1 + α) 0 (1 + α))
        (rem := 2 * p 0 0 + 2 * p 0 2 + (3 - 2 * α) * p 1 0 + p 1 2 + (2 - 2 * α) * p 2 0)
        (k := p 0 0 + p 1 0 + p 2 0 - p 0 2 - p 1 2 - p 2 2)
        (fun i j ↦ by
          fin_cases i <;> fin_cases j <;> dsimp [ψ, cellVal, grid3] <;>
            rw [abs_le] <;> constructor <;> linarith)
        (by positivity)
        (by dsimp [μH, α, β]; simp [Fin.sum_univ_three, grid3, cellVal]; ring)
  · rw [min_eq_left (by linarith)]
    refine sum_grid3_le hp hsum (c := grid3 2 (1 + α) (2 * α) (1 - β) (1 + α - β)
      (1 + 2 * α - β) (2 * β) (2 * β - α - 1) (2 + 2 * α - 2 * β))
      (rem := (2 + 2 * α) * p 0 0 + (2 - 2 * α) * p 0 2 + (2 + 2 * α + 2 * β) * p 1 0 +
        (2 * β - 1) * p 1 1 + (2 * β - 2 * α) * p 1 2 + (2 + 2 * α) * p 2 0 +
        2 * α * p 2 1 + 2 * (2 * β - α - 1) * p 2 2)
      (k := 2 * p 0 0 + p 0 1 + p 1 0 - p 1 2 - p 2 1 - 2 * p 2 2)
      (fun i j ↦ by
        fin_cases i <;> fin_cases j <;> dsimp [ψ, cellVal, grid3] <;>
          rw [abs_le] <;> constructor <;> linarith)
      (by
        have : 0 ≤ 2 - 2 * α := by linarith
        have : 0 ≤ 2 * β - 1 := by linarith
        have : 0 ≤ 2 * β - 2 * α := by linarith
        have : 0 ≤ 2 * β - α - 1 := by linarith
        positivity)
      (by dsimp [μH, α, β]; simp [Fin.sum_univ_three, grid3, cellVal]; ring)

private theorem exists_shift_abs_le_two_and_sum_le_of_nonneg (p : Fin 3 → Fin 3 → ℝ)
    (hp : ∀ i j, 0 ≤ p i j) (hsum : ∑ i : Fin 3, ∑ j : Fin 3, p i j = 1)
    (hα : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, p i j * cellVal i)
    (hβ : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, p i j * cellVal j) :
    let α := ∑ i : Fin 3, ∑ j : Fin 3, p i j * cellVal i
    let β := ∑ i : Fin 3, ∑ j : Fin 3, p i j * cellVal j
    let ψ := fun i j ↦ β * cellVal i - α * cellVal j - cellVal i * cellVal j
    ∃ γ : ℝ, (∀ i j, |ψ i j - γ| ≤ 2) ∧
      ∑ i : Fin 3, ∑ j : Fin 3, p i j * |ψ i j - γ| ≤
        2 * min (∑ j : Fin 3, (p 0 j + p 2 j)) (∑ i : Fin 3, (p i 0 + p i 2)) := by
  intro α β ψ
  rcases le_total (∑ j : Fin 3, (p 0 j + p 2 j)) (∑ i : Fin 3, (p i 0 + p i 2)) with hFH | hHF
  · rw [min_eq_left hFH]; exact exists_shift_F_of_nonneg p hp hsum hα hβ
  · rw [min_eq_right hHF]; exact exists_shift_H_of_nonneg p hp hsum hα hβ

private theorem exists_shift_abs_le_two_and_sum_le_of_nonneg_col (p : Fin 3 → Fin 3 → ℝ)
    (hp : ∀ i j, 0 ≤ p i j) (hsum : ∑ i : Fin 3, ∑ j : Fin 3, p i j = 1)
    (hβ : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, p i j * cellVal j) :
    let α := ∑ i : Fin 3, ∑ j : Fin 3, p i j * cellVal i
    let β := ∑ i : Fin 3, ∑ j : Fin 3, p i j * cellVal j
    let ψ := fun i j ↦ β * cellVal i - α * cellVal j - cellVal i * cellVal j
    ∃ γ : ℝ, (∀ i j, |ψ i j - γ| ≤ 2) ∧
      ∑ i : Fin 3, ∑ j : Fin 3, p i j * |ψ i j - γ| ≤
        2 * min (∑ j : Fin 3, (p 0 j + p 2 j)) (∑ i : Fin 3, (p i 0 + p i 2)) := by
  intro α β ψ
  rcases le_total 0 α with hα | hα
  · exact exists_shift_abs_le_two_and_sum_le_of_nonneg p hp hsum hα hβ
  · let p' : Fin 3 → Fin 3 → ℝ := fun i j ↦ p (Fin.rev i) j
    have hsum' : ∑ i, ∑ j, p' i j = 1 := (sum_fin3_rev fun i ↦ ∑ j, p i j).trans hsum
    have hα' : ∑ i, ∑ j, p' i j * cellVal i = -α := by
      simp [p', α, Fin.sum_univ_three, cellVal]; ring
    have hβ' : ∑ i, ∑ j, p' i j * cellVal j = β := by
      simp [p', β, Fin.sum_univ_three, cellVal]; ring
    have hμF' : ∑ j, (p' 0 j + p' 2 j) = ∑ j, (p 0 j + p 2 j) := by
      simp [p', Fin.sum_univ_three]; ring
    have hμH' : ∑ i, (p' i 0 + p' i 2) = ∑ i, (p i 0 + p i 2) := by
      simp [p', Fin.sum_univ_three]; ring
    obtain ⟨γ, hγ1, hγ2⟩ := exists_shift_abs_le_two_and_sum_le_of_nonneg p'
      (fun i j ↦ hp (Fin.rev i) j) hsum' (by rw [hα']; linarith) (by rw [hβ']; exact hβ)
    have hψ : ∀ i j, (∑ i', ∑ j', p' i' j' * cellVal j') * cellVal (Fin.rev i) -
        (∑ i', ∑ j', p' i' j' * cellVal i') * cellVal j - cellVal (Fin.rev i) * cellVal j =
        -ψ i j := fun i j ↦ by rw [hβ', hα', cellVal_rev]; dsimp [ψ]; ring
    refine ⟨-γ, fun i j ↦ ?_, ?_⟩
    · have h1 := hγ1 (Fin.rev i) j; dsimp only at h1; rw [hψ i j] at h1
      rw [sub_neg_eq_add, ← abs_neg]; simpa only [neg_add_rev, ← sub_eq_neg_add] using h1
    · rw [hμF', hμH'] at hγ2
      let g : Fin 3 → ℝ := fun i ↦ ∑ j, p' i j *
        |((∑ i', ∑ j', p' i' j' * cellVal j') * cellVal i -
          (∑ i', ∑ j', p' i' j' * cellVal i') * cellVal j - cellVal i * cellVal j) - γ|
      refine ( Eq.trans ?_ (sum_fin3_rev g) ).trans_le hγ2
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [p']; rw [Fin.rev_rev, hψ i j, show |ψ i j - -γ| = |-ψ i j - γ| from by
        rw [← abs_neg]; congr 1; ring]

private theorem exists_shift_abs_le_two_and_sum_le (p : Fin 3 → Fin 3 → ℝ)
    (hp : ∀ i j, 0 ≤ p i j) (hsum : ∑ i : Fin 3, ∑ j : Fin 3, p i j = 1) :
    let α := ∑ i : Fin 3, ∑ j : Fin 3, p i j * cellVal i
    let β := ∑ i : Fin 3, ∑ j : Fin 3, p i j * cellVal j
    let ψ := fun i j ↦ β * cellVal i - α * cellVal j - cellVal i * cellVal j
    let μF := ∑ j : Fin 3, (p 0 j + p 2 j)
    let μH := ∑ i : Fin 3, (p i 0 + p i 2)
    ∃ γ : ℝ, (∀ i j, |ψ i j - γ| ≤ 2) ∧
      ∑ i : Fin 3, ∑ j : Fin 3, p i j * |ψ i j - γ| ≤ 2 * min μF μH := by
  intro α β ψ μF μH
  rcases le_total 0 β with hβ | hβ
  · exact exists_shift_abs_le_two_and_sum_le_of_nonneg_col p hp hsum hβ
  · let p' : Fin 3 → Fin 3 → ℝ := fun i j ↦ p i (Fin.rev j)
    have hsum' : ∑ i, ∑ j, p' i j = 1 :=
      (Finset.sum_congr rfl fun i _ ↦ sum_fin3_rev fun j ↦ p i j).trans hsum
    have hα' : ∑ i, ∑ j, p' i j * cellVal i = α := by
      simp [p', α, Fin.sum_univ_three, cellVal]; ring
    have hβ' : ∑ i, ∑ j, p' i j * cellVal j = -β := by
      simp [p', β, Fin.sum_univ_three, cellVal]; ring
    have hμF' : ∑ j, (p' 0 j + p' 2 j) = μF := by simp [p', μF, Fin.sum_univ_three]; ring
    have hμH' : ∑ i, (p' i 0 + p' i 2) = μH := by simp [p', μH, Fin.sum_univ_three]; ring
    obtain ⟨γ, hγ1, hγ2⟩ := exists_shift_abs_le_two_and_sum_le_of_nonneg_col p'
      (fun i j ↦ hp i (Fin.rev j)) hsum' (by rw [hβ']; linarith)
    have hψ : ∀ i j, (∑ i', ∑ j', p' i' j' * cellVal j') * cellVal i -
        (∑ i', ∑ j', p' i' j' * cellVal i') * cellVal (Fin.rev j) -
        cellVal i * cellVal (Fin.rev j) = -ψ i j := fun i j ↦ by
      rw [hβ', hα', cellVal_rev]; dsimp [ψ]; ring
    refine ⟨-γ, fun i j ↦ ?_, ?_⟩
    · have h1 := hγ1 i (Fin.rev j); dsimp only at h1; rw [hψ i j] at h1
      rw [sub_neg_eq_add, ← abs_neg]; simpa only [neg_add_rev, ← sub_eq_neg_add] using h1
    · rw [hμF', hμH'] at hγ2
      let g : Fin 3 → Fin 3 → ℝ := fun i j ↦ p' i j *
        |((∑ i', ∑ j', p' i' j' * cellVal j') * cellVal i -
          (∑ i', ∑ j', p' i' j' * cellVal i') * cellVal j - cellVal i * cellVal j) - γ|
      refine (Eq.trans ?_ (Finset.sum_congr rfl fun i _ ↦ sum_fin3_rev (g i))).trans_le hγ2
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [g, p']; rw [Fin.rev_rev, hψ i j, show |ψ i j - -γ| = |-ψ i j - γ| from by
        rw [← abs_neg]; congr 1; ring]

end NineCellShift

section DiscreteRearrangement
variable {Ω : Type*} [MeasurableSpace Ω]

private theorem ofReal_abs_aemeasurable {μ : Measure Ω} {f : Ω → ℝ}
    (hf : AEStronglyMeasurable f μ) : AEMeasurable (fun x ↦ ENNReal.ofReal |f x|) μ :=
  (funext fun x ↦ (Real.eNorm_eq_ofReal_abs (f x)).symm) ▸ hf.eNorm

private theorem decreasingRearrangement_lt_top_of_integrable {μ : Measure Ω}
    {g : Ω → ℝ} (hg : Integrable g μ) {t : ℝ} (ht : 0 < t) :
    μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |g x|) t < ⊤ := by
  have hanti := μ.antitone_decreasingRearrangement (fun x ↦ ENNReal.ofReal |g x|)
  have hle1 : ENNReal.ofReal t * μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |g x|) t ≤
      ∫⁻ s in Ioc 0 t, μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |g x|) s := by
    calc ENNReal.ofReal t * μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |g x|) t
        = ∫⁻ _ in Ioc 0 t, μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |g x|) t := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]
      _ ≤ ∫⁻ s in Ioc 0 t, μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |g x|) s :=
          setLIntegral_mono' measurableSet_Ioc fun s hs ↦ hanti hs.2
  have hle2 : (∫⁻ s in Ioc 0 t, μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |g x|) s) ≤
      ∫⁻ x, ENNReal.ofReal |g x| ∂μ :=
    (lintegral_mono_set Ioc_subset_Ioi_self).trans_eq
      (μ.lintegral_decreasingRearrangement (ofReal_abs_aemeasurable hg.1))
  have hfin : ∫⁻ x, ENNReal.ofReal |g x| ∂μ < ⊤ := by
    simp_rw [← Real.eNorm_eq_ofReal_abs]; exact hasFiniteIntegral_iff_eNorm.mp hg.2
  have hprod := (hle1.trans hle2).trans_lt hfin
  by_contra htop; rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr ht).ne'] at hprod; exact lt_irrefl ⊤ hprod

private abbrev absRearr (μ : Measure Ω) (f : Ω → ℝ) (t : ℝ) : ℝ :=
  (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |f x|) t).toReal

private theorem integrableOn_decreasingRearrangement_of_integrable {μ : Measure Ω}
    {g : Ω → ℝ} (hg : Integrable g μ) : IntegrableOn (absRearr μ g) (Ioi 0) := by
  refine ⟨(μ.measurable_decreasingRearrangement _).ennreal_toReal.aestronglyMeasurable, ?_⟩
  change (∫⁻ s in Ioi (0 : ℝ), ‖absRearr μ g s‖ₑ) < ⊤
  rw [setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by
      rw [Real.eNorm_of_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (decreasingRearrangement_lt_top_of_integrable hg hs).ne],
    μ.lintegral_decreasingRearrangement (ofReal_abs_aemeasurable hg.1)]
  simp_rw [← Real.eNorm_eq_ofReal_abs]; exact hasFiniteIntegral_iff_eNorm.mp hg.2

private theorem decreasingRearrangement_ofReal_abs_values {μ : Measure Ω}
    {f : Ω → ℝ} (hf_ran : ∀ x, f x ∈ ({-1, 0, 1} : Set ℝ)) (t : ℝ) :
    μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |f x|) t =
      if ENNReal.ofReal t < μ (supportSet f) then 1 else 0 := by
  have hind : (fun x ↦ ENNReal.ofReal |f x|) = (supportSet f).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    ext x; by_cases hx : x ∈ supportSet f
    · have hr := hf_ran x; simp only [mem_insert_iff, mem_singleton_iff] at hr
      rcases hr with hr | hr | hr
      · simp [hx, hr]
      · exact absurd hr hx
      · simp [hx, hr]
    · simp [hx, not_not.mp hx]
  rw [hind, μ.decreasingRearrangement_indicator]

private theorem oscIntegral_univ_eq_integral_mul_phi {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f g h : Ω → ℝ} (hf : Measurable f) (hh : Measurable h) (hg : Integrable g μ)
    (hg_mean : ∫ x, g x ∂μ = 0) (hf_bd : ∀ x, |f x| ≤ 1) (hh_bd : ∀ x, |h x| ≤ 1) :
    oscIntegral μ univ univ f g h =
      ∫ ω, g ω * ((∫ y, h y ∂μ) * f ω - (∫ x, f x ∂μ) * h ω - f ω * h ω) ∂μ := by
  let α : ℝ := ∫ x, f x ∂μ; let β : ℝ := ∫ y, h y ∂μ
  have hf_int : Integrable f μ :=
    Integrable.of_mem_Icc (-1) 1 hf.aemeasurable (ae_of_all _ fun x ↦ abs_le.mp (hf_bd x))
  have hh_int : Integrable h μ :=
    Integrable.of_mem_Icc (-1) 1 hh.aemeasurable (ae_of_all _ fun x ↦ abs_le.mp (hh_bd x))
  have hfg_int : Integrable (fun x ↦ f x * g x) μ :=
    hg.abs.mono' (hf.aestronglyMeasurable.mul hg.1) (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hf_bd x))
  have hgh_int : Integrable (fun y ↦ g y * h y) μ :=
    hg.abs.mono' (hg.1.mul hh.aestronglyMeasurable) (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hh_bd y))
  have hfgh_int : Integrable (fun y ↦ f y * g y * h y) μ :=
    hg.abs.mono' ((hf.aestronglyMeasurable.mul hg.1).mul hh.aestronglyMeasurable)
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        exact (mul_le_mul (mul_le_mul_of_nonneg_right (hf_bd y) (abs_nonneg _)) (hh_bd y)
          (abs_nonneg _) (by positivity)).trans_eq (by ring))
  rw [oscIntegral_def, Measure.restrict_univ]
  have h_inner : ∀ y, (∫ x, (f x + f y) * (g x - g y) * h y ∂μ) =
      h y * ∫ x, f x * g x ∂μ - α * (g y * h y) - f y * g y * h y := fun y ↦ by
    rw [show (fun x ↦ (f x + f y) * (g x - g y) * h y) =
        fun x ↦ h y * (f x * g x) + (f y * h y) * g x - (g y * h y) * f x -
          (fun _ ↦ f y * g y * h y) x by ext x; ring,
      integral_sub, integral_sub, integral_add]
    · simp only [integral_const_mul, integral_const, smul_eq_mul, probReal_univ, one_mul,
        hg_mean, mul_zero, add_zero]; dsimp [α]; ring
    · exact hfg_int.const_mul _
    · exact hg.const_mul _
    · exact (hfg_int.const_mul _).add (hg.const_mul _)
    · exact hf_int.const_mul _
    · exact ((hfg_int.const_mul _).add (hg.const_mul _)).sub (hf_int.const_mul _)
    · exact integrable_const _
  simp_rw [h_inner]
  have hI1 : Integrable (fun y ↦ h y * ∫ x, f x * g x ∂μ) μ := hh_int.mul_const _
  have hI2 : Integrable (fun y ↦ α * (g y * h y)) μ := hgh_int.const_mul α
  have hI12 : Integrable (fun y ↦ h y * ∫ x, f x * g x ∂μ - α * (g y * h y)) μ := hI1.sub hI2
  have hI3 : Integrable (fun ω ↦ β * (f ω * g ω)) μ := hfg_int.const_mul β
  have hI32 : Integrable (fun ω ↦ β * (f ω * g ω) - α * (g ω * h ω)) μ := hI3.sub hI2
  rw [integral_sub hI12 hfgh_int, integral_sub hI1 hI2, integral_mul_const, integral_const_mul,
    show (fun ω ↦ g ω * (β * f ω - α * h ω - f ω * h ω)) =
      fun ω ↦ β * (f ω * g ω) - α * (g ω * h ω) - f ω * g ω * h ω by ext ω; ring,
    integral_sub hI32 hfgh_int, integral_sub hI3 hI2, integral_const_mul, integral_const_mul]

private theorem exists_phi_shift_of_values {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f h : Ω → ℝ} (hf : Measurable f) (hh : Measurable h)
    (hf_ran : ∀ x, f x ∈ ({-1, 0, 1} : Set ℝ)) (hh_ran : ∀ x, h x ∈ ({-1, 0, 1} : Set ℝ)) :
    let Φ := fun ω ↦ (∫ y, h y ∂μ) * f ω - (∫ x, f x ∂μ) * h ω - f ω * h ω
    ∃ γ : ℝ, (∀ ω, |Φ ω - γ| ≤ 2) ∧
      ∫ ω, |Φ ω - γ| ∂μ ≤ 2 * min (μ.real (supportSet f)) (μ.real (supportSet h)) := by
  intro Φ
  let S : Fin 3 → Fin 3 → Set Ω := fun i j ↦ {ω | f ω = cellVal i ∧ h ω = cellVal j}
  have hS_meas : ∀ i j, MeasurableSet (S i j) := fun i j ↦
    (measurableSet_singleton _ |>.preimage hf).inter (measurableSet_singleton _ |>.preimage hh)
  have hS_disj : Pairwise (Function.onFun Disjoint fun p : Fin 3 × Fin 3 ↦ S p.1 p.2) := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hne; rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨h1a, h1b⟩ ⟨h2a, h2b⟩; apply hne
    have hi : i₁ = i₂ := by
      have heq := h1a.symm.trans h2a
      fin_cases i₁ <;> fin_cases i₂ <;> first | rfl | (dsimp [cellVal] at heq; norm_num at heq)
    have hj : j₁ = j₂ := by
      have heq := h1b.symm.trans h2b
      fin_cases j₁ <;> fin_cases j₂ <;> first | rfl | (dsimp [cellVal] at heq; norm_num at heq)
    exact Prod.ext hi hj
  have hS_univ : (⋃ p : Fin 3 × Fin 3, S p.1 p.2) = univ := by
    have hcell : ∀ {a : ℝ}, a ∈ ({-1, 0, 1} : Set ℝ) → ∃ i : Fin 3, a = cellVal i := by
      intro a ha; simp only [mem_insert_iff, mem_singleton_iff] at ha
      rcases ha with rfl | rfl | rfl
      · exact ⟨0, by simp [cellVal]⟩
      · exact ⟨1, by simp [cellVal]⟩
      · exact ⟨2, by simp [cellVal]⟩
    ext ω; simp only [mem_iUnion, mem_univ, iff_true, S, mem_ofPred_eq]
    obtain ⟨i, hi⟩ := hcell (hf_ran ω); obtain ⟨j, hj⟩ := hcell (hh_ran ω)
    exact ⟨(i, j), hi, hj⟩
  let p : Fin 3 → Fin 3 → ℝ := fun i j ↦ μ.real (S i j)
  have hsum_p : ∑ i, ∑ j, p i j = 1 := by
    have hpair := (measureReal_iUnion_fintype (μ := μ) hS_disj (fun q ↦ hS_meas q.1 q.2)).symm
    rw [hS_univ, probReal_univ] at hpair; simpa [p, Fintype.sum_prod_type] using hpair
  have h_part : ∀ (φ : Ω → ℝ) (c : Fin 3 → Fin 3 → ℝ),
      (∀ i j ω, ω ∈ S i j → φ ω = c i j) → ∫ ω, φ ω ∂μ = ∑ i, ∑ j, p i j * c i j := by
    intro φ c hφ
    have hsplit : φ = fun ω ↦ ∑ q ∈ (Finset.univ : Finset (Fin 3 × Fin 3)),
        (S q.1 q.2).indicator (fun _ ↦ c q.1 q.2) ω := by
      ext ω; obtain ⟨q₀, hq₀⟩ := mem_iUnion.mp (hS_univ.symm ▸ mem_univ ω)
      rw [Finset.sum_eq_single q₀ (fun q _ hne ↦
        indicator_of_notMem (Set.disjoint_left.mp (hS_disj hne.symm) hq₀) _)
        (fun hmem ↦ absurd (Finset.mem_univ q₀) hmem), indicator_of_mem hq₀]
      exact hφ q₀.1 q₀.2 ω hq₀
    rw [hsplit, integral_finsetSum _ fun q _ ↦ (integrable_const _).indicator (hS_meas q.1 q.2)]
    simp only [integral_indicator (hS_meas _ _), setIntegral_const, smul_eq_mul, p,
      Fintype.sum_prod_type]
  have hα : ∫ x, f x ∂μ = ∑ i, ∑ j, p i j * cellVal i :=
    h_part f (fun i _ ↦ cellVal i) fun _ _ _ h ↦ h.1
  have hβ : ∫ y, h y ∂μ = ∑ i, ∑ j, p i j * cellVal j :=
    h_part h (fun _ j ↦ cellVal j) fun _ _ _ h ↦ h.2
  have hF : μ.real (supportSet f) = ∑ j, (p 0 j + p 2 j) := by
    rw [← integral_indicator_one (measurableSet_supportSet hf),
      h_part _ (fun i _ ↦ if i = 1 then 0 else 1) fun i _ ω hω ↦ by
        fin_cases i <;> simp [hω.1, cellVal, supportSet]]
    simp [Fin.sum_univ_three]; ring
  have hH : μ.real (supportSet h) = ∑ i, (p i 0 + p i 2) := by
    rw [← integral_indicator_one (measurableSet_supportSet hh),
      h_part _ (fun _ j ↦ if j = 1 then 0 else 1) fun _ j ω hω ↦ by
        fin_cases j <;> simp [hω.2, cellVal, supportSet]]
    simp [Fin.sum_univ_three]
  obtain ⟨γ, hγ_bd, hγ_sum⟩ :=
    exists_shift_abs_le_two_and_sum_le p (fun _ _ ↦ measureReal_nonneg) hsum_p
  refine ⟨γ, fun ω ↦ ?_, ?_⟩
  · obtain ⟨⟨i, j⟩, hij⟩ := mem_iUnion.mp (hS_univ.symm ▸ mem_univ ω)
    have hv : Φ ω = (∑ i', ∑ j', p i' j' * cellVal j') * cellVal i -
        (∑ i', ∑ j', p i' j' * cellVal i') * cellVal j - cellVal i * cellVal j := by
      dsimp [Φ]; rw [hij.1, hij.2, hα, hβ]
    exact hv ▸ hγ_bd i j
  · rw [h_part (fun ω ↦ |Φ ω - γ|) (fun i j ↦
        |((∑ i', ∑ j', p i' j' * cellVal j') * cellVal i -
          (∑ i', ∑ j', p i' j' * cellVal i') * cellVal j - cellVal i * cellVal j) - γ|)
      fun i j ω hij ↦ by dsimp [Φ]; rw [hij.1, hij.2, hα, hβ], hF, hH]
    exact hγ_sum

private theorem oscIntegral_univ_le_two_mul_decreasingRearrangement_of_values
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f g h : Ω → ℝ}
    (hf : Measurable f) (hh : Measurable h) (hg : Integrable g μ) (hg_mean : ∫ x, g x ∂μ = 0)
    (hf_ran : ∀ x, f x ∈ ({-1, 0, 1} : Set ℝ)) (hh_ran : ∀ x, h x ∈ ({-1, 0, 1} : Set ℝ)) :
    oscIntegral μ univ univ f g h ≤
      2 * ∫ t in Ioi (0 : ℝ), absRearr μ f t * absRearr μ g t * absRearr μ h t := by
  have hf_bd : ∀ x, |f x| ≤ 1 := fun x ↦ abs_le_one_of_mem_values (hf_ran x)
  have hh_bd : ∀ x, |h x| ≤ 1 := fun x ↦ abs_le_one_of_mem_values (hh_ran x)
  let α : ℝ := ∫ x, f x ∂μ; let β : ℝ := ∫ y, h y ∂μ
  let Φ : Ω → ℝ := fun ω ↦ β * f ω - α * h ω - f ω * h ω
  have hosc_eq := oscIntegral_univ_eq_integral_mul_phi hf hh hg hg_mean hf_bd hh_bd
  obtain ⟨γ, hΦ_bd, hΦ_int_le⟩ := exists_phi_shift_of_values (μ := μ) hf hh hf_ran hh_ran
  let t : ℝ := min (μ.real (supportSet f)) (μ.real (supportSet h))
  have ht_nonneg : 0 ≤ t := le_min measureReal_nonneg measureReal_nonneg
  have h_rearr_eq : (∫ s in Ioi (0 : ℝ), absRearr μ f s * absRearr μ g s * absRearr μ h s) =
      ∫ s in Ioc 0 t, absRearr μ g s := by
    have hne_t : ∀ᵐ s ∂(volume.restrict (Ioi 0)), s ≠ t := by
      rw [ae_iff, show {a | ¬ a ≠ t} = ({t} : Set ℝ) from by ext a; simp]
      exact le_antisymm ((Measure.restrict_apply_le _ _).trans_eq Real.volume_singleton) bot_le
    have h_ae : (fun s ↦ absRearr μ f s * absRearr μ g s * absRearr μ h s) =ᵐ[
        volume.restrict (Ioi 0)] (Ioc 0 t).indicator (absRearr μ g) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hne_t] with s hs hst
      have hlt_f : ENNReal.ofReal s < μ (supportSet f) ↔ s < μ.real (supportSet f) :=
        ENNReal.ofReal_lt_iff_lt_toReal hs.le (measure_ne_top μ _)
      have hlt_h : ENNReal.ofReal s < μ (supportSet h) ↔ s < μ.real (supportSet h) :=
        ENNReal.ofReal_lt_iff_lt_toReal hs.le (measure_ne_top μ _)
      dsimp only [absRearr]
      simp_rw [decreasingRearrangement_ofReal_abs_values hf_ran s,
        decreasingRearrangement_ofReal_abs_values hh_ran s, hlt_f, hlt_h]
      by_cases hst_lt : s < t
      · simp [hst_lt.trans_le (min_le_left _ _), hst_lt.trans_le (min_le_right _ _),
          show s ∈ Ioc 0 t from ⟨hs, hst_lt.le⟩]
      · have hnot_ioc : ¬ (0 < s ∧ s ≤ t) := fun ⟨_, hle⟩ ↦ hst_lt (lt_of_le_of_ne hle hst)
        have hnot : ¬ (s < μ.real (supportSet f) ∧ s < μ.real (supportSet h)) := by
          rwa [← lt_min_iff]
        simp only [mem_Ioc, hnot_ioc, indicator_of_notMem, not_false_eq_true]
        by_cases h1 : s < μ.real (supportSet f)
        · simp [h1, show ¬ s < μ.real (supportSet h) from fun h2 ↦ hnot ⟨h1, h2⟩]
        · simp [h1]
    rw [integral_congr_ae h_ae, integral_indicator measurableSet_Ioc, Measure.restrict_restrict
      measurableSet_Ioc, inter_eq_self_of_subset_left Ioc_subset_Ioi_self]
  have hgΦ_int : Integrable (fun ω ↦ g ω * Φ ω) μ := by
    have hαb : |α| ≤ 1 := abs_integral_le_integral_abs.trans
      ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const _)
        (ae_of_all _ hf_bd)).trans (by simp))
    have hβb : |β| ≤ 1 := abs_integral_le_integral_abs.trans
      ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const _)
        (ae_of_all _ hh_bd)).trans (by simp))
    refine (hg.abs.const_mul 3).mono' (hg.1.mul (by fun_prop)) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_comm (3 : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc |β * f ω - α * h ω - f ω * h ω|
        ≤ (|β * f ω| + |α * h ω|) + |f ω * h ω| :=
          (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ = |β| * |f ω| + |α| * |h ω| + |f ω| * |h ω| := by rw [abs_mul, abs_mul, abs_mul]
      _ ≤ 1 * 1 + 1 * 1 + 1 * 1 := by gcongr <;> first | exact hf_bd ω | exact hh_bd ω
      _ = 3 := by norm_num
  have hgΦγ_int : Integrable (fun ω ↦ g ω * (Φ ω - γ)) μ :=
    (show (fun ω ↦ g ω * (Φ ω - γ)) = fun ω ↦ g ω * Φ ω - γ * g ω by ext ω; ring) ▸
      hgΦ_int.sub (hg.const_mul γ)
  have hosc_shift : oscIntegral μ univ univ f g h = ∫ ω, g ω * (Φ ω - γ) ∂μ := by
    rw [hosc_eq, show (fun ω ↦ g ω * (Φ ω - γ)) = fun ω ↦ g ω * Φ ω - γ * g ω by ext ω; ring,
      integral_sub hgΦ_int (hg.const_mul γ), integral_const_mul, hg_mean, mul_zero, sub_zero]
  have h_Φ_int : Integrable (fun ω ↦ |Φ ω - γ|) μ :=
    Integrable.of_mem_Icc 0 2 (by fun_prop) (ae_of_all _ fun ω ↦ ⟨abs_nonneg _, hΦ_bd ω⟩)
  rw [h_rearr_eq]
  change ∫ ω, |Φ ω - γ| ∂μ ≤ 2 * t at hΦ_int_le
  rcases eq_or_lt_of_le ht_nonneg with ht0 | ht_pos
  · have hΦ_ae : (fun ω ↦ |Φ ω - γ|) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) h_Φ_int).mp
        (le_antisymm (hΦ_int_le.trans (by rw [← ht0, mul_zero]))
          (integral_nonneg fun _ ↦ abs_nonneg _))
    rw [hosc_shift, integral_eq_zero_of_ae (hΦ_ae.mono fun ω hω ↦ by
      simp only [Pi.zero_apply, abs_eq_zero] at hω; simp [hω])]
    exact mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)
  · let c_enn := μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |g x|) t
    have hc_fin : c_enn ≠ ⊤ := (decreasingRearrangement_lt_top_of_integrable hg ht_pos).ne
    let c : ℝ := c_enn.toReal
    have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
    have hpt : ∀ ω, g ω * (Φ ω - γ) ≤ 2 * max (|g ω| - c) 0 + c * |Φ ω - γ| := fun ω ↦ by
      refine (le_abs_self _).trans ?_; rw [abs_mul]
      rcases le_total (|g ω|) c with hgc | hcg
      · rw [max_eq_right (sub_nonpos.mpr hgc), mul_zero, zero_add]
        exact mul_le_mul_of_nonneg_right hgc (abs_nonneg _)
      · rw [max_eq_left (sub_nonneg.mpr hcg)]
        calc |g ω| * |Φ ω - γ| = (|g ω| - c) * |Φ ω - γ| + c * |Φ ω - γ| := by ring
          _ ≤ (|g ω| - c) * 2 + c * |Φ ω - γ| := by gcongr; exact hΦ_bd ω
          _ = 2 * (|g ω| - c) + c * |Φ ω - γ| := by ring
    have h_max_int : Integrable (fun ω ↦ max (|g ω| - c) 0) μ :=
      hg.abs.mono' ((hg.1.norm.sub measurable_const.aestronglyMeasurable).sup
        measurable_const.aestronglyMeasurable) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le (sub_le_self _ hc0) (abs_nonneg _))
    have hint_le : oscIntegral μ univ univ f g h ≤ 2 * ((∫ ω, max (|g ω| - c) 0 ∂μ) + t * c) := by
      rw [hosc_shift]
      calc (∫ ω, g ω * (Φ ω - γ) ∂μ)
          ≤ ∫ ω, (2 * max (|g ω| - c) 0 + c * |Φ ω - γ|) ∂μ :=
            integral_mono hgΦγ_int ((h_max_int.const_mul 2).add (h_Φ_int.const_mul c)) hpt
        _ = 2 * (∫ ω, max (|g ω| - c) 0 ∂μ) + c * (∫ ω, |Φ ω - γ| ∂μ) := by
            rw [integral_add (h_max_int.const_mul 2) (h_Φ_int.const_mul c),
              integral_const_mul, integral_const_mul]
        _ ≤ 2 * (∫ ω, max (|g ω| - c) 0 ∂μ) + c * (2 * t) := by gcongr
        _ = 2 * ((∫ ω, max (|g ω| - c) 0 ∂μ) + t * c) := by ring
    have h_max_nn : 0 ≤ ∫ ω, max (|g ω| - c) 0 ∂μ := integral_nonneg fun _ ↦ le_max_right _ _
    have hL1 : ENNReal.ofReal (∫ ω, max (|g ω| - c) 0 ∂μ) =
        ∫⁻ ω, (ENNReal.ofReal |g ω| - c_enn) ∂μ := by
      rw [ofReal_integral_eq_lintegral_ofReal h_max_int (ae_of_all _ fun _ ↦ le_max_right _ _)]
      refine lintegral_congr_ae (ae_of_all _ fun ω ↦ ?_); rw [← ENNReal.ofReal_toReal hc_fin]
      change ENNReal.ofReal (max (|g ω| - c) 0) = ENNReal.ofReal |g ω| - ENNReal.ofReal c
      rcases le_total (|g ω|) c with hgc | hcg
      · rw [max_eq_right (sub_nonpos.mpr hgc), ENNReal.ofReal_zero,
          tsub_eq_zero_of_le (ENNReal.ofReal_le_ofReal hgc)]
      · rw [max_eq_left (sub_nonneg.mpr hcg), ENNReal.ofReal_sub _ hc0]
    have hR1 : ENNReal.ofReal (∫ s in Ioc 0 t, absRearr μ g s) =
        ∫⁻ s in Ioc 0 t, μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |g x|) s := by
      rw [ofReal_integral_eq_lintegral_ofReal
        ((integrableOn_decreasingRearrangement_of_integrable hg).mono_set Ioc_subset_Ioi_self)
        (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)]
      exact setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦
        ENNReal.ofReal_toReal (decreasingRearrangement_lt_top_of_integrable hg hs.1).ne
    have h_enn : ENNReal.ofReal ((∫ ω, max (|g ω| - c) 0 ∂μ) + t * c) =
        ENNReal.ofReal (∫ s in Ioc 0 t, absRearr μ g s) := by
      rw [ENNReal.ofReal_add h_max_nn (mul_nonneg ht_nonneg hc0), hL1, hR1,
        ENNReal.ofReal_mul ht_nonneg, ENNReal.ofReal_toReal hc_fin,
        μ.lintegral_decreasingRearrangement_eq_lintegral_sub (ofReal_abs_aemeasurable hg.1) t]
    exact hint_le.trans_eq (congrArg (2 * ·) ((ENNReal.ofReal_eq_ofReal_iff
      (add_nonneg h_max_nn (mul_nonneg ht_nonneg hc0))
      (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)).mp h_enn))

end DiscreteRearrangement

section PureHelpers
private def signedSlice {Ω : Type*} (φ : Ω → ℝ) (u : ℝ) (x : Ω) : ℝ :=
  if u < φ x then 1 else if φ x < -u then -1 else 0
private theorem signedSlice_mem_values {Ω : Type*} (φ : Ω → ℝ) (u : ℝ) (x : Ω) :
    signedSlice φ u x ∈ ({-1, 0, 1} : Set ℝ) := by dsimp [signedSlice]; split_ifs <;> simp
private theorem abs_signedSlice_le_one {Ω : Type*} (φ : Ω → ℝ) (u : ℝ) (x : Ω) :
    |signedSlice φ u x| ≤ 1 := by dsimp [signedSlice]; split_ifs <;> norm_num
private theorem integral_Ioc_ite_lt {r B : ℝ} (hr0 : 0 ≤ r) (hrB : r ≤ B) :
    (∫ u in Ioc 0 B, if u < r then (1 : ℝ) else 0) = r := by
  rw [← integral_indicator measurableSet_Ioc, show (Ioc 0 B).indicator
      (fun u ↦ if u < r then (1 : ℝ) else 0) = (Ioo 0 r).indicator 1 from by
    ext u; simp only [indicator_apply, mem_Ioc, mem_Ioo, Pi.one_apply]; split_ifs <;> grind,
    integral_indicator_one measurableSet_Ioo, Measure.real, Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal hr0]
private theorem integral_Ioc_signedSlice {Ω : Type*} {φ : Ω → ℝ} {B : ℝ} {x : Ω}
    (hx : |φ x| ≤ B) : (∫ u in Ioc 0 B, signedSlice φ u x) = φ x := by
  rcases le_or_gt 0 (φ x) with h0 | h0
  · rw [setIntegral_congr_fun measurableSet_Ioc (g := fun u ↦ if u < φ x then 1 else 0)
      (fun u hu ↦ by have := hu.1; dsimp [signedSlice]; split_ifs <;> linarith),
      integral_Ioc_ite_lt h0 ((le_abs_self _).trans hx)]
  · rw [setIntegral_congr_fun measurableSet_Ioc (g := fun u ↦ -(if u < -φ x then (1 : ℝ) else 0))
      (fun u hu ↦ by have := hu.1; dsimp [signedSlice]; split_ifs <;> linarith),
      integral_neg, integral_Ioc_ite_lt (by linarith) ((neg_le_abs _).trans hx), neg_neg]
private theorem norm_osc_le {a b c d e A E : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ A) (he : |e| ≤ E) :
    ‖(a + b) * (c - d) * e‖ ≤ (2 * A * E) * (|c| + |d|) := by
  have hA : 0 ≤ A := (abs_nonneg a).trans ha
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  calc |a + b| * |c - d| * |e|
      ≤ ((2 * A) * (|c| + |d|)) * E :=
        mul_le_mul (mul_le_mul ((abs_add_le a b).trans (by linarith)) (abs_sub c d)
          (abs_nonneg _) (by positivity)) he (abs_nonneg _) (by positivity)
    _ = (2 * A * E) * (|c| + |d|) := by ring
private def clampNat {Ω : Type*} (n : ℕ) (φ : Ω → ℝ) (x : Ω) : ℝ :=
  max (-(n : ℝ)) (min (n : ℝ) (φ x))
private theorem abs_clampNat_le_nat {Ω : Type*} (n : ℕ) (φ : Ω → ℝ) (x : Ω) :
    |clampNat n φ x| ≤ n :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (min_le_left _ _)⟩
private theorem abs_clampNat_le_abs {Ω : Type*} (n : ℕ) (φ : Ω → ℝ) (x : Ω) :
    |clampNat n φ x| ≤ |φ x| := by
  rcases le_or_gt |φ x| n with h | h
  · rcases abs_le.mp h with ⟨h1, h2⟩; simp [clampNat, min_eq_right h2, max_eq_right h1]
  · exact (abs_clampNat_le_nat n φ x).trans h.le
private theorem tendsto_clampNat {Ω : Type*} (φ : Ω → ℝ) (x : Ω) :
    Tendsto (fun n : ℕ ↦ clampNat n φ x) atTop (𝓝 (φ x)) :=
  tendsto_const_nhds.congr' <| by
    filter_upwards [Filter.eventually_ge_atTop ⌈|φ x|⌉₊] with n hn
    rcases abs_le.mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn)) with ⟨h1, h2⟩
    simp [clampNat, min_eq_right h2, max_eq_right h1]
end PureHelpers

section MainInequality

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem ae_abs_le_toReal_eLpNorm_top {μ : Measure Ω} {f : Ω → ℝ} (hf : MemLp f ∞ μ) :
    ∀ᵐ x ∂μ, |f x| ≤ (eLpNorm f ∞ μ).toReal := by
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with x hx
  rw [(eLpNorm_exponent_top hf.aestronglyMeasurable).symm, Real.eNorm_eq_ofReal_abs] at hx
  simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using
    ENNReal.toReal_mono hf.eLpNorm_lt_top.ne hx

private theorem decreasingRearrangement_toReal_le_eLpNorm_top {μ : Measure Ω} {f : Ω → ℝ}
    (hf : MemLp f ∞ μ) (t : ℝ) : absRearr μ f t ≤ (eLpNorm f ∞ μ).toReal := by
  refine ENNReal.toReal_mono hf.eLpNorm_lt_top.ne
    ((μ.decreasingRearrangement_le_essSup _ t).trans_eq ?_)
  simp_rw [← Real.eNorm_eq_ofReal_abs]
  rw [← eLpNormEssSup_eq_essSup_eNorm, eLpNorm_exponent_top hf.aestronglyMeasurable]

/-- If the product of decreasing rearrangements `|f|* * |g|*` is integrable on `(0, ∞)` and
`h ∈ L∞(μ)`, then the triple product `|f|* * |g|* * |h|*` is integrable on `(0, ∞)`. -/
theorem integrable_decreasingRearrangement_mul_of_integrableOn_mul {μ : Measure Ω}
    {f g h : Ω → ℝ}
    (hfg : IntegrableOn (fun t ↦
      (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |f x|) t).toReal *
      (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |g x|) t).toReal) (Ioi 0) volume)
    (hh : MemLp h ∞ μ) :
    IntegrableOn (fun t ↦
      (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |f x|) t).toReal *
      (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |g x|) t).toReal *
      (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |h x|) t).toReal) (Ioi 0) volume := by
  refine (Integrable.mul_const hfg (eLpNorm h ∞ μ).toReal).mono' (by fun_prop)
    (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
    (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ENNReal.toReal_nonneg)]
  exact mul_le_mul_of_nonneg_left (decreasingRearrangement_toReal_le_eLpNorm_top hh t)
    (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)

/-- For `f, g ∈ L∞(μ)` and `h ∈ L¹(μ)`, the triple product of decreasing rearrangements
`|f|* * |g|* * |h|*` is integrable on `(0, ∞)`. -/
theorem integrable_decreasingRearrangement_mul_of_memLp_top {μ : Measure Ω} {f g h : Ω → ℝ}
    (hf : MemLp f ∞ μ) (hg : MemLp g ∞ μ) (hh : Integrable h μ) :
    IntegrableOn (fun t ↦
      (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |f x|) t).toReal *
      (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |g x|) t).toReal *
      (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |h x|) t).toReal) (Ioi 0) volume := by
  refine (Integrable.const_mul (integrableOn_decreasingRearrangement_of_integrable hh)
    ((eLpNorm f ∞ μ).toReal * (eLpNorm g ∞ μ).toReal)).mono' (by fun_prop)
    (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
    (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ENNReal.toReal_nonneg)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (decreasingRearrangement_toReal_le_eLpNorm_top hf t)
      (decreasingRearrangement_toReal_le_eLpNorm_top hg t) ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg) ENNReal.toReal_nonneg

/-- For `f, h ∈ L∞(μ)` and `g ∈ L¹(μ)`, the triple product of decreasing rearrangements
`|f|* * |g|* * |h|*` is integrable on `(0, ∞)`. -/
theorem integrable_decreasingRearrangement_mul_of_memLp_top_right {μ : Measure Ω}
    {f g h : Ω → ℝ} (hf : MemLp f ∞ μ) (hg : Integrable g μ) (hh : MemLp h ∞ μ) :
    IntegrableOn (fun t ↦
      (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |f x|) t).toReal *
      (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |g x|) t).toReal *
      (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |h x|) t).toReal) (Ioi 0) volume := by
  simpa only [mul_right_comm] using integrable_decreasingRearrangement_mul_of_memLp_top hf hh hg

@[fun_prop]
private theorem measurable_signedSlice_uncurry {φ : Ω → ℝ} (hφ : Measurable φ) :
    Measurable (fun p : ℝ × Ω ↦ signedSlice φ p.1 p.2) :=
  Measurable.ite (measurableSet_lt measurable_fst (hφ.comp measurable_snd)) measurable_const
    (Measurable.ite (measurableSet_lt (hφ.comp measurable_snd) measurable_fst.neg)
      measurable_const measurable_const)

@[fun_prop]
private theorem measurable_signedSlice {φ : Ω → ℝ} (hφ : Measurable φ) (u : ℝ) :
    Measurable (signedSlice φ u) :=
  (measurable_signedSlice_uncurry hφ).comp measurable_prodMk_left

private theorem integrable_Ioc_signedSlice {φ : Ω → ℝ} (hφ : Measurable φ) (B : ℝ) (x : Ω) :
    Integrable (fun u ↦ signedSlice φ u x) (volume.restrict (Ioc 0 B)) :=
  (integrable_const (1 : ℝ)).mono'
    (((measurable_signedSlice_uncurry hφ).comp measurable_prodMk_right).aestronglyMeasurable)
    (ae_of_all _ fun u ↦ by rw [Real.norm_eq_abs]; exact abs_signedSlice_le_one φ u x)

private theorem decreasingRearrangement_le_ofReal_of_abs_le {μ : Measure Ω} {φ : Ω → ℝ}
    {B : ℝ} (hφ : ∀ x, |φ x| ≤ B) (t : ℝ) :
    μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |φ x|) t ≤ ENNReal.ofReal B := by
  rw [μ.decreasingRearrangement_le_iff, show {y | ENNReal.ofReal B < ENNReal.ofReal |φ y|} = ∅ by
    ext y; simp [not_lt.mpr (ENNReal.ofReal_le_ofReal (hφ y))]]
  simp

private theorem decreasingRearrangement_signedSlice_eq {μ : Measure Ω}
    {φ : Ω → ℝ} {B : ℝ} (hφ : ∀ x, |φ x| ≤ B) {u : ℝ} (hu : 0 < u) (t : ℝ) :
    absRearr μ (signedSlice φ u) t = if u < absRearr μ φ t then 1 else 0 := by
  have htop : μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |φ x|) t ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (decreasingRearrangement_le_ofReal_of_abs_le hφ t)
  have hsupp : supportSet (signedSlice φ u) = {x | ENNReal.ofReal u < ENNReal.ofReal |φ x|} := by
    ext x; simp only [mem_supportSet_iff, mem_ofPred_eq,
      ENNReal.ofReal_lt_iff_lt_toReal hu.le ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (abs_nonneg _), lt_abs, signedSlice]
    split_ifs with h1 h2
    · simp [h1]
    · simp [show u < -φ x by linarith]
    · simp [not_lt.mpr (le_of_not_gt h1), show -φ x ≤ u by linarith]
  dsimp only [absRearr]
  rw [decreasingRearrangement_ofReal_abs_values (signedSlice_mem_values φ u) t, hsupp]
  simp only [← μ.lt_decreasingRearrangement_iff, ENNReal.ofReal_lt_iff_lt_toReal hu.le htop]
  split_ifs <;> simp

/-- Rearrangement inequality for the bilinear oscillation integral on a probability space when
`f, h ∈ L∞(μ)` and `g ∈ L¹(μ)` has mean zero. -/
theorem oscIntegral_univ_le_two_mul_decreasingRearrangement_of_integrable
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f g h : Ω → ℝ}
    (hf : MemLp f ∞ μ) (hg : Integrable g μ) (hh : MemLp h ∞ μ)
    (hg_mean : ∫ x, g x ∂μ = 0) :
    oscIntegral μ univ univ f g h ≤
      2 * ∫ t in Ioi (0 : ℝ),
        (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |f x|) t).toReal *
        (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |g x|) t).toReal *
        (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |h x|) t).toReal := by
  let M : ℝ := (eLpNorm f ∞ μ).toReal; let N : ℝ := (eLpNorm h ∞ μ).toReal
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg; have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  let f₀ := hf.aestronglyMeasurable.mk f; let h₀ := hh.aestronglyMeasurable.mk h
  let f₁ : Ω → ℝ := fun x ↦ if |f₀ x| ≤ M then f₀ x else 0
  let h₁ : Ω → ℝ := fun x ↦ if |h₀ x| ≤ N then h₀ x else 0
  have hf₀_m : Measurable f₀ := hf.aestronglyMeasurable.measurable_mk
  have hh₀_m : Measurable h₀ := hh.aestronglyMeasurable.measurable_mk
  have hf₁_meas : Measurable f₁ :=
    Measurable.ite (measurableSet_le (by fun_prop) measurable_const) hf₀_m measurable_const
  have hh₁_meas : Measurable h₁ :=
    Measurable.ite (measurableSet_le (by fun_prop) measurable_const) hh₀_m measurable_const
  have hf_eq : f =ᵐ[μ] f₁ := by
    filter_upwards [hf.aestronglyMeasurable.ae_eq_mk, ae_abs_le_toReal_eLpNorm_top hf] with x hx hb
    dsimp only [f₁, f₀, M] at hx hb ⊢; rw [hx] at hb ⊢
    exact (ite_eq_left_iff.mpr fun hnot ↦ absurd hb hnot).symm
  have hh_eq : h =ᵐ[μ] h₁ := by
    filter_upwards [hh.aestronglyMeasurable.ae_eq_mk, ae_abs_le_toReal_eLpNorm_top hh] with x hx hb
    dsimp only [h₁, h₀, N] at hx hb ⊢; rw [hx] at hb ⊢
    exact (ite_eq_left_iff.mpr fun hnot ↦ absurd hb hnot).symm
  have hf₁_bd : ∀ x, |f₁ x| ≤ M := fun x ↦ by
    dsimp only [f₁]; split_ifs with hx <;> [exact hx; simpa only [abs_zero] using hM0]
  have hh₁_bd : ∀ y, |h₁ y| ≤ N := fun y ↦ by
    dsimp only [h₁]; split_ifs with hy <;> [exact hy; simpa only [abs_zero] using hN0]
  rw [oscIntegral_congr_ae hf_eq EventuallyEq.rfl hh_eq,
    μ.decreasingRearrangement_congr_ae
      (hf_eq.mono fun _ hx ↦ congrArg (fun v ↦ ENNReal.ofReal |v|) hx),
    μ.decreasingRearrangement_congr_ae
      (hh_eq.mono fun _ hx ↦ congrArg (fun v ↦ ENNReal.ofReal |v|) hx)]
  let μ₂ : Measure (Ω × Ω) := μ.prod μ
  let ν : Measure (ℝ × ℝ) := (volume.restrict (Ioc 0 M)).prod (volume.restrict (Ioc 0 N))
  have hgDiff : Integrable (fun p : Ω × Ω ↦ |g p.2| + |g p.1|) μ₂ :=
    (hg.abs.comp_snd μ).add (hg.abs.comp_fst μ)
  have h_orig : Integrable (fun p : Ω × Ω ↦ (f₁ p.2 + f₁ p.1) * (g p.2 - g p.1) * h₁ p.1) μ₂ :=
    (hgDiff.const_mul (2 * M * N)).mono'
      ((((hf₁_meas.comp measurable_snd).add (hf₁_meas.comp measurable_fst)).aestronglyMeasurable.mul
        (hg.1.comp_snd.sub hg.1.comp_fst)).mul (hh₁_meas.comp measurable_fst).aestronglyMeasurable)
      (ae_of_all _ fun p ↦ norm_osc_le (hf₁_bd p.2) (hf₁_bd p.1) (hh₁_bd p.1))
  let Ψ : (Ω × Ω) → (ℝ × ℝ) → ℝ := fun p q ↦
    ((signedSlice f₁ q.1 p.2 + signedSlice f₁ q.1 p.1) * (g p.2 - g p.1)) * signedSlice h₁ q.2 p.1
  have hΨ_int : Integrable (Function.uncurry Ψ) (μ₂.prod ν) :=
    ((hgDiff.const_mul (2 * 1 * 1)).comp_fst ν).mono'
      ((((by fun_prop : Measurable fun z : (Ω × Ω) × (ℝ × ℝ) ↦
          signedSlice f₁ z.2.1 z.1.2 + signedSlice f₁ z.2.1 z.1.1).aestronglyMeasurable.mul
        (hg.1.comp_snd.sub hg.1.comp_fst).comp_fst)).mul
        (by fun_prop : Measurable fun z : (Ω × Ω) × (ℝ × ℝ) ↦
          signedSlice h₁ z.2.2 z.1.1).aestronglyMeasurable)
      (ae_of_all _ fun _ ↦ norm_osc_le (abs_signedSlice_le_one _ _ _)
        (abs_signedSlice_le_one _ _ _) (abs_signedSlice_le_one _ _ _))
  have hΨ_p : ∀ p : Ω × Ω, ∫ q, Ψ p q ∂ν = (f₁ p.2 + f₁ p.1) * (g p.2 - g p.1) * h₁ p.1 :=
    fun p ↦ by
      dsimp only [Ψ, ν]; rw [integral_prod_mul
        (fun u ↦ (signedSlice f₁ u p.2 + signedSlice f₁ u p.1) * (g p.2 - g p.1))
        (fun v ↦ signedSlice h₁ v p.1), integral_mul_const,
        integral_add (integrable_Ioc_signedSlice hf₁_meas M p.2)
          (integrable_Ioc_signedSlice hf₁_meas M p.1),
        integral_Ioc_signedSlice (hf₁_bd p.2), integral_Ioc_signedSlice (hf₁_bd p.1),
        integral_Ioc_signedSlice (hh₁_bd p.1)]
  let Ξ : (ℝ × ℝ) → ℝ → ℝ := fun q t ↦
    ((if q.1 < absRearr μ f₁ t then (1 : ℝ) else 0) * absRearr μ g t) *
      (if q.2 < absRearr μ h₁ t then (1 : ℝ) else 0)
  have hΞ_int : Integrable (Function.uncurry Ξ) (ν.prod (volume.restrict (Ioi 0))) := by
    have hRf_m : Measurable (absRearr μ f₁) := by fun_prop
    have hRg_m : Measurable (absRearr μ g) := by fun_prop
    have hRh_m : Measurable (absRearr μ h₁) := by fun_prop
    refine ((integrableOn_decreasingRearrangement_of_integrable hg).comp_snd ν).mono'
      (((Measurable.ite (measurableSet_lt (measurable_fst.comp measurable_fst)
        (hRf_m.comp measurable_snd)) measurable_const measurable_const).mul
        (hRg_m.comp measurable_snd)).mul
        (Measurable.ite (measurableSet_lt (measurable_snd.comp measurable_fst)
          (hRh_m.comp measurable_snd)) measurable_const measurable_const)).aestronglyMeasurable
      (ae_of_all _ ?_)
    rintro ⟨q, t⟩
    change ‖((if q.1 < absRearr μ f₁ t then (1 : ℝ) else 0) * absRearr μ g t) *
      (if q.2 < absRearr μ h₁ t then (1 : ℝ) else 0)‖ ≤ absRearr μ g t
    have hRg0 : 0 ≤ absRearr μ g t := ENNReal.toReal_nonneg
    split_ifs <;> simp [Real.norm_eq_abs, abs_of_nonneg hRg0, hRg0]
  have hq_le : ∀ᵐ q ∂ν, ∫ p, Ψ p q ∂μ₂ ≤ 2 * ∫ t in Ioi 0, Ξ q t := by
    have hq_pos : ∀ᵐ q ∂ν, 0 < q.1 ∧ 0 < q.2 := by
      dsimp only [ν]; rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with q hq
      exact ⟨hq.1.1, hq.2.1⟩
    filter_upwards [hq_pos] with q ⟨hq1, hq2⟩
    have hq_int : Integrable (fun p : Ω × Ω ↦ Ψ p q) μ₂ :=
      (hgDiff.const_mul (2 * 1 * 1)).mono'
        (((by fun_prop : Measurable fun p : Ω × Ω ↦
          signedSlice f₁ q.1 p.2 + signedSlice f₁ q.1 p.1).aestronglyMeasurable.mul
          (hg.1.comp_snd.sub hg.1.comp_fst)).mul
          (by fun_prop : Measurable fun p : Ω × Ω ↦ signedSlice h₁ q.2 p.1).aestronglyMeasurable)
        (ae_of_all _ fun _ ↦ norm_osc_le (abs_signedSlice_le_one _ _ _)
          (abs_signedSlice_le_one _ _ _) (abs_signedSlice_le_one _ _ _))
    rw [show ∫ p, Ψ p q ∂μ₂ = oscIntegral μ univ univ (signedSlice f₁ q.1) g (signedSlice h₁ q.2)
      from by rw [oscIntegral_def, Measure.restrict_univ, ← integral_prod _ hq_int]]
    refine (oscIntegral_univ_le_two_mul_decreasingRearrangement_of_values
      (measurable_signedSlice hf₁_meas q.1) (measurable_signedSlice hh₁_meas q.2) hg hg_mean
      (signedSlice_mem_values f₁ q.1) (signedSlice_mem_values h₁ q.2)).trans_eq ?_
    congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    dsimp only [Ξ]; rw [decreasingRearrangement_signedSlice_eq hf₁_bd hq1 t,
      decreasingRearrangement_signedSlice_eq hh₁_bd hq2 t]
  have hΞ_t : ∀ t : ℝ, ∫ q, Ξ q t ∂ν = absRearr μ f₁ t * absRearr μ g t * absRearr μ h₁ t :=
    fun t ↦ by
      have hf_le : absRearr μ f₁ t ≤ M := by
        simpa only [ENNReal.toReal_ofReal hM0] using ENNReal.toReal_mono ENNReal.ofReal_ne_top
          (decreasingRearrangement_le_ofReal_of_abs_le hf₁_bd t)
      have hh_le : absRearr μ h₁ t ≤ N := by
        simpa only [ENNReal.toReal_ofReal hN0] using ENNReal.toReal_mono ENNReal.ofReal_ne_top
          (decreasingRearrangement_le_ofReal_of_abs_le hh₁_bd t)
      dsimp only [Ξ, ν]
      rw [integral_prod_mul (fun u ↦ (if u < absRearr μ f₁ t then (1 : ℝ) else 0) * absRearr μ g t)
        (fun v ↦ if v < absRearr μ h₁ t then (1 : ℝ) else 0), integral_mul_const,
        integral_Ioc_ite_lt ENNReal.toReal_nonneg hf_le,
        integral_Ioc_ite_lt ENNReal.toReal_nonneg hh_le]
  calc oscIntegral μ univ univ f₁ g h₁
      = ∫ p, (f₁ p.2 + f₁ p.1) * (g p.2 - g p.1) * h₁ p.1 ∂μ₂ := by
          rw [oscIntegral_def, Measure.restrict_univ, ← integral_prod _ h_orig]
    _ = ∫ p, (∫ q, Ψ p q ∂ν) ∂μ₂ := by simp_rw [hΨ_p]
    _ = ∫ q, (∫ p, Ψ p q ∂μ₂) ∂ν := integral_integral_swap hΨ_int
    _ ≤ ∫ q, (2 * ∫ t in Ioi 0, Ξ q t) ∂ν :=
          integral_mono_ae hΨ_int.swap.integral_prod_left
            (hΞ_int.integral_prod_left.const_mul 2) hq_le
    _ = 2 * ∫ t in Ioi 0, (∫ q, Ξ q t ∂ν) := by
          rw [integral_const_mul, integral_integral_swap hΞ_int]
    _ = 2 * ∫ t in Ioi 0, absRearr μ f₁ t * absRearr μ g t * absRearr μ h₁ t := by simp_rw [hΞ_t]

private theorem memLp_top_clampNat {μ : Measure Ω} {φ : Ω → ℝ}
    (hφ : AEStronglyMeasurable φ μ) (n : ℕ) : MemLp (clampNat n φ) ∞ μ :=
  memLp_top_of_bound
    ((continuous_const.max (continuous_const.min continuous_id)).comp_aestronglyMeasurable hφ) n
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact abs_clampNat_le_nat n φ x)

private theorem decreasingRearrangement_clampNat_le {μ : Measure Ω} {φ : Ω → ℝ}
    (hφ : Integrable φ μ) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    absRearr μ (clampNat n φ) t ≤ absRearr μ φ t :=
  ENNReal.toReal_mono (decreasingRearrangement_lt_top_of_integrable hφ ht).ne
    (μ.decreasingRearrangement_mono
      (fun x ↦ ENNReal.ofReal_le_ofReal (abs_clampNat_le_abs n φ x)) t)

private theorem integrable_prod_osc_of_memLp_top {μ : Measure Ω} [IsFiniteMeasure μ]
    {f g h : Ω → ℝ} (hf : MemLp f ∞ μ) (hg : MemLp g ∞ μ) (hh : Integrable h μ) :
    Integrable (fun p : Ω × Ω ↦ (f p.1 + f p.2) * (g p.1 - g p.2) * h p.2) (μ.prod μ) := by
  let M : ℝ := (eLpNorm f ∞ μ).toReal; let K : ℝ := (eLpNorm g ∞ μ).toReal
  refine ((hh.abs.const_mul (4 * M * K)).comp_snd μ).mono'
    (((hf.aestronglyMeasurable.comp_fst.add hf.aestronglyMeasurable.comp_snd).mul
      (hg.aestronglyMeasurable.comp_fst.sub hg.aestronglyMeasurable.comp_snd)).mul hh.1.comp_snd) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_abs_le_toReal_eLpNorm_top hf),
    Measure.quasiMeasurePreserving_snd.ae (ae_abs_le_toReal_eLpNorm_top hf),
    Measure.quasiMeasurePreserving_fst.ae (ae_abs_le_toReal_eLpNorm_top hg),
    Measure.quasiMeasurePreserving_snd.ae (ae_abs_le_toReal_eLpNorm_top hg)] with
    p hfp1 hfp2 hgp1 hgp2
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg; rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have hab : |f p.1 + f p.2| ≤ 2 * M := (abs_add_le _ _).trans (by dsimp [M]; linarith)
  have hcd : |g p.1 - g p.2| ≤ 2 * K := (abs_sub _ _).trans (by dsimp [K]; linarith)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul hab hcd (abs_nonneg _) (by positivity))
    (abs_nonneg _)).trans_eq (by ring)

/-- Product-measure form of the main rearrangement inequality on a probability space: for
`f, g ∈ L∞(μ)` with `∫ g dμ = 0` and `h ∈ L¹(μ)`, the double integral of
`(f x + f y) * (g x - g y) * h y` over `Ω × Ω` is at most `2 * ∫_{(0, ∞)} |f|* |g|* |h|*`. -/
theorem integral_prod_add_mul_sub_le_two_mul_decreasingRearrangement
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f g h : Ω → ℝ}
    (hf : MemLp f ∞ μ) (hg : MemLp g ∞ μ) (hh : Integrable h μ) (hg_mean : ∫ x, g x ∂μ = 0) :
    (∫ p : Ω × Ω, (f p.1 + f p.2) * (g p.1 - g p.2) * h p.2 ∂(μ.prod μ)) ≤
      2 * ∫ t in Ioi (0 : ℝ),
        (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |f x|) t).toReal *
        (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |g x|) t).toReal *
        (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |h x|) t).toReal := by
  have hF_int := integrable_prod_osc_of_memLp_top hf hg hh
  let F : ℕ → Ω × Ω → ℝ := fun n p ↦ (f p.1 + f p.2) * (g p.1 - g p.2) * clampNat n h p.2
  have hFn_int : ∀ n, Integrable (F n) (μ.prod μ) := fun n ↦
    integrable_prod_osc_of_memLp_top hf hg ((memLp_top_clampNat hh.1 n).integrable le_top)
  refine le_of_tendsto' (tendsto_integral_of_dominated_convergence
    (fun p ↦ ‖(f p.1 + f p.2) * (g p.1 - g p.2) * h p.2‖) (fun n ↦ (hFn_int n).1) hF_int.norm
    (fun n ↦ ae_of_all _ fun p ↦ by
      simp only [F, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_clampNat_le_abs n h p.2) (by positivity))
    (ae_of_all _ fun p ↦ (tendsto_clampNat h p.2).const_mul _)) fun n ↦ ?_
  rw [show ∫ p, F n p ∂(μ.prod μ) = oscIntegral μ univ univ f g (clampNat n h) from by
    rw [oscIntegral_def, Measure.restrict_univ, integral_prod_symm _ (hFn_int n)]]
  refine (oscIntegral_univ_le_two_mul_decreasingRearrangement_of_integrable hf
    (hg.integrable le_top) (memLp_top_clampNat hh.1 n) hg_mean).trans ?_
  gcongr 2 * ?_
  exact setIntegral_mono_on
    (integrable_decreasingRearrangement_mul_of_memLp_top hf hg
      ((memLp_top_clampNat hh.1 n).integrable le_top))
    (integrable_decreasingRearrangement_mul_of_memLp_top hf hg hh) measurableSet_Ioi fun t ht ↦
    mul_le_mul_of_nonneg_left (decreasingRearrangement_clampNat_le hh n ht)
      (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)

/-- Main rearrangement inequality for the bilinear oscillation integral on a probability space:
for `f, g ∈ L∞(μ)` with `∫ g dμ = 0` and `h ∈ L¹(μ)`, `oscIntegral μ univ univ f g h` is bounded
above by `2 * ∫_{(0, ∞)} |f|* |g|* |h|*`. -/
theorem oscIntegral_univ_le_two_mul_decreasingRearrangement
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f g h : Ω → ℝ}
    (hf : MemLp f ∞ μ) (hg : MemLp g ∞ μ) (hh : Integrable h μ) (hg_mean : ∫ x, g x ∂μ = 0) :
    oscIntegral μ univ univ f g h ≤
      2 * ∫ t in Ioi (0 : ℝ),
        (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |f x|) t).toReal *
        (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |g x|) t).toReal *
        (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |h x|) t).toReal := by
  rw [oscIntegral_def, Measure.restrict_univ,
    ← integral_prod_symm _ (integrable_prod_osc_of_memLp_top hf hg hh)]
  exact integral_prod_add_mul_sub_le_two_mul_decreasingRearrangement hf hg hh hg_mean

/-- `Lp`-element form of the main rearrangement inequality on a probability space for
`f, g : Lp ℝ ∞ μ` with `∫ g dμ = 0` and `h : Lp ℝ 1 μ`. -/
theorem oscIntegral_univ_le_two_mul_decreasingRearrangement_lp
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (f g : Lp ℝ ∞ μ) (h : Lp ℝ 1 μ) (hg_mean : ∫ x, g x ∂μ = 0) :
    oscIntegral μ univ univ f g h ≤
      2 * ∫ t in Ioi (0 : ℝ),
        (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |f x|) t).toReal *
        (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |g x|) t).toReal *
        (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |h x|) t).toReal :=
  oscIntegral_univ_le_two_mul_decreasingRearrangement (Lp.memLp f) (Lp.memLp g)
    (L1.integrable_coeFn h) hg_mean

private theorem integrable_prod_osc_of_integrable_mul {μ : Measure Ω} [IsFiniteMeasure μ]
    {f f' g h : Ω → ℝ} (hf : Integrable f μ) (hf'_meas : AEStronglyMeasurable f' μ)
    (hf'_le : ∀ x, |f' x| ≤ |f x|) (hg : Integrable g μ)
    (hfg : Integrable (fun x ↦ f x * g x) μ) (hh : MemLp h ∞ μ) :
    Integrable (fun p : Ω × Ω ↦ (f' p.1 + f' p.2) * (g p.1 - g p.2) * h p.2) (μ.prod μ) ∧
      ∀ᵐ p ∂(μ.prod μ), ‖(f' p.1 + f' p.2) * (g p.1 - g p.2) * h p.2‖ ≤
        (eLpNorm h ∞ μ).toReal *
          (|f p.1 * g p.1| + |f p.1| * |g p.2| + |g p.1| * |f p.2| + |f p.2 * g p.2|) := by
  let N : ℝ := (eLpNorm h ∞ μ).toReal
  let B : Ω × Ω → ℝ := fun p ↦
    N * (|f p.1 * g p.1| + |f p.1| * |g p.2| + |g p.1| * |f p.2| + |f p.2 * g p.2|)
  have hB_int : Integrable B (μ.prod μ) :=
    ((((hfg.abs.comp_fst μ).add (hf.abs.mul_prod hg.abs)).add
      (hg.abs.mul_prod hf.abs)).add (hfg.abs.comp_snd μ)).const_mul N
  have hdom : ∀ᵐ p ∂(μ.prod μ), ‖(f' p.1 + f' p.2) * (g p.1 - g p.2) * h p.2‖ ≤ B p := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_abs_le_toReal_eLpNorm_top hh)] with
      p hhp2
    rw [Real.norm_eq_abs, abs_mul]
    have h4 : |(f' p.1 + f' p.2) * (g p.1 - g p.2)| ≤
        |f p.1 * g p.1| + |f p.1| * |g p.2| + |g p.1| * |f p.2| + |f p.2 * g p.2| := by
      rw [show (f' p.1 + f' p.2) * (g p.1 - g p.2) =
          (f' p.1 * g p.1 - f' p.1 * g p.2) + (g p.1 * f' p.2 - f' p.2 * g p.2) by ring,
        abs_mul, abs_mul]
      refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) (abs_sub _ _)).trans ?_)
      simp only [abs_mul]
      linarith [mul_le_mul_of_nonneg_right (hf'_le p.1) (abs_nonneg (g p.1)),
        mul_le_mul_of_nonneg_right (hf'_le p.1) (abs_nonneg (g p.2)),
        mul_le_mul_of_nonneg_left (hf'_le p.2) (abs_nonneg (g p.1)),
        mul_le_mul_of_nonneg_right (hf'_le p.2) (abs_nonneg (g p.2))]
    exact (mul_le_mul h4 hhp2 (abs_nonneg _) (by positivity)).trans_eq (by dsimp [B]; ring)
  exact ⟨hB_int.mono'
    (((hf'_meas.comp_fst.add hf'_meas.comp_snd).mul (hg.1.comp_fst.sub hg.1.comp_snd)).mul
      hh.aestronglyMeasurable.comp_snd) hdom, hdom⟩

/-- Product-measure rearrangement inequality on a probability space for unbounded `f, g ∈ L¹(μ)`
with `f * g ∈ L¹(μ)`, `∫ g dμ = 0`, `h ∈ L∞(μ)`, and integrable rearrangement triple product. -/
theorem integral_prod_add_mul_sub_le_two_mul_decreasingRearrangement_of_integrable_mul
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f g h : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hfg : Integrable (fun x ↦ f x * g x) μ)
    (hh : MemLp h ∞ μ) (hg_mean : ∫ x, g x ∂μ = 0)
    (h_rearr_int : IntegrableOn (fun t ↦
      (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |f x|) t).toReal *
      (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |g x|) t).toReal *
      (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |h x|) t).toReal) (Ioi 0) volume) :
    (∫ p : Ω × Ω, (f p.1 + f p.2) * (g p.1 - g p.2) * h p.2 ∂(μ.prod μ)) ≤
      2 * ∫ t in Ioi (0 : ℝ),
        (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |f x|) t).toReal *
        (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |g x|) t).toReal *
        (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |h x|) t).toReal := by
  let B : Ω × Ω → ℝ := fun p ↦ (eLpNorm h ∞ μ).toReal *
    (|f p.1 * g p.1| + |f p.1| * |g p.2| + |g p.1| * |f p.2| + |f p.2 * g p.2|)
  have hB_int : Integrable B (μ.prod μ) :=
    ((((hfg.abs.comp_fst μ).add (hf.abs.mul_prod hg.abs)).add
      (hg.abs.mul_prod hf.abs)).add (hfg.abs.comp_snd μ)).const_mul _
  let F : ℕ → Ω × Ω → ℝ := fun n p ↦
    (clampNat n f p.1 + clampNat n f p.2) * (g p.1 - g p.2) * h p.2
  have hFn := fun n ↦ integrable_prod_osc_of_integrable_mul hf
    (memLp_top_clampNat hf.1 n).aestronglyMeasurable (abs_clampNat_le_abs n f) hg hfg hh
  refine le_of_tendsto' (tendsto_integral_of_dominated_convergence B
    (fun n ↦ (hFn n).1.1) hB_int (fun n ↦ (hFn n).2)
    (ae_of_all _ fun p ↦
      (((tendsto_clampNat f p.1).add (tendsto_clampNat f p.2)).mul_const _).mul_const _)) fun n ↦ ?_
  rw [show ∫ p, F n p ∂(μ.prod μ) = oscIntegral μ univ univ (clampNat n f) g h from by
    rw [oscIntegral_def, Measure.restrict_univ, integral_prod_symm _ (hFn n).1]]
  refine (oscIntegral_univ_le_two_mul_decreasingRearrangement_of_integrable
    (memLp_top_clampNat hf.1 n) hg hh hg_mean).trans ?_
  gcongr 2 * ?_
  exact setIntegral_mono_on
    (integrable_decreasingRearrangement_mul_of_memLp_top_right (memLp_top_clampNat hf.1 n) hg hh)
    h_rearr_int measurableSet_Ioi fun t ht ↦
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (decreasingRearrangement_clampNat_le hf n ht)
        ENNReal.toReal_nonneg) ENNReal.toReal_nonneg

/-- Iterated (`oscIntegral`) rearrangement inequality on a probability space for unbounded
`f, g ∈ L¹(μ)` with `f * g ∈ L¹(μ)`, `∫ g dμ = 0`, `h ∈ L∞(μ)`, and integrable rearrangement
triple product. -/
theorem oscIntegral_univ_le_two_mul_decreasingRearrangement_of_integrable_mul
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f g h : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hfg : Integrable (fun x ↦ f x * g x) μ)
    (hh : MemLp h ∞ μ) (hg_mean : ∫ x, g x ∂μ = 0)
    (h_rearr_int : IntegrableOn (fun t ↦
      (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |f x|) t).toReal *
      (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |g x|) t).toReal *
      (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |h x|) t).toReal) (Ioi 0) volume) :
    oscIntegral μ univ univ f g h ≤
      2 * ∫ t in Ioi (0 : ℝ),
        (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |f x|) t).toReal *
        (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |g x|) t).toReal *
        (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |h x|) t).toReal := by
  have hF := (integrable_prod_osc_of_integrable_mul hf hf.1 (fun _ ↦ le_rfl) hg hfg hh).1
  rw [oscIntegral_def, Measure.restrict_univ, ← integral_prod_symm _ hF]
  exact integral_prod_add_mul_sub_le_two_mul_decreasingRearrangement_of_integrable_mul
    hf hg hfg hh hg_mean h_rearr_int

end MainInequality

end Papers.arxiv_1708_09263
