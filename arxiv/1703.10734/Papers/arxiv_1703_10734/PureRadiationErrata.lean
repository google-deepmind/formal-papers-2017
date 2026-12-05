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

public import Papers.arxiv_1703_10734.Comparison

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Section 3 & Comparison Errata Counterexamples on Canonical Carriers

Formalizes explicit counterexamples and exact obstruction proofs for all source discrepancies in
Sections
1–3 and the Section 4 comparison (`arXiv:1703.10734v1`, `main.tex` lines 294–405 and 587) on the
pure radiation metric `prmMetric` and pp-wave metric `ppWaveMetric`:

* **`main.tex` L294 (`T₁₁` extraneous `x²`)**: `erratum_L294_T11_formula` and concrete witness
  `erratum_L294_T11_witness` (`w = x²` at `(0, 0, 2, 0)`).
* **`main.tex` L309, L379, L403, L587 (Codazzi, cyclic parallel, divergences, Dissimilarity 3)**:
  `erratum_L309_L379_L403_wXSq` (`w = x²`, where `w₃₃ + w₄₄ = 2` is constant nonzero),
  `erratum_L309_wZero` (`w ≡ 0`), and `erratum_L587_dissim3_ppWave` (`h = x² / 2`).
* **`main.tex` L313, L317, L321, L323, L326, L377 (omitted non-degeneracy hypotheses)**:
  `erratum_L313_L326_L377_wHarm` (`w = x² + y²`, where `R ≠ 0, S ≠ 0` yet `C = K = 0`) and
  `erratum_L317_L321_L323_wDiff` (`w = x² - y²`, where `R, C, P ≠ 0` yet `S = 0`).
* **`main.tex` L333–358 (Theorem 3.1(x) without determinant hypotheses)**:
  `erratum_L333_riemannCompat_counterexample` (`w = (x + y)² / 2`, non-symmetric `B_R`) and
  `erratum_L349_projectiveCompat_counterexample` (`w = x²/2 + xy/3 + y²/2`, non-symmetric `B_P`).
* **`main.tex` L187, L360 (Definition 2.6 & Theorem 3.1(xi) compatibility slot)**:
  `erratum_L360_projectiveCompat_literal` (`IsCompatible04 ∧ ¬ IsCompatibleLiteral04`).
* **`main.tex` L365 (Theorem 3.1(xii) `Θ` missing `+`)**:
  `erratum_L365_weakRicciTheta_printed` (`w = (u² + 1)(x² + y²)/2` at `(1, 0, 2, 0)`).

All declarations hold under standard Lean axioms.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold Set TauCeti.Manifold
open TopologicalSpace (Opens)
open TopologicalSpace.Opens
open scoped BigOperators ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_1703_10734

/-! ### 1. Shared Derivative Helpers and Concrete Witness Profiles -/

section Profiles

private theorem differentiableAt_half_sq (i : Fin 4) (z : Coord4) :
    DifferentiableAt ℝ (fun y : Coord4 ↦ y i ^ 2 / 2) z :=
  differentiableAt_div (differentiableAt_pow_proj i 2 z) (differentiableAt_const (2 : ℝ))
    two_ne_zero

private theorem partialDeriv_half_sq (k i : Fin 4) (z : Coord4) :
    partialDeriv k (fun y : Coord4 ↦ y i ^ 2 / 2) z = if k = i then z i else 0 := by
  have hi := differentiableAt_proj i z
  rw [show (fun y : Coord4 ↦ y i ^ 2 / 2) = fun y ↦ (1 / 2 : ℝ) * y i ^ 2 from
      funext fun y ↦ by ring,
    partialDeriv_const_mul (hi.fun_pow 2), partialDeriv_pow_two hi, partialDeriv_proj]
  split_ifs <;> ring

private theorem partialDeriv_sq (k i : Fin 4) (z : Coord4) :
    partialDeriv k (fun y : Coord4 ↦ y i ^ 2) z = if k = i then 2 * z i else 0 := by
  rw [partialDeriv_pow_two (differentiableAt_proj i z), partialDeriv_proj]
  split_ifs <;> ring

/-- Profile `w(u, r, x, y) = x²` (`w₃₃ = 2, w₃₄ = w₄₄ = 0`). -/
def wXSq (z : Coord4) : ℝ := z 2 ^ 2

theorem wXSq_def (z : Coord4) : wXSq z = z 2 ^ 2 := by rfl

theorem wXSq_contDiffOn : ContDiffOn ℝ ∞ wXSq halfSpace4 :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 2).contDiff.pow 2).contDiffOn

theorem wXSq_indep_r (z₁ z₂ : Coord4) (_ : z₁ 0 = z₂ 0) (h2 : z₁ 2 = z₂ 2) (_ : z₁ 3 = z₂ 3) :
    wXSq z₁ = wXSq z₂ := by simp [wXSq, h2]

private theorem wXSq_pd_table (z : Coord4) :
    pd [2, 2] wXSq z = 2 ∧ pd [2, 3] wXSq z = 0 ∧ pd [3, 3] wXSq z = 0 ∧
    pd [2, 2, 2] wXSq z = 0 ∧ pd [2, 3, 3] wXSq z = 0 ∧
    pd [2, 2, 3] wXSq z = 0 ∧ pd [3, 3, 3] wXSq z = 0 := by
  have h2 : partialDeriv 2 wXSq = fun y : Coord4 ↦ 2 * y 2 := funext fun y ↦ by
    change partialDeriv 2 (fun u : Coord4 ↦ wXSq u) y = _
    simp_rw [wXSq_def]
    exact partialDeriv_sq 2 2 y
  have h3 : partialDeriv 3 wXSq = fun _ : Coord4 ↦ (0 : ℝ) := funext fun y ↦ by
    change partialDeriv 3 (fun u : Coord4 ↦ wXSq u) y = _
    simp_rw [wXSq_def]
    exact partialDeriv_sq 3 2 y
  have h22 : pd [2, 2] wXSq = fun _ : Coord4 ↦ (2 : ℝ) := funext fun y ↦ by
    rw [pd_cons, h2, pd_cons, pd_nil, partialDeriv_const_mul (differentiableAt_proj 2 y),
      partialDeriv_proj]
    simp
  have h23 : pd [2, 3] wXSq = fun _ : Coord4 ↦ (0 : ℝ) := funext fun y ↦ by
    rw [pd_cons, h2, pd_cons, pd_nil, partialDeriv_const_mul (differentiableAt_proj 2 y),
      partialDeriv_proj]
    simp
  have h33 : pd [3, 3] wXSq = fun _ : Coord4 ↦ (0 : ℝ) := funext fun y ↦ by
    rw [pd_cons, h3, pd_cons, pd_nil, partialDeriv_const]
  refine ⟨congrFun h22 z, congrFun h23 z, congrFun h33 z, ?_, ?_, ?_, ?_⟩
  · rw [show ([2, 2, 2] : List (Fin 4)) = [2, 2] ++ [2] from rfl, pd_append, h22, pd_cons,
      pd_nil, partialDeriv_const]
  · rw [show ([2, 3, 3] : List (Fin 4)) = [2, 3] ++ [3] from rfl, pd_append, h23, pd_cons,
      pd_nil, partialDeriv_const]
  · rw [show ([2, 2, 3] : List (Fin 4)) = [2, 2] ++ [3] from rfl, pd_append, h22, pd_cons,
      pd_nil, partialDeriv_const]
  · rw [show ([3, 3, 3] : List (Fin 4)) = [3, 3] ++ [3] from rfl, pd_append, h33, pd_cons,
      pd_nil, partialDeriv_const]

/-- Flat profile `w(u, r, x, y) = 0`. -/
def wZero (_ : Coord4) : ℝ := 0

theorem wZero_def (z : Coord4) : wZero z = 0 := by rfl

theorem wZero_contDiffOn : ContDiffOn ℝ ∞ wZero halfSpace4 := contDiffOn_const

theorem wZero_indep_r (z₁ z₂ : Coord4) (_ : z₁ 0 = z₂ 0) (_ : z₁ 2 = z₂ 2) (_ : z₁ 3 = z₂ 3) :
    wZero z₁ = wZero z₂ := by rfl

private theorem wZero_partial2 (a b : Fin 4) (z : Coord4) :
    partialDeriv a (partialDeriv b wZero) z = 0 := by
  have h1 : partialDeriv b wZero = fun _ ↦ 0 := funext fun y ↦ partialDeriv_const b 0 y
  rw [h1]; exact partialDeriv_const a 0 z

private theorem wZero_pd2 (a b : Fin 4) (z : Coord4) : pd [a, b] wZero z = 0 := by
  rw [pd_cons, pd_cons, pd_nil]; exact wZero_partial2 b a z

/-- Conformally flat non-flat profile `w(u, r, x, y) = x² + y²` (`w₃₃ = w₄₄ = 2, w₃₄ = 0`). -/
def wHarm (z : Coord4) : ℝ := z 2 ^ 2 + z 3 ^ 2

theorem wHarm_def (z : Coord4) : wHarm z = z 2 ^ 2 + z 3 ^ 2 := by rfl

theorem wHarm_contDiffOn : ContDiffOn ℝ ∞ wHarm halfSpace4 :=
  (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 2).contDiff.pow 2).add
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 3).contDiff.pow 2)).contDiffOn

theorem wHarm_indep_r (z₁ z₂ : Coord4) (_ : z₁ 0 = z₂ 0) (h2 : z₁ 2 = z₂ 2)
    (h3 : z₁ 3 = z₂ 3) : wHarm z₁ = wHarm z₂ := by simp [wHarm, h2, h3]

private theorem wHarm_pd_table (z : Coord4) :
    pd [2, 2] wHarm z = 2 ∧ pd [2, 3] wHarm z = 0 ∧ pd [3, 3] wHarm z = 2 := by
  have h2 : partialDeriv 2 wHarm = fun y : Coord4 ↦ 2 * y 2 := funext fun y ↦ by
    change partialDeriv 2 (fun u : Coord4 ↦ wHarm u) y = _
    simp_rw [wHarm_def]
    rw [partialDeriv_add (differentiableAt_pow_proj 2 2 y) (differentiableAt_pow_proj 3 2 y),
      partialDeriv_sq, partialDeriv_sq]
    simp
  have h3 : partialDeriv 3 wHarm = fun y : Coord4 ↦ 2 * y 3 := funext fun y ↦ by
    change partialDeriv 3 (fun u : Coord4 ↦ wHarm u) y = _
    simp_rw [wHarm_def]
    rw [partialDeriv_add (differentiableAt_pow_proj 2 2 y) (differentiableAt_pow_proj 3 2 y),
      partialDeriv_sq, partialDeriv_sq]
    simp
  refine ⟨?_, ?_, ?_⟩
  · rw [pd_cons, h2, pd_cons, pd_nil, partialDeriv_const_mul (differentiableAt_proj 2 z),
      partialDeriv_proj]
    simp
  · rw [pd_cons, h2, pd_cons, pd_nil, partialDeriv_const_mul (differentiableAt_proj 2 z),
      partialDeriv_proj]
    simp
  · rw [pd_cons, h3, pd_cons, pd_nil, partialDeriv_const_mul (differentiableAt_proj 3 z),
      partialDeriv_proj]
    simp

/-- Ricci-flat non-flat profile `w(u, r, x, y) = x² - y²` (`w₃₃ = 2, w₄₄ = -2, w₃₄ = 0`). -/
def wDiff (z : Coord4) : ℝ := z 2 ^ 2 - z 3 ^ 2

theorem wDiff_def (z : Coord4) : wDiff z = z 2 ^ 2 - z 3 ^ 2 := by rfl

theorem wDiff_contDiffOn : ContDiffOn ℝ ∞ wDiff halfSpace4 :=
  (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 2).contDiff.pow 2).sub
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 3).contDiff.pow 2)).contDiffOn

theorem wDiff_indep_r (z₁ z₂ : Coord4) (_ : z₁ 0 = z₂ 0) (h2 : z₁ 2 = z₂ 2)
    (h3 : z₁ 3 = z₂ 3) : wDiff z₁ = wDiff z₂ := by simp [wDiff, h2, h3]

private theorem wDiff_pd_table (z : Coord4) :
    pd [2, 2] wDiff z = 2 ∧ pd [2, 3] wDiff z = 0 ∧ pd [3, 3] wDiff z = -2 := by
  have h2 : partialDeriv 2 wDiff = fun y : Coord4 ↦ 2 * y 2 := funext fun y ↦ by
    change partialDeriv 2 (fun u : Coord4 ↦ u 2 ^ 2 - u 3 ^ 2) y = _
    rw [partialDeriv_sub (differentiableAt_pow_proj 2 2 y) (differentiableAt_pow_proj 3 2 y),
      partialDeriv_sq, partialDeriv_sq]
    simp
  have h3 : partialDeriv 3 wDiff = fun y : Coord4 ↦ -(2 * y 3) := funext fun y ↦ by
    change partialDeriv 3 (fun u : Coord4 ↦ u 2 ^ 2 - u 3 ^ 2) y = _
    rw [partialDeriv_sub (differentiableAt_pow_proj 2 2 y) (differentiableAt_pow_proj 3 2 y),
      partialDeriv_sq, partialDeriv_sq]
    simp
  refine ⟨?_, ?_, ?_⟩
  · rw [pd_cons, h2, pd_cons, pd_nil, partialDeriv_const_mul (differentiableAt_proj 2 z),
      partialDeriv_proj]
    simp
  · rw [pd_cons, h2, pd_cons, pd_nil, partialDeriv_const_mul (differentiableAt_proj 2 z),
      partialDeriv_proj]
    simp
  · rw [pd_cons, h3, pd_cons, pd_nil,
      partialDeriv_neg ((differentiableAt_proj 3 z).const_mul 2),
      partialDeriv_const_mul (differentiableAt_proj 3 z), partialDeriv_proj]
    simp

/-- Degenerate Hessian profile `w(u, r, x, y) = (x + y)² / 2` (`w₃₃ = w₃₄ = w₄₄ = 1`). -/
def wCompatR (z : Coord4) : ℝ := (z 2 + z 3) ^ 2 / 2

theorem wCompatR_def (z : Coord4) : wCompatR z = (z 2 + z 3) ^ 2 / 2 := by rfl

theorem wCompatR_contDiffOn : ContDiffOn ℝ ∞ wCompatR halfSpace4 :=
  ((((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 2).contDiff.add
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 3).contDiff).pow 2).div_const 2).contDiffOn

theorem wCompatR_indep_r (z₁ z₂ : Coord4) (_ : z₁ 0 = z₂ 0) (h2 : z₁ 2 = z₂ 2)
    (h3 : z₁ 3 = z₂ 3) : wCompatR z₁ = wCompatR z₂ := by simp [wCompatR, h2, h3]

private theorem wCompatR_pd_table (z : Coord4) :
    pd [2, 2] wCompatR z = 1 ∧ pd [2, 3] wCompatR z = 1 ∧ pd [3, 3] wCompatR z = 1 := by
  have heq : wCompatR = fun y : Coord4 ↦ y 2 ^ 2 / 2 + y 2 * y 3 + y 3 ^ 2 / 2 :=
    funext fun y ↦ by rw [wCompatR_def]; ring
  have pd_fn : ∀ k : Fin 4, k = 2 ∨ k = 3 →
      partialDeriv k wCompatR = fun y : Coord4 ↦ y 2 + y 3 := fun k hk ↦ funext fun y ↦ by
    have hd1 := differentiableAt_half_sq 2 y
    have hd2 := (differentiableAt_proj 2 y).fun_mul (differentiableAt_proj 3 y)
    have hd3 := differentiableAt_half_sq 3 y
    rw [heq, partialDeriv_add (hd1.fun_add hd2) hd3, partialDeriv_add hd1 hd2,
      partialDeriv_half_sq, partialDeriv_mul (differentiableAt_proj 2 y)
        (differentiableAt_proj 3 y),
      partialDeriv_half_sq, partialDeriv_proj, partialDeriv_proj]
    rcases hk with rfl | rfl <;> simp
  refine ⟨?_, ?_, ?_⟩
  · rw [pd_cons, pd_fn 2 (Or.inl rfl), pd_cons, pd_nil,
      partialDeriv_add (differentiableAt_proj 2 z) (differentiableAt_proj 3 z),
      partialDeriv_proj, partialDeriv_proj]
    simp
  · rw [pd_cons, pd_fn 2 (Or.inl rfl), pd_cons, pd_nil,
      partialDeriv_add (differentiableAt_proj 2 z) (differentiableAt_proj 3 z),
      partialDeriv_proj, partialDeriv_proj]
    simp
  · rw [pd_cons, pd_fn 3 (Or.inr rfl), pd_cons, pd_nil,
      partialDeriv_add (differentiableAt_proj 2 z) (differentiableAt_proj 3 z),
      partialDeriv_proj, partialDeriv_proj]
    simp

/-- Profile `w(u, r, x, y) = x² / 2 + x y / 3 + y² / 2` (`w₃₃ = w₄₄ = 1`, `w₃₄ = 1 / 3`). -/
def wCompatP (z : Coord4) : ℝ := z 2 ^ 2 / 2 + z 2 * z 3 / 3 + z 3 ^ 2 / 2

theorem wCompatP_def (z : Coord4) :
    wCompatP z = z 2 ^ 2 / 2 + z 2 * z 3 / 3 + z 3 ^ 2 / 2 := by rfl

theorem wCompatP_contDiffOn : ContDiffOn ℝ ∞ wCompatP halfSpace4 :=
  have hx := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 2).contDiff
  have hy := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 3).contDiff
  (((hx.pow 2).div_const 2).add ((hx.mul hy).div_const 3)).add
    ((hy.pow 2).div_const 2) |>.contDiffOn

theorem wCompatP_indep_r (z₁ z₂ : Coord4) (_ : z₁ 0 = z₂ 0) (h2 : z₁ 2 = z₂ 2)
    (h3 : z₁ 3 = z₂ 3) : wCompatP z₁ = wCompatP z₂ := by simp [wCompatP, h2, h3]

private theorem wCompatP_pd_table (z : Coord4) :
    pd [2, 2] wCompatP z = 1 ∧ pd [2, 3] wCompatP z = 1 / 3 ∧ pd [3, 3] wCompatP z = 1 := by
  have pd_2 : partialDeriv 2 wCompatP = fun y : Coord4 ↦ y 2 + (1 / 3 : ℝ) * y 3 :=
    funext fun y ↦ by
      have hd1 := differentiableAt_half_sq 2 y
      have hd2 : DifferentiableAt ℝ (fun u : Coord4 ↦ u 2 * u 3 / 3) y :=
        differentiableAt_div ((differentiableAt_proj 2 y).fun_mul (differentiableAt_proj 3 y))
          (differentiableAt_const (3 : ℝ)) (by norm_num)
      have hd3 := differentiableAt_half_sq 3 y
      have h2m : partialDeriv 2 (fun u : Coord4 ↦ u 2 * u 3 / 3) y = y 3 / 3 := by
        rw [show (fun u : Coord4 ↦ u 2 * u 3 / 3) = fun u ↦ (1 / 3 : ℝ) * (u 2 * u 3) from
            funext fun u ↦ by ring,
          partialDeriv_const_mul ((differentiableAt_proj 2 y).fun_mul (differentiableAt_proj 3 y)),
          partialDeriv_mul (differentiableAt_proj 2 y) (differentiableAt_proj 3 y),
          partialDeriv_proj, partialDeriv_proj]
        simp; ring
      change partialDeriv 2 (fun u : Coord4 ↦ u 2 ^ 2 / 2 + u 2 * u 3 / 3 + u 3 ^ 2 / 2) y = _
      rw [partialDeriv_add (hd1.fun_add hd2) hd3, partialDeriv_add hd1 hd2,
        partialDeriv_half_sq, h2m, partialDeriv_half_sq]
      simp; ring
  have pd_3 : partialDeriv 3 wCompatP = fun y : Coord4 ↦ (1 / 3 : ℝ) * y 2 + y 3 :=
    funext fun y ↦ by
      have hd1 := differentiableAt_half_sq 2 y
      have hd2 : DifferentiableAt ℝ (fun u : Coord4 ↦ u 2 * u 3 / 3) y :=
        differentiableAt_div ((differentiableAt_proj 2 y).fun_mul (differentiableAt_proj 3 y))
          (differentiableAt_const (3 : ℝ)) (by norm_num)
      have hd3 := differentiableAt_half_sq 3 y
      have h3m : partialDeriv 3 (fun u : Coord4 ↦ u 2 * u 3 / 3) y = y 2 / 3 := by
        rw [show (fun u : Coord4 ↦ u 2 * u 3 / 3) = fun u ↦ (1 / 3 : ℝ) * (u 2 * u 3) from
            funext fun u ↦ by ring,
          partialDeriv_const_mul ((differentiableAt_proj 2 y).fun_mul (differentiableAt_proj 3 y)),
          partialDeriv_mul (differentiableAt_proj 2 y) (differentiableAt_proj 3 y),
          partialDeriv_proj, partialDeriv_proj]
        simp; ring
      change partialDeriv 3 (fun u : Coord4 ↦ u 2 ^ 2 / 2 + u 2 * u 3 / 3 + u 3 ^ 2 / 2) y = _
      rw [partialDeriv_add (hd1.fun_add hd2) hd3, partialDeriv_add hd1 hd2,
        partialDeriv_half_sq, h3m, partialDeriv_half_sq]
      simp; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [pd_cons, pd_2, pd_cons, pd_nil,
      partialDeriv_add (differentiableAt_proj 2 z) ((differentiableAt_proj 3 z).const_mul _),
      partialDeriv_const_mul (differentiableAt_proj 3 z), partialDeriv_proj, partialDeriv_proj]
    simp
  · rw [pd_cons, pd_2, pd_cons, pd_nil,
      partialDeriv_add (differentiableAt_proj 2 z) ((differentiableAt_proj 3 z).const_mul _),
      partialDeriv_const_mul (differentiableAt_proj 3 z), partialDeriv_proj, partialDeriv_proj]
    simp
  · rw [pd_cons, pd_3, pd_cons, pd_nil,
      partialDeriv_add ((differentiableAt_proj 2 z).const_mul _) (differentiableAt_proj 3 z),
      partialDeriv_const_mul (differentiableAt_proj 2 z), partialDeriv_proj, partialDeriv_proj]
    simp

/-- Profile `w(u, r, x, y) = (u² + 1) (x² + y²) / 2` distinguishing sum vs product in `Θ`. -/
def wWeakTheta (z : Coord4) : ℝ := (z 0 ^ 2 + 1) * (z 2 ^ 2 + z 3 ^ 2) / 2

theorem wWeakTheta_def (z : Coord4) :
    wWeakTheta z = (z 0 ^ 2 + 1) * (z 2 ^ 2 + z 3 ^ 2) / 2 := by rfl

theorem wWeakTheta_contDiffOn : ContDiffOn ℝ ∞ wWeakTheta halfSpace4 :=
  have hu := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 0).contDiff
  have hx := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 2).contDiff
  have hy := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 3).contDiff
  ((((hu.pow 2).add contDiff_const).mul ((hx.pow 2).add (hy.pow 2))).div_const 2).contDiffOn

theorem wWeakTheta_indep_r (z₁ z₂ : Coord4) (h0 : z₁ 0 = z₂ 0) (h2 : z₁ 2 = z₂ 2)
    (h3 : z₁ 3 = z₂ 3) : wWeakTheta z₁ = wWeakTheta z₂ := by simp [wWeakTheta, h0, h2, h3]

private theorem wWeakTheta_pd_table (z : Coord4) :
    pd [2, 2] wWeakTheta z = z 0 ^ 2 + 1 ∧ pd [3, 3] wWeakTheta z = z 0 ^ 2 + 1 ∧
    pd [0, 2, 2] wWeakTheta z = 2 * z 0 ∧ pd [0, 3, 3] wWeakTheta z = 2 * z 0 := by
  have hfn : wWeakTheta = fun y : Coord4 ↦ (y 0 ^ 2 + 1) * (y 2 ^ 2 / 2 + y 3 ^ 2 / 2) :=
    funext fun y ↦ by rw [wWeakTheta_def]; ring
  have ha : ∀ y : Coord4, DifferentiableAt ℝ (fun u : Coord4 ↦ u 0 ^ 2 + 1) y := fun y ↦
    (differentiableAt_pow_proj 0 2 y).add (differentiableAt_const (1 : ℝ))
  have hb : ∀ y : Coord4, DifferentiableAt ℝ (fun u : Coord4 ↦ u 2 ^ 2 / 2 + u 3 ^ 2 / 2) y :=
    fun y ↦ (differentiableAt_half_sq 2 y).fun_add (differentiableAt_half_sq 3 y)
  have pd0 : partialDeriv 0 wWeakTheta =
      fun y : Coord4 ↦ 2 * y 0 * (y 2 ^ 2 / 2 + y 3 ^ 2 / 2) := funext fun y ↦ by
    rw [hfn, partialDeriv_mul (ha y) (hb y),
      partialDeriv_add (differentiableAt_pow_proj 0 2 y) (differentiableAt_const (1 : ℝ)),
      partialDeriv_add (differentiableAt_half_sq 2 y) (differentiableAt_half_sq 3 y),
      partialDeriv_sq, partialDeriv_const, partialDeriv_half_sq, partialDeriv_half_sq]
    simp
  have pd2 : partialDeriv 2 wWeakTheta = fun y : Coord4 ↦ (y 0 ^ 2 + 1) * y 2 :=
    funext fun y ↦ by
      rw [hfn, partialDeriv_mul (ha y) (hb y),
        partialDeriv_add (differentiableAt_pow_proj 0 2 y) (differentiableAt_const (1 : ℝ)),
        partialDeriv_add (differentiableAt_half_sq 2 y) (differentiableAt_half_sq 3 y),
        partialDeriv_sq, partialDeriv_const, partialDeriv_half_sq, partialDeriv_half_sq]
      simp
  have pd3 : partialDeriv 3 wWeakTheta = fun y : Coord4 ↦ (y 0 ^ 2 + 1) * y 3 :=
    funext fun y ↦ by
      rw [hfn, partialDeriv_mul (ha y) (hb y),
        partialDeriv_add (differentiableAt_pow_proj 0 2 y) (differentiableAt_const (1 : ℝ)),
        partialDeriv_add (differentiableAt_half_sq 2 y) (differentiableAt_half_sq 3 y),
        partialDeriv_sq, partialDeriv_const, partialDeriv_half_sq, partialDeriv_half_sq]
      simp
  have pd02 : pd [0, 2] wWeakTheta = fun y : Coord4 ↦ 2 * y 0 * y 2 := funext fun y ↦ by
    rw [pd_cons, pd0, pd_cons, pd_nil,
      partialDeriv_mul ((differentiableAt_proj 0 y).const_mul 2) (hb y),
      partialDeriv_add (differentiableAt_half_sq 2 y) (differentiableAt_half_sq 3 y),
      partialDeriv_const_mul (differentiableAt_proj 0 y), partialDeriv_proj,
      partialDeriv_half_sq, partialDeriv_half_sq]
    simp
  have pd03 : pd [0, 3] wWeakTheta = fun y : Coord4 ↦ 2 * y 0 * y 3 := funext fun y ↦ by
    rw [pd_cons, pd0, pd_cons, pd_nil,
      partialDeriv_mul ((differentiableAt_proj 0 y).const_mul 2) (hb y),
      partialDeriv_add (differentiableAt_half_sq 2 y) (differentiableAt_half_sq 3 y),
      partialDeriv_const_mul (differentiableAt_proj 0 y), partialDeriv_proj,
      partialDeriv_half_sq, partialDeriv_half_sq]
    simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pd_cons, pd2, pd_cons, pd_nil,
      partialDeriv_mul (ha z) (differentiableAt_proj 2 z),
      partialDeriv_add (differentiableAt_pow_proj 0 2 z) (differentiableAt_const (1 : ℝ)),
      partialDeriv_sq, partialDeriv_const, partialDeriv_proj]
    simp
  · rw [pd_cons, pd3, pd_cons, pd_nil,
      partialDeriv_mul (ha z) (differentiableAt_proj 3 z),
      partialDeriv_add (differentiableAt_pow_proj 0 2 z) (differentiableAt_const (1 : ℝ)),
      partialDeriv_sq, partialDeriv_const, partialDeriv_proj]
    simp
  · rw [show ([0, 2, 2] : List (Fin 4)) = [0, 2] ++ [2] from rfl, pd_append, pd02, pd_cons,
      pd_nil, partialDeriv_mul ((differentiableAt_proj 0 z).const_mul 2)
        (differentiableAt_proj 2 z),
      partialDeriv_const_mul (differentiableAt_proj 0 z), partialDeriv_proj, partialDeriv_proj]
    simp
  · rw [show ([0, 3, 3] : List (Fin 4)) = [0, 3] ++ [3] from rfl, pd_append, pd03, pd_cons,
      pd_nil, partialDeriv_mul ((differentiableAt_proj 0 z).const_mul 2)
        (differentiableAt_proj 3 z),
      partialDeriv_const_mul (differentiableAt_proj 0 z), partialDeriv_proj, partialDeriv_proj]
    simp

/-- pp-wave profile `h(u, r, x, y) = x² / 2` (`h₃₃ = 1, h₃₄ = h₄₄ = 0`). -/
def hHalfXSq (z : Coord4) : ℝ := z 2 ^ 2 / 2

theorem hHalfXSq_def (z : Coord4) : hHalfXSq z = z 2 ^ 2 / 2 := by rfl

theorem hHalfXSq_contDiffOn : ContDiffOn ℝ ∞ hHalfXSq halfSpace4 :=
  (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 2).contDiff.pow 2).div_const 2).contDiffOn

theorem hHalfXSq_indep_r (z₁ z₂ : Coord4) (_ : z₁ 0 = z₂ 0) (h2 : z₁ 2 = z₂ 2)
    (_ : z₁ 3 = z₂ 3) : hHalfXSq z₁ = hHalfXSq z₂ := by simp [hHalfXSq, h2]

private theorem hHalfXSq_pd_table (z : Coord4) :
    pd [2, 2] hHalfXSq z = 1 ∧ pd [3, 3] hHalfXSq z = 0 := by
  have h2 : partialDeriv 2 hHalfXSq = fun y : Coord4 ↦ y 2 := funext fun y ↦ by
    change partialDeriv 2 (fun u : Coord4 ↦ hHalfXSq u) y = _
    simp_rw [hHalfXSq_def]
    exact partialDeriv_half_sq 2 2 y
  have h3 : partialDeriv 3 hHalfXSq = fun _ : Coord4 ↦ (0 : ℝ) := funext fun y ↦ by
    change partialDeriv 3 (fun u : Coord4 ↦ hHalfXSq u) y = _
    simp_rw [hHalfXSq_def]
    exact partialDeriv_half_sq 3 2 y
  refine ⟨?_, ?_⟩
  · rw [pd_cons, h2, pd_cons, pd_nil, partialDeriv_proj]; simp
  · rw [pd_cons, h3, pd_cons, pd_nil, partialDeriv_const]

end Profiles

/-! ### 2. Section 3 and Comparison Counterexamples -/

section Discrepancies

/-- Source discrepancy note (`main.tex` L294, general): at any point with `z.1 2 ≠ 1` and
`w₃₃ + w₄₄ ≠ 0` (when `c ≠ 0` and `G_grav ≠ 0`), the exact `T₀₀` differs from the printed
formula with `x²` in the denominator. -/
theorem erratum_L294_T11_formula (w : Coord4 → ℝ) (hw_smooth : ContDiffOn ℝ ∞ w halfSpace4)
    (hw_indep_r : ∀ z₁ z₂ : Coord4, z₁ 0 = z₂ 0 → z₁ 2 = z₂ 2 → z₁ 3 = z₂ 3 → w z₁ = w z₂)
    (p : ℝ) (hp : p ≠ 0) {c G_grav : ℝ} (hc : c ≠ 0) (hG : G_grav ≠ 0) {z : halfSpace4}
    (hx1 : z.1 2 ≠ 1) (hw_nz : pd [2, 2] w z.1 + pd [3, 3] w z.1 ≠ 0) :
    energyMomentumTensor (prmMetric w hw_smooth hw_indep_r p hp) c G_grav z
        (coordField4 0 z) (coordField4 0 z) ≠
      -(c ^ 4 * (p ^ 2 * pd [2, 2] w z.1 * z.1 2 + p ^ 2 * pd [3, 3] w z.1 * z.1 2)) /
        (16 * Real.pi * G_grav * z.1 2 ^ 2) := by
  rw [energyMomentumTensor_prmMetric_eq]
  simp only [and_self, ↓reduceIte]
  have hx0 := halfSpace4_x_ne_zero z
  have hden1 : 16 * Real.pi * G_grav ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hG
  have hden2 : 16 * Real.pi * G_grav * z.1 2 ^ 2 ≠ 0 := mul_ne_zero hden1 (pow_ne_zero 2 hx0)
  intro heq
  rw [div_eq_div_iff hden1 hden2] at heq
  have hprod : c ^ 4 * p ^ 2 * z.1 2 * (pd [2, 2] w z.1 + pd [3, 3] w z.1) *
      (16 * Real.pi * G_grav) * (z.1 2 ^ 2 - 1) = 0 := by linarith
  have hc1 : c ^ 4 * p ^ 2 * z.1 2 * (pd [2, 2] w z.1 + pd [3, 3] w z.1) *
      (16 * Real.pi * G_grav) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 hc) (pow_ne_zero 2 hp))
      hx0) hw_nz) hden1
  have hsq1 : z.1 2 ^ 2 = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hc1)
  have hxpos : 0 < z.1 2 := mem_halfSpace4_iff.mp z.2
  have hfact : (z.1 2 - 1) * (z.1 2 + 1) = 0 := by linarith
  rcases mul_eq_zero.mp hfact with h | h
  · exact hx1 (sub_eq_zero.mp h)
  · linarith

/-- Source discrepancy note (`main.tex` L294, concrete witness): for `w = x²` (`p = c = G = 1`) at
`z₂ = (0, 0, 2, 0)`, `T₀₀ = -1 / (4 π) ≠ -1 / (16 π)`. -/
theorem erratum_L294_T11_witness :
    let g := prmMetric wXSq wXSq_contDiffOn wXSq_indep_r 1 one_ne_zero
    let z₂ : halfSpace4 := ⟨2 • coordVec 2, by simp [mem_halfSpace4_iff, coordVec_apply]⟩
    energyMomentumTensor g 1 1 z₂ (coordField4 0 z₂) (coordField4 0 z₂) =
      -(1 / (4 * Real.pi)) ∧
    energyMomentumTensor g 1 1 z₂ (coordField4 0 z₂) (coordField4 0 z₂) ≠
      -(1 / (16 * Real.pi)) := by
  dsimp only
  let g := prmMetric wXSq wXSq_contDiffOn wXSq_indep_r 1 one_ne_zero
  let z₂ : halfSpace4 := ⟨2 • coordVec 2, by simp [mem_halfSpace4_iff, coordVec_apply]⟩
  obtain ⟨h22, _, h33, _⟩ := wXSq_pd_table z₂.1
  have hx : z₂.1 2 = 2 := by simp [z₂, coordVec_apply]
  have hval : energyMomentumTensor g 1 1 z₂ (coordField4 0 z₂) (coordField4 0 z₂) =
      -(1 / (4 * Real.pi)) := by
    rw [energyMomentumTensor_prmMetric_eq]
    simp only [and_self, ↓reduceIte, h22, h33, hx]
    field_simp [Real.pi_ne_zero]; ring
  refine ⟨hval, fun heq ↦ ?_⟩
  rw [hval] at heq
  field_simp [Real.pi_ne_zero] at heq
  linarith [Real.pi_pos]

/-- Source discrepancy note (`main.tex` L309, L379, L403): for `w = x²` (`w₃₃ + w₄₄ = 2`,
constant nonzero), `S` and `T` are Codazzi type (`div R = div C = div P = 0`), while `T` is
neither cyclic parallel nor covariantly constant (and `S` is not cyclic parallel), providing a
counterexample to the unconditional printed statements of Theorems 3.1(i), 3.1(xv), and 3.2(iii). -/
theorem erratum_L309_L379_L403_wXSq :
    let g := prmMetric wXSq wXSq_contDiffOn wXSq_indep_r 1 one_ne_zero
    let S := ricciTensor02 g
    let T := energyMomentumTensor g 1 1
    (∀ z : halfSpace4, pd [2, 2] wXSq z.1 + pd [3, 3] wXSq z.1 = 2) ∧
    (∀ z : halfSpace4, T z ≠ 0) ∧
    IsCodazziBilin g S ∧ IsCodazziBilin g T ∧
    divTensor04 g (riemannTensor04 g) = 0 ∧
    divTensor04 g (conformalCurvature04 g) = 0 ∧
    divTensor04 g (projectiveCurvature04 g) = 0 ∧
    ¬ IsCyclicParallelSumBilin g S ∧
    ¬ IsCyclicParallelSumBilin g T ∧
    ¬ IsSymmetric02 g T := by
  dsimp only
  have hsum : ∀ z : halfSpace4, pd [2, 2] wXSq z.1 + pd [3, 3] wXSq z.1 = 2 := fun z ↦ by
    obtain ⟨h22, _, h33, _⟩ := wXSq_pd_table z.1; linarith
  have hdiv : ∀ z : halfSpace4,
      pd [2, 2, 2] wXSq z.1 + pd [2, 3, 3] wXSq z.1 = 0 ∧
      pd [2, 2, 3] wXSq z.1 + pd [3, 3, 3] wXSq z.1 = 0 := fun z ↦ by
    obtain ⟨_, _, _, h222, h233, h223, h333⟩ := wXSq_pd_table z.1
    exact ⟨by linarith, by linarith⟩
  have hsum_ne : ∀ z : halfSpace4, pd [2, 2] wXSq z.1 + pd [3, 3] wXSq z.1 ≠ 0 := fun z h ↦ by
    rw [hsum z] at h; norm_num at h
  let z₀ : halfSpace4 := ⟨coordVec 2, by simp [mem_halfSpace4_iff, coordVec_apply]⟩
  have hT_ne : ∀ z : halfSpace4,
      energyMomentumTensor (prmMetric wXSq wXSq_contDiffOn wXSq_indep_r 1 one_ne_zero) 1 1 z ≠ 0 :=
    fun z hT ↦ by
      have h0 := congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe hT)
        (coordField4 0 z))) (coordField4 0 z)
      rw [energyMomentumTensor_prmMetric_eq] at h0
      simp only [and_self, ↓reduceIte, one_pow, one_mul, mul_one, hsum z,
        LinearMap.zero_apply] at h0
      rw [div_eq_zero_iff] at h0
      rcases h0 with h | h
      · exact (halfSpace4_x_ne_zero z) (by linarith)
      · exact absurd h (mul_ne_zero (by norm_num) Real.pi_ne_zero)
  have hnotCycT : ¬ IsCyclicParallelSumBilin
      (prmMetric wXSq wXSq_contDiffOn wXSq_indep_r 1 one_ne_zero)
      (energyMomentumTensor (prmMetric wXSq wXSq_contDiffOn wXSq_indep_r 1 one_ne_zero) 1 1) := by
    rw [isCyclicParallelSumBilin_prmMetric_energyMomentum_iff wXSq wXSq_contDiffOn wXSq_indep_r
      1 one_ne_zero 1 1 one_ne_zero one_ne_zero]
    push Not; exact ⟨z₀, hsum_ne z₀⟩
  have hnotSymT : ¬ IsSymmetric02
      (prmMetric wXSq wXSq_contDiffOn wXSq_indep_r 1 one_ne_zero)
      (energyMomentumTensor (prmMetric wXSq wXSq_contDiffOn wXSq_indep_r 1 one_ne_zero) 1 1) := by
    rw [isSymmetric02_prmMetric_energyMomentum_iff wXSq wXSq_contDiffOn wXSq_indep_r
      1 one_ne_zero 1 1 one_ne_zero one_ne_zero]
    push Not; exact ⟨z₀, hsum_ne z₀⟩
  exact ⟨hsum, hT_ne,
    (isCodazziBilin_prmMetric_iff wXSq wXSq_contDiffOn wXSq_indep_r 1 one_ne_zero).mpr hdiv,
    isCodazziBilin_prmMetric_energyMomentum_of wXSq wXSq_contDiffOn wXSq_indep_r
      1 one_ne_zero 1 1 hdiv,
    (divTensor04_prmMetric_riemann_eq_zero_iff wXSq wXSq_contDiffOn wXSq_indep_r
      1 one_ne_zero).mpr hdiv,
    (divTensor04_prmMetric_conformal_eq_zero_iff wXSq wXSq_contDiffOn wXSq_indep_r
      1 one_ne_zero).mpr hdiv,
    (divTensor04_prmMetric_projective_eq_zero_iff wXSq wXSq_contDiffOn wXSq_indep_r
      1 one_ne_zero).mpr hdiv,
    not_isCyclicParallelSumBilin_prmMetric wXSq wXSq_contDiffOn wXSq_indep_r 1 one_ne_zero
      ⟨z₀, hsum_ne z₀⟩,
    hnotCycT, hnotSymT⟩

/-- Erratum `main.tex` L309: for `w ≡ 0`, `S = 0` is both Codazzi type and cyclic parallel (and
the metric is locally and conformally symmetric). -/
theorem erratum_L309_wZero :
    let g := prmMetric wZero wZero_contDiffOn wZero_indep_r 1 one_ne_zero
    let S := ricciTensor02 g
    (∀ z : halfSpace4, S z = 0) ∧ IsCodazziBilin g S ∧ IsCyclicParallelSumBilin g S ∧
    IsLocallySymmetric g ∧ IsConformallySymmetric g := by
  dsimp only
  have hS : ∀ z : halfSpace4,
      ricciTensor02 (prmMetric wZero wZero_contDiffOn wZero_indep_r 1 one_ne_zero) z = 0 :=
    fun z ↦ (ricciTensor02_prmMetric_eq_zero_iff wZero wZero_contDiffOn wZero_indep_r
      1 one_ne_zero z).mpr (by simp [wZero_partial2])
  have hR : ∀ z : halfSpace4,
      riemannTensor04 (prmMetric wZero wZero_contDiffOn wZero_indep_r 1 one_ne_zero) z = 0 :=
    fun z ↦ by
      apply tensor04_eq_of_coordField4; intro i j l m
      rw [riemannTensor04_prmMetric_eq]
      have hbasic : ∀ a b c d : Fin 4, prmRiemannBasic wZero z.1 a b c d = 0 := fun a b c d ↦ by
        by_cases ha : a = 0 ∧ c = 0
        · rcases ha with ⟨rfl, rfl⟩
          simp only [prmRiemannBasic_def, and_self, ↓reduceIte, pd_cons, pd_nil,
            wZero_partial2, mul_zero, zero_div, neg_zero]
          fin_cases b <;> fin_cases d <;> rfl
        · simp [prmRiemannBasic_def, ha]
      simp [prmRiemannEntry_def, hbasic]
  have hC : ∀ z : halfSpace4,
      conformalCurvature04 (prmMetric wZero wZero_contDiffOn wZero_indep_r 1 one_ne_zero) z = 0 :=
    fun z ↦ by
      apply tensor04_eq_of_coordField4; intro i j l m
      rw [conformalCurvature04_prmMetric_eq]
      have hbasic : ∀ a b c d : Fin 4, prmWeylBasic wZero z.1 a b c d = 0 := fun a b c d ↦ by
        by_cases ha : a = 0 ∧ c = 0
        · rcases ha with ⟨rfl, rfl⟩
          simp only [prmWeylBasic_def, and_self, ↓reduceIte, pd_cons, pd_nil,
            wZero_partial2, sub_self, mul_zero, zero_div, neg_zero]
          fin_cases b <;> fin_cases d <;> rfl
        · simp [prmWeylBasic_def, ha]
      simp [prmWeylEntry_def, hbasic]
  have hcod : ∀ z : halfSpace4,
      pd [2, 2, 2] wZero z.1 + pd [2, 3, 3] wZero z.1 = 0 ∧
      pd [2, 2, 3] wZero z.1 + pd [3, 3, 3] wZero z.1 = 0 := fun z ↦ by
    have hpd3 : ∀ a b c : Fin 4, pd [a, b, c] wZero z.1 = 0 := fun a b c ↦ by
      rw [show ([a, b, c] : List (Fin 4)) = [a, b] ++ [c] from rfl, pd_append]
      have hfn : pd [a, b] wZero = fun _ ↦ (0 : ℝ) := funext (wZero_pd2 a b)
      rw [hfn, pd_cons, pd_nil, partialDeriv_const]
    simp [hpd3]
  exact ⟨hS,
    (isCodazziBilin_prmMetric_iff wZero wZero_contDiffOn wZero_indep_r 1 one_ne_zero).mpr hcod,
    (isCyclicParallelSumBilin_prmMetric_iff wZero wZero_contDiffOn wZero_indep_r 1 one_ne_zero).mpr
      (fun z ↦ by simp [wZero_partial2]),
    (isLocallySymmetric_prmMetric_iff wZero wZero_contDiffOn wZero_indep_r 1 one_ne_zero).mpr hR,
    (isConformallySymmetric_prmMetric_iff wZero wZero_contDiffOn wZero_indep_r 1 one_ne_zero).mpr
      hC⟩

/-- Erratum `main.tex` L587 (Dissimilarity 3): for `h = x² / 2` (`h₃₃ + h₄₄ = 1`), `ppWaveMetric`
admits a nonzero cyclic-parallel and covariantly constant `T`, while on `prmMetric` the equivalence
`IsCyclicParallelSumBilin ↔ IsSymmetric02` also holds unconditionally. -/
theorem erratum_L587_dissim3_ppWave
    (w : Coord4 → ℝ) (hw_smooth : ContDiffOn ℝ ∞ w halfSpace4)
    (hw_indep_r : ∀ z₁ z₂ : Coord4, z₁ 0 = z₂ 0 → z₁ 2 = z₂ 2 → z₁ 3 = z₂ 3 → w z₁ = w z₂)
    (p : ℝ) (hp : p ≠ 0) (c G_grav : ℝ) :
    let g_pp := ppWaveMetric hHalfXSq hHalfXSq_contDiffOn hHalfXSq_indep_r
    let T_pp := energyMomentumTensor g_pp 1 1
    let g_prm := prmMetric w hw_smooth hw_indep_r p hp
    let T_prm := energyMomentumTensor g_prm c G_grav
    (∀ z : halfSpace4, T_pp z ≠ 0) ∧
    IsSymmetric02 g_pp T_pp ∧ IsCyclicParallelSumBilin g_pp T_pp ∧
    (IsCyclicParallelSumBilin g_prm T_prm ↔ IsSymmetric02 g_prm T_prm) := by
  dsimp only
  have hsum : ∀ z : halfSpace4, pd [2, 2] hHalfXSq z.1 + pd [3, 3] hHalfXSq z.1 = 1 := fun z ↦ by
    obtain ⟨h22, h33⟩ := hHalfXSq_pd_table z.1; linarith
  have hT_ne : ∀ z : halfSpace4,
      energyMomentumTensor (ppWaveMetric hHalfXSq hHalfXSq_contDiffOn hHalfXSq_indep_r) 1 1 z ≠
        0 := fun z hT ↦ by
    have h0 := congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe hT)
      (coordField4 0 z))) (coordField4 0 z)
    rw [energyMomentumTensor_ppWaveMetric_eq] at h0
    simp only [and_self, ↓reduceIte, one_pow, mul_one, hsum z,
      LinearMap.zero_apply] at h0
    rw [div_eq_zero_iff] at h0
    rcases h0 with h | h
    · exact one_ne_zero h
    · exact absurd h (mul_ne_zero (by norm_num) Real.pi_ne_zero)
  have hsym : IsSymmetric02 (ppWaveMetric hHalfXSq hHalfXSq_contDiffOn hHalfXSq_indep_r)
      (energyMomentumTensor (ppWaveMetric hHalfXSq hHalfXSq_contDiffOn hHalfXSq_indep_r) 1 1) :=
    isSymmetric02_ppWaveMetric_energyMomentum_of_const hHalfXSq hHalfXSq_contDiffOn
      hHalfXSq_indep_r 1 1 fun z₁ z₂ _ _ ↦ by
        obtain ⟨a1, b1⟩ := hHalfXSq_pd_table z₁
        obtain ⟨a2, b2⟩ := hHalfXSq_pd_table z₂
        linarith
  exact ⟨hT_ne, hsym, hsym.isCyclicParallelSumBilin,
    isCyclicParallelSumBilin_prmMetric_energyMomentum_iff_isSymmetric02_uncond w hw_smooth
      hw_indep_r p hp c G_grav⟩

/-- Errata `main.tex` L313, L326, L377: for `w = x² + y²`, `R, S, P · ℛ, P · P` are all nowhere
zero (hence neither locally symmetric nor Ricci recurrent), yet `C = K = 0` everywhere, so the
metric is conformally symmetric, the denominator `4 w₃₄² + (w₄₄ - w₃₃)²` vanishes, and both
`C` and `K` are trivially Chaki pseudosymmetric and weakly symmetric. -/
theorem erratum_L313_L326_L377_wHarm :
    let g := prmMetric wHarm wHarm_contDiffOn wHarm_indep_r 1 one_ne_zero
    (∀ z : halfSpace4,
      riemannTensor04 g z ≠ 0 ∧ ricciTensor02 g z ≠ 0 ∧
      deszcz13 g z (projectiveCurvature04 g z) (riemannOp g z) ≠ 0 ∧
      deszcz04 g z (projectiveCurvature04 g z) (projectiveCurvature04 g z) ≠ 0) ∧
    ¬ IsLocallySymmetric g ∧ ¬ IsRicciRecurrent g ∧
    (∀ z : halfSpace4, conformalCurvature04 g z = 0 ∧ conharmonicCurvature04 g z = 0) ∧
    (∀ z : halfSpace4,
      4 * pd [2, 3] wHarm z.1 ^ 2 + (pd [3, 3] wHarm z.1 - pd [2, 2] wHarm z.1) ^ 2 = 0) ∧
    IsConformallySymmetric g ∧
    IsChakiDPseudosymmetric g (conformalCurvature04 g) ∧
    IsWeaklyDSymmetric g (conformalCurvature04 g) ∧
    IsChakiDPseudosymmetric g (conharmonicCurvature04 g) ∧
    IsWeaklyDSymmetric g (conharmonicCurvature04 g) := by
  dsimp only
  let g := prmMetric wHarm wHarm_contDiffOn wHarm_indep_r 1 one_ne_zero
  let z₀ : halfSpace4 := ⟨coordVec 2, by simp [mem_halfSpace4_iff, coordVec_apply]⟩
  have hS : ∀ z : halfSpace4, ricciTensor02 g z ≠ 0 := fun z ↦
    (ricciTensor02_prmMetric_eq_zero_iff wHarm wHarm_contDiffOn wHarm_indep_r
      1 one_ne_zero z).not.mpr (by
        obtain ⟨h22, _, h33⟩ := wHarm_pd_table z.1; linarith)
  have hR : ∀ z : halfSpace4, riemannTensor04 g z ≠ 0 := fun z hR0 ↦ by
    have h0 := congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe
      (congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe hR0)
        (coordField4 0 z))) (coordField4 2 z))) (coordField4 0 z))) (coordField4 2 z)
    obtain ⟨h22, _, _⟩ := wHarm_pd_table z.1
    rw [riemannTensor04_prmMetric_eq] at h0
    simp only [prmRiemannEntry_def, prmRiemannBasic_def, Fin.reduceEq, and_self, and_false,
      false_and, ↓reduceIte, LinearMap.zero_apply, h22] at h0
    exact halfSpace4_x_ne_zero z (by linarith)
  have hC0 : ∀ z : halfSpace4, conformalCurvature04 g z = 0 := fun z ↦ by
    apply tensor04_eq_of_coordField4; intro i j l m
    obtain ⟨h22, h23, h33⟩ := wHarm_pd_table z.1
    have hbasic : ∀ a b c d : Fin 4, prmWeylBasic wHarm z.1 a b c d = 0 := fun a b c d ↦ by
      by_cases ha : a = 0 ∧ c = 0
      · rcases ha with ⟨rfl, rfl⟩
        fin_cases b <;> fin_cases d <;> simp [prmWeylBasic_def, h22, h23, h33]
      · simp [prmWeylBasic_def, ha]
    rw [conformalCurvature04_prmMetric_eq, prmWeylEntry_def, hbasic, hbasic, hbasic, hbasic]
    simp
  have hK0 : ∀ z : halfSpace4, conharmonicCurvature04 g z = 0 := fun z ↦ by
    rw [conharmonicCurvature04_prmMetric, hC0 z]
  have hCsym : IsConformallySymmetric g :=
    (isConformallySymmetric_prmMetric_iff wHarm wHarm_contDiffOn wHarm_indep_r
      1 one_ne_zero).mpr hC0
  have hChakiC : IsChakiDPseudosymmetric g (conformalCurvature04 g) := by
    rw [isChakiDPseudosymmetric_def]
    refine ⟨0, ?_⟩
    rw [isWeaklyDSymmetricWith_iff]
    intro x _ v x₁ x₂ x₃ x₄
    have hcx := (isConformallySymmetric_iff g).mp hCsym x
    rw [hcx, hC0 x]; simp
  have hChakiK : IsChakiDPseudosymmetric g (conharmonicCurvature04 g) := by
    have hKeq : conharmonicCurvature04 g = conformalCurvature04 g :=
      funext (conharmonicCurvature04_prmMetric wHarm wHarm_contDiffOn wHarm_indep_r 1 one_ne_zero)
    rw [hKeq]; exact hChakiC
  refine ⟨fun z ↦ ⟨hR z, hS z,
      (deszcz13_prm_projective_riemannOp_ne_zero_iff wHarm wHarm_contDiffOn wHarm_indep_r
        1 one_ne_zero z).mpr (hS z),
      (deszcz04_prm_projective_projective_ne_zero_iff wHarm wHarm_contDiffOn wHarm_indep_r
        1 one_ne_zero z).mpr (hS z)⟩,
    not_isLocallySymmetric_prmMetric wHarm wHarm_contDiffOn wHarm_indep_r 1 one_ne_zero
      ⟨z₀, hR z₀⟩,
    not_isRicciRecurrent_prmMetric wHarm wHarm_contDiffOn wHarm_indep_r 1 one_ne_zero
      ⟨z₀, hS z₀⟩,
    fun z ↦ ⟨hC0 z, hK0 z⟩,
    fun z ↦ by obtain ⟨h22, h23, h33⟩ := wHarm_pd_table z.1; rw [h22, h23, h33]; norm_num,
    hCsym, hChakiC, hChakiC.isWeaklyDSymmetric, hChakiK, hChakiK.isWeaklyDSymmetric⟩

/-- Errata `main.tex` L317, L321, L323: for `w = x² - y²`, `R`, `C`, and `P` are nowhere zero
(hence neither locally symmetric nor conformally symmetric), yet `S = 0` everywhere, so `P · ℛ = 0`,
`P · P = 0`, and `IsRicciRecurrent` holds vacuously. -/
theorem erratum_L317_L321_L323_wDiff :
    let g := prmMetric wDiff wDiff_contDiffOn wDiff_indep_r 1 one_ne_zero
    (∀ z : halfSpace4,
      riemannTensor04 g z ≠ 0 ∧ conformalCurvature04 g z ≠ 0 ∧ projectiveCurvature04 g z ≠ 0) ∧
    ¬ IsLocallySymmetric g ∧ ¬ IsConformallySymmetric g ∧
    (∀ z : halfSpace4,
      ricciTensor02 g z = 0 ∧
      deszcz13 g z (projectiveCurvature04 g z) (riemannOp g z) = 0 ∧
      deszcz04 g z (projectiveCurvature04 g z) (projectiveCurvature04 g z) = 0) ∧
    IsRicciRecurrent g ∧ IsEinstein g := by
  dsimp only
  let g := prmMetric wDiff wDiff_contDiffOn wDiff_indep_r 1 one_ne_zero
  let z₀ : halfSpace4 := ⟨coordVec 2, by simp [mem_halfSpace4_iff, coordVec_apply]⟩
  have hS0 : ∀ z : halfSpace4, ricciTensor02 g z = 0 := fun z ↦
    (ricciTensor02_prmMetric_eq_zero_iff wDiff wDiff_contDiffOn wDiff_indep_r
      1 one_ne_zero z).mpr (by obtain ⟨h22, _, h33⟩ := wDiff_pd_table z.1; linarith)
  have hR : ∀ z : halfSpace4, riemannTensor04 g z ≠ 0 := fun z hR0 ↦ by
    have h0 := congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe
      (congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe hR0)
        (coordField4 0 z))) (coordField4 2 z))) (coordField4 0 z))) (coordField4 2 z)
    obtain ⟨h22, _, _⟩ := wDiff_pd_table z.1
    rw [riemannTensor04_prmMetric_eq] at h0
    simp only [prmRiemannEntry_def, prmRiemannBasic_def, Fin.reduceEq, and_self, and_false,
      false_and, ↓reduceIte, LinearMap.zero_apply, h22] at h0
    exact halfSpace4_x_ne_zero z (by linarith)
  have hC : ∀ z : halfSpace4, conformalCurvature04 g z ≠ 0 := fun z hC0 ↦ by
    have h0 := congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe
      (congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe hC0)
        (coordField4 0 z))) (coordField4 2 z))) (coordField4 0 z))) (coordField4 2 z)
    obtain ⟨h22, _, h33⟩ := wDiff_pd_table z.1
    rw [conformalCurvature04_prmMetric_eq] at h0
    simp only [prmWeylEntry_def, prmWeylBasic_def, Fin.reduceEq, and_self, and_false,
      false_and, ↓reduceIte, LinearMap.zero_apply, h22, h33] at h0
    exact halfSpace4_x_ne_zero z (by linarith)
  have hP : ∀ z : halfSpace4, projectiveCurvature04 g z ≠ 0 := fun z hP0 ↦ by
    have h0 := congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe
      (congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe hP0)
        (coordField4 0 z))) (coordField4 2 z))) (coordField4 0 z))) (coordField4 2 z)
    obtain ⟨h22, _, h33⟩ := wDiff_pd_table z.1
    rw [projectiveCurvature04_prmMetric_eq] at h0
    simp only [prmProjectiveEntry_def, prmProjectiveBasic_def, Fin.reduceEq,
      ↓reduceIte, LinearMap.zero_apply, h22, h33] at h0
    exact halfSpace4_x_ne_zero z (by linarith)
  have hPR : ∀ z : halfSpace4,
      deszcz13 g z (projectiveCurvature04 g z) (riemannOp g z) = 0 := fun z ↦
    not_not.mp ((deszcz13_prm_projective_riemannOp_ne_zero_iff wDiff wDiff_contDiffOn wDiff_indep_r
      1 one_ne_zero z).not.mpr (not_not.mpr (hS0 z)))
  have hPP : ∀ z : halfSpace4,
      deszcz04 g z (projectiveCurvature04 g z) (projectiveCurvature04 g z) = 0 := fun z ↦
    not_not.mp ((deszcz04_prm_projective_projective_ne_zero_iff wDiff wDiff_contDiffOn
      wDiff_indep_r 1 one_ne_zero z).not.mpr (not_not.mpr (hS0 z)))
  refine ⟨fun z ↦ ⟨hR z, hC z, hP z⟩,
    not_isLocallySymmetric_prmMetric wDiff wDiff_contDiffOn wDiff_indep_r 1 one_ne_zero ⟨z₀, hR z₀⟩,
    not_isConformallySymmetric_prmMetric wDiff wDiff_contDiffOn wDiff_indep_r 1 one_ne_zero
      ⟨z₀, hC z₀⟩,
    fun z ↦ ⟨hS0 z, hPR z, hPP z⟩,
    (isRicciRecurrent_iff g).mpr ⟨0, fun z hz ↦ absurd (hS0 z) hz⟩,
    (isEinstein_prmMetric_iff wDiff wDiff_contDiffOn wDiff_indep_r 1 one_ne_zero).mpr hS0⟩

/-- Source discrepancy note (`main.tex` L333–339, Theorem 3.1(x) without
`w₃₃ w₄₄ - w₃₄² ≠ 0`): for `w = (x + y)² / 2` (`w₃₃ = w₃₄ = w₄₄ = 1`), the non-symmetric
bilinear form `B_R = (dx + dy) ⊗ dr` violates `a_{(3,2)} = a_{(4,2)} = 0` yet is
`R`-compatible. -/
theorem erratum_L333_riemannCompat_counterexample :
    let g := prmMetric wCompatR wCompatR_contDiffOn wCompatR_indep_r 1 one_ne_zero
    let B_R : (z : halfSpace4) → LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, Coord4) z) :=
      fun z ↦ oneFormTensorProduct (coordOneForm4 2 z + coordOneForm4 3 z) (coordOneForm4 1 z)
    (∀ z : halfSpace4,
      pd [2, 3] wCompatR z.1 ≠ 0 ∧
      pd [2, 2] wCompatR z.1 * pd [3, 3] wCompatR z.1 - pd [2, 3] wCompatR z.1 ^ 2 = 0) ∧
    (∀ z : halfSpace4,
      B_R z (coordField4 2 z) (coordField4 1 z) = 1 ∧
      B_R z (coordField4 3 z) (coordField4 1 z) = 1) ∧
    IsCompatible04 g (riemannTensor04 g) B_R := by
  dsimp only
  let g := prmMetric wCompatR wCompatR_contDiffOn wCompatR_indep_r 1 one_ne_zero
  let B_R : (z : halfSpace4) → LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, Coord4) z) :=
    fun z ↦ oneFormTensorProduct (coordOneForm4 2 z + coordOneForm4 3 z) (coordOneForm4 1 z)
  have hpd : ∀ z : halfSpace4,
      pd [2, 3] wCompatR z.1 ≠ 0 ∧
      pd [2, 2] wCompatR z.1 * pd [3, 3] wCompatR z.1 - pd [2, 3] wCompatR z.1 ^ 2 = 0 :=
    fun z ↦ by obtain ⟨h22, h23, h33⟩ := wCompatR_pd_table z.1; rw [h22, h23, h33]; simp
  have hB_vals : ∀ z : halfSpace4,
      B_R z (coordField4 2 z) (coordField4 1 z) = 1 ∧
      B_R z (coordField4 3 z) (coordField4 1 z) = 1 := fun z ↦ by
    simp [B_R, oneFormTensorProduct_apply]
  have hcompat : IsCompatible04 g (riemannTensor04 g) B_R := by
    rw [isCompatible04_iff]; intro z x₁ u x₂ x₃
    let E₁ : TangentSpace 𝓘(ℝ, Coord4) z :=
      coordField4 0 z + prmInvEntry wCompatR 1 z.1 1 1 • coordField4 1 z +
        (-(2 * z.1 1 / z.1 2)) • coordField4 2 z
    have hE : ∀ v : TangentSpace 𝓘(ℝ, Coord4) z,
        metricEndo g z (B_R z) v = (coordOneForm4 2 z v + coordOneForm4 3 z v) • E₁ := fun v ↦ by
      conv_lhs => rw [tangent_eq_sum_coordField4 z v, map_sum]
      simp only [map_smul, g, prmMetric_def, metricEndo_gprm_coordField4]
      simp_rw [gprmInv_prm_eq wCompatR wCompatR_contDiffOn wCompatR_indep_r 1 one_ne_zero z.2]
      have hbasis : ∀ a : Fin 4,
          (∑ k : Fin 4, (∑ m : Fin 4, prmInvEntry wCompatR 1 z.1 k m *
            B_R z (coordField4 a z) (coordField4 m z)) • coordField4 k z) =
          (if a = 2 ∨ a = 3 then (1 : ℝ) else 0) • E₁ := fun a ↦ by
        fin_cases a <;>
          simp [B_R, oneFormTensorProduct_apply, Fin.sum_univ_four, prmInvEntry_def, E₁] <;>
          module
      simp_rw [hbasis]
      conv_rhs => rw [tangent_eq_sum_coordField4 z v]
      simp [Fin.sum_univ_four]; module
    have hR0 : ∀ p q r : Fin 4,
        riemannTensor04 g z (coordField4 p z) (coordField4 q z) (coordField4 r z)
            (coordField4 0 z) =
          (z.1 2 / 2) *
            ((if p = 0 then (1 : ℝ) else 0) * (if q = 2 ∨ q = 3 then (1 : ℝ) else 0) -
              (if q = 0 then (1 : ℝ) else 0) * (if p = 2 ∨ p = 3 then (1 : ℝ) else 0)) *
            (if r = 2 ∨ r = 3 then (1 : ℝ) else 0) := by
      intro p q r
      obtain ⟨h22, h23, h33⟩ := wCompatR_pd_table z.1
      have hB0 : ∀ u v : Fin 4, prmRiemannBasic wCompatR z.1 u v r 0 = 0 := fun u v ↦ by
        by_cases h : u = 0 ∧ r = 0
        · rcases h with ⟨rfl, rfl⟩; simp [prmRiemannBasic_def]
        · simp [prmRiemannBasic_def, h]
      have hB1 : ∀ u v : Fin 4, prmRiemannBasic wCompatR z.1 u v 0 r =
          -(z.1 2 / 2) * (if u = 0 then (1 : ℝ) else 0) *
            (if v = 2 ∨ v = 3 then (1 : ℝ) else 0) * (if r = 2 ∨ r = 3 then (1 : ℝ) else 0) := by
        intro u v
        by_cases hu : u = 0
        · subst hu
          fin_cases v <;> fin_cases r <;> simp [prmRiemannBasic_def, h22, h23, h33]
        · simp [prmRiemannBasic_def, hu]
      rw [riemannTensor04_prmMetric_eq, prmRiemannEntry_def, hB0, hB0, hB1, hB1]
      ring
    have hR1 : ∀ p q r : Fin 4,
        riemannTensor04 g z (coordField4 p z) (coordField4 q z) (coordField4 r z)
          (coordField4 1 z) = 0 := fun p q r ↦ by
      have hB0 : ∀ u v w' : Fin 4, prmRiemannBasic wCompatR z.1 u v w' 1 = 0 := fun u v w' ↦ by
        by_cases h : u = 0 ∧ w' = 0
        · rcases h with ⟨rfl, rfl⟩; fin_cases v <;> simp [prmRiemannBasic_def]
        · simp [prmRiemannBasic_def, h]
      have hB1 : ∀ u v w' : Fin 4, prmRiemannBasic wCompatR z.1 u v 1 w' = 0 := fun u v w' ↦ by
        simp [prmRiemannBasic_def]
      rw [riemannTensor04_prmMetric_eq, prmRiemannEntry_def, hB0, hB0, hB1, hB1]; ring
    have hR2 : ∀ p q r : Fin 4,
        riemannTensor04 g z (coordField4 p z) (coordField4 q z) (coordField4 r z)
          (coordField4 2 z) =
          -(z.1 2 / 2) *
            ((if p = 0 then (1 : ℝ) else 0) * (if q = 2 ∨ q = 3 then (1 : ℝ) else 0) -
              (if q = 0 then (1 : ℝ) else 0) * (if p = 2 ∨ p = 3 then (1 : ℝ) else 0)) *
            (if r = 0 then (1 : ℝ) else 0) := by
      intro p q r
      obtain ⟨h22, h23, h33⟩ := wCompatR_pd_table z.1
      have hB0 : ∀ u v : Fin 4, prmRiemannBasic wCompatR z.1 u v r 2 =
          -(z.1 2 / 2) * (if u = 0 then (1 : ℝ) else 0) *
            (if v = 2 ∨ v = 3 then (1 : ℝ) else 0) * (if r = 0 then (1 : ℝ) else 0) := fun u v ↦ by
        by_cases hu : u = 0
        · subst hu
          by_cases hr : r = 0
          · subst hr; fin_cases v <;> simp [prmRiemannBasic_def, h22, h23]
          · simp [prmRiemannBasic_def, hr]
        · simp [prmRiemannBasic_def, hu]
      have hB1 : ∀ u v : Fin 4, prmRiemannBasic wCompatR z.1 u v 2 r = 0 := fun u v ↦ by
        simp [prmRiemannBasic_def]
      rw [riemannTensor04_prmMetric_eq, prmRiemannEntry_def, hB0, hB0, hB1, hB1]; ring
    have hRE1 : ∀ p q r : Fin 4,
        riemannTensor04 g z (coordField4 p z) (coordField4 q z) (coordField4 r z) E₁ =
          ((z.1 2 / 2) * (if r = 2 ∨ r = 3 then (1 : ℝ) else 0) +
            z.1 1 * (if r = 0 then (1 : ℝ) else 0)) *
            ((if p = 0 then (1 : ℝ) else 0) * (if q = 2 ∨ q = 3 then (1 : ℝ) else 0) -
              (if q = 0 then (1 : ℝ) else 0) * (if p = 2 ∨ p = 3 then (1 : ℝ) else 0)) := by
      intro p q r
      have hx0 := halfSpace4_x_ne_zero z
      dsimp only [E₁]
      rw [map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        hR0 p q r, hR1 p q r, hR2 p q r]
      field_simp [hx0]; ring
    have hbasis : ∀ a b c d : Fin 4,
        (coordOneForm4 2 z (coordField4 a z) + coordOneForm4 3 z (coordField4 a z)) *
          riemannTensor04 g z (coordField4 b z) (coordField4 c z) (coordField4 d z) E₁ +
        (coordOneForm4 2 z (coordField4 b z) + coordOneForm4 3 z (coordField4 b z)) *
          riemannTensor04 g z (coordField4 c z) (coordField4 a z) (coordField4 d z) E₁ +
        (coordOneForm4 2 z (coordField4 c z) + coordOneForm4 3 z (coordField4 c z)) *
          riemannTensor04 g z (coordField4 a z) (coordField4 b z) (coordField4 d z) E₁ = 0 :=
      fun a b c d ↦ by
        have h1 : ∀ u : Fin 4, coordOneForm4 2 z (coordField4 u z) +
            coordOneForm4 3 z (coordField4 u z) = if u = 2 ∨ u = 3 then (1 : ℝ) else 0 := by
          intro u; fin_cases u <;> simp
        rw [h1 a, h1 b, h1 c, hRE1 b c d, hRE1 c a d, hRE1 a b d]
        ring
    have hlin : ∀ a b c d : Fin 4,
        riemannTensor04 g z (coordField4 b z) (coordField4 c z) (coordField4 d z)
          (metricEndo g z (B_R z) (coordField4 a z)) +
        riemannTensor04 g z (coordField4 c z) (coordField4 a z) (coordField4 d z)
          (metricEndo g z (B_R z) (coordField4 b z)) +
        riemannTensor04 g z (coordField4 a z) (coordField4 b z) (coordField4 d z)
          (metricEndo g z (B_R z) (coordField4 c z)) = 0 := fun a b c d ↦ by
      rw [hE, hE, hE]
      simp only [map_smul, smul_eq_mul]
      exact hbasis a b c d
    rw [tangent_eq_sum_coordField4 z x₁]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [← mul_add, ← mul_add]; refine mul_eq_zero_of_right _ ?_
    rw [tangent_eq_sum_coordField4 z x₂]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [← mul_add, ← mul_add]; refine mul_eq_zero_of_right _ ?_
    rw [tangent_eq_sum_coordField4 z x₃]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    rw [← mul_add, ← mul_add]; refine mul_eq_zero_of_right _ ?_
    rw [tangent_eq_sum_coordField4 z u]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    rw [← mul_add, ← mul_add]; refine mul_eq_zero_of_right _ ?_
    exact hlin a b c d
  exact ⟨hpd, hB_vals, hcompat⟩

/-- Source discrepancy note (`main.tex` L349–358, Theorem 3.1(x) without
`(2 w₃₃ - w₄₄)(w₃₃ - 2 w₄₄) + 9 w₃₄² ≠ 0`): for `w = x² / 2 + x y / 3 + y² / 2`
(`w₃₃ = w₄₄ = 1, w₃₄ = 1 / 3`), the non-symmetric bilinear form `B_P = du_2 ⊗ (dx - dy)`
(`dr ⊗ (dx - dy)`) violates `a_{(2,3)} = a_{(2,4)} = 0` yet is `P`-compatible
(`IsCompatible04`). -/
theorem erratum_L349_projectiveCompat_counterexample :
    let g := prmMetric wCompatP wCompatP_contDiffOn wCompatP_indep_r 1 one_ne_zero
    let B_P : (z : halfSpace4) → LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, Coord4) z) :=
      fun z ↦ oneFormTensorProduct (coordOneForm4 1 z) (coordOneForm4 2 z - coordOneForm4 3 z)
    (∀ z : halfSpace4,
      pd [2, 3] wCompatP z.1 ≠ 0 ∧
      pd [2, 2] wCompatP z.1 * pd [3, 3] wCompatP z.1 - pd [2, 3] wCompatP z.1 ^ 2 ≠ 0 ∧
      (2 * pd [2, 2] wCompatP z.1 - pd [3, 3] wCompatP z.1) *
          (pd [2, 2] wCompatP z.1 - 2 * pd [3, 3] wCompatP z.1) +
        9 * pd [2, 3] wCompatP z.1 ^ 2 = 0) ∧
    (∀ z : halfSpace4,
      B_P z (coordField4 1 z) (coordField4 2 z) = 1 ∧
      B_P z (coordField4 1 z) (coordField4 3 z) = -1) ∧
    IsCompatible04 g (projectiveCurvature04 g) B_P := by
  dsimp only
  let g := prmMetric wCompatP wCompatP_contDiffOn wCompatP_indep_r 1 one_ne_zero
  let B_P : (z : halfSpace4) → LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, Coord4) z) :=
    fun z ↦ oneFormTensorProduct (coordOneForm4 1 z) (coordOneForm4 2 z - coordOneForm4 3 z)
  have hpd : ∀ z : halfSpace4,
      pd [2, 3] wCompatP z.1 ≠ 0 ∧
      pd [2, 2] wCompatP z.1 * pd [3, 3] wCompatP z.1 - pd [2, 3] wCompatP z.1 ^ 2 ≠ 0 ∧
      (2 * pd [2, 2] wCompatP z.1 - pd [3, 3] wCompatP z.1) *
          (pd [2, 2] wCompatP z.1 - 2 * pd [3, 3] wCompatP z.1) +
        9 * pd [2, 3] wCompatP z.1 ^ 2 = 0 := fun z ↦ by
    obtain ⟨h22, h23, h33⟩ := wCompatP_pd_table z.1
    rw [h22, h23, h33]; norm_num
  have hB_vals : ∀ z : halfSpace4,
      B_P z (coordField4 1 z) (coordField4 2 z) = 1 ∧
      B_P z (coordField4 1 z) (coordField4 3 z) = -1 := fun z ↦ by
    simp [B_P, oneFormTensorProduct_apply]
  have hcompat : IsCompatible04 g (projectiveCurvature04 g) B_P := by
    rw [isCompatible04_iff]; intro z x₁ u x₂ x₃
    have hP_null : ∀ a b d : Fin 4,
        projectiveCurvature04 g z (coordField4 a z) (coordField4 b z) (coordField4 d z)
          ((-2 * z.1 1 / z.1 2) • coordField4 1 z - coordField4 2 z + coordField4 3 z) = 0 := by
      obtain ⟨h22, h23, h33⟩ := wCompatP_pd_table z.1
      have hB : ∀ u v w' : Fin 4,
          (-2 * z.1 1 / z.1 2) * prmProjectiveBasic wCompatP 1 z.1 u v w' 1 -
            prmProjectiveBasic wCompatP 1 z.1 u v w' 2 +
            prmProjectiveBasic wCompatP 1 z.1 u v w' 3 = 0 := fun u v w' ↦ by
        by_cases hu : u = 0
        · subst hu
          fin_cases v <;> fin_cases w' <;> simp [prmProjectiveBasic_def, h22, h23, h33] <;> ring
        · simp [prmProjectiveBasic_def, hu]
      intro a b d
      simp only [g, map_add, map_sub, map_smul, smul_eq_mul, projectiveCurvature04_prmMetric_eq,
        prmProjectiveEntry_def]
      linear_combination (hB a b d) - (hB b a d)
    have hE : ∀ v : TangentSpace 𝓘(ℝ, Coord4) z,
        metricEndo g z (B_P z) v = coordOneForm4 1 z v •
          ((-2 * z.1 1 / z.1 2) • coordField4 1 z - coordField4 2 z + coordField4 3 z) :=
      fun v ↦ by
        conv_lhs => rw [tangent_eq_sum_coordField4 z v, map_sum]
        simp only [map_smul, g, prmMetric_def, metricEndo_gprm_coordField4]
        simp_rw [gprmInv_prm_eq wCompatP wCompatP_contDiffOn wCompatP_indep_r 1 one_ne_zero z.2]
        have hbasis : ∀ a : Fin 4,
            (∑ k : Fin 4, (∑ m : Fin 4, prmInvEntry wCompatP 1 z.1 k m *
              B_P z (coordField4 a z) (coordField4 m z)) • coordField4 k z) =
            (if a = 1 then (1 : ℝ) else 0) •
              ((-2 * z.1 1 / z.1 2) • coordField4 1 z - coordField4 2 z + coordField4 3 z) :=
          fun a ↦ by
            fin_cases a <;>
              simp [B_P, oneFormTensorProduct_apply, Fin.sum_univ_four, prmInvEntry_def];
              module
        simp_rw [hbasis]
        conv_rhs => rw [tangent_eq_sum_coordField4 z v]
        simp [Fin.sum_univ_four]
    have hvan : ∀ y₁ y₂ w' v : TangentSpace 𝓘(ℝ, Coord4) z,
        projectiveCurvature04 g z y₁ y₂ w' (metricEndo g z (B_P z) v) = 0 := fun y₁ y₂ w' v ↦ by
      rw [hE v, map_smul, smul_eq_mul]
      refine mul_eq_zero_of_right _ ?_
      rw [tangent_eq_sum_coordField4 z y₁]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun a _ ↦ mul_eq_zero_of_right _ ?_
      rw [tangent_eq_sum_coordField4 z y₂]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun b _ ↦ mul_eq_zero_of_right _ ?_
      rw [tangent_eq_sum_coordField4 z w']
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      exact Finset.sum_eq_zero fun d _ ↦ mul_eq_zero_of_right _ (hP_null a b d)
    rw [hvan x₂ x₃ u x₁, hvan x₃ x₁ u x₂, hvan x₁ x₂ u x₃]; ring
  exact ⟨hpd, hB_vals, hcompat⟩

/-- Source discrepancy note (`main.tex` L187 & L360, Definition 2.6 & Theorem 3.1(xi)): `S` is
`P`-compatible under Mantica–Molinari fourth-slot compatibility (`IsCompatible04`), while the
literal first-slot cyclic condition (`IsCompatibleLiteral04`) fails for `P` on `S`. -/
theorem erratum_L360_projectiveCompat_literal :
    let g := prmMetric wXSq wXSq_contDiffOn wXSq_indep_r 1 one_ne_zero
    IsCompatible04 g (projectiveCurvature04 g) (ricciTensor02 g) ∧
      ¬ IsCompatibleLiteral04 g (projectiveCurvature04 g) (ricciTensor02 g) := by
  let z₀ : halfSpace4 := ⟨coordVec 2, by simp [mem_halfSpace4_iff, coordVec_apply]⟩
  obtain ⟨h22, _, h33, _⟩ := wXSq_pd_table z₀.1
  exact ⟨isCompatible04_prmMetric_ricci_projective wXSq wXSq_contDiffOn wXSq_indep_r 1 one_ne_zero,
    not_isCompatibleLiteral04_prmMetric_ricci_projective wXSq wXSq_contDiffOn wXSq_indep_r
      1 one_ne_zero ⟨z₀, by linarith⟩⟩

/-- Printed `Θ` formula from `main.tex` L365 (with missing `+` causing multiplication of `x² w₁₄₄`
and `x² w₁₃₃`). -/
def prmWeakRicciThetaPrinted (w : Coord4 → ℝ) (p : ℝ) (π₁ ω₁ : halfSpace4 → ℝ)
    (z : halfSpace4) : TangentSpace 𝓘(ℝ, Coord4) z →ₗ[ℝ] ℝ :=
  let den := pd [2, 2] w z.1 + pd [3, 3] w z.1
  let num := z.1 2 ^ 2 * pd [0, 3, 3] w z.1 * z.1 2 ^ 2 * pd [0, 2, 2] w z.1 -
    2 * p ^ 2 * z.1 1 * pd [2, 2] w z.1 - 2 * p ^ 2 * z.1 1 * pd [3, 3] w z.1
  (num / (den * z.1 2 ^ 2) - π₁ z - ω₁ z) • coordOneForm4 0 z +
    (-(1 / z.1 2)) • coordOneForm4 2 z

theorem prmWeakRicciThetaPrinted_def (w : Coord4 → ℝ) (p : ℝ) (π₁ ω₁ : halfSpace4 → ℝ)
    (z : halfSpace4) :
    prmWeakRicciThetaPrinted w p π₁ ω₁ z =
      let den := pd [2, 2] w z.1 + pd [3, 3] w z.1
      let num := z.1 2 ^ 2 * pd [0, 3, 3] w z.1 * z.1 2 ^ 2 * pd [0, 2, 2] w z.1 -
        2 * p ^ 2 * z.1 1 * pd [2, 2] w z.1 - 2 * p ^ 2 * z.1 1 * pd [3, 3] w z.1
      (num / (den * z.1 2 ^ 2) - π₁ z - ω₁ z) • coordOneForm4 0 z +
        (-(1 / z.1 2)) • coordOneForm4 2 z := by rfl

/-- Source discrepancy note (`main.tex` L365, Theorem 3.1(xii)): for `w = (u² + 1)(x² + y²) / 2`
(`w₃₃ + w₄₄ > 0` everywhere), the repaired `prmWeakRicciTheta` yields a valid weak Ricci symmetry
solution for every `(π₁, ω₁)`, whereas at `z₀ = (1, 0, 2, 0)` the printed product numerator equals
`64 ≠ 16` and `prmWeakRicciThetaPrinted` fails `IsWeaklyZSymmetricWith` for every `(π₁, ω₁)`. -/
theorem erratum_L365_weakRicciTheta_printed :
    let g := prmMetric wWeakTheta wWeakTheta_contDiffOn wWeakTheta_indep_r 1 one_ne_zero
    let S := ricciTensor02 g
    let z₀ : halfSpace4 := ⟨coordVec 0 + 2 • coordVec 2, by
      simp [mem_halfSpace4_iff, coordVec_apply]⟩
    (∀ z : halfSpace4, pd [2, 2] wWeakTheta z.1 + pd [3, 3] wWeakTheta z.1 ≠ 0) ∧
    (∀ π₁ ω₁ : halfSpace4 → ℝ,
      IsWeaklyZSymmetricWith g S (prmWeakRicciPi wWeakTheta π₁) (prmWeakRicciOmega ω₁)
        (prmWeakRicciTheta wWeakTheta 1 π₁ ω₁)) ∧
    (z₀.1 2 ^ 2 * pd [0, 3, 3] wWeakTheta z₀.1 * z₀.1 2 ^ 2 * pd [0, 2, 2] wWeakTheta z₀.1 =
      64 ∧
      z₀.1 2 ^ 2 * (pd [0, 3, 3] wWeakTheta z₀.1 + pd [0, 2, 2] wWeakTheta z₀.1) = 16) ∧
    (∀ π₁ ω₁ : halfSpace4 → ℝ,
      ¬ IsWeaklyZSymmetricWith g S (prmWeakRicciPi wWeakTheta π₁) (prmWeakRicciOmega ω₁)
        (prmWeakRicciThetaPrinted wWeakTheta 1 π₁ ω₁)) := by
  dsimp only
  let g := prmMetric wWeakTheta wWeakTheta_contDiffOn wWeakTheta_indep_r 1 one_ne_zero
  let S := ricciTensor02 g
  let z₀ : halfSpace4 := ⟨coordVec 0 + 2 • coordVec 2, by
    simp [mem_halfSpace4_iff, coordVec_apply]⟩
  have hnz : ∀ z : halfSpace4, pd [2, 2] wWeakTheta z.1 + pd [3, 3] wWeakTheta z.1 ≠ 0 :=
    fun z ↦ by
      obtain ⟨h22, h33, _⟩ := wWeakTheta_pd_table z.1
      rw [h22, h33]; positivity
  have hz0_0 : z₀.1 0 = 1 := by simp [z₀, coordVec_apply]
  have hz0_1 : z₀.1 1 = 0 := by simp [z₀, coordVec_apply]
  have hz0_2 : z₀.1 2 = 2 := by simp [z₀, coordVec_apply]
  obtain ⟨h22, h33, h022, h033⟩ := wWeakTheta_pd_table z₀.1
  have hnum_cmp :
      z₀.1 2 ^ 2 * pd [0, 3, 3] wWeakTheta z₀.1 * z₀.1 2 ^ 2 * pd [0, 2, 2] wWeakTheta z₀.1 =
        64 ∧
      z₀.1 2 ^ 2 * (pd [0, 3, 3] wWeakTheta z₀.1 + pd [0, 2, 2] wWeakTheta z₀.1) = 16 := by
    rw [h022, h033, hz0_0, hz0_2]; norm_num
  refine ⟨hnz, fun π₁ ω₁ ↦ isWeaklyZSymmetricWith_prmMetric_ricci wWeakTheta wWeakTheta_contDiffOn
      wWeakTheta_indep_r 1 one_ne_zero hnz π₁ ω₁,
    hnum_cmp, fun π₁ ω₁ hW ↦ ?_⟩
  have hS0 : S z₀ ≠ 0 := (ricciTensor02_prmMetric_eq_zero_iff wWeakTheta wWeakTheta_contDiffOn
    wWeakTheta_indep_r 1 one_ne_zero z₀).not.mpr (hnz z₀)
  have hev := (isWeaklyZSymmetricWith_iff g S _ _ _).mp hW z₀ hS0
    (coordField4 0 z₀) (coordField4 0 z₀) (coordField4 0 z₀)
  simp only [S, g, covDeriv02_prm_ricci_eq, ricciTensor02_prmMetric_eq,
    prmWeakRicciPi_def, prmWeakRicciOmega_def, prmWeakRicciThetaPrinted_def,
    LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, coordOneForm4_basis,
    prmNablaSEntry_def, prmRicciEntry_def, Fin.reduceEq, and_self, ↓reduceIte,
    mul_zero, zero_mul, add_zero, h22, h33, h022, h033, hz0_0, hz0_1, hz0_2] at hev
  linarith

end Discrepancies

end Papers.arxiv_1703_10734
