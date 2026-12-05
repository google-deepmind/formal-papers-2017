module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fahed Zulfeqarr, Amit Ujlayan, Priyanka
   Ahuja, "A new fractional derivative and its fractional integral with some example",
   arXiv:1705.00962v1, https://arxiv.org/abs/1705.00962v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1705_00962.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# Deformable Fractional Derivative: Rolle's, Mean Value, and Taylor's Theorems

Formalizes Section 3 of Fahed Zulfeqarr, Amit Ujlayan, and Priyanka Ahuja, *"A new fractional
derivative and its fractional integral with some example"* (`arXiv:1705.00962v1`), establishing
Rolle's theorem, the Mean Value theorem, and a repaired version of Taylor's theorem for the
order-`α` deformable derivative `deformableDeriv α`.

## Main declarations

* `exists_deformableDeriv_eq_of_eq_on_Icc`, `exists_deformableDeriv_eq_of_eq_on_Icc_of_add_eq_one`,
  `exists_deformableDeriv_eq_of_ne_zero`: Rolle's theorem for the order-`α` deformable derivative.
* `exists_deformableDeriv_eq_slope`, `exists_deformableDeriv_eq_slope_of_add_eq_one`,
  `exists_deformableDeriv_eq_slope_of_ne_zero`: the Mean Value theorem for `deformableDeriv α`.
* `taylorAux`, `taylorAux_def`, `taylorAux_apply`, `taylorAux_add_right`,
  `taylorAux_add_right_eq_left_iff`, `exists_taylorAux_add_right_eq_left`,
  `deformableDifferentiableAt_taylorAux`, `deformableDeriv_taylorAux`: the auxiliary function
  used in the proof of Taylor's theorem, its boundary evaluation, and its telescoping
  `α`-derivative formula.
* `exists_taylor_deformableDeriv`, `exists_taylor_deformableDeriv_of_add_eq_one`,
  `exists_taylor_deformableDeriv_of_ne_zero`, `exists_taylor_deformableDeriv_of_continuousOn_le`,
  `exists_taylor_deformableDeriv_one`, `taylor_deformableDeriv_exp_example`: the repaired
  deformable Taylor's theorem with remainder denominator `n! * α^n`, its classical `α = 1`
  specialization, and a benchmark instantiation on `Real.exp`.
* `taylor_unrepaired_exp_hypotheses`, `not_exists_taylor_unrepaired_exp`: verification that
  `Real.exp` at `α = 1 / 4`, `n = 2`, `a = 0`, `h = 1` satisfies all standing and local
  hypotheses yet fails the unedited printed remainder denominator `n! * α`.

## Source correspondence

* Section 3, Theorem 3.1 (Rolle's theorem):
  `exists_deformableDeriv_eq_of_eq_on_Icc`, `exists_deformableDeriv_eq_of_eq_on_Icc_of_add_eq_one`,
  `exists_deformableDeriv_eq_of_ne_zero`.
* Section 3, Theorem 3.2 (Mean Value theorem):
  `exists_deformableDeriv_eq_slope`, `exists_deformableDeriv_eq_slope_of_add_eq_one`,
  `exists_deformableDeriv_eq_slope_of_ne_zero`.
* Section 3, Theorem 3.3 and equations (1)-(3) (Taylor's theorem):
  `taylorAux`, `taylorAux_add_right`, `taylorAux_add_right_eq_left_iff`,
  `deformableDifferentiableAt_taylorAux`, `deformableDeriv_taylorAux`,
  `exists_taylor_deformableDeriv`, `exists_taylor_deformableDeriv_of_add_eq_one`,
  `exists_taylor_deformableDeriv_of_ne_zero`, `exists_taylor_deformableDeriv_of_continuousOn_le`,
  `exists_taylor_deformableDeriv_one`.

## Formalization notes

In `arXiv:1705.00962v1` (`main.tex`, Section 3, Theorem 3.3, printed theorem statement and final
display of its proof), the remainder term is printed with denominator `n! * α` instead of
`n! * α^n`. In the proof's own equation (3), the leading term carries `α^(n - 1)` in the
denominator and the `A`-term carries `α^n` in the denominator, so isolating the remainder from
`D^α φ(a + θ h) = β φ(a + θ h)` divides `α^(n - 1)` by an additional `α`, producing `n! * α^n`.
Also, inside the sum, `(1 - θ)^(k - n + 1)` requires integer exponentiation because `k - n + 1` is
negative when `k < n - 1`. The corrected identity is proved in `exists_taylor_deformableDeriv`,
while `taylor_unrepaired_exp_hypotheses` and `not_exists_taylor_unrepaired_exp` establish that the
unrepaired denominator `n! * α` fails for `f = Real.exp`, `a = 0`, `h = 1`, `n = 2`, `α = 1 / 4`.
-/

@[expose] public section

open Filter Set

namespace Papers.arxiv_1705_00962

/-! ### 1. Rolle's Theorem and Mean Value Theorem -/

section RolleAndMeanValue

/-- **Rolle's theorem** for `deformableDeriv α` assuming `α ≠ 0`: if `f` is continuous on `[a, b]`,
`α`-differentiable on `(a, b)`, and `f a = f b`, then there exists `c ∈ (a, b)` such that
`deformableDeriv α f c = (1 - α) * f c`. -/
theorem exists_deformableDeriv_eq_of_ne_zero {a b α : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hα : α ≠ 0) (hcont : ContinuousOn f (Set.Icc a b))
    (hdiff : DeformableDifferentiableOn α f (Set.Ioo a b)) (heq : f a = f b) :
    ∃ c ∈ Set.Ioo a b, deformableDeriv α f c = (1 - α) * f c := by
  obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_zero hab hcont heq
  have hcdiff : DifferentiableAt ℝ f c := (hdiff c hc).differentiableAt hα
  refine ⟨c, hc, ?_⟩
  rw [deformableDeriv_eq_of_differentiableAt α hcdiff, hderiv, mul_zero, add_zero]

/-- **Rolle's theorem** for `deformableDeriv α` with `α ∈ (0, 1]`: if `f` is continuous on `[a, b]`,
`α`-differentiable on `(a, b)`, and `f a = f b`, then there exists `c ∈ (a, b)` such that
`deformableDeriv α f c = (1 - α) * f c`. -/
theorem exists_deformableDeriv_eq_of_eq_on_Icc {a b α : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hα : α ∈ Set.Ioc 0 1) (hcont : ContinuousOn f (Set.Icc a b))
    (hdiff : DeformableDifferentiableOn α f (Set.Ioo a b)) (heq : f a = f b) :
    ∃ c ∈ Set.Ioo a b, deformableDeriv α f c = (1 - α) * f c :=
  exists_deformableDeriv_eq_of_ne_zero hab hα.1.ne' hcont hdiff heq

/-- **Rolle's theorem** for `deformableDeriv α` expressed with `β` where `α + β = 1`. -/
theorem exists_deformableDeriv_eq_of_eq_on_Icc_of_add_eq_one {a b α β : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hα : α ∈ Set.Ioc 0 1) (hβ : α + β = 1)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hdiff : DeformableDifferentiableOn α f (Set.Ioo a b)) (heq : f a = f b) :
    ∃ c ∈ Set.Ioo a b, deformableDeriv α f c = β * f c := by
  obtain ⟨c, hc, hval⟩ := exists_deformableDeriv_eq_of_eq_on_Icc hab hα hcont hdiff heq
  have hsub : 1 - α = β := by linarith
  exact ⟨c, hc, by rwa [hsub] at hval⟩

/-- **Mean Value theorem** for `deformableDeriv α` assuming `α ≠ 0`: if `f` is continuous on
`[a, b]` and `α`-differentiable on `(a, b)`, then there exists `c ∈ (a, b)` such that
`deformableDeriv α f c = (1 - α) * f c + α * ((f b - f a) / (b - a))`. -/
theorem exists_deformableDeriv_eq_slope_of_ne_zero {a b α : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hα : α ≠ 0) (hcont : ContinuousOn f (Set.Icc a b))
    (hdiff : DeformableDifferentiableOn α f (Set.Ioo a b)) :
    ∃ c ∈ Set.Ioo a b,
      deformableDeriv α f c = (1 - α) * f c + α * ((f b - f a) / (b - a)) := by
  let m : ℝ := (f b - f a) / (b - a)
  let g : ℝ → ℝ := fun t ↦ f t - f a - m * t
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    (hcont.sub continuousOn_const).sub (continuousOn_const.mul continuousOn_id)
  have hg_diff_at : ∀ t ∈ Set.Ioo a b, DifferentiableAt ℝ g t := fun t ht ↦
    (((hdiff t ht).differentiableAt hα).sub_const (f a)).sub
      ((differentiableAt_id).const_mul m)
  have hg_diff : DeformableDifferentiableOn α g (Set.Ioo a b) := fun t ht ↦
    DifferentiableAt.deformableDifferentiableAt (hg_diff_at t ht) α
  have hg_eq : g a = g b := by
    have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
    dsimp [g, m]
    field_simp [hba]
    ring
  obtain ⟨c, hc, hgc⟩ := exists_deformableDeriv_eq_of_ne_zero hab hα hg_cont hg_diff hg_eq
  have hfc : DifferentiableAt ℝ f c := (hdiff c hc).differentiableAt hα
  have hd_sub : HasDerivAt (fun t ↦ f t - f a) (deriv f c) c :=
    hfc.hasDerivAt.sub_const (f a)
  have hd_lin : HasDerivAt (fun t ↦ m * t) m c := by
    simpa using (hasDerivAt_id c).const_mul m
  have hg_deriv : deriv g c = deriv f c - m := (hd_sub.sub hd_lin).deriv
  have hg_def : deformableDeriv α g c = (1 - α) * g c + α * (deriv f c - m) := by
    rw [deformableDeriv_eq_of_differentiableAt α (hg_diff_at c hc), hg_deriv]
  have hmul_zero : α * (deriv f c - m) = 0 := by linarith
  have hderiv_eq : deriv f c = m := by
    have hsub0 : deriv f c - m = 0 := (mul_eq_zero.mp hmul_zero).resolve_left hα
    linarith
  refine ⟨c, hc, ?_⟩
  rw [deformableDeriv_eq_of_differentiableAt α hfc, hderiv_eq]

/-- **Mean Value theorem** for `deformableDeriv α` with `α ∈ (0, 1]`. -/
theorem exists_deformableDeriv_eq_slope {a b α : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hα : α ∈ Set.Ioc 0 1) (hcont : ContinuousOn f (Set.Icc a b))
    (hdiff : DeformableDifferentiableOn α f (Set.Ioo a b)) :
    ∃ c ∈ Set.Ioo a b,
      deformableDeriv α f c = (1 - α) * f c + α * ((f b - f a) / (b - a)) :=
  exists_deformableDeriv_eq_slope_of_ne_zero hab hα.1.ne' hcont hdiff

/-- **Mean Value theorem** for `deformableDeriv α` expressed with `β` where `α + β = 1`. -/
theorem exists_deformableDeriv_eq_slope_of_add_eq_one {a b α β : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hα : α ∈ Set.Ioc 0 1) (hβ : α + β = 1) (hcont : ContinuousOn f (Set.Icc a b))
    (hdiff : DeformableDifferentiableOn α f (Set.Ioo a b)) :
    ∃ c ∈ Set.Ioo a b,
      deformableDeriv α f c = β * f c + α * ((f b - f a) / (b - a)) := by
  obtain ⟨c, hc, hval⟩ := exists_deformableDeriv_eq_slope hab hα hcont hdiff
  have hsub : 1 - α = β := by linarith
  exact ⟨c, hc, by rwa [hsub] at hval⟩

end RolleAndMeanValue

/-! ### 2. Auxiliary Function and Telescoping Derivative for Taylor's Theorem -/

section TaylorAux

/-- Auxiliary function used to deduce Taylor's theorem for `deformableDeriv α` from Rolle's
theorem. -/
noncomputable def taylorAux (α : ℝ) (n : ℕ) (f : ℝ → ℝ) (a h A t : ℝ) : ℝ :=
  (∑ k ∈ Finset.range n,
    ((a + h - t) ^ k / ((Nat.factorial k : ℝ) * α ^ k)) *
      iteratedDeformableDeriv α k f t) +
    (A / ((Nat.factorial n : ℝ) * α ^ n)) * (a + h - t) ^ n

/-- Definitional unfolding formula for `taylorAux`. -/
theorem taylorAux_def (α : ℝ) (n : ℕ) (f : ℝ → ℝ) (a h A t : ℝ) :
    taylorAux α n f a h A t =
      (∑ k ∈ Finset.range n,
        ((a + h - t) ^ k / ((Nat.factorial k : ℝ) * α ^ k)) *
          iteratedDeformableDeriv α k f t) +
        (A / ((Nat.factorial n : ℝ) * α ^ n)) * (a + h - t) ^ n := rfl

/-- Pointwise evaluation formula for `taylorAux`. -/
@[simp, grind =]
theorem taylorAux_apply (α : ℝ) (n : ℕ) (f : ℝ → ℝ) (a h A t : ℝ) :
    taylorAux α n f a h A t =
      (∑ k ∈ Finset.range n,
        ((a + h - t) ^ k / ((Nat.factorial k : ℝ) * α ^ k)) *
          iteratedDeformableDeriv α k f t) +
        (A / ((Nat.factorial n : ℝ) * α ^ n)) * (a + h - t) ^ n := rfl

/-- Right-endpoint evaluation of `taylorAux`: for `0 < n`, `taylorAux α n f a h A (a + h) =
f (a + h)`. -/
theorem taylorAux_add_right {α : ℝ} {n : ℕ} (hn : 0 < n) (f : ℝ → ℝ) (a h A : ℝ) :
    taylorAux α n f a h A (a + h) = f (a + h) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [taylorAux_apply, sub_self, zero_pow (Nat.succ_ne_zero m), mul_zero, add_zero,
    Finset.sum_range_succ']
  have hsum_zero :
      ∑ k ∈ Finset.range m,
        ((0 : ℝ) ^ (k + 1) / ((Nat.factorial (k + 1) : ℝ) * α ^ (k + 1))) *
          iteratedDeformableDeriv α (k + 1) f (a + h) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [zero_pow (Nat.succ_ne_zero k), zero_div, zero_mul]
  rw [hsum_zero, zero_add]
  simp [iteratedDeformableDeriv_zero]

/-- Endpoint equality equivalence for `taylorAux`: `taylorAux α n f a h A (a + h) =
taylorAux α n f a h A a` holds if and only if the remainder coefficient term matches the error
between `f (a + h)` and the `n`-term deformable Taylor polynomial at `a`. -/
theorem taylorAux_add_right_eq_left_iff {α : ℝ} {n : ℕ} (hn : 0 < n) (f : ℝ → ℝ)
    (a h A : ℝ) :
    taylorAux α n f a h A (a + h) = taylorAux α n f a h A a ↔
      (A / ((Nat.factorial n : ℝ) * α ^ n)) * h ^ n =
        f (a + h) -
          ∑ k ∈ Finset.range n,
            (h ^ k / ((Nat.factorial k : ℝ) * α ^ k)) *
              iteratedDeformableDeriv α k f a := by
  rw [taylorAux_add_right hn, taylorAux_apply, add_sub_cancel_left]
  constructor <;> intro heq <;> linarith

/-- Existence of a parameter `A` equalizing the endpoint values of `taylorAux` when `0 < n`,
`h ≠ 0`, and `α ≠ 0`. -/
theorem exists_taylorAux_add_right_eq_left {α : ℝ} (hα : α ≠ 0) {n : ℕ} (hn : 0 < n)
    (f : ℝ → ℝ) (a : ℝ) {h : ℝ} (hh : h ≠ 0) :
    ∃ A : ℝ, taylorAux α n f a h A (a + h) = taylorAux α n f a h A a := by
  let S : ℝ :=
    ∑ k ∈ Finset.range n,
      (h ^ k / ((Nat.factorial k : ℝ) * α ^ k)) * iteratedDeformableDeriv α k f a
  let A : ℝ := ((Nat.factorial n : ℝ) * α ^ n / h ^ n) * (f (a + h) - S)
  refine ⟨A, (taylorAux_add_right_eq_left_iff hn f a h A).mpr ?_⟩
  have hfac : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hαn : α ^ n ≠ 0 := pow_ne_zero n hα
  have hhn : h ^ n ≠ 0 := pow_ne_zero n hh
  dsimp [A, S]
  field_simp [hfac, hαn, hhn]

private noncomputable def taylorWeight (α a h : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  (a + h - t) ^ k / ((Nat.factorial k : ℝ) * α ^ k)

private lemma hasDerivAt_sub_pow (a h : ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (a + h - s) ^ k)
      (-(k : ℝ) * (a + h - t) ^ (k - 1)) t := by
  cases k with
  | zero =>
    simpa using hasDerivAt_const t (1 : ℝ)
  | succ m =>
    have hlin : HasDerivAt (fun s : ℝ ↦ a + h - s) (-1) t := by
      simpa using! (hasDerivAt_id t).const_sub (a + h)
    convert hlin.pow (m + 1) using 1
    simp only [Nat.succ_sub_one, Nat.cast_add, Nat.cast_one]
    ring

private lemma hasDerivAt_taylorWeight (α a h : ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (taylorWeight α a h k)
      ((-(k : ℝ) * (a + h - t) ^ (k - 1)) / ((Nat.factorial k : ℝ) * α ^ k)) t := by
  simpa [taylorWeight] using!
    (hasDerivAt_sub_pow a h k t).div_const ((Nat.factorial k : ℝ) * α ^ k)

private lemma differentiableAt_taylorWeight (α a h : ℝ) (k : ℕ) (t : ℝ) :
    DifferentiableAt ℝ (taylorWeight α a h k) t :=
  (hasDerivAt_taylorWeight α a h k t).differentiableAt

private lemma alpha_mul_deriv_taylorWeight_succ {α : ℝ} (hα : α ≠ 0) (a h : ℝ)
    (k : ℕ) (t : ℝ) :
    α * deriv (taylorWeight α a h (k + 1)) t = -taylorWeight α a h k t := by
  rw [(hasDerivAt_taylorWeight α a h (k + 1) t).deriv]
  have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
  have hfac_ne : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hαk : α ^ k ≠ 0 := pow_ne_zero k hα
  have hfac_succ : (Nat.factorial (k + 1) : ℝ) = (k + 1 : ℝ) * (Nat.factorial k : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
    push_cast
    ring
  rw [Nat.succ_sub_one, pow_succ', hfac_succ]
  dsimp [taylorWeight]
  push_cast
  field_simp [hα, hk1, hfac_ne, hαk]

private lemma deformableDeriv_taylorTerm_zero (α a h : ℝ) {f : ℝ → ℝ} {t : ℝ} :
    deformableDeriv α (fun s ↦ taylorWeight α a h 0 s * iteratedDeformableDeriv α 0 f s) t =
      taylorWeight α a h 0 t * iteratedDeformableDeriv α 1 f t := by
  have heq : (fun s ↦ taylorWeight α a h 0 s * iteratedDeformableDeriv α 0 f s) = f := by
    ext s
    simp [taylorWeight, iteratedDeformableDeriv_zero]
  rw [heq]
  simp [taylorWeight]

private lemma deformableDeriv_taylorTerm_succ {α : ℝ} (hα : α ≠ 0) (a h : ℝ)
    {f : ℝ → ℝ} {t : ℝ} (k : ℕ)
    (hdiff : DeformableDifferentiableAt α (iteratedDeformableDeriv α (k + 1) f) t) :
    deformableDeriv α
        (fun s ↦ taylorWeight α a h (k + 1) s * iteratedDeformableDeriv α (k + 1) f s) t =
      taylorWeight α a h (k + 1) t * iteratedDeformableDeriv α (k + 2) f t -
        taylorWeight α a h k t * iteratedDeformableDeriv α (k + 1) f t := by
  have hv_diff : DifferentiableAt ℝ (iteratedDeformableDeriv α (k + 1) f) t :=
    hdiff.differentiableAt hα
  have hu_diff : DifferentiableAt ℝ (taylorWeight α a h (k + 1)) t :=
    differentiableAt_taylorWeight α a h (k + 1) t
  rw [deformableDeriv_mul_right α hu_diff hv_diff,
    ← iteratedDeformableDeriv_succ_apply α (k + 1) f t,
    alpha_mul_deriv_taylorWeight_succ hα a h k t]
  ring

private lemma deformableDifferentiableAt_taylorTerm {α : ℝ} (a h : ℝ) {f : ℝ → ℝ} {t : ℝ}
    (k : ℕ) (hdiff : DeformableDifferentiableAt α (iteratedDeformableDeriv α k f) t) :
    DeformableDifferentiableAt α
      (fun s ↦ taylorWeight α a h k s * iteratedDeformableDeriv α k f s) t := by
  by_cases hα : α = 0
  · subst hα
    exact deformableDifferentiableAt_zero _ t
  · have hu : DifferentiableAt ℝ (taylorWeight α a h k) t :=
      differentiableAt_taylorWeight α a h k t
    have hv : DifferentiableAt ℝ (iteratedDeformableDeriv α k f) t :=
      hdiff.differentiableAt hα
    exact DifferentiableAt.deformableDifferentiableAt (hu.mul hv) α

/-- The auxiliary function `taylorAux α n f a h A` is `α`-differentiable at `t` whenever
every `iteratedDeformableDeriv α k f` for `k < n` is `α`-differentiable at `t`. -/
theorem deformableDifferentiableAt_taylorAux {α : ℝ} {n : ℕ} {f : ℝ → ℝ} {a h A t : ℝ}
    (hdiff : ∀ k < n, DeformableDifferentiableAt α (iteratedDeformableDeriv α k f) t) :
    DeformableDifferentiableAt α (taylorAux α n f a h A) t := by
  have hsum_diff :
      DeformableDifferentiableAt α
        (fun s ↦ ∑ k ∈ Finset.range n,
          taylorWeight α a h k s * iteratedDeformableDeriv α k f s) t := by
    refine DeformableDifferentiableAt.sum (Finset.range n) fun k hk ↦ ?_
    exact deformableDifferentiableAt_taylorTerm a h k (hdiff k (Finset.mem_range.mp hk))
  have hrem_diff :
      DeformableDifferentiableAt α
        (fun s ↦ (A / ((Nat.factorial n : ℝ) * α ^ n)) * (a + h - s) ^ n) t := by
    have hpow : DifferentiableAt ℝ (fun s : ℝ ↦ (a + h - s) ^ n) t :=
      (hasDerivAt_sub_pow a h n t).differentiableAt
    exact DifferentiableAt.deformableDifferentiableAt (hpow.const_mul _) α
  have heq : taylorAux α n f a h A =
      fun s ↦
        (∑ k ∈ Finset.range n,
          taylorWeight α a h k s * iteratedDeformableDeriv α k f s) +
          (A / ((Nat.factorial n : ℝ) * α ^ n)) * (a + h - s) ^ n := by
    ext s
    rfl
  rw [heq]
  exact hsum_diff.add hrem_diff

/-- Telescoping `α`-derivative formula for `taylorAux` when `0 < n` and `α ≠ 0`. -/
theorem deformableDeriv_taylorAux {α : ℝ} (hα : α ≠ 0) {n : ℕ} (hn : 0 < n)
    {f : ℝ → ℝ} {a h A t : ℝ}
    (hdiff : ∀ k < n, DeformableDifferentiableAt α (iteratedDeformableDeriv α k f) t) :
    deformableDeriv α (taylorAux α n f a h A) t =
      ((a + h - t) ^ (n - 1) / ((Nat.factorial (n - 1) : ℝ) * α ^ (n - 1))) *
          iteratedDeformableDeriv α n f t +
        (A / ((Nat.factorial n : ℝ) * α ^ n)) *
          ((1 - α) * (a + h - t) ^ n - α * (n : ℝ) * (a + h - t) ^ (n - 1)) := by
  let gSum : ℝ → ℝ := fun s ↦
    ∑ k ∈ Finset.range n, taylorWeight α a h k s * iteratedDeformableDeriv α k f s
  let gRem : ℝ → ℝ := fun s ↦
    (A / ((Nat.factorial n : ℝ) * α ^ n)) * (a + h - s) ^ n
  have hsum_diff : DeformableDifferentiableAt α gSum t :=
    DeformableDifferentiableAt.sum (Finset.range n) fun k hk ↦
      deformableDifferentiableAt_taylorTerm a h k (hdiff k (Finset.mem_range.mp hk))
  have hrem_hd :
      HasDerivAt gRem
        ((A / ((Nat.factorial n : ℝ) * α ^ n)) * (-(n : ℝ) * (a + h - t) ^ (n - 1))) t := by
    simpa [gRem] using (hasDerivAt_sub_pow a h n t).const_mul (A / ((Nat.factorial n : ℝ) * α ^ n))
  have hrem_diff : DeformableDifferentiableAt α gRem t :=
    DifferentiableAt.deformableDifferentiableAt hrem_hd.differentiableAt α
  have haux_eq : taylorAux α n f a h A = fun s ↦ gSum s + gRem s := by
    ext s
    rfl
  have hsum_deriv :
      deformableDeriv α gSum t =
        taylorWeight α a h (n - 1) t * iteratedDeformableDeriv α n f t := by
    dsimp [gSum]
    rw [deformableDeriv_sum (Finset.range n) fun k hk ↦
      deformableDifferentiableAt_taylorTerm a h k (hdiff k (Finset.mem_range.mp hk))]
    let H : ℕ → ℝ := fun k ↦
      if k = 0 then 0 else taylorWeight α a h (k - 1) t * iteratedDeformableDeriv α k f t
    have hterm :
        ∀ k ∈ Finset.range n,
          deformableDeriv α
              (fun s ↦ taylorWeight α a h k s * iteratedDeformableDeriv α k f s) t =
            H (k + 1) - H k := by
      intro k hk
      cases k with
      | zero =>
        rw [deformableDeriv_taylorTerm_zero]
        simp [H]
      | succ m =>
        rw [deformableDeriv_taylorTerm_succ hα a h m (hdiff (m + 1) (Finset.mem_range.mp hk))]
        simp [H]
    rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub H n]
    simp [H, hn.ne']
  have hrem_deriv :
      deformableDeriv α gRem t =
        (A / ((Nat.factorial n : ℝ) * α ^ n)) *
          ((1 - α) * (a + h - t) ^ n - α * (n : ℝ) * (a + h - t) ^ (n - 1)) := by
    rw [deformableDeriv_eq_of_differentiableAt α hrem_hd.differentiableAt, hrem_hd.deriv]
    dsimp [gRem]
    ring
  rw [haux_eq, deformableDeriv_add hsum_diff hrem_diff, hsum_deriv, hrem_deriv]
  rfl

end TaylorAux

/-! ### 3. Repaired Taylor's Theorem and Classical Specialization -/

section TaylorTheorem

/-- **Repaired Taylor's theorem** for `deformableDeriv α` assuming `α ≠ 0`, with the exact
remainder denominator `n! * α^n` and integer exponent `(k : ℤ) - (n : ℤ) + 1`. -/
theorem exists_taylor_deformableDeriv_of_ne_zero {α : ℝ} {n : ℕ} {f : ℝ → ℝ} {a h : ℝ}
    (hn : 0 < n) (hh : 0 < h) (hα : α ≠ 0)
    (hcont : ∀ k < n, ContinuousOn (iteratedDeformableDeriv α k f) (Set.Icc a (a + h)))
    (hdiff : ∀ k < n,
      DeformableDifferentiableOn α (iteratedDeformableDeriv α k f) (Set.Ioo a (a + h))) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      f (a + h) =
        (∑ k ∈ Finset.range n,
          (h ^ k / ((Nat.factorial k : ℝ) * α ^ k)) *
            (iteratedDeformableDeriv α k f a -
              (1 - α) * ((1 - θ) ^ ((k : ℤ) - (n : ℤ) + 1) * h / (α * (n : ℝ))) *
                iteratedDeformableDeriv α k f (a + θ * h))) +
          (h ^ n / ((Nat.factorial n : ℝ) * α ^ n)) *
            iteratedDeformableDeriv α n f (a + θ * h) := by
  let S : ℝ :=
    ∑ k ∈ Finset.range n,
      (h ^ k / ((Nat.factorial k : ℝ) * α ^ k)) * iteratedDeformableDeriv α k f a
  let A : ℝ := ((Nat.factorial n : ℝ) * α ^ n / h ^ n) * (f (a + h) - S)
  have hfac_n : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hfac_pred : (Nat.factorial (n - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1))
  have hαn : α ^ n ≠ 0 := pow_ne_zero n hα
  have hαpred : α ^ (n - 1) ≠ 0 := pow_ne_zero (n - 1) hα
  have hhn : h ^ n ≠ 0 := pow_ne_zero n hh.ne'
  have hn_real : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hA_eq : (A / ((Nat.factorial n : ℝ) * α ^ n)) * h ^ n = f (a + h) - S := by
    dsimp [A]
    field_simp [hfac_n, hαn, hhn]
  have hφ_eq : taylorAux α n f a h A a = taylorAux α n f a h A (a + h) :=
    ((taylorAux_add_right_eq_left_iff hn f a h A).mpr hA_eq).symm
  have hφ_cont : ContinuousOn (taylorAux α n f a h A) (Set.Icc a (a + h)) := by
    have hsum_cont :
        ContinuousOn
          (fun t ↦ ∑ k ∈ Finset.range n,
            ((a + h - t) ^ k / ((Nat.factorial k : ℝ) * α ^ k)) *
              iteratedDeformableDeriv α k f t)
          (Set.Icc a (a + h)) := by
      refine continuousOn_finsetSum (Finset.range n) fun k hk ↦ ?_
      have hpoly : ContinuousOn (fun t : ℝ ↦ (a + h - t) ^ k /
          ((Nat.factorial k : ℝ) * α ^ k)) (Set.Icc a (a + h)) :=
        (((continuous_const.sub continuous_id).pow k).div_const _).continuousOn
      exact hpoly.mul (hcont k (Finset.mem_range.mp hk))
    have hrem_cont :
        ContinuousOn (fun t : ℝ ↦ (A / ((Nat.factorial n : ℝ) * α ^ n)) * (a + h - t) ^ n)
          (Set.Icc a (a + h)) :=
      (continuous_const.mul ((continuous_const.sub continuous_id).pow n)).continuousOn
    exact hsum_cont.add hrem_cont
  have hφ_diff : DeformableDifferentiableOn α (taylorAux α n f a h A) (Set.Ioo a (a + h)) :=
    fun t ht ↦ deformableDifferentiableAt_taylorAux fun k hk ↦ hdiff k hk t ht
  obtain ⟨c, hc, hrolle⟩ :=
    exists_deformableDeriv_eq_of_ne_zero (lt_add_of_pos_right a hh) hα hφ_cont hφ_diff hφ_eq
  let θ : ℝ := (c - a) / h
  have hθ_pos : 0 < θ := div_pos (sub_pos.mpr hc.1) hh
  have hθ_lt : θ < 1 := (div_lt_one hh).mpr (by linarith [hc.2])
  have hc_eq : a + θ * h = c := by
    dsimp [θ]
    rw [div_mul_cancel₀ _ hh.ne']
    ring
  have hsub_eq : a + h - c = h * (1 - θ) := by
    rw [← hc_eq]
    ring
  have hr_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt
  have hr_ne : 1 - θ ≠ 0 := hr_pos.ne'
  have hr_pred_ne : (1 - θ) ^ (n - 1) ≠ 0 := pow_ne_zero (n - 1) hr_ne
  have hderiv_c :=
    deformableDeriv_taylorAux hα hn (fun k hk ↦ hdiff k hk c hc) (A := A) (a := a) (h := h)
  rw [hderiv_c, taylorAux_apply, hsub_eq] at hrolle
  have hlin :
      (A / ((Nat.factorial n : ℝ) * α ^ n)) * (α * (n : ℝ) * (h * (1 - θ)) ^ (n - 1)) =
        ((h * (1 - θ)) ^ (n - 1) / ((Nat.factorial (n - 1) : ℝ) * α ^ (n - 1))) *
            iteratedDeformableDeriv α n f c -
          (1 - α) *
            ∑ k ∈ Finset.range n,
              ((h * (1 - θ)) ^ k / ((Nat.factorial k : ℝ) * α ^ k)) *
                iteratedDeformableDeriv α k f c := by
    linarith
  let scale : ℝ := h / (α * (n : ℝ) * (1 - θ) ^ (n - 1))
  have hscaled := congrArg (· * scale) hlin
  have hpow_h : h ^ (n - 1) * h = h ^ n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simp [pow_succ]
  have hfac_rel : (n : ℝ) * (Nat.factorial (n - 1) : ℝ) = (Nat.factorial n : ℝ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simp [Nat.factorial_succ, Nat.cast_mul, mul_comm]
  have hα_rel : α * α ^ (n - 1) = α ^ n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simp [pow_succ']
  have hlhs_scaled :
      ((A / ((Nat.factorial n : ℝ) * α ^ n)) * (α * (n : ℝ) * (h * (1 - θ)) ^ (n - 1))) *
          scale =
        f (a + h) - S := by
    calc
      ((A / ((Nat.factorial n : ℝ) * α ^ n)) * (α * (n : ℝ) * (h * (1 - θ)) ^ (n - 1))) *
            scale
          = (A / ((Nat.factorial n : ℝ) * α ^ n)) * (h ^ (n - 1) * h) := by
              rw [mul_pow]
              dsimp [scale]
              field_simp [hα, hn_real, hr_pred_ne]
      _ = (A / ((Nat.factorial n : ℝ) * α ^ n)) * h ^ n := by rw [hpow_h]
      _ = f (a + h) - S := hA_eq
  have hrem_scaled :
      (((h * (1 - θ)) ^ (n - 1) / ((Nat.factorial (n - 1) : ℝ) * α ^ (n - 1))) *
          iteratedDeformableDeriv α n f c) * scale =
        (h ^ n / ((Nat.factorial n : ℝ) * α ^ n)) * iteratedDeformableDeriv α n f c := by
    have hcoeff :
        ((h * (1 - θ)) ^ (n - 1) / ((Nat.factorial (n - 1) : ℝ) * α ^ (n - 1))) * scale =
          h ^ n / ((Nat.factorial n : ℝ) * α ^ n) := by
      rw [mul_pow]
      dsimp [scale]
      calc
        h ^ (n - 1) * (1 - θ) ^ (n - 1) / ((Nat.factorial (n - 1) : ℝ) * α ^ (n - 1)) *
              (h / (α * (n : ℝ) * (1 - θ) ^ (n - 1)))
            = (h ^ (n - 1) * h) /
                (((n : ℝ) * (Nat.factorial (n - 1) : ℝ)) * (α * α ^ (n - 1))) := by
              field_simp [hα, hn_real, hr_pred_ne, hfac_pred, hαpred]
        _ = h ^ n / ((Nat.factorial n : ℝ) * α ^ n) := by
              rw [hpow_h, hfac_rel, hα_rel]
    calc
      (((h * (1 - θ)) ^ (n - 1) / ((Nat.factorial (n - 1) : ℝ) * α ^ (n - 1))) *
            iteratedDeformableDeriv α n f c) * scale
          = (((h * (1 - θ)) ^ (n - 1) / ((Nat.factorial (n - 1) : ℝ) * α ^ (n - 1))) * scale) *
              iteratedDeformableDeriv α n f c := by ring
      _ = (h ^ n / ((Nat.factorial n : ℝ) * α ^ n)) * iteratedDeformableDeriv α n f c := by
            rw [hcoeff]
  have hsum_scaled :
      ((1 - α) *
          ∑ k ∈ Finset.range n,
            ((h * (1 - θ)) ^ k / ((Nat.factorial k : ℝ) * α ^ k)) *
              iteratedDeformableDeriv α k f c) * scale =
        ∑ k ∈ Finset.range n,
          (h ^ k / ((Nat.factorial k : ℝ) * α ^ k)) *
            ((1 - α) * ((1 - θ) ^ ((k : ℤ) - (n : ℤ) + 1) * h / (α * (n : ℝ))) *
              iteratedDeformableDeriv α k f c) := by
    rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hzpow :
        (1 - θ) ^ k / (1 - θ) ^ (n - 1) = (1 - θ) ^ ((k : ℤ) - (n : ℤ) + 1) := by
      have hexp : (k : ℤ) - ((n - 1 : ℕ) : ℤ) = (k : ℤ) - (n : ℤ) + 1 := by omega
      rw [← zpow_natCast (1 - θ) k, ← zpow_natCast (1 - θ) (n - 1), ← zpow_sub₀ hr_ne, hexp]
    have hfac_k : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hαk : α ^ k ≠ 0 := pow_ne_zero k hα
    rw [mul_pow]
    dsimp [scale]
    calc
      (1 - α) *
            ((h ^ k * (1 - θ) ^ k / ((Nat.factorial k : ℝ) * α ^ k) *
                iteratedDeformableDeriv α k f c) *
              (h / (α * (n : ℝ) * (1 - θ) ^ (n - 1))))
          = (h ^ k / ((Nat.factorial k : ℝ) * α ^ k)) *
              ((1 - α) * (((1 - θ) ^ k / (1 - θ) ^ (n - 1)) * h / (α * (n : ℝ))) *
                iteratedDeformableDeriv α k f c) := by
              field_simp [hα, hn_real, hr_pred_ne, hfac_k, hαk]
      _ = (h ^ k / ((Nat.factorial k : ℝ) * α ^ k)) *
            ((1 - α) * ((1 - θ) ^ ((k : ℤ) - (n : ℤ) + 1) * h / (α * (n : ℝ))) *
              iteratedDeformableDeriv α k f c) := by
            rw [hzpow]
  rw [hlhs_scaled, sub_mul, hrem_scaled, hsum_scaled] at hscaled
  refine ⟨θ, ⟨hθ_pos, hθ_lt⟩, ?_⟩
  rw [hc_eq]
  have hf_eq :
      f (a + h) =
        (S -
          ∑ k ∈ Finset.range n,
            (h ^ k / ((Nat.factorial k : ℝ) * α ^ k)) *
              ((1 - α) * ((1 - θ) ^ ((k : ℤ) - (n : ℤ) + 1) * h / (α * (n : ℝ))) *
                iteratedDeformableDeriv α k f c)) +
          (h ^ n / ((Nat.factorial n : ℝ) * α ^ n)) * iteratedDeformableDeriv α n f c := by
    linarith
  rw [hf_eq]
  congr 1
  dsimp [S]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← mul_sub]

/-- **Repaired Taylor's theorem** for `deformableDeriv α` with `α ∈ (0, 1]`. -/
theorem exists_taylor_deformableDeriv {α : ℝ} {n : ℕ} {f : ℝ → ℝ} {a h : ℝ}
    (hn : 0 < n) (hh : 0 < h) (hα : α ∈ Set.Ioc 0 1)
    (hcont : ∀ k < n, ContinuousOn (iteratedDeformableDeriv α k f) (Set.Icc a (a + h)))
    (hdiff : ∀ k < n,
      DeformableDifferentiableOn α (iteratedDeformableDeriv α k f) (Set.Ioo a (a + h))) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      f (a + h) =
        (∑ k ∈ Finset.range n,
          (h ^ k / ((Nat.factorial k : ℝ) * α ^ k)) *
            (iteratedDeformableDeriv α k f a -
              (1 - α) * ((1 - θ) ^ ((k : ℤ) - (n : ℤ) + 1) * h / (α * (n : ℝ))) *
                iteratedDeformableDeriv α k f (a + θ * h))) +
          (h ^ n / ((Nat.factorial n : ℝ) * α ^ n)) *
            iteratedDeformableDeriv α n f (a + θ * h) :=
  exists_taylor_deformableDeriv_of_ne_zero hn hh hα.1.ne' hcont hdiff

/-- **Repaired Taylor's theorem** expressed with `β` where `α + β = 1`. -/
theorem exists_taylor_deformableDeriv_of_add_eq_one {α β : ℝ} {n : ℕ} {f : ℝ → ℝ} {a h : ℝ}
    (hn : 0 < n) (hh : 0 < h) (hα : α ∈ Set.Ioc 0 1) (hβ : α + β = 1)
    (hcont : ∀ k < n, ContinuousOn (iteratedDeformableDeriv α k f) (Set.Icc a (a + h)))
    (hdiff : ∀ k < n,
      DeformableDifferentiableOn α (iteratedDeformableDeriv α k f) (Set.Ioo a (a + h))) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      f (a + h) =
        (∑ k ∈ Finset.range n,
          (h ^ k / ((Nat.factorial k : ℝ) * α ^ k)) *
            (iteratedDeformableDeriv α k f a -
              β * ((1 - θ) ^ ((k : ℤ) - (n : ℤ) + 1) * h / (α * (n : ℝ))) *
                iteratedDeformableDeriv α k f (a + θ * h))) +
          (h ^ n / ((Nat.factorial n : ℝ) * α ^ n)) *
            iteratedDeformableDeriv α n f (a + θ * h) := by
  obtain ⟨θ, hθ, heq⟩ := exists_taylor_deformableDeriv hn hh hα hcont hdiff
  have hsub : 1 - α = β := by linarith
  exact ⟨θ, hθ, by rwa [hsub] at heq⟩

/-- Variant of `exists_taylor_deformableDeriv` assuming continuity of `iteratedDeformableDeriv`
for all `k ≤ n`. -/
theorem exists_taylor_deformableDeriv_of_continuousOn_le {α : ℝ} {n : ℕ} {f : ℝ → ℝ} {a h : ℝ}
    (hn : 0 < n) (hh : 0 < h) (hα : α ∈ Set.Ioc 0 1)
    (hcont : ∀ k ≤ n, ContinuousOn (iteratedDeformableDeriv α k f) (Set.Icc a (a + h)))
    (hdiff : ∀ k < n,
      DeformableDifferentiableOn α (iteratedDeformableDeriv α k f) (Set.Ioo a (a + h))) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      f (a + h) =
        (∑ k ∈ Finset.range n,
          (h ^ k / ((Nat.factorial k : ℝ) * α ^ k)) *
            (iteratedDeformableDeriv α k f a -
              (1 - α) * ((1 - θ) ^ ((k : ℤ) - (n : ℤ) + 1) * h / (α * (n : ℝ))) *
                iteratedDeformableDeriv α k f (a + θ * h))) +
          (h ^ n / ((Nat.factorial n : ℝ) * α ^ n)) *
            iteratedDeformableDeriv α n f (a + θ * h) :=
  exists_taylor_deformableDeriv hn hh hα (fun k hk ↦ hcont k hk.le) hdiff

/-- Classical `α = 1` specialization of `exists_taylor_deformableDeriv`, recovering Taylor's
theorem with the Lagrange remainder. -/
theorem exists_taylor_deformableDeriv_one {n : ℕ} {f : ℝ → ℝ} {a h : ℝ}
    (hn : 0 < n) (hh : 0 < h)
    (hcont : ∀ k < n, ContinuousOn (iteratedDeriv k f) (Set.Icc a (a + h)))
    (hdiff : ∀ k < n, DifferentiableOn ℝ (iteratedDeriv k f) (Set.Ioo a (a + h))) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      f (a + h) =
        (∑ k ∈ Finset.range n, (h ^ k / (Nat.factorial k : ℝ)) * iteratedDeriv k f a) +
          (h ^ n / (Nat.factorial n : ℝ)) * iteratedDeriv n f (a + θ * h) := by
  have hα1 : (1 : ℝ) ∈ Set.Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
  have hcont1 : ∀ k < n, ContinuousOn (iteratedDeformableDeriv 1 k f) (Set.Icc a (a + h)) := by
    intro k hk
    rw [iteratedDeformableDeriv_one_eq_iteratedDeriv]
    exact hcont k hk
  have hdiff1 :
      ∀ k < n,
        DeformableDifferentiableOn 1 (iteratedDeformableDeriv 1 k f) (Set.Ioo a (a + h)) := by
    intro k hk
    rw [iteratedDeformableDeriv_one_eq_iteratedDeriv,
      deformableDifferentiableOn_Ioo_iff_differentiableOn hα1]
    exact hdiff k hk
  obtain ⟨θ, hθ, heq⟩ := exists_taylor_deformableDeriv hn hh hα1 hcont1 hdiff1
  refine ⟨θ, hθ, ?_⟩
  simpa [iteratedDeformableDeriv_one_eq_iteratedDeriv] using heq

/-- Concrete intended-domain sanity check for `exists_taylor_deformableDeriv` on `Real.exp` with
`α = 1 / 2`, `n = 2`, `a = 0`, and `h = 1`. -/
theorem taylor_deformableDeriv_exp_example :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      Real.exp 1 = 3 + Real.exp θ - Real.exp θ / (2 * (1 - θ)) := by
  have hα : (1 / 2 : ℝ) ∈ Set.Ioc 0 1 := ⟨by norm_num, by norm_num⟩
  have hcont :
      ∀ k < 2, ContinuousOn (iteratedDeformableDeriv (1 / 2) k Real.exp) (Set.Icc 0 (0 + 1)) := by
    intro k _
    rw [iteratedDeformableDeriv_exp]
    exact Real.continuous_exp.continuousOn
  have hdiff :
      ∀ k < 2,
        DeformableDifferentiableOn (1 / 2) (iteratedDeformableDeriv (1 / 2) k Real.exp)
          (Set.Ioo 0 (0 + 1)) := by
    intro k _ t _
    rw [iteratedDeformableDeriv_exp]
    exact deformableDifferentiableAt_exp (1 / 2) t
  obtain ⟨θ, hθ, heq⟩ :=
    exists_taylor_deformableDeriv (α := 1 / 2) (n := 2) (f := Real.exp) (a := 0) (h := 1)
      (by norm_num) (by norm_num) hα hcont hdiff
  have h1θ : 1 - θ ≠ 0 := (sub_pos.mpr hθ.2).ne'
  rw [zero_add, Finset.sum_range_succ, Finset.sum_range_one] at heq
  simp only [iteratedDeformableDeriv_exp, Real.exp_zero, zero_add, mul_one, pow_zero, pow_one,
    Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat] at heq
  have hpow0 : ((0 : ℤ) - (2 : ℤ) + 1) = (-1 : ℤ) := by norm_num
  have hpow1 : ((1 : ℤ) - (2 : ℤ) + 1) = (0 : ℤ) := by norm_num
  rw [hpow0, hpow1, zpow_neg_one, zpow_zero] at heq
  refine ⟨θ, hθ, ?_⟩
  rw [heq]
  field_simp [h1θ]
  ring

end TaylorTheorem

/-! ### 4. Counterexample to the Unrepaired Printed Taylor Remainder -/

section UnrepairedCounterexample

/-- All standing and local hypotheses of the Taylor theorem hold on `f = Real.exp`, `a = 0`,
`h = 1`, `n = 2`, `α = 1 / 4`, and `β = 3 / 4`. -/
theorem taylor_unrepaired_exp_hypotheses :
    (0 : ℕ) < 2 ∧ (0 : ℝ) < 1 ∧ (1 / 4 : ℝ) ∈ Set.Ioc 0 1 ∧
      (1 / 4 : ℝ) + 3 / 4 = 1 ∧
      (∀ k ≤ 2, ContinuousOn (iteratedDeformableDeriv (1 / 4) k Real.exp)
        (Set.Icc 0 (0 + 1))) ∧
      (∀ k < 2, DeformableDifferentiableOn (1 / 4) (iteratedDeformableDeriv (1 / 4) k Real.exp)
        (Set.Ioo 0 (0 + 1))) := by
  refine ⟨by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num, ?_, ?_⟩
  · intro k _
    rw [iteratedDeformableDeriv_exp]
    exact Real.continuous_exp.continuousOn
  · intro k _ t _
    rw [iteratedDeformableDeriv_exp]
    exact deformableDifferentiableAt_exp (1 / 4) t

/-- Counterexample showing that the unedited printed remainder denominator `n! * α` fails under all
standing and local hypotheses of the paper on `f = Real.exp`, `a = 0`, `h = 1`, `n = 2`,
`α = 1 / 4`, and `β = 3 / 4`: for every `θ ∈ (0, 1)`, the unedited right-hand side is strictly
below `-1 / 2`, whereas the left-hand side `Real.exp 1` is positive. -/
theorem not_exists_taylor_unrepaired_exp :
    ¬ ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      Real.exp (0 + 1) =
        (∑ k ∈ Finset.range 2,
          ((1 : ℝ) ^ k / ((Nat.factorial k : ℝ) * (1 / 4 : ℝ) ^ k)) *
            (iteratedDeformableDeriv (1 / 4) k Real.exp 0 -
              (3 / 4 : ℝ) * ((1 - θ) ^ ((k : ℤ) - (2 : ℤ) + 1) * 1 /
                ((1 / 4 : ℝ) * (2 : ℝ))) *
                iteratedDeformableDeriv (1 / 4) k Real.exp (0 + θ * 1))) +
          ((1 : ℝ) ^ 2 / ((Nat.factorial 2 : ℝ) * (1 / 4 : ℝ))) *
            iteratedDeformableDeriv (1 / 4) 2 Real.exp (0 + θ * 1) := by
  rintro ⟨θ, hθ, heq⟩
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ.2
  have h1θ_lt : 1 - θ < 1 := by linarith [hθ.1]
  have hexp_θ : 1 < Real.exp θ := Real.one_lt_exp_iff.mpr hθ.1
  have hexp_1 : 0 < Real.exp 1 := Real.exp_pos 1
  rw [zero_add, Finset.sum_range_succ, Finset.sum_range_one] at heq
  simp only [iteratedDeformableDeriv_exp, Real.exp_zero, zero_add, mul_one, pow_zero, pow_one,
    Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat] at heq
  have hpow0 : ((0 : ℤ) - (2 : ℤ) + 1) = (-1 : ℤ) := by norm_num
  have hpow1 : ((1 : ℤ) - (2 : ℤ) + 1) = (0 : ℤ) := by norm_num
  rw [hpow0, hpow1, zpow_neg_one, zpow_zero] at heq
  have hrhs_eq :
      1 / 1 * (1 - 3 / 4 * ((1 - θ)⁻¹ / (1 / 4 * 2)) * Real.exp θ) +
          1 / (1 * (1 / 4 : ℝ)) * (1 - 3 / 4 * ((1 : ℝ) / (1 / 4 * 2)) * Real.exp θ) +
          1 ^ 2 / (2 * (1 / 4 : ℝ)) * Real.exp θ =
        5 - 4 * Real.exp θ - 3 * Real.exp θ / (2 * (1 - θ)) := by
    field_simp [h1θ_pos.ne']
    ring
  rw [hrhs_eq] at heq
  have hfrac_gt : (3 / 2 : ℝ) < 3 * Real.exp θ / (2 * (1 - θ)) := by
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  linarith

end UnrepairedCounterexample

end Papers.arxiv_1705_00962
