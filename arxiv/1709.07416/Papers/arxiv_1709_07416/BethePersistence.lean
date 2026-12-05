module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ammar Husain, "Completeness of the Six
   Vertex Model with Reflecting Boundary Conditions", arXiv:1709.07416 (v1),
   https://arxiv.org/abs/1709.07416v1. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Papers.arxiv_1709_07416.BetheAsymptotics
public import Papers.arxiv_1709_07416.LargeRapidityOperators

/-!
# Implicit-Function Persistence of Exact Bethe Roots

Establishes finite-$t_{N+1}$ persistence and non-degeneracy of solutions to the exact
reflecting-boundary Bethe ansatz equations (`IsExactBetheRoot`) along the asymptotic decoupling
branches of Section 3 (`ReflectingBC12.tex`, Proposition 3.1 and Section 4.2, Theorem 4.1)
via `ContDiffAt.implicitFunction`:

- `Papers.arxiv_1709_07416.ExactBetheRegular`: Pole-avoidance and non-degeneracy conditions
  ensuring $C^1$ regularity of `exactBetheResidual` and compatibility with
  `transferMatrix_onShellBetheState_of_isExactBetheRoot`.
- `Papers.arxiv_1709_07416.exactBetheResidual`: Exact Bethe residual vector
  `exactBetheLHS - betheRHS`.
- `Papers.arxiv_1709_07416.exactBethe_zeroDiv_persist`: Persistence of non-degenerate
  $M$-rapidity exact Bethe roots `v_curve t_last → u₀` when extending `t` to `Fin.snoc t t_last`
  as $\mathrm{Re}(t_{N+1}) \to +\infty$.
- `Papers.arxiv_1709_07416.exactBethe_singleDiv_persist`: Persistence of non-degenerate
  $(M+1)$-rapidity single-divergence exact Bethe roots
  `Fin.snoc (u_curve t_last) (t_last + c_curve t_last)` with `u_curve t_last → u₀` and
  `c_curve t_last → c₀` as $\mathrm{Re}(t_{N+1}) \to +\infty$.
-/

public section

namespace Papers.arxiv_1709_07416

open Filter Topology
open scoped ContDiff

/-! ### Regularity Predicate and Exact Bethe Residual -/

/-- Non-degeneracy and pole-avoidance predicate for rapidities `v : Fin M → ℂ` on
inhomogeneities `t : Fin N → ℂ`, guaranteeing $C^1$ regularity of `exactBetheResidual`,
equivalence between `exactBetheEquation` and `exactTransferResidue = 0`, and the rapidity-side
guards of `transferMatrix_onShellBetheState_of_isExactBetheRoot`. -/
@[expose] def ExactBetheRegular (η ξ_plus ξ_minus : ℂ) {N M : ℕ}
    (t : Fin N → ℂ) (v : Fin M → ℂ) : Prop :=
  (∀ j : Fin M,
    b (2 * v j) ≠ 0 ∧ b (2 * v j - η) ≠ 0 ∧ b (2 * v j + η) ≠ 0 ∧
    b (v j - ξ_plus + η / 2) ≠ 0 ∧ b (v j - ξ_minus + η / 2) ≠ 0) ∧
  (∀ (j : Fin M) (i : Fin N),
    b (v j - t i) ≠ 0 ∧ b (-v j - t i + η) ≠ 0) ∧
  (∀ i j : Fin M, i ≠ j →
    b (v i - v j) ≠ 0 ∧ b (v i + v j) ≠ 0 ∧
    b (v i - v j + η) ≠ 0 ∧ b (v i - v j - η) ≠ 0 ∧ b (v i + v j - η) ≠ 0)

/-- Unfolding characterization of `ExactBetheRegular`. -/
theorem exactBetheRegular_iff (η ξ_plus ξ_minus : ℂ) {N M : ℕ}
    (t : Fin N → ℂ) (v : Fin M → ℂ) :
    ExactBetheRegular η ξ_plus ξ_minus t v ↔
      (∀ j : Fin M,
        b (2 * v j) ≠ 0 ∧ b (2 * v j - η) ≠ 0 ∧ b (2 * v j + η) ≠ 0 ∧
        b (v j - ξ_plus + η / 2) ≠ 0 ∧ b (v j - ξ_minus + η / 2) ≠ 0) ∧
      (∀ (j : Fin M) (i : Fin N),
        b (v j - t i) ≠ 0 ∧ b (-v j - t i + η) ≠ 0) ∧
      (∀ i j : Fin M, i ≠ j →
        b (v i - v j) ≠ 0 ∧ b (v i + v j) ≠ 0 ∧
        b (v i - v j + η) ≠ 0 ∧ b (v i - v j - η) ≠ 0 ∧ b (v i + v j - η) ≠ 0) :=
  Iff.rfl

/-- Zero rapidities (`M = 0`) trivially satisfy `ExactBetheRegular`. -/
theorem exactBetheRegular_zero (η ξ_plus ξ_minus : ℂ) {N : ℕ}
    (t : Fin N → ℂ) (v : Fin 0 → ℂ) :
    ExactBetheRegular η ξ_plus ξ_minus t v :=
  ⟨fun j ↦ Fin.elim0 j, fun j _ ↦ Fin.elim0 j, fun i _ _ ↦ Fin.elim0 i⟩

/-- Exact Bethe ansatz residual map `exactBetheLHS - betheRHS`. -/
@[expose] noncomputable def exactBetheResidual (η ξ_plus ξ_minus : ℂ) {N M : ℕ}
    (t : Fin N → ℂ) (v : Fin M → ℂ) (m : Fin M) : ℂ :=
  exactBetheLHS η ξ_plus ξ_minus t v m - betheRHS η v m

/-- Vanishing of `exactBetheResidual` is equivalent to `IsExactBetheRoot`. -/
theorem exactBetheResidual_eq_zero_iff (η ξ_plus ξ_minus : ℂ) {N M : ℕ}
    (t : Fin N → ℂ) (v : Fin M → ℂ) :
    exactBetheResidual η ξ_plus ξ_minus t v = 0 ↔
      IsExactBetheRoot η ξ_plus ξ_minus t v := by
  rw [isExactBetheRoot_iff]
  simp [exactBetheResidual, funext_iff, exactBetheEquation_def, sub_eq_zero]

/-- On the $0$-magnon sector (`Fin 0 → ℂ`), the Fréchet derivative of `exactBetheResidual` is
trivially invertible. -/
theorem isInvertible_fderiv_exactBetheResidual_zero (η ξ_plus ξ_minus : ℂ) {N : ℕ}
    (t : Fin N → ℂ) (v : Fin 0 → ℂ) :
    (fderiv ℂ (exactBetheResidual η ξ_plus ξ_minus t) v).IsInvertible := by
  have h0 : fderiv ℂ (exactBetheResidual η ξ_plus ξ_minus t) v = 0 := Subsingleton.elim _ 0
  rw [h0, ContinuousLinearMap.isInvertible_zero_iff]
  exact ⟨inferInstance, inferInstance⟩

/-! ### Desingularized Hyperbolic Ratio in $\varepsilon = e^{-2 t_{\mathrm{last}}}$ -/

/-- Desingularized hyperbolic ratio $(e^A - e^{-A}\varepsilon)/(e^B - e^{-B}\varepsilon)$,
extending $b(z + A) / b(z + B)$ smoothly to $\varepsilon = e^{-2z} = 0$. -/
@[expose] noncomputable def bRatioAdd (A B ε : ℂ) : ℂ :=
  (Complex.exp A - Complex.exp (-A) * ε) / (Complex.exp B - Complex.exp (-B) * ε)

/-- Value of `bRatioAdd` at $\varepsilon = 0$. -/
@[simp]
theorem bRatioAdd_zero (A B : ℂ) : bRatioAdd A B 0 = Complex.exp (A - B) := by
  simp [bRatioAdd, Complex.exp_sub]

/-- Exact representation of $b(z + A) / b(z + B)$ in $\varepsilon = e^{-2z}$. -/
theorem b_add_div_b_add (z A B : ℂ) :
    b (z + A) / b (z + B) = bRatioAdd A B (Complex.exp (-2 * z)) := by
  simp only [b_eq_exp_sub, bRatioAdd]
  have hz : Complex.exp (-z) ≠ 0 := Complex.exp_ne_zero (-z)
  have h1 : Complex.exp (-z) * (Complex.exp (z + A) - Complex.exp (-(z + A))) =
      Complex.exp A - Complex.exp (-A) * Complex.exp (-2 * z) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add, mul_comm (Complex.exp (-A)),
      ← Complex.exp_add]
    congr 2 <;> ring
  have h2 : Complex.exp (-z) * (Complex.exp (z + B) - Complex.exp (-(z + B))) =
      Complex.exp B - Complex.exp (-B) * Complex.exp (-2 * z) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add, mul_comm (Complex.exp (-B)),
      ← Complex.exp_add]
    congr 2 <;> ring
  rw [← h1, ← h2]
  calc ((Complex.exp (z + A) - Complex.exp (-(z + A))) / 2) /
          ((Complex.exp (z + B) - Complex.exp (-(z + B))) / 2)
      = (Complex.exp (z + A) - Complex.exp (-(z + A))) /
          (Complex.exp (z + B) - Complex.exp (-(z + B))) :=
        div_div_div_cancel_right₀ (by norm_num : (2 : ℂ) ≠ 0) _ _
    _ = (Complex.exp (-z) * (Complex.exp (z + A) - Complex.exp (-(z + A)))) /
          (Complex.exp (-z) * (Complex.exp (z + B) - Complex.exp (-(z + B)))) :=
        (mul_div_mul_left _ _ hz).symm

/-- Exact representation of $b(-z + A) / b(-z + B)$ in $\varepsilon = e^{-2z}$. -/
theorem b_neg_add_div_b_neg_add (z A B : ℂ) :
    b (-z + A) / b (-z + B) = bRatioAdd (-A) (-B) (Complex.exp (-2 * z)) := by
  have h1 : -z + A = -(z + -A) := by ring
  have h2 : -z + B = -(z + -B) := by ring
  rw [h1, h2, b_neg, b_neg, neg_div_neg_eq, b_add_div_b_add]

/-- Exact representation of $b(2z + A) / b(2z + B)$ in $\varepsilon^2 = e^{-4z}$. -/
theorem b_two_add_div_b_two_add (z A B : ℂ) :
    b (2 * z + A) / b (2 * z + B) = bRatioAdd A B (Complex.exp (-2 * z) ^ 2) := by
  rw [b_add_div_b_add]
  congr 1
  rw [sq, ← Complex.exp_add]
  congr 1
  ring

/-- Universal representation of `exactSiteFactor η x z` in $\varepsilon = e^{-2z}$. -/
theorem exactSiteFactor_eq_bRatioAdd (η x z : ℂ) :
    exactSiteFactor η x z =
      bRatioAdd (-x - η) (-x) (Complex.exp (-2 * z)) *
        bRatioAdd x (x - η) (Complex.exp (-2 * z)) := by
  simp only [exactSiteFactor_def]
  have h1 : x - z + η = -z + (x + η) := by ring
  have h2 : x - z = -z + x := by ring
  have h3 : -x - z = -z + (-x) := by ring
  have h4 : -x - z + η = -z + (-x + η) := by ring
  rw [h4, h3, h1, h2, ← div_mul_div_comm, b_neg_add_div_b_neg_add, b_neg_add_div_b_neg_add]
  have ha : -(x + η) = -x - η := by ring
  have hb : -(-x) = x := by ring
  have hc : -(-x + η) = x - η := by ring
  rw [ha, hb, hc]

/-- Universal representation of `exactSiteFactor η (z + c) t_i` in $\varepsilon = e^{-2z}$. -/
theorem exactSiteFactor_diverging_eq_bRatioAdd (η z c t_i : ℂ) :
    exactSiteFactor η (z + c) t_i =
      bRatioAdd (c - t_i + η) (c - t_i) (Complex.exp (-2 * z)) *
        bRatioAdd (c + t_i) (c + t_i - η) (Complex.exp (-2 * z)) := by
  simp only [exactSiteFactor_def]
  have h1 : z + c - t_i + η = z + (c - t_i + η) := by ring
  have h2 : z + c - t_i = z + (c - t_i) := by ring
  have h3 : -(z + c) - t_i = -(z + (c + t_i)) := by ring
  have h4 : -(z + c) - t_i + η = -(z + (c + t_i - η)) := by ring
  rw [h4, h3, h1, h2, b_neg, b_neg, mul_neg, mul_neg, neg_div_neg_eq, ← div_mul_div_comm,
    b_add_div_b_add, b_add_div_b_add]

/-- Universal representation of `rapidityFactor η x (z + c)` in $\varepsilon = e^{-2z}$. -/
theorem rapidityFactor_right_eq_bRatioAdd (η x z c : ℂ) :
    rapidityFactor η x (z + c) =
      bRatioAdd (c - x - η) (c - x + η) (Complex.exp (-2 * z)) *
        bRatioAdd (c + x + η) (c + x - η) (Complex.exp (-2 * z)) := by
  simp only [rapidityFactor_def]
  have h1 : x - (z + c) + η = -z + (x - c + η) := by ring
  have h2 : x - (z + c) - η = -z + (x - c - η) := by ring
  have h3 : x + (z + c) + η = z + (c + x + η) := by ring
  have h4 : x + (z + c) - η = z + (c + x - η) := by ring
  rw [h4, h3, h2, h1, ← div_mul_div_comm, b_neg_add_div_b_neg_add, b_add_div_b_add]
  congr 3 <;> ring

/-- Universal representation of `rapidityFactor η (z + c) y` in $\varepsilon = e^{-2z}$. -/
theorem rapidityFactor_left_eq_bRatioAdd (η z c y : ℂ) :
    rapidityFactor η (z + c) y =
      bRatioAdd (c - y + η) (c - y - η) (Complex.exp (-2 * z)) *
        bRatioAdd (c + y + η) (c + y - η) (Complex.exp (-2 * z)) := by
  simp only [rapidityFactor_def]
  have h1 : z + c - y + η = z + (c - y + η) := by ring
  have h2 : z + c - y - η = z + (c - y - η) := by ring
  have h3 : z + c + y + η = z + (c + y + η) := by ring
  have h4 : z + c + y - η = z + (c + y - η) := by ring
  rw [h4, h3, h2, h1, ← div_mul_div_comm, b_add_div_b_add, b_add_div_b_add]

/-- Universal representation of `boundaryFactor η ξ_plus ξ_minus (z + c)` in
$\varepsilon = e^{-2z}$. -/
theorem boundaryFactor_eq_bRatioAdd (η ξ_plus ξ_minus z c : ℂ) :
    boundaryFactor η ξ_plus ξ_minus (z + c) =
      bRatioAdd (c + ξ_plus - η / 2) (c - ξ_plus + η / 2) (Complex.exp (-2 * z)) *
        bRatioAdd (c + ξ_minus - η / 2) (c - ξ_minus + η / 2) (Complex.exp (-2 * z)) := by
  simp only [boundaryFactor_def]
  have h1 : z + c + ξ_plus - η / 2 = z + (c + ξ_plus - η / 2) := by ring
  have h2 : z + c - ξ_plus + η / 2 = z + (c - ξ_plus + η / 2) := by ring
  have h3 : z + c + ξ_minus - η / 2 = z + (c + ξ_minus - η / 2) := by ring
  have h4 : z + c - ξ_minus + η / 2 = z + (c - ξ_minus + η / 2) := by ring
  rw [h4, h3, h2, h1, ← div_mul_div_comm, b_add_div_b_add, b_add_div_b_add]

/-- Universal representation of `exactSiteFactor η (z + c) z` in $\varepsilon = e^{-2z}$. -/
theorem exactSiteFactor_diag_eq_bRatioAdd (η z c : ℂ) :
    exactSiteFactor η (z + c) z =
      (b (c + η) / b c) * bRatioAdd c (c - η) (Complex.exp (-2 * z) ^ 2) := by
  simp only [exactSiteFactor_def]
  have h1 : z + c - z + η = c + η := by ring
  have h2 : z + c - z = c := by ring
  have h3 : -(z + c) - z = -(2 * z + c) := by ring
  have h4 : -(z + c) - z + η = -(2 * z + (c - η)) := by ring
  rw [h4, h3, h1, h2, b_neg, b_neg, mul_neg, mul_neg, neg_div_neg_eq, ← div_mul_div_comm,
    b_two_add_div_b_two_add]

private lemma prod_erase_castSucc {M : ℕ} (g : Fin (M + 1) → ℂ) (m : Fin M) :
    (∏ k ∈ Finset.univ.erase (Fin.castSucc m), g k) =
      (∏ k ∈ Finset.univ.erase m, g (Fin.castSucc k)) * g (Fin.last M) := by
  have herase : (Finset.univ.erase (Fin.castSucc m) : Finset (Fin (M + 1))) =
      insert (Fin.last M) ((Finset.univ.erase m).image Fin.castSucc) := by
    ext k
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · simp [Fin.ext_iff]
      omega
    · simp [Fin.castSucc_inj]
  have hnotMem : Fin.last M ∉ (Finset.univ.erase m).image Fin.castSucc := by
    simp [Fin.ext_iff]
    omega
  rw [herase, Finset.prod_insert hnotMem,
    Finset.prod_image (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h)]
  ring

private lemma prod_erase_last {M : ℕ} (g : Fin (M + 1) → ℂ) :
    (∏ k ∈ Finset.univ.erase (Fin.last M), g k) = ∏ k : Fin M, g (Fin.castSucc k) := by
  have herase : (Finset.univ.erase (Fin.last M) : Finset (Fin (M + 1))) =
      Finset.univ.image Fin.castSucc := by
    ext k
    refine Fin.lastCases ?_ (fun j ↦ ?_) k <;> simp [Fin.ext_iff]
  rw [herase, Finset.prod_image (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h)]

/-! ### Smoothness, Calculus, and Filter Helpers -/

private lemma contDiffAt_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} (s : Finset ι) (f : ι → E → ℂ) (x : E) (n : ℕ∞ω)
    (hf : ∀ i ∈ s, ContDiffAt ℂ n (f i) x) :
    ContDiffAt ℂ n (fun y ↦ ∏ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiffAt_const
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma contDiffAt_b {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {x : E} (hf : ContDiffAt ℂ 1 f x) :
    ContDiffAt ℂ 1 (fun y ↦ b (f y)) x := by
  simp only [b_def]
  exact Complex.contDiff_sinh.contDiffAt.comp x hf

private lemma contDiffAt_bRatioAdd_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g h : E → ℂ} {x : E}
    (hf : ContDiffAt ℂ 1 f x) (hg : ContDiffAt ℂ 1 g x) (hh : ContDiffAt ℂ 1 h x)
    (hx : h x = 0) :
    ContDiffAt ℂ 1 (fun y ↦ bRatioAdd (f y) (g y) (h y)) x := by
  dsimp only [bRatioAdd]
  refine (hf.cexp.sub (hf.neg.cexp.mul hh)).div (hg.cexp.sub (hg.neg.cexp.mul hh)) ?_
  simp [hx]

private lemma contDiffAt_boundaryFactor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {η ξ_plus ξ_minus : ℂ} {f : E → ℂ} {x : E} (hf : ContDiffAt ℂ 1 f x)
    (hp : b (f x - ξ_plus + η / 2) ≠ 0) (hm : b (f x - ξ_minus + η / 2) ≠ 0) :
    ContDiffAt ℂ 1 (fun y ↦ boundaryFactor η ξ_plus ξ_minus (f y)) x := by
  simp_rw [boundaryFactor_def]
  exact ((contDiffAt_b ((hf.add contDiffAt_const).sub contDiffAt_const)).mul
      (contDiffAt_b ((hf.add contDiffAt_const).sub contDiffAt_const))).div
    ((contDiffAt_b ((hf.sub contDiffAt_const).add contDiffAt_const)).mul
      (contDiffAt_b ((hf.sub contDiffAt_const).add contDiffAt_const)))
    (mul_ne_zero hp hm)

private lemma contDiffAt_exactSiteFactor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {η t_i : ℂ} {f : E → ℂ} {x : E} (hf : ContDiffAt ℂ 1 f x)
    (ht1 : b (f x - t_i) ≠ 0) (ht2 : b (-f x - t_i + η) ≠ 0) :
    ContDiffAt ℂ 1 (fun y ↦ exactSiteFactor η (f y) t_i) x := by
  simp_rw [exactSiteFactor_def]
  exact ((contDiffAt_b ((hf.sub contDiffAt_const).add contDiffAt_const)).mul
      (contDiffAt_b (hf.neg.sub contDiffAt_const))).div
    ((contDiffAt_b (hf.sub contDiffAt_const)).mul
      (contDiffAt_b ((hf.neg.sub contDiffAt_const).add contDiffAt_const)))
    (mul_ne_zero ht1 ht2)

private lemma contDiffAt_rapidityFactor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {η : ℂ} {f g : E → ℂ} {x : E} (hf : ContDiffAt ℂ 1 f x) (hg : ContDiffAt ℂ 1 g x)
    (h1 : b (f x - g x - η) ≠ 0) (h2 : b (f x + g x - η) ≠ 0) :
    ContDiffAt ℂ 1 (fun y ↦ rapidityFactor η (f y) (g y)) x := by
  simp_rw [rapidityFactor_def]
  exact ((contDiffAt_b ((hf.sub hg).add contDiffAt_const)).mul
      (contDiffAt_b ((hf.add hg).add contDiffAt_const))).div
    ((contDiffAt_b ((hf.sub hg).sub contDiffAt_const)).mul
      (contDiffAt_b ((hf.add hg).sub contDiffAt_const)))
    (mul_ne_zero h1 h2)

private lemma contDiffAt_exactBetheResidual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (η ξ_plus ξ_minus : ℂ) {N M : ℕ} (t : Fin N → ℂ)
    {φ : E → Fin M → ℂ} {x : E} (hφ : ContDiffAt ℂ 1 φ x)
    (hreg : ExactBetheRegular η ξ_plus ξ_minus t (φ x)) :
    ContDiffAt ℂ 1 (fun y ↦ exactBetheResidual η ξ_plus ξ_minus t (φ y)) x := by
  refine contDiffAt_pi.mpr fun m ↦ ?_
  have hm : ContDiffAt ℂ 1 (fun y ↦ φ y m) x := (contDiffAt_pi.mp hφ) m
  have hlhs : ContDiffAt ℂ 1 (fun y ↦ exactBetheLHS η ξ_plus ξ_minus t (φ y) m) x := by
    simp_rw [exactBetheLHS_def]
    refine (contDiffAt_boundaryFactor hm (hreg.1 m).2.2.2.1 (hreg.1 m).2.2.2.2).mul ?_
    refine contDiffAt_prod Finset.univ _ x 1 fun i _ ↦ ?_
    exact contDiffAt_exactSiteFactor hm (hreg.2.1 m i).1 (hreg.2.1 m i).2
  have hrhs : ContDiffAt ℂ 1 (fun y ↦ betheRHS η (φ y) m) x := by
    simp_rw [betheRHS_def]
    refine contDiffAt_prod (Finset.univ.erase m) _ x 1 fun k hk ↦ ?_
    have hk_ne : m ≠ k := (Finset.ne_of_mem_erase hk).symm
    have hreg_mk := hreg.2.2 m k hk_ne
    exact contDiffAt_rapidityFactor hm ((contDiffAt_pi.mp hφ) k) hreg_mk.2.2.2.1 hreg_mk.2.2.2.2
  exact hlhs.sub hrhs

private lemma b_ne_zero_of_re_ne_zero' {z : ℂ} (hz : z.re ≠ 0) : b z ≠ 0 := by
  intro hb
  rw [b_eq_exp_sub, div_eq_zero_iff] at hb
  have hsub : Complex.exp z - Complex.exp (-z) = 0 := hb.resolve_right (by norm_num)
  have heq : Complex.exp z = Complex.exp (-z) := sub_eq_zero.mp hsub
  have hnorm := congrArg norm heq
  rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re, Real.exp_injective.eq_iff] at hnorm
  exact hz (by linarith)

/-- Along `reAtTop`, $e^{-2z}$ converges to $0$. -/
theorem tendsto_exp_neg_two_reAtTop' :
    Tendsto (fun z : ℂ ↦ Complex.exp (-2 * z)) reAtTop (nhds 0) := by
  have heq : (fun z : ℂ ↦ Complex.exp (-2 * z)) =
      fun z : ℂ ↦ Complex.exp (-z) * Complex.exp (-z) := by
    ext z; rw [← Complex.exp_add]; congr 1; ring
  rw [heq]
  simpa using tendsto_exp_neg_reAtTop.mul tendsto_exp_neg_reAtTop

private lemma eventually_b_tendsto_ne_zero {f : ℂ → ℂ} {L : ℂ}
    (hf : Tendsto f reAtTop (nhds L)) (hL : b L ≠ 0) :
    ∀ᶠ z : ℂ in reAtTop, b (f z) ≠ 0 :=
  ((Complex.continuous_sinh.continuousAt.tendsto).comp hf).eventually_ne
    (by simpa [b_def] using hL)

/-- For nonzero real slope $a \neq 0$ and convergent shift $\alpha(z) \to \alpha_0$ along `reAtTop`,
$b(a z + \alpha(z))$ is eventually nonzero. -/
theorem eventually_b_linear_add_tendsto_ne_zero (a : ℝ) (ha : a ≠ 0)
    {α : ℂ → ℂ} {α₀ : ℂ} (hα : Tendsto α reAtTop (nhds α₀)) :
    ∀ᶠ z : ℂ in reAtTop, b ((a : ℂ) * z + α z) ≠ 0 := by
  have hα_re : Tendsto (fun z : ℂ ↦ (α z).re) reAtTop (nhds α₀.re) :=
    (Complex.continuous_re.continuousAt.tendsto).comp hα
  have hbd : ∀ᶠ z : ℂ in reAtTop, |(α z).re| < |α₀.re| + 1 := by
    have hlt : ∀ᶠ z : ℂ in reAtTop, (α z).re ∈ Metric.ball α₀.re 1 :=
      hα_re (Metric.ball_mem_nhds α₀.re zero_lt_one)
    refine hlt.mono fun z hz ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq] at hz
    have h1 : |(α z).re| ≤ |(α z).re - α₀.re| + |α₀.re| := by
      linarith [abs_sub_abs_le_abs_sub (α z).re α₀.re]
    linarith
  have hz_big : ∀ᶠ z : ℂ in reAtTop, (|α₀.re| + 1) / |a| < z.re := by
    rw [reAtTop_def]
    exact (tendsto_comap (f := Complex.re)).eventually
      (eventually_gt_atTop ((|α₀.re| + 1) / |a|))
  filter_upwards [hbd, hz_big] with z hbz hzz
  apply b_ne_zero_of_re_ne_zero'
  have hre : ((a : ℂ) * z + α z).re = a * z.re + (α z).re := by simp
  rw [hre]
  have habs_a : 0 < |a| := abs_pos.mpr ha
  have hmul : |α₀.re| + 1 < |a| * z.re := (div_lt_iff₀' habs_a).mp hzz
  rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
  · have hlt0 : a * z.re + (α z).re < 0 := by
      rw [abs_of_neg ha_neg, neg_mul] at hmul
      linarith [le_abs_self (α z).re]
    exact hlt0.ne
  · have hgt0 : 0 < a * z.re + (α z).re := by
      rw [abs_of_pos ha_pos] at hmul
      linarith [neg_abs_le (α z).re]
    exact hgt0.ne'

private lemma eventually_exactBetheRegular_finite (η ξ_plus ξ_minus : ℂ) {N M : ℕ}
    (t : Fin N → ℂ) (u : ℂ → Fin M → ℂ) (u₀ : Fin M → ℂ)
    (hu : Tendsto u reAtTop (nhds u₀)) (hreg : ExactBetheRegular η ξ_plus ξ_minus t u₀) :
    ∀ᶠ t_last : ℂ in reAtTop,
      ExactBetheRegular η ξ_plus ξ_minus (Fin.snoc t t_last) (u t_last) := by
  have hev_1 : ∀ᶠ z in reAtTop, ∀ j : Fin M,
      b (2 * u z j) ≠ 0 ∧ b (2 * u z j - η) ≠ 0 ∧ b (2 * u z j + η) ≠ 0 ∧
      b (u z j - ξ_plus + η / 2) ≠ 0 ∧ b (u z j - ξ_minus + η / 2) ≠ 0 := by
    refine Filter.eventually_all.mpr fun j ↦ ?_
    have hj := (tendsto_pi_nhds.mp hu) j
    filter_upwards
      [eventually_b_tendsto_ne_zero (tendsto_const_nhds.mul hj) (hreg.1 j).1,
       eventually_b_tendsto_ne_zero ((tendsto_const_nhds.mul hj).sub tendsto_const_nhds)
         (hreg.1 j).2.1,
       eventually_b_tendsto_ne_zero ((tendsto_const_nhds.mul hj).add tendsto_const_nhds)
         (hreg.1 j).2.2.1,
       eventually_b_tendsto_ne_zero ((hj.sub tendsto_const_nhds).add tendsto_const_nhds)
         (hreg.1 j).2.2.2.1,
       eventually_b_tendsto_ne_zero ((hj.sub tendsto_const_nhds).add tendsto_const_nhds)
         (hreg.1 j).2.2.2.2] with z h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  have hev_2 : ∀ᶠ z in reAtTop, ∀ (j : Fin M) (i : Fin (N + 1)),
      b (u z j - (Fin.snoc t z : Fin (N + 1) → ℂ) i) ≠ 0 ∧
      b (-u z j - (Fin.snoc t z : Fin (N + 1) → ℂ) i + η) ≠ 0 := by
    refine Filter.eventually_all.mpr fun j ↦ ?_
    have hj := (tendsto_pi_nhds.mp hu) j
    have hcast : ∀ᶠ z in reAtTop, ∀ i : Fin N,
        b (u z j - t i) ≠ 0 ∧ b (-u z j - t i + η) ≠ 0 :=
      Filter.eventually_all.mpr fun i ↦
        (eventually_b_tendsto_ne_zero (hj.sub tendsto_const_nhds) (hreg.2.1 j i).1).and
          (eventually_b_tendsto_ne_zero ((hj.neg.sub tendsto_const_nhds).add tendsto_const_nhds)
            (hreg.2.1 j i).2)
    have hlast1 : ∀ᶠ z in reAtTop, b (u z j - z) ≠ 0 := by
      refine (eventually_b_linear_add_tendsto_ne_zero (-1) (by norm_num) hj).mono fun z hz ↦ ?_
      simpa only [show (-1 : ℝ) * z + u z j = u z j - z by push_cast; ring] using hz
    have hlast2 : ∀ᶠ z in reAtTop, b (-u z j - z + η) ≠ 0 := by
      refine (eventually_b_linear_add_tendsto_ne_zero (-1) (by norm_num)
        (hj.neg.add (tendsto_const_nhds (x := η)))).mono fun z hz ↦ ?_
      simpa only [show (-1 : ℝ) * z + (-u z j + η) = -u z j - z + η by
        push_cast; ring] using hz
    filter_upwards [hcast, hlast1, hlast2] with z hc hl1 hl2 i
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · simpa [Fin.snoc_last] using ⟨hl1, hl2⟩
    · simpa [Fin.snoc_castSucc] using hc i'
  have hev_3 : ∀ᶠ z in reAtTop, ∀ i j : Fin M, i ≠ j →
      b (u z i - u z j) ≠ 0 ∧ b (u z i + u z j) ≠ 0 ∧
      b (u z i - u z j + η) ≠ 0 ∧ b (u z i - u z j - η) ≠ 0 ∧
      b (u z i + u z j - η) ≠ 0 := by
    refine Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦ ?_
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ hne ↦ (hne hij).elim
    · have hi := (tendsto_pi_nhds.mp hu) i
      have hj := (tendsto_pi_nhds.mp hu) j
      have hreg_ij := hreg.2.2 i j hij
      filter_upwards
        [eventually_b_tendsto_ne_zero (hi.sub hj) hreg_ij.1,
         eventually_b_tendsto_ne_zero (hi.add hj) hreg_ij.2.1,
         eventually_b_tendsto_ne_zero ((hi.sub hj).add tendsto_const_nhds) hreg_ij.2.2.1,
         eventually_b_tendsto_ne_zero ((hi.sub hj).sub tendsto_const_nhds) hreg_ij.2.2.2.1,
         eventually_b_tendsto_ne_zero ((hi.add hj).sub tendsto_const_nhds) hreg_ij.2.2.2.2]
        with z z1 z2 z3 z4 z5 _
      exact ⟨z1, z2, z3, z4, z5⟩
  filter_upwards [hev_1, hev_2, hev_3] with z r1 r2 r3
  exact ⟨r1, r2, r3⟩

private lemma eventually_isInvertible_inr_fderiv {E₁ E₂ F : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Φ : E₁ × E₂ → F} {x₀ : E₁} {y₀ : E₂}
    (hΦ : ContDiffAt ℂ 1 Φ (x₀, y₀))
    (hinv : (fderiv ℂ Φ (x₀, y₀) ∘L ContinuousLinearMap.inr ℂ E₁ E₂).IsInvertible) :
    ∀ᶠ p in nhds (x₀, y₀),
      DifferentiableAt ℂ Φ p ∧
        (fderiv ℂ (fun y ↦ Φ (p.1, y)) p.2).IsInvertible := by
  have hev_cd : ∀ᶠ p in nhds (x₀, y₀), ContDiffAt ℂ 1 Φ p :=
    hΦ.eventually (by simp : (1 : ℕ∞ω) ≠ ∞)
  have hcont : ContinuousAt (fun p ↦ fderiv ℂ Φ p ∘L ContinuousLinearMap.inr ℂ E₁ E₂)
      (x₀, y₀) :=
    (hΦ.continuousAt_fderiv one_ne_zero).clm_comp continuousAt_const
  have hev_inv : ∀ᶠ p in nhds (x₀, y₀),
      (fderiv ℂ Φ p ∘L ContinuousLinearMap.inr ℂ E₁ E₂).IsInvertible :=
    hcont.eventually hinv.eventually_nhds
  filter_upwards [hev_cd, hev_inv] with p hp_cd hp_inv
  have hp_diff : DifferentiableAt ℂ Φ p := hp_cd.differentiableAt_one
  have hcomp : fderiv ℂ (fun y ↦ Φ (p.1, y)) p.2 =
      fderiv ℂ Φ p ∘L ContinuousLinearMap.inr ℂ E₁ E₂ :=
    (hp_diff.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)).fderiv
  exact ⟨hp_diff, hcomp ▸ hp_inv⟩

private noncomputable def snocLE (M : ℕ) : ((Fin M → ℂ) × ℂ) ≃ₗ[ℂ] (Fin (M + 1) → ℂ) where
  toFun p := Fin.snoc p.1 p.2
  map_add' p q := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  map_smul' a p := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  invFun v := (Fin.init v, v (Fin.last M))
  left_inv p := by
    ext i
    · simp
    · simp
  right_inv v := Fin.snoc_init_self v

private noncomputable def snocCLE (M : ℕ) : ((Fin M → ℂ) × ℂ) ≃L[ℂ] (Fin (M + 1) → ℂ) where
  toLinearEquiv := snocLE M
  continuous_toFun := by
    refine continuous_pi fun i ↦ ?_
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa [snocLE, Fin.snoc_last] using continuous_snd
    · simpa [snocLE, Fin.snoc_castSucc, Function.comp_def] using
        (continuous_apply j).comp continuous_fst
  continuous_invFun :=
    (continuous_pi fun j : Fin M ↦ continuous_apply (Fin.castSucc j)).prodMk
      (continuous_apply (Fin.last M))

private lemma snocCLE_symm_apply {M : ℕ} (v : Fin (M + 1) → ℂ) :
    (snocCLE M).symm v = (Fin.init v, v (Fin.last M)) := rfl

/-! ### Zero-Divergence Exact Bethe Root Persistence -/

/-- **Zero-Divergence Finite-$t$ Exact Bethe Root Persistence**:
Given a regular exact $M$-rapidity Bethe root $u_0$ on `t : Fin N → ℂ` with invertible
Jacobian `fderiv ℂ (exactBetheResidual η ξ_plus ξ_minus t) u₀`, there exists a curve
`v_curve : ℂ → Fin M → ℂ` converging to `u₀` along `reAtTop` such that for all sufficiently
large $\mathrm{Re}(t_{N+1})$, `v_curve t_last` is a regular exact Bethe root on
`Fin.snoc t t_last` with invertible Jacobian. -/
theorem exactBethe_zeroDiv_persist (η ξ_plus ξ_minus : ℂ) {N M : ℕ}
    (t : Fin N → ℂ) (u₀ : Fin M → ℂ)
    (hroot : IsExactBetheRoot η ξ_plus ξ_minus t u₀)
    (hreg : ExactBetheRegular η ξ_plus ξ_minus t u₀)
    (hinv : (fderiv ℂ (exactBetheResidual η ξ_plus ξ_minus t) u₀).IsInvertible) :
    ∃ v_curve : ℂ → Fin M → ℂ,
      Tendsto v_curve reAtTop (nhds u₀) ∧
      ∀ᶠ t_last : ℂ in reAtTop,
        IsExactBetheRoot η ξ_plus ξ_minus (Fin.snoc t t_last) (v_curve t_last) ∧
        ExactBetheRegular η ξ_plus ξ_minus (Fin.snoc t t_last) (v_curve t_last) ∧
        (fderiv ℂ (exactBetheResidual η ξ_plus ξ_minus (Fin.snoc t t_last))
          (v_curve t_last)).IsInvertible := by
  let H : ℂ × (Fin M → ℂ) → (Fin M → ℂ) := fun p m ↦
    exactBetheLHS η ξ_plus ξ_minus t p.2 m *
        (bRatioAdd (-p.2 m - η) (-p.2 m) p.1 * bRatioAdd (p.2 m) (p.2 m - η) p.1) -
      betheRHS η p.2 m
  have hH_zero : ∀ u : Fin M → ℂ, H (0, u) = exactBetheResidual η ξ_plus ξ_minus t u := by
    intro u
    ext m
    simp only [H, exactBetheResidual, bRatioAdd_zero, ← Complex.exp_add]
    have hz : (-u m - η - -u m) + (u m - (u m - η)) = 0 := by ring
    rw [hz, Complex.exp_zero, mul_one]
  have hH_snoc : ∀ (t_last : ℂ) (u : Fin M → ℂ),
      H (Complex.exp (-2 * t_last), u) =
        exactBetheResidual η ξ_plus ξ_minus (Fin.snoc t t_last) u := by
    intro t_last u
    ext m
    simp only [H, exactBetheResidual, exactBetheLHS_def, Fin.prod_univ_castSucc,
      Fin.snoc_castSucc, Fin.snoc_last, exactSiteFactor_eq_bRatioAdd]
    ring
  have hH_pt : H (0, u₀) = 0 := by
    rw [hH_zero, exactBetheResidual_eq_zero_iff]
    exact hroot
  have hH_cd : ContDiffAt ℂ 1 H (0, u₀) := by
    refine contDiffAt_pi.mpr fun m ↦ ?_
    have hε : ContDiffAt ℂ 1 (fun p : ℂ × (Fin M → ℂ) ↦ p.1) (0, u₀) := contDiffAt_fst
    have hum : ContDiffAt ℂ 1 (fun p : ℂ × (Fin M → ℂ) ↦ p.2 m) (0, u₀) :=
      (contDiffAt_pi.mp contDiffAt_snd) m
    have hlhs : ContDiffAt ℂ 1 (fun p : ℂ × (Fin M → ℂ) ↦
        exactBetheLHS η ξ_plus ξ_minus t p.2 m) (0, u₀) := by
      simp_rw [exactBetheLHS_def]
      refine (contDiffAt_boundaryFactor hum (hreg.1 m).2.2.2.1 (hreg.1 m).2.2.2.2).mul ?_
      refine contDiffAt_prod Finset.univ _ (0, u₀) 1 fun i _ ↦ ?_
      exact contDiffAt_exactSiteFactor hum (hreg.2.1 m i).1 (hreg.2.1 m i).2
    have hrhs : ContDiffAt ℂ 1 (fun p : ℂ × (Fin M → ℂ) ↦ betheRHS η p.2 m) (0, u₀) := by
      simp_rw [betheRHS_def]
      refine contDiffAt_prod (Finset.univ.erase m) _ (0, u₀) 1 fun k hk ↦ ?_
      have hk_ne : m ≠ k := (Finset.ne_of_mem_erase hk).symm
      have hreg_mk := hreg.2.2 m k hk_ne
      exact contDiffAt_rapidityFactor hum ((contDiffAt_pi.mp contDiffAt_snd) k)
        hreg_mk.2.2.2.1 hreg_mk.2.2.2.2
    have hbr1 := contDiffAt_bRatioAdd_zero
      (hum.neg.sub (contDiffAt_const (c := η))) hum.neg hε rfl
    have hbr2 := contDiffAt_bRatioAdd_zero hum (hum.sub (contDiffAt_const (c := η))) hε rfl
    exact (hlhs.mul (hbr1.mul hbr2)).sub hrhs
  have hH_inv : (fderiv ℂ H (0, u₀) ∘L ContinuousLinearMap.inr ℂ ℂ (Fin M → ℂ)).IsInvertible := by
    have hfd : fderiv ℂ H (0, u₀) ∘L ContinuousLinearMap.inr ℂ ℂ (Fin M → ℂ) =
        fderiv ℂ (exactBetheResidual η ξ_plus ξ_minus t) u₀ := by
      have hc := (hH_cd.differentiableAt_one.hasFDerivAt.comp u₀
        (hasFDerivAt_prodMk_right (0 : ℂ) u₀)).fderiv
      have heq : H ∘ Prod.mk (0 : ℂ) = exactBetheResidual η ξ_plus ξ_minus t :=
        funext hH_zero
      rw [← hc, heq]
    rwa [hfd]
  let ψ : ℂ → Fin M → ℂ := hH_cd.implicitFunction one_ne_zero hH_inv
  have hψ_self : ψ 0 = u₀ := hH_cd.implicitFunction_apply_self one_ne_zero hH_inv
  have hψ_cont : ContinuousAt ψ 0 :=
    (hH_cd.contDiffAt_implicitFunction one_ne_zero hH_inv).continuousAt
  have hψ_eq : ∀ᶠ ε in nhds (0 : ℂ), H (ε, ψ ε) = 0 := by
    filter_upwards [hH_cd.eventually_apply_implicitFunction one_ne_zero hH_inv] with ε hε
    rwa [hH_pt] at hε
  have h_inv_nhds := eventually_isInvertible_inr_fderiv hH_cd hH_inv
  have hpair_tendsto : Tendsto (fun ε : ℂ ↦ (ε, ψ ε)) (nhds (0 : ℂ)) (nhds (0, u₀)) := by
    have h := continuousAt_id.prodMk (by simpa only [hψ_self] using hψ_cont)
    simpa only [id_eq, hψ_self] using h.tendsto
  have h_inv_ε : ∀ᶠ ε in nhds (0 : ℂ),
      (fderiv ℂ (fun u ↦ H (ε, u)) (ψ ε)).IsInvertible := by
    filter_upwards [hpair_tendsto.eventually h_inv_nhds] with ε hε
    exact hε.2
  let v_curve : ℂ → Fin M → ℂ := fun t_last ↦ ψ (Complex.exp (-2 * t_last))
  have hv_tendsto : Tendsto v_curve reAtTop (nhds u₀) := by
    have hψ_t : Tendsto ψ (nhds (0 : ℂ)) (nhds u₀) := by
      simpa only [hψ_self] using hψ_cont.tendsto
    exact hψ_t.comp tendsto_exp_neg_two_reAtTop'
  refine ⟨v_curve, hv_tendsto, ?_⟩
  have hev_root : ∀ᶠ t_last in reAtTop,
      IsExactBetheRoot η ξ_plus ξ_minus (Fin.snoc t t_last) (v_curve t_last) := by
    filter_upwards [tendsto_exp_neg_two_reAtTop'.eventually hψ_eq] with t_last ht
    rw [← exactBetheResidual_eq_zero_iff, ← hH_snoc]
    exact ht
  have hev_inv : ∀ᶠ t_last in reAtTop,
      (fderiv ℂ (exactBetheResidual η ξ_plus ξ_minus (Fin.snoc t t_last))
        (v_curve t_last)).IsInvertible := by
    filter_upwards [tendsto_exp_neg_two_reAtTop'.eventually h_inv_ε] with t_last ht
    have heq : (fun u ↦ H (Complex.exp (-2 * t_last), u)) =
        exactBetheResidual η ξ_plus ξ_minus (Fin.snoc t t_last) :=
      funext (hH_snoc t_last)
    rwa [heq] at ht
  have hev_reg := eventually_exactBetheRegular_finite η ξ_plus ξ_minus t v_curve u₀
    hv_tendsto hreg
  filter_upwards [hev_root, hev_reg, hev_inv] with z hr hrg hi
  exact ⟨hr, hrg, hi⟩

/-! ### Single-Divergence Exact Bethe Root Persistence -/

private lemma hasDerivAt_b_shift_ratio (η c₀ : ℂ) (hc₀ : b c₀ ≠ 0) :
    HasDerivAt (fun c : ℂ ↦ b (c + η) / b c) (-b η / b c₀ ^ 2) c₀ := by
  have hnum : HasDerivAt (fun c : ℂ ↦ b (c + η)) (Complex.cosh (c₀ + η)) c₀ := by
    have heq : (fun c : ℂ ↦ b (c + η)) =
        fun c : ℂ ↦ Complex.sinh c * Complex.cosh η + Complex.cosh c * Complex.sinh η :=
      funext fun c ↦ Complex.sinh_add c η
    rw [heq, Complex.cosh_add]
    exact ((Complex.hasDerivAt_sinh c₀).mul_const (Complex.cosh η)).add
      ((Complex.hasDerivAt_cosh c₀).mul_const (Complex.sinh η))
  have hden : HasDerivAt (fun c : ℂ ↦ b c) (Complex.cosh c₀) c₀ := by
    simp only [b_def]
    exact Complex.hasDerivAt_sinh c₀
  have hq := hnum.div hden hc₀
  have hid : Complex.cosh (c₀ + η) * b c₀ - b (c₀ + η) * Complex.cosh c₀ = -b η := by
    have hsub := Complex.sinh_sub c₀ (c₀ + η)
    have heq : c₀ - (c₀ + η) = -η := by ring
    rw [heq, Complex.sinh_neg, mul_comm (Complex.sinh c₀),
      mul_comm (Complex.cosh c₀)] at hsub
    simp only [b_def]
    exact hsub.symm
  rw [hid] at hq
  exact hq

private lemma isInvertible_smulRight_one {d : ℂ} (hd : d ≠ 0) :
    (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) d).IsInvertible := by
  refine ContinuousLinearMap.IsInvertible.of_inverse
    (g := ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) d⁻¹) ?_ ?_
  · apply ContinuousLinearMap.ext; intro x
    simp [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hd]
  · apply ContinuousLinearMap.ext; intro x
    simp [smul_eq_mul, mul_assoc, mul_inv_cancel₀ hd]

private lemma isInvertible_prodMap {E₁ E₂ F₁ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
    {f₁ : E₁ →L[ℂ] F₁} {f₂ : E₂ →L[ℂ] F₂}
    (h₁ : f₁.IsInvertible) (h₂ : f₂.IsInvertible) :
    (f₁.prodMap f₂).IsInvertible := by
  rcases h₁ with ⟨e₁, he₁⟩
  rcases h₂ with ⟨e₂, he₂⟩
  rw [← he₁, ← he₂, ← ContinuousLinearEquiv.coe_prodCongr]
  exact ContinuousLinearMap.isInvertible_equiv

private lemma eventually_exactBetheRegular_snoc_div (η ξ_plus ξ_minus : ℂ) {N M : ℕ}
    (t : Fin N → ℂ) (u : ℂ → Fin M → ℂ) (u₀ : Fin M → ℂ) (hu : Tendsto u reAtTop (nhds u₀))
    (c : ℂ → ℂ) (c₀ : ℂ) (hc : Tendsto c reAtTop (nhds c₀)) (hc₀ : b c₀ ≠ 0)
    (hreg : ExactBetheRegular η ξ_plus ξ_minus t u₀) :
    ∀ᶠ t_last : ℂ in reAtTop,
      ExactBetheRegular η ξ_plus ξ_minus (Fin.snoc t t_last)
        (Fin.snoc (u t_last) (t_last + c t_last)) := by
  have hev_fin := eventually_exactBetheRegular_finite η ξ_plus ξ_minus t u u₀ hu hreg
  have h2v : ∀ᶠ z in reAtTop, b (2 * (z + c z)) ≠ 0 := by
    refine (eventually_b_linear_add_tendsto_ne_zero 2 (by norm_num)
      ((tendsto_const_nhds (x := (2 : ℂ))).mul hc)).mono fun z hz ↦ ?_
    simpa only [show (2 : ℝ) * z + 2 * c z = 2 * (z + c z) by push_cast; ring] using hz
  have h2vm : ∀ᶠ z in reAtTop, b (2 * (z + c z) - η) ≠ 0 := by
    refine (eventually_b_linear_add_tendsto_ne_zero 2 (by norm_num)
      (((tendsto_const_nhds (x := (2 : ℂ))).mul hc).sub
        (tendsto_const_nhds (x := η)))).mono fun z hz ↦ ?_
    simpa only [show (2 : ℝ) * z + (2 * c z - η) = 2 * (z + c z) - η by
      push_cast; ring] using hz
  have h2vp : ∀ᶠ z in reAtTop, b (2 * (z + c z) + η) ≠ 0 := by
    refine (eventually_b_linear_add_tendsto_ne_zero 2 (by norm_num)
      (((tendsto_const_nhds (x := (2 : ℂ))).mul hc).add
        (tendsto_const_nhds (x := η)))).mono fun z hz ↦ ?_
    simpa only [show (2 : ℝ) * z + (2 * c z + η) = 2 * (z + c z) + η by
      push_cast; ring] using hz
  have hξp : ∀ᶠ z in reAtTop, b (z + c z - ξ_plus + η / 2) ≠ 0 := by
    refine (eventually_b_linear_add_tendsto_ne_zero 1 (by norm_num)
      ((hc.sub (tendsto_const_nhds (x := ξ_plus))).add
        (tendsto_const_nhds (x := η / 2)))).mono fun z hz ↦ ?_
    simpa only [show (1 : ℝ) * z + (c z - ξ_plus + η / 2) = z + c z - ξ_plus + η / 2 by
      push_cast; ring] using hz
  have hξm : ∀ᶠ z in reAtTop, b (z + c z - ξ_minus + η / 2) ≠ 0 := by
    refine (eventually_b_linear_add_tendsto_ne_zero 1 (by norm_num)
      ((hc.sub (tendsto_const_nhds (x := ξ_minus))).add
        (tendsto_const_nhds (x := η / 2)))).mono fun z hz ↦ ?_
    simpa only [show (1 : ℝ) * z + (c z - ξ_minus + η / 2) = z + c z - ξ_minus + η / 2 by
      push_cast; ring] using hz
  have hc_ne : ∀ᶠ z in reAtTop, b (c z) ≠ 0 := eventually_b_tendsto_ne_zero hc hc₀
  have hlast_tlast2 : ∀ᶠ z in reAtTop, b (-(z + c z) - z + η) ≠ 0 := by
    refine (eventually_b_linear_add_tendsto_ne_zero (-2) (by norm_num)
      (hc.neg.add (tendsto_const_nhds (x := η)))).mono fun z hz ↦ ?_
    simpa only [show (-2 : ℝ) * z + (-c z + η) = -(z + c z) - z + η by
      push_cast; ring] using hz
  have hdiv_cast_site : ∀ᶠ z in reAtTop, ∀ i : Fin N,
      b (z + c z - t i) ≠ 0 ∧ b (-(z + c z) - t i + η) ≠ 0 := by
    refine Filter.eventually_all.mpr fun i ↦ ?_
    have ha : ∀ᶠ z in reAtTop, b (z + c z - t i) ≠ 0 := by
      refine (eventually_b_linear_add_tendsto_ne_zero 1 (by norm_num)
        (hc.sub (tendsto_const_nhds (x := t i)))).mono fun z hz ↦ ?_
      simpa only [show (1 : ℝ) * z + (c z - t i) = z + c z - t i by push_cast; ring] using hz
    have hb : ∀ᶠ z in reAtTop, b (-(z + c z) - t i + η) ≠ 0 := by
      refine (eventually_b_linear_add_tendsto_ne_zero (-1) (by norm_num)
        ((hc.neg.sub (tendsto_const_nhds (x := t i))).add
          (tendsto_const_nhds (x := η)))).mono fun z hz ↦ ?_
      simpa only [show (-1 : ℝ) * z + (-c z - t i + η) = -(z + c z) - t i + η by
        push_cast; ring] using hz
    exact ha.and hb
  have hcross_vv : ∀ᶠ z in reAtTop, ∀ i : Fin M,
      (b (u z i - (z + c z)) ≠ 0 ∧ b (u z i + (z + c z)) ≠ 0 ∧
       b (u z i - (z + c z) + η) ≠ 0 ∧ b (u z i - (z + c z) - η) ≠ 0 ∧
       b (u z i + (z + c z) - η) ≠ 0) ∧
      (b ((z + c z) - u z i) ≠ 0 ∧ b ((z + c z) + u z i) ≠ 0 ∧
       b ((z + c z) - u z i + η) ≠ 0 ∧ b ((z + c z) - u z i - η) ≠ 0 ∧
       b ((z + c z) + u z i - η) ≠ 0) := by
    refine Filter.eventually_all.mpr fun i ↦ ?_
    have hi := (tendsto_pi_nhds.mp hu) i
    have h1 := (eventually_b_linear_add_tendsto_ne_zero (-1) (by norm_num) (hi.sub hc)).mono
      fun z hz ↦ by
        simpa only [show (-1 : ℝ) * z + (u z i - c z) = u z i - (z + c z) by
          push_cast; ring] using hz
    have h2 := (eventually_b_linear_add_tendsto_ne_zero 1 (by norm_num) (hi.add hc)).mono
      fun z hz ↦ by
        simpa only [show (1 : ℝ) * z + (u z i + c z) = u z i + (z + c z) by
          push_cast; ring] using hz
    have h3 := (eventually_b_linear_add_tendsto_ne_zero (-1) (by norm_num)
      ((hi.sub hc).add (tendsto_const_nhds (x := η)))).mono fun z hz ↦ by
        simpa only [show (-1 : ℝ) * z + (u z i - c z + η) = u z i - (z + c z) + η by
          push_cast; ring] using hz
    have h4 := (eventually_b_linear_add_tendsto_ne_zero (-1) (by norm_num)
      ((hi.sub hc).sub (tendsto_const_nhds (x := η)))).mono fun z hz ↦ by
        simpa only [show (-1 : ℝ) * z + (u z i - c z - η) = u z i - (z + c z) - η by
          push_cast; ring] using hz
    have h5 := (eventually_b_linear_add_tendsto_ne_zero 1 (by norm_num)
      ((hi.add hc).sub (tendsto_const_nhds (x := η)))).mono fun z hz ↦ by
        simpa only [show (1 : ℝ) * z + (u z i + c z - η) = u z i + (z + c z) - η by
          push_cast; ring] using hz
    have k1 := (eventually_b_linear_add_tendsto_ne_zero 1 (by norm_num) (hc.sub hi)).mono
      fun z hz ↦ by
        simpa only [show (1 : ℝ) * z + (c z - u z i) = (z + c z) - u z i by
          push_cast; ring] using hz
    have k2 := (eventually_b_linear_add_tendsto_ne_zero 1 (by norm_num) (hc.add hi)).mono
      fun z hz ↦ by
        simpa only [show (1 : ℝ) * z + (c z + u z i) = (z + c z) + u z i by
          push_cast; ring] using hz
    have k3 := (eventually_b_linear_add_tendsto_ne_zero 1 (by norm_num)
      ((hc.sub hi).add (tendsto_const_nhds (x := η)))).mono fun z hz ↦ by
        simpa only [show (1 : ℝ) * z + (c z - u z i + η) = (z + c z) - u z i + η by
          push_cast; ring] using hz
    have k4 := (eventually_b_linear_add_tendsto_ne_zero 1 (by norm_num)
      ((hc.sub hi).sub (tendsto_const_nhds (x := η)))).mono fun z hz ↦ by
        simpa only [show (1 : ℝ) * z + (c z - u z i - η) = (z + c z) - u z i - η by
          push_cast; ring] using hz
    have k5 := (eventually_b_linear_add_tendsto_ne_zero 1 (by norm_num)
      ((hc.add hi).sub (tendsto_const_nhds (x := η)))).mono fun z hz ↦ by
        simpa only [show (1 : ℝ) * z + (c z + u z i - η) = (z + c z) + u z i - η by
          push_cast; ring] using hz
    filter_upwards [h1, h2, h3, h4, h5, k1, k2, k3, k4, k5] with z a1 a2 a3 a4 a5 b1 b2 b3 b4 b5
    exact ⟨⟨a1, a2, a3, a4, a5⟩, ⟨b1, b2, b3, b4, b5⟩⟩
  filter_upwards [hev_fin, h2v, h2vm, h2vp, hξp, hξm, hc_ne, hlast_tlast2, hdiv_cast_site,
    hcross_vv] with z hf h2v' h2vm' h2vp' hξp' hξm' hcn hlt2 hdcs hcvv
  refine ⟨?_, ?_, ?_⟩
  · refine Fin.lastCases ?_ (fun j ↦ ?_)
    · simpa [Fin.snoc_last] using ⟨h2v', h2vm', h2vp', hξp', hξm'⟩
    · simpa [Fin.snoc_castSucc] using hf.1 j
  · refine Fin.lastCases (fun i ↦ ?_) (fun j i ↦ ?_)
    · refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · simp only [Fin.snoc_last]
        refine ⟨by simpa using hcn, ?_⟩
        rw [show -(z + c z) - z + η = -(z + c z) - z + η by rfl]
        exact hlt2
      · simpa [Fin.snoc_last, Fin.snoc_castSucc] using hdcs i'
    · simpa [Fin.snoc_castSucc] using hf.2.1 j i
  · intro i j hij
    refine Fin.lastCases (fun j' hij' ↦ ?_) (fun i' j' hij' ↦ ?_) i j hij
    · refine Fin.lastCases (fun h ↦ (h rfl).elim) (fun b _ ↦ ?_) j' hij'
      simpa [Fin.snoc_last, Fin.snoc_castSucc] using (hcvv b).2
    · refine Fin.lastCases (fun _ ↦ ?_) (fun b hne ↦ ?_) j' hij'
      · simpa [Fin.snoc_last, Fin.snoc_castSucc] using (hcvv i').1
      · have hij0 : i' ≠ b := fun heq ↦ hne (congrArg Fin.castSucc heq)
        simpa [Fin.snoc_castSucc] using hf.2.2 i' b hij0

/-- **Single-Divergence Finite-$t$ Exact Bethe Root Persistence**:
Given a regular exact $M$-rapidity Bethe root $u_0$ on `t : Fin N → ℂ` with invertible
Jacobian `fderiv ℂ (exactBetheResidual η ξ_plus ξ_minus t) u₀`, $b(\eta) \neq 0$, and an
asymptotic shift root $c_0$ ($b(c_0) \neq 0$) solving the limiting $w_M$ equation, there exist
curves `u_curve : ℂ → Fin M → ℂ` (`u_curve t_last → u₀`) and `c_curve : ℂ → ℂ`
(`c_curve t_last → c₀`) along `reAtTop` such that for all sufficiently large
$\mathrm{Re}(t_{N+1})$, `Fin.snoc (u_curve t_last) (t_last + c_curve t_last)` is a regular
exact $(M+1)$-rapidity Bethe root on `Fin.snoc t t_last` with invertible Jacobian. -/
theorem exactBethe_singleDiv_persist (η ξ_plus ξ_minus : ℂ) (hη : b η ≠ 0) {N M : ℕ}
    (t : Fin N → ℂ) (u₀ : Fin M → ℂ)
    (hroot : IsExactBetheRoot η ξ_plus ξ_minus t u₀)
    (hreg : ExactBetheRegular η ξ_plus ξ_minus t u₀)
    (hinv : (fderiv ℂ (exactBetheResidual η ξ_plus ξ_minus t) u₀).IsInvertible)
    (c₀ : ℂ) (hc₀ : b c₀ ≠ 0)
    (hlim : Complex.exp (2 * ξ_plus + 2 * ξ_minus + (2 * (N : ℂ) - 1) * η) *
        (b (c₀ + η) / b c₀) = Complex.exp (4 * (M : ℂ) * η)) :
    ∃ (u_curve : ℂ → Fin M → ℂ) (c_curve : ℂ → ℂ),
      Tendsto u_curve reAtTop (nhds u₀) ∧
      Tendsto c_curve reAtTop (nhds c₀) ∧
      ∀ᶠ t_last : ℂ in reAtTop,
        let v_new := Fin.snoc (u_curve t_last) (t_last + c_curve t_last)
        IsExactBetheRoot η ξ_plus ξ_minus (Fin.snoc t t_last) v_new ∧
        ExactBetheRegular η ξ_plus ξ_minus (Fin.snoc t t_last) v_new ∧
        (fderiv ℂ (exactBetheResidual η ξ_plus ξ_minus (Fin.snoc t t_last))
          v_new).IsInvertible := by
  let C_pref : ℂ := Complex.exp (2 * ξ_plus + 2 * ξ_minus + (2 * (N : ℂ) - 1) * η)
  let g : ℂ → ℂ := fun c ↦ C_pref * (b (c + η) / b c) - Complex.exp (4 * (M : ℂ) * η)
  let G : ℂ × ((Fin M → ℂ) × ℂ) → (Fin M → ℂ) × ℂ := fun p ↦
    let ε := p.1
    let u := p.2.1
    let c := p.2.2
    (fun m ↦
      exactBetheLHS η ξ_plus ξ_minus t u m *
          (bRatioAdd (-u m - η) (-u m) ε * bRatioAdd (u m) (u m - η) ε) -
        betheRHS η u m *
          (bRatioAdd (c - u m - η) (c - u m + η) ε * bRatioAdd (c + u m + η) (c + u m - η) ε),
     (bRatioAdd (c + ξ_plus - η / 2) (c - ξ_plus + η / 2) ε *
          bRatioAdd (c + ξ_minus - η / 2) (c - ξ_minus + η / 2) ε) *
        (∏ i : Fin N,
          bRatioAdd (c - t i + η) (c - t i) ε * bRatioAdd (c + t i) (c + t i - η) ε) *
        ((b (c + η) / b c) * bRatioAdd c (c - η) (ε ^ 2)) -
      ∏ k : Fin M,
        bRatioAdd (c - u k + η) (c - u k - η) ε * bRatioAdd (c + u k + η) (c + u k - η) ε)
  have hG_zero : ∀ p : (Fin M → ℂ) × ℂ,
      G (0, p) = (exactBetheResidual η ξ_plus ξ_minus t p.1, g p.2) := by
    intro p
    refine Prod.ext ?_ ?_
    · ext m
      simp only [G, exactBetheResidual, bRatioAdd_zero, ← Complex.exp_add]
      have hz1 : (-p.1 m - η - -p.1 m) + (p.1 m - (p.1 m - η)) = 0 := by ring
      have hz2 : (p.2 - p.1 m - η - (p.2 - p.1 m + η)) +
          (p.2 + p.1 m + η - (p.2 + p.1 m - η)) = 0 := by ring
      rw [hz1, hz2, Complex.exp_zero, mul_one, mul_one]
    · simp only [G, g, bRatioAdd_zero, zero_pow (by norm_num : 2 ≠ 0)]
      have hprod1 : (∏ i : Fin N,
          Complex.exp (p.2 - t i + η - (p.2 - t i)) * Complex.exp (p.2 + t i - (p.2 + t i - η))) =
          Complex.exp (2 * (N : ℂ) * η) := by
        have hconst : ∀ i : Fin N,
            Complex.exp (p.2 - t i + η - (p.2 - t i)) *
              Complex.exp (p.2 + t i - (p.2 + t i - η)) = Complex.exp (2 * η) := by
          intro i; rw [← Complex.exp_add]; congr 1; ring
        simp_rw [hconst, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← Complex.exp_nat_mul]
        congr 1; ring
      have hprod2 : (∏ k : Fin M,
          Complex.exp (p.2 - p.1 k + η - (p.2 - p.1 k - η)) *
            Complex.exp (p.2 + p.1 k + η - (p.2 + p.1 k - η))) =
          Complex.exp (4 * (M : ℂ) * η) := by
        have hconst : ∀ k : Fin M,
            Complex.exp (p.2 - p.1 k + η - (p.2 - p.1 k - η)) *
              Complex.exp (p.2 + p.1 k + η - (p.2 + p.1 k - η)) = Complex.exp (4 * η) := by
          intro k; rw [← Complex.exp_add]; congr 1; ring
        simp_rw [hconst, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← Complex.exp_nat_mul]
        congr 1; ring
      rw [hprod1, hprod2]
      have hpref : Complex.exp (p.2 + ξ_plus - η / 2 - (p.2 - ξ_plus + η / 2)) *
          Complex.exp (p.2 + ξ_minus - η / 2 - (p.2 - ξ_minus + η / 2)) *
          Complex.exp (2 * (N : ℂ) * η) *
          (b (p.2 + η) / b p.2 * Complex.exp (p.2 - (p.2 - η))) =
          C_pref * (b (p.2 + η) / b p.2) := by
        have hce : Complex.exp (p.2 + ξ_plus - η / 2 - (p.2 - ξ_plus + η / 2)) *
            Complex.exp (p.2 + ξ_minus - η / 2 - (p.2 - ξ_minus + η / 2)) *
            Complex.exp (2 * (N : ℂ) * η) * Complex.exp (p.2 - (p.2 - η)) = C_pref := by
          simp only [C_pref, ← Complex.exp_add]
          congr 1; ring
        rw [← hce]
        ring
      rw [hpref]
  have hG_snoc : ∀ (t_last : ℂ) (u : Fin M → ℂ) (c : ℂ),
      G (Complex.exp (-2 * t_last), (u, c)) =
        (snocCLE M).symm (exactBetheResidual η ξ_plus ξ_minus (Fin.snoc t t_last)
          (Fin.snoc u (t_last + c))) := by
    intro t_last u c
    refine Prod.ext ?_ ?_
    · ext m
      change (G (Complex.exp (-2 * t_last), (u, c))).1 m =
        exactBetheResidual η ξ_plus ξ_minus (Fin.snoc t t_last)
          (Fin.snoc u (t_last + c)) m.castSucc
      simp only [G, exactBetheResidual, exactBetheLHS_def, betheRHS_def,
        Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, prod_erase_castSucc]
      rw [exactSiteFactor_eq_bRatioAdd, rapidityFactor_right_eq_bRatioAdd]
      ring
    · change (G (Complex.exp (-2 * t_last), (u, c))).2 =
        exactBetheResidual η ξ_plus ξ_minus (Fin.snoc t t_last)
          (Fin.snoc u (t_last + c)) (Fin.last M)
      simp only [G, exactBetheResidual, exactBetheLHS_def, betheRHS_def,
        Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, prod_erase_last]
      rw [boundaryFactor_eq_bRatioAdd, exactSiteFactor_diag_eq_bRatioAdd]
      have hsites : (∏ i : Fin N, exactSiteFactor η (t_last + c) (t i)) =
          ∏ i : Fin N,
            bRatioAdd (c - t i + η) (c - t i) (Complex.exp (-2 * t_last)) *
              bRatioAdd (c + t i) (c + t i - η) (Complex.exp (-2 * t_last)) :=
        Finset.prod_congr rfl fun i _ ↦ exactSiteFactor_diverging_eq_bRatioAdd η t_last c (t i)
      have hrhs : (∏ k : Fin M, rapidityFactor η (t_last + c) (u k)) =
          ∏ k : Fin M,
            bRatioAdd (c - u k + η) (c - u k - η) (Complex.exp (-2 * t_last)) *
              bRatioAdd (c + u k + η) (c + u k - η) (Complex.exp (-2 * t_last)) :=
        Finset.prod_congr rfl fun k _ ↦ rapidityFactor_left_eq_bRatioAdd η t_last c (u k)
      rw [hsites, hrhs]
      ring
  have hG_pt : G (0, (u₀, c₀)) = (0, 0) := by
    rw [hG_zero]
    refine Prod.ext ((exactBetheResidual_eq_zero_iff η ξ_plus ξ_minus t u₀).mpr hroot) ?_
    simp [g, C_pref, hlim]
  have hG_cd : ContDiffAt ℂ 1 G (0, (u₀, c₀)) := by
    let x₀ : ℂ × ((Fin M → ℂ) × ℂ) := (0, (u₀, c₀))
    have hε : ContDiffAt ℂ 1 (fun p : ℂ × ((Fin M → ℂ) × ℂ) ↦ p.1) x₀ := contDiffAt_fst
    have hu : ContDiffAt ℂ 1 (fun p : ℂ × ((Fin M → ℂ) × ℂ) ↦ p.2.1) x₀ :=
      contDiffAt_fst.comp x₀ contDiffAt_snd
    have hc : ContDiffAt ℂ 1 (fun p : ℂ × ((Fin M → ℂ) × ℂ) ↦ p.2.2) x₀ :=
      contDiffAt_snd.comp x₀ contDiffAt_snd
    refine ContDiffAt.prodMk ?_ ?_
    · refine contDiffAt_pi.mpr fun m ↦ ?_
      have hum : ContDiffAt ℂ 1 (fun p : ℂ × ((Fin M → ℂ) × ℂ) ↦ p.2.1 m) x₀ :=
        (contDiffAt_pi.mp hu) m
      have hlhs : ContDiffAt ℂ 1 (fun p : ℂ × ((Fin M → ℂ) × ℂ) ↦
          exactBetheLHS η ξ_plus ξ_minus t p.2.1 m) x₀ := by
        simp_rw [exactBetheLHS_def]
        refine (contDiffAt_boundaryFactor hum (hreg.1 m).2.2.2.1 (hreg.1 m).2.2.2.2).mul ?_
        refine contDiffAt_prod Finset.univ _ x₀ 1 fun i _ ↦ ?_
        exact contDiffAt_exactSiteFactor hum (hreg.2.1 m i).1 (hreg.2.1 m i).2
      have hrhs : ContDiffAt ℂ 1 (fun p : ℂ × ((Fin M → ℂ) × ℂ) ↦ betheRHS η p.2.1 m) x₀ := by
        simp_rw [betheRHS_def]
        refine contDiffAt_prod (Finset.univ.erase m) _ x₀ 1 fun k hk ↦ ?_
        have hk_ne : m ≠ k := (Finset.ne_of_mem_erase hk).symm
        have hreg_mk := hreg.2.2 m k hk_ne
        exact contDiffAt_rapidityFactor hum ((contDiffAt_pi.mp hu) k)
          hreg_mk.2.2.2.1 hreg_mk.2.2.2.2
      have hb1 := contDiffAt_bRatioAdd_zero
        (hum.neg.sub (contDiffAt_const (c := η))) hum.neg hε rfl
      have hb2 := contDiffAt_bRatioAdd_zero hum (hum.sub (contDiffAt_const (c := η))) hε rfl
      have hb3 := contDiffAt_bRatioAdd_zero ((hc.sub hum).sub (contDiffAt_const (c := η)))
        ((hc.sub hum).add (contDiffAt_const (c := η))) hε rfl
      have hb4 := contDiffAt_bRatioAdd_zero ((hc.add hum).add (contDiffAt_const (c := η)))
        ((hc.add hum).sub (contDiffAt_const (c := η))) hε rfl
      exact (hlhs.mul (hb1.mul hb2)).sub (hrhs.mul (hb3.mul hb4))
    · have hbd : ContDiffAt ℂ 1 (fun p : ℂ × ((Fin M → ℂ) × ℂ) ↦
          bRatioAdd (p.2.2 + ξ_plus - η / 2) (p.2.2 - ξ_plus + η / 2) p.1 *
            bRatioAdd (p.2.2 + ξ_minus - η / 2) (p.2.2 - ξ_minus + η / 2) p.1) x₀ :=
        (contDiffAt_bRatioAdd_zero ((hc.add contDiffAt_const).sub contDiffAt_const)
            ((hc.sub contDiffAt_const).add contDiffAt_const) hε rfl).mul
          (contDiffAt_bRatioAdd_zero ((hc.add contDiffAt_const).sub contDiffAt_const)
            ((hc.sub contDiffAt_const).add contDiffAt_const) hε rfl)
      have hst : ContDiffAt ℂ 1 (fun p : ℂ × ((Fin M → ℂ) × ℂ) ↦ ∏ i : Fin N,
          bRatioAdd (p.2.2 - t i + η) (p.2.2 - t i) p.1 *
            bRatioAdd (p.2.2 + t i) (p.2.2 + t i - η) p.1) x₀ := by
        refine contDiffAt_prod Finset.univ _ x₀ 1 fun i _ ↦ ?_
        exact (contDiffAt_bRatioAdd_zero ((hc.sub contDiffAt_const).add contDiffAt_const)
            (hc.sub contDiffAt_const) hε rfl).mul
          (contDiffAt_bRatioAdd_zero (hc.add contDiffAt_const)
            ((hc.add contDiffAt_const).sub contDiffAt_const) hε rfl)
      have hdiag : ContDiffAt ℂ 1 (fun p : ℂ × ((Fin M → ℂ) × ℂ) ↦
          (b (p.2.2 + η) / b p.2.2) * bRatioAdd p.2.2 (p.2.2 - η) (p.1 ^ 2)) x₀ := by
        have hquo : ContDiffAt ℂ 1 (fun p : ℂ × ((Fin M → ℂ) × ℂ) ↦
            b (p.2.2 + η) / b p.2.2) x₀ :=
          (contDiffAt_b (hc.add contDiffAt_const)).div (contDiffAt_b hc) hc₀
        have hsq : ContDiffAt ℂ 1 (fun p : ℂ × ((Fin M → ℂ) × ℂ) ↦ p.1 ^ 2) x₀ :=
          hε.pow 2
        exact hquo.mul (contDiffAt_bRatioAdd_zero hc (hc.sub contDiffAt_const) hsq
          (by simp [x₀]))
      have hrap : ContDiffAt ℂ 1 (fun p : ℂ × ((Fin M → ℂ) × ℂ) ↦ ∏ k : Fin M,
          bRatioAdd (p.2.2 - p.2.1 k + η) (p.2.2 - p.2.1 k - η) p.1 *
            bRatioAdd (p.2.2 + p.2.1 k + η) (p.2.2 + p.2.1 k - η) p.1) x₀ := by
        refine contDiffAt_prod Finset.univ _ x₀ 1 fun k _ ↦ ?_
        have huk : ContDiffAt ℂ 1 (fun p : ℂ × ((Fin M → ℂ) × ℂ) ↦ p.2.1 k) x₀ :=
          (contDiffAt_pi.mp hu) k
        exact (contDiffAt_bRatioAdd_zero ((hc.sub huk).add contDiffAt_const)
            ((hc.sub huk).sub contDiffAt_const) hε rfl).mul
          (contDiffAt_bRatioAdd_zero ((hc.add huk).add contDiffAt_const)
            ((hc.add huk).sub contDiffAt_const) hε rfl)
      exact ((hbd.mul hst).mul hdiag).sub hrap
  have hg_deriv : HasDerivAt g (C_pref * (-b η / b c₀ ^ 2)) c₀ := by
    have hq := (hasDerivAt_b_shift_ratio η c₀ hc₀).const_mul C_pref
    exact hq.sub_const (Complex.exp (4 * (M : ℂ) * η))
  have hd_ne : C_pref * (-b η / b c₀ ^ 2) ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _) (div_ne_zero (neg_ne_zero.mpr hη) (pow_ne_zero 2 hc₀))
  have hG_inv : (fderiv ℂ G (0, (u₀, c₀)) ∘L
      ContinuousLinearMap.inr ℂ ℂ ((Fin M → ℂ) × ℂ)).IsInvertible := by
    have hR₀_cd : ContDiffAt ℂ 1 (exactBetheResidual η ξ_plus ξ_minus t) u₀ :=
      contDiffAt_exactBetheResidual η ξ_plus ξ_minus t contDiffAt_id hreg
    have hR₀_fd : HasFDerivAt (exactBetheResidual η ξ_plus ξ_minus t)
        (fderiv ℂ (exactBetheResidual η ξ_plus ξ_minus t) u₀) u₀ :=
      hR₀_cd.differentiableAt_one.hasFDerivAt
    have hg_fd : HasFDerivAt g
        (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (C_pref * (-b η / b c₀ ^ 2))) c₀ :=
      hg_deriv.hasFDerivAt
    have hmap_fd : HasFDerivAt (fun p : (Fin M → ℂ) × ℂ ↦ G (0, p))
        ((fderiv ℂ (exactBetheResidual η ξ_plus ξ_minus t) u₀).prodMap
          (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (C_pref * (-b η / b c₀ ^ 2))))
        (u₀, c₀) := by
      have heq : (fun p : (Fin M → ℂ) × ℂ ↦ G (0, p)) =
          Prod.map (exactBetheResidual η ξ_plus ξ_minus t) g := funext hG_zero
      rw [heq]
      exact HasFDerivAt.prodMap (u₀, c₀) hR₀_fd hg_fd
    have hcomp_fd : HasFDerivAt (fun p : (Fin M → ℂ) × ℂ ↦ G (0, p))
        (fderiv ℂ G (0, (u₀, c₀)) ∘L ContinuousLinearMap.inr ℂ ℂ ((Fin M → ℂ) × ℂ))
        (u₀, c₀) :=
      hG_cd.differentiableAt_one.hasFDerivAt.comp (u₀, c₀)
        (hasFDerivAt_prodMk_right (0 : ℂ) (u₀, c₀))
    rw [hcomp_fd.unique hmap_fd]
    exact isInvertible_prodMap hinv (isInvertible_smulRight_one hd_ne)
  let ψ : ℂ → (Fin M → ℂ) × ℂ := hG_cd.implicitFunction one_ne_zero hG_inv
  have hψ_self : ψ 0 = (u₀, c₀) := hG_cd.implicitFunction_apply_self one_ne_zero hG_inv
  have hψ_cont : ContinuousAt ψ 0 :=
    (hG_cd.contDiffAt_implicitFunction one_ne_zero hG_inv).continuousAt
  have hψ_eq : ∀ᶠ ε in nhds (0 : ℂ), G (ε, ψ ε) = (0, 0) := by
    filter_upwards [hG_cd.eventually_apply_implicitFunction one_ne_zero hG_inv] with ε hε
    rwa [hG_pt] at hε
  have h_inv_nhds := eventually_isInvertible_inr_fderiv hG_cd hG_inv
  have hpair_tendsto : Tendsto (fun ε : ℂ ↦ (ε, ψ ε)) (nhds (0 : ℂ)) (nhds (0, (u₀, c₀))) := by
    have h := continuousAt_id.prodMk (by simpa only [hψ_self] using hψ_cont)
    simpa only [id_eq, hψ_self] using h.tendsto
  have h_diff_inv_ε : ∀ᶠ ε in nhds (0 : ℂ),
      DifferentiableAt ℂ G (ε, ψ ε) ∧
        (fderiv ℂ (fun p ↦ G (ε, p)) (ψ ε)).IsInvertible :=
    hpair_tendsto.eventually h_inv_nhds
  let u_curve : ℂ → Fin M → ℂ := fun t_last ↦ (ψ (Complex.exp (-2 * t_last))).1
  let c_curve : ℂ → ℂ := fun t_last ↦ (ψ (Complex.exp (-2 * t_last))).2
  have hψ_tendsto : Tendsto ψ (nhds (0 : ℂ)) (nhds (u₀, c₀)) := by
    simpa only [hψ_self] using hψ_cont.tendsto
  have hu_tendsto : Tendsto u_curve reAtTop (nhds u₀) :=
    (continuous_fst.continuousAt.tendsto.comp hψ_tendsto).comp tendsto_exp_neg_two_reAtTop'
  have hc_tendsto : Tendsto c_curve reAtTop (nhds c₀) :=
    (continuous_snd.continuousAt.tendsto.comp hψ_tendsto).comp tendsto_exp_neg_two_reAtTop'
  refine ⟨u_curve, c_curve, hu_tendsto, hc_tendsto, ?_⟩
  have hev_root : ∀ᶠ t_last in reAtTop,
      IsExactBetheRoot η ξ_plus ξ_minus (Fin.snoc t t_last)
        (Fin.snoc (u_curve t_last) (t_last + c_curve t_last)) := by
    filter_upwards [tendsto_exp_neg_two_reAtTop'.eventually hψ_eq] with t_last ht
    rw [← exactBetheResidual_eq_zero_iff]
    have hsym := hG_snoc t_last (u_curve t_last) (c_curve t_last)
    change G (Complex.exp (-2 * t_last), ψ (Complex.exp (-2 * t_last))) = (0, 0) at ht
    rw [ht] at hsym
    apply (snocCLE M).symm.injective
    rw [map_zero]
    exact hsym.symm
  have hev_inv : ∀ᶠ t_last in reAtTop,
      (fderiv ℂ (exactBetheResidual η ξ_plus ξ_minus (Fin.snoc t t_last))
        (Fin.snoc (u_curve t_last) (t_last + c_curve t_last))).IsInvertible := by
    filter_upwards [tendsto_exp_neg_two_reAtTop'.eventually h_diff_inv_ε] with t_last ht
    let ε := Complex.exp (-2 * t_last)
    let p := ψ ε
    let R : (Fin (M + 1) → ℂ) → (Fin (M + 1) → ℂ) :=
      exactBetheResidual η ξ_plus ξ_minus (Fin.snoc t t_last)
    let v_new : Fin (M + 1) → ℂ := Fin.snoc p.1 (t_last + p.2)
    let shift : (Fin (M + 1) → ℂ) → (Fin M → ℂ) × ℂ :=
      fun v ↦ (snocCLE M).symm v - ((0 : Fin M → ℂ), t_last)
    have hshift_eq : R = fun v ↦ (snocCLE M) (G (ε, shift v)) := by
      ext v i
      have hsnoc : Fin.snoc (shift v).1 (t_last + (shift v).2) = v := by
        simp only [shift, snocCLE_symm_apply, Prod.fst_sub, Prod.snd_sub, sub_zero,
          add_sub_cancel, Fin.snoc_init_self]
      have hsym := hG_snoc t_last (shift v).1 (shift v).2
      rw [hsnoc] at hsym
      have heq := congrArg (snocCLE M) hsym
      rw [ContinuousLinearEquiv.apply_symm_apply] at heq
      exact congrFun heq.symm i
    have hshift_pt : shift v_new = p := by
      simp only [shift, v_new, snocCLE_symm_apply, Fin.init_snoc, Fin.snoc_last]
      ext k <;> simp
    have hG_diff : HasFDerivAt (fun q ↦ G (ε, q)) (fderiv ℂ (fun q ↦ G (ε, q)) p) p :=
      (ht.1.comp p (hasFDerivAt_prodMk_right ε p).differentiableAt).hasFDerivAt
    have hshift_fd : HasFDerivAt shift
        ((snocCLE M).symm : (Fin (M + 1) → ℂ) →L[ℂ] (Fin M → ℂ) × ℂ) v_new :=
      (snocCLE M).symm.hasFDerivAt.sub_const _
    have hchain := ((snocCLE M).hasFDerivAt.comp v_new
      ((hshift_pt ▸ hG_diff).comp v_new hshift_fd)).fderiv
    rw [hshift_pt] at hchain
    have hfd : fderiv ℂ R v_new =
        ((snocCLE M : (Fin M → ℂ) × ℂ →L[ℂ] Fin (M + 1) → ℂ) ∘L
          (fderiv ℂ (fun q ↦ G (ε, q)) p)) ∘L
          ((snocCLE M).symm : (Fin (M + 1) → ℂ) →L[ℂ] (Fin M → ℂ) × ℂ) := by
      rw [hshift_eq, ContinuousLinearMap.comp_assoc]
      exact hchain
    change (fderiv ℂ R v_new).IsInvertible
    rw [hfd, ContinuousLinearMap.isInvertible_comp_equiv,
      ContinuousLinearMap.isInvertible_equiv_comp]
    exact ht.2
  have hev_reg := eventually_exactBetheRegular_snoc_div η ξ_plus ξ_minus t u_curve u₀
    hu_tendsto c_curve c₀ hc_tendsto hc₀ hreg
  filter_upwards [hev_root, hev_reg, hev_inv] with z hr hrg hi
  exact ⟨hr, hrg, hi⟩

end Papers.arxiv_1709_07416
