module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sheng Chen, Jie Shen, Li-Lian Wang,
   "Laguerre Functions and Their Applications to Tempered Fractional Differential Equations on
   Infinite Intervals", arXiv:1703.04942 (v1), https://arxiv.org/abs/1703.04942. Original paper
   copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1703_04942.Preliminaries

/-!
# Generalized Laguerre Functions (GLFs): Calculus Rules and Sturm–Liouville Problem

Formalizes Section 3.1 (`L1069–L1320`) of Chen–Shen–Wang (`arXiv:1703.04942v1`): generalized
Laguerre functions on $\mathbb{R}^+$, weighted $L^2_{\omega^\alpha}$ orthogonality, left- and
right-sided tempered fractional integral/derivative and integer-order differential identities, and
the fractional Sturm–Liouville eigenvalue problem together with eigenvalue asymptotics and classical
parameter recovery.

## Main declarations

* `genLaguerreFun`: generalized Laguerre function $\mathcal{L}_n^{(\alpha, \lambda)}(x)$ for all
  $\alpha \in \mathbb{R}$, $\lambda > 0$, $n \in \mathbb{N}$, and $x \in \mathbb{R}$.
* `laguerreWeightDensity`, `laguerreWeight`, and `integral_genLaguerreFun_mul`: weighted Lebesgue
  measure $\mathbf{1}_{(0, \infty)}(x) x^\alpha\,\mathrm{d}x$ and exact orthogonality with norm
  constant $\gamma_n^{|\alpha|, \lambda}$.
* `temperedIntegralLeft_genLaguerreFun`, `temperedDerivLeft_genLaguerreFun_rpow`,
  `temperedDerivLeft_genLaguerreFun`, `temperedDerivLeft_add_nat_genLaguerreFun`: left-sided
  tempered fractional integral and derivative rules for $\mathcal{L}_n^{(-\nu, \lambda)}$.
* `temperedIntegralRightInf_genLaguerreFun`, `temperedDerivRightInf_genLaguerreFun`: right-sided
  tempered fractional integral and derivative rules for $\mathcal{L}_n^{(\nu, \lambda)}$.
* `temperedDiffLeft_pow_genLaguerreFun`, `temperedDiffRight_pow_genLaguerreFun`: integer-order
  left and right tempered differential rules for $\mathcal{L}_n^{(-\nu, \lambda)}$.
* `glfSturmLiouvilleEigNeg`, `glfSturmLiouvilleEigPos`, `sturmLiouville_neg_genLaguerreFun`,
  `sturmLiouville_neg_genLaguerreFun_ite`, `sturmLiouville_pos_genLaguerreFun`,
  `tendsto_glfSturmLiouvilleEigNeg_div`, `tendsto_glfSturmLiouvilleEigPos_div`,
  `glfSturmLiouvilleEigNeg_one_half`, `glfSturmLiouvilleEigPos_one_half`: fractional
  Sturm–Liouville eigenfunction identities, Stirling/Gautschi asymptotics, and classical $s = 1$,
  $\lambda = 1/2$ specialization.

## Source correspondence (`final_submitted.tex`, `arXiv:1703.04942v1`)

* Section 3.1 (`L1069–L1320`):
  - Definition 3.1 (Eq. `(3.1)`, `L1081–L1090`): `genLaguerreFun`.
  - Orthogonality (Eq. `(3.3)`, `L1119–L1123`): `integral_genLaguerreFun_mul`.
  - Lemma 3.1 (compiled counter Lemma 3.3, Eqs. `(3.4)–(3.6)`, `L1148–L1160`):
    `temperedIntegralLeft_genLaguerreFun`, `temperedDerivLeft_genLaguerreFun_rpow`,
    `temperedDerivLeft_genLaguerreFun`, `temperedDerivLeft_add_nat_genLaguerreFun`.
  - Lemma 3.2 (compiled counter Lemma 3.4, Eqs. `(3.7)–(3.8)`, `L1184–L1201`):
    `temperedIntegralRightInf_genLaguerreFun`, `temperedDerivRightInf_genLaguerreFun`.
  - Theorem 3.1 (Eqs. `(3.9)–(3.10)`, `L1210–L1219`):
    `temperedDiffLeft_pow_genLaguerreFun`, `temperedDiffRight_pow_genLaguerreFun`.
  - Theorem 3.2 (Eqs. `(3.13)–(3.14)`, `L1244–L1254`) & Remark 3.2 (`L1314–L1320`):
    `glfSturmLiouvilleEigNeg`, `glfSturmLiouvilleEigPos`, `sturmLiouville_neg_genLaguerreFun`,
    `sturmLiouville_neg_genLaguerreFun_ite`, `sturmLiouville_pos_genLaguerreFun`,
    `tendsto_glfSturmLiouvilleEigNeg_div`, `tendsto_glfSturmLiouvilleEigPos_div`,
    `glfSturmLiouvilleEigNeg_one_half`, `glfSturmLiouvilleEigPos_one_half`.

## Formalization notes

* In the proof of Theorem 3.1 (`L1228`, `L1235`, `L1238`), the intermediate displays print
  $x^\nu \mathcal{L}_n^{(\nu, \lambda)}(x)$ instead of $\mathcal{L}_n^{(-\nu, \lambda)}(x)$
  (note $\mathcal{L}_n^{(-\nu, \lambda)} = x^\nu \mathcal{L}_n^{(\nu, \lambda)}$ for $\nu > 0$),
  and line `L1238` drops the subscript shift $+ k$ in the final Laguerre function index (which is
  printed as $n + k$ in Theorem 3.1, Eq. `(3.10)`, `L1217`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Polynomial Set
open scoped ContDiff ENNReal Nat Real Topology

namespace Papers.arxiv_1703_04942

section GLFDefinitionAndOrthogonality

/-- **Definition 3.1 (GLFs, Eq. (3.1), `final_submitted.tex:1081–1090`)**: generalized Laguerre
function $\mathcal{L}_n^{(\alpha, \lambda)}(x)$, defined as
$x^{-\alpha} e^{-\lambda x} L_n^{(-\alpha)}(2\lambda x)$ for $\alpha < 0$ and
$e^{-\lambda x} L_n^{(\alpha)}(2\lambda x)$ for $\alpha \ge 0$. -/
def genLaguerreFun (α lam : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  if α < 0 then
    x ^ (-α) * Real.exp (-lam * x) * (Polynomial.genLaguerre ℝ (-α) n).eval (2 * lam * x)
  else
    Real.exp (-lam * x) * (Polynomial.genLaguerre ℝ α n).eval (2 * lam * x)

/-- Unapplied definitional expansion of `genLaguerreFun`. -/
theorem genLaguerreFun_def (α lam : ℝ) (n : ℕ) :
    genLaguerreFun α lam n = fun x ↦
      if α < 0 then
        x ^ (-α) * Real.exp (-lam * x) * (Polynomial.genLaguerre ℝ (-α) n).eval (2 * lam * x)
      else
        Real.exp (-lam * x) * (Polynomial.genLaguerre ℝ α n).eval (2 * lam * x) := by rfl

/-- Pointwise definitional expansion of `genLaguerreFun`. -/
theorem genLaguerreFun_apply (α lam : ℝ) (n : ℕ) (x : ℝ) :
    genLaguerreFun α lam n x =
      if α < 0 then
        x ^ (-α) * Real.exp (-lam * x) * (Polynomial.genLaguerre ℝ (-α) n).eval (2 * lam * x)
      else
        Real.exp (-lam * x) * (Polynomial.genLaguerre ℝ α n).eval (2 * lam * x) := by rfl

@[simp]
lemma genLaguerreFun_of_neg {α : ℝ} (hα : α < 0) (lam : ℝ) (n : ℕ) (x : ℝ) :
    genLaguerreFun α lam n x =
      x ^ (-α) * Real.exp (-lam * x) * (Polynomial.genLaguerre ℝ (-α) n).eval (2 * lam * x) := by
  simp [genLaguerreFun_apply, hα]

lemma genLaguerreFun_neg_of_pos {ν : ℝ} (hν : 0 < ν) (lam : ℝ) (n : ℕ) (x : ℝ) :
    genLaguerreFun (-ν) lam n x =
      x ^ ν * Real.exp (-lam * x) * (Polynomial.genLaguerre ℝ ν n).eval (2 * lam * x) := by
  simp [hν]

@[simp]
lemma genLaguerreFun_of_nonneg {α : ℝ} (hα : 0 ≤ α) (lam : ℝ) (n : ℕ) (x : ℝ) :
    genLaguerreFun α lam n x =
      Real.exp (-lam * x) * (Polynomial.genLaguerre ℝ α n).eval (2 * lam * x) := by
  simp [genLaguerreFun_apply, not_lt.mpr hα]

/-- Relation $\mathcal{L}_n^{(-\nu, \lambda)}(x) = x^\nu \mathcal{L}_n^{(\nu, \lambda)}(x)$ for
$\nu \ge 0$. -/
theorem genLaguerreFun_neg_eq_rpow_mul {ν : ℝ} (hν : 0 ≤ ν) (lam : ℝ) (n : ℕ) (x : ℝ) :
    genLaguerreFun (-ν) lam n x = x ^ ν * genLaguerreFun ν lam n x := by
  rcases hν.eq_or_lt with rfl | hν_pos
  · simp
  · simp [genLaguerreFun_neg_of_pos hν_pos, genLaguerreFun_of_nonneg hν_pos.le, mul_assoc]

/-- Real density function $x \mapsto \mathbf{1}_{(0, \infty)}(x) x^a$ defining the weighted space
$L^2_{\omega^a}(\mathbb{R}^+)$. -/
def laguerreWeightDensity (a x : ℝ) : ℝ :=
  if 0 < x then x ^ a else 0

/-- Unapplied definitional expansion of `laguerreWeightDensity`. -/
theorem laguerreWeightDensity_def (a : ℝ) :
    laguerreWeightDensity a = fun x ↦ if 0 < x then x ^ a else 0 := by rfl

@[simp]
theorem laguerreWeightDensity_apply (a x : ℝ) :
    laguerreWeightDensity a x = if 0 < x then x ^ a else 0 := by rfl

/-- Nonnegativity of `laguerreWeightDensity` on $\mathbb{R}$. -/
theorem laguerreWeightDensity_nonneg (a x : ℝ) : 0 ≤ laguerreWeightDensity a x := by
  rw [laguerreWeightDensity_apply]
  split_ifs with hx
  · exact (Real.rpow_pos_of_pos hx a).le
  · exact le_rfl

/-- Measurability of `laguerreWeightDensity a`. -/
theorem measurable_laguerreWeightDensity (a : ℝ) : Measurable (laguerreWeightDensity a) :=
  Measurable.ite measurableSet_Ioi (measurable_id.pow_const a) measurable_const

/-- Weighted Lebesgue measure
$\omega^a(x)\,\mathrm{d}x = \mathbf{1}_{(0, \infty)}(x) x^a\,\mathrm{d}x$ on $\mathbb{R}^+$. -/
def laguerreWeight (a : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (laguerreWeightDensity a x)

/-- Definitional expansion of `laguerreWeight`. -/
theorem laguerreWeight_def (a : ℝ) :
    laguerreWeight a = volume.withDensity fun x ↦ ENNReal.ofReal (laguerreWeightDensity a x) := by
  rfl

@[simp]
theorem laguerreWeight_apply {a : ℝ} {s : Set ℝ} (hs : MeasurableSet s) :
    laguerreWeight a s = ∫⁻ x in s, ENNReal.ofReal (laguerreWeightDensity a x) := by
  rw [laguerreWeight_def, withDensity_apply _ hs]

/-- The nonpositive half-line $(-\infty, 0]$ is null under `laguerreWeight a`. -/
theorem laguerreWeight_Iic_zero (a : ℝ) : laguerreWeight a (Iic 0) = 0 := by
  rw [laguerreWeight_apply measurableSet_Iic]
  refine setLIntegral_eq_zero measurableSet_Iic fun x hx ↦ ?_
  simp [not_lt.mpr hx]

/-- Almost every point under `laguerreWeight a` is strictly positive. -/
theorem ae_pos_laguerreWeight (a : ℝ) : ∀ᵐ x ∂(laguerreWeight a), 0 < x := by
  rw [ae_iff]
  have hset : {x : ℝ | ¬ 0 < x} = Iic 0 := by ext x; simp [not_lt]
  rw [hset]
  exact laguerreWeight_Iic_zero a

/-- Characterization of almost-everywhere predicates under `laguerreWeight α` via Lebesgue a.e.
predicates on $(0, \infty)$. -/
theorem ae_laguerreWeight_iff_pos (α : ℝ) {P : ℝ → Prop} :
    (∀ᵐ x ∂(laguerreWeight α), P x) ↔ (∀ᵐ x ∂volume, 0 < x → P x) := by
  rw [laguerreWeight_def, ae_withDensity_iff (measurable_laguerreWeightDensity α).ennreal_ofReal]
  refine eventually_congr (Filter.Eventually.of_forall fun x ↦ ?_)
  have hne : ENNReal.ofReal (laguerreWeightDensity α x) ≠ 0 ↔ 0 < x := by
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le, laguerreWeightDensity_apply]
    split_ifs with hx
    · exact ⟨fun _ ↦ hx, fun _ ↦ Real.rpow_pos_of_pos hx α⟩
    · exact ⟨fun h ↦ absurd h (not_lt.mpr le_rfl), fun h ↦ absurd h hx⟩
  rw [hne]

/-- Representation of `laguerreWeight a` as a density over `volume.restrict (Ioi 0)`. -/
theorem laguerreWeight_eq_Ioi_withDensity (a : ℝ) :
    laguerreWeight a =
      (volume.restrict (Ioi (0 : ℝ))).withDensity
        fun x ↦ ENNReal.ofReal (laguerreWeightDensity a x) := by
  ext s hs
  rw [laguerreWeight_apply hs, withDensity_apply _ hs, Measure.restrict_restrict hs]
  have hdiff : ∫⁻ x in s \ Ioi (0 : ℝ), ENNReal.ofReal (laguerreWeightDensity a x) = 0 := by
    refine setLIntegral_eq_zero (hs.diff measurableSet_Ioi) fun x hx ↦ ?_
    have hx' : ¬ 0 < x := hx.2
    simp [hx']
  rw [← lintegral_inter_add_sdiff _ s measurableSet_Ioi, hdiff, add_zero]

/-- Orthogonality of generalized Laguerre functions on $(0, \infty)$ against $x^\alpha$: for all
$\alpha \in \mathbb{R}$, $\lambda > 0$, and $n, m \in \mathbb{N}$,
$\int_0^\infty \mathcal{L}_n^{(\alpha, \lambda)}(x) \mathcal{L}_m^{(\alpha, \lambda)}(x)
x^\alpha\,\mathrm{d}x = \gamma_n^{|\alpha|, \lambda}\delta_{nm}$. -/
theorem integral_genLaguerreFun_mul (α : ℝ) {lam : ℝ} (hlam : 0 < lam) (n m : ℕ) :
    ∫ x in Ioi (0 : ℝ), genLaguerreFun α lam n x * genLaguerreFun α lam m x * x ^ α =
      if n = m then laguerreNormConst |α| lam n else 0 := by
  have h2lam : 0 < 2 * lam := by positivity
  have hintegrand : Set.EqOn
      (fun x : ℝ ↦ genLaguerreFun α lam n x * genLaguerreFun α lam m x * x ^ α)
      (fun x : ℝ ↦ (Polynomial.genLaguerre ℝ |α| n).eval (2 * lam * x) *
        (Polynomial.genLaguerre ℝ |α| m).eval (2 * lam * x) *
        (x ^ |α| * Real.exp (-(2 * lam * x)))) (Ioi 0) := by
    intro x (hx : 0 < x)
    dsimp only
    by_cases hα : α < 0
    · rw [abs_of_neg hα, genLaguerreFun_of_neg hα, genLaguerreFun_of_neg hα]
      have hxpow : x ^ (-α) * x ^ (-α) * x ^ α = x ^ (-α) := by
        calc x ^ (-α) * x ^ (-α) * x ^ α
            = x ^ (-α) * (x ^ (-α) * x ^ α) := by ring
          _ = x ^ (-α) * x ^ (-α + α) := by rw [← Real.rpow_add hx]
          _ = x ^ (-α) := by simp
      calc (x ^ (-α) * Real.exp (-lam * x) *
              (Polynomial.genLaguerre ℝ (-α) n).eval (2 * lam * x)) *
            (x ^ (-α) * Real.exp (-lam * x) *
              (Polynomial.genLaguerre ℝ (-α) m).eval (2 * lam * x)) * x ^ α
          = (Polynomial.genLaguerre ℝ (-α) n).eval (2 * lam * x) *
              (Polynomial.genLaguerre ℝ (-α) m).eval (2 * lam * x) *
              ((x ^ (-α) * x ^ (-α) * x ^ α) *
                (Real.exp (-lam * x) * Real.exp (-lam * x))) := by ring
        _ = (Polynomial.genLaguerre ℝ (-α) n).eval (2 * lam * x) *
              (Polynomial.genLaguerre ℝ (-α) m).eval (2 * lam * x) *
              (x ^ (-α) * Real.exp (-(2 * lam * x))) := by
            rw [hxpow, ← Real.exp_add, show -lam * x + -lam * x = -(2 * lam * x) by ring]
    · have hα' : 0 ≤ α := not_lt.mp hα
      rw [abs_of_nonneg hα', genLaguerreFun_of_nonneg hα', genLaguerreFun_of_nonneg hα']
      calc (Real.exp (-lam * x) * (Polynomial.genLaguerre ℝ α n).eval (2 * lam * x)) *
            (Real.exp (-lam * x) * (Polynomial.genLaguerre ℝ α m).eval (2 * lam * x)) * x ^ α
          = (Polynomial.genLaguerre ℝ α n).eval (2 * lam * x) *
              (Polynomial.genLaguerre ℝ α m).eval (2 * lam * x) *
              (x ^ α * (Real.exp (-lam * x) * Real.exp (-lam * x))) := by ring
        _ = _ := by rw [← Real.exp_add, show -lam * x + -lam * x = -(2 * lam * x) by ring]
  rw [setIntegral_congr_fun measurableSet_Ioi hintegrand]
  let g : ℝ → ℝ := fun y ↦ (Polynomial.genLaguerre ℝ |α| n).eval y *
    (Polynomial.genLaguerre ℝ |α| m).eval y * (y ^ |α| * Real.exp (-y))
  have hsub : ∫ x in Ioi (0 : ℝ), (Polynomial.genLaguerre ℝ |α| n).eval (2 * lam * x) *
        (Polynomial.genLaguerre ℝ |α| m).eval (2 * lam * x) *
        (x ^ |α| * Real.exp (-(2 * lam * x))) =
      (2 * lam) ^ (-(|α| + 1)) * ∫ y in Ioi (0 : ℝ), g y := by
    have hcon : Set.EqOn
        (fun x : ℝ ↦ (Polynomial.genLaguerre ℝ |α| n).eval (2 * lam * x) *
          (Polynomial.genLaguerre ℝ |α| m).eval (2 * lam * x) *
          (x ^ |α| * Real.exp (-(2 * lam * x))))
        (fun x : ℝ ↦ (2 * lam) ^ (-|α|) * g (2 * lam * x)) (Ioi 0) := by
      intro x (hx : 0 < x)
      dsimp only [g]
      have hpow : (2 * lam) ^ (-|α|) * (2 * lam * x) ^ |α| = x ^ |α| := by
        rw [Real.mul_rpow h2lam.le hx.le, ← mul_assoc, ← Real.rpow_add h2lam, neg_add_cancel,
          Real.rpow_zero, one_mul]
      calc (Polynomial.genLaguerre ℝ |α| n).eval (2 * lam * x) *
            (Polynomial.genLaguerre ℝ |α| m).eval (2 * lam * x) *
            (x ^ |α| * Real.exp (-(2 * lam * x)))
          = (Polynomial.genLaguerre ℝ |α| n).eval (2 * lam * x) *
              (Polynomial.genLaguerre ℝ |α| m).eval (2 * lam * x) *
              (((2 * lam) ^ (-|α|) * (2 * lam * x) ^ |α|) * Real.exp (-(2 * lam * x))) := by
            rw [hpow]
        _ = (2 * lam) ^ (-|α|) * ((Polynomial.genLaguerre ℝ |α| n).eval (2 * lam * x) *
              (Polynomial.genLaguerre ℝ |α| m).eval (2 * lam * x) *
              ((2 * lam * x) ^ |α| * Real.exp (-(2 * lam * x)))) := by ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcon, integral_const_mul]
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
    have hind : ∀ x : ℝ, (Ioi (0 : ℝ)).indicator g (2 * lam * x) =
        (Ioi (0 : ℝ)).indicator (fun z ↦ g (2 * lam * z)) x := by
      intro x
      simp only [indicator, mem_Ioi]
      split_ifs with h1 h2 h2
      · rfl
      · exfalso; exact h2 (pos_of_mul_pos_right h1 h2lam.le)
      · exfalso; exact h1 (mul_pos h2lam h2)
      · rfl
    have hcomp := Measure.integral_comp_mul_left (fun y ↦ (Ioi (0 : ℝ)).indicator g y) (2 * lam)
    change ∫ x : ℝ, (Ioi (0 : ℝ)).indicator g (2 * lam * x) =
        |(2 * lam)⁻¹| • ∫ y : ℝ, (Ioi (0 : ℝ)).indicator g y at hcomp
    simp_rw [hind] at hcomp
    rw [smul_eq_mul, abs_of_pos (inv_pos.mpr h2lam)] at hcomp
    rw [hcomp, ← mul_assoc, ← Real.rpow_neg_one (2 * lam), ← Real.rpow_add h2lam]
    congr 2; ring
  have hα_gt : -1 < |α| := by linarith [abs_nonneg α]
  have hΓ := genLaguerre_orthogonality_hnab hα_gt n m
  rw [hsub]
  dsimp only [g]
  rw [hΓ]
  split_ifs with hnm
  · subst hnm
    rw [laguerreNormConst_def, show (n : ℝ) + |α| + 1 = |α| + (n : ℝ) + 1 by ring,
      Real.Gamma_nat_eq_factorial, Real.rpow_neg h2lam.le]
    ring
  · simp

end GLFDefinitionAndOrthogonality

section TemperedLaguerreRules

private lemma exp_mul_genLaguerreFun_neg {ν lam t : ℝ} (hν : 0 ≤ ν) (hlam : 0 < lam)
    (ht : 0 < t) (n : ℕ) :
    Real.exp (lam * t) * genLaguerreFun (-ν) lam n t =
      (2 * lam) ^ (-ν) *
        ((2 * lam * t) ^ ν * (Polynomial.genLaguerre ℝ ν n).eval (2 * lam * t)) := by
  have h2lam : 0 < 2 * lam := by positivity
  rw [genLaguerreFun_neg_eq_rpow_mul hν, genLaguerreFun_of_nonneg hν]
  have hpow : t ^ ν = (2 * lam) ^ (-ν) * (2 * lam * t) ^ ν := by
    rw [Real.mul_rpow h2lam.le ht.le, ← mul_assoc, ← Real.rpow_add h2lam, neg_add_cancel,
      Real.rpow_zero, one_mul]
  calc Real.exp (lam * t) * (t ^ ν * (Real.exp (-lam * t) *
          (Polynomial.genLaguerre ℝ ν n).eval (2 * lam * t)))
      = (Real.exp (lam * t) * Real.exp (-lam * t)) *
          (t ^ ν * (Polynomial.genLaguerre ℝ ν n).eval (2 * lam * t)) := by ring
    _ = 1 * (((2 * lam) ^ (-ν) * (2 * lam * t) ^ ν) *
          (Polynomial.genLaguerre ℝ ν n).eval (2 * lam * t)) := by
        rw [← Real.exp_add, show lam * t + -lam * t = 0 by ring, Real.exp_zero, hpow]
    _ = _ := by ring

/-- **Lemma 3.1 (compiled counter Lemma 3.3, Eq. (3.4), `final_submitted.tex:1148–1160`)**:
left-sided tempered fractional integral of $\mathcal{L}_n^{(-\nu, \lambda)}(x)$ for $\mu > 0$,
$\nu \ge 0$, $\lambda > 0$, and $x > 0$:
${}_0\mathrm{I}_x^{\mu, \lambda} \{\mathcal{L}_n^{(-\nu, \lambda)}\}(x) =
h_n^{\nu, -\mu} \mathcal{L}_n^{(-\nu - \mu, \lambda)}(x)$. -/
theorem temperedIntegralLeft_genLaguerreFun {μ ν lam : ℝ} (hμ : 0 < μ) (hν : 0 ≤ ν)
    (hlam : 0 < lam) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    temperedIntegralLeft μ lam 0 (genLaguerreFun (-ν) lam n) x =
      hnab ν (-μ) n * genLaguerreFun (-ν - μ) lam n x := by
  have h2lam : 0 < 2 * lam := by positivity
  simp only [temperedIntegralLeft_def, smul_eq_mul]
  have hrl_congr : riemannLiouvilleIntegral μ 0
      (fun t : ℝ ↦ Real.exp (lam * t) * genLaguerreFun (-ν) lam n t) x =
      (2 * lam) ^ (-ν) * riemannLiouvilleIntegral μ 0
        (fun t : ℝ ↦ (fun s : ℝ ↦ s ^ ν * (Polynomial.genLaguerre ℝ ν n).eval s)
          (2 * lam * t)) x := by
    simp only [riemannLiouvilleIntegral_def, smul_eq_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [exp_mul_genLaguerreFun_neg hν hlam ht.1 n]
    ring
  rw [hrl_congr,
    riemannLiouvilleIntegral_comp_mul h2lam (fun s ↦ s ^ ν * (Polynomial.genLaguerre ℝ ν n).eval s),
    mul_zero, smul_eq_mul,
    riemannLiouvilleIntegral_rpow_mul_genLaguerre_hnab hμ (by linarith) n (mul_pos h2lam hx)]
  have hνμ_pos : 0 < ν + μ := by linarith
  rw [show -ν - μ = -(ν + μ) by ring, genLaguerreFun_neg_eq_rpow_mul hνμ_pos.le,
    genLaguerreFun_of_nonneg hνμ_pos.le]
  have hpow : x ^ (ν + μ) = (2 * lam) ^ (-ν) * (2 * lam) ^ (-μ) * (2 * lam * x) ^ (ν + μ) := by
    rw [Real.mul_rpow h2lam.le hx.le, ← mul_assoc, ← Real.rpow_add h2lam,
      ← Real.rpow_add h2lam, show -ν + -μ + (ν + μ) = 0 by ring, Real.rpow_zero, one_mul]
  calc Real.exp (-(lam * x)) * ((2 * lam) ^ (-ν) * ((2 * lam) ^ (-μ) *
          (hnab ν (-μ) n * (2 * lam * x) ^ (ν + μ) *
            (Polynomial.genLaguerre ℝ (ν + μ) n).eval (2 * lam * x))))
      = hnab ν (-μ) n * (((2 * lam) ^ (-ν) * (2 * lam) ^ (-μ) * (2 * lam * x) ^ (ν + μ)) *
          (Real.exp (-lam * x) * (Polynomial.genLaguerre ℝ (ν + μ) n).eval (2 * lam * x))) := by
        rw [neg_mul]; ring
    _ = hnab ν (-μ) n * (x ^ (ν + μ) * (Real.exp (-lam * x) *
          (Polynomial.genLaguerre ℝ (ν + μ) n).eval (2 * lam * x))) := by
        rw [← hpow]

/-- Left-sided tempered fractional derivative of $\mathcal{L}_n^{(-\nu, \lambda)}(x)$ in explicit
power-Laguerre form for the full parameter range $\nu \ge 0$ and $\nu > \mu - 1$ ($\mu < k$,
$\lambda > 0$, $x > 0$):
${}_0\mathrm{D}_x^{k, \mu, \lambda} \{\mathcal{L}_n^{(-\nu, \lambda)}\}(x) =
h_n^{\nu, \mu} x^{\nu - \mu} e^{-\lambda x} L_n^{(\nu - \mu)}(2\lambda x)$. -/
theorem temperedDerivLeft_genLaguerreFun_rpow (k : ℕ) {μ ν lam : ℝ} (hμk : μ < k)
    (hν0 : 0 ≤ ν) (hνμ : μ - 1 < ν) (hlam : 0 < lam) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    temperedDerivLeft k μ lam 0 (genLaguerreFun (-ν) lam n) x =
      hnab ν μ n * x ^ (ν - μ) * Real.exp (-lam * x) *
        (Polynomial.genLaguerre ℝ (ν - μ) n).eval (2 * lam * x) := by
  have h2lam : 0 < 2 * lam := by positivity
  simp only [temperedDerivLeft_def, smul_eq_mul]
  have heq : Set.EqOn
      (fun t : ℝ ↦ Real.exp (lam * t) * genLaguerreFun (-ν) lam n t)
      (fun t : ℝ ↦ (2 * lam) ^ (-ν) *
        ((fun s : ℝ ↦ s ^ ν * (Polynomial.genLaguerre ℝ ν n).eval s) (2 * lam * t)))
      (Ioo 0 (x + 1)) := fun t ht ↦ exp_mul_genLaguerreFun_neg hν0 hlam ht.1 n
  rw [riemannLiouvilleDerivOrder_congr (b := x + 1) ⟨hx, by linarith⟩ heq]
  have hsmul_fun :
      (fun t : ℝ ↦ (2 * lam) ^ (-ν) *
        ((fun s : ℝ ↦ s ^ ν * (Polynomial.genLaguerre ℝ ν n).eval s) (2 * lam * t))) =
      ((2 * lam) ^ (-ν)) • fun t : ℝ ↦
        ((fun s : ℝ ↦ s ^ ν * (Polynomial.genLaguerre ℝ ν n).eval s) (2 * lam * t)) := rfl
  rw [hsmul_fun, riemannLiouvilleDerivOrder_smul, smul_eq_mul,
    riemannLiouvilleDerivOrder_comp_mul h2lam
      (fun s ↦ s ^ ν * (Polynomial.genLaguerre ℝ ν n).eval s),
    mul_zero, smul_eq_mul,
    riemannLiouvilleDerivOrder_rpow_mul_genLaguerre_hnab k hμk (by linarith) hνμ n
      (mul_pos h2lam hx)]
  have hpow : x ^ (ν - μ) = (2 * lam) ^ (-ν) * (2 * lam) ^ μ * (2 * lam * x) ^ (ν - μ) := by
    rw [Real.mul_rpow h2lam.le hx.le, ← mul_assoc, ← Real.rpow_add h2lam,
      ← Real.rpow_add h2lam, show -ν + μ + (ν - μ) = 0 by ring, Real.rpow_zero, one_mul]
  calc Real.exp (-(lam * x)) * ((2 * lam) ^ (-ν) * ((2 * lam) ^ μ *
          (hnab ν μ n * (2 * lam * x) ^ (ν - μ) *
            (Polynomial.genLaguerre ℝ (ν - μ) n).eval (2 * lam * x))))
      = hnab ν μ n * ((2 * lam) ^ (-ν) * (2 * lam) ^ μ * (2 * lam * x) ^ (ν - μ)) *
          Real.exp (-lam * x) * (Polynomial.genLaguerre ℝ (ν - μ) n).eval (2 * lam * x) := by
        rw [neg_mul]; ring
    _ = hnab ν μ n * x ^ (ν - μ) * Real.exp (-lam * x) *
          (Polynomial.genLaguerre ℝ (ν - μ) n).eval (2 * lam * x) := by
        rw [← hpow]

/-- **Lemma 3.1 (compiled counter Lemma 3.3, Eq. (3.5), `final_submitted.tex:1148–1160`)**:
left-sided tempered fractional derivative of $\mathcal{L}_n^{(-\nu, \lambda)}(x)$ for
$k \in \mathbb{N}$, $0 < \mu < k$, $\nu \ge \mu$, $\lambda > 0$, and $x > 0$:
${}_0\mathrm{D}_x^{k, \mu, \lambda} \{\mathcal{L}_n^{(-\nu, \lambda)}\}(x) =
h_n^{\nu, \mu} \mathcal{L}_n^{(\mu - \nu, \lambda)}(x)$. -/
theorem temperedDerivLeft_genLaguerreFun (k : ℕ) {μ ν lam : ℝ} (hμ0 : 0 < μ) (hμk : μ < k)
    (hνμ : μ ≤ ν) (hlam : 0 < lam) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    temperedDerivLeft k μ lam 0 (genLaguerreFun (-ν) lam n) x =
      hnab ν μ n * genLaguerreFun (μ - ν) lam n x := by
  rw [temperedDerivLeft_genLaguerreFun_rpow k hμk (hμ0.le.trans hνμ) (by linarith) hlam n hx]
  have hνμ0 : 0 ≤ ν - μ := sub_nonneg.mpr hνμ
  rw [show μ - ν = -(ν - μ) by ring, genLaguerreFun_neg_eq_rpow_mul hνμ0,
    genLaguerreFun_of_nonneg hνμ0]
  ring

/-- Higher-order left-sided tempered fractional derivative of $\mathcal{L}_n^{(-\mu, \lambda)}(x)$:
for $0 < \mu$, $k \in \mathbb{N}$ with $k \le n$, $m \in \mathbb{N}$ with $\mu + k < m$,
$\lambda > 0$, and $x > 0$,
${}_0\mathrm{D}_x^{m, \mu + k, \lambda} \{\mathcal{L}_n^{(-\mu, \lambda)}\}(x) =
(-2\lambda)^k h_n^{\mu, \mu} \mathcal{L}_{n - k}^{(k, \lambda)}(x)$. -/
theorem temperedDerivLeft_add_nat_genLaguerreFun (m k : ℕ) {μ lam : ℝ} (hμ : 0 < μ)
    (hm : μ + (k : ℝ) < m) (hlam : 0 < lam) {n : ℕ} (hkn : k ≤ n) {x : ℝ} (hx : 0 < x) :
    temperedDerivLeft m (μ + (k : ℝ)) lam 0 (genLaguerreFun (-μ) lam n) x =
      (-2 * lam) ^ k * hnab μ μ n * genLaguerreFun (k : ℝ) lam (n - k) x := by
  have hk_lt_m : k < m := by
    have : (k : ℝ) < (m : ℝ) := by linarith
    exact_mod_cast this
  obtain ⟨m₀, hm₀⟩ := Nat.exists_eq_add_of_lt hk_lt_m
  have hm_eq : m = m₀ + 1 + k := by omega
  have hμ_lt : μ < ((m₀ + 1 : ℕ) : ℝ) := by
    have h1 : (m : ℝ) = ((m₀ + 1 : ℕ) : ℝ) + (k : ℝ) := by exact_mod_cast hm_eq
    linarith
  have hm₀_eq : (m : ℝ) - (μ + (k : ℝ)) = ((m₀ + 1 : ℕ) : ℝ) - μ := by
    have h1 : (m : ℝ) = ((m₀ + 1 : ℕ) : ℝ) + (k : ℝ) := by exact_mod_cast hm_eq
    linarith
  simp only [temperedDerivLeft_def, smul_eq_mul, riemannLiouvilleDerivOrder_def]
  rw [hm₀_eq, hm_eq, add_comm (m₀ + 1) k, iteratedDeriv_eq_iterate, Function.iterate_add_apply,
    ← iteratedDeriv_eq_iterate, ← iteratedDeriv_eq_iterate]
  have hev : (iteratedDeriv (m₀ + 1) (riemannLiouvilleIntegral ((m₀ + 1 : ℕ) - μ) 0
        (fun t : ℝ ↦ Real.exp (lam * t) * genLaguerreFun (-μ) lam n t))) =ᶠ[𝓝 x]
      fun y : ℝ ↦ hnab μ μ n * (Polynomial.genLaguerre ℝ 0 n).eval (2 * lam * y) := by
    filter_upwards [Ioi_mem_nhds hx] with y (hy : 0 < y)
    have hstep := temperedDerivLeft_genLaguerreFun (m₀ + 1) hμ hμ_lt le_rfl hlam n hy
    simp only [temperedDerivLeft_def, smul_eq_mul, riemannLiouvilleDerivOrder_def, sub_self,
      genLaguerreFun_of_nonneg le_rfl] at hstep
    have hmul := congrArg (fun z : ℝ ↦ Real.exp (lam * y) * z) hstep
    rw [← mul_assoc, ← Real.exp_add, show lam * y + -(lam * y) = 0 by ring, Real.exp_zero,
      one_mul] at hmul
    rw [hmul]
    calc Real.exp (lam * y) * (hnab μ μ n * (Real.exp (-lam * y) *
            (Polynomial.genLaguerre ℝ 0 n).eval (2 * lam * y)))
        = hnab μ μ n * ((Real.exp (lam * y) * Real.exp (-lam * y)) *
            (Polynomial.genLaguerre ℝ 0 n).eval (2 * lam * y)) := by ring
      _ = hnab μ μ n * (Polynomial.genLaguerre ℝ 0 n).eval (2 * lam * y) := by
          rw [← Real.exp_add, show lam * y + -lam * y = 0 by ring, Real.exp_zero, one_mul]
  rw [hev.iteratedDeriv_eq k, iteratedDeriv_const_mul_field]
  have hcomp : iteratedDeriv k
        (fun y : ℝ ↦ (Polynomial.genLaguerre ℝ 0 n).eval (2 * lam * y)) x =
      (2 * lam) ^ k * (-1 : ℝ) ^ k *
        (Polynomial.genLaguerre ℝ (k : ℝ) (n - k)).eval (2 * lam * x) := by
    rw [iteratedDeriv_comp_mul_left k (2 * lam) (fun y ↦ (Polynomial.genLaguerre ℝ 0 n).eval y) x,
      smul_eq_mul, Polynomial.iteratedDeriv_eval_genLaguerre_of_le 0 hkn, zero_add]
    ring
  rw [hcomp, genLaguerreFun_of_nonneg (Nat.cast_nonneg k)]
  rw [show (-2 * lam) ^ k = (-1 : ℝ) ^ k * (2 * lam) ^ k by rw [← mul_pow]; congr 1; ring]
  rw [neg_mul]
  ring

/-- **Lemma 3.2 (compiled counter Lemma 3.4, Eq. (3.7), `final_submitted.tex:1184–1201`)**:
right-sided tempered fractional integral of $\mathcal{L}_n^{(\nu, \lambda)}(x)$ for $\mu > 0$,
$\nu \ge \mu$, $\lambda > 0$, and $x \in \mathbb{R}$:
${}_x\mathrm{I}_\infty^{\mu, \lambda} \{\mathcal{L}_n^{(\nu, \lambda)}\}(x) =
(2\lambda)^{-\mu} \mathcal{L}_n^{(\nu - \mu, \lambda)}(x)$. -/
theorem temperedIntegralRightInf_genLaguerreFun {μ ν lam : ℝ} (hμ : 0 < μ) (hνμ : μ ≤ ν)
    (hlam : 0 < lam) (n : ℕ) (x : ℝ) :
    temperedIntegralRightInf μ lam (genLaguerreFun ν lam n) x =
      (2 * lam) ^ (-μ) * genLaguerreFun (ν - μ) lam n x := by
  have h2lam : 0 < 2 * lam := by positivity
  have hν : 0 ≤ ν := hμ.le.trans hνμ
  have heq : (fun t : ℝ ↦ Real.exp (-(lam * t)) * genLaguerreFun ν lam n t) =
      fun t : ℝ ↦ (fun s : ℝ ↦ Real.exp (-s) *
        (Polynomial.genLaguerre ℝ ν n).eval s) (2 * lam * t) := by
    ext t
    rw [genLaguerreFun_of_nonneg hν, ← mul_assoc, ← Real.exp_add]
    congr 2; ring
  simp only [temperedIntegralRightInf_def, smul_eq_mul]
  rw [heq,
    riemannLiouvilleIntegralRightInf_comp_mul h2lam
      (fun s ↦ Real.exp (-s) * (Polynomial.genLaguerre ℝ ν n).eval s),
    smul_eq_mul, riemannLiouvilleIntegralRightInf_exp_neg_mul_genLaguerre hμ ν n (2 * lam * x),
    genLaguerreFun_of_nonneg (sub_nonneg.mpr hνμ)]
  calc Real.exp (lam * x) * ((2 * lam) ^ (-μ) * (Real.exp (-(2 * lam * x)) *
          (Polynomial.genLaguerre ℝ (ν - μ) n).eval (2 * lam * x)))
      = (2 * lam) ^ (-μ) * ((Real.exp (lam * x) * Real.exp (-(2 * lam * x))) *
          (Polynomial.genLaguerre ℝ (ν - μ) n).eval (2 * lam * x)) := by ring
    _ = (2 * lam) ^ (-μ) * (Real.exp (-lam * x) *
          (Polynomial.genLaguerre ℝ (ν - μ) n).eval (2 * lam * x)) := by
        rw [← Real.exp_add, show lam * x + -(2 * lam * x) = -lam * x by ring]

/-- **Lemma 3.2 (compiled counter Lemma 3.4, Eq. (3.8), `final_submitted.tex:1184–1201`)**:
right-sided tempered fractional derivative of $\mathcal{L}_n^{(\nu, \lambda)}(x)$ for
$k \in \mathbb{N}$, $0 < \mu < k$, $\nu \ge 0$, $\lambda > 0$, and $x \in \mathbb{R}$:
${}_x\mathrm{D}_\infty^{k, \mu, \lambda} \{\mathcal{L}_n^{(\nu, \lambda)}\}(x) =
(2\lambda)^\mu \mathcal{L}_n^{(\mu + \nu, \lambda)}(x)$. -/
theorem temperedDerivRightInf_genLaguerreFun (k : ℕ) {μ ν lam : ℝ} (hμ0 : 0 < μ) (hμk : μ < k)
    (hν : 0 ≤ ν) (hlam : 0 < lam) (n : ℕ) (x : ℝ) :
    temperedDerivRightInf k μ lam (genLaguerreFun ν lam n) x =
      (2 * lam) ^ μ * genLaguerreFun (μ + ν) lam n x := by
  have h2lam : 0 < 2 * lam := by positivity
  have heq : (fun t : ℝ ↦ Real.exp (-(lam * t)) * genLaguerreFun ν lam n t) =
      fun t : ℝ ↦ (fun s : ℝ ↦ Real.exp (-s) *
        (Polynomial.genLaguerre ℝ ν n).eval s) (2 * lam * t) := by
    ext t
    rw [genLaguerreFun_of_nonneg hν, ← mul_assoc, ← Real.exp_add]
    congr 2; ring
  simp only [temperedDerivRightInf_def, smul_eq_mul]
  rw [heq,
    riemannLiouvilleDerivRightInfOrder_comp_mul h2lam
      (fun s ↦ Real.exp (-s) * (Polynomial.genLaguerre ℝ ν n).eval s),
    smul_eq_mul, riemannLiouvilleDerivRightInfOrder_exp_neg_mul_genLaguerre k hμk ν n (2 * lam * x),
    genLaguerreFun_of_nonneg (add_nonneg hμ0.le hν), add_comm μ ν]
  calc Real.exp (lam * x) * ((2 * lam) ^ μ * (Real.exp (-(2 * lam * x)) *
          (Polynomial.genLaguerre ℝ (ν + μ) n).eval (2 * lam * x)))
      = (2 * lam) ^ μ * ((Real.exp (lam * x) * Real.exp (-(2 * lam * x))) *
          (Polynomial.genLaguerre ℝ (ν + μ) n).eval (2 * lam * x)) := by ring
    _ = (2 * lam) ^ μ * (Real.exp (-lam * x) *
          (Polynomial.genLaguerre ℝ (ν + μ) n).eval (2 * lam * x)) := by
        rw [← Real.exp_add, show lam * x + -(2 * lam * x) = -lam * x by ring]

/-- **Theorem 3.1 (Eq. (3.9), `final_submitted.tex:1210–1219`)**: left integer-order tempered
differential of $\mathcal{L}_n^{(-\nu, \lambda)}(x)$ for $k \in \mathbb{N}$, $\nu \ge k$
($\nu > 0$), $\lambda > 0$, and $x > 0$:
$e^{-\lambda x} \frac{\mathrm{d}^k}{\mathrm{d}x^k}
\big\{e^{\lambda x} \mathcal{L}_n^{(-\nu, \lambda)}(x)\big\} =
\frac{\Gamma(n + \nu + 1)}{\Gamma(n + \nu - k + 1)} \mathcal{L}_n^{(k - \nu, \lambda)}(x)$. -/
theorem temperedDiffLeft_pow_genLaguerreFun (k : ℕ) {ν lam : ℝ} (hν0 : 0 < ν)
    (hkν : (k : ℝ) ≤ ν) (hlam : 0 < lam) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    Real.exp (-lam * x) *
        iteratedDeriv k (fun t : ℝ ↦ Real.exp (lam * t) * genLaguerreFun (-ν) lam n t) x =
      (Real.Gamma ((n : ℝ) + ν + 1) / Real.Gamma ((n : ℝ) + ν - (k : ℝ) + 1)) *
        genLaguerreFun ((k : ℝ) - ν) lam n x := by
  have h2lam : 0 < 2 * lam := by positivity
  have hev : (fun t : ℝ ↦ Real.exp (lam * t) * genLaguerreFun (-ν) lam n t) =ᶠ[𝓝 x]
      fun t : ℝ ↦ (2 * lam) ^ (-ν) *
        ((fun s : ℝ ↦ s ^ ν * (Polynomial.genLaguerre ℝ ν n).eval s) (2 * lam * t)) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    exact exp_mul_genLaguerreFun_neg hν0.le hlam ht n
  rw [hev.iteratedDeriv_eq k, iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_mul_left k (2 * lam)
      (fun s ↦ s ^ ν * (Polynomial.genLaguerre ℝ ν n).eval s) x,
    smul_eq_mul, Polynomial.iteratedDeriv_rpow_mul_genLaguerre_eq_gamma_div k n (by linarith)
      (mul_pos h2lam hx)]
  have hνk0 : 0 ≤ ν - (k : ℝ) := sub_nonneg.mpr hkν
  rw [show (k : ℝ) - ν = -(ν - (k : ℝ)) by ring, genLaguerreFun_neg_eq_rpow_mul hνk0,
    genLaguerreFun_of_nonneg hνk0]
  have hpow : x ^ (ν - (k : ℝ)) =
      (2 * lam) ^ (-ν) * (2 * lam) ^ k * (2 * lam * x) ^ (ν - (k : ℝ)) := by
    rw [Real.mul_rpow h2lam.le hx.le, ← mul_assoc, ← Real.rpow_natCast (2 * lam) k,
      ← Real.rpow_add h2lam, ← Real.rpow_add h2lam,
      show -ν + (k : ℝ) + (ν - (k : ℝ)) = 0 by ring, Real.rpow_zero, one_mul]
  rw [show ν + (n : ℝ) + 1 = (n : ℝ) + ν + 1 by ring,
    show ν + (n : ℝ) - (k : ℝ) + 1 = (n : ℝ) + ν - (k : ℝ) + 1 by ring]
  calc Real.exp (-lam * x) * ((2 * lam) ^ (-ν) * ((2 * lam) ^ k *
          (Real.Gamma ((n : ℝ) + ν + 1) / Real.Gamma ((n : ℝ) + ν - (k : ℝ) + 1) *
            (2 * lam * x) ^ (ν - (k : ℝ)) *
            (Polynomial.genLaguerre ℝ (ν - (k : ℝ)) n).eval (2 * lam * x))))
      = (Real.Gamma ((n : ℝ) + ν + 1) / Real.Gamma ((n : ℝ) + ν - (k : ℝ) + 1)) *
          (((2 * lam) ^ (-ν) * (2 * lam) ^ k * (2 * lam * x) ^ (ν - (k : ℝ))) *
            (Real.exp (-lam * x) *
              (Polynomial.genLaguerre ℝ (ν - (k : ℝ)) n).eval (2 * lam * x))) := by ring
    _ = _ := by rw [← hpow]

/-- Right integer-order tempered differential of $\mathcal{L}_n^{(-\nu, \lambda)}(x)$:
for $k \in \mathbb{N}$, $\nu \ge k$ ($\nu > 0$), $\lambda > 0$, and $x > 0$,
$e^{\lambda x} (-1)^k \frac{\mathrm{d}^k}{\mathrm{d}x^k}
\big\{e^{-\lambda x} \mathcal{L}_n^{(-\nu, \lambda)}(x)\big\} =
(-1)^k \frac{\Gamma(n + k + 1)}{\Gamma(n + 1)} \mathcal{L}_{n + k}^{(k - \nu, \lambda)}(x)$. -/
theorem temperedDiffRight_pow_genLaguerreFun (k : ℕ) {ν lam : ℝ} (hν0 : 0 < ν)
    (hkν : (k : ℝ) ≤ ν) (hlam : 0 < lam) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    Real.exp (lam * x) * (-1 : ℝ) ^ k *
        iteratedDeriv k (fun t : ℝ ↦ Real.exp (-lam * t) * genLaguerreFun (-ν) lam n t) x =
      (-1 : ℝ) ^ k * (Real.Gamma ((n + k : ℕ) + 1) / Real.Gamma ((n : ℝ) + 1)) *
        genLaguerreFun ((k : ℝ) - ν) lam (n + k) x := by
  have h2lam : 0 < 2 * lam := by positivity
  have hev : (fun t : ℝ ↦ Real.exp (-lam * t) * genLaguerreFun (-ν) lam n t) =ᶠ[𝓝 x]
      fun t : ℝ ↦ (2 * lam) ^ (-ν) *
        ((fun s : ℝ ↦ s ^ ν * Real.exp (-s) *
          (Polynomial.genLaguerre ℝ ν n).eval s) (2 * lam * t)) := by
    filter_upwards [Ioi_mem_nhds hx] with t (ht : 0 < t)
    rw [genLaguerreFun_neg_of_pos hν0]
    have hpow : t ^ ν = (2 * lam) ^ (-ν) * (2 * lam * t) ^ ν := by
      rw [Real.mul_rpow h2lam.le ht.le, ← mul_assoc, ← Real.rpow_add h2lam, neg_add_cancel,
        Real.rpow_zero, one_mul]
    calc Real.exp (-lam * t) * (t ^ ν * Real.exp (-lam * t) *
            (Polynomial.genLaguerre ℝ ν n).eval (2 * lam * t))
        = (Real.exp (-lam * t) * Real.exp (-lam * t)) *
            (t ^ ν * (Polynomial.genLaguerre ℝ ν n).eval (2 * lam * t)) := by ring
      _ = Real.exp (-(2 * lam * t)) * (((2 * lam) ^ (-ν) * (2 * lam * t) ^ ν) *
            (Polynomial.genLaguerre ℝ ν n).eval (2 * lam * t)) := by
          rw [← Real.exp_add, show -lam * t + -lam * t = -(2 * lam * t) by ring, hpow]
      _ = _ := by ring
  rw [hev.iteratedDeriv_eq k, iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_mul_left k (2 * lam)
      (fun s ↦ s ^ ν * Real.exp (-s) * (Polynomial.genLaguerre ℝ ν n).eval s) x,
    smul_eq_mul, Polynomial.iteratedDeriv_rpow_mul_exp_neg_mul_genLaguerre k n ν (mul_pos h2lam hx)]
  have hνk0 : 0 ≤ ν - (k : ℝ) := sub_nonneg.mpr hkν
  rw [show (k : ℝ) - ν = -(ν - (k : ℝ)) by ring, genLaguerreFun_neg_eq_rpow_mul hνk0,
    genLaguerreFun_of_nonneg hνk0, Real.Gamma_nat_eq_factorial (n + k),
    Real.Gamma_nat_eq_factorial n]
  have hpow : x ^ (ν - (k : ℝ)) =
      (2 * lam) ^ (-ν) * (2 * lam) ^ k * (2 * lam * x) ^ (ν - (k : ℝ)) := by
    rw [Real.mul_rpow h2lam.le hx.le, ← mul_assoc, ← Real.rpow_natCast (2 * lam) k,
      ← Real.rpow_add h2lam, ← Real.rpow_add h2lam,
      show -ν + (k : ℝ) + (ν - (k : ℝ)) = 0 by ring, Real.rpow_zero, one_mul]
  calc Real.exp (lam * x) * (-1 : ℝ) ^ k * ((2 * lam) ^ (-ν) * ((2 * lam) ^ k *
          (((n + k)! : ℝ) / (n ! : ℝ) * (2 * lam * x) ^ (ν - (k : ℝ)) *
            Real.exp (-(2 * lam * x)) *
            (Polynomial.genLaguerre ℝ (ν - (k : ℝ)) (n + k)).eval (2 * lam * x))))
      = (-1 : ℝ) ^ k * (((n + k)! : ℝ) / (n ! : ℝ)) *
          (((2 * lam) ^ (-ν) * (2 * lam) ^ k * (2 * lam * x) ^ (ν - (k : ℝ))) *
            ((Real.exp (lam * x) * Real.exp (-(2 * lam * x))) *
              (Polynomial.genLaguerre ℝ (ν - (k : ℝ)) (n + k)).eval (2 * lam * x))) := by
        ring
    _ = _ := by
        rw [← hpow, ← Real.exp_add, show lam * x + -(2 * lam * x) = -lam * x by ring]

end TemperedLaguerreRules

section SturmLiouville

/-- Negative-index fractional Sturm–Liouville eigenvalue
$\lambda_{n, -}^{s, \nu} := (2\lambda)^s h_n^{\nu, s}$. -/
def glfSturmLiouvilleEigNeg (lam s ν : ℝ) (n : ℕ) : ℝ :=
  (2 * lam) ^ s * hnab ν s n

/-- Unapplied definitional expansion of `glfSturmLiouvilleEigNeg`. -/
theorem glfSturmLiouvilleEigNeg_def (lam s ν : ℝ) :
    glfSturmLiouvilleEigNeg lam s ν = fun n ↦ (2 * lam) ^ s * hnab ν s n := by rfl

@[simp]
theorem glfSturmLiouvilleEigNeg_apply (lam s ν : ℝ) (n : ℕ) :
    glfSturmLiouvilleEigNeg lam s ν n = (2 * lam) ^ s * hnab ν s n := by rfl

/-- Positive-index fractional Sturm–Liouville eigenvalue
$\lambda_{n, +}^{s, \nu} := (2\lambda)^s h_n^{\nu + s, s}$. -/
def glfSturmLiouvilleEigPos (lam s ν : ℝ) (n : ℕ) : ℝ :=
  (2 * lam) ^ s * hnab (ν + s) s n

/-- Unapplied definitional expansion of `glfSturmLiouvilleEigPos`. -/
theorem glfSturmLiouvilleEigPos_def (lam s ν : ℝ) :
    glfSturmLiouvilleEigPos lam s ν = fun n ↦ (2 * lam) ^ s * hnab (ν + s) s n := by rfl

@[simp]
theorem glfSturmLiouvilleEigPos_apply (lam s ν : ℝ) (n : ℕ) :
    glfSturmLiouvilleEigPos lam s ν n = (2 * lam) ^ s * hnab (ν + s) s n := by rfl

private lemma temperedDerivRightInf_congr_Ioi (k : ℕ) (s lam : ℝ) {a x : ℝ} (hax : a < x)
    {f g : ℝ → ℝ} (hfg : Set.EqOn f g (Ioi a)) :
    temperedDerivRightInf k s lam f x = temperedDerivRightInf k s lam g x := by
  rw [temperedDerivRightInf_def, temperedDerivRightInf_def, riemannLiouvilleDerivRightInfOrder_def,
    riemannLiouvilleDerivRightInfOrder_def]
  congr 2
  refine Filter.EventuallyEq.iteratedDeriv_eq (𝕜 := ℝ) k ?_
  filter_upwards [Ioi_mem_nhds hax] with z hz
  refine riemannLiouvilleIntegralRightInf_congr fun t ht ↦ ?_
  rw [hfg (hz.trans ht)]

/-- **Theorem 3.2 (Fractional Sturm–Liouville problem, Eq. (3.13),
`final_submitted.tex:1244–1254`)**: negative-index fractional Sturm–Liouville eigenfunction identity
for $\mathcal{L}_n^{(-\nu, \lambda)}$ on $(0, \infty)$ for $k \in \mathbb{N}$, $0 < s < k$,
$s \le \nu$, $\lambda > 0$, $n \in \mathbb{N}$, and $x > 0$:
$x^\nu {}_x\mathrm{D}_\infty^{k, s, \lambda}
\big\{y^{s - \nu} {}_0\mathrm{D}_y^{k, s, \lambda} \mathcal{L}_n^{(-\nu, \lambda)}(y)\big\}(x) =
\lambda_{n, -}^{s, \nu} \mathcal{L}_n^{(-\nu, \lambda)}(x)$. -/
theorem sturmLiouville_neg_genLaguerreFun (k : ℕ) {s ν lam : ℝ} (hs0 : 0 < s) (hsk : s < k)
    (hsν : s ≤ ν) (hlam : 0 < lam) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    x ^ ν * temperedDerivRightInf k s lam
        (fun y ↦ y ^ (s - ν) * temperedDerivLeft k s lam 0 (genLaguerreFun (-ν) lam n) y) x =
      glfSturmLiouvilleEigNeg lam s ν n * genLaguerreFun (-ν) lam n x := by
  have hν0 : 0 ≤ ν := hs0.le.trans hsν
  have hνs0 : 0 ≤ ν - s := sub_nonneg.mpr hsν
  have heq : Set.EqOn
      (fun y : ℝ ↦ y ^ (s - ν) * temperedDerivLeft k s lam 0 (genLaguerreFun (-ν) lam n) y)
      ((hnab ν s n) • genLaguerreFun (ν - s) lam n) (Ioi 0) := by
    intro y (hy : 0 < y)
    dsimp only
    rw [Pi.smul_apply, smul_eq_mul, temperedDerivLeft_genLaguerreFun k hs0 hsk hsν hlam n hy,
      show s - ν = -(ν - s) by ring, genLaguerreFun_neg_eq_rpow_mul hνs0]
    have hypow : y ^ (-(ν - s)) * y ^ (ν - s) = 1 := by
      rw [← Real.rpow_add hy, neg_add_cancel, Real.rpow_zero]
    calc y ^ (-(ν - s)) * (hnab ν s n * (y ^ (ν - s) * genLaguerreFun (ν - s) lam n y))
        = hnab ν s n * ((y ^ (-(ν - s)) * y ^ (ν - s)) * genLaguerreFun (ν - s) lam n y) := by ring
      _ = hnab ν s n * genLaguerreFun (ν - s) lam n y := by rw [hypow, one_mul]
  rw [temperedDerivRightInf_congr_Ioi k s lam hx heq, temperedDerivRightInf_smul, smul_eq_mul,
    temperedDerivRightInf_genLaguerreFun k hs0 hsk hνs0 hlam n x,
    show s + (ν - s) = ν by ring, glfSturmLiouvilleEigNeg_apply,
    genLaguerreFun_neg_eq_rpow_mul hν0]
  ring

/-- Guarded $(0, \infty)$-indicator formulation of the negative-index fractional Sturm–Liouville
eigenfunction identity for $\mathcal{L}_n^{(-\nu, \lambda)}$. -/
theorem sturmLiouville_neg_genLaguerreFun_ite (k : ℕ) {s ν lam : ℝ} (hs0 : 0 < s) (hsk : s < k)
    (hsν : s ≤ ν) (hlam : 0 < lam) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    x ^ ν * temperedDerivRightInf k s lam
        (fun y ↦ if 0 < y then
          y ^ (s - ν) * temperedDerivLeft k s lam 0 (genLaguerreFun (-ν) lam n) y else 0) x =
      glfSturmLiouvilleEigNeg lam s ν n * genLaguerreFun (-ν) lam n x := by
  have heq : Set.EqOn
      (fun y : ℝ ↦ if 0 < y then
        y ^ (s - ν) * temperedDerivLeft k s lam 0 (genLaguerreFun (-ν) lam n) y else 0)
      (fun y : ℝ ↦ y ^ (s - ν) * temperedDerivLeft k s lam 0 (genLaguerreFun (-ν) lam n) y)
      (Ioi 0) := fun y (hy : 0 < y) ↦ ite_eq_left hy
  rw [temperedDerivRightInf_congr_Ioi k s lam hx heq]
  exact sturmLiouville_neg_genLaguerreFun k hs0 hsk hsν hlam n hx

/-- **Theorem 3.2 (Fractional Sturm–Liouville problem, Eq. (3.14),
`final_submitted.tex:1244–1254`)**: positive-index fractional Sturm–Liouville eigenfunction identity
for $\mathcal{L}_n^{(\nu, \lambda)}$ on $(0, \infty)$ for $k \in \mathbb{N}$, $0 < s < k$,
$\nu \ge 0$, $\lambda > 0$, $n \in \mathbb{N}$, and $x > 0$:
$x^{-\nu} {}_0\mathrm{D}_x^{k, s, \lambda}
\big\{y^{s + \nu} {}_y\mathrm{D}_\infty^{k, s, \lambda} \mathcal{L}_n^{(\nu, \lambda)}(y)\big\}(x) =
\lambda_{n, +}^{s, \nu} \mathcal{L}_n^{(\nu, \lambda)}(x)$. -/
theorem sturmLiouville_pos_genLaguerreFun (k : ℕ) {s ν lam : ℝ} (hs0 : 0 < s) (hsk : s < k)
    (hν : 0 ≤ ν) (hlam : 0 < lam) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    x ^ (-ν) * temperedDerivLeft k s lam 0
        (fun y ↦ y ^ (s + ν) * temperedDerivRightInf k s lam (genLaguerreFun ν lam n) y) x =
      glfSturmLiouvilleEigPos lam s ν n * genLaguerreFun ν lam n x := by
  have hsν0 : 0 ≤ ν + s := by linarith
  have hfun : (fun y : ℝ ↦ y ^ (s + ν) *
        temperedDerivRightInf k s lam (genLaguerreFun ν lam n) y) =
      ((2 * lam) ^ s) • genLaguerreFun (-(ν + s)) lam n := by
    ext y
    rw [Pi.smul_apply, smul_eq_mul, temperedDerivRightInf_genLaguerreFun k hs0 hsk hν hlam n y,
      add_comm s ν, genLaguerreFun_neg_eq_rpow_mul hsν0]
    ring
  rw [hfun, temperedDerivLeft_smul, smul_eq_mul,
    temperedDerivLeft_genLaguerreFun k hs0 hsk (by linarith : s ≤ ν + s) hlam n hx,
    show s - (ν + s) = -ν by ring, genLaguerreFun_neg_eq_rpow_mul hν,
    glfSturmLiouvilleEigPos_apply]
  have hxpow : x ^ (-ν) * x ^ ν = 1 := by
    rw [← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero]
  calc x ^ (-ν) * ((2 * lam) ^ s * (hnab (ν + s) s n * (x ^ ν * genLaguerreFun ν lam n x)))
      = (2 * lam) ^ s * hnab (ν + s) s n * ((x ^ (-ν) * x ^ ν) * genLaguerreFun ν lam n x) := by
        ring
    _ = (2 * lam) ^ s * hnab (ν + s) s n * genLaguerreFun ν lam n x := by rw [hxpow, one_mul]

/-- Asymptotic growth $\lambda_{n, -}^{s, \nu} / (2\lambda n)^s \to 1$ as $n \to \infty$ for
$\lambda > 0$ and fixed $s, \nu \in \mathbb{R}$. -/
theorem tendsto_glfSturmLiouvilleEigNeg_div {lam : ℝ} (hlam : 0 < lam) (s ν : ℝ) :
    Tendsto (fun n : ℕ ↦ glfSturmLiouvilleEigNeg lam s ν n / (2 * lam * (n : ℝ)) ^ s)
      atTop (𝓝 1) := by
  have h2lam : 0 < 2 * lam := by positivity
  have h2s_ne : (2 * lam) ^ s ≠ 0 := (Real.rpow_pos_of_pos h2lam s).ne'
  have heq : ∀ n : ℕ,
      (Real.Gamma ((n : ℝ) + (1 + ν)) / Real.Gamma ((n : ℝ) + (1 + ν - s))) /
          (n : ℝ) ^ ((1 + ν) - (1 + ν - s)) =
        glfSturmLiouvilleEigNeg lam s ν n / (2 * lam * (n : ℝ)) ^ s := by
    intro n
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    rw [glfSturmLiouvilleEigNeg_apply, hnab_def, Real.mul_rpow h2lam.le hn0,
      show (1 + ν) - (1 + ν - s) = s by ring,
      show (n : ℝ) + (1 + ν) = (n : ℝ) + 1 + ν by ring,
      show (n : ℝ) + (1 + ν - s) = (n : ℝ) + 1 + ν - s by ring,
      mul_div_mul_left _ _ h2s_ne]
  exact (tendsto_gamma_ratio_div_rpow (1 + ν) (1 + ν - s)).congr heq

/-- Asymptotic growth $\lambda_{n, +}^{s, \nu} / (2\lambda n)^s \to 1$ as $n \to \infty$ for
$\lambda > 0$ and fixed $s, \nu \in \mathbb{R}$. -/
theorem tendsto_glfSturmLiouvilleEigPos_div {lam : ℝ} (hlam : 0 < lam) (s ν : ℝ) :
    Tendsto (fun n : ℕ ↦ glfSturmLiouvilleEigPos lam s ν n / (2 * lam * (n : ℝ)) ^ s)
      atTop (𝓝 1) :=
  tendsto_glfSturmLiouvilleEigNeg_div hlam s (ν + s)

/-- Classical $s = 1$, $\lambda = 1/2$ specialization of $\lambda_{n, -}^{s, \nu}$ for $\nu > 0$:
$\lambda_{n, -}^{1, \nu} = n + \nu$. -/
theorem glfSturmLiouvilleEigNeg_one_half {ν : ℝ} (hν : 0 < ν) (n : ℕ) :
    glfSturmLiouvilleEigNeg (1 / 2) 1 ν n = (n : ℝ) + ν := by
  have hnν : 0 < (n : ℝ) + ν := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hG : Real.Gamma ((n : ℝ) + ν) ≠ 0 := (Real.Gamma_pos_of_pos hnν).ne'
  rw [glfSturmLiouvilleEigNeg_apply, show (2 : ℝ) * (1 / 2) = 1 by ring, Real.one_rpow, one_mul,
    hnab_def, show (n : ℝ) + 1 + ν - 1 = (n : ℝ) + ν by ring,
    show (n : ℝ) + 1 + ν = ((n : ℝ) + ν) + 1 by ring, Real.Gamma_add_one hnν.ne',
    mul_div_cancel_right₀ _ hG]

/-- Classical $s = 1$, $\lambda = 1/2$ specialization of $\lambda_{n, +}^{s, \nu}$ for $\nu > -1$:
$\lambda_{n, +}^{1, \nu} = n + \nu + 1$. -/
theorem glfSturmLiouvilleEigPos_one_half {ν : ℝ} (hν : -1 < ν) (n : ℕ) :
    glfSturmLiouvilleEigPos (1 / 2) 1 ν n = (n : ℝ) + ν + 1 := by
  simpa [add_assoc] using glfSturmLiouvilleEigNeg_one_half (by linarith : 0 < ν + 1) n

end SturmLiouville

end Papers.arxiv_1703_04942
