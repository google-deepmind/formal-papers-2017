module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anderson L. A. de Araujo, Abílio Lemos,
   Alexandre M. Alves, "Conditions to the existence of center in planar systems and center for
   Abel equations", arXiv:1707.02664 (v1), https://arxiv.org/abs/1707.02664. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.ODE.Gronwall

/-!
# Planar Homogeneous Perturbations of the Linear Center and Cherkas Transformation

This module formalizes under standard Lean axioms the planar polynomial vector fields, polar
coordinate reduction, Cherkas diffeomorphism onto the associated cubic Abel differential equation,
trigonometric parity propagation, and explicit polynomial examples studied by de Araujo, Lemos,
and Alves.

For bivariate polynomials $P, Q \in \mathbb{R}[x, y]$ homogeneous of degree $n$, we consider the
planar differential system
$$\dot{x} = -y + P(x, y), \qquad \dot{y} = x + Q(x, y),$$
its polar-coordinate functions $A(\theta)$ and $B(\theta)$, and Cherkas's transformation
$\gamma = r^{n - 1} / (1 + B(\theta) r^{n - 1})$ mapping the region
$\{(r, \theta) : r > 0,\ 1 + B(\theta) r^{n - 1} > 0\}$ diffeomorphically onto
$\{(\gamma, \theta) : \gamma > 0,\ 1 - B(\theta) \gamma > 0\}$ and converting the polar
differential equation into the scalar Abel equation
$$\frac{d\gamma}{d\theta} = f(\theta) \gamma^3 + g(\theta) \gamma^2,$$
with $f(\theta) = -(n - 1) A(\theta) B(\theta)$ and
$g(\theta) = (n - 1) A(\theta) - B'(\theta)$.

## Main declarations

* `Papers.arxiv_1707_02664.planarEval`, `Papers.arxiv_1707_02664.planarSystemField`:
  evaluation of bivariate polynomials on $\mathbb{R}^2$ and the perturbed linear-center vector
  field $(-y + P(x, y),\, x + Q(x, y))$.
* `Papers.arxiv_1707_02664.IsPlanarTrajectory`,
  `Papers.arxiv_1707_02664.eq_of_isPlanarTrajectory_of_eq_at`,
  `Papers.arxiv_1707_02664.IsClosedPlanarOrbit`,
  `Papers.arxiv_1707_02664.exists_ne_of_polar_winding`,
  `Papers.arxiv_1707_02664.HasPlanarCenterAtOrigin`,
  `Papers.arxiv_1707_02664.HasPlanarFocusAtOrigin`:
  trajectories, global Grönwall uniqueness, non-constant closed orbits with nonzero polar winding,
  and center and focus properties at the origin.
* `Papers.arxiv_1707_02664.trigEval`, `Papers.arxiv_1707_02664.polarA`,
  `Papers.arxiv_1707_02664.polarB`, `Papers.arxiv_1707_02664.cherkasF`,
  `Papers.arxiv_1707_02664.cherkasG`:
  trigonometric polynomial restrictions and Cherkas Abel coefficients, together with homogeneity
  scaling (`Papers.arxiv_1707_02664.planarEval_polar_of_isHomogeneous`), `[0, 2π]` reflection
  characterizations (`Papers.arxiv_1707_02664.odd_iff_two_pi_sub`,
  `Papers.arxiv_1707_02664.even_iff_two_pi_sub`), parity propagation, and vanishing mean of
  $A(\theta)$ (`Papers.arxiv_1707_02664.integral_polarA_two_pi_eq_zero`).
* `Papers.arxiv_1707_02664.polarRegion`, `Papers.arxiv_1707_02664.cherkasImage`,
  `Papers.arxiv_1707_02664.cherkasMap`, `Papers.arxiv_1707_02664.cherkasInv`,
  `Papers.arxiv_1707_02664.bijOn_cherkasMap`,
  `Papers.arxiv_1707_02664.hasDerivAt_cherkas_of_polar`,
  `Papers.arxiv_1707_02664.hasDerivAt_polar_of_cherkas`:
  smoothness, bijectivity, and pointwise differential equivalence of Cherkas's transformation.
* `Papers.arxiv_1707_02664.polarA_mul_X1_neg_mul_X0`,
  `Papers.arxiv_1707_02664.polarB_mul_X1_neg_mul_X0`,
  `Papers.arxiv_1707_02664.odd_trigEval_of_odd_y_support`:
  identities and opposite-parity properties for systems with $P = y R$, $Q = -x R$.
* `Papers.arxiv_1707_02664.ex1P`, `Papers.arxiv_1707_02664.ex1Q`,
  `Papers.arxiv_1707_02664.example1_4_wronskian_eq`,
  `Papers.arxiv_1707_02664.example1_4_satisfies_llz_condition`,
  `Papers.arxiv_1707_02664.repairedEx1P`, `Papers.arxiv_1707_02664.repairedEx1Q`,
  `Papers.arxiv_1707_02664.repaired_example1_4_not_llz`:
  exact Wronskian calculation for the cubic example and its repaired non-proportional counterpart.

## Source correspondence

* Equations (1.2)–(1.7) and (1.8) (Sections 1.1–1.2) and Remark 1.5:
  `planarSystemField`, `HasPlanarCenterAtOrigin`, `HasPlanarFocusAtOrigin`, `polarA`, `polarB`,
  `cherkasMap`, `cherkasInv`, `cherkasF`, `cherkasG`, `hasDerivAt_cherkas_of_polar`,
  `hasDerivAt_polar_of_cherkas`.
* Section 2.4 parity step in the proof of Theorem 1.1 and Remark 1.5:
  `odd_polarA`, `even_polarB`, `odd_deriv_polarB`, `odd_cherkasF`, `odd_cherkasG`,
  `odd_cherkasF_pi_add`, `odd_cherkasG_pi_add`, `integral_polarA_two_pi_eq_zero`.
* Example 1.2 (Equation (1.9)): `odd_trigEval_C_mul_X0_pow_mul_X1_pow`,
  `even_trigEval_C_mul_X0_pow_mul_X1_pow`.
* Example 1.3 (Equations (1.10)–(1.12)): `polarA_mul_X1_neg_mul_X0`,
  `polarB_mul_X1_neg_mul_X0`, `cherkasF_mul_X1_neg_mul_X0`, `odd_trigEval_of_odd_y_support`.
* Example 1.4 and condition (1.13): `ex1P`, `ex1Q`, `cherkasG_ex1`,
  `example1_4_wronskian_eq`, `example1_4_satisfies_llz_condition`, `repairedEx1P`, `repairedEx1Q`,
  `repaired_example1_4_not_llz`.

## Formalization notes

In Example 1.4 (`arXiv:1707.02664v1`, lines 281–298), for the cubic system
$\dot{x} = -y + 2 x^2 y$, $\dot{y} = x + x y^2$ ($n = 3$), the Cherkas coefficients satisfy
$g(\theta) = 6 \cos^3\theta \sin\theta$ and
$f(\theta) = 2 \cos^3\theta \sin\theta (1 - \cos^4\theta)$, whose Wronskian is
$f'(\theta) g(\theta) - f(\theta) g'(\theta) = 48 \sin\theta \cos^9\theta -
48 \sin\theta \cos^{11}\theta = \frac{2}{9} g(\theta)^3$ identically
(`example1_4_wronskian_eq`, `example1_4_satisfies_llz_condition`), rather than the displayed
expression $-336 \sin\theta \cos^9\theta + 144 \sin\theta \cos^7\theta +
192 \sin\theta \cos^{11}\theta$. Changing the coefficient $2$ to $3$, i.e., taking
$P(x, y) = 3 x^2 y$ and $Q(x, y) = x y^2$ (`repairedEx1P`, `repairedEx1Q`), preserves degree-$3$
homogeneity and all parity hypotheses while genuinely violating $f' g - f g' = a g^3$ for every
$a \in \mathbb{R}$ (`repaired_example1_4_not_llz`). See `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1707_02664

/-! ### 1. Planar Polynomial Vector Fields, Trajectories, Closed Orbits, Centers, and Foci -/

/-- Evaluation of a bivariate real polynomial $P \in \mathbb{R}[x_0, x_1]$ at $z = (x, y)$ in
$\mathbb{R}^2$. -/
noncomputable def planarEval (P : MvPolynomial (Fin 2) ℝ) (z : ℝ × ℝ) : ℝ :=
  MvPolynomial.eval ![z.1, z.2] P

/-- Definitional unfolding of `planarEval`. -/
theorem planarEval_def (P : MvPolynomial (Fin 2) ℝ) (z : ℝ × ℝ) :
    planarEval P z = MvPolynomial.eval ![z.1, z.2] P := by rfl

@[simp] theorem planarEval_zero (z : ℝ × ℝ) : planarEval 0 z = 0 := by simp [planarEval]
@[simp] theorem planarEval_one (z : ℝ × ℝ) : planarEval 1 z = 1 := by simp [planarEval]

@[simp] theorem planarEval_add (P Q : MvPolynomial (Fin 2) ℝ) (z : ℝ × ℝ) :
    planarEval (P + Q) z = planarEval P z + planarEval Q z := by simp [planarEval]

@[simp] theorem planarEval_sub (P Q : MvPolynomial (Fin 2) ℝ) (z : ℝ × ℝ) :
    planarEval (P - Q) z = planarEval P z - planarEval Q z := by simp [planarEval]

@[simp] theorem planarEval_mul (P Q : MvPolynomial (Fin 2) ℝ) (z : ℝ × ℝ) :
    planarEval (P * Q) z = planarEval P z * planarEval Q z := by simp [planarEval]

@[simp] theorem planarEval_C (c : ℝ) (z : ℝ × ℝ) : planarEval (MvPolynomial.C c) z = c := by
  simp [planarEval]

@[simp] theorem planarEval_X_zero (z : ℝ × ℝ) : planarEval (MvPolynomial.X 0) z = z.1 := by
  simp [planarEval]

@[simp] theorem planarEval_X_one (z : ℝ × ℝ) : planarEval (MvPolynomial.X 1) z = z.2 := by
  simp [planarEval]

@[simp] theorem planarEval_neg (P : MvPolynomial (Fin 2) ℝ) (z : ℝ × ℝ) :
    planarEval (-P) z = -planarEval P z := by simp [planarEval]

@[simp] theorem planarEval_pow (P : MvPolynomial (Fin 2) ℝ) (k : ℕ) (z : ℝ × ℝ) :
    planarEval (P ^ k) z = planarEval P z ^ k := by simp [planarEval]

/-- Evaluation of any bivariate polynomial on $\mathbb{R}^2$ is real-analytic, hence $C^\infty$. -/
theorem contDiff_planarEval (P : MvPolynomial (Fin 2) ℝ) :
    ContDiff ℝ ⊤ (planarEval P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    change ContDiff ℝ ⊤ (fun z : ℝ × ℝ ↦ planarEval (MvPolynomial.C a) z)
    simp only [planarEval_C]; exact contDiff_const
  | add p q hp hq =>
    change ContDiff ℝ ⊤ (fun z : ℝ × ℝ ↦ planarEval (p + q) z)
    simp only [planarEval_add]; exact hp.add hq
  | mul_X p i hp =>
    fin_cases i
    · change ContDiff ℝ ⊤ (fun z : ℝ × ℝ ↦ planarEval (p * MvPolynomial.X 0) z)
      simp only [planarEval_mul, planarEval_X_zero]; exact hp.mul contDiff_fst
    · change ContDiff ℝ ⊤ (fun z : ℝ × ℝ ↦ planarEval (p * MvPolynomial.X 1) z)
      simp only [planarEval_mul, planarEval_X_one]; exact hp.mul contDiff_snd

/-- Every $C^\infty$ map between finite-dimensional real normed spaces is Lipschitz on each bounded
set, since bounded sets sit inside compact convex closed balls. -/
private lemma exists_lipschitzOnWith_of_contDiff {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiff ℝ ⊤ f) {s : Set E} (hs : Bornology.IsBounded s) :
    ∃ K : NNReal, LipschitzOnWith K f s := by
  obtain ⟨R, hR⟩ := hs.subset_closedBall (0 : E)
  obtain ⟨K, hK⟩ := hf.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall (0 : E) R) (isCompact_closedBall (0 : E) R)
  exact ⟨K, hK.mono hR⟩

/-- Every bivariate polynomial evaluation map is Lipschitz on each bounded subset of
$\mathbb{R}^2$. -/
theorem exists_lipschitzOnWith_planarEval (P : MvPolynomial (Fin 2) ℝ)
    {s : Set (ℝ × ℝ)} (hs : Bornology.IsBounded s) :
    ∃ K : NNReal, LipschitzOnWith K (planarEval P) s :=
  exists_lipschitzOnWith_of_contDiff (contDiff_planarEval P) hs

/-- The planar polynomial vector field $(-y + P(x, y),\, x + Q(x, y))$ on $\mathbb{R}^2$
representing a perturbation of the linear center $(-y, x)$ by polynomials $P$ and $Q$. -/
noncomputable def planarSystemField (P Q : MvPolynomial (Fin 2) ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (-z.2 + planarEval P z, z.1 + planarEval Q z)

/-- Definitional unfolding of `planarSystemField`. -/
theorem planarSystemField_def (P Q : MvPolynomial (Fin 2) ℝ) (z : ℝ × ℝ) :
    planarSystemField P Q z = (-z.2 + planarEval P z, z.1 + planarEval Q z) := by rfl

@[simp] theorem planarSystemField_fst (P Q : MvPolynomial (Fin 2) ℝ) (z : ℝ × ℝ) :
    (planarSystemField P Q z).1 = -z.2 + planarEval P z := by rfl

@[simp] theorem planarSystemField_snd (P Q : MvPolynomial (Fin 2) ℝ) (z : ℝ × ℝ) :
    (planarSystemField P Q z).2 = z.1 + planarEval Q z := by rfl

/-- The planar polynomial vector field `planarSystemField P Q` is real-analytic, hence
$C^\infty$. -/
theorem contDiff_planarSystemField (P Q : MvPolynomial (Fin 2) ℝ) :
    ContDiff ℝ ⊤ (planarSystemField P Q) :=
  (contDiff_snd.neg.add (contDiff_planarEval P)).prodMk
    (contDiff_fst.add (contDiff_planarEval Q))

/-- A homogeneous polynomial of positive degree $n > 0$ vanishes at the origin in $\mathbb{R}^2$. -/
private lemma planarEval_zero_point_of_isHomogeneous {n : ℕ} {P : MvPolynomial (Fin 2) ℝ}
    (hn : 0 < n) (hP : P.IsHomogeneous n) :
    planarEval P (0, 0) = 0 := by
  rw [planarEval, MvPolynomial.eval_eq]
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  have hdeg : n = ∑ i ∈ d.support, d i := hP.degree_eq_sum_deg_support hd
  obtain ⟨i, hi, hdi⟩ : ∃ i ∈ d.support, 0 < d i := by
    by_contra! hall
    have hsum : ∑ i ∈ d.support, d i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ Nat.eq_zero_of_le_zero (hall i hi)
    omega
  have hprod : ∏ j ∈ d.support, (![(0 : ℝ), 0] j) ^ d j = 0 := by
    refine Finset.prod_eq_zero hi ?_
    have hv : ![(0 : ℝ), 0] i = 0 := by fin_cases i <;> rfl
    rw [hv, zero_pow hdi.ne']
  rw [hprod, mul_zero]

/-- When $P$ and $Q$ are homogeneous polynomials of positive degree $n$, the origin $(0, 0)$ is a
singular point of `planarSystemField P Q`. -/
theorem planarSystemField_zero_of_isHomogeneous {n : ℕ} {P Q : MvPolynomial (Fin 2) ℝ}
    (hn : 0 < n) (hP : P.IsHomogeneous n) (hQ : Q.IsHomogeneous n) :
    planarSystemField P Q (0, 0) = (0, 0) := by
  ext <;> simp [planarEval_zero_point_of_isHomogeneous hn hP,
    planarEval_zero_point_of_isHomogeneous hn hQ]

/-- A global trajectory $\gamma : \mathbb{R} \to \mathbb{R}^2$ of the planar polynomial differential
system $\dot{x} = -y + P(x, y)$, $\dot{y} = x + Q(x, y)$. -/
def IsPlanarTrajectory (P Q : MvPolynomial (Fin 2) ℝ) (γ : ℝ → ℝ × ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt γ (planarSystemField P Q (γ t)) t

/-- Definitional unfolding of `IsPlanarTrajectory`. -/
theorem isPlanarTrajectory_def (P Q : MvPolynomial (Fin 2) ℝ) (γ : ℝ → ℝ × ℝ) :
    IsPlanarTrajectory P Q γ = ∀ t : ℝ, HasDerivAt γ (planarSystemField P Q (γ t)) t := by rfl

@[simp, grind =]
theorem isPlanarTrajectory_iff {P Q : MvPolynomial (Fin 2) ℝ} {γ : ℝ → ℝ × ℝ} :
    IsPlanarTrajectory P Q γ ↔ ∀ t : ℝ, HasDerivAt γ (planarSystemField P Q (γ t)) t := Iff.rfl

/-- Componentwise characterization of trajectories of the planar polynomial system. -/
theorem isPlanarTrajectory_iff_components {P Q : MvPolynomial (Fin 2) ℝ} {γ : ℝ → ℝ × ℝ} :
    IsPlanarTrajectory P Q γ ↔
      ∀ t : ℝ, HasDerivAt (fun s ↦ (γ s).1) (-(γ t).2 + planarEval P (γ t)) t ∧
        HasDerivAt (fun s ↦ (γ s).2) ((γ t).1 + planarEval Q (γ t)) t :=
  ⟨fun h t ↦ ⟨(h t).fst, (h t).snd⟩, fun h t ↦ HasDerivAt.prodMk (h t).1 (h t).2⟩

/-- Autonomous time-translation invariance of trajectories of the planar polynomial system. -/
theorem IsPlanarTrajectory.comp_add_right {P Q : MvPolynomial (Fin 2) ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : IsPlanarTrajectory P Q γ) (t₀ : ℝ) :
    IsPlanarTrajectory P Q (fun t ↦ γ (t + t₀)) :=
  fun t ↦ (hγ (t + t₀)).comp_add_const t t₀

/-- Global uniqueness of trajectories of the planar polynomial system: two trajectories agreeing at
a single time $t_0$ coincide identically on $\mathbb{R}$. -/
theorem eq_of_isPlanarTrajectory_of_eq_at {P Q : MvPolynomial (Fin 2) ℝ} {γ₁ γ₂ : ℝ → ℝ × ℝ}
    (hγ₁ : IsPlanarTrajectory P Q γ₁) (hγ₂ : IsPlanarTrajectory P Q γ₂) {t₀ : ℝ}
    (h₀ : γ₁ t₀ = γ₂ t₀) : γ₁ = γ₂ := by
  ext t : 1
  let a : ℝ := min t₀ t
  let b : ℝ := max t₀ t
  have hc₁ : Continuous γ₁ := continuous_iff_continuousAt.mpr fun s ↦ (hγ₁ s).continuousAt
  have hc₂ : Continuous γ₂ := continuous_iff_continuousAt.mpr fun s ↦ (hγ₂ s).continuousAt
  have hbdd : Bornology.IsBounded (γ₁ '' Set.Icc a b ∪ γ₂ '' Set.Icc a b) :=
    (isCompact_Icc.image hc₁).isBounded.union (isCompact_Icc.image hc₂).isBounded
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_of_contDiff (contDiff_planarSystemField P Q) hbdd
  rw [lipschitzOnWith_iff_norm_sub_le] at hK
  exact sub_eq_zero.mp <| TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc
    (f := fun s ↦ γ₁ s - γ₂ s)
    (f' := fun s ↦ planarSystemField P Q (γ₁ s) - planarSystemField P Q (γ₂ s))
    (K := K) (a := a) (b := b) (c := t₀)
    (fun s _ ↦ ((hγ₁ s).sub (hγ₂ s)).hasDerivWithinAt)
    (fun s hs ↦ hK (Set.mem_union_left _ ⟨s, hs, rfl⟩) (Set.mem_union_right _ ⟨s, hs, rfl⟩))
    ⟨min_le_left t₀ t, le_max_left t₀ t⟩ (sub_eq_zero.mpr h₀) t
    ⟨min_le_right t₀ t, le_max_right t₀ t⟩

/-- A closed planar orbit surrounding the origin: a non-constant periodic trajectory
$\gamma : \mathbb{R} \to \mathbb{R}^2 \setminus \{(0, 0)\}$ admitting a continuous polar lift
$(r(t), \Theta(t))$ with $r(t) > 0$ everywhere and nonzero integer winding number around $(0, 0)$
over a positive period $T > 0$. -/
def IsClosedPlanarOrbit (P Q : MvPolynomial (Fin 2) ℝ) (γ : ℝ → ℝ × ℝ) : Prop :=
  IsPlanarTrajectory P Q γ ∧ (∃ t : ℝ, γ t ≠ γ 0) ∧
    ∃ T > 0, Function.Periodic γ T ∧
      ∃ r Θ : ℝ → ℝ, Continuous r ∧ Continuous Θ ∧ (∀ t : ℝ, 0 < r t) ∧
        (∀ t : ℝ, γ t = (r t * Real.cos (Θ t), r t * Real.sin (Θ t))) ∧
        ∃ k : ℤ, k ≠ 0 ∧ ∀ t : ℝ, Θ (t + T) = Θ t + (k : ℝ) * (2 * Real.pi)

/-- Definitional unfolding of `IsClosedPlanarOrbit`. -/
theorem isClosedPlanarOrbit_def (P Q : MvPolynomial (Fin 2) ℝ) (γ : ℝ → ℝ × ℝ) :
    IsClosedPlanarOrbit P Q γ =
      (IsPlanarTrajectory P Q γ ∧ (∃ t : ℝ, γ t ≠ γ 0) ∧
        ∃ T > 0, Function.Periodic γ T ∧
          ∃ r Θ : ℝ → ℝ, Continuous r ∧ Continuous Θ ∧ (∀ t : ℝ, 0 < r t) ∧
            (∀ t : ℝ, γ t = (r t * Real.cos (Θ t), r t * Real.sin (Θ t))) ∧
            ∃ k : ℤ, k ≠ 0 ∧ ∀ t : ℝ, Θ (t + T) = Θ t + (k : ℝ) * (2 * Real.pi)) := by rfl

@[simp, grind =]
theorem isClosedPlanarOrbit_iff {P Q : MvPolynomial (Fin 2) ℝ} {γ : ℝ → ℝ × ℝ} :
    IsClosedPlanarOrbit P Q γ ↔
      IsPlanarTrajectory P Q γ ∧ (∃ t : ℝ, γ t ≠ γ 0) ∧
        ∃ T > 0, Function.Periodic γ T ∧
          ∃ r Θ : ℝ → ℝ, Continuous r ∧ Continuous Θ ∧ (∀ t : ℝ, 0 < r t) ∧
            (∀ t : ℝ, γ t = (r t * Real.cos (Θ t), r t * Real.sin (Θ t))) ∧
            ∃ k : ℤ, k ≠ 0 ∧ ∀ t : ℝ, Θ (t + T) = Θ t + (k : ℝ) * (2 * Real.pi) := Iff.rfl

/-- Every closed planar orbit surrounding the origin avoids $(0, 0)$ at all times. -/
theorem IsClosedPlanarOrbit.ne_zero {P Q : MvPolynomial (Fin 2) ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : IsClosedPlanarOrbit P Q γ) (t : ℝ) : γ t ≠ (0, 0) := by
  obtain ⟨_, _, _, _, _, r, Θ, _, _, hr, hpolar, _⟩ := hγ
  intro h0
  have hsq : (γ t).1 ^ 2 + (γ t).2 ^ 2 = r t ^ 2 := by
    rw [hpolar t]
    linear_combination r t ^ 2 * Real.sin_sq_add_cos_sq (Θ t)
  rw [h0] at hsq
  linarith [sq_pos_of_pos (hr t)]

/-- Any curve admitting a continuous polar lift with positive radius and nonzero integer winding
over $[0, T]$ is non-constant. -/
theorem exists_ne_of_polar_winding {γ : ℝ → ℝ × ℝ} {r Θ : ℝ → ℝ} {T : ℝ} {k : ℤ}
    (hT : 0 < T) (hΘ : Continuous Θ) (hr : ∀ t : ℝ, 0 < r t)
    (hγ : ∀ t : ℝ, γ t = (r t * Real.cos (Θ t), r t * Real.sin (Θ t)))
    (hk : k ≠ 0) (hshift : Θ T = Θ 0 + (k : ℝ) * (2 * Real.pi)) :
    ∃ t : ℝ, γ t ≠ γ 0 := by
  obtain ⟨t, hcos, hsin⟩ :
      ∃ t : ℝ, Real.cos (Θ t) = -Real.cos (Θ 0) ∧ Real.sin (Θ t) = -Real.sin (Θ 0) := by
    rcases lt_or_gt_of_ne hk with hneg | hpos
    · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
      have hmem : Θ 0 - Real.pi ∈ Set.Icc (Θ T) (Θ 0) :=
        ⟨by nlinarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      obtain ⟨t, _, ht⟩ := intermediate_value_Icc' hT.le hΘ.continuousOn hmem
      exact ⟨t, by rw [ht, Real.cos_sub_pi], by rw [ht, Real.sin_sub_pi]⟩
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hpos
      have hmem : Θ 0 + Real.pi ∈ Set.Icc (Θ 0) (Θ T) :=
        ⟨by linarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
      obtain ⟨t, _, ht⟩ := intermediate_value_Icc hT.le hΘ.continuousOn hmem
      exact ⟨t, by rw [ht, Real.cos_add_pi], by rw [ht, Real.sin_add_pi]⟩
  refine ⟨t, fun heq ↦ ?_⟩
  rw [hγ t, hγ 0, Prod.mk.injEq, hcos, hsin] at heq
  have hsum : 0 < r t + r 0 := add_pos (hr t) (hr 0)
  have hc0 : Real.cos (Θ 0) = 0 :=
    (mul_eq_zero.mp (by linarith [heq.1] : (r t + r 0) * Real.cos (Θ 0) = 0)).resolve_left hsum.ne'
  have hs0 : Real.sin (Θ 0) = 0 :=
    (mul_eq_zero.mp (by linarith [heq.2] : (r t + r 0) * Real.sin (Θ 0) = 0)).resolve_left hsum.ne'
  have h1 := Real.sin_sq_add_cos_sq (Θ 0)
  rw [hc0, hs0] at h1
  norm_num at h1

/-- The planar system $\dot{x} = -y + P(x, y)$, $\dot{y} = x + Q(x, y)$ has a center at the
origin: $(0, 0)$ is an equilibrium and for every $\varepsilon > 0$ there exists $\delta > 0$ such
that every nonzero initial state inside the open disk of radius $\delta$ lies on a closed orbit
surrounding $(0, 0)$ and remaining inside the open disk of radius $\varepsilon$. -/
def HasPlanarCenterAtOrigin (P Q : MvPolynomial (Fin 2) ℝ) : Prop :=
  planarSystemField P Q (0, 0) = (0, 0) ∧
    ∀ ε > 0, ∃ δ > 0, ∀ z₀ : ℝ × ℝ, z₀ ≠ (0, 0) → z₀.1 ^ 2 + z₀.2 ^ 2 < δ ^ 2 →
      ∃ γ : ℝ → ℝ × ℝ, IsClosedPlanarOrbit P Q γ ∧ γ 0 = z₀ ∧
        ∀ t : ℝ, (γ t).1 ^ 2 + (γ t).2 ^ 2 < ε ^ 2

/-- Definitional unfolding of `HasPlanarCenterAtOrigin`. -/
theorem hasPlanarCenterAtOrigin_def (P Q : MvPolynomial (Fin 2) ℝ) :
    HasPlanarCenterAtOrigin P Q =
      (planarSystemField P Q (0, 0) = (0, 0) ∧
        ∀ ε > 0, ∃ δ > 0, ∀ z₀ : ℝ × ℝ, z₀ ≠ (0, 0) → z₀.1 ^ 2 + z₀.2 ^ 2 < δ ^ 2 →
          ∃ γ : ℝ → ℝ × ℝ, IsClosedPlanarOrbit P Q γ ∧ γ 0 = z₀ ∧
            ∀ t : ℝ, (γ t).1 ^ 2 + (γ t).2 ^ 2 < ε ^ 2) := by rfl

@[simp, grind =]
theorem hasPlanarCenterAtOrigin_iff {P Q : MvPolynomial (Fin 2) ℝ} :
    HasPlanarCenterAtOrigin P Q ↔
      planarSystemField P Q (0, 0) = (0, 0) ∧
        ∀ ε > 0, ∃ δ > 0, ∀ z₀ : ℝ × ℝ, z₀ ≠ (0, 0) → z₀.1 ^ 2 + z₀.2 ^ 2 < δ ^ 2 →
          ∃ γ : ℝ → ℝ × ℝ, IsClosedPlanarOrbit P Q γ ∧ γ 0 = z₀ ∧
            ∀ t : ℝ, (γ t).1 ^ 2 + (γ t).2 ^ 2 < ε ^ 2 := Iff.rfl

/-- The planar system $\dot{x} = -y + P(x, y)$, $\dot{y} = x + Q(x, y)$ has a focus at the
origin: $(0, 0)$ is an equilibrium and there exists $\delta > 0$ such that either every nonzero
initial state inside the open disk of radius $\delta$ lies on a forward-time spiral trajectory on
$[0, \infty)$ converging to $(0, 0)$ with unboundedly winding polar angle as $t \to +\infty$
(stable focus), or every such initial state lies on a backward-time spiral trajectory on
$(-\infty, 0]$ converging to $(0, 0)$ with unboundedly winding polar angle as $t \to -\infty$
(unstable focus). -/
def HasPlanarFocusAtOrigin (P Q : MvPolynomial (Fin 2) ℝ) : Prop :=
  planarSystemField P Q (0, 0) = (0, 0) ∧
    ∃ δ > 0,
      (∀ z₀ : ℝ × ℝ, z₀ ≠ (0, 0) → z₀.1 ^ 2 + z₀.2 ^ 2 < δ ^ 2 →
        ∃ γ : ℝ → ℝ × ℝ, ∃ r Θ : ℝ → ℝ,
          Continuous r ∧ Continuous Θ ∧
          (∀ t ∈ Set.Ici (0 : ℝ),
            HasDerivWithinAt γ (planarSystemField P Q (γ t)) (Set.Ici 0) t) ∧
          γ 0 = z₀ ∧
          (∀ t ∈ Set.Ici (0 : ℝ),
            0 < r t ∧ γ t = (r t * Real.cos (Θ t), r t * Real.sin (Θ t))) ∧
          Filter.Tendsto r Filter.atTop (nhds 0) ∧
          Filter.Tendsto (fun t ↦ |Θ t|) Filter.atTop Filter.atTop) ∨
      (∀ z₀ : ℝ × ℝ, z₀ ≠ (0, 0) → z₀.1 ^ 2 + z₀.2 ^ 2 < δ ^ 2 →
        ∃ γ : ℝ → ℝ × ℝ, ∃ r Θ : ℝ → ℝ,
          Continuous r ∧ Continuous Θ ∧
          (∀ t ∈ Set.Iic (0 : ℝ),
            HasDerivWithinAt γ (planarSystemField P Q (γ t)) (Set.Iic 0) t) ∧
          γ 0 = z₀ ∧
          (∀ t ∈ Set.Iic (0 : ℝ),
            0 < r t ∧ γ t = (r t * Real.cos (Θ t), r t * Real.sin (Θ t))) ∧
          Filter.Tendsto r Filter.atBot (nhds 0) ∧
          Filter.Tendsto (fun t ↦ |Θ t|) Filter.atBot Filter.atTop)

/-- Definitional unfolding of `HasPlanarFocusAtOrigin`. -/
theorem hasPlanarFocusAtOrigin_def (P Q : MvPolynomial (Fin 2) ℝ) :
    HasPlanarFocusAtOrigin P Q =
      (planarSystemField P Q (0, 0) = (0, 0) ∧
        ∃ δ > 0,
          (∀ z₀ : ℝ × ℝ, z₀ ≠ (0, 0) → z₀.1 ^ 2 + z₀.2 ^ 2 < δ ^ 2 →
            ∃ γ : ℝ → ℝ × ℝ, ∃ r Θ : ℝ → ℝ,
              Continuous r ∧ Continuous Θ ∧
              (∀ t ∈ Set.Ici (0 : ℝ),
                HasDerivWithinAt γ (planarSystemField P Q (γ t)) (Set.Ici 0) t) ∧
              γ 0 = z₀ ∧
              (∀ t ∈ Set.Ici (0 : ℝ),
                0 < r t ∧ γ t = (r t * Real.cos (Θ t), r t * Real.sin (Θ t))) ∧
              Filter.Tendsto r Filter.atTop (nhds 0) ∧
              Filter.Tendsto (fun t ↦ |Θ t|) Filter.atTop Filter.atTop) ∨
          (∀ z₀ : ℝ × ℝ, z₀ ≠ (0, 0) → z₀.1 ^ 2 + z₀.2 ^ 2 < δ ^ 2 →
            ∃ γ : ℝ → ℝ × ℝ, ∃ r Θ : ℝ → ℝ,
              Continuous r ∧ Continuous Θ ∧
              (∀ t ∈ Set.Iic (0 : ℝ),
                HasDerivWithinAt γ (planarSystemField P Q (γ t)) (Set.Iic 0) t) ∧
              γ 0 = z₀ ∧
              (∀ t ∈ Set.Iic (0 : ℝ),
                0 < r t ∧ γ t = (r t * Real.cos (Θ t), r t * Real.sin (Θ t))) ∧
              Filter.Tendsto r Filter.atBot (nhds 0) ∧
              Filter.Tendsto (fun t ↦ |Θ t|) Filter.atBot Filter.atTop)) := by rfl

@[simp, grind =]
theorem hasPlanarFocusAtOrigin_iff {P Q : MvPolynomial (Fin 2) ℝ} :
    HasPlanarFocusAtOrigin P Q ↔
      planarSystemField P Q (0, 0) = (0, 0) ∧
        ∃ δ > 0,
          (∀ z₀ : ℝ × ℝ, z₀ ≠ (0, 0) → z₀.1 ^ 2 + z₀.2 ^ 2 < δ ^ 2 →
            ∃ γ : ℝ → ℝ × ℝ, ∃ r Θ : ℝ → ℝ,
              Continuous r ∧ Continuous Θ ∧
              (∀ t ∈ Set.Ici (0 : ℝ),
                HasDerivWithinAt γ (planarSystemField P Q (γ t)) (Set.Ici 0) t) ∧
              γ 0 = z₀ ∧
              (∀ t ∈ Set.Ici (0 : ℝ),
                0 < r t ∧ γ t = (r t * Real.cos (Θ t), r t * Real.sin (Θ t))) ∧
              Filter.Tendsto r Filter.atTop (nhds 0) ∧
              Filter.Tendsto (fun t ↦ |Θ t|) Filter.atTop Filter.atTop) ∨
          (∀ z₀ : ℝ × ℝ, z₀ ≠ (0, 0) → z₀.1 ^ 2 + z₀.2 ^ 2 < δ ^ 2 →
            ∃ γ : ℝ → ℝ × ℝ, ∃ r Θ : ℝ → ℝ,
              Continuous r ∧ Continuous Θ ∧
              (∀ t ∈ Set.Iic (0 : ℝ),
                HasDerivWithinAt γ (planarSystemField P Q (γ t)) (Set.Iic 0) t) ∧
              γ 0 = z₀ ∧
              (∀ t ∈ Set.Iic (0 : ℝ),
                0 < r t ∧ γ t = (r t * Real.cos (Θ t), r t * Real.sin (Θ t))) ∧
              Filter.Tendsto r Filter.atBot (nhds 0) ∧
              Filter.Tendsto (fun t ↦ |Θ t|) Filter.atBot Filter.atTop) := Iff.rfl

/-! ### 2. Polar Coordinates, Cherkas Functions, and Parity Propagation -/

/-- Evaluation of a bivariate polynomial $P \in \mathbb{R}[x_0, x_1]$ along the unit circle
$(\cos\theta, \sin\theta)$. -/
noncomputable def trigEval (P : MvPolynomial (Fin 2) ℝ) (θ : ℝ) : ℝ :=
  MvPolynomial.eval ![Real.cos θ, Real.sin θ] P

/-- Definitional unfolding of `trigEval`. -/
theorem trigEval_def (P : MvPolynomial (Fin 2) ℝ) (θ : ℝ) :
    trigEval P θ = MvPolynomial.eval ![Real.cos θ, Real.sin θ] P := by rfl

/-- Connection between `trigEval` and `planarEval` at $(\cos\theta, \sin\theta)$. -/
theorem trigEval_eq_planarEval (P : MvPolynomial (Fin 2) ℝ) (θ : ℝ) :
    trigEval P θ = planarEval P (Real.cos θ, Real.sin θ) := by rfl

@[simp] theorem trigEval_zero (θ : ℝ) : trigEval 0 θ = 0 := by simp [trigEval]
@[simp] theorem trigEval_one (θ : ℝ) : trigEval 1 θ = 1 := by simp [trigEval]

@[simp] theorem trigEval_add (P Q : MvPolynomial (Fin 2) ℝ) (θ : ℝ) :
    trigEval (P + Q) θ = trigEval P θ + trigEval Q θ := by simp [trigEval]

@[simp] theorem trigEval_sub (P Q : MvPolynomial (Fin 2) ℝ) (θ : ℝ) :
    trigEval (P - Q) θ = trigEval P θ - trigEval Q θ := by simp [trigEval]

@[simp] theorem trigEval_mul (P Q : MvPolynomial (Fin 2) ℝ) (θ : ℝ) :
    trigEval (P * Q) θ = trigEval P θ * trigEval Q θ := by simp [trigEval]

@[simp] theorem trigEval_C (c : ℝ) (θ : ℝ) : trigEval (MvPolynomial.C c) θ = c := by simp [trigEval]

@[simp] theorem trigEval_X_zero (θ : ℝ) : trigEval (MvPolynomial.X 0) θ = Real.cos θ := by
  simp [trigEval]

@[simp] theorem trigEval_X_one (θ : ℝ) : trigEval (MvPolynomial.X 1) θ = Real.sin θ := by
  simp [trigEval]

@[simp] theorem trigEval_neg (P : MvPolynomial (Fin 2) ℝ) (θ : ℝ) :
    trigEval (-P) θ = -trigEval P θ := by simp [trigEval]

@[simp] theorem trigEval_pow (P : MvPolynomial (Fin 2) ℝ) (k : ℕ) (θ : ℝ) :
    trigEval (P ^ k) θ = trigEval P θ ^ k := by simp [trigEval]

/-- Restriction of a bivariate polynomial to $(\cos\theta, \sin\theta)$ is real-analytic, hence
$C^\infty$. -/
theorem contDiff_trigEval (P : MvPolynomial (Fin 2) ℝ) :
    ContDiff ℝ ⊤ (trigEval P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    change ContDiff ℝ ⊤ (fun θ : ℝ ↦ trigEval (MvPolynomial.C a) θ)
    simp only [trigEval_C]; exact contDiff_const
  | add p q hp hq =>
    change ContDiff ℝ ⊤ (fun θ : ℝ ↦ trigEval (p + q) θ)
    simp only [trigEval_add]; exact hp.add hq
  | mul_X p i hp =>
    fin_cases i
    · change ContDiff ℝ ⊤ (fun θ : ℝ ↦ trigEval (p * MvPolynomial.X 0) θ)
      simp only [trigEval_mul, trigEval_X_zero]; exact hp.mul Real.contDiff_cos
    · change ContDiff ℝ ⊤ (fun θ : ℝ ↦ trigEval (p * MvPolynomial.X 1) θ)
      simp only [trigEval_mul, trigEval_X_one]; exact hp.mul Real.contDiff_sin

/-- Restriction of any bivariate polynomial to $(\cos\theta, \sin\theta)$ is $2\pi$-periodic. -/
theorem periodic_trigEval (P : MvPolynomial (Fin 2) ℝ) :
    Function.Periodic (trigEval P) (2 * Real.pi) := fun θ ↦ by
  simp only [trigEval, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Polar-coordinate scaling for homogeneous polynomials: if $P$ is homogeneous of degree $n$, then
$P(r \cos\theta, r \sin\theta) = r^n P(\cos\theta, \sin\theta)$ for all $r, \theta \in
\mathbb{R}$. -/
theorem planarEval_polar_of_isHomogeneous {n : ℕ} {P : MvPolynomial (Fin 2) ℝ}
    (hP : P.IsHomogeneous n) (r θ : ℝ) :
    planarEval P (r * Real.cos θ, r * Real.sin θ) = r ^ n * trigEval P θ := by
  rw [planarEval, trigEval, MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdeg : n = ∑ i ∈ d.support, d i := hP.degree_eq_sum_deg_support hd
  have hscale : ∀ i : Fin 2, ![r * Real.cos θ, r * Real.sin θ] i =
      r * ![Real.cos θ, Real.sin θ] i := fun i ↦ by fin_cases i <;> rfl
  have hprod : (∏ i ∈ d.support, (![r * Real.cos θ, r * Real.sin θ] i) ^ d i) =
      r ^ n * ∏ i ∈ d.support, (![Real.cos θ, Real.sin θ] i) ^ d i := by
    calc
      (∏ i ∈ d.support, (![r * Real.cos θ, r * Real.sin θ] i) ^ d i)
          = ∏ i ∈ d.support, (r ^ d i * (![Real.cos θ, Real.sin θ] i) ^ d i) :=
            Finset.prod_congr rfl fun i _ ↦ by rw [hscale i, mul_pow]
      _ = (∏ i ∈ d.support, r ^ d i) * ∏ i ∈ d.support, (![Real.cos θ, Real.sin θ] i) ^ d i :=
            Finset.prod_mul_distrib
      _ = r ^ n * ∏ i ∈ d.support, (![Real.cos θ, Real.sin θ] i) ^ d i := by
            rw [Finset.prod_pow_eq_pow_sum, ← hdeg]
  rw [hprod]; ring

/-- The radial polar coefficient
$A(\theta) = \cos\theta\, P(\cos\theta, \sin\theta) + \sin\theta\, Q(\cos\theta, \sin\theta)$. -/
noncomputable def polarA (P Q : MvPolynomial (Fin 2) ℝ) (θ : ℝ) : ℝ :=
  Real.cos θ * trigEval P θ + Real.sin θ * trigEval Q θ

/-- Definitional unfolding of `polarA`. -/
theorem polarA_def (P Q : MvPolynomial (Fin 2) ℝ) (θ : ℝ) :
    polarA P Q θ = Real.cos θ * trigEval P θ + Real.sin θ * trigEval Q θ := by rfl

/-- The angular polar coefficient
$B(\theta) = \cos\theta\, Q(\cos\theta, \sin\theta) - \sin\theta\, P(\cos\theta, \sin\theta)$. -/
noncomputable def polarB (P Q : MvPolynomial (Fin 2) ℝ) (θ : ℝ) : ℝ :=
  Real.cos θ * trigEval Q θ - Real.sin θ * trigEval P θ

/-- Definitional unfolding of `polarB`. -/
theorem polarB_def (P Q : MvPolynomial (Fin 2) ℝ) (θ : ℝ) :
    polarB P Q θ = Real.cos θ * trigEval Q θ - Real.sin θ * trigEval P θ := by rfl

/-- The radial polar coefficient `polarA P Q` is real-analytic, hence $C^\infty$. -/
theorem contDiff_polarA (P Q : MvPolynomial (Fin 2) ℝ) :
    ContDiff ℝ ⊤ (polarA P Q) :=
  (Real.contDiff_cos.mul (contDiff_trigEval P)).add (Real.contDiff_sin.mul (contDiff_trigEval Q))

/-- The angular polar coefficient `polarB P Q` is real-analytic, hence $C^\infty$. -/
theorem contDiff_polarB (P Q : MvPolynomial (Fin 2) ℝ) :
    ContDiff ℝ ⊤ (polarB P Q) :=
  (Real.contDiff_cos.mul (contDiff_trigEval Q)).sub (Real.contDiff_sin.mul (contDiff_trigEval P))

/-- The radial polar coefficient `polarA P Q` is $2\pi$-periodic. -/
theorem periodic_polarA (P Q : MvPolynomial (Fin 2) ℝ) :
    Function.Periodic (polarA P Q) (2 * Real.pi) := fun θ ↦ by
  simp only [polarA, Real.cos_add_two_pi, Real.sin_add_two_pi,
    periodic_trigEval P θ, periodic_trigEval Q θ]

/-- The angular polar coefficient `polarB P Q` is $2\pi$-periodic. -/
theorem periodic_polarB (P Q : MvPolynomial (Fin 2) ℝ) :
    Function.Periodic (polarB P Q) (2 * Real.pi) := fun θ ↦ by
  simp only [polarB, Real.cos_add_two_pi, Real.sin_add_two_pi,
    periodic_trigEval P θ, periodic_trigEval Q θ]

/-- Orthogonal reconstruction of $P(\cos\theta, \sin\theta)$ from `polarA` and `polarB`. -/
theorem cos_mul_polarA_sub_sin_mul_polarB (P Q : MvPolynomial (Fin 2) ℝ) (θ : ℝ) :
    Real.cos θ * polarA P Q θ - Real.sin θ * polarB P Q θ = trigEval P θ := by
  calc
    Real.cos θ * polarA P Q θ - Real.sin θ * polarB P Q θ
        = (Real.sin θ ^ 2 + Real.cos θ ^ 2) * trigEval P θ := by simp only [polarA, polarB]; ring
    _ = trigEval P θ := by rw [Real.sin_sq_add_cos_sq, one_mul]

/-- Orthogonal reconstruction of $Q(\cos\theta, \sin\theta)$ from `polarA` and `polarB`. -/
theorem sin_mul_polarA_add_cos_mul_polarB (P Q : MvPolynomial (Fin 2) ℝ) (θ : ℝ) :
    Real.sin θ * polarA P Q θ + Real.cos θ * polarB P Q θ = trigEval Q θ := by
  calc
    Real.sin θ * polarA P Q θ + Real.cos θ * polarB P Q θ
        = (Real.sin θ ^ 2 + Real.cos θ ^ 2) * trigEval Q θ := by simp only [polarA, polarB]; ring
    _ = trigEval Q θ := by rw [Real.sin_sq_add_cos_sq, one_mul]

/-- Polar-to-Cartesian derivative law: if $P$ and $Q$ are homogeneous of degree $n > 0$ and
$(r(t), \theta(t))$ satisfies $\dot{r} = A(\theta) r^n$ and $\dot{\theta} = 1 + B(\theta) r^{n-1}$
at $t$, then $(r \cos\theta, r \sin\theta)$ satisfies the planar system at $t$. -/
theorem hasDerivAt_polar_to_planar {n : ℕ} {P Q : MvPolynomial (Fin 2) ℝ}
    (hn : 0 < n) (hP : P.IsHomogeneous n) (hQ : Q.IsHomogeneous n)
    {r θ : ℝ → ℝ} {t : ℝ}
    (hr : HasDerivAt r (polarA P Q (θ t) * r t ^ n) t)
    (hθ : HasDerivAt θ (1 + polarB P Q (θ t) * r t ^ (n - 1)) t) :
    HasDerivAt (fun s ↦ (r s * Real.cos (θ s), r s * Real.sin (θ s)))
      (planarSystemField P Q (r t * Real.cos (θ t), r t * Real.sin (θ t))) t := by
  have hpow : r t * r t ^ (n - 1) = r t ^ n := by rw [← pow_succ', Nat.sub_add_cancel hn]
  have hx : HasDerivAt (fun s ↦ r s * Real.cos (θ s))
      (-(r t * Real.sin (θ t)) + planarEval P (r t * Real.cos (θ t), r t * Real.sin (θ t))) t := by
    convert hr.fun_mul hθ.cos using 1
    rw [planarEval_polar_of_isHomogeneous hP, ← cos_mul_polarA_sub_sin_mul_polarB P Q (θ t),
      ← hpow]; ring
  have hy : HasDerivAt (fun s ↦ r s * Real.sin (θ s))
      (r t * Real.cos (θ t) + planarEval Q (r t * Real.cos (θ t), r t * Real.sin (θ t))) t := by
    convert hr.fun_mul hθ.sin using 1
    rw [planarEval_polar_of_isHomogeneous hQ, ← sin_mul_polarA_add_cos_mul_polarB P Q (θ t),
      ← hpow]; ring
  exact hx.prodMk hy

/-- The cubic Cherkas Abel coefficient $f(\theta) = -(n - 1) A(\theta) B(\theta)$. -/
noncomputable def cherkasF (n : ℕ) (P Q : MvPolynomial (Fin 2) ℝ) (θ : ℝ) : ℝ :=
  -((n : ℝ) - 1) * polarA P Q θ * polarB P Q θ

/-- Definitional unfolding of `cherkasF`. -/
theorem cherkasF_def (n : ℕ) (P Q : MvPolynomial (Fin 2) ℝ) (θ : ℝ) :
    cherkasF n P Q θ = -((n : ℝ) - 1) * polarA P Q θ * polarB P Q θ := by rfl

/-- The quadratic Cherkas Abel coefficient $g(\theta) = (n - 1) A(\theta) - B'(\theta)$. -/
noncomputable def cherkasG (n : ℕ) (P Q : MvPolynomial (Fin 2) ℝ) (θ : ℝ) : ℝ :=
  ((n : ℝ) - 1) * polarA P Q θ - deriv (polarB P Q) θ

/-- Definitional unfolding of `cherkasG`. -/
theorem cherkasG_def (n : ℕ) (P Q : MvPolynomial (Fin 2) ℝ) (θ : ℝ) :
    cherkasG n P Q θ = ((n : ℝ) - 1) * polarA P Q θ - deriv (polarB P Q) θ := by rfl

/-- The cubic Cherkas coefficient `cherkasF n P Q` is real-analytic, hence $C^\infty$. -/
theorem contDiff_cherkasF (n : ℕ) (P Q : MvPolynomial (Fin 2) ℝ) :
    ContDiff ℝ ⊤ (cherkasF n P Q) :=
  (contDiff_const.mul (contDiff_polarA P Q)).mul (contDiff_polarB P Q)

/-- The derivative of `polarB P Q` is real-analytic, hence $C^\infty$. -/
private lemma contDiff_deriv_polarB (P Q : MvPolynomial (Fin 2) ℝ) :
    ContDiff ℝ ⊤ (deriv (polarB P Q)) :=
  (contDiff_polarB P Q : ContDiff ℝ (⊤ + 1) (polarB P Q)).deriv'

/-- The quadratic Cherkas coefficient `cherkasG n P Q` is real-analytic, hence $C^\infty$. -/
theorem contDiff_cherkasG (n : ℕ) (P Q : MvPolynomial (Fin 2) ℝ) :
    ContDiff ℝ ⊤ (cherkasG n P Q) :=
  (contDiff_const.mul (contDiff_polarA P Q)).sub (contDiff_deriv_polarB P Q)

/-- The derivative of any $T$-periodic real function is $T$-periodic. -/
private lemma periodic_deriv_of_periodic {u : ℝ → ℝ} {T : ℝ} (hu : Function.Periodic u T) :
    Function.Periodic (deriv u) T := fun θ ↦ by
  rw [← deriv_comp_add_const u T θ]
  exact congrArg (fun g ↦ deriv g θ) (funext hu)

/-- The cubic Cherkas coefficient `cherkasF n P Q` is $2\pi$-periodic. -/
theorem periodic_cherkasF (n : ℕ) (P Q : MvPolynomial (Fin 2) ℝ) :
    Function.Periodic (cherkasF n P Q) (2 * Real.pi) := fun θ ↦ by
  simp only [cherkasF, periodic_polarA P Q θ, periodic_polarB P Q θ]

/-- The quadratic Cherkas coefficient `cherkasG n P Q` is $2\pi$-periodic. -/
theorem periodic_cherkasG (n : ℕ) (P Q : MvPolynomial (Fin 2) ℝ) :
    Function.Periodic (cherkasG n P Q) (2 * Real.pi) := fun θ ↦ by
  simp only [cherkasG, periodic_polarA P Q θ,
    periodic_deriv_of_periodic (periodic_polarB P Q) θ]

/-- Because `polarB P Q` is smooth and $2\pi$-periodic, the integral of its derivative over
$[0, 2\pi]$ vanishes. -/
theorem integral_polarB_deriv_two_pi (P Q : MvPolynomial (Fin 2) ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (polarB P Q) θ = 0 := by
  have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), DifferentiableAt ℝ (polarB P Q) θ :=
    fun θ _ ↦ (contDiff_polarB P Q).differentiable (by simp) θ
  have hint : IntervalIntegrable (deriv (polarB P Q)) MeasureTheory.volume 0 (2 * Real.pi) :=
    (contDiff_deriv_polarB P Q).continuous.intervalIntegrable _ _
  rw [intervalIntegral.integral_deriv_eq_sub hd hint]
  have hper : polarB P Q (2 * Real.pi) = polarB P Q 0 := by simpa using periodic_polarB P Q 0
  rw [hper, sub_self]

/-- Integrating `cherkasG n P Q` over $[0, 2\pi]$ equals $(n - 1) \int_0^{2\pi} A(\theta)\, d\theta$
since the $B'(\theta)$ term integrates to zero. -/
theorem integral_cherkasG_two_pi (n : ℕ) (P Q : MvPolynomial (Fin 2) ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), cherkasG n P Q θ =
      ((n : ℝ) - 1) * ∫ θ in (0 : ℝ)..(2 * Real.pi), polarA P Q θ := by
  have hA : IntervalIntegrable (polarA P Q) MeasureTheory.volume 0 (2 * Real.pi) :=
    (contDiff_polarA P Q).continuous.intervalIntegrable _ _
  have hB' : IntervalIntegrable (deriv (polarB P Q)) MeasureTheory.volume 0 (2 * Real.pi) :=
    (contDiff_deriv_polarB P Q).continuous.intervalIntegrable _ _
  simp only [cherkasG]
  rw [intervalIntegral.integral_sub (hA.const_mul _) hB',
    intervalIntegral.integral_const_mul, integral_polarB_deriv_two_pi, sub_zero]

/-- Periodicity reduction of `u x` and `u (-x)` to `θ ∈ [0, 2π]`. -/
private lemma exists_two_pi_representative {u : ℝ → ℝ} (hu : Function.Periodic u (2 * Real.pi))
    (x : ℝ) : ∃ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), u x = u θ ∧ u (-x) = u (2 * Real.pi - θ) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  let k : ℤ := ⌊x / (2 * Real.pi)⌋
  let θ : ℝ := x - k * (2 * Real.pi)
  have hlo := (le_div_iff₀ h2pi).mp (Int.floor_le (x / (2 * Real.pi)))
  have hhi := (div_le_iff₀ h2pi).mp (Int.lt_floor_add_one (x / (2 * Real.pi))).le
  refine ⟨θ, ⟨by dsimp only [θ]; linarith, by dsimp only [θ]; linarith⟩, ?_, ?_⟩
  · rw [show x = θ + k * (2 * Real.pi) by dsimp only [θ]; ring]; exact hu.int_mul k θ
  · rw [show -x = (2 * Real.pi - θ) + ((-k - 1 : ℤ) : ℝ) * (2 * Real.pi) by
        push_cast; dsimp only [θ]; ring]
    exact hu.int_mul (-k - 1) (2 * Real.pi - θ)

/-- For a $2\pi$-periodic function $u : \mathbb{R} \to \mathbb{R}$, global oddness is equivalent to
reflection antisymmetry $u(2\pi - \theta) = -u(\theta)$ for all $\theta \in [0, 2\pi]$. -/
theorem odd_iff_two_pi_sub {u : ℝ → ℝ} (hu : Function.Periodic u (2 * Real.pi)) :
    Function.Odd u ↔ ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), u (2 * Real.pi - θ) = -u θ := by
  refine ⟨fun hodd θ _ ↦ ?_, fun h x ↦ ?_⟩
  · rw [show 2 * Real.pi - θ = -θ + 2 * Real.pi by ring, hu (-θ), hodd θ]
  · obtain ⟨θ, hθ, hx, hnx⟩ := exists_two_pi_representative hu x; rw [hnx, h θ hθ, hx]

/-- For a $2\pi$-periodic function $u : \mathbb{R} \to \mathbb{R}$, global evenness is equivalent to
reflection symmetry $u(2\pi - \theta) = u(\theta)$ for all $\theta \in [0, 2\pi]$. -/
theorem even_iff_two_pi_sub {u : ℝ → ℝ} (hu : Function.Periodic u (2 * Real.pi)) :
    Function.Even u ↔ ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), u (2 * Real.pi - θ) = u θ := by
  refine ⟨fun heven θ _ ↦ ?_, fun h x ↦ ?_⟩
  · rw [show 2 * Real.pi - θ = -θ + 2 * Real.pi by ring, hu (-θ), heven θ]
  · obtain ⟨θ, hθ, hx, hnx⟩ := exists_two_pi_representative hu x; rw [hnx, h θ hθ, hx]

/-- If $P(\cos\theta, \sin\theta)$ is odd and $Q(\cos\theta, \sin\theta)$ is even, then the radial
polar coefficient $A(\theta)$ is odd. -/
theorem odd_polarA {P Q : MvPolynomial (Fin 2) ℝ}
    (hPodd : Function.Odd (trigEval P)) (hQeven : Function.Even (trigEval Q)) :
    Function.Odd (polarA P Q) := fun θ ↦ by
  simp only [polarA, Real.cos_neg, Real.sin_neg, hPodd θ, hQeven θ]; ring

/-- If $P(\cos\theta, \sin\theta)$ is odd and $Q(\cos\theta, \sin\theta)$ is even, then the angular
polar coefficient $B(\theta)$ is even. -/
theorem even_polarB {P Q : MvPolynomial (Fin 2) ℝ}
    (hPodd : Function.Odd (trigEval P)) (hQeven : Function.Even (trigEval Q)) :
    Function.Even (polarB P Q) := fun θ ↦ by
  simp only [polarB, Real.cos_neg, Real.sin_neg, hPodd θ, hQeven θ]; ring

/-- If $P(\cos\theta, \sin\theta)$ is odd and $Q(\cos\theta, \sin\theta)$ is even, then the
derivative $B'(\theta)$ of `polarB P Q` is odd. -/
theorem odd_deriv_polarB {P Q : MvPolynomial (Fin 2) ℝ}
    (hPodd : Function.Odd (trigEval P)) (hQeven : Function.Even (trigEval Q)) :
    Function.Odd (deriv (polarB P Q)) := fun θ ↦ by
  have hneg := deriv_comp_neg (polarB P Q) θ
  rw [funext (even_polarB hPodd hQeven)] at hneg
  linarith

/-- If $P(\cos\theta, \sin\theta)$ is odd and $Q(\cos\theta, \sin\theta)$ is even, then the cubic
Cherkas coefficient $f(\theta)$ is odd. -/
theorem odd_cherkasF (n : ℕ) {P Q : MvPolynomial (Fin 2) ℝ}
    (hPodd : Function.Odd (trigEval P)) (hQeven : Function.Even (trigEval Q)) :
    Function.Odd (cherkasF n P Q) := fun θ ↦ by
  simp only [cherkasF, odd_polarA hPodd hQeven θ, even_polarB hPodd hQeven θ]; ring

/-- If $P(\cos\theta, \sin\theta)$ is odd and $Q(\cos\theta, \sin\theta)$ is even, then the
quadratic Cherkas coefficient $g(\theta)$ is odd. -/
theorem odd_cherkasG (n : ℕ) {P Q : MvPolynomial (Fin 2) ℝ}
    (hPodd : Function.Odd (trigEval P)) (hQeven : Function.Even (trigEval Q)) :
    Function.Odd (cherkasG n P Q) := fun θ ↦ by
  simp only [cherkasG, odd_polarA hPodd hQeven θ, odd_deriv_polarB hPodd hQeven θ]; ring

/-- Any $2\pi$-periodic odd function on $\mathbb{R}$ is also odd when shifted by $\pi$. -/
private lemma odd_pi_add_of_periodic_of_odd {u : ℝ → ℝ}
    (hu_per : Function.Periodic u (2 * Real.pi)) (hu_odd : Function.Odd u) :
    Function.Odd (fun t ↦ u (Real.pi + t)) := fun t ↦ by
  dsimp only
  rw [show Real.pi + -t = -(Real.pi + t) + 2 * Real.pi by ring,
    hu_per (-(Real.pi + t)), hu_odd (Real.pi + t)]

/-- Under the parity assumptions on $P$ and $Q$, $t \mapsto f(\pi + t)$ is odd. -/
theorem odd_cherkasF_pi_add (n : ℕ) {P Q : MvPolynomial (Fin 2) ℝ}
    (hPodd : Function.Odd (trigEval P)) (hQeven : Function.Even (trigEval Q)) :
    Function.Odd (fun t ↦ cherkasF n P Q (Real.pi + t)) :=
  odd_pi_add_of_periodic_of_odd (periodic_cherkasF n P Q) (odd_cherkasF n hPodd hQeven)

/-- Under the parity assumptions on $P$ and $Q$, $t \mapsto g(\pi + t)$ is odd. -/
theorem odd_cherkasG_pi_add (n : ℕ) {P Q : MvPolynomial (Fin 2) ℝ}
    (hPodd : Function.Odd (trigEval P)) (hQeven : Function.Even (trigEval Q)) :
    Function.Odd (fun t ↦ cherkasG n P Q (Real.pi + t)) :=
  odd_pi_add_of_periodic_of_odd (periodic_cherkasG n P Q) (odd_cherkasG n hPodd hQeven)

/-- Under the parity assumptions on $P$ and $Q$, the integral of $A(\theta)$ over $[0, 2\pi]$
vanishes. -/
theorem integral_polarA_two_pi_eq_zero {P Q : MvPolynomial (Fin 2) ℝ}
    (hPodd : Function.Odd (trigEval P)) (hQeven : Function.Even (trigEval Q)) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), polarA P Q θ = 0 := by
  have hrefl : ∀ θ : ℝ, polarA P Q (2 * Real.pi - θ) = -polarA P Q θ := fun θ ↦ by
    rw [show 2 * Real.pi - θ = -θ + 2 * Real.pi by ring,
      periodic_polarA P Q (-θ), odd_polarA hPodd hQeven θ]
  have hsub :=
    intervalIntegral.integral_comp_sub_left (polarA P Q) (2 * Real.pi) (a := 0) (b := 2 * Real.pi)
  rw [sub_self, sub_zero] at hsub
  simp_rw [hrefl, intervalIntegral.integral_neg] at hsub
  linarith

/-! ### 3. Cherkas Diffeomorphism and Polar-to-Abel Differential Bridge -/

/-- The open polar domain
$R = \{(r, \theta) \in \mathbb{R}^2 : r > 0,\ 1 + B(\theta) r^{n - 1} > 0\}$ where angular velocity
$\dot{\theta}$ stays positive. -/
def polarRegion (n : ℕ) (P Q : MvPolynomial (Fin 2) ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 0 < 1 + polarB P Q p.2 * p.1 ^ (n - 1)}

/-- Definitional unfolding of `polarRegion`. -/
theorem polarRegion_def (n : ℕ) (P Q : MvPolynomial (Fin 2) ℝ) :
    polarRegion n P Q = {p | 0 < p.1 ∧ 0 < 1 + polarB P Q p.2 * p.1 ^ (n - 1)} := by rfl

@[simp, grind =]
theorem mem_polarRegion_iff {n : ℕ} {P Q : MvPolynomial (Fin 2) ℝ} {p : ℝ × ℝ} :
    p ∈ polarRegion n P Q ↔ 0 < p.1 ∧ 0 < 1 + polarB P Q p.2 * p.1 ^ (n - 1) := Iff.rfl

/-- The target open region $\{(\gamma, \theta) \in \mathbb{R}^2 : \gamma > 0,\ 1 - B(\theta) \gamma
> 0\}$ of Cherkas's transformation. -/
def cherkasImage (P Q : MvPolynomial (Fin 2) ℝ) : Set (ℝ × ℝ) :=
  {q | 0 < q.1 ∧ 0 < 1 - polarB P Q q.2 * q.1}

/-- Definitional unfolding of `cherkasImage`. -/
theorem cherkasImage_def (P Q : MvPolynomial (Fin 2) ℝ) :
    cherkasImage P Q = {q | 0 < q.1 ∧ 0 < 1 - polarB P Q q.2 * q.1} := by rfl

@[simp, grind =]
theorem mem_cherkasImage_iff {P Q : MvPolynomial (Fin 2) ℝ} {q : ℝ × ℝ} :
    q ∈ cherkasImage P Q ↔ 0 < q.1 ∧ 0 < 1 - polarB P Q q.2 * q.1 := Iff.rfl

/-- Cherkas's transformation $(r, \theta) \mapsto (r^{n - 1} / (1 + B(\theta) r^{n - 1}),\,
\theta)$. -/
noncomputable def cherkasMap (n : ℕ) (P Q : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 ^ (n - 1) / (1 + polarB P Q p.2 * p.1 ^ (n - 1)), p.2)

/-- Definitional unfolding of `cherkasMap`. -/
theorem cherkasMap_def (n : ℕ) (P Q : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) :
    cherkasMap n P Q p = (p.1 ^ (n - 1) / (1 + polarB P Q p.2 * p.1 ^ (n - 1)), p.2) := by rfl

@[simp] theorem cherkasMap_fst (n : ℕ) (P Q : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) :
    (cherkasMap n P Q p).1 = p.1 ^ (n - 1) / (1 + polarB P Q p.2 * p.1 ^ (n - 1)) := by rfl

@[simp] theorem cherkasMap_snd (n : ℕ) (P Q : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) :
    (cherkasMap n P Q p).2 = p.2 := by rfl

/-- The inverse Cherkas transformation
$(\gamma, \theta) \mapsto ((\gamma / (1 - B(\theta) \gamma))^{1 / (n - 1)},\, \theta)$. -/
noncomputable def cherkasInv (n : ℕ) (P Q : MvPolynomial (Fin 2) ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  ((q.1 / (1 - polarB P Q q.2 * q.1)) ^ (1 / ((n : ℝ) - 1)), q.2)

/-- Definitional unfolding of `cherkasInv`. -/
theorem cherkasInv_def (n : ℕ) (P Q : MvPolynomial (Fin 2) ℝ) (q : ℝ × ℝ) :
    cherkasInv n P Q q = ((q.1 / (1 - polarB P Q q.2 * q.1)) ^ (1 / ((n : ℝ) - 1)), q.2) := by rfl

@[simp] theorem cherkasInv_fst (n : ℕ) (P Q : MvPolynomial (Fin 2) ℝ) (q : ℝ × ℝ) :
    (cherkasInv n P Q q).1 = (q.1 / (1 - polarB P Q q.2 * q.1)) ^ (1 / ((n : ℝ) - 1)) := by rfl

@[simp] theorem cherkasInv_snd (n : ℕ) (P Q : MvPolynomial (Fin 2) ℝ) (q : ℝ × ℝ) :
    (cherkasInv n P Q q).2 = q.2 := by rfl

/-- The polar region `polarRegion n P Q` is an open subset of $\mathbb{R}^2$. -/
theorem isOpen_polarRegion (n : ℕ) (P Q : MvPolynomial (Fin 2) ℝ) :
    IsOpen (polarRegion n P Q) :=
  (isOpen_lt continuous_const continuous_fst).inter <|
    isOpen_lt continuous_const <| continuous_const.add <|
      (((contDiff_polarB P Q).continuous.comp continuous_snd).mul (continuous_fst.pow (n - 1)))

/-- The Cherkas image region `cherkasImage P Q` is an open subset of $\mathbb{R}^2$. -/
theorem isOpen_cherkasImage (P Q : MvPolynomial (Fin 2) ℝ) :
    IsOpen (cherkasImage P Q) :=
  (isOpen_lt continuous_const continuous_fst).inter <|
    isOpen_lt continuous_const <| continuous_const.sub <|
      (((contDiff_polarB P Q).continuous.comp continuous_snd).mul continuous_fst)

private lemma one_sub_mul_div_one_add {b u : ℝ} (hD : 1 + b * u ≠ 0) :
    1 - b * (u / (1 + b * u)) = 1 / (1 + b * u) := by
  rw [eq_div_iff hD]
  calc (1 - b * (u / (1 + b * u))) * (1 + b * u)
      = (1 + b * u) - b * ((u / (1 + b * u)) * (1 + b * u)) := by ring
    _ = 1 := by rw [div_mul_cancel₀ u hD]; ring

private lemma one_add_mul_div_one_sub {b g : ℝ} (hE : 1 - b * g ≠ 0) :
    1 + b * (g / (1 - b * g)) = 1 / (1 - b * g) := by
  rw [eq_div_iff hE]
  calc (1 + b * (g / (1 - b * g))) * (1 - b * g)
      = (1 - b * g) + b * ((g / (1 - b * g)) * (1 - b * g)) := by ring
    _ = 1 := by rw [div_mul_cancel₀ g hE]; ring

/-- Cherkas's transformation maps `polarRegion n P Q` into `cherkasImage P Q`. -/
theorem cherkasMap_mem_cherkasImage {n : ℕ} {P Q : MvPolynomial (Fin 2) ℝ} {p : ℝ × ℝ}
    (hp : p ∈ polarRegion n P Q) :
    cherkasMap n P Q p ∈ cherkasImage P Q := by
  rcases hp with ⟨hr, hD⟩
  refine ⟨div_pos (pow_pos hr (n - 1)) hD, ?_⟩
  simp only [cherkasMap_fst, cherkasMap_snd, one_sub_mul_div_one_add hD.ne']
  exact one_div_pos.mpr hD

private lemma rpow_inv_sub_one_pow {n : ℕ} (hn : 2 ≤ n) {w : ℝ} (hw : 0 < w) :
    (w ^ (1 / ((n : ℝ) - 1))) ^ (n - 1) = w := by
  have hne : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn; linarith
  rw [← Real.rpow_natCast, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
    ← Real.rpow_mul hw.le, one_div_mul_cancel hne, Real.rpow_one]

private lemma pow_rpow_inv_sub_one {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r) :
    (r ^ (n - 1)) ^ (1 / ((n : ℝ) - 1)) = r := by
  have hne : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn; linarith
  rw [← Real.rpow_natCast, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
    ← Real.rpow_mul hr.le, mul_one_div_cancel hne, Real.rpow_one]

/-- For $n \ge 2$, the inverse Cherkas map sends `cherkasImage P Q` into `polarRegion n P Q`. -/
theorem cherkasInv_mem_polarRegion {n : ℕ} {P Q : MvPolynomial (Fin 2) ℝ} (hn : 2 ≤ n)
    {q : ℝ × ℝ} (hq : q ∈ cherkasImage P Q) :
    cherkasInv n P Q q ∈ polarRegion n P Q := by
  rcases hq with ⟨hγ, hE⟩
  have hw : 0 < q.1 / (1 - polarB P Q q.2 * q.1) := div_pos hγ hE
  refine ⟨Real.rpow_pos_of_pos hw _, ?_⟩
  simp only [cherkasInv_fst, cherkasInv_snd, rpow_inv_sub_one_pow hn hw,
    one_add_mul_div_one_sub hE.ne']
  exact one_div_pos.mpr hE

/-- Left-inverse law `cherkasInv (cherkasMap p) = p` on `polarRegion n P Q` for $n \ge 2$. -/
theorem cherkasInv_cherkasMap {n : ℕ} {P Q : MvPolynomial (Fin 2) ℝ} (hn : 2 ≤ n)
    {p : ℝ × ℝ} (hp : p ∈ polarRegion n P Q) :
    cherkasInv n P Q (cherkasMap n P Q p) = p := by
  rcases hp with ⟨hr, hD⟩
  have hquot : p.1 ^ (n - 1) / (1 + polarB P Q p.2 * p.1 ^ (n - 1)) /
      (1 / (1 + polarB P Q p.2 * p.1 ^ (n - 1))) = p.1 ^ (n - 1) := by
    rw [div_eq_iff (one_div_ne_zero hD.ne'), mul_one_div]
  ext
  · simp only [cherkasInv_fst, cherkasMap_fst, cherkasMap_snd,
      one_sub_mul_div_one_add hD.ne', hquot]
    exact pow_rpow_inv_sub_one hn hr
  · rfl

/-- Right-inverse law `cherkasMap (cherkasInv q) = q` on `cherkasImage P Q` for $n \ge 2$. -/
theorem cherkasMap_cherkasInv {n : ℕ} {P Q : MvPolynomial (Fin 2) ℝ} (hn : 2 ≤ n)
    {q : ℝ × ℝ} (hq : q ∈ cherkasImage P Q) :
    cherkasMap n P Q (cherkasInv n P Q q) = q := by
  rcases hq with ⟨hγ, hE⟩
  have hw : 0 < q.1 / (1 - polarB P Q q.2 * q.1) := div_pos hγ hE
  ext
  · simp only [cherkasMap_fst, cherkasInv_fst, cherkasInv_snd, rpow_inv_sub_one_pow hn hw,
      one_add_mul_div_one_sub hE.ne']
    rw [div_eq_iff (one_div_ne_zero hE.ne'), mul_one_div]
  · rfl

/-- For $n \ge 2$, Cherkas's transformation is a bijection from `polarRegion n P Q` onto
`cherkasImage P Q`. -/
theorem bijOn_cherkasMap {n : ℕ} (hn : 2 ≤ n) (P Q : MvPolynomial (Fin 2) ℝ) :
    Set.BijOn (cherkasMap n P Q) (polarRegion n P Q) (cherkasImage P Q) :=
  ⟨fun _ hp ↦ cherkasMap_mem_cherkasImage hp,
    fun _ hp₁ _ hp₂ heq ↦ by rw [← cherkasInv_cherkasMap hn hp₁, heq, cherkasInv_cherkasMap hn hp₂],
    fun q hq ↦ ⟨cherkasInv n P Q q, cherkasInv_mem_polarRegion hn hq, cherkasMap_cherkasInv hn hq⟩⟩

/-- Cherkas's transformation is real-analytic, hence $C^\infty$, on `polarRegion n P Q`. -/
theorem contDiffOn_cherkasMap (n : ℕ) (P Q : MvPolynomial (Fin 2) ℝ) :
    ContDiffOn ℝ ⊤ (cherkasMap n P Q) (polarRegion n P Q) := by
  have hB : ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ polarB P Q p.2) (polarRegion n P Q) :=
    ((contDiff_polarB P Q).comp contDiff_snd).contDiffOn
  have hnum : ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ p.1 ^ (n - 1)) (polarRegion n P Q) :=
    contDiffOn_fst.pow (n - 1)
  have hden : ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ 1 + polarB P Q p.2 * p.1 ^ (n - 1))
      (polarRegion n P Q) :=
    contDiffOn_const.add (hB.mul hnum)
  exact (hnum.div hden fun p hp ↦ hp.2.ne').prodMk contDiffOn_snd

/-- The inverse Cherkas transformation is real-analytic, hence $C^\infty$, on
`cherkasImage P Q`. -/
theorem contDiffOn_cherkasInv (n : ℕ) (P Q : MvPolynomial (Fin 2) ℝ) :
    ContDiffOn ℝ ⊤ (cherkasInv n P Q) (cherkasImage P Q) := by
  have hB : ContDiffOn ℝ ⊤ (fun q : ℝ × ℝ ↦ polarB P Q q.2) (cherkasImage P Q) :=
    ((contDiff_polarB P Q).comp contDiff_snd).contDiffOn
  have hden : ContDiffOn ℝ ⊤ (fun q : ℝ × ℝ ↦ 1 - polarB P Q q.2 * q.1) (cherkasImage P Q) :=
    contDiffOn_const.sub (hB.mul contDiffOn_fst)
  have hquot : ContDiffOn ℝ ⊤ (fun q : ℝ × ℝ ↦ q.1 / (1 - polarB P Q q.2 * q.1))
      (cherkasImage P Q) :=
    contDiffOn_fst.div hden fun q hq ↦ hq.2.ne'
  have hrpow : ContDiffOn ℝ ⊤
      (fun q : ℝ × ℝ ↦ (q.1 / (1 - polarB P Q q.2 * q.1)) ^ (1 / ((n : ℝ) - 1)))
      (cherkasImage P Q) :=
    hquot.rpow_const_of_ne fun q hq ↦ (div_pos hq.1 hq.2).ne'
  exact hrpow.prodMk contDiffOn_snd

/-- Forward ODE transformation law under Cherkas's map: for $n \ge 2$, any polar curve $r(\theta)$
in `polarRegion n P Q` solving $dr/d\theta = A(\theta) r^n / (1 + B(\theta) r^{n-1})$ at $\theta$
transforms to a curve solving the Cherkas Abel equation
$d\gamma/d\theta = f(\theta) \gamma^3 + g(\theta) \gamma^2$ at $\theta$. -/
theorem hasDerivAt_cherkas_of_polar {n : ℕ} {P Q : MvPolynomial (Fin 2) ℝ} (hn : 2 ≤ n)
    {r : ℝ → ℝ} {θ : ℝ} (hp : (r θ, θ) ∈ polarRegion n P Q)
    (hr : HasDerivAt r (polarA P Q θ * r θ ^ n / (1 + polarB P Q θ * r θ ^ (n - 1))) θ) :
    HasDerivAt (fun φ ↦ (cherkasMap n P Q (r φ, φ)).1)
      (cherkasF n P Q θ * (cherkasMap n P Q (r θ, θ)).1 ^ 3 +
        cherkasG n P Q θ * (cherkasMap n P Q (r θ, θ)).1 ^ 2) θ := by
  have hmn : (n - 1 - 1) + n = (n - 1) + (n - 1) := by omega
  have hm_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  let u₀ : ℝ := r θ ^ (n - 1)
  let D : ℝ := 1 + polarB P Q θ * u₀
  have hD : D ≠ 0 := hp.2.ne'
  have hu : HasDerivAt (fun φ ↦ r φ ^ (n - 1)) (((n : ℝ) - 1) * polarA P Q θ * u₀ ^ 2 / D) θ := by
    have hp_raw := hr.pow (n - 1)
    have heq : ↑(n - 1) * r θ ^ (n - 1 - 1) * (polarA P Q θ * r θ ^ n / D) =
        ((n : ℝ) - 1) * polarA P Q θ * u₀ ^ 2 / D := by
      rw [hm_cast]
      have hpow_id : r θ ^ (n - 1 - 1) * r θ ^ n = u₀ ^ 2 := by
        dsimp only [u₀]; rw [← pow_add, hmn, pow_add, sq]
      calc ((n : ℝ) - 1) * r θ ^ (n - 1 - 1) * (polarA P Q θ * r θ ^ n / D)
          = ((n : ℝ) - 1) * polarA P Q θ * (r θ ^ (n - 1 - 1) * r θ ^ n) / D := by ring
        _ = ((n : ℝ) - 1) * polarA P Q θ * u₀ ^ 2 / D := by rw [hpow_id]
    rwa [heq] at hp_raw
  have hB : HasDerivAt (polarB P Q) (deriv (polarB P Q) θ) θ :=
    ((contDiff_polarB P Q).differentiable (by simp) θ).hasDerivAt
  have hv := (hB.fun_mul hu).const_add (1 : ℝ)
  have hdiv := hu.fun_div hv hD
  have hval : ((((n : ℝ) - 1) * polarA P Q θ * u₀ ^ 2 / D) * D -
      u₀ * (deriv (polarB P Q) θ * u₀ +
        polarB P Q θ * (((n : ℝ) - 1) * polarA P Q θ * u₀ ^ 2 / D))) / D ^ 2 =
      cherkasF n P Q θ * (cherkasMap n P Q (r θ, θ)).1 ^ 3 +
        cherkasG n P Q θ * (cherkasMap n P Q (r θ, θ)).1 ^ 2 := by
    rw [cherkasMap_fst, cherkasF_def, cherkasG_def]
    change ((((n : ℝ) - 1) * polarA P Q θ * u₀ ^ 2 / D) * D -
        u₀ * (deriv (polarB P Q) θ * u₀ +
          polarB P Q θ * (((n : ℝ) - 1) * polarA P Q θ * u₀ ^ 2 / D))) / D ^ 2 =
      (-((n : ℝ) - 1) * polarA P Q θ * polarB P Q θ) * (u₀ / D) ^ 3 +
        (((n : ℝ) - 1) * polarA P Q θ - deriv (polarB P Q) θ) * (u₀ / D) ^ 2
    have hD_rel : 1 - polarB P Q θ * (u₀ / D) = 1 / D := one_sub_mul_div_one_add hD
    have hsub : D - polarB P Q θ * u₀ = 1 := by dsimp only [D]; ring
    calc
      ((((n : ℝ) - 1) * polarA P Q θ * u₀ ^ 2 / D) * D -
          u₀ * (deriv (polarB P Q) θ * u₀ +
            polarB P Q θ * (((n : ℝ) - 1) * polarA P Q θ * u₀ ^ 2 / D))) / D ^ 2
          = ((((n : ℝ) - 1) * polarA P Q θ * u₀ ^ 2 / D) * (D - polarB P Q θ * u₀) -
              deriv (polarB P Q) θ * u₀ ^ 2) / D ^ 2 := by ring
      _ = (((n : ℝ) - 1) * polarA P Q θ * u₀ ^ 2 / D - deriv (polarB P Q) θ * u₀ ^ 2) / D ^ 2 := by
            rw [hsub, mul_one]
      _ = ((n : ℝ) - 1) * polarA P Q θ * (u₀ / D) ^ 2 * (1 / D) -
            deriv (polarB P Q) θ * (u₀ / D) ^ 2 := by field_simp [hD]
      _ = ((n : ℝ) - 1) * polarA P Q θ * (u₀ / D) ^ 2 * (1 - polarB P Q θ * (u₀ / D)) -
            deriv (polarB P Q) θ * (u₀ / D) ^ 2 := by rw [← hD_rel]
      _ = (-((n : ℝ) - 1) * polarA P Q θ * polarB P Q θ) * (u₀ / D) ^ 3 +
            (((n : ℝ) - 1) * polarA P Q θ - deriv (polarB P Q) θ) * (u₀ / D) ^ 2 := by ring
  rw [← hval]
  exact hdiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- Inverse ODE transformation law under Cherkas's inverse map: for $n \ge 2$, any curve
$\gamma(\theta)$ in `cherkasImage P Q` solving the Cherkas Abel equation
$d\gamma/d\theta = f(\theta) \gamma^3 + g(\theta) \gamma^2$ at $\theta$ transforms back to a curve
solving the polar equation $dr/d\theta = A(\theta) r^n / (1 + B(\theta) r^{n-1})$ at $\theta$. -/
theorem hasDerivAt_polar_of_cherkas {n : ℕ} {P Q : MvPolynomial (Fin 2) ℝ} (hn : 2 ≤ n)
    {γ : ℝ → ℝ} {θ : ℝ} (hq : (γ θ, θ) ∈ cherkasImage P Q)
    (hγ : HasDerivAt γ (cherkasF n P Q θ * γ θ ^ 3 + cherkasG n P Q θ * γ θ ^ 2) θ) :
    HasDerivAt (fun φ ↦ (cherkasInv n P Q (γ φ, φ)).1)
      (polarA P Q θ * (cherkasInv n P Q (γ θ, θ)).1 ^ n /
        (1 + polarB P Q θ * (cherkasInv n P Q (γ θ, θ)).1 ^ (n - 1))) θ := by
  rcases hq with ⟨hγ_pos, hE_pos⟩
  have hE_ne : 1 - polarB P Q θ * γ θ ≠ 0 := hE_pos.ne'
  have hw_pos : 0 < γ θ / (1 - polarB P Q θ * γ θ) := div_pos hγ_pos hE_pos
  have hn_ne : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn; linarith
  have hB : HasDerivAt (polarB P Q) (deriv (polarB P Q) θ) θ :=
    ((contDiff_polarB P Q).differentiable (by simp) θ).hasDerivAt
  have he := (hasDerivAt_const θ (1 : ℝ)).fun_sub (hB.fun_mul hγ)
  have hw : HasDerivAt (fun φ ↦ γ φ / (1 - polarB P Q φ * γ φ))
      (((n : ℝ) - 1) * polarA P Q θ * γ θ ^ 2 / (1 - polarB P Q θ * γ θ)) θ := by
    have hdiv := hγ.fun_div he hE_ne
    have hnum : ((cherkasF n P Q θ * γ θ ^ 3 + cherkasG n P Q θ * γ θ ^ 2) *
        (1 - polarB P Q θ * γ θ) -
        γ θ * (0 - (deriv (polarB P Q) θ * γ θ +
          polarB P Q θ * (cherkasF n P Q θ * γ θ ^ 3 + cherkasG n P Q θ * γ θ ^ 2)))) /
        (1 - polarB P Q θ * γ θ) ^ 2 =
        ((n : ℝ) - 1) * polarA P Q θ * γ θ ^ 2 / (1 - polarB P Q θ * γ θ) := by
      have htop : (cherkasF n P Q θ * γ θ ^ 3 + cherkasG n P Q θ * γ θ ^ 2) *
          (1 - polarB P Q θ * γ θ) -
          γ θ * (0 - (deriv (polarB P Q) θ * γ θ +
            polarB P Q θ * (cherkasF n P Q θ * γ θ ^ 3 + cherkasG n P Q θ * γ θ ^ 2))) =
          ((n : ℝ) - 1) * polarA P Q θ * γ θ ^ 2 * (1 - polarB P Q θ * γ θ) := by
        rw [cherkasF_def, cherkasG_def]; ring
      rw [htop, sq (1 - polarB P Q θ * γ θ), mul_div_mul_right _ _ hE_ne]
    rwa [hnum] at hdiv
  let p : ℝ := 1 / ((n : ℝ) - 1)
  let w₀ : ℝ := γ θ / (1 - polarB P Q θ * γ θ)
  let R₀ : ℝ := w₀ ^ p
  have hR_pow : R₀ ^ (n - 1) = w₀ := rpow_inv_sub_one_pow hn hw_pos
  have hR_n : R₀ ^ n = w₀ * R₀ := by
    have hn_succ : n = (n - 1) + 1 := by omega
    conv_lhs => rw [hn_succ, pow_succ, hR_pow]
  have hw_p_sub : w₀ ^ (p - 1) = R₀ / w₀ := by
    dsimp only [R₀]; rw [Real.rpow_sub hw_pos, Real.rpow_one]
  have hrpow := hw.rpow_const (p := p) (Or.inl hw_pos.ne')
  have hval : (((n : ℝ) - 1) * polarA P Q θ * γ θ ^ 2 / (1 - polarB P Q θ * γ θ)) *
        p * w₀ ^ (p - 1) =
      polarA P Q θ * (cherkasInv n P Q (γ θ, θ)).1 ^ n /
        (1 + polarB P Q θ * (cherkasInv n P Q (γ θ, θ)).1 ^ (n - 1)) := by
    rw [cherkasInv_fst]
    change (((n : ℝ) - 1) * polarA P Q θ * γ θ ^ 2 / (1 - polarB P Q θ * γ θ)) *
        p * w₀ ^ (p - 1) =
      polarA P Q θ * R₀ ^ n / (1 + polarB P Q θ * R₀ ^ (n - 1))
    rw [hR_n, hR_pow, hw_p_sub, one_add_mul_div_one_sub hE_ne]
    have hp_mul : ((n : ℝ) - 1) * p = 1 := mul_one_div_cancel hn_ne
    have hdiv_one : polarA P Q θ * (w₀ * R₀) / (1 / (1 - polarB P Q θ * γ θ)) =
        polarA P Q θ * (w₀ * (1 - polarB P Q θ * γ θ)) * R₀ := by
      rw [div_eq_iff (one_div_ne_zero hE_ne)]
      calc polarA P Q θ * (w₀ * R₀)
          = polarA P Q θ * R₀ * (w₀ * ((1 - polarB P Q θ * γ θ) *
              (1 / (1 - polarB P Q θ * γ θ)))) := by
            rw [mul_one_div_cancel hE_ne, mul_one]; ring
        _ = polarA P Q θ * (w₀ * (1 - polarB P Q θ * γ θ)) * R₀ *
              (1 / (1 - polarB P Q θ * γ θ)) := by ring
    have hwE : w₀ * (1 - polarB P Q θ * γ θ) = γ θ := div_mul_cancel₀ (γ θ) hE_ne
    rw [hdiv_one, hwE]
    calc
      (((n : ℝ) - 1) * polarA P Q θ * γ θ ^ 2 / (1 - polarB P Q θ * γ θ)) * p * (R₀ / w₀)
          = (((n : ℝ) - 1) * p) * polarA P Q θ * γ θ * R₀ *
              ((γ θ / (1 - polarB P Q θ * γ θ)) / w₀) := by ring
      _ = polarA P Q θ * γ θ * R₀ := by
            have hww : (γ θ / (1 - polarB P Q θ * γ θ)) / w₀ = 1 := div_self hw_pos.ne'
            rw [hp_mul, hww, one_mul, mul_one]
  rw [← hval]
  exact hrpow.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

/-! ### 4. Monomial Parity, Opposite-Parity Systems, and Cubic Example Wronskians -/

/-- When $M$ is odd, the trigonometric restriction of $c x_0^N x_1^M$ is an odd function. -/
theorem odd_trigEval_C_mul_X0_pow_mul_X1_pow (c : ℝ) (N : ℕ) {M : ℕ} (hM : Odd M) :
    Function.Odd (trigEval (MvPolynomial.C c * MvPolynomial.X 0 ^ N * MvPolynomial.X 1 ^ M)) := by
  intro θ
  simp only [trigEval_mul, trigEval_C, trigEval_pow, trigEval_X_zero, trigEval_X_one,
    Real.cos_neg, Real.sin_neg, hM.neg_pow]
  ring

/-- When $M$ is even, the trigonometric restriction of $c x_0^N x_1^M$ is an even function. -/
theorem even_trigEval_C_mul_X0_pow_mul_X1_pow (c : ℝ) (N : ℕ) {M : ℕ} (hM : Even M) :
    Function.Even (trigEval (MvPolynomial.C c * MvPolynomial.X 0 ^ N * MvPolynomial.X 1 ^ M)) := by
  intro θ
  simp only [trigEval_mul, trigEval_C, trigEval_pow, trigEval_X_zero, trigEval_X_one,
    Real.cos_neg, Real.sin_neg, hM.neg_pow]

/-- For any polynomial $R(x, y)$, the system with $P = y R$ and $Q = -x R$ has radial polar
coefficient $A(\theta) = 0$. -/
theorem polarA_mul_X1_neg_mul_X0 (R : MvPolynomial (Fin 2) ℝ) (θ : ℝ) :
    polarA (MvPolynomial.X 1 * R) (-MvPolynomial.X 0 * R) θ = 0 := by
  simp only [polarA, trigEval_mul, trigEval_neg, trigEval_X_zero, trigEval_X_one]; ring

/-- For any polynomial $R(x, y)$, the system with $P = y R$ and $Q = -x R$ has angular polar
coefficient $B(\theta) = -R(\cos\theta, \sin\theta)$. -/
theorem polarB_mul_X1_neg_mul_X0 (R : MvPolynomial (Fin 2) ℝ) (θ : ℝ) :
    polarB (MvPolynomial.X 1 * R) (-MvPolynomial.X 0 * R) θ = -trigEval R θ := by
  calc
    polarB (MvPolynomial.X 1 * R) (-MvPolynomial.X 0 * R) θ
        = -(Real.sin θ ^ 2 + Real.cos θ ^ 2) * trigEval R θ := by
          simp only [polarB, trigEval_mul, trigEval_neg, trigEval_X_zero, trigEval_X_one]; ring
    _ = -trigEval R θ := by rw [Real.sin_sq_add_cos_sq, neg_one_mul]

/-- For any polynomial $R(x, y)$, the system with $P = y R$ and $Q = -x R$ has cubic Cherkas
coefficient $f(\theta) = 0$, reducing the associated Abel equation to $d\gamma/d\theta =
-B'(\theta) \gamma^2$. -/
theorem cherkasF_mul_X1_neg_mul_X0 (n : ℕ) (R : MvPolynomial (Fin 2) ℝ) (θ : ℝ) :
    cherkasF n (MvPolynomial.X 1 * R) (-MvPolynomial.X 0 * R) θ = 0 := by
  rw [cherkasF_def, polarA_mul_X1_neg_mul_X0, mul_zero, zero_mul]

/-- Product of `v i ^ m i` over `m.support` for `m : Fin 2 →₀ ℕ` equals `v 0 ^ m 0 * v 1 ^ m 1`. -/
private lemma prod_support_fin2_eq (m : Fin 2 →₀ ℕ) (v : Fin 2 → ℝ) :
    (∏ i ∈ m.support, v i ^ m i) = v 0 ^ m 0 * v 1 ^ m 1 := by
  have hsub : (∏ i ∈ m.support, v i ^ m i) = ∏ i : Fin 2, v i ^ m i := by
    refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
    rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
  rw [hsub, Fin.prod_univ_two]

/-- If every nonzero monomial of $R(x, y)$ has odd degree in $y$, then $R(\cos\theta, \sin\theta)$
is odd, $(y R)(\cos\theta, \sin\theta)$ is even, and $(-x R)(\cos\theta, \sin\theta)$ is odd. -/
theorem odd_trigEval_of_odd_y_support {R : MvPolynomial (Fin 2) ℝ}
    (hR : ∀ m ∈ R.support, Odd (m 1)) :
    Function.Odd (trigEval R) ∧
      Function.Even (trigEval (MvPolynomial.X 1 * R)) ∧
      Function.Odd (trigEval (-MvPolynomial.X 0 * R)) := by
  have hR_odd : Function.Odd (trigEval R) := by
    intro θ
    rw [trigEval, trigEval, MvPolynomial.eval_eq, MvPolynomial.eval_eq, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [prod_support_fin2_eq, prod_support_fin2_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.cos_neg, Real.sin_neg, (hR m hm).neg_pow]
    ring
  refine ⟨hR_odd, fun θ ↦ ?_, fun θ ↦ ?_⟩
  · simp only [trigEval_mul, trigEval_X_one, Real.sin_neg, hR_odd θ]; ring
  · simp only [trigEval_mul, trigEval_neg, trigEval_X_zero, Real.cos_neg, hR_odd θ]; ring

/-- Family of cubic perturbations $P_c(x, y) = c x^2 y$ parameterized by $c \in \mathbb{R}$. -/
private noncomputable def cubicP (c : ℝ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.C c * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1

/-- Companion cubic perturbation $Q_1(x, y) = x y^2$. -/
private noncomputable def cubicQ : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2

private lemma polarA_cubic (c θ : ℝ) :
    polarA (cubicP c) cubicQ θ =
      c * Real.cos θ ^ 3 * Real.sin θ + Real.cos θ * Real.sin θ ^ 3 := by
  simp only [polarA, cubicP, cubicQ, trigEval_mul, trigEval_C, trigEval_pow,
    trigEval_X_zero, trigEval_X_one]; ring

private lemma polarB_cubic (c θ : ℝ) :
    polarB (cubicP c) cubicQ θ = (1 - c) * Real.cos θ ^ 2 * Real.sin θ ^ 2 := by
  simp only [polarB, cubicP, cubicQ, trigEval_mul, trigEval_C, trigEval_pow,
    trigEval_X_zero, trigEval_X_one]; ring

private lemma hasDerivAt_cos_pow_mul_sin_pow (a b : ℕ) (θ : ℝ) :
    HasDerivAt (fun t ↦ Real.cos t ^ a * Real.sin t ^ b)
      (-(a : ℝ) * Real.cos θ ^ (a - 1) * Real.sin θ ^ (b + 1) +
        (b : ℝ) * Real.cos θ ^ (a + 1) * Real.sin θ ^ (b - 1)) θ := by
  have hc : HasDerivAt (fun t ↦ Real.cos t ^ a)
      ((a : ℝ) * Real.cos θ ^ (a - 1) * (-Real.sin θ)) θ := (Real.hasDerivAt_cos θ).pow a
  have hs : HasDerivAt (fun t ↦ Real.sin t ^ b)
      ((b : ℝ) * Real.sin θ ^ (b - 1) * Real.cos θ) θ := (Real.hasDerivAt_sin θ).pow b
  convert hc.fun_mul hs using 1
  rw [pow_succ, pow_succ']; ring

private lemma deriv_polarB_cubic (c θ : ℝ) :
    deriv (polarB (cubicP c) cubicQ) θ =
      (1 - c) * (-2 * Real.cos θ * Real.sin θ ^ 3 + 2 * Real.cos θ ^ 3 * Real.sin θ) := by
  have hfun : polarB (cubicP c) cubicQ =
      fun t ↦ (1 - c) * (Real.cos t ^ 2 * Real.sin t ^ 2) := by ext t; rw [polarB_cubic]; ring
  rw [hfun, ((hasDerivAt_cos_pow_mul_sin_pow 2 2 θ).const_mul (1 - c)).deriv]; norm_num

private lemma cherkasG_cubic (c θ : ℝ) :
    cherkasG 3 (cubicP c) cubicQ θ =
      (4 * c - 2) * Real.cos θ ^ 3 * Real.sin θ +
        (4 - 2 * c) * Real.cos θ * Real.sin θ ^ 3 := by
  rw [cherkasG, polarA_cubic, deriv_polarB_cubic]; norm_num; ring

private lemma cherkasF_cubic (c θ : ℝ) :
    cherkasF 3 (cubicP c) cubicQ θ =
      2 * (c - 1) * c * Real.cos θ ^ 5 * Real.sin θ ^ 3 +
        2 * (c - 1) * Real.cos θ ^ 3 * Real.sin θ ^ 5 := by
  rw [cherkasF, polarA_cubic, polarB_cubic]; norm_num; ring

private lemma deriv_cherkasG_cubic (c θ : ℝ) :
    deriv (cherkasG 3 (cubicP c) cubicQ) θ =
      (4 * c - 2) * (-3 * Real.cos θ ^ 2 * Real.sin θ ^ 2 + Real.cos θ ^ 4) +
        (4 - 2 * c) * (-Real.sin θ ^ 4 + 3 * Real.cos θ ^ 2 * Real.sin θ ^ 2) := by
  have hd₁ := (hasDerivAt_cos_pow_mul_sin_pow 3 1 θ).const_mul (4 * c - 2)
  have hd₂ := (hasDerivAt_cos_pow_mul_sin_pow 1 3 θ).const_mul (4 - 2 * c)
  have hfun : cherkasG 3 (cubicP c) cubicQ = fun t ↦
      (4 * c - 2) * (Real.cos t ^ 3 * Real.sin t ^ 1) +
        (4 - 2 * c) * (Real.cos t ^ 1 * Real.sin t ^ 3) := by ext t; rw [cherkasG_cubic]; ring
  rw [hfun, (hd₁.fun_add hd₂).deriv]; norm_num

private lemma deriv_cherkasF_cubic (c θ : ℝ) :
    deriv (cherkasF 3 (cubicP c) cubicQ) θ =
      2 * (c - 1) * c * (-5 * Real.cos θ ^ 4 * Real.sin θ ^ 4 +
          3 * Real.cos θ ^ 6 * Real.sin θ ^ 2) +
        2 * (c - 1) * (-3 * Real.cos θ ^ 2 * Real.sin θ ^ 6 +
          5 * Real.cos θ ^ 4 * Real.sin θ ^ 4) := by
  have hd₁ := (hasDerivAt_cos_pow_mul_sin_pow 5 3 θ).const_mul (2 * (c - 1) * c)
  have hd₂ := (hasDerivAt_cos_pow_mul_sin_pow 3 5 θ).const_mul (2 * (c - 1))
  have hfun : cherkasF 3 (cubicP c) cubicQ = fun t ↦
      (2 * (c - 1) * c) * (Real.cos t ^ 5 * Real.sin t ^ 3) +
        (2 * (c - 1)) * (Real.cos t ^ 3 * Real.sin t ^ 5) := by ext t; rw [cherkasF_cubic]; ring
  rw [hfun, (hd₁.fun_add hd₂).deriv]; norm_num

/-- The first homogeneous degree-$3$ polynomial $P(x, y) = 2 x^2 y$ from the paper's cubic
example. -/
noncomputable def ex1P : MvPolynomial (Fin 2) ℝ :=
  2 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1

/-- The second homogeneous degree-$3$ polynomial $Q(x, y) = x y^2$ from the paper's cubic
example. -/
noncomputable def ex1Q : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2

private lemma ex1P_eq_cubicP : ex1P = cubicP 2 := by
  have hc : (MvPolynomial.C (2 : ℝ) : MvPolynomial (Fin 2) ℝ) = 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, map_add, map_one]; norm_num
  rw [ex1P, cubicP, hc]

private lemma ex1Q_eq_cubicQ : ex1Q = cubicQ := rfl

/-- The polynomial `ex1P` ($2 x^2 y$) is homogeneous of degree $3$. -/
theorem isHomogeneous_ex1P : ex1P.IsHomogeneous 3 := by
  rw [ex1P_eq_cubicP, cubicP]
  exact (MvPolynomial.isHomogeneous_C_mul_X_pow (2 : ℝ) (0 : Fin 2) 2).mul
    (MvPolynomial.isHomogeneous_X ℝ (1 : Fin 2))

/-- The polynomial `ex1Q` ($x y^2$) is homogeneous of degree $3$. -/
theorem isHomogeneous_ex1Q : ex1Q.IsHomogeneous 3 :=
  (MvPolynomial.isHomogeneous_X ℝ (0 : Fin 2)).mul (MvPolynomial.isHomogeneous_X_pow (1 : Fin 2) 2)

/-- The trigonometric restriction of `ex1P` ($2 \cos^2\theta \sin\theta$) is odd. -/
theorem odd_trigEval_ex1P : Function.Odd (trigEval ex1P) := by
  have h : Function.Odd (trigEval (cubicP 2)) := by
    simpa only [cubicP, pow_one] using odd_trigEval_C_mul_X0_pow_mul_X1_pow 2 2 odd_one
  rwa [← ex1P_eq_cubicP] at h

/-- The trigonometric restriction of `ex1Q` ($\cos\theta \sin^2\theta$) is even. -/
theorem even_trigEval_ex1Q : Function.Even (trigEval ex1Q) := fun θ ↦ by simp [ex1Q]

/-- For `ex1P` and `ex1Q` ($n = 3$), the quadratic Cherkas coefficient is
$g(\theta) = 6 \cos^3\theta \sin\theta$. -/
theorem cherkasG_ex1 :
    ∀ θ : ℝ, cherkasG 3 ex1P ex1Q θ = 6 * Real.cos θ ^ 3 * Real.sin θ := fun θ ↦ by
  rw [ex1P_eq_cubicP, ex1Q_eq_cubicQ, cherkasG_cubic]; ring

/-- Exact Wronskian identity for `ex1P` and `ex1Q`:
$f'(\theta) g(\theta) - f(\theta) g'(\theta) =
48 \sin\theta \cos^9\theta - 48 \sin\theta \cos^{11}\theta$ for every $\theta \in \mathbb{R}$. -/
theorem example1_4_wronskian_eq :
    ∀ θ : ℝ, deriv (cherkasF 3 ex1P ex1Q) θ * cherkasG 3 ex1P ex1Q θ -
        cherkasF 3 ex1P ex1Q θ * deriv (cherkasG 3 ex1P ex1Q) θ =
      48 * Real.sin θ * Real.cos θ ^ 9 - 48 * Real.sin θ * Real.cos θ ^ 11 := by
  intro θ
  rw [ex1P_eq_cubicP, ex1Q_eq_cubicQ, deriv_cherkasF_cubic, cherkasG_cubic,
    cherkasF_cubic, deriv_cherkasG_cubic]
  have hsq : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  have hs4 : Real.sin θ ^ 4 = (1 - Real.cos θ ^ 2) ^ 2 := by
    rw [show Real.sin θ ^ 4 = (Real.sin θ ^ 2) ^ 2 by ring, hsq]
  have hs6 : Real.sin θ ^ 6 = (1 - Real.cos θ ^ 2) ^ 3 := by
    rw [show Real.sin θ ^ 6 = (Real.sin θ ^ 2) ^ 3 by ring, hsq]
  calc
    (2 * (2 - 1) * 2 * (-5 * Real.cos θ ^ 4 * Real.sin θ ^ 4 +
          3 * Real.cos θ ^ 6 * Real.sin θ ^ 2) +
        2 * (2 - 1) * (-3 * Real.cos θ ^ 2 * Real.sin θ ^ 6 +
          5 * Real.cos θ ^ 4 * Real.sin θ ^ 4)) *
      ((4 * 2 - 2) * Real.cos θ ^ 3 * Real.sin θ +
        (4 - 2 * 2) * Real.cos θ * Real.sin θ ^ 3) -
    (2 * (2 - 1) * 2 * Real.cos θ ^ 5 * Real.sin θ ^ 3 +
        2 * (2 - 1) * Real.cos θ ^ 3 * Real.sin θ ^ 5) *
      ((4 * 2 - 2) * (-3 * Real.cos θ ^ 2 * Real.sin θ ^ 2 + Real.cos θ ^ 4) +
        (4 - 2 * 2) * (-Real.sin θ ^ 4 + 3 * Real.cos θ ^ 2 * Real.sin θ ^ 2))
        = Real.sin θ * Real.cos θ ^ 5 *
            (-120 * Real.cos θ ^ 2 * Real.sin θ ^ 4 + 48 * Real.cos θ ^ 4 * Real.sin θ ^ 2 -
              36 * Real.sin θ ^ 6 + 108 * Real.cos θ ^ 2 * Real.sin θ ^ 4 +
              12 * Real.sin θ ^ 4 * (3 * Real.sin θ ^ 2 + Real.cos θ ^ 2)) := by ring
    _ = 48 * Real.sin θ * Real.cos θ ^ 9 - 48 * Real.sin θ * Real.cos θ ^ 11 := by
          rw [hs6, hs4, hsq]; ring

/-- Disproof of the literal non-proportionality claim for `ex1P` and `ex1Q`: with $a = 2 / 9$, the
Wronskian identity $f'(\theta) g(\theta) - f(\theta) g'(\theta) = a g(\theta)^3$ holds for every
$\theta \in \mathbb{R}$. -/
theorem example1_4_satisfies_llz_condition :
    ∃ a : ℝ, ∀ θ : ℝ, deriv (cherkasF 3 ex1P ex1Q) θ * cherkasG 3 ex1P ex1Q θ -
      cherkasF 3 ex1P ex1Q θ * deriv (cherkasG 3 ex1P ex1Q) θ =
        a * (cherkasG 3 ex1P ex1Q θ) ^ 3 := by
  refine ⟨2 / 9, fun θ ↦ ?_⟩
  rw [example1_4_wronskian_eq θ, cherkasG_ex1 θ]
  have hsq : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  calc
    48 * Real.sin θ * Real.cos θ ^ 9 - 48 * Real.sin θ * Real.cos θ ^ 11
        = 48 * Real.sin θ * (1 - Real.cos θ ^ 2) * Real.cos θ ^ 9 := by ring
    _ = 48 * Real.sin θ * Real.sin θ ^ 2 * Real.cos θ ^ 9 := by rw [← hsq]
    _ = 2 / 9 * (6 * Real.cos θ ^ 3 * Real.sin θ) ^ 3 := by ring

/-- Repaired first homogeneous degree-$3$ polynomial $P(x, y) = 3 x^2 y$, which satisfies all
hypotheses of the planar center theorem while genuinely violating $f' g - f g' = a g^3$. -/
noncomputable def repairedEx1P : MvPolynomial (Fin 2) ℝ :=
  3 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1

/-- Companion homogeneous degree-$3$ polynomial $Q(x, y) = x y^2$ for the repaired cubic
example. -/
noncomputable def repairedEx1Q : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2

private lemma repairedEx1P_eq_cubicP : repairedEx1P = cubicP 3 := by
  have hc : (MvPolynomial.C (3 : ℝ) : MvPolynomial (Fin 2) ℝ) = 3 := by
    rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, map_add, map_add, map_one]; norm_num
  rw [repairedEx1P, cubicP, hc]

private lemma repairedEx1Q_eq_cubicQ : repairedEx1Q = cubicQ := rfl

/-- The repaired polynomial `repairedEx1P` ($3 x^2 y$) is homogeneous of degree $3$. -/
theorem isHomogeneous_repairedEx1P : repairedEx1P.IsHomogeneous 3 := by
  rw [repairedEx1P_eq_cubicP, cubicP]
  exact (MvPolynomial.isHomogeneous_C_mul_X_pow (3 : ℝ) (0 : Fin 2) 2).mul
    (MvPolynomial.isHomogeneous_X ℝ (1 : Fin 2))

/-- The companion polynomial `repairedEx1Q` ($x y^2$) is homogeneous of degree $3$. -/
theorem isHomogeneous_repairedEx1Q : repairedEx1Q.IsHomogeneous 3 := isHomogeneous_ex1Q

/-- The trigonometric restriction of `repairedEx1P` ($3 \cos^2\theta \sin\theta$) is odd. -/
theorem odd_trigEval_repairedEx1P : Function.Odd (trigEval repairedEx1P) := by
  have h : Function.Odd (trigEval (cubicP 3)) := by
    simpa only [cubicP, pow_one] using odd_trigEval_C_mul_X0_pow_mul_X1_pow 3 2 odd_one
  rwa [← repairedEx1P_eq_cubicP] at h

/-- The trigonometric restriction of `repairedEx1Q` ($\cos\theta \sin^2\theta$) is even. -/
theorem even_trigEval_repairedEx1Q : Function.Even (trigEval repairedEx1Q) := even_trigEval_ex1Q

/-- Repaired non-proportionality theorem: for $P(x, y) = 3 x^2 y$ and $Q(x, y) = x y^2$, no scalar
$a \in \mathbb{R}$ satisfies $f'(\theta) g(\theta) - f(\theta) g'(\theta) = a g(\theta)^3$ on
$[0, 2\pi]$. -/
theorem repaired_example1_4_not_llz :
    ∀ a : ℝ, ∃ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      deriv (cherkasF 3 repairedEx1P repairedEx1Q) θ *
          cherkasG 3 repairedEx1P repairedEx1Q θ -
        cherkasF 3 repairedEx1P repairedEx1Q θ *
          deriv (cherkasG 3 repairedEx1P repairedEx1Q) θ ≠
        a * (cherkasG 3 repairedEx1P repairedEx1Q θ) ^ 3 := by
  intro a
  by_contra! hall
  have h4 := hall (Real.pi / 4) ⟨by positivity, by linarith [Real.pi_pos]⟩
  have h3 := hall (Real.pi / 3) ⟨by positivity, by linarith [Real.pi_pos]⟩
  rw [repairedEx1P_eq_cubicP, repairedEx1Q_eq_cubicQ, deriv_cherkasF_cubic,
    cherkasG_cubic, cherkasF_cubic, deriv_cherkasG_cubic] at h4 h3
  rw [Real.cos_pi_div_four, Real.sin_pi_div_four] at h4
  rw [Real.cos_pi_div_three, Real.sin_pi_div_three] at h3
  set u := Real.sqrt 2 / 2
  have hu12 : u ^ 12 = (1 / 2) ^ 6 := by
    rw [show u ^ 12 = (u ^ 2) ^ 6 by ring, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  ring_nf at h4
  rw [hu12] at h4
  have ha : a = 1 / 2 := by linarith
  set v := Real.sqrt 3 / 2
  have hv2 : v ^ 2 = 3 / 4 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hv3 : v ^ 3 = 3 / 4 * v := by rw [show v ^ 3 = v ^ 2 * v by ring, hv2]
  have hv5 : v ^ 5 = (3 / 4) ^ 2 * v := by rw [show v ^ 5 = (v ^ 2) ^ 2 * v by ring, hv2]
  have hv7 : v ^ 7 = (3 / 4) ^ 3 * v := by rw [show v ^ 7 = (v ^ 2) ^ 3 * v by ring, hv2]
  have hv9 : v ^ 9 = (3 / 4) ^ 4 * v := by rw [show v ^ 9 = (v ^ 2) ^ 4 * v by ring, hv2]
  ring_nf at h3
  rw [hv9, hv7, hv5, hv3, ha] at h3
  have hv_pos : 0 < v := by positivity
  linarith

end Papers.arxiv_1707_02664
