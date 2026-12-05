module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Tuzov, "Two-step General Linear
   Methods for Retarded Functional Differential Equations", arXiv:1704.04619,
   https://arxiv.org/abs/1704.04619. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Piecewise

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Two-Step Runge–Kutta Methods for RFDEs: Core Definitions and Formulations

Core definitions, canonical Banach-space history carriers, ODE General Linear Method preconsistency
reduction, direct and $A$-method matrix-vector formulations of two-step Runge–Kutta (TSRK) methods
for retarded functional differential equations (RFDEs), local discretization error, global error,
and consistency and convergence notions (`arXiv:1704.04619v1`).

## Main declarations

- `HistorySpace`, `StageHistorySpace`, `historyShift`, `IsRFDELipschitz`, `IsRFDESolution`,
  `isRFDELipschitz_of_fderiv_bound`: canonical history spaces $C([-r, 0], E)$ and
  $C([-r, 0], E^{s+2})$, shift operator $u_t$, and RFDE initial-value problem setup.
- `IsTwoStepGLMPreconsistent`, `twoStepGLM_preconsistency_iff`: preconsistency reduction of
  $(s+2)$-input general linear methods to two-step Runge–Kutta methods for ODEs.
- `TSRKMethod`, `TSRKMethod.IsBasicValid`, `TSRKMethod.IsExplicit`, `TSRKMethod.IsOneStep`:
  polynomial-coefficient TSRK method structure and structural predicates.
- `TSRKMethod.uShiftedExt`, `TSRKMethod.aTildeShiftedExt`, `TSRKMethod.aShiftedExt`,
  `TSRKMethod.matM`, `TSRKMethod.matATilde`, `TSRKMethod.matA`, `TSRKMethod.stageRHS`,
  `TSRKMethod.IsTSRKStepDirect`, `TSRKMethod.IsTSRKStepMatrix`,
  `TSRKMethod.isTSRKStepDirect_iff_isTSRKStepMatrix`: continuous shifted coefficient extensions,
  $A$-method matrices, and equivalence between direct and matrix-vector TSRK step equations.
- `exactStageSeq`, `globalError`, `localDefectFun`, `localDefect`, `HasUniformStageConvergence`,
  `HasDiscreteStageConvergence`, `HasUniformStageConsistency`, `HasDiscreteStageConsistency`,
  `HasUniformConsistency`, `HasDiscreteConsistency`, `HasUniformConvergence`,
  `HasDiscreteConvergence`: exact trajectory, global error, local defect, and order definitions.

## Source correspondence

- `Two_step_RK_methods_for_RFDEs_Tuzov.tex` (`arXiv:1704.04619v1`):
  - Section 1 (Eqs. (1)–(5)): `IsTwoStepGLMPreconsistent`, `twoStepGLM_preconsistency_iff`.
  - Section 2 (Eqs. (6)–(19), Remark 2.1, Definitions 2.2–2.4):
    `HistorySpace`, `StageHistorySpace`, `historyShift`, `IsRFDELipschitz`, `IsRFDESolution`,
    `TSRKMethod`, `TSRKMethod.IsBasicValid`, `TSRKMethod.IsExplicit`, `TSRKMethod.IsOneStep`,
    `TSRKMethod.IsTSRKStepDirect`, `TSRKMethod.IsTSRKStepMatrix`,
    `TSRKMethod.isTSRKStepDirect_iff_isTSRKStepMatrix`, `exactStageSeq`, `globalError`,
    `localDefectFun`, `localDefect`, `HasUniformStageConvergence`, `HasDiscreteStageConvergence`,
    `HasUniformStageConsistency`, `HasDiscreteStageConsistency`.
  - Section 3 (Definitions 3.1–3.2): `HasUniformConsistency`, `HasDiscreteConsistency`,
    `HasUniformConvergence`, `HasDiscreteConvergence`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for verified statement discrepancies in Theorem 2.7,
Theorems 3.6–3.7, and Section 4.
-/

@[expose] public section

namespace Papers.arxiv_1704_04619

open Polynomial Asymptotics Filter

private lemma continuous_sum_finset {X E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] {ι : Type*} (s : Finset ι) {f : ι → X → E}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

section HistoryAndRFDE

/-- The space $\mathcal{C} = C([-r, 0], E)$ of continuous history functions equipped with the
canonical supremum norm. -/
abbrev HistorySpace (r : ℝ) (E : Type*) [TopologicalSpace E] :=
  C(Set.Icc (-r) 0, E)

/-- The product history space $\overline{\mathcal{C}} = C([-r, 0], E^{s+2})$ equipped with the
canonical supremum norm
$\vvvert \varphi \vvvert = \max_{\theta \in [-r, 0]} \max_j \|\varphi_j(\theta)\|$. -/
abbrev StageHistorySpace (s : ℕ) (r : ℝ) (E : Type*) [TopologicalSpace E] :=
  C(Set.Icc (-r) 0, Fin (s + 2) → E)

/-- Evaluation bound for a continuous history function in `HistorySpace r E`. -/
lemma norm_apply_le_historySpace {r : ℝ} {E : Type*} [NormedAddCommGroup E]
    (φ : HistorySpace r E) (θ : Set.Icc (-r) 0) : ‖φ θ‖ ≤ ‖φ‖ :=
  ContinuousMap.norm_coe_le_norm φ θ

/-- Supremum norm bound for a continuous history function in `HistorySpace r E`. -/
lemma norm_historySpace_le {r : ℝ} {E : Type*} [NormedAddCommGroup E]
    (φ : HistorySpace r E) {B : ℝ} (hB : 0 ≤ B) (h : ∀ θ : Set.Icc (-r) 0, ‖φ θ‖ ≤ B) :
    ‖φ‖ ≤ B :=
  (ContinuousMap.norm_le φ hB).mpr h

/-- Evaluation bound for a stage history function in `StageHistorySpace s r E`. -/
lemma norm_apply_le_stageHistorySpace {s : ℕ} {r : ℝ} {E : Type*} [NormedAddCommGroup E]
    (φ : StageHistorySpace s r E) (θ : Set.Icc (-r) 0) (j : Fin (s + 2)) :
    ‖φ θ j‖ ≤ ‖φ‖ :=
  le_trans (norm_le_pi_norm (φ θ) j) (ContinuousMap.norm_coe_le_norm φ θ)

/-- Supremum norm bound for a stage history function in `StageHistorySpace s r E`. -/
lemma norm_stageHistorySpace_le {s : ℕ} {r : ℝ} {E : Type*} [NormedAddCommGroup E]
    (φ : StageHistorySpace s r E) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ (θ : Set.Icc (-r) 0) (j : Fin (s + 2)), ‖φ θ j‖ ≤ B) : ‖φ‖ ≤ B := by
  refine (ContinuousMap.norm_le φ hB).mpr fun θ ↦ ?_
  rw [pi_norm_le_iff_of_nonneg hB]
  exact h θ

/-- Component-wise projection of a stage history function $z \in \overline{\mathcal{C}}$ to
$z^j \in \mathcal{C}$. -/
def stageComponent {s : ℕ} {r : ℝ} {E : Type*} [TopologicalSpace E]
    (z : StageHistorySpace s r E) (j : Fin (s + 2)) : HistorySpace r E where
  toFun θ := z θ j
  continuous_toFun := (continuous_apply j).comp z.continuous

@[simp, grind =] lemma stageComponent_apply {s : ℕ} {r : ℝ} {E : Type*} [TopologicalSpace E]
    (z : StageHistorySpace s r E) (j : Fin (s + 2)) (θ : Set.Icc (-r) 0) :
    stageComponent z j θ = z θ j := rfl

/-- Action of a real matrix on a vector-valued tuple `Fin n → E`. -/
def matVecMul {m n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : Matrix (Fin m) (Fin n) ℝ) (z : Fin n → E) : Fin m → E :=
  fun i ↦ ∑ j : Fin n, A i j • z j

@[simp, grind =] lemma matVecMul_apply {m n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : Matrix (Fin m) (Fin n) ℝ) (z : Fin n → E) (i : Fin m) :
    matVecMul A z i = ∑ j : Fin n, A i j • z j := rfl

/-- The shifted history segment $u_t(\theta) = u(t + \theta)$ for $\theta \in [-r, 0]$,
given continuity of $u$ on $[t - r, t]$. -/
def historyShift {r : ℝ} {E : Type*} [TopologicalSpace E] (u : ℝ → E) (t : ℝ)
    (hu : ContinuousOn u (Set.Icc (t - r) t)) : HistorySpace r E where
  toFun θ := u (t + θ.1)
  continuous_toFun := by
    refine hu.comp_continuous (continuous_const.add continuous_subtype_val) fun θ ↦ ?_
    exact ⟨by linarith [θ.2.1], by linarith [θ.2.2]⟩

/-- Evaluation of `historyShift` at $\theta \in [-r, 0]$. -/
@[simp, grind =] lemma historyShift_apply {r : ℝ} {E : Type*} [TopologicalSpace E]
    (u : ℝ → E) (t : ℝ) (hu : ContinuousOn u (Set.Icc (t - r) t)) (θ : Set.Icc (-r) 0) :
    historyShift u t hu θ = u (t + θ.1) := rfl

/-- The RFDE right-hand side $f : \mathbb{R} \times \mathcal{C} \to E$ is globally Lipschitz in its
second argument with constant $L \ge 0$. -/
def IsRFDELipschitz {r : ℝ} {E : Type*} [NormedAddCommGroup E]
    (f : ℝ → HistorySpace r E → E) (L : ℝ) : Prop :=
  0 ≤ L ∧ ∀ (t : ℝ) (φ ψ : HistorySpace r E), ‖f t φ - f t ψ‖ ≤ L * ‖φ - ψ‖

/-- Definitional unfolding of `IsRFDELipschitz`. -/
lemma isRFDELipschitz_def {r : ℝ} {E : Type*} [NormedAddCommGroup E]
    (f : ℝ → HistorySpace r E → E) (L : ℝ) :
    IsRFDELipschitz f L ↔
      0 ≤ L ∧ ∀ (t : ℝ) (φ ψ : HistorySpace r E), ‖f t φ - f t ψ‖ ≤ L * ‖φ - ψ‖ := Iff.rfl

/-- A bounded Fréchet derivative with respect to the second argument implies the Lipschitz
condition `IsRFDELipschitz`. -/
theorem isRFDELipschitz_of_fderiv_bound {r : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → HistorySpace r E → E) {L : ℝ} (hL : 0 ≤ L)
    (hdiff : ∀ (t : ℝ) (φ : HistorySpace r E), DifferentiableAt ℝ (f t) φ)
    (hbound : ∀ (t : ℝ) (φ : HistorySpace r E), ‖fderiv ℝ (f t) φ‖ ≤ L) :
    IsRFDELipschitz f L := by
  refine ⟨hL, fun t φ ψ ↦ ?_⟩
  exact Convex.norm_image_sub_le_of_norm_fderiv_le (fun x _ ↦ hdiff t x) (fun x _ ↦ hbound t x)
    convex_univ (Set.mem_univ ψ) (Set.mem_univ φ)

/-- A classical solution $y : [t_0 - r, T] \to E$ of the initial value problem
$y'(t) = f(t, y_t)$ on $[t_0, T]$, $y_{t_0} = \phi_0$. -/
structure IsRFDESolution {r : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → HistorySpace r E → E) (t0 T : ℝ) (φ0 : HistorySpace r E) (y : ℝ → E) : Prop where
  /-- Continuity of $y$ on $[t_0 - r, T]$. -/
  continuousOn : ContinuousOn y (Set.Icc (t0 - r) T)
  /-- Initial history condition $y(t_0 + \theta) = \phi_0(\theta)$ for $\theta \in [-r, 0]$. -/
  initial_eq : ∀ θ : Set.Icc (-r) 0, y (t0 + θ.1) = φ0 θ
  /-- Differential equation $y'(t) = f(t, y_t)$ on $[t_0, T]$. -/
  hasDerivWithinAt : ∀ (t : ℝ) (ht : t ∈ Set.Icc t0 T),
    HasDerivWithinAt y (f t (historyShift y t (continuousOn.mono (by
      intro x hx
      exact ⟨by linarith [hx.1, ht.1], by linarith [hx.2, ht.2]⟩)))) (Set.Icc t0 T) t

end HistoryAndRFDE

section ODEPreconsistency

/-- Preconsistency conditions $V u = u$ and $U u = \mathbf{1}$ for $(s+2)$-input two-step general
linear methods with $u = (1, 1, 0, \dots, 0)^T$. -/
def IsTwoStepGLMPreconsistent (s : ℕ) (U : Matrix (Fin s) (Fin (s + 2)) ℝ)
    (V : Matrix (Fin (s + 2)) (Fin (s + 2)) ℝ) : Prop :=
  let uVec : Fin (s + 2) → ℝ := fun j ↦ if (j : ℕ) < 2 then 1 else 0
  (∀ i : Fin (s + 2), ∑ j : Fin (s + 2), V i j * uVec j = uVec i) ∧
  (∀ i : Fin s, ∑ j : Fin (s + 2), U i j * uVec j = 1)

/-- Preconsistency for a $(s+2)$-input two-step GLM is equivalent to $u_{i,1} = 1 - u_{i,0}$ and
$v_{0,1} = 1 - v_{0,0}$ (alongside the consistency rows of $V$). -/
theorem twoStepGLM_preconsistency_iff (s : ℕ) (U : Matrix (Fin s) (Fin (s + 2)) ℝ)
    (V : Matrix (Fin (s + 2)) (Fin (s + 2)) ℝ) :
    IsTwoStepGLMPreconsistent s U V ↔
      (∀ i : Fin (s + 2), V i 0 + V i 1 = if (i : ℕ) < 2 then 1 else 0) ∧
      (∀ i : Fin s, U i 1 = 1 - U i 0) := by
  dsimp only [IsTwoStepGLMPreconsistent]
  have hsum : ∀ (w : Fin (s + 2) → ℝ),
      (∑ j : Fin (s + 2), w j * (if (j : ℕ) < 2 then (1 : ℝ) else 0)) = w 0 + w 1 := by
    intro w
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp [Finset.sum_eq_zero]
  simp only [hsum]
  constructor
  · rintro ⟨hV, hU⟩
    refine ⟨hV, fun i ↦ ?_⟩
    linarith [hU i]
  · rintro ⟨hV, hU⟩
    refine ⟨hV, fun i ↦ ?_⟩
    linarith [hU i]

end ODEPreconsistency

section TSRKDefinitions

/-- A two-step Runge–Kutta (TSRK) method with $s$ stages, specified by abscissae
$c_i \in \mathbb{R}$ and polynomial coefficient functions
$a_{ij}, \widetilde{a}_{ij}, u_i, b_j, \widetilde{b}_j, v$. -/
@[ext] structure TSRKMethod (s : ℕ) where
  /-- Stage abscissae $c_1, \dots, c_s$. -/
  c : Fin s → ℝ
  /-- Current-step stage matrix polynomials $a_{ij}(\alpha)$. -/
  a : Fin s → Fin s → Polynomial ℝ
  /-- Previous-step stage matrix polynomials $\widetilde{a}_{ij}(\alpha)$. -/
  aTilde : Fin s → Fin s → Polynomial ℝ
  /-- Stage history weight polynomials $u_i(\alpha)$. -/
  u : Fin s → Polynomial ℝ
  /-- Current-step output weight polynomials $b_j(\alpha)$. -/
  b : Fin s → Polynomial ℝ
  /-- Previous-step output weight polynomials $\widetilde{b}_j(\alpha)$. -/
  bTilde : Fin s → Polynomial ℝ
  /-- Output history weight polynomial $v(\alpha)$. -/
  v : Polynomial ℝ

namespace TSRKMethod

variable {s : ℕ}

/-- Standing coefficient assumptions: $c_i \ge 0$, $a_{ij}(0) = \widetilde{a}_{ij}(0) = 0$,
$u_i(0) = 1$, $b_j(0) = \widetilde{b}_j(0) = 0$, and $v(0) = 1$. -/
def IsBasicValid (M : TSRKMethod s) : Prop :=
  (∀ i, 0 ≤ M.c i) ∧
  (∀ i j, (M.a i j).eval 0 = 0) ∧
  (∀ i j, (M.aTilde i j).eval 0 = 0) ∧
  (∀ i, (M.u i).eval 0 = 1) ∧
  (∀ j, (M.b j).eval 0 = 0) ∧
  (∀ j, (M.bTilde j).eval 0 = 0) ∧
  (M.v.eval 0 = 1)

/-- Definitional unfolding of `IsBasicValid`. -/
lemma isBasicValid_def (M : TSRKMethod s) :
    M.IsBasicValid ↔
      (∀ i, 0 ≤ M.c i) ∧
      (∀ i j, (M.a i j).eval 0 = 0) ∧
      (∀ i j, (M.aTilde i j).eval 0 = 0) ∧
      (∀ i, (M.u i).eval 0 = 1) ∧
      (∀ j, (M.b j).eval 0 = 0) ∧
      (∀ j, (M.bTilde j).eval 0 = 0) ∧
      (M.v.eval 0 = 1) := Iff.rfl

/-- A TSRK method is explicit if $a_{ij} = 0$ whenever $j \ge i$. -/
def IsExplicit (M : TSRKMethod s) : Prop :=
  ∀ i j : Fin s, i ≤ j → M.a i j = 0

/-- Definitional unfolding of `IsExplicit`. -/
lemma isExplicit_def (M : TSRKMethod s) :
    M.IsExplicit ↔ ∀ i j : Fin s, i ≤ j → M.a i j = 0 := Iff.rfl

/-- One-step Runge–Kutta specialization: $u_i = 1$, $\widetilde{a}_{ij} = 0$, $v = 1$,
and $\widetilde{b}_j = 0$. -/
def IsOneStep (M : TSRKMethod s) : Prop :=
  (∀ i, M.u i = 1) ∧ (∀ i j, M.aTilde i j = 0) ∧ M.v = 1 ∧ (∀ j, M.bTilde j = 0)

/-- Definitional unfolding of `IsOneStep`. -/
lemma isOneStep_def (M : TSRKMethod s) :
    M.IsOneStep ↔
      (∀ i, M.u i = 1) ∧ (∀ i j, M.aTilde i j = 0) ∧ M.v = 1 ∧ (∀ j, M.bTilde j = 0) := Iff.rfl

/-- Augmented abscissae $c_1, \dots, c_{s+1}$ with $c_{s+1} = 1$. -/
def cExt (M : TSRKMethod s) (i : Fin (s + 1)) : ℝ :=
  Fin.lastCases 1 M.c i

@[simp, grind =] lemma cExt_castSucc (M : TSRKMethod s) (i : Fin s) :
    M.cExt i.castSucc = M.c i := by
  simp [cExt]

@[simp, grind =] lemma cExt_last (M : TSRKMethod s) :
    M.cExt (Fin.last s) = 1 := by
  simp [cExt]

lemma cExt_nonneg (M : TSRKMethod s) (hM : M.IsBasicValid) (i : Fin (s + 1)) :
    0 ≤ M.cExt i := by
  refine Fin.lastCases ?_ ?_ i
  · simp
  · intro j; rw [cExt_castSucc]; exact hM.1 j

/-- Upper bound $1 + \sum_i |c_i|$ on the extended nodes `cExt`. -/
noncomputable def maxAbsNode (M : TSRKMethod s) : ℝ :=
  1 + ∑ i : Fin (s + 1), |M.cExt i|

lemma abs_cExt_le_maxAbsNode (M : TSRKMethod s) (i : Fin (s + 1)) :
    |M.cExt i| ≤ M.maxAbsNode := by
  dsimp only [maxAbsNode]
  have hle : |M.cExt i| ≤ ∑ j : Fin (s + 1), |M.cExt j| :=
    Finset.single_le_sum (f := fun j : Fin (s + 1) ↦ |M.cExt j|)
      (fun j _ ↦ abs_nonneg (M.cExt j)) (Finset.mem_univ i)
  linarith

lemma one_le_maxAbsNode (M : TSRKMethod s) : 1 ≤ M.maxAbsNode := by
  dsimp only [maxAbsNode]
  have hnonneg : 0 ≤ ∑ j : Fin (s + 1), |M.cExt j| :=
    Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  linarith

/-- Augmented polynomials $u_1, \dots, u_{s+1}$ with $u_{s+1} = v$. -/
def uExt (M : TSRKMethod s) (i : Fin (s + 1)) : Polynomial ℝ :=
  Fin.lastCases M.v M.u i

@[simp, grind =] lemma uExt_castSucc (M : TSRKMethod s) (i : Fin s) :
    M.uExt i.castSucc = M.u i := by
  simp [uExt]

@[simp, grind =] lemma uExt_last (M : TSRKMethod s) :
    M.uExt (Fin.last s) = M.v := by
  simp [uExt]

lemma uExt_eval_zero (M : TSRKMethod s) (hM : M.IsBasicValid) (i : Fin (s + 1)) :
    (M.uExt i).eval 0 = 1 := by
  refine Fin.lastCases ?_ ?_ i
  · simp [hM.2.2.2.2.2.2]
  · intro j; simp [hM.2.2.2.1 j]

/-- Augmented polynomials $\widetilde{a}_{1j}, \dots, \widetilde{a}_{s+1,j}$ with
$\widetilde{a}_{s+1,j} = \widetilde{b}_j$. -/
def aTildeExt (M : TSRKMethod s) (i : Fin (s + 1)) (j : Fin s) : Polynomial ℝ :=
  Fin.lastCases (M.bTilde j) (fun k ↦ M.aTilde k j) i

@[simp, grind =] lemma aTildeExt_castSucc (M : TSRKMethod s) (i j : Fin s) :
    M.aTildeExt i.castSucc j = M.aTilde i j := by
  simp [aTildeExt]

@[simp, grind =] lemma aTildeExt_last (M : TSRKMethod s) (j : Fin s) :
    M.aTildeExt (Fin.last s) j = M.bTilde j := by
  simp [aTildeExt]

lemma aTildeExt_eval_zero (M : TSRKMethod s) (hM : M.IsBasicValid) (i : Fin (s + 1)) (j : Fin s) :
    (M.aTildeExt i j).eval 0 = 0 := by
  refine Fin.lastCases ?_ ?_ i
  · simp [hM.2.2.2.2.2.1 j]
  · intro k; simp [hM.2.2.1 k j]

/-- Augmented polynomials $a_{1j}, \dots, a_{s+1,j}$ with $a_{s+1,j} = b_j$. -/
def aExt (M : TSRKMethod s) (i : Fin (s + 1)) (j : Fin s) : Polynomial ℝ :=
  Fin.lastCases (M.b j) (fun k ↦ M.a k j) i

@[simp, grind =] lemma aExt_castSucc (M : TSRKMethod s) (i j : Fin s) :
    M.aExt i.castSucc j = M.a i j := by
  simp [aExt]

@[simp, grind =] lemma aExt_last (M : TSRKMethod s) (j : Fin s) :
    M.aExt (Fin.last s) j = M.b j := by
  simp [aExt]

lemma aExt_eval_zero (M : TSRKMethod s) (hM : M.IsBasicValid) (i : Fin (s + 1)) (j : Fin s) :
    (M.aExt i j).eval 0 = 0 := by
  refine Fin.lastCases ?_ ?_ i
  · simp [hM.2.2.2.2.1 j]
  · intro k; simp [hM.2.1 k j]

/-- Continuous shifted coefficient $\overline{u}_i(\omega / h)$ extended by $1$ for
$\omega < -c_i h$. -/
noncomputable def uShiftedExt (M : TSRKMethod s) (h : ℝ) (i : Fin (s + 1)) (ω : ℝ) : ℝ :=
  if -M.cExt i * h ≤ ω then (M.uExt i).eval (ω / h + M.cExt i) else 1

/-- Continuous shifted coefficient $\overline{\widetilde{a}}_{ij}(\omega / h)$ extended by $0$
for $\omega < -c_i h$. -/
noncomputable def aTildeShiftedExt (M : TSRKMethod s) (h : ℝ) (i : Fin (s + 1)) (j : Fin s)
    (ω : ℝ) : ℝ :=
  if -M.cExt i * h ≤ ω then (M.aTildeExt i j).eval (ω / h + M.cExt i) else 0

/-- Continuous shifted coefficient $\overline{a}_{ij}(\omega / h)$ extended by $0$ for
$\omega < -c_i h$. -/
noncomputable def aShiftedExt (M : TSRKMethod s) (h : ℝ) (i : Fin (s + 1)) (j : Fin s)
    (ω : ℝ) : ℝ :=
  if -M.cExt i * h ≤ ω then (M.aExt i j).eval (ω / h + M.cExt i) else 0

lemma uShiftedExt_of_ge (M : TSRKMethod s) (h : ℝ) (i : Fin (s + 1)) {ω : ℝ}
    (hω : -M.cExt i * h ≤ ω) :
    M.uShiftedExt h i ω = (M.uExt i).eval (ω / h + M.cExt i) :=
  ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hω)

lemma uShiftedExt_of_lt (M : TSRKMethod s) (h : ℝ) (i : Fin (s + 1)) {ω : ℝ}
    (hω : ω < -M.cExt i * h) :
    M.uShiftedExt h i ω = 1 :=
  ite_eq_right_iff.mpr fun hle ↦ False.elim ((not_le.mpr hω) hle)

lemma aTildeShiftedExt_of_ge (M : TSRKMethod s) (h : ℝ) (i : Fin (s + 1)) (j : Fin s) {ω : ℝ}
    (hω : -M.cExt i * h ≤ ω) :
    M.aTildeShiftedExt h i j ω = (M.aTildeExt i j).eval (ω / h + M.cExt i) :=
  ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hω)

lemma aTildeShiftedExt_of_lt (M : TSRKMethod s) (h : ℝ) (i : Fin (s + 1)) (j : Fin s) {ω : ℝ}
    (hω : ω < -M.cExt i * h) :
    M.aTildeShiftedExt h i j ω = 0 :=
  ite_eq_right_iff.mpr fun hle ↦ False.elim ((not_le.mpr hω) hle)

lemma aShiftedExt_of_ge (M : TSRKMethod s) (h : ℝ) (i : Fin (s + 1)) (j : Fin s) {ω : ℝ}
    (hω : -M.cExt i * h ≤ ω) :
    M.aShiftedExt h i j ω = (M.aExt i j).eval (ω / h + M.cExt i) :=
  ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hω)

lemma aShiftedExt_of_lt (M : TSRKMethod s) (h : ℝ) (i : Fin (s + 1)) (j : Fin s) {ω : ℝ}
    (hω : ω < -M.cExt i * h) :
    M.aShiftedExt h i j ω = 0 :=
  ite_eq_right_iff.mpr fun hle ↦ False.elim ((not_le.mpr hω) hle)

/-- Continuity of `uShiftedExt` on $\mathbb{R}$ for $h \ne 0$ under `IsBasicValid`. -/
theorem continuous_uShiftedExt (M : TSRKMethod s) (hM : M.IsBasicValid) {h : ℝ} (hh : h ≠ 0)
    (i : Fin (s + 1)) : Continuous (M.uShiftedExt h i) := by
  unfold uShiftedExt
  refine Continuous.if_le ?_ continuous_const continuous_const continuous_id fun ω hω ↦ ?_
  · exact (M.uExt i).continuous.comp ((continuous_id.div_const h).add continuous_const)
  · have harg : ω / h + M.cExt i = 0 := by
      rw [← hω, neg_mul, neg_div, mul_div_cancel_right₀ _ hh, neg_add_cancel]
    rw [harg, M.uExt_eval_zero hM i]

/-- Continuity of `aTildeShiftedExt` on $\mathbb{R}$ for $h \ne 0$ under `IsBasicValid`. -/
theorem continuous_aTildeShiftedExt (M : TSRKMethod s) (hM : M.IsBasicValid) {h : ℝ} (hh : h ≠ 0)
    (i : Fin (s + 1)) (j : Fin s) : Continuous (M.aTildeShiftedExt h i j) := by
  unfold aTildeShiftedExt
  refine Continuous.if_le ?_ continuous_const continuous_const continuous_id fun ω hω ↦ ?_
  · exact (M.aTildeExt i j).continuous.comp ((continuous_id.div_const h).add continuous_const)
  · have harg : ω / h + M.cExt i = 0 := by
      rw [← hω, neg_mul, neg_div, mul_div_cancel_right₀ _ hh, neg_add_cancel]
    rw [harg, M.aTildeExt_eval_zero hM i j]

/-- Continuity of `aShiftedExt` on $\mathbb{R}$ for $h \ne 0$ under `IsBasicValid`. -/
theorem continuous_aShiftedExt (M : TSRKMethod s) (hM : M.IsBasicValid) {h : ℝ} (hh : h ≠ 0)
    (i : Fin (s + 1)) (j : Fin s) : Continuous (M.aShiftedExt h i j) := by
  unfold aShiftedExt
  refine Continuous.if_le ?_ continuous_const continuous_const continuous_id fun ω hω ↦ ?_
  · exact (M.aExt i j).continuous.comp ((continuous_id.div_const h).add continuous_const)
  · have harg : ω / h + M.cExt i = 0 := by
      rw [← hω, neg_mul, neg_div, mul_div_cancel_right₀ _ hh, neg_add_cancel]
    rw [harg, M.aExt_eval_zero hM i j]

/-- The $(s+2) \times (s+2)$ propagation matrix $M(\omega)$ of the $A$-method formulation. -/
noncomputable def matM (M : TSRKMethod s) (h ω : ℝ) : Matrix (Fin (s + 2)) (Fin (s + 2)) ℝ :=
  fun row col ↦
    Fin.lastCases
      (if col = (Fin.last s).castSucc then 1 else 0)
      (fun i ↦
        if col = (Fin.last s).castSucc then M.uShiftedExt h i ω
        else if col = Fin.last (s + 1) then 1 - M.uShiftedExt h i ω
        else 0)
      row

/-- The $(s+2) \times (s+2)$ previous-step stage matrix $\widetilde{\mathcal{A}}(\omega)$ of the
$A$-method formulation. -/
noncomputable def matATilde (M : TSRKMethod s) (h ω : ℝ) :
    Matrix (Fin (s + 2)) (Fin (s + 2)) ℝ :=
  fun row col ↦
    Fin.lastCases 0
      (fun i ↦
        Fin.lastCases 0
          (fun j ↦
            Fin.lastCases 0 (fun k ↦ M.aTildeShiftedExt h i k ω) j)
          col)
      row

/-- The $(s+2) \times (s+2)$ current-step stage matrix $\mathcal{A}(\omega)$ of the
$A$-method formulation. -/
noncomputable def matA (M : TSRKMethod s) (h ω : ℝ) :
    Matrix (Fin (s + 2)) (Fin (s + 2)) ℝ :=
  fun row col ↦
    Fin.lastCases 0
      (fun i ↦
        Fin.lastCases 0
          (fun j ↦
            Fin.lastCases 0 (fun k ↦ M.aShiftedExt h i k ω) j)
          col)
      row

lemma matM_apply (M : TSRKMethod s) (h ω : ℝ) (row col : Fin (s + 2)) :
    M.matM h ω row col =
      Fin.lastCases
        (if col = (Fin.last s).castSucc then 1 else 0)
        (fun i ↦
          if col = (Fin.last s).castSucc then M.uShiftedExt h i ω
          else if col = Fin.last (s + 1) then 1 - M.uShiftedExt h i ω
          else 0)
        row := rfl

@[simp, grind =] lemma matM_castSucc (M : TSRKMethod s) (h ω : ℝ) (i : Fin (s + 1))
    (col : Fin (s + 2)) :
    M.matM h ω i.castSucc col =
      if col = (Fin.last s).castSucc then M.uShiftedExt h i ω
      else if col = Fin.last (s + 1) then 1 - M.uShiftedExt h i ω
      else 0 := by
  simp [matM_apply]

@[simp, grind =] lemma matM_last (M : TSRKMethod s) (h ω : ℝ) (col : Fin (s + 2)) :
    M.matM h ω (Fin.last (s + 1)) col =
      if col = (Fin.last s).castSucc then 1 else 0 := by
  simp [matM_apply]

lemma matATilde_apply (M : TSRKMethod s) (h ω : ℝ) (row col : Fin (s + 2)) :
    M.matATilde h ω row col =
      Fin.lastCases 0
        (fun i ↦
          Fin.lastCases 0
            (fun j ↦
              Fin.lastCases 0 (fun k ↦ M.aTildeShiftedExt h i k ω) j)
            col)
        row := rfl

@[simp, grind =] lemma matATilde_last_row (M : TSRKMethod s) (h ω : ℝ) (col : Fin (s + 2)) :
    M.matATilde h ω (Fin.last (s + 1)) col = 0 := by
  simp [matATilde_apply]

@[simp, grind =] lemma matATilde_castSucc_castSucc_castSucc (M : TSRKMethod s) (h ω : ℝ)
    (i : Fin (s + 1)) (k : Fin s) :
    M.matATilde h ω i.castSucc k.castSucc.castSucc = M.aTildeShiftedExt h i k ω := by
  simp [matATilde_apply]

lemma matA_apply (M : TSRKMethod s) (h ω : ℝ) (row col : Fin (s + 2)) :
    M.matA h ω row col =
      Fin.lastCases 0
        (fun i ↦
          Fin.lastCases 0
            (fun j ↦
              Fin.lastCases 0 (fun k ↦ M.aShiftedExt h i k ω) j)
            col)
        row := rfl

@[simp, grind =] lemma matA_last_row (M : TSRKMethod s) (h ω : ℝ) (col : Fin (s + 2)) :
    M.matA h ω (Fin.last (s + 1)) col = 0 := by
  simp [matA_apply]

@[simp, grind =] lemma matA_castSucc_castSucc_castSucc (M : TSRKMethod s) (h ω : ℝ)
    (i : Fin (s + 1)) (k : Fin s) :
    M.matA h ω i.castSucc k.castSucc.castSucc = M.aShiftedExt h i k ω := by
  simp [matA_apply]

lemma matVecMul_matM_castSucc (M : TSRKMethod s) (h ω : ℝ) {E : Type*} [AddCommGroup E]
    [Module ℝ E] (z : Fin (s + 2) → E) (i : Fin (s + 1)) :
    matVecMul (M.matM h ω) z i.castSucc =
      (1 - M.uShiftedExt h i ω) • z (Fin.last (s + 1)) +
        M.uShiftedExt h i ω • z (Fin.last s).castSucc := by
  dsimp only [matVecMul, matM]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have hneq : (Fin.last (s + 1) : Fin (s + 2)) ≠ (Fin.last s).castSucc :=
    (Fin.castSucc_ne_last (Fin.last s)).symm
  simp only [Fin.lastCases_castSucc, Fin.castSucc_inj, Fin.castSucc_ne_last, hneq, ↓reduceIte,
    zero_smul, Finset.sum_const_zero, zero_add]
  rw [add_comm]

lemma matVecMul_matM_last (M : TSRKMethod s) (h ω : ℝ) {E : Type*} [AddCommGroup E]
    [Module ℝ E] (z : Fin (s + 2) → E) :
    matVecMul (M.matM h ω) z (Fin.last (s + 1)) = z (Fin.last s).castSucc := by
  dsimp only [matVecMul, matM]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have hneq : (Fin.last (s + 1) : Fin (s + 2)) ≠ (Fin.last s).castSucc :=
    (Fin.castSucc_ne_last (Fin.last s)).symm
  simp [Fin.castSucc_inj, Fin.castSucc_ne_last, hneq]

lemma matVecMul_matATilde_castSucc (M : TSRKMethod s) (h ω : ℝ) {E : Type*} [AddCommGroup E]
    [Module ℝ E] (w : Fin (s + 2) → E) (i : Fin (s + 1)) :
    matVecMul (M.matATilde h ω) w i.castSucc =
      ∑ k : Fin s, M.aTildeShiftedExt h i k ω • w k.castSucc.castSucc := by
  dsimp only [matVecMul, matATilde]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp

lemma matVecMul_matATilde_last (M : TSRKMethod s) (h ω : ℝ) {E : Type*} [AddCommGroup E]
    [Module ℝ E] (w : Fin (s + 2) → E) :
    matVecMul (M.matATilde h ω) w (Fin.last (s + 1)) = 0 := by
  simp [matVecMul, matATilde]

lemma matVecMul_matA_castSucc (M : TSRKMethod s) (h ω : ℝ) {E : Type*} [AddCommGroup E]
    [Module ℝ E] (w : Fin (s + 2) → E) (i : Fin (s + 1)) :
    matVecMul (M.matA h ω) w i.castSucc =
      ∑ k : Fin s, M.aShiftedExt h i k ω • w k.castSucc.castSucc := by
  dsimp only [matVecMul, matA]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp

lemma matVecMul_matA_last (M : TSRKMethod s) (h ω : ℝ) {E : Type*} [AddCommGroup E]
    [Module ℝ E] (w : Fin (s + 2) → E) :
    matVecMul (M.matA h ω) w (Fin.last (s + 1)) = 0 := by
  simp [matVecMul, matA]

/-- Stage right-hand side vector $\Phi(t_n, z^{[n]}, h) \in E^{s+2}$ with entries
$f(t_n + (c_j - 1)h, z^{[n], j})$ for $j = 1, \dots, s$ and $0$ in the last two slots. -/
def stageRHS (M : TSRKMethod s) {r : ℝ} {E : Type*} [TopologicalSpace E] [Zero E]
    (f : ℝ → HistorySpace r E → E) (t h : ℝ) (z : Fin (s + 2) → HistorySpace r E) :
    Fin (s + 2) → E :=
  Fin.lastCases 0
    (Fin.lastCases 0
      (fun j ↦ f (t + (M.c j - 1) * h) (z j.castSucc.castSucc)))

@[simp, grind =] lemma stageRHS_castSucc_castSucc (M : TSRKMethod s) {r : ℝ} {E : Type*}
    [TopologicalSpace E] [Zero E]
    (f : ℝ → HistorySpace r E → E) (t h : ℝ) (z : Fin (s + 2) → HistorySpace r E) (j : Fin s) :
    M.stageRHS f t h z j.castSucc.castSucc = f (t + (M.c j - 1) * h) (z j.castSucc.castSucc) := by
  simp [stageRHS]

@[simp, grind =] lemma stageRHS_last_castSucc (M : TSRKMethod s) {r : ℝ} {E : Type*}
    [TopologicalSpace E] [Zero E]
    (f : ℝ → HistorySpace r E → E) (t h : ℝ) (z : Fin (s + 2) → HistorySpace r E) :
    M.stageRHS f t h z (Fin.last s).castSucc = 0 := by
  simp [stageRHS]

@[simp, grind =] lemma stageRHS_last (M : TSRKMethod s) {r : ℝ} {E : Type*}
    [TopologicalSpace E] [Zero E]
    (f : ℝ → HistorySpace r E → E) (t h : ℝ) (z : Fin (s + 2) → HistorySpace r E) :
    M.stageRHS f t h z (Fin.last (s + 1)) = 0 := by
  simp [stageRHS]

/-- One step of the TSRK method in the $A$-method matrix-vector formulation on $[-r, 0]$
(for $0 \le h$ and valid method coefficients `M.IsBasicValid`). -/
def IsTSRKStepMatrix (M : TSRKMethod s) (hM : M.IsBasicValid) {r : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → HistorySpace r E → E) (tPrev h : ℝ)
    (hh : 0 ≤ h) (zPrev zCurr : StageHistorySpace s r E) : Prop :=
  let tCurr := tPrev + h
  let phiPrev := M.stageRHS f tPrev h (stageComponent zPrev)
  let phiCurr := M.stageRHS f tCurr h (stageComponent zCurr)
  (∀ (i : Fin (s + 1)) (ω : Set.Icc (-r) 0),
    -M.cExt i * h ≤ ω.1 →
      zCurr ω i.castSucc =
        (matVecMul (M.matM h ω.1) (zPrev ⟨0, ⟨by linarith [ω.2.1, ω.2.2], le_rfl⟩⟩) +
          h • matVecMul (M.matATilde h ω.1) phiPrev +
          h • matVecMul (M.matA h ω.1) phiCurr) i.castSucc) ∧
  (∀ (i : Fin (s + 1)) (ω : Set.Icc (-r) 0) (hω : ω.1 ≤ -M.cExt i * h),
      zCurr ω i.castSucc =
        zPrev ⟨ω.1 + M.cExt i * h,
          ⟨by have := mul_nonneg (M.cExt_nonneg hM i) hh; linarith [ω.2.1],
           by linarith [hω]⟩⟩ (Fin.last s).castSucc) ∧
  (∀ ω : Set.Icc (-r) 0,
    zCurr ω (Fin.last (s + 1)) =
      zPrev ⟨0, ⟨by linarith [ω.2.1, ω.2.2], le_rfl⟩⟩ (Fin.last s).castSucc)

/-- Direct formulation of a TSRK step on $[-r, h]$ and $[-r, c_i h]$ with stage derivatives
$K^{[n]}_i \in E$. -/
def IsTSRKStepDirect (M : TSRKMethod s) {r : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → HistorySpace r E → E) (tPrev h : ℝ)
    (etaPrev : ℝ → E) (kPrev : Fin s → E)
    (etaCurr : ℝ → E) (stageY : Fin s → ℝ → E) (kCurr : Fin s → E)
    (hStageCont : ∀ i, ContinuousOn (stageY i) (Set.Icc (M.c i * h - r) (M.c i * h))) : Prop :=
  (∀ α ∈ Set.Icc (0 : ℝ) 1,
    etaCurr (α * h) =
      (1 - M.v.eval α) • etaPrev 0 + M.v.eval α • etaPrev h +
        h • ∑ j : Fin s, (M.bTilde j).eval α • kPrev j +
        h • ∑ j : Fin s, (M.b j).eval α • kCurr j) ∧
  (∀ i : Fin s,
    kCurr i = f (tPrev + M.c i * h) (historyShift (stageY i) (M.c i * h) (hStageCont i))) ∧
  (∀ (i : Fin s) (α : ℝ), α ∈ Set.Icc (0 : ℝ) (M.c i) →
    stageY i (α * h) =
      (1 - (M.u i).eval α) • etaPrev 0 + (M.u i).eval α • etaPrev h +
        h • ∑ j : Fin s, (M.aTilde i j).eval α • kPrev j +
        h • ∑ j : Fin s, (M.a i j).eval α • kCurr j) ∧
  (∀ θ ∈ Set.Icc (-r) 0, etaCurr θ = etaPrev (h + θ)) ∧
  (∀ (i : Fin s) (θ : ℝ), θ ∈ Set.Icc (-r) 0 → stageY i θ = etaPrev (h + θ))

/-- Continuity of the piecewise-glued step function $\eta^{[n]}$ on $[-r, h]$ from the
gluing condition at $\theta = 0$. -/
theorem IsTSRKStepDirect.continuousOn_eta (M : TSRKMethod s)
    {r : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → HistorySpace r E → E} {tPrev h : ℝ} (hr : 0 ≤ r) (hh : 0 < h)
    {etaPrev : ℝ → E} (hEtaPrev : ContinuousOn etaPrev (Set.Icc (-r) h))
    {kPrev : Fin s → E} {etaCurr : ℝ → E} {stageY : Fin s → ℝ → E} {kCurr : Fin s → E}
    {hStageCont : ∀ i, ContinuousOn (stageY i) (Set.Icc (M.c i * h - r) (M.c i * h))}
    (hStep : M.IsTSRKStepDirect f tPrev h etaPrev kPrev etaCurr stageY kCurr hStageCont) :
    ContinuousOn etaCurr (Set.Icc (-r) h) := by
  have hLeft : ContinuousOn etaCurr (Set.Icc (-r) 0) := by
    refine ContinuousOn.congr ?_ hStep.2.2.2.1
    exact hEtaPrev.comp (continuous_const.add continuous_id).continuousOn fun θ hθ ↦
      ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hRight : ContinuousOn etaCurr (Set.Icc 0 h) := by
    have hFormula : Set.EqOn etaCurr (fun t : ℝ ↦
        (1 - M.v.eval (t / h)) • etaPrev 0 + M.v.eval (t / h) • etaPrev h +
          h • ∑ j : Fin s, (M.bTilde j).eval (t / h) • kPrev j +
          h • ∑ j : Fin s, (M.b j).eval (t / h) • kCurr j) (Set.Icc 0 h) := by
      intro t ht
      have hα : t / h ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg ht.1 hh.le, (div_le_one hh).mpr ht.2⟩
      have hmul : (t / h) * h = t := div_mul_cancel₀ t hh.ne'
      simpa [hmul] using hStep.1 (t / h) hα
    refine ContinuousOn.congr ?_ hFormula
    refine Continuous.continuousOn ?_
    have harg : Continuous (fun t : ℝ ↦ t / h) := continuous_id.div_const h
    have hv : Continuous (fun t : ℝ ↦ M.v.eval (t / h)) := M.v.continuous.comp harg
    have h1 : Continuous (fun t : ℝ ↦ (1 - M.v.eval (t / h)) • etaPrev 0) :=
      ((continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ)).sub hv).smul continuous_const
    have h2 : Continuous (fun t : ℝ ↦ M.v.eval (t / h) • etaPrev h) :=
      hv.smul continuous_const
    have h3 : Continuous (fun t : ℝ ↦ h • ∑ j : Fin s, (M.bTilde j).eval (t / h) • kPrev j) :=
      continuous_const.smul (continuous_sum_finset _ fun j _ ↦
        ((M.bTilde j).continuous.comp harg).smul continuous_const)
    have h4 : Continuous (fun t : ℝ ↦ h • ∑ j : Fin s, (M.b j).eval (t / h) • kCurr j) :=
      continuous_const.smul (continuous_sum_finset _ fun j _ ↦
        ((M.b j).continuous.comp harg).smul continuous_const)
    exact ((h1.add h2).add h3).add h4
  have hUnion : Set.Icc (-r) 0 ∪ Set.Icc 0 h = Set.Icc (-r) h :=
    Set.Icc_union_Icc_eq_Icc (by linarith) hh.le
  rw [← hUnion, continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc]
  exact ⟨hLeft, hRight⟩

/-- Continuity of the piecewise-glued stage function $Y^{[n], i}$ on $[-r, c_i h]$ under the basic
boundary assumption $u_i(0) = 1$, $a_{ij}(0) = \widetilde{a}_{ij}(0) = 0$. -/
theorem IsTSRKStepDirect.continuousOn_stageY (M : TSRKMethod s) (hM : M.IsBasicValid)
    {r : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → HistorySpace r E → E} {tPrev h : ℝ} (hr : 0 ≤ r) (hh : 0 < h)
    {etaPrev : ℝ → E} (hEtaPrev : ContinuousOn etaPrev (Set.Icc (-r) h))
    {kPrev : Fin s → E} {etaCurr : ℝ → E} {stageY : Fin s → ℝ → E} {kCurr : Fin s → E}
    {hStageCont : ∀ i, ContinuousOn (stageY i) (Set.Icc (M.c i * h - r) (M.c i * h))}
    (hStep : M.IsTSRKStepDirect f tPrev h etaPrev kPrev etaCurr stageY kCurr hStageCont)
    (i : Fin s) :
    ContinuousOn (stageY i) (Set.Icc (-r) (M.c i * h)) := by
  have hci : 0 ≤ M.c i * h := mul_nonneg (hM.1 i) hh.le
  have hLeft : ContinuousOn (stageY i) (Set.Icc (-r) 0) := by
    refine ContinuousOn.congr ?_ (hStep.2.2.2.2 i)
    exact hEtaPrev.comp (continuous_const.add continuous_id).continuousOn fun θ hθ ↦
      ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hRight : ContinuousOn (stageY i) (Set.Icc 0 (M.c i * h)) := by
    have hFormula : Set.EqOn (stageY i) (fun t : ℝ ↦
        (1 - (M.u i).eval (t / h)) • etaPrev 0 + (M.u i).eval (t / h) • etaPrev h +
          h • ∑ j : Fin s, (M.aTilde i j).eval (t / h) • kPrev j +
          h • ∑ j : Fin s, (M.a i j).eval (t / h) • kCurr j) (Set.Icc 0 (M.c i * h)) := by
      intro t ht
      have hα : t / h ∈ Set.Icc (0 : ℝ) (M.c i) :=
        ⟨div_nonneg ht.1 hh.le, (div_le_iff₀ hh).mpr ht.2⟩
      have hmul : (t / h) * h = t := div_mul_cancel₀ t hh.ne'
      simpa [hmul] using hStep.2.2.1 i (t / h) hα
    refine ContinuousOn.congr ?_ hFormula
    refine Continuous.continuousOn ?_
    have harg : Continuous (fun t : ℝ ↦ t / h) := continuous_id.div_const h
    have hu : Continuous (fun t : ℝ ↦ (M.u i).eval (t / h)) := (M.u i).continuous.comp harg
    have h1 : Continuous (fun t : ℝ ↦ (1 - (M.u i).eval (t / h)) • etaPrev 0) :=
      ((continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ)).sub hu).smul continuous_const
    have h2 : Continuous (fun t : ℝ ↦ (M.u i).eval (t / h) • etaPrev h) :=
      hu.smul continuous_const
    have h3 : Continuous (fun t : ℝ ↦
        h • ∑ j : Fin s, (M.aTilde i j).eval (t / h) • kPrev j) :=
      continuous_const.smul (continuous_sum_finset _ fun j _ ↦
        ((M.aTilde i j).continuous.comp harg).smul continuous_const)
    have h4 : Continuous (fun t : ℝ ↦
        h • ∑ j : Fin s, (M.a i j).eval (t / h) • kCurr j) :=
      continuous_const.smul (continuous_sum_finset _ fun j _ ↦
        ((M.a i j).continuous.comp harg).smul continuous_const)
    exact ((h1.add h2).add h3).add h4
  have hUnion : Set.Icc (-r) 0 ∪ Set.Icc 0 (M.c i * h) = Set.Icc (-r) (M.c i * h) :=
    Set.Icc_union_Icc_eq_Icc (by linarith) hci
  rw [← hUnion, continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc]
  exact ⟨hLeft, hRight⟩

/-- Under one-step conditions `M.IsOneStep`, `matATilde` vanishes identically. -/
theorem IsOneStep.matATilde_eq_zero (M : TSRKMethod s) (hOne : M.IsOneStep) (h ω : ℝ) :
    M.matATilde h ω = 0 := by
  ext row col
  simp only [matATilde, Matrix.zero_apply]
  refine Fin.lastCases ?_ (fun i ↦ ?_) row
  · simp
  · refine Fin.lastCases ?_ (fun j ↦ ?_) col
    · simp
    · refine Fin.lastCases ?_ (fun k ↦ ?_) j
      · simp
      · simp only [Fin.lastCases_castSucc, aTildeShiftedExt]
        split_ifs
        · refine Fin.lastCases ?_ ?_ i
          · simp [hOne.2.2.2 k]
          · intro l; simp [hOne.2.1 l k]
        · rfl

/-- Equivalence between a direct TSRK step on $[-r, h]$ / $[-r, c_i h]$ (evaluated on the shifted
window $[-r, 0]$ via $z^{[n]} = (Y^{[n], 1}_{c_1 h}, \dots, Y^{[n], s}_{c_s h}, \eta^{[n]}_h,
\eta^{[n]}(0))^T$) and the $A$-method matrix-vector step on $[-r, 0]$ when $c_i h \le r$. -/
theorem isTSRKStepDirect_iff_isTSRKStepMatrix (M : TSRKMethod s) (hM : M.IsBasicValid)
    {r : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → HistorySpace r E → E} {tPrev h : ℝ} (hh : 0 < h)
    (hStepBound : ∀ i : Fin (s + 1), M.cExt i * h ≤ r)
    {etaPrev : ℝ → E} {kPrev : Fin s → E}
    {etaCurr : ℝ → E} {stageY : Fin s → ℝ → E} {kCurr : Fin s → E}
    {hStageCont : ∀ i, ContinuousOn (stageY i) (Set.Icc (M.c i * h - r) (M.c i * h))}
    {zPrev zCurr : StageHistorySpace s r E}
    (hzPrev_eta : ∀ θ : Set.Icc (-r) 0, zPrev θ (Fin.last s).castSucc = etaPrev (h + θ.1))
    (hzPrev_pt : zPrev ⟨0, ⟨by have := hStepBound (Fin.last s); simp at this; linarith, le_rfl⟩⟩
      (Fin.last (s + 1)) = etaPrev 0)
    (hkPrev : ∀ j : Fin s,
      kPrev j = f (tPrev - h + M.c j * h) (stageComponent zPrev j.castSucc.castSucc))
    (hzCurr_stage : ∀ (j : Fin s) (θ : Set.Icc (-r) 0),
      zCurr θ j.castSucc.castSucc = stageY j (M.c j * h + θ.1))
    (hzCurr_eta : ∀ θ : Set.Icc (-r) 0, zCurr θ (Fin.last s).castSucc = etaCurr (h + θ.1))
    (hzCurr_pt : ∀ θ : Set.Icc (-r) 0, zCurr θ (Fin.last (s + 1)) = etaCurr 0) :
    ((∀ α ∈ Set.Icc (0 : ℝ) 1,
        etaCurr (α * h) =
          (1 - M.v.eval α) • etaPrev 0 + M.v.eval α • etaPrev h +
            h • ∑ j : Fin s, (M.bTilde j).eval α • kPrev j +
            h • ∑ j : Fin s, (M.b j).eval α • kCurr j) ∧
      (∀ i : Fin s,
        kCurr i = f (tPrev + M.c i * h) (historyShift (stageY i) (M.c i * h) (hStageCont i))) ∧
      (∀ (i : Fin s) (α : ℝ), α ∈ Set.Icc (0 : ℝ) (M.c i) →
        stageY i (α * h) =
          (1 - (M.u i).eval α) • etaPrev 0 + (M.u i).eval α • etaPrev h +
            h • ∑ j : Fin s, (M.aTilde i j).eval α • kPrev j +
            h • ∑ j : Fin s, (M.a i j).eval α • kCurr j) ∧
      (∀ θ ∈ Set.Icc (h - r) 0, etaCurr θ = etaPrev (h + θ)) ∧
      (∀ (i : Fin s) (θ : ℝ), θ ∈ Set.Icc (M.c i * h - r) 0 → stageY i θ = etaPrev (h + θ))) ↔
      ((∀ i : Fin s,
        kCurr i = f (tPrev + M.c i * h) (historyShift (stageY i) (M.c i * h) (hStageCont i))) ∧
      M.IsTSRKStepMatrix hM f tPrev h hh.le zPrev zCurr) := by
  have hr : 0 ≤ r := by
    have := hStepBound (Fin.last s)
    simp only [cExt_last, one_mul] at this
    linarith
  have h0r : (0 : ℝ) ∈ Set.Icc (-r) 0 := ⟨by linarith, le_rfl⟩
  have hPrev0 : zPrev ⟨0, h0r⟩ (Fin.last s).castSucc = etaPrev h := by
    simpa using hzPrev_eta ⟨0, h0r⟩
  have hPhiPrev : ∀ k : Fin s,
      M.stageRHS f tPrev h (stageComponent zPrev) k.castSucc.castSucc = kPrev k := by
    intro k
    rw [stageRHS_castSucc_castSucc, hkPrev k]
    congr 1; ring
  constructor
  · rintro ⟨hDirEta, hkCurr, hDirStage, hExtEta, hExtStage⟩
    have hPhiCurr : ∀ k : Fin s,
        M.stageRHS f (tPrev + h) h (stageComponent zCurr) k.castSucc.castSucc = kCurr k := by
      intro k
      rw [stageRHS_castSucc_castSucc, hkCurr k]
      congr 1
      · ring
      · ext θ; exact hzCurr_stage k θ
    refine ⟨hkCurr, ?_, ?_, ?_⟩
    · intro i ω hω
      simp only [Pi.add_apply, Pi.smul_apply, matVecMul_matM_castSucc,
        matVecMul_matATilde_castSucc, matVecMul_matA_castSucc, M.uShiftedExt_of_ge h i hω,
        M.aTildeShiftedExt_of_ge h i _ hω, M.aShiftedExt_of_ge h i _ hω, hPhiPrev, hPhiCurr,
        hzPrev_pt, hPrev0]
      revert hω
      refine Fin.lastCases ?_ ?_ i
      · intro hω
        simp only [cExt_last, uExt_last, aTildeExt_last, aExt_last] at hω ⊢
        rw [hzCurr_eta ω]
        have hα : ω.1 / h + 1 ∈ Set.Icc (0 : ℝ) 1 := by
          refine ⟨?_, ?_⟩
          · have h1 : (-1 : ℝ) ≤ ω.1 / h := (le_div_iff₀ hh).mpr (by linarith)
            linarith
          · have h2 : ω.1 / h ≤ 0 := (div_le_iff₀ hh).mpr (by linarith [ω.2.2])
            linarith
        have hmul : (ω.1 / h + 1) * h = h + ω.1 := by field_simp [hh.ne']; ring
        simpa [hmul] using hDirEta (ω.1 / h + 1) hα
      · intro j hω
        simp only [cExt_castSucc, uExt_castSucc, aTildeExt_castSucc, aExt_castSucc] at hω ⊢
        rw [hzCurr_stage j ω]
        have hα : ω.1 / h + M.c j ∈ Set.Icc (0 : ℝ) (M.c j) := by
          refine ⟨?_, ?_⟩
          · have h1 : -M.c j ≤ ω.1 / h := (le_div_iff₀ hh).mpr (by linarith)
            linarith
          · have h2 : ω.1 / h ≤ 0 := (div_le_iff₀ hh).mpr (by linarith [ω.2.2])
            linarith
        have hmul : (ω.1 / h + M.c j) * h = M.c j * h + ω.1 := by field_simp [hh.ne']; ring
        simpa [hmul] using hDirStage j (ω.1 / h + M.c j) hα
    · intro i ω
      refine Fin.lastCases ?_ ?_ i
      · intro hω
        rw [hzCurr_eta ω, hzPrev_eta]
        simp only [cExt_last] at hω
        have hmem : h + ω.1 ∈ Set.Icc (h - r) 0 := ⟨by linarith [ω.2.1], by linarith⟩
        rw [hExtEta (h + ω.1) hmem]
        congr 1; simp [cExt_last]; ring
      · intro j hω
        rw [hzCurr_stage j ω, hzPrev_eta]
        simp only [cExt_castSucc] at hω
        have hmem : M.c j * h + ω.1 ∈ Set.Icc (M.c j * h - r) 0 :=
          ⟨by linarith [ω.2.1], by linarith⟩
        rw [hExtStage j (M.c j * h + ω.1) hmem]
        congr 1; simp [cExt_castSucc]; ring
    · intro ω
      rw [hzCurr_pt ω, hPrev0]
      have h1 : h ≤ r := by simpa using hStepBound (Fin.last s)
      have hmem : (0 : ℝ) ∈ Set.Icc (h - r) 0 := ⟨by linarith, le_rfl⟩
      simpa using hExtEta 0 hmem
  · rintro ⟨hkCurr, hMat⟩
    have hPhiCurr : ∀ k : Fin s,
        M.stageRHS f (tPrev + h) h (stageComponent zCurr) k.castSucc.castSucc = kCurr k := by
      intro k
      rw [stageRHS_castSucc_castSucc, hkCurr k]
      congr 1
      · ring
      · ext θ; exact hzCurr_stage k θ
    refine ⟨?_, hkCurr, ?_, ?_, ?_⟩
    · intro α hα
      let ωVal : ℝ := (α - 1) * h
      have hωMem : ωVal ∈ Set.Icc (-r) 0 := by
        have h1 : 1 * h ≤ r := by simpa using hStepBound (Fin.last s)
        exact ⟨by nlinarith [hα.1], by nlinarith [hα.2]⟩
      have hωGe : -M.cExt (Fin.last s) * h ≤ ωVal := by
        simp only [cExt_last]
        nlinarith [hα.1]
      have hStep := hMat.1 (Fin.last s) ⟨ωVal, hωMem⟩ hωGe
      simp only [Pi.add_apply, Pi.smul_apply, matVecMul_matM_castSucc,
        matVecMul_matATilde_castSucc, matVecMul_matA_castSucc,
        M.uShiftedExt_of_ge h (Fin.last s) hωGe,
        M.aTildeShiftedExt_of_ge h (Fin.last s) _ hωGe,
        M.aShiftedExt_of_ge h (Fin.last s) _ hωGe, hPhiPrev, hPhiCurr, hzPrev_pt, hPrev0,
        cExt_last, uExt_last, aTildeExt_last, aExt_last, hzCurr_eta] at hStep
      have harg : ωVal / h + 1 = α := by dsimp only [ωVal]; field_simp [hh.ne']; ring
      have hpt : h + ωVal = α * h := by dsimp only [ωVal]; ring
      rw [harg, hpt] at hStep
      exact hStep
    · intro i α hα
      let ωVal : ℝ := (α - M.c i) * h
      have hωMem : ωVal ∈ Set.Icc (-r) 0 := by
        have hi : M.c i * h ≤ r := by simpa using hStepBound i.castSucc
        exact ⟨by nlinarith [hα.1], by nlinarith [hα.2]⟩
      have hωGe : -M.cExt i.castSucc * h ≤ ωVal := by
        simp only [cExt_castSucc]
        nlinarith [hα.1]
      have hStep := hMat.1 i.castSucc ⟨ωVal, hωMem⟩ hωGe
      simp only [Pi.add_apply, Pi.smul_apply, matVecMul_matM_castSucc,
        matVecMul_matATilde_castSucc, matVecMul_matA_castSucc,
        M.uShiftedExt_of_ge h i.castSucc hωGe,
        M.aTildeShiftedExt_of_ge h i.castSucc _ hωGe,
        M.aShiftedExt_of_ge h i.castSucc _ hωGe, hPhiPrev, hPhiCurr, hzPrev_pt, hPrev0,
        cExt_castSucc, uExt_castSucc, aTildeExt_castSucc, aExt_castSucc, hzCurr_stage] at hStep
      have harg : ωVal / h + M.c i = α := by dsimp only [ωVal]; field_simp [hh.ne']; ring
      have hpt : M.c i * h + ωVal = α * h := by dsimp only [ωVal]; ring
      rw [harg, hpt] at hStep
      exact hStep
    · intro θ hθ
      let ωVal : ℝ := θ - h
      have hωMem : ωVal ∈ Set.Icc (-r) 0 := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      have hωLe : ωVal ≤ -M.cExt (Fin.last s) * h := by
        simp only [cExt_last]; linarith [hθ.2]
      have hStep := hMat.2.1 (Fin.last s) ⟨ωVal, hωMem⟩ hωLe
      simp only [cExt_last, hzCurr_eta, hzPrev_eta] at hStep
      have h1 : h + ωVal = θ := by dsimp only [ωVal]; ring
      have h2 : h + (ωVal + 1 * h) = h + θ := by dsimp only [ωVal]; ring
      rw [h1, h2] at hStep
      exact hStep
    · intro i θ hθ
      let ωVal : ℝ := θ - M.c i * h
      have hci : 0 ≤ M.c i * h := mul_nonneg (hM.1 i) hh.le
      have hωMem : ωVal ∈ Set.Icc (-r) 0 := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      have hωLe : ωVal ≤ -M.cExt i.castSucc * h := by
        simp only [cExt_castSucc]; linarith [hθ.2]
      have hStep := hMat.2.1 i.castSucc ⟨ωVal, hωMem⟩ hωLe
      simp only [cExt_castSucc, hzCurr_stage, hzPrev_eta] at hStep
      have h1 : M.c i * h + ωVal = θ := by dsimp only [ωVal]; ring
      have h2 : h + (ωVal + M.c i * h) = h + θ := by dsimp only [ωVal]; ring
      rw [h1, h2] at hStep
      exact hStep

end TSRKMethod

end TSRKDefinitions

section ErrorAndOrderDefinitions

variable {s : ℕ}

/-- Exact stage history vector $Z^{[n]}(\omega) = (y_{t_n + (c_1 - 1)h}(\omega), \dots,
y_{t_n + (c_s - 1)h}(\omega), y_{t_n}(\omega), y_{t_{n-1}}(0))^T \in \overline{\mathcal{C}}$
along a trajectory $y$ continuous on $[t_0 - r - h, t_0 + (n + M.\mathrm{maxAbsNode}) h]$
(for $0 \le h$ and valid method coefficients `M.IsBasicValid`). -/
noncomputable def exactStageSeq (M : TSRKMethod s) (hM : M.IsBasicValid) {r : ℝ} {E : Type*}
    [TopologicalSpace E] (y : ℝ → E) (t0 h : ℝ) (hh : 0 ≤ h) (n : ℕ)
    (hy : ContinuousOn y (Set.Icc (t0 - r - h) (t0 + ((n : ℝ) + M.maxAbsNode) * h))) :
    StageHistorySpace s r E where
  toFun ω :=
    Fin.lastCases (y (t0 + ((n : ℝ) - 1) * h))
      (Fin.lastCases (y (t0 + (n : ℝ) * h + ω.1))
        (fun i ↦ y (t0 + ((n : ℝ) + M.c i - 1) * h + ω.1)))
  continuous_toFun := by
    rw [continuous_pi_iff]
    intro idx
    refine Fin.lastCases ?_ ?_ idx
    · simp only [Fin.lastCases_last]
      exact continuous_const
    · intro j
      refine Fin.lastCases ?_ ?_ j
      · simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
        refine hy.comp_continuous
          ((continuous_const : Continuous fun _ : Set.Icc (-r) 0 ↦ t0 + (n : ℝ) * h).add
            continuous_subtype_val) fun ω ↦ ?_
        have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have h1 : 1 ≤ M.maxAbsNode := M.one_le_maxAbsNode
        refine ⟨?_, ?_⟩
        · nlinarith [ω.2.1, ω.2.2]
        · nlinarith [ω.2.2]
      · intro i
        simp only [Fin.lastCases_castSucc]
        refine hy.comp_continuous
          ((continuous_const : Continuous fun _ : Set.Icc (-r) 0 ↦
            t0 + ((n : ℝ) + M.c i - 1) * h).add continuous_subtype_val) fun ω ↦ ?_
        have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have hci0 : 0 ≤ M.c i := hM.1 i
        have hci : |M.c i| ≤ M.maxAbsNode := by
          simpa using M.abs_cExt_le_maxAbsNode i.castSucc
        have hci' := abs_le.mp hci
        refine ⟨?_, ?_⟩
        · nlinarith [ω.2.1, ω.2.2]
        · nlinarith [ω.2.2, hci'.2]

@[simp, grind =] lemma exactStageSeq_apply_castSucc_castSucc (M : TSRKMethod s)
    (hM : M.IsBasicValid) {r : ℝ} {E : Type*} [TopologicalSpace E]
    (y : ℝ → E) (t0 h : ℝ) (hh : 0 ≤ h) (n : ℕ)
    (hy : ContinuousOn y (Set.Icc (t0 - r - h) (t0 + ((n : ℝ) + M.maxAbsNode) * h)))
    (ω : Set.Icc (-r) 0) (i : Fin s) :
    exactStageSeq M hM y t0 h hh n hy ω i.castSucc.castSucc =
      y (t0 + ((n : ℝ) + M.c i - 1) * h + ω.1) := by
  simp [exactStageSeq]

@[simp, grind =] lemma exactStageSeq_apply_last_castSucc (M : TSRKMethod s)
    (hM : M.IsBasicValid) {r : ℝ} {E : Type*} [TopologicalSpace E]
    (y : ℝ → E) (t0 h : ℝ) (hh : 0 ≤ h) (n : ℕ)
    (hy : ContinuousOn y (Set.Icc (t0 - r - h) (t0 + ((n : ℝ) + M.maxAbsNode) * h)))
    (ω : Set.Icc (-r) 0) :
    exactStageSeq M hM y t0 h hh n hy ω (Fin.last s).castSucc = y (t0 + (n : ℝ) * h + ω.1) := by
  simp [exactStageSeq]

@[simp, grind =] lemma exactStageSeq_apply_last (M : TSRKMethod s)
    (hM : M.IsBasicValid) {r : ℝ} {E : Type*} [TopologicalSpace E]
    (y : ℝ → E) (t0 h : ℝ) (hh : 0 ≤ h) (n : ℕ)
    (hy : ContinuousOn y (Set.Icc (t0 - r - h) (t0 + ((n : ℝ) + M.maxAbsNode) * h)))
    (ω : Set.Icc (-r) 0) :
    exactStageSeq M hM y t0 h hh n hy ω (Fin.last (s + 1)) = y (t0 + ((n : ℝ) - 1) * h) := by
  simp [exactStageSeq]

/-- Global error function $q^{[n]} = Z^{[n]} - z^{[n]} \in \overline{\mathcal{C}}$. -/
def globalError {r : ℝ} {E : Type*} [NormedAddCommGroup E]
    (Z z : StageHistorySpace s r E) : StageHistorySpace s r E :=
  Z - z

lemma globalError_def {r : ℝ} {E : Type*} [NormedAddCommGroup E]
    (Z z : StageHistorySpace s r E) : globalError Z z = Z - z := rfl

@[simp, grind =] lemma globalError_apply {r : ℝ} {E : Type*} [NormedAddCommGroup E]
    (Z z : StageHistorySpace s r E) (ω : Set.Icc (-r) 0) :
    globalError Z z ω = Z ω - z ω := rfl

/-- Pointwise local discretization defect $d^{[n]}(\omega) \in E^{s+2}$ defined for $h \ne 0$ by
$h d^{[n]}(\omega) = Z^{[n]}(\omega) - (M(\omega) Z^{[n-1]}(0) + h \widetilde{\mathcal{A}}(\omega)
\Phi(t_{n-1}, Z^{[n-1]}, h) + h \mathcal{A}(\omega) \Phi(t_n, Z^{[n]}, h))$ on
$\omega \in [-c_i h, 0]$ and $0$ otherwise. -/
noncomputable def localDefectFun (M : TSRKMethod s) {r : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → HistorySpace r E → E) (tPrev h : ℝ)
    (ZPrev ZCurr : StageHistorySpace s r E) (ω : Set.Icc (-r) 0) : Fin (s + 2) → E :=
  if h = 0 then 0
  else
    Fin.lastCases 0
      (fun i ↦
        if -M.cExt i * h ≤ ω.1 then
          h⁻¹ •
            (ZCurr ω i.castSucc -
              (matVecMul (M.matM h ω.1) (ZPrev ⟨0, ⟨by linarith [ω.2.1, ω.2.2], le_rfl⟩⟩) +
                h • matVecMul (M.matATilde h ω.1) (M.stageRHS f tPrev h (stageComponent ZPrev)) +
                h • matVecMul (M.matA h ω.1) (M.stageRHS f (tPrev + h) h (stageComponent ZCurr)))
              i.castSucc)
        else 0)

@[simp, grind =] lemma localDefectFun_zero {r : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (M : TSRKMethod s) (f : ℝ → HistorySpace r E → E) (tPrev : ℝ)
    (ZPrev ZCurr : StageHistorySpace s r E) (ω : Set.Icc (-r) 0) :
    localDefectFun M f tPrev 0 ZPrev ZCurr ω = 0 := by
  simp [localDefectFun]

@[simp, grind =] lemma localDefectFun_apply_last {r : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (M : TSRKMethod s) (f : ℝ → HistorySpace r E → E) (tPrev h : ℝ)
    (ZPrev ZCurr : StageHistorySpace s r E) (ω : Set.Icc (-r) 0) :
    localDefectFun M f tPrev h ZPrev ZCurr ω (Fin.last (s + 1)) = 0 := by
  by_cases hh : h = 0 <;> simp [localDefectFun, hh]

lemma localDefectFun_apply_castSucc_of_ge {r : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (M : TSRKMethod s) (f : ℝ → HistorySpace r E → E) (tPrev h : ℝ)
    (hh : h ≠ 0) (ZPrev ZCurr : StageHistorySpace s r E) (ω : Set.Icc (-r) 0)
    (i : Fin (s + 1)) (hω : -M.cExt i * h ≤ ω.1) :
    localDefectFun M f tPrev h ZPrev ZCurr ω i.castSucc =
      h⁻¹ •
        (ZCurr ω i.castSucc -
          (matVecMul (M.matM h ω.1) (ZPrev ⟨0, ⟨by linarith [ω.2.1, ω.2.2], le_rfl⟩⟩) +
            h • matVecMul (M.matATilde h ω.1) (M.stageRHS f tPrev h (stageComponent ZPrev)) +
            h • matVecMul (M.matA h ω.1) (M.stageRHS f (tPrev + h) h (stageComponent ZCurr)))
          i.castSucc) := by
  have hω' : -(M.cExt i * h) ≤ ω.1 := by linarith
  simp [localDefectFun, hh, hω']

lemma localDefectFun_apply_castSucc_of_lt {r : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (M : TSRKMethod s) (f : ℝ → HistorySpace r E → E) (tPrev h : ℝ)
    (ZPrev ZCurr : StageHistorySpace s r E) (ω : Set.Icc (-r) 0)
    (i : Fin (s + 1)) (hω : ω.1 < -M.cExt i * h) :
    localDefectFun M f tPrev h ZPrev ZCurr ω i.castSucc = 0 := by
  by_cases hh : h = 0
  · simp [localDefectFun, hh]
  · have hω' : ¬(-(M.cExt i * h) ≤ ω.1) := by linarith
    simp [localDefectFun, hh, hω']

/-- Continuous local discretization defect $d^{[n]} \in \overline{\mathcal{C}}$ along an exact
trajectory `exactStageSeq`. -/
noncomputable def localDefect (M : TSRKMethod s) (hM : M.IsBasicValid) {r : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → HistorySpace r E → E)
    (y : ℝ → E) (t0 h : ℝ) (hh : 0 ≤ h) (n : ℕ)
    (hyPrev : ContinuousOn y (Set.Icc (t0 - r - h) (t0 + ((n : ℝ) + M.maxAbsNode) * h)))
    (hyCurr : ContinuousOn y
      (Set.Icc (t0 - r - h) (t0 + (((n + 1 : ℕ) : ℝ) + M.maxAbsNode) * h))) :
    StageHistorySpace s r E where
  toFun := localDefectFun M f (t0 + (n : ℝ) * h) h
    (exactStageSeq M hM y t0 h hh n hyPrev) (exactStageSeq M hM y t0 h hh (n + 1) hyCurr)
  continuous_toFun := by
    change Continuous (fun ω : Set.Icc (-r) 0 ↦ localDefectFun M f (t0 + (n : ℝ) * h) h
      (exactStageSeq M hM y t0 h hh n hyPrev) (exactStageSeq M hM y t0 h hh (n + 1) hyCurr) ω)
    unfold localDefectFun
    by_cases hh0 : h = 0
    · simp only [hh0, ↓reduceIte]
      exact continuous_const
    · simp only [hh0, ↓reduceIte]
      by_cases hr : 0 ≤ r
      · have h0r : (0 : ℝ) ∈ Set.Icc (-r) 0 := ⟨by linarith, le_rfl⟩
        rw [continuous_pi_iff]
        intro idx
        refine Fin.lastCases ?_ (fun i ↦ ?_) idx
        · simp only [Fin.lastCases_last]
          exact continuous_const
        · simp only [Fin.lastCases_castSucc]
          refine Continuous.if_le ?_ continuous_const continuous_const continuous_subtype_val ?_
          · refine continuous_const.smul (((continuous_apply i.castSucc).comp
              (exactStageSeq M hM y t0 h hh (n + 1) hyCurr).continuous).sub ?_)
            refine ((continuous_sum_finset _ fun j _ ↦ ?_).add
              (continuous_const.smul (continuous_sum_finset _ fun j _ ↦ ?_))).add
              (continuous_const.smul (continuous_sum_finset _ fun j _ ↦ ?_))
            · refine Continuous.smul ?_
                (continuous_const : Continuous fun _ : Set.Icc (-r) 0 ↦
                  exactStageSeq M hM y t0 h hh n hyPrev ⟨0, h0r⟩ j)
              dsimp only [TSRKMethod.matM]
              simp only [Fin.lastCases_castSucc]
              split_ifs
              · exact (M.continuous_uShiftedExt hM hh0 i).comp continuous_subtype_val
              · exact (continuous_const : Continuous fun _ : Set.Icc (-r) 0 ↦ (1 : ℝ)).sub
                  ((M.continuous_uShiftedExt hM hh0 i).comp continuous_subtype_val)
              · exact continuous_const
            · refine Continuous.smul ?_ continuous_const
              dsimp only [TSRKMethod.matATilde]
              simp only [Fin.lastCases_castSucc]
              refine Fin.lastCases ?_ (Fin.lastCases ?_ (fun k ↦ ?_)) j
              · simp only [Fin.lastCases_last]; exact continuous_const
              · simp only [Fin.lastCases_castSucc, Fin.lastCases_last]; exact continuous_const
              · simp only [Fin.lastCases_castSucc]
                exact (M.continuous_aTildeShiftedExt hM hh0 i k).comp continuous_subtype_val
            · refine Continuous.smul ?_ continuous_const
              dsimp only [TSRKMethod.matA]
              simp only [Fin.lastCases_castSucc]
              refine Fin.lastCases ?_ (Fin.lastCases ?_ (fun k ↦ ?_)) j
              · simp only [Fin.lastCases_last]; exact continuous_const
              · simp only [Fin.lastCases_castSucc, Fin.lastCases_last]; exact continuous_const
              · simp only [Fin.lastCases_castSucc]
                exact (M.continuous_aShiftedExt hM hh0 i k).comp continuous_subtype_val
          · intro ω hω
            have h0r : (0 : ℝ) ∈ Set.Icc (-r) 0 := ⟨by linarith [ω.2.1, ω.2.2], le_rfl⟩
            have harg : ω.1 / h + M.cExt i = 0 := by
              rw [← hω, neg_mul, neg_div, mul_div_cancel_right₀ _ hh0, neg_add_cancel]
            have hPrev0 : exactStageSeq M hM y t0 h hh n hyPrev ⟨0, h0r⟩ (Fin.last s).castSucc =
                y (t0 + (n : ℝ) * h) := by
              simp
            have hCurrVal : exactStageSeq M hM y t0 h hh (n + 1) hyCurr ω i.castSucc =
                y (t0 + (n : ℝ) * h) := by
              revert hω
              refine Fin.lastCases ?_ ?_ i
              · intro hω
                simp only [TSRKMethod.cExt_last] at hω
                simp only [exactStageSeq_apply_last_castSucc, ← hω, Nat.cast_add, Nat.cast_one]
                congr 1; ring
              · intro j hω
                simp only [TSRKMethod.cExt_castSucc] at hω
                simp only [exactStageSeq_apply_castSucc_castSucc, ← hω, Nat.cast_add, Nat.cast_one]
                congr 1; ring
            simp only [Pi.add_apply, Pi.smul_apply, TSRKMethod.matVecMul_matM_castSucc,
              TSRKMethod.matVecMul_matATilde_castSucc, TSRKMethod.matVecMul_matA_castSucc,
              M.uShiftedExt_of_ge h i (le_of_eq hω), M.aTildeShiftedExt_of_ge h i _ (le_of_eq hω),
              M.aShiftedExt_of_ge h i _ (le_of_eq hω), harg, M.uExt_eval_zero hM i,
              M.aTildeExt_eval_zero hM i, M.aExt_eval_zero hM i, hCurrVal, hPrev0,
              sub_self, zero_smul, one_smul, zero_add, Finset.sum_const_zero, smul_zero, add_zero]
      · refine continuous_iff_continuousAt.mpr fun ω ↦ ?_
        exfalso; linarith [ω.2.1, ω.2.2]

@[simp, grind =] lemma localDefect_apply (M : TSRKMethod s) (hM : M.IsBasicValid) {r : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → HistorySpace r E → E)
    (y : ℝ → E) (t0 h : ℝ) (hh : 0 ≤ h) (n : ℕ)
    (hyPrev : ContinuousOn y (Set.Icc (t0 - r - h) (t0 + ((n : ℝ) + M.maxAbsNode) * h)))
    (hyCurr : ContinuousOn y
      (Set.Icc (t0 - r - h) (t0 + (((n + 1 : ℕ) : ℝ) + M.maxAbsNode) * h)))
    (ω : Set.Icc (-r) 0) :
    localDefect M hM f y t0 h hh n hyPrev hyCurr ω =
      localDefectFun M f (t0 + (n : ℝ) * h) h
        (exactStageSeq M hM y t0 h hh n hyPrev) (exactStageSeq M hM y t0 h hh (n + 1) hyCurr) ω :=
  rfl

/-- Uniform stage order of convergence $q$:
$\max_{n=1,\dots,N} \vvvert q^{[n]} \vvvert = O(h^q)$ as $h \to 0^+$ (Definition 2.3). -/
def HasUniformStageConvergence {r : ℝ} {E : Type*} [NormedAddCommGroup E]
    (qErr : ℝ → ℕ → StageHistorySpace s r E) (N : ℝ → ℕ) (hN : ∀ h, 1 ≤ N h) (q : ℕ) : Prop :=
  (fun h ↦ Finset.sup' (Finset.Icc 1 (N h))
    (Finset.nonempty_Icc.mpr (hN h)) (fun n ↦ ‖qErr h n‖)) =O[nhdsWithin 0 (Set.Ioi 0)]
    (fun h ↦ h ^ q)

lemma hasUniformStageConvergence_def {r : ℝ} {E : Type*} [NormedAddCommGroup E]
    (qErr : ℝ → ℕ → StageHistorySpace s r E) (N : ℝ → ℕ) (hN : ∀ h, 1 ≤ N h) (q : ℕ) :
    HasUniformStageConvergence qErr N hN q ↔
      (fun h ↦ Finset.sup' (Finset.Icc 1 (N h))
        (Finset.nonempty_Icc.mpr (hN h)) (fun n ↦ ‖qErr h n‖)) =O[nhdsWithin 0 (Set.Ioi 0)]
        (fun h ↦ h ^ q) := Iff.rfl

/-- Discrete stage order of convergence $p$:
$\max_{n=1,\dots,N} \|q^{[n]}(0)\| = O(h^p)$ as $h \to 0^+$ (Definition 2.3). -/
def HasDiscreteStageConvergence {r : ℝ} {E : Type*} [NormedAddCommGroup E]
    (hr : 0 ≤ r) (qErr : ℝ → ℕ → StageHistorySpace s r E) (N : ℝ → ℕ) (hN : ∀ h, 1 ≤ N h)
    (p : ℕ) : Prop :=
  (fun h ↦ Finset.sup' (Finset.Icc 1 (N h))
    (Finset.nonempty_Icc.mpr (hN h))
    (fun n ↦ ‖qErr h n ⟨0, ⟨by linarith, le_rfl⟩⟩‖)) =O[nhdsWithin 0 (Set.Ioi 0)]
    (fun h ↦ h ^ p)

lemma hasDiscreteStageConvergence_def {r : ℝ} {E : Type*} [NormedAddCommGroup E]
    (hr : 0 ≤ r) (qErr : ℝ → ℕ → StageHistorySpace s r E)
    (N : ℝ → ℕ) (hN : ∀ h, 1 ≤ N h) (p : ℕ) :
    HasDiscreteStageConvergence hr qErr N hN p ↔
      (fun h ↦ Finset.sup' (Finset.Icc 1 (N h))
        (Finset.nonempty_Icc.mpr (hN h))
        (fun n ↦ ‖qErr h n ⟨0, ⟨by linarith, le_rfl⟩⟩‖)) =O[nhdsWithin 0 (Set.Ioi 0)]
        (fun h ↦ h ^ p) := Iff.rfl

/-- Uniform stage order of consistency $q$:
$\max_{n=1,\dots,N} \vvvert d^{[n]} \vvvert = O(h^q)$ as $h \to 0^+$ (Definition 2.4). -/
def HasUniformStageConsistency {r : ℝ} {E : Type*} [NormedAddCommGroup E]
    (dErr : ℝ → ℕ → StageHistorySpace s r E) (N : ℝ → ℕ) (hN : ∀ h, 1 ≤ N h) (q : ℕ) : Prop :=
  (fun h ↦ Finset.sup' (Finset.Icc 1 (N h))
    (Finset.nonempty_Icc.mpr (hN h)) (fun n ↦ ‖dErr h n‖)) =O[nhdsWithin 0 (Set.Ioi 0)]
    (fun h ↦ h ^ q)

lemma hasUniformStageConsistency_def {r : ℝ} {E : Type*} [NormedAddCommGroup E]
    (dErr : ℝ → ℕ → StageHistorySpace s r E) (N : ℝ → ℕ) (hN : ∀ h, 1 ≤ N h) (q : ℕ) :
    HasUniformStageConsistency dErr N hN q ↔
      (fun h ↦ Finset.sup' (Finset.Icc 1 (N h))
        (Finset.nonempty_Icc.mpr (hN h)) (fun n ↦ ‖dErr h n‖)) =O[nhdsWithin 0 (Set.Ioi 0)]
        (fun h ↦ h ^ q) := Iff.rfl

/-- Discrete stage order of consistency $p$:
$\max_{n=1,\dots,N-1} \|d^{[n]}(0)\| = O(h^p)$ as $h \to 0^+$ (Definition 2.4). -/
def HasDiscreteStageConsistency {r : ℝ} {E : Type*} [NormedAddCommGroup E]
    (hr : 0 ≤ r) (dErr : ℝ → ℕ → StageHistorySpace s r E) (N : ℝ → ℕ) (hN : ∀ h, 2 ≤ N h)
    (p : ℕ) : Prop :=
  (fun h ↦ Finset.sup' (Finset.Icc 1 (N h - 1))
    (Finset.nonempty_Icc.mpr (by have := hN h; omega))
    (fun n ↦ ‖dErr h n ⟨0, ⟨by linarith, le_rfl⟩⟩‖)) =O[nhdsWithin 0 (Set.Ioi 0)]
    (fun h ↦ h ^ p)

lemma hasDiscreteStageConsistency_def {r : ℝ} {E : Type*} [NormedAddCommGroup E]
    (hr : 0 ≤ r) (dErr : ℝ → ℕ → StageHistorySpace s r E)
    (N : ℝ → ℕ) (hN : ∀ h, 2 ≤ N h) (p : ℕ) :
    HasDiscreteStageConsistency hr dErr N hN p ↔
      (fun h ↦ Finset.sup' (Finset.Icc 1 (N h - 1))
        (Finset.nonempty_Icc.mpr (by have := hN h; omega))
        (fun n ↦ ‖dErr h n ⟨0, ⟨by linarith, le_rfl⟩⟩‖)) =O[nhdsWithin 0 (Set.Ioi 0)]
        (fun h ↦ h ^ p) := Iff.rfl

/-- Uniform order of consistency $q$ of the TSRK method:
$\max_{n=1,\dots,N} \|d^{[n], s+1}\|_{\mathcal{C}} = O(h^q)$ as $h \to 0^+$ (Definition 3.1). -/
def HasUniformConsistency {r : ℝ} {E : Type*} [NormedAddCommGroup E]
    (dErr : ℝ → ℕ → StageHistorySpace s r E) (N : ℝ → ℕ) (hN : ∀ h, 1 ≤ N h) (q : ℕ) : Prop :=
  (fun h ↦ Finset.sup' (Finset.Icc 1 (N h))
    (Finset.nonempty_Icc.mpr (hN h))
    (fun n ↦ ‖stageComponent (dErr h n) (Fin.last s).castSucc‖)) =O[nhdsWithin 0 (Set.Ioi 0)]
    (fun h ↦ h ^ q)

lemma hasUniformConsistency_def {r : ℝ} {E : Type*} [NormedAddCommGroup E]
    (dErr : ℝ → ℕ → StageHistorySpace s r E) (N : ℝ → ℕ) (hN : ∀ h, 1 ≤ N h) (q : ℕ) :
    HasUniformConsistency dErr N hN q ↔
      (fun h ↦ Finset.sup' (Finset.Icc 1 (N h))
        (Finset.nonempty_Icc.mpr (hN h))
        (fun n ↦ ‖stageComponent (dErr h n) (Fin.last s).castSucc‖)) =O[nhdsWithin 0 (Set.Ioi 0)]
        (fun h ↦ h ^ q) := Iff.rfl

/-- Discrete order of consistency $p$ of the TSRK method:
$\max_{n=1,\dots,N-1} \|d^{[n], s+1}(0)\|_E = O(h^p)$ as $h \to 0^+$ (Definition 3.1). -/
def HasDiscreteConsistency {r : ℝ} {E : Type*} [NormedAddCommGroup E]
    (hr : 0 ≤ r) (dErr : ℝ → ℕ → StageHistorySpace s r E) (N : ℝ → ℕ) (hN : ∀ h, 2 ≤ N h)
    (p : ℕ) : Prop :=
  (fun h ↦ Finset.sup' (Finset.Icc 1 (N h - 1))
    (Finset.nonempty_Icc.mpr (by have := hN h; omega))
    (fun n ↦ ‖dErr h n ⟨0, ⟨by linarith, le_rfl⟩⟩ (Fin.last s).castSucc‖))
    =O[nhdsWithin 0 (Set.Ioi 0)] (fun h ↦ h ^ p)

lemma hasDiscreteConsistency_def {r : ℝ} {E : Type*} [NormedAddCommGroup E]
    (hr : 0 ≤ r) (dErr : ℝ → ℕ → StageHistorySpace s r E) (N : ℝ → ℕ)
    (hN : ∀ h, 2 ≤ N h) (p : ℕ) :
    HasDiscreteConsistency hr dErr N hN p ↔
      (fun h ↦ Finset.sup' (Finset.Icc 1 (N h - 1))
        (Finset.nonempty_Icc.mpr (by have := hN h; omega))
        (fun n ↦ ‖dErr h n ⟨0, ⟨by linarith, le_rfl⟩⟩ (Fin.last s).castSucc‖))
        =O[nhdsWithin 0 (Set.Ioi 0)] (fun h ↦ h ^ p) := Iff.rfl

/-- Uniform order of convergence $q$ of the TSRK method:
$\max_{n=1,\dots,N} \|q^{[n], s+1}\|_{\mathcal{C}} = O(h^q)$ as $h \to 0^+$ (Definition 3.2). -/
def HasUniformConvergence {r : ℝ} {E : Type*} [NormedAddCommGroup E]
    (qErr : ℝ → ℕ → StageHistorySpace s r E) (N : ℝ → ℕ) (hN : ∀ h, 1 ≤ N h) (q : ℕ) : Prop :=
  (fun h ↦ Finset.sup' (Finset.Icc 1 (N h))
    (Finset.nonempty_Icc.mpr (hN h))
    (fun n ↦ ‖stageComponent (qErr h n) (Fin.last s).castSucc‖)) =O[nhdsWithin 0 (Set.Ioi 0)]
    (fun h ↦ h ^ q)

lemma hasUniformConvergence_def {r : ℝ} {E : Type*} [NormedAddCommGroup E]
    (qErr : ℝ → ℕ → StageHistorySpace s r E) (N : ℝ → ℕ) (hN : ∀ h, 1 ≤ N h) (q : ℕ) :
    HasUniformConvergence qErr N hN q ↔
      (fun h ↦ Finset.sup' (Finset.Icc 1 (N h))
        (Finset.nonempty_Icc.mpr (hN h))
        (fun n ↦ ‖stageComponent (qErr h n) (Fin.last s).castSucc‖)) =O[nhdsWithin 0 (Set.Ioi 0)]
        (fun h ↦ h ^ q) := Iff.rfl

/-- Discrete order of convergence $p$ of the TSRK method:
$\max_{n=1,\dots,N} \|q^{[n], s+1}(0)\|_E = O(h^p)$ as $h \to 0^+$ (Definition 3.2). -/
def HasDiscreteConvergence {r : ℝ} {E : Type*} [NormedAddCommGroup E]
    (hr : 0 ≤ r) (qErr : ℝ → ℕ → StageHistorySpace s r E) (N : ℝ → ℕ) (hN : ∀ h, 1 ≤ N h)
    (p : ℕ) : Prop :=
  (fun h ↦ Finset.sup' (Finset.Icc 1 (N h))
    (Finset.nonempty_Icc.mpr (hN h))
    (fun n ↦ ‖qErr h n ⟨0, ⟨by linarith, le_rfl⟩⟩ (Fin.last s).castSucc‖))
    =O[nhdsWithin 0 (Set.Ioi 0)] (fun h ↦ h ^ p)

lemma hasDiscreteConvergence_def {r : ℝ} {E : Type*} [NormedAddCommGroup E]
    (hr : 0 ≤ r) (qErr : ℝ → ℕ → StageHistorySpace s r E) (N : ℝ → ℕ)
    (hN : ∀ h, 1 ≤ N h) (p : ℕ) :
    HasDiscreteConvergence hr qErr N hN p ↔
      (fun h ↦ Finset.sup' (Finset.Icc 1 (N h))
        (Finset.nonempty_Icc.mpr (hN h))
        (fun n ↦ ‖qErr h n ⟨0, ⟨by linarith, le_rfl⟩⟩ (Fin.last s).castSucc‖))
        =O[nhdsWithin 0 (Set.Ioi 0)] (fun h ↦ h ^ p) := Iff.rfl

end ErrorAndOrderDefinitions

end Papers.arxiv_1704_04619
