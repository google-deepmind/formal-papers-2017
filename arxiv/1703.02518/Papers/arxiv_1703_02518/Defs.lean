module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmytro Perekrestenko, Volkan Cevher, Martin
   Jaggi, "Faster Coordinate Descent via Adaptive Importance Sampling", arXiv:1703.02518 (v1),
   https://arxiv.org/abs/1703.02518. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.ConjugateSmoothness
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.VariationalAnalysis.FenchelYoung
public import PaperLib.Optimization.VariationalAnalysis.StrongConvexityDuality
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Convex.Conjugate
public import TauCeti.Analysis.Convex.FenchelMoreau
public import TauCeti.Analysis.Convex.Subdifferential

/-!
# Core Definitions for Adaptive Importance Sampling Coordinate Descent

This module defines the primal-dual composite convex optimization template, coordinate-wise
duality gaps, dual residuals, coherent sampling distributions, $t$-support sets, and the
randomized coordinate descent trajectory model from Sections 2–3 of
Perekrestenko, Cevher, and Jaggi (`arXiv:1703.02518v1`).

## Main declarations

- `Papers.arxiv_1703_02518.IsProperFun`, `Papers.arxiv_1703_02518.HasBoundedSupport`:
  proper extended-real functions and $B$-bounded effective domain support (Definition 2.1).
- `Papers.arxiv_1703_02518.PrimalDualSetup`: the composite primal-dual template
  $\mathcal{O}_A(\alpha) = f(A\alpha) + \sum_i g_i(\alpha_i)$ and
  $\mathcal{O}_B(w) = f^*(w) + \sum_i g_i^*(-\langle a_i, w\rangle)$.
- `Papers.arxiv_1703_02518.primalObj`, `Papers.arxiv_1703_02518.dualObj`,
  `Papers.arxiv_1703_02518.dualMap`, `Papers.arxiv_1703_02518.dualityGap`,
  `Papers.arxiv_1703_02518.primalDualityGap`, `Papers.arxiv_1703_02518.coordDualityGap`.
- `Papers.arxiv_1703_02518.dualResidual`, `Papers.arxiv_1703_02518.IsCoherent`,
  `Papers.arxiv_1703_02518.supportSet`: dual residual $\kappa_i^{(t)}$, coherent probability
  vectors, and the $t$-support set $I_t$ (Definitions 2.3, 2.5, 2.6).
- `Papers.arxiv_1703_02518.IsCoordMinStep`, `Papers.arxiv_1703_02518.CDPolicy`:
  exact coordinate minimization step (see also `IsExactCoordStep` in `BoundedSupportAndDescent`)
  and finite-horizon randomized coordinate descent trajectories with exact tower-property
  expectations (Algorithm 1).
-/

public section

open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_1703_02518

/-! ### Properness and bounded support (Definition 2.1) -/

/-- An extended-real function is proper if it never takes `⊥` and is finite at some point. -/
def IsProperFun {E : Type*} (g : E → EReal) : Prop :=
  (∀ x, g x ≠ ⊥) ∧ ∃ x₀, g x₀ ≠ ⊤

@[simp]
theorem isProperFun_iff {E : Type*} (g : E → EReal) :
    IsProperFun g ↔ (∀ x, g x ≠ ⊥) ∧ ∃ x₀, g x₀ ≠ ⊤ := by rfl

/-- An extended-real function $g : E \to \mathbb{R} \cup \{+\infty\}$ has $B$-bounded support
if $B \ge 0$ and $g(u) < +\infty \implies \|u\| \le B$ (Definition 2.1). -/
def HasBoundedSupport {E : Type*} [Norm E] (B : ℝ) (g : E → EReal) : Prop :=
  0 ≤ B ∧ ∀ u, g u ≠ ⊤ → ‖u‖ ≤ B

@[simp]
theorem hasBoundedSupport_iff {E : Type*} [Norm E] (B : ℝ) (g : E → EReal) :
    HasBoundedSupport B g ↔ 0 ≤ B ∧ ∀ u, g u ≠ ⊤ → ‖u‖ ≤ B := by rfl

/-! ### Primal-dual composite optimization setup (Section 2.1) -/

/-- The composite primal-dual optimization setup of Section 2.1:
$\min_{\alpha \in \mathbb{R}^\iota} f(A\alpha) + \sum_i g_i(\alpha_i)$ paired with
$\min_{w \in H} f^*(w) + \sum_i g_i^*(-\langle a_i, w\rangle)$, where $f$ is $(1/\beta)$-smooth
and convex, and each $g_i$ is proper and $\mu_i$-strongly convex ($\mu_i \ge 0$), with
$B_i$-bounded support whenever $\mu_i = 0$. -/
structure PrimalDualSetup (ι : Type*) (H : Type*) [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] where
  /-- Columns $a_i \in H$ of the data matrix $A$. -/
  a : ι → H
  /-- Smooth convex loss $f : H \to \mathbb{R}$. -/
  f : H → ℝ
  /-- Gradient $\nabla f : H \to H$. -/
  gradf : H → H
  /-- Inverse smoothness parameter $\beta > 0$ ($f$ is $(1/\beta)$-smooth). -/
  β : ℝ
  hβ : 0 < β
  hf_conv : ConvexOn ℝ Set.univ f
  hf_smooth : TauCeti.HasLipschitzGrad (1 / β) f gradf
  /-- Separable convex regularizers $g_i : \mathbb{R} \to \overline{\mathbb{R}}$. -/
  g : ι → ℝ → EReal
  /-- Strong convexity constants $\mu_i \ge 0$. -/
  μ : ι → ℝ
  hμ : ∀ i, 0 ≤ μ i
  hg_proper : ∀ i, IsProperFun (g i)
  hg_sconv : ∀ i, VariationalAnalysis.IsStronglyConvexWith (μ i) (g i)
  /-- Bounded-support radii $B_i \ge 0$ required when $\mu_i = 0$. -/
  B : ι → ℝ
  hB_nonneg : ∀ i, 0 ≤ B i
  hg_supp : ∀ i, μ i = 0 → HasBoundedSupport (B i) (g i)

section CoordinateDefs

variable {ι : Type*}

/-- Updating coordinate $i$ of $\alpha$ by $\Delta$, i.e., $\alpha + \Delta e_i$. -/
def coordUpdate [DecidableEq ι] (α : ι → ℝ) (i : ι) (Δ : ℝ) : ι → ℝ :=
  Function.update α i (α i + Δ)

@[simp]
theorem coordUpdate_self [DecidableEq ι] (α : ι → ℝ) (i : ι) (Δ : ℝ) :
    coordUpdate α i Δ i = α i + Δ := by
  simp [coordUpdate]

@[simp]
theorem coordUpdate_of_ne [DecidableEq ι] (α : ι → ℝ) {i j : ι} (hij : j ≠ i) (Δ : ℝ) :
    coordUpdate α i Δ j = α j := by
  simp [coordUpdate, hij]

/-- A probability vector $p \in \mathbb{R}^\iota$ satisfies $p_i \ge 0$ and $\sum_i p_i = 1$. -/
def IsProbVec [Fintype ι] (p : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

@[simp]
theorem isProbVec_iff [Fintype ι] (p : ι → ℝ) :
    IsProbVec p ↔ (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 := by rfl

/-- One-step conditional expectation $\mathbb{E}[\Phi(\alpha^{(t+1)}) \mid \alpha^{(t)} = \alpha]
= \sum_i p_i \Phi(\alpha'^{(i)})$. -/
def oneStepExpectation [Fintype ι] (p : ι → ℝ) (αNext : ι → ι → ℝ) (Φ : (ι → ℝ) → ℝ) : ℝ :=
  ∑ i, p i * Φ (αNext i)

@[simp]
theorem oneStepExpectation_apply [Fintype ι] (p : ι → ℝ) (αNext : ι → ι → ℝ)
    (Φ : (ι → ℝ) → ℝ) :
    oneStepExpectation p αNext Φ = ∑ i, p i * Φ (αNext i) := by rfl

end CoordinateDefs

section PrimalDualDefs

variable {ι : Type*} {H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The linear combination $A\alpha = \sum_i \alpha_i a_i \in H$. -/
noncomputable def dataVec (P : PrimalDualSetup ι H) (α : ι → ℝ) : H :=
  ∑ i, α i • P.a i

@[simp]
theorem dataVec_apply (P : PrimalDualSetup ι H) (α : ι → ℝ) :
    dataVec P α = ∑ i, α i • P.a i := by rfl

/-- The objective $\mathcal{O}_A(\alpha) := f(A\alpha) + \sum_i g_i(\alpha_i)$ in `(A)`. -/
noncomputable def primalObj (P : PrimalDualSetup ι H) (α : ι → ℝ) : EReal :=
  (P.f (dataVec P α) : EReal) + ∑ i, P.g i (α i)

@[simp]
theorem primalObj_apply (P : PrimalDualSetup ι H) (α : ι → ℝ) :
    primalObj P α = (P.f (dataVec P α) : EReal) + ∑ i, P.g i (α i) := by rfl

/-- The dual objective $\mathcal{O}_B(w) := f^*(w) + \sum_i g_i^*(-\langle a_i, w\rangle)$
in `(B)`. -/
noncomputable def dualObj (P : PrimalDualSetup ι H) (w : H) : EReal :=
  TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (P.f z : EReal)) w +
    ∑ i, TauCeti.fenchelConjugate (innerₗ ℝ) (P.g i) (-⟪P.a i, w⟫_ℝ)

@[simp]
theorem dualObj_apply (P : PrimalDualSetup ι H) (w : H) :
    dualObj P w = TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (P.f z : EReal)) w +
      ∑ i, TauCeti.fenchelConjugate (innerₗ ℝ) (P.g i) (-⟪P.a i, w⟫_ℝ) := by rfl

/-- The primal-to-dual mapping $w(\alpha) := \nabla f(A\alpha)$. -/
noncomputable def dualMap (P : PrimalDualSetup ι H) (α : ι → ℝ) : H :=
  P.gradf (dataVec P α)

@[simp]
theorem dualMap_apply (P : PrimalDualSetup ι H) (α : ι → ℝ) :
    dualMap P α = P.gradf (dataVec P α) := by rfl

/-- The duality gap $G(\alpha, w) := \mathcal{O}_A(\alpha) - (-\mathcal{O}_B(w))
= \mathcal{O}_A(\alpha) + \mathcal{O}_B(w)$. -/
noncomputable def dualityGap (P : PrimalDualSetup ι H) (α : ι → ℝ) (w : H) : EReal :=
  primalObj P α + dualObj P w

@[simp]
theorem dualityGap_apply (P : PrimalDualSetup ι H) (α : ι → ℝ) (w : H) :
    dualityGap P α w = primalObj P α + dualObj P w := by rfl

/-- The duality gap evaluated at $w(\alpha) = \nabla f(A\alpha)$, i.e.
$G(\alpha) := G(\alpha, w(\alpha))$. -/
noncomputable def primalDualityGap (P : PrimalDualSetup ι H) (α : ι → ℝ) : EReal :=
  dualityGap P α (dualMap P α)

@[simp]
theorem primalDualityGap_apply (P : PrimalDualSetup ι H) (α : ι → ℝ) :
    primalDualityGap P α = dualityGap P α (dualMap P α) := by rfl

/-- The $i$-th coordinate-wise duality gap
$G_i(\alpha) := g_i(\alpha_i) + g_i^*(-\langle a_i, w(\alpha)\rangle)
+ \alpha_i \langle a_i, w(\alpha)\rangle$. -/
noncomputable def coordDualityGap (P : PrimalDualSetup ι H) (α : ι → ℝ) (i : ι) : EReal :=
  VariationalAnalysis.fenchelYoungGap (innerₗ ℝ) (P.g i) (α i) (-⟪P.a i, dualMap P α⟫_ℝ)

@[simp]
theorem coordDualityGap_apply (P : PrimalDualSetup ι H) (α : ι → ℝ) (i : ι) :
    coordDualityGap P α i =
      VariationalAnalysis.fenchelYoungGap (innerₗ ℝ) (P.g i) (α i) (-⟪P.a i, dualMap P α⟫_ℝ) := by
  rfl

/-! ### Dual residuals, coherent probabilities, and support set (Definitions 2.3, 2.5, 2.6) -/

/-- The subdifferential $\partial g_i^*(-\langle a_i, w(\alpha)\rangle)$ appearing in
Definition 2.3. -/
noncomputable def dualResidualSet (P : PrimalDualSetup ι H) (α : ι → ℝ) (i : ι) : Set ℝ :=
  TauCeti.subdifferential (innerₗ ℝ)
    (TauCeti.fenchelConjugate (innerₗ ℝ) (P.g i)) (-⟪P.a i, dualMap P α⟫_ℝ)

@[simp]
theorem mem_dualResidualSet_iff (P : PrimalDualSetup ι H) (α : ι → ℝ) (i : ι) (u : ℝ) :
    u ∈ dualResidualSet P α i ↔
      u ∈ TauCeti.subdifferential (innerₗ ℝ)
        (TauCeti.fenchelConjugate (innerₗ ℝ) (P.g i)) (-⟪P.a i, dualMap P α⟫_ℝ) := by rfl

/-- The $i$-th dual residual
$\kappa_i(\alpha) := \min_{u \in \partial g_i^*(-\langle a_i, w(\alpha)\rangle)} |u - \alpha_i|$
(Definition 2.3). -/
noncomputable def dualResidual (P : PrimalDualSetup ι H) (α : ι → ℝ) (i : ι) : ℝ :=
  sInf {d : ℝ | ∃ u ∈ dualResidualSet P α i, d = |u - α i|}

theorem dualResidual_def (P : PrimalDualSetup ι H) (α : ι → ℝ) (i : ι) :
    dualResidual P α i = sInf {d : ℝ | ∃ u ∈ dualResidualSet P α i, d = |u - α i|} := by rfl

/-- A probability vector $p$ is coherent with the dual residual vector $\kappa(\alpha)$ if
$\kappa_i(\alpha) \ne 0 \implies p_i > 0$ for all $i$ (Definition 2.5). -/
def IsCoherent (P : PrimalDualSetup ι H) (α : ι → ℝ) (p : ι → ℝ) : Prop :=
  IsProbVec p ∧ ∀ i, dualResidual P α i ≠ 0 → 0 < p i

@[simp]
theorem isCoherent_iff (P : PrimalDualSetup ι H) (α : ι → ℝ) (p : ι → ℝ) :
    IsCoherent P α p ↔ IsProbVec p ∧ ∀ i, dualResidual P α i ≠ 0 → 0 < p i := by rfl

/-- The $t$-support set $I_t := \{i \in \iota : \kappa_i(\alpha) \ne 0\}$ (Definition 2.6). -/
noncomputable def supportSet (P : PrimalDualSetup ι H) (α : ι → ℝ) : Finset ι :=
  Finset.univ.filter (fun i ↦ dualResidual P α i ≠ 0)

@[simp]
theorem mem_supportSet_iff (P : PrimalDualSetup ι H) (α : ι → ℝ) (i : ι) :
    i ∈ supportSet P α ↔ dualResidual P α i ≠ 0 := by
  simp [supportSet]

/-! ### Coordinate descent steps and finite-horizon trajectory expectation (Algorithm 1) -/

/-- Exact coordinate minimization step along coordinate $i$ (Algorithm 1, line 4):
$\alpha' = \alpha + \Delta e_i$ minimizes $\mathcal{O}_A(\alpha + \Delta' e_i)$
over $\Delta' \in \mathbb{R}$. -/
def IsCoordMinStep [DecidableEq ι] (P : PrimalDualSetup ι H) (α α' : ι → ℝ) (i : ι) : Prop :=
  ∃ Δ : ℝ, α' = coordUpdate α i Δ ∧
    ∀ Δ' : ℝ, primalObj P α' ≤ primalObj P (coordUpdate α i Δ')

/-- The coefficient $F^{(t)}$ appearing in Remark 3.2 (eq. `(6)`). -/
noncomputable def F_coeff (P : PrimalDualSetup ι H) (α : ι → ℝ) (p : ι → ℝ) (θ : ℝ) : ℝ :=
  (1 / ((Fintype.card ι : ℝ) ^ 2 * P.β * θ)) *
    ∑ i ∈ supportSet P α,
      ((θ * (P.μ i * P.β + ‖P.a i‖ ^ 2)) / p i - P.μ i * P.β) * (dualResidual P α i) ^ 2

theorem F_coeff_def (P : PrimalDualSetup ι H) (α : ι → ℝ) (p : ι → ℝ) (θ : ℝ) :
    F_coeff P α p θ =
      (1 / ((Fintype.card ι : ℝ) ^ 2 * P.β * θ)) *
        ∑ i ∈ supportSet P α,
          ((θ * (P.μ i * P.β + ‖P.a i‖ ^ 2)) / p i - P.μ i * P.β) *
            (dualResidual P α i) ^ 2 := by rfl

/-- The general-convex ($\mu_i = 0$) coefficient $F^{(t)}$ in equation `(8)` (Section 3.2). -/
noncomputable def F_genconv (P : PrimalDualSetup ι H) (α : ι → ℝ) (p : ι → ℝ) : ℝ :=
  (1 / ((Fintype.card ι : ℝ) ^ 2 * P.β)) *
    ∑ i ∈ supportSet P α, ((dualResidual P α i) ^ 2 * ‖P.a i‖ ^ 2) / p i

theorem F_genconv_def (P : PrimalDualSetup ι H) (α : ι → ℝ) (p : ι → ℝ) :
    F_genconv P α p =
      (1 / ((Fintype.card ι : ℝ) ^ 2 * P.β)) *
        ∑ i ∈ supportSet P α, ((dualResidual P α i) ^ 2 * ‖P.a i‖ ^ 2) / p i := by rfl

/-- A randomized coordinate descent policy specifying the sampling distribution `prob α` and
coordinate update map `step α i` at each state `α`. -/
structure CDPolicy (P : PrimalDualSetup ι H) where
  /-- Sampling probability distribution $p^{(t)}$ given current iterate $\alpha^{(t)}$. -/
  prob : (ι → ℝ) → ι → ℝ
  /-- Coordinate descent update $\alpha^{(t+1)}$ when coordinate $i$ is sampled. -/
  step : (ι → ℝ) → ι → ι → ℝ
  hprob : ∀ α, IsProbVec (prob α)

/-- The state $\alpha^{(t)}(\omega)$ reached after following coordinate sequence
$\omega : \mathrm{Fin}\, t \to \iota$ from $\alpha_0$. -/
def CDPolicy.iterate {P : PrimalDualSetup ι H} (pol : CDPolicy P) (α₀ : ι → ℝ) :
    ∀ {t : ℕ}, (Fin t → ι) → ι → ℝ
  | 0, _ => α₀
  | _ + 1, ω => pol.step (pol.iterate α₀ (Fin.init ω)) (ω (Fin.last _))

@[simp]
theorem CDPolicy.iterate_zero {P : PrimalDualSetup ι H} (pol : CDPolicy P) (α₀ : ι → ℝ)
    (ω : Fin 0 → ι) : pol.iterate α₀ ω = α₀ := by rfl

@[simp]
theorem CDPolicy.iterate_succ {P : PrimalDualSetup ι H} (pol : CDPolicy P) (α₀ : ι → ℝ)
    {t : ℕ} (ω : Fin (t + 1) → ι) :
    pol.iterate α₀ ω = pol.step (pol.iterate α₀ (Fin.init ω)) (ω (Fin.last t)) := by rfl

/-- The probability weight $\mathbb{P}_t(\omega)$ of trajectory
$\omega : \mathrm{Fin}\, t \to \iota$ under policy `pol` starting from $\alpha_0$. -/
def CDPolicy.trajProb {P : PrimalDualSetup ι H} (pol : CDPolicy P) (α₀ : ι → ℝ) :
    ∀ {t : ℕ}, (Fin t → ι) → ℝ
  | 0, _ => 1
  | _ + 1, ω =>
    pol.trajProb α₀ (Fin.init ω) *
      pol.prob (pol.iterate α₀ (Fin.init ω)) (ω (Fin.last _))

@[simp]
theorem CDPolicy.trajProb_zero {P : PrimalDualSetup ι H} (pol : CDPolicy P) (α₀ : ι → ℝ)
    (ω : Fin 0 → ι) : pol.trajProb α₀ ω = 1 := by rfl

@[simp]
theorem CDPolicy.trajProb_succ {P : PrimalDualSetup ι H} (pol : CDPolicy P) (α₀ : ι → ℝ)
    {t : ℕ} (ω : Fin (t + 1) → ι) :
    pol.trajProb α₀ ω =
      pol.trajProb α₀ (Fin.init ω) *
        pol.prob (pol.iterate α₀ (Fin.init ω)) (ω (Fin.last t)) := by
  rfl

theorem CDPolicy.trajProb_nonneg {P : PrimalDualSetup ι H} (pol : CDPolicy P) (α₀ : ι → ℝ) :
    ∀ {t : ℕ} (ω : Fin t → ι), 0 ≤ pol.trajProb α₀ ω
  | 0, _ => zero_le_one
  | t + 1, ω =>
    mul_nonneg (pol.trajProb_nonneg α₀ (Fin.init ω))
      ((pol.hprob (pol.iterate α₀ (Fin.init ω))).1 (ω (Fin.last t)))

theorem CDPolicy.sum_trajProb {P : PrimalDualSetup ι H} (pol : CDPolicy P) (α₀ : ι → ℝ) :
    ∀ (t : ℕ), ∑ ω : Fin t → ι, pol.trajProb α₀ ω = 1
  | 0 => by simp
  | t + 1 => by
    rw [← (Fin.snocEquiv (fun _ : Fin (t + 1) ↦ ι)).sum_comp]
    simp only [Fin.snocEquiv_apply, CDPolicy.trajProb_succ, Fin.init_snoc, Fin.snoc_last]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hstep : ∀ ω : Fin t → ι,
        ∑ i : ι, pol.trajProb α₀ ω * pol.prob (pol.iterate α₀ ω) i = pol.trajProb α₀ ω := by
      intro ω
      rw [← Finset.mul_sum, (pol.hprob (pol.iterate α₀ ω)).2, mul_one]
    simp_rw [hstep]
    exact pol.sum_trajProb α₀ t

/-- The unconditional expectation $\mathbb{E}[\Phi(\alpha^{(t)})]$ over the random coordinate
choices at steps $0, \dots, t - 1$. -/
def CDPolicy.expectation {P : PrimalDualSetup ι H} (pol : CDPolicy P) (α₀ : ι → ℝ) (t : ℕ)
    (Φ : (ι → ℝ) → ℝ) : ℝ :=
  ∑ ω : Fin t → ι, pol.trajProb α₀ ω * Φ (pol.iterate α₀ ω)

theorem CDPolicy.expectation_zero {P : PrimalDualSetup ι H} (pol : CDPolicy P) (α₀ : ι → ℝ)
    (Φ : (ι → ℝ) → ℝ) : pol.expectation α₀ 0 Φ = Φ α₀ := by
  simp [CDPolicy.expectation]

theorem CDPolicy.expectation_succ {P : PrimalDualSetup ι H} (pol : CDPolicy P) (α₀ : ι → ℝ)
    (t : ℕ) (Φ : (ι → ℝ) → ℝ) :
    pol.expectation α₀ (t + 1) Φ =
      pol.expectation α₀ t (fun α ↦ oneStepExpectation (pol.prob α) (pol.step α) Φ) := by
  unfold CDPolicy.expectation oneStepExpectation
  rw [← (Fin.snocEquiv (fun _ : Fin (t + 1) ↦ ι)).sum_comp]
  simp only [Fin.snocEquiv_apply, CDPolicy.trajProb_succ, CDPolicy.iterate_succ,
    Fin.init_snoc, Fin.snoc_last]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

end PrimalDualDefs

end Papers.arxiv_1703_02518
