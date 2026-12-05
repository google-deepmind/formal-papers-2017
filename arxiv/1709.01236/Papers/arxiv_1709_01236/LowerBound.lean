module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fang Song, "Early days following Grover's
   quantum search algorithm", arXiv:1709.01236v1, https://arxiv.org/abs/1709.01236v1. Original paper
   copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.Quantum.Search
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
public import CslibFrontier.Foundations.Quantum.POVM.Density
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimality of Grover's Algorithm: Hybrid Argument and Average-Case Lower Bound

This module formalizes Section 4 (Subsections 4.1 and 4.2) of Fang Song, *"Early days following
Grover's quantum search algorithm"* (`arXiv:1709.01236v1`).

## Main definitions

* `Papers.arxiv_1709_01236.QueryState`: quantum state space `ℂ^{{0,1}^n × W}` with query
  register and finite workspace `W`.
* `Papers.arxiv_1709_01236.queryProj`: orthogonal projection `Π_r = |r⟩⟨r| ⊗ I_W`.
* `Papers.arxiv_1709_01236.IsPointOracle`: characterization `O_r (I - Π_r) = I - Π_r` of
  a single-marked-item unitary oracle, instantiated by `searchBitOracle`, `searchPhaseOracle`,
  and `searchCtrlPhaseOracle`.
* `Papers.arxiv_1709_01236.runQuery`, `runId`, `hybridDist`, `oracleStepError`:
  hybrid states `|ψ_r^(j)⟩`, `|φ^(j)⟩`, distances `D_r^j`, and step errors `E_r^j`.
* `Papers.arxiv_1709_01236.avgDistinguishAdv`: average-case distinguishing advantage
  `Adv_A^{O, I}` against a uniformly random oracle `O_r` vs the identity oracle `I`.

## Main results

* `hybridDist_succ_le`, `oracleStepError_le_two_norm_proj`: Claim 8
  (`D_r^{j+1} ≤ D_r^j + E_r^j` and `E_r^j ≤ 2 ‖Π_r |φ^(j)⟩‖`).
* `sum_hybridDist_le`: Claim 9 (`∑_r D_r^k ≤ 2 k √N`).
* `exists_oracle_hybridDist_le`: Lemma 6 (`∃ r, D_r^k ≤ 2 k / √N`).
* `traceDistance_pureState_eq`, `traceDistance_pureState_le_norm_sub`: Equation (1)
  (`td(|ψ⟩, |φ⟩) = √(1 - |⟨ψ|φ⟩|²) ≤ ‖ψ - φ‖`) on `Cslib.Quantum.traceDistance`.
* `distinguishAdv_le_traceDistance`: Equation (2) (Holevo–Helstrom bound via
  `Cslib.Quantum.POVM.abs_sum_densityProb_sub_le_traceDistance`).
* `avgDistinguishAdv_le`: Theorem 10 (`Adv_A^{O, I} ≤ 2 k / √N`).
* `avgSearchSuccessProb_le`, `worstCaseSearch_queries_ge`, `standardLowerBound_cslib_bridge`:
  Theorem 7 and average-case search lower bound `k = Ω(√N)`.
-/

public section

namespace Papers.arxiv_1709_01236

open Finset Matrix Cslib Cslib.BitString Cslib.Quantum
open scoped ComplexOrder

/-! ### Pure-state trace distance and Holevo–Helstrom (Equations (1) and (2)) -/

section PureTraceDistance

variable {ι : Type*} [Fintype ι]

private theorem inner_eq_star_dot (ψ φ : EuclideanSpace ℂ ι) :
    inner ℂ ψ φ = star ψ.ofLp ⬝ᵥ φ.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

private theorem pureState_mul_pureState_mul_pureState (ψ φ : EuclideanSpace ℂ ι) :
    pureState ψ * pureState φ * pureState ψ =
      ((‖inner ℂ ψ φ‖ ^ 2 : ℝ) : ℂ) • pureState ψ := by
  ext i j
  simp only [Matrix.mul_apply, pureState_apply, Matrix.smul_apply, smul_eq_mul]
  have h1 :
      ∑ k : ι, (∑ l : ι, ψ.ofLp i * star (ψ.ofLp l) * (φ.ofLp l * star (φ.ofLp k))) *
          (ψ.ofLp k * star (ψ.ofLp j)) =
        (∑ l : ι, star (ψ.ofLp l) * φ.ofLp l) * (∑ k : ι, star (φ.ofLp k) * ψ.ofLp k) *
          (ψ.ofLp i * star (ψ.ofLp j)) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  rw [h1]
  have hd1 : (∑ l : ι, star (ψ.ofLp l) * φ.ofLp l) = inner ℂ ψ φ :=
    (inner_eq_star_dot ψ φ).symm
  have hd2 : (∑ k : ι, star (φ.ofLp k) * ψ.ofLp k) = star (inner ℂ ψ φ) := by
    rw [← inner_conj_symm, inner_eq_star_dot]
    simp [dotProduct, star_sum, mul_comm]
  rw [hd1, hd2, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private theorem trace_pureState_mul_pureState (ψ φ : EuclideanSpace ℂ ι) :
    (pureState ψ * pureState φ).trace = ((‖inner ℂ ψ φ‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureState_apply]
  have h1 :
      ∑ i : ι, ∑ k : ι, ψ.ofLp i * star (ψ.ofLp k) * (φ.ofLp k * star (φ.ofLp i)) =
        (∑ k : ι, star (ψ.ofLp k) * φ.ofLp k) * (∑ i : ι, star (φ.ofLp i) * ψ.ofLp i) := by
    rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [h1]
  have hd1 : (∑ k : ι, star (ψ.ofLp k) * φ.ofLp k) = inner ℂ ψ φ :=
    (inner_eq_star_dot ψ φ).symm
  have hd2 : (∑ i : ι, star (φ.ofLp i) * ψ.ofLp i) = star (inner ℂ ψ φ) := by
    rw [← inner_conj_symm, inner_eq_star_dot]
    simp [dotProduct, star_sum, mul_comm]
  rw [hd1, hd2, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- **Pure-state trace distance formula** (`main.tex:874`, Equation (1)): for unit vectors
`ψ, φ`, `td(|ψ⟩⟨ψ|, |φ⟩⟨φ|) = √(1 - |⟨ψ|φ⟩|²)`. -/
theorem traceDistance_pureState_eq [DecidableEq ι] {ψ φ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    Cslib.Quantum.traceDistance (Cslib.Quantum.pureState ψ) (Cslib.Quantum.pureState φ) =
      Real.sqrt (1 - ‖inner ℂ ψ φ‖ ^ 2) := by
  set ρ := pureState ψ
  set σ := pureState φ
  set Δ := ρ - σ
  have hρρ : ρ * ρ = ρ := pureState_mul_self_of_norm_eq_one ψ hψ
  have hσσ : σ * σ = σ := pureState_mul_self_of_norm_eq_one φ hφ
  have hρσρ : ρ * σ * ρ = ((‖inner ℂ ψ φ‖ ^ 2 : ℝ) : ℂ) • ρ :=
    pureState_mul_pureState_mul_pureState ψ φ
  have hσρσ : σ * ρ * σ = ((‖inner ℂ ψ φ‖ ^ 2 : ℝ) : ℂ) • σ := by
    have hsym : ‖inner ℂ φ ψ‖ = ‖inner ℂ ψ φ‖ := by rw [← inner_conj_symm, RCLike.norm_conj]
    simpa [hsym] using pureState_mul_pureState_mul_pureState φ ψ
  set s := Real.sqrt (1 - ‖inner ℂ ψ φ‖ ^ 2)
  have hcs : ‖inner ℂ ψ φ‖ ≤ 1 := by
    have := norm_inner_le_norm (𝕜 := ℂ) ψ φ
    rwa [hψ, hφ, mul_one] at this
  have h1sub : 0 ≤ 1 - ‖inner ℂ ψ φ‖ ^ 2 := by nlinarith [norm_nonneg (inner ℂ ψ φ)]
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = 1 - ‖inner ℂ ψ φ‖ ^ 2 := Real.sq_sqrt h1sub
  -- Algebraic identity: `Δ³ = s² • Δ`.
  have hΔ3 : Δ * Δ * Δ = ((s ^ 2 : ℝ) : ℂ) • Δ := by
    have hmul :
        (ρ - σ) * (ρ - σ) * (ρ - σ) =
          ρ * ρ * ρ - ρ * ρ * σ - ρ * σ * ρ + ρ * σ * σ -
            σ * ρ * ρ + σ * ρ * σ + σ * σ * ρ - σ * σ * σ := by
      noncomm_ring
    have hrew : Δ * Δ * Δ = (ρ - σ) - ((‖inner ℂ ψ φ‖ ^ 2 : ℝ) : ℂ) • (ρ - σ) := by
      change (ρ - σ) * (ρ - σ) * (ρ - σ) = _
      rw [hmul, hρρ, hσσ, hρρ, hσσ, Matrix.mul_assoc ρ σ σ, hσσ,
        Matrix.mul_assoc σ ρ ρ, hρρ, hρσρ, hσρσ, smul_sub]
      abel
    rw [hrew, hs_sq, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
  -- Trace of `Δ²` is `2 s²`.
  have htr2 : (Δ * Δ).trace.re = 2 * s ^ 2 := by
    have hmul2 : Δ * Δ = ρ - ρ * σ - σ * ρ + σ := by
      change (ρ - σ) * (ρ - σ) = _
      calc
        (ρ - σ) * (ρ - σ) = ρ * ρ - ρ * σ - σ * ρ + σ * σ := by noncomm_ring
        _ = ρ - ρ * σ - σ * ρ + σ := by rw [hρρ, hσσ]
    have htr_ρ : ρ.trace = 1 := (isDensityMatrix_pureState hψ).trace_eq_one
    have htr_σ : σ.trace = 1 := (isDensityMatrix_pureState hφ).trace_eq_one
    have htr_ρσ : (ρ * σ).trace = ((‖inner ℂ ψ φ‖ ^ 2 : ℝ) : ℂ) :=
      trace_pureState_mul_pureState ψ φ
    have htr_σρ : (σ * ρ).trace = ((‖inner ℂ ψ φ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.trace_mul_comm]; exact htr_ρσ
    rw [hmul2, trace_add, trace_sub, trace_sub, htr_ρ, htr_σ, htr_ρσ, htr_σρ]
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re, hs_sq]
    ring
  -- Diagonalize Hermitian `Δ`: each eigenvalue satisfies `λ³ = s² λ`, hence `s * |λ| = λ²`.
  have hΔ : Δ.IsHermitian :=
    (posSemidef_pureState ψ).isHermitian.sub (posSemidef_pureState φ).isHermitian
  let U := hΔ.eigenvectorUnitary
  let e := hΔ.eigenvalues
  have hdiag : Unitary.conjStarAlgAut ℂ _ (star U) Δ = diagonal (fun i ↦ (e i : ℂ)) :=
    hΔ.conjStarAlgAut_star_eigenvectorUnitary
  have heig_cube : ∀ i : ι, e i ^ 3 = s ^ 2 * e i := by
    intro i
    have hconj := congrArg (Unitary.conjStarAlgAut ℂ _ (star U)) hΔ3
    simp only [map_mul, map_smul, hdiag, diagonal_mul_diagonal] at hconj
    have hentry := congrArg (fun M : Matrix ι ι ℂ ↦ (M i i).re) hconj
    simp only [diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul] at hentry
    have hL : ((e i : ℂ) * (e i : ℂ) * (e i : ℂ)).re = e i ^ 3 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]; ring
    have hR : (((s ^ 2 : ℝ) : ℂ) * (e i : ℂ)).re = s ^ 2 * e i := by
      rw [← Complex.ofReal_mul, Complex.ofReal_re]
    linarith
  have heig_abs : ∀ i : ι, s * |e i| = e i ^ 2 := by
    intro i
    have hfac : e i * (e i - s) * (e i + s) = 0 := by linarith [heig_cube i]
    rcases mul_eq_zero.mp hfac with h1 | h3
    · rcases mul_eq_zero.mp h1 with h0 | h2
      · simp [h0]
      · have he : e i = s := sub_eq_zero.mp h2
        rw [he, abs_of_nonneg hs_nonneg, sq]
    · have he : e i = -s := eq_neg_of_add_eq_zero_left h3
      rw [he, abs_neg, abs_of_nonneg hs_nonneg]
      ring
  have hsum_sq : ∑ i : ι, e i ^ 2 = 2 * s ^ 2 := by
    have htr_diag : (Δ * Δ).trace = ∑ i : ι, ((e i : ℂ) * (e i : ℂ)) := by
      rw [← Matrix.trace_conjStarAlgAut (star U) (Δ * Δ), map_mul, hdiag,
        diagonal_mul_diagonal, trace_diagonal]
    have hre : (Δ * Δ).trace.re = ∑ i : ι, e i ^ 2 := by
      rw [htr_diag, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Complex.ofReal_mul, Complex.ofReal_re, sq]
    linarith
  have htn : Δ.traceNorm = ∑ i : ι, |e i| := hΔ.traceNorm_eq_sum_abs_eigenvalues
  rcases hs_nonneg.eq_or_lt with hs0 | hs_pos
  · have hzero : ∀ i : ι, e i = 0 := by
      have hsum0 : ∑ i : ι, e i ^ 2 = 0 := by rw [hsum_sq, ← hs0]; ring
      intro i
      have hsq0 : e i ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (e j)).mp hsum0 i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp hsq0
    rw [Cslib.Quantum.traceDistance, htn]
    simp [hzero, ← hs0]
  · have hprod : s * Δ.traceNorm = 2 * s ^ 2 := by
      calc
        s * Δ.traceNorm = s * ∑ i : ι, |e i| := by rw [htn]
        _ = ∑ i : ι, s * |e i| := Finset.mul_sum _ _ _
        _ = ∑ i : ι, e i ^ 2 := Finset.sum_congr rfl fun i _ ↦ heig_abs i
        _ = 2 * s ^ 2 := hsum_sq
    rw [Cslib.Quantum.traceDistance]
    have htn_eq : Δ.traceNorm = 2 * s := by nlinarith
    linarith

/-- Elementary inequality `√(1 - |⟨ψ|φ⟩|²) ≤ ‖ψ - φ‖` for unit vectors (`main.tex:874-875`). -/
theorem sqrt_one_sub_norm_inner_sq_le_norm_sub {ψ φ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    Real.sqrt (1 - ‖inner ℂ ψ φ‖ ^ 2) ≤ ‖ψ - φ‖ := by
  have hcs : ‖inner ℂ ψ φ‖ ≤ 1 := by
    have := norm_inner_le_norm (𝕜 := ℂ) ψ φ
    rwa [hψ, hφ, mul_one] at this
  have hre_le : RCLike.re (inner ℂ ψ φ) ≤ ‖inner ℂ ψ φ‖ :=
    RCLike.re_le_norm (inner ℂ ψ φ)
  have hnorm_sq : ‖ψ - φ‖ ^ 2 = 2 - 2 * RCLike.re (inner ℂ ψ φ) := by
    rw [norm_sub_sq (𝕜 := ℂ), hψ, hφ]
    ring
  have hsq : 1 - ‖inner ℂ ψ φ‖ ^ 2 ≤ ‖ψ - φ‖ ^ 2 := by
    have h1 : 1 - ‖inner ℂ ψ φ‖ ^ 2 = (1 - ‖inner ℂ ψ φ‖) * (1 + ‖inner ℂ ψ φ‖) := by ring
    have h2 : (1 - ‖inner ℂ ψ φ‖) * (1 + ‖inner ℂ ψ φ‖) ≤ 2 * (1 - ‖inner ℂ ψ φ‖) := by
      nlinarith [norm_nonneg (inner ℂ ψ φ)]
    linarith
  exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hsq⟩

/-- **Equation (1)** (`main.tex:874-875`):
`td(|ψ⟩, |φ⟩) ≤ ‖ψ - φ‖` for unit vectors `ψ, φ`. -/
theorem traceDistance_pureState_le_norm_sub [DecidableEq ι] {ψ φ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    Cslib.Quantum.traceDistance (Cslib.Quantum.pureState ψ) (Cslib.Quantum.pureState φ) ≤
      ‖ψ - φ‖ := by
  rw [traceDistance_pureState_eq hψ hφ]
  exact sqrt_one_sub_norm_inner_sq_le_norm_sub hψ hφ

/-- **Holevo–Helstrom single-outcome bound**: for any POVM `M : POVM A ι` and unit states `ψ, φ`,
`|M.prob ψ a - M.prob φ a| ≤ td(|ψ⟩, |φ⟩)`. -/
theorem povm_abs_prob_sub_le_traceDistance [DecidableEq ι] {A : Type*} [Fintype A] (M : POVM A ι)
    (a : A) {ψ φ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    |M.prob ψ a - M.prob φ a| ≤
      Cslib.Quantum.traceDistance (Cslib.Quantum.pureState ψ) (Cslib.Quantum.pureState φ) := by
  have h := M.abs_sum_densityProb_sub_le_traceDistance {a}
    (isDensityMatrix_pureState hψ) (isDensityMatrix_pureState hφ)
  simpa only [Finset.sum_singleton, POVM.densityProb_pureState] using h

/-- **Equation (2)** (`main.tex:934-935`): Holevo–Helstrom advantage bound for any
binary measurement `M : POVM Bool ι` distinguishing pure states `ψ, φ`. -/
theorem distinguishAdv_le_traceDistance [DecidableEq ι] (M : POVM Bool ι)
    {ψ φ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    |M.prob ψ true - M.prob φ true| ≤
      Cslib.Quantum.traceDistance (Cslib.Quantum.pureState ψ) (Cslib.Quantum.pureState φ) :=
  povm_abs_prob_sub_le_traceDistance M true hψ hφ

end PureTraceDistance

/-! ### Quantum query model and hybrid argument (Subsection 4.1, Claim 8, Claim 9) -/

section HybridArgument

/-- State space `ℂ^{{0,1}^n × W}` of a quantum query algorithm with query register `{0,1}^n`
and finite auxiliary workspace `W` (`main.tex:708-714`). -/
abbrev QueryState (n : ℕ) (W : Type*) : Type _ := EuclideanSpace ℂ (BitString n × W)

variable {n : ℕ} {W : Type*} [Fintype W]

omit [Fintype W] in
/-- Projection `Π_r = |r⟩⟨r| ⊗ I_W` onto query basis vector `|r⟩` (`main.tex:782-784`). -/
noncomputable def queryProj (r : BitString n) : QueryState n W →ₗ[ℂ] QueryState n W where
  toFun ψ := WithLp.toLp 2 fun p ↦ if p.1 = r then ψ.ofLp p else 0
  map_add' ψ φ := by ext p; simp only [PiLp.add_apply]; split_ifs <;> simp
  map_smul' c ψ := by
    ext p
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

omit [Fintype W] in
/-- Coordinate formula for `queryProj`. -/
theorem queryProj_apply (r : BitString n) (ψ : QueryState n W) (p : BitString n × W) :
    (queryProj r ψ).ofLp p = if p.1 = r then ψ.ofLp p else 0 := by
  rfl

/-- The squared norms of the orthogonal projections `Π_r ψ` sum to `‖ψ‖²`. -/
theorem sum_norm_sq_queryProj (ψ : QueryState n W) :
    ∑ r : BitString n, ‖queryProj r ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  have hterm (r : BitString n) :
      ‖queryProj r ψ‖ ^ 2 = ∑ w : W, ‖ψ.ofLp (r, w)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single r]
    · refine Finset.sum_congr rfl fun w _ ↦ ?_
      simp [queryProj_apply]
    · intro x _ hx
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      simp [queryProj_apply, hx]
    · simp
  rw [Finset.sum_congr rfl fun r _ ↦ hterm r, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]

/-- Predicate expressing that a unitary oracle `O` acts as the identity outside the query subspace
`Π_r`, i.e., `O (I - Π_r) = I - Π_r` (`main.tex:809`). -/
def IsPointOracle (r : BitString n) (O : QueryState n W →ₗᵢ[ℂ] QueryState n W) : Prop :=
  ∀ ψ : QueryState n W, O (ψ - queryProj r ψ) = ψ - queryProj r ψ

/-- Standard bit oracle `O_r ⊗ I_{W'}` (`|x, y, w⟩ ↦ |x, y ⊕ (x = r), w⟩`, `main.tex:704-714`). -/
noncomputable def searchBitOracle (n : ℕ) (W' : Type*) [Fintype W'] (r : BitString n) :
    QueryState n (Bool × W') →ₗᵢ[ℂ] QueryState n (Bool × W') where
  toFun ψ := WithLp.toLp 2 fun p ↦ ψ.ofLp (p.1, (p.2.1 ^^ decide (p.1 = r), p.2.2))
  map_add' _ _ := by ext p; rfl
  map_smul' _ _ := by ext p; rfl
  norm_map' ψ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, EuclideanSpace.norm_sq_eq]
    let e : (BitString n × Bool × W') ≃ (BitString n × Bool × W') :=
      { toFun := fun p ↦ (p.1, (p.2.1 ^^ decide (p.1 = r), p.2.2))
        invFun := fun p ↦ (p.1, (p.2.1 ^^ decide (p.1 = r), p.2.2))
        left_inv := fun ⟨x, b, w⟩ ↦ by simp
        right_inv := fun ⟨x, b, w⟩ ↦ by simp }
    exact Equiv.sum_comp e (fun p ↦ ‖ψ.ofLp p‖ ^ 2)

/-- `searchBitOracle` satisfies `IsPointOracle r`. -/
theorem isPointOracle_searchBitOracle (r : BitString n) :
    IsPointOracle r (searchBitOracle n W r) := by
  intro ψ
  ext ⟨x, b, w⟩
  change (ψ - queryProj r ψ).ofLp (x, (b ^^ decide (x = r), w)) = (ψ - queryProj r ψ).ofLp (x, b, w)
  by_cases hx : x = r
  · simp [hx, queryProj_apply]
  · simp [hx, queryProj_apply]

/-- Phase oracle `Z_r ⊗ I_W` (`|x, w⟩ ↦ (-1)^{x = r} |x, w⟩`). -/
noncomputable def searchPhaseOracle (n : ℕ) (W' : Type*) [Fintype W'] (r : BitString n) :
    QueryState n W' →ₗᵢ[ℂ] QueryState n W' where
  toFun ψ := WithLp.toLp 2 fun p ↦ (if p.1 = r then (-1 : ℂ) else 1) * ψ.ofLp p
  map_add' _ _ := by ext p; simp [mul_add]
  map_smul' _ _ := by
    ext p
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
  norm_map' ψ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [PiLp.toLp_apply, norm_mul]
    split_ifs <;> simp

/-- `searchPhaseOracle` satisfies `IsPointOracle r`. -/
theorem isPointOracle_searchPhaseOracle (r : BitString n) :
    IsPointOracle r (searchPhaseOracle n W r) := by
  intro ψ
  ext ⟨x, w⟩
  change (if x = r then (-1 : ℂ) else 1) * (ψ - queryProj r ψ).ofLp (x, w) =
    (ψ - queryProj r ψ).ofLp (x, w)
  by_cases hx : x = r
  · simp [hx, queryProj_apply]
  · simp [hx, queryProj_apply]

/-- Controlled phase oracle `|x, b, w⟩ ↦ (-1)^{b ∧ (x = r)} |x, b, w⟩`, matching
`Cslib.Quantum.phaseOracle (marked r)`. -/
noncomputable def searchCtrlPhaseOracle (n : ℕ) (W' : Type*) [Fintype W'] (r : BitString n) :
    QueryState n (Bool × W') →ₗᵢ[ℂ] QueryState n (Bool × W') where
  toFun ψ := WithLp.toLp 2 fun p ↦ (if p.2.1 && decide (p.1 = r) then (-1 : ℂ) else 1) * ψ.ofLp p
  map_add' _ _ := by ext p; simp [mul_add]
  map_smul' _ _ := by
    ext p
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
  norm_map' ψ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [PiLp.toLp_apply, norm_mul]
    split_ifs <;> simp

/-- `searchCtrlPhaseOracle` satisfies `IsPointOracle r`. -/
theorem isPointOracle_searchCtrlPhaseOracle (r : BitString n) :
    IsPointOracle r (searchCtrlPhaseOracle n W r) := by
  intro ψ
  ext ⟨x, b, w⟩
  change (if b && decide (x = r) then (-1 : ℂ) else 1) * (ψ - queryProj r ψ).ofLp (x, b, w) =
    (ψ - queryProj r ψ).ofLp (x, b, w)
  by_cases hx : x = r
  · simp [hx, queryProj_apply]
  · simp [hx, queryProj_apply]

/-- The state `|ψ_O^(j)⟩ = U_j O U_{j-1} ⋯ O U_0 ψ₀` after `j` queries to oracle `O`
(`main.tex:725, 768-775`). -/
noncomputable def runQuery (U : ℕ → QueryState n W →ₗᵢ[ℂ] QueryState n W)
    (O : QueryState n W →ₗᵢ[ℂ] QueryState n W) (ψ₀ : QueryState n W) : ℕ → QueryState n W
  | 0 => U 0 ψ₀
  | j + 1 => U (j + 1) (O (runQuery U O ψ₀ j))

/-- The null-oracle state `|φ^(j)⟩ = U_j I U_{j-1} ⋯ I U_0 ψ₀` (`main.tex:726`). -/
noncomputable def runId (U : ℕ → QueryState n W →ₗᵢ[ℂ] QueryState n W)
    (ψ₀ : QueryState n W) : ℕ → QueryState n W :=
  runQuery U LinearIsometry.id ψ₀

/-- Query execution preserves state norm. -/
theorem norm_runQuery (U : ℕ → QueryState n W →ₗᵢ[ℂ] QueryState n W)
    (O : QueryState n W →ₗᵢ[ℂ] QueryState n W) (ψ₀ : QueryState n W) (j : ℕ) :
    ‖runQuery U O ψ₀ j‖ = ‖ψ₀‖ := by
  induction j with
  | zero => exact (U 0).norm_map ψ₀
  | succ j ih => rw [runQuery, (U (j + 1)).norm_map, O.norm_map, ih]

/-- Null-oracle execution preserves state norm. -/
theorem norm_runId (U : ℕ → QueryState n W →ₗᵢ[ℂ] QueryState n W)
    (ψ₀ : QueryState n W) (j : ℕ) :
    ‖runId U ψ₀ j‖ = ‖ψ₀‖ :=
  norm_runQuery U LinearIsometry.id ψ₀ j

/-- Hybrid state distance `D_r^j = ‖|ψ_r^(j)⟩ - |φ^(j)⟩‖` (`main.tex:780`). -/
noncomputable def hybridDist (U : ℕ → QueryState n W →ₗᵢ[ℂ] QueryState n W)
    (O : QueryState n W →ₗᵢ[ℂ] QueryState n W) (ψ₀ : QueryState n W) (j : ℕ) : ℝ :=
  ‖runQuery U O ψ₀ j - runId U ψ₀ j‖

/-- Single-step oracle perturbation `E_r^j = ‖O_r |φ^(j)⟩ - |φ^(j)⟩‖` (`main.tex:780`). -/
noncomputable def oracleStepError (U : ℕ → QueryState n W →ₗᵢ[ℂ] QueryState n W)
    (O : QueryState n W →ₗᵢ[ℂ] QueryState n W) (ψ₀ : QueryState n W) (j : ℕ) : ℝ :=
  ‖O (runId U ψ₀ j) - runId U ψ₀ j‖

/-- **Claim 8 (Part 1)** (`main.tex:786`): `D_r^{j+1} ≤ D_r^j + E_r^j`. -/
theorem hybridDist_succ_le (U : ℕ → QueryState n W →ₗᵢ[ℂ] QueryState n W)
    (O : QueryState n W →ₗᵢ[ℂ] QueryState n W) (ψ₀ : QueryState n W) (j : ℕ) :
    hybridDist U O ψ₀ (j + 1) ≤ hybridDist U O ψ₀ j + oracleStepError U O ψ₀ j := by
  unfold hybridDist oracleStepError
  change ‖U (j + 1) (O (runQuery U O ψ₀ j)) - U (j + 1) (runId U ψ₀ j)‖ ≤ _
  rw [← map_sub, (U (j + 1)).norm_map]
  calc
    ‖O (runQuery U O ψ₀ j) - runId U ψ₀ j‖
        ≤ ‖O (runQuery U O ψ₀ j) - O (runId U ψ₀ j)‖ +
            ‖O (runId U ψ₀ j) - runId U ψ₀ j‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖runQuery U O ψ₀ j - runId U ψ₀ j‖ + ‖O (runId U ψ₀ j) - runId U ψ₀ j‖ := by
      rw [← map_sub, O.norm_map]

/-- **Claim 8 (Part 2)** (`main.tex:787`): if `O` acts as the identity outside
`Π_r`, then `E_r^j ≤ 2 ‖Π_r |φ^(j)⟩‖`. -/
theorem oracleStepError_le_two_norm_proj (U : ℕ → QueryState n W →ₗᵢ[ℂ] QueryState n W)
    {r : BitString n} {O : QueryState n W →ₗᵢ[ℂ] QueryState n W} (hO : IsPointOracle r O)
    (ψ₀ : QueryState n W) (j : ℕ) :
    oracleStepError U O ψ₀ j ≤ 2 * ‖queryProj r (runId U ψ₀ j)‖ := by
  unfold oracleStepError
  set φ := runId U ψ₀ j
  have hdecomp : O φ - φ = O (queryProj r φ) - queryProj r φ := by
    have h1 : φ = queryProj r φ + (φ - queryProj r φ) := (add_sub_cancel _ _).symm
    have h2 : O φ = O (queryProj r φ) + (φ - queryProj r φ) := by
      conv_lhs => rw [h1]
      rw [map_add, hO φ]
    rw [h2]
    abel
  rw [hdecomp]
  calc
    ‖O (queryProj r φ) - queryProj r φ‖
        ≤ ‖O (queryProj r φ)‖ + ‖queryProj r φ‖ := norm_sub_le _ _
    _ = 2 * ‖queryProj r φ‖ := by rw [O.norm_map]; ring

/-- Telescoping bound (`main.tex:825-826`): `D_r^k ≤ ∑_{j=0}^{k-1} E_r^j`. -/
theorem hybridDist_le_sum_oracleStepError (U : ℕ → QueryState n W →ₗᵢ[ℂ] QueryState n W)
    (O : QueryState n W →ₗᵢ[ℂ] QueryState n W) (ψ₀ : QueryState n W) (k : ℕ) :
    hybridDist U O ψ₀ k ≤ ∑ j ∈ Finset.range k, oracleStepError U O ψ₀ j := by
  induction k with
  | zero =>
    simp [hybridDist, runId, runQuery]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    exact (hybridDist_succ_le U O ψ₀ k).trans (by gcongr)

/-- **Claim 9** (`main.tex:830`): for any `k`-query algorithm with unit initial
state `‖ψ₀‖ = 1` and point-oracle family `O_r`, `∑_{r ∈ {0,1}^n} D_r^k ≤ 2 k √(2^n)`. -/
theorem sum_hybridDist_le (U : ℕ → QueryState n W →ₗᵢ[ℂ] QueryState n W)
    (O : BitString n → QueryState n W →ₗᵢ[ℂ] QueryState n W)
    (hO : ∀ r, IsPointOracle r (O r)) {ψ₀ : QueryState n W} (hψ₀ : ‖ψ₀‖ = 1) (k : ℕ) :
    ∑ r : BitString n, hybridDist U (O r) ψ₀ k ≤ 2 * (k : ℝ) * Real.sqrt (2 ^ n : ℝ) := by
  have hstep (j : ℕ) :
      ∑ r : BitString n, oracleStepError U (O r) ψ₀ j ≤ 2 * Real.sqrt (2 ^ n : ℝ) := by
    have hsum_nonneg : 0 ≤ ∑ r : BitString n, oracleStepError U (O r) ψ₀ j :=
      Finset.sum_nonneg fun r _ ↦ norm_nonneg _
    have hcs :
        (∑ r : BitString n, oracleStepError U (O r) ψ₀ j) ^ 2 ≤
          (2 ^ n : ℝ) * ∑ r : BitString n, oracleStepError U (O r) ψ₀ j ^ 2 := by
      simpa [BitString.card] using
        sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (BitString n)))
          (f := fun r ↦ oracleStepError U (O r) ψ₀ j)
    have hsq_bound : ∑ r : BitString n, oracleStepError U (O r) ψ₀ j ^ 2 ≤ 4 := by
      calc
        ∑ r : BitString n, oracleStepError U (O r) ψ₀ j ^ 2
            ≤ ∑ r : BitString n, (2 * ‖queryProj r (runId U ψ₀ j)‖) ^ 2 :=
              Finset.sum_le_sum fun r _ ↦
                pow_le_pow_left₀ (norm_nonneg _)
                  (oracleStepError_le_two_norm_proj U (hO r) ψ₀ j) 2
        _ = 4 * ∑ r : BitString n, ‖queryProj r (runId U ψ₀ j)‖ ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ ↦ by ring
        _ = 4 * ‖runId U ψ₀ j‖ ^ 2 := by rw [sum_norm_sq_queryProj]
        _ = 4 := by rw [norm_runId, hψ₀]; ring
    have hsq_le :
        (∑ r : BitString n, oracleStepError U (O r) ψ₀ j) ^ 2 ≤
          (2 * Real.sqrt (2 ^ n : ℝ)) ^ 2 := by
      have h2n : (0 : ℝ) ≤ 2 ^ n := by positivity
      rw [mul_pow, Real.sq_sqrt h2n]
      nlinarith
    exact (sq_le_sq₀ hsum_nonneg (by positivity)).mp hsq_le
  calc
    ∑ r : BitString n, hybridDist U (O r) ψ₀ k
        ≤ ∑ r : BitString n, ∑ j ∈ Finset.range k, oracleStepError U (O r) ψ₀ j :=
          Finset.sum_le_sum fun r _ ↦ hybridDist_le_sum_oracleStepError U (O r) ψ₀ k
    _ = ∑ j ∈ Finset.range k, ∑ r : BitString n, oracleStepError U (O r) ψ₀ j := Finset.sum_comm
    _ ≤ ∑ _j ∈ Finset.range k, (2 * Real.sqrt (2 ^ n : ℝ)) :=
          Finset.sum_le_sum fun j _ ↦ hstep j
    _ = 2 * (k : ℝ) * Real.sqrt (2 ^ n : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring

/-- **Lemma 6** (`main.tex:732-735`): for any `k`-query algorithm with unit
initial state `‖ψ₀‖ = 1` and point-oracle family `O_r`, there exists `r ∈ {0,1}^n` such that
`‖|ψ_r^(k)⟩ - |φ^(k)⟩‖ ≤ 2 k / √(2^n)`. -/
theorem exists_oracle_hybridDist_le (U : ℕ → QueryState n W →ₗᵢ[ℂ] QueryState n W)
    (O : BitString n → QueryState n W →ₗᵢ[ℂ] QueryState n W)
    (hO : ∀ r, IsPointOracle r (O r)) {ψ₀ : QueryState n W} (hψ₀ : ‖ψ₀‖ = 1) (k : ℕ) :
    ∃ r : BitString n,
      ‖runQuery U (O r) ψ₀ k - runId U ψ₀ k‖ ≤ 2 * (k : ℝ) / Real.sqrt (2 ^ n : ℝ) := by
  by_contra h
  push Not at h
  have hsum_gt :
      (2 ^ n : ℝ) * (2 * (k : ℝ) / Real.sqrt (2 ^ n : ℝ)) <
        ∑ r : BitString n, hybridDist U (O r) ψ₀ k := by
    have hne : (Finset.univ : Finset (BitString n)).Nonempty :=
      Finset.univ_nonempty
    calc
      (2 ^ n : ℝ) * (2 * (k : ℝ) / Real.sqrt (2 ^ n : ℝ))
          = ∑ _r : BitString n, (2 * (k : ℝ) / Real.sqrt (2 ^ n : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, BitString.card, nsmul_eq_mul]
            norm_cast
      _ < ∑ r : BitString n, hybridDist U (O r) ψ₀ k :=
            Finset.sum_lt_sum_of_nonempty hne fun r _ ↦ h r
  have hle := sum_hybridDist_le U O hO hψ₀ k
  have heq :
      (2 ^ n : ℝ) * (2 * (k : ℝ) / Real.sqrt (2 ^ n : ℝ)) =
        2 * (k : ℝ) * Real.sqrt (2 ^ n : ℝ) := by
    have hs : Real.sqrt (2 ^ n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hsq : Real.sqrt (2 ^ n : ℝ) ^ 2 = (2 ^ n : ℝ) := Real.sq_sqrt (by positivity)
    field_simp
    nlinarith
  linarith

/-! ### Stronger average-case lower bound and optimality (Subsection 4.2, Theorem 10) -/

/-- Average-case distinguishing advantage (`main.tex:900-901`) of a `k`-query algorithm with
final binary POVM `M`:
`Adv_A^{O, I} = |Pr_{r ← {0,1}^n}[A^{O_r} = 1] - Pr[A^I = 1]|`. -/
noncomputable def avgDistinguishAdv [DecidableEq W]
    (U : ℕ → QueryState n W →ₗᵢ[ℂ] QueryState n W)
    (O : BitString n → QueryState n W →ₗᵢ[ℂ] QueryState n W)
    (ψ₀ : QueryState n W) (k : ℕ) (M : POVM Bool (BitString n × W)) : ℝ :=
  |((2 ^ n : ℝ)⁻¹ * ∑ r : BitString n, M.prob (runQuery U (O r) ψ₀ k) true) -
    M.prob (runId U ψ₀ k) true|

/-- **Theorem 10** (`main.tex:898-956`): for every `k`-query quantum decision
algorithm with unit initial state `‖ψ₀‖ = 1`, point-oracle family `O_r`, and arbitrary binary
POVM `M`, the average-case distinguishing advantage against the identity oracle satisfies
`Adv_A^{O, I} ≤ 2 k / √(2^n)`. -/
theorem avgDistinguishAdv_le [DecidableEq W]
    (U : ℕ → QueryState n W →ₗᵢ[ℂ] QueryState n W)
    (O : BitString n → QueryState n W →ₗᵢ[ℂ] QueryState n W)
    (hO : ∀ r, IsPointOracle r (O r)) {ψ₀ : QueryState n W} (hψ₀ : ‖ψ₀‖ = 1)
    (k : ℕ) (M : POVM Bool (BitString n × W)) :
    avgDistinguishAdv U O ψ₀ k M ≤ 2 * (k : ℝ) / Real.sqrt (2 ^ n : ℝ) := by
  have hNpos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  set p : BitString n → ℝ := fun r ↦ M.prob (runQuery U (O r) ψ₀ k) true
  set q : ℝ := M.prob (runId U ψ₀ k) true
  have hrew :
      ((2 ^ n : ℝ)⁻¹ * ∑ r : BitString n, p r) - q =
        (2 ^ n : ℝ)⁻¹ * ∑ r : BitString n, (p r - q) := by
    have hconst : ∑ _r : BitString n, q = (2 ^ n : ℝ) * q := by
      rw [Finset.sum_const, Finset.card_univ, BitString.card, nsmul_eq_mul]
      norm_cast
    rw [Finset.sum_sub_distrib, hconst, mul_sub, ← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]
  have hterm (r : BitString n) : |p r - q| ≤ hybridDist U (O r) ψ₀ k := by
    have hψr : ‖runQuery U (O r) ψ₀ k‖ = 1 := by rw [norm_runQuery, hψ₀]
    have hφ : ‖runId U ψ₀ k‖ = 1 := by rw [norm_runId, hψ₀]
    calc
      |p r - q| ≤ Cslib.Quantum.traceDistance
            (Cslib.Quantum.pureState (runQuery U (O r) ψ₀ k))
            (Cslib.Quantum.pureState (runId U ψ₀ k)) :=
          distinguishAdv_le_traceDistance M hψr hφ
      _ ≤ ‖runQuery U (O r) ψ₀ k - runId U ψ₀ k‖ :=
          traceDistance_pureState_le_norm_sub hψr hφ
      _ = hybridDist U (O r) ψ₀ k := rfl
  have hsum_le := sum_hybridDist_le U O hO hψ₀ k
  calc
    avgDistinguishAdv U O ψ₀ k M
        = |(2 ^ n : ℝ)⁻¹ * ∑ r : BitString n, (p r - q)| := by rw [avgDistinguishAdv, hrew]
    _ = (2 ^ n : ℝ)⁻¹ * |∑ r : BitString n, (p r - q)| := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hNpos)]
    _ ≤ (2 ^ n : ℝ)⁻¹ * ∑ r : BitString n, |p r - q| := by
          gcongr
          exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (2 ^ n : ℝ)⁻¹ * ∑ r : BitString n, hybridDist U (O r) ψ₀ k := by
          gcongr with r
          exact hterm r
    _ ≤ (2 ^ n : ℝ)⁻¹ * (2 * (k : ℝ) * Real.sqrt (2 ^ n : ℝ)) := by gcongr
    _ = 2 * (k : ℝ) / Real.sqrt (2 ^ n : ℝ) := by
          have hs : Real.sqrt (2 ^ n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
          have hsq : Real.sqrt (2 ^ n : ℝ) ^ 2 = (2 ^ n : ℝ) := Real.sq_sqrt hNpos.le
          field_simp
          nlinarith

/-- Concrete specialization of Theorem 10 to the standard bit oracle
`O_r ⊗ I_{W'}`. -/
theorem avgDistinguishAdv_bitOracle_le [DecidableEq W]
    (U : ℕ → QueryState n (Bool × W) →ₗᵢ[ℂ] QueryState n (Bool × W))
    {ψ₀ : QueryState n (Bool × W)} (hψ₀ : ‖ψ₀‖ = 1)
    (k : ℕ) (M : POVM Bool (BitString n × (Bool × W))) :
    avgDistinguishAdv U (searchBitOracle n W) ψ₀ k M ≤ 2 * (k : ℝ) / Real.sqrt (2 ^ n : ℝ) :=
  avgDistinguishAdv_le U (searchBitOracle n W) (isPointOracle_searchBitOracle (W := W)) hψ₀ k M

/-- **Average-case search success bound** (`main.tex:903-904, 913-915`): for any `k`-query search
algorithm with arbitrary `{0,1}^n`-outcome POVM `M`, its average probability of finding a
uniformly random marked element `r` is at most `1 / 2^n + 2 k / √(2^n)`. -/
theorem avgSearchSuccessProb_le [DecidableEq W]
    (U : ℕ → QueryState n W →ₗᵢ[ℂ] QueryState n W)
    (O : BitString n → QueryState n W →ₗᵢ[ℂ] QueryState n W)
    (hO : ∀ r, IsPointOracle r (O r)) {ψ₀ : QueryState n W} (hψ₀ : ‖ψ₀‖ = 1)
    (k : ℕ) (M : POVM (BitString n) (BitString n × W)) :
    (2 ^ n : ℝ)⁻¹ * ∑ r : BitString n, M.prob (runQuery U (O r) ψ₀ k) r ≤
      (2 ^ n : ℝ)⁻¹ + 2 * (k : ℝ) / Real.sqrt (2 ^ n : ℝ) := by
  have hNpos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have hφ : ‖runId U ψ₀ k‖ = 1 := by rw [norm_runId, hψ₀]
  have hsum_q : ∑ r : BitString n, M.prob (runId U ψ₀ k) r = 1 := by
    rw [M.sum_prob, hφ, one_pow]
  have hterm (r : BitString n) :
      M.prob (runQuery U (O r) ψ₀ k) r - M.prob (runId U ψ₀ k) r ≤ hybridDist U (O r) ψ₀ k := by
    have hψr : ‖runQuery U (O r) ψ₀ k‖ = 1 := by rw [norm_runQuery, hψ₀]
    calc
      M.prob (runQuery U (O r) ψ₀ k) r - M.prob (runId U ψ₀ k) r
          ≤ |M.prob (runQuery U (O r) ψ₀ k) r - M.prob (runId U ψ₀ k) r| := le_abs_self _
      _ ≤ Cslib.Quantum.traceDistance
            (Cslib.Quantum.pureState (runQuery U (O r) ψ₀ k))
            (Cslib.Quantum.pureState (runId U ψ₀ k)) :=
          povm_abs_prob_sub_le_traceDistance M r hψr hφ
      _ ≤ ‖runQuery U (O r) ψ₀ k - runId U ψ₀ k‖ :=
          traceDistance_pureState_le_norm_sub hψr hφ
      _ = hybridDist U (O r) ψ₀ k := rfl
  have hsum_diff :
      ∑ r : BitString n, M.prob (runQuery U (O r) ψ₀ k) r ≤
        1 + 2 * (k : ℝ) * Real.sqrt (2 ^ n : ℝ) := by
    have h1 :
        ∑ r : BitString n, (M.prob (runQuery U (O r) ψ₀ k) r - M.prob (runId U ψ₀ k) r) ≤
          ∑ r : BitString n, hybridDist U (O r) ψ₀ k :=
      Finset.sum_le_sum fun r _ ↦ hterm r
    rw [Finset.sum_sub_distrib, hsum_q] at h1
    linarith [sum_hybridDist_le U O hO hψ₀ k]
  calc
    (2 ^ n : ℝ)⁻¹ * ∑ r : BitString n, M.prob (runQuery U (O r) ψ₀ k) r
        ≤ (2 ^ n : ℝ)⁻¹ * (1 + 2 * (k : ℝ) * Real.sqrt (2 ^ n : ℝ)) := by gcongr
    _ = (2 ^ n : ℝ)⁻¹ + 2 * (k : ℝ) / Real.sqrt (2 ^ n : ℝ) := by
          have hs : Real.sqrt (2 ^ n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
          have hsq : Real.sqrt (2 ^ n : ℝ) ^ 2 = (2 ^ n : ℝ) := Real.sq_sqrt hNpos.le
          field_simp
          nlinarith

/-- **Average-case query lower bound** (`main.tex:903-904`): finding a uniformly random marked
element with probability at least `c` requires at least `(c · 2^n - 1) / (2 √(2^n))` queries
(and at least `(c / 4) √(2^n)` queries whenever `2 ≤ c · 2^n`). -/
theorem avgSearch_queries_ge [DecidableEq W]
    (U : ℕ → QueryState n W →ₗᵢ[ℂ] QueryState n W)
    (O : BitString n → QueryState n W →ₗᵢ[ℂ] QueryState n W)
    (hO : ∀ r, IsPointOracle r (O r)) {ψ₀ : QueryState n W} (hψ₀ : ‖ψ₀‖ = 1)
    (k : ℕ) (M : POVM (BitString n) (BitString n × W)) {c : ℝ}
    (hsucc : c ≤ (2 ^ n : ℝ)⁻¹ * ∑ r : BitString n, M.prob (runQuery U (O r) ψ₀ k) r) :
    (c * (2 ^ n : ℝ) - 1) / (2 * Real.sqrt (2 ^ n : ℝ)) ≤ k := by
  have hNpos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have hspos : 0 < Real.sqrt (2 ^ n : ℝ) := Real.sqrt_pos.mpr hNpos
  have hsq : Real.sqrt (2 ^ n : ℝ) ^ 2 = (2 ^ n : ℝ) := Real.sq_sqrt hNpos.le
  have hub := avgSearchSuccessProb_le U O hO hψ₀ k M
  have hle : c - (2 ^ n : ℝ)⁻¹ ≤ 2 * (k : ℝ) / Real.sqrt (2 ^ n : ℝ) := by linarith
  rw [div_le_iff₀ (by positivity)]
  have hmul := (mul_le_mul_iff_right₀ hNpos).mpr hle
  have h1 : (c - (2 ^ n : ℝ)⁻¹) * (2 ^ n : ℝ) = c * (2 ^ n : ℝ) - 1 := by
    have hNne : (2 ^ n : ℝ) ≠ 0 := hNpos.ne'
    field_simp
  have h2 : 2 * (k : ℝ) / Real.sqrt (2 ^ n : ℝ) * (2 ^ n : ℝ) =
      (k : ℝ) * (2 * Real.sqrt (2 ^ n : ℝ)) := by
    have hs : Real.sqrt (2 ^ n : ℝ) ≠ 0 := hspos.ne'
    field_simp
    nlinarith
  linarith

/-- **Theorem 7** (`main.tex:749-761`): any `k`-query algorithm finding every
marked `r ∈ {0,1}^n` with probability at least a constant `c > 0` requires
`k ≥ (c · 2^n - 1) / (2 √(2^n))` queries, and hence `k ≥ (c / 4) √(2^n)` for `2 ≤ c · 2^n`. -/
theorem worstCaseSearch_queries_ge [DecidableEq W]
    (U : ℕ → QueryState n W →ₗᵢ[ℂ] QueryState n W)
    (O : BitString n → QueryState n W →ₗᵢ[ℂ] QueryState n W)
    (hO : ∀ r, IsPointOracle r (O r)) {ψ₀ : QueryState n W} (hψ₀ : ‖ψ₀‖ = 1)
    (k : ℕ) (M : POVM (BitString n) (BitString n × W)) {c : ℝ}
    (hsucc : ∀ r : BitString n, c ≤ M.prob (runQuery U (O r) ψ₀ k) r) :
    (c * (2 ^ n : ℝ) - 1) / (2 * Real.sqrt (2 ^ n : ℝ)) ≤ k ∧
      (2 ≤ c * (2 ^ n : ℝ) → (c / 4) * Real.sqrt (2 ^ n : ℝ) ≤ k) := by
  have havg : c ≤ (2 ^ n : ℝ)⁻¹ * ∑ r : BitString n, M.prob (runQuery U (O r) ψ₀ k) r := by
    have hsum : (2 ^ n : ℝ) * c ≤ ∑ r : BitString n, M.prob (runQuery U (O r) ψ₀ k) r := by
      calc
        (2 ^ n : ℝ) * c = ∑ _r : BitString n, c := by
          rw [Finset.sum_const, Finset.card_univ, BitString.card, nsmul_eq_mul]
          norm_cast
        _ ≤ ∑ r : BitString n, M.prob (runQuery U (O r) ψ₀ k) r :=
          Finset.sum_le_sum fun r _ ↦ hsucc r
    have hNpos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
    calc
      c = (2 ^ n : ℝ)⁻¹ * ((2 ^ n : ℝ) * c) := by
        rw [← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]
      _ ≤ (2 ^ n : ℝ)⁻¹ * ∑ r : BitString n, M.prob (runQuery U (O r) ψ₀ k) r := by gcongr
  have h1 := avgSearch_queries_ge U O hO hψ₀ k M havg
  refine ⟨h1, fun h2 ↦ ?_⟩
  have hspos : 0 < Real.sqrt (2 ^ n : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hsq : Real.sqrt (2 ^ n : ℝ) ^ 2 = (2 ^ n : ℝ) := Real.sq_sqrt (by positivity)
  have hfrac : (c / 4) * Real.sqrt (2 ^ n : ℝ) ≤
      (c * (2 ^ n : ℝ) - 1) / (2 * Real.sqrt (2 ^ n : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have hlhs : (c / 4) * Real.sqrt (2 ^ n : ℝ) * (2 * Real.sqrt (2 ^ n : ℝ)) =
        c * (2 ^ n : ℝ) / 2 := by
      calc
        (c / 4) * Real.sqrt (2 ^ n : ℝ) * (2 * Real.sqrt (2 ^ n : ℝ))
            = (c / 2) * Real.sqrt (2 ^ n : ℝ) ^ 2 := by ring
        _ = c * (2 ^ n : ℝ) / 2 := by rw [hsq]; ring
    linarith
  exact hfrac.trans h1

/-- 1:1 bridge to `Cslib.Quantum.card_sub_two_le` (BBBV lower bound on `Fin (2^n)`): finding every
marked item with probability `≥ 2 / 3` implies `2^n - 2 ≤ 144 k²`. -/
theorem standardLowerBound_cslib_bridge
    (U : ℕ → Cslib.Quantum.State (2 ^ n) W →ₗᵢ[ℂ] Cslib.Quantum.State (2 ^ n) W)
    {ψ₀ : Cslib.Quantum.State (2 ^ n) W} (hψ₀ : ‖ψ₀‖ = 1) (k : ℕ)
    (hsucc : ∀ z : Fin (2 ^ n),
      2 / 3 ≤ Cslib.Quantum.regProb (Cslib.Quantum.run U ψ₀ (Cslib.Quantum.marked z) k) z) :
    ((2 ^ n : ℕ) : ℝ) - 2 ≤ 144 * (k : ℝ) ^ 2 :=
  Cslib.Quantum.card_sub_two_le U hψ₀ k hsucc

/-- Joint non-vacuity witness for Section 4 (`n = 2`, `N = 4`, `k = 1`, standard bit oracle):
a concrete 1-query algorithm querying `0^2` on `searchBitOracle 2 Unit` and measuring the
response qubit via a non-constant projective `POVM` achieves strictly positive distinguishing
advantage `1 / 4` while obeying the `2 * 1 / √4 = 1` upper bound of `avgDistinguishAdv_le`. -/
theorem lowerBound_nonvacuity_witness :
    let U : ℕ → QueryState 2 (Bool × Unit) →ₗᵢ[ℂ] QueryState 2 (Bool × Unit) :=
      fun _ ↦ LinearIsometry.id
    let ψ₀ : QueryState 2 (Bool × Unit) := ket (fun _ ↦ false, (false, ()))
    let O_obs : Matrix (BitString 2 × (Bool × Unit)) (BitString 2 × (Bool × Unit)) ℂ :=
      Matrix.diagonal fun p ↦ if p.2.1 then (-1 : ℂ) else 1
    have hO_herm : O_obs.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
      congr 1; funext ⟨x, b, u⟩; cases b <;> simp
    have hO_sq : O_obs * O_obs = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; funext ⟨x, b, u⟩; cases b <;> simp
    let M : POVM Bool (BitString 2 × (Bool × Unit)) := POVM.ofObservable O_obs hO_herm hO_sq
    ‖ψ₀‖ = 1 ∧
      (∀ r : BitString 2, IsPointOracle r (searchBitOracle 2 Unit r)) ∧
      avgDistinguishAdv U (searchBitOracle 2 Unit) ψ₀ 1 M = 1 / 4 ∧
      avgDistinguishAdv U (searchBitOracle 2 Unit) ψ₀ 1 M ≤
        2 * (1 : ℝ) / Real.sqrt (2 ^ 2 : ℝ) := by
  intro U ψ₀ O_obs hO_herm hO_sq M
  have hnorm : ‖ψ₀‖ = 1 := norm_ket _
  let r₀ : BitString 2 := fun _ ↦ false
  have hprob_ket (x : BitString 2) (b : Bool) :
      M.prob (ket (x, (b, ()))) true = if b then 1 else 0 := by
    rw [POVM.prob, POVM.ofObservable_effect, Bool.cond_true]
    have hmul :
        (((2⁻¹ : ℂ) • (1 - O_obs)) *ᵥ (ket (x, (b, ()))).ofLp) =
          (if b then (1 : ℂ) else 0) • (ket (x, (b, ()))).ofLp := by
      ext p
      simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
        O_obs, Matrix.diagonal_apply, ket_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero]
      rw [Finset.sum_eq_single (x, (b, ()))]
      · by_cases hp : p = (x, (b, ()))
        · subst hp; cases b <;> norm_num
        · simp [hp]
      · intro q _ hq; simp [hq]
      · simp
    rw [hmul, dotProduct_smul, ← inner_eq_star_dot, inner_self_eq_norm_sq_to_K, norm_ket]
    cases b <;> norm_num
  have hrun_id : runId U ψ₀ 1 = ket (r₀, (false, ())) := rfl
  have hrun_r (r : BitString 2) :
      runQuery U (searchBitOracle 2 Unit r) ψ₀ 1 = ket (r₀, (decide (r₀ = r), ())) := by
    ext ⟨x, b, u⟩
    change (ket (r₀, (false, ()))).ofLp (x, (b ^^ decide (x = r), u)) =
      (ket (r₀, (decide (r₀ = r), ()))).ofLp (x, b, u)
    simp only [ket_apply, Prod.mk.injEq]
    by_cases hx : x = r₀
    · subst hx
      cases hr : decide (r₀ = r) <;> cases b <;> simp
    · simp [hx]
  have hq : M.prob (runId U ψ₀ 1) true = 0 := by rw [hrun_id, hprob_ket]; simp
  have hp (r : BitString 2) :
      M.prob (runQuery U (searchBitOracle 2 Unit r) ψ₀ 1) true = if r = r₀ then 1 else 0 := by
    rw [hrun_r, hprob_ket]
    by_cases hr : r = r₀
    · subst hr; simp
    · have hne : r₀ ≠ r := Ne.symm hr
      simp [hr, hne]
  have hadv : avgDistinguishAdv U (searchBitOracle 2 Unit) ψ₀ 1 M = 1 / 4 := by
    rw [avgDistinguishAdv, hq, sub_zero]
    simp_rw [hp]
    rw [Finset.sum_ite_eq' Finset.univ r₀]
    norm_num
  exact ⟨hnorm, isPointOracle_searchBitOracle (W := Unit), hadv,
    by simpa only [Nat.cast_one] using avgDistinguishAdv_bitOracle_le U hnorm 1 M⟩

end HybridArgument

end Papers.arxiv_1709_01236
