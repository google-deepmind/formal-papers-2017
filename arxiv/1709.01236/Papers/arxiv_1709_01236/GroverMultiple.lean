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

public import CslibFrontier.Computability.QueryComplexity.Quantum.Grover
public import CslibFrontier.Computability.QueryComplexity.Quantum.UnknownSearch
public import CslibFrontier.Foundations.Quantum.HadamardTransform
public import CslibFrontier.Foundations.Quantum.Bipartite
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Grover's Quantum Search with Multiple Marked Items

This module formalizes Section 2 (Algorithm 1) and Remark 3 (`main.tex:540-546`) of Fang Song,
*"Early days following Grover's quantum search algorithm"* (`arXiv:1709.01236v1`).

## Main definitions

* `Papers.arxiv_1709_01236.QubitState`: the `n`-qubit state space `ℂ^{{0,1}^n}`.
* `Papers.arxiv_1709_01236.markedSet`, `unmarkedSet`, `markedState`, `unmarkedState`:
  marked/unmarked partitions `A`, `B` and uniform superpositions `|A⟩`, `|B⟩`.
* `Papers.arxiv_1709_01236.hadamardN`, `uniformState`: `H^{⊗ n}` and `|h⟩ = H^{⊗ n}|0^n⟩`.
* `Papers.arxiv_1709_01236.bitOracle`, `phaseOracleZ`, `reflectionZero`, `diffusionOp`,
  `groverOp`: standard oracle `O_f`, phase oracle `Z_f = R_B`, reflection `Z_0`, diffusion
  `R_h = -H^{⊗ n} Z_0 H^{⊗ n}`, and Grover iterate `G = R_h R_B`.
* `Papers.arxiv_1709_01236.groverAngle`, `groverIter`, `groverSuccessProb`,
  `groverOptimalIters`: search angle `θ_a = arcsin(√(a / 2^n))`, `k`-step state `G^k|h⟩`,
  success probability `γ_k`, and optimal iteration count `⌊π / (4 θ_a)⌋`.

## Main results

* `bitOracle_phaseKickback`: phase kickback implementing `Z_f` from `O_f` via `|-⟩`.
* `diffusionOp_eq_two_proj_sub_id`: `R_h = 2|h⟩⟨h| - I` (inversion about the mean).
* `groverIter_eq_sin_cos`: `G^k|h⟩ = sin((2k+1) θ_a)|A⟩ + cos((2k+1) θ_a)|B⟩`.
* `groverSuccessProb_eq_sin_sq`: `γ_k = sin²((2k+1) θ_a)` (bridged to
  `Cslib.Quantum.sum_regProb_run_grover`).
* `groverIter_uniform_on_marked`: measuring `G^k|h⟩` yields every marked item with equal
  probability `γ_k / a` (Remark at `main.tex:540-546`).
* `literalGroverIters_counterexample`: refutes the literal floor choice `⌊(π/2 - θ_a)/(2 θ_a)⌋`
  at `n = 3, a = 1` (`γ_1 = 25/32 < 7/8 = 1 - 1/8`).
* `groverOptimalIters_success_ge`, `groverOptimalIters_le_pi_div_four_sqrt`: sharp repaired
  analysis with `k_opt = ⌊π / (4 θ_a)⌋` giving `γ_{k_opt} ≥ 1 - a / 2^n` and
  `k_opt ≤ (π / 4) √(2^n / a)`.
-/

public section

namespace Papers.arxiv_1709_01236

open Finset Real Cslib Cslib.BitString Cslib.Quantum

/-- The `n`-qubit quantum state space `ℂ^{{0,1}^n}` (dimension `N = 2^n`). -/
abbrev QubitState (n : ℕ) : Type := EuclideanSpace ℂ (BitString n)

/-- The all-zero `n`-bit string `0^n`. -/
@[expose] def zeroBitString (n : ℕ) : BitString n := fun _ ↦ false

/-- The set `A = {x ∈ {0,1}^n : f(x) = 1}` of marked items. -/
def markedSet {n : ℕ} (f : BooleanFunction n) : Finset (BitString n) :=
  univ.filter fun x ↦ f x = true

/-- The set `B = {x ∈ {0,1}^n : f(x) = 0}` of unmarked items. -/
def unmarkedSet {n : ℕ} (f : BooleanFunction n) : Finset (BitString n) :=
  univ.filter fun x ↦ f x = false

/-- The number `a = |A|` of marked items of `f`. -/
def markedCount {n : ℕ} (f : BooleanFunction n) : ℕ := (markedSet f).card

/-- Filter characterization of `markedSet`. -/
theorem markedSet_eq_filter {n : ℕ} (f : BooleanFunction n) :
    markedSet f = univ.filter fun x ↦ f x = true := by
  rfl

/-- Cardinality-of-filter characterization of `markedCount`. -/
theorem markedCount_eq_card_filter {n : ℕ} (f : BooleanFunction n) :
    markedCount f = (univ.filter fun x ↦ f x = true).card := by
  rfl

/-- Membership characterization for `markedSet`. -/
theorem mem_markedSet {n : ℕ} {f : BooleanFunction n} {x : BitString n} :
    x ∈ markedSet f ↔ f x = true := by
  simp [markedSet]

/-- Membership characterization for `unmarkedSet`. -/
theorem mem_unmarkedSet {n : ℕ} {f : BooleanFunction n} {x : BitString n} :
    x ∈ unmarkedSet f ↔ f x = false := by
  simp [unmarkedSet]

/-- The marked and unmarked counts sum to `2^n`. -/
theorem markedCount_add_unmarkedCount {n : ℕ} (f : BooleanFunction n) :
    markedCount f + (unmarkedSet f).card = 2 ^ n := by
  have hdisj : Disjoint (markedSet f) (unmarkedSet f) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    rw [mem_markedSet] at hx
    rw [mem_unmarkedSet] at hy
    rw [hx] at hy
    exact Bool.noConfusion hy
  have hunion : markedSet f ∪ unmarkedSet f = univ := by
    ext x
    simp only [mem_union, mem_markedSet, mem_unmarkedSet, mem_univ, iff_true]
    cases f x <;> simp
  have hcard : (markedSet f ∪ unmarkedSet f).card = (univ : Finset (BitString n)).card :=
    congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, BitString.card] at hcard
  exact hcard

/-- The number of marked items is at most `2^n`. -/
theorem markedCount_le_pow {n : ℕ} (f : BooleanFunction n) : markedCount f ≤ 2 ^ n := by
  linarith [markedCount_add_unmarkedCount f]

/-- The number of unmarked items equals `2^n - a`. -/
theorem unmarkedSet_card {n : ℕ} (f : BooleanFunction n) :
    (unmarkedSet f).card = 2 ^ n - markedCount f := by
  have h := markedCount_add_unmarkedCount f
  omega

/-- The uniform superposition `|A⟩ = a^{-1/2} ∑_{x ∈ A} |x⟩` over marked items. -/
noncomputable def markedState {n : ℕ} (f : BooleanFunction n) : QubitState n :=
  WithLp.toLp 2 fun x ↦ if f x = true then (((Real.sqrt (markedCount f))⁻¹ : ℝ) : ℂ) else 0

/-- The uniform superposition `|B⟩ = b^{-1/2} ∑_{x ∈ B} |x⟩` over unmarked items. -/
noncomputable def unmarkedState {n : ℕ} (f : BooleanFunction n) : QubitState n :=
  WithLp.toLp 2 fun x ↦
    if f x = false then (((Real.sqrt (2 ^ n - markedCount f : ℕ))⁻¹ : ℝ) : ℂ) else 0

/-- Coordinate formula for `markedState`. -/
theorem markedState_apply {n : ℕ} (f : BooleanFunction n) (x : BitString n) :
    (markedState f).ofLp x =
      if f x = true then (((Real.sqrt (markedCount f))⁻¹ : ℝ) : ℂ) else 0 := by
  rfl

/-- Coordinate formula for `unmarkedState`. -/
theorem unmarkedState_apply {n : ℕ} (f : BooleanFunction n) (x : BitString n) :
    (unmarkedState f).ofLp x =
      if f x = false then (((Real.sqrt (2 ^ n - markedCount f : ℕ))⁻¹ : ℝ) : ℂ) else 0 := by
  rfl

/-- `|A⟩` has unit norm whenever `a > 0`. -/
theorem norm_markedState {n : ℕ} {f : BooleanFunction n} (ha : 0 < markedCount f) :
    ‖markedState f‖ = 1 := by
  have hsq : ‖markedState f‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum :
        ∑ x : BitString n, ‖(markedState f).ofLp x‖ ^ 2 =
          ∑ _x ∈ markedSet f, ((Real.sqrt (markedCount f))⁻¹) ^ 2 := by
      rw [markedSet, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [markedState_apply]
      split_ifs <;> simp
    rw [hsum, Finset.sum_const, nsmul_eq_mul, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    change (markedCount f : ℝ) * (markedCount f : ℝ)⁻¹ = 1
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr ha.ne')
  nlinarith [norm_nonneg (markedState f)]

/-- `|B⟩` has unit norm whenever `a < 2^n`. -/
theorem norm_unmarkedState {n : ℕ} {f : BooleanFunction n} (hb : markedCount f < 2 ^ n) :
    ‖unmarkedState f‖ = 1 := by
  have hsq : ‖unmarkedState f‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum :
        ∑ x : BitString n, ‖(unmarkedState f).ofLp x‖ ^ 2 =
          ∑ _x ∈ unmarkedSet f, ((Real.sqrt (2 ^ n - markedCount f : ℕ))⁻¹) ^ 2 := by
      rw [unmarkedSet, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [unmarkedState_apply]
      split_ifs <;> simp
    rw [hsum, Finset.sum_const, unmarkedSet_card, nsmul_eq_mul, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg _)]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))
  nlinarith [norm_nonneg (unmarkedState f)]

/-- `|A⟩` and `|B⟩` are orthogonal. -/
theorem inner_markedState_unmarkedState {n : ℕ} (f : BooleanFunction n) :
    inner ℂ (markedState f) (unmarkedState f) = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  simp only [Pi.star_apply, markedState_apply, unmarkedState_apply]
  cases f x <;> simp

/-- The `n`-qubit Hadamard transform `H^{⊗ n}` instantiated from
`Cslib.Quantum.hadamardTransform`. -/
noncomputable def hadamardN (n : ℕ) : QubitState n →ₗᵢ[ℂ] QubitState n :=
  Cslib.Quantum.hadamardTransform (Equiv.prodUnique (BitString n) Unit).symm

/-- Explicit amplitude formula for `H^{⊗ n} ψ`. -/
theorem hadamardN_apply {n : ℕ} (ψ : QubitState n) (x : BitString n) :
    (hadamardN n ψ).ofLp x =
      (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) *
        ∑ a : BitString n, ((signVal (a ⬝ᵥ x) : ℝ) : ℂ) * ψ.ofLp a := by
  simp [hadamardN, Cslib.Quantum.hadamardTransform_apply]

/-- `H^{⊗ n}` is an involution: `H^{⊗ n} (H^{⊗ n} ψ) = ψ`. -/
theorem hadamardN_involutive {n : ℕ} (ψ : QubitState n) :
    hadamardN n (hadamardN n ψ) = ψ := by
  ext x
  rw [hadamardN_apply]
  simp_rw [hadamardN_apply]
  have hsq :
      (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) =
        ((2 ^ n : ℝ) : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity), Complex.ofReal_inv]
  have hrearrange :
      (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) *
          ∑ a : BitString n,
            ((signVal (a ⬝ᵥ x) : ℝ) : ℂ) *
              ((((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) *
                ∑ b : BitString n, ((signVal (b ⬝ᵥ a) : ℝ) : ℂ) * ψ.ofLp b) =
        ((2 ^ n : ℝ) : ℂ)⁻¹ *
          ∑ b : BitString n,
            (∑ a : BitString n, ((signVal (a ⬝ᵥ (x + b)) : ℝ) : ℂ)) * ψ.ofLp b := by
    rw [Finset.mul_sum]
    trans ∑ a : BitString n, ∑ b : BitString n,
        ((2 ^ n : ℝ) : ℂ)⁻¹ * (((signVal (a ⬝ᵥ (x + b)) : ℝ) : ℂ) * ψ.ofLp b)
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hdot : a ⬝ᵥ (x + b) = ((a ⬝ᵥ x) ^^ (b ⬝ᵥ a)) := by
        rw [dotProduct_add, dotProduct_comm b a]
        rfl
      rw [hdot, signVal_xor, Complex.ofReal_mul]
      linear_combination
        ((signVal (a ⬝ᵥ x) : ℝ) : ℂ) * ((signVal (b ⬝ᵥ a) : ℝ) : ℂ) * ψ.ofLp b * hsq
    · rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← Finset.mul_sum, Finset.sum_mul]
  rw [hrearrange]
  have horth : ∀ b : BitString n,
      (∑ a : BitString n, ((signVal (a ⬝ᵥ (x + b)) : ℝ) : ℂ)) =
        if b = x then ((2 ^ n : ℝ) : ℂ) else 0 := by
    intro b
    by_cases hbx : b = x
    · subst hbx
      have hzero : b + b = 0 := BitString.add_self b
      have hdot0 : ∀ a : BitString n, a ⬝ᵥ (b + b) = false := fun a ↦ by
        rw [hzero]
        exact dotProduct_zero a
      simp only [hdot0, signVal_false, Complex.ofReal_one, Finset.sum_const, Finset.card_univ,
        BitString.card, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat, ↓reduceIte]
      norm_cast
    · rw [ite_eq_right hbx]
      have hne : x + b ≠ 0 := by
        intro h
        apply hbx
        have := congrArg (x + ·) h
        simpa [BitString.add_cancel_left] using this
      obtain ⟨i, hi⟩ : ∃ i : Fin n, (x + b) i = true := by
        by_contra hall
        push Not at hall
        apply hne
        funext i
        cases h : (x + b) i
        · rfl
        · exact absurd h (hall i)
      let e : BitString n ≃ BitString n := Equiv.addLeft (Pi.single i true)
      have hflip : ∀ a : BitString n,
          ((signVal ((e a) ⬝ᵥ (x + b)) : ℝ) : ℂ) = -((signVal (a ⬝ᵥ (x + b)) : ℝ) : ℂ) := by
        intro a
        have hsingle : Pi.single i true ⬝ᵥ (x + b) = true := by
          rw [dotProduct, Finset.sum_eq_single i]
          · rw [Pi.single_eq_same]
            change true && (x + b) i = true
            simp [hi]
          · intro j _ hj
            simp [hj]
          · simp
        have hd : (e a) ⬝ᵥ (x + b) = (true ^^ (a ⬝ᵥ (x + b))) := by
          change (Pi.single i true + a) ⬝ᵥ (x + b) = _
          rw [add_dotProduct, hsingle]
          rfl
        rw [hd, signVal_xor, signVal_true, neg_one_mul, Complex.ofReal_neg]
      have hsum_neg :
          (∑ a : BitString n, ((signVal (a ⬝ᵥ (x + b)) : ℝ) : ℂ)) =
            -(∑ a : BitString n, ((signVal (a ⬝ᵥ (x + b)) : ℝ) : ℂ)) := by
        calc
          ∑ a : BitString n, ((signVal (a ⬝ᵥ (x + b)) : ℝ) : ℂ)
              = ∑ a : BitString n, ((signVal ((e a) ⬝ᵥ (x + b)) : ℝ) : ℂ) :=
                (Equiv.sum_comp e _).symm
          _ = ∑ a : BitString n, -((signVal (a ⬝ᵥ (x + b)) : ℝ) : ℂ) :=
                Finset.sum_congr rfl fun a _ ↦ hflip a
          _ = -(∑ a : BitString n, ((signVal (a ⬝ᵥ (x + b)) : ℝ) : ℂ)) := by
                rw [Finset.sum_neg_distrib]
      have htwo : (2 : ℂ) * ∑ a : BitString n, ((signVal (a ⬝ᵥ (x + b)) : ℝ) : ℂ) = 0 := by
        linear_combination hsum_neg
      exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero
  simp only [horth, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (by positivity)), one_mul]

/-- The `n`-qubit Hadamard transform as a unitary linear isometry equivalence. -/
noncomputable def hadamardNEquiv (n : ℕ) : QubitState n ≃ₗᵢ[ℂ] QubitState n :=
  LinearIsometryEquiv.ofLinearIsometry (hadamardN n) (hadamardN n).toLinearMap
    (LinearMap.ext hadamardN_involutive) (LinearMap.ext hadamardN_involutive)

/-- `hadamardNEquiv` acts identically to `hadamardN`. -/
theorem hadamardNEquiv_apply {n : ℕ} (ψ : QubitState n) :
    hadamardNEquiv n ψ = hadamardN n ψ := by
  rfl

/-- `hadamardNEquiv` is its own inverse. -/
theorem hadamardNEquiv_symm_eq (n : ℕ) : (hadamardNEquiv n).symm = hadamardNEquiv n := by
  ext ψ
  rfl

/-- The uniform superposition `|h⟩ = H^{⊗ n}|0^n⟩ = 2^{-n/2} ∑_{x ∈ {0,1}^n} |x⟩`. -/
noncomputable def uniformState (n : ℕ) : QubitState n :=
  hadamardN n (ket (zeroBitString n))

/-- `|h⟩` equals `hadamardNEquiv n |0^n⟩`. -/
theorem uniformState_eq_hadamardNEquiv_ket (n : ℕ) :
    uniformState n = hadamardNEquiv n (ket (zeroBitString n)) := by
  rfl

/-- Every coordinate of `|h⟩` equals `2^{-n/2}`. -/
theorem uniformState_apply (n : ℕ) (x : BitString n) :
    (uniformState n).ofLp x = (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) := by
  rw [uniformState, hadamardN_apply]
  simp only [ket_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (zeroBitString n) (fun a _ ha ↦ ite_eq_right ha) (by simp)]
  have hdot : zeroBitString n ⬝ᵥ x = false := by
    change (0 : BitString n) ⬝ᵥ x = 0
    exact zero_dotProduct x
  simp [hdot]

/-- `|h⟩` is a unit vector. -/
theorem norm_uniformState (n : ℕ) : ‖uniformState n‖ = 1 := by
  rw [uniformState, (hadamardN n).norm_map, norm_ket]

/-- The single-qubit minus state `|-⟩ = 2^{-1/2} (|0⟩ - |1⟩)`. -/
noncomputable def minusState : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 fun b ↦ (((Real.sqrt 2)⁻¹ * signVal b : ℝ) : ℂ)

/-- `|-⟩` is a unit vector. -/
theorem norm_minusState : ‖minusState‖ = 1 := by
  have hsq : ‖minusState‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
    simp only [minusState, PiLp.toLp_apply, signVal_true, signVal_false, mul_neg, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_neg, sq_abs, inv_pow,
      Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    ring
  nlinarith [norm_nonneg minusState]

/-- The standard bit oracle `O_f |x, y⟩ = |x, y ⊕ f(x)⟩` (`main.tex:297`). -/
noncomputable def bitOracle {n : ℕ} (f : BooleanFunction n) :
    EuclideanSpace ℂ (BitString n × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (BitString n × Bool) :=
  LinearIsometryEquiv.ofLinearIsometry
    { toFun := fun ψ ↦ WithLp.toLp 2 fun p ↦ ψ.ofLp (p.1, p.2 ^^ f p.1)
      map_add' := fun _ _ ↦ by ext p; rfl
      map_smul' := fun _ _ ↦ by ext p; rfl
      norm_map' := fun ψ ↦ by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        simp only [LinearMap.coe_mk, AddHom.coe_mk, EuclideanSpace.norm_sq_eq]
        let e : BitString n × Bool ≃ BitString n × Bool :=
          { toFun := fun p ↦ (p.1, p.2 ^^ f p.1)
            invFun := fun p ↦ (p.1, p.2 ^^ f p.1)
            left_inv := fun ⟨x, y⟩ ↦ by simp
            right_inv := fun ⟨x, y⟩ ↦ by simp }
        exact Equiv.sum_comp e (fun p ↦ ‖ψ.ofLp p‖ ^ 2) }
    { toFun := fun ψ ↦ WithLp.toLp 2 fun p ↦ ψ.ofLp (p.1, p.2 ^^ f p.1)
      map_add' := fun _ _ ↦ by ext p; rfl
      map_smul' := fun _ _ ↦ by ext p; rfl }
    (LinearMap.ext fun ψ ↦ by ext ⟨x, y⟩; simp)
    (LinearMap.ext fun ψ ↦ by ext ⟨x, y⟩; simp)

/-- Coordinate action of `bitOracle`. -/
theorem bitOracle_apply {n : ℕ} (f : BooleanFunction n)
    (ψ : EuclideanSpace ℂ (BitString n × Bool)) (p : BitString n × Bool) :
    (bitOracle f ψ).ofLp p = ψ.ofLp (p.1, p.2 ^^ f p.1) := by
  rfl

/-- The phase oracle `Z_f |x⟩ = (-1)^{f(x)} |x⟩` (`main.tex:330`). -/
noncomputable def phaseOracleZ {n : ℕ} (f : BooleanFunction n) :
    QubitState n ≃ₗᵢ[ℂ] QubitState n :=
  LinearIsometryEquiv.ofLinearIsometry
    { toFun := fun ψ ↦ WithLp.toLp 2 fun x ↦ ((signVal (f x) : ℝ) : ℂ) * ψ.ofLp x
      map_add' := fun _ _ ↦ by ext x; simp [mul_add]
      map_smul' := fun _ _ ↦ by
        ext x
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring
      norm_map' := fun ψ ↦ by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        simp only [LinearMap.coe_mk, AddHom.coe_mk, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [PiLp.toLp_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_signVal, one_mul] }
    { toFun := fun ψ ↦ WithLp.toLp 2 fun x ↦ ((signVal (f x) : ℝ) : ℂ) * ψ.ofLp x
      map_add' := fun _ _ ↦ by ext x; simp [mul_add]
      map_smul' := fun _ _ ↦ by
        ext x
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
    (LinearMap.ext fun ψ ↦ by
      ext x
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk,
        PiLp.toLp_apply]
      rw [← mul_assoc, ← Complex.ofReal_mul, signVal_mul_self, Complex.ofReal_one, one_mul])
    (LinearMap.ext fun ψ ↦ by
      ext x
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk,
        PiLp.toLp_apply]
      rw [← mul_assoc, ← Complex.ofReal_mul, signVal_mul_self, Complex.ofReal_one, one_mul])

/-- Coordinate action of `phaseOracleZ`. -/
theorem phaseOracleZ_apply {n : ℕ} (f : BooleanFunction n) (ψ : QubitState n) (x : BitString n) :
    (phaseOracleZ f ψ).ofLp x = ((signVal (f x) : ℝ) : ℂ) * ψ.ofLp x := by
  rfl

/-- **Phase kickback** (`main.tex:332-336`): applying the standard bit oracle `O_f` to `|ψ⟩ ⊗ |-⟩`
implements the phase oracle `Z_f` on the first register, leaving `|-⟩` unchanged. -/
theorem bitOracle_phaseKickback {n : ℕ} (f : BooleanFunction n) (ψ : QubitState n) :
    bitOracle f (prodState ψ minusState) = prodState (phaseOracleZ f ψ) minusState := by
  ext ⟨x, y⟩
  simp only [bitOracle_apply, prodState_apply, phaseOracleZ_apply, minusState, signVal_xor,
    Complex.ofReal_mul]
  ring

/-- The reflection `Z_0` flipping the sign of `|0^n⟩` and fixing all other basis states
(`main.tex:325-329`). -/
noncomputable def reflectionZero (n : ℕ) : QubitState n ≃ₗᵢ[ℂ] QubitState n :=
  phaseOracleZ fun x ↦ decide (x = zeroBitString n)

/-- Coordinate action of `reflectionZero`. -/
theorem reflectionZero_apply {n : ℕ} (ψ : QubitState n) (x : BitString n) :
    (reflectionZero n ψ).ofLp x = if x = zeroBitString n then -ψ.ofLp x else ψ.ofLp x := by
  rw [reflectionZero, phaseOracleZ_apply]
  by_cases hx : x = zeroBitString n <;> simp [hx]

/-- Algebraic form `-Z_0 = 2|0^n⟩⟨0^n| - I`. -/
theorem neg_reflectionZero_eq {n : ℕ} (ψ : QubitState n) :
    -(reflectionZero n ψ) =
      (2 : ℂ) • (inner ℂ (ket (zeroBitString n)) ψ • ket (zeroBitString n)) - ψ := by
  ext x
  have hinner : inner ℂ (ket (zeroBitString n)) ψ = ψ.ofLp (zeroBitString n) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    rw [Finset.sum_eq_single (zeroBitString n)]
    · simp
    · intro b _ hb
      simp [ket_apply, hb]
    · simp
  simp only [PiLp.neg_apply, reflectionZero_apply, PiLp.sub_apply, PiLp.smul_apply, hinner,
    ket_apply, smul_eq_mul]
  split_ifs with hx
  · subst hx; ring
  · ring

/-- The Grover diffusion operator `R_h = -H^{⊗ n} Z_0 H^{⊗ n}` (`main.tex:321, 348`). -/
noncomputable def diffusionOp (n : ℕ) : QubitState n ≃ₗᵢ[ℂ] QubitState n :=
  ((hadamardNEquiv n).trans (reflectionZero n)).trans
    ((hadamardNEquiv n).trans (LinearIsometryEquiv.neg ℂ))

/-- Explicit action `R_h ψ = -(H^{⊗ n} (Z_0 (H^{⊗ n} ψ)))`. -/
theorem diffusionOp_apply {n : ℕ} (ψ : QubitState n) :
    diffusionOp n ψ = -(hadamardN n (reflectionZero n (hadamardN n ψ))) := by
  rfl

/-- **Inversion about the mean** (`main.tex:348`): `R_h = -H^{⊗ n} Z_0 H^{⊗ n} = 2|h⟩⟨h| - I`. -/
theorem diffusionOp_eq_two_proj_sub_id {n : ℕ} (ψ : QubitState n) :
    diffusionOp n ψ = (2 : ℂ) • (inner ℂ (uniformState n) ψ • uniformState n) - ψ := by
  have hneg :
      -(hadamardN n (reflectionZero n (hadamardN n ψ))) =
        hadamardN n (-(reflectionZero n (hadamardN n ψ))) := by
    rw [map_neg]
  rw [diffusionOp_apply, hneg, neg_reflectionZero_eq, map_sub, map_smul, map_smul,
    hadamardN_involutive]
  have hinner : inner ℂ (ket (zeroBitString n)) (hadamardN n ψ) = inner ℂ (uniformState n) ψ := by
    rw [uniformState, ← (hadamardN n).inner_map_map (ket (zeroBitString n)) (hadamardN n ψ),
      hadamardN_involutive]
  rw [hinner, uniformState]

/-- The Grover iteration operator `G = R_h Z_f = (-H^{⊗ n} Z_0 H^{⊗ n}) Z_f` (`main.tex:357`). -/
noncomputable def groverOp {n : ℕ} (f : BooleanFunction n) : QubitState n ≃ₗᵢ[ℂ] QubitState n :=
  (phaseOracleZ f).trans (diffusionOp n)

/-- Action of `groverOp`: `G ψ = R_h (Z_f ψ)`. -/
theorem groverOp_apply {n : ℕ} (f : BooleanFunction n) (ψ : QubitState n) :
    groverOp f ψ = diffusionOp n (phaseOracleZ f ψ) := by
  rfl

/-- The state `G^k |h⟩` after `k` Grover iterations (`main.tex:395`). -/
noncomputable def groverIter {n : ℕ} (f : BooleanFunction n) (k : ℕ) : QubitState n :=
  ((groverOp f) ^ k) (uniformState n)

/-- Zero iterations leave the initial uniform superposition unchanged. -/
theorem groverIter_zero {n : ℕ} (f : BooleanFunction n) :
    groverIter f 0 = uniformState n := by
  rfl

/-- Inductive step `G^{k+1}|h⟩ = G (G^k|h⟩)`. -/
theorem groverIter_succ {n : ℕ} (f : BooleanFunction n) (k : ℕ) :
    groverIter f (k + 1) = groverOp f (groverIter f k) := by
  rw [groverIter, pow_succ']
  rfl

/-- The Grover search angle `θ_a = arcsin(√(a / 2^n))`, reusing `Cslib.Quantum.searchAngle`. -/
noncomputable def groverAngle {n : ℕ} (f : BooleanFunction n) : ℝ :=
  Cslib.Quantum.searchAngle (2 ^ n) (markedCount f)

/-- Explicit `arcsin` characterization of `groverAngle`. -/
theorem groverAngle_eq_arcsin {n : ℕ} (f : BooleanFunction n) :
    groverAngle f = Real.arcsin (Real.sqrt ((markedCount f : ℝ) / 2 ^ n)) := by
  rw [groverAngle, Cslib.Quantum.searchAngle]
  norm_cast

/-- `sin θ_a = √(a / 2^n)`. -/
theorem sin_groverAngle {n : ℕ} (f : BooleanFunction n) :
    Real.sin (groverAngle f) = Real.sqrt ((markedCount f : ℝ) / 2 ^ n) := by
  simpa [groverAngle] using Cslib.Quantum.sin_searchAngle (markedCount_le_pow f)

/-- `cos θ_a = √(1 - a / 2^n)`. -/
theorem cos_groverAngle {n : ℕ} (f : BooleanFunction n) :
    Real.cos (groverAngle f) = Real.sqrt (1 - (markedCount f : ℝ) / 2 ^ n) := by
  simpa [groverAngle] using Cslib.Quantum.cos_searchAngle (N := 2 ^ n) (markedCount f)

/-- `sin² θ_a = a / 2^n`. -/
theorem sin_sq_groverAngle {n : ℕ} (f : BooleanFunction n) :
    Real.sin (groverAngle f) ^ 2 = (markedCount f : ℝ) / 2 ^ n := by
  rw [sin_groverAngle, Real.sq_sqrt (by positivity)]

/-- `cos² θ_a = 1 - a / 2^n`. -/
theorem cos_sq_groverAngle {n : ℕ} (f : BooleanFunction n) :
    Real.cos (groverAngle f) ^ 2 = 1 - (markedCount f : ℝ) / 2 ^ n := by
  have hle : (markedCount f : ℝ) / 2 ^ n ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast markedCount_le_pow f
  rw [cos_groverAngle, Real.sq_sqrt (by linarith)]

/-- `θ_a ∈ (0, π / 2]` whenever `a > 0`. -/
theorem groverAngle_pos {n : ℕ} {f : BooleanFunction n} (ha : 0 < markedCount f) :
    0 < groverAngle f := by
  rw [groverAngle, Cslib.Quantum.searchAngle]
  exact Real.arcsin_pos.mpr (Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr ha) (by positivity)))

/-- `θ_a ≤ π / 2`. -/
theorem groverAngle_le_pi_div_two {n : ℕ} (f : BooleanFunction n) :
    groverAngle f ≤ Real.pi / 2 :=
  Real.arcsin_le_pi_div_two _

/-- `sin(2 θ_a) > 0` whenever `0 < a < 2^n`. -/
theorem sin_two_mul_groverAngle_pos {n : ℕ} {f : BooleanFunction n}
    (ha : 0 < markedCount f) (hb : markedCount f < 2 ^ n) :
    0 < Real.sin (2 * groverAngle f) := by
  rw [Real.sin_two_mul, sin_groverAngle, cos_groverAngle]
  have h1 : 0 < (markedCount f : ℝ) / 2 ^ n := div_pos (Nat.cast_pos.mpr ha) (by positivity)
  have h2 : 0 < 1 - (markedCount f : ℝ) / 2 ^ n := by
    have hlt : (markedCount f : ℝ) < 2 ^ n := by exact_mod_cast hb
    rw [sub_pos, div_lt_one (by positivity)]
    exact hlt
  positivity

/-- Decomposition `|h⟩ = sin θ_a |A⟩ + cos θ_a |B⟩` (`main.tex:394`). -/
theorem uniformState_eq_sin_cos {n : ℕ} {f : BooleanFunction n}
    (ha : 0 < markedCount f) (hb : markedCount f < 2 ^ n) :
    uniformState n =
      (Real.sin (groverAngle f) : ℂ) • markedState f +
        (Real.cos (groverAngle f) : ℂ) • unmarkedState f := by
  have hN : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have ha' : (0 : ℝ) < markedCount f := Nat.cast_pos.mpr ha
  have hb' : (0 : ℝ) < (2 ^ n - markedCount f : ℕ) := Nat.cast_pos.mpr (by omega)
  have hsin : Real.sin (groverAngle f) * (Real.sqrt (markedCount f))⁻¹ =
      (Real.sqrt (2 ^ n : ℝ))⁻¹ := by
    rw [sin_groverAngle, Real.sqrt_div' _ hN.le, div_eq_mul_inv, mul_comm, ← mul_assoc,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr ha').ne', one_mul]
  have hcos : Real.cos (groverAngle f) * (Real.sqrt (2 ^ n - markedCount f : ℕ))⁻¹ =
      (Real.sqrt (2 ^ n : ℝ))⁻¹ := by
    have hsub : (1 : ℝ) - (markedCount f : ℝ) / 2 ^ n =
        ((2 ^ n - markedCount f : ℕ) : ℝ) / 2 ^ n := by
      rw [Nat.cast_sub (markedCount_le_pow f), Nat.cast_pow, Nat.cast_ofNat]
      field_simp
    rw [cos_groverAngle, hsub, Real.sqrt_div' _ hN.le, div_eq_mul_inv, mul_comm, ← mul_assoc,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr hb').ne', one_mul]
  ext x
  simp only [uniformState_apply, PiLp.add_apply, PiLp.smul_apply, markedState_apply,
    unmarkedState_apply, smul_eq_mul]
  cases hx : f x
  · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add, ← Complex.ofReal_mul, hcos]
  · simp only [↓reduceIte, Bool.true_eq_false, mul_zero, add_zero, ← Complex.ofReal_mul, hsin]

/-- `Z_f` reflects `|A⟩` to `-|A⟩` and fixes `|B⟩`. -/
theorem phaseOracleZ_markedState {n : ℕ} (f : BooleanFunction n) :
    phaseOracleZ f (markedState f) = -markedState f := by
  ext x
  simp only [phaseOracleZ_apply, PiLp.neg_apply, markedState_apply]
  cases hx : f x <;> simp

/-- `Z_f` fixes `|B⟩`. -/
theorem phaseOracleZ_unmarkedState {n : ℕ} (f : BooleanFunction n) :
    phaseOracleZ f (unmarkedState f) = unmarkedState f := by
  ext x
  simp only [phaseOracleZ_apply, unmarkedState_apply]
  cases hx : f x <;> simp

/-- On `span{|A⟩, |B⟩}`, one Grover iteration rotates by `2 θ_a` toward `|A⟩` (`main.tex:358`). -/
theorem groverOp_plane_rotation {n : ℕ} {f : BooleanFunction n}
    (ha : 0 < markedCount f) (hb : markedCount f < 2 ^ n) (φ : ℝ) :
    groverOp f ((Real.sin φ : ℂ) • markedState f + (Real.cos φ : ℂ) • unmarkedState f) =
      (Real.sin (φ + 2 * groverAngle f) : ℂ) • markedState f +
        (Real.cos (φ + 2 * groverAngle f) : ℂ) • unmarkedState f := by
  set θ := groverAngle f
  have hA : inner ℂ (markedState f) (markedState f) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_markedState ha]; simp
  have hB : inner ℂ (unmarkedState f) (unmarkedState f) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_unmarkedState hb]; simp
  have hAB : inner ℂ (markedState f) (unmarkedState f) = 0 := inner_markedState_unmarkedState f
  have hBA : inner ℂ (unmarkedState f) (markedState f) = 0 := by
    rw [← inner_conj_symm, hAB, map_zero]
  have hz :
      phaseOracleZ f ((Real.sin φ : ℂ) • markedState f + (Real.cos φ : ℂ) • unmarkedState f) =
        (-(Real.sin φ : ℂ)) • markedState f + (Real.cos φ : ℂ) • unmarkedState f := by
    rw [map_add, map_smul, map_smul, phaseOracleZ_markedState, phaseOracleZ_unmarkedState,
      smul_neg, neg_smul]
  rw [groverOp_apply, hz, diffusionOp_eq_two_proj_sub_id, uniformState_eq_sin_cos ha hb]
  have hinner :
      inner ℂ ((Real.sin θ : ℂ) • markedState f + (Real.cos θ : ℂ) • unmarkedState f)
          ((-(Real.sin φ : ℂ)) • markedState f + (Real.cos φ : ℂ) • unmarkedState f) =
        (Real.cos (φ + θ) : ℂ) := by
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hA, hB, hAB,
      hBA, Complex.conj_ofReal, mul_one, mul_zero, add_zero, zero_add]
    rw [Real.cos_add]
    push_cast
    ring
  rw [hinner]
  have hsin_id :
      (2 : ℝ) * Real.cos (φ + θ) * Real.sin θ + Real.sin φ = Real.sin (φ + 2 * θ) := by
    rw [show φ + 2 * θ = (φ + θ) + θ by ring]
    simp only [Real.sin_add, Real.cos_add]
    linear_combination -Real.sin φ * Real.sin_sq_add_cos_sq θ
  have hcos_id :
      (2 : ℝ) * Real.cos (φ + θ) * Real.cos θ - Real.cos φ = Real.cos (φ + 2 * θ) := by
    rw [show φ + 2 * θ = (φ + θ) + θ by ring]
    simp only [Real.sin_add, Real.cos_add]
    linear_combination Real.cos φ * Real.sin_sq_add_cos_sq θ
  have hsin_c :
      (2 : ℂ) * (Real.cos (φ + θ) : ℂ) * (Real.sin θ : ℂ) + (Real.sin φ : ℂ) =
        (Real.sin (φ + 2 * θ) : ℂ) := by
    exact_mod_cast hsin_id
  have hcos_c :
      (2 : ℂ) * (Real.cos (φ + θ) : ℂ) * (Real.cos θ : ℂ) - (Real.cos φ : ℂ) =
        (Real.cos (φ + 2 * θ) : ℂ) := by
    exact_mod_cast hcos_id
  rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, ← hsin_c, ← hcos_c]
  module

/-- **Grover state after `k` iterations** (`main.tex:395-396`):
`G^k |h⟩ = sin((2k + 1) θ_a) |A⟩ + cos((2k + 1) θ_a) |B⟩`. -/
theorem groverIter_eq_sin_cos {n : ℕ} {f : BooleanFunction n}
    (ha : 0 < markedCount f) (hb : markedCount f < 2 ^ n) (k : ℕ) :
    groverIter f k =
      (Real.sin ((2 * k + 1) * groverAngle f) : ℂ) • markedState f +
        (Real.cos ((2 * k + 1) * groverAngle f) : ℂ) • unmarkedState f := by
  induction k with
  | zero =>
    simpa [groverIter_zero] using uniformState_eq_sin_cos ha hb
  | succ k ih =>
    rw [groverIter_succ, ih, groverOp_plane_rotation ha hb]
    have harg :
        (2 * (k : ℝ) + 1) * groverAngle f + 2 * groverAngle f =
          (2 * ((k + 1 : ℕ) : ℝ) + 1) * groverAngle f := by
      push_cast; ring
    rw [harg]

/-- When no items are marked (`a = 0`), `G` fixes `|h⟩`. -/
theorem groverIter_of_markedCount_zero {n : ℕ} {f : BooleanFunction n}
    (ha : markedCount f = 0) (k : ℕ) :
    groverIter f k = uniformState n := by
  have hf : ∀ x, f x = false := by
    intro x
    cases hx : f x with
    | false => rfl
    | true =>
      have : x ∈ markedSet f := mem_markedSet.mpr hx
      have hpos : 0 < markedCount f := Finset.card_pos.mpr ⟨x, this⟩
      omega
  have hstep : groverOp f (uniformState n) = uniformState n := by
    rw [groverOp_apply]
    have hz : phaseOracleZ f (uniformState n) = uniformState n := by
      ext x; simp [phaseOracleZ_apply, hf x]
    rw [hz, diffusionOp_eq_two_proj_sub_id, inner_self_eq_norm_sq_to_K, norm_uniformState]
    norm_num
    module
  induction k with
  | zero => rfl
  | succ k ih => rw [groverIter_succ, ih, hstep]

/-- When all items are marked (`a = 2^n`), `G^k |h⟩ = (-1)^k |h⟩`. -/
theorem groverIter_of_markedCount_all {n : ℕ} {f : BooleanFunction n}
    (ha : markedCount f = 2 ^ n) (k : ℕ) :
    groverIter f k = ((-1 : ℂ) ^ k) • uniformState n := by
  have hf : ∀ x, f x = true := by
    intro x
    cases hx : f x with
    | true => rfl
    | false =>
      have : x ∈ unmarkedSet f := mem_unmarkedSet.mpr hx
      have hpos : 0 < (unmarkedSet f).card := Finset.card_pos.mpr ⟨x, this⟩
      have hsum := markedCount_add_unmarkedCount f
      omega
  have hstep : groverOp f (uniformState n) = -uniformState n := by
    rw [groverOp_apply]
    have hz : phaseOracleZ f (uniformState n) = -uniformState n := by
      ext x; simp [phaseOracleZ_apply, hf x]
    rw [hz, diffusionOp_eq_two_proj_sub_id, inner_neg_right, inner_self_eq_norm_sq_to_K,
      norm_uniformState]
    norm_num
    module
  induction k with
  | zero => simp [groverIter_zero]
  | succ k ih =>
    rw [groverIter_succ, ih, map_smul, hstep, smul_neg, pow_succ]
    module

/-- The success probability `γ_k` of measuring a marked item after `k` Grover iterations
(`main.tex:402`). -/
noncomputable def groverSuccessProb {n : ℕ} (f : BooleanFunction n) (k : ℕ) : ℝ :=
  Cslib.Quantum.measureProb (groverIter f k) (markedSet f)

/-- **Uniformity on marked items** (`main.tex:541-545`): after `k` Grover iterations, every
marked item `x ∈ A` is measured with the exact same probability `sin²((2k+1) θ_a) / a`. -/
theorem groverIter_measureProb_singleton {n : ℕ} (f : BooleanFunction n) (k : ℕ)
    {x : BitString n} (hx : x ∈ markedSet f) :
    Cslib.Quantum.measureProb (groverIter f k) {x} =
      Real.sin ((2 * k + 1) * groverAngle f) ^ 2 / markedCount f := by
  have ha : 0 < markedCount f := Finset.card_pos.mpr ⟨x, hx⟩
  have hfx : f x = true := mem_markedSet.mp hx
  rw [measureProb, Finset.sum_singleton]
  rcases lt_or_eq_of_le (markedCount_le_pow f) with hb | hall
  · rw [groverIter_eq_sin_cos ha hb k]
    simp only [PiLp.add_apply, PiLp.smul_apply, markedState_apply, unmarkedState_apply, hfx,
      ↓reduceIte, Bool.true_eq_false, smul_eq_mul, mul_zero, add_zero, ← Complex.ofReal_mul,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg _), div_eq_mul_inv]
  · rw [groverIter_of_markedCount_all hall k]
    have hθ : groverAngle f = Real.pi / 2 := by
      rw [groverAngle, hall]
      exact Cslib.Quantum.searchAngle_self (by positivity)
    have hsin : Real.sin ((2 * (k : ℝ) + 1) * (Real.pi / 2)) ^ 2 = 1 := by
      rw [Real.sin_sq, show (2 * (k : ℝ) + 1) * (Real.pi / 2) = k * Real.pi + Real.pi / 2 by ring,
        Real.cos_add_pi_div_two, Real.sin_nat_mul_pi]
      ring
    rw [hθ, hsin, PiLp.smul_apply, uniformState_apply, smul_eq_mul, norm_mul, norm_pow,
      norm_neg, norm_one, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      inv_pow, Real.sq_sqrt (by positivity), hall, one_div]
    norm_cast

/-- **Grover success probability formula** (`main.tex:403`): for every `f : {0,1}^n → {0,1}`
and every `k ∈ ℕ`, `γ_k = sin²((2k + 1) θ_a)`. -/
theorem groverSuccessProb_eq_sin_sq {n : ℕ} (f : BooleanFunction n) (k : ℕ) :
    groverSuccessProb f k = Real.sin ((2 * k + 1) * groverAngle f) ^ 2 := by
  rcases Nat.eq_zero_or_pos (markedCount f) with h0 | hpos
  · have hemp : markedSet f = ∅ := Finset.card_eq_zero.mp h0
    have hθ : groverAngle f = 0 := by rw [groverAngle, h0, Cslib.Quantum.searchAngle_zero]
    simp [groverSuccessProb, hemp, measureProb, hθ]
  · rw [groverSuccessProb, measureProb]
    have hterm : ∀ x ∈ markedSet f,
        ‖(groverIter f k).ofLp x‖ ^ 2 =
          Real.sin ((2 * k + 1) * groverAngle f) ^ 2 / markedCount f := fun x hx ↦ by
      simpa [measureProb] using groverIter_measureProb_singleton f k hx
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    change (markedCount f : ℝ) * (Real.sin ((2 * k + 1) * groverAngle f) ^ 2 / markedCount f) = _
    have hne : (markedCount f : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    field_simp

/-- Conditional uniformity on `A` (`main.tex:541-545`): every `x ∈ A` has measurement probability
`γ_k / a`. -/
theorem groverIter_uniform_on_marked {n : ℕ} (f : BooleanFunction n) (k : ℕ)
    {x : BitString n} (hx : x ∈ markedSet f) :
    Cslib.Quantum.measureProb (groverIter f k) {x} = groverSuccessProb f k / markedCount f := by
  rw [groverIter_measureProb_singleton f k hx, groverSuccessProb_eq_sin_sq]

/-- Inner-product expression `γ_k = |⟨A | G^k | h⟩|²` (`main.tex:403`). -/
theorem groverSuccessProb_eq_norm_inner_sq {n : ℕ} {f : BooleanFunction n}
    (ha : 0 < markedCount f) (k : ℕ) :
    groverSuccessProb f k = ‖inner ℂ (markedState f) (groverIter f k)‖ ^ 2 := by
  rcases lt_or_eq_of_le (markedCount_le_pow f) with hb | hall
  · have hA : inner ℂ (markedState f) (markedState f) = 1 := by
      rw [inner_self_eq_norm_sq_to_K, norm_markedState ha]; simp
    rw [groverSuccessProb_eq_sin_sq, groverIter_eq_sin_cos ha hb k, inner_add_right,
      inner_smul_right, inner_smul_right, inner_markedState_unmarkedState, hA,
      mul_one, mul_zero, add_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · rw [groverSuccessProb_eq_sin_sq, groverIter_of_markedCount_all hall k]
    have hθ : groverAngle f = Real.pi / 2 := by
      rw [groverAngle, hall]
      exact Cslib.Quantum.searchAngle_self (by positivity)
    have hsin : Real.sin ((2 * (k : ℝ) + 1) * (Real.pi / 2)) ^ 2 = 1 := by
      rw [Real.sin_sq, show (2 * (k : ℝ) + 1) * (Real.pi / 2) = k * Real.pi + Real.pi / 2 by ring,
        Real.cos_add_pi_div_two, Real.sin_nat_mul_pi]
      ring
    have hmark : markedState f = uniformState n := by
      ext x
      have hfx : f x = true := by
        cases h : f x with
        | true => rfl
        | false =>
          have : 0 < (unmarkedSet f).card := Finset.card_pos.mpr ⟨x, mem_unmarkedSet.mpr h⟩
          have hsum := markedCount_add_unmarkedCount f
          omega
      simp [markedState_apply, uniformState_apply, hfx, hall]
    rw [hθ, hsin, hmark, inner_smul_right, inner_self_eq_norm_sq_to_K, norm_uniformState]
    simp

/-- 1:1 bridge to `Cslib.Quantum.sum_regProb_run_grover` on `Fin (2 ^ n)`. -/
theorem groverSuccessProb_eq_cslib_sum_regProb {n : ℕ} (f : BooleanFunction n) (k : ℕ) :
    groverSuccessProb f k =
      ∑ i with (f ∘ (BitString.equivFin n).symm) i = true,
        Cslib.Quantum.regProb
          (Cslib.Quantum.run (Cslib.Quantum.grover (2 ^ n)) (Cslib.Quantum.uniform (2 ^ n))
            (f ∘ (BitString.equivFin n).symm) k) i := by
  have hwt : BitString.weight (f ∘ (BitString.equivFin n).symm) = markedCount f := by
    rw [BitString.weight, markedCount, markedSet]
    refine Finset.card_bij (fun i _ ↦ (BitString.equivFin n).symm i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢
      exact hi
    · intro i₁ _ i₂ _ h
      exact (BitString.equivFin n).symm.injective h
    · intro x hx
      refine ⟨BitString.equivFin n x, ?_, (BitString.equivFin n).symm_apply_apply x⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
        Equiv.symm_apply_apply] at hx ⊢
      exact hx
  rw [groverSuccessProb_eq_sin_sq,
    Cslib.Quantum.sum_regProb_run_grover (by positivity), hwt, groverAngle]

/-! ### Iteration count analysis: literal floor discrepancy and sharp repair (`main.tex:408-424`) -/

/-- The literal iteration count `k^* = ⌊(π/2 - θ_a) / (2 θ_a)⌋` written in `main.tex:409`. -/
noncomputable def literalGroverIters {n : ℕ} (f : BooleanFunction n) : ℕ :=
  ⌊(Real.pi / 2 - groverAngle f) / (2 * groverAngle f)⌋₊

/-- The sharp optimal iteration count `k_opt = ⌊π / (4 θ_a)⌋` (nearest integer to
`(π/2 - θ_a) / (2 θ_a)`, matching [BBHT96] and `Cslib.Quantum.grover_success`). -/
noncomputable def groverOptimalIters {n : ℕ} (f : BooleanFunction n) : ℕ :=
  ⌊Real.pi / (4 * groverAngle f)⌋₊

/-- **Counterexample to the literal floor formula (`main.tex:409-416`)**: for `n = 3` (`N = 8`)
and the single-marked function `f₀(x) = (x = 0^3)` (`a = 1`), the literal floor choice
`k^* = ⌊(π/2 - θ_a)/(2 θ_a)⌋` equals `1`, violating both `|π/2 - (2k^* + 1) θ_a| ≤ θ_a` and
`γ_{k^*} ≥ 1 - a/N` (in fact `γ_1 = 25/32 < 7/8 = 1 - 1/8`). -/
theorem literalGroverIters_counterexample :
    let f₀ : BooleanFunction 3 := fun x ↦ decide (x = zeroBitString 3)
    markedCount f₀ = 1 ∧
      literalGroverIters f₀ = 1 ∧
      groverAngle f₀ < Real.pi / 2 - (2 * (literalGroverIters f₀ : ℝ) + 1) * groverAngle f₀ ∧
      groverSuccessProb f₀ (literalGroverIters f₀) = 25 / 32 ∧
      groverSuccessProb f₀ (literalGroverIters f₀) < 1 - (markedCount f₀ : ℝ) / 2 ^ 3 := by
  intro f₀
  have hcount : markedCount f₀ = 1 := by
    have hset : markedSet f₀ = {zeroBitString 3} := by
      ext x
      simp [f₀, mem_markedSet]
    simp [markedCount, hset]
  set θ := groverAngle f₀
  have hsin : Real.sin θ = 1 / Real.sqrt 8 := by
    rw [sin_groverAngle, hcount]
    norm_num
  have hsin_sq : Real.sin θ ^ 2 = 1 / 8 := by
    rw [sin_sq_groverAngle, hcount]
    norm_num
  have hcos : Real.cos θ = Real.sqrt (7 / 8) := by
    rw [cos_groverAngle, hcount]
    norm_num
  have hcos_sq : Real.cos θ ^ 2 = 7 / 8 := by
    rw [cos_sq_groverAngle, hcount]
    norm_num
  have hθ_pos : 0 < θ := groverAngle_pos (by omega)
  have hθ_le : θ ≤ Real.pi / 2 := groverAngle_le_pi_div_two f₀
  -- Exact trigonometric bounds: `2θ < π/4` (so `4θ < π/2`) and `cos(5θ) < 0` (so `π/2 < 5θ`).
  have hcos2 : Real.cos (2 * θ) = 3 / 4 := by
    rw [Real.cos_two_mul', hcos_sq, hsin_sq]
    norm_num
  have h2θ_lt_pi4 : 2 * θ < Real.pi / 4 := by
    have h2θ_le : 2 * θ ≤ Real.pi := by linarith
    have hcos_gt : Real.cos (Real.pi / 4) < Real.cos (2 * θ) := by
      rw [Real.cos_pi_div_four, hcos2]
      have hsq : (Real.sqrt 2 / 2) ^ 2 < (3 / 4 : ℝ) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      nlinarith [Real.sqrt_nonneg 2]
    by_contra hge
    push Not at hge
    have := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) h2θ_le hge
    linarith
  have h5θ_gt : Real.pi / 2 < 5 * θ := by
    have hcos5_neg : Real.cos (5 * θ) < 0 := by
      have h5 : 5 * θ = 4 * θ + θ := by ring
      have h4 : 4 * θ = 2 * (2 * θ) := by ring
      have hcos4 : Real.cos (4 * θ) = 1 / 8 := by
        rw [h4, Real.cos_two_mul, hcos2]
        norm_num
      have hsin2 : Real.sin (2 * θ) = 2 * (1 / Real.sqrt 8) * Real.sqrt (7 / 8) := by
        rw [Real.sin_two_mul, hsin, hcos]
      have hsin4 : Real.sin (4 * θ) = 2 * Real.sin (2 * θ) * Real.cos (2 * θ) := by
        rw [h4, Real.sin_two_mul]
      rw [h5, Real.cos_add, hcos4, hsin4, hsin2, hcos2, hcos, hsin]
      have hs8_sq : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
      have hs78 : 0 < Real.sqrt (7 / 8) := Real.sqrt_pos.mpr (by norm_num)
      have hval :
          (1 / 8 : ℝ) * Real.sqrt (7 / 8) -
              2 * (2 * (1 / Real.sqrt 8) * Real.sqrt (7 / 8)) * (3 / 4) * (1 / Real.sqrt 8) =
            -(1 / 4 : ℝ) * Real.sqrt (7 / 8) := by
        have hne : Real.sqrt 8 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        field_simp
        nlinarith [hs8_sq]
      rw [hval]
      linarith
    by_contra hle
    push Not at hle
    have hcos5_nonneg : 0 ≤ Real.cos (5 * θ) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith, hle⟩
    linarith
  have hk : literalGroverIters f₀ = 1 := by
    rw [literalGroverIters]
    apply (Nat.floor_eq_iff (div_nonneg (by linarith) (by positivity))).mpr
    constructor
    · rw [Nat.cast_one, one_le_div (by positivity)]
      linarith
    · rw [Nat.cast_one, div_lt_iff₀ (by positivity)]
      linarith
  have hη : θ < Real.pi / 2 - (2 * (literalGroverIters f₀ : ℝ) + 1) * θ := by
    rw [hk]
    push_cast
    linarith
  have hprob : groverSuccessProb f₀ (literalGroverIters f₀) = 25 / 32 := by
    rw [groverSuccessProb_eq_sin_sq, hk]
    have h3 : (2 * ((1 : ℕ) : ℝ) + 1) * θ = 3 * θ := by norm_num
    rw [h3, Real.sin_three_mul, show 3 * Real.sin θ - 4 * Real.sin θ ^ 3 =
        Real.sin θ * (3 - 4 * Real.sin θ ^ 2) by ring, mul_pow, hsin_sq]
    norm_num
  refine ⟨hcount, hk, hη, hprob, ?_⟩
  rw [hprob, hcount]
  norm_num

/-- Sharp angular proximity for `groverOptimalIters`: `|π/2 - (2 k_opt + 1) θ_a| ≤ θ_a`. -/
theorem groverOptimalIters_angle_error {n : ℕ} {f : BooleanFunction n}
    (ha : 0 < markedCount f) :
    |Real.pi / 2 - (2 * (groverOptimalIters f : ℝ) + 1) * groverAngle f| ≤ groverAngle f := by
  set θ := groverAngle f
  have hθ0 : 0 < θ := groverAngle_pos ha
  set k := groverOptimalIters f
  have hk1 : (k : ℝ) ≤ Real.pi / (4 * θ) := Nat.floor_le (by positivity)
  have hk2 : Real.pi / (4 * θ) < k + 1 := Nat.lt_floor_add_one _
  have hle : (2 * (k : ℝ) + 1) * θ ≤ Real.pi / 2 + θ := by
    have := (le_div_iff₀ (by positivity)).mp hk1
    linarith
  have hgt : Real.pi / 2 - θ < (2 * (k : ℝ) + 1) * θ := by
    have := (div_lt_iff₀ (by positivity)).mp hk2
    linarith
  rw [abs_le]
  constructor <;> linarith

/-- **Repaired Grover success probability bound** (`main.tex:415-416`): for every `f` with
`a ≥ 1` marked items, `k_opt = ⌊π / (4 θ_a)⌋` iterations succeed with probability at least
`cos² θ_a = 1 - a / 2^n`. -/
theorem groverOptimalIters_success_ge {n : ℕ} {f : BooleanFunction n}
    (ha : 0 < markedCount f) :
    1 - (markedCount f : ℝ) / 2 ^ n ≤ groverSuccessProb f (groverOptimalIters f) := by
  set θ := groverAngle f
  have hθpi : θ ≤ Real.pi / 2 := groverAngle_le_pi_div_two f
  set η := Real.pi / 2 - (2 * (groverOptimalIters f : ℝ) + 1) * θ
  have hη : |η| ≤ θ := groverOptimalIters_angle_error ha
  have hη_le : η ≤ θ := (abs_le.mp hη).2
  have hη_ge : -θ ≤ η := (abs_le.mp hη).1
  rw [groverSuccessProb_eq_sin_sq]
  have hrew : (2 * (groverOptimalIters f : ℝ) + 1) * θ = Real.pi / 2 - η := by
    dsimp only [η]; ring
  rw [hrew, Real.sin_pi_div_two_sub]
  have hsin_le : Real.sin η ^ 2 ≤ Real.sin θ ^ 2 := by
    have h1 : Real.sin η ≤ Real.sin θ :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hθpi hη_le
    have h2 : -Real.sin θ ≤ Real.sin η := by
      rw [← Real.sin_neg]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hη_ge
    nlinarith
  have hsq : Real.sin θ ^ 2 = (markedCount f : ℝ) / 2 ^ n := sin_sq_groverAngle f
  nlinarith [Real.sin_sq_add_cos_sq η]

/-- **Grover query complexity bound** (`main.tex:422-423`):
`k_opt ≤ π / (4 θ_a) ≤ (π / 4) √(2^n / a)`. -/
theorem groverOptimalIters_le_pi_div_four_sqrt {n : ℕ} {f : BooleanFunction n}
    (ha : 0 < markedCount f) :
    (groverOptimalIters f : ℝ) ≤ Real.pi / (4 * groverAngle f) ∧
      (groverOptimalIters f : ℝ) ≤ (Real.pi / 4) * Real.sqrt ((2 ^ n : ℝ) / markedCount f) := by
  set θ := groverAngle f
  have hθ0 : 0 < θ := groverAngle_pos ha
  have hsin_pos : 0 < Real.sin θ := by
    rw [sin_groverAngle]
    exact Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr ha) (by positivity))
  have hk1 : (groverOptimalIters f : ℝ) ≤ Real.pi / (4 * θ) := Nat.floor_le (by positivity)
  refine ⟨hk1, ?_⟩
  calc
    (groverOptimalIters f : ℝ) ≤ Real.pi / (4 * θ) := hk1
    _ ≤ Real.pi / (4 * Real.sin θ) := by
      gcongr
      exact Real.sin_le hθ0.le
    _ = (Real.pi / 4) * Real.sqrt ((2 ^ n : ℝ) / markedCount f) := by
      rw [sin_groverAngle, Real.sqrt_div' _ (by positivity),
        Real.sqrt_div' _ (Nat.cast_nonneg _)]
      have hsN : Real.sqrt (2 ^ n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hsa : Real.sqrt (markedCount f) ≠ 0 :=
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr ha)).ne'
      field_simp

/-- 1:1 bridge to `Cslib.Quantum.grover_success` for single marked item (`n ≥ 1`, `N = 2^n`). -/
theorem grover_single_marked_bridge {n : ℕ} (hn : 1 ≤ n) (z : Fin (2 ^ n)) :
    1 - ((2 ^ n : ℕ) : ℝ)⁻¹ ≤
        Cslib.Quantum.regProb
          (Cslib.Quantum.run (Cslib.Quantum.grover (2 ^ n)) (Cslib.Quantum.uniform (2 ^ n))
            (Cslib.Quantum.marked z) ⌊Real.pi / (4 * Cslib.Quantum.groverAngle (2 ^ n))⌋₊) z ∧
      (⌊Real.pi / (4 * Cslib.Quantum.groverAngle (2 ^ n))⌋₊ : ℝ) ≤
        Real.pi * Real.sqrt (2 ^ n : ℕ) / 4 :=
  Cslib.Quantum.grover_success (by
    have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
    simpa using this) z

/-- Non-degenerate multi-item witness (`n = 3`, `N = 8`, `a = 2`): with `a = 2` marked strings,
`θ_2 = π / 6`, `k_opt = 1`, and a single Grover iteration finds a marked item with probability `1`.
-/
theorem groverMultiple_nonvacuity_witness :
    let f : BooleanFunction 3 := fun x ↦ decide (x 0 = false ∧ x 1 = false)
    markedCount f = 2 ∧
      groverAngle f = Real.pi / 6 ∧
      groverOptimalIters f = 1 ∧
      groverSuccessProb f (groverOptimalIters f) = 1 := by
  intro f
  have hcount : markedCount f = 2 := by decide
  have hθ : groverAngle f = Real.pi / 6 := by
    rw [groverAngle, Cslib.Quantum.searchAngle, hcount]
    have hq : ((2 : ℕ) : ℝ) / ((2 ^ 3 : ℕ) : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
    rw [hq, Real.sqrt_sq (by norm_num), ← Real.sin_pi_div_six,
      Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  have hk : groverOptimalIters f = 1 := by
    rw [groverOptimalIters, hθ]
    have hval : Real.pi / (4 * (Real.pi / 6)) = 3 / 2 := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp
      ring
    rw [hval]
    exact (Nat.floor_eq_iff (by norm_num)).mpr (by norm_num)
  have hprob : groverSuccessProb f (groverOptimalIters f) = 1 := by
    rw [groverSuccessProb_eq_sin_sq, hk, hθ]
    have harg : (2 * ((1 : ℕ) : ℝ) + 1) * (Real.pi / 6) = Real.pi / 2 := by
      push_cast; ring
    rw [harg, Real.sin_pi_div_two, one_pow]
  exact ⟨hcount, hθ, hk, hprob⟩

end Papers.arxiv_1709_01236
