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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Papers.arxiv_1709_07416.MonodromyAndSklyanin
public import Papers.arxiv_1709_07416.BetheAsymptotics

/-!
# Off-Shell and On-Shell Transfer Matrix Eigenvalue Equations

Formalizes the off-shell algebraic Bethe ansatz action of the double-row transfer matrix
$t(u, \xi_+, \xi_-)$ on Bethe states $\mathcal{B}(v_1)\cdots\mathcal{B}(v_m)\Omega_+$ built
from the highest-weight pseudovacuum $\Omega_+ = e_+^{\otimes N}$, the residue equivalence for
`exactTransferResidue`, and the on-shell eigenvector equation (`ReflectingBC12.tex`, Section 2.2,
Equation (1), lines 244–275) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1709_07416.offShellBetheState`: Off-shell Bethe state
  $\lvert v_1 \cdots v_m \rangle = \mathcal{B}(v_1)\cdots\mathcal{B}(v_m)\Omega_+$.
- `Papers.arxiv_1709_07416.offShellBetheState_one_ne_zero`: Non-vanishing witness showing
  $\mathcal{B}(v)\Omega_+ \ne 0$ for generic parameters ($N = 1$).
- `Papers.arxiv_1709_07416.transferMatrix_offShellBetheState`: Exact off-shell transfer matrix
  action separating the diagonal eigenvalue term $\Lambda_{\mathrm{exact}}(u)$ from the $m$
  unwanted states $\mathcal{B}(u)\prod_{k \neq j}\mathcal{B}(v_k)\Omega_+$.
- `Papers.arxiv_1709_07416.exactBetheCondition_iff_exactBetheEquation`,
  `Papers.arxiv_1709_07416.exactTransferResidue`,
  `Papers.arxiv_1709_07416.exactTransferResidue_eq_zero_iff_exactBetheEquation`,
  `Papers.arxiv_1709_07416.tendsto_b_mul_exactTransferEigenvalue`: Equivalence between residue
  cancellation of $\Lambda_{\mathrm{exact}}(u)$ at $u = v_m$ and `exactBetheEquation`.
- `Papers.arxiv_1709_07416.transferMatrix_onShellBetheState`,
  `Papers.arxiv_1709_07416.transferMatrix_onShellBetheState_of_isExactBetheRoot`: On-shell
  eigenvector equation $t(u, \xi_+, \xi_-) \lvert v_1 \cdots v_m \rangle =
  \Lambda_{\mathrm{exact}}(u) \lvert v_1 \cdots v_m \rangle$.
-/

public section

namespace Papers.arxiv_1709_07416

open Matrix Finset

/-! ### Off-Shell Bethe Vectors and Vacuum Eigenvalues -/

/-- Off-shell Bethe state $\lvert v_1 \cdots v_m \rangle = \mathcal{B}(v_1)\cdots\mathcal{B}(v_m)
\Omega_+$ built from the highest-weight pseudovacuum $\Omega_+ = e_+^{\otimes N}$ (`0 = e_+`,
`1 = e_-`; compare `doubleA_omegaPlusVec`, `doubleDTilde_omegaPlusVec`, and
`doubleC_omegaPlusVec`). -/
@[expose] noncomputable def offShellBetheState (η ξ : ℂ) {N : ℕ} (t : Fin N → ℂ) :
    {M : ℕ} → (Fin M → ℂ) → SpinChainHilbert N
  | 0, _ => omegaPlusVec N
  | _ + 1, v => doubleB η (v 0) ξ t *ᵥ offShellBetheState η ξ t (Fin.tail v)

@[simp] theorem offShellBetheState_zero (η ξ : ℂ) {N : ℕ} (t : Fin N → ℂ) (v : Fin 0 → ℂ) :
    offShellBetheState η ξ t v = omegaPlusVec N := rfl

theorem offShellBetheState_succ (η ξ : ℂ) {N M : ℕ} (t : Fin N → ℂ) (v : Fin (M + 1) → ℂ) :
    offShellBetheState η ξ t v =
      doubleB η (v 0) ξ t *ᵥ offShellBetheState η ξ t (Fin.tail v) := rfl

private lemma fin_tail_removeNth_succ {M : ℕ} (j : Fin (M + 1)) (v : Fin (M + 2) → ℂ) :
    Fin.tail (Fin.removeNth j.succ v) = Fin.removeNth j (Fin.tail v) := by
  ext i
  simp only [Fin.tail, Fin.removeNth, Fin.succAbove]
  by_cases h1 : i.succ.castSucc < j.succ
  · have h2 : i.castSucc < j := Fin.succ_lt_succ_iff.mp h1
    simp [h2]
  · have h2 : ¬ i.castSucc < j := fun h ↦ h1 (Fin.succ_lt_succ_iff.mpr h)
    simp [h2]

private lemma offShellBetheState_eq_cons_removeNth (η ξ : ℂ) {N M : ℕ} (t : Fin N → ℂ)
    (v : Fin (M + 1) → ℂ)
    (hcomm : ∀ i j : Fin (M + 1), i ≠ j → b (v i - v j + η) ≠ 0 ∧ b (v i + v j - η) ≠ 0)
    (k : Fin (M + 1)) :
    offShellBetheState η ξ t v =
      doubleB η (v k) ξ t *ᵥ offShellBetheState η ξ t (Fin.removeNth k v) := by
  induction M with
  | zero =>
    have hk : k = 0 := Fin.eq_zero k
    subst hk
    rfl
  | succ M ih =>
    refine Fin.cases ?_ ?_ k
    · rfl
    · intro j
      rw [offShellBetheState_succ]
      have hcomm' : ∀ i₁ i₂ : Fin (M + 1), i₁ ≠ i₂ →
          b (Fin.tail v i₁ - Fin.tail v i₂ + η) ≠ 0 ∧
            b (Fin.tail v i₁ + Fin.tail v i₂ - η) ≠ 0 :=
        fun i₁ i₂ hne ↦ hcomm i₁.succ i₂.succ (Fin.succ_inj.ne.mpr hne)
      rw [ih (Fin.tail v) hcomm' j]
      have htail0 : Fin.tail v j = v j.succ := rfl
      rw [htail0, Matrix.mulVec_mulVec (M := doubleB η (v 0) ξ t)
          (N := (doubleB η (v j.succ) ξ t : QuantumOp N))]
      have hc := doubleB_comm η ξ (v 0) (v j.succ) t
      rw [hc, ← Matrix.mulVec_mulVec, offShellBetheState_succ]
      have hrem0 : Fin.removeNth j.succ v 0 = v 0 := rfl
      rw [hrem0, fin_tail_removeNth_succ]

/-- Exact vacuum eigenvalue of $\mathcal{A}(u)$ on $\Omega_+ = e_+^{\otimes N}$
(`doubleA_omegaPlusVec`). -/
@[expose] noncomputable def vacEigA (η u ξ : ℂ) {N : ℕ} (t : Fin N → ℂ) : ℂ :=
  b (u - η / 2 + ξ) * (∏ i, b (u - t i + η)) * (∏ i, b (-u - t i))

/-- Definitional unfolding of `vacEigA`. -/
theorem vacEigA_def (η u ξ : ℂ) {N : ℕ} (t : Fin N → ℂ) :
    vacEigA η u ξ t = b (u - η / 2 + ξ) * (∏ i, b (u - t i + η)) * (∏ i, b (-u - t i)) := rfl

/-- Exact vacuum eigenvalue of $\tilde{\mathcal{D}}(u)$ on $\Omega_+ = e_+^{\otimes N}$
(`doubleDTilde_omegaPlusVec`). -/
@[expose] noncomputable def vacEigDTilde (η u ξ : ℂ) {N : ℕ} (t : Fin N → ℂ) : ℂ :=
  -(b η * b (u - η / 2 + ξ) + b (2 * u) * b (u - η / 2 - ξ)) *
    (∏ i, b (-u - t i + η)) * (∏ i, b (u - t i))

private lemma exp_two_mul_te (z : ℂ) : Complex.exp (2 * z) = Complex.exp z ^ 2 := by
  rw [two_mul, Complex.exp_add, sq]

private lemma scalar_vacEigDTilde_factor (η u ξ : ℂ) :
    b η * b (u - η / 2 + ξ) + b (2 * u) * b (u - η / 2 - ξ) =
      b (2 * u - η) * b (u - ξ + η / 2) := by
  have hη : Complex.exp η = Complex.exp (η / 2) ^ 2 := by
    rw [sq, ← Complex.exp_add, add_halves]
  simp only [b_eq_exp_sub, sub_eq_add_neg, Complex.exp_add, Complex.exp_neg, neg_add, neg_neg,
    exp_two_mul_te, hη]
  field_simp [Complex.exp_ne_zero]
  ring

/-- Simplified factored form of `vacEigDTilde`, matching
$-b(2u - \eta) b(u - \xi_- + \eta/2) \prod_i b(-u - t_i + \eta) \prod_i b(u - t_i)$. -/
theorem vacEigDTilde_eq (η u ξ : ℂ) {N : ℕ} (t : Fin N → ℂ) :
    vacEigDTilde η u ξ t =
      -b (2 * u - η) * b (u - ξ + η / 2) *
        (∏ i, b (-u - t i + η)) * (∏ i, b (u - t i)) := by
  rw [vacEigDTilde, scalar_vacEigDTilde_factor]
  ring

/-- Diagonal scattering factor $\frac{b(u - v - \eta) b(u + v - \eta)}{b(u - v) b(u + v)}$
in $\mathcal{A}(u)\mathcal{B}(v)$. -/
@[expose] noncomputable def alphaA (η u v : ℂ) : ℂ :=
  b (u - v - η) * b (u + v - η) / (b (u - v) * b (u + v))

/-- Diagonal scattering factor $\frac{b(u - v + \eta) b(u + v + \eta)}{b(u - v) b(u + v)}$
in $\tilde{\mathcal{D}}(u)\mathcal{B}(v)$. -/
@[expose] noncomputable def alphaD (η u v : ℂ) : ℂ :=
  b (u - v + η) * b (u + v + η) / (b (u - v) * b (u + v))

/-- Unwanted-term coefficient for $\mathcal{A}(u)$ acting on $\lvert v_1 \cdots v_m \rangle$
associated with rapidity $v_j$. -/
@[expose] noncomputable def unwantedA (η u ξ_minus : ℂ) {N M : ℕ}
    (t : Fin N → ℂ) (v : Fin M → ℂ) (j : Fin M) : ℂ :=
  (b η * b (2 * v j - η) / (b (2 * v j) * b (u - v j))) * vacEigA η (v j) ξ_minus t *
      (∏ k ∈ Finset.univ.erase j, alphaA η (v j) (v k)) -
    (b η / (b (2 * v j) * b (u + v j))) * vacEigDTilde η (v j) ξ_minus t *
      (∏ k ∈ Finset.univ.erase j, alphaD η (v j) (v k))

/-- Unwanted-term coefficient for $\tilde{\mathcal{D}}(u)$ acting on
$\lvert v_1 \cdots v_m \rangle$ associated with rapidity $v_j$. -/
@[expose] noncomputable def unwantedDTilde (η u ξ_minus : ℂ) {N M : ℕ}
    (t : Fin N → ℂ) (v : Fin M → ℂ) (j : Fin M) : ℂ :=
  (b η * b (2 * u + η) * b (2 * v j - η) / (b (u + v j) * b (2 * v j))) *
      vacEigA η (v j) ξ_minus t * (∏ k ∈ Finset.univ.erase j, alphaA η (v j) (v k)) -
    (b η * b (2 * u + η) / (b (u - v j) * b (2 * v j))) *
      vacEigDTilde η (v j) ξ_minus t * (∏ k ∈ Finset.univ.erase j, alphaD η (v j) (v k))

/-! ### Non-Vanishing Witness on `omegaPlusVec` -/

/-- Exact action of $\mathcal{B}(v)$ on the $1$-site pseudovacuum $\Omega_+ = e_+$, mapping
$e_+ \mapsto -b(\eta)\bigl(b(v - \eta/2 + \xi) b(v - t_0) + b(v - \eta/2 - \xi)
b(-v - t_0 + \eta)\bigr) e_-$. -/
theorem offShellBetheState_one_apply_one (η v ξ : ℂ) (t : Fin 1 → ℂ) :
    offShellBetheState η ξ t (fun _ : Fin 1 ↦ v) (fun _ ↦ 1) =
      -b η * (b (v - η / 2 + ξ) * b (v - t 0) +
        b (v - η / 2 - ξ) * b (-v - t 0 + η)) := by
  have hB : ∀ x : ℂ, monoB η x t *ᵥ omegaPlusVec 1 = b η • omegaVec 1 := fun x ↦ by
    ext σ
    rw [monoB_def, singleRowMonodromy_one, omegaPlusVec_def, omegaVec_def, mulVec_spinBasisVec,
      laxMatrix_one_apply, Pi.smul_apply, smul_eq_mul, spinBasisVec_apply]
    rcases Fin.exists_fin_two.mp ⟨σ 0, rfl⟩ with hσ0 | hσ0
    · have hne : σ ≠ (fun _ : Fin 1 ↦ (1 : Fin 2)) := fun h ↦ by
        have := congrFun h 0
        simp_all
      simp [hσ0, hne, rMatrix_def]
    · have heq : σ = (fun _ : Fin 1 ↦ (1 : Fin 2)) := funext fun j ↦ by
        fin_cases j
        exact hσ0
      simp [heq]
  rw [offShellBetheState_succ, offShellBetheState_zero, doubleB_expand, Matrix.sub_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    hB (-v), Matrix.mulVec_smul, monoA_omegaVec, monoA_omegaPlusVec, Matrix.mulVec_smul, hB v]
  simp only [Fin.prod_univ_one, Fin.isValue, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    omegaVec_def, spinBasisVec_apply, ↓reduceIte, mul_one]
  ring

private lemma real_sinh_ne_zero {r : ℝ} (hr : 0 < r) : b (r : ℂ) ≠ 0 := by
  rw [b_eq_exp_sub]
  intro heq
  have hre := congrArg Complex.re heq
  simp only [Complex.div_ofNat_re, Complex.sub_re, ← Complex.ofReal_exp, Complex.exp_neg,
    ← Complex.ofReal_inv, Complex.ofReal_re, Complex.zero_re] at hre
  have hgt : 1 < Real.exp r := Real.one_lt_exp_iff.mpr hr
  have hpos : 0 < Real.exp r := Real.exp_pos r
  have hmul : Real.exp r * Real.exp r = 1 := by
    have := congrArg (· * (2 * Real.exp r)) hre
    field_simp [hpos.ne'] at this
    linarith
  nlinarith

/-- Non-vanishing witness: for generic parameters (for example $N = 1$, $t_0 = 0$, $\eta = 1$,
$\xi = 1$, $v = 1$), the Bethe state `offShellBetheState` built on $\Omega_+ = e_+^{\otimes N}$
is strictly nonzero. -/
theorem offShellBetheState_one_ne_zero :
    offShellBetheState 1 1 (fun _ : Fin 1 ↦ (0 : ℂ)) (fun _ : Fin 1 ↦ (1 : ℂ)) ≠ 0 := by
  intro hzero
  have hval := congrFun hzero (fun _ ↦ 1)
  rw [offShellBetheState_one_apply_one, Pi.zero_apply] at hval
  simp only [sub_zero, neg_add_cancel, b_zero, mul_zero, add_zero] at hval
  have hb1 : b (1 : ℂ) ≠ 0 := by
    simpa using real_sinh_ne_zero zero_lt_one
  have hb32 : b (1 - 1 / 2 + 1 : ℂ) ≠ 0 := by
    rw [show (1 - 1 / 2 + 1 : ℂ) = ((3 / 2 : ℝ) : ℂ) by norm_num]
    exact real_sinh_ne_zero (by norm_num)
  rcases mul_eq_zero.mp hval with hneg | hrem
  · exact hb1 (neg_eq_zero.mp hneg)
  · rcases mul_eq_zero.mp hrem with h32 | h1
    · exact hb32 h32
    · exact hb1 h1

/-! ### Hyperbolic Identities and Off-Shell Operator Actions -/

private lemma scalar_ab_dtilde (η u v : ℂ) :
    b (2 * v) * b (u + v - η) - b η * b (u - v) = b (2 * v - η) * b (u + v) := by
  simp only [b_eq_exp_sub, sub_eq_add_neg, Complex.exp_add, Complex.exp_neg, neg_add, neg_neg,
    exp_two_mul_te]
  field_simp [Complex.exp_ne_zero]
  ring

private lemma doubleA_mul_doubleB_dtilde (η ξ u v : ℂ) {N : ℕ} (t : Fin N → ℂ)
    (h1 : b (u - v) ≠ 0) (h2 : b (u + v) ≠ 0) (h4 : b (2 * v) ≠ 0) :
    doubleA η u ξ t * doubleB η v ξ t =
      alphaA η u v • (doubleB η v ξ t * doubleA η u ξ t) +
        (b η * b (2 * v - η) / (b (2 * v) * b (u - v))) •
          (doubleB η u ξ t * doubleA η v ξ t) -
        (b η / (b (2 * v) * b (u + v))) • (doubleB η u ξ t * doubleDTilde η v ξ t) := by
  have hAB := doubleA_mul_doubleB η ξ u v t h1 h2
  have hs := scalar_ab_dtilde η u v
  refine Matrix.ext fun σ σ' ↦ ?_
  have eAB := congrFun (congrFun hAB σ) σ'
  simp only [alphaA, doubleDTilde_def, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_sub,
    Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul] at eAB ⊢
  rw [eAB]
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero h1 h2) h4)
  have hL :
      (b (u - v - η) * b (u + v - η) / (b (u - v) * b (u + v)) *
            (doubleB η v ξ t * doubleA η u ξ t) σ σ' +
          b η * b (u + v - η) / (b (u - v) * b (u + v)) *
            (doubleB η u ξ t * doubleA η v ξ t) σ σ' -
          b η / b (u + v) * (doubleB η u ξ t * doubleD η v ξ t) σ σ') *
        (b (u - v) * b (u + v) * b (2 * v)) =
      b (2 * v) * b (u - v - η) * b (u + v - η) * (doubleB η v ξ t * doubleA η u ξ t) σ σ' +
        b (2 * v) * b η * b (u + v - η) * (doubleB η u ξ t * doubleA η v ξ t) σ σ' -
        b (2 * v) * b η * b (u - v) * (doubleB η u ξ t * doubleD η v ξ t) σ σ' := by
    field_simp [h1, h2]
  have hR :
      (b (u - v - η) * b (u + v - η) / (b (u - v) * b (u + v)) *
            (doubleB η v ξ t * doubleA η u ξ t) σ σ' +
          b η * b (2 * v - η) / (b (2 * v) * b (u - v)) *
            (doubleB η u ξ t * doubleA η v ξ t) σ σ' -
          b η / (b (2 * v) * b (u + v)) *
            (b (2 * v) * (doubleB η u ξ t * doubleD η v ξ t) σ σ' -
              b η * (doubleB η u ξ t * doubleA η v ξ t) σ σ')) *
        (b (u - v) * b (u + v) * b (2 * v)) =
      b (2 * v) * b (u - v - η) * b (u + v - η) * (doubleB η v ξ t * doubleA η u ξ t) σ σ' +
        b η * b (u + v) * b (2 * v - η) * (doubleB η u ξ t * doubleA η v ξ t) σ σ' -
        b η * b (u - v) * (b (2 * v) * (doubleB η u ξ t * doubleD η v ξ t) σ σ' -
          b η * (doubleB η u ξ t * doubleA η v ξ t) σ σ') := by
    have h4' : b (v * 2) ≠ 0 := by rwa [mul_comm]
    field_simp [h1, h2, h4, h4']
  rw [hL, hR]
  linear_combination (b η * (doubleB η u ξ t * doubleA η v ξ t) σ σ') * hs

private lemma scalar_unwanted_A1 (η u v₀ vk : ℂ)
    (h1 : b (u - v₀) ≠ 0) (h2 : b (u + v₀) ≠ 0) (h3 : b (u - vk) ≠ 0)
    (h4 : b (2 * v₀) ≠ 0) (h5 : b (v₀ - vk) ≠ 0) (h6 : b (v₀ + vk) ≠ 0) :
    (b (u - v₀ - η) * b (u + v₀ - η)) / (b (u - v₀) * b (u + v₀) * b (u - vk)) +
      (b η * b (2 * v₀ - η)) / (b (2 * v₀) * b (u - v₀) * b (v₀ - vk)) -
      (b η * b (2 * v₀ + η)) / (b (2 * v₀) * b (u + v₀) * b (v₀ + vk)) =
    (b (vk - v₀ - η) * b (vk + v₀ - η)) / (b (u - vk) * b (vk - v₀) * b (vk + v₀)) := by
  rw [show vk - v₀ = -(v₀ - vk) by ring, b_neg, add_comm vk v₀]
  have hid :
      ((b (u - v₀ - η) * b (u + v₀ - η)) * (b (2 * v₀) * b (v₀ - vk) * b (v₀ + vk)) +
        (b η * b (2 * v₀ - η)) * (b (u + v₀) * b (u - vk) * b (v₀ + vk)) -
        (b η * b (2 * v₀ + η)) * (b (u - v₀) * b (u - vk) * b (v₀ - vk))) =
      -(b (u - v₀) * b (u + v₀) * b (-(v₀ - vk) - η) * b (v₀ + vk - η) * b (2 * v₀)) := by
    have h2v : Complex.exp (2 * v₀) = Complex.exp v₀ ^ 2 := exp_two_mul_te v₀
    simp only [b_eq_exp_sub, sub_eq_add_neg, Complex.exp_add, Complex.exp_neg, neg_add, neg_neg,
      h2v]
    field_simp [Complex.exp_ne_zero]
    ring
  have h4' : b (v₀ * 2) ≠ 0 := by rwa [mul_comm]
  have hden : b (u - v₀) * b (u + v₀) * b (u - vk) * b (2 * v₀) * b (v₀ - vk) * b (v₀ + vk) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4) h5) h6
  apply eq_of_sub_eq_zero
  apply mul_right_cancel₀ hden
  have hL :
      ((b (u - v₀ - η) * b (u + v₀ - η)) / (b (u - v₀) * b (u + v₀) * b (u - vk)) +
        (b η * b (2 * v₀ - η)) / (b (2 * v₀) * b (u - v₀) * b (v₀ - vk)) -
        (b η * b (2 * v₀ + η)) / (b (2 * v₀) * b (u + v₀) * b (v₀ + vk)) -
        (b (-(v₀ - vk) - η) * b (v₀ + vk - η)) / (b (u - vk) * (-b (v₀ - vk)) * b (v₀ + vk))) *
      (b (u - v₀) * b (u + v₀) * b (u - vk) * b (2 * v₀) * b (v₀ - vk) * b (v₀ + vk)) =
      (b (u - v₀ - η) * b (u + v₀ - η)) * (b (2 * v₀) * b (v₀ - vk) * b (v₀ + vk)) +
        (b η * b (2 * v₀ - η)) * (b (u + v₀) * b (u - vk) * b (v₀ + vk)) -
        (b η * b (2 * v₀ + η)) * (b (u - v₀) * b (u - vk) * b (v₀ - vk)) +
        b (u - v₀) * b (u + v₀) * b (-(v₀ - vk) - η) * b (v₀ + vk - η) * b (2 * v₀) := by
    field_simp [h1, h2, h3, h4, h4', h5, h6]
    ring
  rw [hL, zero_mul]
  linear_combination hid

private lemma scalar_unwanted_A2 (η u v₀ vk : ℂ)
    (h1 : b (u - v₀) ≠ 0) (h2 : b (u + v₀) ≠ 0) (h3 : b (u + vk) ≠ 0)
    (h4 : b (2 * v₀) ≠ 0) (h5 : b (v₀ - vk) ≠ 0) (h6 : b (v₀ + vk) ≠ 0) :
    -(b (u - v₀ - η) * b (u + v₀ - η)) / (b (u - v₀) * b (u + v₀) * b (u + vk)) -
      (b η * b (2 * v₀ - η)) / (b (2 * v₀) * b (u - v₀) * b (v₀ + vk)) +
      (b η * b (2 * v₀ + η)) / (b (2 * v₀) * b (u + v₀) * b (v₀ - vk)) =
    -(b (vk - v₀ + η) * b (vk + v₀ + η)) / (b (u + vk) * b (vk - v₀) * b (vk + v₀)) := by
  rw [show vk - v₀ = -(v₀ - vk) by ring, b_neg, add_comm vk v₀]
  have hid :
      (-(b (u - v₀ - η) * b (u + v₀ - η)) * (b (2 * v₀) * b (v₀ - vk) * b (v₀ + vk)) -
        (b η * b (2 * v₀ - η)) * (b (u + v₀) * b (u + vk) * b (v₀ - vk)) +
        (b η * b (2 * v₀ + η)) * (b (u - v₀) * b (u + vk) * b (v₀ + vk))) =
      b (u - v₀) * b (u + v₀) * b (-(v₀ - vk) + η) * b (v₀ + vk + η) * b (2 * v₀) := by
    have h2v : Complex.exp (2 * v₀) = Complex.exp v₀ ^ 2 := exp_two_mul_te v₀
    simp only [b_eq_exp_sub, sub_eq_add_neg, Complex.exp_add, Complex.exp_neg, neg_add, neg_neg,
      h2v]
    field_simp [Complex.exp_ne_zero]
    ring
  have h4' : b (v₀ * 2) ≠ 0 := by rwa [mul_comm]
  have hden : b (u - v₀) * b (u + v₀) * b (u + vk) * b (2 * v₀) * b (v₀ - vk) * b (v₀ + vk) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4) h5) h6
  apply eq_of_sub_eq_zero
  apply mul_right_cancel₀ hden
  have hL :
      (-(b (u - v₀ - η) * b (u + v₀ - η)) / (b (u - v₀) * b (u + v₀) * b (u + vk)) -
        (b η * b (2 * v₀ - η)) / (b (2 * v₀) * b (u - v₀) * b (v₀ + vk)) +
        (b η * b (2 * v₀ + η)) / (b (2 * v₀) * b (u + v₀) * b (v₀ - vk)) -
        -(b (-(v₀ - vk) + η) * b (v₀ + vk + η)) / (b (u + vk) * (-b (v₀ - vk)) * b (v₀ + vk))) *
      (b (u - v₀) * b (u + v₀) * b (u + vk) * b (2 * v₀) * b (v₀ - vk) * b (v₀ + vk)) =
      -(b (u - v₀ - η) * b (u + v₀ - η)) * (b (2 * v₀) * b (v₀ - vk) * b (v₀ + vk)) -
        (b η * b (2 * v₀ - η)) * (b (u + v₀) * b (u + vk) * b (v₀ - vk)) +
        (b η * b (2 * v₀ + η)) * (b (u - v₀) * b (u + vk) * b (v₀ + vk)) -
        b (u - v₀) * b (u + v₀) * b (-(v₀ - vk) + η) * b (v₀ + vk + η) * b (2 * v₀) := by
    field_simp [h1, h2, h3, h4, h4', h5, h6]
  rw [hL, zero_mul]
  linear_combination hid

private lemma scalar_unwanted_D1 (η u v₀ vk : ℂ)
    (h1 : b (u - v₀) ≠ 0) (h2 : b (u + v₀) ≠ 0) (h3 : b (u + vk) ≠ 0)
    (h4 : b (2 * v₀) ≠ 0) (h5 : b (v₀ - vk) ≠ 0) (h6 : b (v₀ + vk) ≠ 0) :
    (b (u - v₀ + η) * b (u + v₀ + η)) / (b (u - v₀) * b (u + v₀) * b (u + vk)) +
      (b η * b (2 * v₀ - η)) / (b (2 * v₀) * b (u + v₀) * b (v₀ - vk)) -
      (b η * b (2 * v₀ + η)) / (b (2 * v₀) * b (u - v₀) * b (v₀ + vk)) =
    (b (vk - v₀ - η) * b (vk + v₀ - η)) / (b (u + vk) * b (vk - v₀) * b (vk + v₀)) := by
  rw [show vk - v₀ = -(v₀ - vk) by ring, b_neg, add_comm vk v₀]
  have hid :
      ((b (u - v₀ + η) * b (u + v₀ + η)) * (b (2 * v₀) * b (v₀ - vk) * b (v₀ + vk)) +
        (b η * b (2 * v₀ - η)) * (b (u - v₀) * b (u + vk) * b (v₀ + vk)) -
        (b η * b (2 * v₀ + η)) * (b (u + v₀) * b (u + vk) * b (v₀ - vk))) =
      -(b (u - v₀) * b (u + v₀) * b (-(v₀ - vk) - η) * b (v₀ + vk - η) * b (2 * v₀)) := by
    have h2v : Complex.exp (2 * v₀) = Complex.exp v₀ ^ 2 := exp_two_mul_te v₀
    simp only [b_eq_exp_sub, sub_eq_add_neg, Complex.exp_add, Complex.exp_neg, neg_add, neg_neg,
      h2v]
    field_simp [Complex.exp_ne_zero]
    ring
  have h4' : b (v₀ * 2) ≠ 0 := by rwa [mul_comm]
  have hden : b (u - v₀) * b (u + v₀) * b (u + vk) * b (2 * v₀) * b (v₀ - vk) * b (v₀ + vk) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4) h5) h6
  apply eq_of_sub_eq_zero
  apply mul_right_cancel₀ hden
  have hL :
      ((b (u - v₀ + η) * b (u + v₀ + η)) / (b (u - v₀) * b (u + v₀) * b (u + vk)) +
        (b η * b (2 * v₀ - η)) / (b (2 * v₀) * b (u + v₀) * b (v₀ - vk)) -
        (b η * b (2 * v₀ + η)) / (b (2 * v₀) * b (u - v₀) * b (v₀ + vk)) -
        (b (-(v₀ - vk) - η) * b (v₀ + vk - η)) / (b (u + vk) * (-b (v₀ - vk)) * b (v₀ + vk))) *
      (b (u - v₀) * b (u + v₀) * b (u + vk) * b (2 * v₀) * b (v₀ - vk) * b (v₀ + vk)) =
      (b (u - v₀ + η) * b (u + v₀ + η)) * (b (2 * v₀) * b (v₀ - vk) * b (v₀ + vk)) +
        (b η * b (2 * v₀ - η)) * (b (u - v₀) * b (u + vk) * b (v₀ + vk)) -
        (b η * b (2 * v₀ + η)) * (b (u + v₀) * b (u + vk) * b (v₀ - vk)) +
        b (u - v₀) * b (u + v₀) * b (-(v₀ - vk) - η) * b (v₀ + vk - η) * b (2 * v₀) := by
    field_simp [h1, h2, h3, h4, h4', h5, h6]
    ring
  rw [hL, zero_mul]
  linear_combination hid

private lemma scalar_unwanted_D2 (η u v₀ vk : ℂ)
    (h1 : b (u - v₀) ≠ 0) (h2 : b (u + v₀) ≠ 0) (h3 : b (u - vk) ≠ 0)
    (h4 : b (2 * v₀) ≠ 0) (h5 : b (v₀ - vk) ≠ 0) (h6 : b (v₀ + vk) ≠ 0) :
    -(b (u - v₀ + η) * b (u + v₀ + η)) / (b (u - v₀) * b (u + v₀) * b (u - vk)) -
      (b η * b (2 * v₀ - η)) / (b (2 * v₀) * b (u + v₀) * b (v₀ + vk)) +
      (b η * b (2 * v₀ + η)) / (b (2 * v₀) * b (u - v₀) * b (v₀ - vk)) =
    -(b (vk - v₀ + η) * b (vk + v₀ + η)) / (b (u - vk) * b (vk - v₀) * b (vk + v₀)) := by
  rw [show vk - v₀ = -(v₀ - vk) by ring, b_neg, add_comm vk v₀]
  have hid :
      (-(b (u - v₀ + η) * b (u + v₀ + η)) * (b (2 * v₀) * b (v₀ - vk) * b (v₀ + vk)) -
        (b η * b (2 * v₀ - η)) * (b (u - v₀) * b (u - vk) * b (v₀ - vk)) +
        (b η * b (2 * v₀ + η)) * (b (u + v₀) * b (u - vk) * b (v₀ + vk))) =
      b (u - v₀) * b (u + v₀) * b (-(v₀ - vk) + η) * b (v₀ + vk + η) * b (2 * v₀) := by
    have h2v : Complex.exp (2 * v₀) = Complex.exp v₀ ^ 2 := exp_two_mul_te v₀
    simp only [b_eq_exp_sub, sub_eq_add_neg, Complex.exp_add, Complex.exp_neg, neg_add, neg_neg,
      h2v]
    field_simp [Complex.exp_ne_zero]
    ring
  have h4' : b (v₀ * 2) ≠ 0 := by rwa [mul_comm]
  have hden : b (u - v₀) * b (u + v₀) * b (u - vk) * b (2 * v₀) * b (v₀ - vk) * b (v₀ + vk) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4) h5) h6
  apply eq_of_sub_eq_zero
  apply mul_right_cancel₀ hden
  have hL :
      (-(b (u - v₀ + η) * b (u + v₀ + η)) / (b (u - v₀) * b (u + v₀) * b (u - vk)) -
        (b η * b (2 * v₀ - η)) / (b (2 * v₀) * b (u + v₀) * b (v₀ + vk)) +
        (b η * b (2 * v₀ + η)) / (b (2 * v₀) * b (u - v₀) * b (v₀ - vk)) -
        -(b (-(v₀ - vk) + η) * b (v₀ + vk + η)) / (b (u - vk) * (-b (v₀ - vk)) * b (v₀ + vk))) *
      (b (u - v₀) * b (u + v₀) * b (u - vk) * b (2 * v₀) * b (v₀ - vk) * b (v₀ + vk)) =
      -(b (u - v₀ + η) * b (u + v₀ + η)) * (b (2 * v₀) * b (v₀ - vk) * b (v₀ + vk)) -
        (b η * b (2 * v₀ - η)) * (b (u - v₀) * b (u - vk) * b (v₀ - vk)) +
        (b η * b (2 * v₀ + η)) * (b (u + v₀) * b (u - vk) * b (v₀ + vk)) -
        b (u - v₀) * b (u + v₀) * b (-(v₀ - vk) + η) * b (v₀ + vk + η) * b (2 * v₀) := by
    field_simp [h1, h2, h3, h4, h4', h5, h6]
  rw [hL, zero_mul]
  linear_combination hid

private lemma prod_erase_zero {M : ℕ} (f : Fin (M + 1) → ℂ) :
    (∏ k ∈ Finset.univ.erase (0 : Fin (M + 1)), f k) = ∏ j : Fin M, f j.succ := by
  refine (Finset.prod_bij (M := ℂ) (s := (Finset.univ : Finset (Fin M)))
    (t := Finset.univ.erase (0 : Fin (M + 1))) (fun l _ ↦ l.succ) ?_ ?_ ?_
    (fun _ _ ↦ rfl)).symm
  · intro l _; exact Finset.mem_erase.mpr ⟨Fin.succ_ne_zero l, Finset.mem_univ _⟩
  · intro l₁ _ l₂ _ h; exact Fin.succ_inj.mp h
  · intro l hl
    obtain ⟨l', hl'⟩ := Fin.exists_succ_eq.mpr (Finset.mem_erase.mp hl).1
    exact ⟨l', Finset.mem_univ _, hl'⟩

private lemma prod_erase_succ {M : ℕ} (f : Fin (M + 1) → ℂ) (k : Fin M) :
    (∏ l ∈ Finset.univ.erase k.succ, f l) =
      f 0 * (∏ l ∈ Finset.univ.erase k, f l.succ) := by
  have h0mem : (0 : Fin (M + 1)) ∈ Finset.univ.erase k.succ :=
    Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero k).symm, Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase _ _ h0mem]
  congr 1
  refine (Finset.prod_bij (M := ℂ) (s := Finset.univ.erase k)
    (t := (Finset.univ.erase k.succ).erase 0) (fun l _ ↦ l.succ) ?_ ?_ ?_
    (fun _ _ ↦ rfl)).symm
  · intro l hl
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hl ⊢
    exact ⟨Fin.succ_ne_zero l, Fin.succ_inj.ne.mpr hl⟩
  · intro l₁ _ l₂ _ h; exact Fin.succ_inj.mp h
  · intro l hl
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hl
    obtain ⟨l', hl'⟩ := Fin.exists_succ_eq.mpr hl.1
    refine ⟨l', Finset.mem_erase.mpr ⟨fun h ↦ hl.2 ?_, Finset.mem_univ _⟩, hl'⟩
    rw [← hl', h]

private lemma unwantedA_rec (η u ξ_minus : ℂ) {N M : ℕ} (t : Fin N → ℂ)
    (v : Fin (M + 1) → ℂ) (k : Fin M)
    (h1 : b (u - v 0) ≠ 0) (h2 : b (u + v 0) ≠ 0)
    (h3 : b (u - v k.succ) ≠ 0) (h4 : b (u + v k.succ) ≠ 0)
    (h5 : b (2 * v 0) ≠ 0) (_h6 : b (2 * v k.succ) ≠ 0)
    (h7 : b (v 0 - v k.succ) ≠ 0) (h8 : b (v 0 + v k.succ) ≠ 0) :
    alphaA η u (v 0) * unwantedA η u ξ_minus t (Fin.tail v) k +
      (b η * b (2 * v 0 - η) / (b (2 * v 0) * b (u - v 0))) *
        unwantedA η (v 0) ξ_minus t (Fin.tail v) k -
      (b η / (b (2 * v 0) * b (u + v 0))) *
        unwantedDTilde η (v 0) ξ_minus t (Fin.tail v) k =
    unwantedA η u ξ_minus t v k.succ := by
  have herase := prod_erase_succ (fun l ↦ alphaA η (v k.succ) (v l)) k
  have heraseD := prod_erase_succ (fun l ↦ alphaD η (v k.succ) (v l)) k
  dsimp only [unwantedA, unwantedDTilde, Fin.tail] at herase heraseD ⊢
  rw [herase, heraseD]
  have s1 := scalar_unwanted_A1 η u (v 0) (v k.succ) h1 h2 h3 h5 h7 h8
  have s2 := scalar_unwanted_A2 η u (v 0) (v k.succ) h1 h2 h4 h5 h7 h8
  simp only [alphaA, alphaD] at s1 s2 ⊢
  linear_combination
    ((b η * b (2 * v k.succ - η) / b (2 * v k.succ)) * vacEigA η (v k.succ) ξ_minus t *
      ∏ l ∈ Finset.univ.erase k,
        b (v k.succ - v l.succ - η) * b (v k.succ + v l.succ - η) /
          (b (v k.succ - v l.succ) * b (v k.succ + v l.succ))) * s1 +
    ((b η / b (2 * v k.succ)) * vacEigDTilde η (v k.succ) ξ_minus t *
      ∏ l ∈ Finset.univ.erase k,
        b (v k.succ - v l.succ + η) * b (v k.succ + v l.succ + η) /
          (b (v k.succ - v l.succ) * b (v k.succ + v l.succ))) * s2

private lemma unwantedDTilde_rec (η u ξ_minus : ℂ) {N M : ℕ} (t : Fin N → ℂ)
    (v : Fin (M + 1) → ℂ) (k : Fin M)
    (h1 : b (u - v 0) ≠ 0) (h2 : b (u + v 0) ≠ 0)
    (h3 : b (u - v k.succ) ≠ 0) (h4 : b (u + v k.succ) ≠ 0)
    (h5 : b (2 * v 0) ≠ 0) (_h6 : b (2 * v k.succ) ≠ 0)
    (h7 : b (v 0 - v k.succ) ≠ 0) (h8 : b (v 0 + v k.succ) ≠ 0) :
    alphaD η u (v 0) * unwantedDTilde η u ξ_minus t (Fin.tail v) k +
      (b η * b (2 * u + η) * b (2 * v 0 - η) / (b (u + v 0) * b (2 * v 0))) *
        unwantedA η (v 0) ξ_minus t (Fin.tail v) k -
      (b η * b (2 * u + η) / (b (u - v 0) * b (2 * v 0))) *
        unwantedDTilde η (v 0) ξ_minus t (Fin.tail v) k =
    unwantedDTilde η u ξ_minus t v k.succ := by
  have herase := prod_erase_succ (fun l ↦ alphaA η (v k.succ) (v l)) k
  have heraseD := prod_erase_succ (fun l ↦ alphaD η (v k.succ) (v l)) k
  dsimp only [unwantedA, unwantedDTilde, Fin.tail] at herase heraseD ⊢
  rw [herase, heraseD]
  have s1 := scalar_unwanted_D1 η u (v 0) (v k.succ) h1 h2 h4 h5 h7 h8
  have s2 := scalar_unwanted_D2 η u (v 0) (v k.succ) h1 h2 h3 h5 h7 h8
  simp only [alphaA, alphaD] at s1 s2 ⊢
  linear_combination
    ((b η * b (2 * u + η) * b (2 * v k.succ - η) / b (2 * v k.succ)) *
        vacEigA η (v k.succ) ξ_minus t *
      ∏ l ∈ Finset.univ.erase k,
        b (v k.succ - v l.succ - η) * b (v k.succ + v l.succ - η) /
          (b (v k.succ - v l.succ) * b (v k.succ + v l.succ))) * s1 +
    ((b η * b (2 * u + η) / b (2 * v k.succ)) * vacEigDTilde η (v k.succ) ξ_minus t *
      ∏ l ∈ Finset.univ.erase k,
        b (v k.succ - v l.succ + η) * b (v k.succ + v l.succ + η) /
          (b (v k.succ - v l.succ) * b (v k.succ + v l.succ))) * s2

/-- Off-shell Bethe state with the $j$-th rapidity omitted:
$\lvert v_1 \cdots \hat{v}_j \cdots v_M \rangle$. -/
@[expose] noncomputable def offShellBetheStateErase (η ξ : ℂ) {N : ℕ} (t : Fin N → ℂ) :
    {M : ℕ} → (Fin M → ℂ) → Fin M → SpinChainHilbert N
  | 0, _, j => Fin.elim0 j
  | _ + 1, v, j => offShellBetheState η ξ t (Fin.removeNth j v)

/-- Off-shell actions of $\mathcal{A}(u)$ and $\tilde{\mathcal{D}}(u)$ on
$\lvert v_1 \cdots v_M \rangle = \mathcal{B}(v_1)\cdots\mathcal{B}(v_M)\Omega_+$. -/
theorem doubleA_and_doubleDTilde_offShellBetheState (η u ξ_minus : ℂ) {N M : ℕ}
    (t : Fin N → ℂ) (v : Fin M → ℂ)
    (hu : b (2 * u) ≠ 0)
    (hv2 : ∀ j : Fin M, b (2 * v j) ≠ 0)
    (huv1 : ∀ j : Fin M, b (u - v j) ≠ 0)
    (huv2 : ∀ j : Fin M, b (u + v j) ≠ 0)
    (huv3 : ∀ j : Fin M, b (u - v j + η) ≠ 0)
    (huv4 : ∀ j : Fin M, b (u - v j - η) ≠ 0)
    (huv5 : ∀ j : Fin M, b (u + v j - η) ≠ 0)
    (hvv1 : ∀ i j : Fin M, i ≠ j → b (v i - v j) ≠ 0)
    (hvv2 : ∀ i j : Fin M, i ≠ j → b (v i + v j) ≠ 0)
    (hvv3 : ∀ i j : Fin M, i ≠ j → b (v i - v j + η) ≠ 0)
    (hvv4 : ∀ i j : Fin M, i ≠ j → b (v i - v j - η) ≠ 0)
    (hvv5 : ∀ i j : Fin M, i ≠ j → b (v i + v j - η) ≠ 0) :
    doubleA η u ξ_minus t *ᵥ offShellBetheState η ξ_minus t v =
      (vacEigA η u ξ_minus t * ∏ j : Fin M, alphaA η u (v j)) •
        offShellBetheState η ξ_minus t v +
      ∑ j : Fin M, unwantedA η u ξ_minus t v j •
        (doubleB η u ξ_minus t *ᵥ offShellBetheStateErase η ξ_minus t v j) ∧
    doubleDTilde η u ξ_minus t *ᵥ offShellBetheState η ξ_minus t v =
      (vacEigDTilde η u ξ_minus t * ∏ j : Fin M, alphaD η u (v j)) •
        offShellBetheState η ξ_minus t v +
      ∑ j : Fin M, unwantedDTilde η u ξ_minus t v j •
        (doubleB η u ξ_minus t *ᵥ offShellBetheStateErase η ξ_minus t v j) := by
  induction M generalizing u with
  | zero =>
    simp [offShellBetheState_zero, vacEigA, vacEigDTilde,
      doubleA_omegaPlusVec η u ξ_minus t, doubleDTilde_omegaPlusVec η u ξ_minus t]
  | succ M ih =>
    let v' := Fin.tail v
    have hv2' : ∀ j : Fin M, b (2 * v' j) ≠ 0 := fun j ↦ hv2 j.succ
    have hvv1' : ∀ i j : Fin M, i ≠ j → b (v' i - v' j) ≠ 0 :=
      fun i j h ↦ hvv1 i.succ j.succ (Fin.succ_inj.ne.mpr h)
    have hvv2' : ∀ i j : Fin M, i ≠ j → b (v' i + v' j) ≠ 0 :=
      fun i j h ↦ hvv2 i.succ j.succ (Fin.succ_inj.ne.mpr h)
    have hvv3' : ∀ i j : Fin M, i ≠ j → b (v' i - v' j + η) ≠ 0 :=
      fun i j h ↦ hvv3 i.succ j.succ (Fin.succ_inj.ne.mpr h)
    have hvv4' : ∀ i j : Fin M, i ≠ j → b (v' i - v' j - η) ≠ 0 :=
      fun i j h ↦ hvv4 i.succ j.succ (Fin.succ_inj.ne.mpr h)
    have hvv5' : ∀ i j : Fin M, i ≠ j → b (v' i + v' j - η) ≠ 0 :=
      fun i j h ↦ hvv5 i.succ j.succ (Fin.succ_inj.ne.mpr h)
    have ih_u := ih u v' hu hv2' (fun j ↦ huv1 j.succ) (fun j ↦ huv2 j.succ)
      (fun j ↦ huv3 j.succ) (fun j ↦ huv4 j.succ) (fun j ↦ huv5 j.succ)
      hvv1' hvv2' hvv3' hvv4' hvv5'
    have ih_v0 := ih (v 0) v' (hv2 0) hv2'
      (fun j ↦ hvv1 0 j.succ (Fin.succ_ne_zero j).symm)
      (fun j ↦ hvv2 0 j.succ (Fin.succ_ne_zero j).symm)
      (fun j ↦ hvv3 0 j.succ (Fin.succ_ne_zero j).symm)
      (fun j ↦ hvv4 0 j.succ (Fin.succ_ne_zero j).symm)
      (fun j ↦ hvv5 0 j.succ (Fin.succ_ne_zero j).symm)
      hvv1' hvv2' hvv3' hvv4' hvv5'
    have hcomm_0 : ∀ k : Fin M,
        doubleB η u ξ_minus t *ᵥ (doubleB η (v 0) ξ_minus t *ᵥ
          offShellBetheStateErase η ξ_minus t v' k) =
        doubleB η u ξ_minus t *ᵥ offShellBetheStateErase η ξ_minus t v k.succ := by
      intro k
      have hrem : offShellBetheStateErase η ξ_minus t v k.succ =
          doubleB η (v 0) ξ_minus t *ᵥ offShellBetheStateErase η ξ_minus t v' k := by
        cases M with
        | zero => exact Fin.elim0 k
        | succ M' =>
          dsimp only [offShellBetheStateErase]
          rw [offShellBetheState_succ]
          have h0 : Fin.removeNth k.succ v 0 = v 0 := rfl
          rw [h0, fin_tail_removeNth_succ k v]
      rw [hrem]
    have hcomm_B : ∀ k : Fin M,
        doubleB η (v 0) ξ_minus t *ᵥ (doubleB η u ξ_minus t *ᵥ
          offShellBetheStateErase η ξ_minus t v' k) =
        doubleB η u ξ_minus t *ᵥ offShellBetheStateErase η ξ_minus t v k.succ := by
      intro k
      have h1 : doubleB η (v 0) ξ_minus t *ᵥ
          (doubleB η u ξ_minus t *ᵥ offShellBetheStateErase η ξ_minus t v' k) =
          (doubleB η (v 0) ξ_minus t * doubleB η u ξ_minus t) *ᵥ
            offShellBetheStateErase η ξ_minus t v' k := Matrix.mulVec_mulVec _ _ _
      have h2 : doubleB η u ξ_minus t *ᵥ
          (doubleB η (v 0) ξ_minus t *ᵥ offShellBetheStateErase η ξ_minus t v' k) =
          (doubleB η u ξ_minus t * doubleB η (v 0) ξ_minus t) *ᵥ
            offShellBetheStateErase η ξ_minus t v' k := Matrix.mulVec_mulVec _ _ _
      rw [← hcomm_0 k, h1, h2, doubleB_comm η ξ_minus (v 0) u t]
    have herase0_v :
        offShellBetheStateErase η ξ_minus t v 0 = offShellBetheState η ξ_minus t v' := by
      dsimp only [offShellBetheStateErase]
      rw [Fin.removeNth_zero]
    have mulVec_sum : ∀ (s : Finset (Fin M))
        (f : Fin M → (Fin N → Fin 2) → ℂ) (Op : QuantumOp N),
        Op *ᵥ ∑ i ∈ s, f i = ∑ i ∈ s, Op *ᵥ f i := by
      intro s f Op
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, Matrix.mulVec_add, ih]
    constructor
    · rw [offShellBetheState_succ]
      have hmulA : doubleA η u ξ_minus t *ᵥ
          (doubleB η (v 0) ξ_minus t *ᵥ offShellBetheState η ξ_minus t v') =
          (doubleA η u ξ_minus t * doubleB η (v 0) ξ_minus t) *ᵥ
            offShellBetheState η ξ_minus t v' := Matrix.mulVec_mulVec _ _ _
      rw [hmulA, doubleA_mul_doubleB_dtilde η ξ_minus u (v 0) t (huv1 0) (huv2 0) (hv2 0),
        Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        Matrix.smul_mulVec, ← Matrix.mulVec_mulVec (offShellBetheState η ξ_minus t v'),
        ← Matrix.mulVec_mulVec (offShellBetheState η ξ_minus t v'),
        ← Matrix.mulVec_mulVec (offShellBetheState η ξ_minus t v'),
        ih_u.1, ih_v0.1, ih_v0.2]
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, mulVec_sum,
        hcomm_B, hcomm_0, Fin.prod_univ_succ, Fin.sum_univ_succ, herase0_v,
        smul_add, Finset.smul_sum, smul_smul]
      have huw0 : unwantedA η u ξ_minus t v 0 =
          (b η * b (2 * v 0 - η) / (b (2 * v 0) * b (u - v 0))) *
            (vacEigA η (v 0) ξ_minus t * ∏ j : Fin M, alphaA η (v 0) (v' j)) -
          (b η / (b (2 * v 0) * b (u + v 0))) *
            (vacEigDTilde η (v 0) ξ_minus t * ∏ j : Fin M, alphaD η (v 0) (v' j)) := by
        simp only [unwantedA, prod_erase_zero]; dsimp [v', Fin.tail]; ring
      rw [huw0]
      have hrearr :
          ((alphaA η u (v 0) * (vacEigA η u ξ_minus t * ∏ j : Fin M, alphaA η u (v' j))) •
              (doubleB η (v 0) ξ_minus t *ᵥ offShellBetheState η ξ_minus t v') +
            ∑ x : Fin M, (alphaA η u (v 0) * unwantedA η u ξ_minus t v' x) •
              (doubleB η u ξ_minus t *ᵥ offShellBetheStateErase η ξ_minus t v x.succ)) +
            (((b η * b (2 * v 0 - η) / (b (2 * v 0) * b (u - v 0))) *
                (vacEigA η (v 0) ξ_minus t * ∏ j : Fin M, alphaA η (v 0) (v' j))) •
                (doubleB η u ξ_minus t *ᵥ offShellBetheState η ξ_minus t v') +
              ∑ x : Fin M, ((b η * b (2 * v 0 - η) / (b (2 * v 0) * b (u - v 0))) *
                unwantedA η (v 0) ξ_minus t v' x) •
                (doubleB η u ξ_minus t *ᵥ offShellBetheStateErase η ξ_minus t v x.succ)) -
            (((b η / (b (2 * v 0) * b (u + v 0))) *
                (vacEigDTilde η (v 0) ξ_minus t * ∏ j : Fin M, alphaD η (v 0) (v' j))) •
                (doubleB η u ξ_minus t *ᵥ offShellBetheState η ξ_minus t v') +
              ∑ x : Fin M, ((b η / (b (2 * v 0) * b (u + v 0))) *
                unwantedDTilde η (v 0) ξ_minus t v' x) •
                (doubleB η u ξ_minus t *ᵥ offShellBetheStateErase η ξ_minus t v x.succ)) =
          (alphaA η u (v 0) * (vacEigA η u ξ_minus t * ∏ j : Fin M, alphaA η u (v' j))) •
              (doubleB η (v 0) ξ_minus t *ᵥ offShellBetheState η ξ_minus t v') +
            ((((b η * b (2 * v 0 - η) / (b (2 * v 0) * b (u - v 0))) *
                  (vacEigA η (v 0) ξ_minus t * ∏ j : Fin M, alphaA η (v 0) (v' j))) •
                  (doubleB η u ξ_minus t *ᵥ offShellBetheState η ξ_minus t v') -
                ((b η / (b (2 * v 0) * b (u + v 0))) *
                  (vacEigDTilde η (v 0) ξ_minus t * ∏ j : Fin M, alphaD η (v 0) (v' j))) •
                  (doubleB η u ξ_minus t *ᵥ offShellBetheState η ξ_minus t v')) +
              (∑ x : Fin M, (alphaA η u (v 0) * unwantedA η u ξ_minus t v' x) •
                  (doubleB η u ξ_minus t *ᵥ offShellBetheStateErase η ξ_minus t v x.succ) +
                ∑ x : Fin M,
                  ((b η * b (2 * v 0 - η) / (b (2 * v 0) * b (u - v 0))) *
                    unwantedA η (v 0) ξ_minus t v' x) •
                  (doubleB η u ξ_minus t *ᵥ offShellBetheStateErase η ξ_minus t v x.succ) -
                ∑ x : Fin M, ((b η / (b (2 * v 0) * b (u + v 0))) *
                  unwantedDTilde η (v 0) ξ_minus t v' x) •
                  (doubleB η u ξ_minus t *ᵥ offShellBetheStateErase η ξ_minus t v x.succ))) := by
        abel
      rw [hrearr, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      have hsucc_sum : (∑ k : Fin M,
          ((alphaA η u (v 0) * unwantedA η u ξ_minus t v' k) •
              (doubleB η u ξ_minus t *ᵥ offShellBetheStateErase η ξ_minus t v k.succ) +
            ((b η * b (2 * v 0 - η) / (b (2 * v 0) * b (u - v 0))) *
              unwantedA η (v 0) ξ_minus t v' k) •
              (doubleB η u ξ_minus t *ᵥ offShellBetheStateErase η ξ_minus t v k.succ) -
            ((b η / (b (2 * v 0) * b (u + v 0))) *
              unwantedDTilde η (v 0) ξ_minus t v' k) •
              (doubleB η u ξ_minus t *ᵥ offShellBetheStateErase η ξ_minus t v k.succ))) =
          ∑ k : Fin M, unwantedA η u ξ_minus t v k.succ •
            (doubleB η u ξ_minus t *ᵥ offShellBetheStateErase η ξ_minus t v k.succ) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← add_smul, ← sub_smul, unwantedA_rec η u ξ_minus t v k (huv1 0) (huv2 0)
          (huv1 k.succ) (huv2 k.succ) (hv2 0) (hv2 k.succ)
          (hvv1 0 k.succ (Fin.succ_ne_zero k).symm) (hvv2 0 k.succ (Fin.succ_ne_zero k).symm)]
      have hlead :
          (alphaA η u (v 0) * (vacEigA η u ξ_minus t * ∏ j : Fin M, alphaA η u (v' j))) •
              (doubleB η (v 0) ξ_minus t *ᵥ offShellBetheState η ξ_minus t v') =
            (vacEigA η u ξ_minus t * (alphaA η u (v 0) * ∏ j : Fin M, alphaA η u (v' j))) •
              (doubleB η (v 0) ξ_minus t *ᵥ offShellBetheState η ξ_minus t v') := by
        congr 1; ring
      rw [hsucc_sum, hlead, ← sub_smul]
      rfl
    · rw [offShellBetheState_succ]
      have hmulB : doubleDTilde η u ξ_minus t *ᵥ
          (doubleB η (v 0) ξ_minus t *ᵥ offShellBetheState η ξ_minus t v') =
          (doubleDTilde η u ξ_minus t *
            (doubleB η (v 0) ξ_minus t : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ)) *ᵥ
            offShellBetheState η ξ_minus t v' :=
        Matrix.mulVec_mulVec (M := doubleDTilde η u ξ_minus t)
          (N := (doubleB η (v 0) ξ_minus t : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ))
          (offShellBetheState η ξ_minus t v')
      rw [hmulB, doubleDTilde_mul_doubleB η ξ_minus u (v 0) t (huv1 0) (huv2 0) (hv2 0),
        Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        Matrix.smul_mulVec, ← Matrix.mulVec_mulVec (offShellBetheState η ξ_minus t v'),
        ← Matrix.mulVec_mulVec (offShellBetheState η ξ_minus t v'),
        ← Matrix.mulVec_mulVec (offShellBetheState η ξ_minus t v'),
        ih_u.2, ih_v0.1, ih_v0.2]
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul,
        mulVec_sum, hcomm_B, hcomm_0, Fin.prod_univ_succ, Fin.sum_univ_succ,
        herase0_v, smul_add, Finset.smul_sum, smul_smul]
      have huw0D : unwantedDTilde η u ξ_minus t v 0 =
          (b η * b (2 * u + η) * b (2 * v 0 - η) / (b (u + v 0) * b (2 * v 0))) *
            (vacEigA η (v 0) ξ_minus t * ∏ j : Fin M, alphaA η (v 0) (v' j)) -
          (b η * b (2 * u + η) / (b (u - v 0) * b (2 * v 0))) *
            (vacEigDTilde η (v 0) ξ_minus t * ∏ j : Fin M, alphaD η (v 0) (v' j)) := by
        simp only [unwantedDTilde, prod_erase_zero]; dsimp [v', Fin.tail]; ring
      change ((alphaD η u (v 0) *
          (vacEigDTilde η u ξ_minus t * ∏ j : Fin M, alphaD η u (v' j))) •
          (doubleB η (v 0) ξ_minus t *ᵥ offShellBetheState η ξ_minus t v') +
          ∑ x : Fin M, (alphaD η u (v 0) * unwantedDTilde η u ξ_minus t v' x) •
            (doubleB η u ξ_minus t *ᵥ offShellBetheStateErase η ξ_minus t v x.succ)) + _ - _ = _
      rw [huw0D]
      have hrearrD :
          ((alphaD η u (v 0) *
              (vacEigDTilde η u ξ_minus t * ∏ j : Fin M, alphaD η u (v' j))) •
              (doubleB η (v 0) ξ_minus t *ᵥ offShellBetheState η ξ_minus t v') +
            ∑ x : Fin M, (alphaD η u (v 0) * unwantedDTilde η u ξ_minus t v' x) •
              (doubleB η u ξ_minus t *ᵥ offShellBetheStateErase η ξ_minus t v x.succ)) +
            (((b η * b (2 * u + η) * b (2 * v 0 - η) / (b (u + v 0) * b (2 * v 0))) *
                (vacEigA η (v 0) ξ_minus t * ∏ j : Fin M, alphaA η (v 0) (v' j))) •
                (doubleB η u ξ_minus t *ᵥ offShellBetheState η ξ_minus t v') +
              ∑ x : Fin M, ((b η * b (2 * u + η) * b (2 * v 0 - η) / (b (u + v 0) * b (2 * v 0))) *
                unwantedA η (v 0) ξ_minus t v' x) •
                (doubleB η u ξ_minus t *ᵥ offShellBetheStateErase η ξ_minus t v x.succ)) -
            (((b η * b (2 * u + η) / (b (u - v 0) * b (2 * v 0))) *
                (vacEigDTilde η (v 0) ξ_minus t * ∏ j : Fin M, alphaD η (v 0) (v' j))) •
                (doubleB η u ξ_minus t *ᵥ offShellBetheState η ξ_minus t v') +
              ∑ x : Fin M, ((b η * b (2 * u + η) / (b (u - v 0) * b (2 * v 0))) *
                unwantedDTilde η (v 0) ξ_minus t v' x) •
                (doubleB η u ξ_minus t *ᵥ offShellBetheStateErase η ξ_minus t v x.succ)) =
          (alphaD η u (v 0) *
              (vacEigDTilde η u ξ_minus t * ∏ j : Fin M, alphaD η u (v' j))) •
              (doubleB η (v 0) ξ_minus t *ᵥ offShellBetheState η ξ_minus t v') +
            ((((b η * b (2 * u + η) * b (2 * v 0 - η) / (b (u + v 0) * b (2 * v 0))) *
                  (vacEigA η (v 0) ξ_minus t * ∏ j : Fin M, alphaA η (v 0) (v' j))) •
                  (doubleB η u ξ_minus t *ᵥ offShellBetheState η ξ_minus t v') -
                ((b η * b (2 * u + η) / (b (u - v 0) * b (2 * v 0))) *
                  (vacEigDTilde η (v 0) ξ_minus t * ∏ j : Fin M, alphaD η (v 0) (v' j))) •
                  (doubleB η u ξ_minus t *ᵥ offShellBetheState η ξ_minus t v')) +
              (∑ x : Fin M, (alphaD η u (v 0) * unwantedDTilde η u ξ_minus t v' x) •
                  (doubleB η u ξ_minus t *ᵥ offShellBetheStateErase η ξ_minus t v x.succ) +
                ∑ x : Fin M, ((b η * b (2 * u + η) * b (2 * v 0 - η) /
                    (b (u + v 0) * b (2 * v 0))) * unwantedA η (v 0) ξ_minus t v' x) •
                  (doubleB η u ξ_minus t *ᵥ offShellBetheStateErase η ξ_minus t v x.succ) -
                ∑ x : Fin M, ((b η * b (2 * u + η) / (b (u - v 0) * b (2 * v 0))) *
                  unwantedDTilde η (v 0) ξ_minus t v' x) •
                  (doubleB η u ξ_minus t *ᵥ offShellBetheStateErase η ξ_minus t v x.succ))) := by
        abel
      rw [hrearrD, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      have hsucc_sumD : (∑ k : Fin M,
          ((alphaD η u (v 0) * unwantedDTilde η u ξ_minus t v' k) •
              (doubleB η u ξ_minus t *ᵥ offShellBetheStateErase η ξ_minus t v k.succ) +
            ((b η * b (2 * u + η) * b (2 * v 0 - η) / (b (u + v 0) * b (2 * v 0))) *
              unwantedA η (v 0) ξ_minus t v' k) •
              (doubleB η u ξ_minus t *ᵥ offShellBetheStateErase η ξ_minus t v k.succ) -
            ((b η * b (2 * u + η) / (b (u - v 0) * b (2 * v 0))) *
              unwantedDTilde η (v 0) ξ_minus t v' k) •
              (doubleB η u ξ_minus t *ᵥ offShellBetheStateErase η ξ_minus t v k.succ))) =
          ∑ k : Fin M, unwantedDTilde η u ξ_minus t v k.succ •
            (doubleB η u ξ_minus t *ᵥ offShellBetheStateErase η ξ_minus t v k.succ) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← add_smul, ← sub_smul, unwantedDTilde_rec η u ξ_minus t v k (huv1 0) (huv2 0)
          (huv1 k.succ) (huv2 k.succ) (hv2 0) (hv2 k.succ)
          (hvv1 0 k.succ (Fin.succ_ne_zero k).symm) (hvv2 0 k.succ (Fin.succ_ne_zero k).symm)]
      have hleadD : (alphaD η u (v 0) *
          (vacEigDTilde η u ξ_minus t * ∏ j : Fin M, alphaD η u (v' j))) •
          (doubleB η (v 0) ξ_minus t *ᵥ offShellBetheState η ξ_minus t v') =
          (vacEigDTilde η u ξ_minus t * (alphaD η u (v 0) * ∏ j : Fin M, alphaD η u (v' j))) •
            (doubleB η (v 0) ξ_minus t *ᵥ offShellBetheState η ξ_minus t v') := by
        congr 1; ring
      rw [hsucc_sumD, hleadD, ← sub_smul]
      rfl

/-! ### Off-Shell and On-Shell Transfer Matrix Eigenvalue Theorems -/

/-- Exact diagonal eigenvalue $\Lambda_{\mathrm{exact}}(u)$ of $t(u, \xi_+, \xi_-)$ on
$\lvert v_1 \cdots v_M \rangle$ built on $\Omega_+ = e_+^{\otimes N}$. -/
@[expose] noncomputable def exactTransferEigenvalue (η u ξ_plus ξ_minus : ℂ) {N M : ℕ}
    (t : Fin N → ℂ) (v : Fin M → ℂ) : ℂ :=
  (b (2 * u + η) / b (2 * u)) * b (u + ξ_plus - η / 2) * vacEigA η u ξ_minus t *
      (∏ j : Fin M, alphaA η u (v j)) -
    (1 / b (2 * u)) * b (u - ξ_plus + η / 2) * vacEigDTilde η u ξ_minus t *
      (∏ j : Fin M, alphaD η u (v j))

/-- On-shell Bethe equation numerator for rapidity $v_j$ derived from the exact transfer matrix
action on $\mathcal{B}(v_1)\cdots\mathcal{B}(v_M)\Omega_+$. -/
@[expose] def exactBetheCondition (η ξ_plus ξ_minus : ℂ) {N M : ℕ}
    (t : Fin N → ℂ) (v : Fin M → ℂ) (j : Fin M) : Prop :=
  b (2 * v j - η) * b (v j + ξ_plus - η / 2) * vacEigA η (v j) ξ_minus t *
      (∏ k ∈ Finset.univ.erase j, alphaA η (v j) (v k)) +
    b (v j - ξ_plus + η / 2) * vacEigDTilde η (v j) ξ_minus t *
      (∏ k ∈ Finset.univ.erase j, alphaD η (v j) (v k)) = 0

/-- Equivalence between `exactBetheCondition` and `exactBetheEquation` under generic
non-vanishing hypotheses. -/
theorem exactBetheCondition_iff_exactBetheEquation (η ξ_plus ξ_minus : ℂ) {N M : ℕ}
    (t : Fin N → ℂ) (v : Fin M → ℂ) (j : Fin M)
    (h2vm : b (2 * v j - η) ≠ 0)
    (hξp : b (v j - ξ_plus + η / 2) ≠ 0) (hξm : b (v j - ξ_minus + η / 2) ≠ 0)
    (ht1 : ∀ i : Fin N, b (v j - t i) ≠ 0) (ht2 : ∀ i : Fin N, b (-v j - t i + η) ≠ 0)
    (hv1 : ∀ k ∈ Finset.univ.erase j, b (v j - v k) ≠ 0)
    (hv2 : ∀ k ∈ Finset.univ.erase j, b (v j + v k) ≠ 0)
    (hv3 : ∀ k ∈ Finset.univ.erase j, b (v j - v k - η) ≠ 0)
    (hv4 : ∀ k ∈ Finset.univ.erase j, b (v j + v k - η) ≠ 0) :
    exactBetheCondition η ξ_plus ξ_minus t v j ↔
      exactBetheEquation η ξ_plus ξ_minus t v j := by
  set E := Finset.univ.erase j
  have hp_t1 : (∏ i : Fin N, b (v j - t i)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ ht1 i
  have hp_t2 : (∏ i : Fin N, b (-v j - t i + η)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ ht2 i
  have hp_v1 := Finset.prod_ne_zero_iff.mpr hv1
  have hp_v2 := Finset.prod_ne_zero_iff.mpr hv2
  have hp_v3 := Finset.prod_ne_zero_iff.mpr hv3
  have hp_v4 := Finset.prod_ne_zero_iff.mpr hv4
  set Pξp := b (v j + ξ_plus - η / 2)
  set Pξm := b (v j + ξ_minus - η / 2)
  set Qξp := b (v j - ξ_plus + η / 2)
  set Qξm := b (v j - ξ_minus + η / 2)
  set Pt_num := (∏ i : Fin N, b (v j - t i + η)) * (∏ i : Fin N, b (-v j - t i))
  set Pt_den := (∏ i : Fin N, b (v j - t i)) * (∏ i : Fin N, b (-v j - t i + η))
  set Pv_plus := (∏ k ∈ E, b (v j - v k + η)) * (∏ k ∈ E, b (v j + v k + η))
  set Pv_minus := (∏ k ∈ E, b (v j - v k - η)) * (∏ k ∈ E, b (v j + v k - η))
  set Pv_zero := (∏ k ∈ E, b (v j - v k)) * (∏ k ∈ E, b (v j + v k))
  have hxi : v j - η / 2 + ξ_minus = v j + ξ_minus - η / 2 := by ring
  have hcond : exactBetheCondition η ξ_plus ξ_minus t v j ↔
      b (2 * v j - η) * (Pξp * Pξm * Pt_num * Pv_minus - Qξp * Qξm * Pt_den * Pv_plus) /
        Pv_zero = 0 := by
    rw [exactBetheCondition, vacEigA, vacEigDTilde_eq, hxi]
    simp only [alphaA, alphaD, Finset.prod_div_distrib, Finset.prod_mul_distrib]
    have hLHS :
        b (2 * v j - η) * Pξp * (Pξm * (∏ i, b (v j - t i + η)) * ∏ i, b (-v j - t i)) *
            (Pv_minus / Pv_zero) +
          Qξp * (-b (2 * v j - η) * Qξm * (∏ i, b (-v j - t i + η)) * ∏ i, b (v j - t i)) *
            (Pv_plus / Pv_zero) =
          b (2 * v j - η) * (Pξp * Pξm * Pt_num * Pv_minus - Qξp * Qξm * Pt_den * Pv_plus) /
            Pv_zero := by
      simp only [Pt_num, Pt_den, Pv_plus, Pv_minus, Pv_zero]
      field_simp [hp_v1, hp_v2]
      ring
    dsimp only [E, Pξp, Pξm, Qξp, Qξm, Pt_num, Pt_den, Pv_plus, Pv_minus, Pv_zero] at hLHS ⊢
    rw [hLHS]
  rw [hcond, div_eq_zero_iff, or_iff_left (mul_ne_zero hp_v1 hp_v2), mul_eq_zero,
    or_iff_right h2vm, sub_eq_zero]
  simp only [exactBetheEquation_def, exactBetheLHS_def, exactSiteFactor_def,
    boundaryFactor_def, betheRHS_def, rapidityFactor_def,
    Finset.prod_div_distrib, Finset.prod_mul_distrib]
  have heq :
      (Pξp * Pξm / (Qξp * Qξm)) * (Pt_num / Pt_den) = Pv_plus / Pv_minus ↔
        Pξp * Pξm * Pt_num * Pv_minus = Qξp * Qξm * Pt_den * Pv_plus := by
    rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero (mul_ne_zero hξp hξm)
      (mul_ne_zero hp_t1 hp_t2)) (mul_ne_zero hp_v3 hp_v4)]
    constructor <;> intro h <;> linear_combination h
  simpa [Pξp, Pξm, Qξp, Qξm, Pt_num, Pt_den, Pv_plus, Pv_minus, E] using heq.symm

/-- Exact hyperbolic residue coefficient $\Lambda_m = \lim_{u \to v_m} b(u - v_m)
\Lambda_{\mathrm{exact}}(u)$ of `exactTransferEigenvalue` (`ReflectingBC12.tex`, Section 2.2,
lines 251 & 261–275). -/
@[expose] noncomputable def exactTransferResidue (η ξ_plus ξ_minus : ℂ) {N M : ℕ}
    (t : Fin N → ℂ) (v : Fin M → ℂ) (m : Fin M) : ℂ :=
  -(b (2 * v m + η) / b (2 * v m)) * b (v m + ξ_plus - η / 2) * vacEigA η (v m) ξ_minus t *
      (b η * b (2 * v m - η) / b (2 * v m)) *
      (∏ k ∈ Finset.univ.erase m, alphaA η (v m) (v k)) -
    (1 / b (2 * v m)) * b (v m - ξ_plus + η / 2) * vacEigDTilde η (v m) ξ_minus t *
      (b η * b (2 * v m + η) / b (2 * v m)) *
      (∏ k ∈ Finset.univ.erase m, alphaD η (v m) (v k))

/-- Definitional unfolding of `exactTransferResidue`. -/
theorem exactTransferResidue_def (η ξ_plus ξ_minus : ℂ) {N M : ℕ}
    (t : Fin N → ℂ) (v : Fin M → ℂ) (m : Fin M) :
    exactTransferResidue η ξ_plus ξ_minus t v m =
      -(b (2 * v m + η) / b (2 * v m)) * b (v m + ξ_plus - η / 2) * vacEigA η (v m) ξ_minus t *
          (b η * b (2 * v m - η) / b (2 * v m)) *
          (∏ k ∈ Finset.univ.erase m, alphaA η (v m) (v k)) -
        (1 / b (2 * v m)) * b (v m - ξ_plus + η / 2) * vacEigDTilde η (v m) ξ_minus t *
          (b η * b (2 * v m + η) / b (2 * v m)) *
          (∏ k ∈ Finset.univ.erase m, alphaD η (v m) (v k)) := rfl

/-- Cancellation of `exactTransferResidue` is equivalent to `exactBetheCondition` when
$b(\eta) \neq 0$, $b(2 v_m) \neq 0$, and $b(2 v_m + \eta) \neq 0$. -/
theorem exactTransferResidue_eq_zero_iff_exactBetheCondition (η ξ_plus ξ_minus : ℂ) {N M : ℕ}
    (t : Fin N → ℂ) (v : Fin M → ℂ) (m : Fin M)
    (hη : b η ≠ 0) (h2v : b (2 * v m) ≠ 0) (h2vp : b (2 * v m + η) ≠ 0) :
    exactTransferResidue η ξ_plus ξ_minus t v m = 0 ↔
      exactBetheCondition η ξ_plus ξ_minus t v m := by
  set lhs : ℂ :=
    b (2 * v m - η) * b (v m + ξ_plus - η / 2) * vacEigA η (v m) ξ_minus t *
        (∏ k ∈ Finset.univ.erase m, alphaA η (v m) (v k)) +
      b (v m - ξ_plus + η / 2) * vacEigDTilde η (v m) ξ_minus t *
        (∏ k ∈ Finset.univ.erase m, alphaD η (v m) (v k))
  have hres : exactTransferResidue η ξ_plus ξ_minus t v m =
      -(b η * b (2 * v m + η) / b (2 * v m) ^ 2) * lhs := by
    simp only [exactTransferResidue_def, lhs]
    field_simp [h2v]
    ring
  have hpref : -(b η * b (2 * v m + η) / b (2 * v m) ^ 2) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hη h2vp) (pow_ne_zero 2 h2v))
  rw [hres, mul_eq_zero, or_iff_right hpref]
  rfl

/-- Equivalence between vanishing of `exactTransferResidue` at $u = v_m$ and
`exactBetheEquation` under generic non-vanishing hypotheses. -/
theorem exactTransferResidue_eq_zero_iff_exactBetheEquation (η ξ_plus ξ_minus : ℂ) {N M : ℕ}
    (t : Fin N → ℂ) (v : Fin M → ℂ) (m : Fin M)
    (hη : b η ≠ 0) (h2v : b (2 * v m) ≠ 0) (h2vp : b (2 * v m + η) ≠ 0)
    (h2vm : b (2 * v m - η) ≠ 0)
    (hξp : b (v m - ξ_plus + η / 2) ≠ 0) (hξm : b (v m - ξ_minus + η / 2) ≠ 0)
    (ht1 : ∀ i : Fin N, b (v m - t i) ≠ 0) (ht2 : ∀ i : Fin N, b (-v m - t i + η) ≠ 0)
    (hv1 : ∀ k ∈ Finset.univ.erase m, b (v m - v k) ≠ 0)
    (hv2 : ∀ k ∈ Finset.univ.erase m, b (v m + v k) ≠ 0)
    (hv3 : ∀ k ∈ Finset.univ.erase m, b (v m - v k - η) ≠ 0)
    (hv4 : ∀ k ∈ Finset.univ.erase m, b (v m + v k - η) ≠ 0) :
    exactTransferResidue η ξ_plus ξ_minus t v m = 0 ↔
      exactBetheEquation η ξ_plus ξ_minus t v m :=
  (exactTransferResidue_eq_zero_iff_exactBetheCondition η ξ_plus ξ_minus t v m hη h2v h2vp).trans
    (exactBetheCondition_iff_exactBetheEquation η ξ_plus ξ_minus t v m
      h2vm hξp hξm ht1 ht2 hv1 hv2 hv3 hv4)

/-- Residue limit $\lim_{u \to v_m} b(u - v_m) \Lambda_{\mathrm{exact}}(u) =
\mathrm{exactTransferResidue}(\dots, m)$ along the punctured neighborhood `𝓝[≠] (v m)`. -/
theorem tendsto_b_mul_exactTransferEigenvalue (η ξ_plus ξ_minus : ℂ) {N M : ℕ}
    (t : Fin N → ℂ) (v : Fin M → ℂ) (m : Fin M)
    (h2v : b (2 * v m) ≠ 0)
    (hv1 : ∀ k ∈ Finset.univ.erase m, b (v m - v k) ≠ 0)
    (hv2 : ∀ k ∈ Finset.univ.erase m, b (v m + v k) ≠ 0) :
    Filter.Tendsto
      (fun u : ℂ ↦ b (u - v m) * exactTransferEigenvalue η u ξ_plus ξ_minus t v)
      (nhdsWithin (v m) {v m}ᶜ)
      (nhds (exactTransferResidue η ξ_plus ξ_minus t v m)) := by
  let F : ℂ → ℂ := fun u ↦
    (b (2 * u + η) / b (2 * u)) * b (u + ξ_plus - η / 2) * vacEigA η u ξ_minus t *
        (b (u - v m - η) * b (u + v m - η) / b (u + v m)) *
        (∏ k ∈ Finset.univ.erase m, alphaA η u (v k)) -
      (1 / b (2 * u)) * b (u - ξ_plus + η / 2) * vacEigDTilde η u ξ_minus t *
        (b (u - v m + η) * b (u + v m + η) / b (u + v m)) *
        (∏ k ∈ Finset.univ.erase m, alphaD η u (v k))
  have hb_ca : ∀ g : ℂ → ℂ, ContinuousAt g (v m) → ContinuousAt (fun u ↦ b (g u)) (v m) :=
    fun g hg ↦ Complex.continuous_sinh.continuousAt.comp hg
  have hF_lim : Filter.Tendsto F (nhds (v m))
      (nhds (exactTransferResidue η ξ_plus ξ_minus t v m)) := by
    have hcontA : ContinuousAt (vacEigA η · ξ_minus t) (v m) := by
      simp only [vacEigA, b_def]
      fun_prop
    have hcontD : ContinuousAt (vacEigDTilde η · ξ_minus t) (v m) := by
      simp only [vacEigDTilde, b_def]
      fun_prop
    have hprod_cont : ∀ (s : Finset (Fin M)) (f : Fin M → ℂ → ℂ),
        (∀ k ∈ s, ContinuousAt (f k) (v m)) →
        ContinuousAt (fun u ↦ ∏ k ∈ s, f k u) (v m) := by
      intro s f hf
      induction s using Finset.induction_on with
      | empty => simp [continuousAt_const]
      | insert a s ha ih =>
        simp only [Finset.prod_insert ha]
        exact (hf a (Finset.mem_insert_self a s)).mul
          (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have hcont_pA :
        ContinuousAt (fun u ↦ ∏ k ∈ Finset.univ.erase m, alphaA η u (v k)) (v m) := by
      refine hprod_cont _ _ fun k hk ↦ ?_
      simp only [alphaA, b_def]
      refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
      simpa only [b_def] using mul_ne_zero (hv1 k hk) (hv2 k hk)
    have hcont_pD :
        ContinuousAt (fun u ↦ ∏ k ∈ Finset.univ.erase m, alphaD η u (v k)) (v m) := by
      refine hprod_cont _ _ fun k hk ↦ ?_
      simp only [alphaD, b_def]
      refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
      simpa only [b_def] using mul_ne_zero (hv1 k hk) (hv2 k hk)
    have hsum_v : v m + v m = 2 * v m := by ring
    have h2vm_ne : b (v m + v m) ≠ 0 := hsum_v ▸ h2v
    have hcontF : ContinuousAt F (v m) := by
      dsimp only [F]
      refine ContinuousAt.sub ?_ ?_
      · refine ContinuousAt.mul ?_ hcont_pA
        refine ContinuousAt.mul ?_
          (ContinuousAt.div ((hb_ca _ (by fun_prop)).mul (hb_ca _ (by fun_prop)))
            (hb_ca _ (by fun_prop)) h2vm_ne)
        refine ContinuousAt.mul ?_ hcontA
        refine ContinuousAt.mul
          (ContinuousAt.div (hb_ca _ (by fun_prop)) (hb_ca _ (by fun_prop)) h2v)
          (hb_ca _ (by fun_prop))
      · refine ContinuousAt.mul ?_ hcont_pD
        refine ContinuousAt.mul ?_
          (ContinuousAt.div ((hb_ca _ (by fun_prop)).mul (hb_ca _ (by fun_prop)))
            (hb_ca _ (by fun_prop)) h2vm_ne)
        refine ContinuousAt.mul ?_ hcontD
        refine ContinuousAt.mul
          (ContinuousAt.div continuousAt_const (hb_ca _ (by fun_prop)) h2v)
          (hb_ca _ (by fun_prop))
    have hval : F (v m) = exactTransferResidue η ξ_plus ξ_minus t v m := by
      dsimp only [F]
      rw [exactTransferResidue_def, hsum_v, sub_self, zero_sub, zero_add, b_neg]
      ring
    have ht := hcontF.tendsto
    rwa [hval] at ht
  have hb_ne_punct : ∀ᶠ u in nhdsWithin (v m) {v m}ᶜ, b (u - v m) ≠ 0 := by
    have hslope : Filter.Tendsto (fun h : ℂ ↦ h⁻¹ * (b (0 + h) - b 0))
        (nhdsWithin 0 {0}ᶜ) (nhds (Complex.cosh 0)) := by
      simpa only [b_def, smul_eq_mul] using (Complex.hasDerivAt_sinh 0).tendsto_slope_zero
    have h0_ne : ∀ᶠ h : ℂ in nhdsWithin 0 {0}ᶜ, h⁻¹ * (b (0 + h) - b 0) ≠ 0 := by
      refine hslope.eventually_ne ?_
      simp
    have hsub : Filter.Tendsto (fun u : ℂ ↦ u - v m) (nhdsWithin (v m) {v m}ᶜ)
        (nhdsWithin 0 {0}ᶜ) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : ContinuousAt (fun u : ℂ ↦ u - v m) (v m) := by fun_prop
        simpa using hc.continuousWithinAt.tendsto
      · exact eventually_nhdsWithin_of_forall fun u hu ↦ sub_ne_zero.mpr hu
    refine (hsub.eventually h0_ne).mono fun u hu ↦ ?_
    simp only [zero_add, b_zero, sub_zero] at hu
    exact right_ne_zero_of_mul hu
  have hev_eq : ∀ᶠ u in nhdsWithin (v m) {v m}ᶜ,
      b (u - v m) * exactTransferEigenvalue η u ξ_plus ξ_minus t v = F u := by
    refine hb_ne_punct.mono fun u hu ↦ ?_
    dsimp only [exactTransferEigenvalue, F]
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ alphaA η u (v j)) (Finset.mem_univ m),
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ alphaD η u (v j)) (Finset.mem_univ m)]
    simp only [alphaA, alphaD]
    have haA : b (u - v m) * (b (u - v m - η) * b (u + v m - η) / (b (u - v m) * b (u + v m))) =
        b (u - v m - η) * b (u + v m - η) / b (u + v m) := by
      rw [mul_comm (b (u - v m)) (b (u + v m)), ← div_div, mul_div_cancel₀ _ hu]
    have haD : b (u - v m) * (b (u - v m + η) * b (u + v m + η) / (b (u - v m) * b (u + v m))) =
        b (u - v m + η) * b (u + v m + η) / b (u + v m) := by
      rw [mul_comm (b (u - v m)) (b (u + v m)), ← div_div, mul_div_cancel₀ _ hu]
    have hmulA : b (u - v m) * ((b (2 * u + η) / b (2 * u)) * b (u + ξ_plus - η / 2) *
          vacEigA η u ξ_minus t *
          ((b (u - v m - η) * b (u + v m - η) / (b (u - v m) * b (u + v m))) *
            ∏ k ∈ Finset.univ.erase m,
              b (u - v k - η) * b (u + v k - η) / (b (u - v k) * b (u + v k)))) =
        (b (2 * u + η) / b (2 * u)) * b (u + ξ_plus - η / 2) * vacEigA η u ξ_minus t *
          (b (u - v m) * (b (u - v m - η) * b (u + v m - η) / (b (u - v m) * b (u + v m)))) *
          ∏ k ∈ Finset.univ.erase m,
            b (u - v k - η) * b (u + v k - η) / (b (u - v k) * b (u + v k)) := by ring
    have hmulD : b (u - v m) * ((1 / b (2 * u)) * b (u - ξ_plus + η / 2) *
          vacEigDTilde η u ξ_minus t *
          ((b (u - v m + η) * b (u + v m + η) / (b (u - v m) * b (u + v m))) *
            ∏ k ∈ Finset.univ.erase m,
              b (u - v k + η) * b (u + v k + η) / (b (u - v k) * b (u + v k)))) =
        (1 / b (2 * u)) * b (u - ξ_plus + η / 2) * vacEigDTilde η u ξ_minus t *
          (b (u - v m) * (b (u - v m + η) * b (u + v m + η) / (b (u - v m) * b (u + v m)))) *
          ∏ k ∈ Finset.univ.erase m,
            b (u - v k + η) * b (u + v k + η) / (b (u - v k) * b (u + v k)) := by ring
    rw [mul_sub, hmulA, hmulD, haA, haD]
  exact (hF_lim.mono_left nhdsWithin_le_nhds).congr' (hev_eq.mono fun _ h ↦ h.symm)

private lemma scalar_transfer_unwanted_1 (u Y v : ℂ) :
    b (u + Y) * b (u + v) - b (u - Y) * b (u - v) = b (2 * u) * b (v + Y) := by
  simp only [b_eq_exp_sub, sub_eq_add_neg, Complex.exp_add, Complex.exp_neg,
    neg_add, neg_neg, exp_two_mul_te]
  field_simp [Complex.exp_ne_zero]
  ring

private lemma scalar_transfer_unwanted_2 (u Y v : ℂ) :
    b (u - Y) * b (u + v) - b (u + Y) * b (u - v) = b (2 * u) * b (v - Y) := by
  simp only [b_eq_exp_sub, sub_eq_add_neg, Complex.exp_add, Complex.exp_neg,
    neg_add, neg_neg, exp_two_mul_te]
  field_simp [Complex.exp_ne_zero]
  ring

private lemma transfer_unwanted_combine (η u ξ_plus ξ_minus : ℂ) {N M : ℕ}
    (t : Fin N → ℂ) (v : Fin M → ℂ) (j : Fin M)
    (hu : b (2 * u) ≠ 0) (hv2 : b (2 * v j) ≠ 0)
    (huv1 : b (u - v j) ≠ 0) (huv2 : b (u + v j) ≠ 0) :
    (b (2 * u + η) / b (2 * u)) * b (u + ξ_plus - η / 2) * unwantedA η u ξ_minus t v j -
      (1 / b (2 * u)) * b (u - ξ_plus + η / 2) * unwantedDTilde η u ξ_minus t v j =
    (b η * b (2 * u + η) / (b (2 * v j) * b (u - v j) * b (u + v j))) *
      (b (2 * v j - η) * b (v j + ξ_plus - η / 2) * vacEigA η (v j) ξ_minus t *
          (∏ k ∈ Finset.univ.erase j, alphaA η (v j) (v k)) +
        b (v j - ξ_plus + η / 2) * vacEigDTilde η (v j) ξ_minus t *
          (∏ k ∈ Finset.univ.erase j, alphaD η (v j) (v k))) := by
  simp only [unwantedA, unwantedDTilde]
  have s1 := scalar_transfer_unwanted_1 u (ξ_plus - η / 2) (v j)
  have s2 := scalar_transfer_unwanted_2 u (ξ_plus - η / 2) (v j)
  have h1' : u + (ξ_plus - η / 2) = u + ξ_plus - η / 2 := by ring
  have h2' : u - (ξ_plus - η / 2) = u - ξ_plus + η / 2 := by ring
  have h3' : v j + (ξ_plus - η / 2) = v j + ξ_plus - η / 2 := by ring
  have h4' : v j - (ξ_plus - η / 2) = v j - ξ_plus + η / 2 := by ring
  rw [h1', h2', h3'] at s1
  rw [h1', h2', h4'] at s2
  field_simp [hu, hv2, huv1, huv2]
  have ha1 : (2 * (u + ξ_plus) - η) / 2 = u + ξ_plus - η / 2 := by ring
  have ha2 : (2 * (u - ξ_plus) + η) / 2 = u - ξ_plus + η / 2 := by ring
  have ha3 : (2 * (v j + ξ_plus) - η) / 2 = v j + ξ_plus - η / 2 := by ring
  have ha4 : (2 * (v j - ξ_plus) + η) / 2 = v j - ξ_plus + η / 2 := by ring
  rw [ha1, ha2, ha3, ha4]
  linear_combination
    (b η * b (2 * u + η) * b (2 * v j - η) * vacEigA η (v j) ξ_minus t *
      ∏ k ∈ Finset.univ.erase j, alphaA η (v j) (v k)) * s1 +
    (b η * b (2 * u + η) * vacEigDTilde η (v j) ξ_minus t *
      ∏ k ∈ Finset.univ.erase j, alphaD η (v j) (v k)) * s2

/-- **Off-Shell Transfer Matrix Action (`ReflectingBC12.tex:246-252`, Equation (1))**:
For any rapidities $v_1, \dots, v_M$, applying $t(u, \xi_+, \xi_-)$ to the off-shell Bethe state
$\lvert v_1 \cdots v_M \rangle = \mathcal{B}(v_1)\cdots\mathcal{B}(v_M)\Omega_+$ decomposes into
the diagonal eigenvalue term $\Lambda_{\mathrm{exact}}(u) \lvert v_1 \cdots v_M \rangle$ plus
the $M$ unwanted states $\mathcal{B}(u)\prod_{k \neq j}\mathcal{B}(v_k)\Omega_+$. -/
theorem transferMatrix_offShellBetheState (η u ξ_plus ξ_minus : ℂ) {N M : ℕ}
    (t : Fin N → ℂ) (v : Fin M → ℂ)
    (hu : b (2 * u) ≠ 0)
    (hv2 : ∀ j : Fin M, b (2 * v j) ≠ 0)
    (huv1 : ∀ j : Fin M, b (u - v j) ≠ 0)
    (huv2 : ∀ j : Fin M, b (u + v j) ≠ 0)
    (huv3 : ∀ j : Fin M, b (u - v j + η) ≠ 0)
    (huv4 : ∀ j : Fin M, b (u - v j - η) ≠ 0)
    (huv5 : ∀ j : Fin M, b (u + v j - η) ≠ 0)
    (hvv1 : ∀ i j : Fin M, i ≠ j → b (v i - v j) ≠ 0)
    (hvv2 : ∀ i j : Fin M, i ≠ j → b (v i + v j) ≠ 0)
    (hvv3 : ∀ i j : Fin M, i ≠ j → b (v i - v j + η) ≠ 0)
    (hvv4 : ∀ i j : Fin M, i ≠ j → b (v i - v j - η) ≠ 0)
    (hvv5 : ∀ i j : Fin M, i ≠ j → b (v i + v j - η) ≠ 0) :
    transferMatrix η u ξ_plus ξ_minus t *ᵥ offShellBetheState η ξ_minus t v =
      exactTransferEigenvalue η u ξ_plus ξ_minus t v • offShellBetheState η ξ_minus t v +
        ∑ j : Fin M,
          ((b η * b (2 * u + η) / (b (2 * v j) * b (u - v j) * b (u + v j))) *
            (b (2 * v j - η) * b (v j + ξ_plus - η / 2) * vacEigA η (v j) ξ_minus t *
                (∏ k ∈ Finset.univ.erase j, alphaA η (v j) (v k)) +
              b (v j - ξ_plus + η / 2) * vacEigDTilde η (v j) ξ_minus t *
                (∏ k ∈ Finset.univ.erase j, alphaD η (v j) (v k)))) •
          (doubleB η u ξ_minus t *ᵥ offShellBetheStateErase η ξ_minus t v j) := by
  have hAD := doubleA_and_doubleDTilde_offShellBetheState η u ξ_minus t v
    hu hv2 huv1 huv2 huv3 huv4 huv5 hvv1 hvv2 hvv3 hvv4 hvv5
  rw [transferMatrix_eq_doubleDTilde η u ξ_plus ξ_minus t hu,
    Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hAD.1, hAD.2]
  simp only [exactTransferEigenvalue, smul_add, smul_smul, Finset.smul_sum]
  rw [add_sub_add_comm, ← Finset.sum_sub_distrib, ← sub_smul]
  simp_rw [← sub_smul]
  have hsum : (∑ j : Fin M,
      ((b (2 * u + η) / b (2 * u) * b (u + ξ_plus - η / 2)) * unwantedA η u ξ_minus t v j -
        (1 / b (2 * u) * b (u - ξ_plus + η / 2)) * unwantedDTilde η u ξ_minus t v j) •
      (doubleB η u ξ_minus t *ᵥ offShellBetheStateErase η ξ_minus t v j)) =
      ∑ j : Fin M,
        ((b η * b (2 * u + η) / (b (2 * v j) * b (u - v j) * b (u + v j))) *
          (b (2 * v j - η) * b (v j + ξ_plus - η / 2) * vacEigA η (v j) ξ_minus t *
              (∏ k ∈ Finset.univ.erase j, alphaA η (v j) (v k)) +
            b (v j - ξ_plus + η / 2) * vacEigDTilde η (v j) ξ_minus t *
              (∏ k ∈ Finset.univ.erase j, alphaD η (v j) (v k)))) •
        (doubleB η u ξ_minus t *ᵥ offShellBetheStateErase η ξ_minus t v j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [transfer_unwanted_combine η u ξ_plus ξ_minus t v j hu (hv2 j) (huv1 j) (huv2 j)]
  rw [hsum]
  congr 2
  ring

/-- **On-Shell Transfer Matrix Eigenvector Theorem (`ReflectingBC12.tex:261-263`)**:
When the rapidities $v_1, \dots, v_M$ satisfy `exactBetheCondition` for all $j$, every unwanted
term vanishes identically for all spectral parameters $u$, so $\lvert v_1 \cdots v_M \rangle$ is
an exact eigenvector of $t(u, \xi_+, \xi_-)$ with eigenvalue $\Lambda_{\mathrm{exact}}(u)$. -/
theorem transferMatrix_onShellBetheState (η u ξ_plus ξ_minus : ℂ) {N M : ℕ}
    (t : Fin N → ℂ) (v : Fin M → ℂ)
    (hu : b (2 * u) ≠ 0)
    (hv2 : ∀ j : Fin M, b (2 * v j) ≠ 0)
    (huv1 : ∀ j : Fin M, b (u - v j) ≠ 0)
    (huv2 : ∀ j : Fin M, b (u + v j) ≠ 0)
    (huv3 : ∀ j : Fin M, b (u - v j + η) ≠ 0)
    (huv4 : ∀ j : Fin M, b (u - v j - η) ≠ 0)
    (huv5 : ∀ j : Fin M, b (u + v j - η) ≠ 0)
    (hvv1 : ∀ i j : Fin M, i ≠ j → b (v i - v j) ≠ 0)
    (hvv2 : ∀ i j : Fin M, i ≠ j → b (v i + v j) ≠ 0)
    (hvv3 : ∀ i j : Fin M, i ≠ j → b (v i - v j + η) ≠ 0)
    (hvv4 : ∀ i j : Fin M, i ≠ j → b (v i - v j - η) ≠ 0)
    (hvv5 : ∀ i j : Fin M, i ≠ j → b (v i + v j - η) ≠ 0)
    (hbethe : ∀ j : Fin M, exactBetheCondition η ξ_plus ξ_minus t v j) :
    transferMatrix η u ξ_plus ξ_minus t *ᵥ offShellBetheState η ξ_minus t v =
      exactTransferEigenvalue η u ξ_plus ξ_minus t v • offShellBetheState η ξ_minus t v := by
  rw [transferMatrix_offShellBetheState η u ξ_plus ξ_minus t v
    hu hv2 huv1 huv2 huv3 huv4 huv5 hvv1 hvv2 hvv3 hvv4 hvv5]
  have hzero : (∑ j : Fin M,
      ((b η * b (2 * u + η) / (b (2 * v j) * b (u - v j) * b (u + v j))) *
        (b (2 * v j - η) * b (v j + ξ_plus - η / 2) * vacEigA η (v j) ξ_minus t *
            (∏ k ∈ Finset.univ.erase j, alphaA η (v j) (v k)) +
          b (v j - ξ_plus + η / 2) * vacEigDTilde η (v j) ξ_minus t *
            (∏ k ∈ Finset.univ.erase j, alphaD η (v j) (v k)))) •
      (doubleB η u ξ_minus t *ᵥ offShellBetheStateErase η ξ_minus t v j)) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    have hj := hbethe j
    dsimp [exactBetheCondition] at hj
    rw [hj, mul_zero, zero_smul]
  rw [hzero, add_zero]

/-- **On-Shell Transfer Matrix Eigenvector Theorem (`IsExactBetheRoot`)**:
Whenever rapidities $v_1, \dots, v_M$ satisfy `IsExactBetheRoot`, the off-shell Bethe state
$\lvert v_1 \cdots v_M \rangle$ is an exact eigenvector of $t(u, \xi_+, \xi_-)$. -/
theorem transferMatrix_onShellBetheState_of_isExactBetheRoot (η u ξ_plus ξ_minus : ℂ) {N M : ℕ}
    (t : Fin N → ℂ) (v : Fin M → ℂ)
    (hu : b (2 * u) ≠ 0)
    (hv2 : ∀ j : Fin M, b (2 * v j) ≠ 0)
    (hv2m : ∀ j : Fin M, b (2 * v j - η) ≠ 0)
    (hξp : ∀ j : Fin M, b (v j - ξ_plus + η / 2) ≠ 0)
    (hξm : ∀ j : Fin M, b (v j - ξ_minus + η / 2) ≠ 0)
    (ht1 : ∀ j : Fin M, ∀ i : Fin N, b (v j - t i) ≠ 0)
    (ht2 : ∀ j : Fin M, ∀ i : Fin N, b (-v j - t i + η) ≠ 0)
    (huv1 : ∀ j : Fin M, b (u - v j) ≠ 0)
    (huv2 : ∀ j : Fin M, b (u + v j) ≠ 0)
    (huv3 : ∀ j : Fin M, b (u - v j + η) ≠ 0)
    (huv4 : ∀ j : Fin M, b (u - v j - η) ≠ 0)
    (huv5 : ∀ j : Fin M, b (u + v j - η) ≠ 0)
    (hvv1 : ∀ i j : Fin M, i ≠ j → b (v i - v j) ≠ 0)
    (hvv2 : ∀ i j : Fin M, i ≠ j → b (v i + v j) ≠ 0)
    (hvv3 : ∀ i j : Fin M, i ≠ j → b (v i - v j + η) ≠ 0)
    (hvv4 : ∀ i j : Fin M, i ≠ j → b (v i - v j - η) ≠ 0)
    (hvv5 : ∀ i j : Fin M, i ≠ j → b (v i + v j - η) ≠ 0)
    (hroot : IsExactBetheRoot η ξ_plus ξ_minus t v) :
    transferMatrix η u ξ_plus ξ_minus t *ᵥ offShellBetheState η ξ_minus t v =
      exactTransferEigenvalue η u ξ_plus ξ_minus t v • offShellBetheState η ξ_minus t v := by
  refine transferMatrix_onShellBetheState η u ξ_plus ξ_minus t v
    hu hv2 huv1 huv2 huv3 huv4 huv5 hvv1 hvv2 hvv3 hvv4 hvv5 fun j ↦ ?_
  exact (exactBetheCondition_iff_exactBetheEquation η ξ_plus ξ_minus t v j
    (hv2m j) (hξp j) (hξm j) (ht1 j) (ht2 j)
    (fun k hk ↦ hvv1 j k (Finset.ne_of_mem_erase hk).symm)
    (fun k hk ↦ hvv2 j k (Finset.ne_of_mem_erase hk).symm)
    (fun k hk ↦ hvv4 j k (Finset.ne_of_mem_erase hk).symm)
    (fun k hk ↦ hvv5 j k (Finset.ne_of_mem_erase hk).symm)).mpr (hroot j)

end Papers.arxiv_1709_07416
