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

public import Papers.arxiv_1709_07416.AsymptoticCompleteness
public import Papers.arxiv_1709_07416.BetheAsymptotics
public import Papers.arxiv_1709_07416.LargeRapidityOperators
public import Papers.arxiv_1709_07416.MonodromyAndSklyanin
public import Papers.arxiv_1709_07416.MultipleDivergence
public import Papers.arxiv_1709_07416.TransferEigenvalue

/-!
# Source Discrepancy Counterexamples and Repaired Statements

Provides compiling counterexamples on genuine carriers and proofs of the repaired statements for
the five minor formula discrepancies identified in `arXiv:1709.07416v1` (`ReflectingBC12.tex`):

1. **Auxiliary-space transpose in the double-row monodromy matrix** (Definition 2.1,
   `ReflectingBC12.tex:199-205`): omitting the auxiliary-space transpose ${}^{t_0}$ on
   $T(-x, \vec{t})$ in $U(x, \vec{t}, \xi) = T(x, \vec{t}) K(x - \eta/2, \xi) \sigma_2
   T(-x, \vec{t}) \sigma_2$ causes the reflection equation to fail already for $N = 1$ and fails
   to annihilate $\Omega = e_-^{\otimes N}$, whereas including `auxTranspose` (`doubleRowMonodromy`)
   restores both for all $N$.
2. **Sign of $\mathcal{B}(u)\mathcal{D}(v)$ in the Sklyanin commutation relation**
   (`ReflectingBC12.tex:216`): the $+$ sign on the $\mathcal{B}(u)\mathcal{D}(v)$ term fails at
   $N = 1$, while `doubleD_mul_doubleB` holds with the $-$ sign.
3. **Pseudovacuum convention, $\Delta_\pm(u)$ shifts, and site-factor convention**
   (`ReflectingBC12.tex:244, 247, 257-258, 266, 280-281`): $\mathcal{B}(x)$ annihilates $\Omega =
   e_-^{\otimes N}$ identically while acting nontrivially on $\Omega_+ = e_+^{\otimes N}$,
   `vacEigA` and `vacEigDTilde` differ from the omitted-sign shifts on lines 257–258, and the
   exact site product `exactSiteFactor` matches the $\mathrm{Re}(t_N) \to +\infty$ fixed-$v$ limit
   (`1`) while scaling as $q^{2}$ instead of $q^{4}$ when $v$ diverges with $t_N$.
4. **Exponent $2\xi_-$ and $q$-power in Proposition 3.1** (`ReflectingBC12.tex:299, 319-320,
   336-337`): solving line 319 yields $e^{2\xi_+ + 2\xi_-}$ rather than $e^{2\xi_+ + \xi_-}$, and
   the line-266 site product yields $q^{4N'-2}$ rather than $q^{2N'}$ on an $N'$-site chain.
5. **Magnon basis index range on $N - 1$ remaining sites** (Lemma 4.2,
   `ReflectingBC12.tex:475-500`): the $1$-magnon subspace on the $N - 1$ remaining sites has
   dimension $N - 1$ (`Fin (N - 1)`), vanishing for $N = 1$, rather than $N$ (`0, \dots, N-1`).
-/

public section

namespace Papers.arxiv_1709_07416

open Matrix Filter Topology

private lemma b_ofReal_ne_of_lt {r₁ r₂ : ℝ} (h : r₁ < r₂) : b (r₁ : ℂ) ≠ b (r₂ : ℂ) := by
  intro heq
  have hre := congrArg Complex.re heq
  simp only [b_eq_exp_sub, Complex.div_ofNat_re, Complex.sub_re, ← Complex.ofReal_exp,
    Complex.exp_neg, ← Complex.ofReal_inv, Complex.ofReal_re] at hre
  have hpos1 : 0 < Real.exp r₁ := Real.exp_pos r₁
  have hpos2 : 0 < Real.exp r₂ := Real.exp_pos r₂
  have hlt : Real.exp r₁ < Real.exp r₂ := Real.exp_lt_exp.mpr h
  have hdiff : (Real.exp r₂ - (Real.exp r₂)⁻¹) * (Real.exp r₁ * Real.exp r₂) -
      (Real.exp r₁ - (Real.exp r₁)⁻¹) * (Real.exp r₁ * Real.exp r₂) =
      (Real.exp r₂ - Real.exp r₁) * (Real.exp r₁ * Real.exp r₂ + 1) := by
    field_simp [hpos1.ne', hpos2.ne']
    ring
  have hzero : (Real.exp r₂ - (Real.exp r₂)⁻¹) * (Real.exp r₁ * Real.exp r₂) -
      (Real.exp r₁ - (Real.exp r₁)⁻¹) * (Real.exp r₁ * Real.exp r₂) = 0 := by
    have hmul : Real.exp r₁ - (Real.exp r₁)⁻¹ = Real.exp r₂ - (Real.exp r₂)⁻¹ := by linarith
    rw [hmul, sub_self]
  have hpos : 0 < (Real.exp r₂ - Real.exp r₁) * (Real.exp r₁ * Real.exp r₂ + 1) :=
    mul_pos (sub_pos.mpr hlt) (by nlinarith)
  linarith

private lemma exp_sub_inv_ne_zero {r : ℝ} (hr : 0 < r) :
    Complex.exp (r : ℂ) - (Complex.exp (r : ℂ))⁻¹ ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  simp only [Complex.sub_re, ← Complex.ofReal_exp, ← Complex.ofReal_inv, Complex.ofReal_re,
    Complex.zero_re] at hre
  have hpos : 0 < Real.exp r := Real.exp_pos r
  have hgt : 1 < Real.exp r := Real.one_lt_exp_iff.mpr hr
  have hmul : Real.exp r * Real.exp r = 1 := by
    have := congrArg (· * Real.exp r) hre
    field_simp [hpos.ne'] at this
    linarith
  nlinarith

/-! ### 1. Auxiliary-Space Transpose in the Double-Row Monodromy Matrix -/

/-- Literal untransposed double-row product
$U_{\mathrm{untrans}}(x, \vec{t}, \xi) = T(x, \vec{t}) K(x - \eta/2, \xi) \sigma_2
T(-x, \vec{t}) \sigma_2$ from `ReflectingBC12.tex:200` (without `auxTranspose`). -/
@[expose] noncomputable def untransposedDoubleRowMonodromy (η x ξ : ℂ) {N : ℕ} (t : Fin N → ℂ) :
    Matrix (Fin 2) (Fin 2) (QuantumOp N) :=
  singleRowMonodromy η x t * (kMatrix ξ (x - η / 2)).map (algebraMap ℂ (QuantumOp N)) *
    (pauliSigma2.map (algebraMap ℂ (QuantumOp N)) * singleRowMonodromy η (-x) t *
      pauliSigma2.map (algebraMap ℂ (QuantumOp N)))

private noncomputable def to2x2 (A : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ A (fun _ ↦ i) (fun _ ↦ j)

private lemma to2x2_add (A B : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ) :
    to2x2 (A + B) = to2x2 A + to2x2 B := rfl

private lemma to2x2_mul (A B : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ) :
    to2x2 (A * B) = to2x2 A * to2x2 B := by
  ext i j
  simp only [to2x2, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two]
  have h := Fintype.sum_equiv (Equiv.piUnique (fun _ : Fin 1 ↦ Fin 2))
    (fun τ ↦ A (fun _ ↦ i) τ * B τ (fun _ ↦ j))
    (fun k ↦ A (fun _ ↦ i) (fun _ ↦ k) * B (fun _ ↦ k) (fun _ ↦ j))
    (fun τ ↦ by congr 2 <;> (funext r; fin_cases r; rfl))
  exact h.trans (Fin.sum_univ_two _)

private lemma to2x2_one :
    to2x2 (1 : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [to2x2, Matrix.one_apply, funext_iff]

private lemma to2x2_algebraMap (c : ℂ) :
    to2x2 (algebraMap ℂ (Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ) c) =
      c • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [Algebra.algebraMap_eq_smul_one, ← to2x2_one]
  rfl

/-- Counterexample (`ReflectingBC12.tex:200`): at $N = 1$ with $t_0 = 0$, $\eta = 1$, $\xi = 1$,
$u = 2$, $v = 1$, the literal untransposed double-row product `untransposedDoubleRowMonodromy`
violates Sklyanin's reflection equation in the $((0, 0), (1, 1))$ auxiliary block on spin states
$(\sigma, \sigma') = (0, 0)$. -/
theorem untransposed_doubleRow_fails_reflection_eq :
    let η : ℂ := 1
    let ξ : ℂ := 1
    let u : ℂ := 2
    let v : ℂ := 1
    let t : Fin 1 → ℂ := fun _ ↦ 0
    let U := fun x ↦ untransposedDoubleRowMonodromy η x ξ t
    (auxR12 1 η (u - v) * aux1 (U u) * auxR12 1 η (u + v - η) * aux2 (U v))
        (0, 0) (1, 1) (fun _ ↦ 0) (fun _ ↦ 0) ≠
      (aux2 (U v) * auxR12 1 η (u + v - η) * aux1 (U u) * auxR12 1 η (u - v))
        (0, 0) (1, 1) (fun _ ↦ 0) (fun _ ↦ 0) := by
  intro η ξ u v t U heq
  have heq2 :
      (to2x2 ((auxR12 1 η (u - v) * aux1 (U u) * auxR12 1 η (u + v - η) * aux2 (U v))
        (0, 0) (1, 1))) 0 0 =
      (to2x2 ((aux2 (U v) * auxR12 1 η (u + v - η) * aux1 (U u) * auxR12 1 η (u - v))
        (0, 0) (1, 1))) 0 0 := heq
  simp only [U, untransposedDoubleRowMonodromy, singleRowMonodromy_one,
    Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, auxR12_apply, aux1_apply,
    aux2_apply, rMatrix_def, kMatrix_def, pauliSigma2_00, pauliSigma2_01, pauliSigma2_10,
    pauliSigma2_11, Matrix.of_apply, Matrix.map_apply, to2x2_add, to2x2_mul, to2x2_algebraMap,
    Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.isValue,
    Prod.mk.injEq, Prod.swap_prod_mk, one_ne_zero, zero_ne_one, and_true, and_false, true_and,
    false_and, ↓reduceIte, zero_mul, mul_zero, zero_add, add_zero] at heq2
  simp only [to2x2, laxMatrix_one_apply, Matrix.of_apply, Fin.isValue] at heq2
  simp only [rMatrix_def, Matrix.of_apply, Fin.isValue, Prod.mk.injEq, Prod.swap_prod_mk,
    one_ne_zero, zero_ne_one, and_true, and_false, ↓reduceIte, zero_mul, mul_zero, zero_add,
    add_zero] at heq2
  simp only [b_eq_exp_sub, Complex.exp_neg] at heq2
  norm_num at heq2
  simp only [or_assoc] at heq2
  rcases heq2 with h | h | h | h | h | h | h | h
  · exact exp_sub_inv_ne_zero (r := 2) (by norm_num) (by simpa using h)
  · exact exp_sub_inv_ne_zero (r := 3 / 2) (by norm_num) (by simpa using h)
  · exact exp_sub_inv_ne_zero (r := 1) zero_lt_one (by simpa using h)
  · exact exp_sub_inv_ne_zero (r := 2) (by norm_num) (by simpa using h)
  · exact exp_sub_inv_ne_zero (r := 1) zero_lt_one (by simpa using h)
  · exact exp_sub_inv_ne_zero (r := 1 / 2) (by norm_num) (by simpa using h)
  · have hneg1 : Complex.exp (1 : ℂ) - (Complex.exp (1 : ℂ))⁻¹ = 0 := by
      simp only [Complex.exp_neg, inv_inv] at h
      linear_combination -h
    exact exp_sub_inv_ne_zero (r := 1) zero_lt_one hneg1
  · exact exp_sub_inv_ne_zero (r := 2) (by norm_num) (by simpa using h)

/-- Counterexample (`ReflectingBC12.tex:200`): at $N = 1$ with $t_0 = 0$, $\eta = 1$, $x = 2$,
$\xi = 1$, the `(0, 1)` entry of the literal untransposed product
`untransposedDoubleRowMonodromy` fails to annihilate $\Omega = e_-^{\otimes 1}$, whereas with
`auxTranspose`, `doubleB_omegaVec` vanishes identically. -/
theorem untransposed_doubleB_omegaVec_ne_zero :
    untransposedDoubleRowMonodromy 1 2 1 (fun _ : Fin 1 ↦ (0 : ℂ)) 0 1 *ᵥ omegaVec 1 ≠ 0 := by
  intro hzero
  have h0 := congrFun hzero (fun _ ↦ 0)
  rw [omegaVec_def, mulVec_spinBasisVec, Pi.zero_apply] at h0
  change (to2x2 (untransposedDoubleRowMonodromy 1 2 1 (fun _ ↦ 0) 0 1)) 0 1 = 0 at h0
  simp only [untransposedDoubleRowMonodromy, singleRowMonodromy_one,
    Matrix.mul_apply, Fin.sum_univ_two, kMatrix_def, pauliSigma2_00, pauliSigma2_01,
    pauliSigma2_10, pauliSigma2_11, Matrix.map_apply, to2x2_add, to2x2_mul,
    to2x2_algebraMap, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Fin.isValue, one_ne_zero, zero_ne_one, ↓reduceIte, zero_mul, mul_zero, zero_add, add_zero]
    at h0
  simp only [to2x2, laxMatrix_one_apply, Matrix.of_apply, Fin.isValue, rMatrix_def,
    Prod.mk.injEq, Prod.swap_prod_mk, one_ne_zero, zero_ne_one, and_true, and_false,
    ↓reduceIte, zero_mul, mul_zero, add_zero] at h0
  norm_num at h0
  have hb3 : b (3 : ℂ) ≠ 0 := b_ne_zero_of_re_ne_zero (by norm_num)
  have hb52 : b (5 / 2 : ℂ) ≠ 0 := b_ne_zero_of_re_ne_zero (by norm_num)
  have hb1 : b (1 : ℂ) ≠ 0 := b_ne_zero_of_re_ne_zero (by norm_num)
  rcases h0 with (h | h) | h
  · exact hb3 h
  · exact hb52 h
  · exact hb1 h

/-- Repaired statement (Definition 2.1): with the auxiliary-space transpose `auxTranspose` on
$T(-x, \vec{t})$, `doubleRowMonodromy` satisfies Sklyanin's boundary reflection equation for
every chain length $N$. -/
theorem transposed_doubleRow_satisfies_reflection_eq (η ξ u v : ℂ) {N : ℕ} (t : Fin N → ℂ) :
    auxR12 N η (u - v) * aux1 (doubleRowMonodromy η u ξ t) * auxR12 N η (u + v - η) *
        aux2 (doubleRowMonodromy η v ξ t) =
      aux2 (doubleRowMonodromy η v ξ t) * auxR12 N η (u + v - η) *
        aux1 (doubleRowMonodromy η u ξ t) * auxR12 N η (u - v) :=
  doubleRowMonodromy_reflection_eq η ξ u v t

/-! ### 2. Sign of $\mathcal{B}(u)\mathcal{D}(v)$ in the Sklyanin Commutation Relation -/

/-- Counterexample (`ReflectingBC12.tex:216`): at $N = 1$ with $t_0 = 0$, $\eta = 1$, $\xi = 5/2$,
$u = 3$, $v = 1$, the $+$ sign printed on the third term $\mathcal{B}(u)\mathcal{D}(v)$ of the
$\mathcal{D}(u)\mathcal{B}(v)$ relation violates Sklyanin's algebra, whereas `doubleD_mul_doubleB`
holds identically with the $-$ sign. -/
theorem doubleD_mul_doubleB_plus_sign_fails :
    let η : ℂ := 1
    let ξ : ℂ := 5 / 2
    let u : ℂ := 3
    let v : ℂ := 1
    let t : Fin 1 → ℂ := fun _ ↦ 0
    doubleD η u ξ t * doubleB η v ξ t ≠
      (b (u - v + η) * b (u + v + η) / (b (u - v) * b (u + v))) •
          (doubleB η v ξ t * doubleD η u ξ t) -
        (b (2 * η) * b η / (b (u - v) * b (u + v))) •
          (doubleB η v ξ t * doubleA η u ξ t) +
        (b η * b (u + v + η) / (b (u - v) * b (u + v))) •
          (doubleB η u ξ t * doubleD η v ξ t) +
        (b (u - v + 2 * η) * b η / (b (u - v) * b (u + v))) •
          (doubleB η u ξ t * doubleA η v ξ t) := by
  intro η ξ u v t hplus
  have hb1 : b (u - v) ≠ 0 := by
    apply b_ne_zero_of_re_ne_zero; dsimp [u, v]; norm_num
  have hb2 : b (u + v) ≠ 0 := by
    apply b_ne_zero_of_re_ne_zero; dsimp [u, v]; norm_num
  have hexact := doubleD_mul_doubleB η ξ u v t hb1 hb2
  have h2T : (2 : ℂ) • ((b η * b (u + v + η) / (b (u - v) * b (u + v))) •
      (doubleB η u ξ t * doubleD η v ξ t)) = 0 := by
    have hdiff : (2 : ℂ) • ((b η * b (u + v + η) / (b (u - v) * b (u + v))) •
          (doubleB η u ξ t * doubleD η v ξ t)) =
        ((b (u - v + η) * b (u + v + η) / (b (u - v) * b (u + v))) •
            (doubleB η v ξ t * doubleD η u ξ t) -
          (b (2 * η) * b η / (b (u - v) * b (u + v))) •
            (doubleB η v ξ t * doubleA η u ξ t) +
          (b η * b (u + v + η) / (b (u - v) * b (u + v))) •
            (doubleB η u ξ t * doubleD η v ξ t) +
          (b (u - v + 2 * η) * b η / (b (u - v) * b (u + v))) •
            (doubleB η u ξ t * doubleA η v ξ t)) -
        doubleD η u ξ t * doubleB η v ξ t := by
      rw [hexact]
      module
    rw [hdiff, ← hplus, sub_self]
  have hvec := congrFun (congrArg (fun M : QuantumOp 1 ↦ M *ᵥ omegaPlusVec 1) h2T) (fun _ ↦ 1)
  have h2v : b (2 * v) ≠ 0 := by
    apply b_ne_zero_of_re_ne_zero; dsimp [v]; norm_num
  have hDT0 : doubleDTilde η v ξ t *ᵥ omegaPlusVec 1 = 0 := by
    rw [doubleDTilde_omegaPlusVec η v ξ t]
    simp [v, t, η]
  have hD_vec : b (2 * v) • (doubleD η v ξ t *ᵥ omegaPlusVec 1) =
      b η • (doubleA η v ξ t *ᵥ omegaPlusVec 1) := by
    have hdef : doubleDTilde η v ξ t *ᵥ omegaPlusVec 1 =
        b (2 * v) • (doubleD η v ξ t *ᵥ omegaPlusVec 1) -
          b η • (doubleA η v ξ t *ᵥ omegaPlusVec 1) := by
      simp [doubleDTilde_def, Matrix.sub_mulVec, Matrix.smul_mulVec]
    rw [hDT0] at hdef
    exact sub_eq_zero.mp hdef.symm
  have hD_omega : doubleD η v ξ t *ᵥ omegaPlusVec 1 =
      ((b η / b (2 * v)) *
        (b (v - η / 2 + ξ) * (∏ i, b (v - t i + η)) * (∏ i, b (-v - t i)))) •
        omegaPlusVec 1 := by
    have hdiv := congrArg (fun w : SpinChainHilbert 1 ↦ (b (2 * v))⁻¹ • w) hD_vec
    simp only [smul_smul, inv_mul_cancel₀ h2v, one_smul, doubleA_omegaPlusVec] at hdiv
    rw [hdiv]
    congr 1
    ring
  have hB_u : (doubleB η u ξ t *ᵥ omegaPlusVec 1) (fun _ ↦ 1) =
      offShellBetheState η ξ t (fun _ : Fin 1 ↦ u) (fun _ ↦ 1) := by
    rw [offShellBetheState_succ]
    rfl
  simp only [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hD_omega, Matrix.mulVec_smul,
    Matrix.zero_mulVec, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hB_u,
    offShellBetheState_one_apply_one, Fin.prod_univ_one] at hvec
  have hu_kill : u - η / 2 - ξ = 0 := by dsimp [u, η, ξ]; norm_num
  rw [hu_kill, b_zero, zero_mul, add_zero] at hvec
  have hbη : b η ≠ 0 := by apply b_ne_zero_of_re_ne_zero; dsimp [η]; norm_num
  have hb_uvη : b (u + v + η) ≠ 0 := by
    apply b_ne_zero_of_re_ne_zero; dsimp [u, v, η]; norm_num
  have hb_c1 : b (v - η / 2 + ξ) ≠ 0 := by
    apply b_ne_zero_of_re_ne_zero; dsimp [v, η, ξ]; norm_num
  have hb_c2 : b (v - t 0 + η) ≠ 0 := by
    apply b_ne_zero_of_re_ne_zero; dsimp [v, t, η]; norm_num
  have hb_c3 : b (-v - t 0) ≠ 0 := by
    apply b_ne_zero_of_re_ne_zero; dsimp [v, t]; norm_num
  have hb_c4 : b (u - η / 2 + ξ) ≠ 0 := by
    apply b_ne_zero_of_re_ne_zero; dsimp [u, η, ξ]; norm_num
  have hb_c5 : b (u - t 0) ≠ 0 := by
    apply b_ne_zero_of_re_ne_zero; dsimp [u, t]; norm_num
  have hne : (2 : ℂ) * ((b η * b (u + v + η) / (b (u - v) * b (u + v))) *
      (b η / b (2 * v) * (b (v - η / 2 + ξ) * b (v - t 0 + η) * b (-v - t 0)) *
      (-b η * (b (u - η / 2 + ξ) * b (u - t 0))))) ≠ 0 :=
    mul_ne_zero (by norm_num) (mul_ne_zero (div_ne_zero (mul_ne_zero hbη hb_uvη)
      (mul_ne_zero hb1 hb2)) (mul_ne_zero (mul_ne_zero (div_ne_zero hbη h2v)
      (mul_ne_zero (mul_ne_zero hb_c1 hb_c2) hb_c3))
      (mul_ne_zero (neg_ne_zero.mpr hbη) (mul_ne_zero hb_c4 hb_c5))))
  exact hne hvec

/-! ### 3. Pseudovacuum Convention, $\Delta_\pm(u)$ Shifts, and Site-Factor Convention -/

/-- Annihilation of $\Omega = e_-^{\otimes N}$ by $\mathcal{B}(x)$ (`ReflectingBC12.tex:244, 247`),
in contrast with `offShellBetheState_one_ne_zero` over $\Omega_+ = e_+^{\otimes N}$. -/
theorem doubleB_annihilates_omegaVec (η u ξ : ℂ) {N : ℕ} (t : Fin N → ℂ) :
    doubleB η u ξ t *ᵥ omegaVec N = 0 :=
  doubleB_omegaVec η u ξ t

/-- Boundary-factor mismatch in the printed $\Delta_+(u)$ formula (`ReflectingBC12.tex:257, 280`)
at $u = 3, \eta = 2, \xi_- = 2$: $b(u + \xi_- \frac{\eta}{2}) = b(5) \neq b(4) =
b(u + \xi_- - \frac{\eta}{2})$. -/
theorem paper_deltaPlus_factor_ne :
    b ((3 : ℂ) + (2 : ℂ) * ((2 : ℂ) / 2)) ≠ b ((3 : ℂ) + (2 : ℂ) - (2 : ℂ) / 2) := by
  have h5 : (3 : ℂ) + 2 * (2 / 2) = ((5 : ℝ) : ℂ) := by norm_num
  have h4 : (3 : ℂ) + 2 - 2 / 2 = ((4 : ℝ) : ℂ) := by norm_num
  rw [h5, h4]
  exact (b_ofReal_ne_of_lt (by norm_num : (4 : ℝ) < 5)).symm

/-- Boundary-factor mismatch in the printed $\Delta_-(u)$ formula (`ReflectingBC12.tex:258, 281`)
at $u = 3, \eta = 2, \xi_+ = 0, \xi_- = 2$: $b(u - \xi_+ \frac{\eta}{2}) = b(3) \neq b(2) =
b(u - \xi_- + \frac{\eta}{2})$. -/
theorem paper_deltaMinus_factor_ne :
    b ((3 : ℂ) - (0 : ℂ) * ((2 : ℂ) / 2)) ≠ b ((3 : ℂ) - (2 : ℂ) + (2 : ℂ) / 2) := by
  have h3 : (3 : ℂ) - 0 * (2 / 2) = ((3 : ℝ) : ℂ) := by norm_num
  have h2 : (3 : ℂ) - 2 + 2 / 2 = ((2 : ℝ) : ℂ) := by norm_num
  rw [h3, h2]
  exact (b_ofReal_ne_of_lt (by norm_num : (2 : ℝ) < 3)).symm

/-- Counterexample (`ReflectingBC12.tex:257`): at $N = 1, t_0 = 0, u = 3, \eta = 2, \xi_- = 2$,
the exact vacuum eigenvalue `vacEigA` disagrees with the line-257 $\Delta_+(u)$ formula. -/
theorem vacEigA_ne_paper_deltaPlus :
    let t : Fin 1 → ℂ := fun _ ↦ 0
    vacEigA 2 3 2 t ≠
      b ((3 : ℂ) + (2 : ℂ) * ((2 : ℂ) / 2)) *
        (∏ i : Fin 1, b (3 - t i + 2)) * (∏ i : Fin 1, b (-3 - t i)) := by
  intro t heq
  rw [vacEigA_def] at heq
  have hprod : (∏ i : Fin 1, b (3 - t i + 2)) * (∏ i : Fin 1, b (-3 - t i)) ≠ 0 := by
    simp only [Fin.prod_univ_one, t, sub_zero]
    exact mul_ne_zero (b_ne_zero_of_re_ne_zero (by norm_num))
      (b_ne_zero_of_re_ne_zero (by norm_num))
  have heq' : b (3 - 2 / 2 + 2) * ((∏ i : Fin 1, b (3 - t i + 2)) *
      (∏ i : Fin 1, b (-3 - t i))) =
      b ((3 : ℂ) + 2 * (2 / 2)) * ((∏ i : Fin 1, b (3 - t i + 2)) *
      (∏ i : Fin 1, b (-3 - t i))) := by
    linear_combination heq
  have hfac := mul_right_cancel₀ hprod heq'
  rw [show (3 : ℂ) - 2 / 2 + 2 = 3 + 2 - 2 / 2 by ring] at hfac
  exact paper_deltaPlus_factor_ne hfac.symm

/-- Counterexample (`ReflectingBC12.tex:258`): at $N = 1, t_0 = 0, u = 3, \eta = 2, \xi_+ = 0,
\xi_- = 2$, the exact vacuum eigenvalue `vacEigDTilde` disagrees with line 258. -/
theorem vacEigDTilde_ne_paper_deltaMinus :
    let t : Fin 1 → ℂ := fun _ ↦ 0
    vacEigDTilde 2 3 2 t ≠
      -b (2 * (3 : ℂ) - 2) * b ((3 : ℂ) - (0 : ℂ) * ((2 : ℂ) / 2)) *
        (∏ i : Fin 1, b (-3 - t i + 2)) * (∏ i : Fin 1, b (3 - t i)) := by
  intro t heq
  rw [vacEigDTilde_eq] at heq
  have hb4 : -b (2 * (3 : ℂ) - 2) ≠ 0 :=
    neg_ne_zero.mpr (b_ne_zero_of_re_ne_zero (by norm_num))
  have hprod : (∏ i : Fin 1, b (-3 - t i + 2)) * (∏ i : Fin 1, b (3 - t i)) ≠ 0 := by
    simp only [Fin.prod_univ_one, t, sub_zero]
    exact mul_ne_zero (b_ne_zero_of_re_ne_zero (by norm_num))
      (b_ne_zero_of_re_ne_zero (by norm_num))
  have heq' : (-b (2 * (3 : ℂ) - 2) *
      ((∏ i : Fin 1, b (-3 - t i + 2)) * (∏ i : Fin 1, b (3 - t i)))) *
      b ((3 : ℂ) - 2 + 2 / 2) =
      (-b (2 * (3 : ℂ) - 2) *
      ((∏ i : Fin 1, b (-3 - t i + 2)) * (∏ i : Fin 1, b (3 - t i)))) *
      b ((3 : ℂ) - 0 * (2 / 2)) := by
    linear_combination heq
  exact paper_deltaMinus_factor_ne (mul_left_cancel₀ (mul_ne_zero hb4 hprod) heq').symm

/-- Printed single-site inhomogeneity factor from `ReflectingBC12.tex:266`:
$\frac{b(u - t_i + \eta) b(-u - t_i - \eta)}{b(u - t_i - \eta) b(-u - t_i + \eta)}$. -/
@[expose] noncomputable def siteFactorReflected (η u t_i : ℂ) : ℂ :=
  (b (u - t_i + η) * b (-u - t_i - η)) / (b (u - t_i - η) * b (-u - t_i + η))

/-- The line-266 reflected site factor `siteFactorReflected` differs from `exactSiteFactor`
already at $\eta = 1, u = 2, t_i = 0$. -/
theorem siteFactorReflected_ne_exactSiteFactor :
    siteFactorReflected 1 2 0 ≠ exactSiteFactor 1 2 0 := by
  intro h
  simp only [siteFactorReflected, exactSiteFactor_def, sub_zero, show (-2 : ℂ) - 1 = -3 by norm_num,
    show (-2 : ℂ) + 1 = -1 by norm_num, show (2 : ℂ) + 1 = 3 by norm_num,
    show (2 : ℂ) - 1 = 1 by norm_num, b_neg] at h
  have hb1 : b (1 : ℂ) ≠ 0 := b_ne_zero_of_re_ne_zero (by norm_num)
  have hb2 : b (2 : ℂ) ≠ 0 := b_ne_zero_of_re_ne_zero (by norm_num)
  have hb3 : b (3 : ℂ) ≠ 0 := b_ne_zero_of_re_ne_zero (by norm_num)
  have hpoly : (b (3 : ℂ) * (-b 3)) * (b 2 * (-b 1)) = (b 3 * (-b 2)) * (b 1 * (-b 1)) := by
    rw [div_eq_div_iff (mul_ne_zero hb1 (neg_ne_zero.mpr hb1))
      (mul_ne_zero hb2 (neg_ne_zero.mpr hb1))] at h
    exact h
  have hdiff : b (1 : ℂ) * b 2 * b 3 * (b 3 - b 1) = 0 := by
    linear_combination hpoly
  have hne : b (3 : ℂ) - b 1 ≠ 0 :=
    sub_ne_zero.mpr ((b_ofReal_ne_of_lt (by norm_num : (1 : ℝ) < 3)).symm)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hb1 hb2) hb3) hne hdiff

/-- For fixed $t_i$, the line-266 factor `siteFactorReflected η (z + c) t_i → (Complex.exp η)^4`
as $\mathrm{Re}(z) \to +\infty$, whereas `exactSiteFactor_tendsto_pow2_of_diverging_v` tends to
$q^2$. -/
theorem siteFactorReflected_tendsto_pow4_of_diverging_v (η c t_i : ℂ) :
    Tendsto (fun z : ℂ ↦ siteFactorReflected η (z + c) t_i) reAtTop (𝓝 (Complex.exp η ^ 4)) := by
  rw [reAtTop_def]
  have heq : (fun z : ℂ ↦ siteFactorReflected η (z + c) t_i) =
      fun z : ℂ ↦ (b (z + (c - t_i + η)) / b (z + (c - t_i - η))) *
        (b (z + (c + t_i + η)) / b (z + (c + t_i - η))) := by
    ext z
    simp only [siteFactorReflected]
    have h1 : z + c - t_i + η = z + (c - t_i + η) := by ring
    have h2 : z + c - t_i - η = z + (c - t_i - η) := by ring
    have h3 : -(z + c) - t_i - η = -(z + (c + t_i + η)) := by ring
    have h4 : -(z + c) - t_i + η = -(z + (c + t_i - η)) := by ring
    rw [h1, h2, h3, h4, b_neg, b_neg, mul_neg, mul_neg, neg_div_neg_eq, div_mul_div_comm]
  rw [heq]
  have h1 := b_ratio_tendsto_exp_pos (c - t_i + η) (c - t_i - η)
  have h2 := b_ratio_tendsto_exp_pos (c + t_i + η) (c + t_i - η)
  have hmul := h1.mul h2
  have hexp : Complex.exp ((c - t_i + η) - (c - t_i - η)) *
      Complex.exp ((c + t_i + η) - (c + t_i - η)) = Complex.exp η ^ 4 := by
    rw [← Complex.exp_add, ← Complex.exp_nat_mul]
    congr 1
    ring
  rwa [hexp] at hmul

/-! ### 4. Exponent $2\xi_-$ and $q$-Power in Proposition 3.1 -/

/-- Counterexample (Proposition 3.1, `ReflectingBC12.tex:299, 320`): for $\xi_+ = 0$ and
$\xi_- = 1$, the factor $e^{2\xi_+ + \xi_-}$ printed in lines 299 and 320 differs from the exact
factor $e^{2\xi_+ + 2\xi_-}$ obtained from line 319 and used in line 326. -/
theorem exp_two_xi_minus_ne_exp_xi_minus :
    Complex.exp (2 * (0 : ℂ) + (1 : ℂ)) ≠ Complex.exp (2 * (0 : ℂ) + 2 * (1 : ℂ)) := by
  intro h
  have hre := congrArg Complex.re h
  simp only [two_mul, zero_add, ← Complex.ofReal_one, ← Complex.ofReal_add,
    Complex.exp_ofReal_re] at hre
  have hlt : Real.exp 1 < Real.exp (1 + 1) := Real.exp_lt_exp.mpr (by norm_num)
  linarith

/-- Counterexample (Proposition 3.1, `ReflectingBC12.tex:319, 336-337`): on an
$N' = 2$ site chain at $\eta = 1$, the asymptotic site product $q^{4N' - 2} = q^6$ obtained from
line 266 (`siteFactorReflected_tendsto_pow4_of_diverging_v` plus diagonal $q^2$) differs from the
printed $q^{2N'} = q^4$ on lines 319 and 336–337 (while `exactSiteFactor` yields $q^{2N' - 2}$
on the finite sites in `bethe_limit_single_divergence`). -/
theorem exp_six_ne_exp_four :
    Complex.exp (1 : ℂ) ^ (4 * 2 - 2) ≠ Complex.exp (1 : ℂ) ^ (2 * 2) := by
  intro h
  have hn := congrArg norm h
  simp only [norm_pow, Complex.norm_exp, Complex.one_re, ← Real.exp_nat_mul] at hn
  have heq := Real.exp_injective hn
  norm_num at heq

/-- Counterexample (Proposition 3.1, `ReflectingBC12.tex:299, 320`): for an
$N' = 2$ site chain ($N = 1$ remaining finite site) and $M' = 1$ magnon ($M = 0$ remaining finite
rapidities) at $\eta = 1$, $\xi_+ = 0$, $\xi_- = 1$ ($q = e^1$), the printed formula for $w_M^2$
on lines 299 and 320 differs from the exact single-divergence quadratic equation
`single_divergence_wSq_eq`. -/
theorem paper_single_divergence_wSq_ne_exact :
    let q : ℂ := Complex.exp 1
    let ξ_plus : ℂ := 0
    let ξ_minus : ℂ := 1
    q ^ 2 * ((q ^ (4 * 1) - Complex.exp (2 * ξ_plus + ξ_minus) * q ^ (2 * 2)) /
        (q ^ (4 * 1) - Complex.exp (2 * ξ_plus + ξ_minus) * q ^ (2 * 2 + 4))) ≠
      (q ^ (4 * 0 + 2) - Complex.exp (2 * ξ_plus + 2 * ξ_minus) * q ^ (2 * 1)) /
        (q ^ (4 * 0 + 2) - Complex.exp (2 * ξ_plus + 2 * ξ_minus) * q ^ (2 * 1 + 2)) := by
  intro q ξ_plus ξ_minus heq
  have hre := congrArg Complex.re heq
  have hq : q = ((Real.exp 1 : ℝ) : ℂ) := by simp [q, Complex.ofReal_exp]
  have he1 : Complex.exp (2 * ξ_plus + ξ_minus) = ((Real.exp 1 : ℝ) : ℂ) := by
    simp [ξ_plus, ξ_minus, Complex.ofReal_exp]
  have he2 : Complex.exp (2 * ξ_plus + 2 * ξ_minus) = ((Real.exp 1 ^ 2 : ℝ) : ℂ) := by
    simp only [ξ_plus, ξ_minus, mul_zero, zero_add, mul_one]
    rw [show (2 : ℂ) = (2 : ℕ) * (1 : ℂ) by norm_num, Complex.exp_nat_mul,
      ← Complex.ofReal_one, ← Complex.ofReal_exp]
    push_cast
    rfl
  rw [hq, he1, he2] at hre
  norm_cast at hre
  set e : ℝ := Real.exp 1
  have he_gt : 1 < e := Real.one_lt_exp_iff.mpr zero_lt_one
  have he_pos : 0 < e := lt_trans zero_lt_one he_gt
  have hden1 : e ^ (4 * 1) - e * e ^ (2 * 2 + 4) ≠ 0 := by
    intro h0
    have hlt : e ^ 4 < e ^ 9 := pow_lt_pow_right₀ he_gt (by norm_num)
    ring_nf at h0
    linarith
  have hden2 : e ^ (4 * 0 + 2) - e ^ 2 * e ^ (2 * 1 + 2) ≠ 0 := by
    intro h0
    have hlt : e ^ 2 < e ^ 6 := pow_lt_pow_right₀ he_gt (by norm_num)
    ring_nf at h0
    linarith
  have hcross : e ^ 2 * (e ^ (4 * 1) - e * e ^ (2 * 2)) *
        (e ^ (4 * 0 + 2) - e ^ 2 * e ^ (2 * 1 + 2)) =
      (e ^ (4 * 0 + 2) - e ^ 2 * e ^ (2 * 1)) * (e ^ (4 * 1) - e * e ^ (2 * 2 + 4)) := by
    field_simp [hden1, hden2] at hre
    linarith
  have hfac : (e ^ (4 * 0 + 2) - e ^ 2 * e ^ (2 * 1)) * (e ^ (4 * 1) - e * e ^ (2 * 2 + 4)) -
      e ^ 2 * (e ^ (4 * 1) - e * e ^ (2 * 2)) *
        (e ^ (4 * 0 + 2) - e ^ 2 * e ^ (2 * 1 + 2)) =
      e ^ 6 * (e - 1) * (e ^ 2 - 1) * (1 + e + e ^ 3) := by ring
  have hpos : 0 < e ^ 6 * (e - 1) * (e ^ 2 - 1) * (1 + e + e ^ 3) := by
    refine mul_pos (mul_pos (mul_pos (pow_pos he_pos 6) (sub_pos.mpr he_gt)) ?_) ?_
    · nlinarith
    · positivity
  linarith

/-! ### 5. Magnon Basis Dimension on the $N - 1$ Remaining Sites -/

/-- Repaired dimension count (Lemma 4.2, `ReflectingBC12.tex:475-500`): on the
$N - 1$ remaining sites after factoring out site $N$, the $1$-magnon subspace has dimension
$N - 1$ (and in particular dimension $0$ when $N = 1$), so the single-magnon basis is indexed by
$r \in \{0, \dots, N - 2\}$ rather than $r \in \{0, \dots, N - 1\}$. -/
theorem oneMagnon_remaining_sites_finrank (N : ℕ) :
    Module.finrank ℂ (magnonSector (N - 1) 1) = N - 1 := by
  rw [finrank_magnonSector, Nat.choose_one_right]

/-- Base case $N = 1$ of `oneMagnon_remaining_sites_finrank`: the remaining $(1 - 1)$-site
$1$-magnon subspace has dimension $0$, matching `two_div_lin_dep` and `two_div_lin_dep_tendsto`
over `Fin (N - 1)`. -/
theorem oneMagnon_remaining_sites_finrank_one :
    Module.finrank ℂ (magnonSector (1 - 1) 1) = 0 := by
  rw [oneMagnon_remaining_sites_finrank]

end Papers.arxiv_1709_07416
