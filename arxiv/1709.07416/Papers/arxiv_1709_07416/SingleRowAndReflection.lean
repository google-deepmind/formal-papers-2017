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

public import Papers.arxiv_1709_07416.RMatrixAndReflection

/-!
# Single-Row and Double-Row Monodromy Matrices, RTT, and Reflection Equation

Formalizes the $N$-site spin-$\frac{1}{2}$ Hilbert space `SpinChainHilbert`, the single-row
monodromy matrix $T(x, \vec{t})$ and its $RTT$ relation (`rtt_relation`), and Sklyanin's
double-row monodromy matrix $U(x, \vec{t}, \xi)$ together with the operator reflection
equation (`doubleRowMonodromy_reflection_eq`, `ReflectingBC12.tex`, Section 2.1).
-/

public section

namespace Papers.arxiv_1709_07416

open Matrix
open scoped BigOperators

/-! ### Spin-Chain Hilbert Space and Quantum Operators -/

/-- The $N$-site spin-$\frac{1}{2}$ Hilbert space $(\mathbb{C}^2)^{\otimes N}$ represented in
the computational spin basis `Fin N → Fin 2` (`0` = $e_+$, `1` = $e_-$). -/
abbrev SpinChainHilbert (N : ℕ) := (Fin N → Fin 2) → ℂ

/-- Linear operators on the $N$-site spin-$\frac{1}{2}$ Hilbert space. -/
abbrev QuantumOp (N : ℕ) := Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ

/-- Computational basis vector $|\sigma\rangle$ for a spin configuration `σ : Fin N → Fin 2`. -/
@[expose] noncomputable def spinBasisVec {N : ℕ} (σ : Fin N → Fin 2) : SpinChainHilbert N :=
  Pi.single σ 1
@[simp] theorem spinBasisVec_apply {N : ℕ} (σ τ : Fin N → Fin 2) :
    spinBasisVec σ τ = if τ = σ then 1 else 0 := Pi.single_apply σ (1 : ℂ) τ
@[simp] theorem mulVec_spinBasisVec {N : ℕ} (A : QuantumOp N) (σ τ : Fin N → Fin 2) :
    (A *ᵥ spinBasisVec σ) τ = A τ σ := by simp [Matrix.mulVec, dotProduct, spinBasisVec_apply]

/-- The all-down pseudovacuum state $\Omega = e_-^{\otimes N}$ (`1` at every site). -/
@[expose] noncomputable def omegaVec (N : ℕ) : SpinChainHilbert N := spinBasisVec (fun _ ↦ 1)
theorem omegaVec_def (N : ℕ) : omegaVec N = spinBasisVec (fun _ ↦ 1) := rfl
/-- The all-up reference state $\Omega_+ = e_+^{\otimes N}$ (`0` at every site). -/
@[expose] noncomputable def omegaPlusVec (N : ℕ) : SpinChainHilbert N := spinBasisVec (fun _ ↦ 0)
theorem omegaPlusVec_def (N : ℕ) : omegaPlusVec N = spinBasisVec (fun _ ↦ 0) := rfl
private theorem eq_of_init_and_last {N : ℕ} {σ σ' : Fin (N + 1) → Fin 2}
    (hinit : Fin.init σ = Fin.init σ') (hlast : σ (Fin.last N) = σ' (Fin.last N)) : σ = σ' := by
  rw [← Fin.snoc_init_self σ, ← Fin.snoc_init_self σ', hinit, hlast]

/-- Embedding an operator on the first $N$ sites into $N + 1$ sites acting as the identity on
the last site `Fin.last N`. -/
@[expose] noncomputable def liftInitOp {N : ℕ} (A : QuantumOp N) : QuantumOp (N + 1) :=
  Matrix.of fun σ σ' ↦ if σ (Fin.last N) = σ' (Fin.last N) then A (Fin.init σ) (Fin.init σ') else 0
@[simp] theorem liftInitOp_apply {N : ℕ} (A : QuantumOp N) (σ σ' : Fin (N + 1) → Fin 2) :
    liftInitOp A σ σ' =
      if σ (Fin.last N) = σ' (Fin.last N) then A (Fin.init σ) (Fin.init σ') else 0 := rfl
@[simp] theorem liftInitOp_one (N : ℕ) : liftInitOp (1 : QuantumOp N) = 1 := by
  ext σ σ'; simp only [liftInitOp_apply, Matrix.one_apply]
  by_cases h1 : σ (Fin.last N) = σ' (Fin.last N)
  · by_cases h2 : Fin.init σ = Fin.init σ'
    · simp [eq_of_init_and_last h2 h1]
    · simp [h1, h2, show σ ≠ σ' from fun h ↦ h2 (congrArg Fin.init h)]
  · simp [h1, show σ ≠ σ' from fun h ↦ h1 (congrFun h (Fin.last N))]
@[simp] theorem liftInitOp_zero (N : ℕ) : liftInitOp (0 : QuantumOp N) = 0 := by ext σ σ'; simp
@[simp] theorem liftInitOp_add {N : ℕ} (A B : QuantumOp N) :
    liftInitOp (A + B) = liftInitOp A + liftInitOp B := by ext σ σ'; simp; split_ifs <;> simp
@[simp] theorem liftInitOp_smul {N : ℕ} (c : ℂ) (A : QuantumOp N) :
    liftInitOp (c • A) = c • liftInitOp A := by
  ext σ σ'; simp only [liftInitOp_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp
private theorem liftInitOp_sum {N : ℕ} {ι : Type*} (s : Finset ι) (f : ι → QuantumOp N) :
    liftInitOp (∑ i ∈ s, f i) = ∑ i ∈ s, liftInitOp (f i) := by
  ext σ σ'; simp only [liftInitOp_apply, Matrix.sum_apply]; split_ifs <;> simp
private theorem liftInitOp_algebraMap (N : ℕ) (z : ℂ) :
    liftInitOp (algebraMap ℂ (QuantumOp N) z) = algebraMap ℂ (QuantumOp (N + 1)) z := by
  simp only [Algebra.algebraMap_eq_smul_one, liftInitOp_smul, liftInitOp_one]

theorem liftInitOp_mul {N : ℕ} (A B : QuantumOp N) :
    liftInitOp (A * B) = liftInitOp A * liftInitOp B := by
  ext σ σ'; simp only [liftInitOp_apply, Matrix.mul_apply]
  let e : (Fin N → Fin 2) × Fin 2 ≃ (Fin (N + 1) → Fin 2) :=
    { toFun := fun p ↦ Fin.snoc p.1 p.2, invFun := fun ρ ↦ (Fin.init ρ, ρ (Fin.last N)),
      left_inv := fun ⟨τ, s⟩ ↦ by simp, right_inv := fun ρ ↦ Fin.snoc_init_self ρ }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp only [e, Equiv.coe_fn_mk, Fin.snoc_last, Fin.init_snoc]
  split_ifs with h
  · simp_rw [← h]; simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · symm; refine Finset.sum_eq_zero fun τ _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases hs : σ (Fin.last N) = s
    · subst hs; simp [h]
    · simp [hs]

/-- Entrywise application of `liftInitOp` to an auxiliary $2 \times 2$ matrix of operators. -/
@[expose] noncomputable def liftInitOpMatrix {N : ℕ}
    (M : Matrix (Fin 2) (Fin 2) (QuantumOp N)) : Matrix (Fin 2) (Fin 2) (QuantumOp (N + 1)) :=
  M.map liftInitOp

@[simp] theorem liftInitOpMatrix_apply {N : ℕ} (M : Matrix (Fin 2) (Fin 2) (QuantumOp N))
    (a c : Fin 2) : liftInitOpMatrix M a c = liftInitOp (M a c) := rfl
@[simp] theorem liftInitOpMatrix_one (N : ℕ) :
    liftInitOpMatrix (1 : Matrix (Fin 2) (Fin 2) (QuantumOp N)) = 1 := by
  refine Matrix.ext fun a c ↦ ?_; fin_cases a <;> fin_cases c <;> simp
theorem liftInitOpMatrix_mul {N : ℕ} (M₁ M₂ : Matrix (Fin 2) (Fin 2) (QuantumOp N)) :
    liftInitOpMatrix (M₁ * M₂) = liftInitOpMatrix M₁ * liftInitOpMatrix M₂ := by
  refine Matrix.ext fun a c ↦ ?_; simp [liftInitOpMatrix, Matrix.mul_apply, liftInitOp_mul]
@[simp] theorem liftInitOpMatrix_smul {N : ℕ} (c : ℂ) (M : Matrix (Fin 2) (Fin 2) (QuantumOp N)) :
    liftInitOpMatrix (c • M) = c • liftInitOpMatrix M := by
  refine Matrix.ext fun a c' ↦ ?_; simp [liftInitOpMatrix]

/-- Lifting an operator preserves constant-spin eigenvectors. -/
theorem liftInitOp_mulVec_spinBasisVec {N : ℕ} {A : QuantumOp N} {c : ℂ} (s : Fin 2)
    (hA : A *ᵥ spinBasisVec (fun _ ↦ s) = c • spinBasisVec (fun _ ↦ s)) :
    liftInitOp A *ᵥ spinBasisVec (fun _ ↦ s) = c • spinBasisVec (fun _ ↦ s) := by
  ext σ
  have hentry : ∀ τ, A τ (fun _ ↦ s) = if τ = (fun _ ↦ s) then c else 0 := fun τ ↦ by
    simpa using congrFun hA τ
  have hinit_const : Fin.init (fun _ : Fin (N + 1) ↦ s) = fun _ : Fin N ↦ s := rfl
  simp only [mulVec_spinBasisVec, liftInitOp_apply, Pi.smul_apply, spinBasisVec_apply, smul_eq_mul]
  by_cases hlast : σ (Fin.last N) = s
  · by_cases hinit : Fin.init σ = (fun _ ↦ s)
    · simp [eq_of_init_and_last (σ' := fun _ ↦ s) hinit hlast, hinit_const, hentry]
    · simp [hlast, hinit, show σ ≠ (fun _ ↦ s) from fun h ↦ hinit (congrArg Fin.init h),
        hinit_const, hentry]
  · simp [hlast, show σ ≠ (fun _ ↦ s) from fun h ↦ hlast (congrFun h (Fin.last N))]

/-! ### Single-Site Lax Matrix, Single-Row Monodromy, and RTT Relation -/

/-- Single-site Lax operator $L_{0, i}(x - t) = R_{0, i}(x - t)$ viewed as a $2 \times 2$ matrix
in auxiliary space with entries in `QuantumOp N` acting non-trivially only at site `i`. -/
@[expose] noncomputable def laxMatrix (η x t : ℂ) (N : ℕ) (i : Fin N) :
    Matrix (Fin 2) (Fin 2) (QuantumOp N) :=
  Matrix.of fun a c ↦ Matrix.of fun σ σ' ↦
    if ∀ j, j ≠ i → σ j = σ' j then rMatrix η (x - t) (a, σ i) (c, σ' i) else 0

@[simp] theorem laxMatrix_apply (η x t : ℂ) (N : ℕ) (i : Fin N) (a c : Fin 2)
    (σ σ' : Fin N → Fin 2) :
    laxMatrix η x t N i a c σ σ' =
      if ∀ j, j ≠ i → σ j = σ' j then rMatrix η (x - t) (a, σ i) (c, σ' i) else 0 := rfl

theorem laxMatrix_one_apply (η x t : ℂ) (a c : Fin 2) (σ σ' : Fin 1 → Fin 2) :
    laxMatrix η x t 1 0 a c σ σ' = rMatrix η (x - t) (a, σ 0) (c, σ' 0) := by
  rw [laxMatrix_apply]; exact ite_eq_left fun j hj ↦ (hj (Subsingleton.elim j 0)).elim

private lemma eq_snoc_init_of_ne_last {N : ℕ} {σ ρ : Fin (N + 1) → Fin 2}
    (h : ∀ j, j ≠ Fin.last N → σ j = ρ j) :
    ρ = Fin.snoc (Fin.init σ) (ρ (Fin.last N)) := by
  funext j; induction j using Fin.lastCases with
  | last => simp | cast k => simp [Fin.init_def, h k.castSucc (Fin.castSucc_ne_last k)]

private lemma snoc_init_eq_ne_last {N : ℕ} (σ : Fin (N + 1) → Fin 2) (s : Fin 2) :
    ∀ j, j ≠ Fin.last N → σ j = Fin.snoc (Fin.init σ) s j := by
  intro j hj; induction j using Fin.lastCases with
  | last => exact (hj rfl).elim | cast k => simp [Fin.init_def]

/-- The Lax operator at the last site `Fin.last N` commutes with any operator supported on the
first $N$ sites. -/
theorem laxMatrix_last_comm_liftInitOp (η x s : ℂ) {N : ℕ} (a c : Fin 2) (A : QuantumOp N) :
    laxMatrix η x s (N + 1) (Fin.last N) a c * liftInitOp A =
      liftInitOp A * laxMatrix η x s (N + 1) (Fin.last N) a c := by
  ext σ σ'; simp only [Matrix.mul_apply, laxMatrix_apply, liftInitOp_apply]
  have h1 : (∑ ρ : Fin (N + 1) → Fin 2,
      (if ∀ j, j ≠ Fin.last N → σ j = ρ j then
        rMatrix η (x - s) (a, σ (Fin.last N)) (c, ρ (Fin.last N)) else 0) *
      (if ρ (Fin.last N) = σ' (Fin.last N) then A (Fin.init ρ) (Fin.init σ') else 0)) =
      rMatrix η (x - s) (a, σ (Fin.last N)) (c, σ' (Fin.last N)) *
        A (Fin.init σ) (Fin.init σ') := by
    rw [Finset.sum_eq_single (Fin.snoc (Fin.init σ) (σ' (Fin.last N)))]
    · simp only [↓reduceIte, Fin.snoc_last, Fin.init_snoc,
        ite_eq_left_iff.mpr fun h ↦ (h (snoc_init_eq_ne_last σ _)).elim]
    · intro ρ _ hρ; by_cases hlast : ρ (Fin.last N) = σ' (Fin.last N)
      · by_cases hall : ∀ j, j ≠ Fin.last N → σ j = ρ j
        · exact (hρ (by rw [eq_snoc_init_of_ne_last hall, hlast])).elim
        · simp [hall]
      · simp [hlast]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have h2 : (∑ ρ : Fin (N + 1) → Fin 2,
      (if σ (Fin.last N) = ρ (Fin.last N) then A (Fin.init σ) (Fin.init ρ) else 0) *
      (if ∀ j, j ≠ Fin.last N → ρ j = σ' j then
        rMatrix η (x - s) (a, ρ (Fin.last N)) (c, σ' (Fin.last N)) else 0)) =
      A (Fin.init σ) (Fin.init σ') *
        rMatrix η (x - s) (a, σ (Fin.last N)) (c, σ' (Fin.last N)) := by
    rw [Finset.sum_eq_single (Fin.snoc (Fin.init σ') (σ (Fin.last N)))]
    · simp only [↓reduceIte, Fin.snoc_last, Fin.init_snoc,
        ite_eq_left_iff.mpr fun h ↦ (h fun j hj ↦ (snoc_init_eq_ne_last σ' _ j hj).symm).elim]
    · intro ρ _ hρ; by_cases hlast : σ (Fin.last N) = ρ (Fin.last N)
      · by_cases hall : ∀ j, j ≠ Fin.last N → ρ j = σ' j
        · exact (hρ (by rw [eq_snoc_init_of_ne_last fun j hj ↦ (hall j hj).symm, ← hlast])).elim
        · simp [hall]
      · simp [hlast]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  rw [h1, h2, mul_comm]

/-- Single-row monodromy matrix $T(x, t_1 \cdots t_N) = R_{0N}(x - t_N) \cdots R_{01}(x - t_1)$
with inhomogeneities `t : Fin N → ℂ`. -/
@[expose] noncomputable def singleRowMonodromy (η x : ℂ) :
    {N : ℕ} → (Fin N → ℂ) → Matrix (Fin 2) (Fin 2) (QuantumOp N)
  | 0, _ => 1
  | N + 1, t =>
    laxMatrix η x (t (Fin.last N)) (N + 1) (Fin.last N) *
      liftInitOpMatrix (singleRowMonodromy η x (Fin.init t))

@[simp] theorem singleRowMonodromy_zero (η x : ℂ) (t : Fin 0 → ℂ) :
    singleRowMonodromy η x t = 1 := rfl
theorem singleRowMonodromy_succ (η x : ℂ) {N : ℕ} (t : Fin (N + 1) → ℂ) :
    singleRowMonodromy η x t = laxMatrix η x (t (Fin.last N)) (N + 1) (Fin.last N) *
      liftInitOpMatrix (singleRowMonodromy η x (Fin.init t)) := rfl
theorem singleRowMonodromy_one (η x : ℂ) (t : Fin 1 → ℂ) :
    singleRowMonodromy η x t = laxMatrix η x (t 0) 1 0 := by
  rw [singleRowMonodromy_succ, singleRowMonodromy_zero, liftInitOpMatrix_one, mul_one]; rfl

/-- Reverse-ordered single-row monodromy matrix
$\overline{T}(x, t_1 \cdots t_N) = R_{01}(x - t_1) \cdots R_{0N}(x - t_N)$ arising from
auxiliary transposition of $T(-x, \vec{t})$. -/
@[expose] noncomputable def revSingleRowMonodromy (η x : ℂ) :
    {N : ℕ} → (Fin N → ℂ) → Matrix (Fin 2) (Fin 2) (QuantumOp N)
  | 0, _ => 1
  | N + 1, t =>
    liftInitOpMatrix (revSingleRowMonodromy η x (Fin.init t)) *
      laxMatrix η x (t (Fin.last N)) (N + 1) (Fin.last N)

@[simp] theorem revSingleRowMonodromy_zero (η x : ℂ) (t : Fin 0 → ℂ) :
    revSingleRowMonodromy η x t = 1 := rfl
theorem revSingleRowMonodromy_succ (η x : ℂ) {N : ℕ} (t : Fin (N + 1) → ℂ) :
    revSingleRowMonodromy η x t = liftInitOpMatrix (revSingleRowMonodromy η x (Fin.init t)) *
      laxMatrix η x (t (Fin.last N)) (N + 1) (Fin.last N) := rfl

/-- Operator entry $A(x)$ (`(0,0)`) of the single-row monodromy matrix $T(x, \vec{t})$. -/
@[expose] noncomputable def monoA (η x : ℂ) {N : ℕ} (t : Fin N → ℂ) : QuantumOp N :=
  singleRowMonodromy η x t 0 0
/-- Operator entry $B(x)$ (`(0,1)`) of the single-row monodromy matrix $T(x, \vec{t})$. -/
@[expose] noncomputable def monoB (η x : ℂ) {N : ℕ} (t : Fin N → ℂ) : QuantumOp N :=
  singleRowMonodromy η x t 0 1
/-- Operator entry $C(x)$ (`(1,0)`) of the single-row monodromy matrix $T(x, \vec{t})$. -/
@[expose] noncomputable def monoC (η x : ℂ) {N : ℕ} (t : Fin N → ℂ) : QuantumOp N :=
  singleRowMonodromy η x t 1 0
/-- Operator entry $D(x)$ (`(1,1)`) of the single-row monodromy matrix $T(x, \vec{t})$. -/
@[expose] noncomputable def monoD (η x : ℂ) {N : ℕ} (t : Fin N → ℂ) : QuantumOp N :=
  singleRowMonodromy η x t 1 1
theorem monoA_def (η x : ℂ) {N : ℕ} (t : Fin N → ℂ) :
    monoA η x t = singleRowMonodromy η x t 0 0 := rfl
theorem monoB_def (η x : ℂ) {N : ℕ} (t : Fin N → ℂ) :
    monoB η x t = singleRowMonodromy η x t 0 1 := rfl
theorem monoC_def (η x : ℂ) {N : ℕ} (t : Fin N → ℂ) :
    monoC η x t = singleRowMonodromy η x t 1 0 := rfl
theorem monoD_def (η x : ℂ) {N : ℕ} (t : Fin N → ℂ) :
    monoD η x t = singleRowMonodromy η x t 1 1 := rfl

/-- First auxiliary-space embedding $T_1 = T \otimes I_2$. -/
@[expose] noncomputable def aux1 {N : ℕ} (T : Matrix (Fin 2) (Fin 2) (QuantumOp N)) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (QuantumOp N) :=
  Matrix.of fun p q ↦ if p.2 = q.2 then T p.1 q.1 else 0
/-- Second auxiliary-space embedding $T_2 = I_2 \otimes T$. -/
@[expose] noncomputable def aux2 {N : ℕ} (T : Matrix (Fin 2) (Fin 2) (QuantumOp N)) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (QuantumOp N) :=
  Matrix.of fun p q ↦ if p.1 = q.1 then T p.2 q.2 else 0
/-- Scalar $R$-matrix $R_{12}(u)$ embedded into `QuantumOp N` matrices. -/
@[expose] noncomputable def auxR12 (N : ℕ) (η u : ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (QuantumOp N) :=
  (rMatrix η u).map (algebraMap ℂ (QuantumOp N))

@[simp] theorem aux1_apply {N : ℕ} (T : Matrix (Fin 2) (Fin 2) (QuantumOp N))
    (p q : Fin 2 × Fin 2) : aux1 T p q = if p.2 = q.2 then T p.1 q.1 else 0 := rfl
@[simp] theorem aux2_apply {N : ℕ} (T : Matrix (Fin 2) (Fin 2) (QuantumOp N))
    (p q : Fin 2 × Fin 2) : aux2 T p q = if p.1 = q.1 then T p.2 q.2 else 0 := rfl
@[simp] theorem auxR12_apply (N : ℕ) (η u : ℂ) (p q : Fin 2 × Fin 2) :
    auxR12 N η u p q = algebraMap ℂ (QuantumOp N) (rMatrix η u p q) := rfl

@[simp] theorem aux1_one (N : ℕ) : aux1 (1 : Matrix (Fin 2) (Fin 2) (QuantumOp N)) = 1 := by
  refine Matrix.ext fun ⟨a1, a2⟩ ⟨c1, c2⟩ ↦ ?_
  fin_cases a1 <;> fin_cases a2 <;> fin_cases c1 <;> fin_cases c2 <;> simp
@[simp] theorem aux2_one (N : ℕ) : aux2 (1 : Matrix (Fin 2) (Fin 2) (QuantumOp N)) = 1 := by
  refine Matrix.ext fun ⟨a1, a2⟩ ⟨c1, c2⟩ ↦ ?_
  fin_cases a1 <;> fin_cases a2 <;> fin_cases c1 <;> fin_cases c2 <;> simp
@[simp] theorem aux1_smul {N : ℕ} (c : ℂ) (T : Matrix (Fin 2) (Fin 2) (QuantumOp N)) :
    aux1 (c • T) = c • aux1 T := by refine Matrix.ext fun ⟨_, _⟩ ⟨_, _⟩ ↦ ?_; simp
@[simp] theorem aux2_smul {N : ℕ} (c : ℂ) (T : Matrix (Fin 2) (Fin 2) (QuantumOp N)) :
    aux2 (c • T) = c • aux2 T := by refine Matrix.ext fun ⟨_, _⟩ ⟨_, _⟩ ↦ ?_; simp

theorem aux1_mul {N : ℕ} (T₁ T₂ : Matrix (Fin 2) (Fin 2) (QuantumOp N)) :
    aux1 (T₁ * T₂) = aux1 T₁ * aux1 T₂ := by
  refine Matrix.ext fun ⟨a1, a2⟩ ⟨c1, c2⟩ ↦ ?_
  fin_cases a1 <;> fin_cases a2 <;> fin_cases c1 <;> fin_cases c2 <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
theorem aux2_mul {N : ℕ} (T₁ T₂ : Matrix (Fin 2) (Fin 2) (QuantumOp N)) :
    aux2 (T₁ * T₂) = aux2 T₁ * aux2 T₂ := by
  refine Matrix.ext fun ⟨a1, a2⟩ ⟨c1, c2⟩ ↦ ?_
  fin_cases a1 <;> fin_cases a2 <;> fin_cases c1 <;> fin_cases c2 <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
theorem aux1_comm_aux2_of_comm {N : ℕ} {T₁ T₂ : Matrix (Fin 2) (Fin 2) (QuantumOp N)}
    (hcomm : ∀ a b c d, T₁ a b * T₂ c d = T₂ c d * T₁ a b) :
    aux1 T₁ * aux2 T₂ = aux2 T₂ * aux1 T₁ := by
  refine Matrix.ext fun ⟨a1, a2⟩ ⟨c1, c2⟩ ↦ ?_
  fin_cases a1 <;> fin_cases a2 <;> fin_cases c1 <;> fin_cases c2 <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, hcomm]

private theorem aux1_liftInitOpMatrix {N : ℕ} (T : Matrix (Fin 2) (Fin 2) (QuantumOp N)) :
    aux1 (liftInitOpMatrix T) = (aux1 T).map liftInitOp := by
  refine Matrix.ext fun ⟨_, _⟩ ⟨_, _⟩ ↦ ?_; simp; split_ifs <;> simp
private theorem aux2_liftInitOpMatrix {N : ℕ} (T : Matrix (Fin 2) (Fin 2) (QuantumOp N)) :
    aux2 (liftInitOpMatrix T) = (aux2 T).map liftInitOp := by
  refine Matrix.ext fun ⟨_, _⟩ ⟨_, _⟩ ↦ ?_; simp; split_ifs <;> simp
private theorem auxR12_liftInitOpMatrix (N : ℕ) (η u : ℂ) :
    auxR12 (N + 1) η u = (auxR12 N η u).map liftInitOp := by
  refine Matrix.ext fun p q ↦ ?_; simp [auxR12_apply, liftInitOp_algebraMap]
private theorem map_liftInitOp_mul {N : ℕ}
    (A B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (QuantumOp N)) :
    (A * B).map liftInitOp = A.map liftInitOp * B.map liftInitOp := by
  refine Matrix.ext fun p q ↦ ?_
  simp only [Matrix.map_apply, Matrix.mul_apply, liftInitOp_sum, liftInitOp_mul]

private lemma site_sum_collapse {N : ℕ} (i : Fin N) (σ σ' : Fin N → Fin 2)
    (hoff : ∀ j, j ≠ i → σ j = σ' j) (f : Fin 2 → ℂ) :
    (∑ ρ : Fin N → Fin 2,
      if (∀ j, j ≠ i → σ j = ρ j) ∧ (∀ j, j ≠ i → ρ j = σ' j) then f (ρ i) else 0) =
      ∑ t : Fin 2, f t := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Function.update σ i)))]
  · rw [Finset.sum_image (fun t1 _ t2 _ h ↦ by simpa using congrFun h i)]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have h1 : ∀ j, j ≠ i → σ j = Function.update σ i t j := fun j hj ↦ by simp [hj]
    have h2 : ∀ j, j ≠ i → Function.update σ i t j = σ' j := fun j hj ↦ by simp [hj, hoff j hj]
    simp only [Function.update_self]; exact ite_eq_left_iff.mpr fun h ↦ (h ⟨h1, h2⟩).elim
  · intro ρ _ hnot; split_ifs with h
    · exfalso; apply hnot; refine Finset.mem_image.mpr ⟨ρ i, Finset.mem_univ _, ?_⟩
      funext j; by_cases hj : j = i <;> simp [hj, h.1]
    · rfl

private lemma auxR12_mul_apply (N : ℕ) (η u : ℂ)
    (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (QuantumOp N))
    (a1 a2 c1 c2 : Fin 2) (σ σ' : Fin N → Fin 2) :
    (auxR12 N η u * M) (a1, a2) (c1, c2) σ σ' =
      ∑ b1 : Fin 2, ∑ b2 : Fin 2, rMatrix η u (a1, a2) (b1, b2) * M (b1, b2) (c1, c2) σ σ' := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]; simp [Matrix.algebraMap_eq_diagonal]

private lemma mul_auxR12_apply (N : ℕ) (η u : ℂ)
    (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (QuantumOp N))
    (a1 a2 c1 c2 : Fin 2) (σ σ' : Fin N → Fin 2) :
    (M * auxR12 N η u) (a1, a2) (c1, c2) σ σ' =
      ∑ b1 : Fin 2, ∑ b2 : Fin 2, M (a1, a2) (b1, b2) σ σ' * rMatrix η u (b1, b2) (c1, c2) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]; simp [Matrix.algebraMap_eq_diagonal]

private lemma aux1_lax_mul_aux2_lax_apply (η x1 x2 : ℂ) (N : ℕ) (i : Fin N)
    (b1 b2 c1 c2 : Fin 2) (σ σ' : Fin N → Fin 2) :
    (aux1 (laxMatrix η x1 0 N i) * aux2 (laxMatrix η x2 0 N i)) (b1, b2) (c1, c2) σ σ' =
      if ∀ j, j ≠ i → σ j = σ' j then
        ∑ t : Fin 2, rMatrix η x1 (b1, σ i) (c1, t) * rMatrix η x2 (b2, t) (c2, σ' i)
      else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [aux1_apply, aux2_apply, ite_mul, zero_mul, mul_ite, mul_zero,
    Matrix.sum_apply, Matrix.ite_apply, Matrix.zero_apply, Matrix.mul_apply,
    laxMatrix_apply, sub_zero]
  by_cases hoff : ∀ j, j ≠ i → σ j = σ' j
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hoff).elim]
    have hsc := site_sum_collapse i σ σ' hoff
      fun t ↦ rMatrix η x1 (b1, σ i) (c1, t) * rMatrix η x2 (b2, t) (c2, σ' i)
    rw [← hsc]
    rcases Fin.exists_fin_two.mp ⟨b2, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨c1, rfl⟩ with rfl | rfl <;>
      (simp only [Fin.sum_univ_two, one_ne_zero, zero_ne_one, ↓reduceIte, zero_add, add_zero]
       refine Finset.sum_congr rfl fun ρ _ ↦ ?_
       split_ifs <;> simp_all)
  · rw [ite_eq_right_iff.mpr fun h ↦ (hoff h).elim]
    refine Finset.sum_eq_zero fun p1 _ ↦ Finset.sum_eq_zero fun p2 _ ↦ ?_
    split_ifs <;> try rfl
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    split_ifs with h1 <;> simp_all

private lemma aux2_lax_mul_aux1_lax_apply (η x1 x2 : ℂ) (N : ℕ) (i : Fin N)
    (a1 a2 b1 b2 : Fin 2) (σ σ' : Fin N → Fin 2) :
    (aux2 (laxMatrix η x2 0 N i) * aux1 (laxMatrix η x1 0 N i)) (a1, a2) (b1, b2) σ σ' =
      if ∀ j, j ≠ i → σ j = σ' j then
        ∑ t : Fin 2, rMatrix η x2 (a2, σ i) (b2, t) * rMatrix η x1 (a1, t) (b1, σ' i)
      else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [aux1_apply, aux2_apply, ite_mul, zero_mul, mul_ite, mul_zero,
    Matrix.sum_apply, Matrix.ite_apply, Matrix.zero_apply, Matrix.mul_apply,
    laxMatrix_apply, sub_zero]
  by_cases hoff : ∀ j, j ≠ i → σ j = σ' j
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hoff).elim]
    have hsc := site_sum_collapse i σ σ' hoff
      fun t ↦ rMatrix η x2 (a2, σ i) (b2, t) * rMatrix η x1 (a1, t) (b1, σ' i)
    rw [← hsc]
    rcases Fin.exists_fin_two.mp ⟨a1, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨b2, rfl⟩ with rfl | rfl <;>
      (simp only [Fin.sum_univ_two, one_ne_zero, zero_ne_one, ↓reduceIte, zero_add, add_zero]
       refine Finset.sum_congr rfl fun ρ _ ↦ ?_
       split_ifs <;> simp_all)
  · rw [ite_eq_right_iff.mpr fun h ↦ (hoff h).elim]
    refine Finset.sum_eq_zero fun p1 _ ↦ Finset.sum_eq_zero fun p2 _ ↦ ?_
    split_ifs <;> try rfl
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    split_ifs with h1 <;> simp_all

private lemma yang_baxter_entry (η u v : ℂ) (a1 a2 a3 c1 c2 c3 : Fin 2) :
    (∑ b1 : Fin 2, ∑ b2 : Fin 2, ∑ t : Fin 2,
      rMatrix η u (a1, a2) (b1, b2) * rMatrix η (u + v) (b1, a3) (c1, t) *
        rMatrix η v (b2, t) (c2, c3)) =
    ∑ b1 : Fin 2, ∑ b2 : Fin 2, ∑ t : Fin 2,
      rMatrix η v (a2, a3) (b2, t) * rMatrix η (u + v) (a1, t) (b1, c3) *
        rMatrix η u (b1, b2) (c1, c2) := by
  have hyb := congrFun (congrFun (yang_baxter η u v) (a1, a2, a3)) (c1, c2, c3)
  rcases Fin.exists_fin_two.mp ⟨a1, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨a2, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨a3, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨c1, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨c2, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨c3, rfl⟩ with rfl | rfl <;>
    (simp only [Matrix.mul_apply, Fintype.sum_prod_type, rMatrix12_apply, rMatrix13_apply,
      rMatrix23_apply, ite_mul, zero_mul, mul_ite, mul_zero,
      Fin.sum_univ_two, one_ne_zero, zero_ne_one, ↓reduceIte] at hyb ⊢;
     linear_combination hyb)

private lemma laxMatrix_eq_zero_shift (η x t : ℂ) (N : ℕ) (i : Fin N) :
    laxMatrix η x t N i = laxMatrix η (x - t) 0 N i := by
  refine Matrix.ext fun a c ↦ ?_; ext σ σ'; simp [laxMatrix_apply]

/-- Single-site $RTT$ relation $R_{12}(x - y) L_{1,i}(x - s) L_{2,i}(y - s) =
L_{2,i}(y - s) L_{1,i}(x - s) R_{12}(x - y)$ deduced from `yang_baxter`. -/
theorem laxMatrix_rtt (η x y s : ℂ) (N : ℕ) (i : Fin N) :
    auxR12 N η (x - y) * aux1 (laxMatrix η x s N i) * aux2 (laxMatrix η y s N i) =
      aux2 (laxMatrix η y s N i) * aux1 (laxMatrix η x s N i) * auxR12 N η (x - y) := by
  rw [laxMatrix_eq_zero_shift η x s, laxMatrix_eq_zero_shift η y s, mul_assoc (auxR12 N η (x - y))]
  refine Matrix.ext fun ⟨a1, a2⟩ ⟨c1, c2⟩ ↦ ?_; ext σ σ'
  rw [auxR12_mul_apply, mul_auxR12_apply]
  simp only [aux1_lax_mul_aux2_lax_apply, aux2_lax_mul_aux1_lax_apply]
  by_cases hoff : ∀ j, j ≠ i → σ j = σ' j
  · simp only [ite_eq_left_iff.mpr fun h ↦ (h hoff).elim, Finset.mul_sum, Finset.sum_mul]
    rw [show x - s = (x - y) + (y - s) by ring]
    simpa only [mul_assoc] using yang_baxter_entry η (x - y) (y - s) a1 a2 (σ i) c1 c2 (σ' i)
  · simp only [ite_eq_right_iff.mpr fun h ↦ (hoff h).elim, mul_zero, zero_mul,
      Finset.sum_const_zero]

private lemma aux_lift_rtt {N : ℕ} (η u : ℂ) (A B : Matrix (Fin 2) (Fin 2) (QuantumOp N))
    (h : auxR12 N η u * aux1 A * aux2 B = aux2 B * aux1 A * auxR12 N η u) :
    auxR12 (N + 1) η u * aux1 (liftInitOpMatrix A) * aux2 (liftInitOpMatrix B) =
      aux2 (liftInitOpMatrix B) * aux1 (liftInitOpMatrix A) * auxR12 (N + 1) η u := by
  rw [auxR12_liftInitOpMatrix, aux1_liftInitOpMatrix, aux2_liftInitOpMatrix,
    ← map_liftInitOp_mul, ← map_liftInitOp_mul, ← map_liftInitOp_mul, ← map_liftInitOp_mul, h]

private lemma aux_lift_cross {N : ℕ} (η u : ℂ) (A B : Matrix (Fin 2) (Fin 2) (QuantumOp N))
    (h : aux1 A * auxR12 N η u * aux2 B = aux2 B * auxR12 N η u * aux1 A) :
    aux1 (liftInitOpMatrix A) * auxR12 (N + 1) η u * aux2 (liftInitOpMatrix B) =
      aux2 (liftInitOpMatrix B) * auxR12 (N + 1) η u * aux1 (liftInitOpMatrix A) := by
  rw [auxR12_liftInitOpMatrix, aux1_liftInitOpMatrix, aux2_liftInitOpMatrix,
    ← map_liftInitOp_mul, ← map_liftInitOp_mul, ← map_liftInitOp_mul, ← map_liftInitOp_mul, h]

private lemma aux1_lax_comm_aux2_lift {N : ℕ} (η x s : ℂ)
    (B : Matrix (Fin 2) (Fin 2) (QuantumOp N)) :
    aux1 (laxMatrix η x s (N + 1) (Fin.last N)) * aux2 (liftInitOpMatrix B) =
      aux2 (liftInitOpMatrix B) * aux1 (laxMatrix η x s (N + 1) (Fin.last N)) :=
  aux1_comm_aux2_of_comm fun a b c d ↦ laxMatrix_last_comm_liftInitOp η x s a b (B c d)

private lemma aux1_lift_comm_aux2_lax {N : ℕ} (η y s : ℂ)
    (A : Matrix (Fin 2) (Fin 2) (QuantumOp N)) :
    aux1 (liftInitOpMatrix A) * aux2 (laxMatrix η y s (N + 1) (Fin.last N)) =
      aux2 (laxMatrix η y s (N + 1) (Fin.last N)) * aux1 (liftInitOpMatrix A) :=
  aux1_comm_aux2_of_comm fun a b c d ↦ (laxMatrix_last_comm_liftInitOp η y s c d (A a b)).symm

private lemma monoid_rtt_step {M : Type*} [Monoid M] {R A1 A2 B1 B2 : M}
    (hlax : R * A1 * B1 = B1 * A1 * R) (hlift : R * A2 * B2 = B2 * A2 * R)
    (hc1 : A1 * B2 = B2 * A1) (hc2 : A2 * B1 = B1 * A2) :
    R * (A1 * A2) * (B1 * B2) = B1 * B2 * (A1 * A2) * R := by
  calc R * (A1 * A2) * (B1 * B2) = (R * A1 * B1) * A2 * B2 := by
        simp only [mul_assoc]; rw [← mul_assoc A2 B1, hc2]; simp only [mul_assoc]
    _ = B1 * A1 * (R * A2 * B2) := by rw [hlax]; simp only [mul_assoc]
    _ = B1 * B2 * (A1 * A2) * R := by
        rw [hlift]; simp only [mul_assoc]; rw [← mul_assoc A1 B2, hc1]; simp only [mul_assoc]

/-- The $N$-site $RTT$ relation $R_{12}(x - y) T_1(x, \vec{t}) T_2(y, \vec{t}) =
T_2(y, \vec{t}) T_1(x, \vec{t}) R_{12}(x - y)$ for the single-row monodromy matrix. -/
theorem rtt_relation (η x y : ℂ) :
    {N : ℕ} → (t : Fin N → ℂ) →
      auxR12 N η (x - y) * aux1 (singleRowMonodromy η x t) * aux2 (singleRowMonodromy η y t) =
        aux2 (singleRowMonodromy η y t) * aux1 (singleRowMonodromy η x t) * auxR12 N η (x - y)
  | 0, _ => by simp
  | N + 1, t => by
    simp only [singleRowMonodromy_succ, aux1_mul, aux2_mul]
    exact monoid_rtt_step
      (laxMatrix_rtt η x y (t (Fin.last N)) (N + 1) (Fin.last N))
      (aux_lift_rtt η (x - y) _ _ (rtt_relation η x y (Fin.init t)))
      (aux1_lax_comm_aux2_lift η x (t (Fin.last N)) (singleRowMonodromy η y (Fin.init t)))
      (aux1_lift_comm_aux2_lax η y (t (Fin.last N)) (singleRowMonodromy η x (Fin.init t)))

private theorem rev_rtt_relation (η x y : ℂ) :
    {N : ℕ} → (t : Fin N → ℂ) →
      auxR12 N η (x - y) * aux1 (revSingleRowMonodromy η x t) * aux2 (revSingleRowMonodromy η y t) =
        aux2 (revSingleRowMonodromy η y t) * aux1 (revSingleRowMonodromy η x t) * auxR12 N η (x - y)
  | 0, _ => by simp
  | N + 1, t => by
    simp only [revSingleRowMonodromy_succ, aux1_mul, aux2_mul]
    exact monoid_rtt_step
      (aux_lift_rtt η (x - y) _ _ (rev_rtt_relation η x y (Fin.init t)))
      (laxMatrix_rtt η x y (t (Fin.last N)) (N + 1) (Fin.last N))
      (aux1_lift_comm_aux2_lax η y (t (Fin.last N)) (revSingleRowMonodromy η x (Fin.init t)))
      (aux1_lax_comm_aux2_lift η x (t (Fin.last N)) (revSingleRowMonodromy η y (Fin.init t)))

/-! ### Double-Row Monodromy Matrix, Reflection Equation, and Sklyanin Relations -/

/-- Pauli matrix $\sigma_2 = \begin{pmatrix} 0 & -i \\ i & 0 \end{pmatrix}$ on $\mathbb{C}^2$. -/
@[expose] noncomputable def pauliSigma2 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun a c ↦ if a = 0 ∧ c = 1 then -Complex.I else if a = 1 ∧ c = 0 then Complex.I else 0

@[simp] theorem pauliSigma2_00 : pauliSigma2 0 0 = 0 := by simp [pauliSigma2]
@[simp] theorem pauliSigma2_01 : pauliSigma2 0 1 = -Complex.I := by simp [pauliSigma2]
@[simp] theorem pauliSigma2_10 : pauliSigma2 1 0 = Complex.I := by simp [pauliSigma2]
@[simp] theorem pauliSigma2_11 : pauliSigma2 1 1 = 0 := by simp [pauliSigma2]

/-- Auxiliary-space transpose $M^{t_0}$ swapping the $2 \times 2$ auxiliary indices without
transposing the operator entries. -/
@[expose] def auxTranspose {R : Type*} (M : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun a c ↦ M c a
@[simp] theorem auxTranspose_apply {R : Type*} (M : Matrix (Fin 2) (Fin 2) R) (a c : Fin 2) :
    auxTranspose M a c = M c a := rfl
@[simp] theorem auxTranspose_one {R : Type*} [Zero R] [One R] :
    auxTranspose (1 : Matrix (Fin 2) (Fin 2) R) = 1 := by
  refine Matrix.ext fun a c ↦ ?_; fin_cases a <;> fin_cases c <;> simp
private theorem auxTranspose_mul_of_comm {R : Type*} [NonUnitalNonAssocSemiring R]
    {M₁ M₂ : Matrix (Fin 2) (Fin 2) R} (hcomm : ∀ a b c d, M₁ a b * M₂ c d = M₂ c d * M₁ a b) :
    auxTranspose (M₁ * M₂) = auxTranspose M₂ * auxTranspose M₁ := by
  refine Matrix.ext fun a c ↦ ?_; fin_cases a <;> fin_cases c <;> simp [Matrix.mul_apply, hcomm]
private theorem auxTranspose_liftInitOpMatrix {N : ℕ} (M : Matrix (Fin 2) (Fin 2) (QuantumOp N)) :
    auxTranspose (liftInitOpMatrix M) = liftInitOpMatrix (auxTranspose M) := by
  refine Matrix.ext fun a c ↦ ?_; simp
private theorem sigma2_liftInitOpMatrix {N : ℕ} :
    (pauliSigma2.map (algebraMap ℂ (QuantumOp (N + 1)))) =
      liftInitOpMatrix (pauliSigma2.map (algebraMap ℂ (QuantumOp N))) := by
  refine Matrix.ext fun a c ↦ ?_; simp [liftInitOp_algebraMap]

/-- Double-row monodromy matrix
$U(x, \vec{t}, \xi) = T(x, \vec{t}) K(x - \eta/2, \xi) \sigma_2 T(-x, \vec{t})^{t_0} \sigma_2$
with auxiliary-space transpose `auxTranspose`. -/
@[expose] noncomputable def doubleRowMonodromy (η x ξ : ℂ) {N : ℕ} (t : Fin N → ℂ) :
    Matrix (Fin 2) (Fin 2) (QuantumOp N) :=
  singleRowMonodromy η x t * (kMatrix ξ (x - η / 2)).map (algebraMap ℂ (QuantumOp N)) *
    (pauliSigma2.map (algebraMap ℂ (QuantumOp N)) * auxTranspose (singleRowMonodromy η (-x) t) *
      pauliSigma2.map (algebraMap ℂ (QuantumOp N)))

theorem doubleRowMonodromy_def (η x ξ : ℂ) {N : ℕ} (t : Fin N → ℂ) :
    doubleRowMonodromy η x ξ t =
      singleRowMonodromy η x t * (kMatrix ξ (x - η / 2)).map (algebraMap ℂ (QuantumOp N)) *
        (pauliSigma2.map (algebraMap ℂ (QuantumOp N)) * auxTranspose (singleRowMonodromy η (-x) t) *
          pauliSigma2.map (algebraMap ℂ (QuantumOp N))) := rfl

/-- Operator entry $\mathcal{A}(x)$ (`(0,0)`) of $U(x, \vec{t}, \xi)$. -/
@[expose] noncomputable def doubleA (η x ξ : ℂ) {N : ℕ} (t : Fin N → ℂ) : QuantumOp N :=
  doubleRowMonodromy η x ξ t 0 0
/-- Operator entry $\mathcal{B}(x)$ (`(0,1)`) of $U(x, \vec{t}, \xi)$. -/
@[expose] noncomputable def doubleB (η x ξ : ℂ) {N : ℕ} (t : Fin N → ℂ) : QuantumOp N :=
  doubleRowMonodromy η x ξ t 0 1
/-- Operator entry $\mathcal{C}(x)$ (`(1,0)`) of $U(x, \vec{t}, \xi)$. -/
@[expose] noncomputable def doubleC (η x ξ : ℂ) {N : ℕ} (t : Fin N → ℂ) : QuantumOp N :=
  doubleRowMonodromy η x ξ t 1 0
/-- Operator entry $\mathcal{D}(x)$ (`(1,1)`) of $U(x, \vec{t}, \xi)$. -/
@[expose] noncomputable def doubleD (η x ξ : ℂ) {N : ℕ} (t : Fin N → ℂ) : QuantumOp N :=
  doubleRowMonodromy η x ξ t 1 1
/-- Shifted diagonal operator
$\tilde{\mathcal{D}}(u) = b(2u)\mathcal{D}(u) - b(\eta)\mathcal{A}(u)$. -/
@[expose] noncomputable def doubleDTilde (η u ξ : ℂ) {N : ℕ} (t : Fin N → ℂ) : QuantumOp N :=
  b (2 * u) • doubleD η u ξ t - b η • doubleA η u ξ t

theorem doubleA_def (η x ξ : ℂ) {N : ℕ} (t : Fin N → ℂ) :
    doubleA η x ξ t = doubleRowMonodromy η x ξ t 0 0 := rfl
theorem doubleB_def (η x ξ : ℂ) {N : ℕ} (t : Fin N → ℂ) :
    doubleB η x ξ t = doubleRowMonodromy η x ξ t 0 1 := rfl
theorem doubleC_def (η x ξ : ℂ) {N : ℕ} (t : Fin N → ℂ) :
    doubleC η x ξ t = doubleRowMonodromy η x ξ t 1 0 := rfl
theorem doubleD_def (η x ξ : ℂ) {N : ℕ} (t : Fin N → ℂ) :
    doubleD η x ξ t = doubleRowMonodromy η x ξ t 1 1 := rfl
theorem doubleDTilde_def (η u ξ : ℂ) {N : ℕ} (t : Fin N → ℂ) :
    doubleDTilde η u ξ t = b (2 * u) • doubleD η u ξ t - b η • doubleA η u ξ t := rfl

private theorem sigma2_auxTranspose_laxMatrix (η x s : ℂ) (N : ℕ) (i : Fin N) :
    pauliSigma2.map (algebraMap ℂ (QuantumOp N)) * auxTranspose (laxMatrix η (-x) s N i) *
      pauliSigma2.map (algebraMap ℂ (QuantumOp N)) = (-1 : ℂ) • laxMatrix η (x - η) (-s) N i := by
  refine Matrix.ext fun a c ↦ ?_
  fin_cases a <;> fin_cases c <;>
    (simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.map_apply, Algebra.algebraMap_eq_smul_one, auxTranspose_apply, pauliSigma2_00,
      pauliSigma2_01, pauliSigma2_10, pauliSigma2_11, smul_mul_assoc, mul_smul_comm, one_mul,
      mul_one, zero_smul, zero_add, add_zero, smul_smul, Complex.I_mul_I, neg_mul,
      mul_neg, neg_neg, neg_one_smul, one_smul];
     ext σ σ'; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, laxMatrix_apply,
       ne_eq, sub_neg_eq_add, smul_eq_mul];
     split_ifs with h1
     · have h2 (y : Fin 2) : y = 0 ∨ y = 1 := by fin_cases y <;> simp
       rcases h2 (σ i) with hσ | hσ <;> rcases h2 (σ' i) with hσ' | hσ' <;>
         simp only [hσ, hσ', rMatrix_def, Matrix.of_apply, Prod.mk.injEq, Prod.swap_prod_mk,
           one_ne_zero, zero_ne_one, and_self, true_and, false_and, ↓reduceIte,
           mul_zero, zero_mul, neg_zero, zero_add, add_zero]
       all_goals first
         | (rw [show -x - s = -(x - η + s + η) by ring, b_neg])
         | (rw [show -x - s + η = -(x - η + s) by ring, b_neg])
     · simp only [mul_zero, neg_zero, zero_add])

/-- Auxiliary-transposed reflected single-row monodromy identity
$\sigma_2 T(-x, \vec{t})^{t_0} \sigma_2 = (-1)^N \overline{T}(x - \eta, -\vec{t})$. -/
theorem sigma2_auxTranspose_singleRowMonodromy (η x : ℂ) :
    {N : ℕ} → (t : Fin N → ℂ) →
      pauliSigma2.map (algebraMap ℂ (QuantumOp N)) *
        auxTranspose (singleRowMonodromy η (-x) t) *
        pauliSigma2.map (algebraMap ℂ (QuantumOp N)) =
      ((-1 : ℂ) ^ N) • revSingleRowMonodromy η (x - η) (fun i ↦ -t i)
  | 0, _ => by
    refine Matrix.ext fun a c ↦ ?_; ext σ σ'
    fin_cases a <;> fin_cases c <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.algebraMap_eq_diagonal]
  | N + 1, t => by
    have ih := sigma2_auxTranspose_singleRowMonodromy η x (Fin.init t)
    have hinit : Fin.init (fun i : Fin (N + 1) ↦ -t i) = fun i : Fin N ↦ -Fin.init t i := rfl
    have hlift : pauliSigma2.map (algebraMap ℂ (QuantumOp (N + 1))) *
          auxTranspose (liftInitOpMatrix (singleRowMonodromy η (-x) (Fin.init t))) *
          pauliSigma2.map (algebraMap ℂ (QuantumOp (N + 1))) =
        ((-1 : ℂ) ^ N) •
          liftInitOpMatrix (revSingleRowMonodromy η (x - η) (fun i ↦ -Fin.init t i)) := by
      rw [sigma2_liftInitOpMatrix, auxTranspose_liftInitOpMatrix,
        ← liftInitOpMatrix_mul, ← liftInitOpMatrix_mul, ih, liftInitOpMatrix_smul]
    have hsq : pauliSigma2.map (algebraMap ℂ (QuantumOp (N + 1))) *
          pauliSigma2.map (algebraMap ℂ (QuantumOp (N + 1))) = 1 := by
      refine Matrix.ext fun a c ↦ ?_; ext σ σ'
      fin_cases a <;> fin_cases c <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.algebraMap_eq_diagonal]
    rw [singleRowMonodromy_succ, auxTranspose_mul_of_comm
      (M₁ := laxMatrix η (-x) (t (Fin.last N)) (N + 1) (Fin.last N))
      (M₂ := liftInitOpMatrix (singleRowMonodromy η (-x) (Fin.init t)))
      fun a b c d ↦ laxMatrix_last_comm_liftInitOp η (-x) _ a b _]
    set S2 := pauliSigma2.map (algebraMap ℂ (QuantumOp (N + 1)))
    set A := auxTranspose (liftInitOpMatrix (singleRowMonodromy η (-x) (Fin.init t)))
    set B := auxTranspose (laxMatrix η (-x) (t (Fin.last N)) (N + 1) (Fin.last N))
    calc S2 * (A * B) * S2 = S2 * A * (S2 * S2) * B * S2 := by
          rw [hsq]; simp only [mul_assoc, mul_one]
      _ = (S2 * A * S2) * (S2 * B * S2) := by simp only [mul_assoc]
      _ = ((-1 : ℂ) ^ (N + 1)) • revSingleRowMonodromy η (x - η) (fun i ↦ -t i) := by
          rw [hlift, sigma2_auxTranspose_laxMatrix, smul_mul_smul_comm, pow_succ,
            revSingleRowMonodromy_succ, hinit]

private theorem doubleRowMonodromy_eq_shifted (η x ξ : ℂ) {N : ℕ} (t : Fin N → ℂ) :
    doubleRowMonodromy η x ξ t =
      ((-1 : ℂ) ^ N) •
        (singleRowMonodromy η x t *
          (kMatrix ξ (x - η / 2)).map (algebraMap ℂ (QuantumOp N)) *
          revSingleRowMonodromy η (x - η) (fun i ↦ -t i)) := by
  simp only [doubleRowMonodromy, sigma2_auxTranspose_singleRowMonodromy, mul_smul_comm]

private lemma sum_three_comm {α β γ M : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [AddCommMonoid M] (f : α → β → γ → M) :
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ c, ∑ a, ∑ b, f a b c :=
  ((Finset.sum_comm).trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)).trans
    ((Finset.sum_comm).trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm))

private lemma lax_auxR12_lax_lhs (η y x w : ℂ) (N : ℕ) (i : Fin N)
    (a1 a2 c1 c2 : Fin 2) (σ σ' : Fin N → Fin 2) :
    (aux1 (laxMatrix η y 0 N i) * (auxR12 N η w * aux2 (laxMatrix η x 0 N i)))
        (a1, a2) (c1, c2) σ σ' =
      if ∀ j, j ≠ i → σ j = σ' j then
        ∑ d1 : Fin 2, ∑ b2 : Fin 2, ∑ t : Fin 2,
          rMatrix η y (a1, σ i) (d1, t) * rMatrix η w (d1, a2) (c1, b2) *
            rMatrix η x (b2, t) (c2, σ' i)
      else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [aux1_apply, ite_mul, zero_mul, Matrix.sum_apply, Matrix.ite_apply,
    Matrix.zero_apply, Matrix.mul_apply]
  by_cases hoff : ∀ j, j ≠ i → σ j = σ' j
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hoff).elim]
    have hsc := site_sum_collapse i σ σ' hoff fun t ↦
      ∑ d1 : Fin 2, ∑ b2 : Fin 2,
        rMatrix η y (a1, σ i) (d1, t) * rMatrix η w (d1, a2) (c1, b2) *
          rMatrix η x (b2, t) (c2, σ' i)
    conv_rhs => rw [sum_three_comm]
    rw [← hsc]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    by_cases h1 : ∀ j, j ≠ i → σ j = τ j
    · by_cases h2 : ∀ j, j ≠ i → τ j = σ' j
      · simp only [Fintype.sum_prod_type, laxMatrix_apply, auxR12_apply,
          Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply, Pi.algebraMap_apply,
          Algebra.algebraMap_self, RingHom.id_apply, aux2_apply, Matrix.ite_apply,
          Matrix.zero_apply, eq_true h1, eq_true h2, and_self, ↓reduceIte, ite_mul,
          zero_mul, mul_ite, mul_zero, sub_zero]
        rcases Fin.exists_fin_two.mp ⟨c1, rfl⟩ with rfl | rfl <;>
          (simp only [Fin.sum_univ_two, one_ne_zero, zero_ne_one, ↓reduceIte]
           repeat rw [Finset.sum_eq_single τ]
           all_goals first
             | (intro h; exact (h (Finset.mem_univ _)).elim)
             | (intro x _ hx; simp [hx.symm])
             | (simp only [↓reduceIte, eq_true h2]; ring))
      · simp only [Fintype.sum_prod_type, laxMatrix_apply, auxR12_apply, aux2_apply,
          h2, and_false, ↓reduceIte]
        refine Finset.sum_eq_zero fun x1 _ ↦ mul_eq_zero_of_right _
          (Finset.sum_eq_zero fun x2 _ ↦ Finset.sum_eq_zero fun x3 _ ↦
            Finset.sum_eq_zero fun x4 _ ↦ ?_)
        by_cases hx2 : x2 = c1
        · by_cases h4 : ∀ j, j ≠ i → x4 j = σ' j
          · by_cases heq : τ = x4
            · exact (h2 (heq ▸ h4)).elim
            · simp [hx2, heq, Matrix.algebraMap_eq_diagonal]
          · simp [hx2, h4]
        · simp [hx2]
    · simp [Fintype.sum_prod_type, laxMatrix_apply, auxR12_apply, aux2_apply, h1]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hoff h).elim]
    refine Finset.sum_eq_zero fun x1 _ ↦ Finset.sum_eq_zero fun x2 _ ↦ ?_
    split_ifs <;> try rfl
    refine Finset.sum_eq_zero fun τ _ ↦ ?_
    by_cases h1 : ∀ j, j ≠ i → σ j = τ j
    · have h2 : ¬ ∀ j, j ≠ i → τ j = σ' j := fun h ↦ hoff fun j hj ↦ (h1 j hj).trans (h j hj)
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun ρ _ ↦ ?_)
      by_cases hp : p.1 = c1
      · by_cases hρ : ∀ j, ¬j = i → ρ j = σ' j
        · have hne : τ ≠ ρ := fun h ↦ h2 fun j hj ↦ (congrFun h j).trans (hρ j hj)
          simp [hp, laxMatrix_apply, Matrix.algebraMap_eq_diagonal, hne]
        · simp [hp, laxMatrix_apply, hρ]
      · simp [hp]
    · simp [laxMatrix_apply, h1]

private lemma lax_auxR12_lax_rhs (η y x w : ℂ) (N : ℕ) (i : Fin N)
    (a1 a2 c1 c2 : Fin 2) (σ σ' : Fin N → Fin 2) :
    ((aux2 (laxMatrix η x 0 N i) * auxR12 N η w) * aux1 (laxMatrix η y 0 N i))
        (a1, a2) (c1, c2) σ σ' =
      if ∀ j, j ≠ i → σ j = σ' j then
        ∑ d1 : Fin 2, ∑ b2 : Fin 2, ∑ t : Fin 2,
          rMatrix η x (a2, σ i) (b2, t) * rMatrix η w (a1, b2) (d1, c2) *
            rMatrix η y (d1, t) (c1, σ' i)
      else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [aux1_apply, mul_ite, mul_zero, Matrix.sum_apply, Matrix.ite_apply,
    Matrix.zero_apply, Matrix.mul_apply]
  by_cases hoff : ∀ j, j ≠ i → σ j = σ' j
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hoff).elim]
    have hsc := site_sum_collapse i σ σ' hoff fun t ↦
      ∑ d1 : Fin 2, ∑ b2 : Fin 2,
        rMatrix η x (a2, σ i) (b2, t) * rMatrix η w (a1, b2) (d1, c2) *
          rMatrix η y (d1, t) (c1, σ' i)
    conv_rhs => rw [sum_three_comm]
    rw [← hsc]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    by_cases h2 : ∀ j, j ≠ i → τ j = σ' j
    · by_cases h1 : ∀ j, j ≠ i → σ j = τ j
      · simp only [Fintype.sum_prod_type, laxMatrix_apply, auxR12_apply,
          Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply, Pi.algebraMap_apply,
          Algebra.algebraMap_self, RingHom.id_apply, aux2_apply, Matrix.ite_apply,
          Matrix.zero_apply, eq_true h1, eq_true h2, and_self, ↓reduceIte, ite_mul,
          zero_mul, mul_ite, mul_zero, sub_zero]
        rcases Fin.exists_fin_two.mp ⟨a1, rfl⟩ with rfl | rfl <;>
          (simp only [Fin.sum_univ_two, one_ne_zero, zero_ne_one, ↓reduceIte]
           repeat rw [Finset.sum_eq_single τ]
           all_goals first
             | (intro h; exact (h (Finset.mem_univ _)).elim)
             | (intro x _ hx; simp [hx])
             | (simp only [↓reduceIte, eq_true h1]; ring))
      · simp only [Fintype.sum_prod_type, laxMatrix_apply, auxR12_apply, aux2_apply,
          h1, false_and, ↓reduceIte]
        refine Finset.sum_eq_zero fun x1 _ ↦ mul_eq_zero_of_left
          (Finset.sum_eq_zero fun x2 _ ↦ Finset.sum_eq_zero fun x3 _ ↦
            Finset.sum_eq_zero fun x4 _ ↦ ?_) _
        by_cases hx2 : a1 = x2
        · by_cases h4 : ∀ j, j ≠ i → σ j = x4 j
          · by_cases heq : x4 = τ
            · exact (h1 (heq ▸ h4)).elim
            · simp [hx2, heq, Matrix.algebraMap_eq_diagonal]
          · simp [hx2, h4]
        · simp [hx2]
    · simp [Fintype.sum_prod_type, laxMatrix_apply, auxR12_apply, aux2_apply, h2]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hoff h).elim]
    refine Finset.sum_eq_zero fun x1 _ ↦ Finset.sum_eq_zero fun x2 _ ↦ ?_
    split_ifs <;> try rfl
    refine Finset.sum_eq_zero fun τ _ ↦ ?_
    by_cases h2 : ∀ j, j ≠ i → τ j = σ' j
    · have h1 : ¬ ∀ j, j ≠ i → σ j = τ j := fun h ↦ hoff fun j hj ↦ (h j hj).trans (h2 j hj)
      refine mul_eq_zero_of_left (Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun ρ _ ↦ ?_) _
      by_cases hp : a1 = p.1
      · by_cases hρ : ∀ j, ¬j = i → σ j = ρ j
        · have hne : ρ ≠ τ := fun h ↦ h1 fun j hj ↦ (hρ j hj).trans (congrFun h j)
          simp [hp, laxMatrix_apply, Matrix.algebraMap_eq_diagonal, hne]
        · simp [hp, laxMatrix_apply, hρ]
      · simp [hp]
    · simp [laxMatrix_apply, h2]

private theorem laxMatrix_cross_general (η x y w : ℂ) (hxy : x + y = w) (N : ℕ) (i : Fin N) :
    aux1 (laxMatrix η y 0 N i) * auxR12 N η w * aux2 (laxMatrix η x 0 N i) =
      aux2 (laxMatrix η x 0 N i) * auxR12 N η w * aux1 (laxMatrix η y 0 N i) := by
  refine Matrix.ext fun ⟨a1, a2⟩ ⟨c1, c2⟩ ↦ ?_; ext σ σ'
  rw [mul_assoc (aux1 (laxMatrix η y 0 N i)), lax_auxR12_lax_lhs, lax_auxR12_lax_rhs]
  by_cases hoff : ∀ j, j ≠ i → σ j = σ' j
  · simp only [ite_eq_left_iff.mpr fun h ↦ (h hoff).elim]; subst hxy
    have hyb := yang_baxter_entry η x y a2 (σ i) a1 c2 (σ' i) c1
    simp only [Fin.sum_univ_two] at hyb ⊢
    rw [← rMatrix_swap η y (a1, σ i) (0, 0), ← rMatrix_swap η y (a1, σ i) (0, 1),
      ← rMatrix_swap η y (a1, σ i) (1, 0), ← rMatrix_swap η y (a1, σ i) (1, 1),
      ← rMatrix_swap η (x + y) (0, a2) (c1, 0), ← rMatrix_swap η (x + y) (0, a2) (c1, 1),
      ← rMatrix_swap η (x + y) (1, a2) (c1, 0), ← rMatrix_swap η (x + y) (1, a2) (c1, 1),
      ← rMatrix_swap η (x + y) (a1, 0) (0, c2), ← rMatrix_swap η (x + y) (a1, 0) (1, c2),
      ← rMatrix_swap η (x + y) (a1, 1) (0, c2), ← rMatrix_swap η (x + y) (a1, 1) (1, c2),
      ← rMatrix_swap η y (0, 0) (c1, σ' i), ← rMatrix_swap η y (0, 1) (c1, σ' i),
      ← rMatrix_swap η y (1, 0) (c1, σ' i), ← rMatrix_swap η y (1, 1) (c1, σ' i)]
    simp only [Prod.swap_prod_mk] at hyb ⊢; linear_combination -hyb
  · simp only [ite_eq_right_iff.mpr fun h ↦ (hoff h).elim]

private theorem laxMatrix_cross_left (η u v s : ℂ) (N : ℕ) (i : Fin N) :
    aux1 (laxMatrix η (u - η) (-s) N i) * auxR12 N η (u + v - η) * aux2 (laxMatrix η v s N i) =
      aux2 (laxMatrix η v s N i) * auxR12 N η (u + v - η) *
        aux1 (laxMatrix η (u - η) (-s) N i) := by
  rw [laxMatrix_eq_zero_shift η (u - η) (-s), laxMatrix_eq_zero_shift η v s]
  exact laxMatrix_cross_general η (v - s) (u - η - -s) (u + v - η) (by ring) N i
private theorem laxMatrix_cross_right (η u v s : ℂ) (N : ℕ) (i : Fin N) :
    aux1 (laxMatrix η u s N i) * auxR12 N η (u + v - η) * aux2 (laxMatrix η (v - η) (-s) N i) =
      aux2 (laxMatrix η (v - η) (-s) N i) * auxR12 N η (u + v - η) *
        aux1 (laxMatrix η u s N i) := by
  rw [laxMatrix_eq_zero_shift η u s, laxMatrix_eq_zero_shift η (v - η) (-s)]
  exact laxMatrix_cross_general η (v - η - -s) (u - s) (u + v - η) (by ring) N i

private lemma monoid_cross_step {M : Type*} [Monoid M] {R A1 A2 B1 B2 : M}
    (h1 : A2 * R * B1 = B1 * R * A2) (h2 : A1 * R * B2 = B2 * R * A1)
    (hc1 : A1 * B1 = B1 * A1) (hc2 : A2 * B2 = B2 * A2) :
    (A1 * A2) * R * (B1 * B2) = (B1 * B2) * R * (A1 * A2) := by
  calc (A1 * A2) * R * (B1 * B2) = A1 * (A2 * R * B1) * B2 := by simp only [mul_assoc]
    _ = (A1 * B1) * R * (A2 * B2) := by rw [h1]; simp only [mul_assoc]
    _ = B1 * (A1 * R * B2) * A2 := by rw [hc1, hc2]; simp only [mul_assoc]
    _ = (B1 * B2) * R * (A1 * A2) := by rw [h2]; simp only [mul_assoc]

private theorem singleRowMonodromy_cross_left (η u v : ℂ) :
    {N : ℕ} → (t : Fin N → ℂ) →
      aux1 (revSingleRowMonodromy η (u - η) (fun i ↦ -t i)) * auxR12 N η (u + v - η) *
        aux2 (singleRowMonodromy η v t) =
      aux2 (singleRowMonodromy η v t) * auxR12 N η (u + v - η) *
        aux1 (revSingleRowMonodromy η (u - η) (fun i ↦ -t i))
  | 0, _ => by simp
  | N + 1, t => by
    have hinit : Fin.init (fun i : Fin (N + 1) ↦ -t i) = fun i : Fin N ↦ -Fin.init t i := rfl
    simp only [revSingleRowMonodromy_succ, singleRowMonodromy_succ, hinit, aux1_mul, aux2_mul]
    exact monoid_cross_step
      (laxMatrix_cross_left η u v (t (Fin.last N)) (N + 1) (Fin.last N))
      (aux_lift_cross η (u + v - η) _ _ (singleRowMonodromy_cross_left η u v (Fin.init t)))
      (aux1_lift_comm_aux2_lax η v (t (Fin.last N))
        (revSingleRowMonodromy η (u - η) (fun i ↦ -Fin.init t i)))
      (aux1_lax_comm_aux2_lift η (u - η) (-t (Fin.last N))
        (singleRowMonodromy η v (Fin.init t)))

private theorem singleRowMonodromy_cross_right (η u v : ℂ) :
    {N : ℕ} → (t : Fin N → ℂ) →
      aux1 (singleRowMonodromy η u t) * auxR12 N η (u + v - η) *
        aux2 (revSingleRowMonodromy η (v - η) (fun i ↦ -t i)) =
      aux2 (revSingleRowMonodromy η (v - η) (fun i ↦ -t i)) * auxR12 N η (u + v - η) *
        aux1 (singleRowMonodromy η u t)
  | 0, _ => by simp
  | N + 1, t => by
    have hinit : Fin.init (fun i : Fin (N + 1) ↦ -t i) = fun i : Fin N ↦ -Fin.init t i := rfl
    simp only [singleRowMonodromy_succ, revSingleRowMonodromy_succ, hinit, aux1_mul, aux2_mul]
    exact monoid_cross_step
      (aux_lift_cross η (u + v - η) _ _ (singleRowMonodromy_cross_right η u v (Fin.init t)))
      (laxMatrix_cross_right η u v (t (Fin.last N)) (N + 1) (Fin.last N))
      (aux1_lax_comm_aux2_lift η u (t (Fin.last N))
        (revSingleRowMonodromy η (v - η) (fun i ↦ -Fin.init t i)))
      (aux1_lift_comm_aux2_lax η (v - η) (-t (Fin.last N))
        (singleRowMonodromy η u (Fin.init t)))

private lemma aux1_scalar_comm_aux2 {N : ℕ} (M : Matrix (Fin 2) (Fin 2) ℂ)
    (T : Matrix (Fin 2) (Fin 2) (QuantumOp N)) :
    aux1 (M.map (algebraMap ℂ (QuantumOp N))) * aux2 T =
      aux2 T * aux1 (M.map (algebraMap ℂ (QuantumOp N))) :=
  aux1_comm_aux2_of_comm fun a b c d ↦ by
    ext σ σ'
    simp [Matrix.mul_apply, Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply, mul_comm]
private lemma aux1_comm_aux2_scalar {N : ℕ} (T : Matrix (Fin 2) (Fin 2) (QuantumOp N))
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    aux1 T * aux2 (M.map (algebraMap ℂ (QuantumOp N))) =
      aux2 (M.map (algebraMap ℂ (QuantumOp N))) * aux1 T :=
  aux1_comm_aux2_of_comm fun a b c d ↦ by
    ext σ σ'
    simp [Matrix.mul_apply, Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply, mul_comm]

/-- Sklyanin's boundary reflection equation for the $N$-site double-row monodromy matrix
$U(x, \vec{t}, \xi)$:
$R_{12}(u - v) U_1(u) R_{21}(u + v - \eta) U_2(v) =
U_2(v) R_{12}(u + v - \eta) U_1(u) R_{21}(u - v)$. -/
theorem doubleRowMonodromy_reflection_eq (η ξ u v : ℂ) {N : ℕ} (t : Fin N → ℂ) :
    auxR12 N η (u - v) * aux1 (doubleRowMonodromy η u ξ t) * auxR12 N η (u + v - η) *
        aux2 (doubleRowMonodromy η v ξ t) =
      aux2 (doubleRowMonodromy η v ξ t) * auxR12 N η (u + v - η) *
        aux1 (doubleRowMonodromy η u ξ t) * auxR12 N η (u - v) := by
  rw [doubleRowMonodromy_eq_shifted η u ξ t, doubleRowMonodromy_eq_shifted η v ξ t]
  simp only [aux1_smul, aux2_smul, aux1_mul, aux2_mul, smul_mul_assoc, mul_smul_comm]
  refine congrArg (fun M ↦ ((-1 : ℂ) ^ N) • (((-1 : ℂ) ^ N) • M)) ?_
  have hK : auxR12 N η (u - v) * aux1 ((kMatrix ξ (u - η / 2)).map (algebraMap ℂ (QuantumOp N))) *
        auxR12 N η (u + v - η) * aux2 ((kMatrix ξ (v - η / 2)).map (algebraMap ℂ (QuantumOp N))) =
      aux2 ((kMatrix ξ (v - η / 2)).map (algebraMap ℂ (QuantumOp N))) * auxR12 N η (u + v - η) *
        aux1 ((kMatrix ξ (u - η / 2)).map (algebraMap ℂ (QuantumOp N))) * auxR12 N η (u - v) := by
    have hrefl := reflection_equation η ξ (u - η / 2) (v - η / 2)
    rw [show (u - η / 2) - (v - η / 2) = u - v by ring,
      show (u - η / 2) + (v - η / 2) = u + v - η by ring] at hrefl
    refine Matrix.ext fun ⟨a1, a2⟩ ⟨c1, c2⟩ ↦ ?_
    simpa [Matrix.mul_apply, Fintype.sum_prod_type, auxR12_apply, aux1_apply, aux2_apply,
      kMatrix1_apply, kMatrix2_apply, Matrix.one_apply, map_sum, map_mul] using
        congrArg (algebraMap ℂ (QuantumOp N)) (congrFun (congrFun hrefl (a1, a2)) (c1, c2))
  have hrtt1 := rtt_relation η u v t
  have hrtt2 : auxR12 N η (u - v) * aux1 (revSingleRowMonodromy η (u - η) (fun i ↦ -t i)) *
        aux2 (revSingleRowMonodromy η (v - η) (fun i ↦ -t i)) =
      aux2 (revSingleRowMonodromy η (v - η) (fun i ↦ -t i)) *
        aux1 (revSingleRowMonodromy η (u - η) (fun i ↦ -t i)) * auxR12 N η (u - v) := by
    simpa [sub_sub_sub_cancel_right] using rev_rtt_relation η (u - η) (v - η) (fun i ↦ -t i)
  have hcross1 := singleRowMonodromy_cross_left η u v t
  have hcross2 := singleRowMonodromy_cross_right η u v t
  have hcomm1 := aux1_scalar_comm_aux2 (kMatrix ξ (u - η / 2)) (singleRowMonodromy η v t)
  have hcomm2 := aux1_comm_aux2_scalar (singleRowMonodromy η u t) (kMatrix ξ (v - η / 2))
  have hcomm3 :=
    aux1_scalar_comm_aux2 (kMatrix ξ (u - η / 2)) (revSingleRowMonodromy η (v - η) (fun i ↦ -t i))
  have hcomm4 :=
    aux1_comm_aux2_scalar (revSingleRowMonodromy η (u - η) (fun i ↦ -t i)) (kMatrix ξ (v - η / 2))
  generalize singleRowMonodromy η u t = T1, singleRowMonodromy η v t = T2,
    revSingleRowMonodromy η (u - η) (fun i ↦ -t i) = S1,
    revSingleRowMonodromy η (v - η) (fun i ↦ -t i) = S2,
    (kMatrix ξ (u - η / 2)).map (algebraMap ℂ (QuantumOp N)) = K1,
    (kMatrix ξ (v - η / 2)).map (algebraMap ℂ (QuantumOp N)) = K2 at *
  set R1 := auxR12 N η (u - v); set R2 := auxR12 N η (u + v - η)
  calc R1 * (aux1 T1 * aux1 K1 * aux1 S1) * R2 * (aux2 T2 * aux2 K2 * aux2 S2)
      = R1 * aux1 T1 * aux1 K1 * (aux1 S1 * R2 * aux2 T2) * aux2 K2 * aux2 S2 := by
        simp only [mul_assoc]
    _ = (R1 * aux1 T1 * aux2 T2) * aux1 K1 * R2 * aux1 S1 * aux2 K2 * aux2 S2 := by
        rw [hcross1]; simp only [mul_assoc]
        rw [← mul_assoc (aux1 K1) (aux2 T2), hcomm1]; simp only [mul_assoc]
    _ = aux2 T2 * aux1 T1 * (R1 * aux1 K1 * R2 * aux2 K2) * aux1 S1 * aux2 S2 := by
        rw [hrtt1]; simp only [mul_assoc]
        rw [← mul_assoc (aux1 S1) (aux2 K2), hcomm4]; simp only [mul_assoc]
    _ = aux2 T2 * (aux1 T1 * aux2 K2) * R2 * (aux1 K1 * (R1 * aux1 S1 * aux2 S2)) := by
        rw [hK]; simp only [mul_assoc]
    _ = aux2 T2 * aux2 K2 * (aux1 T1 * R2 * aux2 S2) * aux1 K1 * aux1 S1 * R1 := by
        rw [hrtt2, hcomm2]; simp only [mul_assoc]
        rw [← mul_assoc (aux1 K1) (aux2 S2), hcomm3]; simp only [mul_assoc]
    _ = aux2 T2 * aux2 K2 * aux2 S2 * R2 * (aux1 T1 * aux1 K1 * aux1 S1) * R1 := by
        rw [hcross2]; simp only [mul_assoc]

end Papers.arxiv_1709_07416
