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

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Instances.Matrix
public import Papers.arxiv_1709_07416.RSVFactorization

/-!
# Large-Rapidity Asymptotic Operators

Formalizes the large-rapidity asymptotic limits $\mathcal{A}_\infty, \mathcal{B}_\infty,
\mathcal{D}_\infty$ of the double-row monodromy operators as $\mathrm{Re}(x) \to +\infty$,
commutativity $[\mathcal{B}_\infty, \mathcal{B}(z)] = 0$, and the diagonal eigenvalue action
of $\mathcal{D}_\infty$ on computational basis states (`ReflectingBC12.tex`, Section 4.3,
lines 400–422) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1709_07416.reAtTop`: Filter along which $\mathrm{Re}(z) \to +\infty$.
- `Papers.arxiv_1709_07416.b_pos_scaled_tendsto`,
  `Papers.arxiv_1709_07416.b_neg_scaled_tendsto`: Exponential scaling limits of $b(z + \alpha)$
  and $b(-z + \alpha)$ along `reAtTop`.
- `Papers.arxiv_1709_07416.doubleAInf`, `Papers.arxiv_1709_07416.doubleBInf`,
  `Papers.arxiv_1709_07416.doubleDInf`: Large-rapidity limit operators
  $\mathcal{A}_\infty, \mathcal{B}_\infty, \mathcal{D}_\infty$.
- `Papers.arxiv_1709_07416.doubleA_tendsto_doubleAInf`,
  `Papers.arxiv_1709_07416.doubleB_tendsto_doubleBInf`,
  `Papers.arxiv_1709_07416.doubleD_tendsto_doubleDInf`: Entrywise convergence along `reAtTop`.
- `Papers.arxiv_1709_07416.doubleBInf_comm_doubleB`: Commutativity
  $[\mathcal{B}_\infty, \mathcal{B}(z)] = 0$.
- `Papers.arxiv_1709_07416.doubleDInf_mulVec_spinBasisVec`: Exact diagonal action of
  $\mathcal{D}_\infty$ on spin basis states.
-/

public section

namespace Papers.arxiv_1709_07416

open Matrix Finset Filter Topology

/-! ### Large-Rapidity Asymptotics Along `reAtTop` -/

/-- Filter along which $\mathrm{Re}(z) \to +\infty$. -/
@[expose] def reAtTop : Filter ℂ := Filter.comap Complex.re Filter.atTop

theorem reAtTop_def : reAtTop = Filter.comap Complex.re Filter.atTop := rfl

scoped instance instNeBotReAtTop : Filter.NeBot reAtTop := by
  rw [reAtTop_def, Filter.comap_neBot_iff]
  intro s hs
  rw [Filter.mem_atTop_sets] at hs
  rcases hs with ⟨r, hr⟩
  exact ⟨(r : ℂ), hr r (by simp)⟩

theorem tendsto_exp_neg_reAtTop :
    Filter.Tendsto (fun z : ℂ ↦ Complex.exp (-z)) reAtTop (nhds 0) := by
  have hre : (fun z : ℂ ↦ (-z).re) = fun z : ℂ ↦ (-1 : ℝ) * z.re := by ext z; simp
  rw [Complex.tendsto_exp_nhds_zero_iff, hre]
  exact (Filter.tendsto_id.const_mul_atTop_of_neg (by norm_num : (-1 : ℝ) < 0)).comp
    Filter.tendsto_comap

private lemma tendsto_exp_neg_two_reAtTop (γ : ℂ) :
    Filter.Tendsto (fun z : ℂ ↦ Complex.exp (-2 * z - 2 * γ)) reAtTop (nhds 0) := by
  rw [Complex.tendsto_exp_nhds_zero_iff]
  have hre : (fun z : ℂ ↦ (-2 * z - 2 * γ).re) = fun z : ℂ ↦ (-2 : ℝ) * z.re + (-2 * γ.re) := by
    ext z; simp [sub_eq_add_neg]
  rw [hre]
  have h1 : Filter.Tendsto (fun r : ℝ ↦ (-2 : ℝ) * r + (-2 * γ.re)) Filter.atTop Filter.atBot :=
    (Filter.tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0)).atBot_add
      tendsto_const_nhds
  exact h1.comp Filter.tendsto_comap

/-- As $\mathrm{Re}(z) \to +\infty$, $e^{-z} b(z + \alpha) \to \frac{1}{2} e^\alpha$. -/
theorem b_pos_scaled_tendsto (α : ℂ) :
    Filter.Tendsto (fun z : ℂ ↦ Complex.exp (-z) * b (z + α))
      reAtTop (nhds ((1 / 2 : ℂ) * Complex.exp α)) := by
  have heq : (fun z : ℂ ↦ Complex.exp (-z) * b (z + α)) =
      fun z : ℂ ↦ (1 / 2 : ℂ) * Complex.exp α * (1 - Complex.exp (-2 * z - 2 * α)) := by
    ext z
    simp only [b_eq_exp_sub]
    have h1 : Complex.exp (-z) * Complex.exp (z + α) = Complex.exp α := by
      rw [← Complex.exp_add]; congr 1; ring
    have h2 : Complex.exp (-z) * Complex.exp (-(z + α)) =
        Complex.exp α * Complex.exp (-2 * z - 2 * α) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    calc Complex.exp (-z) * ((Complex.exp (z + α) - Complex.exp (-(z + α))) / 2)
        = (1 / 2 : ℂ) * (Complex.exp (-z) * Complex.exp (z + α) -
            Complex.exp (-z) * Complex.exp (-(z + α))) := by ring
      _ = (1 / 2 : ℂ) * Complex.exp α * (1 - Complex.exp (-2 * z - 2 * α)) := by
          rw [h1, h2]; ring
  rw [heq]
  have hsub : Filter.Tendsto (fun z : ℂ ↦ 1 - Complex.exp (-2 * z - 2 * α))
      reAtTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_exp_neg_two_reAtTop α)
  simpa using tendsto_const_nhds.mul hsub

/-- As $\mathrm{Re}(z) \to +\infty$, $e^{-z} b(-z + \alpha) \to -\frac{1}{2} e^{-\alpha}$. -/
theorem b_neg_scaled_tendsto (α : ℂ) :
    Filter.Tendsto (fun z : ℂ ↦ Complex.exp (-z) * b (-z + α))
      reAtTop (nhds (-(1 / 2 : ℂ) * Complex.exp (-α))) := by
  have heq : (fun z : ℂ ↦ Complex.exp (-z) * b (-z + α)) =
      fun z : ℂ ↦ -(Complex.exp (-z) * b (z + (-α))) := by
    ext z
    have h1 : -z + α = -(z + (-α)) := by ring
    rw [h1, b_neg, mul_neg]
  rw [heq]
  simpa using (b_pos_scaled_tendsto (-α)).neg

theorem b_two_pos_scaled_tendsto (α : ℂ) :
    Filter.Tendsto (fun z : ℂ ↦ Complex.exp (-2 * z) * b (2 * z + α))
      reAtTop (nhds ((1 / 2 : ℂ) * Complex.exp α)) := by
  have htwo : Filter.Tendsto (fun z : ℂ ↦ (2 : ℂ) * z) reAtTop reAtTop := by
    rw [reAtTop, Filter.tendsto_comap_iff]
    have hre : (Complex.re ∘ fun z : ℂ ↦ (2 : ℂ) * z) = fun z : ℂ ↦ (2 : ℝ) * z.re := by
      ext z; simp
    rw [hre]
    exact (Filter.tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).comp Filter.tendsto_comap
  have h := (b_pos_scaled_tendsto α).comp htwo
  simpa [Function.comp_def, neg_mul] using h

theorem tendsto_shift_reAtTop (c : ℂ) :
    Filter.Tendsto (fun z : ℂ ↦ z + c) reAtTop reAtTop := by
  rw [reAtTop, Filter.tendsto_comap_iff]
  have hre : (Complex.re ∘ fun z : ℂ ↦ z + c) = fun z : ℂ ↦ z.re + c.re := by
    ext z; simp
  rw [hre]
  exact (Filter.tendsto_id.atTop_add tendsto_const_nhds).comp Filter.tendsto_comap

theorem tendsto_pi_matrix {α β : Type*} (f : ℂ → Matrix α β ℂ) (L : Matrix α β ℂ)
    (h : ∀ i j, Filter.Tendsto (fun x ↦ f x i j) reAtTop (nhds (L i j))) :
    Filter.Tendsto f reAtTop (nhds L) :=
  tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ h i j

private lemma tendsto_sum_finset {ι α : Type*} {l : Filter α} (s : Finset ι)
    (f : ι → α → ℂ) (g : ι → ℂ) (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (g i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem tendsto_matrix_mul {α β γ : Type*} [Fintype β]
    (f : ℂ → Matrix α β ℂ) (g : ℂ → Matrix β γ ℂ) (A : Matrix α β ℂ) (B : Matrix β γ ℂ)
    (hf : Filter.Tendsto f reAtTop (nhds A)) (hg : Filter.Tendsto g reAtTop (nhds B)) :
    Filter.Tendsto (fun x ↦ f x * g x) reAtTop (nhds (A * B)) := by
  refine tendsto_pi_matrix _ _ fun i k ↦ ?_
  simp only [Matrix.mul_apply]
  refine tendsto_sum_finset Finset.univ _ _ fun j _ ↦ ?_
  exact ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hf i) j)).mul
    ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hg j) k))

theorem tendsto_matrix_mulVec {α β : Type*} [Fintype β]
    (f : ℂ → Matrix α β ℂ) (v : ℂ → β → ℂ) (A : Matrix α β ℂ) (w : β → ℂ)
    (hf : Filter.Tendsto f reAtTop (nhds A)) (hv : Filter.Tendsto v reAtTop (nhds w)) :
    Filter.Tendsto (fun x ↦ f x *ᵥ v x) reAtTop (nhds (A *ᵥ w)) := by
  rw [tendsto_pi_nhds]
  intro i
  simp only [Matrix.mulVec, dotProduct]
  refine tendsto_sum_finset Finset.univ _ _ fun j _ ↦ ?_
  exact ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hf i) j)).mul ((tendsto_pi_nhds.mp hv j))

private lemma tendsto_liftInitOp {N : ℕ} (f : ℂ → QuantumOp N) (L : QuantumOp N)
    (hf : Filter.Tendsto f reAtTop (nhds L)) :
    Filter.Tendsto (fun x ↦ liftInitOp (f x)) reAtTop (nhds (liftInitOp L)) := by
  refine tendsto_pi_matrix _ _ fun σ σ' ↦ ?_
  simp only [liftInitOp_apply]
  split_ifs
  · exact (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hf (Fin.init σ)) (Fin.init σ'))
  · exact tendsto_const_nhds

/-- Large-rapidity limit of the single-site Lax operator $L_i(x - s)$ as
$\mathrm{Re}(x) \to +\infty$. -/
@[expose] noncomputable def laxPosInf (η s : ℂ) (N : ℕ) (i : Fin N) (a c : Fin 2) : QuantumOp N :=
  Matrix.of fun σ σ' ↦
    if σ = σ' then
      if a = 0 ∧ c = 0 then (1 / 2 : ℂ) * Complex.exp ((if σ i = 0 then η else 0) - s)
      else if a = 1 ∧ c = 1 then (1 / 2 : ℂ) * Complex.exp ((if σ i = 1 then η else 0) - s)
      else 0
    else 0

theorem laxPosInf_apply (η s : ℂ) (N : ℕ) (i : Fin N) (a c : Fin 2) (σ σ' : Fin N → Fin 2) :
    laxPosInf η s N i a c σ σ' =
      if σ = σ' then
        if a = 0 ∧ c = 0 then (1 / 2 : ℂ) * Complex.exp ((if σ i = 0 then η else 0) - s)
        else if a = 1 ∧ c = 1 then (1 / 2 : ℂ) * Complex.exp ((if σ i = 1 then η else 0) - s)
        else 0
      else 0 := rfl

/-- Large-rapidity limit of the reflected single-site Lax operator $L_i(-x - s)$ as
$\mathrm{Re}(x) \to +\infty$. -/
@[expose] noncomputable def laxNegInf (η s : ℂ) (N : ℕ) (i : Fin N) (a c : Fin 2) : QuantumOp N :=
  Matrix.of fun σ σ' ↦
    if σ = σ' then
      if a = 0 ∧ c = 0 then -(1 / 2 : ℂ) * Complex.exp ((if σ i = 0 then -η else 0) + s)
      else if a = 1 ∧ c = 1 then -(1 / 2 : ℂ) * Complex.exp ((if σ i = 1 then -η else 0) + s)
      else 0
    else 0

theorem laxNegInf_apply (η s : ℂ) (N : ℕ) (i : Fin N) (a c : Fin 2) (σ σ' : Fin N → Fin 2) :
    laxNegInf η s N i a c σ σ' =
      if σ = σ' then
        if a = 0 ∧ c = 0 then -(1 / 2 : ℂ) * Complex.exp ((if σ i = 0 then -η else 0) + s)
        else if a = 1 ∧ c = 1 then -(1 / 2 : ℂ) * Complex.exp ((if σ i = 1 then -η else 0) + s)
        else 0
      else 0 := rfl

private lemma laxMatrix_pos_tendsto (η s : ℂ) (N : ℕ) (i : Fin N) (a c : Fin 2) :
    Filter.Tendsto (fun x : ℂ ↦ Complex.exp (-x) • laxMatrix η x s N i a c)
      reAtTop (nhds (laxPosInf η s N i a c)) := by
  refine tendsto_pi_matrix _ _ fun σ σ' ↦ ?_
  simp only [Matrix.smul_apply, smul_eq_mul, laxMatrix_apply, laxPosInf, Matrix.of_apply]
  by_cases hoff : ∀ j, j ≠ i → σ j = σ' j
  · simp only [ite_eq_left_iff.mpr fun h ↦ (h hoff).elim]
    by_cases hσ : σ = σ'
    · subst hσ
      simp only [↓reduceIte]
      fin_cases a <;> fin_cases c <;>
        rcases Fin.exists_fin_two.mp ⟨σ i, rfl⟩ with hi | hi <;>
        simp only [hi, rMatrix_def, Matrix.of_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one,
          Prod.mk.injEq, Prod.swap_prod_mk, one_ne_zero, zero_ne_one, and_true, and_false,
          ↓reduceIte, mul_zero, tendsto_const_nhds]
      · convert b_pos_scaled_tendsto (η - s) using 2; congr 2; ring
      · convert b_pos_scaled_tendsto (-s) using 2; congr 2; ring
      · convert b_pos_scaled_tendsto (-s) using 2; congr 2; ring
      · convert b_pos_scaled_tendsto (η - s) using 2; congr 2; ring
    · have hne : σ i ≠ σ' i := fun heq ↦
        hσ (funext fun j ↦ if hj : j = i then hj ▸ heq else hoff j hj)
      simp only [hσ, ↓reduceIte]
      fin_cases a <;> fin_cases c <;>
        rcases Fin.exists_fin_two.mp ⟨σ i, rfl⟩ with hi | hi <;>
        rcases Fin.exists_fin_two.mp ⟨σ' i, rfl⟩ with hi' | hi' <;>
        simp only [hi, hi', rMatrix_def, Matrix.of_apply, Fin.isValue, Fin.zero_eta,
          Fin.mk_one, Prod.mk.injEq, Prod.swap_prod_mk, one_ne_zero, zero_ne_one, and_true,
          and_false, ↓reduceIte, mul_zero, tendsto_const_nhds]
      all_goals
        first
        | exact absurd (hi.trans hi'.symm) hne
        | simpa using tendsto_exp_neg_reAtTop.mul_const (b η)
  · have hne_σ : σ ≠ σ' := fun hσ ↦ hoff fun j _ ↦ congrFun hσ j
    simp [hne_σ, hoff]

private lemma laxMatrix_neg_tendsto (η s : ℂ) (N : ℕ) (i : Fin N) (a c : Fin 2) :
    Filter.Tendsto (fun x : ℂ ↦ Complex.exp (-x) • laxMatrix η (-x) s N i a c)
      reAtTop (nhds (laxNegInf η s N i a c)) := by
  refine tendsto_pi_matrix _ _ fun σ σ' ↦ ?_
  simp only [Matrix.smul_apply, smul_eq_mul, laxMatrix_apply, laxNegInf, Matrix.of_apply]
  by_cases hoff : ∀ j, j ≠ i → σ j = σ' j
  · simp only [ite_eq_left_iff.mpr fun h ↦ (h hoff).elim]
    by_cases hσ : σ = σ'
    · subst hσ
      simp only [↓reduceIte]
      fin_cases a <;> fin_cases c <;>
        rcases Fin.exists_fin_two.mp ⟨σ i, rfl⟩ with hi | hi <;>
        simp only [hi, rMatrix_def, Matrix.of_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one,
          Prod.mk.injEq, Prod.swap_prod_mk, one_ne_zero, zero_ne_one, and_true, and_false,
          ↓reduceIte, mul_zero, tendsto_const_nhds]
      · convert b_neg_scaled_tendsto (η - s) using 2 <;> (congr 2; ring)
      · convert b_neg_scaled_tendsto (-s) using 2; congr 2; ring
      · convert b_neg_scaled_tendsto (-s) using 2; congr 2; ring
      · convert b_neg_scaled_tendsto (η - s) using 2 <;> (congr 2; ring)
    · have hne : σ i ≠ σ' i := fun heq ↦
        hσ (funext fun j ↦ if hj : j = i then hj ▸ heq else hoff j hj)
      simp only [hσ, ↓reduceIte]
      fin_cases a <;> fin_cases c <;>
        rcases Fin.exists_fin_two.mp ⟨σ i, rfl⟩ with hi | hi <;>
        rcases Fin.exists_fin_two.mp ⟨σ' i, rfl⟩ with hi' | hi' <;>
        simp only [hi, hi', rMatrix_def, Matrix.of_apply, Fin.isValue, Fin.zero_eta,
          Fin.mk_one, Prod.mk.injEq, Prod.swap_prod_mk, one_ne_zero, zero_ne_one, and_true,
          and_false, ↓reduceIte, mul_zero, tendsto_const_nhds]
      all_goals
        first
        | exact absurd (hi.trans hi'.symm) hne
        | simpa using tendsto_exp_neg_reAtTop.mul_const (b η)
  · have hne_σ : σ ≠ σ' := fun hσ ↦ hoff fun j _ ↦ congrFun hσ j
    simp [hne_σ, hoff]

/-- Large-rapidity limit of the single-row monodromy matrix $T(x, \vec{t})$ as
$\mathrm{Re}(x) \to +\infty$. -/
@[expose] noncomputable def monoPosInf (η : ℂ) : {N : ℕ} → (Fin N → ℂ) → Fin 2 → Fin 2 → QuantumOp N
  | 0, _, a, c => if a = c then 1 else 0
  | N + 1, t, a, c =>
    laxPosInf η (t (Fin.last N)) (N + 1) (Fin.last N) a 0 *
        liftInitOp (monoPosInf η (Fin.init t) 0 c) +
      laxPosInf η (t (Fin.last N)) (N + 1) (Fin.last N) a 1 *
        liftInitOp (monoPosInf η (Fin.init t) 1 c)

theorem monoPosInf_zero (η : ℂ) (t : Fin 0 → ℂ) (a c : Fin 2) :
    monoPosInf η t a c = if a = c then 1 else 0 := rfl

theorem monoPosInf_succ (η : ℂ) {N : ℕ} (t : Fin (N + 1) → ℂ) (a c : Fin 2) :
    monoPosInf η t a c =
      laxPosInf η (t (Fin.last N)) (N + 1) (Fin.last N) a 0 *
          liftInitOp (monoPosInf η (Fin.init t) 0 c) +
        laxPosInf η (t (Fin.last N)) (N + 1) (Fin.last N) a 1 *
          liftInitOp (monoPosInf η (Fin.init t) 1 c) := rfl

/-- Large-rapidity limit of the reflected single-row monodromy matrix $T(-x, \vec{t})$ as
$\mathrm{Re}(x) \to +\infty$. -/
@[expose] noncomputable def monoNegInf (η : ℂ) : {N : ℕ} → (Fin N → ℂ) → Fin 2 → Fin 2 → QuantumOp N
  | 0, _, a, c => if a = c then 1 else 0
  | N + 1, t, a, c =>
    laxNegInf η (t (Fin.last N)) (N + 1) (Fin.last N) a 0 *
        liftInitOp (monoNegInf η (Fin.init t) 0 c) +
      laxNegInf η (t (Fin.last N)) (N + 1) (Fin.last N) a 1 *
        liftInitOp (monoNegInf η (Fin.init t) 1 c)

theorem monoNegInf_zero (η : ℂ) (t : Fin 0 → ℂ) (a c : Fin 2) :
    monoNegInf η t a c = if a = c then 1 else 0 := rfl

theorem monoNegInf_succ (η : ℂ) {N : ℕ} (t : Fin (N + 1) → ℂ) (a c : Fin 2) :
    monoNegInf η t a c =
      laxNegInf η (t (Fin.last N)) (N + 1) (Fin.last N) a 0 *
          liftInitOp (monoNegInf η (Fin.init t) 0 c) +
        laxNegInf η (t (Fin.last N)) (N + 1) (Fin.last N) a 1 *
          liftInitOp (monoNegInf η (Fin.init t) 1 c) := rfl

private lemma singleRowMonodromy_pos_tendsto (η : ℂ) :
    {N : ℕ} → (t : Fin N → ℂ) → (a c : Fin 2) →
      Filter.Tendsto (fun x : ℂ ↦ Complex.exp (-(N : ℂ) * x) • singleRowMonodromy η x t a c)
        reAtTop (nhds (monoPosInf η t a c))
  | 0, _, a, c => by
    fin_cases a <;> fin_cases c <;> simp [monoPosInf]
  | N + 1, t, a, c => by
    have ih0 := singleRowMonodromy_pos_tendsto η (Fin.init t) 0 c
    have ih1 := singleRowMonodromy_pos_tendsto η (Fin.init t) 1 c
    have hl0 := laxMatrix_pos_tendsto η (t (Fin.last N)) (N + 1) (Fin.last N) a 0
    have hl1 := laxMatrix_pos_tendsto η (t (Fin.last N)) (N + 1) (Fin.last N) a 1
    have hmul0 := tendsto_matrix_mul _ _ _ _ hl0 (tendsto_liftInitOp _ _ ih0)
    have hmul1 := tendsto_matrix_mul _ _ _ _ hl1 (tendsto_liftInitOp _ _ ih1)
    have hsum := hmul0.add hmul1
    refine hsum.congr fun x ↦ ?_
    have hexp : Complex.exp (-((N + 1 : ℕ) : ℂ) * x) =
        Complex.exp (-x) * Complex.exp (-(N : ℂ) * x) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [singleRowMonodromy_succ_entry, hexp, smul_add, liftInitOp_smul, liftInitOp_smul]
    congr 1
    · exact smul_mul_smul_comm _ _ _ _
    · exact smul_mul_smul_comm _ _ _ _

private lemma singleRowMonodromy_neg_tendsto (η : ℂ) :
    {N : ℕ} → (t : Fin N → ℂ) → (a c : Fin 2) →
      Filter.Tendsto (fun x : ℂ ↦ Complex.exp (-(N : ℂ) * x) • singleRowMonodromy η (-x) t a c)
        reAtTop (nhds (monoNegInf η t a c))
  | 0, _, a, c => by
    fin_cases a <;> fin_cases c <;> simp [monoNegInf]
  | N + 1, t, a, c => by
    have ih0 := singleRowMonodromy_neg_tendsto η (Fin.init t) 0 c
    have ih1 := singleRowMonodromy_neg_tendsto η (Fin.init t) 1 c
    have hl0 := laxMatrix_neg_tendsto η (t (Fin.last N)) (N + 1) (Fin.last N) a 0
    have hl1 := laxMatrix_neg_tendsto η (t (Fin.last N)) (N + 1) (Fin.last N) a 1
    have hmul0 := tendsto_matrix_mul _ _ _ _ hl0 (tendsto_liftInitOp _ _ ih0)
    have hmul1 := tendsto_matrix_mul _ _ _ _ hl1 (tendsto_liftInitOp _ _ ih1)
    have hsum := hmul0.add hmul1
    refine hsum.congr fun x ↦ ?_
    have hexp : Complex.exp (-((N + 1 : ℕ) : ℂ) * x) =
        Complex.exp (-x) * Complex.exp (-(N : ℂ) * x) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [singleRowMonodromy_succ_entry, hexp, smul_add, liftInitOp_smul, liftInitOp_smul]
    congr 1
    · exact smul_mul_smul_comm _ _ _ _
    · exact smul_mul_smul_comm _ _ _ _

/-- Large-rapidity limit of the single-row creation operator $B(x, \vec{t})$ as
$\mathrm{Re}(x) \to +\infty$. -/
@[expose] noncomputable def monoBPosInf (η : ℂ) : {N : ℕ} → (Fin N → ℂ) → QuantumOp N
  | 0, _ => 0
  | N + 1, t =>
    laxPosInf η (t (Fin.last N)) (N + 1) (Fin.last N) 0 0 *
        liftInitOp (monoBPosInf η (Fin.init t)) +
      laxMatrix η 0 (t (Fin.last N)) (N + 1) (Fin.last N) 0 1 *
        liftInitOp (monoPosInf η (Fin.init t) 1 1)

theorem monoBPosInf_zero (η : ℂ) (t : Fin 0 → ℂ) : monoBPosInf η t = 0 := rfl

theorem monoBPosInf_succ (η : ℂ) {N : ℕ} (t : Fin (N + 1) → ℂ) :
    monoBPosInf η t =
      laxPosInf η (t (Fin.last N)) (N + 1) (Fin.last N) 0 0 *
          liftInitOp (monoBPosInf η (Fin.init t)) +
        laxMatrix η 0 (t (Fin.last N)) (N + 1) (Fin.last N) 0 1 *
          liftInitOp (monoPosInf η (Fin.init t) 1 1) := rfl

/-- Large-rapidity limit of the reflected single-row creation operator $B(-x, \vec{t})$ as
$\mathrm{Re}(x) \to +\infty$. -/
@[expose] noncomputable def monoBNegInf (η : ℂ) : {N : ℕ} → (Fin N → ℂ) → QuantumOp N
  | 0, _ => 0
  | N + 1, t =>
    laxNegInf η (t (Fin.last N)) (N + 1) (Fin.last N) 0 0 *
        liftInitOp (monoBNegInf η (Fin.init t)) +
      laxMatrix η 0 (t (Fin.last N)) (N + 1) (Fin.last N) 0 1 *
        liftInitOp (monoNegInf η (Fin.init t) 1 1)

theorem monoBNegInf_zero (η : ℂ) (t : Fin 0 → ℂ) : monoBNegInf η t = 0 := rfl

theorem monoBNegInf_succ (η : ℂ) {N : ℕ} (t : Fin (N + 1) → ℂ) :
    monoBNegInf η t =
      laxNegInf η (t (Fin.last N)) (N + 1) (Fin.last N) 0 0 *
          liftInitOp (monoBNegInf η (Fin.init t)) +
        laxMatrix η 0 (t (Fin.last N)) (N + 1) (Fin.last N) 0 1 *
          liftInitOp (monoNegInf η (Fin.init t) 1 1) := rfl

private lemma laxMatrix_01_indep_x (η x y s : ℂ) (N : ℕ) (i : Fin N) :
    laxMatrix η x s N i 0 1 = laxMatrix η y s N i 0 1 := by
  ext σ σ'
  simp only [laxMatrix_apply]
  split_ifs with h
  · rcases Fin.exists_fin_two.mp ⟨σ i, rfl⟩ with h1 | h1 <;>
      rcases Fin.exists_fin_two.mp ⟨σ' i, rfl⟩ with h2 | h2 <;>
      simp [h1, h2, rMatrix_def]
  · rfl

private lemma monoB_pos_tendsto (η : ℂ) :
    {N : ℕ} → (t : Fin N → ℂ) →
      Filter.Tendsto (fun x : ℂ ↦ Complex.exp (-((N : ℤ) - 1 : ℂ) * x) • monoB η x t)
        reAtTop (nhds (monoBPosInf η t))
  | 0, _ => by simp [monoB_def, monoBPosInf]
  | N + 1, t => by
    have ihB := monoB_pos_tendsto η (Fin.init t)
    have ihD := singleRowMonodromy_pos_tendsto η (Fin.init t) 1 1
    have hl0 := laxMatrix_pos_tendsto η (t (Fin.last N)) (N + 1) (Fin.last N) 0 0
    have hmul0 := tendsto_matrix_mul _ _ _ _ hl0 (tendsto_liftInitOp _ _ ihB)
    have hmul1 : Filter.Tendsto
        (fun x : ℂ ↦ laxMatrix η 0 (t (Fin.last N)) (N + 1) (Fin.last N) 0 1 *
          liftInitOp (Complex.exp (-(N : ℂ) * x) • singleRowMonodromy η x (Fin.init t) 1 1))
        reAtTop
        (nhds (laxMatrix η 0 (t (Fin.last N)) (N + 1) (Fin.last N) 0 1 *
          liftInitOp (monoPosInf η (Fin.init t) 1 1))) :=
      tendsto_matrix_mul _ _ _ _ tendsto_const_nhds (tendsto_liftInitOp _ _ ihD)
    have hsum := hmul0.add hmul1
    refine hsum.congr fun x ↦ ?_
    have hexp0 : Complex.exp (-(((N + 1 : ℕ) : ℤ) - 1 : ℂ) * x) =
        Complex.exp (-x) * Complex.exp (-((N : ℤ) - 1 : ℂ) * x) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hexp1 : Complex.exp (-(((N + 1 : ℕ) : ℤ) - 1 : ℂ) * x) =
        Complex.exp (-(N : ℂ) * x) := by
      congr 1; push_cast; ring
    conv_rhs => rw [monoB_def, singleRowMonodromy_succ_entry, smul_add]
    congr 1
    · rw [hexp0, liftInitOp_smul]
      exact smul_mul_smul_comm _ _ _ _
    · rw [hexp1, laxMatrix_01_indep_x η x 0, liftInitOp_smul]
      exact mul_smul_comm (Complex.exp (-(N : ℂ) * x)) _ _

private lemma monoB_neg_tendsto (η : ℂ) :
    {N : ℕ} → (t : Fin N → ℂ) →
      Filter.Tendsto (fun x : ℂ ↦ Complex.exp (-((N : ℤ) - 1 : ℂ) * x) • monoB η (-x) t)
        reAtTop (nhds (monoBNegInf η t))
  | 0, _ => by simp [monoB_def, monoBNegInf]
  | N + 1, t => by
    have ihB := monoB_neg_tendsto η (Fin.init t)
    have ihD := singleRowMonodromy_neg_tendsto η (Fin.init t) 1 1
    have hl0 := laxMatrix_neg_tendsto η (t (Fin.last N)) (N + 1) (Fin.last N) 0 0
    have hmul0 := tendsto_matrix_mul _ _ _ _ hl0 (tendsto_liftInitOp _ _ ihB)
    have hmul1 : Filter.Tendsto
        (fun x : ℂ ↦ laxMatrix η 0 (t (Fin.last N)) (N + 1) (Fin.last N) 0 1 *
          liftInitOp (Complex.exp (-(N : ℂ) * x) • singleRowMonodromy η (-x) (Fin.init t) 1 1))
        reAtTop
        (nhds (laxMatrix η 0 (t (Fin.last N)) (N + 1) (Fin.last N) 0 1 *
          liftInitOp (monoNegInf η (Fin.init t) 1 1))) :=
      tendsto_matrix_mul _ _ _ _ tendsto_const_nhds (tendsto_liftInitOp _ _ ihD)
    have hsum := hmul0.add hmul1
    refine hsum.congr fun x ↦ ?_
    have hexp0 : Complex.exp (-(((N + 1 : ℕ) : ℤ) - 1 : ℂ) * x) =
        Complex.exp (-x) * Complex.exp (-((N : ℤ) - 1 : ℂ) * x) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hexp1 : Complex.exp (-(((N + 1 : ℕ) : ℤ) - 1 : ℂ) * x) =
        Complex.exp (-(N : ℂ) * x) := by
      congr 1; push_cast; ring
    conv_rhs => rw [monoB_def, singleRowMonodromy_succ_entry, smul_add]
    congr 1
    · rw [hexp0, liftInitOp_smul]
      exact smul_mul_smul_comm _ _ _ _
    · rw [hexp1, laxMatrix_01_indep_x η (-x) 0, liftInitOp_smul]
      exact mul_smul_comm (Complex.exp (-(N : ℂ) * x)) _ _

/-- Large-rapidity limit operator $\mathcal{B}_\infty = \lim_{\mathrm{Re}(x)\to+\infty}
e^{-2Nx}\mathcal{B}(x, \vec{t})$ on $(\mathbb{C}^2)^{\otimes N}$. -/
@[expose] noncomputable def doubleBInf (η ξ : ℂ) {N : ℕ} (t : Fin N → ℂ) : QuantumOp N :=
  -((1 / 2 : ℂ) * Complex.exp (-η / 2 + ξ)) • (monoPosInf η t 0 0 * monoBNegInf η t) -
    ((1 / 2 : ℂ) * Complex.exp (-η / 2 - ξ)) • (monoBPosInf η t * monoNegInf η t 0 0)

theorem doubleBInf_def (η ξ : ℂ) {N : ℕ} (t : Fin N → ℂ) :
    doubleBInf η ξ t =
      -((1 / 2 : ℂ) * Complex.exp (-η / 2 + ξ)) • (monoPosInf η t 0 0 * monoBNegInf η t) -
        ((1 / 2 : ℂ) * Complex.exp (-η / 2 - ξ)) • (monoBPosInf η t * monoNegInf η t 0 0) := rfl

/-- Large-rapidity limit operator $\mathcal{A}_\infty = \lim_{\mathrm{Re}(x)\to+\infty}
e^{-(2N+1)x}\mathcal{A}(x, \vec{t})$. -/
@[expose] noncomputable def doubleAInf (η ξ : ℂ) {N : ℕ} (t : Fin N → ℂ) : QuantumOp N :=
  ((1 / 2 : ℂ) * Complex.exp (-η / 2 + ξ)) • (monoPosInf η t 0 0 * monoNegInf η t 1 1)

theorem doubleAInf_def (η ξ : ℂ) {N : ℕ} (t : Fin N → ℂ) :
    doubleAInf η ξ t =
      ((1 / 2 : ℂ) * Complex.exp (-η / 2 + ξ)) • (monoPosInf η t 0 0 * monoNegInf η t 1 1) := rfl

/-- Large-rapidity limit operator $\mathcal{D}_\infty = \lim_{\mathrm{Re}(x)\to+\infty}
e^{-(2N+1)x}\mathcal{D}(x, \vec{t})$. -/
@[expose] noncomputable def doubleDInf (η ξ : ℂ) {N : ℕ} (t : Fin N → ℂ) : QuantumOp N :=
  -((1 / 2 : ℂ) * Complex.exp (-η / 2 - ξ)) • (monoPosInf η t 1 1 * monoNegInf η t 0 0)

theorem doubleDInf_def (η ξ : ℂ) {N : ℕ} (t : Fin N → ℂ) :
    doubleDInf η ξ t =
      -((1 / 2 : ℂ) * Complex.exp (-η / 2 - ξ)) • (monoPosInf η t 1 1 * monoNegInf η t 0 0) := rfl

/-- Entrywise convergence $e^{-2Nx} \mathcal{B}(x, \vec{t}) \to \mathcal{B}_\infty$ as
$\mathrm{Re}(x) \to +\infty$. -/
theorem doubleB_tendsto_doubleBInf (η ξ : ℂ) {N : ℕ} (t : Fin N → ℂ) :
    Filter.Tendsto
      (fun x : ℂ ↦ (Complex.exp (-2 * (N : ℂ) * x) • doubleB η x ξ t :
        Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ))
      reAtTop (nhds (doubleBInf η ξ t)) := by
  have hb1 := b_pos_scaled_tendsto (-η / 2 + ξ)
  have hb2 := b_pos_scaled_tendsto (-η / 2 - ξ)
  have hA1 := singleRowMonodromy_pos_tendsto η t 0 0
  have hB2 := monoB_neg_tendsto η t
  have hB1 := monoB_pos_tendsto η t
  have hA2 := singleRowMonodromy_neg_tendsto η t 0 0
  have ht1 : Filter.Tendsto
      (fun x : ℂ ↦ (Complex.exp (-x) * b (x + (-η / 2 + ξ))) •
        ((Complex.exp (-(N : ℂ) * x) • singleRowMonodromy η x t 0 0) *
          (Complex.exp (-((N : ℤ) - 1 : ℂ) * x) • monoB η (-x) t)))
      reAtTop
      (nhds (((1 / 2 : ℂ) * Complex.exp (-η / 2 + ξ)) • (monoPosInf η t 0 0 * monoBNegInf η t))) :=
    hb1.smul (tendsto_matrix_mul _ _ _ _ hA1 hB2)
  have ht2 : Filter.Tendsto
      (fun x : ℂ ↦ (Complex.exp (-x) * b (x + (-η / 2 - ξ))) •
        ((Complex.exp (-((N : ℤ) - 1 : ℂ) * x) • monoB η x t) *
          (Complex.exp (-(N : ℂ) * x) • singleRowMonodromy η (-x) t 0 0)))
      reAtTop
      (nhds (((1 / 2 : ℂ) * Complex.exp (-η / 2 - ξ)) • (monoBPosInf η t * monoNegInf η t 0 0))) :=
    hb2.smul (tendsto_matrix_mul _ _ _ _ hB1 hA2)
  have hcomb := ht1.neg.sub ht2
  rw [← neg_smul] at hcomb
  unfold doubleBInf
  refine hcomb.congr fun x ↦ ?_
  have hexp : Complex.exp (-2 * (N : ℂ) * x) =
      Complex.exp (-x) * (Complex.exp (-(N : ℂ) * x) *
        Complex.exp (-((N : ℤ) - 1 : ℂ) * x)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  have harg1 : x + (-η / 2 + ξ) = x - η / 2 + ξ := by ring
  have harg2 : x + (-η / 2 - ξ) = x - η / 2 - ξ := by ring
  ext σ σ'
  rw [doubleB_expand]
  simp only [harg1, harg2, hexp, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
    smul_mul_smul_comm, smul_eq_mul, monoA_def, monoB_def]
  ring

/-- Entrywise convergence $e^{-(2N+1)x} \mathcal{A}(x, \vec{t}) \to \mathcal{A}_\infty$ as
$\mathrm{Re}(x) \to +\infty$. -/
theorem doubleA_tendsto_doubleAInf (η ξ : ℂ) {N : ℕ} (t : Fin N → ℂ) :
    Filter.Tendsto
      (fun x : ℂ ↦ (Complex.exp (-(2 * (N : ℂ) + 1) * x) • doubleA η x ξ t :
        Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ))
      reAtTop (nhds (doubleAInf η ξ t)) := by
  have hb1 := b_pos_scaled_tendsto (-η / 2 + ξ)
  have hA1 := singleRowMonodromy_pos_tendsto η t 0 0
  have hD2 := singleRowMonodromy_neg_tendsto η t 1 1
  have ht1 := hb1.smul (tendsto_matrix_mul _ _ _ _ hA1 hD2)
  have hb2 := b_pos_scaled_tendsto (-η / 2 - ξ)
  have hB1 := monoB_pos_tendsto η t
  have hC2 := singleRowMonodromy_neg_tendsto η t 1 0
  have ht2 := tendsto_exp_neg_reAtTop.smul (hb2.smul (tendsto_matrix_mul _ _ _ _ hB1 hC2))
  have hcomb := ht1.add ht2
  rw [zero_smul, add_zero] at hcomb
  refine hcomb.congr fun x ↦ ?_
  have hexp1 : Complex.exp (-(2 * (N : ℂ) + 1) * x) =
      Complex.exp (-x) * (Complex.exp (-(N : ℂ) * x) * Complex.exp (-(N : ℂ) * x)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  have harg1 : x + (-η / 2 + ξ) = x - η / 2 + ξ := by ring
  have harg2 : x + (-η / 2 - ξ) = x - η / 2 - ξ := by ring
  ext σ σ'
  rw [doubleA_expand]
  simp only [harg1, harg2, Matrix.add_apply, Matrix.smul_apply, smul_mul_smul_comm, smul_eq_mul,
    monoA_def, monoB_def, monoC_def, monoD_def]
  rw [hexp1]
  have hrem : Complex.exp (-((N : ℤ) - 1 : ℂ) * x) * Complex.exp (-x) =
      Complex.exp (-(N : ℂ) * x) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  linear_combination b (x - η / 2 - ξ) *
    (singleRowMonodromy η x t 0 1 * singleRowMonodromy η (-x) t 1 0) σ σ' *
    Complex.exp (-x) * Complex.exp (-(N : ℂ) * x) * hrem

/-- Entrywise convergence $e^{-(2N+1)x} \mathcal{D}(x, \vec{t}) \to \mathcal{D}_\infty$ as
$\mathrm{Re}(x) \to +\infty$. -/
theorem doubleD_tendsto_doubleDInf (η ξ : ℂ) {N : ℕ} (t : Fin N → ℂ) :
    Filter.Tendsto
      (fun x : ℂ ↦ (Complex.exp (-(2 * (N : ℂ) + 1) * x) • doubleD η x ξ t :
        Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ))
      reAtTop (nhds (doubleDInf η ξ t)) := by
  have hb1 := b_pos_scaled_tendsto (-η / 2 + ξ)
  have hC1 := singleRowMonodromy_pos_tendsto η t 1 0
  have hB2 := monoB_neg_tendsto η t
  have ht1 := tendsto_exp_neg_reAtTop.smul (hb1.smul (tendsto_matrix_mul _ _ _ _ hC1 hB2))
  have hb2 := b_pos_scaled_tendsto (-η / 2 - ξ)
  have hD1 := singleRowMonodromy_pos_tendsto η t 1 1
  have hA2 := singleRowMonodromy_neg_tendsto η t 0 0
  have ht2 := hb2.smul (tendsto_matrix_mul _ _ _ _ hD1 hA2)
  have hcomb := ht1.neg.sub ht2
  rw [zero_smul, neg_zero, zero_sub, ← neg_smul] at hcomb
  unfold doubleDInf
  refine hcomb.congr fun x ↦ ?_
  have hexp2 : Complex.exp (-(2 * (N : ℂ) + 1) * x) =
      Complex.exp (-x) * (Complex.exp (-(N : ℂ) * x) * Complex.exp (-(N : ℂ) * x)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  have harg1 : x + (-η / 2 + ξ) = x - η / 2 + ξ := by ring
  have harg2 : x + (-η / 2 - ξ) = x - η / 2 - ξ := by ring
  ext σ σ'
  rw [doubleD_expand]
  simp only [harg1, harg2, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
    smul_mul_smul_comm, smul_eq_mul, monoA_def, monoB_def, monoC_def, monoD_def]
  rw [hexp2]
  have hrem : Complex.exp (-((N : ℤ) - 1 : ℂ) * x) * Complex.exp (-x) =
      Complex.exp (-(N : ℂ) * x) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  linear_combination -b (x - η / 2 + ξ) *
    (singleRowMonodromy η x t 1 0 * singleRowMonodromy η (-x) t 0 1) σ σ' *
    Complex.exp (-x) * Complex.exp (-(N : ℂ) * x) * hrem

private lemma eventually_b_pos_ne_zero (α : ℂ) :
    ∀ᶠ x : ℂ in reAtTop, b (x + α) ≠ 0 := by
  have hlim := b_pos_scaled_tendsto α
  have hne : (1 / 2 : ℂ) * Complex.exp α ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.exp_ne_zero α)
  filter_upwards [hlim.eventually_ne hne] with x hx hb0
  apply hx
  simp [hb0]

/-- Commutativity $[\mathcal{B}_\infty, \mathcal{B}(z)] = 0$ for every spectral parameter
$z \in \mathbb{C}$, proved by taking $\mathrm{Re}(x) \to +\infty$ in
$[\mathcal{B}(x), \mathcal{B}(z)] = 0$. -/
theorem doubleBInf_comm_doubleB (η ξ z : ℂ) {N : ℕ} (t : Fin N → ℂ) :
    doubleBInf η ξ t * doubleB η z ξ t = doubleB η z ξ t * doubleBInf η ξ t := by
  have hL := tendsto_matrix_mul _ _ _ _ (doubleB_tendsto_doubleBInf η ξ t)
    (tendsto_const_nhds (x := (doubleB η z ξ t : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ)))
  have hR := tendsto_matrix_mul _ _ _ _
    (tendsto_const_nhds (x := (doubleB η z ξ t : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ)))
    (doubleB_tendsto_doubleBInf η ξ t)
  have hev : ∀ᶠ x : ℂ in reAtTop,
      ((Complex.exp (-2 * (N : ℂ) * x) • doubleB η x ξ t :
        Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ)) * doubleB η z ξ t =
      doubleB η z ξ t * ((Complex.exp (-2 * (N : ℂ) * x) • doubleB η x ξ t :
        Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ)) := by
    filter_upwards with x
    rw [smul_mul_assoc, mul_smul_comm, doubleB_comm η ξ x z t]
  exact tendsto_nhds_unique (hL.congr' hev) hR

/-- Diagonal eigenvalue action of $\mathcal{D}_\infty$ on any computational basis state
$|\sigma\rangle$. -/
theorem doubleDInf_mulVec_spinBasisVec (η ξ : ℂ) {N : ℕ} (t : Fin N → ℂ) (σ : Fin N → Fin 2) :
    doubleDInf η ξ t *ᵥ spinBasisVec σ =
      ((-1 : ℂ) ^ (N + 1) * (1 / 2 : ℂ) ^ (2 * N + 1) *
        Complex.exp ((2 * (magnonCount σ : ℂ) - (N : ℂ) - 1 / 2) * η - ξ)) •
        spinBasisVec σ := by
  have hdiag : ∀ (M : ℕ) (s : Fin M → ℂ) (a : Fin 2) (τ : Fin M → Fin 2),
      monoPosInf η s a a *ᵥ spinBasisVec τ =
        ((1 / 2 : ℂ) ^ M *
          Complex.exp ((∑ i : Fin M, if τ i = a then (1 : ℂ) else 0) * η - ∑ i, s i)) •
          spinBasisVec τ := by
    intro M
    induction M with
    | zero =>
      intro s a τ
      fin_cases a <;> simp [monoPosInf]
    | succ M ih =>
      intro s a τ
      have hmul_exp : ∀ c₁ c₂ e₁ e₂ : ℂ,
          c₁ * Complex.exp e₁ * (c₂ * Complex.exp e₂) = c₂ * c₁ * Complex.exp (e₁ + e₂) :=
        fun c₁ c₂ e₁ e₂ ↦ by rw [Complex.exp_add]; ring
      rw [← Fin.snoc_init_self τ]
      fin_cases a
      · have ha0 : ((fun i : Fin 2 ↦ i) ⟨0, by decide⟩) = 0 := rfl
        rw [ha0]
        have ha_ne0 : laxPosInf η (s (Fin.last M)) (M + 1) (Fin.last M) 0 1 = 0 := by
          ext ρ ρ'; simp [laxPosInf]
        have hlax0 : ∀ ρ : Fin (M + 1) → Fin 2,
            laxPosInf η (s (Fin.last M)) (M + 1) (Fin.last M) 0 0 *ᵥ spinBasisVec ρ =
              ((1 / 2 : ℂ) * Complex.exp ((if ρ (Fin.last M) = 0 then η else 0) - s (Fin.last M))) •
                spinBasisVec ρ := by
          intro ρ; ext ρ'
          simp only [mulVec_spinBasisVec, laxPosInf, Matrix.of_apply, spinBasisVec_apply,
            Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
          split_ifs with heq <;> simp_all
        simp only [monoPosInf, ha_ne0, zero_mul, add_zero, ← Matrix.mulVec_mulVec]
        rcases Fin.exists_fin_two.mp ⟨τ (Fin.last M), rfl⟩ with h0 | h1
        · rw [h0, ← tensorLastUp_spinBasisVec, liftInitOp_mulVec_tensorLastUp, ih,
            tensorLastUp_smul, Matrix.mulVec_smul, tensorLastUp_spinBasisVec, hlax0]
          simp only [Fin.snoc_last, ↓reduceIte, Fin.sum_univ_castSucc, Fin.snoc_castSucc, smul_smul]
          rw [hmul_exp, pow_succ']; congr 3; simp only [Fin.init_def]; ring
        · rw [h1, ← tensorLastDown_spinBasisVec, liftInitOp_mulVec_tensorLastDown, ih,
            tensorLastDown_smul, Matrix.mulVec_smul, tensorLastDown_spinBasisVec, hlax0]
          simp only [Fin.snoc_last, one_ne_zero, ↓reduceIte, Fin.sum_univ_castSucc,
            Fin.snoc_castSucc, smul_smul]
          rw [hmul_exp, pow_succ']; congr 3; simp only [Fin.init_def]; ring
      · have ha1 : ((fun i : Fin 2 ↦ i) ⟨1, by decide⟩) = 1 := rfl
        rw [ha1]
        have ha_ne1 : laxPosInf η (s (Fin.last M)) (M + 1) (Fin.last M) 1 0 = 0 := by
          ext ρ ρ'; simp [laxPosInf]
        have hlax1 : ∀ ρ : Fin (M + 1) → Fin 2,
            laxPosInf η (s (Fin.last M)) (M + 1) (Fin.last M) 1 1 *ᵥ spinBasisVec ρ =
              ((1 / 2 : ℂ) * Complex.exp ((if ρ (Fin.last M) = 1 then η else 0) - s (Fin.last M))) •
                spinBasisVec ρ := by
          intro ρ; ext ρ'
          simp only [mulVec_spinBasisVec, laxPosInf, Matrix.of_apply, spinBasisVec_apply,
            Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
          split_ifs with heq <;> simp_all
        simp only [monoPosInf, ha_ne1, zero_mul, zero_add, ← Matrix.mulVec_mulVec]
        rcases Fin.exists_fin_two.mp ⟨τ (Fin.last M), rfl⟩ with h0 | h1
        · rw [h0, ← tensorLastUp_spinBasisVec, liftInitOp_mulVec_tensorLastUp, ih,
            tensorLastUp_smul, Matrix.mulVec_smul, tensorLastUp_spinBasisVec, hlax1]
          simp only [Fin.snoc_last, zero_ne_one, ↓reduceIte, Fin.sum_univ_castSucc,
            Fin.snoc_castSucc, smul_smul]
          rw [hmul_exp, pow_succ']; congr 3; simp only [Fin.init_def]; ring
        · rw [h1, ← tensorLastDown_spinBasisVec, liftInitOp_mulVec_tensorLastDown, ih,
            tensorLastDown_smul, Matrix.mulVec_smul, tensorLastDown_spinBasisVec, hlax1]
          simp only [Fin.snoc_last, ↓reduceIte, Fin.sum_univ_castSucc, Fin.snoc_castSucc, smul_smul]
          rw [hmul_exp, pow_succ']; congr 3; simp only [Fin.init_def]; ring
  have hdiagNeg : ∀ (M : ℕ) (s : Fin M → ℂ) (τ : Fin M → Fin 2),
      monoNegInf η s 0 0 *ᵥ spinBasisVec τ =
        ((-1 : ℂ) ^ M * (1 / 2 : ℂ) ^ M *
          Complex.exp (-(∑ i : Fin M, if τ i = 0 then (1 : ℂ) else 0) * η + ∑ i, s i)) •
          spinBasisVec τ := by
    intro M
    induction M with
    | zero => intro s τ; simp [monoNegInf]
    | succ M ih =>
      intro s τ
      have hmul_exp : ∀ c₁ c₂ e₁ e₂ : ℂ,
          c₁ * Complex.exp e₁ * (c₂ * Complex.exp e₂) = c₂ * c₁ * Complex.exp (e₁ + e₂) :=
        fun c₁ c₂ e₁ e₂ ↦ by rw [Complex.exp_add]; ring
      have hcoeff : -(1 / 2 : ℂ) * ((-1 : ℂ) ^ M * (1 / 2 : ℂ) ^ M) =
          (-1 : ℂ) ^ (M + 1) * (1 / 2 : ℂ) ^ (M + 1) := by
        rw [pow_succ', pow_succ']; ring
      have ha_ne : laxNegInf η (s (Fin.last M)) (M + 1) (Fin.last M) 0 1 = 0 := by
        ext ρ ρ'; simp [laxNegInf]
      have hlax : ∀ ρ : Fin (M + 1) → Fin 2,
          laxNegInf η (s (Fin.last M)) (M + 1) (Fin.last M) 0 0 *ᵥ spinBasisVec ρ =
            (-(1 / 2 : ℂ) * Complex.exp ((if ρ (Fin.last M) = 0 then -η else 0) + s (Fin.last M))) •
              spinBasisVec ρ := by
        intro ρ
        ext ρ'
        simp only [mulVec_spinBasisVec, laxNegInf, Matrix.of_apply, spinBasisVec_apply,
          Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
        split_ifs with heq <;> simp_all
      simp only [monoNegInf, ha_ne, zero_mul, add_zero, ← Matrix.mulVec_mulVec]
      rw [← Fin.snoc_init_self τ]
      rcases Fin.exists_fin_two.mp ⟨τ (Fin.last M), rfl⟩ with h0 | h1
      · rw [h0, ← tensorLastUp_spinBasisVec, liftInitOp_mulVec_tensorLastUp, ih,
          tensorLastUp_smul, Matrix.mulVec_smul, tensorLastUp_spinBasisVec, hlax]
        simp only [Fin.snoc_last, ↓reduceIte, Fin.sum_univ_castSucc, Fin.snoc_castSucc, smul_smul]
        rw [hmul_exp, hcoeff]; congr 3; simp only [Fin.init_def]; ring
      · rw [h1, ← tensorLastDown_spinBasisVec, liftInitOp_mulVec_tensorLastDown, ih,
          tensorLastDown_smul, Matrix.mulVec_smul, tensorLastDown_spinBasisVec, hlax]
        simp only [Fin.snoc_last, one_ne_zero, ↓reduceIte, Fin.sum_univ_castSucc,
          Fin.snoc_castSucc, smul_smul]
        rw [hmul_exp, hcoeff]; congr 3; simp only [Fin.init_def]; ring
  have hmag : (∑ i : Fin N, if σ i = 1 then (1 : ℂ) else 0) = (magnonCount σ : ℂ) := by
    rw [magnonCount_def, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  have hcomp : (∑ i : Fin N, if σ i = 0 then (1 : ℂ) else 0) + (magnonCount σ : ℂ) = N := by
    rw [← hmag, ← Finset.sum_add_distrib]
    have h1 : ∀ i : Fin N,
        (if σ i = 0 then (1 : ℂ) else 0) + (if σ i = 1 then (1 : ℂ) else 0) = 1 := by
      intro i
      rcases Fin.exists_fin_two.mp ⟨σ i, rfl⟩ with h0 | h1
      · simp [h0]
      · simp [h1]
    simp [h1]
  rw [doubleDInf, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hdiagNeg, Matrix.mulVec_smul,
    hdiag, smul_smul, smul_smul]
  congr 1
  have hpow2 : (1 / 2 : ℂ) * ((1 / 2 : ℂ) ^ N * (1 / 2 : ℂ) ^ N) = (1 / 2 : ℂ) ^ (2 * N + 1) := by
    rw [← pow_add, ← two_mul, ← pow_succ']
  have hpow1 : -((-1 : ℂ) ^ N) = (-1 : ℂ) ^ (N + 1) := by
    rw [pow_succ']; ring
  have hcards : (magnonCount σ : ℂ) - (∑ i : Fin N, if σ i = 0 then (1 : ℂ) else 0) =
      2 * (magnonCount σ : ℂ) - (N : ℂ) := by
    linear_combination -hcomp
  calc -((1 / 2 : ℂ) * Complex.exp (-η / 2 - ξ)) *
        ((-1 : ℂ) ^ N * (1 / 2 : ℂ) ^ N *
          Complex.exp (-(∑ i : Fin N, if σ i = 0 then (1 : ℂ) else 0) * η + ∑ i, t i)) *
        ((1 / 2 : ℂ) ^ N *
          Complex.exp ((∑ i : Fin N, if σ i = 1 then (1 : ℂ) else 0) * η - ∑ i, t i))
      = (-((-1 : ℂ) ^ N)) * ((1 / 2 : ℂ) * ((1 / 2 : ℂ) ^ N * (1 / 2 : ℂ) ^ N)) *
          (Complex.exp (-η / 2 - ξ) *
            (Complex.exp (-(∑ i : Fin N, if σ i = 0 then (1 : ℂ) else 0) * η + ∑ i, t i) *
              Complex.exp ((magnonCount σ : ℂ) * η - ∑ i, t i))) := by
        rw [hmag]; ring
    _ = (-1 : ℂ) ^ (N + 1) * (1 / 2 : ℂ) ^ (2 * N + 1) *
          Complex.exp ((2 * (magnonCount σ : ℂ) - (N : ℂ) - 1 / 2) * η - ξ) := by
        rw [hpow1, hpow2, ← Complex.exp_add, ← Complex.exp_add]
        congr 2
        linear_combination hcards * η


end Papers.arxiv_1709_07416
