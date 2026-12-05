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

public import Papers.arxiv_1709_07416.MonodromyAndSklyanin
public import Papers.arxiv_1709_07416.TransferEigenvalue

/-!
# Exact Last-Site Coproduct, Spin-1/2 Truncation, and Magnon-Number Conservation

Formalizes the exact last-site coproduct of $\mathcal{B}(v)$ on $(\mathbb{C}^2)^{\otimes N}
\otimes \mathbb{C}^2$, the exact $t_{N+1}$-isolation and spin-$\frac{1}{2}$ single-flip
truncation on `offShellBetheState`, prefix Bethe operator compositions, and magnon-number
conservation (`ReflectingBC12.tex`, Sections 4.1 & 4.3, lines 349–362 and 400–422) under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_1709_07416.magnonCount`,
  `Papers.arxiv_1709_07416.singleMagnonState`: Magnon excitation count (`0` = $e_+$, `1` = $e_-$)
  and single-magnon basis vector $e_+^r e_- e_+^{N-1-r}$.
- `Papers.arxiv_1709_07416.tensorLastUp`, `Papers.arxiv_1709_07416.tensorLastDown`:
  Last-site tensor embeddings $\psi \otimes e_+$ and $\psi \otimes e_-$.
- `Papers.arxiv_1709_07416.doubleB_snoc_tensorLastUp`,
  `Papers.arxiv_1709_07416.doubleB_snoc_tensorLastDown`: Exact last-site coproduct of
  $\mathcal{B}(v)$ on $(\mathbb{C}^2)^{\otimes N} \otimes \mathbb{C}^2$.
- `Papers.arxiv_1709_07416.offShellBetheStatePrefix`,
  `Papers.arxiv_1709_07416.offShellBetheState_snoc`,
  `Papers.arxiv_1709_07416.offShellBetheState_append`: Prefix operator product on arbitrary
  reference vectors.
- `Papers.arxiv_1709_07416.lastSiteUpCoeff`, `Papers.arxiv_1709_07416.lastSiteDownCoeff`,
  `Papers.arxiv_1709_07416.lastSiteFlipOp`, `Papers.arxiv_1709_07416.offShellBetheSingleFlip`,
  `Papers.arxiv_1709_07416.offShellBetheState_snoc_lastSiteExpansion`: Exact isolation of
  $t_{N+1}$ dependence in `offShellBetheState` into one zero-flip term and $M$ single-flip terms.
-/

public section

namespace Papers.arxiv_1709_07416

open Matrix Finset

/-! ### Spin Basis, Magnon Count, and Last-Site Tensor Embeddings -/

/-- Number of magnons (spin-down sites $e_-$, `1`) in a spin configuration $\sigma$ relative to
the highest-weight pseudovacuum $\Omega_+ = e_+^{\otimes N}$ (`0` at every site). -/
@[expose] def magnonCount {N : ℕ} (σ : Fin N → Fin 2) : ℕ :=
  (Finset.univ.filter (fun i : Fin N ↦ σ i = 1)).card

theorem magnonCount_def {N : ℕ} (σ : Fin N → Fin 2) :
    magnonCount σ = (Finset.univ.filter (fun i : Fin N ↦ σ i = 1)).card := rfl

theorem magnonCount_le {N : ℕ} (σ : Fin N → Fin 2) : magnonCount σ ≤ N := by
  rw [magnonCount_def]
  exact le_trans (Finset.card_filter_le _ _) (by simp)

@[simp]
theorem magnonCount_zero (N : ℕ) : magnonCount (fun _ : Fin N ↦ (0 : Fin 2)) = 0 := by
  simp [magnonCount_def]

@[simp]
theorem magnonCount_snoc_zero {N : ℕ} (τ : Fin N → Fin 2) :
    magnonCount (Fin.snoc (α := fun _ ↦ Fin 2) τ 0) = magnonCount τ := by
  simp only [magnonCount_def]
  refine Finset.card_bij (fun i hi ↦ ⟨i.1, ?_⟩) ?_ ?_ ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    induction i using Fin.lastCases with
    | last => rw [Fin.snoc_last] at hi; exact absurd hi (by decide)
    | cast j => exact j.2
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    induction i using Fin.lastCases with
    | last => rw [Fin.snoc_last] at hi; exact absurd hi (by decide)
    | cast j => simpa [Fin.snoc_castSucc] using hi
  · intro i₁ _ i₂ _ h
    exact Fin.ext (congrArg (Fin.val (n := N)) h)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨j.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext rfl⟩
    simpa [Fin.snoc_castSucc] using hj

@[simp]
theorem magnonCount_snoc_one {N : ℕ} (τ : Fin N → Fin 2) :
    magnonCount (Fin.snoc (α := fun _ ↦ Fin 2) τ 1) = magnonCount τ + 1 := by
  have hsplit :
      Finset.univ.filter (fun i : Fin (N + 1) ↦ Fin.snoc (α := fun _ ↦ Fin 2) τ 1 i = 1) =
      insert (Fin.last N) ((Finset.univ.filter (fun j : Fin N ↦ τ j = 1)).image Fin.castSucc) := by
    ext i
    induction i using Fin.lastCases with
    | last => simp [Fin.snoc_last]
    | cast j => simp [Fin.snoc_castSucc, Fin.castSucc_inj]
  have hnot : Fin.last N ∉
      (Finset.univ.filter (fun j : Fin N ↦ τ j = 1)).image Fin.castSucc := by
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
    intro j _ hj
    exact Fin.castSucc_ne_last j hj
  simp only [magnonCount_def, hsplit, Finset.card_insert_of_notMem hnot,
    Finset.card_image_of_injective _ (Fin.castSucc_injective (n := N))]

theorem magnonCount_snoc_eq_add {N : ℕ} (τ : Fin N → Fin 2) (s : Fin 2) :
    magnonCount (Fin.snoc (α := fun _ ↦ Fin 2) τ s) = magnonCount τ + s.1 := by
  rcases Fin.exists_fin_two.mp ⟨s, rfl⟩ with rfl | rfl
  · simp
  · simp

/-- Single-magnon basis vector $e_+^r e_- e_+^{N-1-r}$ on $N$ sites with spin down (`1`) at
position $r$ and spin up (`0`) at all other positions. -/
@[expose] noncomputable def singleMagnonState (N : ℕ) (r : Fin N) : SpinChainHilbert N :=
  spinBasisVec (fun j ↦ if j = r then 1 else 0)

theorem singleMagnonState_def (N : ℕ) (r : Fin N) :
    singleMagnonState N r = spinBasisVec (fun j ↦ if j = r then 1 else 0) := rfl

@[simp]
theorem singleMagnonState_apply_self (N : ℕ) (r : Fin N) :
    singleMagnonState N r (fun j ↦ if j = r then 1 else 0) = 1 := by
  simp [singleMagnonState_def, spinBasisVec_apply]

/-- Tensor product embedding $\psi \otimes e_+ \in (\mathbb{C}^2)^{\otimes (N+1)}$ placing spin up
(`0`) at the last site `Fin.last N`. -/
@[expose] noncomputable def tensorLastUp {N : ℕ} (ψ : SpinChainHilbert N) :
    SpinChainHilbert (N + 1) :=
  fun σ ↦ if σ (Fin.last N) = 0 then ψ (Fin.init σ) else 0

/-- Tensor product embedding $\psi \otimes e_- \in (\mathbb{C}^2)^{\otimes (N+1)}$ placing spin down
(`1`) at the last site `Fin.last N`. -/
@[expose] noncomputable def tensorLastDown {N : ℕ} (ψ : SpinChainHilbert N) :
    SpinChainHilbert (N + 1) :=
  fun σ ↦ if σ (Fin.last N) = 1 then ψ (Fin.init σ) else 0

theorem tensorLastUp_apply {N : ℕ} (ψ : SpinChainHilbert N) (σ : Fin (N + 1) → Fin 2) :
    tensorLastUp ψ σ = if σ (Fin.last N) = 0 then ψ (Fin.init σ) else 0 := rfl

theorem tensorLastDown_apply {N : ℕ} (ψ : SpinChainHilbert N) (σ : Fin (N + 1) → Fin 2) :
    tensorLastDown ψ σ = if σ (Fin.last N) = 1 then ψ (Fin.init σ) else 0 := rfl

@[simp]
theorem tensorLastUp_apply_zero {N : ℕ} (ψ : SpinChainHilbert N) (τ : Fin N → Fin 2) :
    tensorLastUp ψ (Fin.snoc τ 0) = ψ τ := by
  simp [tensorLastUp, Fin.snoc_last, Fin.init_snoc]

@[simp]
theorem tensorLastUp_apply_one {N : ℕ} (ψ : SpinChainHilbert N) (τ : Fin N → Fin 2) :
    tensorLastUp ψ (Fin.snoc τ 1) = 0 := by
  simp [tensorLastUp, Fin.snoc_last]

@[simp]
theorem tensorLastDown_apply_zero {N : ℕ} (ψ : SpinChainHilbert N) (τ : Fin N → Fin 2) :
    tensorLastDown ψ (Fin.snoc τ 0) = 0 := by
  simp [tensorLastDown, Fin.snoc_last]

@[simp]
theorem tensorLastDown_apply_one {N : ℕ} (ψ : SpinChainHilbert N) (τ : Fin N → Fin 2) :
    tensorLastDown ψ (Fin.snoc τ 1) = ψ τ := by
  simp [tensorLastDown, Fin.snoc_last, Fin.init_snoc]

@[simp]
theorem tensorLastUp_zero (N : ℕ) : tensorLastUp (0 : SpinChainHilbert N) = 0 := by
  ext σ; simp [tensorLastUp]

@[simp]
theorem tensorLastDown_zero (N : ℕ) : tensorLastDown (0 : SpinChainHilbert N) = 0 := by
  ext σ; simp [tensorLastDown]

@[simp]
theorem tensorLastUp_add {N : ℕ} (ψ₁ ψ₂ : SpinChainHilbert N) :
    tensorLastUp (ψ₁ + ψ₂) = tensorLastUp ψ₁ + tensorLastUp ψ₂ := by
  ext σ; simp only [tensorLastUp, Pi.add_apply]; split_ifs <;> simp

@[simp]
theorem tensorLastDown_add {N : ℕ} (ψ₁ ψ₂ : SpinChainHilbert N) :
    tensorLastDown (ψ₁ + ψ₂) = tensorLastDown ψ₁ + tensorLastDown ψ₂ := by
  ext σ; simp only [tensorLastDown, Pi.add_apply]; split_ifs <;> simp

@[simp]
theorem tensorLastUp_sub {N : ℕ} (ψ₁ ψ₂ : SpinChainHilbert N) :
    tensorLastUp (ψ₁ - ψ₂) = tensorLastUp ψ₁ - tensorLastUp ψ₂ := by
  ext σ; simp only [tensorLastUp, Pi.sub_apply]; split_ifs <;> simp

@[simp]
theorem tensorLastDown_sub {N : ℕ} (ψ₁ ψ₂ : SpinChainHilbert N) :
    tensorLastDown (ψ₁ - ψ₂) = tensorLastDown ψ₁ - tensorLastDown ψ₂ := by
  ext σ; simp only [tensorLastDown, Pi.sub_apply]; split_ifs <;> simp

@[simp]
theorem tensorLastUp_smul {N : ℕ} (c : ℂ) (ψ : SpinChainHilbert N) :
    tensorLastUp (c • ψ) = c • tensorLastUp ψ := by
  ext σ; simp only [tensorLastUp, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

@[simp]
theorem tensorLastDown_smul {N : ℕ} (c : ℂ) (ψ : SpinChainHilbert N) :
    tensorLastDown (c • ψ) = c • tensorLastDown ψ := by
  ext σ; simp only [tensorLastDown, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

@[simp]
theorem tensorLastUp_spinBasisVec {N : ℕ} (τ : Fin N → Fin 2) :
    tensorLastUp (spinBasisVec τ) = spinBasisVec (Fin.snoc τ 0) := by
  ext σ
  rw [← Fin.snoc_init_self σ]
  rcases Fin.exists_fin_two.mp ⟨σ (Fin.last N), rfl⟩ with h0 | h1
  · simp [h0, spinBasisVec_apply, Fin.snoc_inj]
  · simp [h1, spinBasisVec_apply, Fin.snoc_inj]

@[simp]
theorem tensorLastDown_spinBasisVec {N : ℕ} (τ : Fin N → Fin 2) :
    tensorLastDown (spinBasisVec τ) = spinBasisVec (Fin.snoc τ 1) := by
  ext σ
  rw [← Fin.snoc_init_self σ]
  rcases Fin.exists_fin_two.mp ⟨σ (Fin.last N), rfl⟩ with h0 | h1
  · simp [h0, spinBasisVec_apply, Fin.snoc_inj]
  · simp [h1, spinBasisVec_apply, Fin.snoc_inj]

@[simp]
theorem tensorLastUp_omegaPlusVec (N : ℕ) :
    tensorLastUp (omegaPlusVec N) = omegaPlusVec (N + 1) := by
  rw [omegaPlusVec_def, tensorLastUp_spinBasisVec, omegaPlusVec_def]
  congr 1
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp

@[simp]
theorem tensorLastDown_omegaPlusVec (N : ℕ) :
    tensorLastDown (omegaPlusVec N) = singleMagnonState (N + 1) (Fin.last N) := by
  rw [omegaPlusVec_def, tensorLastDown_spinBasisVec, singleMagnonState_def]
  congr 1
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [Fin.snoc_last]
  · simp [Fin.snoc_castSucc, Fin.castSucc_ne_last j]

@[simp]
theorem tensorLastUp_singleMagnonState {N : ℕ} (r : Fin N) :
    tensorLastUp (singleMagnonState N r) = singleMagnonState (N + 1) r.castSucc := by
  rw [singleMagnonState_def, tensorLastUp_spinBasisVec, singleMagnonState_def]
  congr 1
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [Fin.snoc_last, (Fin.castSucc_ne_last r).symm]
  · simp [Fin.snoc_castSucc, Fin.castSucc_inj]

theorem liftInitOp_mulVec_tensorLastUp {N : ℕ} (A : QuantumOp N) (ψ : SpinChainHilbert N) :
    liftInitOp A *ᵥ tensorLastUp ψ = tensorLastUp (A *ᵥ ψ) := by
  ext σ
  simp only [Matrix.mulVec, dotProduct, liftInitOp_apply, tensorLastUp]
  let e : (Fin N → Fin 2) × Fin 2 ≃ (Fin (N + 1) → Fin 2) :=
    { toFun := fun p ↦ Fin.snoc p.1 p.2, invFun := fun ρ ↦ (Fin.init ρ, ρ (Fin.last N)),
      left_inv := fun ⟨τ, s⟩ ↦ by simp, right_inv := fun ρ ↦ Fin.snoc_init_self ρ }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp only [e, Equiv.coe_fn_mk, Fin.sum_univ_two, Fin.snoc_last, Fin.init_snoc, one_ne_zero,
    ↓reduceIte, mul_zero, add_zero]
  split_ifs <;> simp

theorem liftInitOp_mulVec_tensorLastDown {N : ℕ} (A : QuantumOp N) (ψ : SpinChainHilbert N) :
    liftInitOp A *ᵥ tensorLastDown ψ = tensorLastDown (A *ᵥ ψ) := by
  ext σ
  simp only [Matrix.mulVec, dotProduct, liftInitOp_apply, tensorLastDown]
  let e : (Fin N → Fin 2) × Fin 2 ≃ (Fin (N + 1) → Fin 2) :=
    { toFun := fun p ↦ Fin.snoc p.1 p.2, invFun := fun ρ ↦ (Fin.init ρ, ρ (Fin.last N)),
      left_inv := fun ⟨τ, s⟩ ↦ by simp, right_inv := fun ρ ↦ Fin.snoc_init_self ρ }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp only [e, Equiv.coe_fn_mk, Fin.sum_univ_two, Fin.snoc_last, Fin.init_snoc, zero_ne_one,
    ↓reduceIte, mul_zero, zero_add]
  split_ifs <;> simp

/-! ### Exact Last-Site Coproduct of `doubleB` -/

theorem laxMatrix_last_mulVec_tensorLastUp (η x s : ℂ) {N : ℕ} (a c : Fin 2)
    (ψ : SpinChainHilbert N) :
    laxMatrix η x s (N + 1) (Fin.last N) a c *ᵥ tensorLastUp ψ =
      rMatrix η (x - s) (a, 0) (c, 0) • tensorLastUp ψ +
        rMatrix η (x - s) (a, 1) (c, 0) • tensorLastDown ψ := by
  ext σ
  rw [← Fin.snoc_init_self σ]
  simp only [Matrix.mulVec, dotProduct, laxMatrix_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  let e : (Fin N → Fin 2) × Fin 2 ≃ (Fin (N + 1) → Fin 2) :=
    { toFun := fun p ↦ Fin.snoc p.1 p.2, invFun := fun ρ ↦ (Fin.init ρ, ρ (Fin.last N)),
      left_inv := fun ⟨τ, s⟩ ↦ by simp, right_inv := fun ρ ↦ Fin.snoc_init_self ρ }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp only [e, Equiv.coe_fn_mk, Fin.sum_univ_two, Fin.snoc_last, tensorLastUp_apply_zero,
    tensorLastUp_apply_one, mul_zero, add_zero]
  rw [Finset.sum_eq_single (Fin.init σ)]
  · have hcond : ∀ j : Fin (N + 1), j ≠ Fin.last N →
        Fin.snoc (α := fun _ ↦ Fin 2) (Fin.init σ) (σ (Fin.last N)) j =
          Fin.snoc (α := fun _ ↦ Fin 2) (Fin.init σ) 0 j := by
      intro j
      refine Fin.lastCases (fun h ↦ (h rfl).elim) (fun k _ ↦ ?_) j
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
    rw [ite_eq_left_iff.mpr fun h ↦ (h hcond).elim]
    rcases Fin.exists_fin_two.mp ⟨σ (Fin.last N), rfl⟩ with h | h <;>
      simp [h, rMatrix_def, tensorLastUp_apply_zero, tensorLastUp_apply_one,
        tensorLastDown_apply_zero, tensorLastDown_apply_one, mul_comm]
  · intro τ _ hτ
    have hneg : ¬∀ j : Fin (N + 1), j ≠ Fin.last N →
        Fin.snoc (α := fun _ ↦ Fin 2) (Fin.init σ) (σ (Fin.last N)) j =
          Fin.snoc (α := fun _ ↦ Fin 2) τ 0 j := by
      intro hall
      apply hτ
      ext k
      have hk := hall k.castSucc (Fin.castSucc_ne_last k)
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hk
      exact congrArg Fin.val hk.symm
    rw [ite_eq_right_iff.mpr fun h ↦ (hneg h).elim, zero_mul]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

theorem laxMatrix_last_mulVec_tensorLastDown (η x s : ℂ) {N : ℕ} (a c : Fin 2)
    (ψ : SpinChainHilbert N) :
    laxMatrix η x s (N + 1) (Fin.last N) a c *ᵥ tensorLastDown ψ =
      rMatrix η (x - s) (a, 0) (c, 1) • tensorLastUp ψ +
        rMatrix η (x - s) (a, 1) (c, 1) • tensorLastDown ψ := by
  ext σ
  rw [← Fin.snoc_init_self σ]
  simp only [Matrix.mulVec, dotProduct, laxMatrix_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  let e : (Fin N → Fin 2) × Fin 2 ≃ (Fin (N + 1) → Fin 2) :=
    { toFun := fun p ↦ Fin.snoc p.1 p.2, invFun := fun ρ ↦ (Fin.init ρ, ρ (Fin.last N)),
      left_inv := fun ⟨τ, s⟩ ↦ by simp, right_inv := fun ρ ↦ Fin.snoc_init_self ρ }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp only [e, Equiv.coe_fn_mk, Fin.sum_univ_two, Fin.snoc_last, tensorLastDown_apply_zero,
    tensorLastDown_apply_one, mul_zero, zero_add]
  rw [Finset.sum_eq_single (Fin.init σ)]
  · have hcond : ∀ j : Fin (N + 1), j ≠ Fin.last N →
        Fin.snoc (α := fun _ ↦ Fin 2) (Fin.init σ) (σ (Fin.last N)) j =
          Fin.snoc (α := fun _ ↦ Fin 2) (Fin.init σ) 1 j := by
      intro j
      refine Fin.lastCases (fun h ↦ (h rfl).elim) (fun k _ ↦ ?_) j
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
    rw [ite_eq_left_iff.mpr fun h ↦ (h hcond).elim]
    rcases Fin.exists_fin_two.mp ⟨σ (Fin.last N), rfl⟩ with h | h <;>
      simp [h, rMatrix_def, tensorLastUp_apply_zero, tensorLastUp_apply_one,
        tensorLastDown_apply_zero, tensorLastDown_apply_one, mul_comm]
  · intro τ _ hτ
    have hneg : ¬∀ j : Fin (N + 1), j ≠ Fin.last N →
        Fin.snoc (α := fun _ ↦ Fin 2) (Fin.init σ) (σ (Fin.last N)) j =
          Fin.snoc (α := fun _ ↦ Fin 2) τ 1 j := by
      intro hall
      apply hτ
      ext k
      have hk := hall k.castSucc (Fin.castSucc_ne_last k)
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hk
      exact congrArg Fin.val hk.symm
    rw [ite_eq_right_iff.mpr fun h ↦ (hneg h).elim, zero_mul]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

theorem singleRowMonodromy_snoc_entry (η x t_last : ℂ) {N : ℕ} (t : Fin N → ℂ) (a c : Fin 2) :
    singleRowMonodromy η x (Fin.snoc t t_last) a c =
      laxMatrix η x t_last (N + 1) (Fin.last N) a 0 * liftInitOp (singleRowMonodromy η x t 0 c) +
        laxMatrix η x t_last (N + 1) (Fin.last N) a 1 *
          liftInitOp (singleRowMonodromy η x t 1 c) := by
  have h := congrFun (congrFun (singleRowMonodromy_succ η x (Fin.snoc t t_last)) a) c
  simpa only [Matrix.mul_apply, Fin.sum_univ_two, liftInitOpMatrix_apply, Fin.snoc_last,
    Fin.init_snoc] using h

theorem monoA_snoc_tensorLastUp (η x t_last : ℂ) {N : ℕ} (t : Fin N → ℂ)
    (ψ : SpinChainHilbert N) :
    monoA η x (Fin.snoc t t_last) *ᵥ tensorLastUp ψ =
      b (x - t_last + η) • tensorLastUp (monoA η x t *ᵥ ψ) +
        b η • tensorLastDown (monoC η x t *ᵥ ψ) := by
  rw [monoA_def, singleRowMonodromy_snoc_entry, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, liftInitOp_mulVec_tensorLastUp, liftInitOp_mulVec_tensorLastUp,
    laxMatrix_last_mulVec_tensorLastUp, laxMatrix_last_mulVec_tensorLastUp]
  simp [rMatrix_def, ← monoA_def, ← monoC_def]

theorem monoA_snoc_tensorLastDown (η x t_last : ℂ) {N : ℕ} (t : Fin N → ℂ)
    (ψ : SpinChainHilbert N) :
    monoA η x (Fin.snoc t t_last) *ᵥ tensorLastDown ψ =
      b (x - t_last) • tensorLastDown (monoA η x t *ᵥ ψ) := by
  rw [monoA_def, singleRowMonodromy_snoc_entry, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, liftInitOp_mulVec_tensorLastDown, liftInitOp_mulVec_tensorLastDown,
    laxMatrix_last_mulVec_tensorLastDown, laxMatrix_last_mulVec_tensorLastDown]
  simp [rMatrix_def, ← monoA_def]

theorem monoB_snoc_tensorLastUp (η x t_last : ℂ) {N : ℕ} (t : Fin N → ℂ)
    (ψ : SpinChainHilbert N) :
    monoB η x (Fin.snoc t t_last) *ᵥ tensorLastUp ψ =
      b (x - t_last + η) • tensorLastUp (monoB η x t *ᵥ ψ) +
        b η • tensorLastDown (monoD η x t *ᵥ ψ) := by
  rw [monoB_def, singleRowMonodromy_snoc_entry, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, liftInitOp_mulVec_tensorLastUp, liftInitOp_mulVec_tensorLastUp,
    laxMatrix_last_mulVec_tensorLastUp, laxMatrix_last_mulVec_tensorLastUp]
  simp [rMatrix_def, ← monoB_def, ← monoD_def]

theorem monoB_snoc_tensorLastDown (η x t_last : ℂ) {N : ℕ} (t : Fin N → ℂ)
    (ψ : SpinChainHilbert N) :
    monoB η x (Fin.snoc t t_last) *ᵥ tensorLastDown ψ =
      b (x - t_last) • tensorLastDown (monoB η x t *ᵥ ψ) := by
  rw [monoB_def, singleRowMonodromy_snoc_entry, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, liftInitOp_mulVec_tensorLastDown, liftInitOp_mulVec_tensorLastDown,
    laxMatrix_last_mulVec_tensorLastDown, laxMatrix_last_mulVec_tensorLastDown]
  simp [rMatrix_def, ← monoB_def]

theorem monoC_snoc_tensorLastUp (η x t_last : ℂ) {N : ℕ} (t : Fin N → ℂ)
    (ψ : SpinChainHilbert N) :
    monoC η x (Fin.snoc t t_last) *ᵥ tensorLastUp ψ =
      b (x - t_last) • tensorLastUp (monoC η x t *ᵥ ψ) := by
  rw [monoC_def, singleRowMonodromy_snoc_entry, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, liftInitOp_mulVec_tensorLastUp, liftInitOp_mulVec_tensorLastUp,
    laxMatrix_last_mulVec_tensorLastUp, laxMatrix_last_mulVec_tensorLastUp]
  simp [rMatrix_def, ← monoC_def]

theorem monoC_snoc_tensorLastDown (η x t_last : ℂ) {N : ℕ} (t : Fin N → ℂ)
    (ψ : SpinChainHilbert N) :
    monoC η x (Fin.snoc t t_last) *ᵥ tensorLastDown ψ =
      b η • tensorLastUp (monoA η x t *ᵥ ψ) +
        b (x - t_last + η) • tensorLastDown (monoC η x t *ᵥ ψ) := by
  rw [monoC_def, singleRowMonodromy_snoc_entry, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, liftInitOp_mulVec_tensorLastDown, liftInitOp_mulVec_tensorLastDown,
    laxMatrix_last_mulVec_tensorLastDown, laxMatrix_last_mulVec_tensorLastDown]
  simp [rMatrix_def, ← monoA_def, ← monoC_def]

private lemma doubleB_expand_vec (η u ξ : ℂ) {N : ℕ} (t : Fin N → ℂ) (ψ : SpinChainHilbert N) :
    doubleB η u ξ t *ᵥ ψ =
      -b (u - η / 2 + ξ) • (monoA η u t *ᵥ (monoB η (-u) t *ᵥ ψ)) -
        b (u - η / 2 - ξ) • (monoB η u t *ᵥ (monoA η (-u) t *ᵥ ψ)) := by
  rw [doubleB_expand, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

private lemma doubleA_expand_vec (η u ξ : ℂ) {N : ℕ} (t : Fin N → ℂ) (ψ : SpinChainHilbert N) :
    doubleA η u ξ t *ᵥ ψ =
      b (u - η / 2 + ξ) • (monoA η u t *ᵥ (monoD η (-u) t *ᵥ ψ)) +
        b (u - η / 2 - ξ) • (monoB η u t *ᵥ (monoC η (-u) t *ᵥ ψ)) := by
  rw [doubleA_expand, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

private lemma doubleD_expand_vec (η u ξ : ℂ) {N : ℕ} (t : Fin N → ℂ) (ψ : SpinChainHilbert N) :
    doubleD η u ξ t *ᵥ ψ =
      -b (u - η / 2 + ξ) • (monoC η u t *ᵥ (monoB η (-u) t *ᵥ ψ)) -
        b (u - η / 2 - ξ) • (monoD η u t *ᵥ (monoA η (-u) t *ᵥ ψ)) := by
  rw [doubleD_expand, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

/-- Exact last-site coproduct of $\mathcal{B}(v)$ acting on $\psi \otimes e_+$. -/
theorem doubleB_snoc_tensorLastUp (η v ξ t_last : ℂ) {N : ℕ} (t : Fin N → ℂ)
    (ψ : SpinChainHilbert N) :
    doubleB η v ξ (Fin.snoc t t_last) *ᵥ tensorLastUp ψ =
      -(b (v - t_last + η) * b (v - η + t_last)) • tensorLastUp (doubleB η v ξ t *ᵥ ψ) -
        (b η * b (v - t_last)) • tensorLastDown (doubleA η v ξ t *ᵥ ψ) -
        (b η * b (v - η + t_last)) • tensorLastDown (doubleD η v ξ t *ᵥ ψ) := by
  have hneg2 : -v - t_last = -(v + t_last) := by ring
  have hneg1 : -(v + t_last) + η = -(v - η + t_last) := by ring
  rw [doubleB_expand_vec, monoB_snoc_tensorLastUp, monoA_snoc_tensorLastUp,
    Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    monoA_snoc_tensorLastUp, monoA_snoc_tensorLastDown,
    monoB_snoc_tensorLastUp, monoB_snoc_tensorLastDown,
    doubleB_expand_vec η v ξ t ψ, doubleA_expand_vec η v ξ t ψ, doubleD_expand_vec η v ξ t ψ]
  simp only [hneg2, hneg1, b_neg, tensorLastUp_sub, tensorLastUp_smul,
    tensorLastDown_add, tensorLastDown_sub, tensorLastDown_smul,
    smul_add, smul_sub, smul_smul]
  module

/-- Exact last-site coproduct of $\mathcal{B}(v)$ acting on $\psi \otimes e_-$. -/
theorem doubleB_snoc_tensorLastDown (η v ξ t_last : ℂ) {N : ℕ} (t : Fin N → ℂ)
    (ψ : SpinChainHilbert N) :
    doubleB η v ξ (Fin.snoc t t_last) *ᵥ tensorLastDown ψ =
      -(b (v - t_last) * b (v + t_last)) • tensorLastDown (doubleB η v ξ t *ᵥ ψ) := by
  have hneg1 : -v - t_last = -(v + t_last) := by ring
  rw [doubleB_expand_vec, monoB_snoc_tensorLastDown, monoA_snoc_tensorLastDown,
    Matrix.mulVec_smul, Matrix.mulVec_smul,
    monoA_snoc_tensorLastDown, monoB_snoc_tensorLastDown,
    doubleB_expand_vec η v ξ t ψ]
  simp only [hneg1, b_neg, tensorLastDown_sub, tensorLastDown_smul, smul_sub, smul_smul]
  module

/-- Action of the ordered product $\mathcal{B}(v_0)\cdots\mathcal{B}(v_{M-1})$ on an arbitrary
reference vector $\psi \in (\mathbb{C}^2)^{\otimes N}$. -/
@[expose] noncomputable def offShellBetheStatePrefix (η ξ : ℂ) {N : ℕ} (t : Fin N → ℂ) :
    {M : ℕ} → (Fin M → ℂ) → SpinChainHilbert N → SpinChainHilbert N
  | 0, _, ψ => ψ
  | _ + 1, v, ψ => doubleB η (v 0) ξ t *ᵥ offShellBetheStatePrefix η ξ t (Fin.tail v) ψ

@[simp]
theorem offShellBetheStatePrefix_zero (η ξ : ℂ) {N : ℕ} (t : Fin N → ℂ) (v : Fin 0 → ℂ)
    (ψ : SpinChainHilbert N) :
    offShellBetheStatePrefix η ξ t v ψ = ψ := rfl

theorem offShellBetheStatePrefix_succ (η ξ : ℂ) {N M : ℕ} (t : Fin N → ℂ)
    (v : Fin (M + 1) → ℂ) (ψ : SpinChainHilbert N) :
    offShellBetheStatePrefix η ξ t v ψ =
      doubleB η (v 0) ξ t *ᵥ offShellBetheStatePrefix η ξ t (Fin.tail v) ψ := rfl

theorem offShellBetheStatePrefix_omegaPlusVec (η ξ : ℂ) {N M : ℕ} (t : Fin N → ℂ)
    (v : Fin M → ℂ) :
    offShellBetheStatePrefix η ξ t v (omegaPlusVec N) = offShellBetheState η ξ t v := by
  induction M with
  | zero => rfl
  | succ M ih =>
    rw [offShellBetheStatePrefix_succ, offShellBetheState_succ, ih]

theorem offShellBetheStatePrefix_smul (η ξ : ℂ) {N M : ℕ} (t : Fin N → ℂ) (v : Fin M → ℂ)
    (c : ℂ) (ψ : SpinChainHilbert N) :
    offShellBetheStatePrefix η ξ t v (c • ψ) = c • offShellBetheStatePrefix η ξ t v ψ := by
  induction M with
  | zero => rfl
  | succ M ih =>
    rw [offShellBetheStatePrefix_succ, offShellBetheStatePrefix_succ, ih, Matrix.mulVec_smul]

theorem offShellBetheStatePrefix_add (η ξ : ℂ) {N M : ℕ} (t : Fin N → ℂ) (v : Fin M → ℂ)
    (ψ₁ ψ₂ : SpinChainHilbert N) :
    offShellBetheStatePrefix η ξ t v (ψ₁ + ψ₂) =
      offShellBetheStatePrefix η ξ t v ψ₁ + offShellBetheStatePrefix η ξ t v ψ₂ := by
  induction M with
  | zero => rfl
  | succ M ih =>
    rw [offShellBetheStatePrefix_succ, offShellBetheStatePrefix_succ,
      offShellBetheStatePrefix_succ, ih, Matrix.mulVec_add]

theorem offShellBetheStatePrefix_sub (η ξ : ℂ) {N M : ℕ} (t : Fin N → ℂ) (v : Fin M → ℂ)
    (ψ₁ ψ₂ : SpinChainHilbert N) :
    offShellBetheStatePrefix η ξ t v (ψ₁ - ψ₂) =
      offShellBetheStatePrefix η ξ t v ψ₁ - offShellBetheStatePrefix η ξ t v ψ₂ := by
  induction M with
  | zero => rfl
  | succ M ih =>
    rw [offShellBetheStatePrefix_succ, offShellBetheStatePrefix_succ,
      offShellBetheStatePrefix_succ, ih, Matrix.mulVec_sub]

theorem offShellBetheStatePrefix_sum {ι : Type*} (s : Finset ι) (η ξ : ℂ) {N M : ℕ}
    (t : Fin N → ℂ) (v : Fin M → ℂ) (f : ι → SpinChainHilbert N) :
    offShellBetheStatePrefix η ξ t v (∑ i ∈ s, f i) =
      ∑ i ∈ s, offShellBetheStatePrefix η ξ t v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    induction M with
    | zero => rfl
    | succ M ih =>
      rw [offShellBetheStatePrefix_succ, ih, Matrix.mulVec_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, offShellBetheStatePrefix_add, ih]

theorem offShellBetheStatePrefix_snoc (η ξ : ℂ) {N M : ℕ} (t : Fin N → ℂ) (v : Fin M → ℂ)
    (u : ℂ) (ψ : SpinChainHilbert N) :
    offShellBetheStatePrefix η ξ t (Fin.snoc v u) ψ =
      offShellBetheStatePrefix η ξ t v (doubleB η u ξ t *ᵥ ψ) := by
  induction M with
  | zero =>
    have h0 : Fin.snoc (α := fun _ ↦ ℂ) v u 0 = u := Fin.snoc_last (α := fun _ ↦ ℂ) u v
    rw [offShellBetheStatePrefix_succ, offShellBetheStatePrefix_zero,
      offShellBetheStatePrefix_zero, h0]
  | succ M ih =>
    have h0 : Fin.snoc (α := fun _ ↦ ℂ) v u 0 = v 0 :=
      Fin.snoc_castSucc (α := fun _ ↦ ℂ) u v (0 : Fin (M + 1))
    have htail : Fin.tail (Fin.snoc (α := fun _ ↦ ℂ) v u) = Fin.snoc (Fin.tail v) u := by
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · have h1 : (Fin.last M).succ = Fin.last (M + 1) := rfl
        simp only [Fin.tail, h1, Fin.snoc_last]
      · have h2 : (j.castSucc).succ = (j.succ).castSucc := rfl
        simp only [Fin.tail, h2, Fin.snoc_castSucc]
    conv_lhs => rw [offShellBetheStatePrefix_succ, h0, htail, ih]
    conv_rhs => rw [offShellBetheStatePrefix_succ]

theorem offShellBetheState_snoc (η ξ : ℂ) {N M : ℕ} (t : Fin N → ℂ) (v : Fin M → ℂ) (u : ℂ) :
    offShellBetheState η ξ t (Fin.snoc v u) =
      offShellBetheStatePrefix η ξ t v (doubleB η u ξ t *ᵥ omegaPlusVec N) := by
  rw [← offShellBetheStatePrefix_omegaPlusVec, offShellBetheStatePrefix_snoc]

theorem offShellBetheStatePrefix_append (η ξ : ℂ) {N M K : ℕ} (t : Fin N → ℂ)
    (v : Fin M → ℂ) (w : Fin K → ℂ) (ψ : SpinChainHilbert N) :
    offShellBetheStatePrefix η ξ t (Fin.append v w) ψ =
      offShellBetheStatePrefix η ξ t v (offShellBetheStatePrefix η ξ t w ψ) := by
  induction K generalizing ψ with
  | zero =>
    have happ : Fin.append v w = v := by
      ext i
      have hi : i = Fin.castAdd 0 i := Fin.ext rfl
      conv_lhs => rw [hi]
      rw [Fin.append_left]
    rw [happ, offShellBetheStatePrefix_zero]
  | succ K ih =>
    have hw : w = Fin.snoc (Fin.init w) (w (Fin.last K)) := (Fin.snoc_init_self w).symm
    have happ : Fin.append v w =
        Fin.snoc (Fin.append v (Fin.init w)) (w (Fin.last K)) := by
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · have hlast : Fin.natAdd M (Fin.last K) = Fin.last (M.add K) := Fin.ext rfl
        rw [Fin.snoc_last, ← hlast, Fin.append_right]
      · rw [Fin.snoc_castSucc]
        refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) j
        · have hca : (Fin.castAdd K a).castSucc = Fin.castAdd (K + 1) a := Fin.ext rfl
          rw [hca, Fin.append_left, Fin.append_left]
        · have hna : (Fin.natAdd M b).castSucc = Fin.natAdd M b.castSucc := Fin.ext rfl
          rw [hna, Fin.append_right, Fin.append_right, Fin.init]
    have hrhs : offShellBetheStatePrefix η ξ t w ψ =
        offShellBetheStatePrefix η ξ t (Fin.init w) (doubleB η (w (Fin.last K)) ξ t *ᵥ ψ) := by
      conv_lhs => rw [hw]
      rw [offShellBetheStatePrefix_snoc]
    rw [happ, offShellBetheStatePrefix_snoc,
      ih (Fin.init w) (doubleB η (w (Fin.last K)) ξ t *ᵥ ψ), ← hrhs]

theorem offShellBetheState_append (η ξ : ℂ) {N M K : ℕ} (t : Fin N → ℂ)
    (v : Fin M → ℂ) (w : Fin K → ℂ) :
    offShellBetheState η ξ t (Fin.append v w) =
      offShellBetheStatePrefix η ξ t v (offShellBetheState η ξ t w) := by
  rw [← offShellBetheStatePrefix_omegaPlusVec, offShellBetheStatePrefix_append,
    offShellBetheStatePrefix_omegaPlusVec]

/-! ### Exact $t_{N+1}$-Isolation and Spin-1/2 Single-Flip Expansion on `offShellBetheState` -/

/-- Zero-flip scalar amplitude `-(b (u - t_last + η) * b (u - η + t_last))` preserving
$e_+$ at the last site under $\mathcal{B}(u)$. -/
@[expose] noncomputable def lastSiteUpCoeff (η t_last u : ℂ) : ℂ :=
  -(b (u - t_last + η) * b (u - η + t_last))

theorem lastSiteUpCoeff_def (η t_last u : ℂ) :
    lastSiteUpCoeff η t_last u = -(b (u - t_last + η) * b (u - η + t_last)) := rfl

/-- Zero-flip propagation scalar `-(b (u - t_last) * b (u + t_last))` preserving $e_-$ at
the last site under $\mathcal{B}(u)$. -/
@[expose] noncomputable def lastSiteDownCoeff (t_last u : ℂ) : ℂ :=
  -(b (u - t_last) * b (u + t_last))

theorem lastSiteDownCoeff_def (t_last u : ℂ) :
    lastSiteDownCoeff t_last u = -(b (u - t_last) * b (u + t_last)) := rfl

/-- Single-flip $N$-site operator created when $\mathcal{B}(u)$ flips the last spin from $e_+$
to $e_-$, isolating all $t_{N+1}$ dependence in the two scalar coefficients. -/
@[expose] noncomputable def lastSiteFlipOp (η t_last u ξ : ℂ) {N : ℕ}
    (t : Fin N → ℂ) : QuantumOp N :=
  (-(b η * b (u - t_last))) • doubleA η u ξ t -
    (b η * b (u - η + t_last)) • doubleD η u ξ t

theorem lastSiteFlipOp_def (η t_last u ξ : ℂ) {N : ℕ} (t : Fin N → ℂ) :
    lastSiteFlipOp η t_last u ξ t =
      (-(b η * b (u - t_last))) • doubleA η u ξ t -
        (b η * b (u - η + t_last)) • doubleD η u ξ t := rfl

theorem doubleB_snoc_tensorLastUp_eq (η v ξ t_last : ℂ) {N : ℕ} (t : Fin N → ℂ)
    (ψ : SpinChainHilbert N) :
    doubleB η v ξ (Fin.snoc t t_last) *ᵥ tensorLastUp ψ =
      lastSiteUpCoeff η t_last v • tensorLastUp (doubleB η v ξ t *ᵥ ψ) +
        tensorLastDown (lastSiteFlipOp η t_last v ξ t *ᵥ ψ) := by
  rw [doubleB_snoc_tensorLastUp, lastSiteUpCoeff_def, lastSiteFlipOp_def,
    Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    tensorLastDown_sub, tensorLastDown_smul, tensorLastDown_smul]
  module

theorem doubleB_snoc_tensorLastDown_eq (η v ξ t_last : ℂ) {N : ℕ} (t : Fin N → ℂ)
    (ψ : SpinChainHilbert N) :
    doubleB η v ξ (Fin.snoc t t_last) *ᵥ tensorLastDown ψ =
      lastSiteDownCoeff t_last v • tensorLastDown (doubleB η v ξ t *ᵥ ψ) :=
  doubleB_snoc_tensorLastDown η v ξ t_last t ψ

/-- Single-flip $N$-site component generated at step $j \in \mathrm{Fin}\,M$ when expanding
$\mathcal{B}(v_0)\cdots\mathcal{B}(v_{M-1})(\Omega_+ \otimes e_+)$, where all earlier operators
preserve $e_-$ at site $N + 1$ by spin-$\frac{1}{2}$ nilpotency. -/
@[expose] noncomputable def offShellBetheSingleFlip (η t_last ξ : ℂ) {N : ℕ}
    (t : Fin N → ℂ) : {M : ℕ} → (Fin M → ℂ) → Fin M → SpinChainHilbert N
  | 0, _, j => Fin.elim0 j
  | M + 1, v, j =>
      Fin.cases
        ((∏ k : Fin M, lastSiteUpCoeff η t_last (Fin.tail v k)) •
          (lastSiteFlipOp η t_last (v 0) ξ t *ᵥ offShellBetheState η ξ t (Fin.tail v)))
        (fun k ↦ lastSiteDownCoeff t_last (v 0) •
          (doubleB η (v 0) ξ t *ᵥ offShellBetheSingleFlip η t_last ξ t (Fin.tail v) k))
        j

@[simp]
theorem offShellBetheSingleFlip_zero_idx (η t_last ξ : ℂ) {N M : ℕ}
    (t : Fin N → ℂ) (v : Fin (M + 1) → ℂ) :
    offShellBetheSingleFlip η t_last ξ t v 0 =
      (∏ k : Fin M, lastSiteUpCoeff η t_last (Fin.tail v k)) •
        (lastSiteFlipOp η t_last (v 0) ξ t *ᵥ offShellBetheState η ξ t (Fin.tail v)) := rfl

@[simp]
theorem offShellBetheSingleFlip_succ_idx (η t_last ξ : ℂ) {N M : ℕ}
    (t : Fin N → ℂ) (v : Fin (M + 1) → ℂ) (k : Fin M) :
    offShellBetheSingleFlip η t_last ξ t v k.succ =
      lastSiteDownCoeff t_last (v 0) •
        (doubleB η (v 0) ξ t *ᵥ offShellBetheSingleFlip η t_last ξ t (Fin.tail v) k) := rfl

/-- **Exact $t_{N+1}$-Isolation and Spin-$\frac{1}{2}$ Truncation on `offShellBetheState`
(`ReflectingBC12.tex:349-362`)**:
Expanding `offShellBetheState η ξ (Fin.snoc t t_last) v` via the last-site coproduct isolates all
$t_{N+1}$ dependence into one zero-flip term on $\psi \otimes e_+$ and $M$ single-flip terms on
$\psi \otimes e_-$ (all higher flip counts vanish identically because
`doubleB_snoc_tensorLastDown` preserves $e_-$ at the last site). -/
theorem offShellBetheState_snoc_lastSiteExpansion (η ξ t_last : ℂ) {N M : ℕ}
    (t : Fin N → ℂ) (v : Fin M → ℂ) :
    offShellBetheState η ξ (Fin.snoc t t_last) v =
      (∏ j : Fin M, lastSiteUpCoeff η t_last (v j)) •
          tensorLastUp (offShellBetheState η ξ t v) +
        ∑ j : Fin M, tensorLastDown (offShellBetheSingleFlip η t_last ξ t v j) := by
  induction M with
  | zero =>
    simp [offShellBetheState_zero, tensorLastUp_omegaPlusVec]
  | succ M ih =>
    have hmul_sum : ∀ (s : Finset (Fin M)) (f : Fin M → SpinChainHilbert (N + 1)),
        doubleB η (v 0) ξ (Fin.snoc t t_last) *ᵥ ∑ k ∈ s, f k =
          ∑ k ∈ s, doubleB η (v 0) ξ (Fin.snoc t t_last) *ᵥ f k := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ihs => simp [Finset.sum_insert ha, Matrix.mulVec_add, ihs]
    rw [offShellBetheState_succ, ih (Fin.tail v), Matrix.mulVec_add, Matrix.mulVec_smul,
      doubleB_snoc_tensorLastUp_eq, hmul_sum]
    have hdown : (∑ k : Fin M,
        doubleB η (v 0) ξ (Fin.snoc t t_last) *ᵥ
          tensorLastDown (offShellBetheSingleFlip η t_last ξ t (Fin.tail v) k)) =
        ∑ k : Fin M, tensorLastDown (offShellBetheSingleFlip η t_last ξ t v k.succ) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [doubleB_snoc_tensorLastDown_eq, offShellBetheSingleFlip_succ_idx, tensorLastDown_smul]
    have hprod : lastSiteUpCoeff η t_last (v 0) *
          ∏ k : Fin M, lastSiteUpCoeff η t_last (Fin.tail v k) =
        ∏ j : Fin (M + 1), lastSiteUpCoeff η t_last (v j) := by
      rw [Fin.prod_univ_succ]; rfl
    rw [hdown, smul_add, smul_smul, mul_comm (∏ k : Fin M, lastSiteUpCoeff η t_last (Fin.tail v k)),
      hprod, ← offShellBetheState_succ, ← tensorLastDown_smul,
      ← offShellBetheSingleFlip_zero_idx, Fin.sum_univ_succ]
    abel

/-! ### Magnon-Number Conservation -/

private lemma magnonCount_eq_erase_add {N : ℕ} (σ : Fin N → Fin 2) (i : Fin N) :
    magnonCount σ =
      (σ i).1 + ((Finset.univ.erase i).filter (fun j : Fin N ↦ σ j = 1)).card := by
  rw [magnonCount_def]
  conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ i), Finset.filter_insert]
  have hnot : i ∉ (Finset.univ.erase i).filter (fun j : Fin N ↦ σ j = 1) := by
    simp [Finset.mem_filter]
  rcases Fin.exists_fin_two.mp ⟨σ i, rfl⟩ with h0 | h1
  · have h01 : (0 : Fin 2) ≠ 1 := by decide
    simp [h0, h01]
  · simp [h1, Finset.card_insert_of_notMem hnot, add_comm]

/-- Spin-conservation law of the six-vertex $R$-matrix: every nonzero entry satisfies
$a_1 + a_2 = c_1 + c_2$. -/
theorem rMatrix_magnon_conservation (η x : ℂ) {p q : Fin 2 × Fin 2}
    (h : rMatrix η x p q ≠ 0) :
    p.1.1 + p.2.1 = q.1.1 + q.2.1 := by
  rcases p with ⟨a1, a2⟩
  rcases q with ⟨c1, c2⟩
  fin_cases a1 <;> fin_cases a2 <;> fin_cases c1 <;> fin_cases c2 <;>
    simp [rMatrix_def] at h ⊢

/-- Spin-conservation law for the single-site Lax matrix at site $i$. -/
theorem laxMatrix_magnon_conservation (η x s : ℂ) (N : ℕ) (i : Fin N) (a c : Fin 2)
    {τ σ : Fin N → Fin 2} (h : laxMatrix η x s N i a c τ σ ≠ 0) :
    magnonCount τ + a.1 = magnonCount σ + c.1 := by
  simp only [laxMatrix_apply, ne_eq, ite_eq_right_iff, Classical.not_imp] at h
  rcases h with ⟨hall, hr⟩
  have hc := rMatrix_magnon_conservation η (x - s) hr
  dsimp only at hc
  have hf : (Finset.univ.erase i).filter (fun j : Fin N ↦ τ j = 1) =
      (Finset.univ.erase i).filter (fun j : Fin N ↦ σ j = 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_erase]
    exact and_congr_right fun hj ↦ by rw [hall j hj.1]
  rw [magnonCount_eq_erase_add τ i, magnonCount_eq_erase_add σ i, hf]
  omega

/-- Spin-conservation law for the single-row monodromy matrix $T(x, \vec{t})$: every nonzero entry
$T_{a,c}(x)_{\tau,\sigma} \neq 0$ preserves total spin
`magnonCount τ + a.1 = magnonCount σ + c.1`. -/
theorem singleRowMonodromy_magnon_conservation (η x : ℂ) :
    {N : ℕ} → (t : Fin N → ℂ) → ∀ (a c : Fin 2) (τ σ : Fin N → Fin 2),
      singleRowMonodromy η x t a c τ σ ≠ 0 → magnonCount τ + a.1 = magnonCount σ + c.1
  | 0, _, a, c, τ, σ, h => by
    have hτ : τ = σ := Subsingleton.elim τ σ
    have hac : a = c := by
      by_contra hne
      simp [singleRowMonodromy_zero, hne] at h
    subst hτ; subst hac; rfl
  | N + 1, t, a, c, τ, σ, h => by
    rw [singleRowMonodromy_succ_entry, Matrix.add_apply] at h
    have hbranch : ∃ k : Fin 2,
        (laxMatrix η x (t (Fin.last N)) (N + 1) (Fin.last N) a k *
          liftInitOp (singleRowMonodromy η x (Fin.init t) k c)) τ σ ≠ 0 := by
      by_contra hnone
      push Not at hnone
      exact h (by rw [hnone 0, hnone 1, zero_add])
    obtain ⟨k, hk⟩ := hbranch
    rw [Matrix.mul_apply] at hk
    obtain ⟨μ, _, hμ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
    have hlax := laxMatrix_magnon_conservation η x (t (Fin.last N)) (N + 1) (Fin.last N) a k
      (left_ne_zero_of_mul hμ)
    have hlift : liftInitOp (singleRowMonodromy η x (Fin.init t) k c) μ σ ≠ 0 :=
      right_ne_zero_of_mul hμ
    simp only [liftInitOp_apply, ne_eq, ite_eq_right_iff, Classical.not_imp] at hlift
    rcases hlift with ⟨hlast, hlift⟩
    have hih := singleRowMonodromy_magnon_conservation η x (Fin.init t) k c
      (Fin.init μ) (Fin.init σ) hlift
    have hμm : magnonCount μ = magnonCount (Fin.init μ) + (μ (Fin.last N)).1 := by
      conv_lhs => rw [← Fin.snoc_init_self μ, magnonCount_snoc_eq_add]
    have hσm : magnonCount σ = magnonCount (Fin.init σ) + (σ (Fin.last N)).1 := by
      conv_lhs => rw [← Fin.snoc_init_self σ, magnonCount_snoc_eq_add]
    omega

theorem monoA_support_magnonCount (η x : ℂ) {N : ℕ} (t : Fin N → ℂ) {τ σ : Fin N → Fin 2}
    (h : monoA η x t τ σ ≠ 0) : magnonCount τ = magnonCount σ := by
  rw [monoA_def] at h
  have := singleRowMonodromy_magnon_conservation η x t 0 0 τ σ h
  omega

theorem monoB_support_magnonCount (η x : ℂ) {N : ℕ} (t : Fin N → ℂ) {τ σ : Fin N → Fin 2}
    (h : monoB η x t τ σ ≠ 0) : magnonCount τ = magnonCount σ + 1 := by
  rw [monoB_def] at h
  have := singleRowMonodromy_magnon_conservation η x t 0 1 τ σ h
  omega

theorem monoC_support_magnonCount (η x : ℂ) {N : ℕ} (t : Fin N → ℂ) {τ σ : Fin N → Fin 2}
    (h : monoC η x t τ σ ≠ 0) : magnonCount τ + 1 = magnonCount σ := by
  rw [monoC_def] at h
  have := singleRowMonodromy_magnon_conservation η x t 1 0 τ σ h
  omega

theorem monoD_support_magnonCount (η x : ℂ) {N : ℕ} (t : Fin N → ℂ) {τ σ : Fin N → Fin 2}
    (h : monoD η x t τ σ ≠ 0) : magnonCount τ = magnonCount σ := by
  rw [monoD_def] at h
  have := singleRowMonodromy_magnon_conservation η x t 1 1 τ σ h
  omega

theorem doubleA_support_magnonCount (η u ξ : ℂ) {N : ℕ} (t : Fin N → ℂ) {τ σ : Fin N → Fin 2}
    (h : doubleA η u ξ t τ σ ≠ 0) : magnonCount τ = magnonCount σ := by
  rw [doubleA_expand, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply] at h
  rcases ne_or_eq (b (u - η / 2 + ξ) • (monoA η u t * monoD η (-u) t) τ σ) 0 with h1 | h1
  · obtain ⟨μ, _, hμ⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h1)
    exact (monoA_support_magnonCount η u t (left_ne_zero_of_mul hμ)).trans
      (monoD_support_magnonCount η (-u) t (right_ne_zero_of_mul hμ))
  · rw [h1, zero_add] at h
    obtain ⟨μ, _, hμ⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
    have hB := monoB_support_magnonCount η u t (left_ne_zero_of_mul hμ)
    have hC := monoC_support_magnonCount η (-u) t (right_ne_zero_of_mul hμ)
    omega

theorem doubleB_support_magnonCount (η u ξ : ℂ) {N : ℕ} (t : Fin N → ℂ) {τ σ : Fin N → Fin 2}
    (h : doubleB η u ξ t τ σ ≠ 0) : magnonCount τ = magnonCount σ + 1 := by
  rw [doubleB_expand, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply] at h
  rcases ne_or_eq ((-b (u - η / 2 + ξ)) • (monoA η u t * monoB η (-u) t) τ σ) 0 with h1 | h1
  · obtain ⟨μ, _, hμ⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h1)
    rw [monoA_support_magnonCount η u t (left_ne_zero_of_mul hμ)]
    exact monoB_support_magnonCount η (-u) t (right_ne_zero_of_mul hμ)
  · rw [h1, zero_sub, neg_ne_zero] at h
    obtain ⟨μ, _, hμ⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
    rw [monoB_support_magnonCount η u t (left_ne_zero_of_mul hμ),
      monoA_support_magnonCount η (-u) t (right_ne_zero_of_mul hμ)]

theorem doubleC_support_magnonCount (η u ξ : ℂ) {N : ℕ} (t : Fin N → ℂ) {τ σ : Fin N → Fin 2}
    (h : doubleC η u ξ t τ σ ≠ 0) : magnonCount τ + 1 = magnonCount σ := by
  rw [doubleC_expand, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply] at h
  rcases ne_or_eq (b (u - η / 2 + ξ) • (monoC η u t * monoD η (-u) t) τ σ) 0 with h1 | h1
  · obtain ⟨μ, _, hμ⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h1)
    rw [monoC_support_magnonCount η u t (left_ne_zero_of_mul hμ)]
    exact monoD_support_magnonCount η (-u) t (right_ne_zero_of_mul hμ)
  · rw [h1, zero_add] at h
    obtain ⟨μ, _, hμ⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
    rw [monoD_support_magnonCount η u t (left_ne_zero_of_mul hμ)]
    exact monoC_support_magnonCount η (-u) t (right_ne_zero_of_mul hμ)

theorem doubleD_support_magnonCount (η u ξ : ℂ) {N : ℕ} (t : Fin N → ℂ) {τ σ : Fin N → Fin 2}
    (h : doubleD η u ξ t τ σ ≠ 0) : magnonCount τ = magnonCount σ := by
  rw [doubleD_expand, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply] at h
  rcases ne_or_eq ((-b (u - η / 2 + ξ)) • (monoC η u t * monoB η (-u) t) τ σ) 0 with h1 | h1
  · obtain ⟨μ, _, hμ⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h1)
    have hC := monoC_support_magnonCount η u t (left_ne_zero_of_mul hμ)
    have hB := monoB_support_magnonCount η (-u) t (right_ne_zero_of_mul hμ)
    omega
  · rw [h1, zero_sub, neg_ne_zero] at h
    obtain ⟨μ, _, hμ⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
    exact (monoD_support_magnonCount η u t (left_ne_zero_of_mul hμ)).trans
      (monoA_support_magnonCount η (-u) t (right_ne_zero_of_mul hμ))

theorem offShellBetheStatePrefix_support_magnonCount (η ξ : ℂ) {N M K : ℕ} (t : Fin N → ℂ)
    (v : Fin M → ℂ) (ψ : SpinChainHilbert N)
    (hψ : ∀ σ : Fin N → Fin 2, ψ σ ≠ 0 → magnonCount σ = K) :
    ∀ τ : Fin N → Fin 2, offShellBetheStatePrefix η ξ t v ψ τ ≠ 0 → magnonCount τ = K + M := by
  induction M with
  | zero =>
    intro τ hτ
    rw [offShellBetheStatePrefix_zero] at hτ
    simpa using hψ τ hτ
  | succ M ih =>
    intro τ hτ
    rw [offShellBetheStatePrefix_succ, Matrix.mulVec, dotProduct] at hτ
    obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hτ
    have hB := doubleB_support_magnonCount η (v 0) ξ t (left_ne_zero_of_mul hσ)
    have hrest := ih (Fin.tail v) σ (right_ne_zero_of_mul hσ)
    omega

/-- Every off-shell Bethe state `offShellBetheState η ξ t v` with $M$ rapidities is supported
strictly on spin configurations with `magnonCount τ = M`. -/
theorem offShellBetheState_support_magnonCount (η ξ : ℂ) {N M : ℕ} (t : Fin N → ℂ)
    (v : Fin M → ℂ) {τ : Fin N → Fin 2} (hτ : offShellBetheState η ξ t v τ ≠ 0) :
    magnonCount τ = M := by
  rw [← offShellBetheStatePrefix_omegaPlusVec] at hτ
  have h0 : ∀ σ : Fin N → Fin 2, omegaPlusVec N σ ≠ 0 → magnonCount σ = 0 := by
    intro σ hσ
    rw [omegaPlusVec_def, spinBasisVec_apply] at hσ
    split_ifs at hσ with heq
    · subst heq; exact magnonCount_zero N
    · exact absurd rfl hσ
  simpa using offShellBetheStatePrefix_support_magnonCount η ξ t v (omegaPlusVec N) h0 τ hτ

end Papers.arxiv_1709_07416
