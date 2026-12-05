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

public import Papers.arxiv_1709_07416.BetheAsymptotics
public import Papers.arxiv_1709_07416.VectorAsymptotics

/-!
# Magnon Sectors, Lower-Triangular 1-Magnon Basis, and Multiple-Divergence Linear Dependence

Formalizes the magnon-number grading, Pascal direct-sum decomposition, lower-triangular $1$-magnon
creation basis, Lemma 4.2, and Lemma 4.3 (`ReflectingBC12.tex`, Section 4.4,
lines 424–531) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1709_07416.magnonSector`, `Papers.arxiv_1709_07416.finrank_magnonSector`,
  `Papers.arxiv_1709_07416.zeroDivSector_sup_singleDivSector`,
  `Papers.arxiv_1709_07416.iSup_magnonSector_eq_top`: Exact magnon-number grading of
  `SpinChainHilbert N` with dimension $\binom{N}{M}$ and Pascal splitting.
- `Papers.arxiv_1709_07416.oneMagnonBetheVec`,
  `Papers.arxiv_1709_07416.linearIndependent_oneMagnonBetheVec`,
  `Papers.arxiv_1709_07416.span_oneMagnonBetheVec_eq_magnonSector_one`: Lower-triangular
  creation-operator basis $\{\mathcal{B}(t_k - \eta)\Omega_+\}_{k \in \mathrm{Fin}\,N}$ of
  `magnonSector N 1`.
- `Papers.arxiv_1709_07416.two_div_lin_dep`,
  `Papers.arxiv_1709_07416.two_div_lin_dep_tendsto`,
  `Papers.arxiv_1709_07416.more_div_lin_dep`,
  `Papers.arxiv_1709_07416.more_div_lin_dep_tendsto`: Exact algebraic and asymptotic
  reductions of $2$-divergence and $(d + 1)$-divergence ($d \ge 1$) Bethe vectors onto
  single-divergence states.

## Source correspondence

- `ReflectingBC12.tex` Section 4.4 (Lemmas 4.2 and 4.3, lines 424–531).
-/

public section

namespace Papers.arxiv_1709_07416

open Matrix Finset Filter Topology
open scoped Papers.arxiv_1709_07416

/-! ### Magnon-Number Sectors and Pascal Dimension Decomposition -/

/-- The $M$-magnon sector $\mathcal{H}_{N,M} \subset (\mathbb{C}^2)^{\otimes N}$, spanned by
computational basis states `spinBasisVec σ` with `magnonCount σ = M` ($M$ sites in state
$e_- = 1$ and $N - M$ sites in pseudovacuum state $e_+ = 0$). -/
@[expose] noncomputable def magnonSector (N M : ℕ) : Submodule ℂ (SpinChainHilbert N) :=
  Submodule.span ℂ
    ((Finset.univ.filter (fun σ : Fin N → Fin 2 ↦ magnonCount σ = M)).image spinBasisVec)

/-- Characterization of `magnonSector N M` by vanishing on spin configurations with
`magnonCount σ ≠ M`. -/
theorem mem_magnonSector_iff {N M : ℕ} (v : SpinChainHilbert N) :
    v ∈ magnonSector N M ↔ ∀ σ : Fin N → Fin 2, magnonCount σ ≠ M → v σ = 0 := by
  constructor
  · intro hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      rcases Finset.mem_image.mp hx with ⟨τ, hτ, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
      intro σ hne
      have hne' : σ ≠ τ := fun heq ↦ hne (heq ▸ hτ)
      simp [spinBasisVec_apply, hne']
    | zero => intro _ _; rfl
    | add x y _ _ hx hy => intro σ hne; simp [hx σ hne, hy σ hne]
    | smul c x _ hx => intro σ hne; simp [hx σ hne]
  · intro hv
    have hdecomp : v =
        ∑ σ ∈ Finset.univ.filter (fun σ : Fin N → Fin 2 ↦ magnonCount σ = M),
          v σ • spinBasisVec σ := by
      ext τ
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hτ : magnonCount τ = M
      · rw [Finset.sum_eq_single τ]
        · simp [spinBasisVec_apply]
        · intro σ _ hne
          simp [spinBasisVec_apply, hne.symm]
        · intro hnot
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ τ, hτ⟩) hnot
      · rw [hv τ hτ, Finset.sum_eq_zero]
        intro σ hσ
        have hcount : magnonCount σ = M := (Finset.mem_filter.mp hσ).2
        have hne : τ ≠ σ := fun heq ↦ hτ (heq ▸ hcount)
        simp [spinBasisVec_apply, hne]
    rw [hdecomp]
    refine Submodule.sum_mem _ fun σ hσ ↦ Submodule.smul_mem _ _ ?_
    apply Submodule.subset_span
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨σ, hσ, rfl⟩)

/-- Closedness of `magnonSector N M` under limits along `reAtTop`. -/
theorem magnonSector_closed_of_tendsto {N M : ℕ} {f : ℂ → SpinChainHilbert N}
    {L : SpinChainHilbert N} (hf : Filter.Tendsto f reAtTop (nhds L))
    (hmem : ∀ᶠ x in reAtTop, f x ∈ magnonSector N M) :
    L ∈ magnonSector N M := by
  rw [mem_magnonSector_iff]
  intro σ hne
  have h0 : ∀ᶠ x in reAtTop, f x σ = 0 :=
    hmem.mono fun x hx ↦ (mem_magnonSector_iff (f x)).mp hx σ hne
  have hlim0 : Filter.Tendsto (fun x ↦ f x σ) reAtTop (nhds 0) :=
    tendsto_const_nhds.congr' (h0.mono fun _ hx ↦ hx.symm)
  exact tendsto_nhds_unique ((tendsto_pi_nhds.mp hf) σ) hlim0

/-- Bijection between spin configurations $\sigma : \mathrm{Fin}\,N \to \mathrm{Fin}\,2$ with
`magnonCount σ = M` and $M$-element subsets of $\mathrm{Fin}\,N$. -/
theorem card_magnonConfigs (N M : ℕ) :
    (Finset.univ.filter (fun σ : Fin N → Fin 2 ↦ magnonCount σ = M)).card = Nat.choose N M := by
  have hpow : (Finset.powersetCard M (Finset.univ : Finset (Fin N))).card = Nat.choose N M := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hpow]
  refine Finset.card_bij (fun σ _ ↦ Finset.univ.filter (fun i : Fin N ↦ σ i = 1)) ?_ ?_ ?_
  · intro σ hσ
    have hcount : magnonCount σ = M := (Finset.mem_filter.mp hσ).2
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcount⟩
  · intro σ₁ _ σ₂ _ heq
    ext i
    have hm : i ∈ Finset.univ.filter (fun j : Fin N ↦ σ₁ j = 1) ↔
        i ∈ Finset.univ.filter (fun j : Fin N ↦ σ₂ j = 1) := by rw [heq]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    rcases Fin.exists_fin_two.mp ⟨σ₁ i, rfl⟩ with h1 | h1 <;>
      rcases Fin.exists_fin_two.mp ⟨σ₂ i, rfl⟩ with h2 | h2 <;>
      simp_all
  · intro S hS
    rw [Finset.mem_powersetCard] at hS
    refine ⟨fun i ↦ if i ∈ S then 1 else 0, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [magnonCount_def]
      have hf :
          Finset.univ.filter (fun i : Fin N ↦ (if i ∈ S then (1 : Fin 2) else 0) = 1) = S := by
        ext i; simp
      rw [hf, hS.2]
    · ext i; simp

/-- Dimension of the $M$-magnon sector of an $N$-site chain is $\binom{N}{M}$. -/
theorem finrank_magnonSector (N M : ℕ) :
    Module.finrank ℂ (magnonSector N M) = Nat.choose N M := by
  let S : Finset (Fin N → Fin 2) :=
    Finset.univ.filter (fun σ : Fin N → Fin 2 ↦ magnonCount σ = M)
  have hli : LinearIndependent ℂ (fun σ : S ↦ spinBasisVec σ.1) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg σ
    have h := congr_fun hg σ.1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
    rw [Finset.sum_eq_single σ] at h
    · simpa [spinBasisVec_apply] using h
    · intro τ _ hne
      have hne' : σ.1 ≠ τ.1 := fun heq ↦ hne (Subtype.ext heq.symm)
      simp [spinBasisVec_apply, hne']
    · intro hmem
      exact absurd (Finset.mem_univ σ) hmem
  have hspan : Submodule.span ℂ (Set.range (fun σ : S ↦ spinBasisVec σ.1)) = magnonSector N M := by
    rw [magnonSector]
    congr 1
    ext v
    simp [S]
  rw [← hspan, finrank_span_eq_card hli, Fintype.card_coe]
  exact card_magnonConfigs N M

/-- Pascal recurrence $\binom{N}{M} + \binom{N}{M-1} = \binom{N+1}{M}$ for $1 \le M$. -/
theorem magnon_sector_count_rec (N M : ℕ) (hM : 1 ≤ M) :
    Nat.choose N M + Nat.choose N (M - 1) = Nat.choose (N + 1) M := by
  rcases M with _ | M'
  · omega
  · simp only [Nat.succ_sub_one, add_comm]
    exact (Nat.choose_succ_succ N M').symm

/-- Total dimension identity $\sum_{M=0}^N \binom{N}{M} = 2^N = \dim_{\mathbb{C}}
((\mathbb{C}^2)^{\otimes N})$. -/
theorem sum_choose_eq_finrank (N : ℕ) :
    (∑ M ∈ Finset.range (N + 1), Nat.choose N M) = Module.finrank ℂ (SpinChainHilbert N) := by
  rw [Nat.sum_range_choose N, Module.finrank_pi, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin]

/-- The $M$-magnon sectors for $0 \le M \le N$ span the entire $2^N$-dimensional Hilbert space. -/
theorem iSup_magnonSector_eq_top (N : ℕ) :
    (⨆ M ∈ Finset.range (N + 1), magnonSector N M) = (⊤ : Submodule ℂ (SpinChainHilbert N)) := by
  rw [eq_top_iff]
  intro v _
  have hv : v = ∑ σ : Fin N → Fin 2, v σ • spinBasisVec σ := by
    ext τ
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single τ]
    · simp [spinBasisVec_apply]
    · intro σ _ hne
      simp [spinBasisVec_apply, hne.symm]
    · intro hnot
      exact absurd (Finset.mem_univ τ) hnot
  rw [hv]
  refine Submodule.sum_mem _ fun σ _ ↦ Submodule.smul_mem _ _ ?_
  have hmem : spinBasisVec σ ∈ magnonSector N (magnonCount σ) := by
    apply Submodule.subset_span
    rw [Finset.coe_image, Set.mem_image]
    exact ⟨σ, by simp, rfl⟩
  have hle : magnonCount σ ∈ Finset.range (N + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (magnonCount_le σ))
  exact Submodule.mem_iSup_of_mem (magnonCount σ) (Submodule.mem_iSup_of_mem hle hmem)

/-- Linear map $\psi \mapsto \psi \otimes e_+$. -/
@[expose] noncomputable def tensorLastUpLin (N : ℕ) :
    SpinChainHilbert N →ₗ[ℂ] SpinChainHilbert (N + 1) where
  toFun := tensorLastUp
  map_add' := fun ψ₁ ψ₂ ↦ tensorLastUp_add ψ₁ ψ₂
  map_smul' := fun c ψ ↦ tensorLastUp_smul c ψ

/-- Linear map $\psi \mapsto \psi \otimes e_-$. -/
@[expose] noncomputable def tensorLastDownLin (N : ℕ) :
    SpinChainHilbert N →ₗ[ℂ] SpinChainHilbert (N + 1) where
  toFun := tensorLastDown
  map_add' := fun ψ₁ ψ₂ ↦ tensorLastDown_add ψ₁ ψ₂
  map_smul' := fun c ψ ↦ tensorLastDown_smul c ψ

@[simp]
theorem tensorLastUpLin_apply (N : ℕ) (ψ : SpinChainHilbert N) :
    tensorLastUpLin N ψ = tensorLastUp ψ := rfl

@[simp]
theorem tensorLastDownLin_apply (N : ℕ) (ψ : SpinChainHilbert N) :
    tensorLastDownLin N ψ = tensorLastDown ψ := rfl

/-- Injectivity of `tensorLastUp`. -/
theorem tensorLastUp_injective (N : ℕ) : Function.Injective (tensorLastUp (N := N)) := by
  intro ψ₁ ψ₂ h
  ext τ
  have h0 := congr_fun h (Fin.snoc τ 0)
  simpa using h0

/-- Injectivity of `tensorLastDown`. -/
theorem tensorLastDown_injective (N : ℕ) : Function.Injective (tensorLastDown (N := N)) := by
  intro ψ₁ ψ₂ h
  ext τ
  have h1 := congr_fun h (Fin.snoc τ 1)
  simpa using h1

/-- Zero-divergence subspace of the $(N+1)$-site $M$-magnon sector: image of $\mathcal{H}_{N,M}$
under $\psi \mapsto \psi \otimes e_+$ (`0 = e_+` at `Fin.last N`). -/
@[expose] noncomputable def zeroDivSector (N M : ℕ) : Submodule ℂ (SpinChainHilbert (N + 1)) :=
  Submodule.map (tensorLastUpLin N) (magnonSector N M)

/-- Single-divergence subspace of the $(N+1)$-site $M$-magnon sector: image of
$\mathcal{H}_{N,M-1}$ under $\psi \mapsto \psi \otimes e_-$ (`1 = e_-` at `Fin.last N`). -/
@[expose] noncomputable def singleDivSector (N M : ℕ) : Submodule ℂ (SpinChainHilbert (N + 1)) :=
  Submodule.map (tensorLastDownLin N) (magnonSector N (M - 1))

/-- Definitional unfolding of `zeroDivSector`. -/
theorem zeroDivSector_def (N M : ℕ) :
    zeroDivSector N M = Submodule.map (tensorLastUpLin N) (magnonSector N M) := rfl

/-- Definitional unfolding of `singleDivSector`. -/
theorem singleDivSector_def (N M : ℕ) :
    singleDivSector N M = Submodule.map (tensorLastDownLin N) (magnonSector N (M - 1)) := rfl

/-- Membership of $\psi \otimes e_+$ in `zeroDivSector N M` when $\psi \in \mathcal{H}_{N,M}$. -/
theorem mem_zeroDivSector_of_mem {N M : ℕ} {ψ : SpinChainHilbert N} (hψ : ψ ∈ magnonSector N M) :
    tensorLastUp ψ ∈ zeroDivSector N M :=
  ⟨ψ, hψ, rfl⟩

/-- Membership of $\psi \otimes e_-$ in `singleDivSector N M` when
$\psi \in \mathcal{H}_{N,M-1}$. -/
theorem mem_singleDivSector_of_mem {N M : ℕ} {ψ : SpinChainHilbert N}
    (hψ : ψ ∈ magnonSector N (M - 1)) :
    tensorLastDown ψ ∈ singleDivSector N M :=
  ⟨ψ, hψ, rfl⟩

/-- Dimension $\binom{N}{M}$ of `zeroDivSector N M`. -/
theorem finrank_zeroDivSector (N M : ℕ) :
    Module.finrank ℂ (zeroDivSector N M) = Nat.choose N M := by
  rw [zeroDivSector,
    ← (Submodule.equivMapOfInjective (tensorLastUpLin N) (tensorLastUp_injective N)
      (magnonSector N M)).finrank_eq,
    finrank_magnonSector]

/-- Dimension $\binom{N}{M-1}$ of `singleDivSector N M`. -/
theorem finrank_singleDivSector (N M : ℕ) :
    Module.finrank ℂ (singleDivSector N M) = Nat.choose N (M - 1) := by
  rw [singleDivSector,
    ← (Submodule.equivMapOfInjective (tensorLastDownLin N) (tensorLastDown_injective N)
      (magnonSector N (M - 1))).finrank_eq,
    finrank_magnonSector]

/-- Inclusion of `zeroDivSector N M` inside `magnonSector (N + 1) M`. -/
theorem zeroDivSector_le_magnonSector (N M : ℕ) :
    zeroDivSector N M ≤ magnonSector (N + 1) M := by
  rintro _ ⟨ψ, hψ, rfl⟩
  have hψ' : ψ ∈ magnonSector N M := hψ
  rw [mem_magnonSector_iff] at hψ' ⊢
  intro σ hne
  rw [← Fin.snoc_init_self σ] at hne ⊢
  rcases Fin.exists_fin_two.mp ⟨σ (Fin.last N), rfl⟩ with h0 | h1
  · rw [h0, tensorLastUpLin, LinearMap.coe_mk, AddHom.coe_mk, tensorLastUp_apply_zero]
    rw [h0, magnonCount_snoc_zero] at hne
    exact hψ' (Fin.init σ) hne
  · rw [h1, tensorLastUpLin, LinearMap.coe_mk, AddHom.coe_mk, tensorLastUp_apply_one]

/-- Inclusion of `singleDivSector N M` inside `magnonSector (N + 1) M` for $1 \le M$. -/
theorem singleDivSector_le_magnonSector (N M : ℕ) (hM : 1 ≤ M) :
    singleDivSector N M ≤ magnonSector (N + 1) M := by
  rintro _ ⟨ψ, hψ, rfl⟩
  have hψ' : ψ ∈ magnonSector N (M - 1) := hψ
  rw [mem_magnonSector_iff] at hψ' ⊢
  intro σ hne
  rw [← Fin.snoc_init_self σ] at hne ⊢
  rcases Fin.exists_fin_two.mp ⟨σ (Fin.last N), rfl⟩ with h0 | h1
  · rw [h0, tensorLastDownLin, LinearMap.coe_mk, AddHom.coe_mk, tensorLastDown_apply_zero]
  · rw [h1, tensorLastDownLin, LinearMap.coe_mk, AddHom.coe_mk, tensorLastDown_apply_one]
    rw [h1, magnonCount_snoc_one] at hne
    have hne' : magnonCount (Fin.init σ) ≠ M - 1 := by omega
    exact hψ' (Fin.init σ) hne'

/-- The zero-divergence sector (last spin $e_+$) and single-divergence sector (last spin $e_-$)
are linearly disjoint. -/
theorem disjoint_zeroDivSector_singleDivSector (N M : ℕ) :
    Disjoint (zeroDivSector N M) (singleDivSector N M) := by
  rw [Submodule.disjoint_def]
  rintro _ ⟨ψ₀, _, rfl⟩ ⟨ψ₁, _, heq⟩
  ext σ
  rw [← Fin.snoc_init_self σ]
  rcases Fin.exists_fin_two.mp ⟨σ (Fin.last N), rfl⟩ with h0 | h1
  · have h := congr_fun heq (Fin.snoc (Fin.init σ) 0)
    simp only [h0, tensorLastDownLin, tensorLastUpLin, LinearMap.coe_mk, AddHom.coe_mk,
      tensorLastDown_apply_zero, tensorLastUp_apply_zero] at h ⊢
    exact h.symm
  · have h := congr_fun heq (Fin.snoc (Fin.init σ) 1)
    simp [h1, tensorLastUpLin, tensorLastDownLin] at h ⊢

/-- For $1 \le M$, the $(N+1)$-site $M$-magnon sector splits as the direct sum of the
zero-divergence sector and the single-divergence sector (`ReflectingBC12.tex:507-531`). -/
theorem zeroDivSector_sup_singleDivSector (N M : ℕ) (hM : 1 ≤ M) :
    zeroDivSector N M ⊔ singleDivSector N M = magnonSector (N + 1) M := by
  apply Submodule.eq_of_le_of_finrank_eq
  · exact sup_le (zeroDivSector_le_magnonSector N M) (singleDivSector_le_magnonSector N M hM)
  · have hdim := Submodule.finrank_sup_add_finrank_inf_eq (zeroDivSector N M) (singleDivSector N M)
    rw [disjoint_iff.mp (disjoint_zeroDivSector_singleDivSector N M), finrank_bot, add_zero,
      finrank_zeroDivSector, finrank_singleDivSector] at hdim
    rw [hdim, finrank_magnonSector, magnon_sector_count_rec N M hM]

/-! ### Magnon-Sector Preservation and the 1-Magnon Lower-Triangular Basis -/

/-- Every $M$-rapidity off-shell Bethe state lies in `magnonSector N M`. -/
theorem offShellBetheState_mem_magnonSector (η ξ : ℂ) {N M : ℕ} (t : Fin N → ℂ)
    (v : Fin M → ℂ) :
    offShellBetheState η ξ t v ∈ magnonSector N M :=
  (mem_magnonSector_iff _).mpr fun _ hne ↦
    by_contra fun h0 ↦ hne (offShellBetheState_support_magnonCount η ξ t v h0)

/-- Applying the creation operator $\mathcal{B}(u)$ to the pseudovacuum $\Omega_+ = e_+^{\otimes N}$
always produces a vector in the $1$-magnon sector `magnonSector N 1`. -/
theorem doubleB_mulVec_omegaPlusVec_mem (η u ξ : ℂ) {N : ℕ} (t : Fin N → ℂ) :
    doubleB η u ξ t *ᵥ omegaPlusVec N ∈ magnonSector N 1 := by
  simpa [offShellBetheState_succ, offShellBetheState_zero] using
    offShellBetheState_mem_magnonSector η ξ t (fun _ : Fin 1 ↦ u)

/-- The large-rapidity creation operator $\mathcal{B}_\infty$ maps $\Omega_+$ into
`magnonSector N 1`. -/
theorem doubleBInf_mulVec_omegaPlusVec_mem (η ξ : ℂ) {N : ℕ} (t : Fin N → ℂ) :
    doubleBInf η ξ t *ᵥ omegaPlusVec N ∈ magnonSector N 1 :=
  magnonSector_closed_of_tendsto
    (tendsto_matrix_mulVec _ _ _ _ (doubleB_tendsto_doubleBInf η ξ t)
      (tendsto_const_nhds (x := omegaPlusVec N)))
    (Filter.Eventually.of_forall fun u ↦ by
      rw [Matrix.smul_mulVec]
      exact Submodule.smul_mem _ _ (doubleB_mulVec_omegaPlusVec_mem η u ξ t))

/-- The $k$-th lower-triangular $1$-magnon creation state
$\mathcal{B}(t_k - \eta)\Omega_+ \in \mathcal{H}_{N,1}$ (`ReflectingBC12.tex:483-502`). -/
@[expose] noncomputable def oneMagnonBetheVec (η ξ : ℂ) {N : ℕ} (t : Fin N → ℂ) (k : Fin N) :
    SpinChainHilbert N :=
  doubleB η (t k - η) ξ t *ᵥ omegaPlusVec N

/-- Membership of $\mathcal{B}(t_k - \eta)\Omega_+$ in `magnonSector N 1`. -/
theorem oneMagnonBetheVec_mem_magnonSector_one (η ξ : ℂ) {N : ℕ} (t : Fin N → ℂ) (k : Fin N) :
    oneMagnonBetheVec η ξ t k ∈ magnonSector N 1 :=
  doubleB_mulVec_omegaPlusVec_mem η (t k - η) ξ t

/-- Generic non-degeneracy conditions ensuring that the $N$ creation states
$\{\mathcal{B}(t_k - \eta)\Omega_+\}_{k \in \mathrm{Fin}\,N}$ form a lower-triangular basis of
`magnonSector N 1`. -/
@[expose] def GenericOneMagnonParams (η ξ : ℂ) {N : ℕ} (t : Fin N → ℂ) : Prop :=
  b η ≠ 0 ∧
    (∀ k : Fin N,
      b (2 * t k - 2 * η) ≠ 0 ∧ b (2 * t k - 3 * η) ≠ 0 ∧ b (t k - η / 2 - ξ) ≠ 0) ∧
    (∀ i j : Fin N, i ≠ j →
      b (t i - t j) ≠ 0 ∧ b (t i - t j - η) ≠ 0 ∧ b (-t i - t j + 2 * η) ≠ 0)

/-- Unfolding characterization of `GenericOneMagnonParams`. -/
theorem genericOneMagnonParams_iff (η ξ : ℂ) {N : ℕ} (t : Fin N → ℂ) :
    GenericOneMagnonParams η ξ t ↔
      b η ≠ 0 ∧
        (∀ k : Fin N,
          b (2 * t k - 2 * η) ≠ 0 ∧ b (2 * t k - 3 * η) ≠ 0 ∧ b (t k - η / 2 - ξ) ≠ 0) ∧
        (∀ i j : Fin N, i ≠ j →
          b (t i - t j) ≠ 0 ∧ b (t i - t j - η) ≠ 0 ∧ b (-t i - t j + 2 * η) ≠ 0) :=
  Iff.rfl

/-- At $k = \mathrm{Fin.last}\,N$, $\mathcal{B}(t_{N+1} - \eta)\Omega_+$ has zero
`tensorLastUp` slice (`b(0) = 0`) and is a nonzero multiple of $e_+^{\otimes N} \otimes e_-$. -/
theorem oneMagnonBetheVec_snoc_last (η ξ t_last : ℂ) {N : ℕ} (t : Fin N → ℂ)
    (hb2 : b (2 * t_last - 2 * η) ≠ 0) :
    oneMagnonBetheVec η ξ (Fin.snoc t t_last) (Fin.last N) =
      (b η * b (2 * t_last - 3 * η) * b (t_last - η / 2 - ξ) *
        (∏ i, b (-t_last - t i + 2 * η)) * (∏ i, b (t_last - t i - η))) •
        tensorLastDown (omegaPlusVec N) := by
  have hv : (Fin.snoc t t_last : Fin (N + 1) → ℂ) (Fin.last N) - η = t_last - η := by
    simp [Fin.snoc_last]
  have ha0 : t_last - η - t_last + η = 0 := by ring
  have ha1 : t_last - η - t_last = -η := by ring
  have ha2 : t_last - η - η + t_last = 2 * (t_last - η) := by ring
  have hb2' : b (2 * (t_last - η)) ≠ 0 := by
    have : 2 * (t_last - η) = 2 * t_last - 2 * η := by ring
    rwa [this]
  have hD_vec : doubleD η (t_last - η) ξ t *ᵥ omegaPlusVec N =
      (b (2 * (t_last - η)))⁻¹ •
        (doubleDTilde η (t_last - η) ξ t *ᵥ omegaPlusVec N +
          b η • (doubleA η (t_last - η) ξ t *ᵥ omegaPlusVec N)) := by
    have hDT : b (2 * (t_last - η)) • (doubleD η (t_last - η) ξ t *ᵥ omegaPlusVec N) =
        doubleDTilde η (t_last - η) ξ t *ᵥ omegaPlusVec N +
          b η • (doubleA η (t_last - η) ξ t *ᵥ omegaPlusVec N) := by
      rw [← Matrix.smul_mulVec, ← Matrix.smul_mulVec, ← Matrix.add_mulVec]
      congr 1
      rw [doubleDTilde_def]
      module
    rw [← hDT, smul_smul, inv_mul_cancel₀ hb2', one_smul]
  have hvac :
      -(b η * b (t_last - η - η / 2 + ξ) + b (2 * (t_last - η)) * b (t_last - η - η / 2 - ξ)) *
          (∏ i, b (-(t_last - η) - t i + η)) * (∏ i, b (t_last - η - t i)) =
        -b (2 * (t_last - η) - η) * b (t_last - η - ξ + η / 2) *
          (∏ i, b (-(t_last - η) - t i + η)) * (∏ i, b (t_last - η - t i)) :=
    vacEigDTilde_eq η (t_last - η) ξ t
  rw [oneMagnonBetheVec, hv, ← tensorLastUp_omegaPlusVec, doubleB_snoc_tensorLastUp,
    ha0, b_zero, zero_mul, neg_zero, zero_smul, zero_sub, ha1, b_neg, ha2, hD_vec,
    doubleDTilde_omegaPlusVec η (t_last - η) ξ t, hvac,
    doubleA_omegaPlusVec, smul_smul, ← add_smul, smul_smul, tensorLastDown_smul,
    tensorLastDown_smul, smul_smul, smul_smul, ← neg_smul, ← sub_smul]
  congr 1
  have harg0 : ∀ i : Fin N, t_last - η - t i = t_last - t i - η := fun i ↦ by ring
  have harg1 : 2 * (t_last - η) - η = 2 * t_last - 3 * η := by ring
  have harg2 : t_last - η - ξ + η / 2 = t_last - η / 2 - ξ := by ring
  have harg3 : ∀ i : Fin N, -(t_last - η) - t i + η = -t_last - t i + 2 * η := fun i ↦ by ring
  have hcancel : ∀ x : ℂ,
      (b η * b (2 * (t_last - η))) * ((b (2 * (t_last - η)))⁻¹ * x) = b η * x := fun x ↦ by
    rw [← mul_assoc, mul_assoc (b η), mul_inv_cancel₀ hb2', mul_one]
  rw [hcancel]
  simp only [harg0, harg1, harg2, harg3]
  ring

/-- Linear independence of the $N$ creation states
$\{\mathcal{B}(t_k - \eta)\Omega_+\}_{k \in \mathrm{Fin}\,N}$ under `GenericOneMagnonParams`. -/
theorem linearIndependent_oneMagnonBetheVec (η ξ : ℂ) {N : ℕ} (t : Fin N → ℂ)
    (hgen : GenericOneMagnonParams η ξ t) :
    LinearIndependent ℂ (oneMagnonBetheVec η ξ t) := by
  induction N with
  | zero =>
    rw [Fintype.linearIndependent_iff]
    intro g _ i
    exact Fin.elim0 i
  | succ N ih =>
    let t₀ : Fin N → ℂ := Fin.init t
    let t_last : ℂ := t (Fin.last N)
    have ht_eq : Fin.snoc t₀ t_last = t := Fin.snoc_init_self t
    obtain ⟨hη, hk_all, hij_all⟩ := hgen
    have hgen₀ : GenericOneMagnonParams η ξ t₀ := by
      refine ⟨hη, fun k ↦ ?_, fun i j hne ↦ ?_⟩
      · simpa [t₀, Fin.init] using hk_all k.castSucc
      · simpa [t₀, Fin.init] using hij_all i.castSucc j.castSucc (Fin.castSucc_inj.ne.mpr hne)
    have ih₀ := ih t₀ hgen₀
    rw [Fintype.linearIndependent_iff] at ih₀ ⊢
    intro g hg
    rw [Fin.sum_univ_castSucc] at hg
    have hc_cast : ∀ r : Fin N, g r.castSucc = 0 := by
      have hcomb0 : ∑ r : Fin N,
          (g r.castSucc * -(b (t₀ r - η - t_last + η) * b (t₀ r - η - η + t_last))) •
            oneMagnonBetheVec η ξ t₀ r = 0 := by
        ext τ
        have hτ := congr_fun hg (Fin.snoc τ 0)
        simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Pi.zero_apply] at hτ ⊢
        have hlast0 : oneMagnonBetheVec η ξ t (Fin.last N) (Fin.snoc τ 0) = 0 := by
          rw [← ht_eq, oneMagnonBetheVec_snoc_last η ξ t_last t₀
            (by simpa [t_last] using (hk_all (Fin.last N)).1), Pi.smul_apply,
            tensorLastDown_apply_zero, smul_zero]
        rw [hlast0, mul_zero, add_zero] at hτ
        rw [← hτ]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hrc : (Fin.snoc t₀ t_last : Fin (N + 1) → ℂ) r.castSucc - η = t₀ r - η := by
          simp [Fin.snoc_castSucc]
        have hstep : oneMagnonBetheVec η ξ t r.castSucc (Fin.snoc τ 0) =
            -(b (t₀ r - η - t_last + η) * b (t₀ r - η - η + t_last)) *
              oneMagnonBetheVec η ξ t₀ r τ := by
          rw [← ht_eq, oneMagnonBetheVec, hrc, ← tensorLastUp_omegaPlusVec,
            doubleB_snoc_tensorLastUp]
          simp [oneMagnonBetheVec]
        rw [hstep]
        ring
      have hcoeff0 := ih₀ _ hcomb0
      intro r
      have hprod_ne : -(b (t₀ r - η - t_last + η) * b (t₀ r - η - η + t_last)) ≠ 0 := by
        have h1 : t₀ r - η - t_last + η = t r.castSucc - t (Fin.last N) := by
          simp [t₀, t_last, Fin.init]; ring
        have h2 : t₀ r - η - η + t_last = -(-t (Fin.last N) - t r.castSucc + 2 * η) := by
          simp [t₀, t_last, Fin.init]; ring
        have hne_pair := hij_all r.castSucc (Fin.last N) (Fin.castSucc_ne_last r)
        have hne_pair2 := hij_all (Fin.last N) r.castSucc (Fin.castSucc_ne_last r).symm
        rw [h1, h2, b_neg]
        exact neg_ne_zero.mpr (mul_ne_zero hne_pair.1 (neg_ne_zero.mpr hne_pair2.2.2))
      exact (mul_eq_zero.mp (hcoeff0 r)).resolve_right hprod_ne
    have hlast_term : g (Fin.last N) • oneMagnonBetheVec η ξ t (Fin.last N) = 0 := by
      simpa [hc_cast] using hg
    have hc_last : g (Fin.last N) = 0 := by
      have hpt := congr_fun hlast_term (Fin.snoc (fun _ : Fin N ↦ (0 : Fin 2)) 1)
      rw [← ht_eq, oneMagnonBetheVec_snoc_last η ξ t_last t₀
        (by simpa [t_last] using (hk_all (Fin.last N)).1)] at hpt
      simp only [Pi.smul_apply, smul_eq_mul, tensorLastDown_apply_one, omegaPlusVec_def,
        spinBasisVec_apply, ↓reduceIte, mul_one, Pi.zero_apply] at hpt
      have hkl := hk_all (Fin.last N)
      have hprod_t1 : (∏ i : Fin N, b (-t_last - t₀ i + 2 * η)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦
          (hij_all (Fin.last N) i.castSucc (Fin.castSucc_ne_last i).symm).2.2
      have hprod_t2 : (∏ i : Fin N, b (t_last - t₀ i - η)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦
          (hij_all (Fin.last N) i.castSucc (Fin.castSucc_ne_last i).symm).2.1
      have hdiag_ne : b η * b (2 * t_last - 3 * η) * b (t_last - η / 2 - ξ) *
          (∏ i : Fin N, b (-t_last - t₀ i + 2 * η)) * (∏ i : Fin N, b (t_last - t₀ i - η)) ≠ 0 :=
        mul_ne_zero
          (mul_ne_zero (mul_ne_zero (mul_ne_zero hη hkl.2.1) hkl.2.2) hprod_t1) hprod_t2
      exact (mul_eq_zero.mp hpt).resolve_right hdiag_ne
    intro i
    refine Fin.lastCases hc_last (fun r ↦ hc_cast r) i

/-- Under `GenericOneMagnonParams`, the $N$ creation states
$\{\mathcal{B}(t_k - \eta)\Omega_+\}_{k \in \mathrm{Fin}\,N}$ span `magnonSector N 1`. -/
theorem span_oneMagnonBetheVec_eq_magnonSector_one (η ξ : ℂ) {N : ℕ} (t : Fin N → ℂ)
    (hgen : GenericOneMagnonParams η ξ t) :
    Submodule.span ℂ (Set.range (oneMagnonBetheVec η ξ t)) = magnonSector N 1 := by
  apply Submodule.eq_of_le_of_finrank_eq
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    exact oneMagnonBetheVec_mem_magnonSector_one η ξ t k
  · rw [finrank_span_eq_card (linearIndependent_oneMagnonBetheVec η ξ t hgen),
      Fintype.card_fin, finrank_magnonSector, Nat.choose_one_right]

/-! ### Lemma 4.2 and Lemma 4.3: Linear Dependence of Multiple Divergences -/

/-- Expansion of $\mathcal{B}_\infty \Omega_+$ in the lower-triangular $1$-magnon basis
$\{\mathcal{B}(t_k - \eta)\Omega_+\}_{k \in \mathrm{Fin}\,N}$. -/
theorem doubleBInf_omegaPlusVec_eq_sum_oneMagnon (η ξ : ℂ) {N : ℕ} (t : Fin N → ℂ)
    (hgen : GenericOneMagnonParams η ξ t) :
    ∃ α : Fin N → ℂ,
      doubleBInf η ξ t *ᵥ omegaPlusVec N =
        ∑ k : Fin N, α k • (doubleB η (t k - η) ξ t *ᵥ omegaPlusVec N) := by
  let w : Fin N → magnonSector N 1 :=
    fun k ↦ ⟨oneMagnonBetheVec η ξ t k, oneMagnonBetheVec_mem_magnonSector_one η ξ t k⟩
  have hw_li : LinearIndependent ℂ w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    apply Fintype.linearIndependent_iff.mp (linearIndependent_oneMagnonBetheVec η ξ t hgen) g
    simpa [w] using congrArg Subtype.val hg
  have hw_span : ⊤ ≤ Submodule.span ℂ (Set.range w) := by
    have hmem : ∀ y ∈ Submodule.span ℂ (Set.range (oneMagnonBetheVec η ξ t)),
        ∀ hy : y ∈ magnonSector N 1,
          (⟨y, hy⟩ : magnonSector N 1) ∈ Submodule.span ℂ (Set.range w) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem z hz =>
        intro _
        rcases hz with ⟨k, rfl⟩
        exact Submodule.subset_span ⟨k, rfl⟩
      | zero =>
        intro _
        exact Submodule.zero_mem _
      | add a b ha_span hb_span ha hb =>
        intro _
        have ha_mem : a ∈ magnonSector N 1 := by
          rw [← span_oneMagnonBetheVec_eq_magnonSector_one η ξ t hgen]
          exact ha_span
        have hb_mem : b ∈ magnonSector N 1 := by
          rw [← span_oneMagnonBetheVec_eq_magnonSector_one η ξ t hgen]
          exact hb_span
        exact Submodule.add_mem _ (ha ha_mem) (hb hb_mem)
      | smul c a ha_span ha =>
        intro _
        have ha_mem : a ∈ magnonSector N 1 := by
          rw [← span_oneMagnonBetheVec_eq_magnonSector_one η ξ t hgen]
          exact ha_span
        exact Submodule.smul_mem _ c (ha ha_mem)
    rintro ⟨x, hx⟩ _
    exact hmem x ((span_oneMagnonBetheVec_eq_magnonSector_one η ξ t hgen).symm ▸ hx) hx
  let b1 : Module.Basis (Fin N) ℂ (magnonSector N 1) := Module.Basis.mk hw_li hw_span
  let v : magnonSector N 1 :=
    ⟨doubleBInf η ξ t *ᵥ omegaPlusVec N, doubleBInf_mulVec_omegaPlusVec_mem η ξ t⟩
  refine ⟨fun k ↦ b1.repr v k, ?_⟩
  have hrepr := congrArg Subtype.val (b1.sum_repr v)
  simpa [b1, v, w, Module.Basis.mk_apply, oneMagnonBetheVec] using hrepr.symm

/-- **Lemma 4.2 (`ReflectingBC12.tex`, Section 4.4, lines 435–505)**:
Under `GenericOneMagnonParams`, the $d = 1$ ($2$ diverging rapidities,
`multiDivergence_dominant_term`) limiting state
$\lvert v_0 \cdots v_{M-1} \rangle_N(\mathcal{B}_\infty \Omega_+) \otimes e_-$ is an exact finite
linear combination of the $N$ single-divergence limiting states
$\lvert v_0 \cdots v_{M-1}, t_k - \eta \rangle_N \otimes e_-$ (`singleDivergence_dominant_term`). -/
theorem two_div_lin_dep (η ξ : ℂ) {N M : ℕ} (t : Fin N → ℂ)
    (hgen : GenericOneMagnonParams η ξ t) (v : Fin M → ℂ) :
    ∃ α : Fin N → ℂ,
      tensorLastDown (offShellBetheStatePrefix η ξ t v
        ((doubleBInf η ξ t ^ 1) *ᵥ omegaPlusVec N)) =
      ∑ k : Fin N, α k •
        tensorLastDown (offShellBetheState η ξ t (Fin.snoc v (t k - η))) := by
  obtain ⟨α, hα⟩ := doubleBInf_omegaPlusVec_eq_sum_oneMagnon η ξ t hgen
  refine ⟨α, ?_⟩
  rw [pow_one, hα, offShellBetheStatePrefix_sum]
  ext σ
  simp only [tensorLastDown_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · simp [offShellBetheStatePrefix_smul, offShellBetheState_snoc]
  · simp

/-- **Lemma 4.3 (`ReflectingBC12.tex`, Section 4.4, lines 509–531)**:
For any $d \ge 1$ ($d + 1 \ge 2$ diverging rapidities), the rescaled limiting state
$\lvert v_0 \cdots v_{M-1} \rangle_N(\mathcal{B}_\infty^d \Omega_+) \otimes e_-$ from
`multiDivergence_dominant_term` reduces by induction on $d$ (using $[\mathcal{B}_\infty,
\mathcal{B}(z)] = 0$, `doubleBInf_comm_doubleB`, and `two_div_lin_dep`) to a finite linear
combination of single-divergence limiting states (`singleDivergence_dominant_term`). -/
theorem more_div_lin_dep (η ξ : ℂ) {N : ℕ} (t : Fin N → ℂ)
    (hgen : GenericOneMagnonParams η ξ t) (d : ℕ) (hd : 1 ≤ d) :
    ∀ {M : ℕ} (v : Fin M → ℂ),
      ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℂ) (w : ι → Fin (M + d) → ℂ),
        tensorLastDown (offShellBetheStatePrefix η ξ t v
          ((doubleBInf η ξ t ^ d) *ᵥ omegaPlusVec N)) =
        ∑ i : ι, c i • tensorLastDown (offShellBetheState η ξ t (w i)) := by
  induction d, hd using Nat.le_induction with
  | base =>
    intro M v
    obtain ⟨α, hα⟩ := two_div_lin_dep η ξ t hgen v
    exact ⟨Fin N, inferInstance, α, fun k ↦ Fin.snoc v (t k - η), hα⟩
  | succ d hd ih =>
    intro M v
    obtain ⟨α, hα⟩ := doubleBInf_omegaPlusVec_eq_sum_oneMagnon η ξ t hgen
    have hpow : (doubleBInf η ξ t ^ (d + 1)) *ᵥ omegaPlusVec N =
        ∑ k : Fin N, α k •
          (doubleB η (t k - η) ξ t *ᵥ ((doubleBInf η ξ t ^ d) *ᵥ omegaPlusVec N)) := by
      rw [pow_succ, ← Matrix.mulVec_mulVec, hα, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.mulVec_smul]
      congr 1
      have hcomm : doubleBInf η ξ t ^ d * doubleB η (t k - η) ξ t =
          doubleB η (t k - η) ξ t * doubleBInf η ξ t ^ d :=
        Commute.pow_left (doubleBInf_comm_doubleB η ξ (t k - η) t) d
      rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec]
    have hsplit : tensorLastDown (offShellBetheStatePrefix η ξ t v
        ((doubleBInf η ξ t ^ (d + 1)) *ᵥ omegaPlusVec N)) =
        ∑ k : Fin N, α k •
          tensorLastDown (offShellBetheStatePrefix η ξ t (Fin.snoc v (t k - η))
            ((doubleBInf η ξ t ^ d) *ᵥ omegaPlusVec N)) := by
      rw [hpow, offShellBetheStatePrefix_sum]
      ext σ
      simp only [tensorLastDown_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      split_ifs with h
      · simp [offShellBetheStatePrefix_smul, offShellBetheStatePrefix_snoc]
      · simp
    choose κ hfinκ cκ wκ hwκ using fun k : Fin N ↦ ih (Fin.snoc v (t k - η))
    have hassoc : M + (d + 1) = M + 1 + d := by omega
    refine ⟨Σ k : Fin N, κ k, inferInstance, fun p ↦ α p.1 * cκ p.1 p.2,
      fun p ↦ wκ p.1 p.2 ∘ Fin.cast hassoc, ?_⟩
    rw [hsplit, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hwκ k, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul]
    congr 2
    have hst : ∀ (M₁ M₂ : ℕ) (h : M₁ = M₂) (u : Fin M₁ → ℂ),
        offShellBetheState η ξ t (u ∘ Fin.cast h.symm) = offShellBetheState η ξ t u := by
      rintro M₁ M₁ rfl u; rfl
    exact (hst (M + 1 + d) (M + (d + 1)) hassoc.symm (wκ k j)).symm

private lemma tendsto_sum_univ {N : ℕ} {ι : Type*} [Fintype ι]
    (g : ι → ℂ → SpinChainHilbert N) (L : ι → SpinChainHilbert N)
    (hg : ∀ i : ι, Filter.Tendsto (g i) reAtTop (nhds (L i))) :
    Filter.Tendsto (fun x : ℂ ↦ ∑ i : ι, g i x) reAtTop (nhds (∑ i : ι, L i)) := by
  classical
  have hgen : ∀ s : Finset ι,
      Filter.Tendsto (fun x : ℂ ↦ ∑ i ∈ s, g i x) reAtTop (nhds (∑ i ∈ s, L i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hg a).add ih
  exact hgen Finset.univ

/-- **Asymptotic Approximation — Two Divergences (`ReflectingBC12.tex:435-505`)**:
Connecting `multiDivergence_dominant_term` ($d = 1$), `two_div_lin_dep`, and
`singleDivergence_dominant_term`, the rescaled $2$-divergence Bethe state converges along
`reAtTop` to the same limit as an explicit finite linear combination of rescaled $1$-divergence
Bethe states at $(v_0, \dots, v_{M-1}, t_k - \eta, t_{N+1})$. -/
theorem two_div_lin_dep_tendsto (η ξ : ℂ) {N M : ℕ} (t : Fin N → ℂ)
    (hgen : GenericOneMagnonParams η ξ t) (v : Fin M → ℂ) (c : Fin (1 + 1) → ℂ) :
    ∃ β : Fin N → ℂ,
      Filter.Tendsto
        (fun t_last : ℂ ↦
          Complex.exp (-((((1 : ℕ) + 1 : ℂ) * (2 * (N : ℂ) + 2) + 1 + 2 * (M : ℂ)) * t_last)) •
            offShellBetheState η ξ (Fin.snoc t t_last) (Fin.append v (fun k ↦ t_last + c k)) -
          ∑ k : Fin N, β k •
            (Complex.exp (-((2 * (N : ℂ) + 3 + 2 * ((M + 1 : ℕ) : ℂ)) * t_last)) •
              offShellBetheState η ξ (Fin.snoc t t_last)
                (Fin.snoc (Fin.snoc v (t k - η)) t_last)))
        reAtTop (nhds 0) := by
  obtain ⟨α, hα⟩ := two_div_lin_dep η ξ t hgen v
  let s1 := singleDivergenceCoeff η ξ 0 N (M + 1)
  have hs1 : s1 ≠ 0 := singleDivergenceCoeff_ne_zero hgen.1 N (M + 1)
  let β : Fin N → ℂ := fun k ↦ (multiDivergenceCoeff η ξ c N M / s1) * α k
  refine ⟨β, ?_⟩
  have hL := multiDivergence_dominant_term η ξ t v c
  have hR : Filter.Tendsto
      (fun t_last : ℂ ↦ ∑ k : Fin N, β k •
        (Complex.exp (-((2 * (N : ℂ) + 3 + 2 * ((M + 1 : ℕ) : ℂ)) * t_last)) •
          offShellBetheState η ξ (Fin.snoc t t_last) (Fin.snoc (Fin.snoc v (t k - η)) t_last)))
      reAtTop
      (nhds (∑ k : Fin N, β k •
        (s1 • tensorLastDown (offShellBetheState η ξ t (Fin.snoc v (t k - η)))))) := by
    refine tendsto_sum_univ _ _ fun k ↦ ?_
    have hk := singleDivergence_dominant_term η ξ 0 t (Fin.snoc v (t k - η))
    have hk' := (tendsto_const_nhds (x := β k)).smul hk
    simpa only [s1, add_zero] using hk'
  have hlim_eq :
      multiDivergenceCoeff η ξ c N M • tensorLastDown (offShellBetheStatePrefix η ξ t v
          ((doubleBInf η ξ t ^ 1) *ᵥ omegaPlusVec N)) =
        ∑ k : Fin N, β k •
          (s1 • tensorLastDown (offShellBetheState η ξ t (Fin.snoc v (t k - η)))) := by
    rw [hα, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul, smul_smul]
    congr 1
    dsimp only [β]
    field_simp [hs1]
  have hsub := hL.sub hR
  rwa [hlim_eq, sub_self] at hsub

/-- **Asymptotic Approximation — Multiple Divergences (`ReflectingBC12.tex:509-531`)**:
For any $d \ge 1$ ($d + 1 \ge 2$ diverging rapidities), connecting `multiDivergence_dominant_term`,
`more_div_lin_dep`, and `singleDivergence_dominant_term`, the rescaled $(d + 1)$-divergence Bethe
state converges along `reAtTop` to the same limit as an explicit finite linear combination of
rescaled single-divergence Bethe states. -/
theorem more_div_lin_dep_tendsto (η ξ : ℂ) {N : ℕ} (t : Fin N → ℂ)
    (hgen : GenericOneMagnonParams η ξ t) (d : ℕ) (hd : 1 ≤ d) {M : ℕ} (v : Fin M → ℂ)
    (c : Fin (d + 1) → ℂ) :
    ∃ (ι : Type) (_ : Fintype ι) (β : ι → ℂ) (w : ι → Fin (M + d) → ℂ),
      Filter.Tendsto
        (fun t_last : ℂ ↦
          Complex.exp (-(((d + 1 : ℂ) * (2 * (N : ℂ) + 2) + 1 + 2 * (M : ℂ)) * t_last)) •
            offShellBetheState η ξ (Fin.snoc t t_last) (Fin.append v (fun k ↦ t_last + c k)) -
          ∑ i : ι, β i •
            (Complex.exp (-((2 * (N : ℂ) + 3 + 2 * ((M + d : ℕ) : ℂ)) * t_last)) •
              offShellBetheState η ξ (Fin.snoc t t_last) (Fin.snoc (w i) t_last)))
        reAtTop (nhds 0) := by
  obtain ⟨ι, hfin, α, w, hα⟩ := more_div_lin_dep η ξ t hgen d hd v
  let s1 := singleDivergenceCoeff η ξ 0 N (M + d)
  have hs1 : s1 ≠ 0 := singleDivergenceCoeff_ne_zero hgen.1 N (M + d)
  let β : ι → ℂ := fun i ↦ (multiDivergenceCoeff η ξ c N M / s1) * α i
  refine ⟨ι, hfin, β, w, ?_⟩
  have hL := multiDivergence_dominant_term η ξ t v c
  have hR : Filter.Tendsto
      (fun t_last : ℂ ↦ ∑ i : ι, β i •
        (Complex.exp (-((2 * (N : ℂ) + 3 + 2 * ((M + d : ℕ) : ℂ)) * t_last)) •
          offShellBetheState η ξ (Fin.snoc t t_last) (Fin.snoc (w i) t_last)))
      reAtTop
      (nhds (∑ i : ι, β i • (s1 • tensorLastDown (offShellBetheState η ξ t (w i))))) := by
    refine tendsto_sum_univ _ _ fun i ↦ ?_
    have hi := singleDivergence_dominant_term η ξ 0 t (w i)
    have hi' := (tendsto_const_nhds (x := β i)).smul hi
    simpa only [s1, add_zero] using hi'
  have hlim_eq :
      multiDivergenceCoeff η ξ c N M • tensorLastDown (offShellBetheStatePrefix η ξ t v
          ((doubleBInf η ξ t ^ d) *ᵥ omegaPlusVec N)) =
        ∑ i : ι, β i • (s1 • tensorLastDown (offShellBetheState η ξ t (w i))) := by
    rw [hα, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, smul_smul]
    congr 1
    dsimp only [β]
    field_simp [hs1]
  have hsub := hL.sub hR
  rwa [hlim_eq, sub_self] at hsub

end Papers.arxiv_1709_07416
