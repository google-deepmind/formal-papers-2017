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

public import Papers.arxiv_1709_07416.BethePersistence
public import Papers.arxiv_1709_07416.MovingVectorAsymptotics
public import Papers.arxiv_1709_07416.MultipleDivergence

/-!
# Openness of Linear Independence and Inductive Asymptotic Completeness

Formalizes the inductive asymptotic completeness proof (`ReflectingBC12.tex`, Section 4.2,
Theorem 4.1, lines 387–398, combined with Section 3 Proposition 3.1, finite-$t$ implicit
function persistence in `BethePersistence.lean`, and Section 4.4 Lemmas 4.2 and 4.3) under
standard Lean axioms:

- `eventually_linearIndependent_of_tendsto`: A finite family of vectors converging along `reAtTop`
  to a linearly independent family remains linearly independent for all sufficiently large
  $\mathrm{Re}(x)$.
- `asymptotic_completeness_step_of_tendsto`, `asymptotic_completeness_step`: Combining
  $\binom{N}{M}$ zero-divergence Bethe states and $\binom{N}{M-1}$ single-divergence Bethe states
  (including moving rapidities converging along `reAtTop`) yields $\binom{N+1}{M}$ linearly
  independent vectors spanning `magnonSector (N + 1) M` both in the limit and for all sufficiently
  large $\mathrm{Re}(t_{N+1})$.
- `asymptotic_completeness_of_shifts`, `asymptotic_completeness_of_betheBranches`: Inductive
  construction of complete $2^N$-element bases of `SpinChainHilbert N` across all magnon sectors
  $0 \le M \le N$ from exact finite-$t$ Bethe roots (`IsExactBetheRoot`, `ExactBetheRegular`)
  yielding exact eigenvectors of `transferMatrix`, together with the non-singularity witness
  `asymptotic_completeness_nonsingular_inhabited`.

## Source correspondence

- `ReflectingBC12.tex` Section 3 (Proposition 3.1, lines 292–343) and Section 4.2
  (Theorem 4.1, lines 387–398).
-/

public section

namespace Papers.arxiv_1709_07416

open Matrix Finset Filter Topology
open scoped Papers.arxiv_1709_07416

/-! ### Openness of Linear Independence and Inductive Completeness Step -/

/-- If a finite family of vector-valued functions $f_i(x)$ converges along `reAtTop` to a
linearly independent family $L_i$ in `SpinChainHilbert K`, then $\{f_i(x)\}_{i \in \iota}$ is
linearly independent for all sufficiently large $\mathrm{Re}(x)$. -/
theorem eventually_linearIndependent_of_tendsto {K : ℕ} {ι : Type*} [Finite ι]
    (f : ι → ℂ → SpinChainHilbert K) (L : ι → SpinChainHilbert K)
    (hlim : ∀ i : ι, Filter.Tendsto (f i) reAtTop (nhds (L i)))
    (hli : LinearIndependent ℂ L) :
    ∀ᶠ x in reAtTop, LinearIndependent ℂ (fun i : ι ↦ f i x) := by
  classical
  cases nonempty_fintype ι
  let Φ : (ι → ℂ) →ₗ[ℂ] SpinChainHilbert K :=
    { toFun := fun c ↦ ∑ i : ι, c i • L i
      map_add' := fun c₁ c₂ ↦ by
        ext σ; simp [Finset.sum_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c ↦ by
        ext σ; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc] }
  let res : Finset (Fin K → Fin 2) → ((ι → ℂ) →ₗ[ℂ] ((Fin K → Fin 2) → ℂ)) := fun S ↦
    { toFun := fun c σ ↦ if σ ∈ S then Φ c σ else 0
      map_add' := fun c₁ c₂ ↦ by ext σ; simp; split_ifs <;> simp
      map_smul' := fun a c ↦ by ext σ; simp }
  have hker_univ : LinearMap.ker (res Finset.univ) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    have hΦ0 : Φ c = 0 := by
      ext σ
      have hσ := congr_fun hc σ
      simpa [res] using hσ
    ext i
    exact Fintype.linearIndependent_iff.mp hli c hΦ0 i
  have hex_k : ∃ k : ℕ, ∃ S : Finset (Fin K → Fin 2),
      S.card = k ∧ LinearMap.ker (res S) = ⊥ :=
    ⟨Finset.univ.card, Finset.univ, rfl, hker_univ⟩
  obtain ⟨S, hS_card, hS_ker⟩ := Nat.find_spec hex_k
  have hS_card_le : S.card ≤ Fintype.card ι := by
    have hex : ∀ σ ∈ S, ∃ c : ι → ℂ, c ≠ 0 ∧ ∀ τ ∈ S, τ ≠ σ → Φ c τ = 0 := by
      intro σ hσ
      have hnot : LinearMap.ker (res (S.erase σ)) ≠ ⊥ := by
        intro hk
        have hlt : (S.erase σ).card < Nat.find hex_k := by
          rw [Finset.card_erase_of_mem hσ, hS_card]
          have hpos : 0 < S.card := Finset.card_pos.mpr ⟨σ, hσ⟩
          omega
        exact Nat.find_min hex_k hlt ⟨S.erase σ, rfl, hk⟩
      obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnot
      refine ⟨c, hc_ne, fun τ hτ hne ↦ ?_⟩
      have hτ' := congr_fun ((LinearMap.mem_ker).mp hc_mem) τ
      simpa [res, Finset.mem_erase, hne, hτ] using hτ'
    choose c hc_ne hc_orth using fun σ : S ↦ hex σ.1 σ.2
    have hc_diag : ∀ σ : S, Φ (c σ) σ.1 ≠ 0 := by
      intro σ h0
      have hmem : c σ ∈ LinearMap.ker (res S) := by
        rw [LinearMap.mem_ker]
        ext τ
        simp only [res, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
        split_ifs with hτ
        · by_cases heq : τ = σ.1
          · subst heq; exact h0
          · exact hc_orth σ τ hτ heq
        · rfl
      rw [hS_ker] at hmem
      exact hc_ne σ ((Submodule.mem_bot ℂ).mp hmem)
    have hli_c : LinearIndependent ℂ c := by
      rw [Fintype.linearIndependent_iff]
      intro g hg σ
      have h := congr_fun (congrArg Φ hg) σ.1
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        map_zero, Pi.zero_apply] at h
      rw [Finset.sum_eq_single σ] at h
      · exact (mul_eq_zero.mp h).resolve_right (hc_diag σ)
      · intro τ _ hne
        have hne' : σ.1 ≠ τ.1 := fun heq ↦ hne (Subtype.ext heq.symm)
        rw [hc_orth τ σ.1 σ.2 hne', mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ σ) hnot
    have hle := hli_c.fintype_card_le_finrank
    simpa [Module.finrank_pi] using hle
  have hcard_le_S : Fintype.card ι ≤ S.card := by
    let resS : (ι → ℂ) →ₗ[ℂ] (S → ℂ) :=
      { toFun := fun c σ ↦ Φ c σ.1
        map_add' := fun c₁ c₂ ↦ by ext σ; simp
        map_smul' := fun a c ↦ by ext σ; simp }
    have hinj : Function.Injective resS := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro c hc
      have hmem : c ∈ LinearMap.ker (res S) := by
        rw [LinearMap.mem_ker]
        ext τ
        simp only [res, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
        split_ifs with hτ
        · exact congr_fun hc ⟨τ, hτ⟩
        · rfl
      rw [hS_ker] at hmem
      exact (Submodule.mem_bot ℂ).mp hmem
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simpa [Module.finrank_pi] using hle
  have hcard_eq : Fintype.card S = Fintype.card ι :=
    (Fintype.card_coe S).trans (le_antisymm hS_card_le hcard_le_S)
  let n : ℕ := Fintype.card ι
  let eS : Fin n ≃ S := (Fintype.equivFinOfCardEq hcard_eq).symm
  let eι : Fin n ≃ ι := (Fintype.equivFin ι).symm
  let M : ℂ → Matrix (Fin n) (Fin n) ℂ := fun x ↦ Matrix.of fun a b ↦ f (eι b) x (eS a).1
  let M₀ : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun a b ↦ L (eι b) (eS a).1
  have hM₀_ker : ∀ u : Fin n → ℂ, M₀ *ᵥ u = 0 → u = 0 := by
    intro u hu
    let c : ι → ℂ := fun i ↦ u (eι.symm i)
    have hc_ker : c ∈ LinearMap.ker (res S) := by
      rw [LinearMap.mem_ker]
      ext τ
      simp only [res, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
      split_ifs with hτ
      · have ha := congr_fun hu (eS.symm ⟨τ, hτ⟩)
        simp only [Matrix.mulVec, dotProduct, M₀, Matrix.of_apply, Equiv.apply_symm_apply,
          Pi.zero_apply] at ha
        simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul]
        rw [← ha]
        symm
        refine Fintype.sum_equiv eι (fun b ↦ L (eι b) τ * u b) (fun i ↦ c i * L i τ) fun b ↦ ?_
        simp [c, mul_comm]
      · rfl
    rw [hS_ker] at hc_ker
    have hc0 : c = 0 := (Submodule.mem_bot ℂ).mp hc_ker
    ext b
    simpa [c] using congr_fun hc0 (eι b)
  have hdet₀ : M₀.det ≠ 0 := by
    intro h0
    obtain ⟨u, hu_ne, hu0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    exact hu_ne (hM₀_ker u hu0)
  have hM_tendsto : Filter.Tendsto M reAtTop (nhds M₀) :=
    tendsto_pi_matrix _ _ fun a b ↦ (tendsto_pi_nhds.mp (hlim (eι b))) (eS a).1
  have hdet_tendsto : Filter.Tendsto (fun x ↦ (M x).det) reAtTop (nhds M₀.det) :=
    (Continuous.matrix_det continuous_id).continuousAt.tendsto.comp hM_tendsto
  have hev_det : ∀ᶠ x in reAtTop, (M x).det ≠ 0 :=
    hdet_tendsto (isOpen_ne.mem_nhds hdet₀)
  refine hev_det.mono fun x hx ↦ ?_
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hMx : M x *ᵥ (fun b : Fin n ↦ g (eι b)) = 0 := by
    ext a
    have ha := congr_fun hg (eS a).1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ha
    simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Pi.zero_apply]
    rw [← ha]
    refine Fintype.sum_equiv eι (fun b ↦ f (eι b) x (eS a).1 * g (eι b))
      (fun i ↦ g i * f i x (eS a).1) fun b ↦ ?_
    ring
  have hu0 : (fun b : Fin n ↦ g (eι b)) = 0 := by
    have hinv := congrArg (fun v ↦ (M x)⁻¹ *ᵥ v) hMx
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul (M x) (isUnit_iff_ne_zero.mpr hx),
      Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
    exact hinv
  intro i
  simpa using congr_fun hu0 (eι.symm i)

/-- **Inductive Completeness Step with Convergent Rapidities (`ReflectingBC12.tex:387-398`)**:
In the asymptotic chamber as $\mathrm{Re}(t_{N+1}) \to +\infty$, combining $\binom{N}{M}$
zero-divergence Bethe states at moving rapidities `v₀ i t_last → v₀_lim i` (whose limits span
`magnonSector N M`) with $\binom{N}{M-1}$ single-divergence Bethe states at moving rapidities
`Fin.snoc (v₁ j t_last) (t_last + c₁ j t_last)` with `v₁ j t_last → v₁_lim j` and
`c₁ j t_last → c₁_lim j` (whose $N$-site limits span `magnonSector N (M - 1)`) yields:
1. In the $\mathrm{Re}(t_{N+1}) \to +\infty$ limit, $\binom{N+1}{M}$ linearly independent vectors
   spanning `magnonSector (N + 1) M`; and
2. For all sufficiently large $\mathrm{Re}(t_{N+1})$, $\binom{N+1}{M}$ linearly independent
   unrescaled Bethe states spanning `magnonSector (N + 1) M`. -/
theorem asymptotic_completeness_step_of_tendsto (η ξ : ℂ) (hη : b η ≠ 0) (N M : ℕ)
    (hM : 1 ≤ M) (t : Fin N → ℂ)
    {ι₀ : Type*} {ι₁ : Type*} [Fintype ι₀] [Fintype ι₁]
    (v₀_lim : ι₀ → Fin M → ℂ) (v₁_lim : ι₁ → Fin (M - 1) → ℂ) (c₁_lim : ι₁ → ℂ)
    (v₀ : ι₀ → ℂ → Fin M → ℂ) (v₁ : ι₁ → ℂ → Fin (M - 1) → ℂ) (c₁ : ι₁ → ℂ → ℂ)
    (hv₀ : ∀ i : ι₀, Filter.Tendsto (v₀ i) reAtTop (nhds (v₀_lim i)))
    (hv₁ : ∀ j : ι₁, Filter.Tendsto (v₁ j) reAtTop (nhds (v₁_lim j)))
    (hc₁ : ∀ j : ι₁, Filter.Tendsto (c₁ j) reAtTop (nhds (c₁_lim j)))
    (hli₀ : LinearIndependent ℂ (fun i : ι₀ ↦ offShellBetheState η ξ t (v₀_lim i)))
    (hspan₀ : Submodule.span ℂ
      (Set.range (fun i : ι₀ ↦ offShellBetheState η ξ t (v₀_lim i))) = magnonSector N M)
    (hli₁ : LinearIndependent ℂ (fun j : ι₁ ↦ offShellBetheState η ξ t (v₁_lim j)))
    (hspan₁ : Submodule.span ℂ
      (Set.range (fun j : ι₁ ↦ offShellBetheState η ξ t (v₁_lim j))) = magnonSector N (M - 1)) :
    let limVec : ι₀ ⊕ ι₁ → SpinChainHilbert (N + 1) :=
      Sum.elim (fun i ↦ tensorLastUp (offShellBetheState η ξ t (v₀_lim i)))
        (fun j ↦ tensorLastDown (offShellBetheState η ξ t (v₁_lim j)))
    let betheVec : ι₀ ⊕ ι₁ → ℂ → SpinChainHilbert (N + 1) :=
      Sum.elim (fun i t_last ↦ offShellBetheState η ξ (Fin.snoc t t_last) (v₀ i t_last))
        (fun j t_last ↦ offShellBetheState η ξ (Fin.snoc t t_last)
          (Fin.snoc (v₁ j t_last) (t_last + c₁ j t_last)))
    LinearIndependent ℂ limVec ∧
      Submodule.span ℂ (Set.range limVec) = magnonSector (N + 1) M ∧
      Fintype.card (ι₀ ⊕ ι₁) = Nat.choose (N + 1) M ∧
      (∀ᶠ t_last in reAtTop,
        LinearIndependent ℂ (fun p : ι₀ ⊕ ι₁ ↦ betheVec p t_last) ∧
          Submodule.span ℂ (Set.range (fun p : ι₀ ⊕ ι₁ ↦ betheVec p t_last)) =
            magnonSector (N + 1) M) := by
  classical
  intro limVec betheVec
  have hli_up : LinearIndependent ℂ
      (fun i : ι₀ ↦ tensorLastUp (offShellBetheState η ξ t (v₀_lim i))) :=
    hli₀.map' (tensorLastUpLin N) (LinearMap.ker_eq_bot.mpr (tensorLastUp_injective N))
  have hspan_up : Submodule.span ℂ
      (Set.range (fun i : ι₀ ↦ tensorLastUp (offShellBetheState η ξ t (v₀_lim i)))) =
      zeroDivSector N M := by
    have hr : Set.range (fun i : ι₀ ↦ tensorLastUp (offShellBetheState η ξ t (v₀_lim i))) =
        (tensorLastUpLin N) '' Set.range (fun i : ι₀ ↦ offShellBetheState η ξ t (v₀_lim i)) := by
      ext x; simp [tensorLastUpLin_apply]
    rw [hr, ← Submodule.map_span, hspan₀, zeroDivSector_def]
  have hli_down : LinearIndependent ℂ
      (fun j : ι₁ ↦ tensorLastDown (offShellBetheState η ξ t (v₁_lim j))) :=
    hli₁.map' (tensorLastDownLin N) (LinearMap.ker_eq_bot.mpr (tensorLastDown_injective N))
  have hspan_down : Submodule.span ℂ
      (Set.range (fun j : ι₁ ↦ tensorLastDown (offShellBetheState η ξ t (v₁_lim j)))) =
      singleDivSector N M := by
    have hr : Set.range (fun j : ι₁ ↦ tensorLastDown (offShellBetheState η ξ t (v₁_lim j))) =
        (tensorLastDownLin N) '' Set.range (fun j : ι₁ ↦ offShellBetheState η ξ t (v₁_lim j)) := by
      ext x; simp [tensorLastDownLin_apply]
    rw [hr, ← Submodule.map_span, hspan₁, singleDivSector_def]
  have hdisj : Disjoint
      (Submodule.span ℂ
        (Set.range (fun i : ι₀ ↦ tensorLastUp (offShellBetheState η ξ t (v₀_lim i)))))
      (Submodule.span ℂ
        (Set.range (fun j : ι₁ ↦ tensorLastDown (offShellBetheState η ξ t (v₁_lim j))))) := by
    rw [hspan_up, hspan_down]
    exact disjoint_zeroDivSector_singleDivSector N M
  have hli_lim : LinearIndependent ℂ limVec := by
    rw [Fintype.linearIndependent_iff] at hli_up hli_down ⊢
    intro g hg
    rw [Fintype.sum_sum_type] at hg
    simp only [limVec, Sum.elim_inl, Sum.elim_inr] at hg
    set u₀ := ∑ i : ι₀, g (.inl i) • tensorLastUp (offShellBetheState η ξ t (v₀_lim i))
    set u₁ := ∑ j : ι₁, g (.inr j) • tensorLastDown (offShellBetheState η ξ t (v₁_lim j))
    have hu₀_mem : u₀ ∈ Submodule.span ℂ
        (Set.range (fun i : ι₀ ↦ tensorLastUp (offShellBetheState η ξ t (v₀_lim i)))) :=
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hu₁_mem : u₁ ∈ Submodule.span ℂ
        (Set.range (fun j : ι₁ ↦ tensorLastDown (offShellBetheState η ξ t (v₁_lim j)))) :=
      Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hu₀_eq : u₀ = -u₁ := eq_neg_of_add_eq_zero_left hg
    have hu₀_zero : u₀ = 0 := by
      have hmem : u₀ ∈ Submodule.span ℂ
          (Set.range (fun i : ι₀ ↦ tensorLastUp (offShellBetheState η ξ t (v₀_lim i)))) ⊓
          Submodule.span ℂ
            (Set.range (fun j : ι₁ ↦ tensorLastDown (offShellBetheState η ξ t (v₁_lim j)))) :=
        ⟨hu₀_mem, hu₀_eq ▸ Submodule.neg_mem _ hu₁_mem⟩
      rw [disjoint_iff.mp hdisj] at hmem
      exact (Submodule.mem_bot ℂ).mp hmem
    have hu₁_zero : u₁ = 0 := by
      have hneg : -u₁ = 0 := hu₀_eq ▸ hu₀_zero
      simpa using neg_eq_zero.mp hneg
    intro x
    cases x with
    | inl i => exact hli_up (fun a ↦ g (.inl a)) hu₀_zero i
    | inr j => exact hli_down (fun b ↦ g (.inr b)) hu₁_zero j
  have hrange : Set.range limVec =
      Set.range (fun i : ι₀ ↦ tensorLastUp (offShellBetheState η ξ t (v₀_lim i))) ∪
        Set.range (fun j : ι₁ ↦ tensorLastDown (offShellBetheState η ξ t (v₁_lim j))) := by
    ext x
    simp [limVec]
  have hspan_lim : Submodule.span ℂ (Set.range limVec) = magnonSector (N + 1) M := by
    rw [hrange, Submodule.span_union, hspan_up, hspan_down,
      zeroDivSector_sup_singleDivSector N M hM]
  have hcard : Fintype.card (ι₀ ⊕ ι₁) = Nat.choose (N + 1) M := by
    have hfr := finrank_span_eq_card hli_lim
    rw [hspan_lim, finrank_magnonSector] at hfr
    exact hfr.symm
  let scale : ι₀ ⊕ ι₁ → ℂ → ℂ :=
    Sum.elim
      (fun _ t_last ↦ Complex.exp (2 * (M : ℂ) * η) *
        ((4 : ℂ) ^ M * Complex.exp (-2 * (M : ℂ) * t_last)))
      (fun j t_last ↦ (singleDivergenceCoeff η ξ (c₁_lim j) N (M - 1))⁻¹ *
        Complex.exp (-((2 * (N : ℂ) + 3 + 2 * ((M - 1 : ℕ) : ℂ)) * t_last)))
  have hscale_ne : ∀ (p : ι₀ ⊕ ι₁) (t_last : ℂ), scale p t_last ≠ 0 := by
    intro p t_last
    cases p with
    | inl i =>
      exact mul_ne_zero (Complex.exp_ne_zero _)
        (mul_ne_zero (pow_ne_zero M (by norm_num)) (Complex.exp_ne_zero _))
    | inr j =>
      exact mul_ne_zero (inv_ne_zero (singleDivergenceCoeff_ne_zero hη N (M - 1)))
        (Complex.exp_ne_zero _)
  have hlim_scaled : ∀ p : ι₀ ⊕ ι₁,
      Filter.Tendsto (fun t_last ↦ scale p t_last • betheVec p t_last)
        reAtTop (nhds (limVec p)) := by
    intro p
    cases p with
    | inl i =>
      have h0 := (tendsto_const_nhds (x := Complex.exp (2 * (M : ℂ) * η))).smul
        (allFinite_dominant_term_of_tendsto η ξ t (v₀ i) (v₀_lim i) (hv₀ i))
      have hlim_eq : Complex.exp (2 * (M : ℂ) * η) •
          (Complex.exp (-2 * (M : ℂ) * η) • tensorLastUp (offShellBetheState η ξ t (v₀_lim i))) =
          limVec (.inl i) := by
        simp only [limVec, Sum.elim_inl, smul_smul, ← Complex.exp_add]
        have hz : 2 * (M : ℂ) * η + -2 * (M : ℂ) * η = 0 := by ring
        rw [hz, Complex.exp_zero, one_smul]
      rw [← hlim_eq]
      refine h0.congr fun t_last ↦ ?_
      simp only [scale, betheVec, Sum.elim_inl, mul_smul]
    | inr j =>
      have h1 := (tendsto_const_nhds (x := (singleDivergenceCoeff η ξ (c₁_lim j) N (M - 1))⁻¹)).smul
        (singleDivergence_dominant_term_of_tendsto η ξ t (v₁ j) (v₁_lim j) (hv₁ j)
          (c₁ j) (c₁_lim j) (hc₁ j))
      have hlim_eq : (singleDivergenceCoeff η ξ (c₁_lim j) N (M - 1))⁻¹ •
          (singleDivergenceCoeff η ξ (c₁_lim j) N (M - 1) •
            tensorLastDown (offShellBetheState η ξ t (v₁_lim j))) =
          limVec (.inr j) := by
        simp only [limVec, Sum.elim_inr, smul_smul,
          inv_mul_cancel₀ (singleDivergenceCoeff_ne_zero hη N (M - 1)), one_smul]
      rw [← hlim_eq]
      refine h1.congr fun t_last ↦ ?_
      simp only [scale, betheVec, Sum.elim_inr, mul_smul]
  have hev_scaled := eventually_linearIndependent_of_tendsto
    (fun p t_last ↦ scale p t_last • betheVec p t_last) limVec hlim_scaled hli_lim
  have hev_unscaled : ∀ᶠ t_last in reAtTop,
      LinearIndependent ℂ (fun p : ι₀ ⊕ ι₁ ↦ betheVec p t_last) ∧
        Submodule.span ℂ (Set.range (fun p : ι₀ ⊕ ι₁ ↦ betheVec p t_last)) =
          magnonSector (N + 1) M := by
    refine hev_scaled.mono fun t_last hli_s ↦ ?_
    have hli_t : LinearIndependent ℂ (fun p : ι₀ ⊕ ι₁ ↦ betheVec p t_last) := by
      rw [Fintype.linearIndependent_iff] at hli_s ⊢
      intro g hg
      have hg' : ∑ p : ι₀ ⊕ ι₁,
          (g p * (scale p t_last)⁻¹) • (scale p t_last • betheVec p t_last) = 0 := by
        rw [← hg]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [smul_smul, mul_assoc, inv_mul_cancel₀ (hscale_ne p t_last), mul_one]
      have hgp := hli_s _ hg'
      intro p
      exact (mul_eq_zero.mp (hgp p)).resolve_right (inv_ne_zero (hscale_ne p t_last))
    refine ⟨hli_t, ?_⟩
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨p, rfl⟩
      cases p with
      | inl i => exact offShellBetheState_mem_magnonSector η ξ (Fin.snoc t t_last) (v₀ i t_last)
      | inr j =>
        have hm := offShellBetheState_mem_magnonSector η ξ (Fin.snoc t t_last)
          (Fin.snoc (v₁ j t_last) (t_last + c₁ j t_last))
        rw [mem_magnonSector_iff] at hm
        rw [SetLike.mem_coe, mem_magnonSector_iff]
        intro σ hne
        exact hm σ (by omega)
    · rw [finrank_span_eq_card hli_t, hcard, finrank_magnonSector]
  exact ⟨hli_lim, hspan_lim, hcard, hev_unscaled⟩

/-- **Inductive Completeness Step (`ReflectingBC12.tex:387-398`)**:
In the asymptotic chamber as $\mathrm{Re}(t_{N+1}) \to +\infty$, combining $\binom{N}{M}$
zero-divergence Bethe states `offShellBetheState η ξ (Fin.snoc t t_last) (v₀ i)` (whose $N$-site
limits span `magnonSector N M`) with $\binom{N}{M-1}$ single-divergence Bethe states
`offShellBetheState η ξ (Fin.snoc t t_last) (Fin.snoc (v₁ j) (t_last + c₁ j))` (whose $N$-site
limits span `magnonSector N (M - 1)`) yields $\binom{N+1}{M}$ linearly independent vectors
spanning `magnonSector (N + 1) M` both in the limit and for all sufficiently large
$\mathrm{Re}(t_{N+1})$. -/
theorem asymptotic_completeness_step (η ξ : ℂ) (hη : b η ≠ 0) (N M : ℕ) (hM : 1 ≤ M)
    (t : Fin N → ℂ)
    {ι₀ : Type*} {ι₁ : Type*} [Fintype ι₀] [Fintype ι₁]
    (v₀ : ι₀ → Fin M → ℂ) (v₁ : ι₁ → Fin (M - 1) → ℂ) (c₁ : ι₁ → ℂ)
    (hli₀ : LinearIndependent ℂ (fun i : ι₀ ↦ offShellBetheState η ξ t (v₀ i)))
    (hspan₀ : Submodule.span ℂ
      (Set.range (fun i : ι₀ ↦ offShellBetheState η ξ t (v₀ i))) = magnonSector N M)
    (hli₁ : LinearIndependent ℂ (fun j : ι₁ ↦ offShellBetheState η ξ t (v₁ j)))
    (hspan₁ : Submodule.span ℂ
      (Set.range (fun j : ι₁ ↦ offShellBetheState η ξ t (v₁ j))) = magnonSector N (M - 1)) :
    let limVec : ι₀ ⊕ ι₁ → SpinChainHilbert (N + 1) :=
      Sum.elim (fun i ↦ tensorLastUp (offShellBetheState η ξ t (v₀ i)))
        (fun j ↦ tensorLastDown (offShellBetheState η ξ t (v₁ j)))
    let betheVec : ι₀ ⊕ ι₁ → ℂ → SpinChainHilbert (N + 1) :=
      Sum.elim (fun i t_last ↦ offShellBetheState η ξ (Fin.snoc t t_last) (v₀ i))
        (fun j t_last ↦ offShellBetheState η ξ (Fin.snoc t t_last)
          (Fin.snoc (v₁ j) (t_last + c₁ j)))
    LinearIndependent ℂ limVec ∧
      Submodule.span ℂ (Set.range limVec) = magnonSector (N + 1) M ∧
      Fintype.card (ι₀ ⊕ ι₁) = Nat.choose (N + 1) M ∧
      (∀ᶠ t_last in reAtTop,
        LinearIndependent ℂ (fun p : ι₀ ⊕ ι₁ ↦ betheVec p t_last) ∧
          Submodule.span ℂ (Set.range (fun p : ι₀ ⊕ ι₁ ↦ betheVec p t_last)) =
            magnonSector (N + 1) M) :=
  asymptotic_completeness_step_of_tendsto η ξ hη N M hM t v₀ v₁ c₁
    (fun i _ ↦ v₀ i) (fun j _ ↦ v₁ j) (fun j _ ↦ c₁ j)
    (fun _ ↦ tendsto_const_nhds) (fun _ ↦ tendsto_const_nhds) (fun _ ↦ tendsto_const_nhds)
    hli₀ hspan₀ hli₁ hspan₁

/-! ### Global Inductive Completeness from Regular Asymptotic Bethe Branches -/

/-- Non-vanishing of $b(z) = \sinh z$ away from the imaginary axis $\mathrm{Re}(z) = 0$. -/
theorem b_ne_zero_of_re_ne_zero {z : ℂ} (hz : z.re ≠ 0) : b z ≠ 0 := by
  intro hb
  rw [b_eq_exp_sub, div_eq_zero_iff] at hb
  have hsub : Complex.exp z - Complex.exp (-z) = 0 := hb.resolve_right (by norm_num)
  have heq : Complex.exp z = Complex.exp (-z) := sub_eq_zero.mp hsub
  have hnorm := congrArg norm heq
  rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re, Real.exp_injective.eq_iff] at hnorm
  exact hz (by linarith)

private lemma eventually_b_linear_ne_zero (a : ℝ) (ha : a ≠ 0) (c : ℂ) :
    ∀ᶠ z : ℂ in reAtTop, b ((a : ℂ) * z + c) ≠ 0 := by
  rw [reAtTop_def]
  have hre : ∀ᶠ z : ℂ in Filter.comap Complex.re Filter.atTop, ((a : ℂ) * z + c).re ≠ 0 := by
    rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
    · have h1 : Filter.Tendsto (fun r : ℝ ↦ a * r + c.re) Filter.atTop Filter.atBot :=
        (Filter.tendsto_id.const_mul_atTop_of_neg ha_neg).atBot_add tendsto_const_nhds
      have h2 := (h1.comp (Filter.tendsto_comap (f := Complex.re))).eventually
        (Filter.eventually_lt_atBot (0 : ℝ))
      refine h2.mono fun z hz ↦ ?_
      simpa using hz.ne
    · have h1 : Filter.Tendsto (fun r : ℝ ↦ a * r + c.re) Filter.atTop Filter.atTop :=
        (Filter.tendsto_id.const_mul_atTop ha_pos).atTop_add tendsto_const_nhds
      have h2 := (h1.comp (Filter.tendsto_comap (f := Complex.re))).eventually
        (Filter.eventually_gt_atTop (0 : ℝ))
      refine h2.mono fun z hz ↦ ?_
      simpa using hz.ne'
  exact hre.mono fun _ hz ↦ b_ne_zero_of_re_ne_zero hz

private lemma eventually_b_affine_ne_zero (a : ℝ) (ha : a ≠ 0) (c : ℂ) (f : ℂ → ℂ)
    (hf : ∀ z : ℂ, f z = (a : ℂ) * z + c) :
    ∀ᶠ z : ℂ in reAtTop, b (f z) ≠ 0 :=
  (eventually_b_linear_ne_zero a ha c).mono fun z hz ↦ by rwa [hf z]

/-- Any inhomogeneity tuple `t` in `InAsymptoticSector` extends to `Fin.snoc t t_last` for all
sufficiently large $\mathrm{Re}(t_{N+1})$. -/
theorem eventually_inAsymptoticSector_snoc {N : ℕ} (t : Fin N → ℂ) (ht : InAsymptoticSector t) :
    ∀ᶠ t_last : ℂ in reAtTop, InAsymptoticSector (Fin.snoc t t_last) := by
  rw [inAsymptoticSector_iff] at ht
  rw [reAtTop_def]
  have h0 : ∀ᶠ t_last : ℂ in Filter.comap Complex.re Filter.atTop, (0 : ℝ) < t_last.re :=
    (Filter.tendsto_comap (f := Complex.re)).eventually (Filter.eventually_gt_atTop (0 : ℝ))
  have hlt : ∀ᶠ t_last : ℂ in Filter.comap Complex.re Filter.atTop,
      ∀ i : Fin N, (t i).re < t_last.re :=
    Filter.eventually_all.mpr fun i ↦
      (Filter.tendsto_comap (f := Complex.re)).eventually (Filter.eventually_gt_atTop (t i).re)
  filter_upwards [h0, hlt] with t_last h0' hlt'
  rw [inAsymptoticSector_iff]
  refine ⟨fun hN ↦ ?_, fun i j hij ↦ ?_⟩
  · cases N with
    | zero =>
      have h0_eq : (⟨0, hN⟩ : Fin 1) = Fin.last 0 := rfl
      rw [h0_eq, Fin.snoc_last]
      exact h0'
    | succ N' =>
      have h0_eq : (⟨0, hN⟩ : Fin (N' + 2)) = (⟨0, Nat.succ_pos N'⟩ : Fin (N' + 1)).castSucc := rfl
      rw [h0_eq, Fin.snoc_castSucc]
      exact ht.1 (Nat.succ_pos N')
  · induction j using Fin.lastCases with
    | last =>
      induction i using Fin.lastCases with
      | last => exact (lt_irrefl _ hij).elim
      | cast i' => simpa using hlt' i'
    | cast j' =>
      induction i using Fin.lastCases with
      | last => exact absurd hij (not_lt.mpr (Fin.castSucc_lt_last j').le)
      | cast i' =>
        have hij' : i' < j' := Fin.castSucc_lt_castSucc_iff.mp hij
        simpa using ht.2 hij'

/-- Any inhomogeneity tuple `t` satisfying `GenericOneMagnonParams` extends to `Fin.snoc t t_last`
for all sufficiently large $\mathrm{Re}(t_{N+1})$. -/
theorem eventually_genericOneMagnonParams_snoc (η ξ : ℂ) {N : ℕ} (t : Fin N → ℂ)
    (hgen : GenericOneMagnonParams η ξ t) :
    ∀ᶠ t_last : ℂ in reAtTop, GenericOneMagnonParams η ξ (Fin.snoc t t_last) := by
  rw [genericOneMagnonParams_iff] at hgen
  have hb1 : ∀ᶠ t_last : ℂ in reAtTop, b (2 * t_last - 2 * η) ≠ 0 :=
    eventually_b_affine_ne_zero 2 (by norm_num) (-2 * η) _ fun z ↦ by push_cast; ring
  have hb2 : ∀ᶠ t_last : ℂ in reAtTop, b (2 * t_last - 3 * η) ≠ 0 :=
    eventually_b_affine_ne_zero 2 (by norm_num) (-3 * η) _ fun z ↦ by push_cast; ring
  have hb3 : ∀ᶠ t_last : ℂ in reAtTop, b (t_last - η / 2 - ξ) ≠ 0 :=
    eventually_b_affine_ne_zero 1 (by norm_num) (-η / 2 - ξ) _ fun z ↦ by push_cast; ring
  have hp1 : ∀ᶠ t_last : ℂ in reAtTop, ∀ i : Fin N, b (t i - t_last) ≠ 0 :=
    Filter.eventually_all.mpr fun i ↦
      eventually_b_affine_ne_zero (-1) (by norm_num) (t i) _ fun z ↦ by push_cast; ring
  have hp2 : ∀ᶠ t_last : ℂ in reAtTop, ∀ i : Fin N, b (t i - t_last - η) ≠ 0 :=
    Filter.eventually_all.mpr fun i ↦
      eventually_b_affine_ne_zero (-1) (by norm_num) (t i - η) _ fun z ↦ by push_cast; ring
  have hp3 : ∀ᶠ t_last : ℂ in reAtTop, ∀ i : Fin N, b (-t i - t_last + 2 * η) ≠ 0 :=
    Filter.eventually_all.mpr fun i ↦
      eventually_b_affine_ne_zero (-1) (by norm_num) (-t i + 2 * η) _ fun z ↦ by push_cast; ring
  have hq1 : ∀ᶠ t_last : ℂ in reAtTop, ∀ j : Fin N, b (t_last - t j) ≠ 0 :=
    Filter.eventually_all.mpr fun j ↦
      eventually_b_affine_ne_zero 1 (by norm_num) (-t j) _ fun z ↦ by push_cast; ring
  have hq2 : ∀ᶠ t_last : ℂ in reAtTop, ∀ j : Fin N, b (t_last - t j - η) ≠ 0 :=
    Filter.eventually_all.mpr fun j ↦
      eventually_b_affine_ne_zero 1 (by norm_num) (-t j - η) _ fun z ↦ by push_cast; ring
  have hq3 : ∀ᶠ t_last : ℂ in reAtTop, ∀ j : Fin N, b (-t_last - t j + 2 * η) ≠ 0 :=
    Filter.eventually_all.mpr fun j ↦
      eventually_b_affine_ne_zero (-1) (by norm_num) (-t j + 2 * η) _ fun z ↦ by push_cast; ring
  filter_upwards [hb1, hb2, hb3, hp1, hp2, hp3, hq1, hq2, hq3] with
    t_last hb1' hb2' hb3' hp1' hp2' hp3' hq1' hq2' hq3'
  rw [genericOneMagnonParams_iff]
  refine ⟨hgen.1, fun k ↦ ?_, fun i j hij ↦ ?_⟩
  · induction k using Fin.lastCases with
    | last => simpa using ⟨hb1', hb2', hb3'⟩
    | cast k' => simpa using hgen.2.1 k'
  · induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact (hij rfl).elim
      | cast j' => simpa using ⟨hq1' j', hq2' j', hq3' j'⟩
    | cast i' =>
      induction j using Fin.lastCases with
      | last => simpa using ⟨hp1' i', hp2' i', hp3' i'⟩
      | cast j' =>
        have hne : i' ≠ j' := fun h ↦ hij (congrArg Fin.castSucc h)
        simpa using hgen.2.2 i' j' hne

/-- Inductive index type for the zero- and single-divergence Bethe branches in the $M$-magnon
sector of an $N$-site chain (`ReflectingBC12.tex`, Sections 3 & 4.2). -/
@[expose] def asymptoticBranchIndex : ℕ → ℕ → Type
  | 0, 0 => Unit
  | 0, _ + 1 => Empty
  | _ + 1, 0 => Unit
  | N + 1, M + 1 => asymptoticBranchIndex N (M + 1) ⊕ asymptoticBranchIndex N M

/-- Fintype instance for `asymptoticBranchIndex N M`. -/
scoped instance instFintypeAsymptoticBranchIndex (N M : ℕ) :
    Fintype (asymptoticBranchIndex N M) := by
  induction N generalizing M with
  | zero => cases M <;> dsimp [asymptoticBranchIndex] <;> infer_instance
  | succ N ih =>
    cases M with
    | zero => dsimp [asymptoticBranchIndex]; infer_instance
    | succ M =>
      dsimp [asymptoticBranchIndex]
      have := ih (M + 1)
      have := ih M
      infer_instance

/-- Cardinality of `asymptoticBranchIndex N M` equals $\binom{N}{M}$. -/
theorem card_asymptoticBranchIndex (N M : ℕ) :
    Fintype.card (asymptoticBranchIndex N M) = Nat.choose N M := by
  induction N generalizing M with
  | zero =>
    cases M with
    | zero => simp [asymptoticBranchIndex]
    | succ M => simp [asymptoticBranchIndex]
  | succ N ih =>
    cases M with
    | zero => simp [asymptoticBranchIndex]
    | succ M =>
      simp only [asymptoticBranchIndex, Fintype.card_sum, ih (M + 1), ih M,
        Nat.choose_succ_succ, add_comm]

/-- `asymptoticBranchIndex N M` is empty whenever $N < M$. -/
theorem isEmpty_asymptoticBranchIndex_of_lt {N M : ℕ} (hNM : N < M) :
    IsEmpty (asymptoticBranchIndex N M) := by
  induction N generalizing M with
  | zero =>
    cases M with
    | zero => omega
    | succ M => dsimp [asymptoticBranchIndex]; infer_instance
  | succ N ih =>
    cases M with
    | zero => omega
    | succ M =>
      dsimp [asymptoticBranchIndex]
      have := ih (M := M + 1) (by omega)
      have := ih (M := M) (by omega)
      infer_instance

/-- `magnonSector N M` vanishes whenever $N < M$. -/
theorem magnonSector_eq_bot_of_lt {N M : ℕ} (hNM : N < M) :
    magnonSector N M = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  rw [Submodule.mem_bot]
  ext σ
  exact (mem_magnonSector_iff v).mp hv σ (by have := magnonCount_le σ; omega)

/-- Inductive rapidities assigned to each branch of `asymptoticBranchIndex N M` from step shifts
`c n m` ($v_{\mathrm{div}} = t_{n+1} + c_{n,m}$). -/
@[expose] noncomputable def asymptoticBranchRapidities (c : ℕ → ℕ → ℂ) :
    (N : ℕ) → (Fin N → ℂ) → (M : ℕ) → asymptoticBranchIndex N M → (Fin M → ℂ)
  | 0, _, 0, _ => Fin.elim0
  | 0, _, _ + 1, i => Empty.elim i
  | _ + 1, _, 0, _ => Fin.elim0
  | N + 1, t, M + 1, .inl i => asymptoticBranchRapidities c N (Fin.init t) (M + 1) i
  | N + 1, t, M + 1, .inr j =>
      Fin.snoc (asymptoticBranchRapidities c N (Fin.init t) M j) (t (Fin.last N) + c N M)

private lemma zero_sector_basis (η ξ : ℂ) (N : ℕ) (t : Fin N → ℂ)
    (v₀ : asymptoticBranchIndex N 0 → Fin 0 → ℂ) :
    LinearIndependent ℂ (fun i : asymptoticBranchIndex N 0 ↦ offShellBetheState η ξ t (v₀ i)) ∧
    Submodule.span ℂ (Set.range (fun i : asymptoticBranchIndex N 0 ↦
      offShellBetheState η ξ t (v₀ i))) = magnonSector N 0 := by
  have hli0 : LinearIndependent ℂ
      (fun i : asymptoticBranchIndex N 0 ↦ offShellBetheState η ξ t (v₀ i)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congr_fun hg (fun _ ↦ 0)
    have hbot : ∀ j : asymptoticBranchIndex N 0,
        offShellBetheState η ξ t (v₀ j) = omegaPlusVec N :=
      fun j ↦ offShellBetheState_zero η ξ t (v₀ j)
    have heq0 : ∀ j : asymptoticBranchIndex N 0, j = i := fun j ↦ by
      have : Subsingleton (asymptoticBranchIndex N 0) := by
        cases N <;> dsimp [asymptoticBranchIndex] <;> infer_instance
      exact Subsingleton.elim j i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
    have hcard1 : ∀ j : asymptoticBranchIndex N 0,
        offShellBetheState η ξ t (v₀ j) (fun _ ↦ 0) = 1 := by
      intro j
      simp only [hbot j, omegaPlusVec_def, spinBasisVec_apply, ↓reduceIte]
    simp only [hcard1, mul_one] at h0
    have hsum : ∑ j : asymptoticBranchIndex N 0, g j = g i := by
      rw [Finset.sum_eq_single i]
      · intro j _ hne; exact absurd (heq0 j) hne
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
    rwa [hsum] at h0
  refine ⟨hli0, Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_⟩
  · rintro _ ⟨_, rfl⟩
    exact offShellBetheState_mem_magnonSector η ξ t _
  · rw [finrank_span_eq_card hli0, card_asymptoticBranchIndex, finrank_magnonSector]

private lemma gt_sector_basis (η ξ : ℂ) {N M : ℕ} (hNM : N < M) (t : Fin N → ℂ)
    (vM : asymptoticBranchIndex N M → Fin M → ℂ) :
    LinearIndependent ℂ (fun i : asymptoticBranchIndex N M ↦ offShellBetheState η ξ t (vM i)) ∧
    Submodule.span ℂ (Set.range (fun i : asymptoticBranchIndex N M ↦
      offShellBetheState η ξ t (vM i))) = magnonSector N M := by
  have := isEmpty_asymptoticBranchIndex_of_lt hNM
  refine ⟨linearIndependent_empty_type, ?_⟩
  rw [Set.range_eq_empty, Submodule.span_empty, magnonSector_eq_bot_of_lt hNM]

private lemma global_basis_of_sector_bases (η ξ : ℂ) (N : ℕ) (t : Fin N → ℂ)
    (v : ∀ M : ℕ, asymptoticBranchIndex N M → Fin M → ℂ)
    (hsec : ∀ M : ℕ,
      LinearIndependent ℂ (fun i : asymptoticBranchIndex N M ↦
        offShellBetheState η ξ t (v M i)) ∧
      Submodule.span ℂ (Set.range (fun i : asymptoticBranchIndex N M ↦
        offShellBetheState η ξ t (v M i))) = magnonSector N M) :
    LinearIndependent ℂ
      (fun p : Σ M : Fin (N + 1), asymptoticBranchIndex N M.1 ↦
        offShellBetheState η ξ t (v p.1.1 p.2)) ∧
    Submodule.span ℂ
      (Set.range (fun p : Σ M : Fin (N + 1), asymptoticBranchIndex N M.1 ↦
        offShellBetheState η ξ t (v p.1.1 p.2))) =
      (⊤ : Submodule ℂ (SpinChainHilbert N)) := by
  constructor
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fintype.sum_sigma] at hg
    intro p
    refine Fintype.linearIndependent_iff.mp (hsec p.1.1).1 (fun i ↦ g ⟨p.1, i⟩) ?_ p.2
    ext σ
    by_cases hσ : magnonCount σ = p.1.1
    · have htot := congr_fun hg σ
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at htot ⊢
      rw [← htot]
      symm
      refine Finset.sum_eq_single p.1 ?_ fun hnot ↦ (hnot (Finset.mem_univ _)).elim
      intro M _ hM
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hzero : offShellBetheState η ξ t (v M.1 j) σ = 0 := by
        by_contra hnz
        have hcnt := offShellBetheState_support_magnonCount η ξ t _ hnz
        exact hM (Fin.ext (by omega))
      rw [hzero, mul_zero]
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hzero : offShellBetheState η ξ t (v p.1.1 i) σ = 0 := by
        by_contra hnz
        exact hσ (offShellBetheState_support_magnonCount η ξ t _ hnz)
      rw [hzero, mul_zero]
  · rw [eq_top_iff, ← iSup_magnonSector_eq_top N]
    refine iSup₂_le fun M hM ↦ ?_
    have hlt : M < N + 1 := Finset.mem_range.mp hM
    rw [← (hsec M).2, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨⟨⟨M, hlt⟩, i⟩, rfl⟩

/-- **Inductive Asymptotic Completeness from Step Shifts (`ReflectingBC12.tex:387-398`)**:
Given any family of single-divergence shifts `c n m` and crossing parameter $\eta$ with
$b(\eta) \neq 0$, for every chain length $N$ there exist inhomogeneities `t : Fin N → ℂ` in the
asymptotic chamber (`InAsymptoticSector t`) satisfying `GenericOneMagnonParams η ξ t` such that
the inductively constructed zero- and single-divergence Bethe states at `asymptoticBranchRapidities
c N t` form a $\binom{N}{M}$-element basis of every magnon sector `magnonSector N M` and a global
$2^N$-element basis of the entire Hilbert space `SpinChainHilbert N`. -/
theorem asymptotic_completeness_of_shifts (η ξ : ℂ) (hη : b η ≠ 0) (c : ℕ → ℕ → ℂ) :
    ∀ N : ℕ,
      ∃ t : Fin N → ℂ,
        InAsymptoticSector t ∧
        GenericOneMagnonParams η ξ t ∧
        (∀ M : ℕ,
          Fintype.card (asymptoticBranchIndex N M) = Nat.choose N M ∧
          LinearIndependent ℂ (fun i : asymptoticBranchIndex N M ↦
            offShellBetheState η ξ t (asymptoticBranchRapidities c N t M i)) ∧
          Submodule.span ℂ (Set.range (fun i : asymptoticBranchIndex N M ↦
            offShellBetheState η ξ t (asymptoticBranchRapidities c N t M i))) =
            magnonSector N M) ∧
        LinearIndependent ℂ
          (fun p : Σ M : Fin (N + 1), asymptoticBranchIndex N M.1 ↦
            offShellBetheState η ξ t (asymptoticBranchRapidities c N t p.1.1 p.2)) ∧
        Submodule.span ℂ
          (Set.range (fun p : Σ M : Fin (N + 1), asymptoticBranchIndex N M.1 ↦
            offShellBetheState η ξ t (asymptoticBranchRapidities c N t p.1.1 p.2))) =
          (⊤ : Submodule ℂ (SpinChainHilbert N)) := by
  intro N
  induction N with
  | zero =>
    have hm_zero : ∀ M : ℕ,
        LinearIndependent ℂ (fun i : asymptoticBranchIndex 0 M ↦
          offShellBetheState η ξ Fin.elim0 (asymptoticBranchRapidities c 0 Fin.elim0 M i)) ∧
        Submodule.span ℂ (Set.range (fun i : asymptoticBranchIndex 0 M ↦
          offShellBetheState η ξ Fin.elim0 (asymptoticBranchRapidities c 0 Fin.elim0 M i))) =
          magnonSector 0 M := fun M ↦ by
      cases M with
      | zero => exact zero_sector_basis η ξ 0 Fin.elim0 _
      | succ M => exact gt_sector_basis η ξ (Nat.succ_pos M) Fin.elim0 _
    exact ⟨Fin.elim0, (inAsymptoticSector_iff Fin.elim0).mpr
        ⟨fun h ↦ (Nat.not_lt_zero _ h).elim, fun i _ _ ↦ Fin.elim0 i⟩,
      (genericOneMagnonParams_iff η ξ Fin.elim0).mpr
        ⟨hη, fun k ↦ Fin.elim0 k, fun i _ _ ↦ Fin.elim0 i⟩,
      fun M ↦ ⟨card_asymptoticBranchIndex 0 M, (hm_zero M).1, (hm_zero M).2⟩,
      global_basis_of_sector_bases η ξ 0 Fin.elim0 (asymptoticBranchRapidities c 0 Fin.elim0)
        hm_zero⟩
  | succ N ih =>
    obtain ⟨t, ht_sec, ht_gen, ht_mags, _, _⟩ := ih
    have hstep : ∀ m : Fin (N + 1), ∀ᶠ t_last : ℂ in reAtTop,
        LinearIndependent ℂ (fun p : asymptoticBranchIndex (N + 1) (m.1 + 1) ↦
          offShellBetheState η ξ (Fin.snoc t t_last)
            (asymptoticBranchRapidities c (N + 1) (Fin.snoc t t_last) (m.1 + 1) p)) ∧
        Submodule.span ℂ (Set.range (fun p : asymptoticBranchIndex (N + 1) (m.1 + 1) ↦
          offShellBetheState η ξ (Fin.snoc t t_last)
            (asymptoticBranchRapidities c (N + 1) (Fin.snoc t t_last) (m.1 + 1) p))) =
          magnonSector (N + 1) (m.1 + 1) := by
      intro m
      have hs := (asymptotic_completeness_step η ξ hη N (m.1 + 1) (Nat.succ_pos m.1) t
        (asymptoticBranchRapidities c N t (m.1 + 1))
        (asymptoticBranchRapidities c N t m.1)
        (fun _ ↦ c N m.1)
        (ht_mags (m.1 + 1)).2.1 (ht_mags (m.1 + 1)).2.2
        (ht_mags m.1).2.1 (ht_mags m.1).2.2).2.2.2
      refine hs.mono fun t_last htl ↦ ?_
      have heq : (fun p : asymptoticBranchIndex (N + 1) (m.1 + 1) ↦
          offShellBetheState η ξ (Fin.snoc t t_last)
            (asymptoticBranchRapidities c (N + 1) (Fin.snoc t t_last) (m.1 + 1) p)) =
          fun p ↦ Sum.elim
            (fun i t_last ↦ offShellBetheState η ξ (Fin.snoc t t_last)
              (asymptoticBranchRapidities c N t (m.1 + 1) i))
            (fun j t_last ↦ offShellBetheState η ξ (Fin.snoc t t_last)
              (Fin.snoc (asymptoticBranchRapidities c N t m.1 j)
                (t_last + c N m.1))) p t_last := by
        ext p
        cases p with
        | inl i => simp [asymptoticBranchRapidities, Fin.init_snoc]
        | inr j => simp [asymptoticBranchRapidities, Fin.init_snoc, Fin.snoc_last]
      rw [heq]
      exact htl
    have hall : ∀ᶠ t_last : ℂ in reAtTop,
        InAsymptoticSector (Fin.snoc t t_last) ∧
        GenericOneMagnonParams η ξ (Fin.snoc t t_last) ∧
        ∀ m : Fin (N + 1),
          LinearIndependent ℂ (fun p : asymptoticBranchIndex (N + 1) (m.1 + 1) ↦
            offShellBetheState η ξ (Fin.snoc t t_last)
              (asymptoticBranchRapidities c (N + 1) (Fin.snoc t t_last) (m.1 + 1) p)) ∧
          Submodule.span ℂ (Set.range (fun p : asymptoticBranchIndex (N + 1) (m.1 + 1) ↦
            offShellBetheState η ξ (Fin.snoc t t_last)
              (asymptoticBranchRapidities c (N + 1) (Fin.snoc t t_last) (m.1 + 1) p))) =
            magnonSector (N + 1) (m.1 + 1) :=
      (eventually_inAsymptoticSector_snoc t ht_sec).and
        ((eventually_genericOneMagnonParams_snoc η ξ t ht_gen).and
          (Filter.eventually_all.mpr hstep))
    obtain ⟨t_last, ht'_sec, ht'_gen, hm_all⟩ := hall.exists
    have hm_mags : ∀ M : ℕ,
        LinearIndependent ℂ (fun i : asymptoticBranchIndex (N + 1) M ↦
          offShellBetheState η ξ (Fin.snoc t t_last)
            (asymptoticBranchRapidities c (N + 1) (Fin.snoc t t_last) M i)) ∧
        Submodule.span ℂ (Set.range (fun i : asymptoticBranchIndex (N + 1) M ↦
          offShellBetheState η ξ (Fin.snoc t t_last)
            (asymptoticBranchRapidities c (N + 1) (Fin.snoc t t_last) M i))) =
          magnonSector (N + 1) M := by
      intro M
      cases M with
      | zero => exact zero_sector_basis η ξ (N + 1) (Fin.snoc t t_last) _
      | succ M' =>
        by_cases hlt : M' < N + 1
        · exact hm_all ⟨M', hlt⟩
        · exact gt_sector_basis η ξ (by omega) (Fin.snoc t t_last) _
    exact ⟨Fin.snoc t t_last, ht'_sec, ht'_gen,
      fun M ↦ ⟨card_asymptoticBranchIndex (N + 1) M, (hm_mags M).1, (hm_mags M).2⟩,
      global_basis_of_sector_bases η ξ (N + 1) (Fin.snoc t t_last)
        (asymptoticBranchRapidities c (N + 1) (Fin.snoc t t_last)) hm_mags⟩

/-- **Finite-$t$ Asymptotic Completeness of Exact Bethe Eigenvectors (`ReflectingBC12.tex`,
Section 3 Proposition 3.1 & Section 4.2 Theorem 4.1)**:
Away from the singular boundary/anisotropy locus ($b(\eta) \neq 0$ and
$q^{4m + 2} \notin \{e^{2\xi_+ + 2\xi_-} q^{2n + 2},\, e^{2\xi_+ + 2\xi_-} q^{2n}\}$ where
$q = e^\eta$):
1. For every $(n, m)$, there exist asymptotic single-divergence rapidity shifts
   $c_{n,m}, w_{n,m} = e^{c_{n,m}}$ solving the Section 3 exact Bethe limit quadratic equation
   and decoupling `exactBetheLHS`/`betheRHS` along $\mathrm{Re}(t_{n+1}) \to +\infty$; and
2. For every chain length $N$, there exist inhomogeneities $t : \mathrm{Fin}\,N \to \mathbb{C}$ in
   the asymptotic chamber `InAsymptoticSector t` satisfying `GenericOneMagnonParams η ξ_minus t`
   together with an inductive branch family of exact finite-$t$ rapidities
   `v : ∀ M : ℕ, asymptoticBranchIndex N M → Fin M → ℂ` such that every branch `(M, i)` is a
   regular exact Bethe root (`IsExactBetheRoot η ξ_plus ξ_minus t (v M i)` and
   `ExactBetheRegular η ξ_plus ξ_minus t (v M i)`), yields a nonzero exact eigenvector of
   `transferMatrix η u ξ_plus ξ_minus t` for all non-singular spectral parameters $u$, forms a
   $\binom{N}{M}$-element basis of each magnon sector `magnonSector N M`, and yields a global
   $2^N$-element eigenvector basis of `SpinChainHilbert N`. -/
theorem asymptotic_completeness_of_betheBranches (η ξ_plus ξ_minus : ℂ) (hη : b η ≠ 0)
    (hreg_den : ∀ n m : ℕ, Complex.exp η ^ (4 * m + 2) ≠
      Complex.exp (2 * ξ_plus + 2 * ξ_minus) * Complex.exp η ^ (2 * n + 2))
    (hreg_num : ∀ n m : ℕ, Complex.exp η ^ (4 * m + 2) ≠
      Complex.exp (2 * ξ_plus + 2 * ξ_minus) * Complex.exp η ^ (2 * n)) :
    ∃ c w : ℕ → ℕ → ℂ,
      (∀ n m : ℕ,
        w n m ≠ 0 ∧
        b (c n m) ≠ 0 ∧
        w n m = Complex.exp (c n m) ∧
        w n m ^ 2 =
          (Complex.exp η ^ (4 * m + 2) -
              Complex.exp (2 * ξ_plus + 2 * ξ_minus) * Complex.exp η ^ (2 * n)) /
            (Complex.exp η ^ (4 * m + 2) -
              Complex.exp (2 * ξ_plus + 2 * ξ_minus) * Complex.exp η ^ (2 * n + 2)) ∧
        Complex.exp (2 * ξ_plus + 2 * ξ_minus + (2 * (n : ℂ) - 1) * η) *
            (b (c n m + η) / b (c n m)) =
          Complex.exp (4 * (m : ℂ) * η) ∧
        (∀ (t : Fin n → ℂ) (v : Fin m → ℂ),
          IsExactBetheRoot η ξ_plus ξ_minus t v →
          ∃ L : Fin (m + 1) → ℂ,
            ∀ j : Fin (m + 1),
              Filter.Tendsto (fun t_last : ℂ ↦
                  exactBetheLHS η ξ_plus ξ_minus (Fin.snoc t t_last)
                    (Fin.snoc v (t_last + c n m)) j)
                reAtTop (nhds (L j)) ∧
              Filter.Tendsto (fun t_last : ℂ ↦
                  betheRHS η (Fin.snoc v (t_last + c n m)) j)
                reAtTop (nhds (L j)))) ∧
      (∀ N : ℕ,
        ∃ (t : Fin N → ℂ) (v : ∀ M : ℕ, asymptoticBranchIndex N M → Fin M → ℂ),
          InAsymptoticSector t ∧
          GenericOneMagnonParams η ξ_minus t ∧
          (∀ (M : ℕ) (i : asymptoticBranchIndex N M),
            IsExactBetheRoot η ξ_plus ξ_minus t (v M i) ∧
            ExactBetheRegular η ξ_plus ξ_minus t (v M i) ∧
            offShellBetheState η ξ_minus t (v M i) ≠ 0 ∧
            ∀ u : ℂ, b (2 * u) ≠ 0 →
              (∀ k : Fin M,
                b (u - v M i k) ≠ 0 ∧ b (u + v M i k) ≠ 0 ∧
                b (u - v M i k + η) ≠ 0 ∧ b (u - v M i k - η) ≠ 0 ∧
                b (u + v M i k - η) ≠ 0) →
              transferMatrix η u ξ_plus ξ_minus t *ᵥ
                  offShellBetheState η ξ_minus t (v M i) =
                exactTransferEigenvalue η u ξ_plus ξ_minus t (v M i) •
                  offShellBetheState η ξ_minus t (v M i)) ∧
          (∀ M : ℕ,
            Fintype.card (asymptoticBranchIndex N M) = Nat.choose N M ∧
            LinearIndependent ℂ (fun i : asymptoticBranchIndex N M ↦
              offShellBetheState η ξ_minus t (v M i)) ∧
            Submodule.span ℂ (Set.range (fun i : asymptoticBranchIndex N M ↦
              offShellBetheState η ξ_minus t (v M i))) =
              magnonSector N M) ∧
          LinearIndependent ℂ
            (fun p : Σ M : Fin (N + 1), asymptoticBranchIndex N M.1 ↦
              offShellBetheState η ξ_minus t (v p.1.1 p.2)) ∧
          Submodule.span ℂ
            (Set.range (fun p : Σ M : Fin (N + 1), asymptoticBranchIndex N M.1 ↦
              offShellBetheState η ξ_minus t (v p.1.1 p.2))) =
            (⊤ : Submodule ℂ (SpinChainHilbert N))) := by
  have hroot_asymp : ∀ n m : ℕ,
      ∃ w : ℂ, w ≠ 0 ∧
        w - w⁻¹ ≠ 0 ∧
        w ^ 2 =
          (Complex.exp η ^ (4 * m + 2) -
              Complex.exp (2 * ξ_plus + 2 * ξ_minus) * Complex.exp η ^ (2 * n)) /
            (Complex.exp η ^ (4 * m + 2) -
              Complex.exp (2 * ξ_plus + 2 * ξ_minus) * Complex.exp η ^ (2 * n + 2)) ∧
        Complex.exp (2 * ξ_plus + 2 * ξ_minus) * (Complex.exp η)⁻¹ ^ 2 *
            Complex.exp η ^ (2 * n) *
            (Complex.exp η * ((w * Complex.exp η - w⁻¹ * (Complex.exp η)⁻¹) / (w - w⁻¹))) =
          Complex.exp η ^ (4 * m) := by
    intro n m
    obtain ⟨_, w, hw0, _, hd1, _, _, hwSq, heq1, _⟩ := single_divergence_nonsingular
      η ξ_plus ξ_minus (Complex.exp η) rfl hη n m (hreg_den n m) (hreg_num n m)
    exact ⟨w, hw0, hd1, hwSq, heq1⟩
  choose w hw0 hd1 hwSq heq1 using hroot_asymp
  let c : ℕ → ℕ → ℂ := fun n m ↦ Complex.log (w n m)
  have hwc : ∀ n m : ℕ, w n m = Complex.exp (c n m) :=
    fun n m ↦ (Complex.exp_log (hw0 n m)).symm
  have hbc : ∀ n m : ℕ, b (c n m) ≠ 0 := by
    intro n m
    rw [b_eq_exp_sub, Complex.exp_neg, ← hwc n m]
    exact div_ne_zero (hd1 n m) (by norm_num)
  have hlim_c : ∀ n m : ℕ,
      Complex.exp (2 * ξ_plus + 2 * ξ_minus + (2 * (n : ℂ) - 1) * η) *
          (b (c n m + η) / b (c n m)) =
        Complex.exp (4 * (m : ℂ) * η) := by
    intro n m
    rw [b_exact_shift_ratio_eq_exp (c n m) η (w n m) (Complex.exp η) (hwc n m) rfl]
    have hpref : Complex.exp (2 * ξ_plus + 2 * ξ_minus + (2 * (n : ℂ) - 1) * η) =
        Complex.exp (2 * ξ_plus + 2 * ξ_minus) * (Complex.exp η)⁻¹ ^ 2 *
          Complex.exp η ^ (2 * n) * Complex.exp η := by
      rw [← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add,
        ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hrhs : Complex.exp (4 * (m : ℂ) * η) = Complex.exp η ^ (4 * m) := by
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hpref, mul_assoc (Complex.exp (2 * ξ_plus + 2 * ξ_minus) * (Complex.exp η)⁻¹ ^ 2 *
      Complex.exp η ^ (2 * n)), hrhs]
    exact heq1 n m
  have hexact : ∀ N : ℕ,
      ∃ (t : Fin N → ℂ) (v : ∀ M : ℕ, asymptoticBranchIndex N M → Fin M → ℂ),
        InAsymptoticSector t ∧
        GenericOneMagnonParams η ξ_minus t ∧
        (∀ (M : ℕ) (i : asymptoticBranchIndex N M),
          IsExactBetheRoot η ξ_plus ξ_minus t (v M i) ∧
          ExactBetheRegular η ξ_plus ξ_minus t (v M i) ∧
          (fderiv ℂ (exactBetheResidual η ξ_plus ξ_minus t) (v M i)).IsInvertible) ∧
        (∀ M : ℕ,
          LinearIndependent ℂ (fun i : asymptoticBranchIndex N M ↦
            offShellBetheState η ξ_minus t (v M i)) ∧
          Submodule.span ℂ (Set.range (fun i : asymptoticBranchIndex N M ↦
            offShellBetheState η ξ_minus t (v M i))) =
            magnonSector N M) := by
    intro N
    induction N with
    | zero =>
      let v₀ : ∀ M : ℕ, asymptoticBranchIndex 0 M → Fin M → ℂ := fun M ↦
        match M with
        | 0 => fun _ ↦ Fin.elim0
        | _ + 1 => fun i ↦ Empty.elim i
      have hv_exact : ∀ (M : ℕ) (i : asymptoticBranchIndex 0 M),
          IsExactBetheRoot η ξ_plus ξ_minus Fin.elim0 (v₀ M i) ∧
          ExactBetheRegular η ξ_plus ξ_minus Fin.elim0 (v₀ M i) ∧
          (fderiv ℂ (exactBetheResidual η ξ_plus ξ_minus Fin.elim0) (v₀ M i)).IsInvertible := by
        intro M i
        cases M with
        | zero =>
          exact ⟨fun j ↦ Fin.elim0 j,
            exactBetheRegular_zero η ξ_plus ξ_minus Fin.elim0 (v₀ 0 i),
            isInvertible_fderiv_exactBetheResidual_zero η ξ_plus ξ_minus Fin.elim0 (v₀ 0 i)⟩
        | succ m => exact Empty.elim i
      have hm_zero : ∀ M : ℕ,
          LinearIndependent ℂ (fun i : asymptoticBranchIndex 0 M ↦
            offShellBetheState η ξ_minus Fin.elim0 (v₀ M i)) ∧
          Submodule.span ℂ (Set.range (fun i : asymptoticBranchIndex 0 M ↦
            offShellBetheState η ξ_minus Fin.elim0 (v₀ M i))) =
            magnonSector 0 M := fun M ↦ by
        cases M with
        | zero => exact zero_sector_basis η ξ_minus 0 Fin.elim0 (v₀ 0)
        | succ m => exact gt_sector_basis η ξ_minus (Nat.succ_pos m) Fin.elim0 (v₀ (m + 1))
      exact ⟨Fin.elim0, v₀,
        (inAsymptoticSector_iff Fin.elim0).mpr
          ⟨fun h ↦ (Nat.not_lt_zero _ h).elim, fun i _ _ ↦ Fin.elim0 i⟩,
        (genericOneMagnonParams_iff η ξ_minus Fin.elim0).mpr
          ⟨hη, fun k ↦ Fin.elim0 k, fun i _ _ ↦ Fin.elim0 i⟩,
        hv_exact, hm_zero⟩
    | succ N ih =>
      obtain ⟨t, v, ht_sec, ht_gen, hv_exact, hv_basis⟩ := ih
      have hz_all : ∀ (m : Fin (N + 1)) (i : asymptoticBranchIndex N (m.1 + 1)),
          ∃ u_curve : ℂ → Fin (m.1 + 1) → ℂ,
            Filter.Tendsto u_curve reAtTop (nhds (v (m.1 + 1) i)) ∧
            ∀ᶠ t_last : ℂ in reAtTop,
              IsExactBetheRoot η ξ_plus ξ_minus (Fin.snoc t t_last) (u_curve t_last) ∧
              ExactBetheRegular η ξ_plus ξ_minus (Fin.snoc t t_last) (u_curve t_last) ∧
              (fderiv ℂ (exactBetheResidual η ξ_plus ξ_minus (Fin.snoc t t_last))
                (u_curve t_last)).IsInvertible := fun m i ↦
        exactBethe_zeroDiv_persist η ξ_plus ξ_minus t (v (m.1 + 1) i)
          (hv_exact (m.1 + 1) i).1 (hv_exact (m.1 + 1) i).2.1
          (hv_exact (m.1 + 1) i).2.2
      choose u_curve hu_lim hu_ev using hz_all
      have hs_all : ∀ (m : Fin (N + 1)) (j : asymptoticBranchIndex N m.1),
          ∃ (u1_curve : ℂ → Fin m.1 → ℂ) (c1_curve : ℂ → ℂ),
            Filter.Tendsto u1_curve reAtTop (nhds (v m.1 j)) ∧
            Filter.Tendsto c1_curve reAtTop (nhds (c N m.1)) ∧
            ∀ᶠ t_last : ℂ in reAtTop,
              let v_new : Fin (m.1 + 1) → ℂ :=
                Fin.snoc (u1_curve t_last) (t_last + c1_curve t_last)
              IsExactBetheRoot η ξ_plus ξ_minus (Fin.snoc t t_last) v_new ∧
              ExactBetheRegular η ξ_plus ξ_minus (Fin.snoc t t_last) v_new ∧
              (fderiv ℂ (exactBetheResidual η ξ_plus ξ_minus (Fin.snoc t t_last))
                v_new).IsInvertible := fun m j ↦
        exactBethe_singleDiv_persist η ξ_plus ξ_minus hη t (v m.1 j)
          (hv_exact m.1 j).1 (hv_exact m.1 j).2.1 (hv_exact m.1 j).2.2
          (c N m.1) (hbc N m.1) (hlim_c N m.1)
      choose u1_curve c1_curve hu1_lim hc1_lim hu1_ev using hs_all
      let v_cand : ℂ → ∀ M : ℕ, asymptoticBranchIndex (N + 1) M → Fin M → ℂ :=
        fun t_last M ↦
          match M with
          | 0 => fun _ ↦ Fin.elim0
          | m + 1 =>
            if h : m < N + 1 then
              Sum.elim (fun i ↦ u_curve ⟨m, h⟩ i t_last)
                (fun j ↦ Fin.snoc (u1_curve ⟨m, h⟩ j t_last)
                  (t_last + c1_curve ⟨m, h⟩ j t_last))
            else
              fun p ↦
                (isEmpty_asymptoticBranchIndex_of_lt (N := N + 1) (M := m + 1)
                  (by omega)).elim p
      have hstep_m : ∀ m : Fin (N + 1), ∀ᶠ t_last : ℂ in reAtTop,
          (∀ p : asymptoticBranchIndex (N + 1) (m.1 + 1),
            IsExactBetheRoot η ξ_plus ξ_minus (Fin.snoc t t_last)
              (v_cand t_last (m.1 + 1) p) ∧
            ExactBetheRegular η ξ_plus ξ_minus (Fin.snoc t t_last)
              (v_cand t_last (m.1 + 1) p) ∧
            (fderiv ℂ (exactBetheResidual η ξ_plus ξ_minus (Fin.snoc t t_last))
              (v_cand t_last (m.1 + 1) p)).IsInvertible) ∧
          LinearIndependent ℂ (fun p : asymptoticBranchIndex (N + 1) (m.1 + 1) ↦
            offShellBetheState η ξ_minus (Fin.snoc t t_last)
              (v_cand t_last (m.1 + 1) p)) ∧
          Submodule.span ℂ (Set.range (fun p : asymptoticBranchIndex (N + 1) (m.1 + 1) ↦
            offShellBetheState η ξ_minus (Fin.snoc t t_last)
              (v_cand t_last (m.1 + 1) p))) =
            magnonSector (N + 1) (m.1 + 1) := by
        intro m
        have hs_basis := (asymptotic_completeness_step_of_tendsto η ξ_minus hη N (m.1 + 1)
          (Nat.succ_pos m.1) t (v (m.1 + 1)) (v m.1) (fun _ ↦ c N m.1)
          (u_curve m) (u1_curve m) (c1_curve m)
          (hu_lim m) (hu1_lim m) (hc1_lim m)
          (hv_basis (m.1 + 1)).1 (hv_basis (m.1 + 1)).2
          (hv_basis m.1).1 (hv_basis m.1).2).2.2.2
        have hz_m := Filter.eventually_all.mpr (hu_ev m)
        have hs_m := Filter.eventually_all.mpr (hu1_ev m)
        filter_upwards [hz_m, hs_m, hs_basis] with t_last hzt hst hbs
        have hv_eq : v_cand t_last (m.1 + 1) =
            Sum.elim (fun i ↦ u_curve m i t_last)
              (fun j ↦ Fin.snoc (u1_curve m j t_last)
                (t_last + c1_curve m j t_last)) := by
          rcases m with ⟨m', hm'⟩
          dsimp only [v_cand]
          simp only [hm', ↓reduceDIte]
          rfl
        refine ⟨fun p ↦ ?_, ?_⟩
        · rw [hv_eq]
          cases p with
          | inl i => exact hzt i
          | inr j => exact hst j
        · have heq : (fun p : asymptoticBranchIndex (N + 1) (m.1 + 1) ↦
              offShellBetheState η ξ_minus (Fin.snoc t t_last)
                (v_cand t_last (m.1 + 1) p)) =
              fun p ↦ Sum.elim
                (fun i t_last ↦ offShellBetheState η ξ_minus (Fin.snoc t t_last)
                  (u_curve m i t_last))
                (fun j t_last ↦ offShellBetheState η ξ_minus (Fin.snoc t t_last)
                  (Fin.snoc (u1_curve m j t_last)
                    (t_last + c1_curve m j t_last))) p t_last := by
            ext p
            rw [hv_eq]
            cases p <;> rfl
          rw [heq]
          exact hbs
      have hall : ∀ᶠ t_last : ℂ in reAtTop,
          InAsymptoticSector (Fin.snoc t t_last) ∧
          GenericOneMagnonParams η ξ_minus (Fin.snoc t t_last) ∧
          ∀ m : Fin (N + 1),
            (∀ p : asymptoticBranchIndex (N + 1) (m.1 + 1),
              IsExactBetheRoot η ξ_plus ξ_minus (Fin.snoc t t_last)
                (v_cand t_last (m.1 + 1) p) ∧
              ExactBetheRegular η ξ_plus ξ_minus (Fin.snoc t t_last)
                (v_cand t_last (m.1 + 1) p) ∧
              (fderiv ℂ (exactBetheResidual η ξ_plus ξ_minus (Fin.snoc t t_last))
                (v_cand t_last (m.1 + 1) p)).IsInvertible) ∧
            LinearIndependent ℂ (fun p : asymptoticBranchIndex (N + 1) (m.1 + 1) ↦
              offShellBetheState η ξ_minus (Fin.snoc t t_last)
                (v_cand t_last (m.1 + 1) p)) ∧
            Submodule.span ℂ (Set.range (fun p : asymptoticBranchIndex (N + 1) (m.1 + 1) ↦
              offShellBetheState η ξ_minus (Fin.snoc t t_last)
                (v_cand t_last (m.1 + 1) p))) =
              magnonSector (N + 1) (m.1 + 1) :=
        (eventually_inAsymptoticSector_snoc t ht_sec).and
          ((eventually_genericOneMagnonParams_snoc η ξ_minus t ht_gen).and
            (Filter.eventually_all.mpr hstep_m))
      obtain ⟨t_last, ht'_sec, ht'_gen, hm_all⟩ := hall.exists
      have hv'_exact : ∀ (M : ℕ) (p : asymptoticBranchIndex (N + 1) M),
          IsExactBetheRoot η ξ_plus ξ_minus (Fin.snoc t t_last) (v_cand t_last M p) ∧
          ExactBetheRegular η ξ_plus ξ_minus (Fin.snoc t t_last) (v_cand t_last M p) ∧
          (fderiv ℂ (exactBetheResidual η ξ_plus ξ_minus (Fin.snoc t t_last))
            (v_cand t_last M p)).IsInvertible := by
        intro M p
        cases M with
        | zero =>
          exact ⟨fun j ↦ Fin.elim0 j,
            exactBetheRegular_zero η ξ_plus ξ_minus (Fin.snoc t t_last) (v_cand t_last 0 p),
            isInvertible_fderiv_exactBetheResidual_zero η ξ_plus ξ_minus
              (Fin.snoc t t_last) (v_cand t_last 0 p)⟩
        | succ M' =>
          by_cases hlt : M' < N + 1
          · exact (hm_all ⟨M', hlt⟩).1 p
          · exact (isEmpty_asymptoticBranchIndex_of_lt (N := N + 1) (M := M' + 1)
              (by omega)).elim p
      have hm_mags : ∀ M : ℕ,
          LinearIndependent ℂ (fun p : asymptoticBranchIndex (N + 1) M ↦
            offShellBetheState η ξ_minus (Fin.snoc t t_last) (v_cand t_last M p)) ∧
          Submodule.span ℂ (Set.range (fun p : asymptoticBranchIndex (N + 1) M ↦
            offShellBetheState η ξ_minus (Fin.snoc t t_last) (v_cand t_last M p))) =
            magnonSector (N + 1) M := by
        intro M
        cases M with
        | zero => exact zero_sector_basis η ξ_minus (N + 1) (Fin.snoc t t_last) (v_cand t_last 0)
        | succ M' =>
          by_cases hlt : M' < N + 1
          · exact (hm_all ⟨M', hlt⟩).2
          · exact gt_sector_basis η ξ_minus (by omega) (Fin.snoc t t_last)
              (v_cand t_last (M' + 1))
      exact ⟨Fin.snoc t t_last, v_cand t_last, ht'_sec, ht'_gen, hv'_exact, hm_mags⟩
  refine ⟨c, w, fun n m ↦ ⟨hw0 n m, hbc n m, hwc n m, hwSq n m, hlim_c n m, ?_⟩, fun N ↦ ?_⟩
  · intro t v hv
    rw [isExactBetheRoot_iff] at hv
    refine ⟨Fin.snoc (betheRHS η v) (Complex.exp η ^ (4 * m)), fun j ↦ ?_⟩
    have hbethe := bethe_limit_single_divergence η ξ_plus ξ_minus (c n m) (w n m)
      (Complex.exp η) (hwc n m) rfl t v
    rw [reAtTop_def]
    induction j using Fin.lastCases with
    | last =>
      have hlhs := hbethe.2.1
      rw [heq1 n m] at hlhs
      exact ⟨by simpa [Fin.snoc_last] using hlhs, by simpa [Fin.snoc_last] using hbethe.2.2⟩
    | cast k =>
      have hkeq : exactBetheLHS η ξ_plus ξ_minus t v k = betheRHS η v k := hv k
      exact ⟨by simpa [Fin.snoc_castSucc, hkeq] using (hbethe.1 k).1,
        by simpa [Fin.snoc_castSucc] using (hbethe.1 k).2⟩
  · obtain ⟨t, v, ht_sec, ht_gen, hv_exact, hv_basis⟩ := hexact N
    refine ⟨t, v, ht_sec, ht_gen, fun M i ↦ ?_,
      fun M ↦ ⟨card_asymptoticBranchIndex N M, (hv_basis M).1, (hv_basis M).2⟩,
      global_basis_of_sector_bases η ξ_minus N t v hv_basis⟩
    obtain ⟨hroot, hreg, _⟩ := hv_exact M i
    refine ⟨hroot, hreg, (hv_basis M).1.ne_zero i, fun u hu hu_poles ↦ ?_⟩
    exact transferMatrix_onShellBetheState_of_isExactBetheRoot η u ξ_plus ξ_minus t (v M i)
      hu (fun j ↦ (hreg.1 j).1) (fun j ↦ (hreg.1 j).2.1)
      (fun j ↦ (hreg.1 j).2.2.2.1) (fun j ↦ (hreg.1 j).2.2.2.2)
      (fun j i' ↦ (hreg.2.1 j i').1) (fun j i' ↦ (hreg.2.1 j i').2)
      (fun j ↦ (hu_poles j).1) (fun j ↦ (hu_poles j).2.1)
      (fun j ↦ (hu_poles j).2.2.1) (fun j ↦ (hu_poles j).2.2.2.1)
      (fun j ↦ (hu_poles j).2.2.2.2)
      (fun i' j hne ↦ (hreg.2.2 i' j hne).1) (fun i' j hne ↦ (hreg.2.2 i' j hne).2.1)
      (fun i' j hne ↦ (hreg.2.2 i' j hne).2.2.1) (fun i' j hne ↦ (hreg.2.2 i' j hne).2.2.2.1)
      (fun i' j hne ↦ (hreg.2.2 i' j hne).2.2.2.2) hroot

/-- Non-vacuity witness: the generic non-singularity hypotheses of
`asymptotic_completeness_of_betheBranches` are jointly inhabited at $\eta = 1, \xi_+ = 1/2,
\xi_- = 0$, giving complete finite-$t$ exact Bethe eigenvector bases on `SpinChainHilbert N`
for every $N$. -/
theorem asymptotic_completeness_nonsingular_inhabited :
    b (1 : ℂ) ≠ 0 ∧
      (∀ n m : ℕ, Complex.exp (1 : ℂ) ^ (4 * m + 2) ≠
        Complex.exp (2 * (1 / 2 : ℂ) + 2 * (0 : ℂ)) * Complex.exp (1 : ℂ) ^ (2 * n + 2)) ∧
      (∀ n m : ℕ, Complex.exp (1 : ℂ) ^ (4 * m + 2) ≠
        Complex.exp (2 * (1 / 2 : ℂ) + 2 * (0 : ℂ)) * Complex.exp (1 : ℂ) ^ (2 * n)) := by
  refine ⟨b_ne_zero_of_re_ne_zero (by simp), ?_, ?_⟩
  · intro n m h
    have h1 : (2 * (1 / 2 : ℂ) + 2 * (0 : ℂ)) = 1 := by norm_num
    rw [h1, ← pow_succ'] at h
    have hn := congrArg norm h
    simp only [norm_pow, Complex.norm_exp, Complex.one_re, ← Real.exp_nat_mul, mul_one] at hn
    have heq : ((4 * m + 2 : ℕ) : ℝ) = ((2 * n + 3 : ℕ) : ℝ) := Real.exp_injective hn
    have hnat : 4 * m + 2 = 2 * n + 3 := by exact_mod_cast heq
    omega
  · intro n m h
    have h1 : (2 * (1 / 2 : ℂ) + 2 * (0 : ℂ)) = 1 := by norm_num
    rw [h1, ← pow_succ'] at h
    have hn := congrArg norm h
    simp only [norm_pow, Complex.norm_exp, Complex.one_re, ← Real.exp_nat_mul, mul_one] at hn
    have heq : ((4 * m + 2 : ℕ) : ℝ) = ((2 * n + 1 : ℕ) : ℝ) := Real.exp_injective hn
    have hnat : 4 * m + 2 = 2 * n + 1 := by exact_mod_cast heq
    omega

end Papers.arxiv_1709_07416
