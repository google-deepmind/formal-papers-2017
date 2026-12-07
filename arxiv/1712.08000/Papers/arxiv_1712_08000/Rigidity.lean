module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuangjian Guo, Xiaohui Zhang, Shengxiang
   Wang, "The construction and deformation of BiHom-Novikov agebras", arXiv:1712.08000v1,
   https://arxiv.org/abs/1712.08000, DOI: https://doi.org/10.1016/j.geomphys.2018.06.011.
   Original paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1712_08000.Deformations

/-!
# Analytical Rigidity of Regular BiHom-Novikov Algebras (Theorem 4.9)

This module formalizes **Theorem 4.9** of Shuangjian Guo, Xiaohui Zhang, and Shengxiang Wang,
*The construction and deformation of BiHom-Novikov algebras* (`arXiv:1712.08000v1`):

- Formal power-series gauge composition (`seriesCompose`), elementary gauge transformations
  `ψ_n = id - f_n t^n` and their geometric-series inverses `ψ_n⁻¹ = ∑_{m≥0} f_n^m t^{mn}`
  (`singleStepMap`, `singleStepInv`), and gauge conjugation of formal deformations
  (`conjugateBracket`).
- Order-by-order coboundary elimination and infinite composition yielding
  `IsRegularBiHomNovikov.analyticallyRigid_of_trivialSecondCohomology`: if `H²_{α,β}(A, A) = 0`,
  then every 1-parameter formal deformation of `(A, μ, α, β)` is equivalent to the null
  deformation.

## Main declarations

- `seriesCompose` / `singleStepMap` / `singleStepInv` / `conjugateBracket`: private formal
  power-series gauge composition, elementary gauge automorphisms `ψ_n = id - f_n t^n`, and
  conjugated deformations.
- `RigidityStepState`: order-by-order inductive state eliminating deformation coefficients `μ_i`
  for `1 ≤ i ≤ k`.
- `IsRegularBiHomNovikov.analyticallyRigid_of_trivialSecondCohomology` (Theorem 4.9): if
  `H²_{α,β}(A, A) = 0`, then every 1-parameter formal deformation of `(A, μ, α, β)` is
  equivalent to the null deformation.

## Source correspondence

- `Theorem 4.9` (`main.tex:744-774`) ->
  `IsRegularBiHomNovikov.analyticallyRigid_of_trivialSecondCohomology`

## Formalization notes

- Formalized using the canonical coboundary operators and `G_0 = μ` formal-deformation convention
  from `Deformations.lean` (omitting the inconsistent `α⁻¹β` copy-paste twist appearing in
  `main.tex:758-773`; see `README.md` `## Formalization Notes`).
-/

public section

open scoped PowerSeries

namespace Papers.arxiv_1712_08000

section Rigidity

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

private noncomputable def seriesCompose (ψ φ : ℕ → A →ₗ[R] A) : ℕ → A →ₗ[R] A :=
  fun n ↦ ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, ψ ij.1 ∘ₗ φ ij.2

private theorem seriesLinearMap_seriesCompose (ψ φ : ℕ → A →ₗ[R] A)
    (x : FormalSeriesModule R A) :
    FormalSeriesModule.seriesLinearMap (seriesCompose ψ φ) x =
      FormalSeriesModule.seriesLinearMap ψ (FormalSeriesModule.seriesLinearMap φ x) := by
  ext n
  simp only [FormalSeriesModule.coeff_seriesLinearMap, seriesCompose, LinearMap.sum_apply,
    LinearMap.comp_apply, map_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [← Finset.sum_sigma (f := fun p : Σ _ : ℕ, ℕ ↦ ψ p.2 (φ (p.1 - p.2) (x.coeff (n - p.1)))),
    ← Finset.sum_sigma (f := fun q : Σ _ : ℕ, ℕ ↦ ψ q.1 (φ q.2 (x.coeff (n - q.1 - q.2))))]
  refine Finset.sum_bij (fun p _ ↦ (⟨p.2, p.1 - p.2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hp ⊢
    dsimp only
    exact ⟨by omega, by omega⟩
  · intro p₁ hp₁ p₂ hp₂ h
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hp₁ hp₂
    simp only [Sigma.mk.injEq, heq_eq_eq] at h
    rcases p₁ with ⟨a₁, b₁⟩
    rcases p₂ with ⟨a₂, b₂⟩
    dsimp only at hp₁ hp₂ h
    congr 1 <;> omega
  · intro q hq
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hq
    refine ⟨⟨q.1 + q.2, q.1⟩, ?_, ?_⟩
    · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range]
      dsimp only
      exact ⟨by omega, by omega⟩
    · simp
  · intro p hp
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hp
    have hsub : n - p.1 = n - p.2 - (p.1 - p.2) := by omega
    rw [hsub]

private theorem seriesCompose_id_left (φ : ℕ → A →ₗ[R] A) :
    seriesCompose (fun n ↦ if n = 0 then LinearMap.id else 0) φ = φ := by
  ext n x
  simp only [seriesCompose, LinearMap.sum_apply, LinearMap.comp_apply]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk; simp [hk]
  · simp

private noncomputable def singleStepMap (n : ℕ) (f : A →ₗ[R] A) : ℕ → A →ₗ[R] A :=
  fun k ↦ if k = 0 then LinearMap.id else if k = n then -f else 0

private noncomputable def singleStepInv (n : ℕ) (f : A →ₗ[R] A) : ℕ → A →ₗ[R] A := by
  classical
  exact fun k ↦ if ∃ m : ℕ, k = m * n then f ^ (k / n) else 0

private theorem singleStep_left_inv {n : ℕ} (hn : 1 ≤ n) (f : A →ₗ[R] A) :
    seriesCompose (singleStepInv n f) (singleStepMap n f) =
      fun k ↦ if k = 0 then LinearMap.id else 0 := by
  classical
  ext k x
  simp only [seriesCompose, singleStepInv, singleStepMap, LinearMap.sum_apply,
    LinearMap.comp_apply]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  by_cases hk0 : k = 0
  · subst hk0; simp
  · simp only [hk0, ↓reduceIte, LinearMap.zero_apply]
    by_cases hkn : k < n
    · apply Finset.sum_eq_zero
      intro j hj
      have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      by_cases hkj0 : k - j = 0
      · have hj0 : j ≠ 0 := by omega
        have hnot : ¬ ∃ m : ℕ, j = m * n := by
          rintro ⟨m, rfl⟩
          rcases Nat.eq_zero_or_pos m with rfl | hm
          · exact hj0 (Nat.zero_mul n)
          · have : 1 * n ≤ m * n := Nat.mul_le_mul_right n hm
            omega
        simp [hnot]
      · have hkjn : k - j ≠ n := by omega
        simp [hkj0, hkjn]
    · have hsub : n ≤ k := by omega
      have hn0 : n ≠ 0 := by omega
      have hne_kn : k - n ≠ k := by omega
      rw [← Finset.add_sum_erase (Finset.range (k + 1)) _
          (Finset.mem_range.mpr (by omega : k < k + 1)),
        ← Finset.add_sum_erase ((Finset.range (k + 1)).erase k) _
          (Finset.mem_erase.mpr ⟨hne_kn, Finset.mem_range.mpr (by omega : k - n < k + 1)⟩)]
      have hother : ∑ j ∈ ((Finset.range (k + 1)).erase k).erase (k - n),
          ((if ∃ m : ℕ, j = m * n then f ^ (j / n) else 0)
            ((if k - j = 0 then LinearMap.id else if k - j = n then -f else 0) x)) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_range] at hj
        have hkj0 : k - j ≠ 0 := by omega
        have hkjn : k - j ≠ n := by omega
        simp [hkj0, hkjn]
      rw [hother, add_zero]
      have hkn_sub : k - (k - n) = n := by omega
      simp only [Nat.sub_self, ↓reduceIte, LinearMap.id_apply, hkn_sub, hn0, LinearMap.neg_apply,
        map_neg]
      by_cases hexk : ∃ m : ℕ, k = m * n
      · rcases hexk with ⟨m, rfl⟩
        have hm1 : 1 ≤ m := by
          rcases Nat.eq_zero_or_pos m with rfl | hm
          · simp at hk0
          · exact hm
        have hex_sub : ∃ m' : ℕ, m * n - n = m' * n := ⟨m - 1, by
          cases m with
          | zero => simp at hm1
          | succ m' => simp [Nat.succ_mul]⟩
        simp only [(⟨m, rfl⟩ : ∃ m', m * n = m' * n), hex_sub, ↓reduceIte]
        have hdiv1 : m * n / n = m := Nat.mul_div_cancel m (by omega)
        have hdiv2 : (m * n - n) / n = m - 1 := by
          rw [← Nat.sub_one_mul, Nat.mul_div_cancel _ (by omega)]
        rw [hdiv1, hdiv2]
        cases m with
        | zero => simp at hm1
        | succ m' =>
          simp only [Nat.add_sub_cancel, pow_succ, mul_apply_eq_comp]
          exact add_neg_cancel ((f ^ m') (f x))
      · have hex_sub : ¬ ∃ m' : ℕ, k - n = m' * n := by
          rintro ⟨m', hm'⟩
          exact hexk ⟨m' + 1, by rw [Nat.succ_mul]; omega⟩
        simp [hexk, hex_sub]

private theorem singleStep_right_inv {n : ℕ} (hn : 1 ≤ n) (f : A →ₗ[R] A) :
    seriesCompose (singleStepMap n f) (singleStepInv n f) =
      fun k ↦ if k = 0 then LinearMap.id else 0 := by
  classical
  ext k x
  simp only [seriesCompose, singleStepMap, singleStepInv, LinearMap.sum_apply,
    LinearMap.comp_apply]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  by_cases hk0 : k = 0
  · subst hk0; simp
  · simp only [hk0, ↓reduceIte, LinearMap.zero_apply]
    by_cases hkn : k < n
    · rw [Finset.sum_eq_single 0]
      · have hnot : ¬ ∃ m : ℕ, k = m * n := by
          rintro ⟨m, rfl⟩
          rcases Nat.eq_zero_or_pos m with rfl | hm
          · exact hk0 (Nat.zero_mul n)
          · have : 1 * n ≤ m * n := Nat.mul_le_mul_right n hm
            omega
        simp [hnot]
      · intro j hj hj0
        have hjn : j ≠ n := by have := Finset.mem_range.mp hj; omega
        simp [hj0, hjn]
      · intro h0; exact (h0 (Finset.mem_range.mpr (by omega))).elim
    · have hn0 : n ≠ 0 := by omega
      rw [← Finset.add_sum_erase (Finset.range (k + 1)) _
          (Finset.mem_range.mpr (by omega : 0 < k + 1)),
        ← Finset.add_sum_erase ((Finset.range (k + 1)).erase 0) _
          (Finset.mem_erase.mpr ⟨hn0, Finset.mem_range.mpr (by omega : n < k + 1)⟩)]
      have hrest : ∑ j ∈ ((Finset.range (k + 1)).erase 0).erase n,
          ((if j = 0 then LinearMap.id else if j = n then -f else 0)
            ((if ∃ m : ℕ, k - j = m * n then f ^ ((k - j) / n) else 0) x)) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        rw [Finset.mem_erase, Finset.mem_erase] at hj
        simp [hj.1, hj.2.1]
      rw [hrest, add_zero]
      simp only [↓reduceIte, LinearMap.id_apply, hn0, LinearMap.neg_apply]
      by_cases hexk : ∃ m : ℕ, k = m * n
      · rcases hexk with ⟨m, rfl⟩
        have hm1 : 1 ≤ m := by
          rcases Nat.eq_zero_or_pos m with rfl | hm
          · simp at hk0
          · exact hm
        have hex_sub : ∃ m' : ℕ, m * n - n = m' * n := ⟨m - 1, by
          cases m with
          | zero => simp at hm1
          | succ m' => simp [Nat.succ_mul]⟩
        simp only [Nat.sub_zero, (⟨m, rfl⟩ : ∃ m', m * n = m' * n), hex_sub, ↓reduceIte]
        have hdiv1 : m * n / n = m := Nat.mul_div_cancel m (by omega)
        have hdiv2 : (m * n - n) / n = m - 1 := by
          rw [← Nat.sub_one_mul, Nat.mul_div_cancel _ (by omega)]
        rw [hdiv1, hdiv2]
        cases m with
        | zero => simp at hm1
        | succ m' =>
          simp only [Nat.add_sub_cancel, pow_succ', mul_apply_eq_comp]
          exact add_neg_cancel (f ((f ^ m') x))
      · have hex_sub : ¬ ∃ m' : ℕ, k - n = m' * n := by
          rintro ⟨m', hm'⟩
          exact hexk ⟨m' + 1, by rw [Nat.succ_mul]; omega⟩
        simp [hexk, hex_sub]

private theorem singleStepMap_cochain {α β f : A →ₗ[R] A} (hf : IsBiHomCochain1 α β f)
    (n k : ℕ) :
    IsBiHomCochain1 α β (singleStepMap n f k) := by
  unfold singleStepMap
  split_ifs
  · exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  · exact ⟨fun x ↦ by simp [hf.1], fun x ↦ by simp [hf.2]⟩
  · exact ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩

private theorem singleStepInv_cochain {α β f : A →ₗ[R] A} (hf : IsBiHomCochain1 α β f)
    (n k : ℕ) :
    IsBiHomCochain1 α β (singleStepInv n f k) := by
  classical
  unfold singleStepInv
  split_ifs
  · induction k / n with
    | zero => exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
    | succ m ih =>
      exact ⟨fun x ↦ by simp [pow_succ', hf.1, ih.1],
        fun x ↦ by simp [pow_succ', hf.2, ih.2]⟩
  · exact ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩

private theorem seriesCompose_cochain {α β : A →ₗ[R] A} {ψ φ : ℕ → A →ₗ[R] A}
    (hψ : ∀ k, IsBiHomCochain1 α β (ψ k)) (hφ : ∀ k, IsBiHomCochain1 α β (φ k)) (n : ℕ) :
    IsBiHomCochain1 α β (seriesCompose ψ φ n) :=
  ⟨fun x ↦ by
     simp only [seriesCompose, LinearMap.sum_apply, LinearMap.comp_apply, map_sum,
       (hψ _).1, (hφ _).1],
   fun x ↦ by
     simp only [seriesCompose, LinearMap.sum_apply, LinearMap.comp_apply, map_sum,
       (hψ _).2, (hφ _).2]⟩

private theorem coeff_C_smul (r : R) (s : FormalSeriesModule R A) (k : ℕ) :
    ((PowerSeries.C r : R⟦X⟧) • s).coeff k = r • s.coeff k := by
  rw [FormalSeriesModule.coeff_smul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_eq_single 0]
  · simp [PowerSeries.coeff_C]
  · intro j _ hj; simp [PowerSeries.coeff_C, hj]
  · simp

private noncomputable def conjugateBracket (ψInv ψ : ℕ → A →ₗ[R] A)
    (G : ℕ → A →ₗ[R] A →ₗ[R] A) : ℕ → A →ₗ[R] A →ₗ[R] A :=
  fun k ↦
    { toFun := fun x ↦
        { toFun := fun y ↦
            (FormalSeriesModule.seriesLinearMap ψInv
              (FormalSeriesModule.formalBracket G
                (FormalSeriesModule.seriesLinearMap ψ (FormalSeriesModule.inl x))
                (FormalSeriesModule.seriesLinearMap ψ (FormalSeriesModule.inl y)))).coeff k
          map_add' := fun y₁ y₂ ↦ by simp [map_add]
          map_smul' := fun r y ↦ by
            have h : (FormalSeriesModule.inl (r • y) : FormalSeriesModule R A) =
                (PowerSeries.C r : R⟦X⟧) • FormalSeriesModule.inl y := by
              ext m
              rw [coeff_C_smul]
              by_cases hm : m = 0 <;> simp [hm]
            rw [h, map_smul, map_smul, map_smul, coeff_C_smul, RingHom.id_apply] }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by simp [map_add]
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by
        dsimp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply]
        have h : (FormalSeriesModule.inl (r • x) : FormalSeriesModule R A) =
            (PowerSeries.C r : R⟦X⟧) • FormalSeriesModule.inl x := by
          ext m
          rw [coeff_C_smul]
          by_cases hm : m = 0 <;> simp [hm]
        rw [h, map_smul, map_smul, LinearMap.smul_apply, map_smul, coeff_C_smul] }

private theorem seriesLinearMap_congr_of_le {φ φ' : ℕ → A →ₗ[R] A}
    (x : FormalSeriesModule R A) {N n : ℕ} (hn : n ≤ N) (hφ : ∀ k ≤ N, φ k = φ' k) :
    (FormalSeriesModule.seriesLinearMap φ x).coeff n =
      (FormalSeriesModule.seriesLinearMap φ' x).coeff n := by
  simp only [FormalSeriesModule.coeff_seriesLinearMap]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  rw [hφ ij.1 (by omega)]

private theorem seriesCompose_singleStep_congr {φ : ℕ → A →ₗ[R] A} {m : ℕ} (f : A →ₗ[R] A)
    {k : ℕ} (hk : k ≤ m) :
    seriesCompose φ (singleStepMap (m + 1) f) k = φ k := by
  ext x
  simp only [seriesCompose, singleStepMap, LinearMap.sum_apply, LinearMap.comp_apply]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_eq_single k]
  · simp
  · intro j hj hjk
    have hkj0 : k - j ≠ 0 := by have := Finset.mem_range.mp hj; omega
    have hkjm : k - j ≠ m + 1 := by omega
    simp [hkj0, hkjm]
  · simp

private theorem seriesCompose_singleStepInv_congr {ψ : ℕ → A →ₗ[R] A} {m : ℕ} (f : A →ₗ[R] A)
    {k : ℕ} (hk : k ≤ m) :
    seriesCompose (singleStepInv (m + 1) f) ψ k = ψ k := by
  classical
  ext x
  simp only [seriesCompose, singleStepInv, LinearMap.sum_apply, LinearMap.comp_apply]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_eq_single 0]
  · simp
  · intro j hj hj0
    have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hnot : ¬ ∃ q : ℕ, j = q * (m + 1) := by
      rintro ⟨q, rfl⟩
      rcases Nat.eq_zero_or_pos q with rfl | hq
      · exact hj0 (Nat.zero_mul (m + 1))
      · have : 1 * (m + 1) ≤ q * (m + 1) := Nat.mul_le_mul_right (m + 1) hq
        omega
    simp [hnot]
  · simp

private theorem formalBracket_conjugate (ψInv ψ : ℕ → A →ₗ[R] A)
    (G : ℕ → A →ₗ[R] A →ₗ[R] A) (x y : FormalSeriesModule R A) :
    FormalSeriesModule.formalBracket (conjugateBracket ψInv ψ G) x y =
      FormalSeriesModule.seriesLinearMap ψInv
        (FormalSeriesModule.formalBracket G
          (FormalSeriesModule.seriesLinearMap ψ x)
          (FormalSeriesModule.seriesLinearMap ψ y)) := by
  ext n
  have h1 := FormalSeriesModule.coeff_formalBracket_congr_of_le
    (μ := conjugateBracket ψInv ψ G) (le_refl n)
    (fun k hk ↦ (FormalSeriesModule.coeff_trunc_of_le hk x).symm)
    (fun k hk ↦ (FormalSeriesModule.coeff_trunc_of_le hk y).symm)
  have h2 : (FormalSeriesModule.seriesLinearMap ψInv
        (FormalSeriesModule.formalBracket G
          (FormalSeriesModule.seriesLinearMap ψ x)
          (FormalSeriesModule.seriesLinearMap ψ y))).coeff n =
      (FormalSeriesModule.seriesLinearMap ψInv
        (FormalSeriesModule.formalBracket G
          (FormalSeriesModule.seriesLinearMap ψ (FormalSeriesModule.trunc n x))
          (FormalSeriesModule.seriesLinearMap ψ (FormalSeriesModule.trunc n y)))).coeff n := by
    simp only [FormalSeriesModule.coeff_seriesLinearMap]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    have hij' := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    congr 1
    refine FormalSeriesModule.coeff_formalBracket_congr_of_le (le_refl ij.2) ?_ ?_
    · intro k hk
      simp only [FormalSeriesModule.coeff_seriesLinearMap]
      refine Finset.sum_congr rfl fun ab hab ↦ ?_
      have hab' := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      rw [FormalSeriesModule.coeff_trunc_of_le (by omega)]
    · intro k hk
      simp only [FormalSeriesModule.coeff_seriesLinearMap]
      refine Finset.sum_congr rfl fun ab hab ↦ ?_
      have hab' := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      rw [FormalSeriesModule.coeff_trunc_of_le (by omega)]
  rw [h1, h2, FormalSeriesModule.trunc_def, FormalSeriesModule.trunc_def]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    Finset.smul_sum, FormalSeriesModule.coeff_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 3
  ext m
  rw [FormalSeriesModule.coeff_formalBracket_inl]
  rfl

private theorem seriesLinearMap_id_of_eq {φ : ℕ → A →ₗ[R] A}
    (h : φ = fun k ↦ if k = 0 then LinearMap.id else 0) (z : FormalSeriesModule R A) :
    FormalSeriesModule.seriesLinearMap φ z = z := by
  subst h
  ext n
  rw [FormalSeriesModule.coeff_seriesLinearMap,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk; simp [hk]
  · simp

private theorem conjugateBracket_isFormalDeformation {μ : A →ₗ[R] A →ₗ[R] A} {α β : A →ₗ[R] A}
    {G : ℕ → A →ₗ[R] A →ₗ[R] A} (hG : IsFormalDeformation μ α β G)
    {ψInv ψ : ℕ → A →ₗ[R] A}
    (hinv2 : seriesCompose ψ ψInv = fun k ↦ if k = 0 then LinearMap.id else 0)
    (hψInv0 : ψInv 0 = LinearMap.id) (hψ0 : ψ 0 = LinearMap.id)
    (hψInv_c : ∀ k, IsBiHomCochain1 α β (ψInv k)) (hψ_c : ∀ k, IsBiHomCochain1 α β (ψ k)) :
    IsFormalDeformation μ α β (conjugateBracket ψInv ψ G) := by
  have hL_inv2 : ∀ x : FormalSeriesModule R A,
      FormalSeriesModule.seriesLinearMap ψ (FormalSeriesModule.seriesLinearMap ψInv x) = x := by
    intro x
    rw [← seriesLinearMap_seriesCompose]
    exact seriesLinearMap_id_of_eq hinv2 x
  have hcomm_α : ∀ (φ : ℕ → A →ₗ[R] A), (∀ k, IsBiHomCochain1 α β (φ k)) →
      ∀ x : FormalSeriesModule R A,
        constantSeriesMap α (FormalSeriesModule.seriesLinearMap φ x) =
          FormalSeriesModule.seriesLinearMap φ (constantSeriesMap α x) := by
    intro φ hφ x
    ext n
    simp only [coeff_constantSeriesMap, FormalSeriesModule.coeff_seriesLinearMap, map_sum,
      (hφ _).1]
  have hcomm_β : ∀ (φ : ℕ → A →ₗ[R] A), (∀ k, IsBiHomCochain1 α β (φ k)) →
      ∀ x : FormalSeriesModule R A,
        constantSeriesMap β (FormalSeriesModule.seriesLinearMap φ x) =
          FormalSeriesModule.seriesLinearMap φ (constantSeriesMap β x) := by
    intro φ hφ x
    ext n
    simp only [coeff_constantSeriesMap, FormalSeriesModule.coeff_seriesLinearMap, map_sum,
      (hφ _).2]
  have hψ_α := hcomm_α ψ hψ_c
  have hψ_β := hcomm_β ψ hψ_c
  refine
    { zero_eq := by
        ext x y
        change (FormalSeriesModule.seriesLinearMap ψInv
          (FormalSeriesModule.formalBracket G
            (FormalSeriesModule.seriesLinearMap ψ (FormalSeriesModule.inl x))
            (FormalSeriesModule.seriesLinearMap ψ (FormalSeriesModule.inl y)))).coeff 0 = μ x y
        simp [FormalSeriesModule.coeff_seriesLinearMap, FormalSeriesModule.coeff_formalBracket,
          hψInv0, hψ0, hG.zero_eq]
      cochain := fun i ↦
        ⟨fun x y ↦ by
           change α ((FormalSeriesModule.seriesLinearMap ψInv
             (FormalSeriesModule.formalBracket G
               (FormalSeriesModule.seriesLinearMap ψ (FormalSeriesModule.inl x))
               (FormalSeriesModule.seriesLinearMap ψ (FormalSeriesModule.inl y)))).coeff i) =
             (FormalSeriesModule.seriesLinearMap ψInv
               (FormalSeriesModule.formalBracket G
                 (FormalSeriesModule.seriesLinearMap ψ (FormalSeriesModule.inl (α x)))
                 (FormalSeriesModule.seriesLinearMap ψ (FormalSeriesModule.inl (α y))))).coeff i
           have hα_inl : FormalSeriesModule.inl (α x) =
               constantSeriesMap α (FormalSeriesModule.inl x) := by
             ext m; by_cases hm : m = 0 <;> simp [hm]
           have hα_inly : FormalSeriesModule.inl (α y) =
               constantSeriesMap α (FormalSeriesModule.inl y) := by
             ext m; by_cases hm : m = 0 <;> simp [hm]
           rw [hα_inl, hα_inly, ← hψ_α, ← hψ_α,
             ← hG.bihom_novikov.map_mul_left, ← hcomm_α ψInv hψInv_c, coeff_constantSeriesMap],
         fun x y ↦ by
           change β ((FormalSeriesModule.seriesLinearMap ψInv
             (FormalSeriesModule.formalBracket G
               (FormalSeriesModule.seriesLinearMap ψ (FormalSeriesModule.inl x))
               (FormalSeriesModule.seriesLinearMap ψ (FormalSeriesModule.inl y)))).coeff i) =
             (FormalSeriesModule.seriesLinearMap ψInv
               (FormalSeriesModule.formalBracket G
                 (FormalSeriesModule.seriesLinearMap ψ (FormalSeriesModule.inl (β x)))
                 (FormalSeriesModule.seriesLinearMap ψ (FormalSeriesModule.inl (β y))))).coeff i
           have hβ_inl : FormalSeriesModule.inl (β x) =
               constantSeriesMap β (FormalSeriesModule.inl x) := by
             ext m; by_cases hm : m = 0 <;> simp [hm]
           have hβ_inly : FormalSeriesModule.inl (β y) =
               constantSeriesMap β (FormalSeriesModule.inl y) := by
             ext m; by_cases hm : m = 0 <;> simp [hm]
           rw [hβ_inl, hβ_inly, ← hψ_β, ← hψ_β,
             ← hG.bihom_novikov.map_mul_right, ← hcomm_β ψInv hψInv_c, coeff_constantSeriesMap]⟩
      bihom_novikov :=
        { comm := hG.bihom_novikov.comm
          map_mul_left := fun x y ↦ by
            rw [formalBracket_conjugate, formalBracket_conjugate,
              hcomm_α ψInv hψInv_c, hG.bihom_novikov.map_mul_left, hψ_α, hψ_α]
          map_mul_right := fun x y ↦ by
            rw [formalBracket_conjugate, formalBracket_conjugate,
              hcomm_β ψInv hψInv_c, hG.bihom_novikov.map_mul_right, hψ_β, hψ_β]
          bihom_left_symm := fun x y z ↦ by
            simp only [formalBracket_conjugate, hL_inv2, ← map_sub, ← hψ_α, ← hψ_β]
            rw [hG.bihom_novikov.bihom_left_symm]
          bihom_right_comm := fun x y z ↦ by
            simp only [formalBracket_conjugate, hL_inv2, ← hψ_α]
            rw [hG.bihom_novikov.bihom_right_comm] } }

private theorem singleStep_eliminates {μ : A →ₗ[R] A →ₗ[R] A} {α β : A →ₗ[R] A}
    {G : ℕ → A →ₗ[R] A →ₗ[R] A} (hG : IsFormalDeformation μ α β G) {n : ℕ} (hn : 1 ≤ n)
    (hvan : ∀ k : ℕ, 1 ≤ k → k < n → G k = 0) (f : A →ₗ[R] A)
    (hf_eq : coboundary1 μ f = G n) :
    let G' := conjugateBracket (singleStepInv n f) (singleStepMap n f) G
    (∀ k : ℕ, 1 ≤ k → k ≤ n → G' k = 0) := by
  intro G' k hk1 hkn
  ext x y
  change (FormalSeriesModule.seriesLinearMap (singleStepInv n f)
    (FormalSeriesModule.formalBracket G
      (FormalSeriesModule.seriesLinearMap (singleStepMap n f) (FormalSeriesModule.inl x))
      (FormalSeriesModule.seriesLinearMap (singleStepMap n f) (FormalSeriesModule.inl y)))).coeff
    k = 0
  have hψ_inl : ∀ u : A, FormalSeriesModule.seriesLinearMap (singleStepMap n f)
      (FormalSeriesModule.inl u) =
      FormalSeriesModule.inl u - (PowerSeries.X : R⟦X⟧) ^ n • FormalSeriesModule.inl (f u) := by
    intro u
    ext m
    rw [FormalSeriesModule.coeff_seriesLinearMap_inl, FormalSeriesModule.coeff_sub,
      FormalSeriesModule.coeff_inl, FormalSeriesModule.coeff_smul_inl, PowerSeries.coeff_X_pow]
    by_cases hm0 : m = 0
    · subst hm0
      have hn0 : (0 : ℕ) ≠ n := by omega
      simp [singleStepMap, hn0]
    · by_cases hmn : m = n
      · subst hmn
        simp [singleStepMap, hm0]
      · simp [singleStepMap, hm0, hmn]
  rw [hψ_inl x, hψ_inl y]
  simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_sub,
    FormalSeriesModule.coeff_sub]
  have hbr_inl : ∀ (u v : A) (m : ℕ),
      (FormalSeriesModule.formalBracket G
        (FormalSeriesModule.inl u) (FormalSeriesModule.inl v)).coeff m = G m u v :=
    fun u v m ↦ FormalSeriesModule.coeff_formalBracket_inl G u v m
  have hterm0 : (FormalSeriesModule.seriesLinearMap (singleStepInv n f)
      (FormalSeriesModule.formalBracket G
        (FormalSeriesModule.inl x) (FormalSeriesModule.inl y))).coeff k =
      G k x y + if k = n then f (μ x y) else 0 := by
    classical
    have hk0 : k ≠ 0 := by omega
    rw [FormalSeriesModule.coeff_seriesLinearMap,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      ← Finset.add_sum_erase (Finset.range (k + 1)) _
        (Finset.mem_range.mpr (by omega : 0 < k + 1)),
      ← Finset.add_sum_erase ((Finset.range (k + 1)).erase 0) _
        (Finset.mem_erase.mpr ⟨hk0, Finset.mem_range.mpr (by omega : k < k + 1)⟩)]
    have hrest : ∑ j ∈ ((Finset.range (k + 1)).erase 0).erase k,
        (singleStepInv n f j)
          ((FormalSeriesModule.formalBracket G
            (FormalSeriesModule.inl x) (FormalSeriesModule.inl y)).coeff (k - j)) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_range] at hj
      rw [hbr_inl, hvan (k - j) (by omega) (by omega)]
      simp
    simp only [hrest, add_zero, Nat.sub_zero, Nat.sub_self]
    rw [hbr_inl, hbr_inl, hG.zero_eq]
    have h0_inv : singleStepInv n f 0 = LinearMap.id := by
      have hex0 : ∃ m : ℕ, 0 = m * n := ⟨0, by simp⟩
      simp only [singleStepInv, hex0, ↓reduceIte, Nat.zero_div, pow_zero]
      rfl
    rw [h0_inv, LinearMap.id_apply]
    congr 1
    by_cases hkn_eq : k = n
    · subst hkn_eq
      have hex1 : ∃ m : ℕ, k = m * k := ⟨1, (Nat.one_mul k).symm⟩
      simp only [singleStepInv, hex1, ↓reduceIte, Nat.div_self (by omega : 0 < k), pow_one]
    · have hnot : ¬ ∃ m : ℕ, k = m * n := by
        rintro ⟨m, rfl⟩
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · exact hk0 (Nat.zero_mul n)
        · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | hm2
          · exact hkn_eq (Nat.one_mul n)
          · have : 2 * n ≤ m * n := Nat.mul_le_mul_right n hm2
            omega
      simp [singleStepInv, hkn_eq, hnot]
  have hterm1 : ((PowerSeries.X : R⟦X⟧) ^ n • FormalSeriesModule.seriesLinearMap (singleStepInv n f)
      (FormalSeriesModule.formalBracket G
        (FormalSeriesModule.inl x) (FormalSeriesModule.inl (f y)))).coeff k =
      if k = n then μ x (f y) else 0 := by
    rw [← map_smul, FormalSeriesModule.coeff_seriesLinearMap,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    by_cases hkn_eq : k = n
    · subst hkn_eq
      rw [Finset.sum_eq_single 0]
      · rw [FormalSeriesModule.coeff_smul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_eq_single k]
        · dsimp only [Nat.sub_zero, Nat.sub_self]
          rw [PowerSeries.coeff_X_pow]
          simp [singleStepInv, hbr_inl, hG.zero_eq]
        · intro a _ hak
          dsimp only [Nat.sub_zero]
          rw [PowerSeries.coeff_X_pow]
          simp [hak]
        · simp
      · intro j hj hj0
        have hjlt : j < k + 1 := Finset.mem_range.mp hj
        have hjn : k - j < k := by omega
        have hsm : (((PowerSeries.X : R⟦X⟧) ^ k • FormalSeriesModule.formalBracket G
            (FormalSeriesModule.inl x) (FormalSeriesModule.inl (f y)))).coeff (k - j) = 0 := by
          rw [FormalSeriesModule.coeff_smul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
          apply Finset.sum_eq_zero
          intro a ha
          have halt : a < k - j + 1 := Finset.mem_range.mp ha
          have hak : a ≠ k := by omega
          simp [PowerSeries.coeff_X_pow, hak]
        simp [hsm]
      · simp
    · simp only [hkn_eq, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro j hj
      have hjlt : j < k + 1 := Finset.mem_range.mp hj
      have hkj_lt : k - j < n := by omega
      have hsm : (((PowerSeries.X : R⟦X⟧) ^ n • FormalSeriesModule.formalBracket G
          (FormalSeriesModule.inl x) (FormalSeriesModule.inl (f y)))).coeff (k - j) = 0 := by
        rw [FormalSeriesModule.coeff_smul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        apply Finset.sum_eq_zero
        intro a ha
        have halt : a < k - j + 1 := Finset.mem_range.mp ha
        have han : a ≠ n := by omega
        simp [PowerSeries.coeff_X_pow, han]
      simp [hsm]
  have hterm2 : ((PowerSeries.X : R⟦X⟧) ^ n • FormalSeriesModule.seriesLinearMap (singleStepInv n f)
      (FormalSeriesModule.formalBracket G
        (FormalSeriesModule.inl (f x)) (FormalSeriesModule.inl y))).coeff k =
      if k = n then μ (f x) y else 0 := by
    rw [← map_smul, FormalSeriesModule.coeff_seriesLinearMap,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    by_cases hkn_eq : k = n
    · subst hkn_eq
      rw [Finset.sum_eq_single 0]
      · rw [FormalSeriesModule.coeff_smul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_eq_single k]
        · dsimp only [Nat.sub_zero, Nat.sub_self]
          rw [PowerSeries.coeff_X_pow]
          simp [singleStepInv, hbr_inl, hG.zero_eq]
        · intro a _ hak
          dsimp only [Nat.sub_zero]
          rw [PowerSeries.coeff_X_pow]
          simp [hak]
        · simp
      · intro j hj hj0
        have hjlt : j < k + 1 := Finset.mem_range.mp hj
        have hjn : k - j < k := by omega
        have hsm : (((PowerSeries.X : R⟦X⟧) ^ k • FormalSeriesModule.formalBracket G
            (FormalSeriesModule.inl (f x)) (FormalSeriesModule.inl y))).coeff (k - j) = 0 := by
          rw [FormalSeriesModule.coeff_smul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
          apply Finset.sum_eq_zero
          intro a ha
          have halt : a < k - j + 1 := Finset.mem_range.mp ha
          have hak : a ≠ k := by omega
          simp [PowerSeries.coeff_X_pow, hak]
        simp [hsm]
      · simp
    · simp only [hkn_eq, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro j hj
      have hjlt : j < k + 1 := Finset.mem_range.mp hj
      have hkj_lt : k - j < n := by omega
      have hsm : (((PowerSeries.X : R⟦X⟧) ^ n • FormalSeriesModule.formalBracket G
          (FormalSeriesModule.inl (f x)) (FormalSeriesModule.inl y))).coeff (k - j) = 0 := by
        rw [FormalSeriesModule.coeff_smul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        apply Finset.sum_eq_zero
        intro a ha
        have halt : a < k - j + 1 := Finset.mem_range.mp ha
        have han : a ≠ n := by omega
        simp [PowerSeries.coeff_X_pow, han]
      simp [hsm]
  have hterm3 : ((PowerSeries.X : R⟦X⟧) ^ n • ((PowerSeries.X : R⟦X⟧) ^ n •
      FormalSeriesModule.seriesLinearMap (singleStepInv n f)
        (FormalSeriesModule.formalBracket G
          (FormalSeriesModule.inl (f x)) (FormalSeriesModule.inl (f y))))).coeff k = 0 := by
    rw [smul_smul, ← map_smul, FormalSeriesModule.coeff_seriesLinearMap,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply Finset.sum_eq_zero
    intro j hj
    have hjlt : j < k + 1 := Finset.mem_range.mp hj
    have hkj_lt : k - j < n + n := by omega
    have hsm : ((((PowerSeries.X : R⟦X⟧) ^ n * (PowerSeries.X : R⟦X⟧) ^ n) •
        FormalSeriesModule.formalBracket G
          (FormalSeriesModule.inl (f x)) (FormalSeriesModule.inl (f y)))).coeff (k - j) = 0 := by
      rw [FormalSeriesModule.coeff_smul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      apply Finset.sum_eq_zero
      intro a ha
      dsimp only
      have halt : a < k - j + 1 := Finset.mem_range.mp ha
      have hann : a ≠ n + n := by omega
      rw [← pow_add, PowerSeries.coeff_X_pow]
      simp [hann]
    simp [hsm]
  rw [hterm0, hterm1, hterm2, hterm3]
  by_cases hkn_eq : k = n
  · subst hkn_eq
    have hcob' := LinearMap.congr_fun (LinearMap.congr_fun hf_eq x) y
    simp only [coboundary1_apply, ↓reduceIte] at hcob' ⊢
    rw [← hcob']
    module
  · rw [hvan k hk1 (by omega)]
    simp [hkn_eq]

private structure RigidityStepState (μ : A →ₗ[R] A →ₗ[R] A) (α β : A →ₗ[R] A)
    (G₀ : ℕ → A →ₗ[R] A →ₗ[R] A) (N : ℕ) where
  G : ℕ → A →ₗ[R] A →ₗ[R] A
  Φ : ℕ → A →ₗ[R] A
  Ψ : ℕ → A →ₗ[R] A
  hdef : IsFormalDeformation μ α β G
  hvan : ∀ k : ℕ, 1 ≤ k → k ≤ N → G k = 0
  hinv1 : seriesCompose Ψ Φ = fun k ↦ if k = 0 then LinearMap.id else 0
  hinv2 : seriesCompose Φ Ψ = fun k ↦ if k = 0 then LinearMap.id else 0
  hΦ0 : Φ 0 = LinearMap.id
  hΨ0 : Ψ 0 = LinearMap.id
  hΦ_c : ∀ k, IsBiHomCochain1 α β (Φ k)
  hΨ_c : ∀ k, IsBiHomCochain1 α β (Ψ k)
  hconj : FormalIsomorphism α β G G₀ Φ

private noncomputable def nextRigidityStep {μ : A →ₗ[R] A →ₗ[R] A} {α β : A →ₗ[R] A}
    (hH2 : HasTrivialSecondCohomology μ α β)
    {G₀ : ℕ → A →ₗ[R] A →ₗ[R] A} {N : ℕ} (st : RigidityStepState μ α β G₀ N) :
    RigidityStepState μ α β G₀ (N + 1) := by
  have hcoc : IsBiHomCocycle2 μ α β (st.G (N + 1)) := by
    by_cases hN0 : N = 0
    · subst hN0; exact st.hdef.infinitesimal_cocycle
    · refine ⟨st.hdef.cochain (N + 1), ?_⟩
      have hh := st.hdef.higher_coboundary (n := N + 1) (by omega)
      have hzero : ∑ k ∈ Finset.Ico 1 (N + 1),
          biHomCircle α β (st.G k) (st.G (N + 1 - k)) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        rw [Finset.mem_Ico] at hk
        rw [st.hvan k hk.1 (by omega)]
        ext a b c; simp
      rw [hzero] at hh
      exact neg_eq_zero.mp hh
  let f : A →ₗ[R] A := Classical.choose (hH2 (st.G (N + 1)) hcoc)
  have hf_spec : IsBiHomCochain1 α β f ∧ coboundary1 μ f = st.G (N + 1) :=
    Classical.choose_spec (hH2 (st.G (N + 1)) hcoc)
  let ψ := singleStepMap (N + 1) f
  let ψInv := singleStepInv (N + 1) f
  have hψ0 : ψ 0 = LinearMap.id := by simp [ψ, singleStepMap]
  have hψInv0 : ψInv 0 = LinearMap.id := by
    classical
    have hex : ∃ m : ℕ, 0 = m * (N + 1) := ⟨0, by simp⟩
    simp only [ψInv, singleStepInv, hex, ↓reduceIte, Nat.zero_div, pow_zero]
    rfl
  have hψ_c := singleStepMap_cochain hf_spec.1 (N + 1)
  have hψInv_c := singleStepInv_cochain hf_spec.1 (N + 1)
  have hstep1 := singleStep_left_inv (n := N + 1) (by omega) f
  have hstep2 := singleStep_right_inv (n := N + 1) (by omega) f
  refine
    { G := conjugateBracket ψInv ψ st.G
      Φ := seriesCompose st.Φ ψ
      Ψ := seriesCompose ψInv st.Ψ
      hdef := conjugateBracket_isFormalDeformation st.hdef hstep2 hψInv0 hψ0 hψInv_c hψ_c
      hvan := singleStep_eliminates st.hdef (n := N + 1) (by omega)
        (fun k hk1 hkn ↦ st.hvan k hk1 (by omega)) f hf_spec.2
      hinv1 := by
        ext k x
        have h1 : FormalSeriesModule.seriesLinearMap
            (seriesCompose (seriesCompose ψInv st.Ψ) (seriesCompose st.Φ ψ))
            (FormalSeriesModule.inl x) = FormalSeriesModule.inl x := by
          rw [seriesLinearMap_seriesCompose, seriesLinearMap_seriesCompose,
            seriesLinearMap_seriesCompose, ← seriesLinearMap_seriesCompose st.Ψ st.Φ,
            seriesLinearMap_id_of_eq st.hinv1, ← seriesLinearMap_seriesCompose ψInv ψ,
            seriesLinearMap_id_of_eq hstep1]
        have h1k := congrArg (fun s : FormalSeriesModule R A ↦ s.coeff k) h1
        rw [FormalSeriesModule.coeff_seriesLinearMap_inl, FormalSeriesModule.coeff_inl] at h1k
        by_cases hk : k = 0 <;> simp only [hk, ↓reduceIte, LinearMap.id_apply,
          LinearMap.zero_apply] at h1k ⊢ <;> exact h1k
      hinv2 := by
        ext k x
        have h1 : FormalSeriesModule.seriesLinearMap
            (seriesCompose (seriesCompose st.Φ ψ) (seriesCompose ψInv st.Ψ))
            (FormalSeriesModule.inl x) = FormalSeriesModule.inl x := by
          rw [seriesLinearMap_seriesCompose, seriesLinearMap_seriesCompose,
            seriesLinearMap_seriesCompose, ← seriesLinearMap_seriesCompose ψ ψInv,
            seriesLinearMap_id_of_eq hstep2, ← seriesLinearMap_seriesCompose st.Φ st.Ψ,
            seriesLinearMap_id_of_eq st.hinv2]
        have h1k := congrArg (fun s : FormalSeriesModule R A ↦ s.coeff k) h1
        rw [FormalSeriesModule.coeff_seriesLinearMap_inl, FormalSeriesModule.coeff_inl] at h1k
        by_cases hk : k = 0 <;> simp only [hk, ↓reduceIte, LinearMap.id_apply,
          LinearMap.zero_apply] at h1k ⊢ <;> exact h1k
      hΦ0 := by
        dsimp only [ψ]
        rw [seriesCompose_singleStep_congr f (Nat.zero_le N), st.hΦ0]
      hΨ0 := by
        dsimp only [ψInv]
        rw [seriesCompose_singleStepInv_congr f (Nat.zero_le N), st.hΨ0]
      hΦ_c := seriesCompose_cochain st.hΦ_c hψ_c
      hΨ_c := seriesCompose_cochain hψInv_c st.hΨ_c
      hconj :=
        { zero_eq := by
            dsimp only [ψ]
            rw [seriesCompose_singleStep_congr f (Nat.zero_le N), st.hΦ0]
          cochain := seriesCompose_cochain st.hΦ_c hψ_c
          intertwine := fun x y ↦ by
            rw [seriesLinearMap_seriesCompose, formalBracket_conjugate,
              ← seriesLinearMap_seriesCompose ψ ψInv, seriesLinearMap_id_of_eq hstep2,
              st.hconj.intertwine, ← seriesLinearMap_seriesCompose,
              ← seriesLinearMap_seriesCompose] } }

/-- **Theorem 4.9**: suppose `(A, μ, α, β)` is a regular BiHom-Novikov algebra such that
`H²_{α,β}(A, A) = 0` (`HasTrivialSecondCohomology μ α β`). Then `(A, μ, α, β)` is analytically
rigid: every 1-parameter formal deformation is equivalent to the null deformation. -/
theorem IsRegularBiHomNovikov.analyticallyRigid_of_trivialSecondCohomology
    {μ : A →ₗ[R] A →ₗ[R] A} {α β : A ≃ₗ[R] A}
    (_h : IsRegularBiHomNovikov μ α β)
    (hH2 : HasTrivialSecondCohomology μ α.toLinearMap β.toLinearMap) :
    IsAnalyticallyRigid μ α.toLinearMap β.toLinearMap := by
  intro G hG
  let st0 : RigidityStepState μ α.toLinearMap β.toLinearMap G 0 :=
    { G := G
      Φ := fun k ↦ if k = 0 then LinearMap.id else 0
      Ψ := fun k ↦ if k = 0 then LinearMap.id else 0
      hdef := hG
      hvan := fun k hk1 hk0 ↦ by omega
      hinv1 := seriesCompose_id_left _
      hinv2 := seriesCompose_id_left _
      hΦ0 := rfl
      hΨ0 := rfl
      hΦ_c := fun k ↦ by
        split_ifs
        · exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
        · exact ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩
      hΨ_c := fun k ↦ by
        split_ifs
        · exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
        · exact ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩
      hconj :=
        { zero_eq := rfl
          cochain := fun k ↦ by
            split_ifs
            · exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
            · exact ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩
          intertwine := fun x y ↦ by
            rw [seriesLinearMap_id_of_eq rfl, seriesLinearMap_id_of_eq rfl,
              seriesLinearMap_id_of_eq rfl] } }
  let st : ∀ N : ℕ, RigidityStepState μ α.toLinearMap β.toLinearMap G N :=
    Nat.rec st0 (fun _ prev ↦ nextRigidityStep hH2 prev)
  have hΦ_stab : ∀ {N M k : ℕ}, k ≤ N → N ≤ M → (st N).Φ k = (st M).Φ k := by
    intro N M k hk hNM
    induction hNM with
    | refl => rfl
    | @step M hNM ih =>
      rw [ih]
      exact (seriesCompose_singleStep_congr _ (le_trans hk hNM)).symm
  have hΨ_stab : ∀ {N M k : ℕ}, k ≤ N → N ≤ M → (st N).Ψ k = (st M).Ψ k := by
    intro N M k hk hNM
    induction hNM with
    | refl => rfl
    | @step M hNM ih =>
      rw [ih]
      exact (seriesCompose_singleStepInv_congr _ (le_trans hk hNM)).symm
  refine ⟨fun k ↦ (st k).Ψ k, ?_⟩
  refine
    { zero_eq := (st 0).hΨ0
      cochain := fun k ↦ (st k).hΨ_c k
      intertwine := fun x y ↦ ?_ }
  have hΦ_inv_null : ∀ u v : FormalSeriesModule R A,
      FormalSeriesModule.seriesLinearMap (fun k ↦ (st k).Φ k)
        (FormalSeriesModule.formalBracket (nullDeformation μ) u v) =
      FormalSeriesModule.formalBracket G
        (FormalSeriesModule.seriesLinearMap (fun k ↦ (st k).Φ k) u)
        (FormalSeriesModule.seriesLinearMap (fun k ↦ (st k).Φ k) v) := by
    intro u v
    ext n
    have hL : (FormalSeriesModule.seriesLinearMap (fun k ↦ (st k).Φ k)
          (FormalSeriesModule.formalBracket (nullDeformation μ) u v)).coeff n =
        (FormalSeriesModule.seriesLinearMap (st n).Φ
          (FormalSeriesModule.formalBracket (st n).G u v)).coeff n := by
      simp only [FormalSeriesModule.coeff_seriesLinearMap]
      refine Finset.sum_congr rfl fun ij hij ↦ ?_
      have hij' := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      have hij1 : ij.1 ≤ n := by omega
      rw [hΦ_stab (le_refl ij.1) hij1]
      congr 1
      refine FormalSeriesModule.coeff_formalBracket_congr_of_le (le_refl ij.2)
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) |>.trans ?_
      simp only [FormalSeriesModule.coeff_formalBracket]
      refine Finset.sum_congr rfl fun pb hpb ↦ Finset.sum_congr rfl fun ia hia ↦ ?_
      have hpb' := Finset.HasAntidiagonal.mem_antidiagonal.mp hpb
      have hia' := Finset.HasAntidiagonal.mem_antidiagonal.mp hia
      by_cases hia0 : ia.1 = 0
      · simp [hia0, nullDeformation_apply, (st n).hdef.zero_eq]
      · have h1 : 1 ≤ ia.1 := by omega
        have hn1 : ia.1 ≤ n := by omega
        simp [nullDeformation_apply, hia0, (st n).hvan ia.1 h1 hn1]
    have hR : (FormalSeriesModule.formalBracket G
          (FormalSeriesModule.seriesLinearMap (fun k ↦ (st k).Φ k) u)
          (FormalSeriesModule.seriesLinearMap (fun k ↦ (st k).Φ k) v)).coeff n =
        (FormalSeriesModule.formalBracket G
          (FormalSeriesModule.seriesLinearMap (st n).Φ u)
          (FormalSeriesModule.seriesLinearMap (st n).Φ v)).coeff n := by
      refine FormalSeriesModule.coeff_formalBracket_congr_of_le (le_refl n) ?_ ?_
      · intro k hk
        exact seriesLinearMap_congr_of_le u (le_refl k)
          fun j hj ↦ hΦ_stab (le_refl j) (by omega)
      · intro k hk
        exact seriesLinearMap_congr_of_le v (le_refl k)
          fun j hj ↦ hΦ_stab (le_refl j) (by omega)
    rw [hL, hR, (st n).hconj.intertwine u v]
  have hΨΦ_id : ∀ z : FormalSeriesModule R A,
      FormalSeriesModule.seriesLinearMap (fun k ↦ (st k).Ψ k)
        (FormalSeriesModule.seriesLinearMap (fun k ↦ (st k).Φ k) z) = z := by
    intro z
    ext n
    rw [← seriesLinearMap_seriesCompose]
    rw [seriesLinearMap_congr_of_le z (le_refl n)
      (φ' := fun k ↦ if k = 0 then LinearMap.id else 0) fun k hk ↦ ?_]
    · rw [FormalSeriesModule.coeff_seriesLinearMap,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_eq_single 0]
      · simp
      · intro j _ hj; simp [hj]
      · simp
    · have hinv1k := congrFun (st n).hinv1 k
      rw [← hinv1k]
      ext u
      simp only [seriesCompose, LinearMap.sum_apply, LinearMap.comp_apply]
      refine Finset.sum_congr rfl fun ij hij ↦ ?_
      have hij' := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      have hij1 : ij.1 ≤ n := by omega
      have hij2 : ij.2 ≤ n := by omega
      rw [hΨ_stab (le_refl ij.1) hij1, hΦ_stab (le_refl ij.2) hij2]
  have hΦΨ_id : ∀ z : FormalSeriesModule R A,
      FormalSeriesModule.seriesLinearMap (fun k ↦ (st k).Φ k)
        (FormalSeriesModule.seriesLinearMap (fun k ↦ (st k).Ψ k) z) = z := by
    intro z
    ext n
    rw [← seriesLinearMap_seriesCompose]
    rw [seriesLinearMap_congr_of_le z (le_refl n)
      (φ' := fun k ↦ if k = 0 then LinearMap.id else 0) fun k hk ↦ ?_]
    · rw [FormalSeriesModule.coeff_seriesLinearMap,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_eq_single 0]
      · simp
      · intro j _ hj; simp [hj]
      · simp
    · have hinv2k := congrFun (st n).hinv2 k
      rw [← hinv2k]
      ext u
      simp only [seriesCompose, LinearMap.sum_apply, LinearMap.comp_apply]
      refine Finset.sum_congr rfl fun ij hij ↦ ?_
      have hij' := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      have hij1 : ij.1 ≤ n := by omega
      have hij2 : ij.2 ≤ n := by omega
      rw [hΦ_stab (le_refl ij.1) hij1, hΨ_stab (le_refl ij.2) hij2]
  calc
    FormalSeriesModule.seriesLinearMap (fun k ↦ (st k).Ψ k)
        (FormalSeriesModule.formalBracket G x y)
      = FormalSeriesModule.seriesLinearMap (fun k ↦ (st k).Ψ k)
          (FormalSeriesModule.formalBracket G
            (FormalSeriesModule.seriesLinearMap (fun k ↦ (st k).Φ k)
              (FormalSeriesModule.seriesLinearMap (fun k ↦ (st k).Ψ k) x))
            (FormalSeriesModule.seriesLinearMap (fun k ↦ (st k).Φ k)
              (FormalSeriesModule.seriesLinearMap (fun k ↦ (st k).Ψ k) y))) := by
        rw [hΦΨ_id x, hΦΨ_id y]
    _ = FormalSeriesModule.seriesLinearMap (fun k ↦ (st k).Ψ k)
          (FormalSeriesModule.seriesLinearMap (fun k ↦ (st k).Φ k)
            (FormalSeriesModule.formalBracket (nullDeformation μ)
              (FormalSeriesModule.seriesLinearMap (fun k ↦ (st k).Ψ k) x)
              (FormalSeriesModule.seriesLinearMap (fun k ↦ (st k).Ψ k) y))) := by
        rw [← hΦ_inv_null]
    _ = FormalSeriesModule.formalBracket (nullDeformation μ)
          (FormalSeriesModule.seriesLinearMap (fun k ↦ (st k).Ψ k) x)
          (FormalSeriesModule.seriesLinearMap (fun k ↦ (st k).Ψ k) y) := hΨΦ_id _

end Rigidity

/-- Unconditional witness of analytical rigidity (`IsAnalyticallyRigid`, Theorem 4.9) on
`(R, ·, id, id)` over any commutative ring `R`. -/
theorem mulRing_isAnalyticallyRigid (R : Type*) [CommRing R] :
    IsAnalyticallyRigid (LinearMap.mul R R) LinearMap.id LinearMap.id :=
  IsRegularBiHomNovikov.analyticallyRigid_of_trivialSecondCohomology
    (α := LinearEquiv.refl R R) (β := LinearEquiv.refl R R)
    { comm := rfl
      map_mul_left := fun _ _ ↦ rfl
      map_mul_right := fun _ _ ↦ rfl
      bihom_right_comm := fun x y z ↦ by simp; ring
      bihom_left_symm := fun x y z ↦ by simp; ring }
    (mulRing_hasTrivialSecondCohomology R)

end Papers.arxiv_1712_08000
