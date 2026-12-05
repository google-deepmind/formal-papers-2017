module

public import Papers.arxiv_1712_02466.Defs

import Papers.arxiv_1712_02466.CapacityConverse
import Papers.arxiv_1712_02466.CapacityIdentities
import Papers.arxiv_1712_02466.SubsetEntropySymmetry
import Papers.arxiv_1712_02466.LinearSubQueryRank
import Papers.arxiv_1712_02466.SchemeProperties

/-!
# Optimal Lower Bounds on Sub-Packetization and Access Number for Coded PIR

Number-theoretic homogeneous GCD identity (`Lemma 7`), the tight lower bound on sub-packetization
$L \ge K n^{M - 1}$ for linear capacity-achieving $[N, K]$ MDS coded PIR schemes (`Theorem 2`),
the tight lower bound on access number $\omega \ge M K n^{M - 1}$ (`Theorem 3`), and the combined
optimality characterization (`Corollary 1`).

## Main declarations

- `gcd_pow_sum_pow_mul_pow_eq`: $\gcd(a^m, \sum_{i=0}^m a^{m-i} b^i) = \gcd(a, b)^m$ (`Lemma 7`).
- `subpacketization_ge`: every linear capacity-achieving $[N, K]$ MDS coded PIR scheme with
  $M \ge 2$ and $1 \le K < N$ satisfies $K n^{M - 1} \le L$ where $n = N / \gcd(N, K)$
  (`Theorem 2`).
- `accessNumber_ge`: every linear capacity-achieving $[N, K]$ MDS coded PIR scheme with $M \ge 2$
  and $1 \le K < N$ satisfies $M K n^{M - 1} \le \omega$ (`Theorem 3`).
- `optimal_subpacketization_and_accessNumber`: optimal sub-packetization $K n^{M - 1}$ and
  optimal access number $M K n^{M - 1}$ are simultaneously achievable and tight (`Corollary 1`).

## Source correspondence

In `SCIS_coded_Scheme.tex` (`arXiv:1712.02466v1`):
- Section 3: `subpacketization_ge` (`Theorem 2`), `gcd_pow_sum_pow_mul_pow_eq` (`Lemma 7`).
- Section 4: `accessNumber_ge` (`Theorem 3`).
- Section 5.4: `optimal_subpacketization_and_accessNumber` (`Corollary 1`).

## Formalization notes

Theorems 2 and 3 hold unconditionally as stated for $M \ge 2$ and $1 \le K < N$, proved via
expected sub-query matrix ranks over the seed distribution without requiring
`IsSubQueryRankInvariant`.
-/

public section

open scoped BigOperators ENNReal Matrix
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_1712_02466

open scoped Papers.arxiv_1712_02466

/-! ### Number-theoretic greatest common divisor identity (`Lemma 7`) -/

section HomogeneousGCD

/-- Greatest common divisor identity
$\gcd(a^m, \sum_{i=0}^m a^{m-i} b^i) = \gcd(a, b)^m$ (`Lemma 7`). -/
theorem gcd_pow_sum_pow_mul_pow_eq (a b m : ℕ) :
    Nat.gcd (a ^ m) (∑ i ∈ Finset.range (m + 1), a ^ (m - i) * b ^ i) = (Nat.gcd a b) ^ m := by
  rcases eq_or_ne (Nat.gcd a b) 0 with hd0 | hd0
  · obtain ⟨ha, hb⟩ := Nat.gcd_eq_zero_iff.mp hd0
    subst ha hb
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · have hsum : (∑ i ∈ Finset.range (m + 1), 0 ^ (m - i) * 0 ^ i) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rcases eq_or_ne i 0 with rfl | hi0
        · simp [zero_pow hm0]
        · simp [zero_pow hi0]
      simp [zero_pow hm0, hsum]
  · set d := Nat.gcd a b
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
    set a' := a / d
    set b' := b / d
    have ha : a = d * a' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)).symm
    have hb : b = d * b' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)).symm
    have hcop : Nat.Coprime a' b' := Nat.coprime_div_gcd_div_gcd hd_pos
    have hsum_eq : (∑ i ∈ Finset.range (m + 1), a ^ (m - i) * b ^ i) =
        d ^ m * ∑ i ∈ Finset.range (m + 1), a' ^ (m - i) * b' ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [ha, hb, mul_pow, mul_pow]
      calc (d ^ (m - i) * a' ^ (m - i)) * (d ^ i * b' ^ i)
          = (d ^ (m - i) * d ^ i) * (a' ^ (m - i) * b' ^ i) := by ring
        _ = d ^ (m - i + i) * (a' ^ (m - i) * b' ^ i) := by rw [← pow_add]
        _ = d ^ m * (a' ^ (m - i) * b' ^ i) := by rw [Nat.sub_add_cancel him]
    rw [hsum_eq]
    conv_lhs => rw [ha, mul_pow]
    rw [Nat.gcd_mul_left]
    suffices hcop_pow :
        Nat.Coprime (a' ^ m) (∑ i ∈ Finset.range (m + 1), a' ^ (m - i) * b' ^ i) by
      rw [hcop_pow.gcd_eq_one, mul_one]
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
    have hdvd : a' ∣ ∑ i ∈ Finset.range m, a' ^ (m - i) * b' ^ i := by
      refine Finset.dvd_sum fun i hi ↦ ?_
      have him : i < m := Finset.mem_range.mp hi
      obtain ⟨k, _⟩ := Nat.exists_eq_add_of_lt him
      rw [show m - i = k + 1 by omega, pow_succ]
      exact dvd_mul_of_dvd_left (dvd_mul_left a' _) _
    obtain ⟨q, hq⟩ := hdvd
    rw [hq, add_comm, mul_comm a' q]
    exact ((Nat.coprime_add_mul_right_right a' (b' ^ m) q).mpr (hcop.pow_right m)).pow_left m

end HomogeneousGCD

/-! ### Seed expectation and constant-sum helpers -/

section Helpers

private lemma exists_pS_ne_zero {Seed : Type*} (pS : PMF Seed) :
    ∃ s : Seed, pS s ≠ 0 :=
  pS.support_nonempty

private lemma sum_pS_toReal_eq_one {Seed : Type*} [Fintype Seed] (pS : PMF Seed) :
    ∑ s : Seed, (pS s).toReal = 1 := by
  have hsum : ∑ s : Seed, pS s = 1 := by
    have h := pS.tsum_coe
    rwa [tsum_fintype] at h
  rw [← ENNReal.toReal_sum (fun s _ ↦ PMF.apply_ne_top pS s), hsum, ENNReal.toReal_one]

private lemma constant_on_fin_of_sum_card_eq {N K : ℕ} (hK : 1 ≤ K) (hKN : K < N)
    {α : Type*} [AddCommMonoid α] [IsCancelAdd α] (f : Fin N → α) (C : α)
    (hsum : ∀ Γ : Finset (Fin N), Γ.card = K → ∑ i ∈ Γ, f i = C) (i j : Fin N) :
    f i = f j := by
  by_cases hij : i = j
  · subst hij; rfl
  · have hsub : K - 1 ≤ (Finset.univ \ ({i, j} : Finset (Fin N))).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, Finset.card_pair hij]
      omega
    obtain ⟨Γ₀, hΓ₀_sub, hΓ₀_card⟩ := Finset.exists_subset_card_eq hsub
    have hiΓ₀ : i ∉ Γ₀ := fun h ↦
      (Finset.mem_sdiff.mp (hΓ₀_sub h)).2 (Finset.mem_insert_self i {j})
    have hjΓ₀ : j ∉ Γ₀ := fun h ↦
      (Finset.mem_sdiff.mp (hΓ₀_sub h)).2
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
    have h1 : f i + ∑ x ∈ Γ₀, f x = C := by
      rw [← Finset.sum_insert hiΓ₀]
      exact hsum (insert i Γ₀) (by rw [Finset.card_insert_of_notMem hiΓ₀, hΓ₀_card]; omega)
    have h2 : f j + ∑ x ∈ Γ₀, f x = C := by
      rw [← Finset.sum_insert hjΓ₀]
      exact hsum (insert j Γ₀) (by rw [Finset.card_insert_of_notMem hjΓ₀, hΓ₀_card]; omega)
    exact add_right_cancel (h1.trans h2.symm)

private lemma eq_of_sum_mul_eq_of_le_seed {Seed : Type*} [Fintype Seed]
    (pS : PMF Seed) (f g : Seed → ℝ)
    (hsum : ∑ s : Seed, (pS s).toReal * f s = ∑ s : Seed, (pS s).toReal * g s)
    (hle : ∀ s : Seed, f s ≤ g s) {s₀ : Seed} (hs₀ : pS s₀ ≠ 0) :
    f s₀ = g s₀ := by
  have hzero : ∑ s : Seed, (pS s).toReal * (g s - f s) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, hsum, sub_self]
  have hnonneg : ∀ s ∈ (Finset.univ : Finset Seed), 0 ≤ (pS s).toReal * (g s - f s) :=
    fun s _ ↦ mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (hle s))
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero s₀ (Finset.mem_univ s₀)
  have hpos : (pS s₀).toReal ≠ 0 := (ENNReal.toReal_pos hs₀ (PMF.apply_ne_top pS s₀)).ne'
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hterm).resolve_left hpos)).symm

private lemma condEntropyBaseQ_A_singleton_eq {F : Type*} [Fintype F]
    {Ω X Y : Type*} [MeasurableSpace Ω]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {I : Type*} [DecidableEq I] {U : I → Ω → X} (i : I) (V : Ω → Y) (P : Measure Ω)
    (hU : ∀ p, AEMeasurable (U p) P) (hV : AEMeasurable V P) :
    condEntropyBaseQ F (fun ω (p : ↥({i} : Finset I)) ↦ U p.1 ω) V P =
      condEntropyBaseQ F (U i) V P := by
  let e : (↥({i} : Finset I) → X) ≃ᵐ X :=
    ⟨{ toFun := fun f ↦ f ⟨i, Finset.mem_singleton_self i⟩
       invFun := fun x _ ↦ x
       left_inv := fun f ↦ funext fun ⟨j, hj⟩ ↦ by
         have hji : j = i := Finset.mem_singleton.mp hj
         subst hji; rfl
       right_inv := fun _ ↦ rfl },
     Measurable.of_discrete, Measurable.of_discrete⟩
  exact (condEntropyBaseQ_comp_equiv_left F e
    (aemeasurable_pi_iff.mpr fun p ↦ hU p.1) hV).symm

end Helpers

/-! ### Lower bounds on sub-packetization (`Theorem 2`) and access number (`Theorem 3`) -/

section LowerBounds

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
  [MeasurableSpace F] [MeasurableSingletonClass F]

/-- **Theorem 2**: For $M \ge 2$ and $1 \le K < N$, any linear
capacity-achieving $[N, K]$ MDS coded PIR scheme has sub-packetization
$L \ge K n^{M - 1}$, where $d = \gcd(N, K)$ and $n = N / d$. -/
theorem subpacketization_ge {M N K Ltilde : ℕ}
    (hM : 2 ≤ M) (hK : 1 ≤ K) (hKN : K < N)
    (L_sch : LinearCodedPIRScheme F M N K Ltilde) (hcap : L_sch.IsCapacityAchieving) :
    K * (N / Nat.gcd N K) ^ (M - 1) ≤ L_sch.subpacketization := by
  let θ₀ : Fin M := ⟨0, by omega⟩
  obtain ⟨hF, _, _, _, hLtilde⟩ :=
    capacityAchieving_params_pos L_sch.toCodedPIRScheme hcap θ₀
  obtain ⟨s₀, hs₀⟩ := exists_pS_ne_zero L_sch.pS
  set d := Nat.gcd N K
  set n := N / d
  set k := K / d
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right N hK
  have hN_eq : N = n * d := (Nat.div_mul_cancel (Nat.gcd_dvd_left N K)).symm
  have hK_eq : K = k * d := (Nat.div_mul_cancel (Nat.gcd_dvd_right N K)).symm
  have hk_pos : 0 < k := by
    by_contra hk0
    have hz : k = 0 := Nat.eq_zero_of_not_pos hk0
    rw [hz, zero_mul] at hK_eq
    omega
  have hkn : k < n := by
    by_contra hge
    have hle : n ≤ k := by omega
    have hmul : n * d ≤ k * d := Nat.mul_le_mul_right d hle
    omega
  have hn_pos : 0 < n := by omega
  have hcop : Nat.Coprime n k := Nat.coprime_div_gcd_div_gcd hd_pos
  set D : ℕ :=
    (subQueryMatrix L_sch.G L_sch.γ (L_sch.queryMat θ₀ s₀) Finset.univ Finset.univ).rank
  set L : ℕ := L_sch.subpacketization
  have hD_real : (D : ℝ) = L_sch.downloadSize θ₀ :=
    subQueryMatrix_rank_all_eq_downloadSize L_sch hcap θ₀ hs₀
  have hcap_dl : L_sch.downloadSize θ₀ = (L : ℝ) / codedPIRCapacity M N K :=
    (capacityAchieving_iff_downloadSize_eq L_sch.toCodedPIRScheme hF
      (by omega) hK (Nat.le_of_lt hKN) hLtilde).mp hcap θ₀
  have hD_eq_sum : (D : ℝ) = (L : ℝ) * ∑ m ∈ Finset.range M, ((K : ℝ) / (N : ℝ)) ^ m := by
    rw [hD_real, hcap_dl, codedPIRCapacity_def, div_inv_eq_mul]
  have hKN_ratio : (K : ℝ) / (N : ℝ) = (k : ℝ) / (n : ℝ) := by
    have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
    have hN_r : (N : ℝ) = (n : ℝ) * (d : ℝ) := by exact_mod_cast hN_eq
    have hK_r : (K : ℝ) = (k : ℝ) * (d : ℝ) := by exact_mod_cast hK_eq
    rw [hN_r, hK_r]
    exact mul_div_mul_right (k : ℝ) (n : ℝ) hd_ne
  have hDL_real : ((D * n ^ (M - 1) : ℕ) : ℝ) =
      ((L * ∑ m ∈ Finset.range M, n ^ (M - 1 - m) * k ^ m : ℕ) : ℝ) := by
    push_cast
    rw [hD_eq_sum, mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn_pos.ne'
    have hpow : (n : ℝ) ^ (M - 1) = (n : ℝ) ^ (M - 1 - m) * (n : ℝ) ^ m := by
      rw [← pow_add]
      congr 1
      omega
    rw [hKN_ratio, div_pow, hpow]
    field_simp [hn_ne]
  have hDL_nat : D * n ^ (M - 1) = L * ∑ m ∈ Finset.range M, n ^ (M - 1 - m) * k ^ m := by
    exact_mod_cast hDL_real
  set S_full : ℕ := ∑ m ∈ Finset.range M, n ^ (M - 1 - m) * k ^ m
  set S_sub : ℕ := ∑ m ∈ Finset.range (M - 1), n ^ (M - 2 - m) * k ^ m
  have hS_split : S_full = n ^ (M - 1) + k * S_sub := by
    have hM_eq : M = (M - 1) + 1 := by omega
    rw [show S_full = ∑ m ∈ Finset.range ((M - 1) + 1), n ^ (M - 1 - m) * k ^ m from
        hM_eq ▸ rfl,
      Finset.sum_range_succ', Nat.sub_zero, pow_zero, mul_one, add_comm]
    congr 1
    simp only [S_sub, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [show M - 1 - (m + 1) = M - 2 - m by omega, pow_succ']
    ring
  have hcop_full : Nat.Coprime (n ^ (M - 1)) S_full := by
    have hgcd := gcd_pow_sum_pow_mul_pow_eq n k (M - 1)
    rw [show M - 1 + 1 = M by omega, hcop.gcd_eq_one, one_pow] at hgcd
    exact hgcd
  have hn_dvd_L : n ^ (M - 1) ∣ L := by
    have hdvd : n ^ (M - 1) ∣ L * S_full := ⟨D, by rw [← hDL_nat, mul_comm]⟩
    exact hcop_full.dvd_of_dvd_mul_right hdvd
  set q : ℕ := L / n ^ (M - 1)
  have hL_eq : L = q * n ^ (M - 1) := (Nat.div_mul_cancel hn_dvd_L).symm
  have hD_eq : D = L + q * (k * S_sub) := by
    have hn_pow_pos : 0 < n ^ (M - 1) := pow_pos hn_pos _
    apply Nat.mul_right_cancel hn_pow_pos
    calc D * n ^ (M - 1)
        = L * S_full := hDL_nat
      _ = q * n ^ (M - 1) * (n ^ (M - 1) + k * S_sub) := by rw [hL_eq, hS_split]
      _ = (q * n ^ (M - 1) + q * (k * S_sub)) * n ^ (M - 1) := by ring
      _ = (L + q * (k * S_sub)) * n ^ (M - 1) := by rw [← hL_eq]
  have hL_le_D : L ≤ D := by omega
  have hDL_sub : D - L = q * (k * S_sub) := by omega
  have hsum_compl : ∀ Γ : Finset (Fin N), Γ.card = K →
      ∑ i ∈ Γ,
        (subQueryMatrix L_sch.G L_sch.γ (L_sch.queryMat θ₀ s₀)
          (Finset.univ.erase θ₀) {i}).rank = D - L := by
    intro Γ hΓ
    have hexp_all := condEntropyBaseQ_A_subset_eq_expected_rank L_sch θ₀ {θ₀} Γ
    have hsdiff : Finset.univ \ ({θ₀} : Finset (Fin M)) = Finset.univ.erase θ₀ := by
      ext j; simp
    rw [hsdiff] at hexp_all
    have hadd := condEntropyBaseQ_A_subset_eq_sum L_sch.toCodedPIRScheme hK θ₀ {θ₀} hΓ
    have hexp_i : ∀ i : Fin N,
        condEntropyBaseQ F (L_sch.A_rv θ₀ i)
          (fun ω ↦ (fun j : ↥({θ₀} : Finset (Fin M)) ↦ L_sch.W j.1 ω, L_sch.Q_all ω))
          L_sch.P =
        ∑ s : L_sch.Seed, (L_sch.pS s).toReal *
          ((subQueryMatrix L_sch.G L_sch.γ (L_sch.queryMat θ₀ s)
            (Finset.univ.erase θ₀) {i}).rank : ℝ) := by
      intro i
      rw [← condEntropyBaseQ_A_singleton_eq i _ L_sch.P
          (fun _ ↦ Measurable.of_discrete.aemeasurable) Measurable.of_discrete.aemeasurable,
        condEntropyBaseQ_A_subset_eq_expected_rank L_sch θ₀ {θ₀} {i}, hsdiff]
    have hsum_exp :
        ∑ s : L_sch.Seed, (L_sch.pS s).toReal *
          ((subQueryMatrix L_sch.G L_sch.γ (L_sch.queryMat θ₀ s)
            (Finset.univ.erase θ₀) Γ).rank : ℝ) =
        ∑ s : L_sch.Seed, (L_sch.pS s).toReal *
          ∑ i ∈ Γ, ((subQueryMatrix L_sch.G L_sch.γ (L_sch.queryMat θ₀ s)
            (Finset.univ.erase θ₀) {i}).rank : ℝ) := by
      rw [← hexp_all, hadd]
      simp_rw [hexp_i, Finset.mul_sum]
      exact Finset.sum_comm
    have hle_s : ∀ s : L_sch.Seed,
        ((subQueryMatrix L_sch.G L_sch.γ (L_sch.queryMat θ₀ s)
          (Finset.univ.erase θ₀) Γ).rank : ℝ) ≤
        ∑ i ∈ Γ, ((subQueryMatrix L_sch.G L_sch.γ (L_sch.queryMat θ₀ s)
          (Finset.univ.erase θ₀) {i}).rank : ℝ) := by
      intro s
      exact_mod_cast subQueryMatrix_rank_col_le_sum L_sch.G L_sch.γ (L_sch.queryMat θ₀ s)
        (Finset.univ.erase θ₀) Γ
    have hs₀_eq := eq_of_sum_mul_eq_of_le_seed L_sch.pS _ _ hsum_exp hle_s hs₀
    have hq4 := subQueryMatrix_rank_compl_subset L_sch hcap θ₀ hΓ hs₀
    have hDL_cast : ((D - L : ℕ) : ℝ) = (D : ℝ) - (L : ℝ) := Nat.cast_sub hL_le_D
    have heq_real :
        (∑ i ∈ Γ, ((subQueryMatrix L_sch.G L_sch.γ (L_sch.queryMat θ₀ s₀)
          (Finset.univ.erase θ₀) {i}).rank : ℝ)) = ((D - L : ℕ) : ℝ) := by
      linarith [hs₀_eq, hq4, hD_real, hDL_cast]
    exact_mod_cast heq_real
  have hconst_r : ∀ i j : Fin N,
      (subQueryMatrix L_sch.G L_sch.γ (L_sch.queryMat θ₀ s₀) (Finset.univ.erase θ₀) {i}).rank =
      (subQueryMatrix L_sch.G L_sch.γ (L_sch.queryMat θ₀ s₀) (Finset.univ.erase θ₀) {j}).rank :=
    constant_on_fin_of_sum_card_eq hK hKN _ (D - L) hsum_compl
  have hK_dvd_DL : K ∣ D - L := by
    obtain ⟨Γ₀, _, hΓ₀⟩ := Finset.exists_subset_card_eq
      (show K ≤ (Finset.univ : Finset (Fin N)).card by simp; omega)
    have hsum := hsum_compl Γ₀ hΓ₀
    have hconst : ∑ i ∈ Γ₀,
        (subQueryMatrix L_sch.G L_sch.γ (L_sch.queryMat θ₀ s₀) (Finset.univ.erase θ₀) {i}).rank =
        K * (subQueryMatrix L_sch.G L_sch.γ (L_sch.queryMat θ₀ s₀)
          (Finset.univ.erase θ₀) {⟨0, by omega⟩}).rank := by
      rw [Finset.sum_congr rfl fun i _ ↦ hconst_r i ⟨0, by omega⟩, Finset.sum_const, hΓ₀,
        smul_eq_mul]
    rw [hconst] at hsum
    exact ⟨_, hsum.symm⟩
  have hK_dvd_L : K ∣ L := by
    change K ∣ L_sch.subpacketization
    rw [CodedPIRScheme.subpacketization_def]
    exact dvd_mul_right K Ltilde
  have hcop_Ssub : Nat.Coprime n S_sub := by
    have hM1 : M - 1 = (M - 2) + 1 := by omega
    have hSsub_split : S_sub = k ^ (M - 2) +
        n * ∑ m ∈ Finset.range (M - 2), n ^ (M - 3 - m) * k ^ m := by
      rw [show S_sub = ∑ m ∈ Finset.range ((M - 2) + 1), n ^ (M - 2 - m) * k ^ m from
          hM1 ▸ rfl,
        Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, add_comm]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm' : m < M - 2 := Finset.mem_range.mp hm
      rw [show M - 2 - m = (M - 3 - m) + 1 by omega, pow_succ']
      ring
    rw [hSsub_split, mul_comm n _]
    exact (Nat.coprime_add_mul_right_right n (k ^ (M - 2)) _).mpr (hcop.pow_right (M - 2))
  have hcop_AB : Nat.Coprime (n ^ (M - 1)) (k * S_sub) :=
    (hcop.mul_right hcop_Ssub).pow_left (M - 1)
  have hK_dvd_q : K ∣ q := by
    have hdvd_gcd : K ∣ Nat.gcd (q * n ^ (M - 1)) (q * (k * S_sub)) :=
      Nat.dvd_gcd (hL_eq ▸ hK_dvd_L) (hDL_sub ▸ hK_dvd_DL)
    rwa [Nat.gcd_mul_left, hcop_AB.gcd_eq_one, mul_one] at hdvd_gcd
  obtain ⟨t, ht⟩ := hK_dvd_q
  have ht_pos : 0 < t := by
    by_contra ht0
    have htz : t = 0 := Nat.eq_zero_of_not_pos ht0
    have hLz : L = 0 := by rw [hL_eq, ht, htz, mul_zero, zero_mul]
    have hLpos : 0 < L := by
      change 0 < L_sch.subpacketization
      rw [CodedPIRScheme.subpacketization_def]
      exact Nat.mul_pos hK hLtilde
    omega
  calc K * n ^ (M - 1)
      = (K * n ^ (M - 1)) * 1 := (mul_one _).symm
    _ ≤ (K * n ^ (M - 1)) * t := Nat.mul_le_mul_left _ ht_pos
    _ = (K * t) * n ^ (M - 1) := by ring
    _ = L := by rw [← ht, ← hL_eq]

/-- **Theorem 3**: For $M \ge 2$ and $1 \le K < N$, any linear
capacity-achieving $[N, K]$ MDS coded PIR scheme has access number $\omega \ge M K n^{M - 1}$,
where $n = N / \gcd(N, K)$. -/
theorem accessNumber_ge {M N K Ltilde : ℕ}
    (hM : 2 ≤ M) (hK : 1 ≤ K) (hKN : K < N)
    (L_sch : LinearCodedPIRScheme F M N K Ltilde) (hcap : L_sch.IsCapacityAchieving) :
    M * K * (N / Nat.gcd N K) ^ (M - 1) ≤ L_sch.accessNumber := by
  let θ₀ : Fin M := ⟨0, by omega⟩
  have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hK_ne : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  have hper : ∀ j₀ : Fin M, ∀ i : Fin N,
      ∑ s : L_sch.Seed, (L_sch.pS s).toReal *
        ((subQueryMatrix L_sch.G L_sch.γ (L_sch.queryMat θ₀ s) {j₀} {i}).rank : ℝ) =
      (L_sch.subpacketization : ℝ) / (N : ℝ) := by
    intro j₀
    let Λ := Finset.univ.erase j₀
    have hΛne : Λ.Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ,
        Fintype.card_fin]
      omega
    let h_single : Fin N → ℝ := fun i ↦
      condEntropyBaseQ F (L_sch.A_rv θ₀ i)
        (fun ω ↦ (fun j : ↥Λ ↦ L_sch.W j.1 ω, L_sch.Q_all ω)) L_sch.P
    have hsum : ∀ Γ : Finset (Fin N), Γ.card = K →
        ∑ i ∈ Γ, h_single i = ((K : ℝ) / (N : ℝ)) * (L_sch.subpacketization : ℝ) := by
      intro Γ hΓ
      have hpriv : ∑ i ∈ Γ, h_single i =
          ∑ i ∈ Γ, condEntropyBaseQ F (L_sch.A_rv j₀ i)
            (fun ω ↦ (fun j : ↥Λ ↦ L_sch.W j.1 ω, L_sch.Q_all ω)) L_sch.P :=
        Finset.sum_congr rfl fun i _ ↦
          condEntropyBaseQ_A_eq_of_privacy L_sch.toCodedPIRScheme θ₀ j₀ Λ i
      rw [hpriv, ← condEntropyBaseQ_A_subset_eq_sum L_sch.toCodedPIRScheme hK j₀ Λ hΓ,
        capacityAchieving_condEntropyBaseQ_A_subset L_sch.toCodedPIRScheme hcap j₀ hΛne hΓ,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.notMem_erase j₀ Finset.univ)),
        capacityAchieving_condEntropyBaseQ_A_all_given_W_compl L_sch.toCodedPIRScheme j₀]
    have hconst := constant_on_fin_of_sum_card_eq hK hKN h_single
      (((K : ℝ) / (N : ℝ)) * (L_sch.subpacketization : ℝ)) hsum
    obtain ⟨Γ₀, _, hΓ₀⟩ := Finset.exists_subset_card_eq
      (show K ≤ (Finset.univ : Finset (Fin N)).card by simp; omega)
    have hval : ∀ i : Fin N, h_single i = (L_sch.subpacketization : ℝ) / (N : ℝ) := by
      intro i
      have hs0 := hsum Γ₀ hΓ₀
      have hsum_eq : ∑ i' ∈ Γ₀, h_single i' = (K : ℝ) * h_single i := by
        rw [Finset.sum_congr rfl fun i' _ ↦ hconst i' i, Finset.sum_const, hΓ₀, nsmul_eq_mul]
      rw [hsum_eq] at hs0
      apply mul_left_cancel₀ hK_ne
      calc (K : ℝ) * h_single i
          = ((K : ℝ) / (N : ℝ)) * (L_sch.subpacketization : ℝ) := hs0
        _ = (K : ℝ) * ((L_sch.subpacketization : ℝ) / (N : ℝ)) := by ring
    intro i
    have hsdiff : Finset.univ \ Λ = ({j₀} : Finset (Fin M)) := by
      ext j; simp [Λ]
    have hexp := condEntropyBaseQ_A_subset_eq_expected_rank L_sch θ₀ Λ {i}
    rw [condEntropyBaseQ_A_singleton_eq i _ L_sch.P
        (fun _ ↦ Measurable.of_discrete.aemeasurable) Measurable.of_discrete.aemeasurable,
      hsdiff] at hexp
    exact hexp.symm.trans (hval i)
  have hexp_total :
      ∑ s : L_sch.Seed, (L_sch.pS s).toReal *
        (∑ i : Fin N, ∑ j₀ : Fin M,
          ((subQueryMatrix L_sch.G L_sch.γ (L_sch.queryMat θ₀ s) {j₀} {i}).rank : ℝ)) =
      (M : ℝ) * (L_sch.subpacketization : ℝ) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap :
        (∑ i : Fin N, ∑ s : L_sch.Seed, ∑ j₀ : Fin M,
          (L_sch.pS s).toReal *
            ((subQueryMatrix L_sch.G L_sch.γ (L_sch.queryMat θ₀ s) {j₀} {i}).rank : ℝ)) =
        ∑ i : Fin N, ∑ j₀ : Fin M, ∑ s : L_sch.Seed,
          (L_sch.pS s).toReal *
            ((subQueryMatrix L_sch.G L_sch.γ (L_sch.queryMat θ₀ s) {j₀} {i}).rank : ℝ) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hswap]
    have hconst_i : ∀ i : Fin N,
        (∑ j₀ : Fin M, ∑ s : L_sch.Seed, (L_sch.pS s).toReal *
          ((subQueryMatrix L_sch.G L_sch.γ (L_sch.queryMat θ₀ s) {j₀} {i}).rank : ℝ)) =
        (M : ℝ) * ((L_sch.subpacketization : ℝ) / (N : ℝ)) := by
      intro i
      simp_rw [hper _ i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp_rw [hconst_i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hN_ne]
  have hle_acc :
      (M : ℝ) * (L_sch.subpacketization : ℝ) ≤ (L_sch.accessNumber : ℝ) := by
    rw [← hexp_total]
    have hterm : ∀ s : L_sch.Seed,
        (L_sch.pS s).toReal *
          (∑ i : Fin N, ∑ j₀ : Fin M,
            ((subQueryMatrix L_sch.G L_sch.γ (L_sch.queryMat θ₀ s) {j₀} {i}).rank : ℝ)) ≤
        (L_sch.pS s).toReal * (L_sch.accessNumber : ℝ) := by
      intro s
      by_cases hs : L_sch.pS s = 0
      · simp [hs]
      · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have hnat_rk :
            (∑ i : Fin N, ∑ j₀ : Fin M,
              (subQueryMatrix L_sch.G L_sch.γ (L_sch.queryMat θ₀ s) {j₀} {i}).rank) ≤
            ∑ i : Fin N, ∑ j₀ : Fin M, nonzeroRows (L_sch.queryMat θ₀ s i j₀) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j₀ _ ↦
            subQueryMatrix_rank_singleton_le_nonzeroRows L_sch.G L_sch.γ (L_sch.queryMat θ₀ s) j₀ i
        have hnat_sup :
            ∑ i : Fin N, ∑ j₀ : Fin M, nonzeroRows (L_sch.queryMat θ₀ s i j₀) ≤
              L_sch.accessNumber := by
          rw [LinearCodedPIRScheme.accessNumber_def]
          let f : L_sch.Seed → ℕ := fun s' ↦
            if L_sch.pS s' ≠ 0 then
              ∑ i : Fin N, ∑ j₀ : Fin M, nonzeroRows (L_sch.queryMat θ₀ s' i j₀)
            else 0
          have h1 : ∑ i : Fin N, ∑ j₀ : Fin M, nonzeroRows (L_sch.queryMat θ₀ s i j₀) ≤
              Finset.univ.sup f := by
            have heq : (∑ i : Fin N, ∑ j₀ : Fin M, nonzeroRows (L_sch.queryMat θ₀ s i j₀)) =
                f s := (ite_eq_left_iff.mpr fun h ↦ absurd hs h).symm
            rw [heq]
            exact Finset.le_sup (f := f) (Finset.mem_univ s)
          exact h1.trans (Finset.le_sup (f := fun θ : Fin M ↦
            Finset.univ.sup fun s' : L_sch.Seed ↦
              if L_sch.pS s' ≠ 0 then
                ∑ i : Fin N, ∑ j₀ : Fin M, nonzeroRows (L_sch.queryMat θ s' i j₀)
              else 0) (Finset.mem_univ θ₀))
        exact_mod_cast hnat_rk.trans hnat_sup
    refine (Finset.sum_le_sum fun s _ ↦ hterm s).trans_eq ?_
    rw [← Finset.sum_mul, sum_pS_toReal_eq_one, one_mul]
  have hML : M * L_sch.subpacketization ≤ L_sch.accessNumber := by exact_mod_cast hle_acc
  calc M * K * (N / Nat.gcd N K) ^ (M - 1)
      = M * (K * (N / Nat.gcd N K) ^ (M - 1)) := by ring
    _ ≤ M * L_sch.subpacketization :=
        Nat.mul_le_mul_left M (subpacketization_ge hM hK hKN L_sch hcap)
    _ ≤ L_sch.accessNumber := hML

end LowerBounds

section Corollary1

/-- **Corollary 1**: For $M \ge 2$ and $1 \le K < N$, the optimal sub-packetization and
optimal access number for linear capacity-achieving $[N, K]$ MDS coded PIR schemes are
$K n^{M - 1}$ and $M K n^{M - 1}$ respectively, where $n = N / \gcd(N, K)$. -/
theorem optimal_subpacketization_and_accessNumber
    (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    [MeasurableSpace F] [MeasurableSingletonClass F]
    {M N K : ℕ} (hM : 2 ≤ M) (hK : 1 ≤ K) (hKN : K < N)
    (G : Matrix (Fin K) (Fin N) F) (hMDS : IsMDSGeneratorMatrix G) :
    (∃ (Ltilde : ℕ) (L_sch : LinearCodedPIRScheme F M N K Ltilde),
      L_sch.IsCapacityAchieving ∧
      L_sch.subpacketization = K * (N / Nat.gcd N K) ^ (M - 1) ∧
      L_sch.accessNumber = M * K * (N / Nat.gcd N K) ^ (M - 1)) ∧
    (∀ (Ltilde : ℕ) (L_sch : LinearCodedPIRScheme F M N K Ltilde),
      L_sch.IsCapacityAchieving →
      K * (N / Nat.gcd N K) ^ (M - 1) ≤ L_sch.subpacketization ∧
      M * K * (N / Nat.gcd N K) ^ (M - 1) ≤ L_sch.accessNumber) := by
  refine ⟨⟨(N / Nat.gcd N K) ^ (M - 1), generalLinearCodedPIRScheme F hM hK hKN G hMDS,
    generalLinearCodedPIRScheme_isCapacityAchieving F hM hK hKN G hMDS,
    generalLinearCodedPIRScheme_subpacketization F hM hK hKN G hMDS,
    generalLinearCodedPIRScheme_accessNumber F hM hK hKN G hMDS⟩, fun Ltilde L_sch hcap ↦ ?_⟩
  exact ⟨subpacketization_ge hM hK hKN L_sch hcap, accessNumber_ge hM hK hKN L_sch hcap⟩

end Corollary1

end Papers.arxiv_1712_02466
