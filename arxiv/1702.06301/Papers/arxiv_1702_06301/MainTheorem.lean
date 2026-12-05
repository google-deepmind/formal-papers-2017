module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ugo Bindini, "Marginals with finite repulsive cost", arXiv:1702.06301v5 (2017-02-21; Can. J. Math.
72 (2020), 373-391, DOI 10.4153/S0008414X18000664), https://arxiv.org/abs/1702.06301v5. Original
paper copyright (c) 2017 Ugo Bindini, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_1702_06301.Basic
public import Papers.arxiv_1702_06301.CountableAtoms
public import Papers.arxiv_1702_06301.FiniteAtomsGtN
public import Papers.arxiv_1702_06301.FiniteAtomsSubN
public import Papers.arxiv_1702_06301.HyperplanePartition
public import Papers.arxiv_1702_06301.NonAtomic

import Mathlib.Data.Set.Card

/-!
# Repulsive Multi-Marginal Optimal Transport: Main Theorem

This module combines the atomless, finitely atomic, and countably atomic constructions to prove
Theorem 1.1 (Equation (4)) of Ugo Bindini, *Marginals with finite repulsive cost*
(`arXiv:1702.06301v5`).

For any Borel probability measure $\rho$ on $\mathbb{R}^d$ ($d \ge 1$) and $N \ge 1$, the set
$A = \{x \in \mathbb{R}^d \mid \rho(\{x\}) > 0\}$ of atoms is countable, yielding the
decomposition $\rho = \rho|_{A^c} + \rho|_A$ into an atomless finite measure and at most countably
many point masses whose weights can be arranged in non-increasing order. When the concentration
satisfies $\mu(\rho) = \sup_{x \in \mathbb{R}^d} \rho(\{x\}) < 1/N$, both the symmetric and
unconstrained multi-marginal repulsive optimal transport infima are finite for every repulsive
modulus $\omega$.

## Main declarations

* `symMultiTransportCost_lt_top_of_concentration_lt_inv`: Theorem 1.1,
  finiteness of `symMultiTransportCost (repulsiveCost (N := N) ω) ρ` for every Borel probability
  measure `ρ` on `ℝ^d` (`N ≥ 1`, `d ≥ 1`) with `concentration ρ < (N : ℝ≥0∞)⁻¹`.
* `multiTransportCost_lt_top_of_concentration_lt_inv`: Theorem 1.1,
  finiteness of `multiTransportCost (repulsiveCost (N := N) ω) ρ` under the same hypotheses.

## Source correspondence

`arXiv:1702.06301v5`, Section 1:
* Theorem 1.1 (Equation (4)):
  `symMultiTransportCost_lt_top_of_concentration_lt_inv`,
  `multiTransportCost_lt_top_of_concentration_lt_inv`.
-/

@[expose] public section

noncomputable section

open Set Filter Function MeasureTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1702_06301

/-! ### Sorting a positive sequence tending to zero -/

private lemma finset_sum_measure_apply_main {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (E : Set α) :
    (∑ i ∈ s, μ i) E = ∑ i ∈ s, μ i E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma exists_max_of_tendsto_zero {b₀ : ℕ → ℝ} (hb_pos : ∀ n, 0 < b₀ n)
    (hb_tend : Tendsto b₀ atTop (𝓝 0)) {S : Set ℕ} (hS : S.Nonempty) :
    ∃ m ∈ S, ∀ n ∈ S, b₀ n ≤ b₀ m := by
  classical
  obtain ⟨n₀, hn₀⟩ := hS
  obtain ⟨N₀, hN₀⟩ :=
    Filter.eventually_atTop.mp ((tendsto_order.mp hb_tend).2 (b₀ n₀) (hb_pos n₀))
  let F : Finset ℕ := (Finset.range (N₀ + 1)).filter (fun n ↦ n ∈ S)
  have hn₀F : n₀ ∈ F := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hn₀⟩
    by_contra hge
    have hlt := hN₀ n₀ (by omega)
    linarith
  obtain ⟨m, hmF, hm_max⟩ := Finset.exists_max_image F b₀ ⟨n₀, hn₀F⟩
  have hmS : m ∈ S := (Finset.mem_filter.mp hmF).2
  refine ⟨m, hmS, fun n hnS ↦ ?_⟩
  by_cases hn_lt : n < N₀ + 1
  · exact hm_max n (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn_lt, hnS⟩)
  · have hlt := hN₀ n (by omega)
    have hle : b₀ n₀ ≤ b₀ m := hm_max n₀ hn₀F
    linarith

private noncomputable def greedySortSeq (b₀ : ℕ → ℝ) (hb_pos : ∀ n, 0 < b₀ n)
    (hb_tend : Tendsto b₀ atTop (𝓝 0)) : ℕ → ℕ
  | k =>
      let prev : Finset ℕ := Finset.image (fun i : Fin k ↦ greedySortSeq b₀ hb_pos hb_tend i.1)
        Finset.univ
      have hcompl_ne : ((prev : Set ℕ)ᶜ).Nonempty :=
        (Finset.finite_toSet prev).infinite_compl.nonempty
      Classical.choose (exists_max_of_tendsto_zero hb_pos hb_tend hcompl_ne)

private lemma greedySortSeq_spec (b₀ : ℕ → ℝ) (hb_pos : ∀ n, 0 < b₀ n)
    (hb_tend : Tendsto b₀ atTop (𝓝 0)) (k : ℕ) :
    (∀ i < k, greedySortSeq b₀ hb_pos hb_tend k ≠ greedySortSeq b₀ hb_pos hb_tend i) ∧
    ∀ n : ℕ, (∀ i < k, n ≠ greedySortSeq b₀ hb_pos hb_tend i) →
      b₀ n ≤ b₀ (greedySortSeq b₀ hb_pos hb_tend k) := by
  let prev : Finset ℕ := Finset.image (fun i : Fin k ↦ greedySortSeq b₀ hb_pos hb_tend i.1)
    Finset.univ
  have hcompl_ne : ((prev : Set ℕ)ᶜ).Nonempty :=
    (Finset.finite_toSet prev).infinite_compl.nonempty
  have hspec := Classical.choose_spec (exists_max_of_tendsto_zero hb_pos hb_tend hcompl_ne)
  have hval : greedySortSeq b₀ hb_pos hb_tend k =
      Classical.choose (exists_max_of_tendsto_zero hb_pos hb_tend hcompl_ne) := by
    rw [greedySortSeq]
  rw [hval]
  refine ⟨fun i hik heq ↦ ?_, fun n hn ↦ ?_⟩
  · have hmem : greedySortSeq b₀ hb_pos hb_tend i ∈ (prev : Set ℕ) :=
      Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨i, hik⟩, Finset.mem_univ _, rfl⟩)
    exact hspec.1 (heq ▸ hmem)
  · refine hspec.2 n ?_
    intro hmem
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hmem) with ⟨i, _, hi_eq⟩
    exact hn i.1 i.2 hi_eq.symm

private lemma exists_antitone_perm_nat {b₀ : ℕ → ℝ} (hb_pos : ∀ n, 0 < b₀ n)
    (hb_sum : Summable b₀) :
    ∃ τ : Equiv.Perm ℕ, Antitone (b₀ ∘ τ) := by
  have hb_tend : Tendsto b₀ atTop (𝓝 0) := hb_sum.tendsto_atTop_zero
  let f : ℕ → ℕ := greedySortSeq b₀ hb_pos hb_tend
  have hf_inj : Function.Injective f := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd hij.symm ((greedySortSeq_spec b₀ hb_pos hb_tend j).1 i hlt)
    · rfl
    · exact absurd hij ((greedySortSeq_spec b₀ hb_pos hb_tend i).1 j hgt)
  have hf_anti : Antitone (b₀ ∘ f) := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · refine (greedySortSeq_spec b₀ hb_pos hb_tend i).2 (f j) fun r hri ↦ ?_
      exact (greedySortSeq_spec b₀ hb_pos hb_tend j).1 r (lt_trans hri hlt)
  have hf_surj : Function.Surjective f := by
    intro m
    by_contra hnot
    have hm_ge : ∀ k : ℕ, b₀ m ≤ b₀ (f k) := by
      intro k
      refine (greedySortSeq_spec b₀ hb_pos hb_tend k).2 m fun i _ heq ↦ hnot ⟨i, heq.symm⟩
    obtain ⟨N₀, hN₀⟩ :=
      Filter.eventually_atTop.mp ((tendsto_order.mp hb_tend).2 (b₀ m) (hb_pos m))
    have hlt_N₀ : ∀ k : ℕ, f k < N₀ := by
      intro k
      by_contra hge
      have hlt := hN₀ (f k) (by omega)
      linarith [hm_ge k]
    let gFin : ℕ → Fin N₀ := fun k ↦ ⟨f k, hlt_N₀ k⟩
    have hgFin_inj : Function.Injective gFin := fun k₁ k₂ h ↦
      hf_inj (congrArg Fin.val h)
    exact not_injective_infinite_finite gFin hgFin_inj
  exact ⟨Equiv.ofBijective f ⟨hf_inj, hf_surj⟩, hf_anti⟩

/-! ### Theorem 1.1: Main theorem -/

/-- Theorem 1.1 (symmetric problem): for any `N ≥ 1`, `d ≥ 1`, any repulsive
modulus `ω`, and any Borel probability measure `ρ` on `ℝ^d` satisfying the concentration condition
`μ(ρ) < 1 / N` (Equation (4)), the symmetric multi-marginal repulsive transport cost
infimum `symMultiTransportCost (repulsiveCost (N := N) ω) ρ` is finite. -/
theorem symMultiTransportCost_lt_top_of_concentration_lt_inv {N d : ℕ} [NeZero N] [NeZero d]
    {ρ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ρ]
    (hconc : concentration ρ < (N : ℝ≥0∞)⁻¹)
    {ω : ℝ → ℝ} (hω : IsRepulsiveModulus ω) :
    symMultiTransportCost (repulsiveCost (N := N) ω) ρ < ⊤ := by
  classical
  let A : Set (EuclideanSpace ℝ (Fin d)) := {x | 0 < ρ {x}}
  have hA_cnt : A.Countable := by
    have hcnt := countable_of_pos_of_pairwise_null (μ := ρ) (E := fun a : A ↦ ({a.1} : Set _))
      (fun a ↦ measurableSet_singleton a.1) (fun a ↦ a.2)
      (fun a₁ a₂ hne ↦ by
        have hdisj : ({a₁.1} : Set (EuclideanSpace ℝ (Fin d))) ∩ {a₂.1} = ∅ := by
          ext z
          simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
            not_and]
          rintro rfl heq
          exact hne (Subtype.ext heq)
        rw [hdisj, measure_empty])
    have hrange : Set.range (fun a : A ↦ a.1) = A := Subtype.range_coe
    rw [← hrange]
    exact Set.countable_range _
  have hA_meas : MeasurableSet A := hA_cnt.measurableSet
  let σ : Measure (EuclideanSpace ℝ (Fin d)) := ρ.restrict Aᶜ
  let ρ_pa : Measure (EuclideanSpace ℝ (Fin d)) := ρ.restrict A
  have hσ_fin : IsFiniteMeasure σ := inferInstance
  have hσ_atomless : NullSingletonClass σ := by
    refine ⟨fun x ↦ ?_⟩
    dsimp only [σ]
    rw [Measure.restrict_apply (measurableSet_singleton x)]
    by_cases hxA : x ∈ A
    · have hemp : ({x} : Set (EuclideanSpace ℝ (Fin d))) ∩ Aᶜ = ∅ := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_compl_iff,
          Set.mem_empty_iff_false, iff_false, not_and]
        rintro rfl
        exact not_not.mpr hxA
      rw [hemp, measure_empty]
    · have hx0 : ρ {x} = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hxA)
      exact le_antisymm ((measure_mono Set.inter_subset_left).trans hx0.le) zero_le
  have hρ_decomp : ρ = σ + ρ_pa := by
    dsimp only [σ, ρ_pa]
    rw [add_comm]
    exact (Measure.restrict_add_restrict_compl hA_meas).symm
  rcases Set.finite_or_infinite A with hA_fin | hA_inf
  · rcases A.eq_empty_or_nonempty with hA_emp | hA_ne
    · have hρ_pa_zero : ρ_pa = 0 := by
        dsimp only [ρ_pa]
        rw [hA_emp, Measure.restrict_empty]
      have hρ_eq_σ : ρ = σ := by
        rw [hρ_decomp, hρ_pa_zero, add_zero]
      have : NullSingletonClass ρ := hρ_eq_σ ▸ hσ_atomless
      exact symMultiTransportCost_lt_top_of_isAtomless ρ hω
    · let k : ℕ := hA_fin.toFinset.card
      have hk_pos : 0 < k := Finset.card_pos.mpr (hA_fin.toFinset_nonempty.mpr hA_ne)
      let e : Fin k ≃ A :=
        hA_fin.toFinset.equivFin.symm.trans (Equiv.subtypeEquivRight fun z ↦ hA_fin.mem_toFinset)
      let w₀ : Fin k → ℝ := fun r ↦ ρ.real {(e r).1}
      obtain ⟨τ, hτ_anti⟩ := exists_antitone_perm_fin k w₀
      let x : Fin k → EuclideanSpace ℝ (Fin d) := fun r ↦ (e (τ r)).1
      let b : Fin k → ℝ := fun r ↦ w₀ (τ r)
      have hx_inj : Function.Injective x := fun r₁ r₂ heq ↦
        τ.injective (e.injective (Subtype.ext heq))
      have hb_pos : ∀ r : Fin k, 0 < b r := by
        intro r
        dsimp only [b, w₀]
        exact ENNReal.toReal_pos (e (τ r)).2.ne' (measure_ne_top ρ _)
      have hb_anti : Antitone b := hτ_anti
      have hρ_pa_eq : ρ_pa = ∑ r : Fin k, ENNReal.ofReal (b r) • Measure.dirac (x r) := by
        ext S hS
        dsimp only [ρ_pa]
        rw [Measure.restrict_apply hS, finset_sum_measure_apply_main]
        have hS_inter : S ∩ A = (Finset.image x Finset.univ : Set _) ∩ S := by
          ext z
          simp only [Set.mem_inter_iff, Finset.coe_image, Finset.coe_univ, Set.image_univ,
            Set.mem_range, and_comm]
          refine and_congr_right' ⟨fun hz ↦ ?_, ?_⟩
          · refine ⟨τ.symm (e.symm ⟨z, hz⟩), ?_⟩
            dsimp only [x]
            simp
          · rintro ⟨r, rfl⟩
            exact (e (τ r)).2
        rw [hS_inter]
        have hbi_union :
            (Finset.image x Finset.univ : Set (EuclideanSpace ℝ (Fin d))) ∩ S =
              ⋃ r ∈ (Finset.univ : Finset (Fin k)), ({x r} ∩ S) := by
          ext z
          simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_inter_iff,
            Set.mem_range, Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion,
            Set.mem_singleton_iff]
          exact ⟨fun ⟨⟨r, hr⟩, hzS⟩ ↦ ⟨r, hr.symm, hzS⟩, fun ⟨r, hr, hzS⟩ ↦ ⟨⟨r, hr.symm⟩, hzS⟩⟩
        rw [hbi_union, measure_biUnion_finset]
        · refine Finset.sum_congr rfl fun r _ ↦ ?_
          by_cases hxr : x r ∈ S
          · have hinter : ({x r} : Set (EuclideanSpace ℝ (Fin d))) ∩ S = {x r} :=
              Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hxr)
            rw [hinter]
            simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hS, Set.indicator_of_mem hxr,
              Pi.one_apply, mul_one, b, w₀, x]
            exact (ENNReal.ofReal_toReal (measure_ne_top ρ _)).symm
          · have hinter : ({x r} : Set (EuclideanSpace ℝ (Fin d))) ∩ S = ∅ :=
              Set.singleton_inter_eq_empty.mpr hxr
            rw [hinter, measure_empty]
            simp [hxr]
        · intro r₁ _ r₂ _ hne
          refine Disjoint.mono Set.inter_subset_left Set.inter_subset_left ?_
          exact Set.disjoint_singleton.mpr (fun heq ↦ hne (hx_inj heq))
        · intro r _
          exact (measurableSet_singleton _).inter hS
      have hρ_eq : ρ = σ + ∑ r : Fin k, ENNReal.ofReal (b r) • Measure.dirac (x r) := by
        rw [hρ_decomp, hρ_pa_eq]
      by_cases hkN : k ≤ N
      · exact exists_symmetric_plan_of_le_N_atoms hkN x hx_inj b hb_pos hb_anti σ ρ hρ_eq hconc hω
      · exact exists_symmetric_plan_of_gt_N_atoms (by omega) x hx_inj b hb_pos hb_anti σ ρ hρ_eq
          hconc hω
  · have hcnt' : Countable A := hA_cnt.to_subtype
    have hinf' : Infinite A := hA_inf.to_subtype
    let e : ℕ ≃ A :=
      (@Denumerable.ofEncodableOfInfinite A (Encodable.ofCountable A) hinf').eqv.symm
    let x₀ : ℕ → EuclideanSpace ℝ (Fin d) := fun n ↦ (e n).1
    let b₀ : ℕ → ℝ := fun n ↦ ρ.real {x₀ n}
    have hx₀_inj : Function.Injective x₀ := fun n₁ n₂ heq ↦ e.injective (Subtype.ext heq)
    have hb₀_pos : ∀ n : ℕ, 0 < b₀ n := fun n ↦
      ENNReal.toReal_pos (e n).2.ne' (measure_ne_top ρ _)
    have hb₀_summ : Summable b₀ := by
      refine summable_of_sum_range_le (fun n ↦ (hb₀_pos n).le) (c := 1) fun K ↦ ?_
      have hsum_enn :
          ENNReal.ofReal (∑ n ∈ Finset.range K, b₀ n) ≤ ρ Set.univ := by
        rw [ENNReal.ofReal_sum_of_nonneg fun n _ ↦ (hb₀_pos n).le]
        have hterm :
            (∑ n ∈ Finset.range K, ENNReal.ofReal (b₀ n)) =
              ∑ n ∈ Finset.range K, ρ {x₀ n} := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          exact ENNReal.ofReal_toReal (measure_ne_top ρ _)
        rw [hterm, ← measure_biUnion_finset]
        · exact measure_mono (Set.subset_univ _)
        · intro n₁ _ n₂ _ hne
          exact Set.disjoint_singleton.mpr (fun heq ↦ hne (hx₀_inj heq))
        · intro n _; exact measurableSet_singleton _
      have hle1 : ENNReal.ofReal (∑ n ∈ Finset.range K, b₀ n) ≤ 1 := by
        rwa [measure_univ] at hsum_enn
      have htoReal := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top ENNReal.one_ne_top).mpr hle1
      rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun n _ ↦ (hb₀_pos n).le),
        ENNReal.toReal_one] at htoReal
    obtain ⟨τ, hτ_anti⟩ := exists_antitone_perm_nat hb₀_pos hb₀_summ
    let x : ℕ → EuclideanSpace ℝ (Fin d) := fun j ↦ x₀ (τ j)
    let b : ℕ → ℝ := fun j ↦ b₀ (τ j)
    have hx_inj : Function.Injective x := hx₀_inj.comp τ.injective
    have hb_pos : ∀ j : ℕ, 0 < b j := fun j ↦ hb₀_pos (τ j)
    have hb_anti : Antitone b := hτ_anti
    have hb_sum : Summable b := (τ.summable_iff).mpr hb₀_summ
    have hρ_pa_eq : ρ_pa = Measure.sum fun j : ℕ ↦ ENNReal.ofReal (b j) • Measure.dirac (x j) := by
      ext S hS
      dsimp only [ρ_pa]
      rw [Measure.restrict_apply hS, Measure.sum_apply _ hS]
      have hS_inter : S ∩ A = ⋃ j : ℕ, ({x j} ∩ S) := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_singleton_iff]
        refine ⟨fun ⟨hzS, hzA⟩ ↦ ?_, fun ⟨j, hxj_eq, hzS⟩ ↦ ⟨hzS, hxj_eq ▸ (e (τ j)).2⟩⟩
        refine ⟨τ.symm (e.symm ⟨z, hzA⟩), ?_, hzS⟩
        dsimp only [x, x₀]
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rw [hS_inter, measure_iUnion]
      · refine tsum_congr fun j ↦ ?_
        by_cases hxj : x j ∈ S
        · have hinter : ({x j} : Set (EuclideanSpace ℝ (Fin d))) ∩ S = {x j} :=
            Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hxj)
          rw [hinter]
          simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hS, Set.indicator_of_mem hxj,
            Pi.one_apply, mul_one, b, b₀, x]
          exact (ENNReal.ofReal_toReal (measure_ne_top ρ _)).symm
        · have hinter : ({x j} : Set (EuclideanSpace ℝ (Fin d))) ∩ S = ∅ :=
            Set.singleton_inter_eq_empty.mpr hxj
          rw [hinter, measure_empty]
          simp [hxj]
      · intro j₁ j₂ hne
        refine Disjoint.mono Set.inter_subset_left Set.inter_subset_left ?_
        exact Set.disjoint_singleton.mpr (fun heq ↦ hne (hx_inj heq))
      · intro j
        exact (measurableSet_singleton _).inter hS
    have hρ_eq :
        ρ = σ + Measure.sum fun j : ℕ ↦ ENNReal.ofReal (b j) • Measure.dirac (x j) := by
      rw [hρ_decomp, hρ_pa_eq]
    exact exists_symmetric_plan_of_countable_atoms x hx_inj b hb_pos hb_anti hb_sum σ ρ hρ_eq
      hconc hω

/-- Theorem 1.1 (general multi-marginal problem): for any `N ≥ 1`, `d ≥ 1`,
any repulsive modulus `ω`, and any Borel probability measure `ρ` on `ℝ^d` satisfying
`μ(ρ) < 1 / N` (Equation (4)), the unconstrained multi-marginal repulsive transport
cost infimum `multiTransportCost (repulsiveCost (N := N) ω) ρ` is finite. -/
theorem multiTransportCost_lt_top_of_concentration_lt_inv {N d : ℕ} [NeZero N] [NeZero d]
    {ρ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ρ]
    (hconc : concentration ρ < (N : ℝ≥0∞)⁻¹)
    {ω : ℝ → ℝ} (hω : IsRepulsiveModulus ω) :
    multiTransportCost (repulsiveCost (N := N) ω) ρ < ⊤ :=
  lt_of_le_of_lt (multiTransportCost_le_symMultiTransportCost _ ρ)
    (symMultiTransportCost_lt_top_of_concentration_lt_inv hconc hω)

end Papers.arxiv_1702_06301

end
