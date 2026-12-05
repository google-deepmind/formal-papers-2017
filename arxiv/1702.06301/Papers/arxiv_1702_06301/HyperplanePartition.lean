module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ugo Bindini, "Marginals with finite repulsive cost", arXiv:1702.06301v5 (2017-02-21; Can. J. Math.
72 (2020), 373-391, DOI 10.4153/S0008414X18000664), https://arxiv.org/abs/1702.06301v5. Original
paper copyright (c) 2017 Ugo Bindini, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Hyperplane Slicing and Partitions of Non-Atomic Measures

This module formalizes Subsection 2.1 ("Partitions of non-atomic measures") of Ugo Bindini,
*Marginals with finite repulsive cost* (`arXiv:1702.06301v5`):

1. A countability criterion for families of positive-measure sets with null pairwise
   intersections in a finite measure space;
2. Existence of a $k$-dimensional linear subspace ($k \le d - 1$) whose affine cosets are all null,
   and hence a nonzero direction $y \in \mathbb{R}^d \setminus \{0\}$ ($d \ge 1$) such that
   every affine hyperplane orthogonal to $y$ is null for a given finite atomless Borel measure;
3. Measurable partitions of $\mathbb{R}^d$ into sets of prescribed positive masses for a finite
   atomless Borel measure;
4. Separated measurable partitions of $\mathbb{R}^d$ into sets of prescribed nonnegative masses
   summing to strictly less than the total mass, with a uniform positive inter-piece distance
   bound.

## Main declarations

- `Papers.arxiv_1702_06301.countable_of_pos_of_pairwise_null`: countability of any family of
  measurable positive-measure sets with null pairwise intersections in a finite measure space.
- `Papers.arxiv_1702_06301.exists_subspace_forall_coset_null`: existence of a $k$-dimensional
  subspace ($k \le d - 1$) whose affine translates all have measure zero.
- `Papers.arxiv_1702_06301.exists_dir_forall_hyperplane_measure_eq_zero`: existence of a nonzero
  direction whose orthogonal affine hyperplanes all have measure zero for a finite atomless Borel
  measure on $\mathbb{R}^d$ ($d \ge 1$).
- `Papers.arxiv_1702_06301.exists_measurable_partition_of_isAtomless`: measurable partition of
  $\mathbb{R}^d$ with prescribed positive masses summing to the total mass.
- `Papers.arxiv_1702_06301.exists_separated_measurable_partition_of_isAtomless`: uniformly
  separated measurable sets of prescribed nonnegative masses summing to strictly less than the
  total mass, together with a measurable remainder set.

## Source correspondence

`arXiv:1702.06301v5`, Section 2, Subsection 2.1 ("Partitions of non-atomic measures"):
- Proposition 2.2: `exists_dir_forall_hyperplane_measure_eq_zero`
- Lemma 2.3: `countable_of_pos_of_pairwise_null`
- Lemma 2.4: `exists_subspace_forall_coset_null`
- Corollary 2.5: `exists_measurable_partition_of_isAtomless`
- Corollary 2.6: `exists_separated_measurable_partition_of_isAtomless`
-/

public section

open Set Filter Function MeasureTheory
open scoped ENNReal NNReal Topology Pointwise

namespace Papers.arxiv_1702_06301

section CountableFamily

private lemma measure_biUnion_finset_eq_sum_of_pairwise_null {X I : Type*} [MeasurableSpace X]
    {μ : Measure X} {E : I → Set X} (hE_meas : ∀ i, MeasurableSet (E i))
    (hE_inter : ∀ i j, i ≠ j → μ (E i ∩ E j) = 0) (s : Finset I) :
    μ (⋃ i ∈ s, E i) = ∑ i ∈ s, μ (E i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert has]
      have hU_meas : MeasurableSet (⋃ i ∈ s, E i) :=
        Finset.measurableSet_biUnion s fun i _ ↦ hE_meas i
      have h_inter_null : μ (E a ∩ ⋃ i ∈ s, E i) = 0 := by
        rw [inter_iUnion₂, ← Finset.set_biUnion_coe,
          measure_biUnion_null_iff s.countable_toSet]
        intro i his
        exact hE_inter a i (fun h ↦ has (h ▸ his))
      have h_add := measure_union_add_inter (μ := μ) (E a) hU_meas
      rw [h_inter_null, add_zero, ih] at h_add
      exact h_add

/-- If $(X, \mu)$ is a finite measure space and $\{E_i\}_{i \in I}$ is a family of measurable sets
each of strictly positive $\mu$-measure whose pairwise intersections have $\mu$-measure zero, then
the index type $I$ is countable. -/
theorem countable_of_pos_of_pairwise_null {X I : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {E : I → Set X}
    (hE_meas : ∀ i, MeasurableSet (E i)) (hE_pos : ∀ i, 0 < μ (E i))
    (hE_inter : ∀ i j, i ≠ j → μ (E i ∩ E j) = 0) : Countable I := by
  let S : ℕ → Set I := fun n ↦ {i | ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ < μ (E i)}
  have hS_fin : ∀ n : ℕ, (S n).Finite := by
    intro n
    by_contra hinf
    have hinf' : (S n).Infinite := hinf
    obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt
      (ENNReal.mul_ne_top (measure_ne_top μ univ) (ENNReal.natCast_ne_top (n + 1)))
    obtain ⟨s, hs_sub, hs_card⟩ := hinf'.exists_subset_card_eq m
    have hsum_le : ∑ _ ∈ s, ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ μ univ := by
      calc ∑ _ ∈ s, ((n + 1 : ℕ) : ℝ≥0∞)⁻¹
          ≤ ∑ i ∈ s, μ (E i) := Finset.sum_le_sum fun i hi ↦ (hs_sub hi).le
        _ = μ (⋃ i ∈ s, E i) :=
            (measure_biUnion_finset_eq_sum_of_pairwise_null hE_meas hE_inter s).symm
        _ ≤ μ univ := measure_mono (subset_univ _)
    rw [Finset.sum_const, hs_card, nsmul_eq_mul] at hsum_le
    have hpos_ne : ((n + 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have htop_ne : ((n + 1 : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top (n + 1)
    have hlt : μ univ * (n + 1 : ℕ) < (m : ℝ≥0∞) := hm
    have hle' : (m : ℝ≥0∞) ≤ μ univ * (n + 1 : ℕ) := by
      calc (m : ℝ≥0∞) = (m : ℝ≥0∞) * (((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * (n + 1 : ℕ)) := by
            rw [ENNReal.inv_mul_cancel hpos_ne htop_ne, mul_one]
        _ = ((m : ℝ≥0∞) * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) * (n + 1 : ℕ) := by ring
        _ ≤ μ univ * (n + 1 : ℕ) := mul_le_mul_left hsum_le _
    exact (lt_of_lt_of_le hlt hle').false
  have huniv_cov : (univ : Set I) ⊆ ⋃ n : ℕ, S n := by
    intro i _
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (hE_pos i).ne'
    refine mem_iUnion.mpr ⟨n, ?_⟩
    exact lt_of_le_of_lt (ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr (Nat.le_succ n))) hn
  exact Set.countable_univ_iff.mp
    ((countable_iUnion fun n ↦ (hS_fin n).countable).mono huniv_cov)

end CountableFamily

section HyperplaneSlicing

private lemma measurableSet_affine_coset {d : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    MeasurableSet {z : EuclideanSpace ℝ (Fin d) | z - x ∈ V} :=
  V.isClosed_of_finiteDimensional.measurableSet.preimage
    (continuous_id.sub continuous_const).measurable

private lemma exists_pair_disjoint_span_of_two_le_finrank {Q : Type*} [AddCommGroup Q]
    [Module ℝ Q] [FiniteDimensional ℝ Q] (hdim : 2 ≤ Module.finrank ℝ Q) :
    ∃ (u v : Q), (∀ r : ℝ, u + r • v ≠ 0) ∧
      ∀ r₁ r₂ : ℝ, r₁ ≠ r₂ →
        (Submodule.span ℝ {u + r₁ • v}) ⊓ (Submodule.span ℝ {u + r₂ • v}) = ⊥ := by
  let b := Module.finBasis ℝ Q
  have hcard : 1 < Fintype.card (Fin (Module.finrank ℝ Q)) := by
    rw [Fintype.card_fin]; omega
  obtain ⟨i₀, i₁, hne⟩ := Fintype.one_lt_card_iff.mp hcard
  have hr00 : b.repr (b i₀) i₀ = 1 := by
    rw [Module.Basis.repr_self, Finsupp.single_eq_same]
  have hr10 : b.repr (b i₁) i₀ = 0 := by
    rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne hne]
  have hr01 : b.repr (b i₀) i₁ = 0 := by
    rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne hne.symm]
  have hr11 : b.repr (b i₁) i₁ = 1 := by
    rw [Module.Basis.repr_self, Finsupp.single_eq_same]
  refine ⟨b i₀, b i₁, fun r h0 ↦ ?_, fun r₁ r₂ hr ↦ ?_⟩
  · have h0' := congrArg (fun x ↦ b.repr x i₀) h0
    simp only [map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
      hr00, hr10, smul_eq_mul, mul_zero, add_zero, map_zero, Finsupp.coe_zero, Pi.zero_apply,
      one_ne_zero] at h0'
  · rw [eq_bot_iff]
    intro w hw
    rcases Submodule.mem_inf.mp hw with ⟨hw₁, hw₂⟩
    rw [Submodule.mem_span_singleton] at hw₁ hw₂
    rcases hw₁ with ⟨a₁, rfl⟩
    rcases hw₂ with ⟨a₂, ha₂⟩
    have hi₀ := congrArg (fun x ↦ b.repr x i₀) ha₂
    have hi₁ := congrArg (fun x ↦ b.repr x i₁) ha₂
    simp only [map_smul, map_add, Finsupp.coe_smul, Finsupp.coe_add, Pi.smul_apply, Pi.add_apply,
      hr00, hr10, hr01, hr11, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at hi₀ hi₁
    have ha1 : a₁ = 0 := by
      by_contra hne0
      have hi₁' : a₁ * r₂ = a₁ * r₁ := by rwa [hi₀] at hi₁
      exact hr.symm (mul_left_cancel₀ hne0 hi₁')
    simp [ha1]

/-- Lemma 2.4: for a finite atomless Borel measure $\sigma$ on $\mathbb{R}^d$ and any
$k \le d - 1$, there exists a $k$-dimensional linear subspace $V \subseteq \mathbb{R}^d$ such that
every affine translate $x + V$ has $\sigma$-measure zero. -/
theorem exists_subspace_forall_coset_null {d : ℕ}
    (σ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure σ] [NullSingletonClass σ] :
    ∀ k ≤ d - 1, ∃ V : Submodule ℝ (EuclideanSpace ℝ (Fin d)),
      Module.finrank ℝ V = k ∧ ∀ x : EuclideanSpace ℝ (Fin d), σ {z | z - x ∈ V} = 0 := by
  intro k
  induction k with
  | zero =>
      intro _
      refine ⟨⊥, finrank_bot ℝ _, fun x ↦ ?_⟩
      have heq : {z : EuclideanSpace ℝ (Fin d) | z - x ∈ (⊥ : Submodule ℝ _)} = {x} := by
        ext z; simp [sub_eq_zero]
      rw [heq]
      exact measure_singleton x
  | succ k ih =>
      intro hk1
      obtain ⟨V, hV_dim, hV_null⟩ := ih (by omega)
      let E := EuclideanSpace ℝ (Fin d)
      let Q := E ⧸ V
      have hQ_dim : 2 ≤ Module.finrank ℝ Q := by
        have h := Submodule.finrank_quotient_add_finrank V
        rw [finrank_euclideanSpace_fin, hV_dim] at h
        set dq := Module.finrank ℝ Q
        omega
      obtain ⟨u, v, huv_ne, huv_disj⟩ := exists_pair_disjoint_span_of_two_le_finrank hQ_dim
      let L : ℝ → Submodule ℝ Q := fun r ↦ Submodule.span ℝ {u + r • v}
      let W : ℝ → Submodule ℝ E := fun r ↦ (L r).comap V.mkQ
      have hVW : ∀ r, V ≤ W r := fun r x hx ↦ by
        simp [W, (Submodule.Quotient.mk_eq_zero V).mpr hx]
      have hW_dim : ∀ r, Module.finrank ℝ (W r) = k + 1 := by
        intro r
        let f : W r →ₗ[ℝ] L r := (V.mkQ.domRestrict (W r)).codRestrict (L r) fun x ↦ x.2
        have hf_surj : Function.Surjective f := by
          rintro ⟨y, hy⟩
          obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective V y
          exact ⟨⟨x, hy⟩, rfl⟩
        have hf_ker : LinearMap.ker f = V.comap (W r).subtype := by
          ext ⟨x, hx⟩
          rw [LinearMap.mem_ker, Submodule.mem_comap]
          change (⟨V.mkQ x, hx⟩ : L r) = 0 ↔ x ∈ V
          rw [Subtype.ext_iff]
          exact Submodule.Quotient.mk_eq_zero V
        have hker_dim : Module.finrank ℝ (LinearMap.ker f) = k := by
          rw [hf_ker, (Submodule.comapSubtypeEquivOfLe (hVW r)).finrank_eq, hV_dim]
        have hrng_dim : Module.finrank ℝ (LinearMap.range f) = 1 := by
          rw [LinearMap.range_eq_top.mpr hf_surj, finrank_top, finrank_span_singleton (huv_ne r)]
        have h_rk := LinearMap.finrank_range_add_finrank_ker f
        rw [hrng_dim, hker_dim] at h_rk
        omega
      have hW_inf : ∀ r₁ r₂, r₁ ≠ r₂ → W r₁ ⊓ W r₂ = V := by
        intro r₁ r₂ hr
        ext x
        simp only [W, Submodule.mem_inf, Submodule.mem_comap]
        constructor
        · intro h
          have hmem : V.mkQ x ∈ (⊥ : Submodule ℝ Q) :=
            huv_disj r₁ r₂ hr ▸ Submodule.mem_inf.mpr h
          exact (Submodule.Quotient.mk_eq_zero V).mp (by simpa using hmem)
        · intro hx
          simp [(Submodule.Quotient.mk_eq_zero V).mpr hx]
      have h_exists_r : ∃ r : ℝ, ∀ x : E, σ {z | z - x ∈ W r} = 0 := by
        by_contra h_all
        push Not at h_all
        let I := Σ r : ℝ, E ⧸ W r
        let A : I → Set E := fun i ↦ (W i.1).mkQ ⁻¹' {i.2}
        have hA_coset : ∀ i : I, ∃ x : E, A i = {z | z - x ∈ W i.1} := by
          rintro ⟨r, q⟩
          obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (W r) q
          refine ⟨x, ?_⟩
          ext z
          simp [A, Submodule.Quotient.eq]
        let B := {i : I | 0 < σ (A i)}
        have hB_meas : ∀ b : B, MeasurableSet (A b.1) := by
          intro b
          obtain ⟨x, hx⟩ := hA_coset b.1
          rw [hx]
          exact measurableSet_affine_coset (W b.1.1) x
        have hB_inter : ∀ b₁ b₂ : B, b₁ ≠ b₂ → σ (A b₁.1 ∩ A b₂.1) = 0 := by
          intro b₁ b₂ hne
          rcases eq_or_ne b₁.1.1 b₂.1.1 with hr | hr
          · rcases b₁ with ⟨⟨r, q₁⟩, hb₁⟩
            rcases b₂ with ⟨⟨r', q₂⟩, hb₂⟩
            dsimp at hr
            subst hr
            have hq : q₁ ≠ q₂ := fun hq ↦ hne (Subtype.ext (by simp [hq]))
            have hdisj : A ⟨r, q₁⟩ ∩ A ⟨r, q₂⟩ = ∅ := by
              ext z
              simp only [A, mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false,
                iff_false, not_and]
              exact fun h1 h2 ↦ hq (h1.symm.trans h2)
            rw [hdisj, measure_empty]
          · obtain ⟨x₁, hx₁⟩ := hA_coset b₁.1
            obtain ⟨x₂, hx₂⟩ := hA_coset b₂.1
            rw [hx₁, hx₂]
            rcases Set.eq_empty_or_nonempty
              ({z | z - x₁ ∈ W b₁.1.1} ∩ {z | z - x₂ ∈ W b₂.1.1}) with hemp | ⟨x₀, hx₀⟩
            · rw [hemp, measure_empty]
            · have hsub : {z | z - x₁ ∈ W b₁.1.1} ∩ {z | z - x₂ ∈ W b₂.1.1} ⊆
                  {z | z - x₀ ∈ V} := by
                intro z hz
                simp only [Set.mem_ofPred_eq] at hz ⊢
                rw [← hW_inf b₁.1.1 b₂.1.1 hr, Submodule.mem_inf]
                refine ⟨?_, ?_⟩
                · have h1 : (z - x₁) - (x₀ - x₁) ∈ W b₁.1.1 :=
                    (W b₁.1.1).sub_mem hz.1 hx₀.1
                  simpa [sub_sub_sub_cancel_right] using h1
                · have h2 : (z - x₂) - (x₀ - x₂) ∈ W b₂.1.1 :=
                    (W b₂.1.1).sub_mem hz.2 hx₀.2
                  simpa [sub_sub_sub_cancel_right] using h2
              exact measure_mono_null hsub (hV_null x₀)
        have hB_cnt : Countable B :=
          countable_of_pos_of_pairwise_null hB_meas (fun b ↦ b.2) hB_inter
        have hrng_cnt : (Set.range (fun b : B ↦ b.1.1)).Countable := Set.countable_range _
        have hrng_univ : Set.range (fun b : B ↦ b.1.1) = Set.univ := by
          ext r
          simp only [mem_range, mem_univ, iff_true]
          obtain ⟨x, hx⟩ := h_all r
          have hpos : 0 < σ (A ⟨r, (W r).mkQ x⟩) := by
            have heq : A ⟨r, (W r).mkQ x⟩ = {z | z - x ∈ W r} := by
              ext z; simp [A, Submodule.Quotient.eq]
            rw [heq]
            exact pos_iff_ne_zero.mpr hx
          exact ⟨⟨⟨r, (W r).mkQ x⟩, hpos⟩, rfl⟩
        rw [hrng_univ] at hrng_cnt
        exact Cardinal.not_countable_real hrng_cnt
      obtain ⟨r, hr⟩ := h_exists_r
      exact ⟨W r, hW_dim r, hr⟩

/-- For any $d \ge 1$ and any finite atomless Borel measure $\sigma$ on $\mathbb{R}^d$, there
exists a nonzero direction $y \in \mathbb{R}^d \setminus \{0\}$ such that every affine hyperplane
orthogonal to $y$ has $\sigma$-measure zero. -/
theorem exists_dir_forall_hyperplane_measure_eq_zero {d : ℕ} [NeZero d]
    (σ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure σ] [NullSingletonClass σ] :
    ∃ y : EuclideanSpace ℝ (Fin d), y ≠ 0 ∧ ∀ t : ℝ, σ {x | inner ℝ x y = t} = 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨V, hV_dim, hV_null⟩ := exists_subspace_forall_coset_null σ (d - 1) le_rfl
  have horth_dim : Module.finrank ℝ Vᗮ = 1 := by
    have h := Submodule.finrank_add_finrank_orthogonal V
    rw [finrank_euclideanSpace_fin, hV_dim] at h
    have hd : 1 ≤ d := NeZero.one_le
    set dorth := Module.finrank ℝ Vᗮ
    omega
  have horth_ne_bot : Vᗮ ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at horth_dim
    exact zero_ne_one horth_dim
  obtain ⟨y, hy_mem, hy_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne_bot
  have hspan_eq : Submodule.span ℝ {y} = Vᗮ := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem]
      exact hy_mem
    · rw [finrank_span_singleton hy_ne, horth_dim]
  refine ⟨y, hy_ne, fun t ↦ ?_⟩
  rcases Set.eq_empty_or_nonempty {x : E | inner ℝ x y = t} with hemp | ⟨x₀, hx₀⟩
  · rw [hemp, measure_empty]
  · have hsub : {x : E | inner ℝ x y = t} ⊆ {x : E | x - x₀ ∈ V} := by
      intro x hx
      have hinner : inner ℝ (x - x₀) y = 0 := by
        rw [inner_sub_left, hx, hx₀, sub_self]
      have horth : x - x₀ ∈ (Submodule.span ℝ {y})ᗮ := by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
        exact hinner
      rw [hspan_eq, Submodule.orthogonal_orthogonal] at horth
      exact horth
    exact measure_mono_null hsub (hV_null x₀)

end HyperplaneSlicing

section HyperplanePartitions

private lemma measurableSet_halfspace_le {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin d) | inner ℝ x y ≤ t} :=
  (isClosed_le (Continuous.inner continuous_id continuous_const) continuous_const).measurableSet

private lemma tendsto_halfspace_real_of_ae {d : ℕ}
    (σ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure σ]
    (y : EuclideanSpace ℝ (Fin d)) (u : ℕ → ℝ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (hS : MeasurableSet S)
    (h_ae : ∀ᵐ x ∂σ, Tendsto
      (fun n ↦ ({z : EuclideanSpace ℝ (Fin d) | inner ℝ z y ≤ u n}).indicator
        (1 : EuclideanSpace ℝ (Fin d) → ℝ) x)
      atTop (𝓝 (S.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) x))) :
    Tendsto (fun n ↦ σ.real {z | inner ℝ z y ≤ u n}) atTop (𝓝 (σ.real S)) := by
  have hint := MeasureTheory.tendsto_integral_of_dominated_convergence
    (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ))
    (fun n ↦ aestronglyMeasurable_const.indicator (measurableSet_halfspace_le y (u n)))
    (integrable_const (1 : ℝ))
    (fun n ↦ Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ {z : EuclideanSpace ℝ (Fin d) | inner ℝ z y ≤ u n}
      · simp only [hx, indicator_of_mem]
        exact norm_one.le
      · simp only [hx, not_false_eq_true, indicator_of_notMem, norm_zero, zero_le_one])
    h_ae
  rw [MeasureTheory.integral_indicator_one hS] at hint
  exact hint.congr fun n ↦
    MeasureTheory.integral_indicator_one (measurableSet_halfspace_le y (u n))

private lemma continuous_halfspace_real {d : ℕ}
    (σ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure σ]
    (y : EuclideanSpace ℝ (Fin d)) (hy_null : ∀ t : ℝ, σ {x | inner ℝ x y = t} = 0) :
    Continuous (fun t : ℝ ↦ σ.real {x | inner ℝ x y ≤ t}) := by
  rw [continuous_iff_seqContinuous]
  intro u t hu
  let E := EuclideanSpace ℝ (Fin d)
  let H : ℝ → Set E := fun s ↦ {x | inner ℝ x y ≤ s}
  refine tendsto_halfspace_real_of_ae σ y u (H t) (measurableSet_halfspace_le y t) ?_
  have hnull : {x : E | inner ℝ x y ≠ t} ∈ ae σ := by
    rw [mem_ae_iff]
    have hcompl : ({x : E | inner ℝ x y ≠ t})ᶜ = {x : E | inner ℝ x y = t} := by ext; simp
    rw [hcompl]
    exact hy_null t
  filter_upwards [hnull] with x hx
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · have hxt : (H t).indicator (1 : E → ℝ) x = 1 := by simp [H, hlt.le]
    rw [hxt]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hu.eventually (lt_mem_nhds hlt)] with n hn
    simp [hn.le]
  · have hxt : (H t).indicator (1 : E → ℝ) x = 0 := by simp [H, not_le.mpr hgt]
    rw [hxt]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hu.eventually (gt_mem_nhds hgt)] with n hn
    simp [not_le.mpr hn]

private lemma exists_halfspace_real_eq {d : ℕ}
    (σ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure σ]
    (y : EuclideanSpace ℝ (Fin d)) (hy_null : ∀ t : ℝ, σ {x | inner ℝ x y = t} = 0)
    {c : ℝ} (hc0 : 0 < c) (hctop : c < σ.real univ) :
    ∃ t : ℝ, σ.real {x | inner ℝ x y ≤ t} = c := by
  let E := EuclideanSpace ℝ (Fin d)
  let F : ℝ → ℝ := fun t ↦ σ.real {x | inner ℝ x y ≤ t}
  have hcont : Continuous F := continuous_halfspace_real σ y hy_null
  have hmono : Monotone F := fun s t hst ↦
    measureReal_mono (fun _ (hx : inner _ _ y ≤ s) ↦ hx.trans hst)
  have hlim_bot : Tendsto (fun n : ℕ ↦ F (-(n : ℝ))) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = σ.real (∅ : Set E) := by simp
    rw [h0]
    refine tendsto_halfspace_real_of_ae σ y (fun n : ℕ ↦ -(n : ℝ)) ∅ MeasurableSet.empty ?_
    refine Eventually.of_forall fun x ↦ ?_
    simp only [indicator_empty]
    refine tendsto_const_nhds.congr' ?_
    have hbot : Tendsto (fun n : ℕ ↦ -(n : ℝ)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
    filter_upwards [tendsto_atBot.mp hbot (inner ℝ x y - 1)] with n hn
    have hlt : -(n : ℝ) < inner ℝ x y := by linarith
    simp [not_le.mpr hlt]
  have hlim_top : Tendsto (fun n : ℕ ↦ F (n : ℝ)) atTop (𝓝 (σ.real univ)) := by
    refine tendsto_halfspace_real_of_ae σ y (fun n : ℕ ↦ (n : ℝ)) univ MeasurableSet.univ ?_
    refine Eventually.of_forall fun x ↦ ?_
    simp only [indicator_univ]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_atTop.mp tendsto_natCast_atTop_atTop (inner ℝ x y)] with n hn
    simp [hn]
  obtain ⟨na, hna⟩ := ((tendsto_order.mp hlim_bot).2 c hc0).exists
  obtain ⟨nb, hnb⟩ := ((tendsto_order.mp hlim_top).1 c hctop).exists
  have hab : -(na : ℝ) ≤ (nb : ℝ) := by
    by_contra hlt
    push Not at hlt
    linarith [hmono hlt.le, hna, hnb]
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc hab hcont.continuousOn ⟨hna.le, hnb.le⟩
  exact ⟨t, ht⟩

private lemma exists_hyperplane_slabs {d m : ℕ} [NeZero m]
    (σ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure σ]
    (y : EuclideanSpace ℝ (Fin d)) (hy_null : ∀ t : ℝ, σ {x | inner ℝ x y = t} = 0)
    (w : Fin m → ℝ) (hw_pos : ∀ j, 0 < w j) (hw_sum : ∑ j, w j = σ.real univ) :
    ∃ (t : Fin (m - 1) → ℝ) (E : Fin m → Set (EuclideanSpace ℝ (Fin d))),
      StrictMono t ∧
      (∀ j, MeasurableSet (E j)) ∧
      Pairwise (Disjoint on E) ∧
      (⋃ j, E j) = univ ∧
      (∀ j, σ (E j) = ENNReal.ofReal (w j)) ∧
      ∀ (i j : Fin m) (hij : i.1 + 1 < j.1), ∀ x ∈ E i, ∀ z ∈ E j,
        t ⟨i.1 + 1, lt_of_lt_of_le hij (Nat.le_sub_one_of_lt j.2)⟩ -
          t ⟨i.1, lt_of_lt_of_le (Nat.lt_of_succ_lt hij) (Nat.le_sub_one_of_lt j.2)⟩ ≤
            dist x z * ‖y‖ := by
  let E := EuclideanSpace ℝ (Fin d)
  let F : ℝ → ℝ := fun s ↦ σ.real {x | inner ℝ x y ≤ s}
  have hF_mono : Monotone F := fun s₁ s₂ hs ↦
    measureReal_mono (fun _ (hx : inner _ _ y ≤ s₁) ↦ hx.trans hs)
  let c : Fin (m - 1) → ℝ := fun r ↦
    ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 ≤ r.1), w j
  have hc_pos : ∀ r : Fin (m - 1), 0 < c r := by
    intro r
    have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
    refine Finset.sum_pos' (fun j _ ↦ (hw_pos j).le) ⟨⟨0, hm0⟩, ?_, hw_pos _⟩
    simp
  have hc_lt : ∀ r : Fin (m - 1), c r < σ.real univ := by
    intro r
    have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
    have hr2 : r.1 < m - 1 := r.2
    have hlt_m : m - 1 < m := Nat.sub_lt hm0 zero_lt_one
    rw [← hw_sum]
    refine Finset.sum_lt_sum_of_subset (Finset.filter_subset _ _)
      (Finset.mem_univ ⟨m - 1, hlt_m⟩) ?_ (hw_pos _) (fun j _ _ ↦ (hw_pos j).le)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
    omega
  have hc_mono : StrictMono c := by
    intro r₁ r₂ hr
    have hr' : r₁.1 < r₂.1 := Fin.lt_def.mp hr
    have hr2_lt : r₂.1 < m := by omega
    refine Finset.sum_lt_sum_of_subset (i := ⟨r₂.1, hr2_lt⟩) ?_ ?_ ?_ (hw_pos _)
      (fun j _ _ ↦ (hw_pos j).le)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      omega
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact le_rfl
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
      exact hr'
  choose t ht using fun r : Fin (m - 1) ↦
    exists_halfspace_real_eq σ y hy_null (hc_pos r) (hc_lt r)
  have ht_mono : StrictMono t := by
    intro r₁ r₂ hr
    refine lt_of_not_ge fun hle ↦ ?_
    have h1 := hF_mono hle
    dsimp [F] at h1
    rw [ht r₁, ht r₂] at h1
    exact (hc_mono hr).not_ge h1
  let slab : Fin m → Set E := fun j ↦
    {x | (∀ h : 0 < j.1, t ⟨j.1 - 1, by omega⟩ < inner ℝ x y) ∧
         (∀ h : j.1 + 1 < m, inner ℝ x y ≤ t ⟨j.1, by omega⟩)}
  refine ⟨t, slab, ht_mono, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    have h1 : MeasurableSet {x : E | ∀ h : 0 < j.1, t ⟨j.1 - 1, by omega⟩ < inner ℝ x y} := by
      by_cases hj : 0 < j.1
      · simp only [hj, forall_true_left]
        exact (isOpen_lt continuous_const
          (Continuous.inner continuous_id continuous_const)).measurableSet
      · simp [hj]
    have h2 : MeasurableSet {x : E | ∀ h : j.1 + 1 < m, inner ℝ x y ≤ t ⟨j.1, by omega⟩} := by
      by_cases hj : j.1 + 1 < m
      · simp only [hj, forall_true_left]
        exact measurableSet_halfspace_le y _
      · simp [hj]
    exact h1.inter h2
  · intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have hi_le : inner ℝ x y ≤ t ⟨i.1, by omega⟩ := hxi.2 (by omega)
      have hj_gt : t ⟨j.1 - 1, by omega⟩ < inner ℝ x y := hxj.1 (by omega)
      have ht_le : t ⟨i.1, by omega⟩ ≤ t ⟨j.1 - 1, by omega⟩ :=
        ht_mono.monotone (Fin.mk_le_mk.mpr (by omega))
      linarith
    · have hj_le : inner ℝ x y ≤ t ⟨j.1, by omega⟩ := hxj.2 (by omega)
      have hi_gt : t ⟨i.1 - 1, by omega⟩ < inner ℝ x y := hxi.1 (by omega)
      have ht_le : t ⟨j.1, by omega⟩ ≤ t ⟨i.1 - 1, by omega⟩ :=
        ht_mono.monotone (Fin.mk_le_mk.mpr (by omega))
      linarith
  · ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    let S := Finset.univ.filter (fun r : Fin (m - 1) ↦ inner ℝ x y ≤ t r)
    by_cases hS : S.Nonempty
    · set r₀ := S.min' hS
      have hr₀_lt_m1 : r₀.1 < m - 1 := r₀.2
      have hr₀_lt_m : r₀.1 < m := by omega
      refine ⟨⟨r₀.1, hr₀_lt_m⟩, fun h0 ↦ ?_, fun _ ↦ ?_⟩
      · have hr0_pos : 0 < r₀.1 := h0
        have hr'_lt : r₀.1 - 1 < m - 1 := by omega
        have hlt_nat : r₀.1 - 1 < r₀.1 := by omega
        have hr' : (⟨r₀.1 - 1, hr'_lt⟩ : Fin (m - 1)) < r₀ := Fin.mk_lt_mk.mpr hlt_nat
        have hnot : (⟨r₀.1 - 1, hr'_lt⟩ : Fin (m - 1)) ∉ S := fun hm ↦
          not_lt.mpr (S.min'_le _ hm) hr'
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
        exact hnot
      · have hmem := S.min'_mem hS
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        exact hmem
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
      have hm1_lt : m - 1 < m := Nat.sub_lt hm0 zero_lt_one
      refine ⟨⟨m - 1, hm1_lt⟩, fun _ ↦ ?_, fun hlt ↦ by dsimp at hlt; omega⟩
      have hnot : (⟨m - 2, by omega⟩ : Fin (m - 1)) ∉ S := by
        rw [hS]
        exact Finset.notMem_empty _
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
      exact hnot
  · intro j
    have hreal : σ.real (slab j) = w j := by
      by_cases hm1 : m = 1
      · have hslab : slab j = univ := by
          ext x
          simp only [slab, hm1, Set.mem_ofPred_eq, mem_univ, iff_true]
          constructor <;> intro h <;> omega
        have hj0 : j = ⟨0, by omega⟩ := Fin.ext (by omega)
        rw [hslab, ← hw_sum, hj0]
        subst hm1
        rw [Fin.sum_univ_one]
        rfl
      · by_cases hj0 : j.1 = 0
        · have hslab : slab j = {x : E | inner ℝ x y ≤ t ⟨0, by omega⟩} := by
            ext x
            simp only [slab, hj0, Set.mem_ofPred_eq, lt_self_iff_false, IsEmpty.forall_iff,
              true_and]
            exact ⟨fun h ↦ h (by omega), fun h _ ↦ h⟩
          rw [hslab]
          change σ.real {x : E | inner ℝ x y ≤ t ⟨0, by omega⟩} = w j
          rw [ht ⟨0, by omega⟩]
          have hfilt : Finset.univ.filter (fun i : Fin m ↦ i.1 ≤ 0) = {j} := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.ext_iff, hj0]
            omega
          have hsum1 : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 ≤ 0), w i = w j := by
            rw [hfilt, Finset.sum_singleton]
          exact hsum1
        · by_cases hjtop : j.1 + 1 < m
          · let A := {x : E | inner ℝ x y ≤ t ⟨j.1, by omega⟩}
            let B := {x : E | inner ℝ x y ≤ t ⟨j.1 - 1, by omega⟩}
            have hslab : slab j = A \ B := by
              ext x
              simp only [slab, A, B, Set.mem_ofPred_eq, Set.mem_sdiff, not_le]
              constructor
              · intro h; exact ⟨h.2 hjtop, h.1 (by omega)⟩
              · intro h; exact ⟨fun _ ↦ h.2, fun _ ↦ h.1⟩
            have hBA : B ⊆ A := fun x (hx : inner ℝ x y ≤ _) ↦
              hx.trans (ht_mono.monotone (Fin.mk_le_mk.mpr (by omega)))
            rw [hslab, measureReal_sdiff (μ := σ) hBA (measurableSet_halfspace_le y _)]
            change σ.real {x : E | inner ℝ x y ≤ t ⟨j.1, by omega⟩} -
              σ.real {x : E | inner ℝ x y ≤ t ⟨j.1 - 1, by omega⟩} = w j
            rw [ht ⟨j.1, by omega⟩, ht ⟨j.1 - 1, by omega⟩]
            have hfilt : Finset.univ.filter (fun i : Fin m ↦ i.1 ≤ j.1) =
                insert j (Finset.univ.filter (fun i : Fin m ↦ i.1 ≤ j.1 - 1)) := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Fin.ext_iff]
              omega
            have hnotmem : j ∉ Finset.univ.filter (fun i : Fin m ↦ i.1 ≤ j.1 - 1) := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]; omega
            simp only [c, hfilt, Finset.sum_insert hnotmem, add_sub_cancel_right]
          · have hjend : j.1 = m - 1 := by omega
            let B := {x : E | inner ℝ x y ≤ t ⟨m - 2, by omega⟩}
            have hslab : slab j = univ \ B := by
              ext x
              simp only [slab, B, hjend, Set.mem_ofPred_eq, Set.mem_sdiff, mem_univ, true_and,
                not_le]
              constructor
              · intro h
                convert h.1 (by omega) using 2
              · intro h
                constructor
                · intro _
                  convert h using 2
                · intro hlt
                  omega
            rw [hslab, measureReal_sdiff (μ := σ) (subset_univ B) (measurableSet_halfspace_le y _)]
            change σ.real univ - σ.real {x : E | inner ℝ x y ≤ t ⟨m - 2, by omega⟩} = w j
            rw [ht ⟨m - 2, by omega⟩, ← hw_sum]
            have hfilt : Finset.univ =
                insert j (Finset.univ.filter (fun i : Fin m ↦ i.1 ≤ m - 2)) := by
              ext i
              simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
                Fin.ext_iff, hjend, true_iff]
              omega
            have hnotmem : j ∉ Finset.univ.filter (fun i : Fin m ↦ i.1 ≤ m - 2) := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]; omega
            conv_lhs => enter [1]; rw [hfilt, Finset.sum_insert hnotmem]
            simp [c]
    rw [← hreal, Measure.real, ENNReal.ofReal_toReal (measure_ne_top σ (slab j))]
  · intro i j hij x hxi z hzj
    have hj_lt : j.1 < m := j.2
    have hxi_le : inner ℝ x y ≤ t ⟨i.1, by omega⟩ := hxi.2 (by omega)
    have hzj_gt : t ⟨j.1 - 1, by omega⟩ < inner ℝ z y := hzj.1 (by omega)
    have ht_le : t ⟨i.1 + 1, by omega⟩ ≤ t ⟨j.1 - 1, by omega⟩ :=
      ht_mono.monotone (Fin.mk_le_mk.mpr (by omega))
    have hdiff : t ⟨i.1 + 1, by omega⟩ - t ⟨i.1, by omega⟩ ≤ inner ℝ (z - x) y := by
      rw [inner_sub_left]
      linarith
    have hcs : inner ℝ (z - x) y ≤ dist x z * ‖y‖ := by
      calc inner ℝ (z - x) y ≤ |inner ℝ (z - x) y| := le_abs_self _
        _ ≤ ‖z - x‖ * ‖y‖ := abs_real_inner_le_norm (z - x) y
        _ = dist z x * ‖y‖ := by rw [dist_eq_norm]
        _ = dist x z * ‖y‖ := by rw [dist_comm]
    exact hdiff.trans hcs

/-- Given $d \ge 1$, $k \ge 1$, a finite atomless Borel measure $\sigma$ on $\mathbb{R}^d$, and
positive reals $b_0, \dots, b_{k-1}$ summing to $\sigma(\mathbb{R}^d)$, there exists a measurable
partition $E_0, \dots, E_{k-1}$ of $\mathbb{R}^d$ with $\sigma(E_j) = b_j$ for every $j$. -/
theorem exists_measurable_partition_of_isAtomless {d k : ℕ} [NeZero d] [NeZero k]
    (σ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure σ] [NullSingletonClass σ]
    (b : Fin k → ℝ) (hb_pos : ∀ j, 0 < b j) (hb_sum : ∑ j, b j = σ.real Set.univ) :
    ∃ E : Fin k → Set (EuclideanSpace ℝ (Fin d)),
      (∀ j, MeasurableSet (E j)) ∧
      Pairwise (Disjoint on E) ∧
      (⋃ j, E j) = Set.univ ∧
      ∀ j, σ (E j) = ENNReal.ofReal (b j) := by
  obtain ⟨y, _, hy_null⟩ := exists_dir_forall_hyperplane_measure_eq_zero σ
  obtain ⟨_, E, _, hmeas, hdisj, hunion, hmass, _⟩ :=
    exists_hyperplane_slabs σ y hy_null b hb_pos hb_sum
  exact ⟨E, hmeas, hdisj, hunion, hmass⟩

/-- Given $d \ge 1$, $k \in \mathbb{N}$, a finite atomless Borel measure $\sigma$ on $\mathbb{R}^d$,
and nonnegative reals $b_0, \dots, b_{k-1}$ with $\sum_{j=0}^{k-1} b_j < \sigma(\mathbb{R}^d)$,
there exist a measurable remainder set $E_0$, pairwise disjoint measurable sets
$E_0', \dots, E_{k-1}'$ disjoint from $E_0$ partitioning $\mathbb{R}^d$ with $\sigma(E_j') = b_j$,
and a uniform separation $\delta > 0$ such that $\mathrm{dist}(x, z) \ge \delta$ whenever
$x \in E_i'$ and $z \in E_j'$ for $i \neq j$. -/
theorem exists_separated_measurable_partition_of_isAtomless {d k : ℕ} [NeZero d]
    (σ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure σ] [NullSingletonClass σ]
    (b : Fin k → ℝ) (hb_nonneg : ∀ j, 0 ≤ b j) (hb_sum : ∑ j, b j < σ.real Set.univ) :
    ∃ (E₀ : Set (EuclideanSpace ℝ (Fin d))) (E : Fin k → Set (EuclideanSpace ℝ (Fin d)))
      (δ : ℝ),
      0 < δ ∧
      MeasurableSet E₀ ∧
      (∀ j, MeasurableSet (E j)) ∧
      (∀ j, Disjoint E₀ (E j)) ∧
      Pairwise (Disjoint on E) ∧
      E₀ ∪ (⋃ j, E j) = Set.univ ∧
      (∀ j, σ (E j) = ENNReal.ofReal (b j)) ∧
      ∀ i j : Fin k, i ≠ j → ∀ x ∈ E i, ∀ z ∈ E j, δ ≤ dist x z := by
  let Space := EuclideanSpace ℝ (Fin d)
  let s : Finset (Fin k) := Finset.univ.filter (fun j : Fin k ↦ 0 < b j)
  have hb_zero_of_not_mem : ∀ j : Fin k, j ∉ s → b j = 0 := by
    intro j hj
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
    exact le_antisymm hj (hb_nonneg j)
  rcases Nat.eq_zero_or_pos s.card with hs0 | hs_pos
  · refine ⟨univ, fun _ ↦ ∅, 1, zero_lt_one, MeasurableSet.univ, fun _ ↦ MeasurableSet.empty,
      fun _ ↦ disjoint_empty _, fun _ _ _ ↦ disjoint_empty _, by simp, fun j ↦ ?_,
      fun _ _ _ _ hx ↦ (Set.notMem_empty _ hx).elim⟩
    have hj : j ∉ s := by rw [Finset.card_eq_zero.mp hs0]; simp
    simp [hb_zero_of_not_mem j hj]
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hs_pos) with hs1 | hs2
    · obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hs1.symm
      have hbj₀_pos : 0 < b j₀ := by
        have hm : j₀ ∈ s := hj₀ ▸ Finset.mem_singleton_self j₀
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hm
        exact hm
      have hbj₀_lt : b j₀ < σ.real univ := by
        have hsum_eq : ∑ j, b j = b j₀ := by
          rw [← Finset.sum_subset (Finset.subset_univ s) (fun j _ hj ↦ hb_zero_of_not_mem j hj),
            hj₀, Finset.sum_singleton]
        rwa [hsum_eq] at hb_sum
      let b2 : Fin 2 → ℝ := ![b j₀, σ.real univ - b j₀]
      have hb2_pos : ∀ r : Fin 2, 0 < b2 r := by
        intro r
        fin_cases r
        · exact hbj₀_pos
        · exact sub_pos.mpr hbj₀_lt
      have hb2_sum : ∑ r : Fin 2, b2 r = σ.real univ := by
        simp [Fin.sum_univ_two, b2]
      obtain ⟨A, hA_meas, hA_disj, hA_union, hA_mass⟩ :=
        exists_measurable_partition_of_isAtomless σ b2 hb2_pos hb2_sum
      let E : Fin k → Set Space := fun j ↦ if j = j₀ then A 0 else ∅
      refine ⟨A 1, E, 1, zero_lt_one, hA_meas 1, fun j ↦ ?_, fun j ↦ ?_, fun i j hij ↦ ?_, ?_,
        fun j ↦ ?_, fun i j hij x hxi z hzj ↦ ?_⟩
      · dsimp [E]; split_ifs <;> simp [hA_meas 0]
      · dsimp [E]; split_ifs
        · exact hA_disj (by decide : (1 : Fin 2) ≠ 0)
        · exact disjoint_empty _
      · dsimp [Function.onFun, E]; split_ifs with hi hj
        · exact (hij (hi.trans hj.symm)).elim
        · exact disjoint_empty _
        · exact disjoint_bot_left
        · exact disjoint_empty _
      · have hU : (⋃ j, E j) = A 0 := by
          ext x
          simp only [E, mem_iUnion]
          constructor
          · rintro ⟨j, hj⟩
            split_ifs at hj with heq
            · exact hj
            · exact (Set.notMem_empty _ hj).elim
          · intro hx; exact ⟨j₀, by simp [hx]⟩
        rw [hU, union_comm, ← hA_union]
        ext x
        simp only [mem_iUnion, Fin.exists_fin_two, mem_union]
      · dsimp [E]; split_ifs with hj
        · subst hj; simpa [b2] using hA_mass 0
        · have hnot : j ∉ s := by rw [hj₀]; simp [hj]
          simp [hb_zero_of_not_mem j hnot]
      · dsimp [E] at hxi hzj
        split_ifs at hxi hzj with hi hj
        · exact (hij (hi.trans hj.symm)).elim
        · exact (Set.notMem_empty _ hzj).elim
        · exact (Set.notMem_empty _ hxi).elim
        · exact (Set.notMem_empty _ hxi).elim
    · let m := s.card
      have hm2 : 2 ≤ m := hs2
      have : NeZero m := ⟨by omega⟩
      let iso : Fin m ≃o s := s.orderIsoOfFin rfl
      let b' : Fin m → ℝ := fun r ↦ b (iso r).1
      have hb'_pos : ∀ r : Fin m, 0 < b' r := by
        intro r
        have hm := (iso r).2
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hm
        exact hm
      have hb'_sum : ∑ r : Fin m, b' r = ∑ j, b j := by
        calc ∑ r : Fin m, b (iso r).1
            = ∑ x ∈ s.attach, b x.1 :=
                Equiv.sum_comp iso.toEquiv (fun x : s ↦ b x.1)
          _ = ∑ j ∈ s, b j := Finset.sum_attach s b
          _ = ∑ j, b j :=
                Finset.sum_subset (Finset.subset_univ s) (fun j _ hj ↦ hb_zero_of_not_mem j hj)
      let ε : ℝ := (σ.real univ - ∑ r : Fin m, b' r) / ((m - 1 : ℕ) : ℝ)
      have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hε_pos : 0 < ε := div_pos (sub_pos.mpr (hb'_sum ▸ hb_sum)) hm1_pos
      let M := 2 * m - 1
      have : NeZero M := ⟨by omega⟩
      let w : Fin M → ℝ := fun r ↦ if Even r.1 then b' ⟨r.1 / 2, by omega⟩ else ε
      have hw_pos : ∀ r : Fin M, 0 < w r := by
        intro r; dsimp [w]; split_ifs
        · exact hb'_pos _
        · exact hε_pos
      have hw_sum : ∑ r : Fin M, w r = σ.real univ := by
        have hsplit : (Finset.univ : Finset (Fin M)) =
            (Finset.univ.image (fun r : Fin m ↦ (⟨2 * r.1, by omega⟩ : Fin M))) ∪
            (Finset.univ.image (fun r : Fin (m - 1) ↦ (⟨2 * r.1 + 1, by omega⟩ : Fin M))) := by
          ext r
          simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, Fin.ext_iff, true_and,
            true_iff]
          rcases Nat.even_or_odd r.1 with ⟨q, hq⟩ | ⟨q, hq⟩
          · have hq_lt : q < m := by omega
            exact Or.inl ⟨⟨q, hq_lt⟩, by dsimp; omega⟩
          · have hq_lt : q < m - 1 := by omega
            exact Or.inr ⟨⟨q, hq_lt⟩, by dsimp; omega⟩
        have hdisj_img : Disjoint
            (Finset.univ.image (fun r : Fin m ↦ (⟨2 * r.1, by omega⟩ : Fin M)))
            (Finset.univ.image (fun r : Fin (m - 1) ↦ (⟨2 * r.1 + 1, by omega⟩ : Fin M))) := by
          rw [Finset.disjoint_left]
          intro r hr1 hr2
          rcases Finset.mem_image.mp hr1 with ⟨q₁, _, hq₁⟩
          rcases Finset.mem_image.mp hr2 with ⟨q₂, _, hq₂⟩
          have h1 := congrArg Fin.val hq₁
          have h2 := congrArg Fin.val hq₂
          dsimp at h1 h2
          omega
        rw [hsplit, Finset.sum_union hdisj_img, Finset.sum_image, Finset.sum_image]
        · have hs1' : ∑ r : Fin m, w ⟨2 * r.1, by omega⟩ = ∑ r : Fin m, b' r := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            have hev : Even (2 * r.1) := ⟨r.1, by omega⟩
            simp [w, hev]
          have hs2' : ∑ r : Fin (m - 1), w ⟨2 * r.1 + 1, by omega⟩ =
              ((m - 1 : ℕ) : ℝ) * ε := by
            have hcongr : ∑ r : Fin (m - 1), w ⟨2 * r.1 + 1, by omega⟩ =
                ∑ _ : Fin (m - 1), ε := by
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              have hodd : ¬ Even (2 * r.1 + 1) := by
                rintro ⟨q, hq⟩; omega
              simp [w, hodd]
            rw [hcongr, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          rw [hs1', hs2']
          dsimp [ε]
          rw [mul_div_cancel₀ _ hm1_pos.ne', add_sub_cancel]
        · intro q₁ _ q₂ _ hq
          have h := congrArg Fin.val hq
          dsimp at h
          exact Fin.ext (by omega)
        · intro q₁ _ q₂ _ hq
          have h := congrArg Fin.val hq
          dsimp at h
          exact Fin.ext (by omega)
      obtain ⟨y, hy_ne, hy_null⟩ := exists_dir_forall_hyperplane_measure_eq_zero σ
      obtain ⟨t, F_slab, ht_mono, hF_meas, hF_disj, hF_union, hF_mass, hF_sep⟩ :=
        exists_hyperplane_slabs σ y hy_null w hw_pos hw_sum
      let E₀ : Set Space := ⋃ r : Fin (m - 1), F_slab ⟨2 * r.1 + 1, by omega⟩
      let E : Fin k → Set Space := fun j ↦
        if hj : j ∈ s then F_slab ⟨2 * (iso.symm ⟨j, hj⟩).1, by omega⟩ else ∅
      let gap : Fin (m - 1) → ℝ := fun r ↦
        (t ⟨2 * r.1 + 1, by omega⟩ - t ⟨2 * r.1, by omega⟩) / ‖y‖
      have hne_m1 : (Finset.univ : Finset (Fin (m - 1))).Nonempty :=
        Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
      let δ : ℝ := Finset.univ.inf' hne_m1 gap
      have hδ_pos : 0 < δ := by
        rw [Finset.lt_inf'_iff]
        intro r _
        refine div_pos ?_ (norm_pos_iff.mpr hy_ne)
        exact sub_pos.mpr (ht_mono (Fin.mk_lt_mk.mpr (by omega)))
      refine ⟨E₀, E, δ, hδ_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact MeasurableSet.iUnion fun r ↦ hF_meas _
      · intro j; dsimp [E]; split_ifs with hj
        · exact hF_meas _
        · exact MeasurableSet.empty
      · intro j
        rw [Set.disjoint_iUnion_left]
        intro r
        dsimp [E]; split_ifs with hj
        · refine hF_disj ?_
          intro heq
          have h := congrArg Fin.val heq
          dsimp at h
          omega
        · exact disjoint_empty _
      · intro i j hij
        dsimp [Function.onFun, E]; split_ifs with hi hj
        · refine hF_disj ?_
          intro heq
          have h := congrArg Fin.val heq
          dsimp at h
          have hidx : iso.symm ⟨i, hi⟩ = iso.symm ⟨j, hj⟩ := Fin.ext (by omega)
          have hsub : (⟨i, hi⟩ : s) = ⟨j, hj⟩ := iso.symm.injective hidx
          exact hij (congrArg Subtype.val hsub)
        · exact disjoint_empty _
        · exact disjoint_bot_left
        · exact disjoint_empty _
      · rw [← hF_union]
        ext x
        simp only [E₀, E, mem_union, mem_iUnion]
        constructor
        · rintro (⟨r, hr⟩ | ⟨j, hj⟩)
          · exact ⟨⟨2 * r.1 + 1, by omega⟩, hr⟩
          · split_ifs at hj with hjs
            · exact ⟨⟨2 * (iso.symm ⟨j, hjs⟩).1, by omega⟩, hj⟩
            · exact (Set.notMem_empty _ hj).elim
        · rintro ⟨r, hr⟩
          rcases Nat.even_or_odd r.1 with ⟨q, hq⟩ | ⟨q, hq⟩
          · have hq_lt : q < m := by omega
            refine Or.inr ⟨(iso ⟨q, hq_lt⟩).1, ?_⟩
            have hmem : (iso ⟨q, hq_lt⟩).1 ∈ s := (iso ⟨q, hq_lt⟩).2
            simp only [hmem, ↓reduceDIte]
            have hidx : (⟨2 * (iso.symm ⟨(iso ⟨q, hq_lt⟩).1, hmem⟩).1, by omega⟩ : Fin M) = r := by
              apply Fin.ext
              dsimp
              rw [OrderIso.symm_apply_apply]
              dsimp
              omega
            rwa [hidx]
          · have hq_lt : q < m - 1 := by omega
            refine Or.inl ⟨⟨q, hq_lt⟩, ?_⟩
            have hidx : (⟨2 * q + 1, by omega⟩ : Fin M) = r := by
              ext; dsimp; omega
            rwa [hidx]
      · intro j
        dsimp [E]; split_ifs with hj
        · rw [hF_mass]
          let idx := iso.symm ⟨j, hj⟩
          have hev : Even (2 * idx.1) := ⟨idx.1, by omega⟩
          have hid : (⟨(2 * idx.1) / 2, by omega⟩ : Fin m) = idx := by
            ext; dsimp; omega
          dsimp only [w]
          split_ifs
          · rw [hid]
            exact congrArg ENNReal.ofReal
              (congrArg (fun x : s ↦ b x.1) (iso.apply_symm_apply ⟨j, hj⟩))
          · contradiction
        · simp [hb_zero_of_not_mem j hj]
      · intro i j hij x hxi z hzj
        dsimp [E] at hxi hzj
        split_ifs at hxi hzj with hi hj
        · let pi := iso.symm ⟨i, hi⟩
          let pj := iso.symm ⟨j, hj⟩
          have hpne : pi ≠ pj := fun hp ↦ hij (congrArg Subtype.val (iso.symm.injective hp))
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hpne) with hlt | hgt
          · let r : Fin (m - 1) := ⟨pi.1, by omega⟩
            have hδ_le : δ ≤ gap r := Finset.inf'_le gap (Finset.mem_univ r)
            have hsep := hF_sep ⟨2 * pi.1, by omega⟩ ⟨2 * pj.1, by omega⟩
              (by dsimp; omega) x hxi z hzj
            have hdiv : gap r ≤ dist x z :=
              (div_le_iff₀ (norm_pos_iff.mpr hy_ne)).mpr hsep
            exact hδ_le.trans hdiv
          · let r : Fin (m - 1) := ⟨pj.1, by omega⟩
            have hδ_le : δ ≤ gap r := Finset.inf'_le gap (Finset.mem_univ r)
            have hsep := hF_sep ⟨2 * pj.1, by omega⟩ ⟨2 * pi.1, by omega⟩
              (by dsimp; omega) z hzj x hxi
            have hdiv : gap r ≤ dist z x :=
              (div_le_iff₀ (norm_pos_iff.mpr hy_ne)).mpr hsep
            rw [dist_comm] at hdiv
            exact hδ_le.trans hdiv
        · exact (Set.notMem_empty _ hzj).elim
        · exact (Set.notMem_empty _ hxi).elim
        · exact (Set.notMem_empty _ hxi).elim

end HyperplanePartitions

end Papers.arxiv_1702_06301

end
