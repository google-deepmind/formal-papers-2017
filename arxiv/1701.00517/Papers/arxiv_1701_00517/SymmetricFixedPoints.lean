module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitrofan M. Choban, Vasile Berinde, "A
   general concept of multiple fixed point for mappings defined on spaces with a distance",
   arXiv:1701.00517 (v1), https://arxiv.org/abs/1701.00517. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Topology.BMetricSpace.Contraction
public import Papers.arxiv_1701_00517.BoundedFixedPoints

/-!
# Multiple Fixed Points in $N$-Symmetric and $s$-Distance Spaces (Section 4)

This module formalizes the remaining main results of Section 4 of Choban and Berinde
(`arXiv:1701.00517v1`): Theorems 4.4 and 4.6 and Corollary 4.5, together with compact
$N$-symmetric counterexamples showing that convergent Picard sequences need not be Cauchy unless
$(X, d)$ is $F$-symmetric—both for $\lambda$-contractive maps (Theorem 4.4) and for genuine
$1/2$-contractions (Corollary 4.5).

## Main declarations

- Theorem 4.4: `nsymmetric_contractive_fixedPt`, `theorem_4_2_part1`, `theorem_4_2_part2`,
  `theorem_4_2_part3`, plus the $F$-symmetric Cauchy strengthenings
  `theorem_4_2_part1_cauchy_of_isFSymmetric` and `theorem_4_2_part2_cauchy_of_isFSymmetric`,
  and the compact $N$-symmetric contractive counterexample
  `exists_theorem_4_2_compact_nsymmetric_not_cauchy` (`nSymmNonCauchyDist`).
- Corollary 4.5: `second_coro_4_1_part1`, unconditional `second_coro_4_1_part2` (arbitrary
  $\lambda$), their $F$-symmetric Cauchy strengthenings
  `second_coro_4_1_part1_cauchy_of_isFSymmetric` and
  `second_coro_4_1_part2_cauchy_of_isFSymmetric`, and the compact $N$-symmetric $1/2$-contraction
  counterexample `exists_coro_4_5_compact_nsymmetric_not_cauchy` (`expNonCauchyDist`).
- Theorem 4.6: `theorem_4_3_part1`, unconditional `theorem_4_3_part2` (arbitrary $\lambda$), and
  `theorem_4_3_part2_of_card_le` (direct $\bar{d}^m$-contraction route under `card ≤ m`), proved
  by reducing to `BMetric.IsContraction` on `PaperLib.Topology.BMetricSpace.Contraction`.

## Source correspondence

- `main.tex` (`arXiv:1701.00517v1`, Section 4):
  - Lines 483–505 (Theorem 4.4): `theorem_4_2_part1`, `theorem_4_2_part2`, `theorem_4_2_part3`.
  - Lines 508–517 (Corollary 4.5): `second_coro_4_1_part1`, `second_coro_4_1_part2`.
  - Lines 524–539 (Theorem 4.6): `theorem_4_3_part1`, `theorem_4_3_part2`,
    `theorem_4_3_part2_of_card_le`.

## Implementation notes

- In Theorem 4.4(1)–(2) (lines 485–496) and Corollary 4.5(1)–(2) (lines 510–516), every Picard
  sequence converges to the unique $\lambda$-multiple fixed point, $d$ is an $H$-distance, and
  each Picard sequence has a unique accumulation point; however, the Picard sequence need not be a
  Cauchy sequence in an $N$-symmetric space (even when compact), as witnessed for Theorem 4.4 by
  `exists_theorem_4_2_compact_nsymmetric_not_cauchy` (`nSymmNonCauchyDist`, contractive) and for
  Corollary 4.5 by `exists_coro_4_5_compact_nsymmetric_not_cauchy` (`expNonCauchyDist`, genuine
  $1/2$-contraction). Adding $F$-symmetry restores the Cauchy property
  (`theorem_4_2_part1_cauchy_of_isFSymmetric`, `theorem_4_2_part2_cauchy_of_isFSymmetric`,
  `second_coro_4_1_part1_cauchy_of_isFSymmetric`, `second_coro_4_1_part2_cauchy_of_isFSymmetric`).
- In Corollary 4.5(2) and Theorem 4.6(2), `IsBarLambdaContraction.isLambdaContraction` and the
  equivalence of $d^m$ and $\bar{d}^m$ (Proposition 2.3(10)) yield `second_coro_4_1_part2`,
  `second_coro_4_1_part2_cauchy_of_isFSymmetric`, and `theorem_4_3_part2` unconditionally for
  arbitrary $\lambda$ (without surjectivity or multiplicity restrictions).
-/

public section

namespace Papers.arxiv_1701_00517

open Filter Set Finset
open scoped Topology

section Theorem42

variable {X : Type*}

private lemma IsNSymmetric.contractive_nonexpansive {Y : Type*} {ρ : Y → Y → ℝ}
    (hd : IsNSymmetric ρ) {T : Y → Y} (hcontr : IsContractive ρ T) (x y : Y) :
    ρ (T x) (T y) ≤ ρ x y := by
  by_cases hxy : x = y
  · subst hxy
    simp [hd.isSymmetric.isDistance.self]
  · exact (hcontr x y (hd.isSymmetric.pos_of_ne hxy)).le

private lemma IsNSymmetric.limit_shift_of_step_zero {Y : Type*} {ρ : Y → Y → ℝ}
    (hd : IsNSymmetric ρ) {v w : ℕ → Y} {b : Y}
    (hv : DistanceConvergesTo ρ v b)
    (hstep : Tendsto (fun k ↦ ρ (v k) (w k)) atTop (nhds 0)) :
    DistanceConvergesTo ρ w b := by
  rw [hd.isSymmetric.isDistance.convergesTo_iff_eps] at hv ⊢
  rw [Metric.tendsto_atTop] at hstep
  intro ε hε
  obtain ⟨δ, hδ, htri⟩ := hd.isNDistance.exists_le b (half_pos hε)
  obtain ⟨N₁, hN₁⟩ := hv δ hδ
  obtain ⟨N₂, hN₂⟩ := hstep δ hδ
  refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
  have h1 : ρ b (v k) ≤ δ := (hN₁ k ((le_max_left N₁ N₂).trans hk)).le
  have h2 : ρ (v k) (w k) ≤ δ := by
    have h2' := hN₂ k ((le_max_right N₁ N₂).trans hk)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd.isSymmetric.isDistance.nonneg (v k) (w k))] at h2'
    exact h2'.le
  exact (htri (v k) (w k) h1 h2).trans_lt (half_lt_self hε)

/-- One-dimensional fixed-point theorem on an $N$-symmetric space (Theorem 4.1 of Choban 2016,
used in Theorem 4.4). -/
theorem nsymmetric_contractive_fixedPt {Y : Type*} [Nonempty Y] {ρ : Y → Y → ℝ}
    (hd : IsNSymmetric ρ) {T : Y → Y} (hcontr : IsContractive ρ T)
    (hacc : ∀ y : Y,
      ∃ b : Y, @ClusterPt Y (Metric.semimetricTopology ρ) b (Filter.map (fun n ↦ T^[n] y) atTop))
    (hreg : ∀ y : Y, Tendsto (fun n ↦ ρ (T^[n] y) (T^[n + 1] y)) atTop (nhds 0)) :
    (∀ y : Y,
      ∃ b : Y, DistanceConvergesTo ρ (fun n ↦ T^[n] y) b ∧
        ∀ c : Y,
          (@ClusterPt Y (Metric.semimetricTopology ρ) c (Filter.map (fun n ↦ T^[n] y) atTop) ↔
            c = b)) ∧
    ∃! b : Y, Function.IsFixedPt T b := by
  have hnonexp := hd.contractive_nonexpansive hcontr
  have horb_all :
      ∀ y : Y,
        ∃ b : Y, Function.IsFixedPt T b ∧ DistanceConvergesTo ρ (fun n ↦ T^[n] y) b ∧
          ∀ c : Y,
            (@ClusterPt Y (Metric.semimetricTopology ρ) c (Filter.map (fun n ↦ T^[n] y) atTop) ↔
              c = b) := by
    intro y
    let u : ℕ → Y := fun n ↦ T^[n] y
    obtain ⟨b, hb_cl⟩ := hacc y
    obtain ⟨φ, hφ_mono, hφ_lim⟩ := hd.isNDistance.clusterPt_iff_exists_subseq.mp hb_cl
    have hstep_sub : Tendsto (fun k ↦ ρ (u (φ k)) (u (φ k + 1))) atTop (nhds 0) :=
      (hreg y).comp hφ_mono.tendsto_atTop
    have hlim_shift : DistanceConvergesTo ρ (fun k ↦ u (φ k + 1)) b :=
      hd.limit_shift_of_step_zero hφ_lim hstep_sub
    have hlim_Tb : DistanceConvergesTo ρ (fun k ↦ u (φ k + 1)) (T b) := by
      rw [hd.isSymmetric.isDistance.convergesTo_iff_eps] at hφ_lim ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hφ_lim ε hε
      refine ⟨N, fun k hk ↦ ?_⟩
      dsimp only [u]
      rw [Function.iterate_succ_apply']
      exact (hnonexp b (T^[φ k] y)).trans_lt (hN k hk)
    have hfix : Function.IsFixedPt T b :=
      (isHDistance_iff_unique_limit hd.isSymmetric.isDistance).mp hd.isHDistance
        (fun k ↦ u (φ k + 1)) (T b) b hlim_Tb hlim_shift
    have hmono : ∀ n : ℕ, ρ b (u (n + 1)) ≤ ρ b (u n) := by
      intro n
      have h1 : ρ b (u (n + 1)) = ρ (T b) (T (u n)) := by
        dsimp only [u]
        rw [hfix, Function.iterate_succ_apply']
      rw [h1]
      exact hnonexp b (u n)
    have hmono_le : ∀ {p q : ℕ}, p ≤ q → ρ b (u q) ≤ ρ b (u p) := by
      intro p q hpq
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hpq
      induction r with
      | zero => simp
      | succ r ih => exact (hmono (p + r)).trans (ih (Nat.le_add_right p r))
    have hlim_full : DistanceConvergesTo ρ u b := by
      rw [hd.isSymmetric.isDistance.convergesTo_iff_eps] at hφ_lim ⊢
      intro ε hε
      obtain ⟨K, hK⟩ := hφ_lim ε hε
      refine ⟨φ K, fun n hn ↦ ?_⟩
      exact (hmono_le hn).trans_lt (hK K le_rfl)
    have hcl_uniq :
        ∀ c : Y,
          (@ClusterPt Y (Metric.semimetricTopology ρ) c (Filter.map u atTop) ↔ c = b) := by
      intro c
      constructor
      · intro hcl
        obtain ⟨ψ, hψ_mono, hψ_lim⟩ := hd.isNDistance.clusterPt_iff_exists_subseq.mp hcl
        have hψ_lim_b : DistanceConvergesTo ρ (u ∘ ψ) b :=
          hlim_full.subseq hψ_mono.tendsto_atTop
        exact (isHDistance_iff_unique_limit hd.isSymmetric.isDistance).mp hd.isHDistance
          (u ∘ ψ) c b hψ_lim hψ_lim_b
      · rintro rfl
        exact hd.isNDistance.clusterPt_iff_exists_subseq.mpr
          ⟨id, strictMono_id, hlim_full⟩
    exact ⟨b, hfix, hlim_full, hcl_uniq⟩
  refine ⟨fun y ↦ let ⟨b, _, hlim, hcl⟩ := horb_all y; ⟨b, hlim, hcl⟩, ?_⟩
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  obtain ⟨b, hfix, _, _⟩ := horb_all y₀
  refine ⟨b, hfix, fun c hc_fix ↦ ?_⟩
  by_contra hne
  have hpos : 0 < ρ c b := hd.isSymmetric.pos_of_ne hne
  have hlt : ρ (T c) (T b) < ρ c b := hcontr c b hpos
  rw [hc_fix, hfix] at hlt
  exact lt_irrefl _ hlt

/-- Theorem 4.4(1): in an $N$-symmetric space $(X, d)$, if $F$ is
$\lambda$-contractive and every Picard sequence $O(F, \lambda, x)$ has an accumulation point and
satisfies $\lim_{n \to \infty} d^m(x_n, x_{n+1}) = 0$, then every Picard sequence converges in
$d^m$ to the unique $\lambda$-multiple fixed point of $F$. -/
theorem theorem_4_2_part1 [Nonempty X] {m : ℕ} {d : X → X → ℝ} (hd : IsNSymmetric d)
    {F : (Fin m → X) → X} (lam : Fin m → Fin m → Fin m)
    (hF : IsLambdaContractive d lam F)
    (hacc : ∀ a : Fin m → X,
      ∃ b : Fin m → X,
        @ClusterPt (Fin m → X) (Metric.semimetricTopology (prodMaxDist d)) b
          (Filter.map (picardSeq F lam a) atTop))
    (hreg : ∀ a : Fin m → X,
      Tendsto (fun n ↦ prodMaxDist d (picardSeq F lam a n) (picardSeq F lam a (n + 1)))
        atTop (nhds 0)) :
    (∀ a : Fin m → X,
      ∃ b : Fin m → X, DistanceConvergesTo (prodMaxDist d) (picardSeq F lam a) b ∧
        ∀ c : Fin m → X,
          (@ClusterPt (Fin m → X) (Metric.semimetricTopology (prodMaxDist d)) c
            (Filter.map (picardSeq F lam a) atTop) ↔ c = b)) ∧
    ∃! b : Fin m → X, IsMultipleFixedPt F lam b :=
  nsymmetric_contractive_fixedPt
    ⟨isSymmetric_prodMaxDist hd.isSymmetric m, isNDistance_prodMaxDist hd.isNDistance m⟩
    (isLambdaContractive_iff.mp hF) hacc hreg

/-- Theorem 4.4(2): in an $N$-symmetric space $(X, d)$, if $F$ is
$\bar{\lambda}$-contractive and every Picard sequence $O(F, \lambda, x)$ has an accumulation point
and satisfies $\lim_{n \to \infty} \bar{d}^m(x_n, x_{n+1}) = 0$, then every Picard sequence
converges in $\bar{d}^m$ to the unique $\lambda$-multiple fixed point of $F$. -/
theorem theorem_4_2_part2 [Nonempty X] {m : ℕ} {d : X → X → ℝ} (hd : IsNSymmetric d)
    {F : (Fin m → X) → X} (lam : Fin m → Fin m → Fin m)
    (hF : IsBarLambdaContractive d lam F)
    (hacc : ∀ a : Fin m → X,
      ∃ b : Fin m → X,
        @ClusterPt (Fin m → X) (Metric.semimetricTopology (prodSumDist d)) b
          (Filter.map (picardSeq F lam a) atTop))
    (hreg : ∀ a : Fin m → X,
      Tendsto (fun n ↦ prodSumDist d (picardSeq F lam a n) (picardSeq F lam a (n + 1)))
        atTop (nhds 0)) :
    (∀ a : Fin m → X,
      ∃ b : Fin m → X, DistanceConvergesTo (prodSumDist d) (picardSeq F lam a) b ∧
        ∀ c : Fin m → X,
          (@ClusterPt (Fin m → X) (Metric.semimetricTopology (prodSumDist d)) c
            (Filter.map (picardSeq F lam a) atTop) ↔ c = b)) ∧
    ∃! b : Fin m → X, IsMultipleFixedPt F lam b :=
  nsymmetric_contractive_fixedPt
    ⟨isSymmetric_prodSumDist hd.isSymmetric m, isNDistance_prodSumDist hd.isNDistance m⟩
    (isBarLambdaContractive_iff.mp hF) hacc hreg

/-- Theorem 4.4(3): in an $N$-symmetric space $(X, d)$, $d$ is an $H$-distance
and under the hypotheses of Theorem 4.4(1) every Picard sequence has a unique accumulation
point. -/
theorem theorem_4_2_part3 [Nonempty X] {m : ℕ} {d : X → X → ℝ} (hd : IsNSymmetric d)
    {F : (Fin m → X) → X} (lam : Fin m → Fin m → Fin m)
    (hF : IsLambdaContractive d lam F)
    (hacc : ∀ a : Fin m → X,
      ∃ b : Fin m → X,
        @ClusterPt (Fin m → X) (Metric.semimetricTopology (prodMaxDist d)) b
          (Filter.map (picardSeq F lam a) atTop))
    (hreg : ∀ a : Fin m → X,
      Tendsto (fun n ↦ prodMaxDist d (picardSeq F lam a n) (picardSeq F lam a (n + 1)))
        atTop (nhds 0)) :
    IsHDistance d ∧
      ∀ a : Fin m → X,
        ∃! b : Fin m → X,
          @ClusterPt (Fin m → X) (Metric.semimetricTopology (prodMaxDist d)) b
            (Filter.map (picardSeq F lam a) atTop) := by
  refine ⟨hd.isHDistance, fun a ↦ ?_⟩
  obtain ⟨b, _, huniq⟩ := (theorem_4_2_part1 hd lam hF hacc hreg).1 a
  exact ⟨b, (huniq b).mpr rfl, fun c hc ↦ (huniq c).mp hc⟩

/-- Cauchy strengthening of Theorem 4.4(1) when $(X, d)$ is $F$-symmetric. -/
theorem theorem_4_2_part1_cauchy_of_isFSymmetric [Nonempty X] {m : ℕ} {d : X → X → ℝ}
    (hd : IsFSymmetric d) {F : (Fin m → X) → X} (lam : Fin m → Fin m → Fin m)
    (hF : IsLambdaContractive d lam F)
    (hacc : ∀ a : Fin m → X,
      ∃ b : Fin m → X,
        @ClusterPt (Fin m → X) (Metric.semimetricTopology (prodMaxDist d)) b
          (Filter.map (picardSeq F lam a) atTop))
    (hreg : ∀ a : Fin m → X,
      Tendsto (fun n ↦ prodMaxDist d (picardSeq F lam a n) (picardSeq F lam a (n + 1)))
        atTop (nhds 0))
    (a : Fin m → X) :
    Metric.IsSemimetricCauchy (prodMaxDist d) (picardSeq F lam a) := by
  obtain ⟨b, hlim, _⟩ := (theorem_4_2_part1 hd.isNSymmetric lam hF hacc hreg).1 a
  have hfsym : IsFSymmetric (prodMaxDist d (m := m)) :=
    ⟨isSymmetric_prodMaxDist hd.isSymmetric m, isFDistance_prodMaxDist hd.isFDistance m⟩
  exact hfsym.isSemimetricCauchy_of_distanceConvergesTo hlim

/-- Cauchy strengthening of Theorem 4.4(2) when $(X, d)$ is $F$-symmetric. -/
theorem theorem_4_2_part2_cauchy_of_isFSymmetric [Nonempty X] {m : ℕ} {d : X → X → ℝ}
    (hd : IsFSymmetric d) {F : (Fin m → X) → X} (lam : Fin m → Fin m → Fin m)
    (hF : IsBarLambdaContractive d lam F)
    (hacc : ∀ a : Fin m → X,
      ∃ b : Fin m → X,
        @ClusterPt (Fin m → X) (Metric.semimetricTopology (prodSumDist d)) b
          (Filter.map (picardSeq F lam a) atTop))
    (hreg : ∀ a : Fin m → X,
      Tendsto (fun n ↦ prodSumDist d (picardSeq F lam a n) (picardSeq F lam a (n + 1)))
        atTop (nhds 0))
    (a : Fin m → X) :
    Metric.IsSemimetricCauchy (prodSumDist d) (picardSeq F lam a) := by
  obtain ⟨b, hlim, _⟩ := (theorem_4_2_part2 hd.isNSymmetric lam hF hacc hreg).1 a
  have hfsym : IsFSymmetric (prodSumDist d (m := m)) :=
    ⟨isSymmetric_prodSumDist hd.isSymmetric m, isFDistance_prodSumDist hd.isFDistance m⟩
  exact hfsym.isSemimetricCauchy_of_distanceConvergesTo hlim

end Theorem42

section Theorem42Counterexample

/-- Symmetric distance on `Option ℕ` where `none` is the limit of `some n` at distance $2^{-n}$,
consecutive points `some n` and `some (n + 1)` have distance $2^{-n}$, and non-consecutive
distinct points `some n` and `some m` ($|n - m| \ge 2$) have distance
$\frac{1}{2} + 2^{-(\min(n, m) + 2)}$. -/
@[expose] noncomputable def nSymmNonCauchyDist : Option ℕ → Option ℕ → ℝ
  | none, none => 0
  | none, some n => (1 / 2 : ℝ) ^ n
  | some n, none => (1 / 2 : ℝ) ^ n
  | some n, some m =>
    if n = m then 0
    else if n + 1 = m ∨ m + 1 = n then (1 / 2 : ℝ) ^ (min n m)
    else 1 / 2 + (1 / 2 : ℝ) ^ (min n m + 2)

/-- Evaluation of `nSymmNonCauchyDist none none`. -/
@[simp] lemma nSymmNonCauchyDist_none_none : nSymmNonCauchyDist none none = 0 := rfl

/-- Evaluation of `nSymmNonCauchyDist none (some n)`. -/
@[simp] lemma nSymmNonCauchyDist_none_some (n : ℕ) :
    nSymmNonCauchyDist none (some n) = (1 / 2 : ℝ) ^ n := rfl

/-- Evaluation of `nSymmNonCauchyDist (some n) none`. -/
@[simp] lemma nSymmNonCauchyDist_some_none (n : ℕ) :
    nSymmNonCauchyDist (some n) none = (1 / 2 : ℝ) ^ n := rfl

/-- Evaluation of `nSymmNonCauchyDist (some n) (some m)`. -/
@[simp] lemma nSymmNonCauchyDist_some_some (n m : ℕ) :
    nSymmNonCauchyDist (some n) (some m) =
      if n = m then 0
      else if n + 1 = m ∨ m + 1 = n then (1 / 2 : ℝ) ^ (min n m)
      else 1 / 2 + (1 / 2 : ℝ) ^ (min n m + 2) := rfl

private lemma nSymmNonCauchyDist_self (x : Option ℕ) : nSymmNonCauchyDist x x = 0 := by
  cases x <;> simp [nSymmNonCauchyDist]

private lemma nSymmNonCauchyDist_comm (x y : Option ℕ) :
    nSymmNonCauchyDist x y = nSymmNonCauchyDist y x := by
  cases x <;> cases y <;> simp [nSymmNonCauchyDist, eq_comm, or_comm, Nat.min_comm]

private lemma nSymmNonCauchyDist_nonneg (x y : Option ℕ) : 0 ≤ nSymmNonCauchyDist x y := by
  cases x <;> cases y <;> dsimp only [nSymmNonCauchyDist]
  · exact le_refl 0
  · positivity
  · positivity
  · split_ifs <;> positivity

private lemma nSymmNonCauchyDist_eq_zero_iff {x y : Option ℕ} :
    nSymmNonCauchyDist x y = 0 ↔ x = y := by
  cases x with
  | none =>
    cases y with
    | none => simp [nSymmNonCauchyDist]
    | some n =>
      change (1 / 2 : ℝ) ^ n = 0 ↔ none = some n
      simp only [reduceCtorEq, iff_false]
      positivity
  | some n =>
    cases y with
    | none =>
      change (1 / 2 : ℝ) ^ n = 0 ↔ some n = none
      simp only [reduceCtorEq, iff_false]
      positivity
    | some m =>
      dsimp only [nSymmNonCauchyDist]
      split_ifs with h1 h2
      · subst h1; simp
      · simp only [Option.some.injEq, h1, iff_false]
        positivity
      · simp only [Option.some.injEq, h1, iff_false]
        positivity

private lemma nSymmNonCauchyDist_some_eq_of_le {n : ℕ} {w : Option ℕ}
    (hw : nSymmNonCauchyDist (some n) w ≤ (1 / 2 : ℝ) ^ (n + 1)) : w = some n := by
  cases w with
  | none =>
    exfalso
    have hpow : (1 / 2 : ℝ) ^ (n + 1) < (1 / 2 : ℝ) ^ n := by
      rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n]
    change (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ (n + 1) at hw
    linarith
  | some m =>
    by_cases hnm : n = m
    · rw [hnm]
    · exfalso
      dsimp only [nSymmNonCauchyDist] at hw
      rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hnm)] at hw
      split_ifs at hw with hadj
      · have hmin : min n m ≤ n := Nat.min_le_left n m
        have hpow1 : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ (min n m) :=
          pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (1 / 2 : ℝ) ≤ 1) hmin
        have hpow2 : (1 / 2 : ℝ) ^ (n + 1) < (1 / 2 : ℝ) ^ n := by
          rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n]
        linarith
      · have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (min n m + 2) := by positivity
        have hpow : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 / 2 :=
          calc (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ 1 :=
                pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
                  (by norm_num : (1 / 2 : ℝ) ≤ 1) (by omega)
            _ = 1 / 2 := pow_one _
        linarith

theorem isNSymmetric_nSymmNonCauchyDist : IsNSymmetric nSymmNonCauchyDist := by
  have hsym : IsSymmetric nSymmNonCauchyDist :=
    isSymmetric_iff_isSemimetric.mpr (Metric.isSemimetric_iff.mpr
      ⟨nSymmNonCauchyDist_nonneg, @nSymmNonCauchyDist_eq_zero_iff, nSymmNonCauchyDist_comm⟩)
  refine ⟨hsym, hsym.isDistance, fun x ε hε ↦ ?_⟩
  cases x with
  | none =>
    refine ⟨min ε (1 / 4), lt_min hε (by norm_num), fun y z hxy hyz ↦ ?_⟩
    have hxy_le : nSymmNonCauchyDist none y ≤ ε := hxy.trans (min_le_left ε (1 / 4))
    have hyz_le : nSymmNonCauchyDist y z ≤ ε := hyz.trans (min_le_left ε (1 / 4))
    cases y with
    | none => exact hyz_le
    | some n =>
      cases z with
      | none => rw [nSymmNonCauchyDist_self]; exact hε.le
      | some m =>
        by_cases hnm : n = m
        · subst hnm; exact hxy_le
        · dsimp only [nSymmNonCauchyDist] at hyz
          rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hnm)] at hyz
          split_ifs at hyz with hadj
          · change (1 / 2 : ℝ) ^ m ≤ ε
            have hmin : min n m ≤ m := Nat.min_le_right n m
            have hpow : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ (min n m) :=
              pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
                (by norm_num : (1 / 2 : ℝ) ≤ 1) hmin
            exact hpow.trans (hyz.trans (min_le_left ε (1 / 4)))
          · exfalso
            have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (min n m + 2) := by positivity
            linarith [hyz.trans (min_le_right ε (1 / 4))]
  | some n =>
    refine ⟨(1 / 2 : ℝ) ^ (n + 1), by positivity, fun y z hxy hyz ↦ ?_⟩
    obtain rfl := nSymmNonCauchyDist_some_eq_of_le hxy
    obtain rfl := nSymmNonCauchyDist_some_eq_of_le hyz
    rw [nSymmNonCauchyDist_self]
    exact hε.le

theorem compactSpace_nSymmNonCauchyDist :
    @CompactSpace (Option ℕ) (Metric.semimetricTopology nSymmNonCauchyDist) := by
  classical
  let _ : TopologicalSpace (Option ℕ) := Metric.semimetricTopology nSymmNonCauchyDist
  refine ⟨isCompact_iff_finite_subcover.mpr fun {ι} U hU hcover ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hcover (Set.mem_univ none))
  obtain ⟨r, hr, hrU⟩ := (Metric.isOpen_semimetricTopology_iff.mp (hU i₀)) none hi₀
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hr (by norm_num : (1 / 2 : ℝ) < 1)
  have hfin_cov :
      ∃ t : Finset ι, (Finset.image Option.some (Finset.range N) : Set (Option ℕ)) ⊆
        ⋃ i ∈ t, U i := by
    refine ⟨(Finset.range N).biUnion fun k ↦
      {Classical.choose (Set.mem_iUnion.mp (hcover (Set.mem_univ (some k))))}, ?_⟩
    intro x hx
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hx
    obtain ⟨k, hkN, rfl⟩ := hx
    let ik := Classical.choose (Set.mem_iUnion.mp (hcover (Set.mem_univ (some k))))
    have hik : some k ∈ U ik :=
      Classical.choose_spec (Set.mem_iUnion.mp (hcover (Set.mem_univ (some k))))
    refine Set.mem_iUnion.mpr ⟨ik, Set.mem_iUnion.mpr ⟨?_, hik⟩⟩
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hkN, Finset.mem_singleton_self _⟩
  obtain ⟨t, ht⟩ := hfin_cov
  refine ⟨insert i₀ t, fun x _ ↦ ?_⟩
  cases x with
  | none =>
    exact Set.mem_iUnion.mpr ⟨i₀, Set.mem_iUnion.mpr ⟨Finset.mem_insert_self i₀ t, hi₀⟩⟩
  | some k =>
    by_cases hk : k < N
    · have hmem := ht (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hk)))
      obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hmem
      exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_insert_of_mem hi, hxi⟩
    · push Not at hk
      refine Set.mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self i₀ t, hrU ?_⟩
      change nSymmNonCauchyDist none (some k) < r
      have hpow : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ N :=
        pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) ≤ 1) hk
      exact hpow.trans_lt hN

/-- Counterexample showing that in Theorem 4.4, a $\lambda$-contractive (non-contraction)
operator on a compact $N$-symmetric space whose Picard sequences all satisfy
$\lim_{n \to \infty} d^m(x_n, x_{n+1}) = 0$ can have a convergent Picard sequence that is not
a Cauchy sequence. (For a genuine strict-contraction counterexample refuting Corollary 4.5, see
`exists_coro_4_5_compact_nsymmetric_not_cauchy` below.) -/
theorem exists_theorem_4_2_compact_nsymmetric_not_cauchy :
    ∃ (X : Type) (d : X → X → ℝ) (F : (Fin 1 → X) → X) (lam : Fin 1 → Fin 1 → Fin 1)
      (a : Fin 1 → X),
      IsNSymmetric d ∧ @CompactSpace X (Metric.semimetricTopology d) ∧
      IsLambdaContractive d lam F ∧
      (∀ x : Fin 1 → X,
        Tendsto (fun n ↦ prodMaxDist d (picardSeq F lam x n) (picardSeq F lam x (n + 1)))
          atTop (nhds 0)) ∧
      ¬ Metric.IsSemimetricCauchy (prodMaxDist d) (picardSeq F lam a) := by
  let shift : Option ℕ → Option ℕ
    | none => none
    | some n => some (n + 1)
  let F : (Fin 1 → Option ℕ) → Option ℕ := fun x ↦ shift (x 0)
  let lam : Fin 1 → Fin 1 → Fin 1 := fun _ _ ↦ 0
  let a : Fin 1 → Option ℕ := fun _ ↦ some 0
  have hshift_iter : ∀ (n : ℕ) (w : Option ℕ),
      picardSeq F lam (fun _ ↦ w) n = fun _ ↦
        match w with | none => none | some k => some (k + n) := by
    intro n w
    induction n with
    | zero => ext i; fin_cases i; cases w <;> simp [picardSeq_zero]
    | succ n ih =>
      ext i; fin_cases i
      rw [picardSeq_succ, lambdaMap_apply, ih]
      cases w <;> simp [F, shift, Nat.add_assoc]
  refine ⟨Option ℕ, nSymmNonCauchyDist, F, lam, a,
    isNSymmetric_nSymmNonCauchyDist, compactSpace_nSymmNonCauchyDist, ?_, ?_, ?_⟩
  · rw [isLambdaContractive_iff, isContractive_iff]
    intro x y hpos
    have hmax_eq : ∀ u v : Fin 1 → Option ℕ,
        prodMaxDist nSymmNonCauchyDist u v = nSymmNonCauchyDist (u 0) (v 0) := fun u v ↦ by
      simp [prodMaxDist_def]
    rw [hmax_eq] at hpos ⊢
    change nSymmNonCauchyDist (shift (x 0)) (shift (y 0)) < nSymmNonCauchyDist (x 0) (y 0)
    cases hx : x 0 with
    | none =>
      cases hy : y 0 with
      | none => rw [hx, hy, nSymmNonCauchyDist_self] at hpos; exact absurd hpos (lt_irrefl 0)
      | some m =>
        dsimp only [shift, nSymmNonCauchyDist]
        rw [pow_succ]
        linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) m]
    | some n =>
      cases hy : y 0 with
      | none =>
        dsimp only [shift, nSymmNonCauchyDist]
        rw [pow_succ]
        linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n]
      | some m =>
        by_cases hnm : n = m
        · rw [hx, hy, hnm, nSymmNonCauchyDist_self] at hpos; exact absurd hpos (lt_irrefl 0)
        · have hnm1 : n + 1 ≠ m + 1 := by omega
          have hmin : min (n + 1) (m + 1) = min n m + 1 := Nat.succ_min_succ n m
          dsimp only [shift, nSymmNonCauchyDist]
          rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hnm1),
            ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hnm)]
          split_ifs with hadj1 hadj2 hadj2
          · rw [hmin, pow_succ]
            linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (min n m)]
          · exfalso; omega
          · exfalso; omega
          · rw [hmin]
            have hpow : (1 / 2 : ℝ) ^ (min n m + 1 + 2) < (1 / 2 : ℝ) ^ (min n m + 2) := by
              rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (min n m + 2)]
            linarith
  · intro x
    have hx_eq : x = fun _ ↦ x 0 := funext fun i ↦ by fin_cases i; rfl
    rw [hx_eq]
    cases hx0 : x 0 with
    | none =>
      have hzero :
          (fun n ↦ prodMaxDist nSymmNonCauchyDist
            (picardSeq F lam (fun _ ↦ (none : Option ℕ)) n)
            (picardSeq F lam (fun _ ↦ (none : Option ℕ)) (n + 1))) = fun _ ↦ 0 := by
        ext n
        rw [hshift_iter n none, hshift_iter (n + 1) none]
        simp [prodMaxDist_def]
      rw [hzero]
      exact tendsto_const_nhds
    | some k =>
      have hstep :
          (fun n ↦ prodMaxDist nSymmNonCauchyDist
            (picardSeq F lam (fun _ ↦ some k) n)
            (picardSeq F lam (fun _ ↦ some k) (n + 1))) = fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + k) := by
        ext n
        rw [hshift_iter n (some k), hshift_iter (n + 1) (some k)]
        have hmax : prodMaxDist nSymmNonCauchyDist
            (fun _ : Fin 1 ↦ some (k + n)) (fun _ ↦ some (k + (n + 1))) =
            nSymmNonCauchyDist (some (k + n)) (some (k + (n + 1))) := by simp [prodMaxDist_def]
        rw [hmax]
        dsimp only [nSymmNonCauchyDist]
        rw [ite_eq_right_iff.mpr (by omega),
          ite_eq_left_iff.mpr (fun h0 ↦ absurd (Or.inl (by omega)) h0),
          Nat.min_eq_left (by omega), Nat.add_comm]
      rw [hstep]
      exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat k)
  · have horb : ∀ n : ℕ, picardSeq F lam a n = fun _ ↦ some n := fun n ↦ by
      simpa [a] using hshift_iter n (some 0)
    intro hcauchy
    rw [Metric.isSemimetricCauchy_iff] at hcauchy
    obtain ⟨N, hN⟩ := hcauchy (1 / 2) (by norm_num)
    have hlt := hN (le_rfl : N ≤ N) (by omega : N ≤ N + 2)
    rw [horb N, horb (N + 2)] at hlt
    have hmax : prodMaxDist nSymmNonCauchyDist (fun _ : Fin 1 ↦ some N) (fun _ ↦ some (N + 2)) =
        nSymmNonCauchyDist (some N) (some (N + 2)) := by simp [prodMaxDist_def]
    rw [hmax] at hlt
    dsimp only [nSymmNonCauchyDist] at hlt
    rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)] at hlt
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (min N (N + 2) + 2) := by positivity
    linarith

/-- Symmetric distance on `Option ℕ` where `none` is the limit of `some n` at distance $2^{-n}$
and distinct `some n`, `some m` have distance $2^{\max(n, m) - 2\min(n, m)}$. Under the shift
`some n ↦ some (n + 1)`, every pairwise distance scales by exactly $1/2$, yet
$d(\mathrm{some}\,k, \mathrm{some}\,(2k)) = 1$. -/
@[expose] noncomputable def expNonCauchyDist : Option ℕ → Option ℕ → ℝ
  | none, none => 0
  | none, some n => (1 / 2 : ℝ) ^ n
  | some n, none => (1 / 2 : ℝ) ^ n
  | some n, some m =>
    if n < m then (2 : ℝ) ^ ((m : ℤ) - 2 * (n : ℤ))
    else if m < n then (2 : ℝ) ^ ((n : ℤ) - 2 * (m : ℤ))
    else 0

/-- Evaluation of `expNonCauchyDist none none`. -/
@[simp] lemma expNonCauchyDist_none_none : expNonCauchyDist none none = 0 := rfl

/-- Evaluation of `expNonCauchyDist none (some n)`. -/
@[simp] lemma expNonCauchyDist_none_some (n : ℕ) :
    expNonCauchyDist none (some n) = (1 / 2 : ℝ) ^ n := rfl

/-- Evaluation of `expNonCauchyDist (some n) none`. -/
@[simp] lemma expNonCauchyDist_some_none (n : ℕ) :
    expNonCauchyDist (some n) none = (1 / 2 : ℝ) ^ n := rfl

/-- Evaluation of `expNonCauchyDist (some n) (some m)`. -/
@[simp] lemma expNonCauchyDist_some_some (n m : ℕ) :
    expNonCauchyDist (some n) (some m) =
      if n < m then (2 : ℝ) ^ ((m : ℤ) - 2 * (n : ℤ))
      else if m < n then (2 : ℝ) ^ ((n : ℤ) - 2 * (m : ℤ))
      else 0 := rfl

private lemma expNonCauchyDist_nonneg (x y : Option ℕ) : 0 ≤ expNonCauchyDist x y := by
  cases x <;> cases y <;> dsimp only [expNonCauchyDist]
  · exact le_rfl
  · positivity
  · positivity
  · split_ifs
    · exact zpow_nonneg (by norm_num) _
    · exact zpow_nonneg (by norm_num) _
    · exact le_rfl

private lemma expNonCauchyDist_comm (x y : Option ℕ) :
    expNonCauchyDist x y = expNonCauchyDist y x := by
  cases x with
  | none => cases y <;> rfl
  | some n =>
    cases y with
    | none => rfl
    | some m =>
      rcases lt_trichotomy n m with h | rfl | h
      · simp [h, not_lt_of_gt h]
      · simp
      · simp [h, not_lt_of_gt h]

private lemma expNonCauchyDist_eq_zero_iff {x y : Option ℕ} :
    expNonCauchyDist x y = 0 ↔ x = y := by
  cases x with
  | none =>
    cases y with
    | none => simp
    | some n =>
      simp only [expNonCauchyDist_none_some, reduceCtorEq, iff_false]
      positivity
  | some n =>
    cases y with
    | none =>
      simp only [expNonCauchyDist_some_none, reduceCtorEq, iff_false]
      positivity
    | some m =>
      rcases lt_trichotomy n m with h | rfl | h
      · simp [h, ne_of_lt h, ne_of_gt (zpow_pos (by norm_num : (0 : ℝ) < 2) _)]
      · simp
      · simp [h, not_lt_of_gt h, ne_of_gt h, ne_of_gt (zpow_pos (by norm_num : (0 : ℝ) < 2) _)]

private lemma expNonCauchyDist_some_isolated (n : ℕ) {w : Option ℕ}
    (hw : expNonCauchyDist (some n) w ≤ (2 : ℝ) ^ (-(n : ℤ) - 1)) : w = some n := by
  have hlt : (2 : ℝ) ^ (-(n : ℤ) - 1) < (2 : ℝ) ^ (-(n : ℤ)) :=
    zpow_lt_zpow_right₀ (by norm_num) (by omega)
  cases w with
  | none =>
    simp only [expNonCauchyDist_some_none] at hw
    have h1 : (1 / 2 : ℝ) ^ n = (2 : ℝ) ^ (-(n : ℤ)) := by
      rw [one_div, inv_pow, ← zpow_natCast, ← zpow_neg]
    linarith
  | some m =>
    rcases lt_trichotomy n m with h | rfl | h
    · simp only [expNonCauchyDist_some_some, h, ↓reduceIte] at hw
      have hle : (2 : ℝ) ^ (-(n : ℤ)) ≤ (2 : ℝ) ^ ((m : ℤ) - 2 * (n : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      linarith
    · rfl
    · simp only [expNonCauchyDist_some_some, not_lt_of_gt h, h, ↓reduceIte] at hw
      have hle : (2 : ℝ) ^ (-(n : ℤ)) ≤ (2 : ℝ) ^ ((n : ℤ) - 2 * (m : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      linarith

/-- `expNonCauchyDist` is an $N$-symmetric distance on `Option ℕ`. -/
theorem isNSymmetric_expNonCauchyDist : IsNSymmetric expNonCauchyDist := by
  have hsymm : IsSymmetric expNonCauchyDist :=
    isSymmetric_iff_isSemimetric.mpr (Metric.isSemimetric_iff.mpr
      ⟨expNonCauchyDist_nonneg, @expNonCauchyDist_eq_zero_iff, expNonCauchyDist_comm⟩)
  refine ⟨hsymm, hsymm.isDistance, fun x ε hε ↦ ?_⟩
  cases x with
  | some n =>
    refine ⟨(2 : ℝ) ^ (-(n : ℤ) - 1), zpow_pos (by norm_num) _, fun y z hxy hyz ↦ ?_⟩
    obtain rfl := expNonCauchyDist_some_isolated n hxy
    obtain rfl := expNonCauchyDist_some_isolated n hyz
    simp only [expNonCauchyDist_some_some, lt_irrefl, ↓reduceIte]
    exact hε.le
  | none =>
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨(1 / 2 : ℝ) ^ (2 * N + 1), by positivity, fun y z hxy hyz ↦ ?_⟩
    cases y with
    | none =>
      exact hyz.trans ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)).trans hN.le)
    | some n =>
      have hn : 2 * N + 1 ≤ n := by
        by_contra hlt
        push Not at hlt
        simp only [expNonCauchyDist_none_some] at hxy
        linarith [pow_lt_pow_right_of_lt_one₀ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hlt]
      cases z with
      | none =>
        simp only [expNonCauchyDist_none_none]
        exact hε.le
      | some m =>
        by_cases hnm : n ≤ m
        · simp only [expNonCauchyDist_none_some]
          exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)).trans hN.le
        · have hmn : m < n := Nat.lt_of_not_ge hnm
          simp only [expNonCauchyDist_some_some, not_lt_of_gt hmn, hmn, ↓reduceIte] at hyz
          have hlt1 : (1 / 2 : ℝ) ^ (2 * N + 1) < 1 :=
            pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
          have hexp : (n : ℤ) - 2 * (m : ℤ) < 0 := by
            by_contra hge
            push Not at hge
            linarith [one_le_zpow₀ (by norm_num : (1 : ℝ) ≤ 2) hge]
          simp only [expNonCauchyDist_none_some]
          exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : N ≤ m)).trans hN.le

/-- `(Option ℕ, expNonCauchyDist)` is compact in its induced semimetric topology. -/
theorem compactSpace_expNonCauchyDist :
    @CompactSpace (Option ℕ) (Metric.semimetricTopology expNonCauchyDist) := by
  classical
  let _ : TopologicalSpace (Option ℕ) := Metric.semimetricTopology expNonCauchyDist
  refine ⟨isCompact_iff_finite_subcover.mpr fun {ι} U hU hcover ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hcover (Set.mem_univ none))
  obtain ⟨r, hr, hrU⟩ := (Metric.isOpen_semimetricTopology_iff.mp (hU i₀)) none hi₀
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hr (by norm_num : (1 / 2 : ℝ) < 1)
  have hch : ∀ k : Fin N, ∃ i : ι, (some k.1 : Option ℕ) ∈ U i :=
    fun k ↦ Set.mem_iUnion.mp (hcover (Set.mem_univ (some k.1)))
  refine ⟨insert i₀ (Finset.univ.image fun k : Fin N ↦ (hch k).choose), fun x _ ↦ ?_⟩
  cases x with
  | none =>
    exact Set.mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self _ _, hi₀⟩
  | some n =>
    by_cases hn : n < N
    · exact Set.mem_iUnion₂.mpr ⟨(hch ⟨n, hn⟩).choose,
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
        (hch ⟨n, hn⟩).choose_spec⟩
    · refine Set.mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self _ _, hrU ?_⟩
      change expNonCauchyDist none (some n) < r
      simp only [expNonCauchyDist_none_some]
      exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_of_not_lt hn)).trans_lt hN

/-- Counterexample refuting the Cauchy conclusion of Corollary 4.5 (both parts 1 and 2): on the
compact $N$-symmetric space `(Option ℕ, expNonCauchyDist)`, the shift operator is a genuine
$1/2$-contraction (both a $\lambda$-contraction and a $\bar{\lambda}$-contraction with surjective
$\lambda$), yet its Picard sequence from `some 0` is neither $d^1$-Cauchy nor $\bar{d}^1$-Cauchy. -/
theorem exists_coro_4_5_compact_nsymmetric_not_cauchy :
    ∃ (X : Type) (d : X → X → ℝ) (F : (Fin 1 → X) → X) (lam : Fin 1 → Fin 1 → Fin 1)
      (a : Fin 1 → X),
      IsNSymmetric d ∧ @CompactSpace X (Metric.semimetricTopology d) ∧
      (∀ i : Fin 1, Function.Surjective (lam i)) ∧
      IsLambdaContraction d F ∧ IsBarLambdaContraction d F ∧
      ¬ Metric.IsSemimetricCauchy (prodMaxDist d) (picardSeq F lam a) ∧
      ¬ Metric.IsSemimetricCauchy (prodSumDist d) (picardSeq F lam a) := by
  let step : Option ℕ → Option ℕ
    | none => none
    | some n => some (n + 1)
  let F : (Fin 1 → Option ℕ) → Option ℕ := fun x ↦ step (x 0)
  let lam : Fin 1 → Fin 1 → Fin 1 := fun _ _ ↦ 0
  let a : Fin 1 → Option ℕ := fun _ ↦ some 0
  have hstep_contr : ∀ u v : Option ℕ,
      expNonCauchyDist (step u) (step v) ≤ (1 / 2 : ℝ) * expNonCauchyDist u v := fun u v ↦ by
    cases u <;> cases v
    · simp [step]
    · simp [step, pow_succ']
    · simp [step, pow_succ']
    · rename_i n m
      rcases lt_trichotomy n m with h | rfl | h
      · have hs : n + 1 < m + 1 := Nat.succ_lt_succ h
        simp only [step, expNonCauchyDist_some_some, h, hs, ↓reduceIte]
        have hexp : ((m + 1 : ℕ) : ℤ) - 2 * ((n + 1 : ℕ) : ℤ) =
            ((m : ℤ) - 2 * (n : ℤ)) + (-1) := by push_cast; ring
        rw [hexp, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        norm_num
        linarith
      · simp [step]
      · have hs : m + 1 < n + 1 := Nat.succ_lt_succ h
        simp only [step, expNonCauchyDist_some_some, h, hs, not_lt_of_gt h, not_lt_of_gt hs,
          ↓reduceIte]
        have hexp : ((n + 1 : ℕ) : ℤ) - 2 * ((m + 1 : ℕ) : ℤ) =
            ((n : ℤ) - 2 * (m : ℤ)) + (-1) := by push_cast; ring
        rw [hexp, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        norm_num
        linarith
  have hlam_contr : IsLambdaContraction expNonCauchyDist F :=
    isLambdaContraction_iff.mpr ⟨1 / 2, by norm_num, by norm_num, fun x y ↦
      (hstep_contr (x 0) (y 0)).trans
        (mul_le_mul_of_nonneg_left (le_prodMaxDist expNonCauchyDist x y 0) (by norm_num))⟩
  have hbar_contr : IsBarLambdaContraction expNonCauchyDist F := by
    refine isBarLambdaContraction_iff.mpr ⟨1 / 2, by norm_num, by norm_num, fun x y ↦ ?_⟩
    simpa [prodSumDist_apply] using hstep_contr (x 0) (y 0)
  have hnot_cauchy_max :
      ¬ Metric.IsSemimetricCauchy (prodMaxDist expNonCauchyDist) (picardSeq F lam a) := by
    have hpic : ∀ n : ℕ, picardSeq F lam a n = fun _ ↦ some n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        ext i
        fin_cases i
        rw [picardSeq_succ, lambdaMap_apply, ih]
    intro hcauchy
    rw [Metric.isSemimetricCauchy_iff] at hcauchy
    obtain ⟨N, hN⟩ := hcauchy (1 / 2) (by norm_num)
    have h1 := hN (le_max_left N 1) (by omega : N ≤ 2 * max N 1)
    rw [hpic (max N 1), hpic (2 * max N 1)] at h1
    have hle := le_prodMaxDist expNonCauchyDist
      (fun _ : Fin 1 ↦ some (max N 1)) (fun _ : Fin 1 ↦ some (2 * max N 1)) 0
    have hlt : max N 1 < 2 * max N 1 := by omega
    have hval : expNonCauchyDist (some (max N 1)) (some (2 * max N 1)) = 1 := by
      simp only [expNonCauchyDist_some_some, hlt, ↓reduceIte]
      have hexp : ((2 * max N 1 : ℕ) : ℤ) - 2 * ((max N 1 : ℕ) : ℤ) = 0 := by push_cast; ring
      rw [hexp, zpow_zero]
    linarith
  have hnot_cauchy_sum :
      ¬ Metric.IsSemimetricCauchy (prodSumDist expNonCauchyDist) (picardSeq F lam a) := by
    rwa [← isSemimetricCauchy_prodMaxDist_iff_prodSumDist
      isNSymmetric_expNonCauchyDist.isSymmetric.isDistance]
  exact ⟨Option ℕ, expNonCauchyDist, F, lam, a, isNSymmetric_expNonCauchyDist,
    compactSpace_expNonCauchyDist, fun _ y ↦ ⟨0, Subsingleton.elim _ _⟩,
    hlam_contr, hbar_contr, hnot_cauchy_max, hnot_cauchy_sum⟩

end Theorem42Counterexample

section SecondCorollary41AndTheorem43

variable {X : Type*}

private lemma IsContraction.isContractive_of_isDistance {Y : Type*} {ρ : Y → Y → ℝ}
    (_hd : IsDistance ρ) {T : Y → Y} (hcontr : IsContraction ρ T) :
    IsContractive ρ T := by
  obtain ⟨α, _, hα1, hlip⟩ := isContraction_iff.mp hcontr
  intro x y hpos
  exact (hlip x y).trans_lt (mul_lt_of_lt_one_left hpos hα1)

private lemma IsContraction.tendsto_step_zero {Y : Type*} {ρ : Y → Y → ℝ}
    (hd : IsDistance ρ) {T : Y → Y} (hcontr : IsContraction ρ T) (y : Y) :
    Tendsto (fun n ↦ ρ (T^[n] y) (T^[n + 1] y)) atTop (nhds 0) := by
  obtain ⟨α, hα0, hα1, hlip⟩ := isContraction_iff.mp hcontr
  have hbound : ∀ n : ℕ, 0 ≤ ρ (T^[n] y) (T^[n + 1] y) ∧
      ρ (T^[n] y) (T^[n + 1] y) ≤ α ^ n * ρ y (T y) := by
    intro n
    refine ⟨hd.nonneg _ _, ?_⟩
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      calc ρ (T (T^[n] y)) (T (T^[n + 1] y)) ≤ α * ρ (T^[n] y) (T^[n + 1] y) := hlip _ _
        _ ≤ α * (α ^ n * ρ y (T y)) := mul_le_mul_of_nonneg_left ih hα0
        _ = α ^ (n + 1) * ρ y (T y) := by rw [pow_succ']; ring
  have hzero : Tendsto (fun n : ℕ ↦ α ^ n * ρ y (T y)) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hα1).mul_const (ρ y (T y))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
    (fun n ↦ (hbound n).1) (fun n ↦ (hbound n).2)

private lemma compactSpace_exists_clusterPt {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    (u : ℕ → Y) :
    ∃ b : Y, ClusterPt b (Filter.map u atTop) := by
  obtain ⟨b, _, hb⟩ :=
    @IsCompact.exists_clusterPt _ _ Set.univ isCompact_univ (Filter.map u atTop) inferInstance
      (by simp)
  exact ⟨b, hb⟩

/-- Corollary 4.5(1): in a compact $N$-symmetric space $(X, d)$,
if $F$ is a $\lambda$-contraction, then every Picard sequence of $\lambda F$ converges in $d^m$
to the unique $\lambda$-multiple fixed point of $F$. -/
theorem second_coro_4_1_part1 [Nonempty X] {m : ℕ} {d : X → X → ℝ} (hd : IsNSymmetric d)
    (hcomp : @CompactSpace X (Metric.semimetricTopology d)) {F : (Fin m → X) → X}
    (lam : Fin m → Fin m → Fin m) (hF : IsLambdaContraction d F) :
    (∀ a : Fin m → X,
      ∃ b : Fin m → X, DistanceConvergesTo (prodMaxDist d) (picardSeq F lam a) b) ∧
    ∃! b : Fin m → X, IsMultipleFixedPt F lam b := by
  have hcontr := hF.isContraction_lambdaMap hd.isSymmetric.isDistance lam
  have hd_prod := isDistance_prodMaxDist hd.isSymmetric.isDistance m
  have hcomp_prod : @CompactSpace (Fin m → X) (Metric.semimetricTopology (prodMaxDist d)) :=
    compactSpace_prodMaxDist hd.isNDistance hcomp m
  obtain ⟨hconv, huniq⟩ := theorem_4_2_part1 hd lam
    (isLambdaContractive_iff.mpr (hcontr.isContractive_of_isDistance hd_prod))
    (fun a ↦ @compactSpace_exists_clusterPt _ (Metric.semimetricTopology (prodMaxDist d))
      hcomp_prod (picardSeq F lam a))
    (fun a ↦ hcontr.tendsto_step_zero hd_prod a)
  exact ⟨fun a ↦ let ⟨b, hb, _⟩ := hconv a; ⟨b, hb⟩, huniq⟩

/-- Corollary 4.5(2): in a compact $N$-symmetric space $(X, d)$, if $F$ is a
$\bar{\lambda}$-contraction, then for **arbitrary** $\lambda$ (without surjectivity or
multiplicity restrictions, including Berinde–Borcut's triple fixed point), every Picard sequence
of $\lambda F$ converges in $\bar{d}^m$ to the unique $\lambda$-multiple fixed point of $F$.
Proved via `IsBarLambdaContraction.isLambdaContraction` and Proposition 2.3(10). -/
theorem second_coro_4_1_part2 [Nonempty X] {m : ℕ} {d : X → X → ℝ}
    (hd : IsNSymmetric d) (hcomp : @CompactSpace X (Metric.semimetricTopology d))
    {F : (Fin m → X) → X} (lam : Fin m → Fin m → Fin m)
    (hF : IsBarLambdaContraction d F) :
    (∀ a : Fin m → X,
      ∃ b : Fin m → X, DistanceConvergesTo (prodSumDist d) (picardSeq F lam a) b) ∧
    ∃! b : Fin m → X, IsMultipleFixedPt F lam b := by
  obtain ⟨hconv, huniq⟩ := second_coro_4_1_part1 hd hcomp lam hF.isLambdaContraction
  refine ⟨fun a ↦ ?_, huniq⟩
  obtain ⟨b, hb⟩ := hconv a
  exact ⟨b, (distanceConvergesTo_prodMaxDist_iff_prodSumDist hd.isSymmetric.isDistance).mp hb⟩

/-- Cauchy strengthening of Corollary 4.5(1) when $(X, d)$ is $F$-symmetric. -/
theorem second_coro_4_1_part1_cauchy_of_isFSymmetric [Nonempty X] {m : ℕ} {d : X → X → ℝ}
    (hd : IsFSymmetric d) (hcomp : @CompactSpace X (Metric.semimetricTopology d))
    {F : (Fin m → X) → X} (lam : Fin m → Fin m → Fin m) (hF : IsLambdaContraction d F)
    (a : Fin m → X) :
    Metric.IsSemimetricCauchy (prodMaxDist d) (picardSeq F lam a) := by
  obtain ⟨b, hlim⟩ := (second_coro_4_1_part1 hd.isNSymmetric hcomp lam hF).1 a
  have hfsym : IsFSymmetric (prodMaxDist d (m := m)) :=
    ⟨isSymmetric_prodMaxDist hd.isSymmetric m, isFDistance_prodMaxDist hd.isFDistance m⟩
  exact hfsym.isSemimetricCauchy_of_distanceConvergesTo hlim

/-- Cauchy strengthening of Corollary 4.5(2) when $(X, d)$ is $F$-symmetric, holding
unconditionally for arbitrary $\lambda$. -/
theorem second_coro_4_1_part2_cauchy_of_isFSymmetric [Nonempty X] {m : ℕ}
    {d : X → X → ℝ} (hd : IsFSymmetric d) (hcomp : @CompactSpace X (Metric.semimetricTopology d))
    {F : (Fin m → X) → X} (lam : Fin m → Fin m → Fin m)
    (hF : IsBarLambdaContraction d F) (a : Fin m → X) :
    Metric.IsSemimetricCauchy (prodSumDist d) (picardSeq F lam a) := by
  obtain ⟨b, hlim⟩ := (second_coro_4_1_part2 hd.isNSymmetric hcomp lam hF).1 a
  have hfsym : IsFSymmetric (prodSumDist d (m := m)) :=
    ⟨isSymmetric_prodSumDist hd.isSymmetric m, isFDistance_prodSumDist hd.isFDistance m⟩
  exact hfsym.isSemimetricCauchy_of_distanceConvergesTo hlim

/-- Theorem 4.6(1): in a complete symmetric $s$-distance space $(X, d)$, if
$F : X^m \to X$ is a $\lambda$-contraction, then every Picard sequence of $\lambda F$ is a
convergent Cauchy sequence and $F$ has a unique $\lambda$-multiple fixed point. -/
theorem theorem_4_3_part1 [Nonempty X] {m : ℕ} {s : ℝ} {d : X → X → ℝ} (hd : IsSSymmetric s d)
    (hc : Metric.IsSemimetricComplete d) {F : (Fin m → X) → X}
    (lam : Fin m → Fin m → Fin m) (hF : IsLambdaContraction d F) :
    (∀ a : Fin m → X,
      Metric.IsSemimetricCauchy (prodMaxDist d) (picardSeq F lam a) ∧
        ∃ b : Fin m → X, DistanceConvergesTo (prodMaxDist d) (picardSeq F lam a) b) ∧
    ∃! b : Fin m → X, IsMultipleFixedPt F lam b := by
  have hssym := isSSymmetric_prodMaxDist hd m
  have hb := hssym.isBMetric_max_one
  have hcomp_b := (hssym.isSymmetric.bMetricIsComplete_iff).mpr
    (isSemimetricComplete_prodMaxDist hd.isSymmetric.isDistance hc m)
  obtain ⟨α, hα0, hα1, hlip⟩ :=
    isContraction_iff.mp (hF.isContraction_lambdaMap hd.isSymmetric.isDistance lam)
  have hb_contr : BMetric.IsContraction (prodMaxDist d) α (lambdaMap F lam) :=
    BMetric.isContraction_iff.mpr ⟨hα0, hα1, hlip⟩
  refine ⟨fun a ↦ ?_, hb_contr.existsUnique_fixedPt hb hcomp_b⟩
  refine ⟨(hssym.isSymmetric.bMetricIsCauchySeq_iff).mp (hb_contr.isCauchySeq_iterate hb a), ?_⟩
  exact ⟨hb_contr.fixedPoint hb hcomp_b,
    (hssym.isSymmetric.bMetricConvergesTo_iff).mp (hb_contr.tendsto_iterate hb hcomp_b a)⟩

/-- Theorem 4.6(2): in a complete symmetric $s$-distance space $(X, d)$, if $F : X^m \to X$ is a
$\bar{\lambda}$-contraction, then for **arbitrary** $\lambda$ (without surjectivity or
multiplicity restrictions, including Berinde–Borcut's triple fixed point), every Picard sequence
of $\lambda F$ is a convergent Cauchy sequence in $\bar{d}^m$ and $F$ has a unique
$\lambda$-multiple fixed point. Proved via `IsBarLambdaContraction.isLambdaContraction` and
Proposition 2.3(10). -/
theorem theorem_4_3_part2 [Nonempty X] {m : ℕ} {s : ℝ} {d : X → X → ℝ}
    (hd : IsSSymmetric s d) (hc : Metric.IsSemimetricComplete d) {F : (Fin m → X) → X}
    (lam : Fin m → Fin m → Fin m) (hF : IsBarLambdaContraction d F) :
    (∀ a : Fin m → X,
      Metric.IsSemimetricCauchy (prodSumDist d) (picardSeq F lam a) ∧
        ∃ b : Fin m → X, DistanceConvergesTo (prodSumDist d) (picardSeq F lam a) b) ∧
    ∃! b : Fin m → X, IsMultipleFixedPt F lam b := by
  obtain ⟨horb, huniq⟩ := theorem_4_3_part1 hd hc lam hF.isLambdaContraction
  refine ⟨fun a ↦ ?_, huniq⟩
  obtain ⟨hcauchy, b, hconv⟩ := horb a
  exact ⟨(isSemimetricCauchy_prodMaxDist_iff_prodSumDist hd.isSymmetric.isDistance).mp hcauchy,
    b, (distanceConvergesTo_prodMaxDist_iff_prodSumDist hd.isSymmetric.isDistance).mp hconv⟩

/-- Direct $\bar{d}^m$-contraction proof of Theorem 4.6(2) for index families satisfying the sharp
coordinate-multiplicity bound `∀ r, card ≤ m` via `prop_3_2_prodSumDist_lambdaMap_le_of_card_le`.
Note that Berinde–Borcut's triple-fixed-point family violates this multiplicity bound at index `1`
(multiplicity `4 > 3`, `card_filter_berindeBorcutLam_one`), whereas `theorem_4_3_part2` above holds
unconditionally for arbitrary $\lambda$. -/
theorem theorem_4_3_part2_of_card_le [Nonempty X] {m : ℕ} [NeZero m] {s : ℝ} {d : X → X → ℝ}
    (hd : IsSSymmetric s d) (hc : Metric.IsSemimetricComplete d) {F : (Fin m → X) → X}
    {lam : Fin m → Fin m → Fin m} (hF : IsBarLambdaContraction d F)
    (hcard : ∀ r : Fin m,
      (Finset.univ.filter fun p : Fin m × Fin m ↦ lam p.1 p.2 = r).card ≤ m) :
    (∀ a : Fin m → X,
      Metric.IsSemimetricCauchy (prodSumDist d) (picardSeq F lam a) ∧
        ∃ b : Fin m → X, DistanceConvergesTo (prodSumDist d) (picardSeq F lam a) b) ∧
    ∃! b : Fin m → X, IsMultipleFixedPt F lam b := by
  have hssym := isSSymmetric_prodSumDist hd m
  have hb := hssym.isBMetric_max_one
  have hcomp_b := (hssym.isSymmetric.bMetricIsComplete_iff).mpr
    (isSemimetricComplete_prodSumDist hd.isSymmetric.isDistance hc m)
  obtain ⟨α, hα0, hα1, hlip⟩ := isBarLambdaContraction_iff.mp hF
  have hb_contr : BMetric.IsContraction (prodSumDist d) α (lambdaMap F lam) :=
    BMetric.isContraction_iff.mpr ⟨hα0, hα1, fun a b ↦
      prop_3_2_prodSumDist_lambdaMap_le_of_card_le hd.isSymmetric.isDistance F lam hα0 a b
        (fun i ↦ hlip _ _) hcard⟩
  refine ⟨fun a ↦ ?_, hb_contr.existsUnique_fixedPt hb hcomp_b⟩
  refine ⟨(hssym.isSymmetric.bMetricIsCauchySeq_iff).mp (hb_contr.isCauchySeq_iterate hb a), ?_⟩
  exact ⟨hb_contr.fixedPoint hb hcomp_b,
    (hssym.isSymmetric.bMetricConvergesTo_iff).mp (hb_contr.tendsto_iterate hb hcomp_b a)⟩

end SecondCorollary41AndTheorem43

end Papers.arxiv_1701_00517
