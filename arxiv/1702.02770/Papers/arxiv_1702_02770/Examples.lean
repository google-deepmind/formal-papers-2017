module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
S. Hristova, "Monotone-iterative technique for an initial value problem for difference equations
with non--instantaneous impulses", arXiv:1702.02770v1 (2017-02-09),
https://arxiv.org/abs/1702.02770. Original paper copyright (c) 2017 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_1702_02770.MonotoneIterative

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Counterexamples and Non-Vacuity Witnesses for Nonlinear Impulsive Difference Equations

Concrete two-impulse (`p = 2`) witnesses exercising the monotone-iterative theorem on genuine
nonlinear problems and demonstrating why the terminal step interval `I_p` cannot be omitted from
`omegaTwo`.

## Main declarations

* `Papers.arxiv_1702_02770.exists_counterexample_source_theorem1_omegaTwo`: concrete two-impulse
  (`p = 2`) counterexample satisfying every hypothesis of Theorem 1 with `sourceOmegaTwo` in place
  of `omegaTwo`, yet admitting no solution in `solInterval`.
* `Papers.arxiv_1702_02770.monotone_iterative_distinct_solutions_witness`: concrete nonlinear
  `p = 2` instance of `monotone_iterative` producing strictly separated extremal solutions
  `A 1 < B 1`.
* `Papers.arxiv_1702_02770.monotone_iterative_unique_solution_witness`: concrete nonlinear `p = 2`
  instance of `monotone_iterative` exercising uniqueness part (e) to obtain `A = 0 = B` on
  `domainGrid`.

## Source correspondence

* `main.tex` (`arXiv:1702.02770v1`), Section 4 (line 251 and Theorem 1, lines 258–298):
  `sourceOmegaTwo` boundary witness and joint non-vacuity checks for parts (a)–(e).

## Formalization notes

See `Papers.arxiv_1702_02770.exists_counterexample_source_theorem1_omegaTwo` for a full
counterexample to the verbatim `\Omega_2(\alpha, \beta)` definition in line 251 of
`arXiv:1702.02770v1` (dated 2017-02-09), repaired by `Papers.arxiv_1702_02770.omegaTwo` in
`Defs.lean`.
-/

public section

namespace Papers.arxiv_1702_02770

private lemma mem_unionI_twoStep_iff {m : ℕ} :
    m ∈ unionI 2 twoStepN twoStepD ↔ m = 0 ∨ m = 1 ∨ m = 5 ∨ m = 8 ∨ m = 9 := by
  rw [mem_unionI_iff]
  constructor
  · rintro ⟨k, hk, hmk⟩
    obtain ⟨_, hk2⟩ := Finset.mem_Icc.mp hk
    rw [mem_intervalI_iff] at hmk
    interval_cases k
    · rcases hmk with ⟨_, hlo, hhi⟩ | ⟨h02, _, _⟩
      · simp at hlo hhi; omega
      · omega
    · rcases hmk with ⟨_, hlo, hhi⟩ | ⟨h12, _, _⟩
      · simp at hlo hhi; omega
      · omega
    · rcases hmk with ⟨h22, _, _⟩ | ⟨_, hlo, hhi⟩
      · omega
      · simp at hlo hhi; omega
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, by decide, mem_intervalI_iff.mpr (Or.inl ⟨by decide, by decide, by decide⟩)⟩
    · exact ⟨0, by decide, mem_intervalI_iff.mpr (Or.inl ⟨by decide, by decide, by decide⟩)⟩
    · exact ⟨1, by decide, mem_intervalI_iff.mpr (Or.inl ⟨by decide, by decide, by decide⟩)⟩
    · exact ⟨2, by decide, mem_intervalI_iff.mpr (Or.inr ⟨rfl, by decide, by decide⟩)⟩
    · exact ⟨2, by decide, mem_intervalI_iff.mpr (Or.inr ⟨rfl, by decide, by decide⟩)⟩

private lemma mem_unionJ_twoStep_iff {m : ℕ} :
    m ∈ unionJ 2 twoStepN twoStepD ↔ m = 4 ∨ m = 5 ∨ m = 8 := by
  rw [mem_unionJ_iff]
  constructor
  · rintro ⟨k, hk, hmk⟩
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    obtain ⟨_, _, hlo, hhi⟩ := mem_intervalJ_iff.mp hmk
    interval_cases k
    · simp at hlo hhi; omega
    · simp at hlo hhi; omega
  · rintro (rfl | rfl | rfl)
    · exact ⟨1, by decide, mem_intervalJ_iff.mpr ⟨by decide, by decide, by decide, by decide⟩⟩
    · exact ⟨1, by decide, mem_intervalJ_iff.mpr ⟨by decide, by decide, by decide, by decide⟩⟩
    · exact ⟨2, by decide, mem_intervalJ_iff.mpr ⟨by decide, by decide, by decide, by decide⟩⟩

private lemma mem_sourceOmegaTwo_twoStep_bound {α β : ℕ → ℝ} {y : ℝ}
    (hlo : ∀ m ≤ 9, α m = 0) (hhi : ∀ m ≤ 9, β m = 1)
    (hy : y ∈ sourceOmegaTwo 2 twoStepN twoStepD α β) :
    0 ≤ y ∧ y ≤ 1 := by
  rw [mem_sourceOmegaTwo_iff] at hy
  rcases hy with ⟨m, hm, hα, hβ⟩
  rw [Finset.mem_biUnion] at hm
  rcases hm with ⟨k, hk, hmk⟩
  rw [Finset.mem_Ico] at hk
  have hm_le : m + 1 ≤ 9 := by
    rcases hk with ⟨_, hk2⟩
    rw [mem_intervalI_iff] at hmk
    interval_cases k
    · rcases hmk with ⟨_, _, h2⟩ | ⟨h02, _, _⟩
      · simp at h2; omega
      · omega
    · rcases hmk with ⟨_, _, h2⟩ | ⟨h12, _, _⟩
      · simp at h2; omega
      · omega
  rw [hlo (m + 1) hm_le] at hα
  rw [hhi (m + 1) hm_le] at hβ
  exact ⟨hα, hβ⟩

/-- Counterexample showing that the literal definition `sourceOmegaTwo` (summing only over
`0 ≤ k < p` and omitting `I_p`) makes the monotone-iterative existence conclusion fail: on the
valid two-impulse partition `(2, twoStepN, twoStepD)`, all hypotheses of the monotone-iterative
theorem hold with `sourceOmegaTwo` in place of `omegaTwo`, yet no solution exists in
`solInterval 2 twoStepN α β`. -/
theorem exists_counterexample_source_theorem1_omegaTwo :
    ∃ (p : ℕ) (n d : ℕ → ℕ) (f : ℕ → ℝ → ℝ → ℝ) (F : ℕ → ℝ → ℝ)
      (g : ℕ → ℝ → ℝ → ℝ) (x₀ : ℝ) (α β : ℕ → ℝ),
      IsImpulsePartition p n d ∧
      IsLowerSol p n d f F g x₀ α ∧
      IsUpperSol p n d f F g x₀ β ∧
      (∀ m ∈ domainGrid n p, α m ≤ β m) ∧
      (∀ m ∈ unionI p n d,
        ContinuousOn (fun z : ℝ × ℝ ↦ f m z.1 z.2)
          (omegaOne p n d α β ×ˢ sourceOmegaTwo p n d α β)) ∧
      (∃ P K : ℕ → ℝ,
        (∀ m ∈ unionI p n d, 0 < P m) ∧
        (∀ m ∈ unionI p n d, K m < 1) ∧
        (∀ m ∈ unionI p n d,
          ∀ x₁ ∈ omegaOne p n d α β, ∀ x₂ ∈ omegaOne p n d α β, x₁ ≤ x₂ →
          ∀ x₃ ∈ sourceOmegaTwo p n d α β, ∀ x₄ ∈ sourceOmegaTwo p n d α β, x₃ ≤ x₄ →
          f m x₁ x₃ - f m x₂ x₄ ≤ P m * (x₁ - x₂) + K m * (x₃ - x₄))) ∧
      (∀ k ∈ Finset.Icc 1 p, Continuous (F k)) ∧
      (∃ T : ℕ → ℝ,
        (∀ k ∈ Finset.Icc 1 p, 0 < T k) ∧
        (∀ k ∈ Finset.Icc 1 p,
          ∀ z₁ ∈ upsilonSet p n α β, ∀ z₂ ∈ upsilonSet p n α β, z₁ ≤ z₂ →
          F k z₁ - F k z₂ ≤ T k * (z₁ - z₂))) ∧
      (∀ m ∈ unionJ p n d,
        ContinuousOn (fun z : ℝ × ℝ ↦ g m z.1 z.2)
          (lambdaSet p n d α β ×ˢ gammaSet p n α β)) ∧
      (∃ M L : ℕ → ℝ,
        (∀ m ∈ unionJ p n d, M m < 1) ∧
        (∀ m ∈ unionJ p n d, 0 < L m) ∧
        (∀ m ∈ unionJ p n d,
          ∀ y₁ ∈ lambdaSet p n d α β, ∀ y₂ ∈ lambdaSet p n d α β, y₁ ≤ y₂ →
          ∀ y₃ ∈ gammaSet p n α β, ∀ y₄ ∈ gammaSet p n α β, y₃ ≤ y₄ →
          g m y₁ y₃ - g m y₂ y₄ ≤ M m * (y₁ - y₂) + L m * (y₃ - y₄))) ∧
      (∀ u ∈ solInterval p n α β, ¬IsSol p n d f F g x₀ u) := by
  let α : ℕ → ℝ := fun m ↦ if m ≤ 9 then 0 else 10
  let β : ℕ → ℝ := fun m ↦ if m ≤ 9 then 1 else 12
  let f : ℕ → ℝ → ℝ → ℝ := fun m x y ↦ if m = 9 then x + (if y ≤ 11 then 12 else 10) else x
  let F : ℕ → ℝ → ℝ := fun _ z ↦ z
  let g : ℕ → ℝ → ℝ → ℝ := fun _ _ w ↦ w
  let x₀ : ℝ := 1 / 2
  have hα_le9 : ∀ m ≤ 9, α m = 0 := fun m hm ↦ by simp [α, hm]
  have hβ_le9 : ∀ m ≤ 9, β m = 1 := fun m hm ↦ by simp [β, hm]
  refine ⟨2, twoStepN, twoStepD, f, F, g, x₀, α, β, isImpulsePartition_twoStep_example, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun m hm ↦ ?_, fun k hk ↦ ?_, fun k hk m hm ↦ ?_, ?_⟩
    · rcases mem_unionI_twoStep_iff.mp hm with rfl | rfl | rfl | rfl | rfl <;>
        norm_num [α, f]
    · obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
      interval_cases k <;> norm_num [α, F]
    · have hmJ : m ∈ unionJ 2 twoStepN twoStepD := mem_unionJ_iff.mpr ⟨k, hk, hm⟩
      obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
      rcases mem_unionJ_twoStep_iff.mp hmJ with rfl | rfl | rfl <;>
        interval_cases k <;> norm_num [α, g]
    · norm_num [α, x₀]
  · refine ⟨fun m hm ↦ ?_, fun k hk ↦ ?_, fun k hk m hm ↦ ?_, ?_⟩
    · rcases mem_unionI_twoStep_iff.mp hm with rfl | rfl | rfl | rfl | rfl <;>
        norm_num [β, f]
    · obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
      interval_cases k <;> norm_num [β, F]
    · have hmJ : m ∈ unionJ 2 twoStepN twoStepD := mem_unionJ_iff.mpr ⟨k, hk, hm⟩
      obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
      rcases mem_unionJ_twoStep_iff.mp hmJ with rfl | rfl | rfl <;>
        interval_cases k <;> norm_num [β, g]
    · norm_num [β, x₀]
  · intro m hm
    by_cases hm9 : m ≤ 9 <;> simp [α, β, hm9]
    norm_num
  · intro m hm
    by_cases hm9 : m = 9
    · subst hm9
      have hcongr : Set.EqOn (fun z : ℝ × ℝ ↦ f 9 z.1 z.2) (fun z : ℝ × ℝ ↦ z.1 + 12)
          (omegaOne 2 twoStepN twoStepD α β ×ˢ sourceOmegaTwo 2 twoStepN twoStepD α β) := by
        intro z hz
        have hbd := mem_sourceOmegaTwo_twoStep_bound hα_le9 hβ_le9 hz.2
        have hle11 : z.2 ≤ 11 := by linarith
        simp [f, hle11]
      exact (continuous_fst.add continuous_const).continuousOn.congr hcongr
    · have hcongr : Set.EqOn (fun z : ℝ × ℝ ↦ f m z.1 z.2) (fun z : ℝ × ℝ ↦ z.1)
          (omegaOne 2 twoStepN twoStepD α β ×ˢ sourceOmegaTwo 2 twoStepN twoStepD α β) := by
        intro z _
        simp [f, hm9]
      exact continuous_fst.continuousOn.congr hcongr
  · refine ⟨fun _ ↦ 1, fun _ ↦ 0, fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num, ?_⟩
    intro m _ x₁ _ x₂ _ _ x₃ hx₃ x₄ hx₄ _
    by_cases hm9 : m = 9
    · subst hm9
      have hx₃_bd := mem_sourceOmegaTwo_twoStep_bound hα_le9 hβ_le9 hx₃
      have hx₄_bd := mem_sourceOmegaTwo_twoStep_bound hα_le9 hβ_le9 hx₄
      have h3 : x₃ ≤ 11 := by linarith
      have h4 : x₄ ≤ 11 := by linarith
      simp [f, h3, h4]
    · simp [f, hm9]
  · intro _ _
    exact continuous_id
  · refine ⟨fun _ ↦ 1, fun _ _ ↦ by norm_num, ?_⟩
    intro _ _ z₁ _ z₂ _ _
    simp [F]
  · intro _ _
    exact continuous_snd.continuousOn
  · refine ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num, ?_⟩
    intro _ _ y₁ _ y₂ _ _ y₃ _ y₄ _ _
    simp [g]
  · intro u hu_int hu_sol
    have h9_grid : 9 ∈ domainGrid twoStepN 2 := mem_domainGrid_iff.mpr ⟨by decide, by decide⟩
    have h10_grid : 10 ∈ domainGrid twoStepN 2 := mem_domainGrid_iff.mpr ⟨by decide, by decide⟩
    have h9_unionI : 9 ∈ unionI 2 twoStepN twoStepD :=
      mem_unionI_twoStep_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    have h9_bd := hu_int 9 h9_grid
    have h10_bd := hu_int 10 h10_grid
    have hα9 : α 9 = 0 := by norm_num [α]
    have hβ9 : β 9 = 1 := by norm_num [β]
    have hα10 : α 10 = 10 := by norm_num [α]
    have hβ10 : β 10 = 12 := by norm_num [β]
    rw [hα9, hβ9] at h9_bd
    rw [hα10, hβ10] at h10_bd
    have hstep := hu_sol.step_eq h9_unionI
    dsimp [f] at hstep
    by_cases h11 : u 10 ≤ 11
    · simp only [h11, ↓reduceIte] at hstep
      linarith
    · simp only [h11, ↓reduceIte] at hstep
      linarith

private lemma phi_nonneg_diff_bound {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2) :
    (1 / 10 : ℝ) * (b - a) ≤
      3 * max b 0 / (1 + 2 * max b 0) - 3 * max a 0 / (1 + 2 * max a 0) := by
  have hma : max a 0 = a := max_eq_left ha
  have hmb : max b 0 = b := max_eq_left (ha.trans hab)
  rw [hma, hmb]
  have hda : 0 < 1 + 2 * a := by linarith
  have hdb : 0 < 1 + 2 * b := by linarith
  have hprod : (1 + 2 * b) * (1 + 2 * a) ≤ 25 := by nlinarith
  have hnum : (b - a) * ((1 + 2 * b) * (1 + 2 * a)) ≤ (b - a) * 25 :=
    mul_le_mul_of_nonneg_left hprod (sub_nonneg.mpr hab)
  rw [div_sub_div _ _ hdb.ne' hda.ne', le_div_iff₀ (mul_pos hdb hda)]
  linarith

private lemma phi_continuous : Continuous (fun y : ℝ ↦ 3 * max y 0 / (1 + 2 * max y 0)) := by
  refine (continuous_const.mul (continuous_id.max continuous_const)).div
    (continuous_const.add (continuous_const.mul (continuous_id.max continuous_const))) ?_
  intro y
  have hmax : 0 ≤ max y 0 := le_max_right y 0
  linarith

private lemma phi_witness_mono_bounds {α β : ℕ → ℝ}
    (h0 : ∀ m, 0 ≤ α m) (h2 : ∀ m, β m ≤ 2) :
    let φ : ℝ → ℝ := fun y ↦ 3 * max y 0 / (1 + 2 * max y 0)
    let f : ℕ → ℝ → ℝ → ℝ := fun _ x y ↦ x / 4 + φ y
    let F : ℕ → ℝ → ℝ := fun _ z ↦ φ z
    let g : ℕ → ℝ → ℝ → ℝ := fun _ y w ↦ w / 4 + φ y
    (∃ P K : ℕ → ℝ,
      (∀ m ∈ unionI 2 twoStepN twoStepD, 0 < P m) ∧
      (∀ m ∈ unionI 2 twoStepN twoStepD, K m < 1) ∧
      (∀ m ∈ unionI 2 twoStepN twoStepD,
        ∀ x₁ ∈ omegaOne 2 twoStepN twoStepD α β, ∀ x₂ ∈ omegaOne 2 twoStepN twoStepD α β,
          x₁ ≤ x₂ →
        ∀ x₃ ∈ omegaTwo 2 twoStepN twoStepD α β, ∀ x₄ ∈ omegaTwo 2 twoStepN twoStepD α β,
          x₃ ≤ x₄ →
        f m x₁ x₃ - f m x₂ x₄ ≤ P m * (x₁ - x₂) + K m * (x₃ - x₄))) ∧
    (∃ T : ℕ → ℝ,
      (∀ k ∈ Finset.Icc 1 2, 0 < T k) ∧
      (∀ k ∈ Finset.Icc 1 2,
        ∀ z₁ ∈ upsilonSet 2 twoStepN α β, ∀ z₂ ∈ upsilonSet 2 twoStepN α β, z₁ ≤ z₂ →
        F k z₁ - F k z₂ ≤ T k * (z₁ - z₂))) ∧
    (∃ M L : ℕ → ℝ,
      (∀ m ∈ unionJ 2 twoStepN twoStepD, M m < 1) ∧
      (∀ m ∈ unionJ 2 twoStepN twoStepD, 0 < L m) ∧
      (∀ m ∈ unionJ 2 twoStepN twoStepD,
        ∀ y₁ ∈ lambdaSet 2 twoStepN twoStepD α β, ∀ y₂ ∈ lambdaSet 2 twoStepN twoStepD α β,
          y₁ ≤ y₂ →
        ∀ y₃ ∈ gammaSet 2 twoStepN α β, ∀ y₄ ∈ gammaSet 2 twoStepN α β, y₃ ≤ y₄ →
        g m y₁ y₃ - g m y₂ y₄ ≤ M m * (y₁ - y₂) + L m * (y₃ - y₄))) := by
  dsimp only
  refine ⟨⟨fun _ ↦ 1 / 4, fun _ ↦ 1 / 10, fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num, ?_⟩,
    ⟨fun _ ↦ 1 / 10, fun _ _ ↦ by norm_num, ?_⟩,
    ⟨fun _ ↦ 1 / 10, fun _ ↦ 1 / 4, fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num, ?_⟩⟩
  · intro _ _ x₁ _ x₂ _ _ x₃ hx₃ x₄ hx₄ hx₃₄
    obtain ⟨r₃, _, hx₃_lo, _⟩ := mem_omegaTwo_iff.mp hx₃
    obtain ⟨r₄, _, _, hx₄_hi⟩ := mem_omegaTwo_iff.mp hx₄
    have hbd := phi_nonneg_diff_bound ((h0 _).trans hx₃_lo) hx₃₄ (hx₄_hi.trans (h2 _))
    linarith
  · intro _ _ z₁ hz₁ z₂ hz₂ hz₁₂
    obtain ⟨k₁, _, hz₁_lo, _⟩ := mem_upsilonSet_iff.mp hz₁
    obtain ⟨k₂, _, _, hz₂_hi⟩ := mem_upsilonSet_iff.mp hz₂
    have hbd := phi_nonneg_diff_bound ((h0 _).trans hz₁_lo) hz₁₂ (hz₂_hi.trans (h2 _))
    linarith
  · intro _ _ y₁ hy₁ y₂ hy₂ hy₁₂ y₃ _ y₄ _ _
    obtain ⟨r₁, _, hy₁_lo, _⟩ := mem_lambdaSet_iff.mp hy₁
    obtain ⟨r₂, _, _, hy₂_hi⟩ := mem_lambdaSet_iff.mp hy₂
    have hbd := phi_nonneg_diff_bound ((h0 _).trans hy₁_lo) hy₁₂ (hy₂_hi.trans (h2 _))
    linarith

private lemma distinct_witness_shifted_minimal
    (hF_cont : ∀ k ∈ Finset.Icc 1 2,
      Continuous (fun z : ℝ ↦ 3 * max z 0 / (1 + 2 * max z 0)))
    (hβ_upp : IsUpperSol 2 twoStepN twoStepD
      (fun _ x y ↦ x / 4 + 3 * max y 0 / (1 + 2 * max y 0))
      (fun _ z ↦ 3 * max z 0 / (1 + 2 * max z 0))
      (fun _ y w ↦ w / 4 + 3 * max y 0 / (1 + 2 * max y 0))
      0 (fun _ ↦ 2)) :
    let φ : ℝ → ℝ := fun y ↦ 3 * max y 0 / (1 + 2 * max y 0)
    let f : ℕ → ℝ → ℝ → ℝ := fun _ x y ↦ x / 4 + φ y
    let F : ℕ → ℝ → ℝ := fun _ z ↦ φ z
    let g : ℕ → ℝ → ℝ → ℝ := fun _ y w ↦ w / 4 + φ y
    let α' : ℕ → ℝ := fun m ↦ if m = 0 then 0 else 1
    let β : ℕ → ℝ := fun _ ↦ 2
    ∃ A' : ℕ → ℝ, IsMinimalSolOn 2 twoStepN twoStepD f F g 0 (solInterval 2 twoStepN α' β) A' := by
  let φ : ℝ → ℝ := fun y ↦ 3 * max y 0 / (1 + 2 * max y 0)
  let f : ℕ → ℝ → ℝ → ℝ := fun _ x y ↦ x / 4 + φ y
  let F : ℕ → ℝ → ℝ := fun _ z ↦ φ z
  let g : ℕ → ℝ → ℝ → ℝ := fun _ y w ↦ w / 4 + φ y
  let α' : ℕ → ℝ := fun m ↦ if m = 0 then 0 else 1
  let β : ℕ → ℝ := fun _ ↦ 2
  have hphi1 : φ 1 = 1 := by norm_num [φ]
  have hα'_low : IsLowerSol 2 twoStepN twoStepD f F g 0 α' := by
    refine isLowerSol_iff.mpr
      ⟨fun m hm ↦ ?_, fun k hk ↦ ?_, fun k hk m hm ↦ ?_, by norm_num [α']⟩
    · rcases mem_unionI_twoStep_iff.mp hm with rfl | rfl | rfl | rfl | rfl <;>
        · dsimp [f, α']; rw [hphi1]; norm_num
    · obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
      interval_cases k <;> · dsimp [F, α']; rw [hphi1]
    · have hne0 : m ≠ 0 := by
        obtain ⟨_, _, hlo, _⟩ := mem_intervalJ_iff.mp hm
        obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
        interval_cases k <;> omega
      have hnk0 : twoStepN k ≠ 0 := by
        obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
        interval_cases k <;> norm_num
      dsimp [g, α']
      simp only [hne0, ↓reduceIte, hnk0]
      rw [hphi1]
      norm_num
  have hα'β : ∀ m ∈ domainGrid twoStepN 2, α' m ≤ β m := fun m _ ↦ by
    by_cases hm0 : m = 0 <;> simp [α', β, hm0]
  have hf_cont' : ∀ m ∈ unionI 2 twoStepN twoStepD,
      ContinuousOn (fun z : ℝ × ℝ ↦ f m z.1 z.2)
        (omegaOne 2 twoStepN twoStepD α' β ×ˢ omegaTwo 2 twoStepN twoStepD α' β) :=
    fun _ _ ↦ ((continuous_fst.div_const 4).add (phi_continuous.comp continuous_snd)).continuousOn
  have hg_cont' : ∀ m ∈ unionJ 2 twoStepN twoStepD,
      ContinuousOn (fun z : ℝ × ℝ ↦ g m z.1 z.2)
        (lambdaSet 2 twoStepN twoStepD α' β ×ˢ gammaSet 2 twoStepN α' β) :=
    fun _ _ ↦ ((continuous_snd.div_const 4).add (phi_continuous.comp continuous_fst)).continuousOn
  obtain ⟨hf_mono', hF_mono', hg_mono'⟩ := phi_witness_mono_bounds
    (α := α') (β := β) (fun m ↦ by by_cases hm0 : m = 0 <;> simp [α', hm0]) (fun _ ↦ le_rfl)
  obtain ⟨_, _, A', _, _, _, _, _, _, _, hmin', _, _⟩ :=
    monotone_iterative isImpulsePartition_twoStep_example hα'_low hβ_upp hα'β
      hf_cont' hf_mono' hF_cont hF_mono' hg_cont' hg_mono'
  exact ⟨A', hmin'⟩

/-- Non-vacuity witness on a genuine nonlinear two-impulse (`p = 2`) equation where
`monotone_iterative` produces strictly separated minimal and maximal solutions
(`A 1 = 0 < 1 ≤ B 1`). -/
theorem monotone_iterative_distinct_solutions_witness :
    let φ : ℝ → ℝ := fun y ↦ 3 * max y 0 / (1 + 2 * max y 0)
    let f : ℕ → ℝ → ℝ → ℝ := fun _ x y ↦ x / 4 + φ y
    let F : ℕ → ℝ → ℝ := fun _ z ↦ φ z
    let g : ℕ → ℝ → ℝ → ℝ := fun _ y w ↦ w / 4 + φ y
    let α : ℕ → ℝ := fun _ ↦ 0
    let β : ℕ → ℝ := fun _ ↦ 2
    ∃ (αSeq βSeq : ℕ → ℕ → ℝ) (A B : ℕ → ℝ),
      αSeq 0 = α ∧ βSeq 0 = β ∧
      IsMinimalSolOn 2 twoStepN twoStepD f F g 0 (solInterval 2 twoStepN α β) A ∧
      IsMaximalSolOn 2 twoStepN twoStepD f F g 0 (solInterval 2 twoStepN α β) B ∧
      A 1 = 0 ∧ 1 ≤ B 1 ∧ A 1 < B 1 := by
  let φ : ℝ → ℝ := fun y ↦ 3 * max y 0 / (1 + 2 * max y 0)
  let f : ℕ → ℝ → ℝ → ℝ := fun _ x y ↦ x / 4 + φ y
  let F : ℕ → ℝ → ℝ := fun _ z ↦ φ z
  let g : ℕ → ℝ → ℝ → ℝ := fun _ y w ↦ w / 4 + φ y
  let α : ℕ → ℝ := fun _ ↦ 0
  let β : ℕ → ℝ := fun _ ↦ 2
  have hphi0 : φ 0 = 0 := by norm_num [φ]
  have hphi2 : φ 2 = 6 / 5 := by norm_num [φ]
  have hα_sol : IsSol 2 twoStepN twoStepD f F g 0 α := by
    refine isSol_iff.mpr ⟨fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun _ _ _ _ ↦ ?_, rfl⟩
    · dsimp [f, α]; rw [hphi0]; norm_num
    · dsimp [F, α]; rw [hphi0]
    · dsimp [g, α]; rw [hphi0]; norm_num
  have hβ_upp : IsUpperSol 2 twoStepN twoStepD f F g 0 β := by
    refine isUpperSol_iff.mpr ⟨fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun _ _ _ _ ↦ ?_, by norm_num [β]⟩
    · dsimp [f, β]; rw [hphi2]; norm_num
    · dsimp [F, β]; rw [hphi2]; norm_num
    · dsimp [g, β]; rw [hphi2]; norm_num
  have hf_cont : ∀ m ∈ unionI 2 twoStepN twoStepD,
      ContinuousOn (fun z : ℝ × ℝ ↦ f m z.1 z.2)
        (omegaOne 2 twoStepN twoStepD α β ×ˢ omegaTwo 2 twoStepN twoStepD α β) :=
    fun _ _ ↦ ((continuous_fst.div_const 4).add (phi_continuous.comp continuous_snd)).continuousOn
  have hF_cont : ∀ k ∈ Finset.Icc 1 2, Continuous (F k) := fun _ _ ↦ phi_continuous
  have hg_cont : ∀ m ∈ unionJ 2 twoStepN twoStepD,
      ContinuousOn (fun z : ℝ × ℝ ↦ g m z.1 z.2)
        (lambdaSet 2 twoStepN twoStepD α β ×ˢ gammaSet 2 twoStepN α β) :=
    fun _ _ ↦ ((continuous_snd.div_const 4).add (phi_continuous.comp continuous_fst)).continuousOn
  obtain ⟨hf_mono, hF_mono, hg_mono⟩ := phi_witness_mono_bounds
    (α := α) (β := β) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
  obtain ⟨αSeq, βSeq, A, B, hα0, hβ0, _, _, _, _, hmin, hmax, _⟩ :=
    monotone_iterative isImpulsePartition_twoStep_example hα_sol.isLowerSol hβ_upp
      (fun _ _ ↦ by norm_num [α, β]) hf_cont hf_mono hF_cont hF_mono hg_cont hg_mono
  obtain ⟨A', hmin'⟩ := distinct_witness_shifted_minimal hF_cont hβ_upp
  have h1_grid : 1 ∈ domainGrid twoStepN 2 := mem_domainGrid_iff.mpr ⟨by decide, by decide⟩
  have hA1 : A 1 = 0 :=
    le_antisymm (hmin.2.2 α (lower_mem_solInterval (fun _ _ ↦ by norm_num [α, β])) hα_sol 1 h1_grid)
      (hmin.1 1 h1_grid).1
  have hA'_in : A' ∈ solInterval 2 twoStepN α β := fun m hm ↦ by
    have hge0 : (0 : ℝ) ≤ (if m = 0 then 0 else 1) := by by_cases hm0 : m = 0 <;> simp [hm0]
    exact ⟨hge0.trans (hmin'.1 m hm).1, (hmin'.1 m hm).2⟩
  have hB1 : 1 ≤ B 1 := by
    have h1 := (hmin'.1 1 h1_grid).1
    have h2 := hmax.2.2 A' hA'_in hmin'.2.1 1 h1_grid
    norm_num at h1
    linarith
  exact ⟨αSeq, βSeq, A, B, hα0, hβ0, hmin, hmax, hA1, hB1, by linarith⟩

private lemma quad_diff_lower_bound {a b : ℝ} (ha : -1 ≤ a) (hab : a ≤ b) :
    (3 / 16 : ℝ) * (b - a) ≤ (b / 4 + b ^ 2 / 32) - (a / 4 + a ^ 2 / 32) := by
  have hlin : (b / 4 + b ^ 2 / 32) - (a / 4 + a ^ 2 / 32) - (3 / 16 : ℝ) * (b - a) =
      (b - a) * (a + b + 2) / 32 := by ring
  have hnonneg : 0 ≤ (b - a) * (a + b + 2) / 32 :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hab) (by linarith)) (by norm_num)
  linarith

private lemma zero_of_quad_fixed {x : ℝ} (hb : x ≤ 2) (heq : x = x / 4 + x ^ 2 / 32) : x = 0 := by
  have hfac : x * (24 - x) = 0 := by
    calc
      x * (24 - x) = 32 * (x - (x / 4 + x ^ 2 / 32)) := by ring
      _ = 32 * (x - x) := by rw [← heq]
      _ = 0 := by ring
  rcases mul_eq_zero.mp hfac with rfl | h24
  · rfl
  · linarith

/-- Non-vacuity witness on a genuine nonlinear two-impulse (`p = 2`) equation with unique solution
`u ≡ 0` in `solInterval 2 twoStepN (-1) 2`, exercising conclusion (e) of `monotone_iterative`. -/
theorem monotone_iterative_unique_solution_witness :
    let f : ℕ → ℝ → ℝ → ℝ := fun _ x y ↦ x / 4 + y / 4 + y ^ 2 / 32
    let F : ℕ → ℝ → ℝ := fun _ z ↦ z / 4 + z ^ 2 / 32
    let g : ℕ → ℝ → ℝ → ℝ := fun _ y w ↦ y / 4 + w / 4 + y ^ 2 / 32
    let α : ℕ → ℝ := fun _ ↦ -1
    let β : ℕ → ℝ := fun _ ↦ 2
    ∃ (αSeq βSeq : ℕ → ℕ → ℝ) (A B : ℕ → ℝ),
      αSeq 0 = α ∧ βSeq 0 = β ∧
      IsMinimalSolOn 2 twoStepN twoStepD f F g 0 (solInterval 2 twoStepN α β) A ∧
      IsMaximalSolOn 2 twoStepN twoStepD f F g 0 (solInterval 2 twoStepN α β) B ∧
      (∀ m ∈ domainGrid twoStepN 2, A m = 0 ∧ B m = 0) := by
  let f : ℕ → ℝ → ℝ → ℝ := fun _ x y ↦ x / 4 + y / 4 + y ^ 2 / 32
  let F : ℕ → ℝ → ℝ := fun _ z ↦ z / 4 + z ^ 2 / 32
  let g : ℕ → ℝ → ℝ → ℝ := fun _ y w ↦ y / 4 + w / 4 + y ^ 2 / 32
  let α : ℕ → ℝ := fun _ ↦ -1
  let β : ℕ → ℝ := fun _ ↦ 2
  have hpart := isImpulsePartition_twoStep_example
  have hα_low : IsLowerSol 2 twoStepN twoStepD f F g 0 α := by
    refine isLowerSol_iff.mpr ⟨fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun _ _ _ _ ↦ ?_, by norm_num [α]⟩ <;>
      dsimp [f, F, g, α] <;> norm_num
  have hβ_upp : IsUpperSol 2 twoStepN twoStepD f F g 0 β := by
    refine isUpperSol_iff.mpr ⟨fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun _ _ _ _ ↦ ?_, by norm_num [β]⟩ <;>
      dsimp [f, F, g, β] <;> norm_num
  have hf_cont : ∀ m ∈ unionI 2 twoStepN twoStepD,
      ContinuousOn (fun z : ℝ × ℝ ↦ f m z.1 z.2)
        (omegaOne 2 twoStepN twoStepD α β ×ˢ omegaTwo 2 twoStepN twoStepD α β) :=
    fun _ _ ↦ (((continuous_fst.div_const 4).add (continuous_snd.div_const 4)).add
      ((continuous_snd.pow 2).div_const 32)).continuousOn
  have hF_cont : ∀ k ∈ Finset.Icc 1 2, Continuous (F k) :=
    fun _ _ ↦ (continuous_id.div_const 4).add ((continuous_id.pow 2).div_const 32)
  have hg_cont : ∀ m ∈ unionJ 2 twoStepN twoStepD,
      ContinuousOn (fun z : ℝ × ℝ ↦ g m z.1 z.2)
        (lambdaSet 2 twoStepN twoStepD α β ×ˢ gammaSet 2 twoStepN α β) :=
    fun _ _ ↦ (((continuous_fst.div_const 4).add (continuous_snd.div_const 4)).add
      ((continuous_fst.pow 2).div_const 32)).continuousOn
  have hf_mono : ∃ P K : ℕ → ℝ,
      (∀ m ∈ unionI 2 twoStepN twoStepD, 0 < P m) ∧
      (∀ m ∈ unionI 2 twoStepN twoStepD, K m < 1) ∧
      (∀ m ∈ unionI 2 twoStepN twoStepD,
        ∀ x₁ ∈ omegaOne 2 twoStepN twoStepD α β, ∀ x₂ ∈ omegaOne 2 twoStepN twoStepD α β,
          x₁ ≤ x₂ →
        ∀ x₃ ∈ omegaTwo 2 twoStepN twoStepD α β, ∀ x₄ ∈ omegaTwo 2 twoStepN twoStepD α β,
          x₃ ≤ x₄ →
        f m x₁ x₃ - f m x₂ x₄ ≤ P m * (x₁ - x₂) + K m * (x₃ - x₄)) := by
    refine ⟨fun _ ↦ 1 / 4, fun _ ↦ 3 / 16, fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num, ?_⟩
    intro _ _ x₁ _ x₂ _ _ x₃ hx₃ _ _ hx₃₄
    obtain ⟨_, _, hx₃_lo, _⟩ := mem_omegaTwo_iff.mp hx₃
    have hbd := quad_diff_lower_bound hx₃_lo hx₃₄
    dsimp [f]
    linarith
  have hF_mono : ∃ T : ℕ → ℝ,
      (∀ k ∈ Finset.Icc 1 2, 0 < T k) ∧
      (∀ k ∈ Finset.Icc 1 2,
        ∀ z₁ ∈ upsilonSet 2 twoStepN α β, ∀ z₂ ∈ upsilonSet 2 twoStepN α β, z₁ ≤ z₂ →
        F k z₁ - F k z₂ ≤ T k * (z₁ - z₂)) := by
    refine ⟨fun _ ↦ 3 / 16, fun _ _ ↦ by norm_num, ?_⟩
    intro _ _ z₁ hz₁ _ _ hz₁₂
    obtain ⟨_, _, hz₁_lo, _⟩ := mem_upsilonSet_iff.mp hz₁
    have hbd := quad_diff_lower_bound hz₁_lo hz₁₂
    dsimp [F]
    linarith
  have hg_mono : ∃ M L : ℕ → ℝ,
      (∀ m ∈ unionJ 2 twoStepN twoStepD, M m < 1) ∧
      (∀ m ∈ unionJ 2 twoStepN twoStepD, 0 < L m) ∧
      (∀ m ∈ unionJ 2 twoStepN twoStepD,
        ∀ y₁ ∈ lambdaSet 2 twoStepN twoStepD α β, ∀ y₂ ∈ lambdaSet 2 twoStepN twoStepD α β,
          y₁ ≤ y₂ →
        ∀ y₃ ∈ gammaSet 2 twoStepN α β, ∀ y₄ ∈ gammaSet 2 twoStepN α β, y₃ ≤ y₄ →
        g m y₁ y₃ - g m y₂ y₄ ≤ M m * (y₁ - y₂) + L m * (y₃ - y₄)) := by
    refine ⟨fun _ ↦ 3 / 16, fun _ ↦ 1 / 4, fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num, ?_⟩
    intro _ _ y₁ hy₁ _ _ hy₁₂ y₃ _ y₄ _ _
    obtain ⟨_, _, hy₁_lo, _⟩ := mem_lambdaSet_iff.mp hy₁
    have hbd := quad_diff_lower_bound hy₁_lo hy₁₂
    dsimp [g]
    linarith
  obtain ⟨αSeq, βSeq, A, B, hα0, hβ0, _, _, _, _, hmin, hmax, huniq⟩ :=
    monotone_iterative hpart hα_low hβ_upp (fun _ _ ↦ by norm_num [α, β])
      hf_cont hf_mono hF_cont hF_mono hg_cont hg_mono
  have hzero_int : (fun _ : ℕ ↦ (0 : ℝ)) ∈ solInterval 2 twoStepN α β :=
    fun _ _ ↦ by norm_num [α, β]
  have hzero_sol : IsSol 2 twoStepN twoStepD f F g 0 (fun _ ↦ 0) := by
    refine isSol_iff.mpr ⟨fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun _ _ _ _ ↦ ?_, rfl⟩ <;>
      dsimp [f, F, g] <;> norm_num
  have hzero_uniq : ∀ v ∈ solInterval 2 twoStepN α β, IsSol 2 twoStepN twoStepD f F g 0 v →
      ∀ m ∈ domainGrid twoStepN 2, v m = 0 := by
    intro v hv_int hv_sol m hm
    refine domainGrid_rec (P := fun s ↦ v s = 0) hpart ?_ ?_ ?_ ?_ hm
    · exact hv_sol.init_eq
    · intro r hr ih
      have hvr : v r = 0 := ih r (Nat.lt_succ_self r) (mem_domainGrid_of_mem_unionI hpart hr)
      have hstep := hv_sol.step_eq hr
      dsimp [f] at hstep
      rw [hvr] at hstep
      have hb : v (r + 1) ≤ 2 := (hv_int (r + 1) (succ_mem_domainGrid_of_mem_unionI hpart hr)).2
      exact zero_of_quad_fixed hb (by linarith)
    · intro k hk ih
      have hpred : v (twoStepN k - 1) = 0 :=
        ih (twoStepN k - 1) (pred_n_lt_n hpart hk) (pred_n_mem_domainGrid_of_mem_Icc hpart hk)
      have himp := hv_sol.impulse_eq hk
      dsimp [F] at himp
      rw [hpred] at himp
      linarith
    · intro k hk s hs ih
      have hnk : v (twoStepN k) = 0 :=
        ih (twoStepN k) (n_lt_of_mem_intervalJ hs) (n_mem_domainGrid_of_mem_Icc hpart hk)
      have hact := hv_sol.active_eq hk hs
      dsimp [g] at hact
      rw [hnk] at hact
      have hb : v s ≤ 2 := (hv_int s (mem_domainGrid_of_mem_intervalJ hpart hs)).2
      exact zero_of_quad_fixed hb (by linarith)
  exact ⟨αSeq, βSeq, A, B, hα0, hβ0, hmin, hmax, huniq _ hzero_int hzero_sol hzero_uniq⟩

end Papers.arxiv_1702_02770
end
