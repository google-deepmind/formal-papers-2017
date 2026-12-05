module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Pedregosa, Rémi Leblond, Simon
   Lacoste-Julien, "Breaking the Nonsmooth Barrier: A Scalable Parallel Method for Composite
   Optimization", arXiv:1707.06468v3, https://arxiv.org/abs/1707.06468v3. Original paper copyright
   (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1707_06468.AsyncBounds

import Mathlib.Probability.Independence.Basic

/-!
# Formalization-Note Counterexamples for Sparse Proximal SAGA and ProxASAGA

Standard-Lean-axiom (`propext`, `Classical.choice`, `Quot.sound`) counterexamples showing that
the unamended statements in Appendix B and Appendix C.2 of `arXiv:1707.06468v3` fail (`LHS > RHS`)
while all standing `(OPT)` and `AsyncSchedule` hypotheses hold jointly on `EuclideanSpace ℝ`:

* Appendix B Lemma 8 (Eq. (29)):
  `erratum_lemma_variance_without_support` (`2 > 4 / 3`).
* Appendix B Lemma 9 (Eq. (35)):
  `erratum_lyapunov_neg_c` (`-1 > -6`, `-1 > -18`),
  `erratum_lyapunov_without_support` (`2 > 4 / 3`),
  `erratum_lyapunov_grad_x_typo` (`9 / 16 > -1 / 4`).
* Appendix C.2 Eq. (56):
  `erratum_eq_1080_lower_limit_one` (`1 > 0`).
-/

public section
noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_1707_06468

section SharedFixtures

private def vec1 (a : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ a)
private lemma vec1_apply (a : ℝ) (b : Fin 1) : vec1 a b = a := rfl
private lemma norm_vec1_sq (a : ℝ) : ‖vec1 a‖ ^ 2 = a ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [vec1_apply]
private def indiscreteOne : Finpartition (Finset.univ : Finset (Fin 1)) :=
  Finpartition.indiscrete (by simp)
private def zeroBlockFun : ∀ B : Finset (Fin 1), EuclideanSpace ℝ B → EReal := fun _ _ ↦ 0
private lemma zeroBlockFun_isProper :
    ∀ B ∈ indiscreteOne.parts, TauCeti.IsProper (zeroBlockFun B) := fun _ _ ↦
  TauCeti.isProper_iff.2 ⟨fun _ ↦ EReal.zero_ne_bot, ⟨0, EReal.zero_ne_top⟩⟩
private lemma zeroBlockFun_lsc :
    ∀ B ∈ indiscreteOne.parts, LowerSemicontinuous (zeroBlockFun B) :=
  fun _ _ ↦ lowerSemicontinuous_const
private lemma zeroBlockFun_convex : ∀ B ∈ indiscreteOne.parts,
    Convex ℝ {q : EuclideanSpace ℝ B × ℝ | zeroBlockFun B q.1 ≤ q.2} := fun B _ ↦ by
  rw [show {q : EuclideanSpace ℝ B × ℝ | zeroBlockFun B q.1 ≤ q.2} =
    {q : EuclideanSpace ℝ B × ℝ | (0 : ℝ) ≤ q.2} from Set.ext fun _ ↦ by simp [zeroBlockFun]]
  exact fun _ hp _ hq _ _ ha hb _ ↦ add_nonneg (mul_nonneg ha hp) (mul_nonneg hb hq)
private lemma blockSepFun_zeroBlockFun (x : EuclideanSpace ℝ (Fin 1)) :
    blockSepFun indiscreteOne zeroBlockFun x = 0 := by rw [blockSepFun_def]; simp [zeroBlockFun]
private lemma proximalMap_reweightedReg_zeroBlockFun {n : ℕ}
    (g : Fin n → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
    {γ : ℝ≥0} (hγ : 0 < γ) (i : Fin n) (z : EuclideanSpace ℝ (Fin 1)) :
    TauCeti.proximalMap (reweightedReg indiscreteOne g zeroBlockFun i) γ z = z := by
  have hp := isProper_reweightedReg indiscreteOne g zeroBlockFun_isProper i
  have hl := lowerSemicontinuous_reweightedReg indiscreteOne g zeroBlockFun_isProper
    zeroBlockFun_lsc i
  have hc := convex_epigraph_reweightedReg indiscreteOne g zeroBlockFun_isProper
    zeroBlockFun_convex i
  have h0 (x) : reweightedReg indiscreteOne g zeroBlockFun i x = 0 := by
    rw [reweightedReg_apply, blockSepFun_def]; simp [reweightedBlockFun_apply, zeroBlockFun]
  symm; rw [lemma_charac_prox hp hl hc hγ z z, sub_self, smul_zero,
    TauCeti.mem_subdifferential_iff]
  exact ⟨hp.ne_bot z, by simp [h0], fun _ ↦ by simp [h0]⟩
private lemma hasLipschitzGrad_zero_const {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L : ℝ} (hL : 0 ≤ L) :
    TauCeti.HasLipschitzGrad L (fun _ : E ↦ (0 : ℝ)) (fun _ : E ↦ (0 : E)) :=
  (TauCeti.hasLipschitzGrad_iff.2 ⟨le_rfl, fun x ↦ by
    simpa using (hasFDerivAt_const (0 : ℝ) x), fun _ _ ↦ by simp⟩).mono hL
private lemma convexOn_half_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ConvexOn ℝ Set.univ (fun x : E ↦ ‖x‖ ^ 2 / 2) := by
  have hsc : StrongConvexOn Set.univ (1 : ℝ) (fun x : E ↦ ‖x‖ ^ 2 / 2) := by
    rw [strongConvexOn_iff_convex, show (fun x : E ↦ ‖x‖ ^ 2 / 2 - 1 / 2 * ‖x‖ ^ 2) =
      fun _ ↦ (0 : ℝ) from funext fun x ↦ by ring]; exact convexOn_const 0 convex_univ
  exact strongConvexOn_zero.1 (hsc.mono (by norm_num))
private lemma strongConvexOn_of_finiteSumObj_eq {n : ℕ} {μ : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hf : ∀ x, TauCeti.finiteSumObj f x = μ / 2 * ‖x‖ ^ 2) :
    StrongConvexOn Set.univ μ (TauCeti.finiteSumObj f) := by
  rw [strongConvexOn_iff_convex, show (fun x : EuclideanSpace ℝ (Fin 1) ↦
    TauCeti.finiteSumObj f x - μ / 2 * ‖x‖ ^ 2) = fun _ ↦ (0 : ℝ) from
    funext fun x ↦ by rw [hf]; ring]; exact convexOn_const 0 convex_univ
private lemma optMinimizer_eq_zero_of_quad {n : ℕ} {c : ℝ} (hc : 0 < c)
    {f : Fin n → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hf : ∀ x, TauCeti.finiteSumObj f x = c * ‖x‖ ^ 2) :
    optMinimizer f (blockSepFun indiscreteOne zeroBlockFun) = 0 := by
  have hc0 (x) : TauCeti.compositeObj (TauCeti.finiteSumObj f)
      (blockSepFun indiscreteOne zeroBlockFun) x = c * ‖x‖ ^ 2 := by
    simp [TauCeti.compositeObj_def, blockSepFun_zeroBlockFun, hf]
  have h0 := (isMinOn_iff.1 (optMinimizer_spec (f := f)
    (h := blockSepFun indiscreteOne zeroBlockFun) ⟨0, by simp [blockSepFun_zeroBlockFun],
      isMinOn_iff.2 fun z _ ↦ by
        rw [hc0, hc0, norm_zero, zero_pow two_ne_zero, mul_zero]; positivity⟩).2) 0
    (by simp [blockSepFun_zeroBlockFun])
  rw [hc0, hc0, norm_zero, zero_pow two_ne_zero, mul_zero] at h0
  exact norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm (by nlinarith) (sq_nonneg _)))

end SharedFixtures

section ModelA

private def fModelA (i : Fin 3) : EuclideanSpace ℝ (Fin 1) → ℝ :=
  if i = 2 then fun x ↦ ‖x‖ ^ 2 / 2 else 0
private def gModelA (i : Fin 3) : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
  if i = 2 then id else 0
private lemma fModelA_convex : ∀ i : Fin 3, ConvexOn ℝ Set.univ (fModelA i) := fun i ↦ by
  by_cases hi : i = 2 <;> simp only [fModelA, hi, ↓reduceIte]
  exacts [convexOn_half_norm_sq, convexOn_const 0 convex_univ]
private lemma fModelA_smooth : ∀ i : Fin 3, TauCeti.HasLipschitzGrad 1 (fModelA i) (gModelA i) :=
  fun i ↦ by
    by_cases hi : i = 2 <;> simp only [fModelA, gModelA, hi, ↓reduceIte]
    exacts [TauCeti.hasLipschitzGrad_half_norm_sq, hasLipschitzGrad_zero_const zero_le_one]
private lemma finiteSumObj_fModelA (x : EuclideanSpace ℝ (Fin 1)) :
    TauCeti.finiteSumObj fModelA x = (1 / 3 : ℝ) / 2 * ‖x‖ ^ 2 := by
  rw [TauCeti.finiteSumObj_def, Fin.sum_univ_three]; simp [fModelA]; ring
private lemma extSupport_gModelA (i : Fin 3) :
    extSupport indiscreteOne gModelA i = if i = 2 then {Finset.univ} else ∅ := by
  by_cases hi : i = 2
  · simp only [hi, ↓reduceIte]; ext B; simp only [mem_extSupport_iff, indiscreteOne,
      Finpartition.indiscrete_parts, Finset.mem_singleton]
    refine ⟨fun h ↦ h.1, ?_⟩
    rintro rfl; exact ⟨rfl, 0, Finset.mem_univ _, vec1 1, by simp [gModelA, vec1_apply]⟩
  · simp only [hi, ↓reduceIte]; ext B; simp [mem_extSupport_iff, gModelA, hi]
private lemma blockCount_gModelA : blockCount indiscreteOne gModelA Finset.univ = 1 := by
  rw [blockCount_def, show (Finset.univ.filter fun i : Fin 3 ↦ Finset.univ ∈
    extSupport indiscreteOne gModelA i) = ({2} : Finset (Fin 3)) from Finset.ext fun i ↦ by
      by_cases hi : i = 2 <;> simp [extSupport_gModelA, hi], Finset.card_singleton]
private lemma hcnt_gModelA :
    ∀ B ∈ indiscreteOne.parts, 0 < blockCount indiscreteOne gModelA B := by
  intro B hB; simp only [indiscreteOne, Finpartition.indiscrete_parts, Finset.mem_singleton] at hB
  subst hB; rw [blockCount_gModelA]; exact one_pos
private lemma reweightedBlockMap_gModelA (i : Fin 3) (y : EuclideanSpace ℝ (Fin 1)) :
    reweightedBlockMap indiscreteOne gModelA i y = if i = 2 then (3 : ℝ) • y else 0 := by
  rw [reweightedBlockMap_apply, extSupport_gModelA]; by_cases hi : i = 2
  · simp only [hi, ↓reduceIte, Finset.sum_singleton]
    rw [show blockWeight indiscreteOne gModelA Finset.univ = 3 by
      rw [blockWeight_def, blockCount_gModelA]; norm_num]
    ext b; simp [Fin.eq_zero b]
  · simp [hi]
private def alphaModelA : Fin 3 → EuclideanSpace ℝ (Fin 1)
  | ⟨0, _⟩ => vec1 1 | ⟨1, _⟩ => vec1 1 | ⟨2, _⟩ => 0
private lemma alphaModelA_eq :
    alphaModelA 0 = vec1 1 ∧ alphaModelA 1 = vec1 1 ∧ alphaModelA 2 = 0 := ⟨rfl, rfl, rfl⟩
private lemma estModelA_eval :
    sparseGradEst indiscreteOne gModelA 0 0 alphaModelA = -vec1 1 ∧
    sparseGradEst indiscreteOne gModelA 1 0 alphaModelA = -vec1 1 ∧
    sparseGradEst indiscreteOne gModelA 2 0 alphaModelA = vec1 2 := by
  have havg : (((3 : ℕ) : ℝ)⁻¹ • ∑ j : Fin 3, alphaModelA j) = vec1 (2 / 3) := by
    rw [Fin.sum_univ_three]; ext b; simp [alphaModelA_eq, vec1_apply]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [sparseGradEst_apply, reweightedBlockMap_gModelA]; simp [gModelA, alphaModelA_eq]
  · rw [sparseGradEst_apply, reweightedBlockMap_gModelA]; simp [gModelA, alphaModelA_eq]
  · rw [sparseGradEst_apply, reweightedBlockMap_gModelA, havg]
    simp only [↓reduceIte, gModelA, alphaModelA_eq, sub_zero]; ext b; simp [vec1_apply]; ring

end ModelA

/-- Counterexample showing that omitting the memory-support condition
`∀ i, blockProj (extSupport P g i) (α i) = α i` violates the variance inequality even when all
standing `(OPT)` hypotheses (`hf_conv`, `hsmooth`, `hstrong` with `0 < μ`, `hprop`, `hlsc`,
`hconv`, `hcnt`, `xStar = optMinimizer f (blockSepFun P hBlock)`) hold jointly. -/
theorem erratum_lemma_variance_without_support :
    ∃ (n p : ℕ) (P : Finpartition (Finset.univ : Finset (Fin p))) (L μ : ℝ)
      (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
      (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
      (hBlock : ∀ B : Finset (Fin p), EuclideanSpace ℝ B → EReal)
      (x : EuclideanSpace ℝ (Fin p)) (α : Fin n → EuclideanSpace ℝ (Fin p)),
      0 < n ∧ 0 < p ∧ 0 < μ ∧ (∀ B ∈ P.parts, 0 < blockCount P g B) ∧
      (∀ i : Fin n, ConvexOn ℝ Set.univ (f i)) ∧
      (∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i)) ∧
      StrongConvexOn Set.univ μ (TauCeti.finiteSumObj f) ∧
      (∀ B ∈ P.parts, TauCeti.IsProper (hBlock B)) ∧
      (∀ B ∈ P.parts, LowerSemicontinuous (hBlock B)) ∧
      (∀ B ∈ P.parts, Convex ℝ {q : EuclideanSpace ℝ B × ℝ | hBlock B q.1 ≤ q.2}) ∧
      let xStar := optMinimizer f (blockSepFun P hBlock)
      4 * L * bregmanDivergence (TauCeti.finiteSumObj f) x xStar +
        2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖α i - g i xStar‖ ^ 2) <
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖sparseGradEst P g i x α -
        reweightedBlockMap P g i (TauCeti.finiteSumGrad g xStar)‖ ^ 2 := by
  refine ⟨3, 1, indiscreteOne, 1, 1 / 3, fModelA, gModelA, zeroBlockFun, 0, alphaModelA,
    by norm_num, one_pos, by norm_num, hcnt_gModelA, fModelA_convex, fModelA_smooth,
    strongConvexOn_of_finiteSumObj_eq finiteSumObj_fModelA, zeroBlockFun_isProper,
    zeroBlockFun_lsc, zeroBlockFun_convex, ?_⟩
  dsimp only; simp only [Nat.cast_ofNat]
  rw [optMinimizer_eq_zero_of_quad (by norm_num) finiteSumObj_fModelA, bregmanDivergence_self,
    show TauCeti.finiteSumGrad gModelA 0 = 0 by
      rw [TauCeti.finiteSumGrad_def, Fin.sum_univ_three]; simp [gModelA],
    Fin.sum_univ_three, Fin.sum_univ_three]
  simp [gModelA, alphaModelA_eq, estModelA_eval, norm_vec1_sq]; norm_num

section ModelQuad

private def fQuad (n : ℕ) (_ : Fin n) (x : EuclideanSpace ℝ (Fin 1)) : ℝ := ‖x‖ ^ 2 / 2
private def gQuad (n : ℕ) (_ : Fin n) : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
private lemma finiteSumObj_fQuad {n : ℕ} (hn : 0 < n) (x : EuclideanSpace ℝ (Fin 1)) :
    TauCeti.finiteSumObj (fQuad n) x = (1 : ℝ) / 2 * ‖x‖ ^ 2 := by
  rw [TauCeti.finiteSumObj_def]; simp only [fQuad]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [(Nat.cast_pos.2 hn).ne']
private lemma extSupport_gQuad {n : ℕ} (i : Fin n) :
    extSupport indiscreteOne (gQuad n) i = {Finset.univ} := by
  ext B; simp only [mem_extSupport_iff, indiscreteOne, Finpartition.indiscrete_parts,
    Finset.mem_singleton]
  exact ⟨fun h ↦ h.1, by
    rintro rfl; exact ⟨rfl, 0, Finset.mem_univ _, vec1 1, by simp [gQuad, vec1_apply]⟩⟩
private lemma blockCount_gQuad (n : ℕ) : blockCount indiscreteOne (gQuad n) Finset.univ = n := by
  rw [blockCount_def, show (Finset.univ.filter fun i : Fin n ↦ Finset.univ ∈
    extSupport indiscreteOne (gQuad n) i) = Finset.univ from
      Finset.ext fun _ ↦ by simp [extSupport_gQuad], Finset.card_fin]
private lemma hcnt_gQuad {n : ℕ} (hn : 0 < n) :
    ∀ B ∈ indiscreteOne.parts, 0 < blockCount indiscreteOne (gQuad n) B := by
  intro B hB; simp only [indiscreteOne, Finpartition.indiscrete_parts, Finset.mem_singleton] at hB
  subst hB; rwa [blockCount_gQuad]
private lemma reweightedBlockMap_gQuad {n : ℕ} (hn : 0 < n) (i : Fin n)
    (y : EuclideanSpace ℝ (Fin 1)) : reweightedBlockMap indiscreteOne (gQuad n) i y = y := by
  rw [reweightedBlockMap_apply, extSupport_gQuad, Finset.sum_singleton,
    show blockWeight indiscreteOne (gQuad n) Finset.univ = 1 by
      rw [blockWeight_def, blockCount_gQuad, div_self (Nat.cast_pos.2 hn).ne']]
  ext b; simp [Fin.eq_zero b]

end ModelQuad

/-- Counterexample showing that omitting `0 ≤ c` violates the Lyapunov inequality even when all
standing `(OPT)` hypotheses and the memory-support condition `hα` hold jointly, both with the
optimal gradient `g i xStar` (`-1 > -6`) and with `g i x` (`-1 > -18`). -/
theorem erratum_lyapunov_neg_c :
    ∃ (n p : ℕ) (P : Finpartition (Finset.univ : Finset (Fin p))) (L μ c : ℝ) (γ : ℝ≥0)
      (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
      (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
      (hBlock : ∀ B : Finset (Fin p), EuclideanSpace ℝ B → EReal)
      (x : EuclideanSpace ℝ (Fin p)) (α : Fin n → EuclideanSpace ℝ (Fin p)),
      0 < n ∧ 0 < p ∧ 0 < μ ∧ 0 < γ ∧ (∀ B ∈ P.parts, 0 < blockCount P g B) ∧
      (∀ i : Fin n, ConvexOn ℝ Set.univ (f i)) ∧
      (∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i)) ∧
      StrongConvexOn Set.univ μ (TauCeti.finiteSumObj f) ∧
      (∀ B ∈ P.parts, TauCeti.IsProper (hBlock B)) ∧
      (∀ B ∈ P.parts, LowerSemicontinuous (hBlock B)) ∧
      (∀ B ∈ P.parts, Convex ℝ {q : EuclideanSpace ℝ B × ℝ | hBlock B q.1 ≤ q.2}) ∧
      (∀ i : Fin n, blockProj (extSupport P g i) (α i) = α i) ∧
      let xStar := optMinimizer f (blockSepFun P hBlock)
      let lhs := ((n : ℝ)⁻¹ * ∑ i : Fin n, spsLyapunov c g xStar
        (spsStep P g hBlock γ i (x, α)).1 (spsStep P g hBlock γ i (x, α)).2) -
        spsLyapunov c g xStar x α
      let rhsStar := -(γ : ℝ) * μ * ‖x - xStar‖ ^ 2 +
        (4 * L * (γ : ℝ) ^ 2 - 2 * (γ : ℝ) + 2 * L * (c / (n : ℝ))) *
          bregmanDivergence (TauCeti.finiteSumObj f) x xStar +
        (2 * (γ : ℝ) ^ 2 - c / (n : ℝ)) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖α i - g i xStar‖ ^ 2)
      let rhsLit := -(γ : ℝ) * μ * ‖x - xStar‖ ^ 2 +
        (4 * L * (γ : ℝ) ^ 2 - 2 * (γ : ℝ) + 2 * L * (c / (n : ℝ))) *
          bregmanDivergence (TauCeti.finiteSumObj f) x xStar +
        (2 * (γ : ℝ) ^ 2 - c / (n : ℝ)) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖α i - g i x‖ ^ 2)
      rhsStar < lhs ∧ rhsLit < lhs := by
  let x₁ : EuclideanSpace ℝ (Fin 1) := vec1 1
  let α₁ : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ vec1 1
  have hα : ∀ i : Fin 2, blockProj (extSupport indiscreteOne (gQuad 2) i) (α₁ i) = α₁ i := by
    intro i; rw [extSupport_gQuad, ← Finpartition.indiscrete_parts (by simp)]
    exact blockProj_parts indiscreteOne (α₁ i)
  refine ⟨2, 1, indiscreteOne, 2, 1, -20, 1, fQuad 2, gQuad 2, zeroBlockFun, x₁, α₁,
    by norm_num, one_pos, one_pos, one_pos, hcnt_gQuad (by norm_num),
    fun _ ↦ convexOn_half_norm_sq, fun _ ↦ TauCeti.hasLipschitzGrad_half_norm_sq.mono
      (by norm_num), strongConvexOn_of_finiteSumObj_eq (finiteSumObj_fQuad (by norm_num)),
    zeroBlockFun_isProper, zeroBlockFun_lsc, zeroBlockFun_convex, hα, ?_⟩
  dsimp only; simp only [NNReal.coe_one, Nat.cast_ofNat]
  rw [optMinimizer_eq_zero_of_quad (by norm_num) (finiteSumObj_fQuad (by norm_num))]
  have hstep (i : Fin 2) :
      spsStep indiscreteOne (gQuad 2) zeroBlockFun 1 i (x₁, α₁) = (0, α₁) := by
    ext1
    · rw [spsStep_fst, proximalMap_reweightedReg_zeroBlockFun (gQuad 2) one_pos,
        sparseGradEst_apply, reweightedBlockMap_gQuad (by norm_num), Fin.sum_univ_two]
      ext b; simp [x₁, α₁, gQuad, vec1_apply]; ring
    · rw [spsStep_snd]; ext j b; by_cases hj : j = i <;> simp [hj, x₁, α₁, gQuad]
  have hbreg : bregmanDivergence (TauCeti.finiteSumObj (fQuad 2)) x₁ 0 = 1 / 2 := by
    have h0 : HasFDerivAt (TauCeti.finiteSumObj (fQuad 2))
        (innerSL ℝ (0 : EuclideanSpace ℝ (Fin 1))) 0 :=
      (TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt 0).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by rw [finiteSumObj_fQuad (by norm_num)]; ring)
    rw [h0.bregmanDivergence_eq x₁, innerSL_apply_apply, inner_zero_left, sub_zero,
      finiteSumObj_fQuad (by norm_num), finiteSumObj_fQuad (by norm_num), norm_zero]
    simp [x₁, norm_vec1_sq]
  simp only [hstep, spsLyapunov_apply, hbreg, Fin.sum_univ_two]
  simp [x₁, α₁, gQuad, norm_vec1_sq]; norm_num

/-- Counterexample showing that omitting the memory-support condition
`∀ i, blockProj (extSupport P g i) (α i) = α i` violates the Lyapunov inequality even when `0 ≤ c`
and all standing `(OPT)` hypotheses hold jointly. -/
theorem erratum_lyapunov_without_support :
    ∃ (n p : ℕ) (P : Finpartition (Finset.univ : Finset (Fin p))) (L μ c : ℝ) (γ : ℝ≥0)
      (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
      (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
      (hBlock : ∀ B : Finset (Fin p), EuclideanSpace ℝ B → EReal)
      (x : EuclideanSpace ℝ (Fin p)) (α : Fin n → EuclideanSpace ℝ (Fin p)),
      0 < n ∧ 0 < p ∧ 0 < μ ∧ 0 ≤ c ∧ 0 < γ ∧ (∀ B ∈ P.parts, 0 < blockCount P g B) ∧
      (∀ i : Fin n, ConvexOn ℝ Set.univ (f i)) ∧
      (∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i)) ∧
      StrongConvexOn Set.univ μ (TauCeti.finiteSumObj f) ∧
      (∀ B ∈ P.parts, TauCeti.IsProper (hBlock B)) ∧
      (∀ B ∈ P.parts, LowerSemicontinuous (hBlock B)) ∧
      (∀ B ∈ P.parts, Convex ℝ {q : EuclideanSpace ℝ B × ℝ | hBlock B q.1 ≤ q.2}) ∧
      let xStar := optMinimizer f (blockSepFun P hBlock)
      let lhs := ((n : ℝ)⁻¹ * ∑ i : Fin n, spsLyapunov c g xStar
        (spsStep P g hBlock γ i (x, α)).1 (spsStep P g hBlock γ i (x, α)).2) -
        spsLyapunov c g xStar x α
      let rhs := -(γ : ℝ) * μ * ‖x - xStar‖ ^ 2 +
        (4 * L * (γ : ℝ) ^ 2 - 2 * (γ : ℝ) + 2 * L * (c / (n : ℝ))) *
          bregmanDivergence (TauCeti.finiteSumObj f) x xStar +
        (2 * (γ : ℝ) ^ 2 - c / (n : ℝ)) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖α i - g i xStar‖ ^ 2)
      rhs < lhs := by
  refine ⟨3, 1, indiscreteOne, 1, 1 / 3, 0, 1, fModelA, gModelA, zeroBlockFun, 0, alphaModelA,
    by norm_num, one_pos, by norm_num, le_rfl, one_pos, hcnt_gModelA, fModelA_convex,
    fModelA_smooth, strongConvexOn_of_finiteSumObj_eq finiteSumObj_fModelA,
    zeroBlockFun_isProper, zeroBlockFun_lsc, zeroBlockFun_convex, ?_⟩
  dsimp only; simp only [NNReal.coe_one, Nat.cast_ofNat]
  have hstep_fst (i : Fin 3) :
      (spsStep indiscreteOne gModelA zeroBlockFun 1 i (0, alphaModelA)).1 =
        -(sparseGradEst indiscreteOne gModelA i 0 alphaModelA) := by
    rw [spsStep_fst, proximalMap_reweightedReg_zeroBlockFun gModelA one_pos,
      NNReal.coe_one, one_smul, zero_sub]
  rw [optMinimizer_eq_zero_of_quad (by norm_num) finiteSumObj_fModelA, bregmanDivergence_self]
  simp only [spsLyapunov_apply, zero_div, zero_mul, add_zero, sub_zero, hstep_fst, norm_neg,
    Fin.sum_univ_three]
  simp [estModelA_eval, gModelA, alphaModelA_eq, norm_vec1_sq]; norm_num

/-- Counterexample showing that even when `0 ≤ c`, memory support `hα` holds, and all standing
`(OPT)` hypotheses hold jointly, the printed literal final term `‖α i - g i x‖ ^ 2` of Lemma 9
fails (`-1 / 4 < 9 / 16`) on `n = 1, p = 1, L = 1, μ = 1, c = 1, γ = 1/4, x = 1, α₀ = 0`. -/
theorem erratum_lyapunov_grad_x_typo :
    ∃ (n p : ℕ) (P : Finpartition (Finset.univ : Finset (Fin p))) (L μ c : ℝ) (γ : ℝ≥0)
      (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
      (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
      (hBlock : ∀ B : Finset (Fin p), EuclideanSpace ℝ B → EReal)
      (x : EuclideanSpace ℝ (Fin p)) (α : Fin n → EuclideanSpace ℝ (Fin p)),
      0 < n ∧ 0 < p ∧ 0 < μ ∧ 0 ≤ c ∧ 0 < γ ∧ (∀ B ∈ P.parts, 0 < blockCount P g B) ∧
      (∀ i : Fin n, ConvexOn ℝ Set.univ (f i)) ∧
      (∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i)) ∧
      StrongConvexOn Set.univ μ (TauCeti.finiteSumObj f) ∧
      (∀ B ∈ P.parts, TauCeti.IsProper (hBlock B)) ∧
      (∀ B ∈ P.parts, LowerSemicontinuous (hBlock B)) ∧
      (∀ B ∈ P.parts, Convex ℝ {q : EuclideanSpace ℝ B × ℝ | hBlock B q.1 ≤ q.2}) ∧
      (∀ i : Fin n, blockProj (extSupport P g i) (α i) = α i) ∧
      let xStar := optMinimizer f (blockSepFun P hBlock)
      let lhs := ((n : ℝ)⁻¹ * ∑ i : Fin n, spsLyapunov c g xStar
        (spsStep P g hBlock γ i (x, α)).1 (spsStep P g hBlock γ i (x, α)).2) -
        spsLyapunov c g xStar x α
      let rhsLit := -(γ : ℝ) * μ * ‖x - xStar‖ ^ 2 +
        (4 * L * (γ : ℝ) ^ 2 - 2 * (γ : ℝ) + 2 * L * (c / (n : ℝ))) *
          bregmanDivergence (TauCeti.finiteSumObj f) x xStar +
        (2 * (γ : ℝ) ^ 2 - c / (n : ℝ)) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖α i - g i x‖ ^ 2)
      rhsLit < lhs := by
  let x₁ : EuclideanSpace ℝ (Fin 1) := vec1 1
  let γ₄ : ℝ≥0 := ⟨1 / 4, by norm_num⟩
  have hγ_val : (γ₄ : ℝ) = 1 / 4 := rfl
  have hγ₄ : 0 < γ₄ := NNReal.coe_pos.1 (by rw [hγ_val]; norm_num)
  have hα : ∀ i : Fin 1, blockProj (extSupport indiscreteOne (gQuad 1) i)
      ((0 : Fin 1 → EuclideanSpace ℝ (Fin 1)) i) = 0 := fun _ ↦ by
    ext b; simp [blockProj_apply]
  refine ⟨1, 1, indiscreteOne, 1, 1, 1, γ₄, fQuad 1, gQuad 1, zeroBlockFun, x₁, 0,
    one_pos, one_pos, one_pos, zero_le_one, hγ₄, hcnt_gQuad one_pos,
    fun _ ↦ convexOn_half_norm_sq, fun _ ↦ TauCeti.hasLipschitzGrad_half_norm_sq,
    strongConvexOn_of_finiteSumObj_eq (finiteSumObj_fQuad one_pos),
    zeroBlockFun_isProper, zeroBlockFun_lsc, zeroBlockFun_convex, hα, ?_⟩
  dsimp only; simp only [Nat.cast_one]
  rw [optMinimizer_eq_zero_of_quad (by norm_num : (0 : ℝ) < 1 / 2) (finiteSumObj_fQuad one_pos)]
  have hstep : spsStep indiscreteOne (gQuad 1) zeroBlockFun γ₄ 0 (x₁, 0) =
      (vec1 (3 / 4), fun _ ↦ x₁) := by
    ext1
    · rw [spsStep_fst, proximalMap_reweightedReg_zeroBlockFun (gQuad 1) hγ₄,
        sparseGradEst_apply, reweightedBlockMap_gQuad one_pos]
      ext b; simp [hγ_val, x₁, gQuad, vec1_apply]; ring
    · rw [spsStep_snd]; ext j b; rw [Fin.eq_zero j, Function.update_self]; rfl
  have hbreg : bregmanDivergence (TauCeti.finiteSumObj (fQuad 1)) x₁ 0 = 1 / 2 := by
    have h0 : HasFDerivAt (TauCeti.finiteSumObj (fQuad 1))
        (innerSL ℝ (0 : EuclideanSpace ℝ (Fin 1))) 0 :=
      (TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt 0).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by rw [finiteSumObj_fQuad one_pos]; ring)
    rw [h0.bregmanDivergence_eq x₁, innerSL_apply_apply, inner_zero_left, sub_zero,
      finiteSumObj_fQuad one_pos, finiteSumObj_fQuad one_pos, norm_zero]
    simp [x₁, norm_vec1_sq]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hstep,
    spsLyapunov_apply, hbreg, hγ_val]
  simp [x₁, gQuad, norm_vec1_sq]; norm_num

section SyncOne

private lemma set_fin1_cases (s : Set (Fin 1)) : s = ∅ ∨ s = Set.univ := by
  by_cases h : (0 : Fin 1) ∈ s
  · exact Or.inr (Set.eq_univ_iff_forall.2 fun x ↦ Subsingleton.elim x 0 ▸ h)
  · exact Or.inl (Set.eq_empty_iff_forall_notMem.2 fun x hx ↦ h (Subsingleton.elim x 0 ▸ hx))

private def syncOneSchedule : AsyncSchedule (ℕ → Fin 1) (spsMeasure 1) 1 1 0 where
  ℱ := ⟨fun _ ↦ ⊥, fun _ _ _ ↦ bot_le, fun _ ↦ bot_le⟩
  idx t ω := ω t
  xWritten _ t u _ := decide (u < t)
  alphaSrc _ t _ _ := if 0 < t then some (t - 1) else none
  idx_measurable t := measurable_pi_apply t
  idx_adapted_succ t := by
    rw [show (fun ω : ℕ → Fin 1 ↦ ω t) = fun _ ↦ (0 : Fin 1) from
      funext fun _ ↦ Subsingleton.elim _ _]; exact measurable_const
  idx_iIndepFun := by
    have := isProbabilityMeasure_spsMeasure one_pos
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets _
    by_cases h0 : ∃ i ∈ S, sets i = ∅
    · obtain ⟨i, hiS, hi0⟩ := h0
      rw [show (⋂ j ∈ S, (fun ω : ℕ → Fin 1 ↦ ω j) ⁻¹' sets j) = ∅ from
        Set.eq_empty_iff_forall_notMem.2 fun ω hω ↦ Set.notMem_empty (ω i)
          (hi0 ▸ Set.mem_preimage.1 (Set.mem_iInter₂.1 hω i hiS)), measure_empty]
      exact (Finset.prod_eq_zero hiS (by simp [hi0])).symm
    · push Not at h0
      have hall : ∀ i ∈ S, sets i = Set.univ := fun i hi ↦
        (set_fin1_cases (sets i)).resolve_left (h0 i hi).ne_empty
      rw [show (⋂ j ∈ S, (fun ω : ℕ → Fin 1 ↦ ω j) ⁻¹' sets j) = Set.univ from
        Set.eq_univ_iff_forall.2 fun _ ↦ Set.mem_iInter₂.2 fun j hj ↦ by simp [hall j hj],
        measure_univ]
      exact (Finset.prod_eq_one fun j hj ↦ by simp [hall j hj]).symm
  idx_law t := by
    have := isProbabilityMeasure_spsMeasure one_pos
    ext s _; rcases set_fin1_cases s with rfl | rfl
    · simp
    · rw [Measure.map_apply (measurable_pi_apply t) MeasurableSet.univ, Set.preimage_univ,
        measure_univ, uniformOn_self Set.finite_univ Set.univ_nonempty]
  idx_tail_indep _ := by
    have := isProbabilityMeasure_spsMeasure one_pos; exact ProbabilityTheory.indep_bot_right _
  xWritten_measurable _ _ _ := measurable_const
  alphaSrc_measurable _ _ _ := measurable_const
  xWritten_of_le _ _ _ _ htu := decide_eq_true (by omega)
  alphaSrc_lt _ t _ _ _ h := by split_ifs at h with ht; cases h; omega
  alphaSrc_eq_some_spec _ t _ _ _ h := by
    split_ifs at h with ht; cases h; exact ⟨Subsingleton.elim _ _, fun v _ _ ↦ by omega⟩
  alphaSrc_eq_none_spec _ t _ _ h v _ := by by_cases ht : 0 < t <;> [simp [ht] at h; omega]

end SyncOne

/-- Counterexample showing that starting the stale-memory sum at `u = 1` (`Finset.Ico 1 t`)
instead of `u = 0` (`Finset.range t`) fails at `t = 1` (`1 > 0`), while all standing `(OPT)`,
`AsyncSchedule`, delay (`τ ≤ 1 / (10 √Δ)`), and step-size (`γ ≤ 1 / (36 L)`) hypotheses hold
jointly. -/
theorem erratum_eq_1080_lower_limit_one :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (prob : Measure Ω) (n p τ t : ℕ)
      (sched : AsyncSchedule Ω prob n p τ)
      (P : Finpartition (Finset.univ : Finset (Fin p))) (L μStrong : ℝ)
      (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
      (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
      (hBlock : ∀ B : Finset (Fin p), EuclideanSpace ℝ B → EReal) (γ : ℝ≥0)
      (x₀ : EuclideanSpace ℝ (Fin p)) (α₀ : Fin n → EuclideanSpace ℝ (Fin p)),
      0 < n ∧ 0 < p ∧ 0 < μStrong ∧ 0 < γ ∧ (γ : ℝ) ≤ 1 / (36 * L) ∧
      (τ : ℝ) ≤ 1 / (10 * Real.sqrt (sparsityDelta P g)) ∧
      (∀ B ∈ P.parts, 0 < blockCount P g B) ∧
      (∀ i : Fin n, ConvexOn ℝ Set.univ (f i)) ∧
      (∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i)) ∧
      StrongConvexOn Set.univ μStrong (TauCeti.finiteSumObj f) ∧
      (∀ B ∈ P.parts, TauCeti.IsProper (hBlock B)) ∧
      (∀ B ∈ P.parts, LowerSemicontinuous (hBlock B)) ∧
      (∀ B ∈ P.parts, Convex ℝ {q : EuclideanSpace ℝ B × ℝ | hBlock B q.1 ≤ q.2}) ∧
      (∀ i : Fin n, ∀ b : Fin p, b ∉ gradSupport g i → α₀ i b = 0) ∧
      let xStar := optMinimizer f (blockSepFun P hBlock)
      (2 * L / (n : ℝ)) * ∑ u ∈ Finset.Ico 1 t, (1 - (n : ℝ)⁻¹) ^ (t - 2 * τ - u - 1) *
          ∫ ω, bregmanDivergence (TauCeti.finiteSumObj f)
            (asyncReadIterate sched P g hBlock γ x₀ α₀ ω u) xStar ∂prob +
        (1 - (n : ℝ)⁻¹) ^ (t - τ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖α₀ i - g i xStar‖ ^ 2) <
      ∫ ω, ‖asyncAlphaRead sched P g hBlock γ x₀ α₀ ω t (sched.idx t ω) -
          g (sched.idx t ω) xStar‖ ^ 2 ∂prob := by
  let xInit : EuclideanSpace ℝ (Fin 1) := vec1 1
  let αInit : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let γ₃₆ : ℝ≥0 := ⟨1 / 36, by norm_num⟩
  have hγ₃₆_val : (γ₃₆ : ℝ) = 1 / 36 := rfl
  have hγ₃₆_pos : 0 < γ₃₆ := NNReal.coe_pos.1 (by rw [hγ₃₆_val]; norm_num)
  have hγ₃₆_le : (γ₃₆ : ℝ) ≤ 1 / (36 * 1) := by rw [hγ₃₆_val]; norm_num
  have hτ_le : ((0 : ℕ) : ℝ) ≤ 1 / (10 * Real.sqrt (sparsityDelta indiscreteOne (gQuad 1))) := by
    rw [Nat.cast_zero]; positivity
  refine ⟨ℕ → Fin 1, inferInstance, spsMeasure 1, 1, 1, 0, 1, syncOneSchedule, indiscreteOne,
    1, 1, fQuad 1, gQuad 1, zeroBlockFun, γ₃₆, xInit, αInit,
    one_pos, one_pos, one_pos, hγ₃₆_pos, hγ₃₆_le, hτ_le, hcnt_gQuad one_pos,
    fun _ ↦ convexOn_half_norm_sq, fun _ ↦ TauCeti.hasLipschitzGrad_half_norm_sq,
    strongConvexOn_of_finiteSumObj_eq (finiteSumObj_fQuad one_pos),
    zeroBlockFun_isProper, zeroBlockFun_lsc, zeroBlockFun_convex, fun _ _ _ ↦ rfl, ?_⟩
  dsimp only; simp only [Nat.cast_one]
  rw [optMinimizer_eq_zero_of_quad (by norm_num : (0 : ℝ) < 1 / 2) (finiteSumObj_fQuad one_pos)]
  have hgrad0 : (0 : Fin 1) ∈ gradSupport (gQuad 1) 0 :=
    (mem_gradSupport_iff (gQuad 1) 0 0).2 ⟨vec1 1, by simp [gQuad, vec1_apply]⟩
  have hpt (ω : ℕ → Fin 1) :
      ‖asyncAlphaRead syncOneSchedule indiscreteOne (gQuad 1) zeroBlockFun γ₃₆ xInit αInit ω 1
          (syncOneSchedule.idx 1 ω) - gQuad 1 (syncOneSchedule.idx 1 ω) 0‖ ^ 2 = (1 : ℝ) := by
    have ha : asyncAlphaRead syncOneSchedule indiscreteOne (gQuad 1) zeroBlockFun γ₃₆ xInit αInit
        ω 1 0 = vec1 1 := by
      ext b
      rw [Fin.eq_zero b, asyncAlphaRead_apply, ite_eq_left_iff.2 fun h ↦ absurd hgrad0 h]
      rw [show syncOneSchedule.alphaSrc ω 1 0 0 = some 0 from rfl]
      simp [asyncReadIterate_zero, gQuad, xInit, vec1_apply]
    rw [show syncOneSchedule.idx 1 ω = 0 from Subsingleton.elim _ _, ha]
    simp [gQuad, norm_vec1_sq]
  have := isProbabilityMeasure_spsMeasure one_pos; simp_rw [hpt]; simp [αInit, gQuad]

end Papers.arxiv_1707_06468
