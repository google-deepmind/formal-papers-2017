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

public import PaperLib.Optimization.FirstOrder.AverageSmoothness
public import PaperLib.Optimization.SparseSphere.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Papers.arxiv_1707_06468.ProxASAGA

import PaperLib.Optimization.FirstOrder.HighOrderTuner.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Analysis.SpecialFunctions.Sigmoid
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Structural Reductions, Logistic Regression, Implementation Details, and Non-Vacuity Witnesses

Formalization of the remaining mathematical content of *Breaking the Nonsmooth Barrier: A Scalable
Parallel Method for Composite Optimization* (`arXiv:1707.06468v3`) together with joint non-vacuity
witnesses on non-degenerate multi-block nonsmooth instances:

* §2 (sparse block-invariance, dense & smooth reductions, Theorem 1 Remark): block-support
  invariance of `(SPS)` (`blockRestrict_spsStep_of_not_mem`), reduction to dense proximal SAGA
  under `Finpartition.indiscrete` (`spsStep_indiscrete_eq_dense`, Eq. (1)), reduction to smooth
  Sparse SAGA under `hBlock = 0` (`spsStep_zero_reg_eq_sparseSAGA`), and the Theorem 1 Remark
  specializations at `a = 1` (`rates_sparse_saga_step_one_div_five_L`,
  `rates_sparse_saga_big_data`, `rates_sparse_saga_ill_cond`).
* §4 Eq. (6): `ℓ₁ + ℓ₂`-regularized logistic regression (`logisticL1L2Obj`, `logisticL2Part`,
  `logisticL2Grad`, `l1BlockFun`), exact decomposition on `EuclideanSpace ℝ (Fin p)` with singleton
  partition `⊥` (`extSupport_bot_iff_gradSupport`), smoothness, strong convexity, and unique
  minimizer existence (`existsUnique_logisticL1L2_minimizer`, including `λ₁ = n⁻¹`,
  `b_i ∈ {-1, 1}`).
* Appendix E ("Implementation details"): `α₀ = 0` support and SGD-first-step identity
  (`sparseGradEst_zero_alpha`), exact `ℓ₂` regularization ("Exact regularization",
  `exactRegSparseGradEst_unbiased_and_sparse`), and scalar gradient factorization ("Storage of
  memory terms", `hasFDerivAt_linearLoss`, `gradSupport_linearLoss_subset`).
* Multi-block `AsyncSchedule` instantiation (`multiBlockAsyncSchedule`) with genuine inconsistent
  reads (`exists_asyncReadIterate_ne_virtualIterate`) and joint non-vacuity witnesses for Theorem 1,
  Theorem 2, and all three Corollary 1 (Appendix C.2 Corollary 3) regimes
  (`witness_thm1_thm2_cor3_ill_cond_universal`, `witness_cor3_big_data`).
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_1707_06468

/-! ### §2 Sparse block-invariance, structural reductions, and Theorem 1 Remark -/

section Section2Reductions

/-- **§2 Sparse Proximal SAGA block-invariance.** Sparse Proximal SAGA leaves blocks outside
`extSupport P g i` unchanged: if `B ∈ P.parts \ extSupport P g i` and
`blockProj (extSupport P g i) (α i) = α i`, then
`blockRestrict B (spsStep P g hBlock γ i (x, α)).1 = blockRestrict B x`. -/
theorem blockRestrict_spsStep_of_not_mem {n p : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin p)))
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    {hBlock : ∀ B : Finset (Fin p), EuclideanSpace ℝ B → EReal}
    (hprop : ∀ B ∈ P.parts, TauCeti.IsProper (hBlock B))
    (hlsc : ∀ B ∈ P.parts, LowerSemicontinuous (hBlock B))
    (hconv : ∀ B ∈ P.parts, Convex ℝ {q : EuclideanSpace ℝ B × ℝ | hBlock B q.1 ≤ q.2})
    {γ : ℝ≥0} (hγ : 0 < γ) (i : Fin n) (x : EuclideanSpace ℝ (Fin p))
    {α : Fin n → EuclideanSpace ℝ (Fin p)}
    (hα : blockProj (extSupport P g i) (α i) = α i)
    {B : Finset (Fin p)} (hB : B ∈ P.parts) (hBT : B ∉ extSupport P g i) :
    blockRestrict B (spsStep P g hBlock γ i (x, α)).1 = blockRestrict B x := by
  rw [spsStep_fst, blockRestrict_proximalMap_reweightedReg_of_not_mem P g hprop hlsc hconv
    hγ i _ hB hBT, map_sub, map_smul, sparseGradEst_apply, map_add, map_sub,
    blockRestrict_grad_of_not_mem_extSupport hB hBT x,
    blockRestrict_eq_zero_of_blockProj_eq_self (extSupport_subset P g i) hα hB hBT,
    blockRestrict_reweightedBlockMap_of_not_mem P g hB hBT _,
    sub_zero, add_zero, smul_zero, sub_zero]

/-- **§2 dense reduction.** On the single-block indiscrete partition
`Finpartition.indiscrete hne`, when every `g i` is non-identically-zero, `blockWeight = 1`,
`reweightedBlockMap = id`, `reweightedReg = blockSepFun`, and `spsStep` reduces to the standard
dense proximal SAGA iteration of Eq. (1). -/
theorem spsStep_indiscrete_eq_dense {n p : ℕ} (hn : 0 < n)
    (hne : (Finset.univ : Finset (Fin p)) ≠ ⊥)
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hg_nz : ∀ i : Fin n, ∃ x : EuclideanSpace ℝ (Fin p), ∃ b : Fin p, g i x b ≠ 0)
    (hBlock : ∀ B : Finset (Fin p), EuclideanSpace ℝ B → EReal) (γ : ℝ≥0) (i : Fin n)
    (s : EuclideanSpace ℝ (Fin p) × (Fin n → EuclideanSpace ℝ (Fin p))) :
    let P := Finpartition.indiscrete hne
    blockWeight P g Finset.univ = 1 ∧
      reweightedBlockMap P g i = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin p)) ∧
      reweightedReg P g hBlock i = blockSepFun P hBlock ∧
      spsStep P g hBlock γ i s =
        (TauCeti.proximalMap (blockSepFun P hBlock) γ
          (s.1 - (γ : ℝ) • (g i s.1 - s.2 i + (n : ℝ)⁻¹ • ∑ j : Fin n, s.2 j)),
          Function.update s.2 i (g i s.1)) := by
  intro P
  have hext (j : Fin n) : extSupport P g j = {Finset.univ} := by
    ext B; simp only [P, mem_extSupport_iff, Finpartition.indiscrete_parts, Finset.mem_singleton]
    refine ⟨fun h ↦ h.1, fun hB ↦ ⟨hB, ?_⟩⟩
    obtain ⟨x, b, hb⟩ := hg_nz j; exact ⟨b, hB ▸ Finset.mem_univ b, x, hb⟩
  have hcnt : blockCount P g Finset.univ = n := by
    rw [blockCount_def, show (Finset.univ.filter fun j : Fin n ↦ Finset.univ ∈ extSupport P g j) =
      Finset.univ from Finset.ext fun j ↦ by simp [hext j], Finset.card_fin]
  have hw : blockWeight P g Finset.univ = 1 := by
    rw [blockWeight_def, hcnt, div_self (Nat.cast_pos.2 hn).ne']
  have hmap : reweightedBlockMap P g i = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin p)) := by
    ext1 x; rw [reweightedBlockMap_apply, hext i, Finset.sum_singleton, hw, one_smul]
    conv_rhs => rw [← sum_blockEmbed_blockRestrict P x]
    simp [P, Finpartition.indiscrete_parts]
  have hreg : reweightedReg P g hBlock i = blockSepFun P hBlock := by
    ext x; rw [reweightedReg_eq_sum, hext i, Finset.sum_singleton, reweightedBlockFun_apply, hw,
      EReal.coe_one, one_mul, blockSepFun_def]
    simp [P, Finpartition.indiscrete_parts]
  refine ⟨hw, hmap, hreg, ?_⟩
  rw [spsStep_apply, hreg, sparseGradEst_apply, hmap]; rfl

/-- **§2 smooth reduction.** When `hBlock = 0`, `reweightedReg` vanishes and
`spsStep` reduces to the smooth Sparse SAGA step `x⁺ = x - γ v_i`. -/
theorem spsStep_zero_reg_eq_sparseSAGA {n p : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin p)))
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    {γ : ℝ≥0} (hγ : 0 < γ) (i : Fin n)
    (s : EuclideanSpace ℝ (Fin p) × (Fin n → EuclideanSpace ℝ (Fin p))) :
    spsStep P g (fun _ _ ↦ 0) γ i s =
      (s.1 - (γ : ℝ) • sparseGradEst P g i s.1 s.2, Function.update s.2 i (g i s.1)) := by
  have hprop : ∀ B ∈ P.parts, TauCeti.IsProper (fun _ : EuclideanSpace ℝ B ↦ (0 : EReal)) :=
    fun _ _ ↦ TauCeti.isProper_iff.2 ⟨fun _ ↦ EReal.zero_ne_bot, ⟨0, EReal.zero_ne_top⟩⟩
  have hconv : ∀ B ∈ P.parts,
      Convex ℝ {q : EuclideanSpace ℝ B × ℝ | (0 : EReal) ≤ q.2} := fun B _ ↦ by
    rw [show {q : EuclideanSpace ℝ B × ℝ | (0 : EReal) ≤ q.2} =
      {q : EuclideanSpace ℝ B × ℝ | (0 : ℝ) ≤ q.2} by ext; simp]
    exact fun _ hp _ hq _ _ ha hb _ ↦ add_nonneg (mul_nonneg ha hp) (mul_nonneg hb hq)
  have h0 (x : EuclideanSpace ℝ (Fin p)) :
      reweightedReg P g (fun _ _ ↦ 0) i x = 0 := by
    rw [reweightedReg_apply, blockSepFun_def]
    exact Finset.sum_eq_zero fun B _ ↦ by split_ifs <;> simp [reweightedBlockFun_apply]
  have hprox (z : EuclideanSpace ℝ (Fin p)) :
      TauCeti.proximalMap (reweightedReg P g (fun _ _ ↦ 0) i) γ z = z := by
    symm
    rw [lemma_charac_prox (isProper_reweightedReg P g hprop i)
      (lowerSemicontinuous_reweightedReg P g hprop (fun _ _ ↦ lowerSemicontinuous_const) i)
      (convex_epigraph_reweightedReg P g hprop hconv i) hγ z z,
      sub_self, smul_zero, TauCeti.mem_subdifferential_iff]
    exact ⟨(isProper_reweightedReg P g hprop i).ne_bot z, by simp [h0], fun _ ↦ by simp [h0]⟩
  rw [spsStep_apply, hprox]

/-- **§2 Theorem 1 Remark.** Specialization of `rates_sparse_saga` at
`a = 1`, `γ = 1 / (5 * L)`, together with the big-data (`n ≥ κ`) and ill-conditioned (`κ ≥ n`)
rate identities. -/
theorem rates_sparse_saga_step_one_div_five_L {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    (P : Finpartition (Finset.univ : Finset (Fin p))) {L μ : ℝ} (hμ : 0 < μ)
    (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hf_conv : ∀ i : Fin n, ConvexOn ℝ Set.univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hstrong : StrongConvexOn Set.univ μ (TauCeti.finiteSumObj f))
    {hBlock : ∀ B : Finset (Fin p), EuclideanSpace ℝ B → EReal}
    (hprop : ∀ B ∈ P.parts, TauCeti.IsProper (hBlock B))
    (hlsc : ∀ B ∈ P.parts, LowerSemicontinuous (hBlock B))
    (hconv : ∀ B ∈ P.parts, Convex ℝ {q : EuclideanSpace ℝ B × ℝ | hBlock B q.1 ≤ q.2})
    (γNN : ℝ≥0) (hγ : (γNN : ℝ) = 1 / (5 * L)) (x₀ : EuclideanSpace ℝ (Fin p))
    {α₀ : Fin n → EuclideanSpace ℝ (Fin p)}
    (hα₀ : ∀ i : Fin n, blockProj (extSupport P g i) (α₀ i) = α₀ i) (t : ℕ) :
    let xStar := optMinimizer f (blockSepFun P hBlock)
    let ρ : ℝ := (1 / 5 : ℝ) * min ((n : ℝ)⁻¹) (L / μ)⁻¹
    ∫ ω, ‖(spsRun P g hBlock γNN x₀ α₀ ω t).1 - xStar‖ ^ 2 ∂(spsMeasure n) ≤
      (1 - ρ) ^ t * (‖x₀ - xStar‖ ^ 2 + (5 * L ^ 2)⁻¹ * ∑ i : Fin n, ‖α₀ i - g i xStar‖ ^ 2) := by
  simpa only [one_div] using rates_sparse_saga hn hp P zero_lt_one le_rfl hμ f g hf_conv
    hsmooth hstrong hprop hlsc hconv γNN hγ x₀ hα₀ t

/-- **§2 Theorem 1 Remark, big-data regime (`n ≥ κ`).** Rate equals
`1 / (5 * n)`. -/
theorem rates_sparse_saga_big_data {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    (P : Finpartition (Finset.univ : Finset (Fin p))) {L μ : ℝ} (hμ : 0 < μ)
    (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hf_conv : ∀ i : Fin n, ConvexOn ℝ Set.univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hstrong : StrongConvexOn Set.univ μ (TauCeti.finiteSumObj f))
    {hBlock : ∀ B : Finset (Fin p), EuclideanSpace ℝ B → EReal}
    (hprop : ∀ B ∈ P.parts, TauCeti.IsProper (hBlock B))
    (hlsc : ∀ B ∈ P.parts, LowerSemicontinuous (hBlock B))
    (hconv : ∀ B ∈ P.parts, Convex ℝ {q : EuclideanSpace ℝ B × ℝ | hBlock B q.1 ≤ q.2})
    (hκ : L / μ ≤ (n : ℝ)) (γNN : ℝ≥0) (hγ : (γNN : ℝ) = 1 / (5 * L))
    (x₀ : EuclideanSpace ℝ (Fin p)) {α₀ : Fin n → EuclideanSpace ℝ (Fin p)}
    (hα₀ : ∀ i : Fin n, blockProj (extSupport P g i) (α₀ i) = α₀ i) (t : ℕ) :
    let xStar := optMinimizer f (blockSepFun P hBlock)
    ∫ ω, ‖(spsRun P g hBlock γNN x₀ α₀ ω t).1 - xStar‖ ^ 2 ∂(spsMeasure n) ≤
      (1 - 1 / (5 * (n : ℝ))) ^ t *
        (‖x₀ - xStar‖ ^ 2 + (5 * L ^ 2)⁻¹ * ∑ i : Fin n, ‖α₀ i - g i xStar‖ ^ 2) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin p)) := ⟨⟨WithLp.toLp 2 (fun _ : Fin p ↦ 1), 0,
    fun h ↦ by have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin p) ↦ z ⟨0, hp⟩) h; simp at h0⟩⟩
  have hL := hμ.trans_le
    (hstrong.le_of_hasLipschitzGrad (TauCeti.hasLipschitzGrad_finiteSumObj hn hsmooth))
  have hmin : (1 / 5 : ℝ) * min ((n : ℝ)⁻¹) (L / μ)⁻¹ = 1 / (5 * (n : ℝ)) := by
    rw [min_eq_left (inv_anti₀ (div_pos hL hμ) hκ)]; ring
  simpa only [hmin] using rates_sparse_saga_step_one_div_five_L hn hp P hμ f g hf_conv
    hsmooth hstrong hprop hlsc hconv γNN hγ x₀ hα₀ t

/-- **§2 Theorem 1 Remark, ill-conditioned regime (`κ ≥ n`).** Rate equals
`1 / (5 * κ)`. -/
theorem rates_sparse_saga_ill_cond {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    (P : Finpartition (Finset.univ : Finset (Fin p))) {L μ : ℝ} (hμ : 0 < μ)
    (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hf_conv : ∀ i : Fin n, ConvexOn ℝ Set.univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hstrong : StrongConvexOn Set.univ μ (TauCeti.finiteSumObj f))
    {hBlock : ∀ B : Finset (Fin p), EuclideanSpace ℝ B → EReal}
    (hprop : ∀ B ∈ P.parts, TauCeti.IsProper (hBlock B))
    (hlsc : ∀ B ∈ P.parts, LowerSemicontinuous (hBlock B))
    (hconv : ∀ B ∈ P.parts, Convex ℝ {q : EuclideanSpace ℝ B × ℝ | hBlock B q.1 ≤ q.2})
    (hκ : (n : ℝ) ≤ L / μ) (γNN : ℝ≥0) (hγ : (γNN : ℝ) = 1 / (5 * L))
    (x₀ : EuclideanSpace ℝ (Fin p)) {α₀ : Fin n → EuclideanSpace ℝ (Fin p)}
    (hα₀ : ∀ i : Fin n, blockProj (extSupport P g i) (α₀ i) = α₀ i) (t : ℕ) :
    let xStar := optMinimizer f (blockSepFun P hBlock)
    ∫ ω, ‖(spsRun P g hBlock γNN x₀ α₀ ω t).1 - xStar‖ ^ 2 ∂(spsMeasure n) ≤
      (1 - 1 / (5 * (L / μ))) ^ t *
        (‖x₀ - xStar‖ ^ 2 + (5 * L ^ 2)⁻¹ * ∑ i : Fin n, ‖α₀ i - g i xStar‖ ^ 2) := by
  have hmin : (1 / 5 : ℝ) * min ((n : ℝ)⁻¹) (L / μ)⁻¹ = 1 / (5 * (L / μ)) := by
    rw [min_eq_right (inv_anti₀ (Nat.cast_pos.2 hn) hκ)]; ring
  simpa only [hmin] using rates_sparse_saga_step_one_div_five_L hn hp P hμ f g hf_conv
    hsmooth hstrong hprop hlsc hconv γNN hγ x₀ hα₀ t

end Section2Reductions

/-! ### §4 Eq. (6) `ℓ₁ + ℓ₂`-regularized logistic regression -/

section LogisticRegression

/-- **§4 Eq. (6).** Composite `ℓ₁ + ℓ₂`-regularized
logistic regression objective
`n⁻¹ ∑ i, log (1 + exp (-b i * ⟪a i, x⟫)) + (λ₁ / 2) * ‖x‖ ^ 2 + λ₂ * ‖x‖₁`. -/
def logisticL1L2Obj {n p : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin p)) (b : Fin n → ℝ)
    (lam₁ lam₂ : ℝ) (x : EuclideanSpace ℝ (Fin p)) : ℝ :=
  TauCeti.finiteSumObj (fun i z ↦ Optimization.logisticLoss (a i) (b i) z) x +
    lam₁ / 2 * ‖x‖ ^ 2 + lam₂ * EuclideanSpace.l1Norm x

/-- Defining formula for `logisticL1L2Obj`. -/
theorem logisticL1L2Obj_def {n p : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin p)) (b : Fin n → ℝ)
    (lam₁ lam₂ : ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    logisticL1L2Obj a b lam₁ lam₂ x =
      TauCeti.finiteSumObj (fun i z ↦ Optimization.logisticLoss (a i) (b i) z) x +
        lam₁ / 2 * ‖x‖ ^ 2 + lam₂ * EuclideanSpace.l1Norm x := (rfl)

/-- Smooth component `f_i(x) = log (1 + exp (-b i * ⟪a i, x⟫)) + (λ₁ / 2) * ‖x‖ ^ 2` of
§4 Eq. (6). -/
def logisticL2Part {n p : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin p)) (b : Fin n → ℝ)
    (lam₁ : ℝ) (i : Fin n) (x : EuclideanSpace ℝ (Fin p)) : ℝ :=
  Optimization.logisticLoss (a i) (b i) x + lam₁ / 2 * ‖x‖ ^ 2

/-- Defining formula for `logisticL2Part`. -/
theorem logisticL2Part_def {n p : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin p)) (b : Fin n → ℝ)
    (lam₁ : ℝ) (i : Fin n) (x : EuclideanSpace ℝ (Fin p)) :
    logisticL2Part a b lam₁ i x =
      Optimization.logisticLoss (a i) (b i) x + lam₁ / 2 * ‖x‖ ^ 2 := (rfl)

/-- Exact gradient `(sigmoid (-b i * ⟪a i, x⟫) * (-b i)) • a i + λ₁ • x` of
`logisticL2Part a b lam₁ i`. -/
def logisticL2Grad {n p : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin p)) (b : Fin n → ℝ)
    (lam₁ : ℝ) (i : Fin n) (x : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  (Real.sigmoid (-b i * ⟪a i, x⟫_ℝ) * (-b i)) • a i + lam₁ • x

/-- Defining formula for `logisticL2Grad`. -/
theorem logisticL2Grad_def {n p : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin p)) (b : Fin n → ℝ)
    (lam₁ : ℝ) (i : Fin n) (x : EuclideanSpace ℝ (Fin p)) :
    logisticL2Grad a b lam₁ i x =
      (Real.sigmoid (-b i * ⟪a i, x⟫_ℝ) * (-b i)) • a i + lam₁ • x := (rfl)

/-- Extended-real block penalty `v ↦ (λ₂ * ‖v‖₁ : EReal)` for `ℓ₁` regularization. -/
def l1BlockFun {p : ℕ} (lam₂ : ℝ) (B : Finset (Fin p)) (v : EuclideanSpace ℝ B) : EReal :=
  ((lam₂ * EuclideanSpace.l1Norm v : ℝ) : EReal)

/-- Defining formula for `l1BlockFun`. -/
theorem l1BlockFun_def {p : ℕ} (lam₂ : ℝ) (B : Finset (Fin p)) (v : EuclideanSpace ℝ B) :
    l1BlockFun lam₂ B v = ((lam₂ * EuclideanSpace.l1Norm v : ℝ) : EReal) := (rfl)

private lemma coe_finset_sum_ereal_ex {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

/-- For every partition `P`, `blockSepFun P (l1BlockFun lam₂) x` equals `λ₂ * ‖x‖₁`. -/
@[simp] theorem blockSepFun_l1BlockFun {p : ℕ} (P : Finpartition (Finset.univ : Finset (Fin p)))
    (lam₂ : ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    blockSepFun P (l1BlockFun lam₂) x = ((lam₂ * EuclideanSpace.l1Norm x : ℝ) : EReal) := by
  rw [blockSepFun_def]
  simp_rw [l1BlockFun_def, ← coe_finset_sum_ereal_ex, ← Finset.mul_sum]
  congr 2
  have hB (B : Finset (Fin p)) :
      EuclideanSpace.l1Norm (blockRestrict B x) = ∑ b ∈ B, |x b| := by
    simp_rw [EuclideanSpace.l1Norm_def, blockRestrict_apply]
    exact Finset.sum_coe_sort B (fun b ↦ |x b|)
  simp_rw [hB]
  change (∑ B ∈ P.parts, ∑ b ∈ id B, |x b|) = EuclideanSpace.l1Norm x
  rw [← Finset.sum_biUnion P.supIndep.pairwiseDisjoint, P.biUnion_parts,
    EuclideanSpace.l1Norm_def]

/-- Equivalence between `TauCeti.compositeObj` for `(logisticL2Part, l1BlockFun)` and
`logisticL1L2Obj` when `0 < n`. -/
theorem logisticL1L2Obj_eq_compositeObj {n p : ℕ} (hn : 0 < n)
    (P : Finpartition (Finset.univ : Finset (Fin p)))
    (a : Fin n → EuclideanSpace ℝ (Fin p)) (b : Fin n → ℝ) (lam₁ lam₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin p)) :
    TauCeti.compositeObj (TauCeti.finiteSumObj (logisticL2Part a b lam₁))
        (blockSepFun P (l1BlockFun lam₂)) x = logisticL1L2Obj a b lam₁ lam₂ x := by
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.2 hn).ne'
  rw [TauCeti.compositeObj_def, blockSepFun_l1BlockFun, EReal.toReal_coe,
    logisticL1L2Obj_def, TauCeti.finiteSumObj_def, TauCeti.finiteSumObj_def]
  simp_rw [logisticL2Part_def, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_add]
  rw [← mul_assoc, inv_mul_cancel₀ hn0, one_mul]

/-- **§2 singleton partition.** On the singleton coordinate partition `⊥`, a block `{b}` lies in
`extSupport ⊥ g i` iff `b ∈ gradSupport g i`. -/
theorem extSupport_bot_iff_gradSupport {n p : ℕ}
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (i : Fin n) (b : Fin p) :
    ({b} : Finset (Fin p)) ∈ extSupport ⊥ g i ↔ b ∈ gradSupport g i := by
  rw [mem_extSupport_iff_gradSupport]
  refine ⟨fun ⟨_, c, hc, hcg⟩ ↦ ?_, fun hb ↦ ⟨Finpartition.mem_bot_iff.2
    ⟨b, Finset.mem_univ b, rfl⟩, b, Finset.mem_singleton_self b, hb⟩⟩
  rw [Finset.mem_singleton] at hc; subst hc; exact hcg

private lemma hasFDerivAt_logisticLoss_explicit {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a : E) (b : ℝ) (x : E) :
    HasFDerivAt (Optimization.logisticLoss a b)
      (innerSL ℝ ((Real.sigmoid (-b * ⟪a, x⟫_ℝ) * (-b)) • a)) x := by
  have hlin : HasFDerivAt (fun y : E ↦ -b * ⟪a, y⟫_ℝ) (innerSL ℝ ((-b) • a)) x := by
    refine ((innerSL ℝ a).hasFDerivAt.const_mul (-b)).congr_fderiv ?_
    ext v; simp [innerSL_apply_apply]
  have hfd := (Real.hasDerivAt_log_one_add_exp (-b * ⟪a, x⟫_ℝ)).comp_hasFDerivAt x hlin
  refine (hfd.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  ext v; simp [innerSL_apply_apply]; ring

private lemma sigmoid_mono_ex {u v : ℝ} (huv : u ≤ v) :
    Real.sigmoid u ≤ Real.sigmoid v := by
  unfold Real.sigmoid
  exact inv_anti₀ (by positivity) (by linarith [Real.exp_le_exp.mpr (neg_le_neg huv)])

private lemma convexOn_logisticLoss_ex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a : E) (b : ℝ) :
    ConvexOn ℝ Set.univ (Optimization.logisticLoss a b) := by
  refine (convexOn_iff_fderiv_mono_of_hasFDerivWithinAt convex_univ (fun x _ ↦
    (hasFDerivAt_logisticLoss_explicit a b x).hasFDerivWithinAt)).2 fun x _ y _ ↦ ?_
  simp only [sub_apply, innerSL_apply_apply, real_inner_smul_left,
    ← sub_mul]
  have h : (Real.sigmoid (-b * ⟪a, x⟫_ℝ) - Real.sigmoid (-b * ⟪a, y⟫_ℝ)) * -b *
      ⟪a, x - y⟫_ℝ =
      (Real.sigmoid (-b * ⟪a, x⟫_ℝ) - Real.sigmoid (-b * ⟪a, y⟫_ℝ)) *
        (-b * ⟪a, x⟫_ℝ - -b * ⟪a, y⟫_ℝ) := by
    rw [inner_sub_right]; ring
  rw [h]
  rcases le_total (-b * ⟪a, x⟫_ℝ) (-b * ⟪a, y⟫_ℝ) with hle | hle
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (sigmoid_mono_ex hle)) (sub_nonpos.2 hle)
  · exact mul_nonneg (sub_nonneg.2 (sigmoid_mono_ex hle)) (sub_nonneg.2 hle)

/-- Convexity of each component `logisticL2Part a b lam₁ i` whenever `0 ≤ lam₁`. -/
theorem convexOn_logisticL2Part {n p : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin p))
    (b : Fin n → ℝ) {lam₁ : ℝ} (hlam₁ : 0 ≤ lam₁) (i : Fin n) :
    ConvexOn ℝ Set.univ (logisticL2Part a b lam₁ i) := by
  have hlog : ConvexOn ℝ Set.univ (fun x ↦ Optimization.logisticLoss (a i) (b i) x) :=
    convexOn_logisticLoss_ex (a i) (b i)
  have hsc_quad : StrongConvexOn Set.univ lam₁
      (fun x : EuclideanSpace ℝ (Fin p) ↦ lam₁ / 2 * ‖x‖ ^ 2) := by
    rw [strongConvexOn_iff_convex, show (fun x : EuclideanSpace ℝ (Fin p) ↦
      lam₁ / 2 * ‖x‖ ^ 2 - lam₁ / 2 * ‖x‖ ^ 2) = fun _ ↦ (0 : ℝ) from funext fun _ ↦ by ring]
    exact convexOn_const 0 convex_univ
  exact hlog.add (strongConvexOn_zero.1 (hsc_quad.mono hlam₁))

/-- Componentwise smoothness of `logisticL2Part a b lam₁ i` with explicit gradient
`logisticL2Grad a b lam₁ i` and rate `L₁ + lam₁`. -/
theorem hasLipschitzGrad_logisticL2Part {n p : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin p))
    (b : Fin n → ℝ) {L₁ lam₁ : ℝ} (hlam₁ : 0 ≤ lam₁)
    (hL₁ : ∀ i : Fin n, (b i * ‖a i‖) ^ 2 / 4 ≤ L₁) (i : Fin n) :
    TauCeti.HasLipschitzGrad (L₁ + lam₁) (logisticL2Part a b lam₁ i)
      (logisticL2Grad a b lam₁ i) := by
  have hiso := Optimization.isLipschitzGrad_logisticLoss (a i) (b i)
  have hgrad_eq (x : EuclideanSpace ℝ (Fin p)) :
      gradient (Optimization.logisticLoss (a i) (b i)) x =
        (Real.sigmoid (-b i * ⟪a i, x⟫_ℝ) * (-b i)) • a i := by
    have huniq := (hiso.hasLipschitzGrad.hasFDerivAt x).unique
      (hasFDerivAt_logisticLoss_explicit (a i) (b i) x)
    exact ext_inner_right ℝ fun v ↦ by
      simpa [innerSL_apply_apply, real_inner_smul_left] using DFunLike.congr_fun huniq v
  have hL_nn : 0 ≤ L₁ + lam₁ :=
    add_nonneg ((by positivity : 0 ≤ (b i * ‖a i‖) ^ 2 / 4).trans (hL₁ i)) hlam₁
  refine TauCeti.hasLipschitzGrad_iff.2 ⟨hL_nn, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hfd1 := hasFDerivAt_logisticLoss_explicit (a i) (b i) x
    have hfd2 := (TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt x).const_smul lam₁
    refine ((hfd1.add hfd2).congr_fderiv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by
        simp only [logisticL2Part_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
    ext v; simp [logisticL2Grad_def, innerSL_apply_apply]
  · have hdiff1 := hiso.norm_gradient_sub_le x y
    rw [hgrad_eq x, hgrad_eq y] at hdiff1
    have hsplit : logisticL2Grad a b lam₁ i x - logisticL2Grad a b lam₁ i y =
        ((Real.sigmoid (-b i * ⟪a i, x⟫_ℝ) * (-b i)) • a i -
          (Real.sigmoid (-b i * ⟪a i, y⟫_ℝ) * (-b i)) • a i) + lam₁ • (x - y) := by
      simp only [logisticL2Grad_def, smul_sub]; abel
    rw [hsplit]
    calc ‖((Real.sigmoid (-b i * ⟪a i, x⟫_ℝ) * (-b i)) • a i -
            (Real.sigmoid (-b i * ⟪a i, y⟫_ℝ) * (-b i)) • a i) + lam₁ • (x - y)‖
        ≤ ‖(Real.sigmoid (-b i * ⟪a i, x⟫_ℝ) * (-b i)) • a i -
            (Real.sigmoid (-b i * ⟪a i, y⟫_ℝ) * (-b i)) • a i‖ + ‖lam₁ • (x - y)‖ :=
          norm_add_le _ _
      _ ≤ ((b i * ‖a i‖) ^ 2 / 4) * ‖x - y‖ + lam₁ * ‖x - y‖ := by
          refine add_le_add hdiff1 ?_
          rw [norm_smul, Real.norm_of_nonneg hlam₁]
      _ ≤ L₁ * ‖x - y‖ + lam₁ * ‖x - y‖ :=
          add_le_add (mul_le_mul_of_nonneg_right (hL₁ i) (norm_nonneg _)) le_rfl
      _ = (L₁ + lam₁) * ‖x - y‖ := by ring

/-- `lam₁`-strong convexity of the finite-sum average of `logisticL2Part a b lam₁` whenever
`0 < n`. -/
theorem strongConvexOn_logisticL2Part {n p : ℕ} (hn : 0 < n)
    (a : Fin n → EuclideanSpace ℝ (Fin p)) (b : Fin n → ℝ) (lam₁ : ℝ) :
    StrongConvexOn Set.univ lam₁ (TauCeti.finiteSumObj (logisticL2Part a b lam₁)) := by
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.2 hn).ne'
  rw [strongConvexOn_iff_convex]
  have heq : (fun x : EuclideanSpace ℝ (Fin p) ↦
      TauCeti.finiteSumObj (logisticL2Part a b lam₁) x - lam₁ / 2 * ‖x‖ ^ 2) =
      TauCeti.finiteSumObj (fun i z ↦ Optimization.logisticLoss (a i) (b i) z) := by
    ext x; rw [TauCeti.finiteSumObj_def, TauCeti.finiteSumObj_def]
    simp_rw [logisticL2Part_def, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_add]
    rw [← mul_assoc, inv_mul_cancel₀ hn0, one_mul]; ring
  rw [heq]
  exact TauCeti.convexOn_finiteSumObj fun i ↦ convexOn_logisticLoss_ex (a i) (b i)

/-- Properness of `l1BlockFun lam₂ B`. -/
theorem l1BlockFun_isProper {p : ℕ} (lam₂ : ℝ) (B : Finset (Fin p)) :
    TauCeti.IsProper (l1BlockFun lam₂ B) :=
  TauCeti.isProper_iff.2 ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩

/-- Lower semicontinuity of `l1BlockFun lam₂ B`. -/
theorem l1BlockFun_lsc {p : ℕ} (lam₂ : ℝ) (B : Finset (Fin p)) :
    LowerSemicontinuous (l1BlockFun lam₂ B) :=
  (continuous_coe_real_ereal.comp
    (continuous_const.mul EuclideanSpace.continuous_l1Norm)).lowerSemicontinuous

/-- Convexity of the epigraph of `l1BlockFun lam₂ B` for `0 ≤ lam₂`. -/
theorem l1BlockFun_convex {p : ℕ} {lam₂ : ℝ} (hlam₂ : 0 ≤ lam₂) (B : Finset (Fin p)) :
    Convex ℝ {q : EuclideanSpace ℝ B × ℝ | l1BlockFun lam₂ B q.1 ≤ q.2} := by
  rintro ⟨x, rx⟩ hx ⟨y, ry⟩ hy s t hs ht hst
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, l1BlockFun_def, EReal.coe_le_coe_iff] at hx hy ⊢
  calc lam₂ * EuclideanSpace.l1Norm (s • x + t • y)
      ≤ lam₂ * (EuclideanSpace.l1Norm (s • x) + EuclideanSpace.l1Norm (t • y)) :=
        mul_le_mul_of_nonneg_left (EuclideanSpace.l1Norm_add_le _ _) hlam₂
    _ = s * (lam₂ * EuclideanSpace.l1Norm x) + t * (lam₂ * EuclideanSpace.l1Norm y) := by
        rw [EuclideanSpace.l1Norm_smul, EuclideanSpace.l1Norm_smul, abs_of_nonneg hs,
          abs_of_nonneg ht]; ring
    _ ≤ s * rx + t * ry :=
        add_le_add (mul_le_mul_of_nonneg_left hx hs) (mul_le_mul_of_nonneg_left hy ht)

private lemma l1BlockFun_parts_hyp {p : ℕ} {lam₂ : ℝ} (hlam₂ : 0 ≤ lam₂) :
    (∀ B ∈ (⊥ : Finpartition (Finset.univ : Finset (Fin p))).parts,
      TauCeti.IsProper (l1BlockFun lam₂ B)) ∧
    (∀ B ∈ (⊥ : Finpartition (Finset.univ : Finset (Fin p))).parts,
      LowerSemicontinuous (l1BlockFun lam₂ B)) ∧
    (∀ B ∈ (⊥ : Finpartition (Finset.univ : Finset (Fin p))).parts,
      Convex ℝ {q : EuclideanSpace ℝ B × ℝ | l1BlockFun lam₂ B q.1 ≤ q.2}) :=
  ⟨fun B _ ↦ l1BlockFun_isProper lam₂ B, fun B _ ↦ l1BlockFun_lsc lam₂ B,
    fun B _ ↦ l1BlockFun_convex hlam₂ B⟩

/-- Existence and uniqueness of the minimizer of `ℓ₁ + ℓ₂`-regularized logistic regression
§4 Eq. (6) (`0 < n`, `0 < lam₁`, `0 ≤ lam₂`), including the default choice `lam₁ = n⁻¹` and
binary labels `b i ∈ ({-1, 1} : Set ℝ)`. -/
theorem existsUnique_logisticL1L2_minimizer {n p : ℕ} (hn : 0 < n)
    (a : Fin n → EuclideanSpace ℝ (Fin p)) (b : Fin n → ℝ)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 ≤ lam₂) :
    ∃! xStar : EuclideanSpace ℝ (Fin p),
      IsMinOn (logisticL1L2Obj a b lam₁ lam₂) Set.univ xStar := by
  let L₁ := ∑ i : Fin n, (b i * ‖a i‖) ^ 2 / 4
  have hL₁ (i : Fin n) : (b i * ‖a i‖) ^ 2 / 4 ≤ L₁ :=
    Finset.single_le_sum (f := fun j : Fin n ↦ (b j * ‖a j‖) ^ 2 / 4)
      (fun _ _ ↦ by positivity) (Finset.mem_univ i)
  obtain ⟨hprop, hlsc, hconv⟩ := l1BlockFun_parts_hyp (p := p) hlam₂
  have huniq := existsUnique_opt_minimizer hn (hasLipschitzGrad_logisticL2Part a b hlam₁.le hL₁)
    hlam₁ (strongConvexOn_logisticL2Part hn a b lam₁)
    (isProper_blockSepFun ⊥ hprop)
    (lowerSemicontinuous_blockSepFun ⊥ (fun B hB _ ↦ (hprop B hB).ne_bot _) hlsc)
    (convex_epigraph_blockSepFun ⊥ (fun B hB _ ↦ (hprop B hB).ne_bot _) hconv)
  have hne_top (x : EuclideanSpace ℝ (Fin p)) :
      blockSepFun (⊥ : Finpartition (Finset.univ : Finset (Fin p))) (l1BlockFun lam₂) x ≠ ⊤ := by
    rw [blockSepFun_l1BlockFun]; exact EReal.coe_ne_top _
  have heq : {x : EuclideanSpace ℝ (Fin p) |
      blockSepFun (⊥ : Finpartition (Finset.univ : Finset (Fin p))) (l1BlockFun lam₂) x ≠ ⊤} =
      Set.univ := Set.eq_univ_iff_forall.2 hne_top
  obtain ⟨xStar, hxStar, hxUniq⟩ := huniq
  refine ⟨xStar, ?_, fun y hy ↦ hxUniq y ⟨hne_top y, ?_⟩⟩
  · dsimp only; rw [isMinOn_iff]; intro z _
    have hz := isMinOn_iff.1 hxStar.2 z (hne_top z)
    rwa [logisticL1L2Obj_eq_compositeObj hn ⊥, logisticL1L2Obj_eq_compositeObj hn ⊥] at hz
  · dsimp only at hy; rw [heq, isMinOn_iff]; intro z _
    have hz := isMinOn_iff.1 hy z (Set.mem_univ z)
    rwa [← logisticL1L2Obj_eq_compositeObj hn ⊥, ← logisticL1L2Obj_eq_compositeObj hn ⊥] at hz

/-- Under binary labels `b i ∈ {-1, 1}`, each `logisticL2Part a b lam₁ i` is
`(L₁ + lam₁)`-smooth whenever `‖a i‖ ^ 2 / 4 ≤ L₁`. -/
theorem hasLipschitzGrad_logisticL2Part_binary {n p : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin p)) (b : Fin n → ℝ)
    (hb : ∀ i : Fin n, b i ∈ ({-1, 1} : Set ℝ)) {L₁ lam₁ : ℝ} (hlam₁ : 0 ≤ lam₁)
    (hL₁ : ∀ i : Fin n, ‖a i‖ ^ 2 / 4 ≤ L₁) (i : Fin n) :
    TauCeti.HasLipschitzGrad (L₁ + lam₁) (logisticL2Part a b lam₁ i)
      (logisticL2Grad a b lam₁ i) := by
  refine hasLipschitzGrad_logisticL2Part a b hlam₁ (fun j ↦ ?_) i
  rcases hb j with hj | hj
  · rw [hj]; nlinarith [hL₁ j, sq_nonneg ‖a j‖]
  · rw [hj]; nlinarith [hL₁ j, sq_nonneg ‖a j‖]

/-- Specialization of `existsUnique_logisticL1L2_minimizer` to the paper's experimental setting
`λ₁ = n⁻¹` and `b i ∈ ({-1, 1} : Set ℝ)` (§4 Eq. (6)), using the binary-label smoothness
rate `(∑ i, ‖a i‖ ^ 2 / 4) + n⁻¹`. -/
theorem existsUnique_logisticL1L2_paper_minimizer {n p : ℕ} (hn : 0 < n)
    (a : Fin n → EuclideanSpace ℝ (Fin p)) (b : Fin n → ℝ)
    (hb : ∀ i : Fin n, b i ∈ ({-1, 1} : Set ℝ)) {lam₂ : ℝ} (hlam₂ : 0 ≤ lam₂) :
    ∃! xStar : EuclideanSpace ℝ (Fin p),
      IsMinOn (logisticL1L2Obj a b (n : ℝ)⁻¹ lam₂) Set.univ xStar := by
  have hlam₁ : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hn)
  let L₁ := ∑ i : Fin n, ‖a i‖ ^ 2 / 4
  have hL₁ (i : Fin n) : ‖a i‖ ^ 2 / 4 ≤ L₁ :=
    Finset.single_le_sum (f := fun j : Fin n ↦ ‖a j‖ ^ 2 / 4)
      (fun _ _ ↦ by positivity) (Finset.mem_univ i)
  obtain ⟨hprop, hlsc, hconv⟩ := l1BlockFun_parts_hyp (p := p) hlam₂
  have huniq := existsUnique_opt_minimizer hn
    (hasLipschitzGrad_logisticL2Part_binary a b hb hlam₁.le hL₁)
    hlam₁ (strongConvexOn_logisticL2Part hn a b (n : ℝ)⁻¹)
    (isProper_blockSepFun ⊥ hprop)
    (lowerSemicontinuous_blockSepFun ⊥ (fun B hB _ ↦ (hprop B hB).ne_bot _) hlsc)
    (convex_epigraph_blockSepFun ⊥ (fun B hB _ ↦ (hprop B hB).ne_bot _) hconv)
  have hne_top (x : EuclideanSpace ℝ (Fin p)) :
      blockSepFun (⊥ : Finpartition (Finset.univ : Finset (Fin p))) (l1BlockFun lam₂) x ≠ ⊤ := by
    rw [blockSepFun_l1BlockFun]; exact EReal.coe_ne_top _
  have heq : {x : EuclideanSpace ℝ (Fin p) |
      blockSepFun (⊥ : Finpartition (Finset.univ : Finset (Fin p))) (l1BlockFun lam₂) x ≠ ⊤} =
      Set.univ := Set.eq_univ_iff_forall.2 hne_top
  obtain ⟨xStar, hxStar, hxUniq⟩ := huniq
  refine ⟨xStar, ?_, fun y hy ↦ hxUniq y ⟨hne_top y, ?_⟩⟩
  · dsimp only; rw [isMinOn_iff]; intro z _
    have hz := isMinOn_iff.1 hxStar.2 z (hne_top z)
    rwa [logisticL1L2Obj_eq_compositeObj hn ⊥, logisticL1L2Obj_eq_compositeObj hn ⊥] at hz
  · dsimp only at hy; rw [heq, isMinOn_iff]; intro z _
    have hz := isMinOn_iff.1 hy z (Set.mem_univ z)
    rwa [← logisticL1L2Obj_eq_compositeObj hn ⊥, ← logisticL1L2Obj_eq_compositeObj hn ⊥] at hz

end LogisticRegression

/-! ### Appendix E Implementation details (`α₀ = 0`, exact `ℓ₂` reg., scalar factorization) -/

section AppendixEImplementation

/-- **Appendix E ("Initialization").** Zero initialization `α₀ = 0` satisfies the memory
support condition for every `g` and produces the exact SGD step `sparseGradEst P g i x 0 = g i x`
before memory terms are updated. -/
theorem sparseGradEst_zero_alpha {n p : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin p)))
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (i : Fin n) (x : EuclideanSpace ℝ (Fin p)) :
    (∀ j : Fin n, ∀ b : Fin p, b ∉ gradSupport g j →
        (0 : Fin n → EuclideanSpace ℝ (Fin p)) j b = 0) ∧
      sparseGradEst P g i x 0 = g i x := by
  refine ⟨fun _ _ _ ↦ rfl, ?_⟩
  simp [sparseGradEst_apply]

/-- First `(SPS)` step at `α₀ = 0` uses the exact stochastic proximal gradient step with `g i x`. -/
theorem spsStep_zero_alpha_fst {n p : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin p)))
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hBlock : ∀ B : Finset (Fin p), EuclideanSpace ℝ B → EReal)
    (γ : ℝ≥0) (i : Fin n) (x : EuclideanSpace ℝ (Fin p)) :
    (spsStep P g hBlock γ i (x, 0)).1 =
      TauCeti.proximalMap (reweightedReg P g hBlock i) γ (x - (γ : ℝ) • g i x) := by
  rw [spsStep_fst, (sparseGradEst_zero_alpha P g i x).2]

/-- **Appendix E ("Exact regularization").** Exact `ℓ₂` regularization gradient
estimator `v_i = ∇f_i(x) - β_i + D_i (β̄ + λ x)` storing only sparse memory terms `β_i` of `g₀`.
-/
def exactRegSparseGradEst {n p : ℕ} (P : Finpartition (Finset.univ : Finset (Fin p)))
    (g₀ : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (lam : ℝ) (i : Fin n) (x : EuclideanSpace ℝ (Fin p))
    (β : Fin n → EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  g₀ i x - β i + reweightedBlockMap P g₀ i ((n : ℝ)⁻¹ • ∑ j : Fin n, β j + lam • x)

/-- Defining formula for `exactRegSparseGradEst`. -/
theorem exactRegSparseGradEst_def {n p : ℕ} (P : Finpartition (Finset.univ : Finset (Fin p)))
    (g₀ : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (lam : ℝ) (i : Fin n) (x : EuclideanSpace ℝ (Fin p))
    (β : Fin n → EuclideanSpace ℝ (Fin p)) :
    exactRegSparseGradEst P g₀ lam i x β =
      g₀ i x - β i + reweightedBlockMap P g₀ i ((n : ℝ)⁻¹ • ∑ j : Fin n, β j + lam • x) :=
  (rfl)

/-- **Appendix E ("Exact regularization").** `exactRegSparseGradEst` is an unbiased estimator of
`∇f₀(x) + λ • x` and remains supported on `extSupport P g₀ i` whenever `β i` is. -/
theorem exactRegSparseGradEst_unbiased_and_sparse {n p : ℕ} (hn : 0 < n)
    (P : Finpartition (Finset.univ : Finset (Fin p)))
    (g₀ : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hcnt : ∀ B ∈ P.parts, 0 < blockCount P g₀ B) (lam : ℝ) (x : EuclideanSpace ℝ (Fin p))
    (β : Fin n → EuclideanSpace ℝ (Fin p)) :
    (n : ℝ)⁻¹ • ∑ i : Fin n, exactRegSparseGradEst P g₀ lam i x β =
        TauCeti.finiteSumGrad (fun i z ↦ g₀ i z + lam • z) x ∧
      ∀ i : Fin n, blockProj (extSupport P g₀ i) (β i) = β i →
        blockProj (extSupport P g₀ i) (exactRegSparseGradEst P g₀ lam i x β) =
          exactRegSparseGradEst P g₀ lam i x β := by
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.2 hn).ne'
  refine ⟨?_, fun i hβ ↦ ?_⟩
  · simp_rw [exactRegSparseGradEst_def, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      smul_add, smul_sub, lemma_unbiasedness_map hn P g₀ hcnt, ← TauCeti.finiteSumGrad_def]
    rw [TauCeti.finiteSumGrad_def, TauCeti.finiteSumGrad_def, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_add,
      smul_smul, inv_mul_cancel₀ hn0, one_smul]
    abel
  · rw [exactRegSparseGradEst_def, blockProj_add, blockProj_sub, blockProj_extSupport_grad,
      hβ, blockProj_reweightedBlockMap]

/-- **Appendix E ("Storage of memory terms").** Scalar gradient factorization for linear
losses `f_i(x) = ℓ_i(⟪a_i, x⟫)` (`∇f_i(x) = ℓ_i'(⟪a_i, x⟫) • a_i`) and sparsity inheritance
`gradSupport g i ⊆ {b | a i b ≠ 0}`. -/
theorem hasFDerivAt_linearLoss {n p : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin p)) (ℓ ℓ' : Fin n → ℝ → ℝ)
    (hℓ : ∀ i : Fin n, ∀ s : ℝ, HasDerivAt (ℓ i) (ℓ' i s) s) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin p)) :
    HasFDerivAt (fun z ↦ ℓ i ⟪a i, z⟫_ℝ) (innerSL ℝ ((ℓ' i ⟪a i, x⟫_ℝ) • a i)) x := by
  have hfd := (hℓ i ⟪a i, x⟫_ℝ).comp_hasFDerivAt x (innerSL ℝ (a i)).hasFDerivAt
  refine hfd.congr_fderiv ?_; ext v; simp [innerSL_apply_apply]

/-- Under the scalar gradient factorization of Appendix E ("Storage of memory terms"), every
coordinate in `gradSupport g i` has `a i b ≠ 0` (so `extSupport ⊥ g i` is a subset of the support
of `a i`). -/
theorem gradSupport_linearLoss_subset {n p : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin p)) (c : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hg : ∀ i x, g i x = c i x • a i) (i : Fin n) (b : Fin p) :
    (b ∈ gradSupport g i → a i b ≠ 0) ∧
      (({b} : Finset (Fin p)) ∈ extSupport ⊥ g i → a i b ≠ 0) := by
  have h1 : b ∈ gradSupport g i → a i b ≠ 0 := fun hb ha0 ↦ by
    obtain ⟨x, hgx⟩ := (mem_gradSupport_iff g i b).1 hb
    exact hgx (by rw [hg i x, PiLp.smul_apply, smul_eq_mul, ha0, mul_zero])
  exact ⟨h1, fun hb ↦ h1 ((extSupport_bot_iff_gradSupport g i b).1 hb)⟩

end AppendixEImplementation

/-! ### Multi-block `AsyncSchedule` and joint non-vacuity witnesses -/

section MultiBlockAsyncAndWitnesses

private def lastMatch {n : ℕ} (idx : ℕ → Fin n) (i : Fin n) : ℕ → Option ℕ
  | 0 => none
  | k + 1 => if idx k = i then some k else lastMatch idx i k

private lemma lastMatch_lt {n : ℕ} {idx : ℕ → Fin n} {i : Fin n} {m u : ℕ}
    (hm : lastMatch idx i m = some u) : u < m := by
  induction m with
  | zero => simp [lastMatch] at hm
  | succ k ih =>
    dsimp only [lastMatch] at hm
    by_cases h : idx k = i
    · simp only [h, ↓reduceIte] at hm; cases hm; exact Nat.lt_succ_self _
    · simp only [h, ↓reduceIte] at hm; exact Nat.lt_succ_of_lt (ih hm)

private lemma lastMatch_spec {n : ℕ} {idx : ℕ → Fin n} {i : Fin n} {m u : ℕ}
    (hm : lastMatch idx i m = some u) : idx u = i ∧ ∀ v, u < v → v < m → idx v ≠ i := by
  induction m with
  | zero => simp [lastMatch] at hm
  | succ k ih =>
    dsimp only [lastMatch] at hm
    by_cases h : idx k = i
    · simp only [h, ↓reduceIte] at hm; cases hm; exact ⟨h, fun v huv hvk ↦ by omega⟩
    · simp only [h, ↓reduceIte] at hm
      obtain ⟨hu, hall⟩ := ih hm
      refine ⟨hu, fun v huv hvk ↦ ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hvk) with hlt | rfl
      exacts [hall v huv hlt, h]

private lemma lastMatch_none_spec {n : ℕ} {idx : ℕ → Fin n} {i : Fin n} {m : ℕ}
    (hm : lastMatch idx i m = none) : ∀ v < m, idx v ≠ i := by
  induction m with
  | zero => intro v hv; omega
  | succ k ih =>
    dsimp only [lastMatch] at hm
    by_cases h : idx k = i
    · simp only [h, ↓reduceIte] at hm; cases hm
    · simp only [h, ↓reduceIte] at hm
      intro v hv
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hv) with hlt | rfl
      exacts [ih hm v hlt, h]

private lemma measurable_lastMatch {n t : ℕ} (i : Fin n) :
    ∀ m : ℕ, m ≤ t →
      Measurable[TauCeti.Probability.blockSigma (fun k (ω : ℕ → Fin n) ↦ ω k) {k | k < t}]
        (fun ω ↦ lastMatch (fun k ↦ ω k) i m) := by
  intro m hm
  induction m with
  | zero => exact measurable_const
  | succ k ih =>
    have hk_meas : Measurable[TauCeti.Probability.blockSigma
        (fun k (ω : ℕ → Fin n) ↦ ω k) {k | k < t}] (fun ω : ℕ → Fin n ↦ ω k) :=
      TauCeti.Probability.measurable_blockSigma_of_mem (Z := fun j (ω : ℕ → Fin n) ↦ ω j) hm
    let _ := TauCeti.Probability.blockSigma (fun k (ω : ℕ → Fin n) ↦ ω k) {k | k < t}
    have hset : MeasurableSet {ω : ℕ → Fin n | ω k = i} :=
      hk_meas (measurableSet_singleton i)
    exact Measurable.ite hset measurable_const (ih (Nat.le_of_lt hm))

/-- Canonical non-trivial multi-block `AsyncSchedule` on `(ℕ → Fin n, spsMeasure n)` for any
`0 < n`, `p`, `τ`: updates with odd coordinates experience delayed writes until `u + τ + 1`
(producing inconsistent reads when `τ ≥ 1`, `p ≥ 2`), while `alphaSrc` reads the latest completed
write timestamp `lastMatch (t - τ)` from memory. -/
def multiBlockAsyncSchedule {n : ℕ} (hn : 0 < n) (p τ : ℕ) :
    AsyncSchedule (ℕ → Fin n) (spsMeasure n) n p τ where
  ℱ :=
    { seq := fun t ↦ TauCeti.Probability.blockSigma (fun k (ω : ℕ → Fin n) ↦ ω k) {k | k < t}
      mono' := fun _ _ hij ↦ TauCeti.Probability.blockSigma_mono fun _ hk ↦ lt_of_lt_of_le hk hij
      le' := fun t ↦ TauCeti.Probability.blockSigma_le {k | k < t} fun k _ ↦
        measurable_pi_apply k }
  idx t ω := ω t
  xWritten _ t u b := decide (u + τ + 1 ≤ t ∨ (u < t ∧ b.1 % 2 = 0))
  alphaSrc ω t i _ := lastMatch (fun k ↦ ω k) i (t - τ)
  idx_measurable t := measurable_pi_apply t
  idx_adapted_succ t :=
    TauCeti.Probability.measurable_blockSigma_of_mem (Z := fun k (ω : ℕ → Fin n) ↦ ω k)
      (Nat.lt_succ_self t)
  idx_iIndepFun := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [spsMeasure_def]
    exact ProbabilityTheory.iIndepFun_infinitePi (X := fun _ (x : Fin n) ↦ x) fun _ ↦ measurable_id
  idx_law t := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [spsMeasure_def, Measure.infinitePi_map_eval]
  idx_tail_indep t := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [spsMeasure_def]
    exact (TauCeti.Probability.indep_blockSigma_of_disjoint
      (ProbabilityTheory.iIndepFun_infinitePi (X := fun _ (x : Fin n) ↦ x) fun _ ↦ measurable_id)
      (fun k ↦ measurable_pi_apply k)
      (Set.disjoint_left.2 fun _ h1 h2 ↦ by
        simp only [Set.mem_ofPred_eq] at h1 h2; omega)).symm
  xWritten_measurable _ _ _ := measurable_const
  alphaSrc_measurable t i _ := measurable_lastMatch i (t - τ) (Nat.sub_le t τ)
  xWritten_of_le _ _ _ _ htu := decide_eq_true (Or.inl htu)
  alphaSrc_lt _ t _ _ _ h := (lastMatch_lt h).trans_le (Nat.sub_le t τ)
  alphaSrc_eq_some_spec _ t _ _ _ h := by
    obtain ⟨hu, hall⟩ := lastMatch_spec h
    exact ⟨hu, fun v huv hvt ↦ hall v (by omega) (by omega)⟩
  alphaSrc_eq_none_spec _ t _ _ h v hvt := lastMatch_none_spec h v (by omega)

private def coordOf {n : ℕ} (i : Fin n) : Fin 100 :=
  ⟨i.1 % 100, Nat.mod_lt _ (by norm_num)⟩

private def fQuadMod (n : ℕ) (i : Fin n) (x : EuclideanSpace ℝ (Fin 100)) : ℝ :=
  (1 / 2 : ℝ) * (x (coordOf i)) ^ 2

private def gQuadMod (n : ℕ) (i : Fin n) (x : EuclideanSpace ℝ (Fin 100)) :
    EuclideanSpace ℝ (Fin 100) :=
  WithLp.toLp 2 fun c ↦ if c = coordOf i then x c else 0

private lemma gQuadMod_apply (n : ℕ) (i : Fin n) (x : EuclideanSpace ℝ (Fin 100))
    (c : Fin 100) : gQuadMod n i x c = if c = coordOf i then x c else 0 := rfl

private lemma fQuadMod_convex (n : ℕ) (i : Fin n) :
    ConvexOn ℝ Set.univ (fQuadMod n i) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [fQuadMod, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h1 : (a * x (coordOf i) + b * y (coordOf i)) ^ 2 ≤
      a * (x (coordOf i)) ^ 2 + b * (y (coordOf i)) ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x (coordOf i) - y (coordOf i)))]
  linarith

private lemma fQuadMod_smooth (n : ℕ) (i : Fin n) :
    TauCeti.HasLipschitzGrad 1 (fQuadMod n i) (gQuadMod n i) := by
  refine TauCeti.hasLipschitzGrad_iff.2 ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
  · let e : EuclideanSpace ℝ (Fin 100) :=
      WithLp.toLp 2 fun c ↦ if c = coordOf i then (1 : ℝ) else 0
    have he_inner (z : EuclideanSpace ℝ (Fin 100)) : ⟪e, z⟫_ℝ = z (coordOf i) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_eq_single (coordOf i)]
      · simp [e]
      · intro c _ hc; simp [e, hc]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have hproj : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 100) ↦ z (coordOf i))
        (innerSL ℝ e) x := by
      refine (innerSL ℝ e).hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
      simp [innerSL_apply_apply, he_inner z]
    have hsq := (hproj.pow 2).const_mul (1 / 2 : ℝ)
    refine hsq.congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      innerSL_apply_apply, he_inner v]
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_eq_single (coordOf i)]
    · simp [gQuadMod_apply]; ring
    · intro c _ hc; simp [gQuadMod_apply, hc]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Finset.sum_eq_single (coordOf i)]
    · simp only [PiLp.sub_apply, gQuadMod_apply, ↓reduceIte]
      exact Finset.single_le_sum (f := fun c : Fin 100 ↦ ‖x c - y c‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (coordOf i))
    · intro c _ hc; simp [gQuadMod_apply, hc]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot

private def finProdEquiv100 {n m : ℕ} (hn : n = 100 * m) : Fin m × Fin 100 ≃ Fin n where
  toFun q := ⟨100 * q.1.1 + q.2.1, by omega⟩
  invFun i := (⟨i.1 / 100, by omega⟩, ⟨i.1 % 100, Nat.mod_lt _ (by norm_num)⟩)
  left_inv q := Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  right_inv i := Fin.ext (by dsimp; omega)

private lemma coordOf_finProdEquiv100 {n m : ℕ} (hn : n = 100 * m) (q : Fin m × Fin 100) :
    coordOf (finProdEquiv100 hn q) = q.2 := by
  apply Fin.ext; change (100 * q.1.1 + q.2.1) % 100 = q.2.1; omega

private lemma finiteSumObj_fQuadMod {n m : ℕ} (hm : 0 < m) (hn : n = 100 * m)
    (x : EuclideanSpace ℝ (Fin 100)) :
    TauCeti.finiteSumObj (fQuadMod n) x = ((1 / 100 : ℝ) / 2) * ‖x‖ ^ 2 := by
  have hm0 : (m : ℝ) ≠ 0 := (Nat.cast_pos.2 hm).ne'
  rw [TauCeti.finiteSumObj_def, ← Equiv.sum_comp (finProdEquiv100 hn)]
  simp_rw [fQuadMod, coordOf_finProdEquiv100, Fintype.sum_prod_type, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  have hnorm : ∑ c : Fin 100, (x c) ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun c _ ↦ by simp
  rw [hnorm, hn, Nat.cast_mul, Nat.cast_ofNat]
  field_simp [hm0]

private lemma strongConvexOn_fQuadMod {n m : ℕ} (hm : 0 < m) (hn : n = 100 * m) :
    StrongConvexOn Set.univ (1 / 100 : ℝ) (TauCeti.finiteSumObj (fQuadMod n)) := by
  rw [strongConvexOn_iff_convex, show (fun x : EuclideanSpace ℝ (Fin 100) ↦
    TauCeti.finiteSumObj (fQuadMod n) x - (1 / 100 : ℝ) / 2 * ‖x‖ ^ 2) = fun _ ↦ 0 from
    funext fun x ↦ by rw [finiteSumObj_fQuadMod hm hn x]; ring]
  exact convexOn_const 0 convex_univ

private lemma gradSupport_gQuadMod (n : ℕ) (i : Fin n) :
    gradSupport (gQuadMod n) i = {coordOf i} := by
  ext c; rw [mem_gradSupport_iff, Finset.mem_singleton]
  refine ⟨fun ⟨x, hne⟩ ↦ by_contra fun hnc ↦ hne (by simp [gQuadMod_apply, hnc]), ?_⟩
  rintro rfl; exact ⟨WithLp.toLp 2 (fun _ ↦ 1), by simp [gQuadMod_apply]⟩

private lemma extSupport_bot_gQuadMod (n : ℕ) (i : Fin n) :
    extSupport ⊥ (gQuadMod n) i = {{coordOf i}} := by
  ext B; rw [Finset.mem_singleton, mem_extSupport_iff_gradSupport, Finpartition.mem_bot_iff]
  refine ⟨fun ⟨⟨c, _, hB⟩, d, hd, hdg⟩ ↦ ?_, fun hB ↦ ?_⟩
  · subst hB; rw [Finset.mem_singleton] at hd; subst hd
    rw [gradSupport_gQuadMod, Finset.mem_singleton] at hdg; rw [hdg]
  · subst hB; exact ⟨⟨coordOf i, Finset.mem_univ _, rfl⟩, coordOf i,
      Finset.mem_singleton_self _, by simp [gradSupport_gQuadMod]⟩

private lemma blockCount_bot_gQuadMod {n m : ℕ} (hn : n = 100 * m) {B : Finset (Fin 100)}
    (hB : B ∈ (⊥ : Finpartition (Finset.univ : Finset (Fin 100))).parts) :
    blockCount ⊥ (gQuadMod n) B = m := by
  obtain ⟨c, _, rfl⟩ := Finpartition.mem_bot_iff.1 hB
  have heq : (Finset.univ.filter fun i : Fin n ↦
      ({c} : Finset (Fin 100)) ∈ extSupport ⊥ (gQuadMod n) i) =
      (Finset.univ.filter fun q : Fin m × Fin 100 ↦ q.2 = c).map
        (finProdEquiv100 hn).toEmbedding := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.coe_toEmbedding]
    rw [extSupport_bot_gQuadMod, Finset.mem_singleton, Finset.singleton_inj]
    refine ⟨fun h ↦ ⟨(finProdEquiv100 hn).symm i, by
      rw [← coordOf_finProdEquiv100 hn ((finProdEquiv100 hn).symm i),
        Equiv.apply_symm_apply]; exact h.symm, Equiv.apply_symm_apply _ _⟩,
      fun ⟨q, hqc, hqi⟩ ↦ ?_⟩
    rw [← hqi, coordOf_finProdEquiv100, hqc]
  rw [blockCount_def, heq, Finset.card_map]
  have hprod : (Finset.univ.filter fun q : Fin m × Fin 100 ↦ q.2 = c) =
      (Finset.univ : Finset (Fin m)) ×ˢ {c} := by
    ext ⟨q₁, q₂⟩; simp [eq_comm]
  rw [hprod, Finset.card_product, Finset.card_fin, Finset.card_singleton, mul_one]

private lemma sparsityDelta_bot_gQuadMod {n m : ℕ} (hm : 0 < m) (hn : n = 100 * m) :
    sparsityDelta ⊥ (gQuadMod n) = 1 / 100 := by
  have hm0 : (m : ℝ) ≠ 0 := (Nat.cast_pos.2 hm).ne'
  have hP : (⊥ : Finpartition (Finset.univ : Finset (Fin 100))).parts.Nonempty :=
    ⟨{0}, Finpartition.mem_bot_iff.2 ⟨0, Finset.mem_univ _, rfl⟩⟩
  rw [sparsityDelta_of_nonempty hP]
  have hsup : (⊥ : Finpartition (Finset.univ : Finset (Fin 100))).parts.sup' hP
      (blockCount ⊥ (gQuadMod n)) = m :=
    le_antisymm (Finset.sup'_le hP _ fun B hB ↦ (blockCount_bot_gQuadMod hn hB).le)
      ((blockCount_bot_gQuadMod hn hP.choose_spec).symm.trans_le
        (Finset.le_sup' (blockCount ⊥ (gQuadMod n)) hP.choose_spec))
  rw [hsup, hn, Nat.cast_mul, Nat.cast_ofNat]; field_simp [hm0]

private lemma optMinimizer_quadMod_l1 {n m : ℕ} (hm : 0 < m) (hn : n = 100 * m) :
    optMinimizer (fQuadMod n) (blockSepFun ⊥ (l1BlockFun 1)) = 0 := by
  have hc (x : EuclideanSpace ℝ (Fin 100)) :
      TauCeti.compositeObj (TauCeti.finiteSumObj (fQuadMod n))
        (blockSepFun ⊥ (l1BlockFun 1)) x =
      (1 / 100 : ℝ) / 2 * ‖x‖ ^ 2 + EuclideanSpace.l1Norm x := by
    rw [TauCeti.compositeObj_def, finiteSumObj_fQuadMod hm hn x, blockSepFun_l1BlockFun,
      EReal.toReal_coe, one_mul]
  have h0_min : IsMinOn (TauCeti.compositeObj (TauCeti.finiteSumObj (fQuadMod n))
      (blockSepFun ⊥ (l1BlockFun 1)))
      {x | blockSepFun (⊥ : Finpartition (Finset.univ : Finset (Fin 100)))
        (l1BlockFun 1) x ≠ ⊤} 0 := by
    rw [isMinOn_iff]; intro z _
    rw [hc 0, hc z, norm_zero, zero_pow two_ne_zero, mul_zero, EuclideanSpace.l1Norm_zero,
      add_zero]
    exact add_nonneg (by positivity) (EuclideanSpace.l1Norm_nonneg z)
  obtain ⟨hprop, hlsc, hconv⟩ := l1BlockFun_parts_hyp (p := 100) zero_le_one
  have huniq := existsUnique_opt_minimizer (by omega : 0 < n)
    (fQuadMod_smooth n) (by norm_num : (0 : ℝ) < 1 / 100) (strongConvexOn_fQuadMod hm hn)
    (isProper_blockSepFun ⊥ hprop)
    (lowerSemicontinuous_blockSepFun ⊥ (fun B hB _ ↦ (hprop B hB).ne_bot _) hlsc)
    (convex_epigraph_blockSepFun ⊥ (fun B hB _ ↦ (hprop B hB).ne_bot _) hconv)
  refine huniq.unique (optMinimizer_spec huniq.exists) ⟨?_, h0_min⟩
  rw [blockSepFun_l1BlockFun]; exact EReal.coe_ne_top _

/-- Explicit witness of inconsistent reads (`asyncReadIterate ≠ asyncVirtualIterate`) at `t = 1`
under `multiBlockAsyncSchedule` on the non-degenerate 100-block `ℓ₁`-regularized quadratic
model with `n = 100`, `p = 100`, `τ = 1`, and `x₀ = (1, ..., 1)`. -/
theorem exists_asyncReadIterate_ne_virtualIterate :
    ∃ (n p τ : ℕ) (sched : AsyncSchedule (ℕ → Fin n) (spsMeasure n) n p τ)
      (P : Finpartition (Finset.univ : Finset (Fin p)))
      (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
      (hBlock : ∀ B : Finset (Fin p), EuclideanSpace ℝ B → EReal) (γ : ℝ≥0)
      (x₀ : EuclideanSpace ℝ (Fin p)) (α₀ : Fin n → EuclideanSpace ℝ (Fin p))
      (ω : ℕ → Fin n) (t : ℕ),
      0 < n ∧ 0 < τ ∧ 2 ≤ p ∧
      asyncReadIterate sched P g hBlock γ x₀ α₀ ω t ≠
        asyncVirtualIterate sched P g hBlock γ x₀ α₀ ω t := by
  let x₀ : EuclideanSpace ℝ (Fin 100) := WithLp.toLp 2 (fun _ : Fin 100 ↦ (1 : ℝ))
  let γ : ℝ≥0 := ⟨1 / 36, by norm_num⟩
  let sched := multiBlockAsyncSchedule (by norm_num : 0 < 100) 100 1
  let ω : ℕ → Fin 100 := fun _ ↦ 1
  refine ⟨100, 100, 1, sched, ⊥, gQuadMod 100, l1BlockFun 1, γ, x₀, 0, ω, 1,
    by norm_num, one_pos, by norm_num, ?_⟩
  intro heq
  have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 100) ↦ z 1) heq
  have hread : asyncReadIterate sched ⊥ (gQuadMod 100) (l1BlockFun 1) γ x₀ 0 ω 1 1 = 1 := by
    rw [asyncReadIterate_apply, Finset.range_one, Finset.sum_singleton]
    have hxw : sched.xWritten ω 1 0 1 = false := by
      simp [sched, multiBlockAsyncSchedule]
    simp [hxw, x₀]
  have hgm : asyncGradMapping sched ⊥ (gQuadMod 100) (l1BlockFun 1) γ x₀ 0 ω 0 1 ≠ 0 := by
    obtain ⟨hprop, hlsc, hconv⟩ := l1BlockFun_parts_hyp (p := 100) zero_le_one
    have hγ_val : (γ : ℝ) = 1 / 36 := rfl
    have hγ_pos : 0 < γ := NNReal.coe_pos.1 (by rw [hγ_val]; norm_num)
    rw [asyncGradMapping_apply, sparseGradMapping_of_pos _ _ _ hγ_pos, PiLp.smul_apply,
      smul_eq_mul, PiLp.sub_apply, asyncReadIterate_zero]
    have hidx0 : sched.idx 0 ω = 1 := rfl
    have h1mem : ({1} : Finset (Fin 100)) ∈ extSupport ⊥ (gQuadMod 100) (sched.idx 0 ω) := by
      rw [hidx0, extSupport_bot_gQuadMod, show coordOf (1 : Fin 100) = 1 from rfl,
        Finset.mem_singleton]
    have hres := congrArg (fun z : EuclideanSpace ℝ ({1} : Finset (Fin 100)) ↦
      z ⟨1, Finset.mem_singleton_self 1⟩)
      (blockRestrict_proximalMap_reweightedReg_of_mem ⊥ (gQuadMod 100) hprop hlsc hconv
        hγ_pos (sched.idx 0 ω)
        (x₀ - (γ : ℝ) • asyncGradEst sched ⊥ (gQuadMod 100) (l1BlockFun 1) γ x₀ 0 ω 0) h1mem)
    simp only [blockRestrict_apply] at hres
    have hw : blockWeight ⊥ (gQuadMod 100) ({1} : Finset (Fin 100)) = 100 := by
      rw [blockWeight_def, blockCount_bot_gQuadMod (n := 100) (m := 1) rfl
        (Finpartition.mem_bot_iff.2 ⟨1, Finset.mem_univ _, rfl⟩)]; norm_num
    have hsub : x₀ 1 - (γ : ℝ) *
        asyncGradEst sched ⊥ (gQuadMod 100) (l1BlockFun 1) γ x₀ 0 ω 0 1 = 35 / 36 := by
      have ha0 : asyncAlphaRead sched ⊥ (gQuadMod 100) (l1BlockFun 1) γ x₀ 0 ω 0 = 0 := by
        ext i b; rw [asyncAlphaRead_apply]; split_ifs
        · simp [sched, multiBlockAsyncSchedule, lastMatch]
        · rfl
      rw [asyncGradEst_apply, ha0, sparseGradEst_apply, PiLp.add_apply, PiLp.sub_apply,
        Pi.zero_apply, PiLp.zero_apply, sub_zero]
      have hre0 :
          reweightedBlockMap ⊥ (gQuadMod 100) 1
            (((100 : ℕ) : ℝ)⁻¹ • ∑ j : Fin 100, (0 : Fin 100 → EuclideanSpace ℝ (Fin 100)) j) =
            0 := by simp
      rw [hidx0, hre0, PiLp.zero_apply, add_zero, gQuadMod_apply,
        show coordOf (1 : Fin 100) = 1 from rfl, ite_eq_left_iff.2 fun h ↦ absurd rfl h, hγ_val]
      norm_num [x₀]
    let bwNN : ℝ≥0 :=
      ⟨blockWeight ⊥ (gQuadMod 100) ({1} : Finset (Fin 100)), blockWeight_nonneg _ _ _⟩
    let δ : ℝ≥0 := bwNN * γ
    have hδ_val : (δ : ℝ) = 100 / 36 := by
      rw [show (δ : ℝ) = blockWeight ⊥ (gQuadMod 100) ({1} : Finset (Fin 100)) * (γ : ℝ) from
        rfl, hw, hγ_val]
      norm_num
    have hδ_pos : 0 < δ := NNReal.coe_pos.1 (by rw [hδ_val]; norm_num)
    have hprox_val : TauCeti.proximalMap (l1BlockFun (p := 100) 1 {1}) δ
        (blockRestrict ({1} : Finset (Fin 100))
          (x₀ - (γ : ℝ) • asyncGradEst sched ⊥ (gQuadMod 100) (l1BlockFun 1) γ x₀ 0 ω 0))
        ⟨1, Finset.mem_singleton_self 1⟩ = 0 := by
      have hchar := (lemma_charac_prox (l1BlockFun_isProper (p := 100) 1 {1})
        (l1BlockFun_lsc (p := 100) 1 {1}) (l1BlockFun_convex (p := 100) zero_le_one {1})
        hδ_pos (blockRestrict ({1} : Finset (Fin 100))
          (x₀ - (γ : ℝ) • asyncGradEst sched ⊥ (gQuadMod 100) (l1BlockFun 1) γ x₀ 0 ω 0)) 0).2
      have hsub_mem : (δ : ℝ)⁻¹ • (blockRestrict ({1} : Finset (Fin 100))
            (x₀ - (γ : ℝ) • asyncGradEst sched ⊥ (gQuadMod 100) (l1BlockFun 1) γ x₀ 0 ω 0) - 0) ∈
          TauCeti.subdifferential (innerₗ _) (l1BlockFun (p := 100) 1 {1}) 0 := by
        rw [TauCeti.mem_subdifferential_iff]
        refine ⟨(l1BlockFun_isProper 1 {1}).ne_bot _, by simp [l1BlockFun_def], fun u ↦ ?_⟩
        rw [l1BlockFun_def, l1BlockFun_def, EuclideanSpace.l1Norm_zero, mul_zero, ← EReal.coe_add]
        simp only [sub_zero, innerₗ_apply_apply, EReal.coe_le_coe_iff]
        have hu_l1 : EuclideanSpace.l1Norm u = |u ⟨1, Finset.mem_singleton_self 1⟩| := by
          rw [EuclideanSpace.l1Norm_def,
            Finset.sum_eq_single ⟨1, Finset.mem_singleton_self 1⟩]
          · intro b _ hb
            exact absurd (Subtype.ext (Finset.mem_singleton.1 b.2)) hb
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        have hin : ⟪u, (δ : ℝ)⁻¹ • blockRestrict ({1} : Finset (Fin 100))
              (x₀ - (γ : ℝ) • asyncGradEst sched ⊥ (gQuadMod 100) (l1BlockFun 1) γ x₀ 0 ω 0)⟫_ℝ =
            ((100 / 36 : ℝ)⁻¹ * (35 / 36)) * u ⟨1, Finset.mem_singleton_self 1⟩ := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
            Finset.sum_eq_single ⟨1, Finset.mem_singleton_self 1⟩]
          · simp [hsub, hδ_val]
          · intro b _ hb
            exact absurd (Subtype.ext (Finset.mem_singleton.1 b.2)) hb
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        rw [zero_add, one_mul, hu_l1, hin]
        calc ((100 / 36 : ℝ)⁻¹ * (35 / 36)) * u ⟨1, Finset.mem_singleton_self 1⟩
            ≤ |((100 / 36 : ℝ)⁻¹ * (35 / 36)) * u ⟨1, Finset.mem_singleton_self 1⟩| :=
              le_abs_self _
          _ = (35 / 100 : ℝ) * |u ⟨1, Finset.mem_singleton_self 1⟩| := by
              rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (100 / 36)⁻¹ * (35 / 36))]
              norm_num
          _ ≤ |u ⟨1, Finset.mem_singleton_self 1⟩| :=
              mul_le_of_le_one_left (abs_nonneg _) (by norm_num)
      rw [← hchar hsub_mem]; rfl
    rw [show bwNN * γ = δ from rfl, hprox_val] at hres
    rw [hres, sub_zero, mul_ne_zero_iff]
    exact ⟨inv_ne_zero (NNReal.coe_pos.2 hγ_pos).ne', by norm_num [x₀]⟩
  have hvirt : asyncVirtualIterate sched ⊥ (gQuadMod 100) (l1BlockFun 1) γ x₀ 0 ω 1 1 ≠ 1 := by
    rw [asyncVirtualIterate_succ, asyncVirtualIterate_zero, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul]
    intro h2
    have h3 : (γ : ℝ) *
        asyncGradMapping sched ⊥ (gQuadMod 100) (l1BlockFun 1) γ x₀ 0 ω 0 1 = 0 := by
      have hx0 : x₀ 1 = 1 := rfl
      linarith
    rcases mul_eq_zero.1 h3 with h4 | h4
    · change (1 / 36 : ℝ) = 0 at h4; norm_num at h4
    · exact hgm h4
  exact hvirt (h1.symm.trans hread)

/-- Joint non-vacuity witness (`n = 100`, `p = 100`, `P = ⊥`, `h = ‖·‖₁`, `L = 1`, `μ = 1/100`,
`κ = 100 ≥ n`, `Δ = 1/100`, `τ = 1`, `x₀ = (1, ..., 1) ≠ 0 = x*`) proving that the hypotheses of
Theorem 1 (`rates_sparse_saga`), Theorem 2 (`prox_asaga_convergence`), Corollary 1 / Appendix C.2
Corollary 3 ill-conditioned (`prox_asaga_speedup_ill_cond`), and Corollary 1 / Appendix C.2
Corollary 3 universal (`prox_asaga_speedup_universal`) are
simultaneously satisfied on a non-degenerate multi-block nonsmooth composite instance with `C₀ > 0`
and `Ctilde₀ > 0`. -/
theorem witness_thm1_thm2_cor3_ill_cond_universal :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μM : Measure Ω) (n p τ : ℕ)
      (sched : AsyncSchedule Ω μM n p τ)
      (P : Finpartition (Finset.univ : Finset (Fin p))) (L μ : ℝ)
      (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
      (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
      (hBlock : ∀ B : Finset (Fin p), EuclideanSpace ℝ B → EReal)
      (γ₁ γ₂ : ℝ≥0) (x₀ : EuclideanSpace ℝ (Fin p)) (α₀ : Fin n → EuclideanSpace ℝ (Fin p)),
      0 < n ∧ 0 < p ∧ 0 < τ ∧ 0 < μ ∧ (n : ℝ) ≤ L / μ ∧ (τ : ℝ) ≤ 6 * (L / μ) ∧
      (∀ B ∈ P.parts, 0 < blockCount P g B) ∧
      (∀ i : Fin n, ConvexOn ℝ Set.univ (f i)) ∧
      (∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i)) ∧
      StrongConvexOn Set.univ μ (TauCeti.finiteSumObj f) ∧
      (∀ B ∈ P.parts, TauCeti.IsProper (hBlock B)) ∧
      (∀ B ∈ P.parts, LowerSemicontinuous (hBlock B)) ∧
      (∀ B ∈ P.parts, Convex ℝ {q : EuclideanSpace ℝ B × ℝ | hBlock B q.1 ≤ q.2}) ∧
      (τ : ℝ) ≤ 1 / (10 * Real.sqrt (sparsityDelta P g)) ∧
      (γ₁ : ℝ) = 1 / (5 * L) ∧ (γ₂ : ℝ) = 1 / (36 * L) ∧
      (∀ i : Fin n, blockProj (extSupport P g i) (α₀ i) = α₀ i) ∧
      (∀ i : Fin n, ∀ b : Fin p, b ∉ gradSupport g i → α₀ i b = 0) ∧
      let xStar := optMinimizer f (blockSepFun P hBlock)
      let κ : ℝ := L / μ
      let C₀ : ℝ := ‖x₀ - xStar‖ ^ 2 + (5 * L ^ 2)⁻¹ * ∑ i : Fin n, ‖α₀ i - g i xStar‖ ^ 2
      let Ctilde₀ : ℝ := (42 * (n : ℝ) * κ / (1 / 36)) *
        (‖x₀ - xStar‖ ^ 2 + ((1 / 36) / (2 * L ^ 2)) * ∑ i : Fin n, ‖α₀ i - g i xStar‖ ^ 2)
      x₀ ≠ xStar ∧ 0 < C₀ ∧ 0 < Ctilde₀ ∧
      (∀ t : ℕ, ∫ ω, ‖(spsRun P g hBlock γ₁ x₀ α₀ ω t).1 - xStar‖ ^ 2 ∂(spsMeasure n) ≤
          (1 - 1 / (5 * κ)) ^ t * C₀) ∧
      (∀ t : ℕ, ∫ ω, ‖asyncReadIterate sched P g hBlock γ₂ x₀ α₀ ω t - xStar‖ ^ 2 ∂μM ≤
          (1 - 1 / (180 * κ)) ^ t * Ctilde₀) ∧
      (∀ t : ℕ, ∫ ω, ‖asyncReadIterate sched P g hBlock γ₂ x₀ α₀ ω t - xStar‖ ^ 2 ∂μM ≤
          (1 - (1 / 180 : ℝ) * min ((n : ℝ)⁻¹) κ⁻¹) ^ t * Ctilde₀) := by
  let x₀ : EuclideanSpace ℝ (Fin 100) := WithLp.toLp 2 (fun _ : Fin 100 ↦ (1 : ℝ))
  let γ₁ : ℝ≥0 := ⟨1 / 5, by norm_num⟩
  let γ₂ : ℝ≥0 := ⟨1 / 36, by norm_num⟩
  let sched := multiBlockAsyncSchedule (by norm_num : 0 < 100) 100 1
  have hcnt : ∀ B ∈ (⊥ : Finpartition (Finset.univ : Finset (Fin 100))).parts,
      0 < blockCount ⊥ (gQuadMod 100) B := fun B hB ↦ by
    rw [blockCount_bot_gQuadMod (n := 100) (m := 1) rfl hB]; exact one_pos
  have hτ : ((1 : ℕ) : ℝ) ≤ 1 / (10 * Real.sqrt (sparsityDelta ⊥ (gQuadMod 100))) := by
    rw [sparsityDelta_bot_gQuadMod (n := 100) (m := 1) one_pos rfl,
      show (1 / 100 : ℝ) = (1 / 10) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 10)]
    norm_num
  obtain ⟨hprop, hlsc, hconv⟩ := l1BlockFun_parts_hyp (p := 100) zero_le_one
  have hγ₁ : (γ₁ : ℝ) = 1 / (5 * 1) := by rw [show (γ₁ : ℝ) = 1 / 5 from rfl]; norm_num
  have hγ₂ : (γ₂ : ℝ) = 1 / (36 * 1) := by rw [show (γ₂ : ℝ) = 1 / 36 from rfl]; norm_num
  have hzero_proj : ∀ i : Fin 100,
      blockProj (extSupport ⊥ (gQuadMod 100) i)
        ((0 : Fin 100 → EuclideanSpace ℝ (Fin 100)) i) =
      (0 : Fin 100 → EuclideanSpace ℝ (Fin 100)) i := fun _ ↦ by ext b; simp [blockProj_apply]
  refine ⟨ℕ → Fin 100, inferInstance, spsMeasure 100, 100, 100, 1, sched, ⊥, 1, 1 / 100,
    fQuadMod 100, gQuadMod 100, l1BlockFun 1, γ₁, γ₂, x₀, 0, by norm_num, by norm_num, one_pos,
    by norm_num, by norm_num, by norm_num, hcnt, fQuadMod_convex 100, fQuadMod_smooth 100,
    strongConvexOn_fQuadMod (n := 100) (m := 1) one_pos rfl, hprop, hlsc, hconv, hτ, hγ₁, hγ₂,
    hzero_proj, fun _ _ _ ↦ rfl, ?_⟩
  dsimp only
  have hopt := optMinimizer_quadMod_l1 (n := 100) (m := 1) one_pos rfl
  rw [hopt]
  have hx0_ne : x₀ ≠ 0 := fun h ↦ by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 100) ↦ z 0) h
    simp [x₀] at this
  have hx0_pos : 0 < ‖x₀ - 0‖ ^ 2 := by rw [sub_zero]; positivity
  refine ⟨hx0_ne, by positivity, by positivity, ?_, ?_, ?_⟩
  · intro t
    simpa only [hopt] using
      rates_sparse_saga_ill_cond (by norm_num) (by norm_num) ⊥ (by norm_num : (0 : ℝ) < 1 / 100)
        (fQuadMod 100) (gQuadMod 100) (fQuadMod_convex 100) (fQuadMod_smooth 100)
        (strongConvexOn_fQuadMod (n := 100) (m := 1) one_pos rfl) hprop hlsc hconv (by norm_num)
        γ₁ hγ₁ x₀ hzero_proj t
  · intro t
    simpa only [hopt] using
      prox_asaga_speedup_ill_cond (by norm_num) (by norm_num) sched ⊥
        (by norm_num : (0 : ℝ) < 1 / 100) (fQuadMod 100) (gQuadMod 100) (fQuadMod_convex 100)
        (fQuadMod_smooth 100) (strongConvexOn_fQuadMod (n := 100) (m := 1) one_pos rfl) hprop hlsc
        hconv hτ (by norm_num) γ₂ hγ₂ x₀ (fun _ _ _ ↦ rfl) t
  · intro t
    simpa only [hopt] using
      prox_asaga_speedup_universal (by norm_num) (by norm_num) sched ⊥
        (by norm_num : (0 : ℝ) < 1 / 100) (fQuadMod 100) (gQuadMod 100) (fQuadMod_convex 100)
        (fQuadMod_smooth 100) (strongConvexOn_fQuadMod (n := 100) (m := 1) one_pos rfl) hprop hlsc
        hconv hτ (by norm_num) γ₂ hγ₂ x₀ (fun _ _ _ ↦ rfl) t

/-- Joint non-vacuity witness for Corollary 1 (Appendix C.2 Corollary 3) big-data regime
(`n = 200`, `p = 100`, `P = ⊥`, `h = ‖·‖₁`, `L = 1`, `μ = 1/100`, `κ = 100 < n`, `Δ = 1/100`,
`τ = 1`, `x₀ = (1, ..., 1) ≠ 0 = x*`) showing that `prox_asaga_speedup_big_data` holds
non-vacuously with `Ctilde₀ > 0`. -/
theorem witness_cor3_big_data :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μM : Measure Ω) (n p τ : ℕ)
      (sched : AsyncSchedule Ω μM n p τ)
      (P : Finpartition (Finset.univ : Finset (Fin p))) (L μ : ℝ)
      (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
      (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
      (hBlock : ∀ B : Finset (Fin p), EuclideanSpace ℝ B → EReal)
      (γ : ℝ≥0) (x₀ : EuclideanSpace ℝ (Fin p)) (α₀ : Fin n → EuclideanSpace ℝ (Fin p)),
      0 < n ∧ 0 < p ∧ 0 < τ ∧ 0 < μ ∧ L / μ < (n : ℝ) ∧
      (∀ B ∈ P.parts, 0 < blockCount P g B) ∧
      (∀ i : Fin n, ConvexOn ℝ Set.univ (f i)) ∧
      (∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i)) ∧
      StrongConvexOn Set.univ μ (TauCeti.finiteSumObj f) ∧
      (∀ B ∈ P.parts, TauCeti.IsProper (hBlock B)) ∧
      (∀ B ∈ P.parts, LowerSemicontinuous (hBlock B)) ∧
      (∀ B ∈ P.parts, Convex ℝ {q : EuclideanSpace ℝ B × ℝ | hBlock B q.1 ≤ q.2}) ∧
      (τ : ℝ) ≤ 1 / (10 * Real.sqrt (sparsityDelta P g)) ∧
      (γ : ℝ) = 1 / (36 * (n : ℝ) * μ) ∧
      (∀ i : Fin n, ∀ b : Fin p, b ∉ gradSupport g i → α₀ i b = 0) ∧
      let xStar := optMinimizer f (blockSepFun P hBlock)
      let κ : ℝ := L / μ
      let a : ℝ := κ / (36 * (n : ℝ))
      let Ctilde₀ : ℝ := (42 * (n : ℝ) * κ / a) *
        (‖x₀ - xStar‖ ^ 2 + (a / (2 * L ^ 2)) * ∑ i : Fin n, ‖α₀ i - g i xStar‖ ^ 2)
      x₀ ≠ xStar ∧ 0 < Ctilde₀ ∧
      (∀ t : ℕ, ∫ ω, ‖asyncReadIterate sched P g hBlock γ x₀ α₀ ω t - xStar‖ ^ 2 ∂μM ≤
          (1 - 1 / (180 * (n : ℝ))) ^ t * Ctilde₀) := by
  let x₀ : EuclideanSpace ℝ (Fin 100) := WithLp.toLp 2 (fun _ : Fin 100 ↦ (1 : ℝ))
  let γ : ℝ≥0 := ⟨1 / 72, by norm_num⟩
  let sched := multiBlockAsyncSchedule (by norm_num : 0 < 200) 100 1
  have hcnt : ∀ B ∈ (⊥ : Finpartition (Finset.univ : Finset (Fin 100))).parts,
      0 < blockCount ⊥ (gQuadMod 200) B := fun B hB ↦ by
    rw [blockCount_bot_gQuadMod (n := 200) (m := 2) rfl hB]; norm_num
  have hτ : ((1 : ℕ) : ℝ) ≤ 1 / (10 * Real.sqrt (sparsityDelta ⊥ (gQuadMod 200))) := by
    rw [sparsityDelta_bot_gQuadMod (n := 200) (m := 2) (by norm_num) rfl,
      show (1 / 100 : ℝ) = (1 / 10) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 10)]
    norm_num
  obtain ⟨hprop, hlsc, hconv⟩ := l1BlockFun_parts_hyp (p := 100) zero_le_one
  have hγ : (γ : ℝ) = 1 / (36 * ((200 : ℕ) : ℝ) * (1 / 100 : ℝ)) := by
    rw [show (γ : ℝ) = 1 / 72 from rfl]; norm_num
  refine ⟨ℕ → Fin 200, inferInstance, spsMeasure 200, 200, 100, 1, sched, ⊥, 1, 1 / 100,
    fQuadMod 200, gQuadMod 200, l1BlockFun 1, γ, x₀, 0, by norm_num, by norm_num, one_pos,
    by norm_num, by norm_num, hcnt, fQuadMod_convex 200, fQuadMod_smooth 200,
    strongConvexOn_fQuadMod (n := 200) (m := 2) (by norm_num) rfl, hprop, hlsc, hconv, hτ, hγ,
    fun _ _ _ ↦ rfl, ?_⟩
  dsimp only
  have hopt := optMinimizer_quadMod_l1 (n := 200) (m := 2) (by norm_num) rfl
  rw [hopt]
  have hx0_ne : x₀ ≠ 0 := fun h ↦ by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 100) ↦ z 0) h
    simp [x₀] at this
  have hx0_pos : 0 < ‖x₀ - 0‖ ^ 2 := by rw [sub_zero]; positivity
  refine ⟨hx0_ne, ?_, ?_⟩
  · have hsum_nn : 0 ≤ ∑ i : Fin 200, ‖(0 : Fin 200 → EuclideanSpace ℝ (Fin 100)) i -
        gQuadMod 200 i 0‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hc1 : (0 : ℝ) < 42 * (200 : ℝ) * (1 / (1 / 100)) / (1 / (1 / 100) / (36 * (200 : ℝ))) :=
      by norm_num
    have hc2 : (0 : ℝ) < 1 / (1 / 100) / (36 * (200 : ℝ)) / (2 * 1 ^ 2) := by norm_num
    nlinarith [mul_pos hc1 (add_pos_of_pos_of_nonneg hx0_pos (mul_nonneg hc2.le hsum_nn))]
  · intro t
    simpa only [hopt] using
      prox_asaga_speedup_big_data (by norm_num) (by norm_num) sched ⊥
        (by norm_num : (0 : ℝ) < 1 / 100) (fQuadMod 200) (gQuadMod 200) (fQuadMod_convex 200)
        (fQuadMod_smooth 200) (strongConvexOn_fQuadMod (n := 200) (m := 2) (by norm_num) rfl)
        hprop hlsc hconv hτ (by norm_num) γ hγ x₀ (fun _ _ _ ↦ rfl) t

end MultiBlockAsyncAndWitnesses

end Papers.arxiv_1707_06468
