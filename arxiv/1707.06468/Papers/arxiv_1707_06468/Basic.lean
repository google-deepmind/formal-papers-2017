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

public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.FirstOrder.Katyusha
public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.Partition.Finpartition

import PaperLib.Optimization.FirstOrder.StrongSmooth
import PaperLib.Optimization.FirstOrder.StronglyConvexAPG
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Normed.Lp.PiLp
import TauCeti.Data.EReal.Operations

/-!
# Setup, Basic Inequalities, and Block-Separable Proximal Calculus

Foundational definitions and Appendix A lemmas for *Breaking the Nonsmooth Barrier: A Scalable
Parallel Method for Composite Optimization* (`arXiv:1707.06468v3`):

* `(OPT)` objective on `EuclideanSpace ℝ (Fin p)` with finite-sum smooth term
  `TauCeti.finiteSumObj f` and block-separable extended-real penalty `blockSepFun P hBlock`.
* Existence and uniqueness of the `(OPT)` minimizer `existsUnique_opt_minimizer`.
* Appendix A Lemmas 1–4 (`lemma_nesterov_ineq`, `lemma_l_smooth_ineq`, `lemma_charac_prox`,
  `lemma_block_nonexpansive`), plus scaling and block-separable decomposition of
  `TauCeti.proximalMap` and `TauCeti.subdifferential`.

## Source correspondence

Read against `arXiv:1707.06468v3`:

* `(OPT)`, §1.2: `existsUnique_opt_minimizer`, `optMinimizer`,
  `blockEmbed`, `blockRestrict`, `blockProj`, `innerRes`, `normResSq`, `normRes`, `blockSepFun`.
* Appendix A, Lemma 1: `lemma_nesterov_ineq`.
* Appendix A, Lemma 2: `lemma_l_smooth_ineq`.
* Appendix A, Lemma 3: `lemma_charac_prox`.
* Appendix A, Lemma 4: `lemma_block_nonexpansive`,
  `lemma_block_nonexpansive_one`.

## Formalization notes

None for Appendix A (Appendix A Lemma 4 omits `γ` in its statement while including `γ` in its
proof; we prove it for all `0 < γ` and specialize at `γ = 1`).
-/

public section

noncomputable section

open Filter Finset Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_1707_06468

/-! ### Appendix A: Basic optimization inequalities and `(OPT)` minimizer -/

section AppendixABasic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Appendix A, Lemma 1.** For any `μ`-strongly convex
differentiable function `f : H → ℝ` with gradient field `g`,
`μ / 2 * ‖y - x‖ ^ 2 + bregmanDivergence f x y ≤ ⟪g y - g x, y - x⟫_ℝ`. -/
theorem lemma_nesterov_ineq {μ : ℝ} {f : H → ℝ} {g : H → H}
    (hderiv : ∀ z : H, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hstrong : StrongConvexOn Set.univ μ f) (x y : H) :
    μ / 2 * ‖y - x‖ ^ 2 + bregmanDivergence f x y ≤ ⟪g y - g x, y - x⟫_ℝ := by
  have h1 := hstrong.add_inner_add_half_le_of_hasFDerivAt (hderiv x) y
  have hb := (hderiv y).bregmanDivergence_eq x
  rw [innerSL_apply_apply] at hb
  rw [hb, inner_sub_left,
    show ⟪g y, x - y⟫_ℝ = -⟪g y, y - x⟫_ℝ by rw [← inner_neg_right]; congr 1; abel]
  linarith

/-- Bregman divergence of a finite-sum objective equals the average of component Bregman
divergences when all components are differentiable. -/
theorem bregmanDivergence_finiteSumObj {n : ℕ} {f : Fin n → H → ℝ}
    {g : Fin n → H → H}
    (hderiv : ∀ i : Fin n, ∀ z : H, HasFDerivAt (f i) (innerSL ℝ (g i z)) z) (x y : H) :
    bregmanDivergence (TauCeti.finiteSumObj f) x y =
      (n : ℝ)⁻¹ * ∑ i : Fin n, bregmanDivergence (f i) x y := by
  have hF : HasFDerivAt (TauCeti.finiteSumObj f)
      (innerSL ℝ (TauCeti.finiteSumGrad g y)) y := by
    have hsum := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hderiv i y
    refine ((hsum.const_smul (n : ℝ)⁻¹).congr_fderiv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ by simp [TauCeti.finiteSumObj_def])
    ext v
    simp [TauCeti.finiteSumGrad_def]
  rw [hF.bregmanDivergence_eq x, TauCeti.finiteSumObj_def, TauCeti.finiteSumObj_def,
    TauCeti.finiteSumGrad_def, innerSL_apply_apply, real_inner_smul_left, sum_inner]
  have hcomp : ∑ i : Fin n, bregmanDivergence (f i) x y =
      ∑ i : Fin n, (f i x - f i y - ⟪g i y, x - y⟫_ℝ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(hderiv i y).bregmanDivergence_eq x, innerSL_apply_apply]
  rw [hcomp, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  ring

/-- **Appendix A, Lemma 2.** If each `f i` is convex and `L`-smooth with
gradient `g i` and `0 < n`, then
`(n : ℝ)⁻¹ * ∑ i, ‖g i x - g i y‖ ^ 2 ≤ 2 * L * bregmanDivergence (finiteSumObj f) x y`. -/
theorem lemma_l_smooth_ineq {n : ℕ} (hn : 0 < n) {L : ℝ} {f : Fin n → H → ℝ}
    {g : Fin n → H → H} (hconv : ∀ i : Fin n, ConvexOn ℝ Set.univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i)) (x y : H) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x - g i y‖ ^ 2 ≤
      2 * L * bregmanDivergence (TauCeti.finiteSumObj f) x y := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hL_nn : 0 ≤ L := (hsmooth ⟨0, hn⟩).nonneg
  rcases hL_nn.eq_or_lt with hL0 | hL_pos
  · have hzero : ∀ i : Fin n, g i x = g i y := fun i ↦ by
      have h := (hsmooth i).lipschitz x y
      rw [← hL0, zero_mul, norm_le_zero_iff, sub_eq_zero] at h
      exact h
    simp [hzero, ← hL0]
  · have hcomp : ∀ i : Fin n, ‖g i x - g i y‖ ^ 2 ≤ 2 * L * bregmanDivergence (f i) x y := by
      intro i
      have hb := TauCeti.div_two_mul_norm_grad_sub_sq_le_bregman hL_pos (hconv i)
        (hsmooth i).hasFDerivAt (hsmooth i).apply_le_add_inner_add_div_norm_sq y x
      rw [(hsmooth i).hasFDerivAt y |>.bregmanDivergence_eq x, innerSL_apply_apply]
      have hmul := mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ 2 * L)
      have hL2 : 2 * L ≠ 0 := (by positivity : 0 < 2 * L).ne'
      calc
        ‖g i x - g i y‖ ^ 2 = (2 * L) * (1 / (2 * L) * ‖g i x - g i y‖ ^ 2) := by
          field_simp [hL2]
        _ ≤ 2 * L * (f i x - f i y - ⟪g i y, x - y⟫_ℝ) := hmul
    rw [bregmanDivergence_finiteSumObj (fun i ↦ (hsmooth i).hasFDerivAt) x y]
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hcomp i
    rw [← Finset.mul_sum] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hn_pos.le)
    linarith

/-- **Appendix A, Lemma 3 (Eq. (13)).** Characterization of the Hilbert proximal
operator: for proper lower semicontinuous convex `h` and `0 < γ`,
`z = proximalMap h γ x ↔ (γ⁻¹ • (x - z)) ∈ subdifferential (innerₗ H) h z`. -/
theorem lemma_charac_prox [CompleteSpace H] {h : H → EReal} (hprop : TauCeti.IsProper h)
    (hlsc : LowerSemicontinuous h) (hconv : Convex ℝ {q : H × ℝ | h q.1 ≤ q.2})
    {γ : ℝ≥0} (hγ : 0 < γ) (x z : H) :
    z = TauCeti.proximalMap h γ x ↔
      ((γ : ℝ)⁻¹ • (x - z)) ∈ TauCeti.subdifferential (innerₗ H) h z := by
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hprop hconv hlsc hγ,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hprop hconv hγ]

/-- Existence and uniqueness of the global solution `x*` to `(OPT)` when `f` is a finite sum of
`L`-smooth functions, `TauCeti.finiteSumObj f` is `μ`-strongly convex (`0 < μ`), and `h` is proper,
lower semicontinuous, and convex. -/
theorem existsUnique_opt_minimizer [CompleteSpace H] {n : ℕ} (hn : 0 < n) {L μ : ℝ}
    {f : Fin n → H → ℝ} {g : Fin n → H → H} {h : H → EReal}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hμ : 0 < μ) (hstrong : StrongConvexOn Set.univ μ (TauCeti.finiteSumObj f))
    (hprop : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {q : H × ℝ | h q.1 ≤ q.2}) :
    ∃! xStar : H, h xStar ≠ ⊤ ∧
      IsMinOn (TauCeti.compositeObj (TauCeti.finiteSumObj f) h) {x | h x ≠ ⊤} xStar :=
  TauCeti.existsUnique_isMinOn_compositeObj_of_strongConvexOn isClosed_univ (Set.subset_univ _)
    hprop hlsc hconv hμ hstrong
    (TauCeti.hasLipschitzGrad_finiteSumObj hn hsmooth).continuous.continuousOn.lowerSemicontinuousOn

/-- First-order subdifferential optimality condition `-finiteSumGrad g x* ∈ ∂h(x*)` for the unique
`(OPT)` minimizer `x*`. -/
theorem neg_finiteSumGrad_mem_subdifferential_of_opt {n : ℕ} (hn : 0 < n)
    {L : ℝ} {f : Fin n → H → ℝ} {g : Fin n → H → H} {h : H → EReal}
    (hf_conv : ∀ i : Fin n, ConvexOn ℝ Set.univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hprop : TauCeti.IsProper h) (hconv : Convex ℝ {q : H × ℝ | h q.1 ≤ q.2}) {xStar : H}
    (hx_dom : h xStar ≠ ⊤)
    (hx_min : IsMinOn (TauCeti.compositeObj (TauCeti.finiteSumObj f) h) {x | h x ≠ ⊤} xStar) :
    -TauCeti.finiteSumGrad g xStar ∈ TauCeti.subdifferential (innerₗ H) h xStar := by
  refine (TauCeti.neg_mem_subdifferential_iff_forall_erealCompositeObj_le hprop hconv
    (TauCeti.convexOn_finiteSumObj hf_conv)
    (TauCeti.hasLipschitzGrad_finiteSumObj hn hsmooth).hasFDerivAt xStar).2 fun z ↦ ?_
  rcases eq_or_ne (h z) ⊤ with hz | hz
  · simp [TauCeti.erealCompositeObj_def, hz]
  · rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hprop.ne_bot xStar) hx_dom,
      TauCeti.erealCompositeObj_eq_coe_compositeObj (hprop.ne_bot z) hz, EReal.coe_le_coe_iff]
    exact hx_min hz

end AppendixABasic

section OptMinimizer

/-- The canonical unique solution `x*` of `(OPT)` whenever a minimizer exists in `{x | h x ≠ ⊤}`.
When no minimizer exists, returns `0`. -/
def optMinimizer {H : Type*} [Zero H] {n : ℕ} (f : Fin n → H → ℝ) (h : H → EReal) : H := by
  classical
  exact if hEx : ∃ xStar : H, h xStar ≠ ⊤ ∧
      IsMinOn (TauCeti.compositeObj (TauCeti.finiteSumObj f) h) {x | h x ≠ ⊤} xStar
    then hEx.choose else 0

/-- Defining formula for `optMinimizer`. -/
theorem optMinimizer_def {H : Type*} [Zero H] {n : ℕ} (f : Fin n → H → ℝ) (h : H → EReal) :
    optMinimizer f h = @dite H (∃ xStar : H, h xStar ≠ ⊤ ∧
        IsMinOn (TauCeti.compositeObj (TauCeti.finiteSumObj f) h) {x | h x ≠ ⊤} xStar)
      (Classical.propDecidable _) (fun hEx ↦ hEx.choose) (fun _ ↦ 0) :=
  (rfl)

/-- Defining characterization of `optMinimizer` under existence and uniqueness. -/
theorem optMinimizer_spec {H : Type*} [Zero H] {n : ℕ} {f : Fin n → H → ℝ} {h : H → EReal}
    (hEx : ∃ xStar : H, h xStar ≠ ⊤ ∧
      IsMinOn (TauCeti.compositeObj (TauCeti.finiteSumObj f) h) {x | h x ≠ ⊤} xStar) :
    h (optMinimizer f h) ≠ ⊤ ∧
      IsMinOn (TauCeti.compositeObj (TauCeti.finiteSumObj f) h) {x | h x ≠ ⊤}
        (optMinimizer f h) := by
  classical
  rw [optMinimizer_def]
  simp only [hEx, ↓reduceDIte]
  exact hEx.choose_spec

end OptMinimizer

/-! ### Proximal operator scaling on Hilbert spaces -/

section ProximalScaling

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Scaling an extended-real functional `φ` by a positive constant `0 < c` preserves properness,
convexity of the epigraph, and scales the proximal step size from `γ` to `c * γ`. -/
theorem proximalMap_coe_mul [CompleteSpace H] {φ : H → EReal} (hprop : TauCeti.IsProper φ)
    (hlsc : LowerSemicontinuous φ) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    {c : ℝ} (hc : 0 < c) {γ : ℝ≥0} (hγ : 0 < γ) (x : H) :
    TauCeti.proximalMap (fun z ↦ (c : EReal) * φ z) γ x =
      TauCeti.proximalMap φ (⟨c, hc.le⟩ * γ) x := by
  set ψ : H → EReal := fun z ↦ (c : EReal) * φ z
  have hψ_prop : TauCeti.IsProper ψ := by
    rw [TauCeti.isProper_iff]
    refine ⟨fun z ↦ ?_, ?_⟩
    · intro hbot
      have hz := hprop.ne_bot z
      rcases eq_or_ne (φ z) ⊤ with ht | ht
      · have hc_top : (c : EReal) * ⊤ = ⊤ := EReal.coe_mul_top_of_pos hc
        simp only [ψ, ht, hc_top] at hbot
        exact absurd hbot (by simp)
      · dsimp only [ψ] at hbot
        rw [← EReal.coe_toReal ht hz, ← EReal.coe_mul] at hbot
        exact EReal.coe_ne_bot _ hbot
    · obtain ⟨x₀, hx₀⟩ := hprop.exists_ne_top
      refine ⟨x₀, ?_⟩
      dsimp only [ψ]
      rw [← EReal.coe_toReal hx₀ (hprop.ne_bot x₀), ← EReal.coe_mul]
      exact EReal.coe_ne_top _
  have hψ_conv : Convex ℝ {q : H × ℝ | ψ q.1 ≤ q.2} :=
    (TauCeti.convex_epigraph_coe_mul_iff hc φ).2 hconv
  set cNN : ℝ≥0 := ⟨c, hc.le⟩
  have hcγ : 0 < cNN * γ := mul_pos (Subtype.mk_lt_mk.2 hc) hγ
  set p := TauCeti.proximalMap φ (cNN * γ) x
  have hp_sub : ((cNN * γ : ℝ≥0) : ℝ)⁻¹ • (x - p) ∈
      TauCeti.subdifferential (innerₗ H) φ p :=
    (lemma_charac_prox hprop hlsc hconv hcγ x p).1 rfl
  have hp_mem_ψ : (γ : ℝ)⁻¹ • (x - p) ∈ TauCeti.subdifferential (innerₗ H) ψ p := by
    rw [TauCeti.mem_subdifferential_iff] at hp_sub ⊢
    refine ⟨hψ_prop.ne_bot p, ?_, fun z ↦ ?_⟩
    · dsimp only [ψ]
      rw [← EReal.coe_toReal hp_sub.2.1 hp_sub.1, ← EReal.coe_mul]
      exact EReal.coe_ne_top _
    · have hle := hp_sub.2.2 z
      have hmul := (EReal.coe_mul_le_coe_mul_iff hc _ _).2 hle
      rw [EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.2 hc.le) (EReal.coe_ne_top c)]
        at hmul
      simp only [ψ]
      refine hmul.trans_eq' ?_
      congr 1
      rw [← EReal.coe_mul]
      congr 1
      rw [innerₗ_apply_apply, innerₗ_apply_apply, real_inner_smul_right,
        real_inner_smul_right, NNReal.coe_mul]
      have hc0 : c ≠ 0 := hc.ne'
      have hγ0 : (γ : ℝ) ≠ 0 := (NNReal.coe_pos.2 hγ).ne'
      have hcNN : (cNN : ℝ) = c := rfl
      rw [hcNN]
      field_simp [hc0, hγ0]
  have hp_res : p ∈ TauCeti.moreauYosidaResolvent ψ γ x :=
    (TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hψ_prop hψ_conv hγ).2 hp_mem_ψ
  have hprox_res : TauCeti.proximalMap ψ γ x ∈ TauCeti.moreauYosidaResolvent ψ γ x :=
    TauCeti.proximalMap_mem_of_nonempty ⟨p, hp_res⟩
  exact TauCeti.subsingleton_moreauYosidaResolvent hψ_prop hψ_conv hγ x hprox_res hp_res

/-- Subdifferential of a scaled functional `(c : EReal) * φ`: for `0 < c`,
`v ∈ ∂((c : EReal) * φ)(x) ↔ (c⁻¹ • v) ∈ ∂φ(x)`. -/
theorem mem_subdifferential_coe_mul_iff {φ : H → EReal} (hprop : TauCeti.IsProper φ)
    {c : ℝ} (hc : 0 < c) (x v : H) :
    v ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (c : EReal) * φ z) x ↔
      (c⁻¹ • v) ∈ TauCeti.subdifferential (innerₗ H) φ x := by
  rw [TauCeti.mem_subdifferential_iff, TauCeti.mem_subdifferential_iff]
  have hc0 : c ≠ 0 := hc.ne'
  constructor
  · rintro ⟨_, htop, hle⟩
    have hfx_top : φ x ≠ ⊤ := EReal.ne_top_of_coe_mul_ne_top hc htop
    refine ⟨hprop.ne_bot x, hfx_top, fun z ↦ ?_⟩
    have hmul := hle z
    refine (EReal.coe_mul_le_coe_mul_iff hc _ _).1 ?_
    rw [EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.2 hc.le) (EReal.coe_ne_top c)]
    refine hmul.trans_eq' ?_
    congr 1
    rw [← EReal.coe_mul]
    congr 1
    rw [innerₗ_apply_apply, innerₗ_apply_apply, real_inner_smul_right, mul_inv_cancel_left₀ hc0]
  · rintro ⟨_, htop, hle⟩
    have hx_eq : (c : EReal) * φ x = ((c * (φ x).toReal : ℝ) : EReal) := by
      conv_lhs => rw [← EReal.coe_toReal htop (hprop.ne_bot x)]
      rw [← EReal.coe_mul]
    refine ⟨by rw [hx_eq]; exact EReal.coe_ne_bot _, by rw [hx_eq]; exact EReal.coe_ne_top _,
      fun z ↦ ?_⟩
    have hmul := (EReal.coe_mul_le_coe_mul_iff hc _ _).2 (hle z)
    rw [EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.2 hc.le) (EReal.coe_ne_top c)]
      at hmul
    refine hmul.trans_eq' ?_
    congr 1
    rw [← EReal.coe_mul]
    congr 1
    rw [innerₗ_apply_apply, innerₗ_apply_apply, real_inner_smul_right, mul_inv_cancel_left₀ hc0]

end ProximalScaling

/-! ### Block partitions, restrictions, and block-separable proximal calculus -/

section BlockPartitions

/-- Isometric zero-padded embedding of a block subspace `EuclideanSpace ℝ B` into
`EuclideanSpace ℝ (Fin p)`. -/
def blockEmbed {p : ℕ} (B : Finset (Fin p)) :
    EuclideanSpace ℝ B →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin p) :=
  LinearIsometry.piLpExtendByZero 2 ℝ ℝ ⟨Subtype.val, Subtype.val_injective⟩

/-- Defining formula for `blockEmbed`. -/
theorem blockEmbed_def {p : ℕ} (B : Finset (Fin p)) :
    blockEmbed B = LinearIsometry.piLpExtendByZero 2 ℝ ℝ ⟨Subtype.val, Subtype.val_injective⟩ :=
  (rfl)

/-- Evaluation of `blockEmbed B v` at a coordinate `b ∈ B`. -/
@[simp]
theorem blockEmbed_apply_mem {p : ℕ} (B : Finset (Fin p)) (v : EuclideanSpace ℝ B)
    {b : Fin p} (hb : b ∈ B) :
    blockEmbed B v b = v ⟨b, hb⟩ :=
  LinearIsometry.piLpExtendByZero_apply_apply ⟨Subtype.val, Subtype.val_injective⟩ v ⟨b, hb⟩

/-- Evaluation of `blockEmbed B v` outside `B` is zero. -/
@[simp]
theorem blockEmbed_apply_notMem {p : ℕ} (B : Finset (Fin p)) (v : EuclideanSpace ℝ B)
    {b : Fin p} (hb : b ∉ B) :
    blockEmbed B v b = 0 := by
  refine LinearIsometry.piLpExtendByZero_apply_eq_zero ?_ v
  rintro ⟨⟨a, ha⟩, rfl⟩
  exact hb ha

/-- Norm preservation for `blockEmbed B`. -/
theorem norm_blockEmbed {p : ℕ} (B : Finset (Fin p)) (v : EuclideanSpace ℝ B) :
    ‖blockEmbed B v‖ = ‖v‖ :=
  (blockEmbed B).norm_map v

/-- Inner product preservation for `blockEmbed B`. -/
theorem inner_blockEmbed {p : ℕ} (B : Finset (Fin p)) (u v : EuclideanSpace ℝ B) :
    ⟪blockEmbed B u, blockEmbed B v⟫_ℝ = ⟪u, v⟫_ℝ :=
  (blockEmbed B).inner_map_map u v

/-- Orthogonal restriction from `EuclideanSpace ℝ (Fin p)` onto the block subspace
`EuclideanSpace ℝ B`. -/
def blockRestrict {p : ℕ} (B : Finset (Fin p)) :
    EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ B :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 fun b : B ↦ x b.1
      map_add' := fun x y ↦ by ext b; rfl
      map_smul' := fun c x ↦ by ext b; rfl }
    1
    (fun x ↦ by
      rw [one_mul]
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      calc
        ∑ b : B, x b.1 ^ 2 = ∑ b ∈ B, x b ^ 2 := by
          rw [← Finset.sum_attach (s := B) (f := fun b ↦ x b ^ 2)]
          rfl
        _ ≤ ∑ b : Fin p, x b ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) fun _ _ _ ↦ sq_nonneg _)

/-- Coordinate evaluation of `blockRestrict B x`. -/
@[simp]
theorem blockRestrict_apply {p : ℕ} (B : Finset (Fin p)) (x : EuclideanSpace ℝ (Fin p)) (b : B) :
    blockRestrict B x b = x b.1 := (rfl)

/-- `blockRestrict B` is a left inverse to `blockEmbed B`. -/
@[simp]
theorem blockRestrict_blockEmbed {p : ℕ} (B : Finset (Fin p)) (v : EuclideanSpace ℝ B) :
    blockRestrict B (blockEmbed B v) = v := by
  ext ⟨b, hb⟩
  simp [hb]

/-- Restriction of a vector embedded from a disjoint block `C` onto `B` is zero. -/
theorem blockRestrict_blockEmbed_of_disjoint {p : ℕ} {B C : Finset (Fin p)}
    (hBC : Disjoint B C) (v : EuclideanSpace ℝ C) :
    blockRestrict B (blockEmbed C v) = 0 := by
  ext ⟨b, hb⟩
  have hC : b ∉ C := Finset.disjoint_left.1 hBC hb
  simp [hC]

/-- Adjoint identity `⟪blockRestrict B x, v⟫_ℝ = ⟪x, blockEmbed B v⟫_ℝ`. -/
theorem inner_blockRestrict_left {p : ℕ} (B : Finset (Fin p)) (x : EuclideanSpace ℝ (Fin p))
    (v : EuclideanSpace ℝ B) :
    ⟪blockRestrict B x, v⟫_ℝ = ⟪x, blockEmbed B v⟫_ℝ := by
  classical
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, dotProduct]
  simp only [star_trivial, blockRestrict_apply]
  have hsub : ∑ i : Fin p, blockEmbed B v i * x i = ∑ i ∈ B, blockEmbed B v i * x i := by
    refine (Finset.sum_subset (Finset.subset_univ B) ?_).symm
    intro i _ hi
    simp [hi]
  rw [hsub, ← Finset.sum_attach B (fun i ↦ blockEmbed B v i * x i)]
  change (∑ i : B, v i * x i.1) = ∑ i ∈ B.attach, blockEmbed B v i.1 * x i.1
  rw [← Finset.univ_eq_attach]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [blockEmbed_apply_mem B v i.2]

/-- Adjoint identity `⟪u, blockRestrict B y⟫_ℝ = ⟪blockEmbed B u, y⟫_ℝ`. -/
theorem inner_blockRestrict_right {p : ℕ} (B : Finset (Fin p)) (u : EuclideanSpace ℝ B)
    (y : EuclideanSpace ℝ (Fin p)) :
    ⟪u, blockRestrict B y⟫_ℝ = ⟪blockEmbed B u, y⟫_ℝ := by
  rw [real_inner_comm, inner_blockRestrict_left, real_inner_comm]

/-- `⟪blockEmbed B (blockRestrict B x), y⟫_ℝ = ⟪blockRestrict B x, blockRestrict B y⟫_ℝ`. -/
theorem inner_blockEmbed_blockRestrict {p : ℕ} (B : Finset (Fin p))
    (x y : EuclideanSpace ℝ (Fin p)) :
    ⟪blockEmbed B (blockRestrict B x), y⟫_ℝ = ⟪blockRestrict B x, blockRestrict B y⟫_ℝ := by
  rw [← inner_blockRestrict_right]

/-- Zero-padded restriction `⟦x⟧_S` onto the union of a collection of blocks `S`. -/
def blockProj {p : ℕ} (S : Finset (Finset (Fin p))) (x : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun b ↦ if ∃ B ∈ S, b ∈ B then x b else 0

/-- Defining formula for `blockProj`. -/
theorem blockProj_def {p : ℕ} (S : Finset (Finset (Fin p))) (x : EuclideanSpace ℝ (Fin p)) :
    blockProj S x = WithLp.toLp 2 fun b ↦ if ∃ B ∈ S, b ∈ B then x b else 0 := (rfl)

/-- Coordinate evaluation of `blockProj S x`. -/
@[simp]
theorem blockProj_apply {p : ℕ} (S : Finset (Finset (Fin p))) (x : EuclideanSpace ℝ (Fin p))
    (b : Fin p) :
    blockProj S x b = if ∃ B ∈ S, b ∈ B then x b else 0 := (rfl)

/-- Singleton `blockProj {B} x` coincides with `blockEmbed B (blockRestrict B x)`. -/
@[simp]
theorem blockProj_singleton {p : ℕ} (B : Finset (Fin p)) (x : EuclideanSpace ℝ (Fin p)) :
    blockProj {B} x = blockEmbed B (blockRestrict B x) := by
  ext b
  by_cases hb : b ∈ B <;> simp [hb]

/-- Additivity of `blockProj S`. -/
@[simp]
theorem blockProj_add {p : ℕ} (S : Finset (Finset (Fin p))) (x y : EuclideanSpace ℝ (Fin p)) :
    blockProj S (x + y) = blockProj S x + blockProj S y := by
  ext b
  by_cases h : ∃ B ∈ S, b ∈ B <;> simp [h]

/-- Subtraction preservation of `blockProj S`. -/
@[simp]
theorem blockProj_sub {p : ℕ} (S : Finset (Finset (Fin p))) (x y : EuclideanSpace ℝ (Fin p)) :
    blockProj S (x - y) = blockProj S x - blockProj S y := by
  ext b
  by_cases h : ∃ B ∈ S, b ∈ B <;> simp [h]

/-- Scalar multiplication preservation of `blockProj S`. -/
@[simp]
theorem blockProj_smul {p : ℕ} (S : Finset (Finset (Fin p))) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin p)) :
    blockProj S (c • x) = c • blockProj S x := by
  ext b
  by_cases h : ∃ B ∈ S, b ∈ B <;> simp [h]

/-- On the full partition `P.parts`, `blockProj P.parts x = x`. -/
@[simp]
theorem blockProj_parts {p : ℕ} (P : Finpartition (Finset.univ : Finset (Fin p)))
    (x : EuclideanSpace ℝ (Fin p)) :
    blockProj P.parts x = x := by
  ext b
  obtain ⟨B, hB, hb⟩ := P.exists_mem (Finset.mem_univ b)
  have hex : ∃ B ∈ P.parts, b ∈ B := ⟨B, hB, hb⟩
  simp [hex]

/-- Restricted inner product `⟨x, y⟩_S = ∑ B ∈ S, ⟨⟦x⟧_B, ⟦y⟧_B⟩`. -/
def innerRes {p : ℕ} (S : Finset (Finset (Fin p))) (x y : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ∑ B ∈ S, ⟪blockRestrict B x, blockRestrict B y⟫_ℝ

/-- Defining formula for `innerRes`. -/
theorem innerRes_def {p : ℕ} (S : Finset (Finset (Fin p))) (x y : EuclideanSpace ℝ (Fin p)) :
    innerRes S x y = ∑ B ∈ S, ⟪blockRestrict B x, blockRestrict B y⟫_ℝ := (rfl)

/-- Restricted squared norm `‖x‖_S ^ 2 = innerRes S x x`. -/
def normResSq {p : ℕ} (S : Finset (Finset (Fin p))) (x : EuclideanSpace ℝ (Fin p)) : ℝ :=
  innerRes S x x

/-- Defining formula for `normResSq`. -/
theorem normResSq_def {p : ℕ} (S : Finset (Finset (Fin p))) (x : EuclideanSpace ℝ (Fin p)) :
    normResSq S x = innerRes S x x := (rfl)

/-- Restricted norm `‖x‖_S = √(normResSq S x)`. -/
def normRes {p : ℕ} (S : Finset (Finset (Fin p))) (x : EuclideanSpace ℝ (Fin p)) : ℝ :=
  Real.sqrt (normResSq S x)

/-- Defining formula for `normRes`. -/
theorem normRes_def {p : ℕ} (S : Finset (Finset (Fin p))) (x : EuclideanSpace ℝ (Fin p)) :
    normRes S x = Real.sqrt (normResSq S x) := (rfl)

/-- Nonnegativity of `normResSq S x`. -/
theorem normResSq_nonneg {p : ℕ} (S : Finset (Finset (Fin p))) (x : EuclideanSpace ℝ (Fin p)) :
    0 ≤ normResSq S x :=
  Finset.sum_nonneg fun _ _ ↦ real_inner_self_nonneg

/-- `normRes S x ^ 2 = normResSq S x`. -/
@[simp]
theorem normRes_sq {p : ℕ} (S : Finset (Finset (Fin p))) (x : EuclideanSpace ℝ (Fin p)) :
    normRes S x ^ 2 = normResSq S x :=
  Real.sq_sqrt (normResSq_nonneg S x)

/-- When `S ⊆ P.parts`, `blockProj S x` decomposes as `∑ B ∈ S, blockEmbed B (blockRestrict B x)`.
-/
theorem blockProj_eq_sum_of_subset {p : ℕ} {P : Finpartition (Finset.univ : Finset (Fin p))}
    {S : Finset (Finset (Fin p))} (hS : S ⊆ P.parts) (x : EuclideanSpace ℝ (Fin p)) :
    blockProj S x = ∑ B ∈ S, blockEmbed B (blockRestrict B x) := by
  ext b
  rw [blockProj_apply]
  have hsum : ∀ T : Finset (Finset (Fin p)),
      (∑ B ∈ T, blockEmbed B (blockRestrict B x)) b =
        ∑ B ∈ T, blockEmbed B (blockRestrict B x) b := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | @insert B s hBs ih =>
      simp only [Finset.sum_insert hBs, PiLp.add_apply, ih]
  rw [hsum S]
  by_cases hex : ∃ B ∈ S, b ∈ B
  · obtain ⟨B₀, hB₀S, hb₀⟩ := hex
    rw [ite_eq_left_iff.2 fun hnot ↦ absurd ⟨B₀, hB₀S, hb₀⟩ hnot, Finset.sum_eq_single B₀]
    · simp [hb₀]
    · intro C hCS hCB
      have hC_not : b ∉ C := fun hbC ↦
        hCB (P.eq_of_mem_parts (hS hCS) (hS hB₀S) hbC hb₀)
      simp [hC_not]
    · intro hnot
      exact absurd hB₀S hnot
  · rw [ite_eq_right_iff.2 fun h ↦ absurd h hex, Finset.sum_eq_zero]
    intro C hCS
    have hC_not : b ∉ C := fun hbC ↦ hex ⟨C, hCS, hbC⟩
    simp [hC_not]

/-- Reconstruction of `x` from its block pieces across `P.parts`. -/
theorem sum_blockEmbed_blockRestrict {p : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin p))) (x : EuclideanSpace ℝ (Fin p)) :
    ∑ B ∈ P.parts, blockEmbed B (blockRestrict B x) = x := by
  rw [← blockProj_eq_sum_of_subset Finset.Subset.rfl x, blockProj_parts]

/-- For `S ⊆ P.parts`, `innerRes S x y = ⟪blockProj S x, y⟫_ℝ`. -/
theorem innerRes_eq_inner_blockProj_left {p : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin p))} {S : Finset (Finset (Fin p))}
    (hS : S ⊆ P.parts) (x y : EuclideanSpace ℝ (Fin p)) :
    innerRes S x y = ⟪blockProj S x, y⟫_ℝ := by
  rw [blockProj_eq_sum_of_subset hS x, sum_inner, innerRes_def]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  exact (inner_blockEmbed_blockRestrict B x y).symm

/-- For `S ⊆ P.parts`, `innerRes S x y = ⟪x, blockProj S y⟫_ℝ`. -/
theorem innerRes_eq_inner_blockProj_right {p : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin p))} {S : Finset (Finset (Fin p))}
    (hS : S ⊆ P.parts) (x y : EuclideanSpace ℝ (Fin p)) :
    innerRes S x y = ⟪x, blockProj S y⟫_ℝ := by
  rw [innerRes_def, blockProj_eq_sum_of_subset hS y, inner_sum]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  rw [← inner_blockRestrict_left]

/-- Restriction to a block `B ∈ S` ignores `blockProj S`. -/
@[simp]
theorem blockRestrict_blockProj_of_mem {p : ℕ} {S : Finset (Finset (Fin p))}
    {B : Finset (Fin p)} (hB : B ∈ S) (x : EuclideanSpace ℝ (Fin p)) :
    blockRestrict B (blockProj S x) = blockRestrict B x := by
  ext ⟨b, hb⟩
  simp [show ∃ C ∈ S, b ∈ C from ⟨B, hB, hb⟩]

/-- For `S ⊆ P.parts`, `innerRes S x y = ⟪blockProj S x, blockProj S y⟫_ℝ`. -/
theorem innerRes_eq_inner_blockProj {p : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin p))} {S : Finset (Finset (Fin p))}
    (hS : S ⊆ P.parts) (x y : EuclideanSpace ℝ (Fin p)) :
    innerRes S x y = ⟪blockProj S x, blockProj S y⟫_ℝ := by
  rw [← innerRes_eq_inner_blockProj_left hS x (blockProj S y), innerRes_def, innerRes_def]
  refine Finset.sum_congr rfl fun B hBS ↦ ?_
  rw [blockRestrict_blockProj_of_mem hBS]

/-- For `S ⊆ P.parts`, `normResSq S x = ‖blockProj S x‖ ^ 2`. -/
theorem normResSq_eq_norm_blockProj_sq {p : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin p))} {S : Finset (Finset (Fin p))}
    (hS : S ⊆ P.parts) (x : EuclideanSpace ℝ (Fin p)) :
    normResSq S x = ‖blockProj S x‖ ^ 2 := by
  rw [normResSq_def, innerRes_eq_inner_blockProj hS, real_inner_self_eq_norm_sq]

/-- For `S ⊆ P.parts`, `normResSq S x ≤ ‖x‖ ^ 2`. -/
theorem normResSq_le_norm_sq {p : ℕ} {P : Finpartition (Finset.univ : Finset (Fin p))}
    {S : Finset (Finset (Fin p))} (hS : S ⊆ P.parts) (x : EuclideanSpace ℝ (Fin p)) :
    normResSq S x ≤ ‖x‖ ^ 2 := by
  rw [normResSq_eq_norm_blockProj_sq hS x, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  by_cases hex : ∃ B ∈ S, b ∈ B
  · simp [hex]
  · simp [hex, sq_nonneg]

/-- On `P.parts`, `innerRes P.parts x y = ⟪x, y⟫_ℝ`. -/
@[simp]
theorem innerRes_parts {p : ℕ} (P : Finpartition (Finset.univ : Finset (Fin p)))
    (x y : EuclideanSpace ℝ (Fin p)) :
    innerRes P.parts x y = ⟪x, y⟫_ℝ := by
  rw [innerRes_eq_inner_blockProj_left Finset.Subset.rfl x y, blockProj_parts]

/-- On `P.parts`, `normResSq P.parts x = ‖x‖ ^ 2`. -/
@[simp]
theorem normResSq_parts {p : ℕ} (P : Finpartition (Finset.univ : Finset (Fin p)))
    (x : EuclideanSpace ℝ (Fin p)) :
    normResSq P.parts x = ‖x‖ ^ 2 := by
  rw [normResSq_def, innerRes_parts, real_inner_self_eq_norm_sq]

/-- If `x` vanishes outside blocks of `S ⊆ P.parts`, then `innerRes S x y = ⟪x, y⟫_ℝ`. -/
theorem innerRes_eq_inner_of_support {p : ℕ} {P : Finpartition (Finset.univ : Finset (Fin p))}
    {S : Finset (Finset (Fin p))} (hS : S ⊆ P.parts) {x : EuclideanSpace ℝ (Fin p)}
    (hx : ∀ b : Fin p, x b ≠ 0 → ∃ B ∈ S, b ∈ B) (y : EuclideanSpace ℝ (Fin p)) :
    innerRes S x y = ⟪x, y⟫_ℝ := by
  have hproj : blockProj S x = x := by
    ext b
    by_cases h0 : x b = 0
    · simp [h0]
    · simp [hx b h0]
  rw [innerRes_eq_inner_blockProj_left hS x y, hproj]

/-- If `x` vanishes outside blocks of `S ⊆ P.parts`, then `normResSq S x = ‖x‖ ^ 2`. -/
theorem normResSq_eq_norm_sq_of_support {p : ℕ} {P : Finpartition (Finset.univ : Finset (Fin p))}
    {S : Finset (Finset (Fin p))} (hS : S ⊆ P.parts) {x : EuclideanSpace ℝ (Fin p)}
    (hx : ∀ b : Fin p, x b ≠ 0 → ∃ B ∈ S, b ∈ B) :
    normResSq S x = ‖x‖ ^ 2 := by
  rw [normResSq_def, innerRes_eq_inner_of_support hS hx x, real_inner_self_eq_norm_sq]

end BlockPartitions

/-! ### Block-separable extended-real functionals and proximal decomposition -/

section BlockSeparable

/-- Block-separable extended-real functional `x ↦ ∑ B ∈ P.parts, hBlock B (blockRestrict B x)`. -/
def blockSepFun {p : ℕ} (P : Finpartition (Finset.univ : Finset (Fin p)))
    (hBlock : ∀ B : Finset (Fin p), EuclideanSpace ℝ B → EReal)
    (x : EuclideanSpace ℝ (Fin p)) : EReal :=
  ∑ B ∈ P.parts, hBlock B (blockRestrict B x)

/-- Defining formula for `blockSepFun`. -/
theorem blockSepFun_def {p : ℕ} (P : Finpartition (Finset.univ : Finset (Fin p)))
    (hBlock : ∀ B : Finset (Fin p), EuclideanSpace ℝ B → EReal)
    (x : EuclideanSpace ℝ (Fin p)) :
    blockSepFun P hBlock x = ∑ B ∈ P.parts, hBlock B (blockRestrict B x) := (rfl)

private lemma sum_ereal_ne_bot {ι : Type*} (s : Finset ι) (f : ι → EReal)
    (hf : ∀ i ∈ s, f i ≠ ⊥) : ∑ i ∈ s, f i ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, EReal.add_ne_bot_iff]
    exact ⟨hf a (Finset.mem_insert_self a s), ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)⟩

private lemma sum_ereal_ne_top_iff {ι : Type*} (s : Finset ι) (f : ι → EReal)
    (hf : ∀ i ∈ s, f i ≠ ⊥) : (∑ i ∈ s, f i) ≠ ⊤ ↔ ∀ i ∈ s, f i ≠ ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hbot : ∑ i ∈ s, f i ≠ ⊥ :=
      sum_ereal_ne_bot s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha_bot : f a ≠ ⊥ := hf a (Finset.mem_insert_self a s)
    constructor
    · intro hsum i hi
      rcases Finset.mem_insert.1 hi with rfl | his
      · intro hat; rw [hat, EReal.top_add_of_ne_bot hbot] at hsum; exact hsum rfl
      · refine (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)).1 ?_ i his
        intro hst; rw [hst, EReal.add_top_of_ne_bot ha_bot] at hsum; exact hsum rfl
    · intro hall
      have ha_top := hall a (Finset.mem_insert_self a s)
      have hs_top : ∑ i ∈ s, f i ≠ ⊤ :=
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)).2
          fun j hj ↦ hall j (Finset.mem_insert_of_mem hj)
      exact EReal.add_ne_top ha_top hs_top

private lemma sum_ereal_eq_coe_sum {ι : Type*} (s : Finset ι) (f : ι → EReal)
    (hbot : ∀ i ∈ s, f i ≠ ⊥) (htop : ∀ i ∈ s, f i ≠ ⊤) :
    ∑ i ∈ s, f i = ((∑ i ∈ s, (f i).toReal : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add,
      EReal.coe_toReal (htop a (Finset.mem_insert_self a s)) (hbot a (Finset.mem_insert_self a s)),
      ih (fun i hi ↦ hbot i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ htop i (Finset.mem_insert_of_mem hi))]

/-- Properness of `blockSepFun P hBlock` when each block component is proper. -/
theorem isProper_blockSepFun {p : ℕ} (P : Finpartition (Finset.univ : Finset (Fin p)))
    {hBlock : ∀ B : Finset (Fin p), EuclideanSpace ℝ B → EReal}
    (hprop : ∀ B ∈ P.parts, TauCeti.IsProper (hBlock B)) :
    TauCeti.IsProper (blockSepFun P hBlock) := by
  classical
  rw [TauCeti.isProper_iff]
  refine ⟨fun x ↦ sum_ereal_ne_bot P.parts _ fun B hB ↦ (hprop B hB).ne_bot _, ?_⟩
  choose u hu using fun B (hB : B ∈ P.parts) ↦ (hprop B hB).exists_ne_top
  let x₀ : EuclideanSpace ℝ (Fin p) :=
    ∑ B ∈ P.parts.attach, blockEmbed B.1 (u B.1 B.2)
  refine ⟨x₀, ?_⟩
  rw [blockSepFun_def, sum_ereal_ne_top_iff P.parts _ fun B hB ↦ (hprop B hB).ne_bot _]
  intro B hB
  have hres : blockRestrict B x₀ = u B hB := by
    dsimp [x₀]
    rw [map_sum, Finset.sum_eq_single ⟨B, hB⟩]
    · simp
    · rintro ⟨C, hC⟩ _ hCB
      have hne : B ≠ C := fun h ↦ hCB (Subtype.ext h.symm)
      exact blockRestrict_blockEmbed_of_disjoint (P.disjoint hB hC hne) _
    · intro hnot
      exact absurd (Finset.mem_attach P.parts ⟨B, hB⟩) hnot
  rw [hres]
  exact hu B hB

/-- Lower semicontinuity of `blockSepFun P hBlock` when each block component avoids `⊥` and is
lower semicontinuous. -/
theorem lowerSemicontinuous_blockSepFun {p : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin p)))
    {hBlock : ∀ B : Finset (Fin p), EuclideanSpace ℝ B → EReal}
    (hbot : ∀ B ∈ P.parts, ∀ v, hBlock B v ≠ ⊥)
    (hlsc : ∀ B ∈ P.parts, LowerSemicontinuous (hBlock B)) :
    LowerSemicontinuous (blockSepFun P hBlock) := by
  classical
  have haux : ∀ s : Finset (Finset (Fin p)), s ⊆ P.parts →
      LowerSemicontinuous fun x : EuclideanSpace ℝ (Fin p) ↦
        ∑ B ∈ s, hBlock B (blockRestrict B x) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact lowerSemicontinuous_const
    | @insert B s hBs ih =>
      have hBP : B ∈ P.parts := hs (Finset.mem_insert_self B s)
      have hsP : s ⊆ P.parts := fun C hC ↦ hs (Finset.mem_insert_of_mem hC)
      simp_rw [Finset.sum_insert hBs]
      refine ((hlsc B hBP).comp (blockRestrict B).continuous).add' (ih hsP) fun x ↦ ?_
      exact EReal.continuousAt_add
        (Or.inr (sum_ereal_ne_bot s _ fun C hC ↦ hbot C (hsP hC) _))
        (Or.inl (hbot B hBP _))
  exact haux P.parts Finset.Subset.rfl

/-- Epigraph convexity of `blockSepFun P hBlock` when each block component avoids `⊥` and has
convex real epigraph. -/
theorem convex_epigraph_blockSepFun {p : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin p)))
    {hBlock : ∀ B : Finset (Fin p), EuclideanSpace ℝ B → EReal}
    (hbot : ∀ B ∈ P.parts, ∀ v, hBlock B v ≠ ⊥)
    (hconv : ∀ B ∈ P.parts, Convex ℝ {q : EuclideanSpace ℝ B × ℝ | hBlock B q.1 ≤ q.2}) :
    Convex ℝ {q : EuclideanSpace ℝ (Fin p) × ℝ | blockSepFun P hBlock q.1 ≤ q.2} := by
  rintro ⟨x, rx⟩ hx ⟨y, ry⟩ hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add] at hx hy ⊢
  have hx_top : ∀ B ∈ P.parts, hBlock B (blockRestrict B x) ≠ ⊤ :=
    (sum_ereal_ne_top_iff P.parts _ fun B hB ↦ hbot B hB _).1
      (ne_top_of_le_ne_top (EReal.coe_ne_top rx) hx)
  have hy_top : ∀ B ∈ P.parts, hBlock B (blockRestrict B y) ≠ ⊤ :=
    (sum_ereal_ne_top_iff P.parts _ fun B hB ↦ hbot B hB _).1
      (ne_top_of_le_ne_top (EReal.coe_ne_top ry) hy)
  have hx_sum : blockSepFun P hBlock x =
      ((∑ B ∈ P.parts, (hBlock B (blockRestrict B x)).toReal : ℝ) : EReal) :=
    sum_ereal_eq_coe_sum P.parts _ (fun B hB ↦ hbot B hB _) hx_top
  have hy_sum : blockSepFun P hBlock y =
      ((∑ B ∈ P.parts, (hBlock B (blockRestrict B y)).toReal : ℝ) : EReal) :=
    sum_ereal_eq_coe_sum P.parts _ (fun B hB ↦ hbot B hB _) hy_top
  rw [hx_sum, EReal.coe_le_coe_iff] at hx
  rw [hy_sum, EReal.coe_le_coe_iff] at hy
  have hB_le : ∀ B ∈ P.parts, hBlock B (blockRestrict B (a • x + b • y)) ≤
      ((a * (hBlock B (blockRestrict B x)).toReal +
        b * (hBlock B (blockRestrict B y)).toReal : ℝ) : EReal) := fun B hB ↦ by
    rw [map_add, map_smul, map_smul]
    exact TauCeti.le_coe_of_convex_epigraph (hconv B hB) (hx_top B hB) (hy_top B hB) ha hb hab
  calc
    blockSepFun P hBlock (a • x + b • y)
        ≤ ∑ B ∈ P.parts, ((a * (hBlock B (blockRestrict B x)).toReal +
            b * (hBlock B (blockRestrict B y)).toReal : ℝ) : EReal) :=
      Finset.sum_le_sum hB_le
    _ = ((∑ B ∈ P.parts, (a * (hBlock B (blockRestrict B x)).toReal +
            b * (hBlock B (blockRestrict B y)).toReal) : ℝ) : EReal) := by
      rw [sum_ereal_eq_coe_sum P.parts _ (fun _ _ ↦ EReal.coe_ne_bot _)
        (fun _ _ ↦ EReal.coe_ne_top _)]
      congr 1
    _ ≤ ((a * rx + b * ry : ℝ) : EReal) := by
      rw [EReal.coe_le_coe_iff, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      nlinarith

/-- Block-wise subdifferential decomposition for `blockSepFun P hBlock`. -/
theorem mem_subdifferential_blockSepFun_iff {p : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin p)))
    {hBlock : ∀ B : Finset (Fin p), EuclideanSpace ℝ B → EReal}
    (hprop : ∀ B ∈ P.parts, TauCeti.IsProper (hBlock B)) (x v : EuclideanSpace ℝ (Fin p)) :
    v ∈ TauCeti.subdifferential (innerₗ _) (blockSepFun P hBlock) x ↔
      ∀ B ∈ P.parts, blockRestrict B v ∈
        TauCeti.subdifferential (innerₗ _) (hBlock B) (blockRestrict B x) := by
  classical
  constructor
  · intro hv B hB
    rw [TauCeti.mem_subdifferential_iff] at hv ⊢
    have hfx_top : ∀ C ∈ P.parts, hBlock C (blockRestrict C x) ≠ ⊤ :=
      (sum_ereal_ne_top_iff P.parts _ fun C hC ↦ (hprop C hC).ne_bot _).1 hv.2.1
    refine ⟨(hprop B hB).ne_bot _, hfx_top B hB, fun u ↦ ?_⟩
    let z : EuclideanSpace ℝ (Fin p) :=
      blockEmbed B u + ∑ C ∈ P.parts.erase B, blockEmbed C (blockRestrict C x)
    have hle := hv.2.2 z
    have hres_B : blockRestrict B z = u := by
      dsimp [z]
      rw [map_add, blockRestrict_blockEmbed, map_sum, Finset.sum_eq_zero, add_zero]
      intro C hC
      rw [Finset.mem_erase] at hC
      exact blockRestrict_blockEmbed_of_disjoint (P.disjoint hB hC.2 hC.1.symm) _
    have hres_C : ∀ C ∈ P.parts, C ≠ B → blockRestrict C z = blockRestrict C x := by
      intro C hC hCB
      dsimp [z]
      have hdisj : Disjoint C B := P.disjoint hC hB hCB
      rw [map_add, blockRestrict_blockEmbed_of_disjoint hdisj u, zero_add,
        map_sum, Finset.sum_eq_single C]
      · simp
      · intro D hD hDC
        rw [Finset.mem_erase] at hD
        have hdisjCD : Disjoint C D := P.disjoint hC hD.2 hDC.symm
        exact blockRestrict_blockEmbed_of_disjoint hdisjCD _
      · intro hnot
        exact absurd (Finset.mem_erase.2 ⟨hCB, hC⟩) hnot
    have hinner : innerₗ (EuclideanSpace ℝ (Fin p)) (z - x) v =
        innerₗ (EuclideanSpace ℝ B) (u - blockRestrict B x) (blockRestrict B v) := by
      rw [innerₗ_apply_apply, innerₗ_apply_apply, ← innerRes_parts P (z - x) v,
        innerRes_def, Finset.sum_eq_single B]
      · rw [map_sub, hres_B]
      · intro C hC hCB
        rw [map_sub, hres_C C hC hCB, sub_self, inner_zero_left]
      · intro hnot
        exact absurd hB hnot
    rw [hinner] at hle
    rcases eq_or_ne (hBlock B u) ⊤ with hu_top | hu_top
    · rw [hu_top]
      exact le_top
    · have hz_top : ∀ C ∈ P.parts, hBlock C (blockRestrict C z) ≠ ⊤ := fun C hC ↦ by
        by_cases hCB : C = B
        · subst hCB; rw [hres_B]; exact hu_top
        · rw [hres_C C hC hCB]; exact hfx_top C hC
      have hx_sum : blockSepFun P hBlock x =
          ((∑ C ∈ P.parts, (hBlock C (blockRestrict C x)).toReal : ℝ) : EReal) :=
        sum_ereal_eq_coe_sum P.parts _ (fun C hC ↦ (hprop C hC).ne_bot _) hfx_top
      have hz_sum : blockSepFun P hBlock z =
          ((∑ C ∈ P.parts, (hBlock C (blockRestrict C z)).toReal : ℝ) : EReal) :=
        sum_ereal_eq_coe_sum P.parts _ (fun C hC ↦ (hprop C hC).ne_bot _) hz_top
      rw [hx_sum, hz_sum, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
      have hdiff_sum : ∑ C ∈ P.parts, (hBlock C (blockRestrict C z)).toReal -
          ∑ C ∈ P.parts, (hBlock C (blockRestrict C x)).toReal =
          (hBlock B u).toReal - (hBlock B (blockRestrict B x)).toReal := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single B]
        · rw [hres_B]
        · intro C hC hCB; rw [hres_C C hC hCB, sub_self]
        · intro hnot; exact absurd hB hnot
      rw [← EReal.coe_toReal (hfx_top B hB) ((hprop B hB).ne_bot _),
        ← EReal.coe_toReal hu_top ((hprop B hB).ne_bot u), ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith
  · intro hv
    rw [TauCeti.mem_subdifferential_iff]
    have hfx_top : ∀ B ∈ P.parts, hBlock B (blockRestrict B x) ≠ ⊤ := fun B hB ↦
      TauCeti.ne_top_of_mem_subdifferential (innerₗ _) (hv B hB)
    refine ⟨sum_ereal_ne_bot P.parts _ fun B hB ↦ (hprop B hB).ne_bot _,
      (sum_ereal_ne_top_iff P.parts _ fun B hB ↦ (hprop B hB).ne_bot _).2 hfx_top, fun z ↦ ?_⟩
    by_cases hz_top : ∃ B ∈ P.parts, hBlock B (blockRestrict B z) = ⊤
    · obtain ⟨B, hB, hBz⟩ := hz_top
      have htop_sum : blockSepFun P hBlock z = ⊤ := by
        by_contra hnt
        exact absurd hBz ((sum_ereal_ne_top_iff P.parts _
          fun C hC ↦ (hprop C hC).ne_bot _).1 hnt B hB)
      rw [htop_sum]
      exact le_top
    · push Not at hz_top
      have hB_le : ∀ B ∈ P.parts,
          (hBlock B (blockRestrict B x)).toReal +
            ⟪blockRestrict B z - blockRestrict B x, blockRestrict B v⟫_ℝ ≤
          (hBlock B (blockRestrict B z)).toReal := fun B hB ↦ by
        have hmem := (TauCeti.mem_subdifferential_iff (innerₗ _)
          (f := hBlock B) (x := blockRestrict B x) (y := blockRestrict B v)).1 (hv B hB)
        have hsub := hmem.2.2 (blockRestrict B z)
        rw [← EReal.coe_toReal (hfx_top B hB) ((hprop B hB).ne_bot _),
          ← EReal.coe_toReal (hz_top B hB) ((hprop B hB).ne_bot _), ← EReal.coe_add,
          EReal.coe_le_coe_iff, innerₗ_apply_apply] at hsub
        exact hsub
      have hx_sum : blockSepFun P hBlock x =
          ((∑ B ∈ P.parts, (hBlock B (blockRestrict B x)).toReal : ℝ) : EReal) :=
        sum_ereal_eq_coe_sum P.parts _ (fun B hB ↦ (hprop B hB).ne_bot _) hfx_top
      have hz_sum : blockSepFun P hBlock z =
          ((∑ B ∈ P.parts, (hBlock B (blockRestrict B z)).toReal : ℝ) : EReal) :=
        sum_ereal_eq_coe_sum P.parts _ (fun B hB ↦ (hprop B hB).ne_bot _) hz_top
      rw [hx_sum, hz_sum, ← EReal.coe_add, EReal.coe_le_coe_iff, innerₗ_apply_apply,
        ← innerRes_parts P (z - x) v, innerRes_def]
      have hsum := Finset.sum_le_sum hB_le
      rw [Finset.sum_add_distrib] at hsum
      refine hsum.trans_eq' ?_
      congr 1

/-- Block-wise decomposition of `TauCeti.proximalMap` for any block-separable proper, lower
semicontinuous, convex functional `blockSepFun P ψBlock` (`B ∈ P.parts`). -/
theorem blockRestrict_proximalMap_blockSepFun {p : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin p)))
    {ψBlock : ∀ B : Finset (Fin p), EuclideanSpace ℝ B → EReal}
    (hprop : ∀ B ∈ P.parts, TauCeti.IsProper (ψBlock B))
    (hlsc : ∀ B ∈ P.parts, LowerSemicontinuous (ψBlock B))
    (hconv : ∀ B ∈ P.parts, Convex ℝ {q : EuclideanSpace ℝ B × ℝ | ψBlock B q.1 ≤ q.2})
    {γ : ℝ≥0} (hγ : 0 < γ) (x : EuclideanSpace ℝ (Fin p))
    {B : Finset (Fin p)} (hB : B ∈ P.parts) :
    blockRestrict B (TauCeti.proximalMap (blockSepFun P ψBlock) γ x) =
      TauCeti.proximalMap (ψBlock B) γ (blockRestrict B x) := by
  classical
  let pVec : EuclideanSpace ℝ (Fin p) :=
    ∑ C ∈ P.parts, blockEmbed C (TauCeti.proximalMap (ψBlock C) γ (blockRestrict C x))
  have hp_res : ∀ C ∈ P.parts,
      blockRestrict C pVec = TauCeti.proximalMap (ψBlock C) γ (blockRestrict C x) := by
    intro C hC
    dsimp [pVec]
    rw [map_sum, Finset.sum_eq_single C]
    · simp
    · intro D hD hDC
      exact blockRestrict_blockEmbed_of_disjoint (P.disjoint hC hD hDC.symm) _
    · intro hnot
      exact absurd hC hnot
  have hp_sub : (γ : ℝ)⁻¹ • (x - pVec) ∈
      TauCeti.subdifferential (innerₗ _) (blockSepFun P ψBlock) pVec := by
    rw [mem_subdifferential_blockSepFun_iff P hprop pVec ((γ : ℝ)⁻¹ • (x - pVec))]
    intro C hC
    rw [map_smul, map_sub, hp_res C hC]
    exact (lemma_charac_prox (hprop C hC) (hlsc C hC) (hconv C hC) hγ
      (blockRestrict C x) (TauCeti.proximalMap (ψBlock C) γ (blockRestrict C x))).1 rfl
  have hsep_prop : TauCeti.IsProper (blockSepFun P ψBlock) :=
    isProper_blockSepFun P hprop
  have hsep_conv : Convex ℝ {q : EuclideanSpace ℝ (Fin p) × ℝ | blockSepFun P ψBlock q.1 ≤ q.2} :=
    convex_epigraph_blockSepFun P (fun C hC ↦ (hprop C hC).ne_bot) hconv
  have hp_mem : pVec ∈ TauCeti.moreauYosidaResolvent (blockSepFun P ψBlock) γ x :=
    (TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hsep_prop hsep_conv hγ).2 hp_sub
  have hprox_mem : TauCeti.proximalMap (blockSepFun P ψBlock) γ x ∈
      TauCeti.moreauYosidaResolvent (blockSepFun P ψBlock) γ x :=
    TauCeti.proximalMap_mem_of_nonempty ⟨pVec, hp_mem⟩
  have huniq : TauCeti.proximalMap (blockSepFun P ψBlock) γ x = pVec :=
    TauCeti.subsingleton_moreauYosidaResolvent hsep_prop hsep_conv hγ x hprox_mem hp_mem
  rw [huniq, hp_res B hB]

/-- **Appendix A, Lemma 4.** Block-wise firm non-expansiveness
of `TauCeti.proximalMap (blockSepFun P φBlock) γ` on any subset `S ⊆ P.parts` for `0 < γ`. -/
theorem lemma_block_nonexpansive {p : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin p)))
    {φBlock : ∀ B : Finset (Fin p), EuclideanSpace ℝ B → EReal}
    (hprop : ∀ B ∈ P.parts, TauCeti.IsProper (φBlock B))
    (hlsc : ∀ B ∈ P.parts, LowerSemicontinuous (φBlock B))
    (hconv : ∀ B ∈ P.parts, Convex ℝ {q : EuclideanSpace ℝ B × ℝ | φBlock B q.1 ≤ q.2})
    {γ : ℝ≥0} (hγ : 0 < γ) {S : Finset (Finset (Fin p))} (hS : S ⊆ P.parts)
    (x x' : EuclideanSpace ℝ (Fin p)) :
    let z := TauCeti.proximalMap (blockSepFun P φBlock) γ x
    let z' := TauCeti.proximalMap (blockSepFun P φBlock) γ x'
    normResSq S (z - z') ≤ innerRes S (z - z') (x - x') := by
  intro z z'
  rw [normResSq_def, innerRes_def, innerRes_def]
  refine Finset.sum_le_sum fun B hB ↦ ?_
  have hBP := hS hB
  rw [map_sub, map_sub]
  dsimp [z, z']
  rw [blockRestrict_proximalMap_blockSepFun P hprop hlsc hconv hγ x hBP,
    blockRestrict_proximalMap_blockSepFun P hprop hlsc hconv hγ x' hBP,
    real_inner_self_eq_norm_sq]
  exact TauCeti.norm_proximalMap_sub_sq_le_inner (hprop B hBP) (hconv B hBP) (hlsc B hBP) hγ
    (blockRestrict B x) (blockRestrict B x')

/-- Specialization of `lemma_block_nonexpansive` to `γ = 1`, matching the literal statement of
Appendix A Lemma 4 in `arXiv:1707.06468v3`. -/
theorem lemma_block_nonexpansive_one {p : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin p)))
    {φBlock : ∀ B : Finset (Fin p), EuclideanSpace ℝ B → EReal}
    (hprop : ∀ B ∈ P.parts, TauCeti.IsProper (φBlock B))
    (hlsc : ∀ B ∈ P.parts, LowerSemicontinuous (φBlock B))
    (hconv : ∀ B ∈ P.parts, Convex ℝ {q : EuclideanSpace ℝ B × ℝ | φBlock B q.1 ≤ q.2})
    {S : Finset (Finset (Fin p))} (hS : S ⊆ P.parts)
    (x x' : EuclideanSpace ℝ (Fin p)) :
    let z := TauCeti.proximalMap (blockSepFun P φBlock) 1 x
    let z' := TauCeti.proximalMap (blockSepFun P φBlock) 1 x'
    normResSq S (z - z') ≤ innerRes S (z - z') (x - x') :=
  lemma_block_nonexpansive P hprop hlsc hconv one_pos hS x x'

end BlockSeparable

end Papers.arxiv_1707_06468
