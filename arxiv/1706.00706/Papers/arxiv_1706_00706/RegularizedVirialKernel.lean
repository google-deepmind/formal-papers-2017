module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wanwan Wang, "Existence and nonexistence of
solutions to Choquard equations", arXiv:1706.00706v1, https://arxiv.org/abs/1706.00706v1.
Original paper copyright (c) 2017 Wanwan Wang, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_1706_00706.Defs
public import Papers.arxiv_1706_00706.LocalVirial

import Papers.arxiv_1706_00706.PohozaevPowerIBP
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Regularized Riesz Kernel and Symmetrized Virial Kernels

This module defines the smooth $\varepsilon$-regularized Riesz kernel
$K_\varepsilon(z) = C_{N,\alpha}(\|z\|^2 + \varepsilon^2)^{(\alpha - N)/2}$ together with the
single-sided and symmetrized virial kernels (`virialSingleKernel`, `virialKernelPair`, and
`virialLimitKernelPair`), establishing the divergence identity along an orthonormal basis,
symmetrization algebra, and scale-invariant Riesz kernel domination bounds.

## Main declarations

* `Papers.arxiv_1706_00706.regRieszKernel`: smooth $\varepsilon$-regularized Riesz kernel
  $C_{N,\alpha}(\|z\|^2 + \varepsilon^2)^{(\alpha - N)/2}$.
* `Papers.arxiv_1706_00706.virialSingleKernel`, `Papers.arxiv_1706_00706.virialKernelPair`,
  `Papers.arxiv_1706_00706.virialLimitKernelPair`,
  `Papers.arxiv_1706_00706.virialLimitKernelPair_def`: single-sided, regularized symmetrized,
  and $\varepsilon = 0$ symmetrized virial kernels on $\mathbb{R}^N \times \mathbb{R}^N$.
* `Papers.arxiv_1706_00706.exists_virialKernelPair_bound`,
  `Papers.arxiv_1706_00706.exists_virialLimitKernelPair_bound`,
  `Papers.arxiv_1706_00706.rpow_sub_two_mul_sq`: scale-invariant Riesz kernel domination
  bounds off the diagonal $z_1 \neq z_2$ and real-power reduction identity.

## Source correspondence

* `main.tex` (`arXiv:1706.00706v1`), Lemma 4.1
  (lines 453–461): `virialLimitKernelPair`, `exists_virialLimitKernelPair_bound`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_1706_00706

open TauCeti ContinuousLinearMap Filter InnerProductSpace _root_.MeasureTheory Metric Module
open Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)

/-! ### 1. Regularized Riesz kernel and single-sided virial kernel -/

section RegularizedKernels

/-- Positive-power comparison $(\|z\|^2 + \varepsilon^2)^e \le \|z\|^{2e}$ for $e \le 0$ and
$z \neq 0$. -/
lemma rpow_sq_add_sq_le {N : ℕ} {z : ℝ^[N]} (hz : z ≠ 0) {ε e : ℝ} (he : e ≤ 0) :
    (‖z‖ ^ 2 + ε ^ 2) ^ e ≤ ‖z‖ ^ (2 * e) := by
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have h1 : (‖z‖ ^ 2 + ε ^ 2) ^ e ≤ (‖z‖ ^ 2) ^ e :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [sq_nonneg ε]) he
  have heq : (‖z‖ ^ 2) ^ e = ‖z‖ ^ (2 * e) := by
    rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul hpos.le]; simp only [Nat.cast_ofNat]
  rwa [heq] at h1

/-- Real power identity $x^{e - 2} x^2 = x^e$ for $x > 0$. -/
lemma rpow_sub_two_mul_sq {x e : ℝ} (hx : 0 < x) : x ^ (e - 2) * x ^ 2 = x ^ e := by
  rw [← Real.rpow_natCast x 2, ← Real.rpow_add hx]; congr 1; ring

/-- Pointwise convergence $(\|z\|^2 + \varepsilon_k^2)^e \to \|z\|^{2e}$ as
$\varepsilon_k \to 0$ for $z \neq 0$. -/
lemma tendsto_rpow_sq_add_sq {N : ℕ} {z : ℝ^[N]} (hz : z ≠ 0)
    {εseq : ℕ → ℝ} (hε : Tendsto εseq atTop (𝓝 0)) (e : ℝ) :
    Tendsto (fun k : ℕ ↦ (‖z‖ ^ 2 + (εseq k) ^ 2) ^ e) atTop (𝓝 (‖z‖ ^ (2 * e))) := by
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have ht0 : Tendsto (fun k : ℕ ↦ ‖z‖ ^ 2 + (εseq k) ^ 2) atTop (𝓝 (‖z‖ ^ 2)) := by
    simpa using (tendsto_const_nhds (x := ‖z‖ ^ 2)).add (hε.pow 2)
  have ht := ht0.rpow_const (p := e) (Or.inl (by positivity : ‖z‖ ^ 2 ≠ 0))
  have heq : (‖z‖ ^ 2) ^ e = ‖z‖ ^ (2 * e) := by
    rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul hpos.le]; simp only [Nat.cast_ofNat]
  rwa [heq] at ht

/-- Pointwise bound $|\langle x - y, x \rangle \varphi_\lambda(x)| \le (2/\lambda + 1) \|x - y\|$
for $\lambda > 0$. -/
lemma abs_inner_sub_mul_cutoff_le {N : ℕ} {lam : ℝ} (hlam : 0 < lam) (x y : ℝ^[N]) :
    |⟪x - y, x⟫_ℝ * choquardVirialCutoff lam x| ≤ (2 / lam + 1) * ‖x - y‖ := by
  by_cases hx : 2 / lam ≤ ‖x‖
  · rw [choquardVirialCutoff_eq_zero_of_le_norm hlam hx, mul_zero, abs_zero]; positivity
  · push Not at hx
    rw [abs_mul, abs_of_nonneg (choquardVirialCutoff_nonneg lam x)]
    calc _ ≤ (‖x - y‖ * ‖x‖) * 1 := mul_le_mul (abs_real_inner_le_norm _ _)
            (choquardVirialCutoff_le_one lam x) (choquardVirialCutoff_nonneg lam x) (by positivity)
      _ ≤ (2 / lam + 1) * ‖x - y‖ := by
          rw [mul_one, mul_comm]; exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

/-- Continuity of $x \mapsto \langle x, \nabla \varphi_\lambda(x) \rangle$ on $\mathbb{R}^N$. -/
lemma continuous_inner_gradient_cutoff (N : ℕ) (lam : ℝ) :
    Continuous (fun x : ℝ^[N] ↦ ⟪x, ∇ (choquardVirialCutoff lam) x⟫_ℝ) :=
  continuous_id.inner
    (ContDiff.continuous_gradient (contDiff_choquardVirialCutoff lam) (by simp))

/-- Smooth $\varepsilon$-regularized Riesz kernel
$K_\varepsilon(z) = C_{N,\alpha}(\|z\|^2 + \varepsilon^2)^{(\alpha - N)/2}$ on $\mathbb{R}^N$. -/
def regRieszKernel (N : ℕ) (α ε : ℝ) (z : ℝ^[N]) : ℝ :=
  rieszNormConst N α * (‖z‖ ^ 2 + ε ^ 2) ^ ((α - (N : ℝ)) / 2)

/-- Definitional formula for `Papers.arxiv_1706_00706.regRieszKernel`. -/
theorem regRieszKernel_def (N : ℕ) (α ε : ℝ) (z : ℝ^[N]) :
    regRieszKernel N α ε z =
      rieszNormConst N α * (‖z‖ ^ 2 + ε ^ 2) ^ ((α - (N : ℝ)) / 2) := by
  rfl

/-- Nonnegativity of `regRieszKernel` for $0 < \alpha < N$. -/
lemma regRieszKernel_nonneg {N : ℕ} {α : ℝ} (hα₀ : 0 < α) (hαN : α < (N : ℝ))
    (ε : ℝ) (z : ℝ^[N]) : 0 ≤ regRieszKernel N α ε z :=
  mul_nonneg (rieszNormConst_nonneg hα₀ hαN) (Real.rpow_nonneg (by positivity) _)

/-- Reflection symmetry $K_\varepsilon(x - y) = K_\varepsilon(y - x)$. -/
lemma regRieszKernel_sub_comm (N : ℕ) (α ε : ℝ) (x y : ℝ^[N]) :
    regRieszKernel N α ε (x - y) = regRieszKernel N α ε (y - x) := by
  simp [regRieszKernel, norm_sub_rev]

/-- Pointwise domination $K_\varepsilon(z) \le I_\alpha(z)$ for $0 < \alpha < N$ and $z \neq 0$. -/
lemma regRieszKernel_le_choquardRieszKernel {N : ℕ} {α : ℝ}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (ε : ℝ) {z : ℝ^[N]} (hz : z ≠ 0) :
    regRieszKernel N α ε z ≤ choquardRieszKernel N α z := by
  rw [regRieszKernel, choquardRieszKernel_def]
  have heq : ‖z‖ ^ (α - (N : ℝ)) = ‖z‖ ^ (2 * ((α - (N : ℝ)) / 2)) := by ring_nf
  rw [heq]
  exact mul_le_mul_of_nonneg_left
    (rpow_sq_add_sq_le (ε := ε) (e := (α - (N : ℝ)) / 2) hz (by linarith [hαN]))
    (rieszNormConst_nonneg hα₀ hαN)

/-- Smoothness of `regRieszKernel N α ε` for $\varepsilon \neq 0$. -/
lemma contDiff_regRieszKernel (N : ℕ) (α : ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    ContDiff ℝ (⊤ : ℕ∞) (regRieszKernel N α ε) :=
  contDiff_const.mul (ContDiff.rpow_const_of_ne ((contDiff_norm_sq ℝ).add contDiff_const)
    fun _ ↦ (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hε)).ne')

private lemma lineDeriv_regRieszKernel (N : ℕ) (α : ℝ) {ε : ℝ} (hε : ε ≠ 0) (z ξ : ℝ^[N]) :
    lineDeriv ℝ (regRieszKernel N α ε) z ξ =
      (α - (N : ℝ)) * rieszNormConst N α *
        (‖z‖ ^ 2 + ε ^ 2) ^ ((α - (N : ℝ)) / 2 - 1) * ⟪z, ξ⟫_ℝ := by
  have hd0 : HasDerivAt (fun t : ℝ ↦ (‖z‖ ^ 2 + ε ^ 2) + (2 * ⟪z, ξ⟫_ℝ) * t + ⟪ξ, ξ⟫_ℝ * t ^ 2)
      (2 * ⟪z, ξ⟫_ℝ) 0 := by
    have h1' := (hasDerivAt_const (0 : ℝ) (‖z‖ ^ 2 + ε ^ 2)).fun_add
      ((hasDerivAt_id (0 : ℝ)).const_mul (2 * ⟪z, ξ⟫_ℝ))
    have h1 : HasDerivAt (fun t : ℝ ↦ (‖z‖ ^ 2 + ε ^ 2) + (2 * ⟪z, ξ⟫_ℝ) * t)
        (2 * ⟪z, ξ⟫_ℝ) 0 := by
      simpa only [id_eq, mul_one, zero_add] using h1'
    have h2' := (hasDerivAt_pow 2 (0 : ℝ)).const_mul ⟪ξ, ξ⟫_ℝ
    have h2 : HasDerivAt (fun t : ℝ ↦ ⟪ξ, ξ⟫_ℝ * t ^ 2) 0 0 := by
      simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_zero] using h2'
    simpa only [add_zero] using h1.fun_add h2
  have hquad : (fun t : ℝ ↦ ‖z + t • ξ‖ ^ 2 + ε ^ 2) =
      fun t : ℝ ↦ (‖z‖ ^ 2 + ε ^ 2) + (2 * ⟪z, ξ⟫_ℝ) * t + ⟪ξ, ξ⟫_ℝ * t ^ 2 := by
    funext t
    rw [← real_inner_self_eq_norm_sq (z + t • ξ), ← real_inner_self_eq_norm_sq z, inner_add_left,
      inner_add_right, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_comm ξ z]
    ring
  have hd1 : HasDerivAt (fun t : ℝ ↦ ‖z + t • ξ‖ ^ 2 + ε ^ 2) (2 * ⟪z, ξ⟫_ℝ) 0 := hquad ▸ hd0
  have hd2 := (hd1.rpow_const (p := (α - (N : ℝ)) / 2) (Or.inl
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hε)).ne')).const_mul
    (rieszNormConst N α)
  simp only [zero_smul, add_zero] at hd2
  have hline : HasDerivAt (fun t : ℝ ↦ z + t • ξ) ξ 0 := by
    simpa only [id_eq, one_smul, zero_add] using
      (hasDerivAt_const (0 : ℝ) z).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const ξ)
  have hd3 : HasDerivAt (fun y : ℝ ↦ regRieszKernel N α ε (z + y • ξ))
      ((fderiv ℝ (regRieszKernel N α ε) z) ξ) 0 := by
    have hcomp := (((contDiff_regRieszKernel N α hε).differentiable (by simp)
      (z + (0 : ℝ) • ξ)).hasFDerivAt).comp_hasDerivAt (0 : ℝ) hline
    simpa only [Function.comp_def, zero_smul, add_zero, regRieszKernel] using hcomp
  rw [((contDiff_regRieszKernel N α hε).differentiable (by simp) z).lineDeriv_eq_fderiv,
    hd3.unique hd2]
  ring

/-- Single-sided regularized virial kernel arising from the divergence
$\sum_j \partial_{e_j} [K_\varepsilon(x - y) \varphi_\lambda(x) x_j]$. -/
def virialSingleKernel (N : ℕ) (α ε lam : ℝ) (x y : ℝ^[N]) : ℝ :=
  (α - (N : ℝ)) * rieszNormConst N α *
    (‖x - y‖ ^ 2 + ε ^ 2) ^ ((α - (N : ℝ)) / 2 - 1) *
    ⟪x - y, x⟫_ℝ * choquardVirialCutoff lam x +
  regRieszKernel N α ε (x - y) *
    ((N : ℝ) * choquardVirialCutoff lam x + ⟪x, ∇ (choquardVirialCutoff lam) x⟫_ℝ)

/-- Joint continuity of `virialSingleKernel` on $\mathbb{R}^N \times \mathbb{R}^N$ for
$\varepsilon \neq 0$. -/
lemma continuous_virialSingleKernel (N : ℕ) (α : ℝ) {ε lam : ℝ} (hε : ε ≠ 0) :
    Continuous (fun z : ℝ^[N] × ℝ^[N] ↦ virialSingleKernel N α ε lam z.1 z.2) := by
  have hk1_cd : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ^[N] × ℝ^[N] ↦
      (‖z.1 - z.2‖ ^ 2 + ε ^ 2) ^ ((α - (N : ℝ)) / 2 - 1)) :=
    ContDiff.rpow_const_of_ne (((contDiff_fst.sub contDiff_snd).norm_sq ℝ).add contDiff_const)
      fun _ ↦ (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hε)).ne'
  have hk1 : Continuous (fun z : ℝ^[N] × ℝ^[N] ↦
      (‖z.1 - z.2‖ ^ 2 + ε ^ 2) ^ ((α - (N : ℝ)) / 2 - 1)) := hk1_cd.continuous
  have hk2 := (contDiff_regRieszKernel N α hε).continuous.comp (continuous_fst.sub continuous_snd)
  have hc := (contDiff_choquardVirialCutoff (N := N) lam).continuous
  have hgc : Continuous (fun z : ℝ^[N] × ℝ^[N] ↦ ⟪z.1, ∇ (choquardVirialCutoff lam) z.1⟫_ℝ) :=
    (continuous_inner_gradient_cutoff N lam).comp continuous_fst
  dsimp only [virialSingleKernel]
  exact (((continuous_const.mul hk1).mul
    ((continuous_fst.sub continuous_snd).inner continuous_fst)).mul
    (hc.comp continuous_fst)).add
    (hk2.mul ((continuous_const.mul (hc.comp continuous_fst)).add hgc))

/-- Norm domination for Riesz-bounded product kernels multiplied by $|u(y)|^r |u(x)|^s$. -/
lemma abs_kernel_mul_rpow_le {N : ℕ} {α r s C : ℝ} {K : ℝ^[N] × ℝ^[N] → ℝ}
    {u : ChoquardH1 N} {z : ℝ^[N] × ℝ^[N]}
    (hK : |K z| ≤ C * choquardRieszKernel N α (z.1 - z.2)) :
    ‖K z * |W1p.value u z.2| ^ r * |W1p.value u z.1| ^ s‖ ≤
      C * (choquardRieszKernel N α (z.1 - z.2) *
        |W1p.value u z.2| ^ r * |W1p.value u z.1| ^ s) := by
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  calc _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg (abs_nonneg _) _))
        (Real.rpow_nonneg (abs_nonneg _) _)
    _ = _ := by ring

/-- Divergence identity
$\sum_{j=1}^N \partial_{e_j}(K_\varepsilon(x - y) \varphi_\lambda(x) \langle x, e_j \rangle) =
\mathrm{virialSingleKernel}(x, y)$. -/
lemma sum_lineDeriv_regRiesz_cutoff_basis {N : ℕ} (α : ℝ) {ε lam : ℝ} (hε : ε ≠ 0)
    (x y : ℝ^[N]) :
    (∑ j : Fin N, lineDeriv ℝ
      (fun z : ℝ^[N] ↦ regRieszKernel N α ε (z - y) *
        (choquardVirialCutoff lam z * ⟪z, EuclideanSpace.basisFun (Fin N) ℝ j⟫_ℝ))
      x (EuclideanSpace.basisFun (Fin N) ℝ j)) =
      virialSingleKernel N α ε lam x y := by
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  have hld_j : ∀ j : Fin N, lineDeriv ℝ
      (fun z ↦ regRieszKernel N α ε (z - y) * (choquardVirialCutoff lam z * ⟪z, b j⟫_ℝ)) x (b j) =
      lineDeriv ℝ (regRieszKernel N α ε) (x - y) (b j) * (choquardVirialCutoff lam x * ⟪x, b j⟫_ℝ) +
      regRieszKernel N α ε (x - y) *
        (⟪∇ (choquardVirialCutoff lam) x, b j⟫_ℝ * ⟪x, b j⟫_ℝ + choquardVirialCutoff lam x) := by
    intro j
    have h1 : HasFDerivAt (fun z : ℝ^[N] ↦ regRieszKernel N α ε (z - y))
        (fderiv ℝ (regRieszKernel N α ε) (x - y)) x := by
      have hc := (((contDiff_regRieszKernel N α hε).differentiable (by simp)
        (x - y)).hasFDerivAt).comp x ((hasFDerivAt_id x).sub_const y)
      simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using hc
    let wj : ℝ^[N] → ℝ := fun z ↦ choquardVirialCutoff lam z * ⟪z, b j⟫_ℝ
    have hwj_cd : ContDiff ℝ (⊤ : ℕ∞) wj :=
      (contDiff_choquardVirialCutoff lam).mul (contDiff_id.inner ℝ contDiff_const)
    have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ regRieszKernel N α ε (z - y) * wj z) :=
      ((contDiff_regRieszKernel N α hε).comp (contDiff_id.sub contDiff_const)).mul hwj_cd
    rw [(hcd.differentiable (by simp) x).lineDeriv_eq_fderiv,
      show (fun z ↦ regRieszKernel N α ε (z - y) * wj z) =
        (fun z ↦ regRieszKernel N α ε (z - y)) * wj from rfl,
      (h1.mul ((hwj_cd.differentiable (by simp) x).hasFDerivAt)).fderiv,
      add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      ← ((contDiff_regRieszKernel N α hε).differentiable (by simp) (x - y)).lineDeriv_eq_fderiv,
      ← (hwj_cd.differentiable (by simp) x).lineDeriv_eq_fderiv]
    have hwj_ld : lineDeriv ℝ wj x (b j) =
        ⟪∇ (choquardVirialCutoff lam) x, b j⟫_ℝ * ⟪x, b j⟫_ℝ + choquardVirialCutoff lam x := by
      have ha := ((contDiff_choquardVirialCutoff lam).differentiable (by simp) x).hasFDerivAt
      have hb : HasFDerivAt (fun z : ℝ^[N] ↦ ⟪z, b j⟫_ℝ) (innerSL ℝ (b j)) x := by
        have hfn : (fun z : ℝ^[N] ↦ ⟪z, b j⟫_ℝ) = (innerSL ℝ (b j) : ℝ^[N] → ℝ) :=
          funext fun z ↦ by rw [innerSL_apply_apply, real_inner_comm]
        rw [hfn]; exact (innerSL ℝ (b j)).hasFDerivAt
      rw [(hwj_cd.differentiable (by simp) x).lineDeriv_eq_fderiv,
        show wj = choquardVirialCutoff lam * fun z : ℝ^[N] ↦ ⟪z, b j⟫_ℝ from rfl,
        (ha.mul hb).fderiv, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        innerSL_apply_apply, ← inner_gradient_left, real_inner_comm (b j) (b j),
        real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow, mul_one]; ring
    rw [hwj_ld]; dsimp only [wj]; ring
  rw [Finset.sum_congr rfl fun j _ ↦ hld_j j, Finset.sum_add_distrib]
  dsimp only [virialSingleKernel]; congr 1
  · simp_rw [lineDeriv_regRieszKernel N α hε]
    have hterm : ∀ j : Fin N, (α - (N : ℝ)) * rieszNormConst N α *
          (‖x - y‖ ^ 2 + ε ^ 2) ^ ((α - (N : ℝ)) / 2 - 1) * ⟪x - y, b j⟫_ℝ *
          (choquardVirialCutoff lam x * ⟪x, b j⟫_ℝ) =
        ((α - (N : ℝ)) * rieszNormConst N α *
          (‖x - y‖ ^ 2 + ε ^ 2) ^ ((α - (N : ℝ)) / 2 - 1) * choquardVirialCutoff lam x) *
          (⟪x - y, b j⟫_ℝ * ⟪b j, x⟫_ℝ) := fun j ↦ by rw [real_inner_comm (b j) x]; ring
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.mul_sum, b.sum_inner_mul_inner]; ring
  · rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul,
      show (∑ j : Fin N, ⟪∇ (choquardVirialCutoff lam) x, b j⟫_ℝ * ⟪x, b j⟫_ℝ) =
        ⟪x, ∇ (choquardVirialCutoff lam) x⟫_ℝ by
          rw [real_inner_comm (∇ (choquardVirialCutoff lam) x) x,
            ← b.sum_inner_mul_inner (∇ (choquardVirialCutoff lam) x) x]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm (b j) x], add_comm]

/-- Fixed-$\varepsilon$ Riesz kernel bound for `virialSingleKernel` when $x \neq y$. -/
lemma abs_virialSingleKernel_le {N : ℕ} {α : ℝ} (hα₀ : 0 < α) (hαN : α < (N : ℝ))
    {C_cut : ℝ} (hC_cut : ∀ lam x, ‖x‖ * ‖∇ (choquardVirialCutoff (N := N) lam) x‖ ≤ C_cut)
    {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε) {x y : ℝ^[N]} (hne : x ≠ y) :
    |virialSingleKernel N α ε lam x y| ≤
      (((N : ℝ) - α) * (2 / lam + 1) * ε⁻¹ + ((N : ℝ) + C_cut)) *
        choquardRieszKernel N α (x - y) := by
  have hK : 0 ≤ rieszNormConst N α := rieszNormConst_nonneg hα₀ hαN
  have hk_le := regRieszKernel_le_choquardRieszKernel hα₀ hαN ε (sub_ne_zero.mpr hne)
  have haN : |α - (N : ℝ)| = (N : ℝ) - α := (abs_of_neg (sub_neg.mpr hαN)).trans (by ring)
  have hbase_pos : 0 < ‖x - y‖ ^ 2 + ε ^ 2 := by positivity
  have hnorm_le : ‖x - y‖ ≤ (‖x - y‖ ^ 2 + ε ^ 2) ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow]
    calc ‖x - y‖ = Real.sqrt (‖x - y‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (‖x - y‖ ^ 2 + ε ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
  have hexp_split : (‖x - y‖ ^ 2 + ε ^ 2) ^ ((α - (N : ℝ)) / 2 - 1) *
      (‖x - y‖ ^ 2 + ε ^ 2) ^ ((1 : ℝ) / 2) ≤
      ε⁻¹ * (‖x - y‖ ^ 2 + ε ^ 2) ^ ((α - (N : ℝ)) / 2) := by
    rw [← Real.rpow_add hbase_pos,
      show (α - (N : ℝ)) / 2 - 1 + (1 : ℝ) / 2 = -(1 / 2 : ℝ) + (α - (N : ℝ)) / 2 by ring,
      Real.rpow_add hbase_pos]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hbase_pos.le _)
    have hhalf : (ε ^ 2) ^ (-(1 / 2 : ℝ)) = ε⁻¹ := by
      rw [← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le,
        show (2 : ℕ) * -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    rw [← hhalf]
    exact Real.rpow_le_rpow_of_nonpos (by positivity)
      (by linarith [sq_nonneg ‖x - y‖]) (by norm_num)
  have ht1 : |(α - (N : ℝ)) * rieszNormConst N α *
      (‖x - y‖ ^ 2 + ε ^ 2) ^ ((α - (N : ℝ)) / 2 - 1) *
      ⟪x - y, x⟫_ℝ * choquardVirialCutoff lam x| ≤
      ((N : ℝ) - α) * (2 / lam + 1) * ε⁻¹ * choquardRieszKernel N α (x - y) := by
    rw [mul_assoc (_ * _ * _), abs_mul, abs_mul, abs_mul, haN, abs_of_nonneg hK,
      abs_of_nonneg (Real.rpow_nonneg hbase_pos.le _)]
    calc ((N : ℝ) - α) * rieszNormConst N α * (‖x - y‖ ^ 2 + ε ^ 2) ^ ((α - (N : ℝ)) / 2 - 1) *
            |⟪x - y, x⟫_ℝ * choquardVirialCutoff lam x|
        ≤ ((N : ℝ) - α) * rieszNormConst N α *
            ((‖x - y‖ ^ 2 + ε ^ 2) ^ ((α - (N : ℝ)) / 2 - 1) *
              ((2 / lam + 1) * (‖x - y‖ ^ 2 + ε ^ 2) ^ ((1 : ℝ) / 2))) := by
          rw [mul_assoc (_ * _)]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            ((abs_inner_sub_mul_cutoff_le hlam x y).trans
              (mul_le_mul_of_nonneg_left hnorm_le (by positivity)))
            (Real.rpow_nonneg hbase_pos.le _)) (by positivity)
      _ = ((N : ℝ) - α) * (2 / lam + 1) * (rieszNormConst N α *
            ((‖x - y‖ ^ 2 + ε ^ 2) ^ ((α - (N : ℝ)) / 2 - 1) *
              (‖x - y‖ ^ 2 + ε ^ 2) ^ ((1 : ℝ) / 2))) := by ring
      _ ≤ ((N : ℝ) - α) * (2 / lam + 1) * (rieszNormConst N α *
            (ε⁻¹ * (‖x - y‖ ^ 2 + ε ^ 2) ^ ((α - (N : ℝ)) / 2))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hexp_split hK) (by positivity)
      _ = ((N : ℝ) - α) * (2 / lam + 1) * ε⁻¹ * regRieszKernel N α ε (x - y) := by
          rw [regRieszKernel]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hk_le (by positivity)
  have ht2 : |regRieszKernel N α ε (x - y) *
      ((N : ℝ) * choquardVirialCutoff lam x + ⟪x, ∇ (choquardVirialCutoff lam) x⟫_ℝ)| ≤
      ((N : ℝ) + C_cut) * choquardRieszKernel N α (x - y) := by
    rw [abs_mul, abs_of_nonneg (regRieszKernel_nonneg hα₀ hαN ε _)]
    have hlin : |(N : ℝ) * choquardVirialCutoff lam x + ⟪x, ∇ (choquardVirialCutoff lam) x⟫_ℝ| ≤
        (N : ℝ) + C_cut := by
      have h1 : |(N : ℝ) * choquardVirialCutoff lam x| ≤ (N : ℝ) * 1 := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg N),
          abs_of_nonneg (choquardVirialCutoff_nonneg lam x)]
        exact mul_le_mul_of_nonneg_left (choquardVirialCutoff_le_one lam x) (Nat.cast_nonneg N)
      have h2 := (abs_real_inner_le_norm x (∇ (choquardVirialCutoff lam) x)).trans (hC_cut lam x)
      linarith [abs_add_le ((N : ℝ) * choquardVirialCutoff lam x)
        ⟪x, ∇ (choquardVirialCutoff lam) x⟫_ℝ]
    calc _ ≤ choquardRieszKernel N α (x - y) * ((N : ℝ) + C_cut) :=
          mul_le_mul hk_le hlin (abs_nonneg _) (choquardRieszKernel_nonneg hα₀ hαN _)
      _ = _ := by ring
  dsimp only [virialSingleKernel]
  linarith [abs_add_le
    ((α - (N : ℝ)) * rieszNormConst N α *
      (‖x - y‖ ^ 2 + ε ^ 2) ^ ((α - (N : ℝ)) / 2 - 1) * ⟪x - y, x⟫_ℝ * choquardVirialCutoff lam x)
    (regRieszKernel N α ε (x - y) *
      ((N : ℝ) * choquardVirialCutoff lam x + ⟪x, ∇ (choquardVirialCutoff lam) x⟫_ℝ))]

end RegularizedKernels

/-! ### 2. Symmetrized virial kernels and scale-invariant Riesz domination -/

section SymmetrizedKernels

/-- Regularized symmetrized virial kernel on $\mathbb{R}^N \times \mathbb{R}^N$ obtained by
averaging $(x, y)$ and $(y, x)$ contributions at scale $\lambda$ and regularization
$\varepsilon$. -/
def virialKernelPair (N : ℕ) (α ε lam : ℝ) (z : ℝ^[N] × ℝ^[N]) : ℝ :=
  (α - (N : ℝ)) * rieszNormConst N α *
    (‖z.1 - z.2‖ ^ 2 + ε ^ 2) ^ ((α - (N : ℝ)) / 2 - 1) *
    (‖z.1 - z.2‖ ^ 2 * choquardVirialCutoff lam z.1 +
      ⟪z.1 - z.2, z.2⟫_ℝ * (choquardVirialCutoff lam z.1 - choquardVirialCutoff lam z.2)) +
  regRieszKernel N α ε (z.1 - z.2) *
    ((N : ℝ) * (choquardVirialCutoff lam z.1 + choquardVirialCutoff lam z.2) +
      ⟪z.1, ∇ (choquardVirialCutoff lam) z.1⟫_ℝ +
      ⟪z.2, ∇ (choquardVirialCutoff lam) z.2⟫_ℝ)

/-- Definitional formula for `Papers.arxiv_1706_00706.virialKernelPair`. -/
theorem virialKernelPair_def (N : ℕ) (α ε lam : ℝ) (z : ℝ^[N] × ℝ^[N]) :
    virialKernelPair N α ε lam z =
      (α - (N : ℝ)) * rieszNormConst N α *
        (‖z.1 - z.2‖ ^ 2 + ε ^ 2) ^ ((α - (N : ℝ)) / 2 - 1) *
        (‖z.1 - z.2‖ ^ 2 * choquardVirialCutoff lam z.1 +
          ⟪z.1 - z.2, z.2⟫_ℝ * (choquardVirialCutoff lam z.1 - choquardVirialCutoff lam z.2)) +
      regRieszKernel N α ε (z.1 - z.2) *
        ((N : ℝ) * (choquardVirialCutoff lam z.1 + choquardVirialCutoff lam z.2) +
          ⟪z.1, ∇ (choquardVirialCutoff lam) z.1⟫_ℝ +
          ⟪z.2, ∇ (choquardVirialCutoff lam) z.2⟫_ℝ) := by
  rfl

/-- Symmetrized $\varepsilon = 0$ virial kernel on $\mathbb{R}^N \times \mathbb{R}^N$ at scale
$\lambda$, appearing after integration by parts and symmetrization in the Choquard virial
identity. -/
def virialLimitKernelPair (N : ℕ) (α lam : ℝ) (z : ℝ^[N] × ℝ^[N]) : ℝ :=
  (α - (N : ℝ)) * choquardRieszKernel N α (z.1 - z.2) * choquardVirialCutoff lam z.1 +
  (α - (N : ℝ)) * rieszNormConst N α * ‖z.1 - z.2‖ ^ (α - (N : ℝ) - 2) *
    ⟪z.1 - z.2, z.2⟫_ℝ * (choquardVirialCutoff lam z.1 - choquardVirialCutoff lam z.2) +
  choquardRieszKernel N α (z.1 - z.2) *
    ((N : ℝ) * (choquardVirialCutoff lam z.1 + choquardVirialCutoff lam z.2) +
      ⟪z.1, ∇ (choquardVirialCutoff lam) z.1⟫_ℝ +
      ⟪z.2, ∇ (choquardVirialCutoff lam) z.2⟫_ℝ)

/-- Definitional formula for `Papers.arxiv_1706_00706.virialLimitKernelPair`. -/
theorem virialLimitKernelPair_def (N : ℕ) (α lam : ℝ) (z : ℝ^[N] × ℝ^[N]) :
    virialLimitKernelPair N α lam z =
      (α - (N : ℝ)) * choquardRieszKernel N α (z.1 - z.2) * choquardVirialCutoff lam z.1 +
      (α - (N : ℝ)) * rieszNormConst N α * ‖z.1 - z.2‖ ^ (α - (N : ℝ) - 2) *
        ⟪z.1 - z.2, z.2⟫_ℝ * (choquardVirialCutoff lam z.1 - choquardVirialCutoff lam z.2) +
      choquardRieszKernel N α (z.1 - z.2) *
        ((N : ℝ) * (choquardVirialCutoff lam z.1 + choquardVirialCutoff lam z.2) +
          ⟪z.1, ∇ (choquardVirialCutoff lam) z.1⟫_ℝ +
          ⟪z.2, ∇ (choquardVirialCutoff lam) z.2⟫_ℝ) := by
  rfl

/-- Symmetrization identity
$\mathrm{virialSingleKernel}(z_1, z_2) + \mathrm{virialSingleKernel}(z_2, z_1) =
\mathrm{virialKernelPair}(z_1, z_2)$. -/
lemma virialSingleKernel_add_symm (N : ℕ) (α ε lam : ℝ) (z : ℝ^[N] × ℝ^[N]) :
    virialSingleKernel N α ε lam z.1 z.2 + virialSingleKernel N α ε lam z.2 z.1 =
      virialKernelPair N α ε lam z := by
  dsimp only [virialSingleKernel, virialKernelPair]
  rw [norm_sub_rev z.2 z.1, regRieszKernel_sub_comm N α ε z.2 z.1]
  have hneg : ⟪z.2 - z.1, z.2⟫_ℝ = -⟪z.1 - z.2, z.2⟫_ℝ := by
    rw [← inner_neg_left, neg_sub]
  have hsq : ⟪z.1 - z.2, z.1⟫_ℝ - ⟪z.1 - z.2, z.2⟫_ℝ = ‖z.1 - z.2‖ ^ 2 := by
    rw [← inner_sub_right, real_inner_self_eq_norm_sq]
  rw [hneg]
  set k1 := (α - (N : ℝ)) * rieszNormConst N α *
    (‖z.1 - z.2‖ ^ 2 + ε ^ 2) ^ ((α - (N : ℝ)) / 2 - 1)
  set c1 := choquardVirialCutoff lam z.1
  set c2 := choquardVirialCutoff lam z.2
  set r0 := regRieszKernel N α ε (z.1 - z.2)
  set g1 := ⟪z.1, ∇ (choquardVirialCutoff lam) z.1⟫_ℝ
  set g2 := ⟪z.2, ∇ (choquardVirialCutoff lam) z.2⟫_ℝ
  set i1 := ⟪z.1 - z.2, z.1⟫_ℝ
  set i2 := ⟪z.1 - z.2, z.2⟫_ℝ
  set d2 := ‖z.1 - z.2‖ ^ 2
  have hinner_id : i1 * c1 + (-i2) * c2 = d2 * c1 + i2 * (c1 - c2) := by
    linear_combination c1 * hsq
  calc k1 * i1 * c1 + r0 * ((N : ℝ) * c1 + g1) + (k1 * (-i2) * c2 + r0 * ((N : ℝ) * c2 + g2))
      = k1 * (i1 * c1 + (-i2) * c2) + r0 * ((N : ℝ) * (c1 + c2) + g1 + g2) := by ring
    _ = k1 * (d2 * c1 + i2 * (c1 - c2)) + r0 * ((N : ℝ) * (c1 + c2) + g1 + g2) := by rw [hinner_id]

/-- Joint continuity of `virialKernelPair` on $\mathbb{R}^N \times \mathbb{R}^N$ for
$\varepsilon \neq 0$. -/
lemma continuous_virialKernelPair (N : ℕ) (α : ℝ) {ε lam : ℝ} (hε : ε ≠ 0) :
    Continuous (virialKernelPair N α ε lam) := by
  have hk1_cd : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ^[N] × ℝ^[N] ↦
      (‖z.1 - z.2‖ ^ 2 + ε ^ 2) ^ ((α - (N : ℝ)) / 2 - 1)) :=
    ContDiff.rpow_const_of_ne (((contDiff_fst.sub contDiff_snd).norm_sq ℝ).add contDiff_const)
      fun _ ↦ (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hε)).ne'
  have hk1 : Continuous (fun z : ℝ^[N] × ℝ^[N] ↦
      (‖z.1 - z.2‖ ^ 2 + ε ^ 2) ^ ((α - (N : ℝ)) / 2 - 1)) := hk1_cd.continuous
  have hk2 := (contDiff_regRieszKernel N α hε).continuous.comp (continuous_fst.sub continuous_snd)
  have hc := (contDiff_choquardVirialCutoff (N := N) lam).continuous
  have hgc := continuous_inner_gradient_cutoff N lam
  have hd : Continuous (fun z : ℝ^[N] × ℝ^[N] ↦
      ‖z.1 - z.2‖ ^ 2 * choquardVirialCutoff lam z.1 +
        ⟪z.1 - z.2, z.2⟫_ℝ * (choquardVirialCutoff lam z.1 - choquardVirialCutoff lam z.2)) :=
    (((continuous_fst.sub continuous_snd).norm.pow 2).mul (hc.comp continuous_fst)).add
      (((continuous_fst.sub continuous_snd).inner continuous_snd).mul
        ((hc.comp continuous_fst).sub (hc.comp continuous_snd)))
  have hs : Continuous (fun z : ℝ^[N] × ℝ^[N] ↦
      (N : ℝ) * (choquardVirialCutoff lam z.1 + choquardVirialCutoff lam z.2) +
        ⟪z.1, ∇ (choquardVirialCutoff lam) z.1⟫_ℝ +
        ⟪z.2, ∇ (choquardVirialCutoff lam) z.2⟫_ℝ) :=
    ((continuous_const.mul ((hc.comp continuous_fst).add (hc.comp continuous_snd))).add
      (hgc.comp continuous_fst)).add (hgc.comp continuous_snd)
  exact ((continuous_const.mul hk1).mul hd).add (hk2.mul hs)

/-- Scale-invariant Riesz kernel domination for both `virialKernelPair` and
`virialLimitKernelPair` off the diagonal $z_1 \neq z_2$. -/
lemma exists_virialKernelPair_bound (N : ℕ) {α : ℝ} (hα₀ : 0 < α) (hαN : α < (N : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ {lam ε : ℝ} (_ : 0 < lam) (_ : 0 < ε) (z : ℝ^[N] × ℝ^[N]), z.1 ≠ z.2 →
        |virialKernelPair N α ε lam z| ≤ C * choquardRieszKernel N α (z.1 - z.2)) ∧
      (∀ {lam : ℝ} (_ : 0 < lam) (z : ℝ^[N] × ℝ^[N]), z.1 ≠ z.2 →
        |virialLimitKernelPair N α lam z| ≤ C * choquardRieszKernel N α (z.1 - z.2)) := by
  have hcut1 : ContDiff ℝ 1 (choquardVirialCutoff (N := N) 1) :=
    (contDiff_choquardVirialCutoff (N := N) 1).of_le (by simp)
  obtain ⟨L₁, hL₁⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    (hasCompactSupport_choquardVirialCutoff one_ne_zero) hcut1 one_ne_zero
  obtain ⟨C_cut, _, hC_cut⟩ := exists_norm_mul_gradient_choquardVirialCutoff_le N
  have hlip_lam : ∀ {lam : ℝ} (hlam : 0 < lam) (x y : ℝ^[N]),
      |choquardVirialCutoff lam x - choquardVirialCutoff lam y| ≤ (L₁ : ℝ) * lam * ‖x - y‖ := by
    intro lam hlam x y
    rw [choquardVirialCutoff_eq_apply_smul lam x, choquardVirialCutoff_eq_apply_smul lam y,
      ← Real.dist_eq]
    calc dist (choquardVirialCutoff 1 (lam • x)) (choquardVirialCutoff 1 (lam • y))
        ≤ (L₁ : ℝ) * dist (lam • x) (lam • y) := hL₁.dist_le_mul _ _
      _ = (L₁ : ℝ) * lam * ‖x - y‖ := by
          rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hlam]; ring
  have hcross : ∀ {lam : ℝ} (hlam : 0 < lam) (x y : ℝ^[N]),
      |⟪x - y, y⟫_ℝ * (choquardVirialCutoff lam x - choquardVirialCutoff lam y)| ≤
        (1 + 2 * (L₁ : ℝ)) * ‖x - y‖ ^ 2 := by
    intro lam hlam x y
    by_cases hy : ‖y‖ ≤ 2 / lam
    · rw [abs_mul]
      calc _ ≤ (‖x - y‖ * (2 / lam)) * ((L₁ : ℝ) * lam * ‖x - y‖) :=
            mul_le_mul ((abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_left hy (norm_nonneg _)))
              (hlip_lam hlam x y) (abs_nonneg _) (by positivity)
        _ = 2 * (L₁ : ℝ) * ‖x - y‖ ^ 2 := by have := hlam.ne'; field_simp
        _ ≤ (1 + 2 * (L₁ : ℝ)) * ‖x - y‖ ^ 2 := by nlinarith [sq_nonneg ‖x - y‖]
    · push Not at hy
      by_cases hx : ‖x‖ ≤ 2 / lam
      · have hy_le : ‖y‖ ≤ ‖x - y‖ + 2 / lam := by
          have htri := norm_add_le (y - x) x
          simp only [sub_add_cancel, norm_sub_rev] at htri; linarith
        have hdiff_le1 : |choquardVirialCutoff lam x - choquardVirialCutoff lam y| ≤ 1 := by
          rw [choquardVirialCutoff_eq_zero_of_le_norm hlam hy.le, sub_zero,
            abs_of_nonneg (choquardVirialCutoff_nonneg lam x)]
          exact choquardVirialCutoff_le_one lam x
        rw [abs_mul]
        calc _ ≤ (‖x - y‖ * (‖x - y‖ + 2 / lam)) *
                |choquardVirialCutoff lam x - choquardVirialCutoff lam y| :=
              mul_le_mul_of_nonneg_right ((abs_real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_left hy_le (norm_nonneg _))) (abs_nonneg _)
          _ = ‖x - y‖ * (‖x - y‖ * |choquardVirialCutoff lam x - choquardVirialCutoff lam y| +
                (2 / lam) * |choquardVirialCutoff lam x - choquardVirialCutoff lam y|) := by ring
          _ ≤ ‖x - y‖ * (‖x - y‖ * 1 + (2 / lam) * ((L₁ : ℝ) * lam * ‖x - y‖)) :=
              mul_le_mul_of_nonneg_left
                (add_le_add (mul_le_mul_of_nonneg_left hdiff_le1 (norm_nonneg _))
                  (mul_le_mul_of_nonneg_left (hlip_lam hlam x y) (by positivity))) (norm_nonneg _)
          _ = (1 + 2 * (L₁ : ℝ)) * ‖x - y‖ ^ 2 := by have := hlam.ne'; field_simp
      · push Not at hx
        rw [choquardVirialCutoff_eq_zero_of_le_norm hlam hx.le,
          choquardVirialCutoff_eq_zero_of_le_norm hlam hy.le, sub_self, mul_zero, abs_zero]
        positivity
  have hlin : ∀ (lam : ℝ) (z : ℝ^[N] × ℝ^[N]),
      |(N : ℝ) * (choquardVirialCutoff lam z.1 + choquardVirialCutoff lam z.2) +
        ⟪z.1, ∇ (choquardVirialCutoff lam) z.1⟫_ℝ +
        ⟪z.2, ∇ (choquardVirialCutoff lam) z.2⟫_ℝ| ≤ 2 * (N : ℝ) + 2 * C_cut := by
    intro lam z
    have h1 : |(N : ℝ) * (choquardVirialCutoff lam z.1 + choquardVirialCutoff lam z.2)| ≤
        (N : ℝ) * (1 + 1) := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg N),
        abs_of_nonneg (add_nonneg (choquardVirialCutoff_nonneg lam z.1)
          (choquardVirialCutoff_nonneg lam z.2))]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (choquardVirialCutoff_le_one lam z.1) (choquardVirialCutoff_le_one lam z.2))
        (Nat.cast_nonneg N)
    have h2 := (abs_real_inner_le_norm z.1 (∇ (choquardVirialCutoff lam) z.1)).trans
      (hC_cut lam z.1)
    have h3 := (abs_real_inner_le_norm z.2 (∇ (choquardVirialCutoff lam) z.2)).trans
      (hC_cut lam z.2)
    linarith [abs_add_le ((N : ℝ) * (choquardVirialCutoff lam z.1 + choquardVirialCutoff lam z.2) +
        ⟪z.1, ∇ (choquardVirialCutoff lam) z.1⟫_ℝ) ⟪z.2, ∇ (choquardVirialCutoff lam) z.2⟫_ℝ,
      abs_add_le ((N : ℝ) * (choquardVirialCutoff lam z.1 + choquardVirialCutoff lam z.2))
        ⟪z.1, ∇ (choquardVirialCutoff lam) z.1⟫_ℝ]
  let C : ℝ := ((N : ℝ) - α) * (2 + 2 * (L₁ : ℝ)) + 2 * (N : ℝ) + 2 * C_cut
  have haN : |α - (N : ℝ)| = (N : ℝ) - α := by rw [abs_of_neg (sub_neg.mpr hαN)]; ring
  refine ⟨C, by positivity, ?_, ?_⟩
  · intro lam ε hlam _ z hne_z
    have hK : 0 ≤ rieszNormConst N α := rieszNormConst_nonneg hα₀ hαN
    have hpos : 0 < ‖z.1 - z.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne_z)
    have hpow_le : (‖z.1 - z.2‖ ^ 2 + ε ^ 2) ^ ((α - (N : ℝ)) / 2 - 1) ≤
        ‖z.1 - z.2‖ ^ (α - (N : ℝ) - 2) := by
      rw [show α - (N : ℝ) - 2 = 2 * ((α - (N : ℝ)) / 2 - 1) by ring]
      exact rpow_sq_add_sq_le (sub_ne_zero.mpr hne_z) (by linarith)
    have hbr : |‖z.1 - z.2‖ ^ 2 * choquardVirialCutoff lam z.1 +
        ⟪z.1 - z.2, z.2⟫_ℝ * (choquardVirialCutoff lam z.1 - choquardVirialCutoff lam z.2)| ≤
        (2 + 2 * (L₁ : ℝ)) * ‖z.1 - z.2‖ ^ 2 := by
      have h1 : |‖z.1 - z.2‖ ^ 2 * choquardVirialCutoff lam z.1| ≤ ‖z.1 - z.2‖ ^ 2 * 1 := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg _),
          abs_of_nonneg (choquardVirialCutoff_nonneg lam z.1)]
        exact mul_le_mul_of_nonneg_left (choquardVirialCutoff_le_one lam z.1) (sq_nonneg _)
      have h2 := hcross hlam z.1 z.2
      linarith [abs_add_le (‖z.1 - z.2‖ ^ 2 * choquardVirialCutoff lam z.1)
        (⟪z.1 - z.2, z.2⟫_ℝ * (choquardVirialCutoff lam z.1 - choquardVirialCutoff lam z.2))]
    dsimp only [virialKernelPair]
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ ((N : ℝ) - α) * rieszNormConst N α * ‖z.1 - z.2‖ ^ (α - (N : ℝ) - 2) *
            ((2 + 2 * (L₁ : ℝ)) * ‖z.1 - z.2‖ ^ 2) +
          choquardRieszKernel N α (z.1 - z.2) * (2 * (N : ℝ) + 2 * C_cut) := by
          rw [abs_mul, abs_mul, abs_mul, haN, abs_of_nonneg hK,
            abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
            abs_mul, abs_of_nonneg (regRieszKernel_nonneg hα₀ hαN ε _)]
          exact add_le_add
            (mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (mul_nonneg (by linarith) hK)) hbr
              (abs_nonneg _) (mul_nonneg (mul_nonneg (by linarith) hK)
                (Real.rpow_nonneg hpos.le _)))
            (mul_le_mul (regRieszKernel_le_choquardRieszKernel hα₀ hαN ε (sub_ne_zero.mpr hne_z))
              (hlin lam z) (abs_nonneg _) (choquardRieszKernel_nonneg hα₀ hαN _))
      _ = C * choquardRieszKernel N α (z.1 - z.2) := by
          have : rieszNormConst N α * ‖z.1 - z.2‖ ^ (α - (N : ℝ) - 2) * ‖z.1 - z.2‖ ^ 2 =
              choquardRieszKernel N α (z.1 - z.2) := by
            rw [mul_assoc, rpow_sub_two_mul_sq hpos, ← choquardRieszKernel_def]
          dsimp only [C]; linear_combination ((N : ℝ) - α) * (2 + 2 * (L₁ : ℝ)) * this
  · intro lam hlam z hne_z
    have hK : 0 ≤ rieszNormConst N α := rieszNormConst_nonneg hα₀ hαN
    have hker_nn : 0 ≤ choquardRieszKernel N α (z.1 - z.2) := choquardRieszKernel_nonneg hα₀ hαN _
    have hpos : 0 < ‖z.1 - z.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne_z)
    have h1 : |(α - (N : ℝ)) * choquardRieszKernel N α (z.1 - z.2) *
        choquardVirialCutoff lam z.1| ≤ ((N : ℝ) - α) * choquardRieszKernel N α (z.1 - z.2) := by
      rw [abs_mul, abs_mul, haN, abs_of_nonneg hker_nn,
        abs_of_nonneg (choquardVirialCutoff_nonneg lam z.1)]
      simpa using mul_le_mul_of_nonneg_left (choquardVirialCutoff_le_one lam z.1)
        (mul_nonneg (by linarith) hker_nn)
    have h2 : |(α - (N : ℝ)) * rieszNormConst N α * ‖z.1 - z.2‖ ^ (α - (N : ℝ) - 2) *
        ⟪z.1 - z.2, z.2⟫_ℝ * (choquardVirialCutoff lam z.1 - choquardVirialCutoff lam z.2)| ≤
        ((N : ℝ) - α) * (1 + 2 * (L₁ : ℝ)) * choquardRieszKernel N α (z.1 - z.2) := by
      rw [mul_assoc (_ * _ * _), abs_mul, abs_mul, abs_mul, haN, abs_of_nonneg hK,
        abs_of_nonneg (Real.rpow_nonneg hpos.le _)]
      calc ((N : ℝ) - α) * rieszNormConst N α *
              ‖z.1 - z.2‖ ^ (α - (N : ℝ) - 2) *
              |⟪z.1 - z.2, z.2⟫_ℝ * (choquardVirialCutoff lam z.1 - choquardVirialCutoff lam z.2)|
          ≤ ((N : ℝ) - α) * rieszNormConst N α * (‖z.1 - z.2‖ ^ (α - (N : ℝ) - 2) *
              ((1 + 2 * (L₁ : ℝ)) * ‖z.1 - z.2‖ ^ 2)) := by
            rw [mul_assoc (_ * _)]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hcross hlam z.1 z.2)
              (Real.rpow_nonneg hpos.le _)) (mul_nonneg (by linarith) hK)
        _ = ((N : ℝ) - α) * (1 + 2 * (L₁ : ℝ)) *
              (rieszNormConst N α * (‖z.1 - z.2‖ ^ (α - (N : ℝ) - 2) * ‖z.1 - z.2‖ ^ 2)) := by
              ring
        _ = _ := by rw [rpow_sub_two_mul_sq hpos, ← choquardRieszKernel_def]
    have h3 : |choquardRieszKernel N α (z.1 - z.2) *
        ((N : ℝ) * (choquardVirialCutoff lam z.1 + choquardVirialCutoff lam z.2) +
          ⟪z.1, ∇ (choquardVirialCutoff lam) z.1⟫_ℝ +
          ⟪z.2, ∇ (choquardVirialCutoff lam) z.2⟫_ℝ)| ≤
        (2 * (N : ℝ) + 2 * C_cut) * choquardRieszKernel N α (z.1 - z.2) := by
      rw [abs_mul, abs_of_nonneg hker_nn, mul_comm]
      exact mul_le_mul_of_nonneg_right (hlin lam z) hker_nn
    dsimp only [virialLimitKernelPair, C]
    linarith [abs_add_le
      ((α - (N : ℝ)) * choquardRieszKernel N α (z.1 - z.2) * choquardVirialCutoff lam z.1 +
        (α - (N : ℝ)) * rieszNormConst N α * ‖z.1 - z.2‖ ^ (α - (N : ℝ) - 2) *
          ⟪z.1 - z.2, z.2⟫_ℝ * (choquardVirialCutoff lam z.1 - choquardVirialCutoff lam z.2))
      (choquardRieszKernel N α (z.1 - z.2) *
        ((N : ℝ) * (choquardVirialCutoff lam z.1 + choquardVirialCutoff lam z.2) +
          ⟪z.1, ∇ (choquardVirialCutoff lam) z.1⟫_ℝ +
          ⟪z.2, ∇ (choquardVirialCutoff lam) z.2⟫_ℝ)),
      abs_add_le
        ((α - (N : ℝ)) * choquardRieszKernel N α (z.1 - z.2) * choquardVirialCutoff lam z.1)
        ((α - (N : ℝ)) * rieszNormConst N α * ‖z.1 - z.2‖ ^ (α - (N : ℝ) - 2) *
          ⟪z.1 - z.2, z.2⟫_ℝ * (choquardVirialCutoff lam z.1 - choquardVirialCutoff lam z.2))]

/-- Uniform Riesz kernel domination for `virialLimitKernelPair`: there exists $C \ge 0$
independent of $\lambda > 0$ such that
$|\mathrm{virialLimitKernelPair}\,N\,\alpha\,\lambda\,z| \le C I_\alpha(z_1 - z_2)$ whenever
$z_1 \neq z_2$. -/
lemma exists_virialLimitKernelPair_bound (N : ℕ) {α : ℝ} (hα₀ : 0 < α) (hαN : α < (N : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {lam : ℝ} (_ : 0 < lam) (z : ℝ^[N] × ℝ^[N]), z.1 ≠ z.2 →
        |virialLimitKernelPair N α lam z| ≤ C * choquardRieszKernel N α (z.1 - z.2) := by
  obtain ⟨C, hC0, _, hC_lim⟩ := exists_virialKernelPair_bound N hα₀ hαN
  exact ⟨C, hC0, fun hlam z hne ↦ hC_lim hlam z hne⟩

end SymmetrizedKernels

end Papers.arxiv_1706_00706
