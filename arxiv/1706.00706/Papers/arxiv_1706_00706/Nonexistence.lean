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

import PaperLib.MeasureTheory.Integral.BilinearRiesz
import Papers.arxiv_1706_00706.NehariIdentity
import Papers.arxiv_1706_00706.PohozaevPowerIBP
import Papers.arxiv_1706_00706.RegularizedVirial
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p

/-!
# Pohozaev Identity and Nonexistence for Choquard Equations

This module formalizes Section 4 (Lemma 4.1 and Theorem 1.2) of Wanwan Wang,
"Existence and nonexistence of solutions to Choquard equations" (`arXiv:1706.00706v1`):

1. **Pohozaev identity (`lemma4_1_pohozaev_identity`, `lemma4_1_pohozaev_identity_of_memLp`)**:
   For $N \ge 3$, $0 < \alpha < N$, $0 < p$, $0 < q$, and any weak solution
   $u \in H^1(\mathbb{R}^N)$ (`IsChoquardWeakSol α p q u`) satisfying `IsChoquardLocH2 u`,
   $$
     \frac{N - 2}{2} \int_{\mathbb{R}^N} \|\nabla u(x)\|^2\,dx +
       \frac{N}{2} \int_{\mathbb{R}^N} u(x)^2\,dx =
     (N + \alpha) \int_{\mathbb{R}^N} (I_\alpha * |u|^p)(x) |u(x)|^q\,dx.
   $$
   The proof evaluates the $\lambda \to 0^+$ limit of the localized nonlinear virial pairing via
   `virial_cutoff_rhs_eq_limit_pair` and `tendsto_virial_limit_pair`, matching the left-hand side
   limit from `tendsto_choquard_virial_rhs`.
2. **Nonexistence in the supercritical and subcritical regimes (`theorem2_nonexistence`,
   `theorem2_nonexistence_nonneg`)**:
   Combining the Pohozaev identity with the whole-space Nehari identity
   (`choquardH1NormSq_eq_mul_nonlocal_of_isChoquardWeakSol`) yields
   $$
     \Bigl(\frac{N - 2}{2} - \frac{N + \alpha}{p + q}\Bigr) \int_{\mathbb{R}^N} \|\nabla u\|^2\,dx +
       \Bigl(\frac{N}{2} - \frac{N + \alpha}{p + q}\Bigr) \int_{\mathbb{R}^N} u^2\,dx = 0.
   $$
   Consequently, $u = 0$ whenever $p + q \ge 2(N + \alpha)/(N - 2)$ (forcing $\int u^2 = 0$) or
   $p + q \le 2(N + \alpha)/N$ (forcing $\nabla u = 0$ a.e., hence $u$ a.e. constant in
   $L^2(\mathbb{R}^N)$ on $\mathbb{R}^N$, hence $u = 0$).

## Main declarations

* `Papers.arxiv_1706_00706.lemma4_1_pohozaev_identity`: Pohozaev identity for weak solutions
  in $H^1(\mathbb{R}^N)$ satisfying `IsChoquardLocH2`.
* `Papers.arxiv_1706_00706.lemma4_1_pohozaev_identity_of_memLp`: Pohozaev identity stated
  with the paper's explicit $L^{N(p+q)/(N+\alpha)}(\mathbb{R}^N)$ integrability hypothesis.
* `Papers.arxiv_1706_00706.theorem2_nonexistence`: nonexistence of nontrivial weak solutions in
  $H^1(\mathbb{R}^N) \cap H^2_{\mathrm{loc}}(\mathbb{R}^N)$ for
  $p + q \ge 2(N + \alpha)/(N - 2)$ or $p + q \le 2(N + \alpha)/N$.
* `Papers.arxiv_1706_00706.theorem2_nonexistence_nonneg`: nonexistence of nontrivial nonnegative
  weak solutions matching Theorem 1.2 in `main.tex`.

## Source correspondence

From `main.tex` (`arXiv:1706.00706v1`):

* Lemma 4.1, Eq. (4.1) (lines 417–471): `lemma4_1_pohozaev_identity`,
  `lemma4_1_pohozaev_identity_of_memLp`.
* Theorem 1.2, Eq. (1.5) (lines 247–255, 473–482): `theorem2_nonexistence`,
  `theorem2_nonexistence_nonneg`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_1706_00706

open TauCeti Filter _root_.MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal Gradient NNReal Topology

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)
local notation "⊤Ω[" N "]" => (⊤ : Opens (EuclideanSpace ℝ (Fin N)))

private lemma tendsto_virial_limit_pair {N : ℕ} {α p q : ℝ}
    (hN : 3 ≤ N) (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hp : 0 < p) (hq : 0 < q)
    {u : ChoquardH1 N} (hu : IsChoquardWeakSol α p q u)
    (hval_meas : AEStronglyMeasurable (W1p.value u : ℝ^[N] → ℝ) volume) :
    Tendsto (fun n : ℕ ↦ -∫ z : ℝ^[N] × ℝ^[N],
        virialLimitKernelPair N α (1 / ((n : ℝ) + 1)) z *
          |W1p.value u z.2| ^ p * |W1p.value u z.1| ^ q)
      atTop (𝓝 (-(((N : ℝ) + α) * choquardNonlocalTerm α p q (W1p.value u)))) := by
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial ℝ^[N] := inferInstance
  have hprod := integrable_prod_of_isChoquardWeakSol hα₀ hαN hp hq hu
  obtain ⟨C_vir, _, hC_lim⟩ := exists_virialLimitKernelPair_bound N hα₀ hαN
  have hint_eq : (∫ z : ℝ^[N] × ℝ^[N],
      (((N : ℝ) + α) * choquardRieszKernel N α (z.1 - z.2)) *
        |W1p.value u z.2| ^ p * |W1p.value u z.1| ^ q) =
      ((N : ℝ) + α) * choquardNonlocalTerm α p q (W1p.value u) := by
    have hmul_eq : (∫ z : ℝ^[N] × ℝ^[N],
        (((N : ℝ) + α) * choquardRieszKernel N α (z.1 - z.2)) *
          |W1p.value u z.2| ^ p * |W1p.value u z.1| ^ q) =
        ((N : ℝ) + α) * ∫ z : ℝ^[N] × ℝ^[N],
          choquardRieszKernel N α (z.1 - z.2) * |W1p.value u z.2| ^ p * |W1p.value u z.1| ^ q := by
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun _ ↦ by ring)
    rw [hmul_eq, choquardNonlocalTerm_def, Measure.volume_eq_prod,
      integral_prod (fun z : ℝ^[N] × ℝ^[N] ↦
        choquardRieszKernel N α (z.1 - z.2) * |W1p.value u z.2| ^ p * |W1p.value u z.1| ^ q) hprod]
    congr 1; refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only; rw [choquardRieszConv_def, ← integral_mul_const]
  rw [← hint_eq]
  refine Tendsto.neg (tendsto_integral_of_dominated_convergence
    (fun z ↦ C_vir * (choquardRieszKernel N α (z.1 - z.2) *
      |W1p.value u z.2| ^ p * |W1p.value u z.1| ^ q))
    (fun n ↦ ?_) (hprod.const_mul C_vir) (fun n ↦ ?_) ?_)
  · set lam : ℝ := 1 / ((n : ℝ) + 1)
    have hc := (contDiff_choquardVirialCutoff (N := N) lam).continuous.measurable
    have hgc := (continuous_inner_gradient_cutoff N lam).measurable
    have hv : Measurable (virialLimitKernelPair N α lam) := by
      simp_rw [funext (virialLimitKernelPair_def N α lam)]
      exact (((measurable_const.mul (measurable_rieszKernel_sub N α)).mul
        (hc.comp measurable_fst)).add
        ((((measurable_const.mul (((continuous_fst.sub continuous_snd).norm.measurable).pow_const
          _)).mul ((continuous_fst.sub continuous_snd).inner continuous_snd).measurable).mul
          ((hc.comp measurable_fst).sub (hc.comp measurable_snd))))).add
        ((measurable_rieszKernel_sub N α).mul (((measurable_const.mul
          ((hc.comp measurable_fst).add (hc.comp measurable_snd))).add
          (hgc.comp measurable_fst)).add (hgc.comp measurable_snd)))
    exact ((hv.aestronglyMeasurable.mul
      ((hval_meas.norm.aemeasurable.pow_const p).aestronglyMeasurable.comp_snd)).mul
      ((hval_meas.norm.aemeasurable.pow_const q).aestronglyMeasurable.comp_fst))
  · filter_upwards [ae_fst_ne_snd_prod volume] with z hne_z
    exact abs_kernel_mul_rpow_le (hC_lim (one_div_pos.mpr (by positivity)) z hne_z)
  · filter_upwards [ae_fst_ne_snd_prod volume] with z _
    obtain ⟨n₀, hn₀⟩ := exists_nat_gt (max ‖z.1‖ ‖z.2‖)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop n₀] with n hn
    set lam : ℝ := 1 / ((n : ℝ) + 1)
    have hlam : 0 < lam := one_div_pos.mpr (by positivity)
    have h1 : lam * ‖z.1‖ < 1 := by
      rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
      have : (n₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith [le_max_left ‖z.1‖ ‖z.2‖, hn₀]
    have h2 : lam * ‖z.2‖ < 1 := by
      rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
      have : (n₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith [le_max_right ‖z.1‖ ‖z.2‖, hn₀]
    have hc1 : choquardVirialCutoff lam z.1 = 1 :=
      choquardVirialCutoff_eq_one_of_norm_lt (by rw [lt_div_iff₀ hlam, mul_comm]; exact h1)
    have hc2 : choquardVirialCutoff lam z.2 = 1 :=
      choquardVirialCutoff_eq_one_of_norm_lt (by rw [lt_div_iff₀ hlam, mul_comm]; exact h2)
    have hg1 : ∇ (choquardVirialCutoff lam) z.1 = 0 :=
      gradient_choquardVirialCutoff_eq_zero_of_mul_norm_lt hlam.le h1
    have hg2 : ∇ (choquardVirialCutoff lam) z.2 = 0 :=
      gradient_choquardVirialCutoff_eq_zero_of_mul_norm_lt hlam.le h2
    rw [virialLimitKernelPair_def, hc1, hc2, hg1, hg2, inner_zero_right, inner_zero_right]
    ring

private lemma pohozaev_identity_aux {N : ℕ} {α p q : ℝ}
    (hN : 3 ≤ N) (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hp : 0 < p) (hq : 0 < q)
    {u : ChoquardH1 N} (hu : IsChoquardWeakSol α p q u) (hu2 : IsChoquardLocH2 u)
    (hval_meas : AEStronglyMeasurable (W1p.value u : ℝ^[N] → ℝ) volume)
    (g : ℝ^[N] → ℝ) (hg : g =ᵐ[volume] fun x : ℝ^[N] ↦ |W1p.value u x| ^ p) :
    (((N : ℝ) - 2) / 2) * (∫ x : ℝ^[N], ‖W1p.gradient u x‖ ^ 2) +
        ((N : ℝ) / 2) * (∫ x : ℝ^[N], W1p.value u x ^ 2) =
      ((N : ℝ) + α) * ∫ x : ℝ^[N], choquardRieszConv α g x * |W1p.value u x| ^ q := by
  have hrhs_eq : (∫ x : ℝ^[N], choquardRieszConv α g x * |W1p.value u x| ^ q) =
      choquardNonlocalTerm α p q (W1p.value u) := by
    rw [choquardNonlocalTerm_def]
    exact integral_congr_ae (.of_forall fun x ↦
      congrArg (· * |W1p.value u x| ^ q) (choquardRieszConv_congr_ae α hg x))
  rw [hrhs_eq]
  by_cases hzero : (W1p.value u : ℝ^[N] → ℝ) =ᵐ[volume] 0
  · have hnl : choquardNonlocalTerm α p q (W1p.value u) = 0 := by
      rw [choquardNonlocalTerm_congr_ae α p q hzero, choquardNonlocalTerm_zero]
    have hval : (∫ x : ℝ^[N], W1p.value u x ^ 2) = 0 :=
      integral_eq_zero_of_ae (hzero.mono fun x hx ↦ by dsimp only [Pi.zero_apply] at hx; simp [hx])
    have hneh := choquardH1NormSq_eq_mul_nonlocal_of_isChoquardWeakSol hα₀ hαN
      (by positivity) (by positivity) hu
    rw [choquardH1NormSq_def] at hneh; simp_rw [sq_abs] at hneh
    rw [hnl, mul_zero, hval, add_zero] at hneh
    rw [hneh, hval, hnl]; ring
  · have hlim1 := tendsto_choquard_virial_rhs hu hu2
      (fun n : ℕ ↦ one_div_pos.mpr (by positivity : 0 < (n : ℝ) + 1))
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim2 := (tendsto_virial_limit_pair hN hα₀ hαN (by positivity) (by positivity) hu
      hval_meas).congr fun n : ℕ ↦
        (virial_cutoff_rhs_eq_limit_pair hN hα₀ hαN hp hq hu hu2 hzero
          (one_div_pos.mpr (by positivity : 0 < (n : ℝ) + 1))).symm
    have heq := tendsto_nhds_unique hlim1 hlim2
    linarith

/-- **Lemma 4.1 (Eq. (4.1))**: Pohozaev identity for weak solutions
$u \in H^1(\mathbb{R}^N) \cap H^2_{\mathrm{loc}}(\mathbb{R}^N)$ of the Choquard equation
$-\Delta u + u = q (I_\alpha * |u|^p) |u|^{q-2} u + p (I_\alpha * |u|^q) |u|^{p-2} u$
for $N \ge 3$, $0 < \alpha < N$, $0 < p$, and $0 < q$:
$$
  \frac{N - 2}{2} \int_{\mathbb{R}^N} \|\nabla u(x)\|^2\,dx +
    \frac{N}{2} \int_{\mathbb{R}^N} u(x)^2\,dx =
  (N + \alpha) \int_{\mathbb{R}^N} (I_\alpha * |u|^p)(x) |u(x)|^q\,dx.
$$ -/
public theorem lemma4_1_pohozaev_identity {N : ℕ} {α p q : ℝ}
    (hN : 3 ≤ N) (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hp : 0 < p) (hq : 0 < q)
    {u : ChoquardH1 N} (hu : IsChoquardWeakSol α p q u) (hu2 : IsChoquardLocH2 u) :
    (((N : ℝ) - 2) / 2) * (∫ x : ℝ^[N], ‖W1p.gradient u x‖ ^ 2) +
        ((N : ℝ) / 2) * (∫ x : ℝ^[N], W1p.value u x ^ 2) =
      ((N : ℝ) + α) * choquardNonlocalTerm α p q (W1p.value u) := by
  rw [choquardNonlocalTerm_def]
  exact pohozaev_identity_aux hN hα₀ hαN hp hq hu hu2 (aesm_val u) _ .rfl

/-- **Lemma 4.1** with the paper's explicit
$L^{N(p+q)/(N+\alpha)}(\mathbb{R}^N)$ integrability hypothesis (`main.tex` line 418). -/
public theorem lemma4_1_pohozaev_identity_of_memLp {N : ℕ} {α p q : ℝ}
    (hN : 3 ≤ N) (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hp : 0 < p) (hq : 0 < q)
    {u : ChoquardH1 N} (hu : IsChoquardWeakSol α p q u) (hu2 : IsChoquardLocH2 u)
    (hu_mem : MemLp (W1p.value u) (ENNReal.ofReal ((N : ℝ) * (p + q) / ((N : ℝ) + α))) volume) :
    (((N : ℝ) - 2) / 2) * (∫ x : ℝ^[N], ‖W1p.gradient u x‖ ^ 2) +
        ((N : ℝ) / 2) * (∫ x : ℝ^[N], W1p.value u x ^ 2) =
      ((N : ℝ) + α) * choquardNonlocalTerm α p q (W1p.value u) := by
  rw [choquardNonlocalTerm_def]
  exact pohozaev_identity_aux hN hα₀ hαN hp hq hu hu2 hu_mem.aestronglyMeasurable _ .rfl

private lemma eq_zero_of_gradient_ae_eq_zero {N : ℕ} (hN : 3 ≤ N)
    {u : ChoquardH1 N} (hgrad : (W1p.gradient u : ℝ^[N] → ℝ^[N]) =ᵐ[volume] 0) :
    u = 0 := by
  have hNpos : 0 < N := by omega
  have : Nonempty (Fin N) := ⟨⟨0, hNpos⟩⟩
  have : Nontrivial ℝ^[N] := inferInstance
  have hgrad0 : W1p.gradient u = 0 := by
    apply Lp.ext
    have h0 : (0 : Lp ℝ^[N] 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N]))) =ᵐ[volume] 0 := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        Lp.coeFn_zero ℝ^[N] 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N]))
    simpa only [Opens.coe_top, Measure.restrict_univ] using hgrad.trans h0.symm
  obtain ⟨c, hc⟩ := W1p.exists_value_ae_eq_const_of_gradient_eq_zero
    (by simpa only [Opens.coe_top] using convex_univ.isPreconnected) hgrad0
  simp only [Opens.coe_top, Measure.restrict_univ] at hc
  have hc0 : c = 0 := by
    by_contra hne
    have hint_c : Integrable (fun _ : ℝ^[N] ↦ c ^ 2) volume :=
      (W1p.memLp_value u).integrable_sq.congr (hc.mono fun _ hx ↦ by dsimp only; rw [hx])
    have hfin : IsFiniteMeasure (volume : Measure ℝ^[N]) :=
      (integrable_const_iff.mp hint_c).resolve_left (pow_ne_zero 2 hne)
    exact absurd (measure_univ_of_isAddLeftInvariant (volume : Measure ℝ^[N]))
      hfin.measure_univ_lt_top.ne
  have hval_zero : (W1p.value u : ℝ^[N] → ℝ) =ᵐ[volume] 0 :=
    hc.mono fun _ hx ↦ hx.trans hc0
  have hnorm_zero : choquardH1NormSq u = 0 := by
    rw [choquardH1NormSq_def,
      integral_eq_zero_of_ae (hgrad.mono fun x hx ↦ by
        dsimp only [Pi.zero_apply] at hx; simp [hx]),
      integral_eq_zero_of_ae (hval_zero.mono fun x hx ↦ by
        dsimp only [Pi.zero_apply] at hx; simp [hx]),
      add_zero]
  exact choquardH1NormSq_eq_zero_iff.mp hnorm_zero

private theorem theorem2_nonexistence_aux {N : ℕ} {α p q : ℝ}
    (hN : 3 ≤ N) (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hp : 0 < p) (hq : 0 < q)
    (hcrit : 2 * ((N : ℝ) + α) / ((N : ℝ) - 2) ≤ p + q ∨
      p + q ≤ 2 * ((N : ℝ) + α) / (N : ℝ))
    {u : ChoquardH1 N} (hu : IsChoquardWeakSol α p q u) (hu2 : IsChoquardLocH2 u)
    (hval_meas : AEStronglyMeasurable (W1p.value u : ℝ^[N] → ℝ) volume)
    (g : ℝ^[N] → ℝ) (hg : g =ᵐ[volume] fun x : ℝ^[N] ↦ |W1p.value u x| ^ p) :
    u = 0 := by
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hpq_pos : 0 < p + q := by linarith
  have hNα_pos : 0 < (N : ℝ) + α := by linarith
  have hpoh := pohozaev_identity_aux hN hα₀ hαN hp hq hu hu2 hval_meas g hg
  simp_rw [choquardRieszConv_congr_ae α hg] at hpoh
  rw [← choquardNonlocalTerm_def] at hpoh
  have hneh := choquardH1NormSq_eq_mul_nonlocal_of_isChoquardWeakSol hα₀ hαN
    (by positivity) (by positivity) hu
  rw [choquardH1NormSq_def] at hneh; simp_rw [sq_abs] at hneh
  set G : ℝ := ∫ x : ℝ^[N], ‖W1p.gradient u x‖ ^ 2
  set V : ℝ := ∫ x : ℝ^[N], W1p.value u x ^ 2
  have hG_nn : 0 ≤ G := integral_nonneg fun _ ↦ sq_nonneg _
  have hV_nn : 0 ≤ V := integral_nonneg fun _ ↦ sq_nonneg _
  have hI_eq : choquardNonlocalTerm α p q (W1p.value u) = (G + V) / (p + q) := by
    rw [eq_div_iff hpq_pos.ne', mul_comm, ← hneh]
  have hcomb : (((N : ℝ) - 2) / 2 - ((N : ℝ) + α) / (p + q)) * G +
      ((N : ℝ) / 2 - ((N : ℝ) + α) / (p + q)) * V = 0 := by
    rw [hI_eq] at hpoh
    have hmul : ((N : ℝ) + α) * ((G + V) / (p + q)) =
        (((N : ℝ) + α) / (p + q)) * G + (((N : ℝ) + α) / (p + q)) * V := by ring
    linarith
  rcases hcrit with hsup | hsub
  · have hc1 : 0 ≤ ((N : ℝ) - 2) / 2 - ((N : ℝ) + α) / (p + q) := by
      have h1 : ((N : ℝ) + α) / (p + q) ≤ ((N : ℝ) - 2) / 2 := by
        rw [div_le_div_iff₀ hpq_pos (by norm_num : (0 : ℝ) < 2)]
        have h2 : 2 * ((N : ℝ) + α) ≤ (p + q) * ((N : ℝ) - 2) :=
          (div_le_iff₀ (by linarith : 0 < (N : ℝ) - 2)).mp hsup
        linarith
      linarith
    have hc2 : 0 < (N : ℝ) / 2 - ((N : ℝ) + α) / (p + q) := by linarith
    have hV_zero : V = 0 := by nlinarith
    have hval_ae : (W1p.value u : ℝ^[N] → ℝ) =ᵐ[volume] 0 :=
      ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
        (W1p.memLp_value u).integrable_sq).mp hV_zero).mono fun x hx ↦ sq_eq_zero_iff.mp hx
    have hnl_zero : choquardNonlocalTerm α p q (W1p.value u) = 0 := by
      rw [choquardNonlocalTerm_congr_ae α p q hval_ae, choquardNonlocalTerm_zero]
    have hnorm_zero : choquardH1NormSq u = 0 := by
      have hGV : G + V = 0 :=
        (div_eq_zero_iff.mp (hI_eq.symm.trans hnl_zero)).resolve_right hpq_pos.ne'
      rw [choquardH1NormSq_def]; simp_rw [sq_abs]; change G + V = 0; exact hGV
    exact choquardH1NormSq_eq_zero_iff.mp hnorm_zero
  · have hc2 : (N : ℝ) / 2 - ((N : ℝ) + α) / (p + q) ≤ 0 := by
      have h1 : (N : ℝ) / 2 ≤ ((N : ℝ) + α) / (p + q) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hpq_pos]
        have h2 : (p + q) * (N : ℝ) ≤ 2 * ((N : ℝ) + α) :=
          (le_div_iff₀ (by linarith : 0 < (N : ℝ))).mp hsub
        linarith
      linarith
    have hc1 : ((N : ℝ) - 2) / 2 - ((N : ℝ) + α) / (p + q) < 0 := by linarith
    have hG_zero : G = 0 := by nlinarith
    have hgrad_ae : (W1p.gradient u : ℝ^[N] → ℝ^[N]) =ᵐ[volume] 0 :=
      ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
        (memLp_grad u).norm.integrable_sq).mp hG_zero).mono fun x hx ↦
        norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
    exact eq_zero_of_gradient_ae_eq_zero hN hgrad_ae

/-- **Theorem 1.2 (Eq. (1.5))**: Nonexistence of nontrivial weak solutions
$u \in H^1(\mathbb{R}^N) \cap H^2_{\mathrm{loc}}(\mathbb{R}^N)$ to
$-\Delta u + u = q (I_\alpha * |u|^p) |u|^{q-2} u + p (I_\alpha * |u|^q) |u|^{p-2} u$
for $N \ge 3$, $0 < \alpha < N$, $0 < p$, $0 < q$ whenever either
$p + q \ge \frac{2(N + \alpha)}{N - 2}$ (Sobolev-supercritical/critical regime) or
$p + q \le \frac{2(N + \alpha)}{N}$ (lower-critical/subcritical regime). -/
public theorem theorem2_nonexistence {N : ℕ} {α p q : ℝ}
    (hN : 3 ≤ N) (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hp : 0 < p) (hq : 0 < q)
    (hcrit : 2 * ((N : ℝ) + α) / ((N : ℝ) - 2) ≤ p + q ∨
      p + q ≤ 2 * ((N : ℝ) + α) / (N : ℝ))
    {u : ChoquardH1 N} (hu : IsChoquardWeakSol α p q u) (hu2 : IsChoquardLocH2 u) :
    u = 0 :=
  theorem2_nonexistence_aux hN hα₀ hαN hp hq hcrit hu hu2 (aesm_val u) _ .rfl

/-- **Theorem 1.2** stated with the paper's explicit nonnegativity
$u \ge 0$ and $L^{N(p+q)/(N+\alpha)}(\mathbb{R}^N)$ integrability hypotheses (`main.tex`
lines 247–255). -/
public theorem theorem2_nonexistence_nonneg {N : ℕ} {α p q : ℝ}
    (hN : 3 ≤ N) (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hp : 0 < p) (hq : 0 < q)
    (hcrit : 2 * ((N : ℝ) + α) / ((N : ℝ) - 2) ≤ p + q ∨
      p + q ≤ 2 * ((N : ℝ) + α) / (N : ℝ))
    {u : ChoquardH1 N} (hu : IsChoquardWeakSol α p q u) (hu2 : IsChoquardLocH2 u)
    (hu_nonneg : ∀ᵐ x : ℝ^[N], 0 ≤ W1p.value u x)
    (hu_mem : MemLp (W1p.value u) (ENNReal.ofReal ((N : ℝ) * (p + q) / ((N : ℝ) + α))) volume) :
    u = 0 :=
  theorem2_nonexistence_aux hN hα₀ hαN hp hq hcrit hu hu2 hu_mem.aestronglyMeasurable
    (fun x ↦ W1p.value u x ^ p)
    (hu_nonneg.mono fun _ hx ↦ by dsimp only; rw [abs_of_nonneg hx])

end Papers.arxiv_1706_00706
