module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Van Tuyen, Jen-Chih Yao, Ching-Feng
   Wen, "A note on approximate Karush-Kuhn-Tucker conditions in locally Lipschitz multiobjective
   optimization", arXiv:1711.08551v2, https://arxiv.org/abs/1711.08551v2, DOI:
   https://doi.org/10.1007/s11590-018-1261-y. Original paper copyright (c) 2017 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1711_08551.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Papers.arxiv_1711_08551.SubdiffProperties
import PaperLib.Optimization.VariationalAnalysis.MordukhovichCalculus
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Sequences

/-!
# Karush–Kuhn–Tucker Optimality via AKKT, `(E1)`, and QNCQ

Formalizes Theorem 3.3 and Remark 3.3 from Section 3 of Tuyen–Yao–Wen (`arXiv:1711.08551v2`) over
a finite-dimensional real inner product space `H` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_1711_08551.kkt_theorem`: if `P` satisfies `IsAKKTSeq`, `ConditionE1`, and
  `IsQNCQ` at `xBar`, then `P.IsKKT xBar` holds.
- `Papers.arxiv_1711_08551.exists_isAKKT_conditionE1_isQNCQ_isKKT_witness`: non-vacuity
  witness (`p = 2`, `m = 1`, `r = 1` on `EuclideanSpace ℝ (Fin 2)`) with nonsmooth data,
  infeasible approaching sequence, and nontrivial objective subdifferential satisfying `IsAKKTSeq`,
  `ConditionE1`, `IsQNCQ`, and `IsKKT`.
- `Papers.arxiv_1711_08551.exists_not_isWeakEfficient_isQNCQ_not_isKKT`: Remark 3.3 (i) witness
  showing that `IsQNCQ` without weak efficiency does not guarantee `IsKKT`.
- `Papers.arxiv_1711_08551.exists_isAKKT_isQNCQ_not_isKKT_without_E1`: Remark 3.3 (ii) witness
  showing that `IsAKKT` together with `IsQNCQ` does not guarantee `IsKKT` without `(E1)`, even for
  smooth (`C^∞`) scalar problems.

## Source correspondence

- Theorem 3.3 (`OPTL-D-17-00448_R2.tex:422-445`): `kkt_theorem`.
- Remark 3.3 (i)–(ii) (`OPTL-D-17-00448_R2.tex:450-455`):
  `exists_not_isWeakEfficient_isQNCQ_not_isKKT`,
  `exists_isAKKT_isQNCQ_not_isKKT_without_E1`.

## Formalization Notes

None.
-/

public section

open Filter Set VariationalAnalysis Multiobjective
open scoped Topology

namespace Papers.arxiv_1711_08551

/-! ### Private Helpers -/

private lemma exists_near_inf_mVal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {p m r : ℕ} (P : Problem H p m r)
    (y : H) (lam : Fin p → ℝ) (mu : Fin m → ℝ) (tau : Fin r → ℝ) {eps : ℝ}
    (heps : 0 < eps) :
    ∃ (xi : Fin p → StrongDual ℝ H) (eta : Fin m → StrongDual ℝ H)
      (gamma : Fin r → StrongDual ℝ H),
      (∀ l, xi l ∈ mordukhovichSubdiffReal (P.f l) y) ∧
      (∀ i, eta i ∈ mordukhovichSubdiffReal (P.g i) y) ∧
      (∀ j, gamma j ∈ P.symSubdiff j y) ∧
      ‖(∑ l, lam l • xi l) + (∑ i, mu i • eta i) + (∑ j, tau j • gamma j)‖ <
        P.mVal y lam mu tau + eps := by
  let S : Set ℝ :=
    {s : ℝ | ∃ (xi : Fin p → StrongDual ℝ H) (eta : Fin m → StrongDual ℝ H)
      (gamma : Fin r → StrongDual ℝ H),
      (∀ l, xi l ∈ mordukhovichSubdiffReal (P.f l) y) ∧
      (∀ i, eta i ∈ mordukhovichSubdiffReal (P.g i) y) ∧
      (∀ j, gamma j ∈ P.symSubdiff j y) ∧
      s = ‖(∑ l, lam l • xi l) + (∑ i, mu i • eta i) + (∑ j, tau j • gamma j)‖}
  have hxi_ne : ∀ l, (mordukhovichSubdiffReal (P.f l) y).Nonempty := fun l ↦
    nonempty_mordukhovichSubdiffReal_of_isLocallyLipschitzAt
      (locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 (P.hf_lip l) y)
  have heta_ne : ∀ i, (mordukhovichSubdiffReal (P.g i) y).Nonempty := fun i ↦
    nonempty_mordukhovichSubdiffReal_of_isLocallyLipschitzAt
      (locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 (P.hg_lip i) y)
  choose xi₀ hxi₀ using hxi_ne
  choose eta₀ heta₀ using heta_ne
  choose gamma₀ hgamma₀ using fun j ↦ P.nonempty_symSubdiff j y
  have hS_ne : S.Nonempty := ⟨_, xi₀, eta₀, gamma₀, hxi₀, heta₀, hgamma₀, rfl⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ ⟨_, _, _, _, _, _, hs⟩ ↦ hs ▸ norm_nonneg _⟩
  have hlt : sInf S < P.mVal y lam mu tau + eps := by
    rw [Problem.mVal_def]
    exact lt_add_of_pos_right _ heps
  obtain ⟨s, ⟨xi, eta, gamma, hxi, heta, hgamma, rfl⟩, hs_lt⟩ :=
    (csInf_lt_iff hS_bdd hS_ne).1 hlt
  exact ⟨xi, eta, gamma, hxi, heta, hgamma, hs_lt⟩

private lemma exists_uniform_lipschitz_nhds {H : Type*} [SeminormedAddCommGroup H]
    [NormedSpace ℝ H] {p m r : ℕ} (P : Problem H p m r) (xBar : H) :
    ∃ L : ℝ, 0 ≤ L ∧ ∃ W ∈ 𝓝 xBar, IsOpen W ∧ ∀ y ∈ W,
      (∀ l, IsLocallyLipschitzWithAt L (P.f l) y) ∧
      (∀ i, IsLocallyLipschitzWithAt L (P.g i) y) ∧
      (∀ j, IsLocallyLipschitzWithAt L (P.h j) y) := by
  have hf_at : ∀ l, IsLocallyLipschitzAt (P.f l) xBar := fun l ↦
    locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 (P.hf_lip l) xBar
  have hg_at : ∀ i, IsLocallyLipschitzAt (P.g i) xBar := fun i ↦
    locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 (P.hg_lip i) xBar
  have hh_at : ∀ j, IsLocallyLipschitzAt (P.h j) xBar := fun j ↦
    locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 (P.hh_lip j) xBar
  choose Kf hKf_nn hUf using hf_at
  choose Uf hUf_nhds hUf_lip using hUf
  choose Kg hKg_nn hUg using hg_at
  choose Ug hUg_nhds hUg_lip using hUg
  choose Kh hKh_nn hUh using hh_at
  choose Uh hUh_nhds hUh_lip using hUh
  let L : ℝ := (∑ l, Kf l) + (∑ i, Kg i) + (∑ j, Kh j)
  have hKf_sum : 0 ≤ ∑ l, Kf l := Finset.sum_nonneg fun l _ ↦ hKf_nn l
  have hKg_sum : 0 ≤ ∑ i, Kg i := Finset.sum_nonneg fun i _ ↦ hKg_nn i
  have hKh_sum : 0 ≤ ∑ j, Kh j := Finset.sum_nonneg fun j _ ↦ hKh_nn j
  have hL : 0 ≤ L := add_nonneg (add_nonneg hKf_sum hKg_sum) hKh_sum
  let W : Set H := interior ((⋂ l, Uf l) ∩ (⋂ i, Ug i) ∩ (⋂ j, Uh j))
  have hW_nhds : W ∈ 𝓝 xBar :=
    interior_mem_nhds.2 (Filter.inter_mem (Filter.inter_mem
      (Filter.iInter_mem.2 hUf_nhds) (Filter.iInter_mem.2 hUg_nhds))
      (Filter.iInter_mem.2 hUh_nhds))
  refine ⟨L, hL, W, hW_nhds, isOpen_interior, fun y hy ↦ ?_⟩
  have hy_nhds : W ∈ 𝓝 y := isOpen_interior.mem_nhds hy
  refine ⟨fun l ↦ ⟨hL, W, hy_nhds, fun a ha b hb ↦ ?_⟩,
      fun i ↦ ⟨hL, W, hy_nhds, fun a ha b hb ↦ ?_⟩,
      fun j ↦ ⟨hL, W, hy_nhds, fun a ha b hb ↦ ?_⟩⟩
  · have ha' : a ∈ Uf l := mem_iInter.1 (interior_subset ha).1.1 l
    have hb' : b ∈ Uf l := mem_iInter.1 (interior_subset hb).1.1 l
    have hKf_le : Kf l ≤ L :=
      (Finset.single_le_sum (fun l' _ ↦ hKf_nn l') (Finset.mem_univ l)).trans
        (le_trans (le_add_of_nonneg_right hKg_sum) (le_add_of_nonneg_right hKh_sum))
    exact (hUf_lip l a ha' b hb').trans (mul_le_mul_of_nonneg_right hKf_le (norm_nonneg _))
  · have ha' : a ∈ Ug i := mem_iInter.1 (interior_subset ha).1.2 i
    have hb' : b ∈ Ug i := mem_iInter.1 (interior_subset hb).1.2 i
    have hKg_le : Kg i ≤ L :=
      (Finset.single_le_sum (fun i' _ ↦ hKg_nn i') (Finset.mem_univ i)).trans
        (le_trans (le_add_of_nonneg_left hKf_sum) (le_add_of_nonneg_right hKh_sum))
    exact (hUg_lip i a ha' b hb').trans (mul_le_mul_of_nonneg_right hKg_le (norm_nonneg _))
  · have ha' : a ∈ Uh j := mem_iInter.1 (interior_subset ha).2 j
    have hb' : b ∈ Uh j := mem_iInter.1 (interior_subset hb).2 j
    have hKh_le : Kh j ≤ L :=
      (Finset.single_le_sum (fun j' _ ↦ hKh_nn j') (Finset.mem_univ j)).trans
        (le_add_of_nonneg_left (add_nonneg hKf_sum hKg_sum))
    exact (hUh_lip j a ha' b hb').trans (mul_le_mul_of_nonneg_right hKh_le (norm_nonneg _))

private lemma mordukhovichSubdiffReal_eq_singleton_of_hasStrictFDerivAt {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → ℝ} {f' : StrongDual ℝ X} {xBar : X}
    (hf : HasStrictFDerivAt f f' xBar) :
    mordukhovichSubdiffReal f xBar = {f'} := by
  have hsub : HasStrictFDerivAt (fun x ↦ f x - f' x) (0 : StrongDual ℝ X) xBar :=
    (hf.sub f'.hasStrictFDerivAt).congr_fderiv (sub_self f')
  rw [mordukhovichSubdiffReal_eq_of_hasStrictFDerivAt_sub hsub]
  have hconv : ConvexOn ℝ Set.univ (fun x : X ↦ f' x) :=
    ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ by
      simp only [f'.map_add, f'.map_smul, smul_eq_mul, le_refl]⟩
  rw [mordukhovichSubdiffReal_eq_frechetSubdiff_of_convexOn hconv f'.continuous.continuousAt]
  exact f'.hasFDerivAt.frechetSubdiff_coe_eq_singleton

/-! ### KKT Optimality Theorem (Theorem 3.3, `OPTL-D-17-00448_R2.tex:422-445`) -/

/-- **KKT optimality theorem (Theorem 3.3, `OPTL-D-17-00448_R2.tex:422-445`)**: if `xBar`
satisfies `AKKT` and `(E1)` with respect to `(x, lam, mu, tau)`, and `QNCQ` holds at `xBar`, then
`P.IsKKT xBar` holds. -/
theorem kkt_theorem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] {p m r : ℕ} [NeZero p] {P : Problem H p m r} {xBar : H}
    {x : ℕ → H} {lam : ℕ → Fin p → ℝ} {mu : ℕ → Fin m → ℝ} {tau : ℕ → Fin r → ℝ}
    (hakkt : P.IsAKKTSeq xBar x lam mu tau)
    (he1 : P.ConditionE1 x mu tau)
    (hqncq : P.IsQNCQ xBar) :
    P.IsKKT xBar := by
  rw [Problem.isAKKTSeq_iff] at hakkt
  rcases hakkt with ⟨hlam_nn, hmu_nn, hx_lim, hm_lim, hlam_sum, hA3⟩
  rw [Problem.conditionE1_iff] at he1
  rcases he1 with ⟨b, c, hb_pos, hc_pos, he1_mu, he1_tau⟩
  rw [Problem.isQNCQ_iff] at hqncq
  rcases hqncq with ⟨hxBar_feas, hqncq_neg⟩
  let normSq : ℕ → ℝ := fun k ↦
    (∑ l, lam k l ^ 2) + (∑ i, mu k i ^ 2) + (∑ j, tau k j ^ 2)
  let δ : ℕ → ℝ := fun k ↦ Real.sqrt (normSq k)
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.2 (NeZero.pos p)
  have hδ_ge : ∀ k, 1 / Real.sqrt p ≤ δ k := fun k ↦ by
    have hcs : (∑ l : Fin p, lam k l) ^ 2 ≤ (p : ℝ) * ∑ l : Fin p, lam k l ^ 2 := by
      simpa [Finset.card_univ, Fintype.card_fin] using
        (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin p))) (f := lam k))
    rw [hlam_sum k, one_pow] at hcs
    have hsum_lam : 1 / (p : ℝ) ≤ ∑ l : Fin p, lam k l ^ 2 := by
      rw [div_le_iff₀ hp_pos]
      linarith
    have hsum_ge : 1 / (p : ℝ) ≤ normSq k := by
      have h1 : 0 ≤ ∑ i : Fin m, mu k i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have h2 : 0 ≤ ∑ j : Fin r, tau k j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      dsimp only [normSq]
      linarith
    calc
      1 / Real.sqrt p = Real.sqrt (1 / (p : ℝ)) := by
        rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
      _ ≤ Real.sqrt (normSq k) := Real.sqrt_le_sqrt hsum_ge
  have hδ_pos : ∀ k, 0 < δ k := fun k ↦
    lt_of_lt_of_le (by positivity) (hδ_ge k)
  have hδ_inv_le : ∀ k, (δ k)⁻¹ ≤ Real.sqrt p := fun k ↦ by
    have hsqrt_pos : 0 < Real.sqrt p := Real.sqrt_pos.2 hp_pos
    rw [inv_eq_one_div, div_le_iff₀ (hδ_pos k)]
    exact (div_le_iff₀' hsqrt_pos).1 (hδ_ge k)
  let lam' : ℕ → Fin p → ℝ := fun k l ↦ (δ k)⁻¹ * lam k l
  let mu' : ℕ → Fin m → ℝ := fun k i ↦ (δ k)⁻¹ * mu k i
  let tau' : ℕ → Fin r → ℝ := fun k j ↦ (δ k)⁻¹ * tau k j
  have hnorm'_eq : ∀ k,
      (∑ l, lam' k l ^ 2) + (∑ i, mu' k i ^ 2) + (∑ j, tau' k j ^ 2) = 1 := fun k ↦ by
    have hnormSq_nn : 0 ≤ normSq k := by
      dsimp only [normSq]
      exact add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hδ_sq : δ k ^ 2 = normSq k := Real.sq_sqrt hnormSq_nn
    have hδ_sq_ne : δ k ^ 2 ≠ 0 := pow_ne_zero 2 (hδ_pos k).ne'
    dsimp only [lam', mu', tau']
    simp only [mul_pow, ← Finset.mul_sum]
    rw [← mul_add, ← mul_add]
    change ((δ k)⁻¹) ^ 2 * normSq k = 1
    rw [← hδ_sq, inv_pow, inv_mul_cancel₀ hδ_sq_ne]
  let S_mult : Set ((Fin p → ℝ) × (Fin m → ℝ) × (Fin r → ℝ)) :=
    (Set.pi univ fun _ : Fin p ↦ Set.Icc (0 : ℝ) 1) ×ˢ
      ((Set.pi univ fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1) ×ˢ
        (Set.pi univ fun _ : Fin r ↦ Set.Icc (0 : ℝ) 1))
  have hS_mult_comp : IsCompact S_mult :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
        (isCompact_univ_pi fun _ ↦ isCompact_Icc))
  have hS_mult_mem : ∀ k, (lam' k, mu' k, tau' k) ∈ S_mult := fun k ↦ by
    have hsq := hnorm'_eq k
    have hlam_sum_nn : 0 ≤ ∑ l, lam' k l ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hmu_sum_nn : 0 ≤ ∑ i, mu' k i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have htau_sum_nn : 0 ≤ ∑ j, tau' k j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    refine ⟨fun l _ ↦ ⟨mul_nonneg (inv_nonneg.2 (hδ_pos k).le) (hlam_nn k l), ?_⟩,
        fun i _ ↦ ⟨mul_nonneg (inv_nonneg.2 (hδ_pos k).le) (hmu_nn k i), ?_⟩,
        fun j _ ↦ ⟨mul_nonneg (inv_nonneg.2 (hδ_pos k).le) (he1_tau k j).2, ?_⟩⟩
    · have hsq_le : lam' k l ^ 2 ≤ 1 := by
        have h1 : lam' k l ^ 2 ≤ ∑ l', lam' k l' ^ 2 :=
          Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ l)
        linarith
      nlinarith [mul_nonneg (inv_nonneg.2 (hδ_pos k).le) (hlam_nn k l)]
    · have hsq_le : mu' k i ^ 2 ≤ 1 := by
        have h1 : mu' k i ^ 2 ≤ ∑ i', mu' k i' ^ 2 :=
          Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
        linarith
      nlinarith [mul_nonneg (inv_nonneg.2 (hδ_pos k).le) (hmu_nn k i)]
    · have hsq_le : tau' k j ^ 2 ≤ 1 := by
        have h1 : tau' k j ^ 2 ≤ ∑ j', tau' k j' ^ 2 :=
          Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
        linarith
      nlinarith [mul_nonneg (inv_nonneg.2 (hδ_pos k).le) (he1_tau k j).2]
  obtain ⟨⟨lamStar, muStar, tauStar⟩, hmult_mem, φ, hφ, hmult_lim⟩ :=
    hS_mult_comp.tendsto_subseq hS_mult_mem
  have hlamStar_nn : ∀ l, 0 ≤ lamStar l := fun l ↦ (hmult_mem.1 l (mem_univ l)).1
  have hmuStar_nn : ∀ i, 0 ≤ muStar i := fun i ↦ (hmult_mem.2.1 i (mem_univ i)).1
  have htauStar_nn : ∀ j, 0 ≤ tauStar j := fun j ↦ (hmult_mem.2.2 j (mem_univ j)).1
  have hlam_lim : ∀ l, Tendsto (fun k ↦ lam' (φ k) l) atTop (𝓝 (lamStar l)) := fun l ↦
    (tendsto_pi_nhds.1 (continuous_fst.tendsto _ |>.comp hmult_lim)) l
  have hmu_lim : ∀ i, Tendsto (fun k ↦ mu' (φ k) i) atTop (𝓝 (muStar i)) := fun i ↦
    (tendsto_pi_nhds.1 (continuous_fst.tendsto _ |>.comp
      (continuous_snd.tendsto _ |>.comp hmult_lim))) i
  have htau_lim : ∀ j, Tendsto (fun k ↦ tau' (φ k) j) atTop (𝓝 (tauStar j)) := fun j ↦
    (tendsto_pi_nhds.1 (continuous_snd.tendsto _ |>.comp
      (continuous_snd.tendsto _ |>.comp hmult_lim))) j
  have hstar_normSq :
      (∑ l, lamStar l ^ 2) + (∑ i, muStar i ^ 2) + (∑ j, tauStar j ^ 2) = 1 := by
    have hlim_sq : Tendsto (fun k ↦ (∑ l, lam' (φ k) l ^ 2) + (∑ i, mu' (φ k) i ^ 2) +
        (∑ j, tau' (φ k) j ^ 2)) atTop
        (𝓝 ((∑ l, lamStar l ^ 2) + (∑ i, muStar i ^ 2) + (∑ j, tauStar j ^ 2))) :=
      ((tendsto_finsetSum _ fun l _ ↦ (hlam_lim l).pow 2).add
        (tendsto_finsetSum _ fun i _ ↦ (hmu_lim i).pow 2)).add
        (tendsto_finsetSum _ fun j _ ↦ (htau_lim j).pow 2)
    exact tendsto_nhds_unique hlim_sq (tendsto_const_nhds.congr fun k ↦ (hnorm'_eq (φ k)).symm)
  choose xi eta gamma hxi_mem heta_mem hgamma_mem hmVal_lt using
    fun k : ℕ ↦ exists_near_inf_mVal P (x k) (lam k) (mu k) (tau k)
      (by positivity : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1))
  obtain ⟨L, hL_nn, W, hW_nhds, _, hW_lip⟩ := exists_uniform_lipschitz_nhds P xBar
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hx_lim.comp hφ.tendsto_atTop).eventually hW_nhds)
  let S_sub : Set ((Fin p → StrongDual ℝ H) × (Fin m → StrongDual ℝ H) ×
      (Fin r → StrongDual ℝ H)) :=
    (Set.pi univ fun _ : Fin p ↦ Metric.closedBall (0 : StrongDual ℝ H) L) ×ˢ
      ((Set.pi univ fun _ : Fin m ↦ Metric.closedBall (0 : StrongDual ℝ H) L) ×ˢ
        (Set.pi univ fun _ : Fin r ↦ Metric.closedBall (0 : StrongDual ℝ H) L))
  have hS_sub_comp : IsCompact S_sub :=
    (isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 L).prod
      ((isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 L).prod
        (isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 L))
  have hS_sub_mem : ∀ k, (xi (φ (k + N)), eta (φ (k + N)), gamma (φ (k + N))) ∈ S_sub :=
    fun k ↦ by
      obtain ⟨hf_lip, hg_lip, hh_lip⟩ := hW_lip (x (φ (k + N))) (hN (k + N) (Nat.le_add_left N k))
      refine ⟨fun l _ ↦ mordukhovichSubdiffReal_subset_closedBall (hf_lip l)
          (hxi_mem (φ (k + N)) l),
        fun i _ ↦ mordukhovichSubdiffReal_subset_closedBall (hg_lip i)
          (heta_mem (φ (k + N)) i),
        fun j _ ↦ P.symSubdiff_subset_closedBall (hh_lip j) (hgamma_mem (φ (k + N)) j)⟩
  obtain ⟨⟨xiStar, etaStar, gammaStar⟩, _, ψ, hψ, hsub_lim⟩ :=
    hS_sub_comp.tendsto_subseq hS_sub_mem
  let σ : ℕ → ℕ := fun k ↦ φ (ψ k + N)
  have hσ_lim : Tendsto σ atTop atTop :=
    (hφ.tendsto_atTop.comp (tendsto_add_atTop_nat N)).comp hψ.tendsto_atTop
  have hx_sub : Tendsto (fun k ↦ x (σ k)) atTop (𝓝 xBar) := hx_lim.comp hσ_lim
  have hxi_lim : ∀ l, Tendsto (fun k ↦ xi (σ k) l) atTop (𝓝 (xiStar l)) := fun l ↦
    (tendsto_pi_nhds.1 (continuous_fst.tendsto _ |>.comp hsub_lim)) l
  have heta_lim : ∀ i, Tendsto (fun k ↦ eta (σ k) i) atTop (𝓝 (etaStar i)) := fun i ↦
    (tendsto_pi_nhds.1 (continuous_fst.tendsto _ |>.comp
      (continuous_snd.tendsto _ |>.comp hsub_lim))) i
  have hgamma_lim : ∀ j, Tendsto (fun k ↦ gamma (σ k) j) atTop (𝓝 (gammaStar j)) := fun j ↦
    (tendsto_pi_nhds.1 (continuous_snd.tendsto _ |>.comp
      (continuous_snd.tendsto _ |>.comp hsub_lim))) j
  have hxiStar_mem : ∀ l, xiStar l ∈ mordukhovichSubdiffReal (P.f l) xBar := fun l ↦
    mem_mordukhovichSubdiffReal_of_tendsto_of_isLocallyLipschitzAt
      (locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 (P.hf_lip l) xBar)
      (fun k ↦ hxi_mem (σ k) l) hx_sub (hxi_lim l)
  have hetaStar_mem : ∀ i, etaStar i ∈ mordukhovichSubdiffReal (P.g i) xBar := fun i ↦
    mem_mordukhovichSubdiffReal_of_tendsto_of_isLocallyLipschitzAt
      (locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 (P.hg_lip i) xBar)
      (fun k ↦ heta_mem (σ k) i) hx_sub (heta_lim i)
  have hgammaStar_mem : ∀ j, gammaStar j ∈ P.symSubdiff j xBar := fun j ↦
    P.mem_symSubdiff_of_tendsto (fun k ↦ hgamma_mem (σ k) j) hx_sub (hgamma_lim j)
  let w : ℕ → StrongDual ℝ H := fun k ↦
    (∑ l, lam k l • xi k l) + (∑ i, mu k i • eta k i) + (∑ j, tau k j • gamma k j)
  have hstat_eq : (∑ l, lamStar l • xiStar l) + (∑ i, muStar i • etaStar i) +
      (∑ j, tauStar j • gammaStar j) = 0 := by
    have hscaled_lim : Tendsto (fun k ↦ (δ (σ k))⁻¹ • w (σ k)) atTop (𝓝 0) := by
      have hbd : ∀ k, ‖(δ (σ k))⁻¹ • w (σ k)‖ ≤
          Real.sqrt p * (P.mVal (x (σ k)) (lam (σ k)) (mu (σ k)) (tau (σ k)) +
            (1 : ℝ) / ((σ k : ℝ) + 1)) := fun k ↦ by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hδ_pos (σ k)).le)]
        exact mul_le_mul (hδ_inv_le (σ k)) (hmVal_lt (σ k)).le (norm_nonneg _) (by positivity)
      have hrhs : Tendsto (fun k ↦
          Real.sqrt p * (P.mVal (x (σ k)) (lam (σ k)) (mu (σ k)) (tau (σ k)) +
            (1 : ℝ) / ((σ k : ℝ) + 1))) atTop (𝓝 0) := by
        have h0 : Tendsto (fun k ↦ P.mVal (x (σ k)) (lam (σ k)) (mu (σ k)) (tau (σ k)) +
            (1 : ℝ) / ((σ k : ℝ) + 1)) atTop (𝓝 0) := by
          simpa only [add_zero, Function.comp_apply] using
            (hm_lim.comp hσ_lim).add (tendsto_one_div_add_atTop_nhds_zero_nat.comp hσ_lim)
        simpa only [mul_zero] using h0.const_mul (Real.sqrt p)
      exact tendsto_zero_iff_norm_tendsto_zero.2
        (squeeze_zero (fun _ ↦ norm_nonneg _) hbd hrhs)
    have hshift : Tendsto (fun k ↦ ψ k + N) atTop atTop :=
      (tendsto_add_atTop_nat N).comp hψ.tendsto_atTop
    have hscaled_lim' : Tendsto (fun k ↦ (δ (σ k))⁻¹ • w (σ k)) atTop
        (𝓝 ((∑ l, lamStar l • xiStar l) + (∑ i, muStar i • etaStar i) +
          (∑ j, tauStar j • gammaStar j))) := by
      have hrewrite : ∀ k, (δ (σ k))⁻¹ • w (σ k) =
          (∑ l, lam' (σ k) l • xi (σ k) l) + (∑ i, mu' (σ k) i • eta (σ k) i) +
            (∑ j, tau' (σ k) j • gamma (σ k) j) := fun k ↦ by
        dsimp only [w, lam', mu', tau']
        simp only [smul_add, Finset.smul_sum, smul_smul]
      simp_rw [hrewrite]
      exact ((tendsto_finsetSum _ fun l _ ↦
          ((hlam_lim l).comp hshift).smul (hxi_lim l)).add
        (tendsto_finsetSum _ fun i _ ↦
          ((hmu_lim i).comp hshift).smul (heta_lim i))).add
        (tendsto_finsetSum _ fun j _ ↦
          ((htau_lim j).comp hshift).smul (hgamma_lim j))
    exact tendsto_nhds_unique hscaled_lim' hscaled_lim
  have hcomp : ∀ i, muStar i * P.g i xBar = 0 := fun i ↦ by
    rcases eq_or_lt_of_le (hxBar_feas.1 i) with hzero | hlt
    · rw [hzero, mul_zero]
    · have hev0 : ∀ᶠ k in atTop, mu' (σ k) i = 0 :=
        (hσ_lim.eventually (hA3 i hlt)).mono fun k hk ↦ by simp [mu', hk]
      have hshift : Tendsto (fun k ↦ ψ k + N) atTop atTop :=
        (tendsto_add_atTop_nat N).comp hψ.tendsto_atTop
      have hmu_eq : muStar i = 0 := tendsto_nhds_unique ((hmu_lim i).comp hshift)
        (tendsto_const_nhds.congr' (hev0.mono fun _ hk ↦ hk.symm))
      rw [hmu_eq, zero_mul]
  have hlamStar_pos : ∃ l, 0 < lamStar l := by
    by_contra hnone
    push Not at hnone
    have hlamStar_zero : ∀ l, lamStar l = 0 := fun l ↦ le_antisymm (hnone l) (hlamStar_nn l)
    have hmutau_ne : (∃ i, muStar i ≠ 0) ∨ (∃ j, tauStar j ≠ 0) := by
      by_contra hzero
      push Not at hzero
      have h0 : (∑ l, lamStar l ^ 2) + (∑ i, muStar i ^ 2) + (∑ j, tauStar j ^ 2) = 0 := by
        simp [hlamStar_zero, hzero.1, hzero.2]
      linarith [hstar_normSq]
    have hmutau_sum : (∑ i, muStar i • etaStar i) + (∑ j, tauStar j • gammaStar j) = 0 := by
      simpa [hlamStar_zero] using hstat_eq
    refine hqncq_neg ⟨muStar, tauStar, etaStar, gammaStar, hmuStar_nn, hmutau_ne,
      hetaStar_mem, hgammaStar_mem, hmutau_sum, fun U hU ↦ ?_⟩
    have hshift : Tendsto (fun k ↦ ψ k + N) atTop atTop :=
      (tendsto_add_atTop_nat N).comp hψ.tendsto_atTop
    have hev_g : ∀ᶠ k in atTop, ∀ i, 0 < muStar i → 0 < P.g i (x (σ k)) :=
      Filter.eventually_all.2 fun i ↦ by
        by_cases hi : 0 < muStar i
        · exact (((hmu_lim i).comp hshift).eventually (Ioi_mem_nhds hi)).mono fun k hk _ ↦ by
            have hmu_pos : 0 < mu (σ k) i :=
              pos_of_mul_pos_right hk (inv_nonneg.2 (hδ_pos (σ k)).le)
            rw [(he1_mu (σ k) i).1] at hmu_pos
            exact lt_max_iff.1 (pos_of_mul_pos_right hmu_pos (hb_pos (σ k)).le) |>.elim id
              fun h0 ↦ absurd h0 (lt_irrefl 0)
        · exact Eventually.of_forall fun _ hpos ↦ absurd hpos hi
    have hev_h : ∀ᶠ k in atTop, ∀ j, tauStar j ≠ 0 → 0 < tauStar j * P.h j (x (σ k)) :=
      Filter.eventually_all.2 fun j ↦ by
        by_cases hj : tauStar j = 0
        · exact Eventually.of_forall fun _ hne ↦ absurd hj hne
        · have hj_pos : 0 < tauStar j := lt_of_le_of_ne (htauStar_nn j) (Ne.symm hj)
          exact (((htau_lim j).comp hshift).eventually (Ioi_mem_nhds hj_pos)).mono
            fun k hk _ ↦ by
              have htau_pos : 0 < tau (σ k) j :=
                pos_of_mul_pos_right hk (inv_nonneg.2 (hδ_pos (σ k)).le)
              rw [(he1_tau (σ k) j).1] at htau_pos
              exact mul_pos hj_pos (pos_of_mul_pos_right htau_pos (hc_pos (σ k)).le)
    obtain ⟨k, hkU, hkg, hkh⟩ := ((hx_sub.eventually hU).and (hev_g.and hev_h)).exists
    exact ⟨x (σ k), hkU, hkg, hkh⟩
  rw [Problem.isKKT_iff]
  exact ⟨hxBar_feas, lamStar, muStar, tauStar, xiStar, etaStar, gammaStar,
    hlamStar_nn, hlamStar_pos, hmuStar_nn, hxiStar_mem, hetaStar_mem, hgammaStar_mem,
    hstat_eq, hcomp⟩

/-! ### Non-Vacuity and Section 3 Sharpness Witnesses (`OPTL-D-17-00448_R2.tex:450-455`) -/

/-- Non-vacuity witness for `kkt_theorem` on `EuclideanSpace ℝ (Fin 2)` with `p = 2`, `m = 1`,
`r = 1`: nonsmooth objective `f₁(y) = -y₀ - |y₁|` and inequality `g₀(y) = |y₀| - 1`, nontrivial
subdifferential `(∂f₁(0)).Nontrivial`, an infeasible approaching sequence `x k ∉ P.feasibleSet`,
and simultaneous satisfaction of `IsAKKTSeq`, `ConditionE1`, `IsQNCQ`, and `IsKKT`. -/
theorem exists_isAKKT_conditionE1_isQNCQ_isKKT_witness :
    ∃ (P : Problem (EuclideanSpace ℝ (Fin 2)) 2 1 1) (xBar : EuclideanSpace ℝ (Fin 2))
      (x : ℕ → EuclideanSpace ℝ (Fin 2)) (lam : ℕ → Fin 2 → ℝ) (mu : ℕ → Fin 1 → ℝ)
      (tau : ℕ → Fin 1 → ℝ),
      xBar ∈ P.feasibleSet ∧
      P.IsAKKTSeq xBar x lam mu tau ∧
      P.ConditionE1 x mu tau ∧
      P.IsQNCQ xBar ∧
      P.IsKKT xBar ∧
      (x 0 ∉ P.feasibleSet) ∧
      (mordukhovichSubdiffReal (P.f 1) xBar).Nontrivial ∧
      (EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ) ∈ P.feasibleSet) := by
  let H := EuclideanSpace ℝ (Fin 2)
  let e0 : H →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let e1 : H →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have he0_lip : ∀ y z : H, |e0 y - e0 z| ≤ ‖y - z‖ := fun y z ↦ by
    rw [← e0.map_sub, ← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (y - z) (0 : Fin 2)
  have he1_lip : ∀ y z : H, |e1 y - e1 z| ≤ ‖y - z‖ := fun y z ↦ by
    rw [← e1.map_sub, ← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (y - z) (1 : Fin 2)
  let f : Fin 2 → H → ℝ := fun l ↦ match l with
    | 0 => fun y ↦ e0 y - e1 y
    | 1 => fun y ↦ -e0 y - |e1 y|
  let g : Fin 1 → H → ℝ := fun _ y ↦ |e0 y| - 1
  let h : Fin 1 → H → ℝ := fun _ y ↦ e1 y
  have hf_lip : ∀ l, LocallyLipschitz (f l) := fun l ↦ by
    rw [locallyLipschitz_iff_forall_isLocallyLipschitzAt]
    intro z
    fin_cases l
    · refine ⟨2, zero_le_two, univ, univ_mem, fun y _ w _ ↦ ?_⟩
      dsimp only [f]
      rw [show (e0 y - e1 y) - (e0 w - e1 w) = (e0 y - e0 w) - (e1 y - e1 w) by ring]
      have h1 := abs_sub (e0 y - e0 w) (e1 y - e1 w)
      linarith [he0_lip y w, he1_lip y w]
    · refine ⟨2, zero_le_two, univ, univ_mem, fun y _ w _ ↦ ?_⟩
      dsimp only [f]
      rw [show (-e0 y - |e1 y|) - (-e0 w - |e1 w|) = -(e0 y - e0 w) - (|e1 y| - |e1 w|) by ring]
      have h1 := abs_sub (-(e0 y - e0 w)) (|e1 y| - |e1 w|)
      rw [abs_neg] at h1
      linarith [he0_lip y w, abs_abs_sub_abs_le_abs_sub (e1 y) (e1 w), he1_lip y w]
  have hg_lip : ∀ i, LocallyLipschitz (g i) := fun i ↦ by
    rw [locallyLipschitz_iff_forall_isLocallyLipschitzAt]
    intro z; fin_cases i
    refine ⟨1, zero_le_one, univ, univ_mem, fun y _ w _ ↦ ?_⟩
    dsimp only [g]
    rw [show (|e0 y| - 1) - (|e0 w| - 1) = |e0 y| - |e0 w| by ring, one_mul]
    exact (abs_abs_sub_abs_le_abs_sub (e0 y) (e0 w)).trans (he0_lip y w)
  have hh_lip : ∀ j, LocallyLipschitz (h j) := fun j ↦ by
    rw [locallyLipschitz_iff_forall_isLocallyLipschitzAt]
    intro z; fin_cases j
    refine ⟨1, zero_le_one, univ, univ_mem, fun y _ w _ ↦ ?_⟩
    dsimp only [h]
    rw [one_mul]
    exact he1_lip y w
  let P : Problem H 2 1 1 := ⟨f, g, h, hf_lip, hg_lip, hh_lip⟩
  let u1 : H := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have he1_u1 : e1 u1 = 1 := by
    rw [EuclideanSpace.coe_proj]; simp [u1]
  let x : ℕ → H := fun k ↦ ((1 : ℝ) / ((k : ℝ) + 2)) • u1
  let lam : ℕ → Fin 2 → ℝ := fun _ ↦ ![1 / 2, 1 / 2]
  let mu : ℕ → Fin 1 → ℝ := fun _ ↦ ![0]
  let tau : ℕ → Fin 1 → ℝ := fun _ ↦ ![1]
  have hx1_pos : ∀ k : ℕ, 0 < e1 (x k) := fun k ↦ by
    dsimp only [x]; rw [e1.map_smul, smul_eq_mul, he1_u1, mul_one]; positivity
  have hinv2 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by
      simp; ring
  have hx_lim : Tendsto x atTop (𝓝 (0 : H)) := by
    simpa [x] using hinv2.smul_const u1
  have hf1_pos_mem : ∀ y : H, 0 < e1 y → -e0 - e1 ∈ mordukhovichSubdiffReal (P.f 1) y :=
    fun y hy ↦ by
      have hloc : P.f 1 =ᶠ[𝓝 y] (fun z : H ↦ (-e0 - e1) z) := by
        filter_upwards [(e1.continuous.isOpen_preimage (Set.Ioi 0) isOpen_Ioi).mem_nhds hy]
          with z hz
        dsimp only [P, f]; rw [abs_of_pos hz]; simp [sub_eq_add_neg]
      exact ((-e0 - e1).hasFDerivAt.congr_of_eventuallyEq hloc).mem_mordukhovichSubdiffReal
  have hm_zero : ∀ k, P.mVal (x k) (lam k) (mu k) (tau k) = 0 := fun k ↦ by
    have hf0 : e0 - e1 ∈ mordukhovichSubdiffReal (P.f 0) (x k) :=
      (e0 - e1).hasFDerivAt.mem_mordukhovichSubdiffReal
    have hf1 : -e0 - e1 ∈ mordukhovichSubdiffReal (P.f 1) (x k) := hf1_pos_mem (x k) (hx1_pos k)
    obtain ⟨η₀, hη₀⟩ := nonempty_mordukhovichSubdiffReal_of_isLocallyLipschitzAt
      (locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 (P.hg_lip 0) (x k))
    have hh0 : e1 ∈ P.symSubdiff 0 (x k) :=
      Or.inl e1.hasFDerivAt.mem_mordukhovichSubdiffReal
    let xi : Fin 2 → StrongDual ℝ H := ![e0 - e1, -e0 - e1]
    let eta : Fin 1 → StrongDual ℝ H := ![η₀]
    let gamma : Fin 1 → StrongDual ℝ H := ![e1]
    have hle := P.mVal_le (x := x k) (lam := lam k) (mu := mu k) (tau := tau k)
      (xi := xi) (eta := eta) (gamma := gamma)
      (fun l ↦ by fin_cases l <;> assumption)
      (fun i ↦ by fin_cases i; exact hη₀)
      (fun j ↦ by fin_cases j; exact hh0)
    have hzero : (∑ l, lam k l • xi l) + (∑ i, mu k i • eta i) +
        (∑ j, tau k j • gamma j) = 0 := by
      simp only [Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, lam, mu, tau, xi, eta, gamma, zero_smul, add_zero, one_smul]
      ext v; simp; ring
    rw [hzero, norm_zero] at hle
    exact le_antisymm hle (P.mVal_nonneg _ _ _ _)
  have hakkt : P.IsAKKTSeq 0 x lam mu tau := by
    rw [Problem.isAKKTSeq_iff]
    refine ⟨fun k l ↦ by fin_cases l <;> norm_num [lam],
      fun k i ↦ by fin_cases i; norm_num [mu],
      hx_lim,
      tendsto_const_nhds.congr (fun k ↦ (hm_zero k).symm),
      fun k ↦ by simp [lam, Fin.sum_univ_two]; norm_num,
      fun i _ ↦ Eventually.of_forall fun k ↦ by fin_cases i; rfl⟩
  have he1_cond : P.ConditionE1 x mu tau := by
    rw [Problem.conditionE1_iff]
    refine ⟨fun _ ↦ 1, fun k ↦ (k : ℝ) + 2, fun _ ↦ zero_lt_one, fun k ↦ by positivity,
      fun k i ↦ ?_, fun k j ↦ ?_⟩
    · fin_cases i
      have hg_neg : P.g 0 (x k) ≤ 0 := by
        dsimp only [P, g, x]
        rw [e0.map_smul, smul_eq_mul, show e0 u1 = 0 by rw [EuclideanSpace.coe_proj]; simp [u1]]
        norm_num
      simp [mu, max_eq_right hg_neg]
    · fin_cases j
      change ![1] 0 = ((k : ℝ) + 2) * P.h 0 (x k) ∧ 0 ≤ ![1] 0
      have hh_val : P.h 0 (x k) = 1 / ((k : ℝ) + 2) := by
        dsimp only [P, h, x]; rw [e1.map_smul, smul_eq_mul, he1_u1, mul_one]
      have hne : ((k : ℝ) + 2) ≠ 0 := by positivity
      rw [hh_val, mul_one_div_cancel hne]
      norm_num
  have h0_feas : (0 : H) ∈ P.feasibleSet := by
    rw [Problem.mem_feasibleSet_iff]
    exact ⟨fun i ↦ by fin_cases i; simp [P, g], fun j ↦ by fin_cases j; simp [P, h]⟩
  have hqncq : P.IsQNCQ 0 := by
    rw [Problem.isQNCQ_iff]
    refine ⟨h0_feas, ?_⟩
    rintro ⟨muS, tauS, etaS, gammaS, hmu_nn, hmutau_ne, _, hgammaS, hsum, hnhds⟩
    have hmu0 : muS 0 = 0 := by
      by_contra hne
      have hpos : 0 < muS 0 := lt_of_le_of_ne (hmu_nn 0) (Ne.symm hne)
      have hg_cont : Continuous (P.g 0) :=
        (locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 (P.hg_lip 0) · |>.continuousAt)
          |> continuous_iff_continuousAt.2
      have hU : {z : H | P.g 0 z < 0} ∈ 𝓝 (0 : H) :=
        (hg_cont.isOpen_preimage (Set.Iio 0) isOpen_Iio).mem_nhds (by simp [P, g])
      obtain ⟨z, hz, hzg, _⟩ := hnhds _ hU
      exact absurd (hzg 0 hpos) (not_lt.2 hz.le)
    have htau_ne : tauS 0 ≠ 0 := by
      rcases hmutau_ne with ⟨i, hi⟩ | ⟨j, hj⟩
      · fin_cases i; exact absurd hmu0 hi
      · fin_cases j; exact hj
    have hgamma0 : gammaS 0 = 0 := by
      simp only [Fin.sum_univ_one, Fin.isValue, hmu0, zero_smul, zero_add] at hsum
      exact (smul_eq_zero.1 hsum).resolve_left htau_ne
    have hsub_h : mordukhovichSubdiffReal (P.h 0) 0 = {e1} :=
      mordukhovichSubdiffReal_eq_singleton_of_hasStrictFDerivAt e1.hasStrictFDerivAt
    have hsub_nh : mordukhovichSubdiffReal (-P.h 0) 0 = {-e1} :=
      mordukhovichSubdiffReal_eq_singleton_of_hasStrictFDerivAt (-e1).hasStrictFDerivAt
    have hmem := hgammaS 0
    rw [Problem.mem_symSubdiff_iff, hsub_h, hsub_nh, mem_singleton_iff, mem_singleton_iff] at hmem
    rcases hmem with hpos | hneg
    · have h1 := congrArg (fun L : StrongDual ℝ H ↦ L u1) (hpos.symm.trans hgamma0)
      simp [he1_u1] at h1
    · have h1 := congrArg (fun L : StrongDual ℝ H ↦ L u1) (hneg.symm.trans hgamma0)
      simp [he1_u1] at h1
  have hkkt : P.IsKKT 0 := kkt_theorem hakkt he1_cond hqncq
  have hx0_nfeas : x 0 ∉ P.feasibleSet := by
    rw [Problem.mem_feasibleSet_iff]
    rintro ⟨_, hh0⟩
    have hval := hh0 0
    have hpos := hx1_pos 0
    dsimp only [P, h] at hval
    linarith
  have hf1_nontriv : (mordukhovichSubdiffReal (P.f 1) 0).Nontrivial := by
    have hf1_lip_0 : IsLocallyLipschitzAt (P.f 1) 0 :=
      locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 (P.hf_lip 1) 0
    have hm1 : -e0 - e1 ∈ mordukhovichSubdiffReal (P.f 1) 0 :=
      mem_mordukhovichSubdiffReal_of_tendsto_of_isLocallyLipschitzAt hf1_lip_0
        (fun k ↦ hf1_pos_mem (x k) (hx1_pos k)) hx_lim tendsto_const_nhds
    have hx_neg_lim : Tendsto (fun k : ℕ ↦ -x k) atTop (𝓝 (0 : H)) := by
      simpa using hx_lim.neg
    have hm2 : -e0 + e1 ∈ mordukhovichSubdiffReal (P.f 1) 0 := by
      refine mem_mordukhovichSubdiffReal_of_tendsto_of_isLocallyLipschitzAt hf1_lip_0
        (fun k ↦ ?_) hx_neg_lim tendsto_const_nhds
      have hloc : P.f 1 =ᶠ[𝓝 (-x k)] (fun z : H ↦ (-e0 + e1) z) := by
        have hneg : e1 (-x k) < 0 := by rw [e1.map_neg]; linarith [hx1_pos k]
        filter_upwards [(e1.continuous.isOpen_preimage (Set.Iio 0) isOpen_Iio).mem_nhds hneg]
          with z hz
        dsimp only [P, f]; rw [abs_of_neg hz]; simp
      exact ((-e0 + e1).hasFDerivAt.congr_of_eventuallyEq hloc).mem_mordukhovichSubdiffReal
    refine ⟨-e0 - e1, hm1, -e0 + e1, hm2, fun heq ↦ ?_⟩
    have h1 := congrArg (fun L : StrongDual ℝ H ↦ L u1) heq
    simp [he1_u1] at h1
    linarith
  have hhalf_feas : EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ) ∈ P.feasibleSet := by
    rw [Problem.mem_feasibleSet_iff]
    have he0_half : e0 (EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ)) = 1 / 2 := by
      rw [EuclideanSpace.coe_proj]; simp
    have he1_half : e1 (EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ)) = 0 := by
      rw [EuclideanSpace.coe_proj]; simp
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i; dsimp only [P, g]; rw [he0_half]; norm_num
    · fin_cases j; dsimp only [P, h]; exact he1_half
  exact ⟨P, 0, x, lam, mu, tau, h0_feas, hakkt, he1_cond, hqncq, hkkt,
    hx0_nfeas, hf1_nontriv, hhalf_feas⟩

/-- Remark 3.3 (i) witness (`OPTL-D-17-00448_R2.tex:452`): `QNCQ` without weak efficiency does not
guarantee the `KKT` optimality condition. Here `f(x) = x` and `g(x) = x^2 - 1` on `ℝ` at `xBar = 1`
satisfies `xBar ∈ P.feasibleSet` and `P.IsQNCQ xBar`, while `¬ P.IsWeakEfficient xBar` and
`¬ P.IsKKT xBar`. -/
theorem exists_not_isWeakEfficient_isQNCQ_not_isKKT :
    ∃ (P : Problem (EuclideanSpace ℝ (Fin 1)) 1 1 0) (xBar : EuclideanSpace ℝ (Fin 1)),
      xBar ∈ P.feasibleSet ∧
      ¬ P.IsWeakEfficient xBar ∧
      P.IsQNCQ xBar ∧
      ¬ P.IsKKT xBar := by
  let H := EuclideanSpace ℝ (Fin 1)
  let e0 : H →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  let u0 : H := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have he0_u0 : e0 u0 = 1 := by rw [EuclideanSpace.coe_proj]; simp [u0]
  have he0_lip : ∀ y z : H, |e0 y - e0 z| ≤ ‖y - z‖ := fun y z ↦ by
    rw [← e0.map_sub, ← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (y - z) (0 : Fin 1)
  let f : Fin 1 → H → ℝ := fun _ y ↦ e0 y
  let g : Fin 1 → H → ℝ := fun _ y ↦ (e0 y) ^ 2 - 1
  let h : Fin 0 → H → ℝ := Fin.elim0
  have hf_lip : ∀ l, LocallyLipschitz (f l) := fun l ↦ by
    rw [locallyLipschitz_iff_forall_isLocallyLipschitzAt]
    intro z; fin_cases l
    refine ⟨1, zero_le_one, univ, univ_mem, fun y _ w _ ↦ ?_⟩
    simpa [f] using he0_lip y w
  have hg_lip : ∀ i, LocallyLipschitz (g i) := fun i ↦ by
    rw [locallyLipschitz_iff_forall_isLocallyLipschitzAt]
    intro z; fin_cases i
    refine ⟨2 * (‖z‖ + 1), by positivity, Metric.ball z 1, Metric.ball_mem_nhds z zero_lt_one,
      fun y hy w hw ↦ ?_⟩
    have h3 : |e0 z| ≤ ‖z‖ := by simpa using he0_lip z 0
    have hy_bd : |e0 y| ≤ ‖z‖ + 1 := by
      have h1 : |e0 y - e0 z| ≤ ‖y - z‖ := he0_lip y z
      have h2 : ‖y - z‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.1 hy
      linarith [abs_sub_abs_le_abs_sub (e0 y) (e0 z)]
    have hw_bd : |e0 w| ≤ ‖z‖ + 1 := by
      have h1 : |e0 w - e0 z| ≤ ‖w - z‖ := he0_lip w z
      have h2 : ‖w - z‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.1 hw
      linarith [abs_sub_abs_le_abs_sub (e0 w) (e0 z)]
    dsimp only [g]
    rw [show ((e0 y) ^ 2 - 1) - ((e0 w) ^ 2 - 1) = (e0 y + e0 w) * (e0 y - e0 w) by ring, abs_mul]
    exact mul_le_mul ((abs_add_le _ _).trans (by linarith)) (he0_lip y w)
      (abs_nonneg _) (by positivity)
  have hh_lip : ∀ j : Fin 0, LocallyLipschitz (h j) := fun j ↦ Fin.elim0 j
  let P : Problem H 1 1 0 := ⟨f, g, h, hf_lip, hg_lip, hh_lip⟩
  have hfeas : u0 ∈ P.feasibleSet := by
    rw [Problem.mem_feasibleSet_iff]
    exact ⟨fun i ↦ by fin_cases i; simp [P, g, he0_u0], fun j ↦ Fin.elim0 j⟩
  have hnot_weff : ¬ P.IsWeakEfficient u0 := by
    rw [Problem.isWeakEfficient_iff]
    rintro ⟨_, hweff⟩
    have h0_feas : (0 : H) ∈ P.feasibleSet := by
      rw [Problem.mem_feasibleSet_iff]
      exact ⟨fun i ↦ by fin_cases i; simp [P, g], fun j ↦ Fin.elim0 j⟩
    obtain ⟨l, hl⟩ := hweff 0 h0_feas
    fin_cases l
    dsimp only [P, f] at hl
    rw [map_zero, he0_u0] at hl
    linarith
  have hg_fderiv : HasStrictFDerivAt (P.g 0) ((2 : ℝ) • e0) u0 := by
    have hc : ContDiff ℝ (⊤ : ℕ∞) (P.g 0) :=
      ((e0.contDiff.pow 2).sub contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun y : H ↦ (e0 y) ^ 2 - 1))
    have hfd : HasFDerivAt (P.g 0) ((2 : ℝ) • e0) u0 := by
      have hp := ((e0.hasFDerivAt (x := u0)).pow 2).sub_const (1 : ℝ)
      refine hp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp [he0_u0]
    have hstrict := hc.hasStrictFDerivAt (x := u0) (by simp)
    rwa [hfd.fderiv] at hstrict
  have hf_sub : mordukhovichSubdiffReal (P.f 0) u0 = {e0} :=
    mordukhovichSubdiffReal_eq_singleton_of_hasStrictFDerivAt e0.hasStrictFDerivAt
  have hg_sub : mordukhovichSubdiffReal (P.g 0) u0 = {(2 : ℝ) • e0} :=
    mordukhovichSubdiffReal_eq_singleton_of_hasStrictFDerivAt hg_fderiv
  have hqncq : P.IsQNCQ u0 := by
    rw [Problem.isQNCQ_iff]
    refine ⟨hfeas, ?_⟩
    rintro ⟨muS, _, etaS, _, _, hmutau, heta, _, hsum, _⟩
    have hmu0 : muS 0 ≠ 0 := by
      rcases hmutau with ⟨i, hi⟩ | ⟨j, _⟩
      · fin_cases i; exact hi
      · exact Fin.elim0 j
    have heta0 := heta 0
    rw [hg_sub, mem_singleton_iff] at heta0
    simp only [Fin.sum_univ_one, Fin.sum_univ_zero, add_zero, Fin.isValue, heta0] at hsum
    have h1 : muS 0 * 2 = 0 := by
      have h0 := congrArg (fun L : StrongDual ℝ H ↦ L u0) hsum
      simpa [he0_u0] using h0
    exact hmu0 (by linarith)
  have hnot_kkt : ¬ P.IsKKT u0 := by
    rw [Problem.isKKT_iff]
    rintro ⟨_, lam, mu, _, xi, eta, _, _, ⟨l, hl⟩, hmu_nn, hxi, heta, _, hsum, _⟩
    fin_cases l
    dsimp at hl
    have hxi0 := hxi 0
    have heta0 := heta 0
    rw [hf_sub, mem_singleton_iff] at hxi0
    rw [hg_sub, mem_singleton_iff] at heta0
    simp only [Fin.sum_univ_one, Fin.sum_univ_zero, add_zero, Fin.isValue, hxi0, heta0] at hsum
    have h1 : lam 0 + mu 0 * 2 = 0 := by
      have h0 := congrArg (fun L : StrongDual ℝ H ↦ L u0) hsum
      simpa [he0_u0] using h0
    linarith [hmu_nn 0]
  exact ⟨P, u0, hfeas, hnot_weff, hqncq, hnot_kkt⟩

/-- Remark 3.3 (ii) witness (`OPTL-D-17-00448_R2.tex:454`): without condition `(E1)`, `AKKT` and
`QNCQ` do not guarantee `KKT` even for smooth (`C^∞`) scalar problems (`p = 1, m = 1, r = 0`). Here
`f(x) = x` and `g(x) = -x^2` at `xBar = 0` with `x^k = 1 / (k + 1)`, `λ^k = 1`, `μ^k = (k + 1) / 2`
satisfies `P.IsAKKT 0` and `P.IsQNCQ 0`, while `¬ P.IsKKT 0`. -/
theorem exists_isAKKT_isQNCQ_not_isKKT_without_E1 :
    ∃ (P : Problem (EuclideanSpace ℝ (Fin 1)) 1 1 0) (xBar : EuclideanSpace ℝ (Fin 1)),
      (∀ l, ContDiff ℝ (⊤ : ℕ∞) (P.f l)) ∧
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (P.g i)) ∧
      P.IsAKKT xBar ∧
      P.IsQNCQ xBar ∧
      ¬ P.IsKKT xBar := by
  let H := EuclideanSpace ℝ (Fin 1)
  let e0 : H →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  let u0 : H := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have he0_u0 : e0 u0 = 1 := by rw [EuclideanSpace.coe_proj]; simp [u0]
  have he0_lip : ∀ y z : H, |e0 y - e0 z| ≤ ‖y - z‖ := fun y z ↦ by
    rw [← e0.map_sub, ← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (y - z) (0 : Fin 1)
  let f : Fin 1 → H → ℝ := fun _ y ↦ e0 y
  let g : Fin 1 → H → ℝ := fun _ y ↦ -(e0 y) ^ 2
  let h : Fin 0 → H → ℝ := Fin.elim0
  have hf_lip : ∀ l, LocallyLipschitz (f l) := fun l ↦ by
    rw [locallyLipschitz_iff_forall_isLocallyLipschitzAt]
    intro z; fin_cases l
    refine ⟨1, zero_le_one, univ, univ_mem, fun y _ w _ ↦ ?_⟩
    simpa [f] using he0_lip y w
  have hg_lip : ∀ i, LocallyLipschitz (g i) := fun i ↦ by
    rw [locallyLipschitz_iff_forall_isLocallyLipschitzAt]
    intro z; fin_cases i
    refine ⟨2 * (‖z‖ + 1), by positivity, Metric.ball z 1, Metric.ball_mem_nhds z zero_lt_one,
      fun y hy w hw ↦ ?_⟩
    have h3 : |e0 z| ≤ ‖z‖ := by simpa using he0_lip z 0
    have hy_bd : |e0 y| ≤ ‖z‖ + 1 := by
      have h1 : |e0 y - e0 z| ≤ ‖y - z‖ := he0_lip y z
      have h2 : ‖y - z‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.1 hy
      linarith [abs_sub_abs_le_abs_sub (e0 y) (e0 z)]
    have hw_bd : |e0 w| ≤ ‖z‖ + 1 := by
      have h1 : |e0 w - e0 z| ≤ ‖w - z‖ := he0_lip w z
      have h2 : ‖w - z‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.1 hw
      linarith [abs_sub_abs_le_abs_sub (e0 w) (e0 z)]
    dsimp only [g]
    rw [show -(e0 y) ^ 2 - -(e0 w) ^ 2 = -(e0 y + e0 w) * (e0 y - e0 w) by ring, abs_mul, abs_neg]
    exact mul_le_mul ((abs_add_le _ _).trans (by linarith)) (he0_lip y w)
      (abs_nonneg _) (by positivity)
  have hh_lip : ∀ j : Fin 0, LocallyLipschitz (h j) := fun j ↦ Fin.elim0 j
  let P : Problem H 1 1 0 := ⟨f, g, h, hf_lip, hg_lip, hh_lip⟩
  have hf_smooth : ∀ l, ContDiff ℝ (⊤ : ℕ∞) (P.f l) := fun l ↦ by
    fin_cases l; exact e0.contDiff
  have hg_smooth : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (P.g i) := fun i ↦ by
    fin_cases i; exact (e0.contDiff.pow 2).neg
  have hfeas : (0 : H) ∈ P.feasibleSet := by
    rw [Problem.mem_feasibleSet_iff]
    exact ⟨fun i ↦ by fin_cases i; simp [P, g], fun j ↦ Fin.elim0 j⟩
  let x : ℕ → H := fun k ↦ ((1 : ℝ) / ((k : ℝ) + 1)) • u0
  let lam : ℕ → Fin 1 → ℝ := fun _ ↦ ![1]
  let mu : ℕ → Fin 1 → ℝ := fun k ↦ ![((k : ℝ) + 1) / 2]
  let tau : ℕ → Fin 0 → ℝ := fun _ ↦ Fin.elim0
  have hx_lim : Tendsto x atTop (𝓝 (0 : H)) := by
    have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h0 := hinv.smul_const u0
    rw [zero_smul] at h0
    exact h0
  have hm_zero : ∀ k, P.mVal (x k) (lam k) (mu k) (tau k) = 0 := fun k ↦ by
    have hf0 : e0 ∈ mordukhovichSubdiffReal (P.f 0) (x k) :=
      e0.hasFDerivAt.mem_mordukhovichSubdiffReal
    have hg0_fderiv : HasFDerivAt (P.g 0) ((-2 * e0 (x k)) • e0) (x k) := by
      have hp := ((e0.hasFDerivAt (x := x k)).pow 2).neg
      refine hp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp
    have hg0 : (-2 * e0 (x k)) • e0 ∈ mordukhovichSubdiffReal (P.g 0) (x k) :=
      hg0_fderiv.mem_mordukhovichSubdiffReal
    let xi : Fin 1 → StrongDual ℝ H := ![e0]
    let eta : Fin 1 → StrongDual ℝ H := ![(-2 * e0 (x k)) • e0]
    let gamma : Fin 0 → StrongDual ℝ H := Fin.elim0
    have hle := P.mVal_le (x := x k) (lam := lam k) (mu := mu k) (tau := tau k)
      (xi := xi) (eta := eta) (gamma := gamma)
      (fun l ↦ by fin_cases l; exact hf0)
      (fun i ↦ by fin_cases i; exact hg0)
      (fun j ↦ Fin.elim0 j)
    have he0_xk : e0 (x k) = 1 / ((k : ℝ) + 1) := by
      dsimp only [x]; rw [e0.map_smul, smul_eq_mul, he0_u0, mul_one]
    have hzero : (∑ l, lam k l • xi l) + (∑ i, mu k i • eta i) +
        (∑ j, tau k j • gamma j) = 0 := by
      simp only [Fin.sum_univ_one, Fin.sum_univ_zero, add_zero, Fin.isValue, Matrix.cons_val_zero,
        lam, mu, xi, eta, one_smul, smul_smul, he0_xk]
      have hne : (k : ℝ) + 1 ≠ 0 := by positivity
      rw [show (((k : ℝ) + 1) / 2) * (-2 * (1 / ((k : ℝ) + 1))) = -1 by field_simp]
      simp
    rw [hzero, norm_zero] at hle
    exact le_antisymm hle (P.mVal_nonneg _ _ _ _)
  have hakkt : P.IsAKKT 0 := by
    rw [Problem.isAKKT_iff]
    refine ⟨hfeas, x, lam, mu, tau, ?_⟩
    rw [Problem.isAKKTSeq_iff]
    refine ⟨fun k l ↦ by fin_cases l; norm_num [lam],
      fun k i ↦ by fin_cases i; change 0 ≤ ((k : ℝ) + 1) / 2; positivity,
      hx_lim,
      tendsto_const_nhds.congr (fun k ↦ (hm_zero k).symm),
      fun k ↦ by simp [lam],
      fun i hlt ↦ by
        fin_cases i
        exfalso
        simp [P, g] at hlt⟩
  have hqncq : P.IsQNCQ 0 := by
    rw [Problem.isQNCQ_iff]
    refine ⟨hfeas, ?_⟩
    rintro ⟨muS, _, _, _, hmu_nn, hmutau, _, _, _, hnhds⟩
    have hmu_pos : 0 < muS 0 := by
      rcases hmutau with ⟨i, hi⟩ | ⟨j, _⟩
      · fin_cases i; exact lt_of_le_of_ne (hmu_nn 0) (Ne.symm hi)
      · exact Fin.elim0 j
    obtain ⟨z, _, hzg, _⟩ := hnhds univ univ_mem
    have hz_pos := hzg 0 hmu_pos
    dsimp only [P, g] at hz_pos
    linarith [sq_nonneg (e0 z)]
  have hnot_kkt : ¬ P.IsKKT 0 := by
    rw [Problem.isKKT_iff]
    rintro ⟨_, lam, mu, _, xi, eta, _, _, ⟨l, hl⟩, _, hxi, heta, _, hsum, _⟩
    fin_cases l
    dsimp at hl
    have hf_sub : mordukhovichSubdiffReal (P.f 0) 0 = {e0} :=
      mordukhovichSubdiffReal_eq_singleton_of_hasStrictFDerivAt e0.hasStrictFDerivAt
    have hg_fderiv : HasStrictFDerivAt (P.g 0) (0 : StrongDual ℝ H) 0 := by
      have hfd : HasFDerivAt (P.g 0) (0 : StrongDual ℝ H) 0 := by
        have hp := ((e0.hasFDerivAt (x := (0 : H))).pow 2).neg
        refine hp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
        simp
      have hstrict := (hg_smooth 0).hasStrictFDerivAt (x := (0 : H)) (by simp)
      rwa [hfd.fderiv] at hstrict
    have hg_sub : mordukhovichSubdiffReal (P.g 0) 0 = {0} :=
      mordukhovichSubdiffReal_eq_singleton_of_hasStrictFDerivAt hg_fderiv
    have hxi0 := hxi 0
    have heta0 := heta 0
    rw [hf_sub, mem_singleton_iff] at hxi0
    rw [hg_sub, mem_singleton_iff] at heta0
    simp only [Fin.sum_univ_one, Fin.sum_univ_zero, add_zero, Fin.isValue, hxi0, heta0,
      smul_zero] at hsum
    have h1 := congrArg (fun L : StrongDual ℝ H ↦ L u0) hsum
    simp [he0_u0] at h1
    linarith
  exact ⟨P, 0, hf_smooth, hg_smooth, hakkt, hqncq, hnot_kkt⟩

end Papers.arxiv_1711_08551
