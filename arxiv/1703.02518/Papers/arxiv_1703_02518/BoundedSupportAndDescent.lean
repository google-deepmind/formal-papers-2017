module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmytro Perekrestenko, Volkan Cevher, Martin
   Jaggi, "Faster Coordinate Descent via Adaptive Importance Sampling", arXiv:1703.02518 (v1),
   https://arxiv.org/abs/1703.02518. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1703_02518.Defs

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Analysis.Convex.SubgradientImage
import TauCeti.Data.EReal.Operations

/-!
# Bounded Support Duality, Weak Duality, Dual Residuals, and Key Descent Lemma

This module formalizes Sections 2.1–2.2 and Section 3.1 (including the Appendix proof of
Lemma 3.1) of Perekrestenko, Cevher, and Jaggi (`arXiv:1703.02518v1`):

- **Lemma 2.2**: equivalence between $L$-bounded effective domain support of
  a proper convex function $g$ and $L$-Lipschitz continuity of its Legendre–Fenchel conjugate
  $g^*$ (`hasBoundedSupport_iff_lipschitzWith_fenchelConjugate`,
  `hasBoundedSupport_iff_lipschitzWith_fenchelConjugate_real`).
- **Weak duality & coordinate-wise duality gap decomposition (eq. `(4)`)**:
  nonnegativity of $G(\alpha, w)$ (`weak_duality_nonneg`), suboptimality certificate
  (`suboptimality_le_dualityGap`), nonnegativity of $G_i(\alpha)$ (`coordDualityGap_nonneg`),
  and the decomposition $G(\alpha) = \sum_i G_i(\alpha)$
  (`primalDualityGap_eq_sum_coordDualityGap`).
- **Remark 2.4 & Lemma 2.7**: closedness and nonemptiness of
  $\partial g_i^*(-\langle a_i, w(\alpha)\rangle)$, attainment of $\kappa_i(\alpha)$
  (`exists_dualResidual_attained`), and the bound $\kappa_i(\alpha) \le 2 L_i$
  (`dualResidual_le_two_mul`, `dualResidual_le_two_mul_of_lipschitzWith`).
- **Key Descent Lemma 3.1 (eq. `(5)`, Appendix A eq. `(24)`) & Remark 3.2 (eq. `(6)`)**:
  one-coordinate descent (`oneCoord_descent_bound`), expected descent under arbitrary sampling
  (`key_descent_lemma`), and specialization to coherent probabilities (`coherent_descent_remark`).
-/

public section

open Filter Metric Set Topology
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_1703_02518

/-! ### Private `EReal` and finite-sum helpers -/

private lemma ereal_sub_coe_eq_add_neg (a : EReal) (r : ℝ) :
    a - (r : EReal) = a + ((-r : ℝ) : EReal) := by
  induction a with
  | bot => simp
  | top => simp
  | coe s => rw [← EReal.coe_sub, ← EReal.coe_add, EReal.coe_eq_coe_iff, sub_eq_add_neg]

private lemma sum_ereal_ne_bot {ι : Type*} (s : Finset ι) {a : ι → EReal}
    (ha : ∀ i ∈ s, a i ≠ ⊥) : ∑ i ∈ s, a i ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact EReal.add_ne_bot_iff.2
      ⟨ha x (Finset.mem_insert_self x s), ih fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)⟩

private lemma sum_ereal_ne_top {ι : Type*} (s : Finset ι) {a : ι → EReal}
    (ha : ∀ i ∈ s, a i ≠ ⊤) : ∑ i ∈ s, a i ≠ ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact EReal.add_ne_top
      (ha x (Finset.mem_insert_self x s)) (ih fun i hi ↦ ha i (Finset.mem_insert_of_mem hi))

private lemma sum_ereal_coe {ι : Type*} (s : Finset ι) (c : ι → ℝ) :
    (∑ i ∈ s, (c i : EReal)) = ((∑ i ∈ s, c i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, ih, ← EReal.coe_add]

private lemma toReal_sum_ereal {ι : Type*} (s : Finset ι) {a : ι → EReal}
    (hbot : ∀ i ∈ s, a i ≠ ⊥) (htop : ∀ i ∈ s, a i ≠ ⊤) :
    (∑ i ∈ s, a i).toReal = ∑ i ∈ s, (a i).toReal := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hx_bot := hbot x (Finset.mem_insert_self x s)
    have hx_top := htop x (Finset.mem_insert_self x s)
    have hs_bot := sum_ereal_ne_bot s fun i hi ↦ hbot i (Finset.mem_insert_of_mem hi)
    have hs_top := sum_ereal_ne_top s fun i hi ↦ htop i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hx, Finset.sum_insert hx,
      EReal.toReal_add hx_top hx_bot hs_top hs_bot,
      ih (fun i hi ↦ hbot i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ htop i (Finset.mem_insert_of_mem hi))]

/-! ### Lemma 2.2: Duality between Lipschitz continuity and $L$-bounded support -/

section BoundedSupportDuality

/-- Convexity of the real epigraph of an extended-real function `g : E → EReal`. -/
def IsConvexEReal {E : Type*} [AddCommMonoid E] [Module ℝ E] (g : E → EReal) : Prop :=
  Convex ℝ {p : E × ℝ | g p.1 ≤ p.2}

@[simp]
theorem isConvexEReal_iff {E : Type*} [AddCommMonoid E] [Module ℝ E] (g : E → EReal) :
    IsConvexEReal g ↔ Convex ℝ {p : E × ℝ | g p.1 ≤ p.2} := Iff.rfl

/-- Every proper convex function `g : ℝ → EReal` has a point `x_m` in its effective domain
admitting a real subgradient `s ∈ ∂ g(x_m)`. -/
private lemma exists_subgradient_minorant_real {g : ℝ → EReal}
    (hprop : IsProperFun g) (hconv : Convex ℝ {p : ℝ × ℝ | g p.1 ≤ p.2}) :
    ∃ x_m s : ℝ, g x_m ≠ ⊤ ∧
      s ∈ TauCeti.subdifferential (innerₗ ℝ) g x_m := by
  obtain ⟨hbot, x₀, hx₀⟩ := (isProperFun_iff g).mp hprop
  by_cases hsub : ∀ x : ℝ, g x ≠ ⊤ → x = x₀
  · refine ⟨x₀, 0, hx₀,
      (TauCeti.mem_subdifferential_iff (innerₗ ℝ)).mpr ⟨hbot x₀, hx₀, fun x' ↦ ?_⟩⟩
    by_cases hx' : g x' = ⊤
    · rw [hx']; exact le_top
    · rw [hsub x' hx', sub_self, map_zero, EReal.coe_zero, add_zero]
  · push Not at hsub
    obtain ⟨x₁, hx₁, hne⟩ := hsub
    have hdom_conv : Convex ℝ {x : ℝ | g x ≠ ⊤} :=
      (TauCeti.convexOn_toReal hconv hbot).1
    let m : ℝ := (1 / 2 : ℝ) * x₀ + (1 / 2 : ℝ) * x₁
    have hm_int : m ∈ interior {x : ℝ | g x ≠ ⊤} := by
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
      refine ⟨|x₁ - x₀| / 2, div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) zero_lt_two, ?_⟩
      intro z hz
      rw [Metric.mem_ball, Real.dist_eq] at hz
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hseg : Set.Icc x₁ x₀ ⊆ {x : ℝ | g x ≠ ⊤} := by
          rw [← segment_eq_Icc hlt.le]
          exact hdom_conv.segment_subset hx₁ hx₀
        apply hseg
        rw [abs_of_neg (sub_neg.mpr hlt)] at hz
        obtain ⟨hz1, hz2⟩ := abs_lt.mp hz
        exact ⟨by dsimp only [m] at hz1; linarith, by dsimp only [m] at hz2; linarith⟩
      · have hseg : Set.Icc x₀ x₁ ⊆ {x : ℝ | g x ≠ ⊤} := by
          rw [← segment_eq_Icc hgt.le]
          exact hdom_conv.segment_subset hx₀ hx₁
        apply hseg
        rw [abs_of_pos (sub_pos.mpr hgt)] at hz
        obtain ⟨hz1, hz2⟩ := abs_lt.mp hz
        exact ⟨by dsimp only [m] at hz1; linarith, by dsimp only [m] at hz2; linarith⟩
    obtain ⟨s, hs⟩ := TauCeti.nonempty_subdifferential_of_mem_interior hconv hbot hm_int
    exact ⟨m, s, interior_subset hm_int, hs⟩

private lemma hasBoundedSupport_iff_lipschitzWith_of_minorant
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℝ} (hL : 0 ≤ L) {g : E → EReal}
    (hprop : IsProperFun g)
    (hminor : ∃ (ℓ : E →L[ℝ] ℝ) (c : ℝ), ∀ x : E, ((ℓ x + c : ℝ) : EReal) ≤ g x) :
    HasBoundedSupport L g ↔
      (∀ v : E, TauCeti.fenchelConjugate (innerₗ E) g v ≠ ⊤) ∧
        LipschitzWith ⟨L, hL⟩
          (fun v : E ↦ (TauCeti.fenchelConjugate (innerₗ E) g v).toReal) := by
  obtain ⟨hbot, x₀, hx₀⟩ := (isProperFun_iff g).mp hprop
  rw [hasBoundedSupport_iff]
  constructor
  · rintro ⟨-, hsupp⟩
    obtain ⟨ℓ, c, haff⟩ := hminor
    have hfin : ∀ v : E, TauCeti.fenchelConjugate (innerₗ E) g v ≠ ⊤ := by
      intro v htop
      have hle : TauCeti.fenchelConjugate (innerₗ E) g v ≤
          ((L * ‖v‖ + ‖ℓ‖ * L - c : ℝ) : EReal) := by
        refine TauCeti.fenchelConjugate_le (innerₗ E) fun x ↦ ?_
        by_cases hx : g x = ⊤
        · rw [hx, EReal.sub_top]; exact bot_le
        · have hxL : ‖x‖ ≤ L := hsupp x hx
          have haff_x := haff x
          rw [← EReal.coe_toReal hx (hbot x), EReal.coe_le_coe_iff] at haff_x
          have hℓx : -‖ℓ‖ * L ≤ ℓ x := by
            have h1 : -ℓ x ≤ ‖ℓ‖ * ‖x‖ := (neg_le_abs (ℓ x)).trans (ℓ.le_opNorm x)
            have h2 : ‖ℓ‖ * ‖x‖ ≤ ‖ℓ‖ * L := mul_le_mul_of_nonneg_left hxL (norm_nonneg ℓ)
            linarith
          have hinner : innerₗ E x v ≤ L * ‖v‖ := by
            rw [innerₗ_apply_apply]
            exact (real_inner_le_norm x v).trans (mul_le_mul_of_nonneg_right hxL (norm_nonneg v))
          rw [← EReal.coe_toReal hx (hbot x), ← EReal.coe_sub, EReal.coe_le_coe_iff]
          linarith
      rw [htop] at hle
      exact EReal.coe_ne_top _ (top_le_iff.mp hle)
    refine ⟨hfin, LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_⟩
    rw [Real.dist_eq]
    change |(TauCeti.fenchelConjugate (innerₗ E) g v₁).toReal -
      (TauCeti.fenchelConjugate (innerₗ E) g v₂).toReal| ≤ L * dist v₁ v₂
    have hstep : ∀ w₁ w₂ : E,
        (TauCeti.fenchelConjugate (innerₗ E) g w₁).toReal -
          (TauCeti.fenchelConjugate (innerₗ E) g w₂).toReal ≤ L * dist w₁ w₂ := by
      intro w₁ w₂
      have hle : TauCeti.fenchelConjugate (innerₗ E) g w₁ ≤
          ((L * dist w₁ w₂ + (TauCeti.fenchelConjugate (innerₗ E) g w₂).toReal : ℝ) : EReal) := by
        refine TauCeti.fenchelConjugate_le (innerₗ E) fun x ↦ ?_
        by_cases hx : g x = ⊤
        · rw [hx, EReal.sub_top]; exact bot_le
        · have hxL : ‖x‖ ≤ L := hsupp x hx
          have hfy := TauCeti.le_toReal_add_toReal_fenchelConjugate (innerₗ E) hx (hfin w₂)
          rw [innerₗ_apply_apply] at hfy
          have hdiff : innerₗ E x w₁ - innerₗ E x w₂ ≤ L * dist w₁ w₂ := by
            rw [innerₗ_apply_apply, innerₗ_apply_apply, ← inner_sub_right, dist_eq_norm]
            exact (real_inner_le_norm x (w₁ - w₂)).trans
              (mul_le_mul_of_nonneg_right hxL (norm_nonneg _))
          rw [innerₗ_apply_apply, innerₗ_apply_apply] at hdiff
          rw [innerₗ_apply_apply, ← EReal.coe_toReal hx (hbot x), ← EReal.coe_sub,
            EReal.coe_le_coe_iff]
          linarith
      rw [← EReal.coe_toReal (hfin w₁) (TauCeti.fenchelConjugate_ne_bot (innerₗ E) hx₀ w₁),
        EReal.coe_le_coe_iff] at hle
      linarith
    rw [abs_le]
    refine ⟨?_, hstep v₁ v₂⟩
    have h21 := hstep v₂ v₁
    rw [dist_comm] at h21
    linarith
  · rintro ⟨hfin, hlip⟩
    refine ⟨hL, fun u hu ↦ ?_⟩
    by_contra hgt
    push Not at hgt
    have hu_pos : 0 < ‖u‖ := hL.trans_lt hgt
    have hdiff_pos : 0 < ‖u‖ - L := sub_pos.mpr hgt
    set C : ℝ := |(g u).toReal + (TauCeti.fenchelConjugate (innerₗ E) g 0).toReal| + 1
    set t : ℝ := C / (‖u‖ * (‖u‖ - L))
    have ht_pos : 0 < t := div_pos (by positivity) (mul_pos hu_pos hdiff_pos)
    have hfy := TauCeti.le_toReal_add_toReal_fenchelConjugate (innerₗ E) hu (hfin (t • u))
    rw [innerₗ_apply_apply, real_inner_smul_right, real_inner_self_eq_norm_sq] at hfy
    have hlip0 : |(TauCeti.fenchelConjugate (innerₗ E) g (t • u)).toReal -
        (TauCeti.fenchelConjugate (innerₗ E) g 0).toReal| ≤ L * (t * ‖u‖) := by
      have h := hlip.dist_le_mul (t • u) 0
      rw [Real.dist_eq, dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le] at h
      exact h
    have hconj0 : (TauCeti.fenchelConjugate (innerₗ E) g (t • u)).toReal ≤
        (TauCeti.fenchelConjugate (innerₗ E) g 0).toReal + L * (t * ‖u‖) := by
      linarith [(le_abs_self _).trans hlip0]
    have hquad : t * (‖u‖ * (‖u‖ - L)) ≤ C - 1 := by
      have : t * ‖u‖ ^ 2 ≤
          ((g u).toReal + (TauCeti.fenchelConjugate (innerₗ E) g 0).toReal) + t * L * ‖u‖ := by
        linarith
      have hC : (g u).toReal + (TauCeti.fenchelConjugate (innerₗ E) g 0).toReal ≤ C - 1 := by
        dsimp only [C]
        linarith [le_abs_self ((g u).toReal + (TauCeti.fenchelConjugate (innerₗ E) g 0).toReal)]
      nlinarith
    have hcancel : t * (‖u‖ * (‖u‖ - L)) = C :=
      div_mul_cancel₀ C (mul_pos hu_pos hdiff_pos).ne'
    linarith

/-- **Lemma 2.2 (`adaptive-CD-aistats.tex:269-272`)**: On a real
Hilbert space `E`, for `L ≥ 0` and a proper, convex, lower semicontinuous function
`g : E → EReal`, `g` has `L`-bounded support if and only if its Fenchel conjugate `g*` is finite
everywhere and `L`-Lipschitz. -/
theorem hasBoundedSupport_iff_lipschitzWith_fenchelConjugate
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℝ} (hL : 0 ≤ L) {g : E → EReal}
    (hprop : IsProperFun g) (hconv : IsConvexEReal g) (hlsc : LowerSemicontinuous g) :
    HasBoundedSupport L g ↔
      (∀ v : E, TauCeti.fenchelConjugate (innerₗ E) g v ≠ ⊤) ∧
        LipschitzWith ⟨L, hL⟩
          (fun v : E ↦ (TauCeti.fenchelConjugate (innerₗ E) g v).toReal) := by
  obtain ⟨hbot, x₀, hx₀⟩ := (isProperFun_iff g).mp hprop
  have hlt : (((g x₀).toReal - 1 : ℝ) : EReal) < g x₀ :=
    (EReal.coe_lt_coe_iff.mpr (sub_one_lt _)).trans_eq (EReal.coe_toReal hx₀ (hbot x₀))
  obtain ⟨ℓ, c, haff, -⟩ :=
    TauCeti.exists_affine_le_of_lt ((isConvexEReal_iff g).mp hconv) hlsc hbot hlt
  exact hasBoundedSupport_iff_lipschitzWith_of_minorant hL hprop ⟨ℓ, c, haff⟩

/-- Scalar specialization of Lemma 2.2 (`adaptive-CD-aistats.tex:269-272`) for proper convex
`g : ℝ → EReal` (holding unconditionally without lower semicontinuity, since every proper convex
function on `ℝ` admits an affine minorant). -/
theorem hasBoundedSupport_iff_lipschitzWith_fenchelConjugate_real
    {L : ℝ} (hL : 0 ≤ L) {g : ℝ → EReal}
    (hprop : IsProperFun g) (hconv : IsConvexEReal g) :
    HasBoundedSupport L g ↔
      (∀ v : ℝ, TauCeti.fenchelConjugate (innerₗ ℝ) g v ≠ ⊤) ∧
        LipschitzWith ⟨L, hL⟩
          (fun v : ℝ ↦ (TauCeti.fenchelConjugate (innerₗ ℝ) g v).toReal) := by
  obtain ⟨hbot, _, _⟩ := (isProperFun_iff g).mp hprop
  obtain ⟨x_m, s, hxm, hs⟩ :=
    exists_subgradient_minorant_real hprop ((isConvexEReal_iff g).mp hconv)
  refine hasBoundedSupport_iff_lipschitzWith_of_minorant hL hprop
    ⟨innerSL ℝ s, (g x_m).toReal - s * x_m, fun x ↦ ?_⟩
  by_cases hx : g x = ⊤
  · rw [hx]; exact le_top
  · have hle := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ ℝ) hs hx
    rw [innerₗ_apply_apply, real_inner_eq_re_inner, RCLike.inner_apply,
      RCLike.conj_to_real, RCLike.re_to_real] at hle
    rw [← EReal.coe_toReal hx (hbot x), EReal.coe_le_coe_iff]
    simp only [innerSL_apply_apply, RCLike.inner_apply, RCLike.conj_to_real]
    linarith

end BoundedSupportDuality

/-! ### Weak duality and coordinate-wise duality gap decomposition -/

section WeakDualityAndGap

variable {ι : Type*} {H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma hg_ne_bot (P : PrimalDualSetup ι H) (i : ι) (x : ℝ) : P.g i x ≠ ⊥ :=
  ((isProperFun_iff (P.g i)).mp (P.hg_proper i)).1 x

private lemma hg_isProperPotential (P : PrimalDualSetup ι H) (i : ι) :
    VariationalAnalysis.IsProperPotential (P.g i) := by
  obtain ⟨hbot, hex⟩ := (isProperFun_iff (P.g i)).mp (P.hg_proper i)
  exact ⟨hbot, hex⟩

private lemma inner_dataVec_eq_sum (P : PrimalDualSetup ι H) (α : ι → ℝ) (w : H) :
    ⟪dataVec P α, w⟫_ℝ = ∑ i, α i * ⟪P.a i, w⟫_ℝ := by
  rw [dataVec_apply, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_smul_left, RCLike.conj_to_real]

private lemma primalObj_ne_bot (P : PrimalDualSetup ι H) (α : ι → ℝ) :
    primalObj P α ≠ ⊥ := by
  rw [primalObj_apply]
  exact EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _,
    sum_ereal_ne_bot Finset.univ fun i _ ↦ hg_ne_bot P i (α i)⟩

private lemma dualObj_ne_bot (P : PrimalDualSetup ι H) (w : H) :
    dualObj P w ≠ ⊥ := by
  rw [dualObj_apply]
  refine EReal.add_ne_bot_iff.2
    ⟨TauCeti.fenchelConjugate_ne_bot (innerₗ H) (EReal.coe_ne_top (P.f 0)) w,
      sum_ereal_ne_bot Finset.univ fun i _ ↦ ?_⟩
  obtain ⟨_, x₀, hx₀⟩ := (isProperFun_iff (P.g i)).mp (P.hg_proper i)
  exact TauCeti.fenchelConjugate_ne_bot (innerₗ ℝ) hx₀ _

/-- **Weak duality**: the primal-dual gap $G(\alpha, w) = \mathcal{O}_A(\alpha) + \mathcal{O}_B(w)$
is always nonnegative. -/
theorem weak_duality_nonneg (P : PrimalDualSetup ι H) (α : ι → ℝ) (w : H) :
    0 ≤ dualityGap P α w := by
  rw [dualityGap_apply, primalObj_apply, dualObj_apply]
  have hf_fy : ((⟪dataVec P α, w⟫_ℝ : ℝ) : EReal) ≤
      (P.f (dataVec P α) : EReal) +
        TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (P.f z : EReal)) w := by
    have h := TauCeti.le_add_fenchelConjugate (innerₗ H) (f := fun z ↦ (P.f z : EReal))
      (x := dataVec P α) (y := w) (EReal.coe_ne_bot _)
      (TauCeti.fenchelConjugate_ne_bot (innerₗ H) (EReal.coe_ne_top (P.f 0)) w)
    rwa [innerₗ_apply_apply] at h
  have hg_fy : ∀ i : ι, ((-(α i * ⟪P.a i, w⟫_ℝ) : ℝ) : EReal) ≤
      P.g i (α i) + TauCeti.fenchelConjugate (innerₗ ℝ) (P.g i) (-⟪P.a i, w⟫_ℝ) := by
    intro i
    obtain ⟨hbot, x₀, hx₀⟩ := (isProperFun_iff (P.g i)).mp (P.hg_proper i)
    have hle := TauCeti.le_add_fenchelConjugate (innerₗ ℝ) (f := P.g i) (x := α i)
      (y := -⟪P.a i, w⟫_ℝ) (hbot (α i))
      (TauCeti.fenchelConjugate_ne_bot (innerₗ ℝ) hx₀ _)
    rw [innerₗ_apply_apply, real_inner_eq_re_inner, RCLike.inner_apply, RCLike.conj_to_real,
      RCLike.re_to_real] at hle
    have heq : (-⟪P.a i, w⟫_ℝ) * α i = -(α i * ⟪P.a i, w⟫_ℝ) := by ring
    rwa [heq] at hle
  have hsum_le : (((∑ i, -(α i * ⟪P.a i, w⟫_ℝ) : ℝ)) : EReal) ≤
      (∑ i, P.g i (α i)) +
        ∑ i, TauCeti.fenchelConjugate (innerₗ ℝ) (P.g i) (-⟪P.a i, w⟫_ℝ) := by
    rw [← sum_ereal_coe, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ hg_fy i
  have htot := add_le_add hf_fy hsum_le
  have hcancel : ((⟪dataVec P α, w⟫_ℝ : ℝ) : EReal) +
      (((∑ i, -(α i * ⟪P.a i, w⟫_ℝ) : ℝ)) : EReal) = 0 := by
    rw [← EReal.coe_add, inner_dataVec_eq_sum, Finset.sum_neg_distrib, add_neg_cancel,
      EReal.coe_zero]
  rw [hcancel] at htot
  refine htot.trans_eq ?_
  ac_rfl

/-- **Duality gap certificate**: whenever $\mathcal{O}_A(\alpha^\star) < +\infty$ and
$G(\alpha, w) < +\infty$, the primal suboptimality is bounded by the duality gap:
$\mathcal{O}_A(\alpha) - \mathcal{O}_A(\alpha^\star) \le G(\alpha, w)$. -/
theorem suboptimality_le_dualityGap (P : PrimalDualSetup ι H) (α αStar : ι → ℝ) (w : H)
    (hStar : primalObj P αStar ≠ ⊤) (hGap : dualityGap P α w ≠ ⊤) :
    (primalObj P α).toReal - (primalObj P αStar).toReal ≤ (dualityGap P α w).toReal := by
  rw [dualityGap_apply] at hGap
  have hα_bot := primalObj_ne_bot P α
  have hw_bot := dualObj_ne_bot P w
  have hα_top : primalObj P α ≠ ⊤ := fun htop ↦
    hGap (by rw [htop, EReal.top_add_of_ne_bot hw_bot])
  have hw_top : dualObj P w ≠ ⊤ := fun htop ↦
    hGap (by rw [htop, EReal.add_top_of_ne_bot hα_bot])
  have hweak := weak_duality_nonneg P αStar w
  rw [dualityGap_apply] at hweak
  have hweak_real : 0 ≤ (primalObj P αStar).toReal + (dualObj P w).toReal := by
    rw [← EReal.toReal_add hStar (primalObj_ne_bot P αStar) hw_top hw_bot]
    exact EReal.toReal_nonneg hweak
  rw [dualityGap_apply, EReal.toReal_add hα_top hα_bot hw_top hw_bot]
  linarith

/-- Nonnegativity of each coordinate-wise duality gap $G_i(\alpha) \ge 0$. -/
theorem coordDualityGap_nonneg (P : PrimalDualSetup ι H) (α : ι → ℝ) (i : ι) :
    0 ≤ coordDualityGap P α i := by
  rw [coordDualityGap_apply]
  exact VariationalAnalysis.fenchelYoungGap_nonneg (innerₗ ℝ) (hg_isProperPotential P i) _ _

/-- **Coordinate-wise duality gap decomposition (eq. `(4)`, `adaptive-CD-aistats.tex:347-349`)**:
$G(\alpha) = \sum_i G_i(\alpha)$. -/
theorem primalDualityGap_eq_sum_coordDualityGap (P : PrimalDualSetup ι H) (α : ι → ℝ) :
    primalDualityGap P α = ∑ i, coordDualityGap P α i := by
  rw [primalDualityGap_apply, dualityGap_apply, primalObj_apply, dualObj_apply]
  have hf_conj := TauCeti.fenchelConjugate_coe_grad_eq (P.hf_conv)
    (P.hf_smooth.hasFDerivAt (dataVec P α))
  rw [← dualMap_apply] at hf_conj
  rw [hf_conj]
  have hsum_coord : ∑ i, coordDualityGap P α i =
      ((∑ i, P.g i (α i)) +
        ∑ i, TauCeti.fenchelConjugate (innerₗ ℝ) (P.g i) (-⟪P.a i, dualMap P α⟫_ℝ)) +
        ((∑ i, α i * ⟪P.a i, dualMap P α⟫_ℝ : ℝ) : EReal) := by
    have hterm : ∀ i : ι, coordDualityGap P α i =
        (P.g i (α i) +
          TauCeti.fenchelConjugate (innerₗ ℝ) (P.g i) (-⟪P.a i, dualMap P α⟫_ℝ)) +
          ((α i * ⟪P.a i, dualMap P α⟫_ℝ : ℝ) : EReal) := by
      intro i
      rw [coordDualityGap_apply, VariationalAnalysis.fenchelYoungGap_apply,
        ereal_sub_coe_eq_add_neg, innerₗ_apply_apply]
      congr 2
      rw [real_inner_eq_re_inner, RCLike.inner_apply, RCLike.conj_to_real, RCLike.re_to_real]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, sum_ereal_coe]
  rw [hsum_coord, ← inner_dataVec_eq_sum]
  have hf_cancel : (P.f (dataVec P α) : EReal) +
      ((⟪dataVec P α, dualMap P α⟫_ℝ - P.f (dataVec P α) : ℝ) : EReal) =
      ((⟪dataVec P α, dualMap P α⟫_ℝ : ℝ) : EReal) := by
    rw [← EReal.coe_add, EReal.coe_eq_coe_iff]
    ring
  calc ((P.f (dataVec P α) : EReal) + ∑ i, P.g i (α i)) +
        (((⟪dataVec P α, dualMap P α⟫_ℝ - P.f (dataVec P α) : ℝ) : EReal) +
          ∑ i, TauCeti.fenchelConjugate (innerₗ ℝ) (P.g i) (-⟪P.a i, dualMap P α⟫_ℝ))
      = ((P.f (dataVec P α) : EReal) +
          ((⟪dataVec P α, dualMap P α⟫_ℝ - P.f (dataVec P α) : ℝ) : EReal)) +
        ((∑ i, P.g i (α i)) +
          ∑ i, TauCeti.fenchelConjugate (innerₗ ℝ) (P.g i) (-⟪P.a i, dualMap P α⟫_ℝ)) := by
        ac_rfl
    _ = ((⟪dataVec P α, dualMap P α⟫_ℝ : ℝ) : EReal) +
        ((∑ i, P.g i (α i)) +
          ∑ i, TauCeti.fenchelConjugate (innerₗ ℝ) (P.g i) (-⟪P.a i, dualMap P α⟫_ℝ)) := by
        rw [hf_cancel]
    _ = ((∑ i, P.g i (α i)) +
          ∑ i, TauCeti.fenchelConjugate (innerₗ ℝ) (P.g i) (-⟪P.a i, dualMap P α⟫_ℝ)) +
        ((⟪dataVec P α, dualMap P α⟫_ℝ : ℝ) : EReal) := add_comm _ _

end WeakDualityAndGap

/-! ### Dual residual attainment and Lemma 2.7 -/

section DualResidual

variable {ι : Type*} {H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma dualResidualSet_eq_subdifferential (P : PrimalDualSetup ι H) (α : ι → ℝ) (i : ι) :
    dualResidualSet P α i =
      TauCeti.subdifferential (innerₗ ℝ)
        (TauCeti.fenchelConjugate (innerₗ ℝ) (P.g i)) (-⟪P.a i, dualMap P α⟫_ℝ) := by
  ext u
  exact mem_dualResidualSet_iff P α i u

private lemma fenchelConjugate_gi_ne_top (P : PrimalDualSetup ι H) (i : ι) (y : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (P.g i) y ≠ ⊤ := by
  have hconv_g : Convex ℝ {p : ℝ × ℝ | (P.g i) p.1 ≤ p.2} :=
    (P.hg_sconv i).convex_epigraph (P.hμ i)
  rcases (P.hμ i).eq_or_lt with hμ0 | hμ_pos
  · exact ((hasBoundedSupport_iff_lipschitzWith_fenchelConjugate_real
      (P.hB_nonneg i) (P.hg_proper i) hconv_g).mp (P.hg_supp i hμ0.symm)).1 y
  · obtain ⟨hbot, _, _⟩ := (isProperFun_iff (P.g i)).mp (P.hg_proper i)
    obtain ⟨x_m, s, _, hs⟩ := exists_subgradient_minorant_real (P.hg_proper i) hconv_g
    have hquad : ∀ x : ℝ, P.g i x ≠ ⊤ →
        (P.g i x_m).toReal + s * (x - x_m) + (P.μ i / 2) * (x - x_m) ^ 2 ≤
          (P.g i x).toReal := fun x hx ↦ by
      have hsq := (P.hg_sconv i).toReal_add_inner_add_sq_le hs hx
      rw [real_inner_eq_re_inner, RCLike.inner_apply, RCLike.conj_to_real,
        RCLike.re_to_real, Real.norm_eq_abs, sq_abs] at hsq
      linarith
    intro htop
    have hle : TauCeti.fenchelConjugate (innerₗ ℝ) (P.g i) y ≤
        ((y * x_m - (P.g i x_m).toReal + (y - s) ^ 2 / (2 * P.μ i) : ℝ) : EReal) := by
      refine TauCeti.fenchelConjugate_le (innerₗ ℝ) fun x ↦ ?_
      by_cases hx : P.g i x = ⊤
      · rw [hx, EReal.sub_top]; exact bot_le
      · rw [innerₗ_apply_apply, real_inner_eq_re_inner, RCLike.inner_apply,
          RCLike.conj_to_real, RCLike.re_to_real, ← EReal.coe_toReal hx (hbot x),
          ← EReal.coe_sub, EReal.coe_le_coe_iff]
        have hq := hquad x hx
        have hpos : 0 < 2 * P.μ i := by linarith
        have hnonneg : 0 ≤ (P.μ i * (x - x_m) - (y - s)) ^ 2 / (2 * P.μ i) :=
          div_nonneg (sq_nonneg _) hpos.le
        have hid : (y - s) * (x - x_m) - (P.μ i / 2) * (x - x_m) ^ 2 =
            (y - s) ^ 2 / (2 * P.μ i) - (P.μ i * (x - x_m) - (y - s)) ^ 2 / (2 * P.μ i) := by
          field_simp [hμ_pos.ne']
          ring
        linarith
    rw [htop] at hle
    exact EReal.coe_ne_top _ (top_le_iff.mp hle)

/-- The subdifferential set $\partial g_i^*(-\langle a_i, w(\alpha)\rangle)$ is closed in
$\mathbb{R}$. -/
theorem isClosed_dualResidualSet (P : PrimalDualSetup ι H) (α : ι → ℝ) (i : ι) :
    IsClosed (dualResidualSet P α i) := by
  rw [dualResidualSet_eq_subdifferential]
  have hcont : ∀ x : ℝ, Continuous (innerₗ ℝ x) := fun x ↦ by
    have : (innerₗ ℝ x : ℝ → ℝ) = fun y ↦ y * x := by
      ext y
      simp [innerₗ_apply_apply]
    rw [this]
    exact continuous_id.mul continuous_const
  exact TauCeti.isClosed_subdifferential (innerₗ ℝ) hcont _ _

/-- **Remark 2.4 (`adaptive-CD-aistats.tex:360-362`)**: the subdifferential set
$\partial g_i^*(-\langle a_i, w(\alpha)\rangle)$ is nonempty for every $\alpha$ and $i$. -/
theorem nonempty_dualResidualSet (P : PrimalDualSetup ι H) (α : ι → ℝ) (i : ι) :
    (dualResidualSet P α i).Nonempty := by
  rw [dualResidualSet_eq_subdifferential]
  have heff : {y : ℝ | TauCeti.fenchelConjugate (innerₗ ℝ) (P.g i) y ≠ ⊤} = Set.univ := by
    ext y; simp [fenchelConjugate_gi_ne_top P i y]
  obtain ⟨_, x₀, hx₀⟩ := (isProperFun_iff (P.g i)).mp (P.hg_proper i)
  have hmem_int : (-⟪P.a i, dualMap P α⟫_ℝ) ∈
      interior {y : ℝ | TauCeti.fenchelConjugate (innerₗ ℝ) (P.g i) y ≠ ⊤} := by
    rw [heff, interior_univ]; exact Set.mem_univ _
  exact TauCeti.nonempty_subdifferential_of_mem_interior
    (TauCeti.convex_epigraph_fenchelConjugate (innerₗ ℝ) (P.g i))
    (fun y ↦ TauCeti.fenchelConjugate_ne_bot (innerₗ ℝ) hx₀ y) hmem_int

/-- **Dual residual attainment**: for every $\alpha$ and $i$, $\partial g_i^*(-\langle a_i,
w(\alpha)\rangle)$ is nonempty and closed, and there exists $u$ in it achieving
$|u - \alpha_i| = \kappa_i(\alpha)$. -/
theorem exists_dualResidual_attained (P : PrimalDualSetup ι H) (α : ι → ℝ) (i : ι) :
    (dualResidualSet P α i).Nonempty ∧ IsClosed (dualResidualSet P α i) ∧
      ∃ u ∈ dualResidualSet P α i, |u - α i| = dualResidual P α i := by
  have hcl := isClosed_dualResidualSet P α i
  have hne := nonempty_dualResidualSet P α i
  obtain ⟨u, hu_mem, hu_dist⟩ := hcl.exists_infDist_eq_dist hne (α i)
  refine ⟨hne, hcl, u, hu_mem, ?_⟩
  have hset_bdd : BddBelow {d : ℝ | ∃ v ∈ dualResidualSet P α i, d = |v - α i|} :=
    ⟨0, by rintro d ⟨v, _, rfl⟩; exact abs_nonneg _⟩
  have hset_ne : {d : ℝ | ∃ v ∈ dualResidualSet P α i, d = |v - α i|}.Nonempty :=
    ⟨|u - α i|, u, hu_mem, rfl⟩
  have hle1 : dualResidual P α i ≤ |u - α i| := by
    rw [dualResidual_def]
    exact csInf_le hset_bdd ⟨u, hu_mem, rfl⟩
  have hle2 : |u - α i| ≤ dualResidual P α i := by
    rw [← Real.dist_eq, dist_comm, ← hu_dist, dualResidual_def]
    refine le_csInf hset_ne ?_
    rintro d ⟨v, hv, rfl⟩
    rw [← Real.dist_eq, dist_comm]
    exact Metric.infDist_le_dist_of_mem hv
  exact le_antisymm hle2 hle1

/-- Nonnegativity of the dual residual $\kappa_i(\alpha) \ge 0$. -/
theorem dualResidual_nonneg (P : PrimalDualSetup ι H) (α : ι → ℝ) (i : ι) :
    0 ≤ dualResidual P α i := by
  obtain ⟨-, -, u, -, hu⟩ := exists_dualResidual_attained P α i
  rw [← hu]
  exact abs_nonneg _

/-- Characterization $\kappa_i(\alpha) = 0 \iff \alpha_i \in
\partial g_i^*(-\langle a_i, w(\alpha)\rangle)$. -/
theorem dualResidual_eq_zero_iff (P : PrimalDualSetup ι H) (α : ι → ℝ) (i : ι) :
    dualResidual P α i = 0 ↔ α i ∈ dualResidualSet P α i := by
  obtain ⟨-, -, u, hu_mem, hu_eq⟩ := exists_dualResidual_attained P α i
  constructor
  · intro h0
    rw [← hu_eq, abs_eq_zero, sub_eq_zero] at h0
    rwa [← h0]
  · intro hmem
    refine le_antisymm ?_ (dualResidual_nonneg P α i)
    rw [dualResidual_def]
    exact csInf_le ⟨0, by rintro d ⟨v, _, rfl⟩; exact abs_nonneg _⟩
      ⟨α i, hmem, by simp⟩

/-- **Lemma 2.7 (`adaptive-CD-aistats.tex:375-380`)**: if `P.g i` has
`L i`-bounded support and `P.g i (α i) ≠ ⊤`, then $\kappa_i(\alpha) \le 2 L_i$. -/
theorem dualResidual_le_two_mul (P : PrimalDualSetup ι H) {L : ι → ℝ}
    (hsupp : ∀ i, HasBoundedSupport (L i) (P.g i))
    (α : ι → ℝ) (i : ι) (hgi : P.g i (α i) ≠ ⊤) :
    dualResidual P α i ≤ 2 * L i := by
  obtain ⟨hLi, hsupp_i⟩ := (hasBoundedSupport_iff (L i) (P.g i)).mp (hsupp i)
  have hα_le : |α i| ≤ L i := by simpa [Real.norm_eq_abs] using hsupp_i (α i) hgi
  obtain ⟨-, -, u, hu_mem, hu_eq⟩ := exists_dualResidual_attained P α i
  rw [mem_dualResidualSet_iff] at hu_mem
  have hu_mem_ball : u ∈ Metric.closedBall (0 : ℝ) (L i) := by
    refine TauCeti.subdifferential_fenchelConjugate_subset_of_eq_top
      (convex_closedBall 0 (L i)) Metric.isClosed_closedBall (fun y hy ↦ ?_) _ hu_mem
    by_contra hne_top
    apply hy
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hsupp_i y hne_top
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hu_mem_ball
  rw [← hu_eq]
  calc |u - α i| ≤ |u| + |α i| := abs_sub u (α i)
    _ ≤ L i + L i := add_le_add hu_mem_ball hα_le
    _ = 2 * L i := by ring

/-- Corollary form of Lemma 2.7 (`adaptive-CD-aistats.tex:375-380`) stated directly from
$L_i$-Lipschitzness of $(g_i)^*$. -/
theorem dualResidual_le_two_mul_of_lipschitzWith (P : PrimalDualSetup ι H)
    {L : ι → ℝ} (hL : ∀ i, 0 ≤ L i)
    (hlip : ∀ i, (∀ v : ℝ, TauCeti.fenchelConjugate (innerₗ ℝ) (P.g i) v ≠ ⊤) ∧
      LipschitzWith ⟨L i, hL i⟩
        (fun v : ℝ ↦ (TauCeti.fenchelConjugate (innerₗ ℝ) (P.g i) v).toReal))
    (α : ι → ℝ) (i : ι) (hgi : P.g i (α i) ≠ ⊤) :
    dualResidual P α i ≤ 2 * L i :=
  dualResidual_le_two_mul P
    (fun j ↦ (hasBoundedSupport_iff_lipschitzWith_fenchelConjugate_real (hL j)
      (P.hg_proper j) ((P.hg_sconv j).convex_epigraph (P.hμ j))).mpr (hlip j))
    α i hgi

end DualResidual

/-! ### Key Descent Lemma 3.1 (eq. `(5)`) and Remark 3.2 (eq. `(6)`) -/

section KeyDescentLemma

variable {ι : Type*} {H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma dataVec_coordUpdate [DecidableEq ι] (P : PrimalDualSetup ι H)
    (α : ι → ℝ) (i : ι) (Δ : ℝ) :
    dataVec P (coordUpdate α i Δ) = dataVec P α + Δ • P.a i := by
  rw [dataVec_apply, dataVec_apply,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), coordUpdate_self, add_smul]
  have herase : ∑ j ∈ Finset.univ.erase i, coordUpdate α i Δ j • P.a j =
      ∑ j ∈ Finset.univ.erase i, α j • P.a j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [coordUpdate_of_ne α (Finset.ne_of_mem_erase hj)]
  rw [herase]
  abel

private lemma coordDualityGap_ne_top (P : PrimalDualSetup ι H)
    (α : ι → ℝ) (i : ι) (hgi : P.g i (α i) ≠ ⊤) :
    coordDualityGap P α i ≠ ⊤ := by
  have hconj_top := fenchelConjugate_gi_ne_top P i (-⟪P.a i, dualMap P α⟫_ℝ)
  rw [coordDualityGap_apply, VariationalAnalysis.fenchelYoungGap_apply, ereal_sub_coe_eq_add_neg]
  exact EReal.add_ne_top (EReal.add_ne_top hgi hconj_top) (EReal.coe_ne_top _)

private lemma toReal_coordDualityGap (P : PrimalDualSetup ι H)
    (α : ι → ℝ) (i : ι) (hgi : P.g i (α i) ≠ ⊤) :
    (coordDualityGap P α i).toReal =
      (P.g i (α i)).toReal +
        (TauCeti.fenchelConjugate (innerₗ ℝ) (P.g i) (-⟪P.a i, dualMap P α⟫_ℝ)).toReal +
        α i * ⟪P.a i, dualMap P α⟫_ℝ := by
  obtain ⟨hbot, x₀, hx₀⟩ := (isProperFun_iff (P.g i)).mp (P.hg_proper i)
  have hconj_bot := TauCeti.fenchelConjugate_ne_bot (innerₗ ℝ) hx₀ (-⟪P.a i, dualMap P α⟫_ℝ)
  have hconj_top := fenchelConjugate_gi_ne_top P i (-⟪P.a i, dualMap P α⟫_ℝ)
  have hg_bot := hbot (α i)
  rw [coordDualityGap_apply, VariationalAnalysis.fenchelYoungGap_apply,
    ereal_sub_coe_eq_add_neg,
    EReal.toReal_add (EReal.add_ne_top hgi hconj_top)
      (EReal.add_ne_bot_iff.2 ⟨hg_bot, hconj_bot⟩) (EReal.coe_ne_top _) (EReal.coe_ne_bot _),
    EReal.toReal_add hgi hg_bot hconj_top hconj_bot,
    EReal.toReal_coe, innerₗ_apply_apply, real_inner_eq_re_inner, RCLike.inner_apply,
    RCLike.conj_to_real, RCLike.re_to_real]
  ring

/-- Epigraph closure approximation at a conjugate subgradient: for any proper convex `g : ℝ → EReal`
and `u ∈ ∂ g*(y)`, `(u, u * y - g*(y))` lies in the closure of the real epigraph of `g`. -/
private lemma mem_closure_epigraph_of_mem_subdifferential_fenchelConjugate
    {g : ℝ → EReal} (hprop : IsProperFun g) (hconv : Convex ℝ {p : ℝ × ℝ | g p.1 ≤ p.2})
    {y u : ℝ}
    (hu : u ∈ TauCeti.subdifferential (innerₗ ℝ) (TauCeti.fenchelConjugate (innerₗ ℝ) g) y) :
    (u, u * y - (TauCeti.fenchelConjugate (innerₗ ℝ) g y).toReal) ∈
      closure {p : ℝ × ℝ | g p.1 ≤ p.2} := by
  obtain ⟨hbot, x₀, hx₀⟩ := (isProperFun_iff g).mp hprop
  set rStar : ℝ := u * y - (TauCeti.fenchelConjugate (innerₗ ℝ) g y).toReal
  have hy_top : TauCeti.fenchelConjugate (innerₗ ℝ) g y ≠ ⊤ :=
    TauCeti.ne_top_of_mem_subdifferential (innerₗ ℝ) hu
  have hy_bot : TauCeti.fenchelConjugate (innerₗ ℝ) g y ≠ ⊥ :=
    TauCeti.ne_bot_of_mem_subdifferential (innerₗ ℝ) hu
  have hbiconj_eq :
      TauCeti.fenchelConjugate (innerₗ ℝ) (TauCeti.fenchelConjugate (innerₗ ℝ) g) u =
        (rStar : EReal) := by
    have h1 := TauCeti.fenchelConjugate_eq_of_mem_subdifferential (innerₗ ℝ) hu
    rw [innerₗ_apply_apply, real_inner_eq_re_inner, RCLike.inner_apply, RCLike.conj_to_real,
      RCLike.re_to_real, ← EReal.coe_toReal hy_top hy_bot, ← EReal.coe_sub] at h1
    exact h1
  by_contra hnot_cl
  obtain ⟨φ, t, hφ_pt, hφ_epi⟩ := geometric_hahn_banach_point_closed
    hconv.closure isClosed_closure hnot_cl
  set a : ℝ := φ (1, 0)
  set b : ℝ := φ (0, 1)
  have hφ_decomp : ∀ x r : ℝ, φ (x, r) = a * x + b * r := fun x r ↦ by
    have hxr : ((x, r) : ℝ × ℝ) = x • ((1 : ℝ), (0 : ℝ)) + r • ((0 : ℝ), (1 : ℝ)) := by simp
    rw [hxr, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hpt : a * u + b * rStar < t := by rwa [← hφ_decomp]
  have hepi : ∀ x r : ℝ, g x ≤ (r : EReal) → t < a * x + b * r := fun x r hxr ↦ by
    rw [← hφ_decomp]
    exact hφ_epi (x, r) (subset_closure hxr)
  have hb_nonneg : 0 ≤ b := by
    by_contra hb_neg
    push Not at hb_neg
    set r₀ : ℝ := (g x₀).toReal
    set S : ℝ := |a * x₀ + b * r₀ - t| + 1
    have hR : g x₀ ≤ ((r₀ + S / (-b) : ℝ) : EReal) :=
      (EReal.le_coe_toReal hx₀).trans
        (EReal.coe_le_coe_iff.mpr (le_add_of_nonneg_right
          (div_nonneg (by positivity) (neg_nonneg.mpr hb_neg.le))))
    have hineq := hepi x₀ (r₀ + S / (-b)) hR
    have hcalc : b * (r₀ + S / (-b)) = b * r₀ - S := by
      field_simp [hb_neg.ne]
      ring
    rw [hcalc] at hineq
    linarith [le_abs_self (a * x₀ + b * r₀ - t)]
  rcases hb_nonneg.eq_or_lt with hb0 | hb_pos
  · simp only [← hb0, zero_mul, add_zero] at hpt hepi
    set y₀ : ℝ := y
    set c₀ : ℝ := -(TauCeti.fenchelConjugate (innerₗ ℝ) g y).toReal
    have hminor0 : ∀ x : ℝ, g x ≠ ⊤ → y₀ * x + c₀ ≤ (g x).toReal := fun x hx ↦ by
      have hfy := TauCeti.le_toReal_add_toReal_fenchelConjugate (innerₗ ℝ) hx hy_top
      rw [innerₗ_apply_apply, real_inner_eq_re_inner, RCLike.inner_apply, RCLike.conj_to_real,
        RCLike.re_to_real] at hfy
      dsimp only [y₀, c₀]
      linarith
    have htu_pos : 0 < t - a * u := sub_pos.mpr hpt
    set k : ℝ := (|rStar - (y₀ * u + c₀)| + 1) / (t - a * u)
    have hk_nonneg : 0 ≤ k := div_nonneg (by positivity) htu_pos.le
    set slope : ℝ := y₀ - k * a
    set intercept : ℝ := c₀ + k * t
    have hminor_k : ∀ x : ℝ, ((slope * x + intercept : ℝ) : EReal) ≤ g x := fun x ↦ by
      by_cases hx : g x = ⊤
      · rw [hx]; exact le_top
      · have hax : t < a * x := hepi x (g x).toReal (EReal.le_coe_toReal hx)
        rw [← EReal.coe_toReal hx (hbot x), EReal.coe_le_coe_iff]
        dsimp only [slope, intercept]
        nlinarith [hminor0 x hx]
    have hbiconj_ge := TauCeti.coe_add_le_fenchelConjugate_flip_fenchelConjugate (innerₗ ℝ)
      (f := g) (y := slope) (c := intercept) (fun x ↦ by
        rw [innerₗ_apply_apply, real_inner_eq_re_inner, RCLike.inner_apply,
          RCLike.conj_to_real, RCLike.re_to_real]
        exact hminor_k x) u
    have hflip : (innerₗ ℝ).flip = innerₗ ℝ := by ext; simp [innerₗ_apply_apply]
    rw [hflip, hbiconj_eq, innerₗ_apply_apply, real_inner_eq_re_inner, RCLike.inner_apply,
      RCLike.conj_to_real, RCLike.re_to_real, EReal.coe_le_coe_iff] at hbiconj_ge
    have hku : k * (t - a * u) = |rStar - (y₀ * u + c₀)| + 1 := div_mul_cancel₀ _ htu_pos.ne'
    dsimp only [slope, intercept] at hbiconj_ge
    linarith [le_abs_self (rStar - (y₀ * u + c₀))]
  · set slope : ℝ := -a / b
    set intercept : ℝ := t / b
    have hminor : ∀ x : ℝ, ((slope * x + intercept : ℝ) : EReal) ≤ g x := fun x ↦ by
      by_cases hx : g x = ⊤
      · rw [hx]; exact le_top
      · have hineq := hepi x (g x).toReal (EReal.le_coe_toReal hx)
        rw [← EReal.coe_toReal hx (hbot x), EReal.coe_le_coe_iff]
        dsimp only [slope, intercept]
        rw [div_mul_eq_mul_div, ← add_div, div_le_iff₀ hb_pos]
        linarith
    have hbiconj_ge := TauCeti.coe_add_le_fenchelConjugate_flip_fenchelConjugate (innerₗ ℝ)
      (f := g) (y := slope) (c := intercept) (fun x ↦ by
        rw [innerₗ_apply_apply, real_inner_eq_re_inner, RCLike.inner_apply,
          RCLike.conj_to_real, RCLike.re_to_real]
        exact hminor x) u
    have hflip : (innerₗ ℝ).flip = innerₗ ℝ := by ext; simp [innerₗ_apply_apply]
    rw [hflip, hbiconj_eq, innerₗ_apply_apply, real_inner_eq_re_inner, RCLike.inner_apply,
      RCLike.conj_to_real, RCLike.re_to_real, EReal.coe_le_coe_iff] at hbiconj_ge
    have hstrict : rStar < slope * u + intercept := by
      dsimp only [slope, intercept]
      rw [div_mul_eq_mul_div, ← add_div, lt_div_iff₀ hb_pos]
      linarith
    linarith

/-- Exact coordinate minimization step along coordinate $i$ (Algorithm 1, line 4):
$\alpha' = \alpha + \Delta e_i$ minimizes $\mathcal{O}_A(\alpha + \Delta' e_i)$
over $\Delta' \in \mathbb{R}$. -/
def IsExactCoordStep [DecidableEq ι] (P : PrimalDualSetup ι H) (α α' : ι → ℝ) (i : ι) : Prop :=
  ∃ Δ : ℝ, α' = coordUpdate α i Δ ∧
    ∀ Δ' : ℝ, primalObj P α' ≤ primalObj P (coordUpdate α i Δ')

theorem isExactCoordStep_iff [DecidableEq ι] (P : PrimalDualSetup ι H) (α α' : ι → ℝ) (i : ι) :
    IsExactCoordStep P α α' i ↔
      ∃ Δ : ℝ, α' = coordUpdate α i Δ ∧
        ∀ Δ' : ℝ, primalObj P α' ≤ primalObj P (coordUpdate α i Δ') := Iff.rfl

/-- **One-coordinate descent bound (Appendix A, eq. `(24)`, `adaptive-CD-aistats.tex:1392-1397`)**:
if `primalObj P α ≠ ⊤`, `IsExactCoordStep P α α' i`, and $s \in [0, 1]$, then `primalObj P α' ≠ ⊤`
and $\mathcal{O}_A(\alpha) - \mathcal{O}_A(\alpha') \ge s \bigl[ G_i(\alpha) +
\frac{\mu_i}{2}(1 - s)\kappa_i(\alpha)^2 - \frac{s}{2\beta}\|a_i\|^2 \kappa_i(\alpha)^2 \bigr]$. -/
theorem oneCoord_descent_bound [DecidableEq ι] (P : PrimalDualSetup ι H)
    (α α' : ι → ℝ) (i : ι) (hα_obj : primalObj P α ≠ ⊤)
    (hstep : IsExactCoordStep P α α' i) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    primalObj P α' ≠ ⊤ ∧
      (primalObj P α).toReal - (primalObj P α').toReal ≥
        s * ((coordDualityGap P α i).toReal +
          (P.μ i / 2) * (1 - s) * (dualResidual P α i) ^ 2 -
          (s / (2 * P.β)) * ‖P.a i‖ ^ 2 * (dualResidual P α i) ^ 2) := by
  have hα : ∀ j, P.g j (α j) ≠ ⊤ := fun j hj_top ↦ hα_obj <| by
    rw [primalObj_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), hj_top,
      EReal.top_add_of_ne_bot (sum_ereal_ne_bot _ fun k _ ↦ hg_ne_bot P k (α k)),
      EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
  obtain ⟨Δ, rfl, hΔ_min⟩ := (isExactCoordStep_iff P α α' i).mp hstep
  have hmin0 : primalObj P (coordUpdate α i Δ) ≤ primalObj P α := by
    have h0 : coordUpdate α i 0 = α := by
      ext j
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    simpa [h0] using hΔ_min 0
  have hobj'_top : primalObj P (coordUpdate α i Δ) ≠ ⊤ := ne_top_of_le_ne_top hα_obj hmin0
  refine ⟨hobj'_top, ?_⟩
  rw [ge_iff_le]
  obtain ⟨-, -, u, hu_mem, hu_eq⟩ := exists_dualResidual_attained P α i
  have hu_sub : u ∈ TauCeti.subdifferential (innerₗ ℝ)
      (TauCeti.fenchelConjugate (innerₗ ℝ) (P.g i)) (-⟪P.a i, dualMap P α⟫_ℝ) := by
    rwa [mem_dualResidualSet_iff] at hu_mem
  set y_i : ℝ := -⟪P.a i, dualMap P α⟫_ℝ
  set rStar : ℝ := u * y_i - (TauCeti.fenchelConjugate (innerₗ ℝ) (P.g i) y_i).toReal
  have hcl := mem_closure_epigraph_of_mem_subdifferential_fenchelConjugate
    (P.hg_proper i) ((P.hg_sconv i).convex_epigraph (P.hμ i)) hu_sub
  have hgap_real := toReal_coordDualityGap P α i (hα i)
  have hobj_real : (primalObj P α).toReal =
      P.f (dataVec P α) + ∑ j, (P.g j (α j)).toReal := by
    rw [primalObj_apply, EReal.toReal_add (EReal.coe_ne_top _) (EReal.coe_ne_bot _)
      (sum_ereal_ne_top Finset.univ fun j _ ↦ hα j)
      (sum_ereal_ne_bot Finset.univ fun j _ ↦ hg_ne_bot P j (α j)),
      EReal.toReal_coe,
      toReal_sum_ereal Finset.univ (fun j _ ↦ hg_ne_bot P j (α j)) (fun j _ ↦ hα j)]
  have hfor_epi : ∀ x r : ℝ, P.g i x ≤ (r : EReal) →
      s * ((P.g i (α i)).toReal - r + (α i - x) * ⟪P.a i, dualMap P α⟫_ℝ +
        (P.μ i / 2) * (1 - s) * (x - α i) ^ 2 -
        (s / (2 * P.β)) * ‖P.a i‖ ^ 2 * (x - α i) ^ 2) ≤
      (primalObj P α).toReal - (primalObj P (coordUpdate α i Δ)).toReal := by
    intro x r hxr
    have hx_top : P.g i x ≠ ⊤ := fun ht ↦ by
      rw [ht] at hxr; exact EReal.coe_ne_top r (top_le_iff.mp hxr)
    have hxr_real : (P.g i x).toReal ≤ r := by
      rw [← EReal.coe_toReal hx_top (hg_ne_bot P i x), EReal.coe_le_coe_iff] at hxr
      exact hxr
    set α_x : ι → ℝ := coordUpdate α i (s * (x - α i))
    have hcomb_eq : (1 - s) • α i + s • x = α_x i := by
      simp only [α_x, coordUpdate_self, smul_eq_mul]
      ring
    have hsconv := ((VariationalAnalysis.isStronglyConvexWith_iff_forall_comb
      (hg_ne_bot P i)).mp (P.hg_sconv i)) (hα i) hx_top
      (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
    rw [hcomb_eq] at hsconv
    have hg_x_top : P.g i (α_x i) ≠ ⊤ := fun htop ↦ by
      rw [htop, EReal.top_add_coe] at hsconv
      exact EReal.coe_ne_top _ (top_le_iff.mp hsconv)
    rw [← EReal.coe_toReal hg_x_top (hg_ne_bot P i (α_x i)),
      ← EReal.coe_add, EReal.coe_le_coe_iff, Real.norm_eq_abs, sq_abs] at hsconv
    have hα_x_top : ∀ j, P.g j (α_x j) ≠ ⊤ := fun j ↦ by
      by_cases hji : j = i
      · subst hji; exact hg_x_top
      · simp only [α_x, coordUpdate_of_ne α hji]; exact hα j
    have hobj_x_top : primalObj P α_x ≠ ⊤ := by
      rw [primalObj_apply]
      exact EReal.add_ne_top (EReal.coe_ne_top _)
        (sum_ereal_ne_top Finset.univ fun j _ ↦ hα_x_top j)
    have hmin_real : (primalObj P (coordUpdate α i Δ)).toReal ≤ (primalObj P α_x).toReal :=
      EReal.toReal_le_toReal (hΔ_min (s * (x - α i))) (primalObj_ne_bot P _) hobj_x_top
    have hobj_x_real : (primalObj P α_x).toReal =
        P.f (dataVec P α_x) + ∑ j, (P.g j (α_x j)).toReal := by
      rw [primalObj_apply, EReal.toReal_add (EReal.coe_ne_top _) (EReal.coe_ne_bot _)
        (sum_ereal_ne_top Finset.univ fun j _ ↦ hα_x_top j)
        (sum_ereal_ne_bot Finset.univ fun j _ ↦ hg_ne_bot P j (α_x j)),
        EReal.toReal_coe,
        toReal_sum_ereal Finset.univ (fun j _ ↦ hg_ne_bot P j (α_x j)) (fun j _ ↦ hα_x_top j)]
    have hsum_diff : (∑ j, (P.g j (α j)).toReal) - (∑ j, (P.g j (α_x j)).toReal) =
        (P.g i (α i)).toReal - (P.g i (α_x i)).toReal := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have herase : ∑ j ∈ Finset.univ.erase i, (P.g j (α_x j)).toReal =
          ∑ j ∈ Finset.univ.erase i, (P.g j (α j)).toReal := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp only [α_x, coordUpdate_of_ne α (Finset.ne_of_mem_erase hj)]
      rw [herase]
      ring
    have hf_lip := P.hf_smooth.apply_le_add_inner_add_div_norm_sq (dataVec P α) (dataVec P α_x)
    have hcomm : ⟪dualMap P α, P.a i⟫_ℝ = ⟪P.a i, dualMap P α⟫_ℝ := real_inner_comm _ _
    rw [dataVec_coordUpdate, add_sub_cancel_left, ← dualMap_apply, inner_smul_right,
      hcomm, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← dataVec_coordUpdate,
      mul_pow] at hf_lip
    have hβ_ne : P.β ≠ 0 := P.hβ.ne'
    have h1 : (P.g i (α_x i)).toReal ≤
        (1 - s) * (P.g i (α i)).toReal + s * r -
          (1 - s) * s * (P.μ i / 2) * (x - α i) ^ 2 := by
      have hs_xr : s * (P.g i x).toReal ≤ s * r := mul_le_mul_of_nonneg_left hxr_real hs.1
      have hsq_symm : (α i - x) ^ 2 = (x - α i) ^ 2 := by ring
      rw [hsq_symm] at hsconv
      linarith
    have h2 : 1 / P.β / 2 * (s ^ 2 * (x - α i) ^ 2 * ‖P.a i‖ ^ 2) =
        s * ((s / (2 * P.β)) * ‖P.a i‖ ^ 2 * (x - α i) ^ 2) := by
      field_simp [hβ_ne]
    have h3 :
        s * ((P.g i (α i)).toReal - r + (α i - x) * ⟪P.a i, dualMap P α⟫_ℝ +
          (P.μ i / 2) * (1 - s) * (x - α i) ^ 2 -
          (s / (2 * P.β)) * ‖P.a i‖ ^ 2 * (x - α i) ^ 2) =
        (P.g i (α i)).toReal - ((1 - s) * (P.g i (α i)).toReal + s * r -
          (1 - s) * s * (P.μ i / 2) * (x - α i) ^ 2) -
        s * (x - α i) * ⟪P.a i, dualMap P α⟫_ℝ -
        s * ((s / (2 * P.β)) * ‖P.a i‖ ^ 2 * (x - α i) ^ 2) := by
      ring
    linarith [hobj_real, hobj_x_real, hsum_diff, hmin_real, hf_lip, h1, h2, h3]
  let Φ : ℝ × ℝ → ℝ := fun p ↦
    s * ((P.g i (α i)).toReal - p.2 + (α i - p.1) * ⟪P.a i, dualMap P α⟫_ℝ +
      (P.μ i / 2) * (1 - s) * (p.1 - α i) ^ 2 -
      (s / (2 * P.β)) * ‖P.a i‖ ^ 2 * (p.1 - α i) ^ 2)
  have hΦ_cont : Continuous Φ := by fun_prop
  have hclosed_le : IsClosed {p : ℝ × ℝ |
      Φ p ≤ (primalObj P α).toReal - (primalObj P (coordUpdate α i Δ)).toReal} :=
    isClosed_le hΦ_cont continuous_const
  have hmem_le : (u, rStar) ∈ {p : ℝ × ℝ |
      Φ p ≤ (primalObj P α).toReal - (primalObj P (coordUpdate α i Δ)).toReal} :=
    closure_minimal (fun p hp ↦ hfor_epi p.1 p.2 hp) hclosed_le hcl
  simp only [Set.mem_ofPred_eq, Φ, rStar, y_i] at hmem_le
  have hκ_sq : (u - α i) ^ 2 = (dualResidual P α i) ^ 2 := by
    rw [← hu_eq, sq_abs]
  rw [hκ_sq] at hmem_le
  rw [hgap_real]
  linarith

/-- **Key Descent Lemma 3.1 (eq. `(5)`, `adaptive-CD-aistats.tex:419-430`)**: for any sampling
distribution $p$ and any $s_i \in [0, 1]$, one step of exact coordinate descent satisfies
$\mathbb{E}[\mathcal{O}_A(\alpha^{(t+1)}) \mid \alpha^{(t)}] \le \mathcal{O}_A(\alpha^{(t)}) -
\sum_i s_i p_i G_i(\alpha^{(t)}) - \sum_i p_i \bigl(\frac{\mu_i(s_i - s_i^2)}{2} -
\frac{s_i^2 \|a_i\|^2}{2\beta}\bigr) \kappa_i(\alpha^{(t)})^2$. -/
theorem key_descent_lemma [DecidableEq ι] (P : PrimalDualSetup ι H) (α : ι → ℝ)
    (hα : ∀ i, P.g i (α i) ≠ ⊤) (p : ι → ℝ) (hp : IsProbVec p)
    (αNext : ι → ι → ℝ) (hstep : ∀ i, IsExactCoordStep P α (αNext i) i)
    (s : ι → ℝ) (hs : ∀ i, s i ∈ Set.Icc (0 : ℝ) 1) :
    oneStepExpectation p αNext (fun x ↦ (primalObj P x).toReal) ≤
      (primalObj P α).toReal -
        ∑ i, s i * p i * (coordDualityGap P α i).toReal -
        ∑ i, p i * ((P.μ i * (s i - s i ^ 2)) / 2 - (s i ^ 2 * ‖P.a i‖ ^ 2) / (2 * P.β)) *
          (dualResidual P α i) ^ 2 := by
  have hα_obj : primalObj P α ≠ ⊤ := by
    rw [primalObj_apply]
    exact EReal.add_ne_top (EReal.coe_ne_top _) (sum_ereal_ne_top Finset.univ fun j _ ↦ hα j)
  obtain ⟨hp_nonneg, hp_sum⟩ := (isProbVec_iff p).mp hp
  have hcoord : ∀ i : ι,
      p i * (s i * ((coordDualityGap P α i).toReal +
        (P.μ i / 2) * (1 - s i) * (dualResidual P α i) ^ 2 -
        (s i / (2 * P.β)) * ‖P.a i‖ ^ 2 * (dualResidual P α i) ^ 2)) ≤
      p i * ((primalObj P α).toReal - (primalObj P (αNext i)).toReal) := fun i ↦
    mul_le_mul_of_nonneg_left
      (oneCoord_descent_bound P α (αNext i) i hα_obj (hstep i) (hs i)).2 (hp_nonneg i)
  have hsum :
      ∑ i ∈ Finset.univ, p i * (s i * ((coordDualityGap P α i).toReal +
        (P.μ i / 2) * (1 - s i) * (dualResidual P α i) ^ 2 -
        (s i / (2 * P.β)) * ‖P.a i‖ ^ 2 * (dualResidual P α i) ^ 2)) ≤
      ∑ i ∈ Finset.univ, p i * ((primalObj P α).toReal - (primalObj P (αNext i)).toReal) :=
    Finset.sum_le_sum fun i _ ↦ hcoord i
  have hlhs : ∑ i, p i * (s i * ((coordDualityGap P α i).toReal +
      (P.μ i / 2) * (1 - s i) * (dualResidual P α i) ^ 2 -
      (s i / (2 * P.β)) * ‖P.a i‖ ^ 2 * (dualResidual P α i) ^ 2)) =
      (∑ i, s i * p i * (coordDualityGap P α i).toReal) +
      ∑ i, p i * ((P.μ i * (s i - s i ^ 2)) / 2 - (s i ^ 2 * ‖P.a i‖ ^ 2) / (2 * P.β)) *
        (dualResidual P α i) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hrhs : ∑ i, p i * ((primalObj P α).toReal - (primalObj P (αNext i)).toReal) =
      (primalObj P α).toReal - oneStepExpectation p αNext (fun x ↦ (primalObj P x).toReal) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul, oneStepExpectation_apply]
  linarith

/-- **Remark 3.2 (eq. `(6)`, `adaptive-CD-aistats.tex:433-444`)**: for closed (lower
semicontinuous) convex regularizers `P.g i`, when $p$ is coherent with $\kappa(\alpha)$ and
$0 < \theta \le \min_{i \in I_t} p_i$,
setting $s_i = \theta / p_i$ on $I_t$ and $0$ otherwise yields
$\mathbb{E}[\mathcal{O}_A(\alpha^{(t+1)}) \mid \alpha^{(t)}] \le \mathcal{O}_A(\alpha^{(t)})
- \theta G(\alpha^{(t)}) + \frac{\theta^2 n^2}{2} F^{(t)}$, and
$F^{(t)} = F^{(t)}_{\mathrm{gen}}$ whenever $\mu_i = 0$ for all $i$. -/
theorem coherent_descent_remark [DecidableEq ι] (P : PrimalDualSetup ι H)
    (hg_lsc : ∀ i, LowerSemicontinuous (P.g i)) (α : ι → ℝ)
    (hα : ∀ i, P.g i (α i) ≠ ⊤) (p : ι → ℝ) (hcoh : IsCoherent P α p)
    (αNext : ι → ι → ℝ) (hstep : ∀ i, IsExactCoordStep P α (αNext i) i)
    {θ : ℝ} (hθ_pos : 0 < θ) (hθ_le : ∀ i ∈ supportSet P α, θ ≤ p i) :
    oneStepExpectation p αNext (fun x ↦ (primalObj P x).toReal) ≤
      (primalObj P α).toReal - θ * (primalDualityGap P α).toReal +
        (θ ^ 2 * (Fintype.card ι : ℝ) ^ 2 / 2) * fCoeff P α p θ ∧
      ((∀ i, P.μ i = 0) → fCoeff P α p θ = fGenconv P α p) := by
  obtain ⟨hp_prob, hcoh_pos⟩ := (isCoherent_iff P α p).mp hcoh
  let s : ι → ℝ := fun i ↦ if i ∈ supportSet P α then θ / p i else 0
  have hs : ∀ i, s i ∈ Set.Icc (0 : ℝ) 1 := by
    intro i
    dsimp only [s]
    split_ifs with hi
    · rw [mem_supportSet_iff] at hi
      have hpi_pos : 0 < p i := hcoh_pos i hi
      refine ⟨div_nonneg hθ_pos.le hpi_pos.le, ?_⟩
      rw [div_le_one hpi_pos]
      exact hθ_le i ((mem_supportSet_iff P α i).mpr hi)
    · exact ⟨le_rfl, zero_le_one⟩
  have hkey := key_descent_lemma P α hα p hp_prob αNext hstep s hs
  have hgap_i_zero : ∀ i ∉ supportSet P α, coordDualityGap P α i = 0 := by
    intro i hi
    rw [mem_supportSet_iff, not_ne_iff] at hi
    have hmem : α i ∈ dualResidualSet P α i :=
      (dualResidual_eq_zero_iff P α i).mp hi
    rw [mem_dualResidualSet_iff] at hmem
    have hbi := TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
      ((P.hg_sconv i).convex_epigraph (P.hμ i)) (hg_lsc i) (hg_ne_bot P i)
    have hflip : (innerₗ ℝ).flip = innerₗ ℝ := by ext; simp [innerₗ_apply_apply]
    have hinv : (-⟪P.a i, dualMap P α⟫_ℝ) ∈ TauCeti.subdifferential (innerₗ ℝ) (P.g i) (α i) := by
      have hrec := TauCeti.mem_subdifferential_fenchelConjugate_iff (innerₗ ℝ)
        (f := P.g i) (x := α i) (y := -⟪P.a i, dualMap P α⟫_ℝ)
        (by rw [hflip]; exact congrFun hbi (α i))
      rw [hflip] at hrec
      exact hrec.mp hmem
    rw [coordDualityGap_apply]
    exact (VariationalAnalysis.fenchelYoungGap_eq_zero_iff_mem_subdifferential
      (innerₗ ℝ) (P.g i) (α i) (-⟪P.a i, dualMap P α⟫_ℝ)).mpr hinv
  have hgap_sum : ∑ i, s i * p i * (coordDualityGap P α i).toReal =
      θ * (primalDualityGap P α).toReal := by
    have hterm : ∀ i : ι, s i * p i * (coordDualityGap P α i).toReal =
        θ * (coordDualityGap P α i).toReal := by
      intro i
      dsimp only [s]
      split_ifs with hi
      · rw [mem_supportSet_iff] at hi
        have hpi_ne : p i ≠ 0 := (hcoh_pos i hi).ne'
        rw [div_mul_cancel₀ θ hpi_ne]
      · rw [hgap_i_zero i hi]
        simp
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    rw [primalDualityGap_eq_sum_coordDualityGap]
    refine (toReal_sum_ereal Finset.univ (fun i _ ↦ ?_) (fun i _ ↦ ?_)).symm
    · rw [coordDualityGap_apply]
      exact VariationalAnalysis.fenchelYoungGap_ne_bot (innerₗ ℝ)
        (hg_isProperPotential P i) _ _
    · exact coordDualityGap_ne_top P α i (hα i)
  have hres_sum :
      ∑ i, p i * ((P.μ i * (s i - s i ^ 2)) / 2 - (s i ^ 2 * ‖P.a i‖ ^ 2) / (2 * P.β)) *
        (dualResidual P α i) ^ 2 =
      -((θ ^ 2 * (Fintype.card ι : ℝ) ^ 2 / 2) * fCoeff P α p θ) := by
    by_cases hsupp_empty : supportSet P α = ∅
    · rw [F_coeff_def, hsupp_empty, Finset.sum_empty, mul_zero, mul_zero, neg_zero]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi : i ∉ supportSet P α := by simp [hsupp_empty]
      rw [mem_supportSet_iff, not_ne_iff] at hi
      simp [hi]
    · obtain ⟨i₀, _⟩ := Finset.nonempty_iff_ne_empty.mpr hsupp_empty
      have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) :=
        Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i₀⟩)
      have hsub :
          ∑ i ∈ Finset.univ,
            p i * ((P.μ i * (s i - s i ^ 2)) / 2 - (s i ^ 2 * ‖P.a i‖ ^ 2) / (2 * P.β)) *
              (dualResidual P α i) ^ 2 =
          ∑ i ∈ supportSet P α,
            p i * ((P.μ i * (s i - s i ^ 2)) / 2 - (s i ^ 2 * ‖P.a i‖ ^ 2) / (2 * P.β)) *
              (dualResidual P α i) ^ 2 := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
        rw [mem_supportSet_iff, not_ne_iff] at hi
        simp [hi]
      rw [hsub, F_coeff_def, ← mul_assoc, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' : dualResidual P α i ≠ 0 := (mem_supportSet_iff P α i).mp hi
      have hpi_ne : p i ≠ 0 := (hcoh_pos i hi').ne'
      have hβ_ne : P.β ≠ 0 := P.hβ.ne'
      have hθ_ne : θ ≠ 0 := hθ_pos.ne'
      have hcard_ne : (Fintype.card ι : ℝ) ≠ 0 := hcard_pos.ne'
      simp only [s, hi, ↓reduceIte]
      field_simp [hpi_ne, hβ_ne, hθ_ne, hcard_ne]
      ring
  refine ⟨?_, ?_⟩
  · linarith
  · intro hμ0
    rw [F_coeff_def, F_genconv_def]
    by_cases hsupp_empty : supportSet P α = ∅
    · simp [hsupp_empty]
    · obtain ⟨i₀, _⟩ := Finset.nonempty_iff_ne_empty.mpr hsupp_empty
      have hcard_ne : (Fintype.card ι : ℝ) ≠ 0 :=
        (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i₀⟩)).ne'
      have hβ_ne : P.β ≠ 0 := P.hβ.ne'
      have hθ_ne : θ ≠ 0 := hθ_pos.ne'
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' : dualResidual P α i ≠ 0 := (mem_supportSet_iff P α i).mp hi
      have hpi_ne : p i ≠ 0 := (hcoh_pos i hi').ne'
      simp only [hμ0 i]
      field_simp [hcard_ne, hβ_ne, hθ_ne, hpi_ne]
      ring

end KeyDescentLemma

end Papers.arxiv_1703_02518
