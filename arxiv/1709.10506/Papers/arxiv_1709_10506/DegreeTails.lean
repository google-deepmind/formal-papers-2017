module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel R. Figueiredo, Giulio Iacobelli,
   Roberto I. Oliveira, Bruce Reed, Rodrigo Ribeiro, "Building your path to escape from home",
   arXiv:1709.10506, https://arxiv.org/abs/1709.10506. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1709_10506.BackboneCoupling
public import Papers.arxiv_1709_10506.PositiveDrift
public import Papers.arxiv_1709_10506.QuantitativeEscapability
public import Papers.arxiv_1709_10506.TreeProjection

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_1709_10506.ModelLocalization

/-!
# Return-Time Tails, Degree Tails, and Finite-Tree Quantitative Escapability

Formalizes (under standard Lean axioms) Section 5.2 and the finite-tree corollaries of Lemma 6.3
in Figueiredo, Iacobelli, Oliveira, Reed, and Ribeiro (`arXiv:1709.10506`):

- Visit counts `visitCount` (`v(y)`) and truncated visit counts `visitCountUpTo` (`v_n(y)`),
  together with **Lemma 5.2 (`\label{lemma:returntime}`, `positivedrift.tex:148-162`)** in both
  uniform-in-`p ∈ [p₀, 1]` and fixed-`p` forms (`exists_visitCount_tail_and_return_le_uniform`,
  `exists_visitCount_tail_and_return_le`, `exists_visitCount_ge_le_uniform`,
  `exists_visitCount_pos_le_uniform`, `exists_etaHit_lt_top_le_uniform`, and the semi-infinite
  ray `Q*` hit bound `exists_rayBGRWState_visit_even_le_uniform`).
- **Lemma 5.3 (`\label{lem:degreetail}`, `positivedrift.tex:164-180`)** on both `BGRWState`
  (`exists_sum_degAtPos_ge_le_uniform`, `exists_sum_degAtPos_ge_le`) and `RootedTreeClass`
  (`exists_sum_rootDeg_ge_le_uniform`, `exists_sum_rootDeg_ge_le`).
- **Finite-tree corollaries of Lemma 6.3 (`finiteinfinite.tex:158`)**: `p`-escapability of every
  finite rooted tree (`isPEscapable_dirac_of_isFiniteTree`, `isPEscapable_of_isFiniteBGRW`),
  `p`-escapability for probability measures supported a.s. on finite trees
  (`isPEscapable_of_ae_isFiniteTree`), and explicit quantitative `tauPathMin` bounds for finite
  trees (`integral_tauPathMin_le_of_isFiniteBGRW`,
  `treeBGRWLaw_real_forall_integral_tauPathMin_le_ge_of_isFiniteBGRW`).

## Source correspondence

- `positivedrift.tex` (`arXiv:1709.10506`, §5.2, lines 145–180):
  Lemma 5.2 (`\label{lemma:returntime}`) and Lemma 5.3 (`\label{lem:degreetail}`).
- `finiteinfinite.tex` (`arXiv:1709.10506`, §6.4, line 158):
  finite-tree corollaries of Lemma 6.3 (`\label{lem:quantitative}`).
-/

public section

namespace Papers.arxiv_1709_10506

open Filter MeasureTheory ProbabilityTheory Set SimpleGraph TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 1. Visit Counts and Truncated Visit Counts (`v(y)`, `v_n(y)`) -/

section VisitCounts

/-- Number of time steps `t ≤ n` at which the BGRW walker is at vertex `y : ℕ`. -/
noncomputable def visitCountUpTo (y n : ℕ) (ω : ℕ → BGRWState) : ℕ :=
  ((Finset.range (n + 1)).filter fun t ↦ (ω t).posNat = y).card

theorem visitCountUpTo_def (y n : ℕ) (ω : ℕ → BGRWState) :
    visitCountUpTo y n ω = ((Finset.range (n + 1)).filter fun t ↦ (ω t).posNat = y).card := by rfl

/-- Total number of visits `v(y) = |{t ≥ 0 : X_t = y}|` to vertex `y : ℕ` in `ℕ∞`. -/
noncomputable def visitCount (y : ℕ) (ω : ℕ → BGRWState) : ℕ∞ :=
  {t : ℕ | (ω t).posNat = y}.encard

theorem visitCount_def (y : ℕ) (ω : ℕ → BGRWState) :
    visitCount y ω = {t : ℕ | (ω t).posNat = y}.encard := by rfl

theorem visitCountUpTo_zero (y : ℕ) (ω : ℕ → BGRWState) :
    visitCountUpTo y 0 ω = if (ω 0).posNat = y then 1 else 0 := by
  classical
  rw [visitCountUpTo_def, Finset.range_one, Finset.filter_singleton]
  split_ifs <;> simp

theorem visitCountUpTo_succ (y n : ℕ) (ω : ℕ → BGRWState) :
    visitCountUpTo y (n + 1) ω =
      visitCountUpTo y n ω + if (ω (n + 1)).posNat = y then 1 else 0 := by
  classical
  rw [visitCountUpTo_def, visitCountUpTo_def, Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

theorem visitCountUpTo_mono (y : ℕ) (ω : ℕ → BGRWState) {m n : ℕ} (hmn : m ≤ n) :
    visitCountUpTo y m ω ≤ visitCountUpTo y n ω := by
  classical
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (by omega)))

theorem visitCountUpTo_le_add_one (y n : ℕ) (ω : ℕ → BGRWState) :
    visitCountUpTo y n ω ≤ n + 1 := by
  classical
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range (n + 1))

theorem visitCountUpTo_le_coe_visitCount (y n : ℕ) (ω : ℕ → BGRWState) :
    (visitCountUpTo y n ω : ℕ∞) ≤ visitCount y ω := by
  classical
  let F := (Finset.range (n + 1)).filter fun t ↦ (ω t).posNat = y
  have hsub : (F : Set ℕ) ⊆ {t : ℕ | (ω t).posNat = y} := fun t ht ↦ (Finset.mem_filter.mp ht).2
  rw [visitCount_def, visitCountUpTo_def, ← Set.encard_coe_eq_coe_finsetCard]
  exact Set.encard_mono hsub

@[simp, grind =] theorem visitCount_pos_iff {y : ℕ} {ω : ℕ → BGRWState} :
    0 < visitCount y ω ↔ ∃ t : ℕ, (ω t).posNat = y := by
  rw [visitCount_def, Set.encard_pos]; rfl

theorem le_visitCount_iff_exists_visitCountUpTo {y k : ℕ} {ω : ℕ → BGRWState} :
    (k : ℕ∞) ≤ visitCount y ω ↔ ∃ n : ℕ, k ≤ visitCountUpTo y n ω := by
  classical
  refine ⟨fun hk ↦ ?_, fun ⟨n, hn⟩ ↦ (Nat.cast_le.mpr hn).trans
    (visitCountUpTo_le_coe_visitCount y n ω)⟩
  let S : Set ℕ := {t : ℕ | (ω t).posNat = y}
  obtain ⟨F, hFsub, hFcard⟩ : ∃ F : Finset ℕ, (F : Set ℕ) ⊆ S ∧ F.card = k := by
    by_cases hfin : S.Finite
    · have hk' : k ≤ hfin.toFinset.card := by
        simpa [visitCount_def, S, Set.Finite.encard_eq_coe_toFinset_card hfin] using hk
      obtain ⟨F, hFs, hFc⟩ := Finset.exists_subset_card_eq hk'
      exact ⟨F, fun x hx ↦ hfin.mem_toFinset.mp (hFs hx), hFc⟩
    · exact (Set.not_finite.mp hfin).exists_subset_card_eq k
  refine ⟨F.sup id, hFcard ▸ Finset.card_le_card fun t ht ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) ht)), hFsub ht⟩⟩

@[fun_prop] theorem measurable_visitCountUpTo (y n : ℕ) : Measurable (visitCountUpTo y n) := by
  have heq : visitCountUpTo y n = fun ω : ℕ → BGRWState ↦
      ∑ t ∈ Finset.range (n + 1), @ite ℕ ((ω t).posNat = y) (Classical.dec _) 1 0 := by
    funext ω; rw [visitCountUpTo_def, Finset.card_filter]; congr 1; funext t
    by_cases h : (ω t).posNat = y <;> simp [h]
  rw [heq]
  exact Finset.measurable_sum _ fun t _ ↦ Measurable.ite
    ((measurable_posNat.comp (measurable_pi_apply t)) (measurableSet_singleton y))
    measurable_const measurable_const

theorem measurableSet_le_visitCount (y k : ℕ) :
    MeasurableSet {ω : ℕ → BGRWState | (k : ℕ∞) ≤ visitCount y ω} := by
  rw [show {ω : ℕ → BGRWState | (k : ℕ∞) ≤ visitCount y ω} =
      ⋃ n : ℕ, visitCountUpTo y n ⁻¹' {m : ℕ | k ≤ m} by
    ext ω; simp [le_visitCount_iff_exists_visitCountUpTo]]
  exact MeasurableSet.iUnion fun n ↦ (measurable_visitCountUpTo y n) .of_discrete

@[fun_prop] theorem measurable_visitCount (y : ℕ) : Measurable (visitCount y) := by
  refine measurable_to_countable' fun a ↦ ?_
  cases a with
  | top =>
    rw [show visitCount y ⁻¹' ({⊤} : Set ℕ∞) = ⋂ k : ℕ, {ω | (k : ℕ∞) ≤ visitCount y ω} by
      ext ω; simp only [mem_preimage, mem_singleton_iff, mem_iInter, mem_ofPred_eq]
      refine ⟨fun h _ ↦ h ▸ le_top, fun h ↦ ?_⟩
      cases hc : visitCount y ω with
      | top => rfl
      | coe m => exact absurd (hc ▸ h (m + 1)) (by simp only [Nat.cast_le]; omega)]
    exact MeasurableSet.iInter (measurableSet_le_visitCount y)
  | coe k =>
    rw [show visitCount y ⁻¹' ({(k : ℕ∞)} : Set ℕ∞) =
        {ω | (k : ℕ∞) ≤ visitCount y ω} \ {ω | ((k + 1 : ℕ) : ℕ∞) ≤ visitCount y ω} by
      ext ω; simp only [mem_preimage, mem_singleton_iff, Set.mem_sdiff, mem_ofPred_eq]
      cases visitCount y ω with
      | top =>
        exact ⟨fun h ↦ absurd h (ENat.natCast_ne_top k).symm, fun ⟨_, h⟩ ↦ absurd h (by simp)⟩
      | coe m => simp only [ENat.natCast_inj, Nat.cast_le]; omega]
    exact (measurableSet_le_visitCount y k).diff (measurableSet_le_visitCount y (k + 1))

theorem visitCountUpTo_le_visitCount_shift {y t₀ n : ℕ}
    {ω : ℕ → BGRWState} (hnone : ∀ r < t₀, (ω r).posNat ≠ y) :
    (visitCountUpTo y n ω : ℕ∞) ≤ visitCount y (fun k ↦ ω (t₀ + k)) := by
  classical
  let F := (Finset.range (n + 1)).filter fun t ↦ (ω t).posNat = y
  have hsub : ((F.image (· - t₀) : Finset ℕ) : Set ℕ) ⊆
      {k : ℕ | (ω (t₀ + k)).posNat = y} := by
    intro k hk; rw [Finset.mem_coe, Finset.mem_image] at hk
    obtain ⟨t, ht, rfl⟩ := hk
    have hty := (Finset.mem_filter.mp ht).2
    have hge : t₀ ≤ t := not_lt.mp fun hlt ↦ hnone t hlt hty
    simpa [Nat.add_sub_of_le hge] using hty
  have hinj : Set.InjOn (· - t₀) (F : Set ℕ) := fun a ha b hb hab ↦ by
    have ha' : t₀ ≤ a := not_lt.mp fun hlt ↦ hnone a hlt (Finset.mem_filter.mp ha).2
    have hb' : t₀ ≤ b := not_lt.mp fun hlt ↦ hnone b hlt (Finset.mem_filter.mp hb).2
    dsimp only at hab; omega
  rw [visitCountUpTo_def, ← Finset.card_image_of_injOn hinj, ← Set.encard_coe_eq_coe_finsetCard,
    visitCount_def]
  exact Set.encard_mono hsub

end VisitCounts

/-! ### 2. Lemma 5.2: exponential return and visit tails (`\label{lemma:returntime}`) -/

section Lemma52

private lemma exists_sqrt2_mgf_bound (p₀ : ℝ) (hp₀ : 0 < p₀) (hp₁ : p₀ ≤ 1) :
    ∃ r : ℕ, 1 ≤ r ∧ ∀ {p : ℝ}, p₀ ≤ p → p ≤ 1 → ∀ (s₀ : BGRWState) {y : ℕ}, y ∈ s₀.verts →
      ∀ m : ℕ, (coupledBGRWSRWLaw s₀ p).real {z | coupledSRW r y p (2 / 3) s₀ m z ≤ 1} ≤
        Real.sqrt 2 ^ ((1 : ℤ) - ((s₀.distNat s₀.posNat y / r : ℕ) : ℤ)) *
          (2 * Real.sqrt 2 / 3) ^ m := by
  obtain ⟨r, hr1, hQ⟩ := exists_uniform_srw_coupling_scale (q := 2 / 3) hp₀ hp₁ (by norm_num)
  refine ⟨r, hr1, fun {p} hp_ge hp1 s₀ {y} hy m ↦ ?_⟩
  let P := coupledBGRWSRWLaw s₀ p
  let lam := Real.sqrt 2
  have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (by norm_num)
  have hlam_ge1 : 1 ≤ lam :=
    Real.sqrt_one.symm ▸ Real.sqrt_le_sqrt (by norm_num : (1 : ℝ) ≤ 2)
  let rho : ℝ := 2 * lam / 3
  let W : ℕ → ((ℕ → BGRWState) × (ℕ → ℝ)) → ℝ :=
    fun j z ↦ lam ^ (-srwIncrement r y p (2 / 3) j z)
  have hW_meas : ∀ j, Measurable (W j) := fun j ↦
    (Measurable.of_discrete (f := fun a : ℤ ↦ lam ^ (-a))).comp
      (measurable_srwIncrement r y p (2 / 3) j)
  have hind : iIndepFun W P :=
    (iIndepFun_srwIncrement (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num : (2 : ℝ) / 3 ≤ 1)
      hy (fun s hs ↦ hQ hp_ge hp1 s hs)).comp (fun _ a ↦ lam ^ (-a))
      fun _ ↦ Measurable.of_discrete
  have hW_int_eq : ∀ j, ∫ z, W j z ∂P = rho := fun j ↦ by
    have hlaw := hasLaw_srwIncrement (by norm_num : (0 : ℝ) < 2 / 3)
      (by norm_num : (2 : ℝ) / 3 ≤ 1) hy (fun s hs ↦ hQ hp_ge hp1 s hs) j
    have hcomp : W j = fun z ↦ (fun a : ℤ ↦ lam ^ (-a)) (srwIncrement r y p (2 / 3) j z) := rfl
    rw [hcomp, ← integral_map hlaw.aemeasurable Measurable.of_discrete.aestronglyMeasurable,
      hlaw.map_eq, bernoulliPM1_def, clampProb_eq_self (by norm_num) (by norm_num)]
    have hi1 : Integrable (fun a : ℤ ↦ lam ^ (-a)) (Measure.dirac (1 : ℤ)) :=
      integrable_dirac (by simp)
    have hi2 : Integrable (fun a : ℤ ↦ lam ^ (-a)) (Measure.dirac (-1 : ℤ)) :=
      integrable_dirac (by simp)
    rw [integral_add_measure (hi1.smul_measure ENNReal.ofReal_ne_top)
        (hi2.smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
    simp only [zpow_neg, zpow_one, neg_neg, smul_eq_mul]
    have hsq : lam ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hinv : lam⁻¹ = lam / 2 := by
      have hne2 : (2 : ℝ) ≠ 0 := by norm_num
      rw [eq_div_iff hne2, inv_mul_eq_iff_eq_mul₀ hlam_pos.ne']; linarith [sq lam]
    rw [hinv]; dsimp only [rho]; ring
  have hprod_int : ∫ z, (∏ j ∈ Finset.range m, W j z) ∂P = rho ^ m := by
    have hind' : iIndepFun (fun i : Finset.range m ↦ W i.1) P :=
      hind.precomp Subtype.val_injective
    have hm_int : ∀ i : Finset.range m, AEStronglyMeasurable (W i.1) P :=
      fun i ↦ (hW_meas i.1).aestronglyMeasurable
    have hfin := hind'.integral_fun_prod_eq_prod_integral hm_int
    have hL : (fun z ↦ ∏ i : Finset.range m, W i.1 z) =
        fun z ↦ ∏ j ∈ Finset.range m, W j z := by
      funext z; exact (Finset.prod_coe_sort (Finset.range m) (fun j ↦ W j z))
    have hR : (∏ i : Finset.range m, ∫ z, W i.1 z ∂P) = rho ^ m := by
      rw [Finset.prod_coe_sort (Finset.range m) (fun j ↦ ∫ z, W j z ∂P)]
      simp [hW_int_eq]
    rw [hL, hR] at hfin; exact hfin
  let d₀ := (s₀.distNat s₀.posNat y / r : ℕ)
  let F : ((ℕ → BGRWState) × (ℕ → ℝ)) → ℝ :=
    fun z ↦ lam ^ ((1 : ℤ) - (d₀ : ℤ)) * ∏ j ∈ Finset.range m, W j z
  have hF_meas : Measurable F :=
    measurable_const.mul (Finset.measurable_prod _ fun j _ ↦ hW_meas j)
  have hF_int : Integrable F P := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable
      (lam ^ ((1 : ℤ) - (d₀ : ℤ)) * lam ^ m) (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp only [F]; positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hprod_le : ∏ j ∈ Finset.range m, W j z ≤ lam ^ m := by
      clear * - hlam_ge1
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Finset.prod_range_succ, pow_succ]
        have hk : W k z ≤ lam :=
          (zpow_le_zpow_right₀ hlam_ge1
            (by linarith [neg_one_le_srwIncrement r y p (2 / 3) k z])).trans_eq (zpow_one lam)
        exact mul_le_mul ih hk (by dsimp only [W]; positivity) (by positivity)
    exact hprod_le
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun z ↦ by dsimp only [F]; positivity) hF_int 1
  have hsub : {z | coupledSRW r y p (2 / 3) s₀ m z ≤ 1} ⊆ {z | (1 : ℝ) ≤ F z} := fun z hz ↦ by
    have hexp_eq : ∏ j ∈ Finset.range m, W j z =
        lam ^ (-∑ j ∈ Finset.range m, srwIncrement r y p (2 / 3) j z) := by
      clear * - hlam_pos
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.prod_range_succ, ih, Finset.sum_range_succ, neg_add, zpow_add₀ hlam_pos.ne']
    change (1 : ℝ) ≤ F z; dsimp only [F]; rw [hexp_eq, ← zpow_add₀ hlam_pos.ne']
    have hpow : (0 : ℤ) ≤ (1 : ℤ) - (d₀ : ℤ) +
        -∑ j ∈ Finset.range m, srwIncrement r y p (2 / 3) j z := by
      change coupledSRW r y p (2 / 3) s₀ m z ≤ 1 at hz
      rw [coupledSRW_def] at hz; dsimp only [d₀]; omega
    exact (zpow_zero lam).symm.trans_le (zpow_le_zpow_right₀ hlam_ge1 hpow)
  calc P.real {z | coupledSRW r y p (2 / 3) s₀ m z ≤ 1}
      ≤ 1 * P.real {z | (1 : ℝ) ≤ F z} := by
        rw [one_mul]; exact measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∫ z, F z ∂P := hmarkov
    _ = lam ^ ((1 : ℤ) - (d₀ : ℤ)) * ∫ z, (∏ j ∈ Finset.range m, W j z) ∂P :=
        integral_const_mul _ _
    _ = lam ^ ((1 : ℤ) - (d₀ : ℤ)) * rho ^ m := by rw [hprod_int]

private lemma visitCount_le_sum_coupledSRW_ind {r y : ℕ} (hr : 1 ≤ r) (p q : ℝ)
    {s₀ : BGRWState} (z : (ℕ → BGRWState) × (ℕ → ℝ))
    (hlip : ∀ t : ℕ, |((z.1 (t + 1)).distNat (z.1 (t + 1)).posNat y : ℤ) -
      ((z.1 t).distNat (z.1 t).posNat y : ℤ)| ≤ 1)
    (hdom : ∀ k : ℕ, (r : ℤ) * coupledSRW r y p q s₀ k z ≤
      ((z.1 (driftStopTime r y k z.1)).distNat
        (z.1 (driftStopTime r y k z.1)).posNat y : ℤ)) :
    ∀ {N : ℕ}, 1 ≤ N →
      (1 + driftMaxStep r * (N - 1) + 1 : ℕ∞) ≤ visitCount y z.1 →
      ∃ m : ℕ, N ≤ m ∧ coupledSRW r y p q s₀ m z ≤ 1 := by
  intro N hN hk
  let K := 1 + driftMaxStep r * (N - 1) + 1
  obtain ⟨n, hn⟩ := le_visitCount_iff_exists_visitCountUpTo.mp hk
  have hgt_card : ((Finset.range (driftStopTime r y (N - 1) z.1 + 1)).filter
      fun t ↦ (z.1 t).posNat = y).card <
      ((Finset.range (n + 1)).filter fun t ↦ (z.1 t).posNat = y).card := by
    have h1 := Finset.card_filter_le (Finset.range (driftStopTime r y (N - 1) z.1 + 1))
      (fun t ↦ (z.1 t).posNat = y)
    have h2 : (Finset.range (driftStopTime r y (N - 1) z.1 + 1)).card =
        driftStopTime r y (N - 1) z.1 + 1 := Finset.card_range _
    have h3 : driftStopTime r y (N - 1) z.1 ≤ driftMaxStep r * (N - 1) :=
      driftStopTime_le_mul r y (N - 1) z.1
    rw [visitCountUpTo_def] at hn; dsimp only [K] at hn
    omega
  have hex_t : ∃ t ∈ Finset.range (n + 1),
      driftStopTime r y (N - 1) z.1 < t ∧ (z.1 t).posNat = y := by
    by_contra! hno
    have hsub : (Finset.range (n + 1)).filter (fun t ↦ (z.1 t).posNat = y) ⊆
        (Finset.range (driftStopTime r y (N - 1) z.1 + 1)).filter
          (fun t ↦ (z.1 t).posNat = y) := by
      intro t ht; rcases Finset.mem_filter.mp ht with ⟨htr, hty⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (Nat.lt_succ_of_le (not_lt.mp fun hgt ↦ hno t htr hgt hty)), hty⟩
    have := Finset.card_le_card hsub; omega
  obtain ⟨t, _, ht_gt, hty⟩ := hex_t
  have hex_k : ∃ j : ℕ, t ≤ driftStopTime r y j z.1 :=
    ⟨t, le_driftStopTime r y t z.1⟩
  let j := Nat.find hex_k
  have hj_le : t ≤ driftStopTime r y j z.1 := Nat.find_spec hex_k
  have hj_gt : N - 1 < j := by
    by_contra! hle
    have hle' : driftStopTime r y j z.1 ≤ driftStopTime r y (N - 1) z.1 :=
      driftStopTime_mono r y z.1 hle
    omega
  let k := j - 1
  have hk_lt : driftStopTime r y k z.1 < t :=
    not_le.mp (Nat.find_min hex_k (by omega : k < j))
  have hk1_eq : k + 1 = j := by omega
  have hk1_le : t ≤ driftStopTime r y (k + 1) z.1 := hk1_eq ▸ hj_le
  have ht0 : (z.1 t).distNat (z.1 t).posNat y = 0 := by rw [hty, BGRWState.distNat_self]
  have hinc : coupledSRW r y p q s₀ (k + 1) z ≤ coupledSRW r y p q s₀ k z + 1 := by
    rw [coupledSRW_succ]; linarith [srwIncrement_le_one r y p q k z]
  exact ⟨k + 1, by omega, driftBlock_zero_imp_le_one hr hlip (hdom k) (hdom (k + 1)) hinc
    hk_lt hk1_le ht0⟩

private lemma exists_visit_pos_le_coupledSRW {r y : ℕ} (hr : 1 ≤ r) (p q : ℝ)
    {s₀ : BGRWState} (hne : s₀.posNat ≠ y) (z : (ℕ → BGRWState) × (ℕ → ℝ)) (hz0 : z.1 0 = s₀)
    (hlip : ∀ t : ℕ, |((z.1 (t + 1)).distNat (z.1 (t + 1)).posNat y : ℤ) -
      ((z.1 t).distNat (z.1 t).posNat y : ℤ)| ≤ 1)
    (hdom : ∀ k : ℕ, (r : ℤ) * coupledSRW r y p q s₀ k z ≤
      ((z.1 (driftStopTime r y k z.1)).distNat
        (z.1 (driftStopTime r y k z.1)).posNat y : ℤ))
    {t : ℕ} (hty : (z.1 t).posNat = y) :
    ∃ m : ℕ, 1 ≤ m ∧ coupledSRW r y p q s₀ m z ≤ 1 := by
  have ht_pos : 1 ≤ t := by
    by_contra! hlt; have ht0 : t = 0 := by omega
    rw [ht0, hz0] at hty; exact hne hty
  have hex_k : ∃ j : ℕ, t ≤ driftStopTime r y j z.1 := ⟨t, le_driftStopTime r y t z.1⟩
  let j := Nat.find hex_k
  have hj_le : t ≤ driftStopTime r y j z.1 := Nat.find_spec hex_k
  have hj_pos : 1 ≤ j := by
    by_contra! hlt; have hj0 : j = 0 := by omega
    simp [hj0] at hj_le; omega
  let k := j - 1
  have hk_lt : driftStopTime r y k z.1 < t := not_le.mp (Nat.find_min hex_k (by omega : k < j))
  have hk1_le : t ≤ driftStopTime r y (k + 1) z.1 := by
    simpa [show k + 1 = j by omega] using hj_le
  have ht0 : (z.1 t).distNat (z.1 t).posNat y = 0 := by rw [hty, BGRWState.distNat_self]
  have hinc : coupledSRW r y p q s₀ (k + 1) z ≤ coupledSRW r y p q s₀ k z + 1 := by
    rw [coupledSRW_succ]; linarith [srwIncrement_le_one r y p q k z]
  exact ⟨k + 1, Nat.succ_pos k,
    driftBlock_zero_imp_le_one hr hlip (hdom k) (hdom (k + 1)) hinc hk_lt hk1_le ht0⟩

private lemma union_bound_tail_geom {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {E : ℕ → Set Ω}
    {A ρ : ℝ} (_hA : 0 ≤ A) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hbound : ∀ m : ℕ, P.real (E m) ≤ A * ρ ^ m) (N : ℕ) :
    P.real (⋃ m ≥ N, E m) ≤ (A / (1 - ρ)) * ρ ^ N := by
  have hmeas_sum : P (⋃ m ≥ N, E m) ≤ ∑' k : ℕ, P (E (N + k)) := by
    rw [show (⋃ m ≥ N, E m) = ⋃ k : ℕ, E (N + k) by
      ext x; simp only [mem_iUnion, exists_prop]
      exact ⟨fun ⟨m, hm, hx⟩ ↦ ⟨m - N, by rwa [Nat.add_sub_of_le hm]⟩,
        fun ⟨k, hx⟩ ↦ ⟨N + k, Nat.le_add_right N k, hx⟩⟩]
    exact measure_iUnion_le _
  have hsum_r : Summable fun k : ℕ ↦ A * ρ ^ (N + k) := by
    have h := (summable_geometric_of_lt_one hρ0 hρ1).mul_left (A * ρ ^ N)
    refine h.congr fun k ↦ by rw [pow_add]; ring
  have hsum_P : Summable fun k : ℕ ↦ P.real (E (N + k)) :=
    .of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun k ↦ hbound (N + k)) hsum_r
  have hENN : ∑' k : ℕ, P (E (N + k)) = ENNReal.ofReal (∑' k : ℕ, P.real (E (N + k))) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum_P]
    refine tsum_congr fun k ↦ ?_
    rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top P _)]
  have hreal_le : P.real (⋃ m ≥ N, E m) ≤ ∑' k : ℕ, P.real (E (N + k)) := by
    rw [Measure.real]
    exact ENNReal.toReal_le_of_le_ofReal (tsum_nonneg fun _ ↦ measureReal_nonneg)
      (hmeas_sum.trans_eq hENN)
  calc P.real (⋃ m ≥ N, E m)
      ≤ ∑' k : ℕ, P.real (E (N + k)) := hreal_le
    _ ≤ ∑' k : ℕ, A * ρ ^ (N + k) :=
        hsum_P.tsum_le_tsum (fun k ↦ hbound (N + k)) hsum_r
    _ = (A * ρ ^ N) * ∑' k : ℕ, ρ ^ k := by
        simp_rw [pow_add, ← mul_assoc]; exact tsum_mul_left
    _ = (A / (1 - ρ)) * ρ ^ N := by
        rw [tsum_geometric_of_lt_one hρ0 hρ1]; ring

/-- **Lemma 5.2 (`arXiv:1709.10506`, `\label{lemma:returntime}`)**, combined uniform-in-`p`
return-time and visit-count tail estimates. -/
theorem exists_visitCount_tail_and_return_le_uniform {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ ≤ 1) :
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧ ∀ {p : ℝ}, p₀ ≤ p → p ≤ 1 →
      ∀ (s₀ : BGRWState) {y : ℕ}, y ∈ s₀.verts →
        (∀ k : ℕ, (bgrwStateLaw s₀ p).real {ω | (k : ℕ∞) ≤ visitCount y ω} ≤
          C * Real.exp (-β * (k : ℝ))) ∧
        (bgrwStateLaw s₀ p).real {ω | 0 < visitCount y ω} ≤
          C * Real.exp (-β * (s₀.distNat s₀.posNat y : ℝ)) ∧
        (bgrwStateLaw s₀ p).real {ω | etaHit y ω < ⊤} ≤
          C * Real.exp (-β * (s₀.distNat s₀.posNat y : ℝ)) := by
  obtain ⟨r, hr1, hmgf⟩ := exists_sqrt2_mgf_bound p₀ hp₀ hp₁
  let lam := Real.sqrt 2
  let rho : ℝ := 2 * lam / 3
  have hlam_gt1 : 1 < lam := Real.sqrt_one.symm ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlam_pos : 0 < lam := by positivity
  have hrho_pos : 0 < rho := by positivity
  have hrho_lt1 : rho < 1 := by
    have hsq : rho ^ 2 < 1 ^ 2 := by
      dsimp only [rho, lam]; rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith
  let M := driftMaxStep r; have hM1 : 1 ≤ M := one_le_driftMaxStep r
  let α₁ : ℝ := (-Real.log rho) / (M : ℝ)
  let α₂ : ℝ := Real.log lam / (r : ℝ)
  let β : ℝ := min α₁ α₂
  have hneg_log_rho : 0 < -Real.log rho := neg_pos.mpr (Real.log_neg hrho_pos hrho_lt1)
  have hlog_lam : 0 < Real.log lam := Real.log_pos hlam_gt1
  have hβ_pos : 0 < β :=
    lt_min (div_pos hneg_log_rho (by positivity)) (div_pos hlog_lam (by positivity))
  let C₁ : ℝ := (lam / (1 - rho)) * Real.exp (2 * β) * rho⁻¹
  let C₂ : ℝ := (lam ^ 2 * rho / (1 - rho))
  let C : ℝ := max (max C₁ C₂) (Real.exp (2 * β))
  have hC_pos : 0 < C := lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)
  refine ⟨C, β, hC_pos, hβ_pos, fun {p} hp_ge hp1 s₀ {y} hy ↦ ?_⟩
  let P := coupledBGRWSRWLaw s₀ p
  let E : ℕ → Set ((ℕ → BGRWState) × (ℕ → ℝ)) := fun m ↦ {z | coupledSRW r y p (2 / 3) s₀ m z ≤ 1}
  have hae_valid : ∀ᵐ z ∂P, z.1 0 = s₀ ∧
      (∀ t : ℕ, |((z.1 (t + 1)).distNat (z.1 (t + 1)).posNat y : ℤ) -
        ((z.1 t).distNat (z.1 t).posNat y : ℤ)| ≤ 1) ∧
      (∀ k : ℕ, (r : ℤ) * coupledSRW r y p (2 / 3) s₀ k z ≤
        ((z.1 (driftStopTime r y k z.1)).distNat
          (z.1 (driftStopTime r y k z.1)).posNat y : ℤ)) := by
    have h1 : ∀ᵐ z ∂P, z.1 0 = s₀ ∧
        ∀ t : ℕ, |((z.1 (t + 1)).distNat (z.1 (t + 1)).posNat y : ℤ) -
          ((z.1 t).distNat (z.1 t).posNat y : ℤ)| ≤ 1 := by
      rw [show P = coupledBGRWSRWLaw s₀ p from rfl, coupledBGRWSRWLaw_def]
      exact QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
        ((bgrwStateLaw_ae_zero s₀ p).and (ae_bgrwStateLaw_abs_distNat_sub_le_one s₀ p hy))
    filter_upwards [h1, ae_coupledBGRWSRWLaw_mul_coupledSRW_le_distNat hr1 p (2 / 3) hy] with
      z ⟨h0, hlip⟩ hdom using ⟨h0, hlip, hdom⟩
  have hpush_real : ∀ {A : Set (ℕ → BGRWState)}, MeasurableSet A →
      (bgrwStateLaw s₀ p).real A = P.real (Prod.fst ⁻¹' A) := fun hA ↦ by
    rw [Measure.real, ← coupledBGRWSRWLaw_map_fst s₀ p,
      Measure.map_apply measurable_fst hA]; rfl
  have htail_k : ∀ k : ℕ, (bgrwStateLaw s₀ p).real {ω | (k : ℕ∞) ≤ visitCount y ω} ≤
      C * Real.exp (-β * (k : ℝ)) := fun k ↦ by
    rcases le_or_gt k 2 with hk2 | hk2
    · have hk2_r : (k : ℝ) ≤ 2 := by exact_mod_cast hk2
      have h1_le : 1 ≤ C * Real.exp (-β * (k : ℝ)) := by
        have hC_ge : Real.exp (2 * β) ≤ C := le_max_right _ _
        have hexp_ge : Real.exp (-2 * β) ≤ Real.exp (-β * (k : ℝ)) :=
          Real.exp_le_exp.mpr (by nlinarith)
        calc (1 : ℝ) = Real.exp (2 * β) * Real.exp (-2 * β) := by
              rw [← Real.exp_add]; simp
          _ ≤ C * Real.exp (-β * (k : ℝ)) :=
              mul_le_mul hC_ge hexp_ge (Real.exp_pos _).le hC_pos.le
      exact measureReal_le_one.trans h1_le
    · let N := (k - 2) / M + 1
      have hN1 : 1 ≤ N := Nat.le_add_left 1 _
      have hk_ge_bound : 1 + M * (N - 1) + 1 ≤ k := by
        have hdm : ((k - 2) / M) * M ≤ k - 2 := Nat.div_mul_le_self (k - 2) M
        have hdm' : M * ((k - 2) / M) ≤ k - 2 := by rw [Nat.mul_comm]; exact hdm
        have hN_sub : N - 1 = (k - 2) / M := by dsimp only [N]; omega
        rw [hN_sub]; omega
      have hae_sub : Prod.fst ⁻¹' {ω : ℕ → BGRWState | (k : ℕ∞) ≤ visitCount y ω} ≤ᵐ[P]
          ⋃ m ≥ N, E m := by
        filter_upwards [hae_valid] with z ⟨_, hlip, hdom⟩ hz_v
        have hle' := le_trans (by exact_mod_cast hk_ge_bound :
          ((1 + M * (N - 1) + 1 : ℕ) : ℕ∞) ≤ (k : ℕ∞)) hz_v
        obtain ⟨m, hmN, hmE⟩ :=
          visitCount_le_sum_coupledSRW_ind hr1 p (2 / 3) z hlip hdom hN1 hle'
        exact mem_iUnion₂.mpr ⟨m, hmN, hmE⟩
      have hpre_le : P.real (Prod.fst ⁻¹' {ω : ℕ → BGRWState | (k : ℕ∞) ≤ visitCount y ω}) ≤
          P.real (⋃ m ≥ N, E m) := by
        rw [Measure.real, Measure.real]
        exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae_sub)
      let d₀ := s₀.distNat s₀.posNat y / r
      have hlam_d0 : lam ^ ((1 : ℤ) - (d₀ : ℤ)) ≤ lam :=
        (zpow_le_zpow_right₀ hlam_gt1.le (by linarith : (1 : ℤ) - (d₀ : ℤ) ≤ 1)).trans_eq
          (zpow_one lam)
      have hub := union_bound_tail_geom P (by positivity : 0 ≤ lam) hrho_pos.le hrho_lt1
        (fun m ↦ (hmgf hp_ge hp1 s₀ hy m).trans
          (mul_le_mul_of_nonneg_right hlam_d0 (by positivity))) N
      have hN_ge_real : (k : ℝ) / (M : ℝ) - 2 / (M : ℝ) - 1 ≤ (N : ℝ) - 1 := by
        have h1 : ((k - 2 : ℕ) : ℝ) / (M : ℝ) - 1 ≤ (((k - 2) / M : ℕ) : ℝ) := by
          have hlt : ((k - 2 : ℕ) : ℝ) ≤ ((((k - 2) / M : ℕ) + 1 : ℝ)) * (M : ℝ) := by
            exact_mod_cast (show k - 2 ≤ ((k - 2) / M + 1) * M by
              simpa [Nat.add_mul] using (Nat.lt_div_mul_add hM1 (a := k - 2)).le)
          exact sub_le_iff_le_add.mpr ((div_le_iff₀ (by positivity)).mpr hlt)
        have h2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega)]; norm_num
        have hN_eq : (N : ℝ) - 1 = (((k - 2) / M : ℕ) : ℝ) := by
          dsimp only [N]; rw [Nat.cast_add, Nat.cast_one]; ring
        rw [hN_eq]; rw [h2] at h1; linarith [show ((k : ℝ) - 2) / (M : ℝ) =
          (k : ℝ) / (M : ℝ) - 2 / (M : ℝ) by ring]
      have hrho_N : rho ^ N ≤ Real.exp (2 * β) * rho⁻¹ * Real.exp (-β * (k : ℝ)) := by
        have hN1_eq : rho ^ N = rho ^ (N - 1) * rho := by
          conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ]
        have h_n1 : (k : ℝ) / (M : ℝ) - 2 / (M : ℝ) - 1 ≤ (N : ℝ) - 1 := hN_ge_real
        have h_k : Real.log rho * ((N - 1 : ℕ) : ℝ) ≤
            -β * (k : ℝ) + 2 * β + Real.log rho * (-1) := by
          have hN1_r : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
            rw [Nat.cast_sub hN1, Nat.cast_one]
          rw [hN1_r]
          have hneg : (-Real.log rho) * ((k : ℝ) / (M : ℝ) - 2 / (M : ℝ) - 1) ≤
              (-Real.log rho) * ((N : ℝ) - 1) :=
            mul_le_mul_of_nonneg_left h_n1 hneg_log_rho.le
          have hα1 : α₁ * (k : ℝ) - 2 * α₁ - (-Real.log rho) ≤
              (-Real.log rho) * ((N : ℝ) - 1) := by
            have hM_ne : (M : ℝ) ≠ 0 := by positivity
            have halg : (-Real.log rho) * ((k : ℝ) / (M : ℝ) - 2 / (M : ℝ) - 1) =
                α₁ * (k : ℝ) - 2 * α₁ - (-Real.log rho) := by dsimp only [α₁]; field_simp; ring
            linarith
          have hk2_pos : 0 ≤ (k : ℝ) - 2 := by
            have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2.le
            linarith
          have hβ_k : β * ((k : ℝ) - 2) ≤ α₁ * ((k : ℝ) - 2) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hk2_pos
          linarith
        have h_exp := Real.exp_le_exp.mpr h_k
        rw [Real.exp_mul, Real.exp_log hrho_pos] at h_exp
        have h_rhs : Real.exp (-β * (k : ℝ) + 2 * β + Real.log rho * (-1)) =
            Real.exp (2 * β) * rho⁻¹ * Real.exp (-β * (k : ℝ)) := by
          rw [Real.exp_add, Real.exp_add, show Real.log rho * (-1) = -Real.log rho by ring,
            Real.exp_neg, Real.exp_log hrho_pos]
          ring
        have hpow_n1 : rho ^ (N - 1) = (rho ^ (1 : ℝ)) ^ ((N - 1 : ℕ) : ℝ) := by
          rw [Real.rpow_one, Real.rpow_natCast]
        have h1' : rho ^ (N - 1) ≤ Real.exp (2 * β) * rho⁻¹ * Real.exp (-β * (k : ℝ)) := by
          rw [Real.rpow_one] at hpow_n1; rw [hpow_n1]; exact h_exp.trans_eq h_rhs
        have hrho_le1 : rho ^ N ≤ rho ^ (N - 1) := by
          rw [hN1_eq]; exact mul_le_of_le_one_right (by positivity) hrho_lt1.le
        exact hrho_le1.trans h1'
      rw [hpush_real (measurableSet_le_visitCount y k)]
      calc P.real (Prod.fst ⁻¹' {ω : ℕ → BGRWState | (k : ℕ∞) ≤ visitCount y ω})
          ≤ P.real (⋃ m ≥ N, E m) := hpre_le
        _ ≤ (lam / (1 - rho)) * rho ^ N := hub
        _ ≤ (lam / (1 - rho)) * (Real.exp (2 * β) * rho⁻¹ * Real.exp (-β * (k : ℝ))) :=
            mul_le_mul_of_nonneg_left hrho_N (by positivity)
        _ = C₁ * Real.exp (-β * (k : ℝ)) := by dsimp only [C₁]; ring
        _ ≤ C * Real.exp (-β * (k : ℝ)) :=
            mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _))
              (Real.exp_pos _).le
  have hret : (bgrwStateLaw s₀ p).real {ω | 0 < visitCount y ω} ≤
      C * Real.exp (-β * (s₀.distNat s₀.posNat y : ℝ)) ∧
      (bgrwStateLaw s₀ p).real {ω | etaHit y ω < ⊤} ≤
      C * Real.exp (-β * (s₀.distNat s₀.posNat y : ℝ)) := by
    by_cases heq : s₀.posNat = y
    · have hd0 : s₀.distNat s₀.posNat y = 0 := by rw [heq, BGRWState.distNat_self]
      have h1_le : 1 ≤ C * Real.exp (-β * (s₀.distNat s₀.posNat y : ℝ)) := by
        rw [hd0, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
        exact (show (1 : ℝ) ≤ Real.exp (2 * β) from
          Real.one_le_exp (by positivity)).trans (le_max_right _ _)
      exact ⟨measureReal_le_one.trans h1_le, measureReal_le_one.trans h1_le⟩
    · let d := s₀.distNat s₀.posNat y
      have hsub_ev : ∀ {A : Set (ℕ → BGRWState)},
          (∀ ω, ω 0 = s₀ → ω ∈ A → ∃ t : ℕ, (ω t).posNat = y) →
          Prod.fst ⁻¹' A ≤ᵐ[P] ⋃ m ≥ 1, E m := fun {A} hA ↦ by
        filter_upwards [hae_valid] with z ⟨hz0, hlip, hdom⟩ hzA
        obtain ⟨t, hty⟩ := hA z.1 hz0 hzA
        obtain ⟨m, hm1, hmE⟩ :=
          exists_visit_pos_le_coupledSRW hr1 p (2 / 3) heq z hz0 hlip hdom hty
        exact mem_iUnion₂.mpr ⟨m, hm1, hmE⟩
      let d₀ := d / r
      have hlam_est : lam ^ ((1 : ℤ) - (d₀ : ℤ)) * rho ≤
          C₂ * (1 - rho) * Real.exp (-β * (d : ℝ)) := by
        have hpow_d0 : lam ^ ((1 : ℤ) - (d₀ : ℤ)) = lam * lam ^ (-(d₀ : ℤ)) := by
          rw [sub_eq_add_neg, zpow_add₀ hlam_pos.ne', zpow_one]
        have hd_le_r : (d : ℝ) / (r : ℝ) - 1 ≤ (d₀ : ℝ) := by
          have hlt : (d : ℝ) ≤ ((d₀ : ℝ) + 1) * (r : ℝ) := by
            exact_mod_cast (show d ≤ (d / r + 1) * r by
              simpa [Nat.add_mul] using (Nat.lt_div_mul_add hr1 (a := d)).le)
          exact sub_le_iff_le_add.mpr ((div_le_iff₀ (by positivity)).mpr hlt)
        have hlam_inv_d0 : lam ^ (-(d₀ : ℤ)) ≤ lam * Real.exp (-β * (d : ℝ)) := by
          have h1 : lam ^ (-(d₀ : ℤ)) = Real.exp (-Real.log lam * (d₀ : ℝ)) := by
            rw [zpow_neg, zpow_natCast, ← Real.rpow_natCast, Real.rpow_def_of_pos hlam_pos,
              ← Real.exp_neg]; congr 1; ring
          have h2 : Real.exp (-Real.log lam * (d₀ : ℝ)) ≤
              Real.exp (Real.log lam - α₂ * (d : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            have hr_ne : (r : ℝ) ≠ 0 := by positivity
            have halg : Real.log lam - α₂ * (d : ℝ) =
                -Real.log lam * ((d : ℝ) / (r : ℝ) - 1) := by
              dsimp only [α₂]; field_simp; ring
            rw [halg]
            nlinarith [hlog_lam.le]
          have h3 : Real.exp (Real.log lam - α₂ * (d : ℝ)) ≤ lam * Real.exp (-β * (d : ℝ)) := by
            rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hlam_pos]
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hlam_pos.le
            have hβα : β ≤ α₂ := min_le_right α₁ α₂
            have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
            nlinarith
          exact h1 ▸ h2.trans h3
        rw [hpow_d0]
        calc lam * lam ^ (-(d₀ : ℤ)) * rho
            ≤ lam * (lam * Real.exp (-β * (d : ℝ))) * rho :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlam_inv_d0 hlam_pos.le)
                hrho_pos.le
          _ = C₂ * (1 - rho) * Real.exp (-β * (d : ℝ)) := by
              dsimp only [C₂]
              have hne_rho : 1 - rho ≠ 0 := (sub_pos.mpr hrho_lt1).ne'
              field_simp
      have hub := union_bound_tail_geom P (by positivity : 0 ≤ lam ^ ((1 : ℤ) - (d₀ : ℤ)))
        hrho_pos.le hrho_lt1 (fun m ↦ hmgf hp_ge hp1 s₀ hy m) 1
      have hbound_union : P.real (⋃ m ≥ 1, E m) ≤ C * Real.exp (-β * (d : ℝ)) := by
        rw [pow_one] at hub
        calc P.real (⋃ m ≥ 1, E m)
            ≤ lam ^ ((1 : ℤ) - (d₀ : ℤ)) / (1 - rho) * rho := hub
          _ = (lam ^ ((1 : ℤ) - (d₀ : ℤ)) * rho) / (1 - rho) := by ring
          _ ≤ (C₂ * (1 - rho) * Real.exp (-β * (d : ℝ))) / (1 - rho) :=
              div_le_div_of_nonneg_right hlam_est (sub_pos.mpr hrho_lt1).le
          _ = C₂ * Real.exp (-β * (d : ℝ)) := by
              have hne_rho : 1 - rho ≠ 0 := (sub_pos.mpr hrho_lt1).ne'
              field_simp
          _ ≤ C * Real.exp (-β * (d : ℝ)) :=
              mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _))
                (Real.exp_pos _).le
      have hv_m : MeasurableSet {ω : ℕ → BGRWState | 0 < visitCount y ω} := by
        rw [show {ω : ℕ → BGRWState | 0 < visitCount y ω} =
            {ω | ((1 : ℕ) : ℕ∞) ≤ visitCount y ω} by
          ext ω; simp only [mem_ofPred_eq]
          cases visitCount y ω with
          | top => simp
          | coe m => simp; omega]
        exact measurableSet_le_visitCount y 1
      have heta_m : MeasurableSet {ω : ℕ → BGRWState | etaHit y ω < ⊤} :=
        (measurable_etaHit y) (MeasurableSet.of_discrete (s := {a : ℕ∞ | a < ⊤}))
      have h1 : (bgrwStateLaw s₀ p).real {ω | 0 < visitCount y ω} ≤
          C * Real.exp (-β * (d : ℝ)) := by
        rw [hpush_real hv_m]
        have hle : P.real (Prod.fst ⁻¹' {ω : ℕ → BGRWState | 0 < visitCount y ω}) ≤
            P.real (⋃ m ≥ 1, E m) := by
          rw [Measure.real, Measure.real]
          exact ENNReal.toReal_mono (measure_ne_top _ _)
            (measure_mono_ae (hsub_ev fun _ _ h ↦ visitCount_pos_iff.mp h))
        exact hle.trans hbound_union
      have h2 : (bgrwStateLaw s₀ p).real {ω | etaHit y ω < ⊤} ≤
          C * Real.exp (-β * (d : ℝ)) := by
        rw [hpush_real heta_m]
        have hle : P.real (Prod.fst ⁻¹' {ω : ℕ → BGRWState | etaHit y ω < ⊤}) ≤
            P.real (⋃ m ≥ 1, E m) := by
          rw [Measure.real, Measure.real]
          exact ENNReal.toReal_mono (measure_ne_top _ _)
            (measure_mono_ae (hsub_ev fun _ _ h ↦ by
              obtain ⟨t, _, hty⟩ := etaHit_lt_top_iff.mp h; exact ⟨t, hty⟩))
        exact hle.trans hbound_union
      exact ⟨h1, h2⟩
  exact ⟨htail_k, hret.1, hret.2⟩

/-- **Lemma 5.2 (`arXiv:1709.10506`, `\label{lemma:returntime}`)**, fixed-`p` combined form. -/
theorem exists_visitCount_tail_and_return_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧ ∀ (s₀ : BGRWState) {y : ℕ}, y ∈ s₀.verts →
      (∀ k : ℕ, (bgrwStateLaw s₀ p).real {ω | (k : ℕ∞) ≤ visitCount y ω} ≤
        C * Real.exp (-β * (k : ℝ))) ∧
      (bgrwStateLaw s₀ p).real {ω | 0 < visitCount y ω} ≤
        C * Real.exp (-β * (s₀.distNat s₀.posNat y : ℝ)) ∧
      (bgrwStateLaw s₀ p).real {ω | etaHit y ω < ⊤} ≤
        C * Real.exp (-β * (s₀.distNat s₀.posNat y : ℝ)) := by
  obtain ⟨C, β, hC, hβ, h⟩ := exists_visitCount_tail_and_return_le_uniform hp0 hp1
  exact ⟨C, β, hC, hβ, fun s₀ {_} hy ↦ h le_rfl hp1 s₀ hy⟩

/-- **Lemma 5.2 (`\label{lemma:returntime}`, part 1)**: uniform tail for `v(y) ≥ k`. -/
theorem exists_visitCount_ge_le_uniform {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ ≤ 1) :
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧ ∀ {p : ℝ}, p₀ ≤ p → p ≤ 1 →
      ∀ (s₀ : BGRWState) {y : ℕ}, y ∈ s₀.verts → ∀ k : ℕ,
        (bgrwStateLaw s₀ p).real {ω | (k : ℕ∞) ≤ visitCount y ω} ≤
          C * Real.exp (-β * (k : ℝ)) := by
  obtain ⟨C, β, hC, hβ, h⟩ := exists_visitCount_tail_and_return_le_uniform hp₀ hp₁
  exact ⟨C, β, hC, hβ, fun {p} hp_ge hp1 s₀ {_} hy k ↦ (h hp_ge hp1 s₀ hy).1 k⟩

/-- **Lemma 5.2 (`\label{lemma:returntime}`, part 2)**: uniform tail for `v(y) > 0`. -/
theorem exists_visitCount_pos_le_uniform {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ ≤ 1) :
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧ ∀ {p : ℝ}, p₀ ≤ p → p ≤ 1 →
      ∀ (s₀ : BGRWState) {y : ℕ}, y ∈ s₀.verts →
        (bgrwStateLaw s₀ p).real {ω | 0 < visitCount y ω} ≤
          C * Real.exp (-β * (s₀.distNat s₀.posNat y : ℝ)) := by
  obtain ⟨C, β, hC, hβ, h⟩ := exists_visitCount_tail_and_return_le_uniform hp₀ hp₁
  exact ⟨C, β, hC, hβ, fun {p} hp_ge hp1 s₀ {_} hy ↦ (h hp_ge hp1 s₀ hy).2.1⟩

/-- Uniform exponential tail for hitting probability `η_y < ⊤` starting from `y ∈ s₀`. -/
theorem exists_etaHit_lt_top_le_uniform {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ ≤ 1) :
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧ ∀ {p : ℝ}, p₀ ≤ p → p ≤ 1 →
      ∀ (s₀ : BGRWState) {y : ℕ}, y ∈ s₀.verts →
        (bgrwStateLaw s₀ p).real {ω | etaHit y ω < ⊤} ≤
          C * Real.exp (-β * (s₀.distNat s₀.posNat y : ℝ)) := by
  obtain ⟨C, β, hC, hβ, h⟩ := exists_visitCount_tail_and_return_le_uniform hp₀ hp₁
  exact ⟨C, β, hC, hβ, fun {p} hp_ge hp1 s₀ {_} hy ↦ (h hp_ge hp1 s₀ hy).2.2⟩

/-- Semi-infinite ray `Q*` (`rayBGRWState`) visit bound `π(m, ·) ≤ C e^{-β m}`
(`finiteinfinite.tex` §6.4): probability a walk started on `rayBGRWState` visits `2 * m`. -/
theorem exists_rayBGRWState_visit_even_le_uniform {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ ≤ 1) :
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧ ∀ {p : ℝ}, p₀ ≤ p → p ≤ 1 → ∀ m : ℕ,
      (bgrwStateLaw rayBGRWState p).real {ω | ∃ t : ℕ, (ω t).posNat = 2 * m} ≤
        C * Real.exp (-β * (m : ℝ)) := by
  obtain ⟨C, β, hC, hβ, h⟩ := exists_visitCount_pos_le_uniform hp₀ hp₁
  refine ⟨C, β, hC, hβ, fun {p} hp_ge hp1 m ↦ ?_⟩
  have hm_v : 2 * m ∈ rayBGRWState.verts := by rw [verts_rayBGRWState]; exact ⟨m, by omega⟩
  have hd : rayBGRWState.distNat rayBGRWState.posNat (2 * m) = m := by
    rw [posNat_rayBGRWState, show (0 : ℕ) = 2 * 0 from rfl, distNat_rayBGRWState]; omega
  have hret := h hp_ge hp1 rayBGRWState hm_v
  rwa [hd, show {ω : ℕ → BGRWState | 0 < visitCount (2 * m) ω} =
      {ω | ∃ t : ℕ, (ω t).posNat = 2 * m} by
    ext ω; simp [visitCount_pos_iff]] at hret

end Lemma52

/-! ### 3. Lemma 5.3: exponential summed degree tails (`\label{lem:degreetail}`) -/

section Lemma53

private def StepDegBound (s s' : BGRWState) : Prop :=
  s.verts ⊆ s'.verts ∧ s'.verts ⊆ insert s.freshVertex s.verts ∧
    ∀ v : ℕ, s'.degNat v ≤ max (s.degNat v) 1 + @ite _ (v = s.posNat) (Classical.dec _) 1 0

private lemma measurableSet_stepDegBound_pair {α : Type*} [MeasurableSpace α]
    {f g : α → BGRWState} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {x | StepDegBound (f x) (g x)} := by
  have mV : ∀ u, MeasurableSet {x | u ∈ (f x).verts} ∧ MeasurableSet {x | u ∈ (g x).verts} :=
    fun u ↦ ⟨(measurableSet_mem_verts u).preimage hf, (measurableSet_mem_verts u).preimage hg⟩
  have h1 : MeasurableSet {x | (f x).verts ⊆ (g x).verts} :=
    (show {x | (f x).verts ⊆ (g x).verts} = ⋂ u, {x | u ∈ (f x).verts}ᶜ ∪ {x | u ∈ (g x).verts}
      by ext x; simp [Set.subset_def, imp_iff_not_or]) ▸
      .iInter fun u ↦ (mV u).1.compl.union (mV u).2
  have h2 : MeasurableSet {x | (g x).verts ⊆ insert (f x).freshVertex (f x).verts} := by
    rw [show {x | (g x).verts ⊆ insert (f x).freshVertex (f x).verts} = ⋂ u : ℕ,
        {x | u ∈ (g x).verts}ᶜ ∪
          ({x | (f x).freshVertex = u} ∪ {x | u ∈ (f x).verts}) by
      ext x; simp [Set.subset_def, imp_iff_not_or, eq_comm]]
    exact .iInter fun u ↦ (mV u).2.compl.union
      (((measurable_freshVertex.comp hf) (measurableSet_singleton u)).union (mV u).1)
  have h3 : MeasurableSet {x | ∀ v : ℕ, (g x).degNat v ≤
      max ((f x).degNat v) 1 + @ite _ (v = (f x).posNat) (Classical.dec _) 1 0} := by
    rw [show {x | ∀ v : ℕ, (g x).degNat v ≤
          max ((f x).degNat v) 1 + @ite _ (v = (f x).posNat) (Classical.dec _) 1 0} =
        ⋂ v : ℕ, {x | (g x).degNat v ≤
          max ((f x).degNat v) 1 + @ite _ (v = (f x).posNat) (Classical.dec _) 1 0} by
      ext x; simp]
    refine MeasurableSet.iInter fun v ↦ ?_
    have hm1 : Measurable (fun x ↦ ((g x).degNat v, (f x).degNat v, (f x).posNat)) :=
      ((measurable_degNat v).comp hg).prodMk
        (((measurable_degNat v).comp hf).prodMk (measurable_posNat.comp hf))
    exact hm1 (MeasurableSet.of_discrete (s :=
      {p : ℕ × ℕ × ℕ | p.1 ≤ max p.2.1 1 + @ite _ (v = p.2.2) (Classical.dec _) 1 0}))
  exact (show {x | StepDegBound (f x) (g x)} = ({x | (f x).verts ⊆ (g x).verts} ∩
      {x | (g x).verts ⊆ insert (f x).freshVertex (f x).verts}) ∩
      {x | ∀ v : ℕ, (g x).degNat v ≤
        max ((f x).degNat v) 1 + @ite _ (v = (f x).posNat) (Classical.dec _) 1 0} by
    ext x; simp [StepDegBound, and_assoc]) ▸ (h1.inter h2).inter h3

private lemma bgrwKernel_not_stepDegBound (p : ℝ) (s : BGRWState) :
    bgrwKernel p s {s' | ¬StepDegBound s s'} = 0 := by
  let Bad : Set BGRWState := {s' | ¬StepDegBound s s'}
  have hm : MeasurableSet Bad :=
    (measurableSet_stepDegBound_pair measurable_const measurable_id).compl
  have hdeg_jump : ∀ {t : BGRWState} {z v : ℕ}, (t.jumpTo z).degNat v = t.degNat v := by
    intro t z v; by_cases hz : z ∈ t.verts
    · rw [t.jumpTo_of_mem hz, BGRWState.degNat_moveTo]
    · simp [BGRWState.jumpTo_def, hz]
  have hleaf : ∀ z ∈ s.addLeafAtPos.neighborFinsetNat s.posNat,
      StepDegBound s (s.addLeafAtPos.jumpTo z) := fun z _ ↦ by
    refine ⟨by rw [BGRWState.verts_jumpTo, s.verts_addLeafAtPos]; exact subset_insert _ _,
      by rw [BGRWState.verts_jumpTo, s.verts_addLeafAtPos], fun v ↦ ?_⟩
    rw [hdeg_jump]
    by_cases hvm : v = s.freshVertex
    · subst hvm; rw [s.degNat_addLeafAtPos_freshVertex]; omega
    · by_cases hvp : v = s.posNat
      · subst hvp; rw [s.degNat_addLeafAtPos_posNat, ← BGRWState.degAtPos_def]; simp
      · rw [s.degNat_addLeafAtPos_of_ne hvm hvp]; simp [hvp]
  rw [← lintegral_indicator_one hm, lintegral_bgrwKernel,
    Finset.sum_eq_zero fun z hz ↦ by simp [Bad, hleaf z hz], zero_add]
  split_ifs
  · simp [Bad, show StepDegBound s s from ⟨Subset.rfl, subset_insert _ _, fun v ↦ by omega⟩]
  · exact Finset.sum_eq_zero fun z _ ↦ by
      have hs : StepDegBound s (s.jumpTo z) :=
        ⟨by simp, by simp [subset_insert], fun v ↦ by rw [hdeg_jump]; omega⟩
      simp [Bad, hs]

private lemma ae_bgrwStateLaw_stepDegBound (s₀ : BGRWState) (p : ℝ) :
    ∀ᵐ ω ∂bgrwStateLaw s₀ p, ω 0 = s₀ ∧ ∀ t : ℕ, StepDegBound (ω t) (ω (t + 1)) := by
  let B : Set (ℕ → BGRWState) := {η | ¬StepDegBound (η 0) (η 1)}
  have hB : MeasurableSet B :=
    (measurableSet_stepDegBound_pair (measurable_pi_apply 0) (measurable_pi_apply 1)).compl
  have h01 : ∀ s : BGRWState, bgrwStateLaw s p B = 0 := fun s ↦ by
    let C : Set BGRWState := {s' | ¬StepDegBound s s'}
    have hC : MeasurableSet C :=
      (measurableSet_stepDegBound_pair measurable_const measurable_id).compl
    have hae : B =ᵐ[bgrwStateLaw s p] (univ ∩ (fun η ↦ η 1) ⁻¹' C) := by
      filter_upwards [bgrwStateLaw_ae_zero s p] with η hη; simp [B, C, hη]
    rw [measure_congr hae, bgrwStateLaw_def,
      bgrwLaw_inter_eval_succ (Measure.dirac s) p 0 .univ hC, Measure.restrict_univ,
      ← bgrwStateLaw_def, lintegral_congr_ae (g := fun _ ↦ 0) (by
        filter_upwards [bgrwStateLaw_ae_zero s p] with η hη
        rw [hη]; exact bgrwKernel_not_stepDegBound p s), lintegral_zero]
  have hall : ∀ᵐ ω ∂bgrwStateLaw s₀ p, ∀ t : ℕ, StepDegBound (ω t) (ω (t + 1)) := by
    rw [ae_all_iff]; intro t
    rw [ae_iff, show {ω : ℕ → BGRWState | ¬StepDegBound (ω t) (ω (t + 1))} =
        univ ∩ (fun ω k ↦ ω (t + k)) ⁻¹' B by ext ω; simp [B], bgrwStateLaw_def,
      bgrwLaw_inter_shift_eq_setLIntegral (Measure.dirac s₀) p t .univ hB, Measure.restrict_univ]
    simp_rw [h01]; exact lintegral_zero
  filter_upwards [bgrwStateLaw_ae_zero s₀ p, hall] with ω h0 ht using ⟨h0, ht⟩

private noncomputable def visitCountBefore (y t : ℕ) (ω : ℕ → BGRWState) : ℕ :=
  ((Finset.range t).filter fun r ↦ (ω r).posNat = y).card

private lemma visitCountBefore_zero (y : ℕ) (ω : ℕ → BGRWState) :
    visitCountBefore y 0 ω = 0 := by
  simp [visitCountBefore]

private lemma visitCountBefore_succ (y t : ℕ) (ω : ℕ → BGRWState) :
    visitCountBefore y (t + 1) ω =
      visitCountBefore y t ω + if (ω t).posNat = y then 1 else 0 := by
  classical
  simp only [visitCountBefore, Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

private lemma visitCountBefore_le_visitCountUpTo {y t n : ℕ} (htn : t ≤ n)
    (ω : ℕ → BGRWState) : visitCountBefore y t ω ≤ visitCountUpTo y n ω := by
  classical
  rw [visitCountBefore, visitCountUpTo_def]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (by omega)))

private lemma finite_stepDegBound_inv {s₀ : BGRWState} (hs₀ : IsFiniteBGRW s₀)
    (hs₀_fin : s₀.verts.Finite) {ω : ℕ → BGRWState} (h0 : ω 0 = s₀)
    (hstep : ∀ t : ℕ, StepDegBound (ω t) (ω (t + 1))) :
    ∀ t : ℕ, s₀.verts ⊆ (ω t).verts ∧ (ω t).verts.Finite ∧
      ((ω t).verts ⊆ (hs₀_fin.toFinset ∪ Finset.range (hs₀_fin.toFinset.card + t) : Finset ℕ)) ∧
      (∀ (hfin : (ω t).verts.Finite), (hfin.toFinset \ hs₀_fin.toFinset).card ≤ t) ∧
      ∀ v : ℕ, (ω t).degNat v ≤ max s₀.maxDeg 1 + visitCountBefore v t ω := by
  intro t
  induction t with
  | zero =>
    refine ⟨by rw [h0], by rw [h0]; exact hs₀_fin, fun u hu ↦ ?_, fun hfin ↦ ?_, fun v ↦ ?_⟩
    · rw [h0] at hu
      exact Finset.mem_coe.mpr (Finset.mem_union_left _ (hs₀_fin.mem_toFinset.mpr hu))
    · have hsub : hfin.toFinset ⊆ hs₀_fin.toFinset := fun u hu ↦
        hs₀_fin.mem_toFinset.mpr (by have := hfin.mem_toFinset.mp hu; rwa [h0] at this)
      rw [Finset.sdiff_eq_empty_iff_subset.mpr hsub, Finset.card_empty]
    · rw [h0, visitCountBefore_zero]; by_cases hv : v ∈ s₀.verts
      · have := s₀.degNat_le_maxDeg hs₀ hv; omega
      · rw [s₀.degNat_of_not_mem hv]; omega
  | succ t ih =>
    rcases ih with ⟨hsub0, hfin_t, hV_t, hcard_new, hdeg_t⟩
    rcases hstep t with ⟨ht_sub, ht_ins, ht_deg⟩
    have hfin_succ : (ω (t + 1)).verts.Finite :=
      ((Finset.finite_toSet _).subset hV_t).insert (ω t).freshVertex |>.subset ht_ins
    have hfresh_lt : (ω t).freshVertex < hs₀_fin.toFinset.card + t + 1 := by
      by_contra! hge
      let R := Finset.range (hs₀_fin.toFinset.card + t + 1)
      have hR_sub : R ⊆ hfin_t.toFinset := fun u hu ↦
        hfin_t.mem_toFinset.mpr
          ((ω t).mem_verts_of_lt_freshVertex ((Finset.mem_range.mp hu).trans_le hge))
      have hdiff_sub : R \ hs₀_fin.toFinset ⊆ hfin_t.toFinset \ hs₀_fin.toFinset :=
        Finset.sdiff_subset_sdiff hR_sub Subset.rfl
      have hc1 : (R \ hs₀_fin.toFinset).card ≤ t :=
        (Finset.card_le_card hdiff_sub).trans (hcard_new hfin_t)
      have hc2 : hs₀_fin.toFinset.card + t + 1 ≤
          (R \ hs₀_fin.toFinset).card + hs₀_fin.toFinset.card :=
        (Finset.card_range _).symm.trans_le Finset.card_le_card_sdiff_add_card
      omega
    refine ⟨hsub0.trans ht_sub, hfin_succ, fun u hu ↦ ?_, fun hfin' ↦ ?_, fun v ↦ ?_⟩
    · rcases ht_ins hu with rfl | hu_t
      · exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_range.mpr hfresh_lt))
      · have := hV_t hu_t
        rcases Finset.mem_union.mp (Finset.mem_coe.mp this) with h1 | h2
        · exact Finset.mem_coe.mpr (Finset.mem_union_left _ h1)
        · exact Finset.mem_coe.mpr
            (Finset.mem_union_right _
              (Finset.mem_range.mpr (by rw [Finset.mem_range] at h2; omega)))
    · have hsub_ins : hfin'.toFinset \ hs₀_fin.toFinset ⊆
          insert (ω t).freshVertex (hfin_t.toFinset \ hs₀_fin.toFinset) := by
        intro u hu
        rcases Finset.mem_sdiff.mp hu with ⟨hu1, hu0⟩
        rcases ht_ins (hfin'.mem_toFinset.mp hu1) with rfl | hu_t
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem
            (Finset.mem_sdiff.mpr ⟨hfin_t.mem_toFinset.mpr hu_t, hu0⟩)
      exact (Finset.card_le_card hsub_ins).trans
        ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right (hcard_new hfin_t) 1))
    · have h1 := ht_deg v
      have h2 := hdeg_t v
      rw [visitCountBefore_succ]
      split_ifs with hpos
      · subst hpos; simp at h1; omega
      · simp [Ne.symm hpos] at h1; omega

private lemma bgrwStateLaw_real_visitCountUpTo_ge_le {p C₀ β : ℝ} (hC₀ : 0 < C₀)
    (hvc : ∀ (s : BGRWState) {y : ℕ}, y ∈ s.verts → ∀ k : ℕ,
      (bgrwStateLaw s p).real {ω | (k : ℕ∞) ≤ visitCount y ω} ≤ C₀ * Real.exp (-β * (k : ℝ)))
    (s₀ : BGRWState) (v n m : ℕ) (hm : 1 ≤ m) :
    (bgrwStateLaw s₀ p).real {ω | m ≤ visitCountUpTo v n ω} ≤ C₀ * Real.exp (-β * (m : ℝ)) := by
  classical
  let P := bgrwStateLaw s₀ p
  let A : Set (ℕ → BGRWState) := {ω | ∃ t ≤ n, (ω t).posNat = v}
  have hA_m : MeasurableSet A := by
    rw [show A = ⋃ t ∈ Finset.range (n + 1), {ω : ℕ → BGRWState | (ω t).posNat = v} by
      ext ω; simp [A]]
    exact Finset.measurableSet_biUnion _ fun t _ ↦
      (measurable_posNat.comp (measurable_pi_apply t)) (measurableSet_singleton v)
  let τ : (ℕ → BGRWState) → ℕ := fun ω ↦
    if h : ω ∈ A then Nat.find h else n + 1
  have hτ_eq_find : ∀ {ω} (h : ω ∈ A), τ ω = Nat.find h := fun h ↦ by
    dsimp only [τ]; split_ifs; rfl
  have hτ_filt : ∀ t : ℕ, MeasurableSet[bgrwFiltration t] (A ∩ {ω | τ ω = t}) := fun t ↦ by
    have hmeas_r : ∀ r ≤ t, Measurable[bgrwFiltration t] (fun ω : ℕ → BGRWState ↦ (ω r).posNat) :=
      fun r hr ↦ measurable_posNat.comp
        (Measurable.of_comap_le (bgrwFiltration_eq_iSup t ▸ le_iSup₂_of_le r hr le_rfl))
    rcases le_or_gt t n with htn | htn
    · have heq : A ∩ {ω | τ ω = t} =
          {ω : ℕ → BGRWState | (ω t).posNat = v} ∩
            ⋂ r ∈ Finset.range t, {ω : ℕ → BGRWState | (ω r).posNat ≠ v} := by
        ext ω; simp only [mem_inter_iff, mem_ofPred_eq, mem_iInter, Finset.mem_range]
        constructor
        · rintro ⟨hex, hτ⟩
          rw [hτ_eq_find hex] at hτ
          have hspec := Nat.find_spec hex
          refine ⟨hτ ▸ hspec.2, fun u hut hvu ↦ ?_⟩
          exact Nat.find_min hex (by omega : u < Nat.find hex) ⟨by omega, hvu⟩
        · rintro ⟨htv, hprev⟩
          have hex : ω ∈ A := ⟨t, htn, htv⟩
          refine ⟨hex, ?_⟩
          rw [hτ_eq_find hex]
          exact le_antisymm (Nat.find_min' hex ⟨htn, htv⟩)
            (le_of_not_gt fun hlt ↦ hprev _ hlt (Nat.find_spec hex).2)
      rw [heq]
      refine @MeasurableSet.inter _ (bgrwFiltration t) _ _
        ((hmeas_r t le_rfl) (measurableSet_singleton v))
        (@Finset.measurableSet_biInter _ _ (bgrwFiltration t) _ _ fun r hr ↦
          ((hmeas_r r (Finset.mem_range.mp hr).le) (measurableSet_singleton v)).compl)
    · have heq : A ∩ {ω | τ ω = t} = ∅ := by
        ext ω; simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        rintro hex hτ
        rw [hτ_eq_find hex] at hτ
        have hle := (Nat.find_spec hex).1
        omega
      rw [heq]; exact @MeasurableSet.empty _ (bgrwFiltration t)
  let B : Set (ℕ → BGRWState) := {η | (m : ℕ∞) ≤ visitCount v η}
  have hB : MeasurableSet B := measurableSet_le_visitCount v m
  have hsub : {ω : ℕ → BGRWState | m ≤ visitCountUpTo v n ω} ⊆
      A ∩ {ω | (fun k ↦ ω (τ ω + k)) ∈ B} := fun ω hω ↦ by
    have hpos : 0 < visitCountUpTo v n ω := Nat.lt_of_lt_of_le (Nat.succ_pos 0) (hm.trans hω)
    have hex : ∃ t ∈ Finset.range (n + 1), (ω t).posNat = v := by
      rw [visitCountUpTo_def, Finset.card_pos] at hpos
      obtain ⟨t, ht⟩ := hpos; exact ⟨t, (Finset.mem_filter.mp ht).1, (Finset.mem_filter.mp ht).2⟩
    obtain ⟨t, ht, htv⟩ := hex
    have hA : ω ∈ A := ⟨t, Nat.lt_succ_iff.mp (Finset.mem_range.mp ht), htv⟩
    have hnone : ∀ r < τ ω, (ω r).posNat ≠ v := fun r hr hrv ↦ by
      rw [hτ_eq_find hA] at hr
      exact Nat.find_min hA hr ⟨(Nat.find_spec hA).1.trans' hr.le, hrv⟩
    have hle := visitCountUpTo_le_visitCount_shift (n := n) hnone
    exact ⟨hA, le_trans (by exact_mod_cast hω) hle⟩
  have hmark := bgrwLaw_real_inter_shift_stopping_nat (Measure.dirac s₀) p hτ_filt hB
  rw [← bgrwStateLaw_def] at hmark
  have hle_P : P.real {ω | m ≤ visitCountUpTo v n ω} ≤
      ∫ ω in A, (bgrwStateLaw (ω (τ ω)) p).real B ∂P :=
    (measureReal_mono hsub (measure_ne_top P _)).trans_eq hmark
  have hint_bnd : ∀ ω ∈ A, (bgrwStateLaw (ω (τ ω)) p).real B ≤ C₀ * Real.exp (-β * (m : ℝ)) := by
    intro ω hω
    have hpos : (ω (τ ω)).posNat = v := by
      rw [hτ_eq_find hω]; exact (Nat.find_spec hω).2
    exact hvc (ω (τ ω)) (hpos ▸ (ω (τ ω)).posNat_mem_verts) m
  have hmeas_s : Measurable (fun s : BGRWState ↦ (bgrwStateLaw s p).real B) := by
    have heq : (fun s : BGRWState ↦ bgrwStateLaw s p B) =
        fun s ↦ (bgrwKernel p).markovChainKernel s B :=
      funext fun s ↦ by simp [bgrwStateLaw_def, bgrwLaw_def]
    exact (heq ▸ Kernel.measurable_coe _ hB).ennreal_toReal
  have hωτ_meas : Measurable (fun ω : ℕ → BGRWState ↦ ω (τ ω)) := by
    have hτ_m : Measurable τ := by
      refine measurable_to_countable' fun t ↦ ?_
      by_cases htn : t = n + 1
      · subst htn
        rw [show τ ⁻¹' {n + 1} = Aᶜ by
          ext ω; by_cases hA : ω ∈ A
          · simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, hA, not_true_eq_false,
              iff_false]
            rw [hτ_eq_find hA]; exact (Nat.lt_succ_iff.mpr (Nat.find_spec hA).1).ne
          · have hτ : τ ω = n + 1 := by dsimp only [τ]; split_ifs; rfl
            simp [hτ, hA]]
        exact hA_m.compl
      · rw [show τ ⁻¹' {t} = A ∩ {ω | τ ω = t} by
          ext ω; simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_ofPred_eq]
          refine ⟨fun h ↦ ⟨?_, h⟩, fun ⟨_, h⟩ ↦ h⟩
          by_contra hno
          have hτ : τ ω = n + 1 := by dsimp only [τ]; split_ifs; rfl
          exact htn (h.symm.trans hτ)]
        exact bgrwFiltration.le t _ (hτ_filt t)
    intro S hS
    rw [show (fun ω : ℕ → BGRWState ↦ ω (τ ω)) ⁻¹' S =
        ⋃ t : ℕ, {ω | τ ω = t} ∩ (fun ω : ℕ → BGRWState ↦ ω t) ⁻¹' S by
      ext ω; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨τ ω, rfl, h⟩, fun ⟨t, ht, h⟩ ↦ ht ▸ h⟩]
    exact MeasurableSet.iUnion fun t ↦
      (hτ_m (measurableSet_singleton t)).inter ((measurable_pi_apply t) hS)
  have hmeas_int : Integrable (fun ω ↦ (bgrwStateLaw (ω (τ ω)) p).real B) (P.restrict A) :=
    Integrable.of_bound (hmeas_s.comp hωτ_meas).aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have hint_mono : ∫ ω in A, (bgrwStateLaw (ω (τ ω)) p).real B ∂P ≤
      ∫ _ in A, (C₀ * Real.exp (-β * (m : ℝ))) ∂P := by
    refine setIntegral_mono_on hmeas_int (integrable_const _) hA_m fun ω hω ↦ hint_bnd ω hω
  have hset_const : ∫ _ in A, (C₀ * Real.exp (-β * (m : ℝ))) ∂P =
      P.real A * (C₀ * Real.exp (-β * (m : ℝ))) := by
    rw [setIntegral_const, smul_eq_mul]
  exact hle_P.trans (hint_mono.trans (hset_const ▸ mul_le_of_le_one_left (by positivity)
    measureReal_le_one))

/-- **Lemma 5.3 (`arXiv:1709.10506`, `\label{lem:degreetail}`)**, uniform-in-`p ∈ [p₀, 1]` form on
`BGRWState`. -/
theorem exists_sum_degAtPos_ge_le_uniform {p₀ : ℝ} (hp₀ : 0 < p₀) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ {p : ℝ}, p₀ ≤ p → p ≤ 1 →
      ∀ (s₀ : BGRWState), IsFiniteBGRW s₀ → ∀ {n k : ℕ}, 1 ≤ n → 1 ≤ k →
        ∑ t ∈ Finset.range (n + 1), (bgrwStateLaw s₀ p).real {ω | k ≤ (ω t).degAtPos} ≤
          C * ((n : ℝ) + (s₀.verts.ncard : ℝ)) *
            Real.exp (α * ((s₀.maxDeg : ℝ) - (k : ℝ))) := by
  by_cases hp₁ : p₀ ≤ 1
  · obtain ⟨C₀, β, hC₀, hβ, hvc⟩ := exists_visitCount_ge_le_uniform hp₀ hp₁
    let α : ℝ := β / 2
    have hα : 0 < α := by positivity
    let r₀ : ℝ := Real.exp (-α)
    have hr₀_pos : 0 < r₀ := Real.exp_pos _
    let S_m : ℝ := ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * r₀ ^ m
    have hS_m_summ : Summable (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * r₀ ^ m) := by
      let u : ℝ := Real.exp (-α / 2)
      have hu_pos : 0 < u := Real.exp_pos _
      have hu_lt1 : u < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have hle : ∀ m : ℕ, ((m + 1 : ℕ) : ℝ) * r₀ ^ m ≤ (2 / α * Real.exp (α / 2)) * u ^ m :=
        fun m ↦ by
        have hlin : (α / 2) * ((m + 1 : ℕ) : ℝ) ≤ Real.exp ((α / 2) * ((m + 1 : ℕ) : ℝ)) := by
          linarith [Real.add_one_le_exp ((α / 2) * ((m + 1 : ℕ) : ℝ))]
        have hm_le : ((m + 1 : ℕ) : ℝ) ≤ (2 / α) * Real.exp ((α / 2) * (m : ℝ) + α / 2) := by
          have := mul_le_mul_of_nonneg_left hlin (by positivity : 0 ≤ 2 / α)
          have heq : (2 / α) * ((α / 2) * ((m + 1 : ℕ) : ℝ)) = ((m + 1 : ℕ) : ℝ) := by
            have : α ≠ 0 := hα.ne'; field_simp
          rw [heq] at this; refine this.trans_eq ?_; congr 2; push_cast; ring
        have hur : Real.exp ((α / 2) * (m : ℝ)) * r₀ ^ m = u ^ m := by
          rw [show r₀ ^ m = Real.exp (-α * (m : ℝ)) by
              rw [show r₀ = Real.exp (-α) from rfl, ← Real.exp_nat_mul]; ring_nf,
            show u ^ m = Real.exp ((-α / 2) * (m : ℝ)) by
              rw [show u = Real.exp (-α / 2) from rfl, ← Real.exp_nat_mul]; ring_nf,
            ← Real.exp_add]
          congr 1; ring
        have h1 := mul_le_mul_of_nonneg_right hm_le (by positivity : 0 ≤ r₀ ^ m)
        have h2 : (2 / α) * Real.exp ((α / 2) * (m : ℝ) + α / 2) * r₀ ^ m =
            (2 / α * Real.exp (α / 2)) * u ^ m := by
          calc (2 / α) * Real.exp ((α / 2) * (m : ℝ) + α / 2) * r₀ ^ m
              = (2 / α * Real.exp (α / 2)) * (Real.exp ((α / 2) * (m : ℝ)) * r₀ ^ m) := by
                rw [Real.exp_add]; ring
            _ = (2 / α * Real.exp (α / 2)) * u ^ m := by rw [hur]
        exact h1.trans_eq h2
      exact .of_nonneg_of_le (fun _ ↦ by positivity) hle
        ((summable_geometric_of_lt_one hu_pos.le hu_lt1).mul_left _)
    have hS_m_pos : 0 < S_m := by
      have h0 : (0 : ℝ) < ((0 + 1 : ℕ) : ℝ) * r₀ ^ 0 := by norm_num
      exact h0.trans_le (hS_m_summ.le_tsum 0 fun _ _ ↦ by positivity)
    let M₀ : ℝ := C₀ * (1 + S_m)
    let C : ℝ := max (2 * Real.exp α * M₀) (Real.exp α)
    have hC_pos : 0 < C := lt_of_lt_of_le (Real.exp_pos α) (le_max_right _ _)
    refine ⟨C, α, hC_pos, hα, fun {p} hp_ge hp1 s₀ hs₀ {n k} hn hk ↦ ?_⟩
    have hs₀_fin : s₀.verts.Finite := isFiniteBGRW_iff.mp hs₀
    let P := bgrwStateLaw s₀ p
    let F_n : Finset ℕ := hs₀_fin.toFinset ∪ Finset.range (hs₀_fin.toFinset.card + n)
    have hF_card : (F_n.card : ℝ) ≤ 2 * ((n : ℝ) + (s₀.verts.ncard : ℝ)) := by
      have h1 : F_n.card ≤ hs₀_fin.toFinset.card + (hs₀_fin.toFinset.card + n) :=
        (Finset.card_union_le _ _).trans (by rw [Finset.card_range])
      have h2 : hs₀_fin.toFinset.card = s₀.verts.ncard :=
        (Set.ncard_eq_toFinset_card s₀.verts hs₀_fin).symm
      exact_mod_cast (by omega : F_n.card ≤ 2 * (n + s₀.verts.ncard))
    have hae_inv : ∀ᵐ ω ∂P, ∀ t ≤ n, (ω t).posNat ∈ F_n ∧
        (ω t).degAtPos ≤ s₀.maxDeg + 1 + visitCountUpTo (ω t).posNat n ω := by
      filter_upwards [ae_bgrwStateLaw_stepDegBound s₀ p] with ω ⟨h0, hstep⟩ t htn
      have hinv := finite_stepDegBound_inv hs₀ hs₀_fin h0 hstep t
      refine ⟨?_, ?_⟩
      · have hu := hinv.2.2.1 (ω t).posNat_mem_verts
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hu) with h1 | h2
        · exact Finset.mem_union_left _ h1
        · exact Finset.mem_union_right _
            (Finset.mem_range.mpr (by rw [Finset.mem_range] at h2; omega))
      · have h1 := hinv.2.2.2.2 (ω t).posNat
        have h2 := visitCountBefore_le_visitCountUpTo (y := (ω t).posNat) htn ω
        rw [BGRWState.degAtPos_def]; omega
    let ev_v (v : ℕ) : (ℕ → BGRWState) → ℝ :=
      fun ω ↦ (visitCountUpTo v n ω : ℝ) * Real.exp (α * (visitCountUpTo v n ω : ℝ))
    have hev_meas : ∀ v : ℕ, Measurable (ev_v v) := fun v ↦
      ((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp (measurable_visitCountUpTo v n)).mul
        (Real.measurable_exp.comp (measurable_const.mul
          ((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp
            (measurable_visitCountUpTo v n))))
    have hev_int : ∀ v : ℕ, Integrable (ev_v v) P := fun v ↦
      Integrable.of_bound (hev_meas v).aestronglyMeasurable
        (((n + 1 : ℕ) : ℝ) * Real.exp (α * ((n + 1 : ℕ) : ℝ))) (ae_of_all _ fun ω ↦ by
          have hle : visitCountUpTo v n ω ≤ n + 1 := visitCountUpTo_le_add_one v n ω
          have hle_r : (visitCountUpTo v n ω : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hle
          rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp only [ev_v]; positivity)]
          exact mul_le_mul hle_r (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle_r hα.le))
            (Real.exp_pos _).le (by positivity))
    have hsum_ev_bound : ∀ v : ℕ, ∫ ω, ev_v v ω ∂P ≤ M₀ := fun v ↦ by
      let g : ℕ → (ℕ → BGRWState) → ℝ := fun m ω ↦
        if visitCountUpTo v n ω = m + 1 then
          ((m + 1 : ℕ) : ℝ) * Real.exp (α * ((m + 1 : ℕ) : ℝ)) else 0
      have hg_meas : ∀ m, Measurable (g m) := fun m ↦
        Measurable.ite ((measurable_visitCountUpTo v n) (measurableSet_singleton (m + 1)))
          measurable_const measurable_const
      have hpt : ∀ ω, ev_v v ω = ∑ m ∈ Finset.range (n + 1), g m ω := fun ω ↦ by
        rcases Nat.eq_zero_or_pos (visitCountUpTo v n ω) with hz | hpos
        · simp [ev_v, g, hz]
        · have hle : visitCountUpTo v n ω ≤ n + 1 := visitCountUpTo_le_add_one v n ω
          let m₀ := visitCountUpTo v n ω - 1
          have hm₀_lt : m₀ ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
          have hm₀_eq : visitCountUpTo v n ω = m₀ + 1 := by omega
          rw [Finset.sum_eq_single m₀]
          · simp [ev_v, g, hm₀_eq]
          · intro b _ hne
            dsimp only [g]; rw [ite_eq_right_iff]; intro heq; omega
          · intro hnot; exact absurd hm₀_lt hnot
      have hint_g : ∀ m ∈ Finset.range (n + 1), ∫ ω, g m ω ∂P ≤
          C₀ * (((m + 1 : ℕ) : ℝ) * r₀ ^ m) := fun m _ ↦ by
        have hg_eq : g m = ({ω : ℕ → BGRWState | visitCountUpTo v n ω = m + 1}).indicator
            (fun _ ↦ ((m + 1 : ℕ) : ℝ) * Real.exp (α * ((m + 1 : ℕ) : ℝ))) := by
          funext ω; rw [Set.indicator_apply]; rfl
        have hgm_m : MeasurableSet {ω : ℕ → BGRWState | visitCountUpTo v n ω = m + 1} :=
          (measurable_visitCountUpTo v n) (measurableSet_singleton (m + 1))
        rw [hg_eq, integral_indicator_const _ hgm_m, smul_eq_mul, mul_comm]
        have hpm : P.real {ω | visitCountUpTo v n ω = m + 1} ≤
            C₀ * Real.exp (-β * ((m + 1 : ℕ) : ℝ)) :=
          (measureReal_mono (fun _ h' ↦ le_of_eq (Eq.symm h')) (measure_ne_top _ _)).trans
            (bgrwStateLaw_real_visitCountUpTo_ge_le hC₀ (fun s {_} hy k ↦ hvc hp_ge hp1 s hy k)
              s₀ v n (m + 1) (Nat.succ_pos m))
        have hexp_split : Real.exp (α * ((m + 1 : ℕ) : ℝ)) * Real.exp (-β * ((m + 1 : ℕ) : ℝ)) ≤
            r₀ ^ m := by
          have hβ2 : β = 2 * α := by dsimp only [α]; ring
          have hr₀_pow : r₀ ^ m = Real.exp (-α * (m : ℝ)) := by
            rw [show r₀ = Real.exp (-α) from rfl, ← Real.exp_nat_mul]; ring_nf
          rw [← Real.exp_add, hr₀_pow, hβ2, Real.exp_le_exp]
          push_cast; linarith
        calc ((m + 1 : ℕ) : ℝ) * Real.exp (α * ((m + 1 : ℕ) : ℝ)) *
                P.real {ω | visitCountUpTo v n ω = m + 1}
            ≤ ((m + 1 : ℕ) : ℝ) * Real.exp (α * ((m + 1 : ℕ) : ℝ)) *
                (C₀ * Real.exp (-β * ((m + 1 : ℕ) : ℝ))) :=
                mul_le_mul_of_nonneg_left hpm (by positivity)
          _ = C₀ * (((m + 1 : ℕ) : ℝ) *
                (Real.exp (α * ((m + 1 : ℕ) : ℝ)) * Real.exp (-β * ((m + 1 : ℕ) : ℝ)))) := by ring
          _ ≤ C₀ * (((m + 1 : ℕ) : ℝ) * r₀ ^ m) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_split (by positivity))
                  hC₀.le
      have hsum_int : ∫ ω, ev_v v ω ∂P = ∑ m ∈ Finset.range (n + 1), ∫ ω, g m ω ∂P := by
        simp_rw [hpt]
        exact integral_finsetSum _ fun m _ ↦ Integrable.of_bound (hg_meas m).aestronglyMeasurable
          (((m + 1 : ℕ) : ℝ) * Real.exp (α * ((m + 1 : ℕ) : ℝ))) (ae_of_all _ fun ω ↦ by
            dsimp only [g]; split_ifs
            · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            · simp only [norm_zero]; positivity)
      rw [hsum_int]
      calc ∑ m ∈ Finset.range (n + 1), ∫ ω, g m ω ∂P
          ≤ ∑ m ∈ Finset.range (n + 1), C₀ * (((m + 1 : ℕ) : ℝ) * r₀ ^ m) :=
              Finset.sum_le_sum hint_g
        _ = C₀ * ∑ m ∈ Finset.range (n + 1), ((m + 1 : ℕ) : ℝ) * r₀ ^ m :=
              (Finset.mul_sum _ _ _).symm
        _ ≤ C₀ * S_m := mul_le_mul_of_nonneg_left
              (hS_m_summ.sum_le_tsum (Finset.range (n + 1)) fun _ _ ↦ by positivity) hC₀.le
        _ ≤ M₀ := by dsimp only [M₀]; nlinarith [hC₀.le]
    have hsum_step : ∀ t ∈ Finset.range (n + 1), P.real {ω | k ≤ (ω t).degAtPos} ≤
        Real.exp (α * ((s₀.maxDeg + 1 : ℕ) : ℝ) - α * (k : ℝ)) *
          ∑ v ∈ F_n, ∫ ω,
            ({ω' : ℕ → BGRWState | (ω' t).posNat = v}.indicator (fun _ ↦ (1 : ℝ)) ω) *
              Real.exp (α * (visitCountUpTo v n ω : ℝ)) ∂P := fun t ht ↦ by
      have htn : t ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      have hmeas_ind : ∀ v : ℕ, Measurable (fun ω : ℕ → BGRWState ↦
          ({ω' : ℕ → BGRWState | (ω' t).posNat = v}.indicator (fun _ ↦ (1 : ℝ)) ω) *
            Real.exp (α * (visitCountUpTo v n ω : ℝ))) := fun v ↦
        ((measurable_const.indicator ((measurable_posNat.comp (measurable_pi_apply t))
          (measurableSet_singleton v)))).mul (Real.measurable_exp.comp (measurable_const.mul
          ((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp
            (measurable_visitCountUpTo v n))))
      have hint_v : ∀ v : ℕ, Integrable (fun ω : ℕ → BGRWState ↦
          ({ω' : ℕ → BGRWState | (ω' t).posNat = v}.indicator (fun _ ↦ (1 : ℝ)) ω) *
            Real.exp (α * (visitCountUpTo v n ω : ℝ))) P := fun v ↦
        Integrable.of_bound (hmeas_ind v).aestronglyMeasurable (Real.exp (α * ((n + 1 : ℕ) : ℝ)))
          (ae_of_all _ fun ω ↦ by
            have hle_r : (visitCountUpTo v n ω : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
              exact_mod_cast visitCountUpTo_le_add_one v n ω
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
              (indicator_nonneg (fun _ _ ↦ zero_le_one) _) (Real.exp_pos _).le)]
            calc _ ≤ 1 * Real.exp (α * (visitCountUpTo v n ω : ℝ)) := mul_le_mul_of_nonneg_right
                    (by rw [Set.indicator_apply]; split_ifs <;> norm_num) (Real.exp_pos _).le
              _ ≤ Real.exp (α * ((n + 1 : ℕ) : ℝ)) := by
                    rw [one_mul]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle_r hα.le))
      have hdeg_m : MeasurableSet {ω : ℕ → BGRWState | k ≤ (ω t).degAtPos} :=
        (measurable_degAtPos.comp (measurable_pi_apply t))
          (MeasurableSet.of_discrete (s := {d | k ≤ d}))
      have hint_lhs : Integrable
          ({ω : ℕ → BGRWState | k ≤ (ω t).degAtPos}.indicator (fun _ ↦ (1 : ℝ))) P :=
        (integrable_const (1 : ℝ)).indicator hdeg_m
      have hpt_ae : ({ω : ℕ → BGRWState | k ≤ (ω t).degAtPos}.indicator (fun _ ↦ (1 : ℝ))) ≤ᵐ[P]
          fun ω ↦ Real.exp (α * ((s₀.maxDeg + 1 : ℕ) : ℝ) - α * (k : ℝ)) *
            ∑ v ∈ F_n, ({ω' : ℕ → BGRWState | (ω' t).posNat = v}.indicator (fun _ ↦ (1 : ℝ)) ω) *
              Real.exp (α * (visitCountUpTo v n ω : ℝ)) := by
        filter_upwards [hae_inv] with ω hinv
        obtain ⟨hmem, hdeg⟩ := hinv t htn
        by_cases hk_deg : k ≤ (ω t).degAtPos
        · rw [indicator_of_mem hk_deg]
          have hexp_le : (1 : ℝ) ≤ Real.exp (α * ((s₀.maxDeg + 1 : ℕ) : ℝ) - α * (k : ℝ)) *
              Real.exp (α * (visitCountUpTo (ω t).posNat n ω : ℝ)) := by
            rw [← Real.exp_add, Real.one_le_exp_iff]
            have hcast :
                (k : ℝ) ≤ ((s₀.maxDeg + 1 : ℕ) : ℝ) + (visitCountUpTo (ω t).posNat n ω : ℝ) := by
              exact_mod_cast (hk_deg.trans hdeg)
            nlinarith [hα]
          have hsing := Finset.single_le_sum (f := fun v ↦
              ({ω' : ℕ → BGRWState | (ω' t).posNat = v}.indicator (fun _ ↦ (1 : ℝ)) ω) *
                Real.exp (α * (visitCountUpTo v n ω : ℝ)))
            (fun _ _ ↦ mul_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _) (Real.exp_pos _).le)
            hmem
          have hmem_v : ω ∈ {ω' : ℕ → BGRWState | (ω' t).posNat = (ω t).posNat} := rfl
          rw [indicator_of_mem hmem_v, one_mul] at hsing
          exact hexp_le.trans (mul_le_mul_of_nonneg_left hsing (Real.exp_pos _).le)
        · rw [indicator_of_notMem hk_deg]
          exact mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ ↦
            mul_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _) (Real.exp_pos _).le)
      have hint_rhs : Integrable (fun ω ↦ Real.exp (α * ((s₀.maxDeg + 1 : ℕ) : ℝ) - α * (k : ℝ)) *
          ∑ v ∈ F_n, ({ω' : ℕ → BGRWState | (ω' t).posNat = v}.indicator (fun _ ↦ (1 : ℝ)) ω) *
            Real.exp (α * (visitCountUpTo v n ω : ℝ))) P :=
        (integrable_finsetSum _ fun v _ ↦ hint_v v).const_mul _
      have hm_int := integral_mono_ae hint_lhs hint_rhs hpt_ae
      have hL_eq :
          ∫ ω, ({ω : ℕ → BGRWState | k ≤ (ω t).degAtPos}.indicator (fun _ ↦ (1 : ℝ)) ω) ∂P =
            P.real {ω | k ≤ (ω t).degAtPos} := by
        have h' : ({ω : ℕ → BGRWState | k ≤ (ω t).degAtPos}.indicator (fun _ ↦ (1 : ℝ))) =
            ({ω : ℕ → BGRWState | k ≤ (ω t).degAtPos}.indicator 1) := rfl
        simpa only [h'] using integral_indicator_one (μ := P) hdeg_m
      rw [hL_eq, integral_const_mul, integral_finsetSum _ fun v _ ↦ hint_v v] at hm_int
      exact hm_int
    have hsum_all : ∑ t ∈ Finset.range (n + 1), P.real {ω | k ≤ (ω t).degAtPos} ≤
        Real.exp (α * ((s₀.maxDeg + 1 : ℕ) : ℝ) - α * (k : ℝ)) * ∑ v ∈ F_n, ∫ ω, ev_v v ω ∂P := by
      have h1 := Finset.sum_le_sum hsum_step
      rw [← Finset.mul_sum, Finset.sum_comm] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun v _ ↦ ?_) (Real.exp_pos _).le)
      have hpt : ∀ ω : ℕ → BGRWState,
          (∑ t ∈ Finset.range (n + 1),
            ({ω' : ℕ → BGRWState | (ω' t).posNat = v}.indicator (fun _ ↦ (1 : ℝ)) ω) *
              Real.exp (α * (visitCountUpTo v n ω : ℝ))) = ev_v v ω := fun ω ↦ by
        classical
        rw [← Finset.sum_mul]
        have hcard_eq : (∑ t ∈ Finset.range (n + 1),
            ({ω' : ℕ → BGRWState | (ω' t).posNat = v}.indicator (fun _ ↦ (1 : ℝ)) ω)) =
            (visitCountUpTo v n ω : ℝ) := by
          rw [visitCountUpTo_def, Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          by_cases h : (ω t).posNat = v <;> simp [h]
        rw [hcard_eq]
      have hint_t : ∀ t ∈ Finset.range (n + 1), Integrable (fun ω : ℕ → BGRWState ↦
          ({ω' : ℕ → BGRWState | (ω' t).posNat = v}.indicator (fun _ ↦ (1 : ℝ)) ω) *
            Real.exp (α * (visitCountUpTo v n ω : ℝ))) P := fun t _ ↦ by
        have hm_ind : Measurable (fun ω : ℕ → BGRWState ↦
            ({ω' : ℕ → BGRWState | (ω' t).posNat = v}.indicator (fun _ ↦ (1 : ℝ)) ω) *
              Real.exp (α * (visitCountUpTo v n ω : ℝ))) :=
          (measurable_const.indicator ((measurable_posNat.comp (measurable_pi_apply t))
            (measurableSet_singleton v))).mul (Real.measurable_exp.comp (measurable_const.mul
            ((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp
              (measurable_visitCountUpTo v n))))
        refine Integrable.of_bound hm_ind.aestronglyMeasurable (Real.exp (α * ((n + 1 : ℕ) : ℝ)))
          (ae_of_all _ fun ω ↦ ?_)
        have hle_r : (visitCountUpTo v n ω : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
          exact_mod_cast visitCountUpTo_le_add_one v n ω
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
          (indicator_nonneg (fun _ _ ↦ zero_le_one) _) (Real.exp_pos _).le)]
        calc _ ≤ 1 * Real.exp (α * (visitCountUpTo v n ω : ℝ)) := mul_le_mul_of_nonneg_right
                (by rw [Set.indicator_apply]; split_ifs <;> norm_num) (Real.exp_pos _).le
          _ ≤ Real.exp (α * ((n + 1 : ℕ) : ℝ)) := by
                rw [one_mul]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle_r hα.le)
      rw [← integral_finsetSum _ hint_t]
      exact le_of_eq (integral_congr_ae (ae_of_all _ hpt))
    have hexp_adj : Real.exp (α * ((s₀.maxDeg + 1 : ℕ) : ℝ) - α * (k : ℝ)) =
        Real.exp α * Real.exp (α * ((s₀.maxDeg : ℝ) - (k : ℝ))) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    calc ∑ t ∈ Finset.range (n + 1), P.real {ω | k ≤ (ω t).degAtPos}
        ≤ Real.exp (α * ((s₀.maxDeg + 1 : ℕ) : ℝ) - α * (k : ℝ)) *
            ∑ v ∈ F_n, ∫ ω, ev_v v ω ∂P := hsum_all
      _ ≤ Real.exp (α * ((s₀.maxDeg + 1 : ℕ) : ℝ) - α * (k : ℝ)) *
            ∑ _ ∈ F_n, M₀ := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun v _ ↦ hsum_ev_bound v) (Real.exp_pos _).le
      _ = (Real.exp α * M₀) * (F_n.card : ℝ) * Real.exp (α * ((s₀.maxDeg : ℝ) - (k : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul, hexp_adj]; ring
      _ ≤ (Real.exp α * M₀) * (2 * ((n : ℝ) + (s₀.verts.ncard : ℝ))) *
            Real.exp (α * ((s₀.maxDeg : ℝ) - (k : ℝ))) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hF_card (by positivity)) (Real.exp_pos _).le
      _ ≤ C * ((n : ℝ) + (s₀.verts.ncard : ℝ)) * Real.exp (α * ((s₀.maxDeg : ℝ) - (k : ℝ))) := by
            have hC_ge : 2 * Real.exp α * M₀ ≤ C := le_max_left _ _
            have hnn : 0 ≤ ((n : ℝ) + (s₀.verts.ncard : ℝ)) *
                Real.exp (α * ((s₀.maxDeg : ℝ) - (k : ℝ))) := by positivity
            calc (Real.exp α * M₀) * (2 * ((n : ℝ) + (s₀.verts.ncard : ℝ))) *
                    Real.exp (α * ((s₀.maxDeg : ℝ) - (k : ℝ)))
                = (2 * Real.exp α * M₀) * (((n : ℝ) + (s₀.verts.ncard : ℝ)) *
                    Real.exp (α * ((s₀.maxDeg : ℝ) - (k : ℝ)))) := by ring
              _ ≤ C * (((n : ℝ) + (s₀.verts.ncard : ℝ)) *
                    Real.exp (α * ((s₀.maxDeg : ℝ) - (k : ℝ)))) :=
                  mul_le_mul_of_nonneg_right hC_ge hnn
              _ = C * ((n : ℝ) + (s₀.verts.ncard : ℝ)) *
                    Real.exp (α * ((s₀.maxDeg : ℝ) - (k : ℝ))) := by ring
  · exact ⟨1, 1, zero_lt_one, zero_lt_one, fun hp_ge hp1 ↦ absurd (hp_ge.trans hp1) hp₁⟩

/-- **Lemma 5.3 (`arXiv:1709.10506`, `\label{lem:degreetail}`)**, fixed-`p` on `BGRWState`. -/
theorem exists_sum_degAtPos_ge_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ (s₀ : BGRWState), IsFiniteBGRW s₀ →
      ∀ {n k : ℕ}, 1 ≤ n → 1 ≤ k →
        ∑ t ∈ Finset.range (n + 1), (bgrwStateLaw s₀ p).real {ω | k ≤ (ω t).degAtPos} ≤
          C * ((n : ℝ) + (s₀.verts.ncard : ℝ)) * Real.exp (α * ((s₀.maxDeg : ℝ) - (k : ℝ))) := by
  obtain ⟨C, α, hC, hα, h⟩ := exists_sum_degAtPos_ge_le_uniform hp0
  exact ⟨C, α, hC, hα, fun s₀ hs₀ {_ _} hn hk ↦ h le_rfl hp1 s₀ hs₀ hn hk⟩

private lemma measurable_rootDeg_local : Measurable rootDeg :=
  measurable_to_countable' fun m ↦ by
    rw [show rootDeg ⁻¹' {m} = {x : RootedTreeClass | (rootDeg x : ℝ) = (m : ℝ)} by
      ext; simp [Nat.cast_inj]]
    exact (isClosed_eq isRLocal_rootDeg.continuous continuous_const).measurableSet

/-- **Lemma 5.3 (`arXiv:1709.10506`, `\label{lem:degreetail}`)**, uniform-in-`p ∈ [p₀, 1]` form on
`RootedTreeClass` via `BGRWState.toTreeClass`. -/
theorem exists_sum_rootDeg_ge_le_uniform {p₀ : ℝ} (hp₀ : 0 < p₀) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ {p : ℝ}, p₀ ≤ p → p ≤ 1 →
      ∀ (s₀ : BGRWState), IsFiniteBGRW s₀ → ∀ {n k : ℕ}, 1 ≤ n → 1 ≤ k →
        ∑ t ∈ Finset.range (n + 1),
            (treeBGRWLaw (Measure.dirac s₀.toTreeClass) p).real {ω | k ≤ rootDeg (ω t)} ≤
          C * ((n : ℝ) + (s₀.verts.ncard : ℝ)) * Real.exp (α * ((s₀.maxDeg : ℝ) - (k : ℝ))) := by
  obtain ⟨C, α, hC, hα, h⟩ := exists_sum_degAtPos_ge_le_uniform hp₀
  refine ⟨C, α, hC, hα, fun {p} hp_ge hp1 s₀ hs₀ {n k} hn hk ↦ ?_⟩
  have hM : Measurable (fun (ω : ℕ → BGRWState) (t : ℕ) ↦ (ω t).toTreeClass) :=
    measurable_pi_iff.mpr fun t ↦ measurable_toTreeClass.comp (measurable_pi_apply t)
  have heq_sum : ∑ t ∈ Finset.range (n + 1),
        (treeBGRWLaw (Measure.dirac s₀.toTreeClass) p).real {ω | k ≤ rootDeg (ω t)} =
      ∑ t ∈ Finset.range (n + 1), (bgrwStateLaw s₀ p).real {ω | k ≤ (ω t).degAtPos} := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hS : MeasurableSet {ω : ℕ → RootedTreeClass | k ≤ rootDeg (ω t)} :=
      (measurable_rootDeg_local.comp (measurable_pi_apply t))
        (MeasurableSet.of_discrete (s := {d | k ≤ d}))
    rw [← bgrwStateLaw_map_toTreeClass s₀ p, Measure.real, Measure.map_apply hM hS,
      ← Measure.real]
    congr 2; ext ω; simp [rootDeg_toTreeClass]
  rw [heq_sum]; exact h hp_ge hp1 s₀ hs₀ hn hk

/-- **Lemma 5.3 (`arXiv:1709.10506`, `\label{lem:degreetail}`)**, fixed-`p` form on
`RootedTreeClass`. -/
theorem exists_sum_rootDeg_ge_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ (s₀ : BGRWState), IsFiniteBGRW s₀ →
      ∀ {n k : ℕ}, 1 ≤ n → 1 ≤ k →
        ∑ t ∈ Finset.range (n + 1),
            (treeBGRWLaw (Measure.dirac s₀.toTreeClass) p).real {ω | k ≤ rootDeg (ω t)} ≤
          C * ((n : ℝ) + (s₀.verts.ncard : ℝ)) * Real.exp (α * ((s₀.maxDeg : ℝ) - (k : ℝ))) := by
  obtain ⟨C, α, hC, hα, h⟩ := exists_sum_rootDeg_ge_le_uniform hp0
  exact ⟨C, α, hC, hα, fun s₀ hs₀ {_ _} hn hk ↦ h le_rfl hp1 s₀ hs₀ hn hk⟩

end Lemma53

/-! ### 4. Finite-Tree Corollaries of Lemma 6.3 (`finiteinfinite.tex:158`) -/

section FiniteTreeQuantitative

/-- Every finite labeled state `s₀ : BGRWState` satisfies the summed root-degree hypothesis of
Lemma 6.3 (`QuantitativeEscapability.lean`) with `D = s₀.verts.ncard` and `C ≤ C₀ e^{α Δ(s₀)}`. -/
theorem isPEscapable_of_isFiniteBGRW {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {s₀ : BGRWState} (hs₀ : IsFiniteBGRW s₀) :
    IsPEscapable p (Measure.dirac s₀.toTreeClass) := by
  obtain ⟨C₀, α, hC₀, hα, hdeg⟩ := exists_sum_rootDeg_ge_le hp0 hp1
  have hD : (0 : ℝ) < (s₀.verts.ncard : ℝ) := by
    exact_mod_cast (Set.ncard_pos hs₀).mpr s₀.verts_nonempty
  let C : ℝ := C₀ * Real.exp (α * (s₀.maxDeg : ℝ))
  have hC : 0 < C := by positivity
  refine isPEscapable_of_sum_rootDeg_le (Measure.dirac s₀.toTreeClass) hp0 hp1 hC hD hα
    fun n hn k hk ↦ (hdeg s₀ hs₀ hn hk).trans_eq ?_
  rw [show α * ((s₀.maxDeg : ℝ) - (k : ℝ)) = α * (s₀.maxDeg : ℝ) + (-α * (k : ℝ)) by ring,
    Real.exp_add]
  dsimp only [C]; ring

/-- Every finite rooted tree `x₀ : RootedTreeClass` is `p`-escapable for all `0 < p ≤ 1`
(`finiteinfinite.tex:158`). -/
theorem isPEscapable_dirac_of_isFiniteTree {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {x₀ : RootedTreeClass} (hx₀ : IsFiniteTree x₀) :
    IsPEscapable p (Measure.dirac x₀) := by
  let s₀ := repBGRWState x₀
  have hs₀ : IsFiniteBGRW s₀ := (isFiniteTree_toTreeClass_iff s₀).mp (by simp [s₀, hx₀])
  simpa [s₀, repBGRWState_toTreeClass] using isPEscapable_of_isFiniteBGRW hp0 hp1 hs₀

/-- Any measure `μ` on `RootedTreeClass` supported `μ`-almost surely on finite trees
is `p`-escapable for all `0 < p ≤ 1`. -/
theorem isPEscapable_of_ae_isFiniteTree {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (μ : Measure RootedTreeClass) (hfin : ∀ᵐ x ∂μ, IsFiniteTree x) : IsPEscapable p μ := by
  rw [isPEscapable_iff]; intro ℓ hℓ
  have hK : AEMeasurable (fun x : RootedTreeClass ↦ treeBGRWLaw (Measure.dirac x) p) μ := by
    have heq : (fun x : RootedTreeClass ↦ (treeBGRWKernel p).markovChainKernel x) =
        fun x : RootedTreeClass ↦ treeBGRWLaw (Measure.dirac x) p := funext fun x ↦ by
      rw [treeBGRWLaw_def, Kernel.markovChainKernel_apply]
    have hm : Measurable (fun x : RootedTreeClass ↦ (treeBGRWKernel p).markovChainKernel x) :=
      (treeBGRWKernel p).markovChainKernel.measurable
    exact (heq ▸ hm).aemeasurable
  have hae : ∀ᵐ x ∂μ, ∀ᵐ ω ∂treeBGRWLaw (Measure.dirac x) p, tauPath ℓ ω < ⊤ := by
    filter_upwards [hfin] with x hx
    exact isPEscapable_iff.mp (isPEscapable_dirac_of_isFiniteTree hp0 hp1 hx) ℓ hℓ
  have hbind : ∀ᵐ ω ∂μ.bind (fun x ↦ treeBGRWLaw (Measure.dirac x) p), tauPath ℓ ω < ⊤ := by
    rw [ae_iff, show {a : ℕ → RootedTreeClass | ¬tauPath ℓ a < ⊤} =
        {ω : ℕ → RootedTreeClass | tauPath ℓ ω < ⊤}ᶜ from rfl,
      Measure.bind_apply (measurableSet_tauPath_lt_top ℓ).compl hK]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [hae] with x hx; exact ae_iff.mp hx
  rwa [← treeBGRWLaw_eq_bind_dirac] at hbind

/-- Quantitative truncated path hitting expectation bound for finite BGRW states `s₀`
(`finiteinfinite.tex`, Lemma 6.3, eq. `\label{eq:estimateescapemu}`). -/
theorem integral_tauPathMin_le_of_isFiniteBGRW {p₀ : ℝ} (hp₀ : 0 < p₀) :
    ∃ C₀ α : ℝ, 0 < C₀ ∧ 0 < α ∧ ∀ {p : ℝ}, p₀ ≤ p → p ≤ 1 →
      ∀ (s₀ : BGRWState), IsFiniteBGRW s₀ → ∀ {ℓ n : ℕ}, 1 ≤ ℓ → 1 ≤ n →
        ∫ ω, (tauPathMin ℓ n ω : ℝ) ∂(treeBGRWLaw (Measure.dirac s₀.toTreeClass) p) ≤
          ((ℓ : ℝ) * (2 : ℝ) ^ (ℓ - 1) / p ^ ℓ) *
            (⌈(2 * Real.log ((n : ℝ) + (s₀.verts.ncard : ℝ)) +
              Real.log (C₀ * Real.exp (α * (s₀.maxDeg : ℝ)))) / α⌉₊ : ℝ) + 1 := by
  obtain ⟨C₀, α, hC₀, hα, hdeg⟩ := exists_sum_rootDeg_ge_le_uniform hp₀
  refine ⟨C₀, α, hC₀, hα, fun {p} hp_ge hp1 s₀ hs₀ {ℓ n} hℓ hn ↦ ?_⟩
  have hp0 : 0 < p := hp₀.trans_le hp_ge
  have hD : (0 : ℝ) < (s₀.verts.ncard : ℝ) := by
    exact_mod_cast (Set.ncard_pos hs₀).mpr s₀.verts_nonempty
  let C : ℝ := C₀ * Real.exp (α * (s₀.maxDeg : ℝ))
  have hC : 0 < C := by positivity
  refine integral_tauPathMin_le (Measure.dirac s₀.toTreeClass) hp0 hp1 hC hD hα
    (fun m hm k hk ↦ (hdeg hp_ge hp1 s₀ hs₀ hm hk).trans_eq ?_) hℓ hn
  rw [show α * ((s₀.maxDeg : ℝ) - (k : ℝ)) = α * (s₀.maxDeg : ℝ) + (-α * (k : ℝ)) by ring,
    Real.exp_add]
  dsimp only [C]; ring

/-- High-probability intermediate-state quantitative escapability bound (`1 - 1 / n ^ 16`)
for finite BGRW states `s₀` (`finiteinfinite.tex`, Lemma 6.3,
eq. `\label{eq:estimateescapefinite}`). -/
theorem treeBGRWLaw_real_forall_integral_tauPathMin_le_ge_of_isFiniteBGRW
    {p₀ : ℝ} (hp₀ : 0 < p₀) :
    ∃ C₀ α : ℝ, 0 < C₀ ∧ 0 < α ∧ ∀ {p : ℝ}, p₀ ≤ p → p ≤ 1 →
      ∀ (s₀ : BGRWState), IsFiniteBGRW s₀ → ∀ {n : ℕ}, 1 ≤ n →
        1 - 1 / (n : ℝ) ^ 16 ≤
          (treeBGRWLaw (Measure.dirac s₀.toTreeClass) p).real {ω | ∀ t ≤ n, ∀ ℓ ≥ 1,
            ∫ η, (tauPathMin ℓ n η : ℝ) ∂(treeBGRWLaw (Measure.dirac (ω t)) p) ≤
              ((ℓ : ℝ) * (2 : ℝ) ^ (ℓ - 1) / p ^ ℓ) *
                (⌈(Real.log (2 * (n : ℝ) + (s₀.verts.ncard : ℝ)) +
                  17 * Real.log (n : ℝ) +
                  Real.log (C₀ * Real.exp (α * (s₀.maxDeg : ℝ)))) / α⌉₊ : ℝ) + 1} := by
  obtain ⟨C₀, α, hC₀, hα, hdeg⟩ := exists_sum_rootDeg_ge_le_uniform hp₀
  refine ⟨C₀, α, hC₀, hα, fun {p} hp_ge hp1 s₀ hs₀ {n} hn ↦ ?_⟩
  have hp0 : 0 < p := hp₀.trans_le hp_ge
  have hD : (0 : ℝ) < (s₀.verts.ncard : ℝ) := by
    exact_mod_cast (Set.ncard_pos hs₀).mpr s₀.verts_nonempty
  let C : ℝ := C₀ * Real.exp (α * (s₀.maxDeg : ℝ))
  have hC : 0 < C := by positivity
  refine treeBGRWLaw_real_forall_integral_tauPathMin_le_ge (Measure.dirac s₀.toTreeClass)
    hp0 hp1 hC hD hα (fun m hm k hk ↦ (hdeg hp_ge hp1 s₀ hs₀ hm hk).trans_eq ?_) hn
  rw [show α * ((s₀.maxDeg : ℝ) - (k : ℝ)) = α * (s₀.maxDeg : ℝ) + (-α * (k : ℝ)) by ring,
    Real.exp_add]
  dsimp only [C]; ring

end FiniteTreeQuantitative

end Papers.arxiv_1709_10506
