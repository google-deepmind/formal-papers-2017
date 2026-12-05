module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyle Kloster, Philipp Kuinke, Michael P.
   O'Brien, Felix Reidl, Fernando Sánchez Villaamil, Blair D. Sullivan, Andrew van der Poel, "A
   practical fpt algorithm for Flow Decomposition and transcript assembly", arXiv:1706.07851,
   https://arxiv.org/abs/1706.07851. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.List
public import CslibFrontier.Probability.BitString
public import CslibFrontier.Probability.MutualInformation
public import CslibFrontier.Probability.StatisticalDistance

import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.Divergence.Pi
import CslibFrontier.Probability.Entropy
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Drucker's Pair-Coin Covering Lemma and Fiber-Count Gap for AND-Distillation

This module develops the probabilistic and combinatorial core of Drucker's theorem
("New limits to classical and quantum instance compression", SICOMP 2015) for AND-compressions:

1. **Coordinate mutual information subadditivity**: for `t` uniform bits `c : Fin t → Bool` and
   any function `F : (Fin t → Bool) → W`, `∑ j, I(F c; c j) ≤ H(F c)`.
2. **Pinsker bound for binary Jensen–Shannon divergence**: for any two finite distributions
   `D₀, D₁ : PMF W`, `dist D₀ D₁ ^ 2 ≤ 2 * log 2 * I(W; B)` where `B ~ Uniform(Bool)` selects
   `D₀` or `D₁`.
3. **Pair-coin template cover**: for any subset `U` of size `≤ 2 ^ n` and map `F : (Fin t → α) → W`
   into a finite codomain of size `≤ 2 ^ s` with `256 * s ≤ t`, there exist at most `n + 1`
   templates `(y, z, j)` over `U` such that every `a ∈ U` is within statistical distance `1 / 8`
   from the base distribution `pairDist0 F y z j` on at least one template.
4. **`K`-fold fiber-count bucketing**: for any two bitstring samplers `f₀, f₁ : BitString t → W`,
   amplifying to `K = 4 * t + 16` independent copies turns the gap between disjoint supports
   (`dist = 1`) and close distributions (`dist ≤ 1 / 8`) into a factor-`≥ 2` cardinality gap
   on a dyadic bucket `L_j = {w | ∃ b, 2 ^ j ≤ fiberCount f₀ f₁ K w b}`.

## Main results

* `sum_mutualInfo_coords_le`: coordinate mutual information bound for uniform coin strings.
* `dist_sq_le_two_mul_log_two_mul_mutualInfo`: Jensen–Shannon Pinsker inequality.
* `exists_pair_templates_cover`: `≤ n + 1` templates cover all of `U` within statistical distance
  `1 / 8`.
* `exists_bucket_large_of_dist_eq_one` and `card_bucket_small_of_dist_le`: dyadic fiber-count
  threshold separation for `K`-fold samplers.
-/

public section

namespace Papers.arxiv_1706_07851

open Finset Cslib Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

/-! ### Uniform coordinate marginals and mutual information subadditivity -/

private lemma uniform_bitString_map_eval (t : ℕ) (j : Fin t) :
    (PMF.uniformOfFintype (Fin t → Bool)).map (fun c => c j) = PMF.uniformOfFintype Bool := by
  classical
  ext b
  rw [PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hcard : #{c : Fin t → Bool | b = c j} = 2 ^ (t - 1) := by
    have heq : (univ.filter fun c : Fin t → Bool => b = c j) =
        univ.image (fun f : {i : Fin t // i ≠ j} → Bool =>
          fun i => if h : i = j then b else f ⟨i, h⟩) := by
      ext c
      simp only [mem_filter, mem_univ, true_and, mem_image]
      constructor
      · intro hbc
        refine ⟨fun i => c i.1, funext fun i => ?_⟩
        by_cases hi : i = j
        · simp [hi, hbc]
        · simp [hi]
      · rintro ⟨f, rfl⟩
        simp
    rw [heq, card_image_of_injective]
    · simp only [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl,
        Fintype.card_unique, Fintype.card_fin]
    · intro f₁ f₂ hf
      funext ⟨i, hi⟩
      have := congrFun hf i
      simpa [hi] using this
  have hsum : ∑ c : Fin t → Bool, (if b = c j then ((2 ^ t : ℕ) : ℝ≥0∞)⁻¹ else 0) =
      (#{c : Fin t → Bool | b = c j} : ℝ≥0∞) * ((2 ^ t : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, hcard]
  have ht : t = (t - 1) + 1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero (Fin.pos j).ne')).symm
  simp only [Nat.cast_ofNat]
  conv_rhs => rw [← one_mul ((2 : ℝ≥0∞)⁻¹)]
  rw [show ((2 ^ t : ℕ) : ℝ≥0∞) = ((2 ^ (t - 1) : ℕ) : ℝ≥0∞) * 2 by
    rw [ht, pow_succ]; norm_cast]
  rw [ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _)),
    ← mul_assoc, ENNReal.mul_inv_cancel (by positivity) (ENNReal.natCast_ne_top _), one_mul]

/-- General subadditivity of conditional entropy for any tuple of coordinates `(g j)` given `F`. -/
private lemma conditionalEntropy_tuple_le {Ω W : Type*} [Finite W] :
    ∀ (t : ℕ) (ν : PMF Ω) (F : Ω → W) (g : Ω → Fin t → Bool),
      conditionalEntropy (ν.map fun ω => (F ω, g ω)) ≤
        ∑ j : Fin t, conditionalEntropy (ν.map fun ω => (F ω, g ω j))
  | 0, ν, F, g => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    have h1 : entropy (ν.map fun ω => (F ω, g ω)) = entropy (ν.map F) := by
      refine entropy_map_eq_of_comp ν (e := fun w => (w, Fin.elim0))
        (fun _ _ h => congrArg Prod.fst h) fun ω _ => ?_
      exact Prod.ext rfl (funext fun i => i.elim0)
    simp only [conditionalEntropy, PMF.map_comp, Function.comp_def, h1, sub_self]
    exact le_rfl
  | t + 1, ν, F, g => by
    have hcm : 0 ≤ condMutualInfo (ν.map fun ω => (F ω, g ω 0, fun j : Fin t => g ω j.succ)) :=
      condMutualInfo_nonneg _
    rw [condMutualInfo_map] at hcm
    have heq : entropy (ν.map fun ω => (F ω, g ω 0, fun j : Fin t => g ω j.succ)) =
        entropy (ν.map fun ω => (F ω, g ω)) := by
      refine entropy_map_eq_of_comp ν
        (e := fun p : W × (Fin (t + 1) → Bool) => (p.1, p.2 0, fun j => p.2 j.succ))
        (fun p₁ p₂ hp => ?_) (fun _ _ => rfl)
      simp only [Prod.mk.injEq] at hp
      obtain ⟨hp1, hp2, hp3⟩ := hp
      refine Prod.ext hp1 (funext fun i => ?_)
      exact Fin.cases hp2 (fun j => congrFun hp3 j) i
    have hstep : conditionalEntropy (ν.map fun ω => (F ω, g ω)) ≤
        conditionalEntropy (ν.map fun ω => (F ω, g ω 0)) +
          conditionalEntropy (ν.map fun ω => (F ω, fun j : Fin t => g ω j.succ)) := by
      simp only [conditionalEntropy, PMF.map_comp, Function.comp_def]
      linarith
    have ih := conditionalEntropy_tuple_le t ν F (fun ω j => g ω j.succ)
    rw [Fin.sum_univ_succ]
    linarith

/-- **Coordinate mutual information bound**: for `t` uniform bits `c : Fin t → Bool` and any map
`F : (Fin t → Bool) → W`, `∑ j, I(F c; c j) ≤ H(F c)`. -/
theorem sum_mutualInfo_coords_le {W : Type*} [Finite W] (t : ℕ) (F : (Fin t → Bool) → W) :
    ∑ j : Fin t, mutualInfo ((PMF.uniformOfFintype (Fin t → Bool)).map fun c => (F c, c j)) ≤
      entropy ((PMF.uniformOfFintype (Fin t → Bool)).map F) := by
  let μ := PMF.uniformOfFintype (Fin t → Bool)
  have hcoord (j : Fin t) :
      mutualInfo (μ.map fun c => (F c, c j)) =
        1 - conditionalEntropy (μ.map fun c => (F c, c j)) := by
    rw [mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy]
    have hm : (μ.map fun c => (F c, c j)).map Prod.snd = PMF.uniformOfFintype Bool := by
      rw [PMF.map_comp]; exact uniform_bitString_map_eval t j
    rw [hm, entropy_uniform, Fintype.card_bool]
    simp [Real.logb_self_eq_one]
  have hfull : mutualInfo (μ.map fun c => (F c, c)) =
      (t : ℝ) - conditionalEntropy (μ.map fun c => (F c, c)) := by
    rw [mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy]
    have hm : (μ.map fun c => (F c, c)).map Prod.snd = μ := by
      rw [PMF.map_comp]; exact PMF.map_id μ
    rw [hm, entropy_uniform, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    simp [Real.logb_pow, Real.logb_self_eq_one]
  have hle_H : mutualInfo (μ.map fun c => (F c, c)) ≤ entropy (μ.map F) := by
    have hsym : mutualInfo (μ.map fun c => (F c, c)) = mutualInfo (μ.map fun c => (c, F c)) := by
      simp only [mutualInfo_map]
      have hswap : entropy (μ.map fun c => (F c, c)) = entropy (μ.map fun c => (c, F c)) :=
        entropy_map_eq_of_comp μ (e := Prod.swap) Prod.swap_injective fun _ _ => rfl
      linarith
    rw [hsym]
    simpa only [PMF.map_comp, Function.comp_def] using
      mutualInfo_le_entropy_map_snd (μ.map fun c => (c, F c))
  have hsub := conditionalEntropy_tuple_le t μ F id
  dsimp only [id_eq] at hsub
  change ∑ j : Fin t, mutualInfo (μ.map fun c => (F c, c j)) ≤ entropy (μ.map F)
  simp only [hcoord, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  linarith

/-! ### Pinsker's inequality for binary Jensen–Shannon divergence -/

/-- **Jensen–Shannon Pinsker bound**: for any two finite distributions `D₀, D₁ : PMF W`,
`dist D₀ D₁ ^ 2 ≤ 2 * log 2 * I(W; B)` where `B ~ Uniform(Bool)` selects `D₀` (`false`) or
`D₁` (`true`). -/
theorem dist_sq_le_two_mul_log_two_mul_mutualInfo {W : Type*} [Fintype W] (D₀ D₁ : PMF W) :
    dist D₀ D₁ ^ 2 ≤ 2 * Real.log 2 *
      mutualInfo ((PMF.uniformOfFintype Bool).bind fun b =>
        (if b then D₁ else D₀).map (·, b)) := by
  classical
  let : MeasurableSpace W := ⊤
  let : MeasurableSingletonClass W := ⟨fun _ => trivial⟩
  let μ : PMF Bool := PMF.uniformOfFintype Bool
  let P : Bool → PMF W := fun b => if b then D₁ else D₀
  let M : PMF W := μ.bind P
  have hμ_real (b : Bool) : (μ b).toReal = 1 / 2 := by
    simp only [μ, PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
  have hM_apply (w : W) : (M w).toReal = ((D₀ w).toReal + (D₁ w).toReal) / 2 := by
    rw [show M w = ∑' b : Bool, μ b * P b w from PMF.bind_apply μ P w, tsum_fintype,
      Fintype.sum_bool, ENNReal.toReal_add (ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        (PMF.apply_ne_top _ _)) (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, hμ_real true, hμ_real false]
    simp only [P, Bool.false_eq_true, ↓reduceIte]
    ring
  have hsupp (b : Bool) : (P b).support ⊆ M.support := fun w hw => by
    refine (PMF.mem_support_bind_iff μ P w).2 ⟨b, ?_, hw⟩
    simp [μ, PMF.uniformOfFintype_apply]
  have hdist0 : dist D₀ M = dist D₀ D₁ / 2 := by
    rw [dist_eq, dist_eq, div_div, Finset.sum_div, Finset.sum_div]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [hM_apply w, show (D₀ w).toReal - ((D₀ w).toReal + (D₁ w).toReal) / 2 =
      ((D₀ w).toReal - (D₁ w).toReal) / 2 by ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring
  have hdist1 : dist D₁ M = dist D₀ D₁ / 2 := by
    rw [dist_eq, dist_eq, div_div, Finset.sum_div, Finset.sum_div]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [hM_apply w, show (D₁ w).toReal - ((D₀ w).toReal + (D₁ w).toReal) / 2 =
      -((D₀ w).toReal - (D₁ w).toReal) / 2 by ring, abs_div, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring
  have hp0 : dist D₀ M ^ 2 ≤ (InformationTheory.klDiv D₀.toMeasure M.toMeasure).toReal / 2 := by
    have h := dist_le_sqrt_toReal_klDiv_div_two (hsupp false)
    simp only [P, Bool.false_eq_true, ↓reduceIte] at h
    have hnn : 0 ≤ (InformationTheory.klDiv D₀.toMeasure M.toMeasure).toReal / 2 := by positivity
    nlinarith [Real.sq_sqrt hnn, dist_nonneg (x := D₀) (y := M)]
  have hp1 : dist D₁ M ^ 2 ≤ (InformationTheory.klDiv D₁.toMeasure M.toMeasure).toReal / 2 := by
    have h := dist_le_sqrt_toReal_klDiv_div_two (hsupp true)
    simp only [P, ↓reduceIte] at h
    have hnn : 0 ≤ (InformationTheory.klDiv D₁.toMeasure M.toMeasure).toReal / 2 := by positivity
    nlinarith [Real.sq_sqrt hnn, dist_nonneg (x := D₁) (y := M)]
  have hgold := mutualInfo_bind_mul_log_two_eq_sum_klDiv_sub μ P (Q := M) (fun b _ => hsupp b)
  rw [InformationTheory.klDiv_self, ENNReal.toReal_zero, sub_zero, Fintype.sum_bool,
    hμ_real true, hμ_real false] at hgold
  simp only [P, Bool.false_eq_true, ↓reduceIte] at hgold
  rw [hdist0] at hp0
  rw [hdist1] at hp1
  nlinarith

/-! ### Drucker's pair-coin covering lemma -/

/-- Coordinatewise selection from two `t`-tuples using coin string `c : Fin t → Bool`. -/
@[expose] def mixTuple {α : Type*} {t : ℕ} (y z : Fin t → α) (c : Fin t → Bool) : Fin t → α :=
  fun i => if c i then y i else z i

theorem mixTuple_apply {α : Type*} {t : ℕ} (y z : Fin t → α) (c : Fin t → Bool) (i : Fin t) :
    mixTuple y z c i = if c i then y i else z i := rfl

/-- Base pair-coin output distribution with coordinate `j` fixed to `z j`. -/
@[expose] noncomputable def pairDist0 {α W : Type*} {t : ℕ} (F : (Fin t → α) → W)
    (y z : Fin t → α) (j : Fin t) : PMF W :=
  (PMF.uniformOfFintype (Fin t → Bool)).map fun c => F (Function.update (mixTuple y z c) j (z j))

theorem pairDist0_eq_map {α W : Type*} {t : ℕ} (F : (Fin t → α) → W)
    (y z : Fin t → α) (j : Fin t) :
    pairDist0 F y z j =
      (PMF.uniformOfFintype (Fin t → Bool)).map
        fun c => F (Function.update (mixTuple y z c) j (z j)) := rfl

/-- Perturbed pair-coin output distribution with coordinate `j` fixed to `a`. -/
@[expose] noncomputable def pairDist1 {α W : Type*} {t : ℕ} (F : (Fin t → α) → W)
    (y z : Fin t → α) (j : Fin t) (a : α) : PMF W :=
  (PMF.uniformOfFintype (Fin t → Bool)).map fun c => F (Function.update (mixTuple y z c) j a)

theorem pairDist1_eq_map {α W : Type*} {t : ℕ} (F : (Fin t → α) → W)
    (y z : Fin t → α) (j : Fin t) (a : α) :
    pairDist1 F y z j a =
      (PMF.uniformOfFintype (Fin t → Bool)).map
        fun c => F (Function.update (mixTuple y z c) j a) := rfl

private lemma pairDist0_update_self {α W : Type*} {t : ℕ} (F : (Fin t → α) → W)
    (y z : Fin t → α) (j : Fin t) (a : α) :
    pairDist0 F (Function.update y j a) z j = pairDist0 F y z j := by
  classical
  simp only [pairDist0]
  congr 1; funext c; congr 1; funext i
  by_cases hi : i = j
  · simp [hi]
  · simp [mixTuple, hi]

private lemma pairDist1_update_self {α W : Type*} {t : ℕ} (F : (Fin t → α) → W)
    (y z : Fin t → α) (j : Fin t) (a b : α) :
    pairDist1 F (Function.update y j a) z j b = pairDist1 F y z j b := by
  classical
  simp only [pairDist1]
  congr 1; funext c; congr 1; funext i
  by_cases hi : i = j
  · simp [hi]
  · simp [mixTuple, hi]

private lemma joint_pairDist_eq_map {α W : Type*} {t : ℕ} (F : (Fin t → α) → W)
    (y z : Fin t → α) (j : Fin t) :
    ((PMF.uniformOfFintype Bool).bind fun b =>
      (if b then pairDist1 F y z j (y j) else pairDist0 F y z j).map (·, b)) =
    (PMF.uniformOfFintype (Fin t → Bool)).map fun c => (F (mixTuple y z c), c j) := by
  classical
  ext ⟨w, b⟩
  rw [PMF.bind_apply, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, PMF.map_apply,
    Prod.mk.injEq]
  have hsplit (b' : Bool) (q : W → ℝ≥0∞) :
      (∑' a : W, if w = a ∧ b = b' then q a else 0) = if b = b' then q w else 0 := by
    by_cases hb : b = b'
    · subst hb
      simp only [and_true, ↓reduceIte]
      have hcomm : (fun a : W => if w = a then q a else 0) =
          (fun a : W => if a = w then q a else 0) :=
        funext fun a => by simp only [eq_comm]
      rw [hcomm, tsum_ite_eq]
    · simp [hb]
  rw [hsplit true, hsplit false]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hcase (b₀ : Bool) (hb : b = b₀) :
      (2 : ℝ≥0∞)⁻¹ * (if b₀ then pairDist1 F y z j (y j) else pairDist0 F y z j) w =
      ∑' c : Fin t → Bool, if w = F (mixTuple y z c) ∧ b₀ = c j then
        (PMF.uniformOfFintype (Fin t → Bool)) c else 0 := by
    have hterm : (if b₀ then pairDist1 F y z j (y j) else pairDist0 F y z j) w =
        ∑' c : Fin t → Bool, if w = F (Function.update (mixTuple y z c) j (if b₀ then y j else z j))
          then ((2 ^ t : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
      cases b₀ <;> simp [pairDist0, pairDist1, PMF.map_apply, PMF.uniformOfFintype_apply]
    rw [hterm, tsum_fintype, tsum_fintype]
    simp only [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have h2 : ∑ c : Fin t → Bool,
        (if w = F (Function.update (mixTuple y z c) j (if b₀ then y j else z j))
          then ((2 ^ t : ℕ) : ℝ≥0∞)⁻¹ else 0) =
        2 * ∑ c : Fin t → Bool,
          (if w = F (mixTuple y z c) ∧ b₀ = c j then ((2 ^ t : ℕ) : ℝ≥0∞)⁻¹ else 0) := by
      have hpart := (Finset.sum_filter_add_sum_filter_not (univ : Finset (Fin t → Bool))
        (fun c => c j = b₀)
        (fun c => if w = F (Function.update (mixTuple y z c) j (if b₀ then y j else z j))
          then ((2 ^ t : ℕ) : ℝ≥0∞)⁻¹ else 0)).symm
      rw [hpart]
      have heq1 : ∑ c ∈ univ.filter (fun c : Fin t → Bool => c j = b₀),
          (if w = F (Function.update (mixTuple y z c) j (if b₀ then y j else z j))
            then ((2 ^ t : ℕ) : ℝ≥0∞)⁻¹ else 0) =
          ∑ c : Fin t → Bool,
            (if w = F (mixTuple y z c) ∧ b₀ = c j then ((2 ^ t : ℕ) : ℝ≥0∞)⁻¹ else 0) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hcj : c j = b₀
        · have hupd : Function.update (mixTuple y z c) j (if b₀ then y j else z j) =
              mixTuple y z c := by
            funext i
            by_cases hi : i = j
            · subst hi; simp [mixTuple, hcj]
            · simp [hi]
          simp [hupd, hcj]
        · have hcj' : ¬ b₀ = c j := fun h => hcj h.symm
          simp [hcj, hcj']
      have heq2 : ∑ c ∈ univ.filter (fun c : Fin t → Bool => ¬ c j = b₀),
          (if w = F (Function.update (mixTuple y z c) j (if b₀ then y j else z j))
            then ((2 ^ t : ℕ) : ℝ≥0∞)⁻¹ else 0) =
          ∑ c ∈ univ.filter (fun c : Fin t → Bool => c j = b₀),
            (if w = F (Function.update (mixTuple y z c) j (if b₀ then y j else z j))
              then ((2 ^ t : ℕ) : ℝ≥0∞)⁻¹ else 0) := by
        refine Finset.sum_bij (fun c _ => Function.update c j b₀) ?_ ?_ ?_ ?_
        · intro c _; simp
        · intro c₁ hc₁ c₂ hc₂ hEq
          funext i
          by_cases hi : i = j
          · subst hi
            have h1 := (Finset.mem_filter.1 hc₁).2
            have h2 := (Finset.mem_filter.1 hc₂).2
            cases h1' : c₁ i <;> cases h2' : c₂ i <;> cases b₀ <;> simp_all
          · have := congrFun hEq i; simpa [hi] using this
        · intro c hc
          refine ⟨Function.update c j (!b₀), ?_, ?_⟩
          · simp [Finset.mem_filter]
          · funext i
            by_cases hi : i = j
            · subst hi; simp [(Finset.mem_filter.1 hc).2]
            · simp [hi]
        · intro c _
          have hupd : Function.update (mixTuple y z (Function.update c j b₀)) j
              (if b₀ then y j else z j) =
              Function.update (mixTuple y z c) j (if b₀ then y j else z j) := by
            funext i
            by_cases hi : i = j
            · simp [hi]
            · simp [mixTuple, hi]
          rw [hupd]
      rw [heq2, heq1, two_mul]
    rw [h2, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add]
    simpa [PMF.uniformOfFintype_apply] using hcase false rfl
  · simp only [↓reduceIte, Bool.true_eq_false, mul_zero, add_zero]
    simpa [PMF.uniformOfFintype_apply] using hcase true rfl

/-- Sum of squared distances across all `t` coordinates for a fixed pair `(y, z)`. -/
private lemma sum_dist_pairDist_sq_le {α W : Type*} [Fintype W] {t : ℕ}
    (F : (Fin t → α) → W) (y z : Fin t → α) :
    ∑ j : Fin t, dist (pairDist0 F y z j) (pairDist1 F y z j (y j)) ^ 2 ≤
      2 * Real.log 2 * Real.logb 2 (Fintype.card W) := by
  calc ∑ j : Fin t, dist (pairDist0 F y z j) (pairDist1 F y z j (y j)) ^ 2
      ≤ ∑ j : Fin t, 2 * Real.log 2 *
          mutualInfo ((PMF.uniformOfFintype (Fin t → Bool)).map fun c =>
            (F (mixTuple y z c), c j)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [← joint_pairDist_eq_map F y z j]
        exact dist_sq_le_two_mul_log_two_mul_mutualInfo (pairDist0 F y z j)
          (pairDist1 F y z j (y j))
    _ = 2 * Real.log 2 * ∑ j : Fin t,
          mutualInfo ((PMF.uniformOfFintype (Fin t → Bool)).map fun c =>
            (F (mixTuple y z c), c j)) := by rw [Finset.mul_sum]
    _ ≤ 2 * Real.log 2 *
          entropy ((PMF.uniformOfFintype (Fin t → Bool)).map fun c => F (mixTuple y z c)) := by
        exact mul_le_mul_of_nonneg_left (sum_mutualInfo_coords_le t (fun c => F (mixTuple y z c)))
          (by positivity)
    _ ≤ 2 * Real.log 2 * Real.logb 2 (Fintype.card W) := by
        exact mul_le_mul_of_nonneg_left (entropy_le_log_card _) (by positivity)

/-- **Pair-coin half-cover**: for any nonempty finite set `U`, codomain `W` of size `≤ 2 ^ s`,
and `256 * s ≤ t` with `0 < t`, there exists a template `(y, z, j)` over `U` covering at least
half of `U` within statistical distance `1 / 8`. -/
theorem exists_pair_template_cover_half {α W : Type*} [Fintype W]
    {U : Finset α} (hU : U.Nonempty) {t s : ℕ} (ht : 0 < t) (hts : 256 * s ≤ t)
    (hW : Fintype.card W ≤ 2 ^ s) (F : (Fin t → α) → W) :
    ∃ (y z : Fin t → α) (j : Fin t),
      (∀ i, y i ∈ U) ∧ (∀ i, z i ∈ U) ∧
      #U ≤ 2 * #{a ∈ U | dist (pairDist0 F y z j) (pairDist1 F y z j a) ≤ 1 / 8} := by
  classical
  let Ut : Finset (Fin t → α) := Fintype.piFinset fun _ : Fin t => U
  have hUt_ne : Ut.Nonempty := Fintype.piFinset_nonempty.2 fun _ => hU
  have hUt_card : #Ut = #U ^ t := by simp [Ut]
  have hlogW : Real.logb 2 (Fintype.card W) ≤ s := by
    have hpos : (0 : ℝ) < Fintype.card W := by
      let : Nonempty W := ⟨F (fun _ => hU.choose)⟩
      exact_mod_cast Fintype.card_pos (α := W)
    calc Real.logb 2 (Fintype.card W)
        ≤ Real.logb 2 ((2 : ℝ) ^ s) :=
          Real.logb_le_logb_of_le (by norm_num) hpos (by exact_mod_cast hW)
      _ = s := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  -- Symmetry involution `(a, y) ↦ (y j, Function.update y j a)` on `U × Ut`.
  have hsym (z : Fin t → α) (j : Fin t) :
      ∑ y ∈ Ut, ∑ a ∈ U, dist (pairDist0 F y z j) (pairDist1 F y z j a) ^ 2 =
        (#U : ℝ) * ∑ y ∈ Ut, dist (pairDist0 F y z j) (pairDist1 F y z j (y j)) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_product']
    calc ∑ p ∈ Ut ×ˢ U, dist (pairDist0 F p.1 z j) (pairDist1 F p.1 z j p.2) ^ 2
        = ∑ p ∈ Ut ×ˢ U, dist (pairDist0 F p.1 z j) (pairDist1 F p.1 z j (p.1 j)) ^ 2 := by
          refine Finset.sum_bij (fun p _ => (Function.update p.1 j p.2, p.1 j)) ?_ ?_ ?_ ?_
          · intro ⟨y, a⟩ hp
            simp only [Finset.mem_product, Ut, Fintype.mem_piFinset] at hp ⊢
            refine ⟨fun i => ?_, hp.1 j⟩
            by_cases hi : i = j
            · simp [hi, hp.2]
            · simp [hi, hp.1 i]
          · intro ⟨y₁, a₁⟩ _ ⟨y₂, a₂⟩ _ hEq
            simp only [Prod.mk.injEq] at hEq
            have hy : y₁ = y₂ := by
              funext i
              by_cases hi : i = j
              · subst hi; exact hEq.2
              · have := congrFun hEq.1 i; simpa [hi] using this
            have ha : a₁ = a₂ := by
              have := congrFun hEq.1 j; simpa using this
            exact Prod.ext hy ha
          · intro ⟨y, a⟩ hp
            simp only [Finset.mem_product, Ut, Fintype.mem_piFinset] at hp
            refine ⟨(Function.update y j a, y j), ?_, ?_⟩
            · simp only [Finset.mem_product, Ut, Fintype.mem_piFinset]
              refine ⟨fun i => ?_, hp.1 j⟩
              by_cases hi : i = j
              · simp [hi, hp.2]
              · simp [hi, hp.1 i]
            · refine Prod.ext ?_ (by simp)
              funext i
              by_cases hi : i = j
              · subst hi; simp
              · simp [hi]
          · intro ⟨y, a⟩ _
            simp only [Function.update_self, pairDist0_update_self, pairDist1_update_self]
      _ = ∑ y ∈ Ut, ∑ _a ∈ U, dist (pairDist0 F y z j) (pairDist1 F y z j (y j)) ^ 2 :=
          Finset.sum_product _ _ _
      _ = ∑ y ∈ Ut, (#U : ℝ) * dist (pairDist0 F y z j) (pairDist1 F y z j (y j)) ^ 2 := by
          refine Finset.sum_congr rfl fun y _ => by simp
  -- Sum over all triples `(y, z, j) ∈ Ut × Ut × Fin t`.
  let T : Finset ((Fin t → α) × (Fin t → α) × Fin t) := Ut ×ˢ (Ut ×ˢ (univ : Finset (Fin t)))
  have hT_ne : T.Nonempty := hUt_ne.product (hUt_ne.product (Finset.univ_nonempty_iff.2 ⟨⟨0, ht⟩⟩))
  have hT_card : (#T : ℝ) = (#Ut : ℝ) * (#Ut : ℝ) * (t : ℝ) := by
    simp only [T, Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.cast_mul]
    ring
  have htotal :
      ∑ τ ∈ T, ∑ a ∈ U, dist (pairDist0 F τ.1 τ.2.1 τ.2.2) (pairDist1 F τ.1 τ.2.1 τ.2.2 a) ^ 2 ≤
        (#T : ℝ) * ((2 * Real.log 2 * s / t) * (#U : ℝ)) := by
    have h1 :
        ∑ τ ∈ T, ∑ a ∈ U, dist (pairDist0 F τ.1 τ.2.1 τ.2.2) (pairDist1 F τ.1 τ.2.1 τ.2.2 a) ^ 2 =
          (#U : ℝ) * ∑ z ∈ Ut, ∑ y ∈ Ut, ∑ j : Fin t,
            dist (pairDist0 F y z j) (pairDist1 F y z j (y j)) ^ 2 := by
      simp only [T, Finset.sum_product]
      rw [Finset.sum_comm]
      calc ∑ z ∈ Ut, ∑ y ∈ Ut, ∑ j : Fin t, ∑ a ∈ U,
              dist (pairDist0 F y z j) (pairDist1 F y z j a) ^ 2
          = ∑ z ∈ Ut, ∑ j : Fin t, ∑ y ∈ Ut, ∑ a ∈ U,
              dist (pairDist0 F y z j) (pairDist1 F y z j a) ^ 2 :=
            Finset.sum_congr rfl fun z _ => Finset.sum_comm
        _ = ∑ z ∈ Ut, ∑ j : Fin t, (#U : ℝ) * ∑ y ∈ Ut,
              dist (pairDist0 F y z j) (pairDist1 F y z j (y j)) ^ 2 :=
            Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun j _ => hsym z j
        _ = (#U : ℝ) * ∑ z ∈ Ut, ∑ j : Fin t, ∑ y ∈ Ut,
              dist (pairDist0 F y z j) (pairDist1 F y z j (y j)) ^ 2 := by
            simp only [← Finset.mul_sum]
        _ = (#U : ℝ) * ∑ z ∈ Ut, ∑ y ∈ Ut, ∑ j : Fin t,
              dist (pairDist0 F y z j) (pairDist1 F y z j (y j)) ^ 2 := by
            congr 1
            exact Finset.sum_congr rfl fun z _ => Finset.sum_comm
    rw [h1]
    have hinner : ∑ z ∈ Ut, ∑ y ∈ Ut, ∑ j : Fin t,
        dist (pairDist0 F y z j) (pairDist1 F y z j (y j)) ^ 2 ≤
        (#Ut : ℝ) * (#Ut : ℝ) * (2 * Real.log 2 * s) := by
      calc ∑ z ∈ Ut, ∑ y ∈ Ut, ∑ j : Fin t,
              dist (pairDist0 F y z j) (pairDist1 F y z j (y j)) ^ 2
          ≤ ∑ _z ∈ Ut, ∑ _y ∈ Ut, (2 * Real.log 2 * s) := by
            refine Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun y _ => ?_
            exact (sum_dist_pairDist_sq_le F y z).trans
              (mul_le_mul_of_nonneg_left hlogW (by positivity))
        _ = (#Ut : ℝ) * (#Ut : ℝ) * (2 * Real.log 2 * s) := by
            simp only [Finset.sum_const, nsmul_eq_mul]; ring
    have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.2 ht.ne'
    calc (#U : ℝ) * ∑ z ∈ Ut, ∑ y ∈ Ut, ∑ j : Fin t,
            dist (pairDist0 F y z j) (pairDist1 F y z j (y j)) ^ 2
        ≤ (#U : ℝ) * ((#Ut : ℝ) * (#Ut : ℝ) * (2 * Real.log 2 * s)) :=
          mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg _)
      _ = (#T : ℝ) * ((2 * Real.log 2 * s / t) * (#U : ℝ)) := by
          rw [hT_card]; field_simp
  -- Pigeonhole: pick a triple `τ ∈ T` with at most the average sum.
  obtain ⟨⟨y, z, j⟩, hτT, hτ⟩ :=
    Finset.exists_le_of_sum_le hT_ne
      (f := fun τ => ∑ a ∈ U,
        dist (pairDist0 F τ.1 τ.2.1 τ.2.2) (pairDist1 F τ.1 τ.2.1 τ.2.2 a) ^ 2)
      (g := fun _ => (2 * Real.log 2 * s / t) * (#U : ℝ))
      (by simpa only [Finset.sum_const, nsmul_eq_mul] using htotal)
  simp only [T, Finset.mem_product, Ut, Fintype.mem_piFinset, Finset.mem_univ, and_true] at hτT
  refine ⟨y, z, j, hτT.1, hτT.2, ?_⟩
  -- Markov on `{a ∈ U | 1/8 < dist ...}`.
  let good := U.filter fun a => dist (pairDist0 F y z j) (pairDist1 F y z j a) ≤ 1 / 8
  let bad := U.filter fun a => ¬ dist (pairDist0 F y z j) (pairDist1 F y z j a) ≤ 1 / 8
  have hpart : #good + #bad = #U := Finset.card_filter_add_card_filter_not _
  have hlog2 : Real.log 2 < 1 :=
    (Real.log_lt_iff_lt_exp (by norm_num)).2
      (by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)])
  have havg : (2 * Real.log 2 * s / t) * (#U : ℝ) ≤ (1 / 128 : ℝ) * (#U : ℝ) := by
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [div_le_iff₀ (by exact_mod_cast ht : (0 : ℝ) < t)]
    have hts' : (256 : ℝ) * s ≤ t := by exact_mod_cast hts
    have hs_nn : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    nlinarith
  have hbad_le : ((#bad : ℝ) * (1 / 64 : ℝ)) ≤
      ∑ a ∈ U, dist (pairDist0 F y z j) (pairDist1 F y z j a) ^ 2 := by
    calc (#bad : ℝ) * (1 / 64 : ℝ)
        = ∑ _a ∈ bad, (1 / 64 : ℝ) := by simp
      _ ≤ ∑ a ∈ bad, dist (pairDist0 F y z j) (pairDist1 F y z j a) ^ 2 := by
          refine Finset.sum_le_sum fun a ha => ?_
          have hgt : (1 / 8 : ℝ) < dist (pairDist0 F y z j) (pairDist1 F y z j a) :=
            lt_of_not_ge (Finset.mem_filter.1 ha).2
          nlinarith
      _ ≤ ∑ a ∈ U, dist (pairDist0 F y z j) (pairDist1 F y z j a) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
  have hbad_half : (2 : ℝ) * (#bad : ℝ) ≤ (#U : ℝ) := by linarith
  have hbad_nat : 2 * #bad ≤ #U := by exact_mod_cast hbad_half
  change #U ≤ 2 * #good
  omega

/-- **Iterated pair-coin template cover**: any set `U` with `#U ≤ 2 ^ n` is covered by at most
`n + 1` pair-coin templates `(y, z, j)` over `U`, each within statistical distance `1 / 8`. -/
theorem exists_pair_templates_cover {α W : Type*} [Fintype W]
    {t s : ℕ} (ht : 0 < t) (hts : 256 * s ≤ t) (hW : Fintype.card W ≤ 2 ^ s)
    (F : (Fin t → α) → W) :
    ∀ (n : ℕ) (U : Finset α), #U ≤ 2 ^ n →
      ∃ L : List ((Fin t → α) × (Fin t → α) × Fin t),
        L.length ≤ n + 1 ∧
        (∀ τ ∈ L, (∀ i, τ.1 i ∈ U) ∧ (∀ i, τ.2.1 i ∈ U)) ∧
        ∀ a ∈ U, ∃ τ ∈ L, dist (pairDist0 F τ.1 τ.2.1 τ.2.2) (pairDist1 F τ.1 τ.2.1 τ.2.2 a) ≤ 1 / 8
  | 0, U, hcard => by
    classical
    by_cases hne : U.Nonempty
    · obtain ⟨y, z, j, hy, hz, hcov⟩ := exists_pair_template_cover_half hne ht hts hW F
      refine ⟨[(y, z, j)], by simp, ?_, ?_⟩
      · intro τ hτ; simp only [List.mem_singleton] at hτ; subst hτ; exact ⟨hy, hz⟩
      · intro a ha
        have hU1 : #U = 1 := by
          have := hne.card_pos; omega
        have hgood_pos : 0 < #{x ∈ U | dist (pairDist0 F y z j) (pairDist1 F y z j x) ≤ 1 / 8} :=
          by omega
        obtain ⟨b, hb⟩ := Finset.card_pos.1 hgood_pos
        have hab : a = b := by
          obtain ⟨c, rfl⟩ := Finset.card_eq_one.1 hU1
          simp only [Finset.mem_singleton] at ha
          have hb' := (Finset.mem_filter.1 hb).1
          simp only [Finset.mem_singleton] at hb'
          rw [ha, hb']
        subst hab
        exact ⟨(y, z, j), List.mem_singleton_self _, (Finset.mem_filter.1 hb).2⟩
    · refine ⟨[], by simp, fun _ h => False.elim (List.not_mem_nil h),
        fun a ha => (hne ⟨a, ha⟩).elim⟩
  | n + 1, U, hcard => by
    classical
    by_cases hne : U.Nonempty
    · obtain ⟨y, z, j, hy, hz, hcov⟩ := exists_pair_template_cover_half hne ht hts hW F
      let U' := U.filter fun a => ¬ dist (pairDist0 F y z j) (pairDist1 F y z j a) ≤ 1 / 8
      have hpart : #{a ∈ U | dist (pairDist0 F y z j) (pairDist1 F y z j a) ≤ 1 / 8} + #U' = #U :=
        Finset.card_filter_add_card_filter_not _
      have hU'card : #U' ≤ 2 ^ n := by
        rw [pow_succ'] at hcard
        omega
      obtain ⟨L', hL'len, hL'mem, hL'cov⟩ := exists_pair_templates_cover ht hts hW F n U' hU'card
      refine ⟨(y, z, j) :: L', by simp; omega, ?_, ?_⟩
      · intro τ hτ
        rcases List.mem_cons.1 hτ with rfl | hτ'
        · exact ⟨hy, hz⟩
        · exact ⟨fun i => (Finset.mem_filter.1 ((hL'mem τ hτ').1 i)).1,
            fun i => (Finset.mem_filter.1 ((hL'mem τ hτ').2 i)).1⟩
      · intro a ha
        by_cases hda : dist (pairDist0 F y z j) (pairDist1 F y z j a) ≤ 1 / 8
        · exact ⟨(y, z, j), List.mem_cons_self .., hda⟩
        · obtain ⟨τ, hτ, hτa⟩ := hL'cov a (Finset.mem_filter.2 ⟨ha, hda⟩)
          exact ⟨τ, List.mem_cons_of_mem _ hτ, hτa⟩
    · refine ⟨[], by simp, fun _ h => False.elim (List.not_mem_nil h),
        fun a ha => (hne ⟨a, ha⟩).elim⟩

/-! ### Disjoint-support distance and `K`-fold fiber-count bucketing -/

/-- Two finite distributions with disjoint supports have statistical distance `1`. -/
theorem dist_eq_one_of_disjoint_support {W : Type*} [Fintype W] {p q : PMF W}
    (hdisj : ∀ w, p w ≠ 0 → q w = 0) : dist p q = 1 := by
  rw [dist_eq]
  have habs (w : W) : |(p w).toReal - (q w).toReal| = (p w).toReal + (q w).toReal := by
    by_cases hp : p w = 0
    · simp [hp, abs_of_nonneg ENNReal.toReal_nonneg]
    · simp [hdisj w hp, abs_of_nonneg ENNReal.toReal_nonneg]
  simp only [habs, Finset.sum_add_distrib, sum_toReal]
  norm_num

/-- Number of `K`-tuples of `t`-bit coin strings mapping to `w` under branch selector `b`. -/
def fiberCount {W : Type*} [DecidableEq W] {t : ℕ} (f₀ f₁ : BitString t → W) (K : ℕ)
    (w : Fin K → W) (b : Fin K → Bool) : ℕ :=
  #{c : Fin K → BitString t | ∀ i, (if b i then f₁ else f₀) (c i) = w i}

lemma fiberCount_eq_card {W : Type*} [DecidableEq W] {t : ℕ} (f₀ f₁ : BitString t → W) (K : ℕ)
    (w : Fin K → W) (b : Fin K → Bool) :
    fiberCount f₀ f₁ K w b =
      #{c : Fin K → BitString t | ∀ i, (if b i then f₁ else f₀) (c i) = w i} := by
  rfl

private lemma fiberCount_eq_prod {W : Type*} [DecidableEq W] {t : ℕ}
    (f₀ f₁ : BitString t → W) (K : ℕ) (w : Fin K → W) (b : Fin K → Bool) :
    fiberCount f₀ f₁ K w b =
      ∏ i : Fin K, #{c : BitString t | (if b i then f₁ else f₀) c = w i} := by
  have hset : (univ.filter fun c : Fin K → BitString t =>
      ∀ i, (if b i then f₁ else f₀) (c i) = w i) =
      Fintype.piFinset fun i : Fin K =>
        univ.filter fun c : BitString t => (if b i then f₁ else f₀) c = w i := by
    ext c
    simp [Fintype.mem_piFinset]
  rw [fiberCount, hset, Fintype.card_piFinset]

private lemma sup_fiberCount_eq_prod {W : Type*} [DecidableEq W] {t : ℕ}
    (f₀ f₁ : BitString t → W) (K : ℕ) (w : Fin K → W) :
    Finset.univ.sup (fun b : Fin K → Bool => fiberCount f₀ f₁ K w b) =
      ∏ i : Fin K, max #{c : BitString t | f₀ c = w i} #{c : BitString t | f₁ c = w i} := by
  apply le_antisymm
  · refine Finset.sup_le fun b _ => ?_
    rw [fiberCount_eq_prod]
    refine Finset.prod_le_prod fun i _ => ?_
    cases b i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · let bBest : Fin K → Bool := fun i =>
      decide (#{c : BitString t | f₀ c = w i} ≤ #{c : BitString t | f₁ c = w i})
    refine le_trans ?_ (Finset.le_sup (f := fun b => fiberCount f₀ f₁ K w b) (mem_univ bBest))
    rw [fiberCount_eq_prod]
    refine Finset.prod_le_prod fun i _ => ?_
    dsimp only [bBest]
    by_cases h : #{c : BitString t | f₀ c = w i} ≤ #{c : BitString t | f₁ c = w i}
    · simp [h]
    · simp [h, Nat.le_of_not_le h]

private lemma sum_max_fiber_single {W : Type*} [Fintype W] [DecidableEq W] {t : ℕ}
    (f₀ f₁ : BitString t → W) :
    (∑ w : W, (max #{c : BitString t | f₀ c = w} #{c : BitString t | f₁ c = w} : ℝ)) =
      (2 ^ t : ℝ) * (1 + dist ((PMF.uniformOfFintype (BitString t)).map f₀)
        ((PMF.uniformOfFintype (BitString t)).map f₁)) := by
  let μ := PMF.uniformOfFintype (BitString t)
  have hcardB : Fintype.card (BitString t) = 2 ^ t := by
    simp [BitString, Fintype.card_bool, Fintype.card_fin]
  have hmass (f : BitString t → W) (w : W) :
      ((μ.map f) w).toReal = (#{c : BitString t | f c = w} : ℝ) / (2 ^ t : ℝ) := by
    rw [PMF.map_apply, tsum_fintype]
    simp only [μ, PMF.uniformOfFintype_apply, hcardB]
    have hfilt : (univ.filter fun c : BitString t => w = f c) =
        univ.filter fun c : BitString t => f c = w :=
      Finset.filter_congr fun _ _ => eq_comm
    have hs : ∑ c : BitString t, (if w = f c then ((2 ^ t : ℕ) : ℝ≥0∞)⁻¹ else 0) =
        (#{c : BitString t | f c = w} : ℝ≥0∞) * ((2 ^ t : ℕ) : ℝ≥0∞)⁻¹ := by
      rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul]
    rw [hs, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, div_eq_mul_inv]
    norm_cast
  have h2pos : (0 : ℝ) < (2 ^ t : ℝ) := by positivity
  rw [← sum_max_toReal (μ.map f₀) (μ.map f₁), Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [hmass f₀ w, hmass f₁ w, max_div_div_right (le_of_lt h2pos),
    mul_div_cancel₀ _ h2pos.ne']

/-- Exact formula for the sum over all `K`-tuples `w` of the maximum fiber size over `b`. -/
theorem sum_sup_fiberCount {W : Type*} [Fintype W] [DecidableEq W] {t : ℕ}
    (f₀ f₁ : BitString t → W) (K : ℕ) :
    ((∑ w : Fin K → W, Finset.univ.sup (fun b : Fin K → Bool => fiberCount f₀ f₁ K w b) : ℕ) : ℝ) =
      ((2 ^ t : ℝ) * (1 + dist ((PMF.uniformOfFintype (BitString t)).map f₀)
        ((PMF.uniformOfFintype (BitString t)).map f₁))) ^ K := by
  simp only [Nat.cast_sum, sup_fiberCount_eq_prod, Nat.cast_prod, Nat.cast_max]
  rw [← Fintype.sum_pow (fun w : W =>
    (max #{c : BitString t | f₀ c = w} #{c : BitString t | f₁ c = w} : ℝ)) K,
    sum_max_fiber_single]

private lemma sum_two_pow_range_add_one (l : ℕ) :
    (∑ i ∈ Finset.range (l + 1), 2 ^ i) + 1 = 2 ^ (l + 1) := by
  induction l with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

/-- **YES-case dyadic bucket lower bound**: when `dist = 1`, some dyadic level `j ≤ K * t` has
`(2 * 2 ^ t) ^ K ≤ (K * t + 1) * 2 ^ j * #L_j`. -/
theorem exists_bucket_large_of_dist_eq_one {W : Type*} [Fintype W] [DecidableEq W] {t : ℕ}
    (f₀ f₁ : BitString t → W) (K : ℕ)
    (hdist : dist ((PMF.uniformOfFintype (BitString t)).map f₀)
      ((PMF.uniformOfFintype (BitString t)).map f₁) = 1) :
    ∃ j : Fin (K * t + 1),
      (2 * 2 ^ t) ^ K ≤ (K * t + 1) * (2 ^ j.val *
        #{w : Fin K → W | ∃ b : Fin K → Bool, 2 ^ j.val ≤ fiberCount f₀ f₁ K w b}) := by
  let M (w : Fin K → W) : ℕ := Finset.univ.sup fun b : Fin K → Bool => fiberCount f₀ f₁ K w b
  have hsumM : ∑ w : Fin K → W, M w = (2 * 2 ^ t) ^ K := by
    have hR := sum_sup_fiberCount f₀ f₁ K
    rw [hdist] at hR
    have hR' : ((∑ w : Fin K → W, M w : ℕ) : ℝ) = (((2 * 2 ^ t) ^ K : ℕ) : ℝ) := by
      rw [hR]; push_cast; ring
    exact_mod_cast hR'
  have hM_le (w : Fin K → W) : M w ≤ 2 ^ (K * t) := by
    refine Finset.sup_le fun b _ => ?_
    calc fiberCount f₀ f₁ K w b
        ≤ Fintype.card (Fin K → BitString t) := Finset.card_le_univ _
      _ = 2 ^ (K * t) := by
          simp [BitString, Fintype.card_bool, Fintype.card_fin, pow_mul, mul_comm]
  have hbucket_sum : ∑ w : Fin K → W, M w ≤
      ∑ j : Fin (K * t + 1), 2 ^ j.val *
        #{w : Fin K → W | ∃ b : Fin K → Bool, 2 ^ j.val ≤ fiberCount f₀ f₁ K w b} := by
    calc ∑ w : Fin K → W, M w
        ≤ ∑ w : Fin K → W, ∑ j : Fin (K * t + 1), if 2 ^ j.val ≤ M w then 2 ^ j.val else 0 := by
          refine Finset.sum_le_sum fun w _ => ?_
          rcases Nat.eq_zero_or_pos (M w) with h0 | hpos
          · simp [h0]
          · set l := Nat.log 2 (M w)
            have hl_le : l ≤ K * t :=
              (Nat.log_mono_right (hM_le w)).trans_eq (Nat.log_pow (by norm_num) (K * t))
            have hlt : M w < 2 ^ (l + 1) := Nat.lt_pow_succ_log_self (by norm_num) (M w)
            have hgeom := sum_two_pow_range_add_one l
            have hle_sum : ∑ i ∈ Finset.range (l + 1), 2 ^ i ≤
                ∑ j : Fin (K * t + 1), if 2 ^ j.val ≤ M w then 2 ^ j.val else 0 := by
              rw [Fin.sum_univ_eq_sum_range (fun j => if 2 ^ j ≤ M w then 2 ^ j else 0)]
              calc ∑ i ∈ Finset.range (l + 1), 2 ^ i
                  = ∑ i ∈ Finset.range (l + 1), if 2 ^ i ≤ M w then 2 ^ i else 0 := by
                    refine Finset.sum_congr rfl fun i hi => ?_
                    have hi' : 2 ^ i ≤ M w :=
                      (Nat.pow_le_pow_right (by norm_num)
                        (Nat.le_of_lt_succ (Finset.mem_range.1 hi))).trans
                        (Nat.pow_log_le_self 2 hpos.ne')
                    simp [hi']
                _ ≤ ∑ i ∈ Finset.range (K * t + 1), if 2 ^ i ≤ M w then 2 ^ i else 0 :=
                    Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
            omega
      _ = ∑ j : Fin (K * t + 1), ∑ w : Fin K → W, if 2 ^ j.val ≤ M w then 2 ^ j.val else 0 :=
          Finset.sum_comm
      _ = ∑ j : Fin (K * t + 1), 2 ^ j.val *
            #{w : Fin K → W | ∃ b : Fin K → Bool, 2 ^ j.val ≤ fiberCount f₀ f₁ K w b} := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
          congr 2; ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, M]
          constructor
          · intro h
            by_contra hno
            push Not at hno
            have hlt : Finset.univ.sup (fun b => fiberCount f₀ f₁ K w b) < 2 ^ j.val := by
              rw [Finset.sup_lt_iff (Nat.two_pow_pos j.val)]
              exact fun b _ => hno b
            omega
          · rintro ⟨b, hb⟩
            exact hb.trans (Finset.le_sup (f := fun b => fiberCount f₀ f₁ K w b) (mem_univ b))
  -- Pigeonhole on `j : Fin (K * t + 1)`.
  by_contra hall
  push Not at hall
  have hlt : ∑ j : Fin (K * t + 1),
      (K * t + 1) * (2 ^ j.val *
        #{w : Fin K → W | ∃ b : Fin K → Bool, 2 ^ j.val ≤ fiberCount f₀ f₁ K w b}) <
      ∑ _j : Fin (K * t + 1), (2 * 2 ^ t) ^ K :=
    Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.2 ⟨⟨0, Nat.succ_pos _⟩⟩)
      fun j _ => hall j
  rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt
  have hmul := Nat.mul_le_mul_left (K * t + 1) (hsumM ▸ hbucket_sum)
  omega

/-- **NO-case dyadic bucket upper bound**: when `dist ≤ 1 / 8`, every dyadic level `j` satisfies
`8 ^ K * (2 ^ j * #L'_j) ≤ 2 * (9 * 2 ^ t) ^ K`. -/
theorem card_bucket_small_of_dist_le {W : Type*} [Fintype W] [DecidableEq W] {t : ℕ}
    (f₀ f₁ : BitString t → W) (K : ℕ)
    (hdist : dist ((PMF.uniformOfFintype (BitString t)).map f₀)
      ((PMF.uniformOfFintype (BitString t)).map f₁) ≤ 1 / 8)
    (j : Fin (K * t + 1)) :
    8 ^ K * (2 ^ j.val *
      #{w : Fin K → W | ∃ b : Fin K → Bool, 2 ^ j.val ≤ 2 * fiberCount f₀ f₁ K w b}) ≤
      2 * (9 * 2 ^ t) ^ K := by
  let M (w : Fin K → W) : ℕ := Finset.univ.sup fun b : Fin K → Bool => fiberCount f₀ f₁ K w b
  let S := univ.filter fun w : Fin K → W =>
    ∃ b : Fin K → Bool, 2 ^ j.val ≤ 2 * fiberCount f₀ f₁ K w b
  have hcard_le : 2 ^ j.val * #S ≤ 2 * ∑ w : Fin K → W, M w := by
    calc 2 ^ j.val * #S
        = ∑ _w ∈ S, 2 ^ j.val := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ w ∈ S, 2 * M w := by
          refine Finset.sum_le_sum fun w hw => ?_
          obtain ⟨b, hb⟩ := (Finset.mem_filter.1 hw).2
          exact hb.trans (Nat.mul_le_mul_left 2
            (Finset.le_sup (f := fun b => fiberCount f₀ f₁ K w b) (mem_univ b)))
      _ = 2 * ∑ w ∈ S, M w := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * ∑ w : Fin K → W, M w :=
          Nat.mul_le_mul_left 2 (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
  have hsum_real : ((∑ w : Fin K → W, M w : ℕ) : ℝ) ≤ ((9 / 8 : ℝ) * (2 ^ t : ℝ)) ^ K := by
    rw [sum_sup_fiberCount]
    refine pow_le_pow_left₀ (by positivity) ?_ K
    have h2 : (0 : ℝ) ≤ (2 ^ t : ℝ) := by positivity
    nlinarith
  have hreal : ((8 ^ K * (2 ^ j.val * #S) : ℕ) : ℝ) ≤ ((2 * (9 * 2 ^ t) ^ K : ℕ) : ℝ) := by
    have hcard_r : ((2 ^ j.val * #S : ℕ) : ℝ) ≤ 2 * ((∑ w : Fin K → W, M w : ℕ) : ℝ) := by
      exact_mod_cast hcard_le
    calc ((8 ^ K * (2 ^ j.val * #S) : ℕ) : ℝ)
        = (8 : ℝ) ^ K * ((2 ^ j.val * #S : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (8 : ℝ) ^ K * (2 * ((9 / 8 : ℝ) * (2 ^ t : ℝ)) ^ K) := by
          refine mul_le_mul_of_nonneg_left (hcard_r.trans ?_) (by positivity)
          linarith
      _ = ((2 * (9 * 2 ^ t) ^ K : ℕ) : ℝ) := by
          push_cast
          rw [mul_pow, div_pow, mul_pow]
          have h8 : (8 : ℝ) ^ K ≠ 0 := by positivity
          field_simp
  exact_mod_cast hreal

/-- Elementary gap arithmetic: for all `t`, `16 * ((4 * t + 16) * t + 1) * 9 ^ (4 * t + 16) ≤
16 ^ (4 * t + 16)`. -/
theorem sixteen_mul_bucket_nine_pow_le :
    ∀ t : ℕ, 16 * ((4 * t + 16) * t + 1) * 9 ^ (4 * t + 16) ≤ 16 ^ (4 * t + 16)
  | 0 => by decide
  | 1 => by decide
  | n + 2 => by
    have ih := sixteen_mul_bucket_nine_pow_le (n + 1)
    have hstep : ((4 * (n + 2) + 16) * (n + 2) + 1) ≤ 9 * ((4 * (n + 1) + 16) * (n + 1) + 1) := by
      nlinarith
    have hpow : 16 ^ (4 * (n + 2) + 16) = 65536 * 16 ^ (4 * (n + 1) + 16) := by
      rw [show 4 * (n + 2) + 16 = (4 * (n + 1) + 16) + 4 by omega, pow_add]; ring
    have h9 : 9 ^ (4 * (n + 2) + 16) = 6561 * 9 ^ (4 * (n + 1) + 16) := by
      rw [show 4 * (n + 2) + 16 = (4 * (n + 1) + 16) + 4 by omega, pow_add]; ring
    rw [hpow, h9]
    calc 16 * ((4 * (n + 2) + 16) * (n + 2) + 1) * (6561 * 9 ^ (4 * (n + 1) + 16))
        ≤ 16 * (9 * ((4 * (n + 1) + 16) * (n + 1) + 1)) * (6561 * 9 ^ (4 * (n + 1) + 16)) := by
          gcongr
      _ = 59049 * (16 * ((4 * (n + 1) + 16) * (n + 1) + 1) * 9 ^ (4 * (n + 1) + 16)) := by ring
      _ ≤ 59049 * 16 ^ (4 * (n + 1) + 16) := Nat.mul_le_mul_left 59049 ih
      _ ≤ 65536 * 16 ^ (4 * (n + 1) + 16) := Nat.mul_le_mul_right _ (by omega)

end Papers.arxiv_1706_07851
