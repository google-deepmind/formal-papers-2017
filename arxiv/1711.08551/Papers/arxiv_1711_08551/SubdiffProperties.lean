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
public import PaperLib.Optimization.VariationalAnalysis.ClarkeCalculus
public import PaperLib.Optimization.VariationalAnalysis.ClarkeInverse
public import PaperLib.Optimization.VariationalAnalysis.HorizonClarke
public import PaperLib.Optimization.VariationalAnalysis.MordukhovichSubdiff

import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
import PaperLib.Optimization.VariationalAnalysis.LimitingCalculus
import PaperLib.Optimization.VariationalAnalysis.LimitingCoincidence
import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff
import PaperLib.Optimization.VariationalAnalysis.LimitingSumRule
import PaperLib.Optimization.VariationalAnalysis.MordukhovichCalculus
import PaperLib.Optimization.VariationalAnalysis.NormalCone
import PaperLib.Optimization.VariationalAnalysis.SymmetricSubdifferential
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Preliminaries: Mordukhovich Subdifferential Calculus Rules

Formalizes Section 2 (`Preliminaries`, Propositions 2.1–2.7) of Tuyen–Yao–Wen
(`arXiv:1711.08551v2`) on canonical `VariationalAnalysis` carriers under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

## Main declarations

- **Scaling**: `mordukhovichSubdiff_smul_of_pos`, `mordukhovichSubdiff_smul_of_nonneg`,
  `mordukhovichSubdiffReal_smul_of_pos`, `mordukhovichSubdiffReal_smul_of_nonneg`,
  `mordukhovichSubdiffReal_smul_of_nonneg_of_isLocallyLipschitzAt`.
- **Compactness & norm bounds**: `mordukhovichSubdiffReal_subset_closedBall`,
  `isClosed_mordukhovichSubdiffReal_of_isLocallyLipschitzAt`, `isCompact_mordukhovichSubdiffReal`,
  `isCompact_mordukhovichSubdiffReal_of_isLocallyLipschitzAt`,
  `nonempty_isCompact_mordukhovichSubdiffReal`, `Problem.nonempty_symSubdiff`,
  `Problem.isCompact_symSubdiff`, `Problem.symSubdiff_subset_closedBall`.
- **Sum & pointwise maximum rules**: `mordukhovichSubdiff_sum_subset`,
  `mordukhovichSubdiffReal_sum_subset`, `mordukhovichSubdiffReal_add_subset`,
  `isLocallyLipschitzAt_finsetSup'_univ`, `mordukhovichSubdiffReal_finsetSup'_subset`,
  `mordukhovichSubdiffReal_finsetSup'_subset_sum`.
- **Chain & penalty subdifferential rules**: `mordukhovichSubdiffReal_comp_subset`,
  `mordukhovichSubdiffReal_comp_eq_of_hasStrictDerivAt`,
  `mordukhovichSubdiffReal_comp_subset_of_hasStrictDerivAt`,
  `mordukhovichSubdiffReal_comp_sq_max_zero_eq`, `mordukhovichSubdiffReal_comp_sq_subset`.
- **Fermat & graph-closedness rules**: `zero_mem_mordukhovichSubdiff_of_isLocalMin`,
  `zero_mem_mordukhovichSubdiffReal_of_isLocalMin`, `mem_mordukhovichSubdiff_of_tendsto`,
  `mem_mordukhovichSubdiffReal_of_tendsto_of_continuousAt`,
  `mem_mordukhovichSubdiffReal_of_tendsto_of_isLocallyLipschitzAt`,
  `isClosed_mordukhovichSubdiffReal`, `Problem.mem_symSubdiff_of_tendsto`.

## Source correspondence

- Proposition 2.1 (`OPTL-D-17-00448_R2.tex:129-130`): `mordukhovichSubdiff_smul_*`,
  `mordukhovichSubdiffReal_smul_*`.
- Proposition 2.2 (`OPTL-D-17-00448_R2.tex:132-134`):
  `mordukhovichSubdiffReal_subset_closedBall`, `nonempty_isCompact_mordukhovichSubdiffReal`.
- Proposition 2.3 (`OPTL-D-17-00448_R2.tex:136-141`): `mordukhovichSubdiff_sum_subset`,
  `mordukhovichSubdiffReal_sum_subset`.
- Proposition 2.4 (`OPTL-D-17-00448_R2.tex:143-151`): `isLocallyLipschitzAt_finsetSup'_univ`,
  `mordukhovichSubdiffReal_finsetSup'_subset`, `mordukhovichSubdiffReal_finsetSup'_subset_sum`.
- Proposition 2.5 (`OPTL-D-17-00448_R2.tex:153-161`): `mordukhovichSubdiffReal_comp_subset`,
  `mordukhovichSubdiffReal_comp_eq_of_hasStrictDerivAt`.
- Proposition 2.6 (`OPTL-D-17-00448_R2.tex:163-164`):
  `zero_mem_mordukhovichSubdiff_of_isLocalMin`, `zero_mem_mordukhovichSubdiffReal_of_isLocalMin`.
- Proposition 2.7 (`OPTL-D-17-00448_R2.tex:165-166`): `mem_mordukhovichSubdiff_of_tendsto`,
  `mem_mordukhovichSubdiffReal_of_tendsto_of_continuousAt`, `Problem.mem_symSubdiff_of_tendsto`.

## Formalization Notes

See `README.md` (`## Formalization Notes`) and `Papers.arxiv_1711_08551.Errata` regarding
Proposition 2.1 at `λ = 0` when `∂φ(xBar) = ∅` and Proposition 2.7 without `φ`-attentive
convergence `φ(u_k) → φ(xBar)`.
-/

public section

open Filter Set VariationalAnalysis
open scoped Topology NNReal Pointwise InnerProductSpace

namespace Papers.arxiv_1711_08551

/-! ### Private Helpers -/

private lemma inv_nat_pos (n : ℕ) : (0 : ℝ) < (1 : ℝ) / ((n : ℝ) + 1) := by positivity

private lemma tendsto_inv_nat : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private lemma opNorm_innerSL_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (v : H) : ‖innerSL ℝ v‖ = ‖v‖ :=
  (show innerSL ℝ v = InnerProductSpace.toDual ℝ H v by ext _; rfl) ▸
    (InnerProductSpace.toDual ℝ H).norm_map v

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) : Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simpa [Finset.sum_insert hi] using
      (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_norm_zero_of_weakDual_tendsto_zero {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] {η : ℕ → StrongDual ℝ X}
    (hη : Tendsto (fun n ↦ WeakDual.toStrongDual.symm (η n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ‖η n‖) atTop (𝓝 0) := by
  let b := Module.finBasis ℝ X
  let T : X →L[ℝ] (Fin (Module.finrank ℝ X) → ℝ) := b.equivFun.toLinearMap.toContinuousLinearMap
  have hbound : ∀ n, ‖η n‖ ≤ ∑ i : Fin (Module.finrank ℝ X), ‖T‖ * ‖η n (b i)‖ := fun n ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg T) (norm_nonneg _)) fun x ↦ ?_
    have hsum : η n x = ∑ i, b.equivFun x i * η n (b i) := by
      conv_lhs => rw [← b.sum_repr x]
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]; rfl
    calc ‖η n x‖ = ‖∑ i, b.equivFun x i * η n (b i)‖ := by rw [hsum]
      _ ≤ ∑ i, ‖b.equivFun x i * η n (b i)‖ := norm_sum_le _ _
      _ ≤ ∑ i, (‖T‖ * ‖η n (b i)‖) * ‖x‖ := Finset.sum_le_sum fun i _ ↦ by
        rw [norm_mul]; have hc := (norm_le_pi_norm (T x) i).trans (T.le_opNorm x)
        exact (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans_eq (by ring)
      _ = (∑ i, ‖T‖ * ‖η n (b i)‖) * ‖x‖ := by rw [Finset.sum_mul]
  refine squeeze_zero (fun n ↦ norm_nonneg (η n)) hbound (tendsto_finset_sum_zero Finset.univ ?_)
  intro i _
  have h1 :=
    (((WeakDual.eval_continuous (b i)).tendsto (0 : WeakDual ℝ X)).comp hη).norm.const_mul ‖T‖
  have h0 : ‖T‖ * ‖(0 : WeakDual ℝ X) (b i)‖ = 0 := by change ‖T‖ * ‖(0 : ℝ)‖ = 0; simp
  rwa [h0] at h1

private lemma tendsto_of_weakDual_tendsto_finiteDim {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] {η : ℕ → StrongDual ℝ X} {ξ : StrongDual ℝ X}
    (hη : Tendsto (fun n ↦ WeakDual.toStrongDual.symm (η n)) atTop
      (𝓝 (WeakDual.toStrongDual.symm ξ))) : Tendsto η atTop (𝓝 ξ) := by
  have hsub : Tendsto (fun n ↦ WeakDual.toStrongDual.symm (η n - ξ)) atTop (𝓝 0) := by
    simpa using hη.sub_const (WeakDual.toStrongDual.symm ξ)
  exact tendsto_iff_norm_sub_tendsto_zero.2 (tendsto_norm_zero_of_weakDual_tendsto_zero hsub)

private lemma isLocallyLipschitzAt_const {X : Type*} [SeminormedAddCommGroup X]
    (c : ℝ) (x : X) : IsLocallyLipschitzAt (fun _ : X ↦ c) x :=
  ⟨0, le_rfl, univ, univ_mem, fun _ _ _ _ ↦ by simp⟩

private lemma isLocallyLipschitzAt_smul {X : Type*} [SeminormedAddCommGroup X]
    {f : X → ℝ} {x : X} (hf : IsLocallyLipschitzAt f x) (c : ℝ) :
    IsLocallyLipschitzAt (fun z ↦ c * f z) x := by
  obtain ⟨K, hK, U, hU, hLip⟩ := hf
  refine ⟨|c| * K, mul_nonneg (abs_nonneg c) hK, U, hU, fun y hy z hz ↦ ?_⟩
  rw [← mul_sub, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hLip y hy z hz) (abs_nonneg c)

private lemma isLocallyLipschitzAt_finset_sum {X : Type*} [SeminormedAddCommGroup X]
    {ι : Type*} (s : Finset ι) {φ : ι → X → ℝ} {x : X}
    (hφ : ∀ l ∈ s, IsLocallyLipschitzAt (φ l) x) :
    IsLocallyLipschitzAt (fun z ↦ ∑ l ∈ s, φ l z) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isLocallyLipschitzAt_const 0 x
  | insert a s ha ih =>
    have hfun : (fun z ↦ ∑ l ∈ insert a s, φ l z) = φ a + fun z ↦ ∑ l ∈ s, φ l z := by
      ext z; simp [Finset.sum_insert ha]
    rw [hfun]; exact (hφ a (Finset.mem_insert_self a s)).add
      (ih fun l hl ↦ hφ l (Finset.mem_insert_of_mem hl))

private lemma smul_mem_analyticEpsSubdiff_of_pos {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] {ε c : ℝ} (hc : 0 < c) {φ : X → EReal} {x : X} {ξ : StrongDual ℝ X}
    (hξ : ξ ∈ analyticEpsSubdiff ε φ x) :
    c • ξ ∈ analyticEpsSubdiff (c * ε) (fun z ↦ (c : EReal) * φ z) x := by
  rcases mem_analyticEpsSubdiff_iff.1 hξ with ⟨hε, hbot, htop, hineq⟩
  have hcx : (c : EReal) * φ x = ((c * (φ x).toReal : ℝ) : EReal) := by
    rw [EReal.coe_mul, EReal.coe_toReal htop hbot]
  refine mem_analyticEpsSubdiff_iff.2 ⟨mul_nonneg hc.le hε, ?_, ?_, fun η hη ↦ ?_⟩
  · rw [hcx]; exact EReal.coe_ne_bot _
  · rw [hcx]; exact EReal.coe_ne_top _
  · filter_upwards [hineq (η / c) (div_pos hη hc)] with y hy
    have hmul : (c : EReal) * (((φ x).toReal + ξ (y - x) -
        (ε + η / c) * ‖y - x‖ : ℝ) : EReal) ≤ (c : EReal) * φ y :=
      mul_le_mul_of_nonneg_left hy (EReal.coe_nonneg.2 hc.le)
    rw [← EReal.coe_mul] at hmul
    refine le_trans (le_of_eq (congrArg (fun t : ℝ ↦ (t : EReal)) ?_)) hmul
    rw [hcx, EReal.toReal_coe]
    change c * (φ x).toReal + c * ξ (y - x) - (c * ε + η) * ‖y - x‖ =
      c * ((φ x).toReal + ξ (y - x) - (ε + η / c) * ‖y - x‖)
    field_simp

private lemma continuousOn_of_lipschitzBound {X : Type*} [SeminormedAddCommGroup X] {K : ℝ}
    {f : X → ℝ} {S : Set X} (hK : 0 ≤ K) (hLip : ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ K * ‖x - y‖) :
    ContinuousOn f S :=
  (lipschitzOnWith_iff_dist_le_mul.2 fun x hx y hy ↦ by
    simpa [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal K hK] using hLip x hx y hy :
      LipschitzOnWith K.toNNReal f S).continuousOn

private lemma finset_sum_subset_sum {ι M : Type*} [AddCommMonoid M] (s : Finset ι)
    {A B : ι → Set M} (h : ∀ l ∈ s, A l ⊆ B l) : ∑ l ∈ s, A l ⊆ ∑ l ∈ s, B l := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact Set.add_subset_add (h a (Finset.mem_insert_self a s))
      (ih fun l hl ↦ h l (Finset.mem_insert_of_mem hl))

private lemma exists_of_mem_finset_sum_smul {ι M : Type*} [AddCommMonoid M] [SMul ℝ M]
    (s : Finset ι) (lam : ι → ℝ) (S : ι → Set M) {ξ : M} (hξ : ξ ∈ ∑ l ∈ s, lam l • S l) :
    ∃ xi : ι → M, (∀ l ∈ s, xi l ∈ S l) ∧ ξ = ∑ l ∈ s, lam l • xi l := by
  classical
  induction s using Finset.induction_on generalizing ξ with
  | empty =>
    simp only [Finset.sum_empty, Set.mem_zero] at hξ
    exact ⟨fun _ ↦ 0, fun _ hl ↦ False.elim (Finset.notMem_empty _ hl), hξ⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at hξ
    rcases Set.mem_add.1 hξ with ⟨u, hu, v, hv, rfl⟩
    rcases Set.mem_smul_set.1 hu with ⟨η, hη, rfl⟩
    obtain ⟨xi, hxi, rfl⟩ := ih hv
    refine ⟨Function.update xi a η, fun l hl ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.1 hl with rfl | hl'
      · simp [hη]
      · have hne : l ≠ a := fun h ↦ ha (h ▸ hl')
        simp [Function.update_of_ne hne, hxi l hl']
    · rw [Finset.sum_insert ha, Function.update_self]
      congr 1
      exact Finset.sum_congr rfl fun l hl ↦ by
        have hne : l ≠ a := fun h ↦ ha (h ▸ hl)
        rw [Function.update_of_ne hne]

/-! ### 1. Nonnegative Scaling -/

section Scaling

/-- Positive scalar homogeneity of the extended-real Mordukhovich subdifferential. -/
theorem mordukhovichSubdiff_smul_of_pos {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {φ : X → EReal} {xBar : X} {lam : ℝ} (hlam : 0 < lam) :
    mordukhovichSubdiff (fun x ↦ (lam : EReal) * φ x) xBar =
      lam • mordukhovichSubdiff φ xBar := by
  have hsub : ∀ {ψ : X → EReal} {a : ℝ}, 0 < a →
      a • mordukhovichSubdiff ψ xBar ⊆ mordukhovichSubdiff (fun x ↦ (a : EReal) * ψ x) xBar := by
    rintro ψ a ha _ ⟨ξ, hξ, rfl⟩
    rcases mem_mordukhovichSubdiff_iff.1 hξ with ⟨hbot, htop, u, ε, η, hε0, hε, hu, hval, hmem, hw⟩
    have hax : (a : EReal) * ψ xBar = ((a * (ψ xBar).toReal : ℝ) : EReal) := by
      rw [EReal.coe_mul, EReal.coe_toReal htop hbot]
    have htoReal : Tendsto (fun n ↦ (ψ (u n)).toReal) atTop (𝓝 (ψ xBar).toReal) :=
      (EReal.tendsto_toReal htop hbot).comp hval
    have hval_a : Tendsto (fun n ↦ (a : EReal) * ψ (u n)) atTop (𝓝 ((a : EReal) * ψ xBar)) := by
      rw [hax]
      refine ((continuous_coe_real_ereal.tendsto (a * (ψ xBar).toReal)).comp
        (htoReal.const_mul a)).congr fun n ↦ ?_
      dsimp only [Function.comp_apply]
      rw [EReal.coe_mul, EReal.coe_toReal (hmem n).2.2.1 (hmem n).2.1]
    refine mem_mordukhovichSubdiff_iff.2 ⟨hax ▸ EReal.coe_ne_bot _, hax ▸ EReal.coe_ne_top _, u,
      fun n ↦ a * ε n, fun n ↦ a • η n, fun n ↦ mul_nonneg ha.le (hε0 n),
      by simpa using hε.const_mul a, hu, hval_a,
      fun n ↦ smul_mem_analyticEpsSubdiff_of_pos ha (hmem n),
      by simpa only [← map_smul] using hw.const_smul a⟩
  refine Subset.antisymm (fun ζ hζ ↦ ?_) (hsub hlam)
  have hfun : φ = fun x ↦ ((lam⁻¹ : ℝ) : EReal) * ((lam : EReal) * φ x) := by
    ext x; rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hlam.ne', EReal.coe_one, one_mul]
  have hmem : lam⁻¹ • ζ ∈ mordukhovichSubdiff φ xBar := by
    rw [hfun]; exact hsub (inv_pos.2 hlam) ⟨ζ, hζ, rfl⟩
  exact ⟨lam⁻¹ • ζ, hmem, smul_inv_smul₀ hlam.ne' ζ⟩

/-- Nonnegative scalar homogeneity of `mordukhovichSubdiff` when the subdifferential is nonempty.
(Without nonemptiness, equality can fail at `lam = 0`; see `Errata.lean`.) -/
theorem mordukhovichSubdiff_smul_of_nonneg {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {φ : X → EReal} {xBar : X} (hne : (mordukhovichSubdiff φ xBar).Nonempty)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    mordukhovichSubdiff (fun x ↦ (lam : EReal) * φ x) xBar =
      lam • mordukhovichSubdiff φ xBar := by
  rcases eq_or_lt_of_le hlam with rfl | hpos
  · have hzero : (fun x ↦ ((0 : ℝ) : EReal) * φ x) = fun _ : X ↦ ((0 : ℝ) : EReal) := by
      ext x; simp
    rw [hzero, show mordukhovichSubdiff (fun _ : X ↦ ((0 : ℝ) : EReal)) xBar =
      mordukhovichSubdiffReal (0 : X → ℝ) xBar from rfl, mordukhovichSubdiffReal_zero,
      zero_smul_set hne]
    rfl
  · exact mordukhovichSubdiff_smul_of_pos hpos

/-- Positive scalar multiplication rule for `mordukhovichSubdiffReal`. -/
theorem mordukhovichSubdiffReal_smul_of_pos {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] {φ : X → ℝ} {xBar : X} {lam : ℝ} (hlam : 0 < lam) :
    mordukhovichSubdiffReal (fun x ↦ lam * φ x) xBar = lam • mordukhovichSubdiffReal φ xBar :=
  VariationalAnalysis.mordukhovichSubdiffReal_smul_of_pos hlam

/-- Nonnegative scalar multiplication rule for `mordukhovichSubdiffReal` when nonempty. -/
theorem mordukhovichSubdiffReal_smul_of_nonneg {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {φ : X → ℝ} {xBar : X} (hne : (mordukhovichSubdiffReal φ xBar).Nonempty)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    mordukhovichSubdiffReal (fun x ↦ lam * φ x) xBar = lam • mordukhovichSubdiffReal φ xBar :=
  VariationalAnalysis.mordukhovichSubdiffReal_smul_of_nonneg hne hlam

/-- Nonnegative scalar multiplication rule for `mordukhovichSubdiffReal` at a locally Lipschitz
point in a finite-dimensional inner product space. -/
theorem mordukhovichSubdiffReal_smul_of_nonneg_of_isLocallyLipschitzAt {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {φ : H → ℝ} {xBar : H} (hφ : IsLocallyLipschitzAt φ xBar) {lam : ℝ} (hlam : 0 ≤ lam) :
    mordukhovichSubdiffReal (fun x ↦ lam * φ x) xBar = lam • mordukhovichSubdiffReal φ xBar :=
  VariationalAnalysis.mordukhovichSubdiffReal_smul_of_nonneg
    (nonempty_mordukhovichSubdiffReal_of_isLocallyLipschitzAt hφ) hlam

end Scaling

/-! ### 2. Compactness and Norm Bounds -/

section Compactness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- If `φ` is locally Lipschitz at `xBar` with modulus `L`, then `∂φ(xBar) ⊆ closedBall 0 L`. -/
theorem mordukhovichSubdiffReal_subset_closedBall {L : ℝ} {φ : H → ℝ} {xBar : H}
    (hφ : IsLocallyLipschitzWithAt L φ xBar) :
    mordukhovichSubdiffReal φ xBar ⊆ Metric.closedBall 0 L := fun ξ hξ ↦ by
  have hlip := hφ.isLocallyLipschitzAt
  have hcl : (InnerProductSpace.toDual ℝ H).symm ξ ∈ clarkeGradSubdiff φ xBar :=
    innerSymmetricSubdiff_coe_subset_clarkeGradSubdiff hlip
      (innerLimitingSubdiff_subset_innerSymmetricSubdiff _ _
        ((mem_mordukhovichSubdiffReal_iff_innerLimitingSubdiff hlip).1 hξ))
  have hnorm : ‖ξ‖ ≤ L := by
    rw [← (InnerProductSpace.toDual ℝ H).symm.norm_map ξ]
    exact hφ.norm_le_of_mem_clarkeGradSubdiff hcl
  simpa [Metric.mem_closedBall, dist_zero_right] using hnorm

/-- In finite dimensions, `mordukhovichSubdiffReal φ xBar` is closed at a locally Lipschitz
point. -/
theorem isClosed_mordukhovichSubdiffReal_of_isLocallyLipschitzAt {φ : H → ℝ} {xBar : H}
    (hφ : IsLocallyLipschitzAt φ xBar) : IsClosed (mordukhovichSubdiffReal φ xBar) := by
  rw [mordukhovichSubdiffReal_eq_limitingSubdiff_of_isLocallyLipschitzAt hφ]
  exact isClosed_limitingSubdiff _ _

/-- If `φ` is locally Lipschitz at `xBar` with modulus `L`, `∂φ(xBar)` is compact. -/
theorem isCompact_mordukhovichSubdiffReal {L : ℝ} {φ : H → ℝ} {xBar : H}
    (hφ : IsLocallyLipschitzWithAt L φ xBar) : IsCompact (mordukhovichSubdiffReal φ xBar) :=
  (isCompact_closedBall (0 : StrongDual ℝ H) L).of_isClosed_subset
    (isClosed_mordukhovichSubdiffReal_of_isLocallyLipschitzAt hφ.isLocallyLipschitzAt)
    (mordukhovichSubdiffReal_subset_closedBall hφ)

/-- If `φ` is locally Lipschitz at `xBar`, then `∂φ(xBar)` is compact. -/
theorem isCompact_mordukhovichSubdiffReal_of_isLocallyLipschitzAt {φ : H → ℝ} {xBar : H}
    (hφ : IsLocallyLipschitzAt φ xBar) : IsCompact (mordukhovichSubdiffReal φ xBar) := by
  obtain ⟨L, hL⟩ := hφ; exact isCompact_mordukhovichSubdiffReal hL

/-- Proposition 2.2: if `φ` is locally Lipschitz around `xBar` with modulus `L`, then
`∂φ(xBar)` is nonempty and compact. -/
theorem nonempty_isCompact_mordukhovichSubdiffReal {L : ℝ} {φ : H → ℝ} {xBar : H}
    (hφ : IsLocallyLipschitzWithAt L φ xBar) :
    (mordukhovichSubdiffReal φ xBar).Nonempty ∧ IsCompact (mordukhovichSubdiffReal φ xBar) :=
  ⟨nonempty_mordukhovichSubdiffReal_of_isLocallyLipschitzAt hφ.isLocallyLipschitzAt,
    isCompact_mordukhovichSubdiffReal hφ⟩

/-- The symmetrized equality subdifferential `P.symSubdiff j x` is nonempty. -/
theorem Problem.nonempty_symSubdiff {p m r : ℕ} (P : Problem H p m r) (j : Fin r) (x : H) :
    (P.symSubdiff j x).Nonempty := by
  obtain ⟨γ, hγ⟩ := nonempty_mordukhovichSubdiffReal_of_isLocallyLipschitzAt
    (locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 (P.hh_lip j) x)
  exact ⟨γ, Or.inl hγ⟩

/-- The symmetrized equality subdifferential `P.symSubdiff j x` is compact. -/
theorem Problem.isCompact_symSubdiff {p m r : ℕ} (P : Problem H p m r) (j : Fin r) (x : H) :
    IsCompact (P.symSubdiff j x) := by
  have hlip : IsLocallyLipschitzAt (P.h j) x :=
    locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 (P.hh_lip j) x
  exact (isCompact_mordukhovichSubdiffReal_of_isLocallyLipschitzAt hlip).union
    (isCompact_mordukhovichSubdiffReal_of_isLocallyLipschitzAt hlip.neg)

/-- If `P.h j` is locally Lipschitz at `x` with modulus `L`, then
`P.symSubdiff j x ⊆ closedBall 0 L`. -/
theorem Problem.symSubdiff_subset_closedBall {p m r : ℕ} (P : Problem H p m r) {L : ℝ}
    {j : Fin r} {x : H} (hLip : IsLocallyLipschitzWithAt L (P.h j) x) :
    P.symSubdiff j x ⊆ Metric.closedBall 0 L :=
  Set.union_subset (mordukhovichSubdiffReal_subset_closedBall hLip)
    (mordukhovichSubdiffReal_subset_closedBall hLip.neg)

end Compactness

/-! ### 3. Sum Rule -/

section SumRule

private lemma add_coe_le_coe_iff {a : EReal} {c b : ℝ} :
    a + (c : EReal) ≤ (b : EReal) ↔ a ≤ ((b - c : ℝ) : EReal) := by
  cases a with
  | bot => simp
  | top =>
    rw [EReal.top_add_coe]
    exact ⟨fun h ↦ absurd (top_le_iff.1 h) (EReal.coe_ne_top _),
      fun h ↦ absurd (top_le_iff.1 h) (EReal.coe_ne_top _)⟩
  | coe r =>
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma coe_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    ((∑ l ∈ s, g l : ℝ) : EReal) = ∑ l ∈ s, (g l : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

private lemma isLocallyLowerSemicontinuousAt_add_coe {E : Type*} [NormedAddCommGroup E]
    {f : E → EReal} {g : E → ℝ} {x : E}
    (hf : IsLocallyLowerSemicontinuousAt f x) (hg : IsLocallyLipschitzAt g x) :
    IsLocallyLowerSemicontinuousAt (fun z ↦ f z + (g z : EReal)) x := by
  have hgc : ContinuousAt g x := hg.continuousAt
  obtain ⟨hbot, htop, r₁, hr₁, hcl⟩ :=
    isLocallyLowerSemicontinuousAt_iff_isClosed_epigraph_inter.1 hf
  obtain ⟨K, hK, U, hU, hLip⟩ := hg
  obtain ⟨rL, hrL, hballL⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨r₂, hr₂, hball₂⟩ :=
    Metric.mem_nhds_iff.1 (hgc.eventually (Metric.ball_mem_nhds (g x) (half_pos hr₁)))
  let δ : ℝ := min (r₁ / 2) (min (rL / 2) (r₂ / 2))
  have hδ : 0 < δ := lt_min (half_pos hr₁) (lt_min (half_pos hrL) (half_pos hr₂))
  have hcb_U : Metric.closedBall x δ ⊆ U := fun z hz ↦ hballL <| Metric.mem_ball.2 <|
    (Metric.mem_closedBall.1 hz).trans_lt
      ((min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hrL)))
  have hg_cont : ContinuousOn g (Metric.closedBall x δ) :=
    continuousOn_of_lipschitzBound hK fun y hy z hz ↦ hLip y (hcb_U hy) z (hcb_U hz)
  have hfg_x : f x + (g x : EReal) = (((f x).toReal + g x : ℝ) : EReal) := by
    rw [EReal.coe_add, EReal.coe_toReal htop hbot]
  refine isLocallyLowerSemicontinuousAt_iff_isClosed_epigraph_inter.2
    ⟨hfg_x ▸ EReal.coe_ne_bot _, hfg_x ▸ EReal.coe_ne_top _, δ, hδ, ?_⟩
  rw [hfg_x, EReal.toReal_coe]
  refine isSeqClosed_iff_isClosed.1 fun p q hp hlim ↦ ?_
  have hq_box : q ∈ Metric.closedBall x δ ×ˢ Metric.closedBall ((f x).toReal + g x) δ :=
    (Metric.isClosed_closedBall.prod Metric.isClosed_closedBall).mem_of_tendsto hlim
      (Eventually.of_forall fun n ↦ (hp n).2)
  have hp1_lim := (continuous_fst.tendsto q).comp hlim
  have hp2_lim := (continuous_snd.tendsto q).comp hlim
  have hg_lim : Tendsto (fun n ↦ g (p n).1) atTop (𝓝 (g q.1)) :=
    (hg_cont q.1 hq_box.1).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hp1_lim
        (Eventually.of_forall fun n ↦ (hp n).2.1))
  let rSeq : ℕ → E × ℝ := fun n ↦ ((p n).1, (p n).2 - g (p n).1)
  have hrSeq_mem : ∀ n, rSeq n ∈ epigraph f ∩
      (Metric.closedBall x r₁ ×ˢ Metric.closedBall (f x).toReal r₁) := fun n ↦ by
    have hpn := hp n
    have hδ_r₁ : δ ≤ r₁ / 2 := min_le_left _ _
    have hp1_ball : (p n).1 ∈ Metric.ball x r₂ := Metric.mem_ball.2 <|
      (Metric.mem_closedBall.1 hpn.2.1).trans_lt
        ((min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr₂)))
    have hg_diff : |g (p n).1 - g x| < r₁ / 2 := by
      simpa [Real.dist_eq] using Metric.mem_ball.1 (hball₂ hp1_ball)
    have hp2_diff : |(p n).2 - ((f x).toReal + g x)| ≤ δ := by
      simpa [Real.dist_eq] using Metric.mem_closedBall.1 hpn.2.2
    refine ⟨add_coe_le_coe_iff.1 hpn.1, Metric.mem_closedBall.2
      ((Metric.mem_closedBall.1 hpn.2.1).trans (by linarith)), Metric.mem_closedBall.2 ?_⟩
    rw [Real.dist_eq, show (p n).2 - g (p n).1 - (f x).toReal =
      ((p n).2 - ((f x).toReal + g x)) - (g (p n).1 - g x) by ring]
    exact (abs_sub _ _).trans (by linarith)
  have hrSeq_lim : Tendsto rSeq atTop (𝓝 (q.1, q.2 - g q.1)) :=
    hp1_lim.prodMk_nhds (hp2_lim.sub hg_lim)
  have hq_mem := hcl.mem_of_tendsto hrSeq_lim (Eventually.of_forall hrSeq_mem)
  exact ⟨add_coe_le_coe_iff.2 hq_mem.1, hq_box⟩

private lemma isLocallyLowerSemicontinuousAt_congr {E : Type*} [NormedAddCommGroup E]
    {f₁ f₂ : E → EReal} {x : E}
    (hf₁ : IsLocallyLowerSemicontinuousAt f₁ x) (h : f₁ =ᶠ[𝓝 x] f₂) :
    IsLocallyLowerSemicontinuousAt f₂ x := by
  have hx : f₁ x = f₂ x := h.eq_of_nhds
  obtain ⟨hbot, htop, ε, hε, hcl⟩ := isLocallyLowerSemicontinuousAt_iff.1 hf₁
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 h
  let δ : ℝ := min ε (r / 2)
  have hδ : 0 < δ := lt_min hε (half_pos hr)
  refine isLocallyLowerSemicontinuousAt_iff.2 ⟨hx ▸ hbot, hx ▸ htop, δ, hδ, fun α hα ↦ ?_⟩
  have hα' : α ≤ (f₁ x).toReal + ε := by rw [hx]; linarith [min_le_left ε (r / 2)]
  have heq : {v : E | ‖v - x‖ ≤ δ ∧ f₂ v ≤ (α : EReal)} =
      Metric.closedBall x δ ∩ {v : E | ‖v - x‖ ≤ ε ∧ f₁ v ≤ (α : EReal)} := by
    ext v; simp only [mem_ofPred_eq, mem_inter_iff, Metric.mem_closedBall, dist_eq_norm]
    have hvr : ‖v - x‖ ≤ δ → v ∈ Metric.ball x r := fun hv ↦ Metric.mem_ball.2 <| by
      rw [dist_eq_norm]; exact hv.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr))
    exact ⟨fun ⟨hv, hfv⟩ ↦ ⟨hv, hv.trans (min_le_left _ _),
        (hball (hvr hv) : f₁ v = f₂ v).symm ▸ hfv⟩,
      fun ⟨hv, _, hfv⟩ ↦ ⟨hv, (hball (hvr hv) : f₁ v = f₂ v) ▸ hfv⟩⟩
  rw [heq]; exact Metric.isClosed_closedBall.inter (hcl α hα')

/-- Proposition 2.3 (extended-real form): if `φ l₀` is locally lower semicontinuous at
`xBar` and every other `φ l` agrees near `xBar` with a locally Lipschitz real function, then
`∂(∑ l, φ l)(xBar) ⊆ ∑ l, ∂(φ l)(xBar)`. -/
theorem mordukhovichSubdiff_sum_subset {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [Fintype ι] (l₀ : ι)
    {φ : ι → H → EReal} {xBar : H} (hf₀ : IsLocallyLowerSemicontinuousAt (φ l₀) xBar)
    (hf_lip : ∀ l ≠ l₀, ∃ g : H → ℝ, IsLocallyLipschitzAt g xBar ∧
      ∀ᶠ z in 𝓝 xBar, φ l z = (g z : EReal)) :
    mordukhovichSubdiff (fun x ↦ ∑ l, φ l x) xBar ⊆ ∑ l, mordukhovichSubdiff (φ l) xBar := by
  classical
  let g₀ : ι → H → ℝ := fun l ↦
    if h : l = l₀ then fun _ ↦ 0 else (hf_lip l h).choose
  let s := Finset.univ.erase l₀
  have hg₀_lip : ∀ l ∈ s, IsLocallyLipschitzAt (g₀ l) xBar := fun l hl ↦ by
    have hne : l ≠ l₀ := (Finset.mem_erase.1 hl).1
    dsimp only [g₀]; rw [dite_eq_right hne]
    exact (hf_lip l hne).choose_spec.1
  have hg₀_eq : ∀ᶠ z in 𝓝 xBar, ∀ l ∈ s, φ l z = (g₀ l z : EReal) :=
    (Finset.eventually_all s).2 fun l hl ↦ by
      have hne : l ≠ l₀ := (Finset.mem_erase.1 hl).1
      dsimp only [g₀]; rw [dite_eq_right hne]
      exact (hf_lip l hne).choose_spec.2
  have hev : (fun z ↦ φ l₀ z + ((∑ l ∈ s, g₀ l z : ℝ) : EReal)) =ᶠ[𝓝 xBar]
      (fun z ↦ ∑ l, φ l z) := hg₀_eq.mono fun z hz ↦ by
    dsimp only
    rw [coe_finset_sum, ← Finset.add_sum_erase Finset.univ (fun l ↦ φ l z) (Finset.mem_univ l₀)]
    congr 1; exact Finset.sum_congr rfl fun l hl ↦ (hz l hl).symm
  have hsum_lsc : IsLocallyLowerSemicontinuousAt (fun x ↦ ∑ l, φ l x) xBar :=
    isLocallyLowerSemicontinuousAt_congr
      (isLocallyLowerSemicontinuousAt_add_coe hf₀ (isLocallyLipschitzAt_finset_sum s hg₀_lip))
      hev
  rw [mordukhovichSubdiff_eq_limitingSubdiff_of_isLocallyLowerSemicontinuousAt hsum_lsc]
  exact (limitingSubdiff_sum_ereal_subset l₀ hf₀ hf_lip).trans
    (finset_sum_subset_sum Finset.univ fun l _ ↦ limitingSubdiff_subset_mordukhovichSubdiff _ _)

/-- Finite-sum rule for `mordukhovichSubdiffReal` of locally Lipschitz functions. -/
theorem mordukhovichSubdiffReal_sum_subset {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (s : Finset ι)
    {φ : ι → H → ℝ} {xBar : H} (hφ : ∀ l ∈ s, IsLocallyLipschitzAt (φ l) xBar) :
    mordukhovichSubdiffReal (fun x ↦ ∑ l ∈ s, φ l x) xBar ⊆
      ∑ l ∈ s, mordukhovichSubdiffReal (φ l) xBar :=
  mordukhovichSubdiffReal_sum_subset_of_isLocallyLipschitzAt s hφ

/-- Binary sum rule for `mordukhovichSubdiffReal` of locally Lipschitz functions. -/
theorem mordukhovichSubdiffReal_add_subset {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {φ₁ φ₂ : H → ℝ} {xBar : H}
    (hφ₁ : IsLocallyLipschitzAt φ₁ xBar) (hφ₂ : IsLocallyLipschitzAt φ₂ xBar) :
    mordukhovichSubdiffReal (fun x ↦ φ₁ x + φ₂ x) xBar ⊆
      mordukhovichSubdiffReal φ₁ xBar + mordukhovichSubdiffReal φ₂ xBar :=
  mordukhovichSubdiffReal_add_subset_of_isLocallyLipschitzAt hφ₁ hφ₂

end SumRule

/-! ### 4. Pointwise Maximum Rule -/

section MaxRule

/-- Finite pointwise maximum of locally Lipschitz functions is locally Lipschitz. -/
theorem isLocallyLipschitzAt_finsetSup'_univ {X ι : Type*} [SeminormedAddCommGroup X]
    [Fintype ι] [Nonempty ι] {φ : ι → X → ℝ} {xBar : X}
    (hφ : ∀ l, IsLocallyLipschitzAt (φ l) xBar) :
    IsLocallyLipschitzAt
      (fun x ↦ Finset.univ.sup' Finset.univ_nonempty (fun l ↦ φ l x)) xBar :=
  isLocallyLipschitzAt_sup' Finset.univ Finset.univ_nonempty fun l _ ↦ hφ l

/-- Proposition 2.4: Mordukhovich subdifferential inclusion for a finite pointwise maximum
in terms of active convex combinations `∑ lam_l φ_l`. -/
theorem mordukhovichSubdiffReal_finsetSup'_subset {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [Fintype ι] [Nonempty ι]
    {φ : ι → H → ℝ} {xBar : H} (hφ : ∀ l, IsLocallyLipschitzAt (φ l) xBar) :
    mordukhovichSubdiffReal
        (fun x ↦ Finset.univ.sup' Finset.univ_nonempty (fun l ↦ φ l x)) xBar ⊆
      {ξ | ∃ lam : ι → ℝ, (∀ l, 0 ≤ lam l) ∧ (∑ l, lam l) = 1 ∧
        (∀ l, lam l *
          (φ l xBar - Finset.univ.sup' Finset.univ_nonempty (fun k ↦ φ k xBar)) = 0) ∧
        ξ ∈ mordukhovichSubdiffReal (fun x ↦ ∑ l, lam l * φ l x) xBar} := fun ξ hξ ↦ by
  obtain ⟨lam, hnn, hsum, hslack, hmem⟩ :=
    mordukhovichSubdiffReal_finsetSup'_subset_of_isLocallyLipschitzAt Finset.univ_nonempty
      (fun l _ ↦ hφ l) hξ
  exact ⟨lam, fun l ↦ hnn l (Finset.mem_univ l), hsum,
    fun l ↦ hslack l (Finset.mem_univ l), hmem⟩

/-- Combined Propositions 2.4, 2.3, and 2.1: every subgradient of `max_l φ_l`
lies in `∑ l, lam l • ∂φ_l(xBar)` for active convex multipliers `lam`. -/
theorem mordukhovichSubdiffReal_finsetSup'_subset_sum {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [Fintype ι] [Nonempty ι]
    {φ : ι → H → ℝ} {xBar : H} (hφ : ∀ l, IsLocallyLipschitzAt (φ l) xBar) :
    mordukhovichSubdiffReal
        (fun x ↦ Finset.univ.sup' Finset.univ_nonempty (fun l ↦ φ l x)) xBar ⊆
      {ξ | ∃ (lam : ι → ℝ) (xi : ι → StrongDual ℝ H), (∀ l, 0 ≤ lam l) ∧ (∑ l, lam l) = 1 ∧
        (∀ l, lam l *
          (φ l xBar - Finset.univ.sup' Finset.univ_nonempty (fun k ↦ φ k xBar)) = 0) ∧
        (∀ l, xi l ∈ mordukhovichSubdiffReal (φ l) xBar) ∧ ξ = ∑ l, lam l • xi l} :=
  fun ξ hξ ↦ by
  obtain ⟨lam, hnn, hsum, hslack, hmem⟩ := mordukhovichSubdiffReal_finsetSup'_subset hφ hξ
  have hsum_mem := mordukhovichSubdiffReal_sum_subset Finset.univ
    (fun l _ ↦ isLocallyLipschitzAt_smul (hφ l) (lam l)) hmem
  have hsmul_eq : ∑ l : ι, mordukhovichSubdiffReal (fun x ↦ lam l * φ l x) xBar =
      ∑ l : ι, lam l • mordukhovichSubdiffReal (φ l) xBar :=
    Finset.sum_congr rfl fun l _ ↦
      mordukhovichSubdiffReal_smul_of_nonneg_of_isLocallyLipschitzAt (hφ l) (hnn l)
  rw [hsmul_eq] at hsum_mem
  obtain ⟨xi, hxi, hξ_eq⟩ := exists_of_mem_finset_sum_smul Finset.univ lam _ hsum_mem
  exact ⟨lam, xi, hnn, hsum, hslack, fun l ↦ hxi l (Finset.mem_univ l), hξ_eq⟩

end MaxRule

/-! ### 5. Chain Rule and Penalty Subdifferentials -/

section ChainRule

private lemma chain_step {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [FiniteDimensional ℝ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [FiniteDimensional ℝ H₂] {g : H₁ → H₂} {φ : H₂ → ℝ} {xBar um : H₁} {Kg : ℝ≥0}
    {rg Kφ Rφ εm : ℝ} (hKφ : 0 ≤ Kφ) (hεm : 0 < εm)
    (hLip_g : LipschitzOnWith Kg g (Metric.ball xBar rg))
    (hLip_φ : ∀ y ∈ Metric.ball (g xBar) Rφ, ∀ z ∈ Metric.ball (g xBar) Rφ,
      |φ y - φ z| ≤ Kφ * ‖y - z‖)
    (hum_rg : dist um xBar < rg / 2) (hGum_Rφ : dist (g um) (g xBar) < Rφ / 4)
    {ηm : StrongDual ℝ H₁} (hηm : ηm ∈ frechetSubdiff (fun x ↦ (φ (g x) : EReal)) um) :
    ∃ (am : H₁) (ym : StrongDual ℝ H₂), dist am um < εm ∧ dist am xBar < rg / 2 ∧
      ‖ym‖ ≤ 2 * Kφ ∧ ym ∈ limitingSubdiff (fun z ↦ (φ z : EReal)) (g um) ∧
      ηm ∈ analyticEpsSubdiff (4 * εm) (fun x ↦ (ym (g x) : EReal)) am := by
  have hrg : 0 < rg := by linarith [dist_nonneg (x := um) (y := xBar)]
  have hRφ : 0 < Rφ := by linarith [dist_nonneg (x := g um) (y := g xBar)]
  obtain ⟨δ₁, hδ₁, hfre⟩ := Metric.mem_nhds_iff.1 ((mem_frechetSubdiff_coe_iff.1 hηm) εm hεm)
  let r₁ : ℝ := min (min (rg / 4) (δ₁ / 2)) ((Rφ / 4) / ((Kg : ℝ) + 1))
  have hr₁ : 0 < r₁ := lt_min (lt_min (by positivity) (half_pos hδ₁)) (by positivity)
  let R₁ : ℝ := Rφ / 4
  have hR₁ : 0 < R₁ := by positivity
  have hcb_rg : Metric.closedBall um r₁ ⊆ Metric.ball xBar rg := fun a ha ↦ Metric.mem_ball.2 <| by
    have ha_le : dist a um ≤ r₁ := Metric.mem_closedBall.1 ha
    linarith [dist_triangle a um xBar, ha_le.trans ((min_le_left _ _).trans (min_le_left _ _))]
  have hcb_δ₁ : Metric.closedBall um r₁ ⊆ Metric.ball um δ₁ := fun a ha ↦ Metric.mem_ball.2 <|
    (Metric.mem_closedBall.1 ha).trans_lt
      (((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδ₁))
  have hcb_gRφ : ∀ a ∈ Metric.closedBall um r₁, g a ∈ Metric.ball (g xBar) Rφ := fun a ha ↦
    Metric.mem_ball.2 <| by
      have hga : dist (g a) (g um) ≤ (Kg : ℝ) * dist a um :=
        hLip_g.dist_le_mul a (hcb_rg ha) um (hcb_rg (Metric.mem_closedBall_self hr₁.le))
      have ha_le : dist a um ≤ (Rφ / 4) / ((Kg : ℝ) + 1) :=
        (Metric.mem_closedBall.1 ha).trans (min_le_right _ _)
      have hga_lt : dist (g a) (g um) < Rφ / 4 := by
        calc dist (g a) (g um) ≤ (Kg : ℝ) * ((Rφ / 4) / ((Kg : ℝ) + 1)) :=
              hga.trans (mul_le_mul_of_nonneg_left ha_le Kg.coe_nonneg)
          _ < Rφ / 4 := by
              rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
              nlinarith [Kg.coe_nonneg]
      linarith [dist_triangle (g a) (g um) (g xBar)]
  have hcb_bRφ : ∀ b ∈ Metric.closedBall (g um) R₁, b ∈ Metric.ball (g xBar) Rφ := fun b hb ↦
    Metric.mem_ball.2 <| by
      have hb' : dist b (g um) ≤ Rφ / 4 := Metric.mem_closedBall.1 hb
      linarith [dist_triangle b (g um) (g xBar)]
  let S : Set (H₁ × H₂) := Metric.closedBall um r₁ ×ˢ Metric.closedBall (g um) R₁
  have hS_comp : IsCompact S := (isCompact_closedBall um r₁).prod (isCompact_closedBall (g um) R₁)
  have hS_ne : S.Nonempty := ⟨(um, g um), Metric.mem_closedBall_self hr₁.le,
    Metric.mem_closedBall_self hR₁.le⟩
  have hg_cont : ContinuousOn g (Metric.closedBall um r₁) :=
    (hLip_g.mono hcb_rg).continuousOn
  have hφ_cont : ContinuousOn φ (Metric.closedBall (g um) R₁) :=
    continuousOn_of_lipschitzBound hKφ fun y hy z hz ↦ hLip_φ y (hcb_bRφ y hy) z (hcb_bRφ z hz)
  let Ψ : ℕ → H₁ × H₂ → ℝ := fun k p ↦
    φ p.2 - ηm (p.1 - um) + 2 * εm * ‖p.1 - um‖ +
      (((k : ℝ) + 1) / 2) * ‖g p.1 - p.2‖ ^ 2 + (1 / 2 : ℝ) * ‖p.1 - um‖ ^ 2
  have hΨ_cont (k : ℕ) : ContinuousOn (Ψ k) S := by
    have hp1 : ContinuousOn (fun p : H₁ × H₂ ↦ p.1) S := continuous_fst.continuousOn
    have hp2 : ContinuousOn (fun p : H₁ × H₂ ↦ p.2) S := continuous_snd.continuousOn
    have hφc : ContinuousOn (fun p : H₁ × H₂ ↦ φ p.2) S :=
      hφ_cont.comp hp2 (fun p hp ↦ hp.2)
    have hgc : ContinuousOn (fun p : H₁ × H₂ ↦ g p.1) S :=
      hg_cont.comp hp1 (fun p hp ↦ hp.1)
    have hlin : ContinuousOn (fun p : H₁ × H₂ ↦ ηm (p.1 - um)) S :=
      (ηm.continuous.comp (continuous_fst.sub continuous_const)).continuousOn
    have hn1 : ContinuousOn (fun p : H₁ × H₂ ↦ ‖p.1 - um‖) S :=
      (continuous_fst.sub continuous_const).norm.continuousOn
    exact (((hφc.sub hlin).add (continuousOn_const.mul hn1)).add
      (continuousOn_const.mul ((hgc.sub hp2).norm.pow 2))).add
      (continuousOn_const.mul (hn1.pow 2))
  choose p hp_S hp_min using fun k : ℕ ↦ hS_comp.exists_isMinOn hS_ne (hΨ_cont k)
  let a : ℕ → H₁ := fun k ↦ (p k).1
  let b : ℕ → H₂ := fun k ↦ (p k).2
  have hineq (k : ℕ) : εm * ‖a k - um‖ + (((k : ℝ) + 1) / 2) * ‖g (a k) - b k‖ ^ 2 +
      (1 / 2 : ℝ) * ‖a k - um‖ ^ 2 ≤ Kφ * ‖g (a k) - b k‖ := by
    have hmin0 := hp_min k (show (um, g um) ∈ S from
      ⟨Metric.mem_closedBall_self hr₁.le, Metric.mem_closedBall_self hR₁.le⟩)
    dsimp only [Set.mem_ofPred_eq, Ψ] at hmin0
    simp only [sub_self, map_zero, norm_zero, mul_zero, add_zero, sub_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hmin0
    have hφ_bd : φ (g (a k)) - φ (b k) ≤ Kφ * ‖g (a k) - b k‖ := (le_abs_self _).trans
      (hLip_φ (g (a k)) (hcb_gRφ (a k) (hp_S k).1) (b k) (hcb_bRφ (b k) (hp_S k).2))
    have hfre_bd : φ (g um) + ηm (a k - um) - εm * ‖a k - um‖ ≤ φ (g (a k)) :=
      hfre (hcb_δ₁ (hp_S k).1)
    change φ (b k) - ηm (a k - um) + 2 * εm * ‖a k - um‖ +
        (((k : ℝ) + 1) / 2) * ‖g (a k) - b k‖ ^ 2 + (1 / 2 : ℝ) * ‖a k - um‖ ^ 2 ≤
      φ (g um) at hmin0
    linarith
  have hd_bd (k : ℕ) : ((k : ℝ) + 1) * ‖g (a k) - b k‖ ≤ 2 * Kφ := by
    rcases eq_or_lt_of_le (norm_nonneg (g (a k) - b k)) with h0 | hpos
    · rw [← h0, mul_zero]; positivity
    · have h1 : (((k : ℝ) + 1) / 2) * ‖g (a k) - b k‖ ^ 2 ≤ Kφ * ‖g (a k) - b k‖ := by
        linarith [hineq k, mul_nonneg hεm.le (norm_nonneg (a k - um)), sq_nonneg ‖a k - um‖]
      exact le_of_mul_le_mul_left (by nlinarith : ‖g (a k) - b k‖ *
        (((k : ℝ) + 1) * ‖g (a k) - b k‖) ≤ ‖g (a k) - b k‖ * (2 * Kφ)) hpos
  have hd_bd' (k : ℕ) : ‖g (a k) - b k‖ ≤ 2 * Kφ * ((1 : ℝ) / ((k : ℝ) + 1)) := by
    rw [← div_eq_mul_one_div, le_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
    linarith [hd_bd k]
  have ha_bd (k : ℕ) : ‖a k - um‖ ≤ (2 * Kφ ^ 2 / εm) * ((1 : ℝ) / ((k : ℝ) + 1)) := by
    have h1 : εm * ‖a k - um‖ ≤ Kφ * ‖g (a k) - b k‖ := by
      linarith [hineq k, mul_nonneg (by positivity : (0 : ℝ) ≤ ((k : ℝ) + 1) / 2)
        (sq_nonneg ‖g (a k) - b k‖), sq_nonneg ‖a k - um‖]
    have h3 : Kφ * ‖g (a k) - b k‖ ≤ 2 * Kφ ^ 2 * ((1 : ℝ) / ((k : ℝ) + 1)) :=
      (mul_le_mul_of_nonneg_left (hd_bd' k) hKφ).trans_eq (by ring)
    have h4 : ‖a k - um‖ ≤ (Kφ * ‖g (a k) - b k‖) / εm := (le_div_iff₀ hεm).2 (by linarith)
    exact h4.trans ((div_le_div_of_nonneg_right h3 hεm.le).trans_eq (by ring))
  have ha_lim : Tendsto a atTop (𝓝 um) := tendsto_iff_norm_sub_tendsto_zero.2 <|
    squeeze_zero (fun _ ↦ norm_nonneg _) ha_bd
      (by simpa only [mul_zero] using tendsto_inv_nat.const_mul (2 * Kφ ^ 2 / εm))
  have hd_lim : Tendsto (fun k ↦ ‖g (a k) - b k‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) hd_bd'
      (by simpa only [mul_zero] using tendsto_inv_nat.const_mul (2 * Kφ))
  have hb_lim : Tendsto b atTop (𝓝 (g um)) := by
    have hga : Tendsto (fun k ↦ g (a k)) atTop (𝓝 (g um)) :=
      (hg_cont um (Metric.mem_closedBall_self hr₁.le)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ha_lim
          (Eventually.of_forall fun k ↦ (hp_S k).1))
    have hsub : Tendsto (fun k ↦ b k - g (a k)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.2 (by simpa [norm_sub_rev] using hd_lim)
    simpa using hsub.add hga
  let y : ℕ → StrongDual ℝ H₂ := fun k ↦ ((k : ℝ) + 1) • innerSL ℝ (g (a k) - b k)
  have hy_norm (k : ℕ) : ‖y k‖ ≤ 2 * Kφ := by
    dsimp [y]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), opNorm_innerSL_eq]
    exact hd_bd k
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((ha_lim.eventually (Metric.ball_mem_nhds um hr₁)).and
      (hb_lim.eventually (Metric.ball_mem_nhds (g um) hR₁)))
  have hy_fre : ∀ k ≥ N, y k ∈ frechetSubdiff (fun z ↦ (φ z : EReal)) (b k) := fun k hk ↦ by
    have hquad : HasFDerivAt (fun z : H₂ ↦ (((k : ℝ) + 1) / 2) * ‖z - g (a k)‖ ^ 2)
        (-y k) (b k) := by
      refine (((hasStrictFDerivAt_norm_sq (b k - g (a k))).hasFDerivAt.comp (b k)
        ((hasFDerivAt_id (b k)).sub_const (g (a k)))).const_mul (((k : ℝ) + 1) / 2)).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_apply,
        smul_eq_mul, neg_apply, innerSL_apply_apply, y]
      simp only [nsmul_eq_mul, Nat.cast_ofNat]
      rw [← neg_sub (g (a k)) (b k), inner_neg_left]; ring
    have hmin_b : (0 : StrongDual ℝ H₂) ∈ frechetSubdiff
        (fun z ↦ ((φ z + (((k : ℝ) + 1) / 2) * ‖z - g (a k)‖ ^ 2 : ℝ) : EReal)) (b k) := by
      rw [mem_frechetSubdiff_coe_iff]; intro α hα
      filter_upwards [Metric.isOpen_ball.mem_nhds (hN k hk).2] with z hz
      have hminz := hp_min k
        (show (a k, z) ∈ S from ⟨(hp_S k).1, Metric.ball_subset_closedBall hz⟩)
      dsimp only [Set.mem_ofPred_eq, Ψ] at hminz
      simp only [zero_apply, add_zero]
      rw [norm_sub_rev z (g (a k)), norm_sub_rev (b k) (g (a k))]
      change φ (b k) - ηm (a k - um) + 2 * εm * ‖a k - um‖ +
          (((k : ℝ) + 1) / 2) * ‖g (a k) - b k‖ ^ 2 + (1 / 2 : ℝ) * ‖a k - um‖ ^ 2 ≤
        φ z - ηm (a k - um) + 2 * εm * ‖a k - um‖ +
          (((k : ℝ) + 1) / 2) * ‖g (a k) - z‖ ^ 2 + (1 / 2 : ℝ) * ‖a k - um‖ ^ 2 at hminz
      linarith [mul_nonneg hα.le (norm_nonneg (z - b k))]
    have hmin_b' : (0 : StrongDual ℝ H₂) ∈ frechetSubdiff
        (fun z ↦ (φ z : EReal) + ((((k : ℝ) + 1) / 2 * ‖z - g (a k)‖ ^ 2 : ℝ) : EReal))
        (b k) := by
      simpa only [EReal.coe_add] using hmin_b
    simpa using (mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hquad).1 hmin_b'
  obtain ⟨ym, hym_cb, σ, hσ, hym_lim⟩ :=
    (isCompact_closedBall (0 : StrongDual ℝ H₂) (2 * Kφ)).tendsto_subseq
      (x := fun j ↦ y (j + N)) fun j ↦ by simpa [dist_zero_right] using hy_norm (j + N)
  have hym_mem : ym ∈ limitingSubdiff (fun z ↦ (φ z : EReal)) (g um) := by
    have hφ_lim : Tendsto (fun j ↦ ((φ (b (σ j + N)) : EReal)).toReal) atTop
        (𝓝 ((φ (g um) : EReal).toReal)) := by
      simp only [EReal.toReal_coe]
      exact (hφ_cont (g um) (Metric.mem_closedBall_self hR₁.le)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((hb_lim.comp (tendsto_add_atTop_nat N)).comp hσ.tendsto_atTop)
          (Eventually.of_forall fun j ↦ (hp_S (σ j + N)).2))
    exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun j ↦ b (σ j + N), fun j ↦ y (σ j + N),
      fun j ↦ hy_fre (σ j + N) (Nat.le_add_left N (σ j)),
      (hb_lim.comp (tendsto_add_atTop_nat N)).comp hσ.tendsto_atTop, hφ_lim, hym_lim⟩
  have hmargin : 0 < rg / 2 - dist um xBar := sub_pos.2 hum_rg
  obtain ⟨j, ⟨hj_a, hj_a2⟩, hj_y⟩ :=
    ((((ha_lim.comp (tendsto_add_atTop_nat N)).comp hσ.tendsto_atTop).eventually
        (Metric.ball_mem_nhds um (lt_min hεm hmargin))).and
      (((ha_lim.comp (tendsto_add_atTop_nat N)).comp hσ.tendsto_atTop).eventually
        (Metric.ball_mem_nhds um hr₁))).and
      (hym_lim.eventually
        (Metric.ball_mem_nhds ym (by positivity : 0 < εm / ((Kg : ℝ) + 1)))) |>.exists
  let K₀ := σ j + N
  let am := a K₀
  have ham_um : dist am um < εm := (Metric.mem_ball.1 hj_a).trans_le (min_le_left _ _)
  have ham_rg : dist am xBar < rg / 2 := by
    have h1 : dist am um < rg / 2 - dist um xBar :=
      (Metric.mem_ball.1 hj_a).trans_le (min_le_right _ _)
    linarith [dist_triangle am um xBar]
  have ham_r₁ : am ∈ Metric.ball um r₁ := hj_a2
  have hym_norm : ‖ym‖ ≤ 2 * Kφ := by simpa [Metric.mem_closedBall, dist_zero_right] using hym_cb
  refine ⟨am, ym, ham_um, ham_rg, hym_norm, hym_mem, ?_⟩
  rw [mem_analyticEpsSubdiff_coe_iff]
  refine ⟨by positivity, fun α hα ↦ ?_⟩
  let C : ℝ := 1 / 2 + (((K₀ : ℝ) + 1) / 2) * (Kg : ℝ) ^ 2
  have hC : 0 ≤ C := by positivity
  have hrm : 0 < r₁ - ‖am - um‖ :=
    sub_pos.2 (by simpa [dist_eq_norm] using Metric.mem_ball.1 ham_r₁)
  let δα : ℝ := min (r₁ - ‖am - um‖) (α / (C + 1))
  have hδα : 0 < δα := lt_min hrm (div_pos hα (by positivity))
  filter_upwards [Metric.ball_mem_nhds am hδα] with z hz
  have hz_norm : ‖z - am‖ < δα := by simpa [dist_eq_norm] using Metric.mem_ball.1 hz
  have hz_r₁ : z ∈ Metric.closedBall um r₁ := Metric.mem_closedBall.2 <| by
    rw [dist_eq_norm]
    linarith [norm_sub_le_norm_sub_add_norm_sub z am um, hz_norm.le.trans (min_le_left _ _)]
  have hminz := hp_min K₀ (show (z, b K₀) ∈ S from ⟨hz_r₁, (hp_S K₀).2⟩)
  dsimp only [Set.mem_ofPred_eq, Ψ] at hminz
  change φ (b K₀) - ηm (am - um) + 2 * εm * ‖am - um‖ +
      (((K₀ : ℝ) + 1) / 2) * ‖g am - b K₀‖ ^ 2 + (1 / 2 : ℝ) * ‖am - um‖ ^ 2 ≤
    φ (b K₀) - ηm (z - um) + 2 * εm * ‖z - um‖ +
      (((K₀ : ℝ) + 1) / 2) * ‖g z - b K₀‖ ^ 2 + (1 / 2 : ℝ) * ‖z - um‖ ^ 2 at hminz
  have hga_sq : ‖g z - b K₀‖ ^ 2 - ‖g am - b K₀‖ ^ 2 =
      ‖g z - g am‖ ^ 2 + 2 * ⟪g am - b K₀, g z - g am⟫_ℝ := by
    have h1 := norm_add_sq_real (g z - g am) (g am - b K₀)
    rw [sub_add_sub_cancel, real_inner_comm] at h1; linarith
  have ha_sq : ‖z - um‖ ^ 2 - ‖am - um‖ ^ 2 =
      ‖z - am‖ ^ 2 + 2 * ⟪z - am, am - um⟫_ℝ := by
    have h1 := norm_add_sq_real (z - am) (am - um)
    rw [sub_add_sub_cancel] at h1; linarith
  have ha_tri : ‖z - um‖ - ‖am - um‖ ≤ ‖z - am‖ :=
    sub_le_iff_le_add.2 (norm_sub_le_norm_sub_add_norm_sub z am um)
  have hinner_am : ⟪z - am, am - um⟫_ℝ ≤ ‖am - um‖ * ‖z - am‖ := by
    rw [mul_comm]; exact real_inner_le_norm (z - am) (am - um)
  have hgz : ‖g z - g am‖ ≤ (Kg : ℝ) * ‖z - am‖ := by
    simpa [dist_eq_norm] using hLip_g.dist_le_mul z (hcb_rg hz_r₁) am (hcb_rg (hp_S K₀).1)
  have hyK_eq : (((K₀ : ℝ) + 1) / 2) * (2 * ⟪g am - b K₀, g z - g am⟫_ℝ) =
      y K₀ (g z - g am) := by
    dsimp [y]; simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]; ring
  have hy_diff : (y K₀ - ym) (g z - g am) ≤ εm * ‖z - am‖ := by
    have h1 := (Real.le_norm_self ((y K₀ - ym) (g z - g am))).trans ((y K₀ - ym).le_opNorm _)
    have h2 : ‖y K₀ - ym‖ < εm / ((Kg : ℝ) + 1) := by
      simpa [dist_eq_norm] using Metric.mem_ball.1 hj_y
    have h3 : ‖y K₀ - ym‖ * ‖g z - g am‖ ≤ (εm / ((Kg : ℝ) + 1)) * ((Kg : ℝ) * ‖z - am‖) :=
      mul_le_mul h2.le hgz (norm_nonneg _) (by positivity)
    have h4 : (εm / ((Kg : ℝ) + 1)) * ((Kg : ℝ) * ‖z - am‖) ≤ εm * ‖z - am‖ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg hεm.le (norm_nonneg (z - am))]
    exact h1.trans (h3.trans h4)
  have hC_bd : C * ‖z - am‖ ^ 2 ≤ α * ‖z - am‖ := by
    have h1 : C * ‖z - am‖ ≤ α := by
      have hza : ‖z - am‖ ≤ α / (C + 1) := hz_norm.le.trans (min_le_right _ _)
      calc C * ‖z - am‖ ≤ C * (α / (C + 1)) := mul_le_mul_of_nonneg_left hza hC
        _ = α * (C / (C + 1)) := by ring
        _ ≤ α * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 (by linarith)) hα.le
        _ = α := mul_one α
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  have hgz_sq : ‖g z - g am‖ ^ 2 ≤ (Kg : ℝ) ^ 2 * ‖z - am‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hgz 2
    rwa [mul_pow] at h1
  have ham_um' : ‖am - um‖ < εm := by simpa [dist_eq_norm] using ham_um
  have hη_lin : ηm (z - am) = ηm (z - um) - ηm (am - um) := by
    rw [← map_sub, sub_sub_sub_cancel_right]
  have hym_lin : ym (g z) - ym (g am) = ym (g z - g am) := by rw [map_sub]
  have hy_sub : (y K₀ - ym) (g z - g am) = y K₀ (g z - g am) - ym (g z - g am) := rfl
  have hga_term : (((K₀ : ℝ) + 1) / 2) * ‖g z - b K₀‖ ^ 2 -
      (((K₀ : ℝ) + 1) / 2) * ‖g am - b K₀‖ ^ 2 =
      (((K₀ : ℝ) + 1) / 2) * ‖g z - g am‖ ^ 2 + y K₀ (g z - g am) := by
    calc (((K₀ : ℝ) + 1) / 2) * ‖g z - b K₀‖ ^ 2 -
          (((K₀ : ℝ) + 1) / 2) * ‖g am - b K₀‖ ^ 2
        = (((K₀ : ℝ) + 1) / 2) * (‖g z - b K₀‖ ^ 2 - ‖g am - b K₀‖ ^ 2) := by ring
      _ = (((K₀ : ℝ) + 1) / 2) * (‖g z - g am‖ ^ 2 + 2 * ⟪g am - b K₀, g z - g am⟫_ℝ) := by
          rw [hga_sq]
      _ = (((K₀ : ℝ) + 1) / 2) * ‖g z - g am‖ ^ 2 +
          (((K₀ : ℝ) + 1) / 2) * (2 * ⟪g am - b K₀, g z - g am⟫_ℝ) := by ring
      _ = (((K₀ : ℝ) + 1) / 2) * ‖g z - g am‖ ^ 2 + y K₀ (g z - g am) := by rw [hyK_eq]
  have ha_term : (1 / 2 : ℝ) * ‖z - um‖ ^ 2 - (1 / 2 : ℝ) * ‖am - um‖ ^ 2 =
      (1 / 2 : ℝ) * ‖z - am‖ ^ 2 + ⟪z - am, am - um⟫_ℝ := by
    rw [← mul_sub, ha_sq]; ring
  have hquad_bd : (((K₀ : ℝ) + 1) / 2) * ‖g z - g am‖ ^ 2 + (1 / 2 : ℝ) * ‖z - am‖ ^ 2 ≤
      α * ‖z - am‖ := by
    have h1 : (((K₀ : ℝ) + 1) / 2) * ‖g z - g am‖ ^ 2 ≤
        (((K₀ : ℝ) + 1) / 2) * ((Kg : ℝ) ^ 2 * ‖z - am‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hgz_sq (by positivity)
    have h2 : (1 / 2 : ℝ) * ‖z - am‖ ^ 2 +
        (((K₀ : ℝ) + 1) / 2) * ((Kg : ℝ) ^ 2 * ‖z - am‖ ^ 2) = C * ‖z - am‖ ^ 2 := by
      dsimp only [C]; ring
    linarith only [h1, h2, hC_bd]
  have hlin1 : 2 * εm * ‖z - um‖ - 2 * εm * ‖am - um‖ ≤ 2 * εm * ‖z - am‖ := by
    rw [← mul_sub]; exact mul_le_mul_of_nonneg_left ha_tri (by positivity)
  have hlin2 : ⟪z - am, am - um⟫_ℝ ≤ εm * ‖z - am‖ :=
    hinner_am.trans (mul_le_mul_of_nonneg_right ham_um'.le (norm_nonneg (z - am)))
  have hexp : (4 * εm + α) * ‖z - am‖ =
      2 * εm * ‖z - am‖ + εm * ‖z - am‖ + εm * ‖z - am‖ + α * ‖z - am‖ := by ring
  linarith only [hminz, hga_term, ha_term, hquad_bd, hlin1, hlin2,
    hy_diff, hη_lin, hym_lin, hy_sub, hexp]

/-- Proposition 2.5 (vector-valued case): for locally Lipschitz `g : H₁ → H₂` and
`φ : H₂ → ℝ`, `∂(φ ∘ g)(xBar) ⊆ ⋃_{y ∈ ∂φ(g xBar)} ∂(y ∘ g)(xBar)`. -/
theorem mordukhovichSubdiffReal_comp_subset {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    {g : H₁ → H₂} {φ : H₂ → ℝ} {xBar : H₁}
    (hg : LocallyLipschitzAt g xBar) (hφ : IsLocallyLipschitzAt φ (g xBar)) :
    mordukhovichSubdiffReal (fun x ↦ φ (g x)) xBar ⊆
      {ξ | ∃ y ∈ mordukhovichSubdiffReal φ (g xBar),
        ξ ∈ mordukhovichSubdiffReal (fun x ↦ y (g x)) xBar} := by
  have hcomp_lip : IsLocallyLipschitzAt (fun x ↦ φ (g x)) xBar :=
    locallyLipschitzAt_iff_isLocallyLipschitzAt.1
      ((locallyLipschitzAt_iff_isLocallyLipschitzAt.2 hφ).comp hg)
  intro ξ hξ
  rw [mordukhovichSubdiffReal_eq_limitingSubdiff_of_isLocallyLipschitzAt hcomp_lip] at hξ
  rcases mem_limitingSubdiff_iff.1 hξ with ⟨_, _, u, η, hmem, hu, _, hη⟩
  obtain ⟨Kg, rg, hrg, hLip_g⟩ := hg.exists_ball_lipschitzOnWith
  have hφ_cont : ContinuousAt φ (g xBar) := hφ.continuousAt
  obtain ⟨Kφ, hKφ, Uφ, hUφ, hLip_φ⟩ := hφ
  obtain ⟨Rφ, hRφ, hRφ_sub⟩ := Metric.mem_nhds_iff.1 hUφ
  have hLip_φ' : ∀ y ∈ Metric.ball (g xBar) Rφ, ∀ z ∈ Metric.ball (g xBar) Rφ,
      |φ y - φ z| ≤ Kφ * ‖y - z‖ := fun y hy z hz ↦ hLip_φ y (hRφ_sub hy) z (hRφ_sub hz)
  have hGu : Tendsto (fun n ↦ g (u n)) atTop (𝓝 (g xBar)) := hg.continuousAt.tendsto.comp hu
  have hidx (m : ℕ) : ∃ idx : ℕ,
      dist (u idx) xBar < min (rg / 2) (1 / ((m : ℝ) + 1)) ∧
      dist (g (u idx)) (g xBar) < Rφ / 4 ∧
      dist (η idx) ξ < (1 : ℝ) / ((m : ℝ) + 1) :=
    ((hu.eventually (Metric.ball_mem_nhds xBar (lt_min (half_pos hrg) (inv_nat_pos m)))).and
      ((hGu.eventually (Metric.ball_mem_nhds (g xBar) (by positivity))).and
        (hη.eventually (Metric.ball_mem_nhds ξ (inv_nat_pos m))))).exists
  choose idx hidx_u hidx_g hidx_η using hidx
  have hstep (m : ℕ) := chain_step hKφ (inv_nat_pos m) hLip_g hLip_φ'
    ((Metric.mem_ball.1 (hidx_u m)).trans_le (min_le_left _ _))
    (Metric.mem_ball.1 (hidx_g m)) (hmem (idx m))
  choose am ym ham_um ham_rg hym_norm hym_mem ham_eps using hstep
  obtain ⟨yStar, _, τ, hτ, hyStar_lim⟩ :=
    (isCompact_closedBall (0 : StrongDual ℝ H₂) (2 * Kφ)).tendsto_subseq
      (fun m ↦ Metric.mem_closedBall.2 (by simpa [dist_zero_right] using hym_norm m))
  have hu_sub : Tendsto (fun k ↦ u (idx (τ k))) atTop (𝓝 xBar) :=
    tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ ↦ dist_nonneg)
      (fun k ↦ ((Metric.mem_ball.1 (hidx_u (τ k))).trans_le (min_le_right _ _)).le)
      (tendsto_inv_nat.comp hτ.tendsto_atTop)
  have hgu_sub : Tendsto (fun k ↦ g (u (idx (τ k)))) atTop (𝓝 (g xBar)) :=
    hg.continuousAt.tendsto.comp hu_sub
  have hyStar_mem : yStar ∈ mordukhovichSubdiffReal φ (g xBar) := by
    have hval_φ : Tendsto (fun k ↦ ((φ (g (u (idx (τ k)))) : EReal)).toReal) atTop
        (𝓝 ((φ (g xBar) : EReal).toReal)) := by
      simp only [EReal.toReal_coe]
      exact hφ_cont.tendsto.comp hgu_sub
    exact limitingSubdiff_subset_mordukhovichSubdiff _ _
      (mem_limitingSubdiff_of_tendsto (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
        (fun k ↦ hym_mem (τ k)) hgu_sub hval_φ hyStar_lim)
  refine ⟨yStar, hyStar_mem, ?_⟩
  let δ : ℕ → ℝ := fun k ↦ 4 * ((1 : ℝ) / ((τ k : ℝ) + 1)) + ‖ym (τ k) - yStar‖ * (Kg : ℝ)
  have hδ0 : ∀ k, 0 ≤ δ k := fun k ↦ by positivity
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by
    have hyStar_lim' : Tendsto (fun k ↦ ym (τ k)) atTop (𝓝 yStar) := hyStar_lim
    have h1 : Tendsto (fun k ↦ ‖ym (τ k) - yStar‖ * (Kg : ℝ)) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (tendsto_iff_norm_sub_tendsto_zero.1 hyStar_lim').mul_const (Kg : ℝ)
    have h2 : Tendsto (fun k ↦ 4 * ((1 : ℝ) / ((τ k : ℝ) + 1))) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_apply] using
        (tendsto_inv_nat.comp hτ.tendsto_atTop).const_mul 4
    simpa only [δ, add_zero] using h2.add h1
  have ham_lim : Tendsto (fun k ↦ am (τ k)) atTop (𝓝 xBar) := by
    have hlim2 : Tendsto (fun k ↦ 2 * ((1 : ℝ) / ((τ k : ℝ) + 1))) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_apply] using
        (tendsto_inv_nat.comp hτ.tendsto_atTop).const_mul 2
    exact tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ by
      have h1 : dist (am (τ k)) (u (idx (τ k))) < (1 : ℝ) / ((τ k : ℝ) + 1) := ham_um (τ k)
      have h2 : dist (u (idx (τ k))) xBar < (1 : ℝ) / ((τ k : ℝ) + 1) :=
        (Metric.mem_ball.1 (hidx_u (τ k))).trans_le (min_le_right _ _)
      linarith [dist_triangle (am (τ k)) (u (idx (τ k))) xBar]) hlim2
  have hη_lim : Tendsto (fun k ↦ η (idx (τ k))) atTop (𝓝 ξ) :=
    tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ ↦ dist_nonneg)
      (fun k ↦ (Metric.mem_ball.1 (hidx_η (τ k))).le)
      (tendsto_inv_nat.comp hτ.tendsto_atTop)
  have hval_y : Tendsto (fun k ↦ yStar (g (am (τ k)))) atTop (𝓝 (yStar (g xBar))) :=
    (yStar.continuous.tendsto _).comp (hg.continuousAt.tendsto.comp ham_lim)
  refine mem_mordukhovichSubdiffReal_iff.2 ⟨fun k ↦ am (τ k), δ, fun k ↦ η (idx (τ k)),
    hδ0, hδ_lim, ham_lim, hval_y, fun k ↦ ?_,
    (NormedSpace.Dual.toWeakDual_continuous.tendsto ξ).comp hη_lim⟩
  rw [mem_analyticEpsSubdiff_coe_iff]
  refine ⟨hδ0 k, fun α hα ↦ ?_⟩
  have ham_ball : am (τ k) ∈ Metric.ball xBar rg := by
    rw [Metric.mem_ball]; linarith [ham_rg (τ k)]
  filter_upwards [(mem_analyticEpsSubdiff_coe_iff.1 (ham_eps (τ k))).2 α hα,
    Metric.isOpen_ball.mem_nhds ham_ball] with z hz hz_ball
  have hgz : ‖g z - g (am (τ k))‖ ≤ (Kg : ℝ) * ‖z - am (τ k)‖ := by
    simpa [dist_eq_norm] using hLip_g.dist_le_mul z hz_ball (am (τ k)) ham_ball
  have hdiff : ym (τ k) (g z) - ym (τ k) (g (am (τ k))) - (yStar (g z) - yStar (g (am (τ k)))) ≤
      ‖ym (τ k) - yStar‖ * (Kg : ℝ) * ‖z - am (τ k)‖ := by
    rw [← map_sub, ← map_sub, show ym (τ k) (g z - g (am (τ k))) - yStar (g z - g (am (τ k))) =
        (ym (τ k) - yStar) (g z - g (am (τ k))) from rfl]
    exact ((Real.le_norm_self _).trans ((ym (τ k) - yStar).le_opNorm _)).trans
      ((mul_le_mul_of_nonneg_left hgz (norm_nonneg _)).trans_eq (by ring))
  have hgoal_eq : (δ k + α) * ‖z - am (τ k)‖ =
      (4 * ((1 : ℝ) / ((τ k : ℝ) + 1)) + α) * ‖z - am (τ k)‖ +
        ‖ym (τ k) - yStar‖ * (Kg : ℝ) * ‖z - am (τ k)‖ := by
    dsimp only [δ]; ring
  rw [hgoal_eq]
  linarith

/-- Proposition 2.5 (scalar case `m = 1`): if `g : X → ℝ` is locally Lipschitz at `xBar`
and `φ : ℝ → ℝ` is strictly differentiable at `g xBar` with derivative `d`, then
`∂(φ ∘ g)(xBar) = ∂(d * g)(xBar)`. -/
theorem mordukhovichSubdiffReal_comp_eq_of_hasStrictDerivAt {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {g : X → ℝ} {φ : ℝ → ℝ} {d : ℝ} {xBar : X}
    (hg : IsLocallyLipschitzAt g xBar) (hφ : HasStrictDerivAt φ d (g xBar)) :
    mordukhovichSubdiffReal (fun x ↦ φ (g x)) xBar =
      mordukhovichSubdiffReal (fun x ↦ d * g x) xBar := by
  refine mordukhovichSubdiffReal_eq_of_hasStrictFDerivAt_sub ?_
  rw [HasStrictFDerivAt, hasFDerivAtFilter_iff_isLittleO, Asymptotics.isLittleO_iff]
  have hgc : ContinuousAt g xBar := hg.continuousAt
  obtain ⟨K, hK, U, hU, hLip⟩ := hg
  intro ε hε
  have hφ_o := (Asymptotics.isLittleO_iff.1 hφ.isLittleO) (div_pos hε (by positivity : 0 < K + 1))
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hφ_o
  rcases hφ_o with ⟨p, hp, q, hq, hpq⟩
  rw [nhds_prod_eq, Filter.eventually_prod_iff]
  let r : X → Prop := fun x ↦ x ∈ U ∧ p (g x) ∧ q (g x)
  have hU' : ∀ᶠ x in 𝓝 xBar, x ∈ U := hU
  have hr : ∀ᶠ x in 𝓝 xBar, r x := hU'.and ((hgc.eventually hp).and (hgc.eventually hq))
  refine ⟨r, hr, r, hr, fun {x} hx {u} hu ↦ ?_⟩
  have hbd := hpq hx.2.1 hu.2.2
  simp only [zero_apply, sub_zero, Real.norm_eq_abs] at hbd ⊢
  rw [show (φ (g x) - d * g x) - (φ (g u) - d * g u) =
      φ (g x) - φ (g u) - ContinuousLinearMap.toSpanSingleton ℝ d (g x - g u) by
    simp [ContinuousLinearMap.toSpanSingleton_apply]; ring]
  refine hbd.trans ?_
  have h1 : (ε / (K + 1)) * |g x - g u| ≤ (ε / (K + 1)) * (K * ‖x - u‖) :=
    mul_le_mul_of_nonneg_left (hLip x hx.1 u hu.1) (by positivity)
  have h2 : (ε / (K + 1)) * (K * ‖x - u‖) ≤ ε * ‖x - u‖ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hε.le (norm_nonneg (x - u))]
  exact h1.trans h2

/-- Inclusion version of `mordukhovichSubdiffReal_comp_eq_of_hasStrictDerivAt`. -/
theorem mordukhovichSubdiffReal_comp_subset_of_hasStrictDerivAt {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {g : X → ℝ} {φ : ℝ → ℝ} {d : ℝ} {xBar : X}
    (hg : IsLocallyLipschitzAt g xBar) (hφ : HasStrictDerivAt φ d (g xBar)) :
    mordukhovichSubdiffReal (fun x ↦ φ (g x)) xBar ⊆
      mordukhovichSubdiffReal (fun x ↦ d * g x) xBar :=
  (mordukhovichSubdiffReal_comp_eq_of_hasStrictDerivAt hg hφ).subset

private lemma hasStrictDerivAt_sq_max_zero (t₀ : ℝ) :
    HasStrictDerivAt (fun t : ℝ ↦ (max t 0) ^ 2) (2 * max t₀ 0) t₀ := by
  rcases lt_trichotomy t₀ 0 with ht | rfl | ht
  · rw [max_eq_right ht.le, mul_zero]
    refine (hasStrictDerivAt_const t₀ (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht] with t (ht' : t < 0)
    simp [max_eq_right ht'.le]
  · rw [max_self, mul_zero, HasStrictDerivAt, HasDerivAtFilter, hasFDerivAtFilter_iff_isLittleO,
      Asymptotics.isLittleO_iff]
    intro ε hε
    rw [nhds_prod_eq, Filter.eventually_prod_iff]
    refine ⟨fun x : ℝ ↦ x ∈ Metric.ball 0 (ε / 2), Metric.ball_mem_nhds 0 (half_pos hε),
      fun y : ℝ ↦ y ∈ Metric.ball 0 (ε / 2), Metric.ball_mem_nhds 0 (half_pos hε),
      fun {x} hx {y} hy ↦ ?_⟩
    have hx' : |x| < ε / 2 := by simpa [Real.dist_eq] using Metric.mem_ball.1 hx
    have hy' : |y| < ε / 2 := by simpa [Real.dist_eq] using Metric.mem_ball.1 hy
    have hdiff : |max x 0 - max y 0| ≤ |x - y| := by
      rw [abs_le]
      have hxy1 : -(x - y) ≤ |x - y| := neg_le_abs (x - y)
      have hxy2 : x - y ≤ |x - y| := le_abs_self (x - y)
      have h0 : 0 ≤ |x - y| := abs_nonneg (x - y)
      rcases le_total x 0 with hx0 | hx0 <;> rcases le_total y 0 with hy0 | hy0
      · rw [max_eq_right hx0, max_eq_right hy0, sub_self]; constructor <;> linarith
      · rw [max_eq_right hx0, max_eq_left hy0]; constructor <;> linarith
      · rw [max_eq_left hx0, max_eq_right hy0]; constructor <;> linarith
      · rw [max_eq_left hx0, max_eq_left hy0]; constructor <;> linarith
    have hsum : |max x 0 + max y 0| ≤ ε := by
      have hmx : max x 0 ≤ |x| := max_le (le_abs_self x) (abs_nonneg x)
      have hmy : max y 0 ≤ |y| := max_le (le_abs_self y) (abs_nonneg y)
      rw [abs_of_nonneg (add_nonneg (le_max_right x 0) (le_max_right y 0))]
      linarith
    simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_zero, sub_zero, Real.norm_eq_abs]
    rw [show (max x 0) ^ 2 - (max y 0) ^ 2 = (max x 0 + max y 0) * (max x 0 - max y 0) by ring,
      abs_mul]
    exact mul_le_mul hsum hdiff (abs_nonneg _) hε.le
  · rw [max_eq_left ht.le]
    refine ((hasStrictDerivAt_pow 2 t₀).congr_deriv (by ring)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with t (ht' : 0 < t)
    simp [max_eq_left ht'.le]

/-- Subdifferential of `(max (g x) 0) ^ 2` for a locally Lipschitz function `g`:
`∂((max g 0)^2)(xBar) = (2 * max (g xBar) 0) • ∂g(xBar)`. -/
theorem mordukhovichSubdiffReal_comp_sq_max_zero_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {g : H → ℝ} {xBar : H}
    (hg : IsLocallyLipschitzAt g xBar) :
    mordukhovichSubdiffReal (fun x ↦ (max (g x) 0) ^ 2) xBar =
      (2 * max (g xBar) 0) • mordukhovichSubdiffReal g xBar := by
  rw [mordukhovichSubdiffReal_comp_eq_of_hasStrictDerivAt hg
    (hasStrictDerivAt_sq_max_zero (g xBar))]
  exact mordukhovichSubdiffReal_smul_of_nonneg_of_isLocallyLipschitzAt hg
    (mul_nonneg zero_le_two (le_max_right _ _))

/-- Subdifferential inclusion for `(hh x) ^ 2` of a locally Lipschitz equality constraint `hh`:
`∂(hh^2)(xBar) ⊆ (2 * |hh xBar|) • (∂hh(xBar) ∪ ∂(-hh)(xBar))`. -/
theorem mordukhovichSubdiffReal_comp_sq_subset {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {hh : H → ℝ} {xBar : H}
    (hhh : IsLocallyLipschitzAt hh xBar) :
    mordukhovichSubdiffReal (fun x ↦ (hh x) ^ 2) xBar ⊆
      (2 * |hh xBar|) • (mordukhovichSubdiffReal hh xBar ∪ mordukhovichSubdiffReal (-hh) xBar) := by
  have hderiv : HasStrictDerivAt (fun t : ℝ ↦ t ^ 2) (2 * hh xBar) (hh xBar) :=
    (hasStrictDerivAt_pow 2 (hh xBar)).congr_deriv (by norm_num)
  rw [mordukhovichSubdiffReal_comp_eq_of_hasStrictDerivAt hhh hderiv]
  rcases le_or_gt 0 (hh xBar) with hge | hlt
  · rw [abs_of_nonneg hge, mordukhovichSubdiffReal_smul_of_nonneg_of_isLocallyLipschitzAt hhh
      (mul_nonneg zero_le_two hge)]
    exact Set.smul_set_mono Set.subset_union_left
  · have hpos : 0 < 2 * |hh xBar| := mul_pos zero_lt_two (abs_pos.2 hlt.ne)
    have hfun : (fun x ↦ (2 * hh xBar) * hh x) = fun x ↦ (2 * |hh xBar|) * (-hh x) := by
      ext x; rw [abs_of_neg hlt]; ring
    rw [hfun, mordukhovichSubdiffReal_smul_of_pos hpos]
    exact Set.smul_set_mono Set.subset_union_right

end ChainRule

/-! ### 6. Fermat Rule -/

section FermatRule

/-- Proposition 2.6 (extended-real form): if `φ` is finite at `xBar` and has a local
minimum at `xBar`, then `0 ∈ ∂φ(xBar)`. -/
theorem zero_mem_mordukhovichSubdiff_of_isLocalMin {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] {φ : X → EReal} {xBar : X} (hbot : φ xBar ≠ ⊥) (htop : φ xBar ≠ ⊤)
    (hmin : IsLocalMin φ xBar) : (0 : StrongDual ℝ X) ∈ mordukhovichSubdiff φ xBar :=
  limitingSubdiff_subset_mordukhovichSubdiff φ xBar
    (zero_mem_limitingSubdiff_of_isLocalMin hbot htop hmin)

/-- Proposition 2.6 (real-valued form): if `φ` has a local minimum at `xBar`, then
`0 ∈ ∂φ(xBar)`. -/
theorem zero_mem_mordukhovichSubdiffReal_of_isLocalMin {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] {φ : X → ℝ} {xBar : X} (hmin : IsLocalMin φ xBar) :
    (0 : StrongDual ℝ X) ∈ mordukhovichSubdiffReal φ xBar :=
  VariationalAnalysis.zero_mem_mordukhovichSubdiffReal_of_isLocalMin hmin

end FermatRule

/-! ### 7. Robustness (Graph Closure) -/

section Robustness

/-- Proposition 2.7 (`φ`-attentive graph closure in finite dimensions): if `φ xBar` is
finite and `η k ∈ ∂φ(u k)` with `u k → xBar`, `φ(u k) → φ(xBar)`, and `η k →* ξ`, then
`ξ ∈ ∂φ(xBar)`. (Graph closure can fail without `φ(u_k) → φ(xBar)`; see `Errata.lean`.) -/
theorem mem_mordukhovichSubdiff_of_tendsto {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {φ : X → EReal} {xBar : X} {ξ : StrongDual ℝ X}
    {u : ℕ → X} {η : ℕ → StrongDual ℝ X} (hbot : φ xBar ≠ ⊥) (htop : φ xBar ≠ ⊤)
    (hmem : ∀ k, η k ∈ mordukhovichSubdiff φ (u k)) (hu : Tendsto u atTop (𝓝 xBar))
    (hval : Tendsto (fun k ↦ φ (u k)) atTop (𝓝 (φ xBar)))
    (hη : Tendsto (fun k ↦ WeakDual.toStrongDual.symm (η k)) atTop
      (𝓝 (WeakDual.toStrongDual.symm ξ))) :
    ξ ∈ mordukhovichSubdiff φ xBar := by
  have hη_norm := tendsto_of_weakDual_tendsto_finiteDim hη
  have hdiag (k : ℕ) : ∃ (v : X) (δ : ℝ) (ζ : StrongDual ℝ X),
      0 ≤ δ ∧ δ < (1 : ℝ) / ((k : ℝ) + 1) ∧ dist v (u k) < (1 : ℝ) / ((k : ℝ) + 1) ∧
      |(φ v).toReal - (φ (u k)).toReal| < (1 : ℝ) / ((k : ℝ) + 1) ∧
      ζ ∈ analyticEpsSubdiff δ φ v ∧ dist ζ (η k) < (1 : ℝ) / ((k : ℝ) + 1) := by
    rcases mem_mordukhovichSubdiff_iff.1 (hmem k) with
      ⟨hbot_k, htop_k, u_k, ε_k, η_k, hε0_k, hε_k, hu_k, hval_k, hmem_k, hw_k⟩
    have hη_k := tendsto_of_weakDual_tendsto_finiteDim hw_k
    have htoReal_k : Tendsto (fun n ↦ (φ (u_k n)).toReal) atTop (𝓝 (φ (u k)).toReal) :=
      (EReal.tendsto_toReal htop_k hbot_k).comp hval_k
    obtain ⟨n, ⟨⟨h1, h2⟩, h3⟩, h4⟩ :=
      ((hε_k.eventually (Iio_mem_nhds (inv_nat_pos k))).and
        (hu_k.eventually (Metric.ball_mem_nhds (u k) (inv_nat_pos k))) |>.and
        (htoReal_k.eventually (Metric.ball_mem_nhds (φ (u k)).toReal (inv_nat_pos k)))).and
        (hη_k.eventually (Metric.ball_mem_nhds (η k) (inv_nat_pos k))) |>.exists
    exact ⟨u_k n, ε_k n, η_k n, hε0_k n, h1, Metric.mem_ball.1 h2,
      by simpa [Real.dist_eq] using Metric.mem_ball.1 h3, hmem_k n, Metric.mem_ball.1 h4⟩
  choose v δ ζ hδ0 hδ_lt hv_u hfv_u hmem_v hζ_η using hdiag
  have hδ_lim : Tendsto δ atTop (𝓝 0) :=
    squeeze_zero hδ0 (fun k ↦ (hδ_lt k).le) tendsto_inv_nat
  have hv_lim : Tendsto v atTop (𝓝 xBar) := tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero (fun _ ↦ dist_nonneg)
      (fun k ↦ (dist_triangle (v k) (u k) xBar).trans
        (add_le_add (hv_u k).le le_rfl))
      (by simpa only [add_zero] using tendsto_inv_nat.add (tendsto_iff_dist_tendsto_zero.1 hu))
  have hval_toReal : Tendsto (fun k ↦ (φ (v k)).toReal) atTop (𝓝 (φ xBar).toReal) := by
    have htoReal := (EReal.tendsto_toReal htop hbot).comp hval
    refine tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_)
      (by simpa only [add_zero] using
        tendsto_inv_nat.add (tendsto_iff_dist_tendsto_zero.1 htoReal))
    calc dist (φ (v k)).toReal (φ xBar).toReal
        ≤ dist (φ (v k)).toReal (φ (u k)).toReal + dist (φ (u k)).toReal (φ xBar).toReal :=
          dist_triangle _ _ _
      _ ≤ (1 : ℝ) / ((k : ℝ) + 1) + dist (φ (u k)).toReal (φ xBar).toReal :=
          add_le_add (by simpa [Real.dist_eq] using (hfv_u k).le) le_rfl
  have hval_ereal : Tendsto (fun k ↦ φ (v k)) atTop (𝓝 (φ xBar)) := by
    have hcoe := (continuous_coe_real_ereal.tendsto (φ xBar).toReal).comp hval_toReal
    rw [EReal.coe_toReal htop hbot] at hcoe
    exact hcoe.congr fun k ↦ EReal.coe_toReal (hmem_v k).2.2.1 (hmem_v k).2.1
  have hζ_lim : Tendsto ζ atTop (𝓝 ξ) := tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero (fun _ ↦ dist_nonneg)
      (fun k ↦ (dist_triangle (ζ k) (η k) ξ).trans (add_le_add (hζ_η k).le le_rfl))
      (by simpa only [add_zero] using
        tendsto_inv_nat.add (tendsto_iff_dist_tendsto_zero.1 hη_norm))
  exact mem_mordukhovichSubdiff_iff.2 ⟨hbot, htop, v, δ, ζ, hδ0, hδ_lim, hv_lim, hval_ereal,
    hmem_v, (NormedSpace.Dual.toWeakDual_continuous.tendsto ξ).comp hζ_lim⟩

/-- Graph closure of `mordukhovichSubdiffReal` at a point of continuity. -/
theorem mem_mordukhovichSubdiffReal_of_tendsto_of_continuousAt {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] {φ : X → ℝ} {xBar : X} {ξ : StrongDual ℝ X}
    {u : ℕ → X} {η : ℕ → StrongDual ℝ X} (hcont : ContinuousAt φ xBar)
    (hmem : ∀ k, η k ∈ mordukhovichSubdiffReal φ (u k)) (hu : Tendsto u atTop (𝓝 xBar))
    (hη : Tendsto η atTop (𝓝 ξ)) :
    ξ ∈ mordukhovichSubdiffReal φ xBar :=
  mem_mordukhovichSubdiff_of_tendsto (EReal.coe_ne_bot _) (EReal.coe_ne_top _) hmem hu
    ((continuous_coe_real_ereal.tendsto (φ xBar)).comp (hcont.tendsto.comp hu))
    ((NormedSpace.Dual.toWeakDual_continuous.tendsto ξ).comp hη)

/-- Graph closure of `mordukhovichSubdiffReal` at a locally Lipschitz point. -/
theorem mem_mordukhovichSubdiffReal_of_tendsto_of_isLocallyLipschitzAt {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {φ : X → ℝ} {xBar : X}
    {ξ : StrongDual ℝ X} {u : ℕ → X} {η : ℕ → StrongDual ℝ X}
    (hφ : IsLocallyLipschitzAt φ xBar) (hmem : ∀ k, η k ∈ mordukhovichSubdiffReal φ (u k))
    (hu : Tendsto u atTop (𝓝 xBar)) (hη : Tendsto η atTop (𝓝 ξ)) :
    ξ ∈ mordukhovichSubdiffReal φ xBar :=
  mem_mordukhovichSubdiffReal_of_tendsto_of_continuousAt hφ.continuousAt hmem hu hη

/-- Closedness of `mordukhovichSubdiffReal φ xBar` at any point of continuity in finite
dimensions. -/
theorem isClosed_mordukhovichSubdiffReal {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {φ : X → ℝ} {xBar : X} (hcont : ContinuousAt φ xBar) :
    IsClosed (mordukhovichSubdiffReal φ xBar) :=
  isSeqClosed_iff_isClosed.1 fun _ _ hmem hlim ↦
    mem_mordukhovichSubdiffReal_of_tendsto_of_continuousAt hcont hmem tendsto_const_nhds hlim

/-- Graph closure of the symmetrized equality subdifferential `P.symSubdiff j` along convergent
sequences `u k → xBar` and `η k → γ`. -/
theorem Problem.mem_symSubdiff_of_tendsto {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [FiniteDimensional ℝ H] {p m r : ℕ} (P : Problem H p m r)
    {j : Fin r} {xBar : H} {γ : StrongDual ℝ H} {u : ℕ → H} {η : ℕ → StrongDual ℝ H}
    (hmem : ∀ k, η k ∈ P.symSubdiff j (u k)) (hu : Tendsto u atTop (𝓝 xBar))
    (hη : Tendsto η atTop (𝓝 γ)) :
    γ ∈ P.symSubdiff j xBar := by
  have hlip : IsLocallyLipschitzAt (P.h j) xBar :=
    locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 (P.hh_lip j) xBar
  have hfreq : (∃ᶠ k in atTop, η k ∈ mordukhovichSubdiffReal (P.h j) (u k)) ∨
      (∃ᶠ k in atTop, η k ∈ mordukhovichSubdiffReal (-P.h j) (u k)) :=
    frequently_or_distrib.1 (Eventually.of_forall hmem).frequently
  rcases hfreq with hpos | hneg
  · obtain ⟨σ, hσ, hsub⟩ := Filter.extraction_of_frequently_atTop hpos
    exact Or.inl (mem_mordukhovichSubdiffReal_of_tendsto_of_isLocallyLipschitzAt hlip hsub
      (hu.comp hσ.tendsto_atTop) (hη.comp hσ.tendsto_atTop))
  · obtain ⟨σ, hσ, hsub⟩ := Filter.extraction_of_frequently_atTop hneg
    exact Or.inr (mem_mordukhovichSubdiffReal_of_tendsto_of_isLocallyLipschitzAt hlip.neg hsub
      (hu.comp hσ.tendsto_atTop) (hη.comp hσ.tendsto_atTop))

end Robustness

end Papers.arxiv_1711_08551
