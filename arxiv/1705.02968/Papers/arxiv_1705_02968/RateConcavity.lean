module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhao Chen, Ziru Chen, Lin X. Cai, Yu Cheng,
   "Energy-Throughput Tradeoff in Sustainable Cloud-RAN with Energy Harvesting",
   arXiv:1705.02968 (v1), https://arxiv.org/abs/1705.02968, DOI:
   https://doi.org/10.1109/ICC.2017.7996495. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1705_02968.SystemModel
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Single-Slot Rate Concavity and Equal-Power Interval Assignment

Formalization of Section III-B and Appendix B of Chen, Chen, Cai, and Cheng
(`arXiv:1705.02968v1`): concavity of the single-slot optimal data rate `f_R(p_n, q_n)` and
weak-dominance optimality of constant BS power and RF charging assignments across causal
interval partitions.

## Main declarations

* `Papers.arxiv_1705_02968.IsSingleSlotFeasible` — feasibility predicate for the single-slot
  semidefinite subproblem (Eq. (11)).
* `Papers.arxiv_1705_02968.singleSlotMaxRfEnergy` — maximum achievable single-slot RF energy
  `f_E(p_n) = (∑ l, ‖g l‖ * √(p_l)) ^ 2` for given BS transmit powers `p_n`.
* `Papers.arxiv_1705_02968.singleSlotFeasibleDomain` — effective domain of `(p_n, q_n)` on which
  the single-slot subproblem is feasible.
* `Papers.arxiv_1705_02968.singleSlotMaxRate` and
  `Papers.arxiv_1705_02968.concaveOn_singleSlotMaxRate` — single-slot optimal rate `f_R(p_n, q_n)`
  and proof of its joint concavity (Lemma 2, Appendix B).
* `Papers.arxiv_1705_02968.dwtNextKnot`, `Papers.arxiv_1705_02968.IntervalPartition`, and
  `Papers.arxiv_1705_02968.exists_intervalPartition` — DWT minimum-slope energy-changing slot
  step (Eq. (12)) and causal interval partitions.
* `Papers.arxiv_1705_02968.IsPrimalIntervalCovFeasible` and
  `Papers.arxiv_1705_02968.equal_power_assignment_feasible_and_ge` — interval-compressed SDP
  reformulation (Eq. (14)) and equal-power assignment weak dominance (Lemma 3).

## Source correspondence

* Section III-B, Eq. (11), Lemma 2, Eq. (12), Lemma 3 (Eq. (13)), and interval-compressed
  problem (Eq. (14)) (`arXiv:1705.02968v1`, `submit_v6.tex:235-301`).
* Appendix B, Eqs. (21)–(22), proof of Lemma 2 (`submit_v6.tex:484-527`).
-/

public section

namespace Papers.arxiv_1705_02968

open scoped ComplexOrder Matrix

section SingleSlotRate

variable {L : ℕ}

/-- Feasibility predicate for the single-slot rate maximization subproblem (Eq. (11))
given BS power budgets `p : Fin L → ℝ` and RF energy demand `qn : ℝ`. -/
@[expose] def IsSingleSlotFeasible (g : Fin L → ℂ) (p : Fin L → ℝ) (qn : ℝ)
    (W : Matrix (Fin L) (Fin L) ℂ) : Prop :=
  W.PosSemidef ∧
    qn ≤ Complex.re (Matrix.trace (W * erChannelMat g)) ∧
    ∀ l : Fin L, Complex.re (Matrix.trace (W * bsSelectMat l)) ≤ p l

lemma isSingleSlotFeasible_def (g : Fin L → ℂ) (p : Fin L → ℝ) (qn : ℝ)
    (W : Matrix (Fin L) (Fin L) ℂ) :
    IsSingleSlotFeasible g p qn W =
      (W.PosSemidef ∧
        qn ≤ Complex.re (Matrix.trace (W * erChannelMat g)) ∧
        ∀ l : Fin L, Complex.re (Matrix.trace (W * bsSelectMat l)) ≤ p l) :=
  rfl

/-- Convex combination of single-slot feasible covariance matrices is feasible for the
corresponding convex combination of `(p, qn)`. -/
theorem IsSingleSlotFeasible.convex_comb {g : Fin L → ℂ} {p₁ p₂ : Fin L → ℝ} {q₁ q₂ a b : ℝ}
    {W₁ W₂ : Matrix (Fin L) (Fin L) ℂ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hW₁ : IsSingleSlotFeasible g p₁ q₁ W₁) (hW₂ : IsSingleSlotFeasible g p₂ q₂ W₂) :
    IsSingleSlotFeasible g (a • p₁ + b • p₂) (a * q₁ + b * q₂) (a • W₁ + b • W₂) := by
  refine ⟨(hW₁.1.smul ha).add (hW₂.1.smul hb), ?_, ?_⟩
  · rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, Complex.add_re, Complex.real_smul,
      Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    exact add_le_add (mul_le_mul_of_nonneg_left hW₁.2.1 ha)
      (mul_le_mul_of_nonneg_left hW₂.2.1 hb)
  · intro l
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, Complex.add_re, Complex.real_smul,
      Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    exact add_le_add (mul_le_mul_of_nonneg_left (hW₁.2.2 l) ha)
      (mul_le_mul_of_nonneg_left (hW₂.2.2 l) hb)

/-- Maximum single-slot RF energy `f_E(p) = (∑ l, ‖g l‖ * √(p l)) ^ 2` achievable with BS
transmit powers `p : Fin L → ℝ`. -/
@[expose] noncomputable def singleSlotMaxRfEnergy (g : Fin L → ℂ) (p : Fin L → ℝ) : ℝ :=
  (∑ l : Fin L, ‖g l‖ * Real.sqrt (p l)) ^ 2

lemma singleSlotMaxRfEnergy_def (g : Fin L → ℂ) (p : Fin L → ℝ) :
    singleSlotMaxRfEnergy g p = (∑ l : Fin L, ‖g l‖ * Real.sqrt (p l)) ^ 2 :=
  rfl

/-- `singleSlotMaxRfEnergy` is always nonnegative. -/
theorem singleSlotMaxRfEnergy_nonneg (g : Fin L → ℂ) (p : Fin L → ℝ) :
    0 ≤ singleSlotMaxRfEnergy g p :=
  sq_nonneg _

/-- Feasible parameter domain `{ (p, qn) | (∀ l, 0 ≤ p l) ∧ 0 ≤ qn ∧ qn ≤ f_E(p) }` of the
single-slot rate maximization problem (Eq. (11)). -/
@[expose] def singleSlotFeasibleDomain (g : Fin L → ℂ) : Set ((Fin L → ℝ) × ℝ) :=
  { x | (∀ l, 0 ≤ x.1 l) ∧ 0 ≤ x.2 ∧ x.2 ≤ singleSlotMaxRfEnergy g x.1 }

lemma singleSlotFeasibleDomain_def (g : Fin L → ℂ) :
    singleSlotFeasibleDomain g =
      { x | (∀ l, 0 ≤ x.1 l) ∧ 0 ≤ x.2 ∧ x.2 ≤ singleSlotMaxRfEnergy g x.1 } :=
  rfl

private lemma posSemidef_diag_re_nonneg {W : Matrix (Fin L) (Fin L) ℂ}
    (hW : W.PosSemidef) (i : Fin L) : 0 ≤ Complex.re (W i i) :=
  (RCLike.nonneg_iff.mp (hW.diag_nonneg (i := i))).1

private lemma posSemidef_diag_im_zero {W : Matrix (Fin L) (Fin L) ℂ}
    (hW : W.PosSemidef) (i : Fin L) : Complex.im (W i i) = 0 :=
  (RCLike.nonneg_iff.mp (hW.diag_nonneg (i := i))).2

private lemma channelQuadForm_two_point {W : Matrix (Fin L) (Fin L) ℂ}
    (hW : W.PosSemidef) {i j : Fin L} (_hij : i ≠ j) (z₁ z₂ : ℂ) :
    0 ≤ Complex.re (star z₁ * W i i * z₁ + star z₁ * W i j * z₂ +
      star z₂ * W j i * z₁ + star z₂ * W j j * z₂) := by
  classical
  let v : Fin L → ℂ := Pi.single i z₁ + Pi.single j z₂
  have hnonneg := channelQuadForm_nonneg hW v
  have hmul_single (k : Fin L) (z : ℂ) (x : Fin L) : (W *ᵥ Pi.single k z) x = W x k * z := by
    simp [Matrix.mulVec]
  have hdot_single (k : Fin L) (z : ℂ) (u : Fin L → ℂ) :
      star (Pi.single k z) ⬝ᵥ u = star z * u k := by
    rw [dotProduct, Finset.sum_eq_single k]
    · simp
    · intro x _ hx
      simp [Pi.single_eq_of_ne hx]
    · intro hk
      exact False.elim (hk (Finset.mem_univ k))
  have hcalc : star v ⬝ᵥ (W *ᵥ v) =
      star z₁ * W i i * z₁ + star z₁ * W i j * z₂ +
        star z₂ * W j i * z₁ + star z₂ * W j j * z₂ := by
    have hmul_v : W *ᵥ v = W *ᵥ Pi.single i z₁ + W *ᵥ Pi.single j z₂ := by
      simp [v, Matrix.mulVec_add]
    have hdot_add (u : Fin L → ℂ) :
        star v ⬝ᵥ u = star z₁ * u i + star z₂ * u j := by
      have : star v ⬝ᵥ u =
          star (Pi.single i z₁) ⬝ᵥ u + star (Pi.single j z₂) ⬝ᵥ u := by
        simp [v, dotProduct, add_mul, Finset.sum_add_distrib]
      rw [this, hdot_single, hdot_single]
    rw [hmul_v, hdot_add]
    simp only [Pi.add_apply, hmul_single]
    ring
  rw [channelQuadForm_def, hcalc] at hnonneg
  exact hnonneg

private lemma posSemidef_entry_norm_sq_le {W : Matrix (Fin L) (Fin L) ℂ}
    (hW : W.PosSemidef) (i j : Fin L) :
    ‖W i j‖ ^ 2 ≤ Complex.re (W i i) * Complex.re (W j j) := by
  by_cases hij : i = j
  · subst hij
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, posSemidef_diag_im_zero hW i]
    ring_nf
    exact le_rfl
  · have hji : W j i = star (W i j) :=
      (congr_fun (congr_fun hW.isHermitian j) i).symm
    have hii_im := posSemidef_diag_im_zero hW i
    have hjj_im := posSemidef_diag_im_zero hW j
    by_cases hii0 : Complex.re (W i i) = 0
    · by_contra hgt
      push Not at hgt
      rw [hii0, zero_mul] at hgt
      have hpos : 0 < ‖W i j‖ ^ 2 := hgt
      have hnorm_ne : ‖W i j‖ ≠ 0 := by
        intro h0
        simp [h0] at hpos
      let t : ℝ := (Complex.re (W j j) + 1) / (2 * ‖W i j‖ ^ 2)
      have hquad := channelQuadForm_two_point hW hij ((t : ℂ) * W i j) (-1)
      have hre : Complex.re (star ((t : ℂ) * W i j) * W i i * ((t : ℂ) * W i j) +
          star ((t : ℂ) * W i j) * W i j * (-1) +
          star (-1 : ℂ) * W j i * ((t : ℂ) * W i j) +
          star (-1 : ℂ) * W j j * (-1)) =
          Complex.re (W j j) - 2 * t * ‖W i j‖ ^ 2 := by
        rw [hji, ← Complex.normSq_eq_norm_sq]
        simp only [Complex.normSq_apply, Complex.star_def, Complex.add_re,
          Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
          Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
          hii0, hii_im, hjj_im]
        ring
      rw [hre] at hquad
      have ht : 2 * t * ‖W i j‖ ^ 2 = Complex.re (W j j) + 1 := by
        dsimp [t]
        field_simp [hnorm_ne]
      linarith
    · have hii_pos : 0 < Complex.re (W i i) :=
        lt_of_le_of_ne (posSemidef_diag_re_nonneg hW i) (Ne.symm hii0)
      have hquad := channelQuadForm_two_point hW hij (W i j) (-(Complex.re (W i i) : ℂ))
      have hre : Complex.re (star (W i j) * W i i * W i j +
          star (W i j) * W i j * (-(Complex.re (W i i) : ℂ)) +
          star (-(Complex.re (W i i) : ℂ)) * W j i * W i j +
          star (-(Complex.re (W i i) : ℂ)) * W j j * (-(Complex.re (W i i) : ℂ))) =
          Complex.re (W i i) * (Complex.re (W i i) * Complex.re (W j j) - ‖W i j‖ ^ 2) := by
        rw [hji, ← Complex.normSq_eq_norm_sq]
        simp only [Complex.normSq_apply, Complex.star_def, Complex.add_re,
          Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
          Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, hii_im, hjj_im]
        ring
      rw [hre] at hquad
      have hdiff : 0 ≤ Complex.re (W i i) * Complex.re (W j j) - ‖W i j‖ ^ 2 :=
        nonneg_of_mul_nonneg_right hquad hii_pos
      linarith

/-- Upper bound `Re tr(W G) ≤ (∑ l, ‖g l‖ * √(p l)) ^ 2` for any positive semidefinite covariance
matrix `W` whose per-BS diagonal powers satisfy `Re tr(W A_l) ≤ p l`. -/
theorem re_trace_mul_erChannelMat_le_singleSlotMaxRfEnergy {g : Fin L → ℂ} {p : Fin L → ℝ}
    {W : Matrix (Fin L) (Fin L) ℂ} (hW : W.PosSemidef) (_hp : ∀ l, 0 ≤ p l)
    (hWp : ∀ l, Complex.re (Matrix.trace (W * bsSelectMat l)) ≤ p l) :
    Complex.re (Matrix.trace (W * erChannelMat g)) ≤ singleSlotMaxRfEnergy g p := by
  rw [re_trace_mul_erChannelMat, channelQuadForm_def]
  have h1 : Complex.re (star g ⬝ᵥ (W *ᵥ g)) ≤ ‖star g ⬝ᵥ (W *ᵥ g)‖ := Complex.re_le_norm _
  have h2 : ‖star g ⬝ᵥ (W *ᵥ g)‖ ≤
      ∑ i : Fin L, ∑ j : Fin L, ‖g i‖ * ‖W i j‖ * ‖g j‖ := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun i _ ↦ ?_)
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j _ ↦ ?_)
    simp [mul_assoc]
  have h3 : (∑ i : Fin L, ∑ j : Fin L, ‖g i‖ * ‖W i j‖ * ‖g j‖) ≤
      ∑ i : Fin L, ∑ j : Fin L,
        (‖g i‖ * Real.sqrt (Complex.re (W i i))) *
          (‖g j‖ * Real.sqrt (Complex.re (W j j))) := by
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have hij := posSemidef_entry_norm_sq_le hW i j
    have hsqrt : ‖W i j‖ ≤
        Real.sqrt (Complex.re (W i i)) * Real.sqrt (Complex.re (W j j)) := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_mul (posSemidef_diag_re_nonneg hW i)]
      exact Real.sqrt_le_sqrt hij
    have hmul : ‖g i‖ * ‖W i j‖ * ‖g j‖ ≤
        ‖g i‖ * (Real.sqrt (Complex.re (W i i)) * Real.sqrt (Complex.re (W j j))) * ‖g j‖ := by
      gcongr
    linarith [show ‖g i‖ * (Real.sqrt (Complex.re (W i i)) *
        Real.sqrt (Complex.re (W j j))) * ‖g j‖ =
        (‖g i‖ * Real.sqrt (Complex.re (W i i))) *
          (‖g j‖ * Real.sqrt (Complex.re (W j j))) by ring]
  have h4 : (∑ i : Fin L, ∑ j : Fin L,
      (‖g i‖ * Real.sqrt (Complex.re (W i i))) *
        (‖g j‖ * Real.sqrt (Complex.re (W j j)))) =
      (∑ l : Fin L, ‖g l‖ * Real.sqrt (Complex.re (W l l))) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
  have h5 : (∑ l : Fin L, ‖g l‖ * Real.sqrt (Complex.re (W l l))) ^ 2 ≤
      singleSlotMaxRfEnergy g p := by
    rw [singleSlotMaxRfEnergy]
    have hsum_le : (∑ l : Fin L, ‖g l‖ * Real.sqrt (Complex.re (W l l))) ≤
        ∑ l : Fin L, ‖g l‖ * Real.sqrt (p l) := by
      refine Finset.sum_le_sum fun l _ ↦ ?_
      have hdiag : Complex.re (W l l) ≤ p l := by
        simpa [re_trace_mul_bsSelectMat] using hWp l
      gcongr
    exact sq_le_sq.mpr (by
      rw [abs_of_nonneg (Finset.sum_nonneg fun l _ ↦ mul_nonneg (norm_nonneg _)
            (Real.sqrt_nonneg _)),
          abs_of_nonneg (Finset.sum_nonneg fun l _ ↦ mul_nonneg (norm_nonneg _)
            (Real.sqrt_nonneg _))]
      exact hsum_le)
  linarith

/-- Nonemptiness characterization of the single-slot feasible set: for `p ≥ 0` and `qn ≥ 0`,
there exists a feasible covariance matrix `W` if and only if `qn ≤ singleSlotMaxRfEnergy g p`. -/
theorem singleSlotFeasible_nonempty_iff {g : Fin L → ℂ} {p : Fin L → ℝ} {qn : ℝ}
    (hp : ∀ l, 0 ≤ p l) (_hq : 0 ≤ qn) :
    (∃ W, IsSingleSlotFeasible g p qn W) ↔ qn ≤ singleSlotMaxRfEnergy g p := by
  constructor
  · rintro ⟨W, hW⟩
    exact le_trans hW.2.1 (re_trace_mul_erChannelMat_le_singleSlotMaxRfEnergy hW.1 hp hW.2.2)
  · intro hqn
    classical
    let w : Fin L → ℂ := fun l ↦
      (if g l = 0 then (1 : ℂ) else g l / (‖g l‖ : ℂ)) * (Real.sqrt (p l) : ℂ)
    refine ⟨txCov w, posSemidef_txCov w, ?_, ?_⟩
    · rw [re_trace_txCov_mul_erChannelMat]
      have hrhs : Complex.ofReal (∑ l : Fin L, ‖g l‖ * Real.sqrt (p l)) =
          ∑ l : Fin L, (‖g l‖ : ℂ) * (Real.sqrt (p l) : ℂ) := by
        push_cast
        rfl
      have hdot : star g ⬝ᵥ w = ∑ l : Fin L, (‖g l‖ : ℂ) * (Real.sqrt (p l) : ℂ) := by
        simp only [dotProduct, Pi.star_apply]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        by_cases hgl : g l = 0
        · simp [w, hgl]
        · have hnorm_ne : (‖g l‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hgl)
          have hmul_star : star (g l) * g l = ((‖g l‖ : ℂ) ^ 2) := by
            rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
            apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]; ring
          dsimp [w]
          rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hgl h))]
          calc
            star (g l) * (g l / (‖g l‖ : ℂ) * (Real.sqrt (p l) : ℂ))
                = (star (g l) * g l) / (‖g l‖ : ℂ) * (Real.sqrt (p l) : ℂ) := by ring
            _ = ((‖g l‖ : ℂ) ^ 2) / (‖g l‖ : ℂ) * (Real.sqrt (p l) : ℂ) := by rw [hmul_star]
            _ = (‖g l‖ : ℂ) * (Real.sqrt (p l) : ℂ) := by field_simp [hnorm_ne]
      have hnorm_dot : ‖star g ⬝ᵥ w‖ = ‖Complex.ofReal (∑ l : Fin L, ‖g l‖ * Real.sqrt (p l))‖ :=
        congrArg norm (hdot.trans hrhs.symm)
      have hnorm_eq : ‖Complex.ofReal (∑ l : Fin L, ‖g l‖ * Real.sqrt (p l))‖ =
          |∑ l : Fin L, ‖g l‖ * Real.sqrt (p l)| :=
        (Complex.norm_real _).trans (Real.norm_eq_abs _)
      rw [hnorm_dot, hnorm_eq, sq_abs]
      exact hqn
    · intro l
      rw [re_trace_txCov_mul_bsSelectMat]
      have hunit : ‖if g l = 0 then (1 : ℂ) else g l / (‖g l‖ : ℂ)‖ = 1 := by
        by_cases hgl : g l = 0
        · simp [hgl]
        · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hgl h)), norm_div, Complex.norm_real,
            Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hgl)]
      dsimp [w]
      rw [norm_mul, hunit, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hp l)]

/-- Optimal single-slot rate `f_R(p, qn)` of the semidefinite subproblem (Eq. (11)). -/
@[expose] noncomputable def singleSlotMaxRate (h g : Fin L → ℂ) (σ : ℝ) (p : Fin L → ℝ)
    (qn : ℝ) : ℝ :=
  sSup { r : ℝ | ∃ W, IsSingleSlotFeasible g p qn W ∧ r = slotRate h σ W }

lemma singleSlotMaxRate_def (h g : Fin L → ℂ) (σ : ℝ) (p : Fin L → ℝ) (qn : ℝ) :
    singleSlotMaxRate h g σ p qn =
      sSup { r : ℝ | ∃ W, IsSingleSlotFeasible g p qn W ∧ r = slotRate h σ W } :=
  rfl

private lemma singleSlotRateSet_bddAbove (h g : Fin L → ℂ) {σ : ℝ} (hσ : 0 < σ)
    {p : Fin L → ℝ} (hp : ∀ l, 0 ≤ p l) (qn : ℝ) :
    BddAbove { r : ℝ | ∃ W, IsSingleSlotFeasible g p qn W ∧ r = slotRate h σ W } := by
  refine ⟨Real.log (1 + singleSlotMaxRfEnergy h p / σ ^ 2), ?_⟩
  rintro r ⟨W, hW, rfl⟩
  rw [slotRate_def]
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hqf_nonneg : 0 ≤ channelQuadForm h W := channelQuadForm_nonneg hW.1 h
  have hqf_le : channelQuadForm h W ≤ singleSlotMaxRfEnergy h p := by
    rw [← re_trace_mul_erChannelMat]
    exact re_trace_mul_erChannelMat_le_singleSlotMaxRfEnergy hW.1 hp hW.2.2
  have hpos : 0 < 1 + channelQuadForm h W / σ ^ 2 := by positivity
  refine Real.log_le_log hpos ?_
  gcongr

/-- Every feasible single-slot covariance matrix achieves rate at most `singleSlotMaxRate`. -/
theorem slotRate_le_singleSlotMaxRate {h g : Fin L → ℂ} {σ : ℝ} (hσ : 0 < σ)
    {p : Fin L → ℝ} (hp : ∀ l, 0 ≤ p l) {qn : ℝ} {W : Matrix (Fin L) (Fin L) ℂ}
    (hW : IsSingleSlotFeasible g p qn W) :
    slotRate h σ W ≤ singleSlotMaxRate h g σ p qn :=
  le_csSup (singleSlotRateSet_bddAbove h g hσ hp qn) ⟨W, hW, rfl⟩

/-- The single-slot feasible domain `singleSlotFeasibleDomain g` is convex. -/
theorem convex_singleSlotFeasibleDomain (g : Fin L → ℂ) :
    Convex ℝ (singleSlotFeasibleDomain g) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun l ↦ add_nonneg (mul_nonneg ha (hx.1 l)) (mul_nonneg hb (hy.1 l)),
    add_nonneg (mul_nonneg ha hx.2.1) (mul_nonneg hb hy.2.1), ?_⟩
  obtain ⟨W₁, hW₁⟩ := (singleSlotFeasible_nonempty_iff hx.1 hx.2.1).mpr hx.2.2
  obtain ⟨W₂, hW₂⟩ := (singleSlotFeasible_nonempty_iff hy.1 hy.2.1).mpr hy.2.2
  have hcomb := hW₁.convex_comb ha hb hW₂
  exact (singleSlotFeasible_nonempty_iff
    (fun l ↦ add_nonneg (mul_nonneg ha (hx.1 l)) (mul_nonneg hb (hy.1 l)))
    (add_nonneg (mul_nonneg ha hx.2.1) (mul_nonneg hb hy.2.1))).mp ⟨a • W₁ + b • W₂, hcomb⟩

private lemma slotRate_convex_comb_ge {h : Fin L → ℂ} {σ : ℝ} (hσ : 0 < σ)
    {W₁ W₂ : Matrix (Fin L) (Fin L) ℂ} (hW₁ : W₁.PosSemidef) (hW₂ : W₂.PosSemidef)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * slotRate h σ W₁ + b * slotRate h σ W₂ ≤ slotRate h σ (a • W₁ + b • W₂) := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have h1 : 0 < 1 + channelQuadForm h W₁ / σ ^ 2 := by
    have := channelQuadForm_nonneg hW₁ h; positivity
  have h2 : 0 < 1 + channelQuadForm h W₂ / σ ^ 2 := by
    have := channelQuadForm_nonneg hW₂ h; positivity
  have hlog := (StrictConcaveOn.concaveOn strictConcaveOn_log_Ioi).2 h1 h2 ha hb hab
  have harg : a • (1 + channelQuadForm h W₁ / σ ^ 2) + b • (1 + channelQuadForm h W₂ / σ ^ 2) =
      1 + channelQuadForm h (a • W₁ + b • W₂) / σ ^ 2 := by
    simp only [smul_eq_mul, channelQuadForm_add, channelQuadForm_smul]
    calc
      a * (1 + channelQuadForm h W₁ / σ ^ 2) + b * (1 + channelQuadForm h W₂ / σ ^ 2)
          = (a + b) + (a * channelQuadForm h W₁ + b * channelQuadForm h W₂) / σ ^ 2 := by ring
      _ = 1 + (a * channelQuadForm h W₁ + b * channelQuadForm h W₂) / σ ^ 2 := by rw [hab]
  rw [harg] at hlog
  simpa [slotRate_def, smul_eq_mul] using hlog

/-- Lemma 2 (Section III-B, Appendix B): the single-slot optimal rate
function `(p_n, q_n) ↦ f_R(p_n, q_n)` is jointly concave on `singleSlotFeasibleDomain g`. -/
theorem concaveOn_singleSlotMaxRate (h g : Fin L → ℂ) {σ : ℝ} (hσ : 0 < σ) :
    ConcaveOn ℝ (singleSlotFeasibleDomain g) (fun x ↦ singleSlotMaxRate h g σ x.1 x.2) := by
  refine ⟨convex_singleSlotFeasibleDomain g, fun x hx y hy a b ha hb hab ↦ ?_⟩
  by_cases ha0 : a = 0
  · subst ha0
    have hb1 : b = 1 := by linarith
    subst hb1
    simp
  · by_cases hb0 : b = 0
    · subst hb0
      have ha1 : a = 1 := by linarith
      subst ha1
      simp
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      have hxy := convex_singleSlotFeasibleDomain g hx hy ha hb hab
      set S₁ := { r : ℝ | ∃ W, IsSingleSlotFeasible g x.1 x.2 W ∧ r = slotRate h σ W }
      set S₂ := { r : ℝ | ∃ W, IsSingleSlotFeasible g y.1 y.2 W ∧ r = slotRate h σ W }
      set S₃ := { r : ℝ | ∃ W, IsSingleSlotFeasible g (a • x + b • y).1
        (a • x + b • y).2 W ∧ r = slotRate h σ W }
      have hS₁_ne : S₁.Nonempty := by
        obtain ⟨W, hW⟩ := (singleSlotFeasible_nonempty_iff hx.1 hx.2.1).mpr hx.2.2
        exact ⟨slotRate h σ W, W, hW, rfl⟩
      have hS₂_ne : S₂.Nonempty := by
        obtain ⟨W, hW⟩ := (singleSlotFeasible_nonempty_iff hy.1 hy.2.1).mpr hy.2.2
        exact ⟨slotRate h σ W, W, hW, rfl⟩
      have hS₃_bdd : BddAbove S₃ := singleSlotRateSet_bddAbove h g hσ hxy.1 (a • x + b • y).2
      have hstep1 : ∀ r₂ ∈ S₂, a * sSup S₁ + b * r₂ ≤ sSup S₃ := by
        rintro r₂ ⟨W₂, hW₂, rfl⟩
        have hle1 : sSup S₁ ≤ (sSup S₃ - b * slotRate h σ W₂) / a := by
          refine csSup_le hS₁_ne ?_
          rintro r₁ ⟨W₁, hW₁, rfl⟩
          have hcomb := hW₁.convex_comb ha hb hW₂
          have hmem3 : slotRate h σ (a • W₁ + b • W₂) ∈ S₃ := ⟨a • W₁ + b • W₂, hcomb, rfl⟩
          have hle3 : slotRate h σ (a • W₁ + b • W₂) ≤ sSup S₃ := le_csSup hS₃_bdd hmem3
          have hconc := slotRate_convex_comb_ge (h := h) hσ hW₁.1 hW₂.1 ha hb hab
          rw [le_div_iff₀ ha_pos]
          linarith
        rw [le_div_iff₀ ha_pos] at hle1
        linarith
      have hle2 : sSup S₂ ≤ (sSup S₃ - a * sSup S₁) / b := by
        refine csSup_le hS₂_ne fun r₂ hr₂ ↦ ?_
        rw [le_div_iff₀ hb_pos]
        linarith [hstep1 r₂ hr₂]
      rw [le_div_iff₀ hb_pos] at hle2
      dsimp only [singleSlotMaxRate, smul_eq_mul]
      linarith

end SingleSlotRate

section IntervalAssignment

variable {L N : ℕ}

/-- Cumulative harvested renewable energy `∑_{t < k} E_{l,t}` of BS `l` across the first `k`
time slots (`0 ≤ k ≤ N`). -/
@[expose] def cumEnergy (E : Fin L → Fin N → ℝ) (l : Fin L) (k : ℕ) : ℝ :=
  ∑ t ∈ Finset.univ.filter (fun t : Fin N ↦ t.val < k), E l t

lemma cumEnergy_def (E : Fin L → Fin N → ℝ) (l : Fin L) (k : ℕ) :
    cumEnergy E l k = ∑ t ∈ Finset.univ.filter (fun t : Fin N ↦ t.val < k), E l t :=
  rfl

@[simp]
lemma cumEnergy_zero (E : Fin L → Fin N → ℝ) (l : Fin L) : cumEnergy E l 0 = 0 := by
  simp [cumEnergy]

/-- Cumulative harvested energy up to `n.val + 1` matches `∑ t ∈ Finset.Iic n, E l t`. -/
theorem cumEnergy_succ_eq_sum_Iic (E : Fin L → Fin N → ℝ) (l : Fin L) (n : Fin N) :
    cumEnergy E l (n.val + 1) = ∑ t ∈ Finset.Iic n, E l t := by
  rw [cumEnergy]
  congr 1
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
  exact Nat.lt_succ_iff

/-- Average energy arrival rate `(cumEnergy E l b - cumEnergy E l a) / (b - a)` on `(a, b]`. -/
@[expose] noncomputable def dwtSlope (E : Fin L → Fin N → ℝ) (l : Fin L) (a b : ℕ) : ℝ :=
  (cumEnergy E l b - cumEnergy E l a) / ((b - a : ℕ) : ℝ)

lemma dwtSlope_def (E : Fin L → Fin N → ℝ) (l : Fin L) (a b : ℕ) :
    dwtSlope E l a b = (cumEnergy E l b - cumEnergy E l a) / ((b - a : ℕ) : ℝ) :=
  rfl

/-- Existence of a minimum-slope next knot in `(a, N]` for any `a < N`. -/
theorem exists_dwt_min_knot (E : Fin L → Fin N → ℝ) (l : Fin L) {a : ℕ} (ha : a < N) :
    ∃ b ∈ Finset.Ioc a N, ∀ j ∈ Finset.Ioc a N, dwtSlope E l a b ≤ dwtSlope E l a j :=
  Finset.exists_min_image (Finset.Ioc a N) (dwtSlope E l a)
    ⟨N, Finset.mem_Ioc.mpr ⟨ha, le_rfl⟩⟩

/-- Direct water-filling (DWT) minimum-slope energy-changing slot (Eq. (12))
following boundary `a < N`. -/
@[expose] noncomputable def dwtNextKnot (E : Fin L → Fin N → ℝ) (l : Fin L) (a : ℕ) : ℕ :=
  if ha : a < N then Classical.choose (exists_dwt_min_knot E l ha) else N

lemma dwtNextKnot_def (E : Fin L → Fin N → ℝ) (l : Fin L) (a : ℕ) :
    dwtNextKnot E l a =
      if ha : a < N then Classical.choose (exists_dwt_min_knot E l ha) else N :=
  rfl

/-- `dwtNextKnot` strictly advances past `a` whenever `a < N`. -/
theorem dwtNextKnot_gt (E : Fin L → Fin N → ℝ) (l : Fin L) {a : ℕ} (ha : a < N) :
    a < dwtNextKnot E l a := by
  rw [dwtNextKnot]
  split_ifs
  exact (Finset.mem_Ioc.mp (Classical.choose_spec (exists_dwt_min_knot E l ha)).1).1

/-- `dwtNextKnot` never exceeds `N`. -/
theorem dwtNextKnot_le (E : Fin L → Fin N → ℝ) (l : Fin L) (a : ℕ) :
    dwtNextKnot E l a ≤ N := by
  rw [dwtNextKnot]
  split_ifs with ha
  · exact (Finset.mem_Ioc.mp (Classical.choose_spec (exists_dwt_min_knot E l ha)).1).2
  · exact le_rfl

/-- `dwtNextKnot` achieves the minimum average energy slope among all `j ∈ (a, N]`. -/
theorem dwtNextKnot_min_slope (E : Fin L → Fin N → ℝ) (l : Fin L) {a j : ℕ}
    (ha : a < N) (haj : a < j) (hjN : j ≤ N) :
    dwtSlope E l a (dwtNextKnot E l a) ≤ dwtSlope E l a j := by
  rw [dwtNextKnot]
  split_ifs
  exact (Classical.choose_spec (exists_dwt_min_knot E l ha)).2 j
    (Finset.mem_Ioc.mpr ⟨haj, hjN⟩)

/-- Chord-below-curve property (Eq. (12)) on every DWT interval
`[a, dwtNextKnot E l a]`: the cumulative energy curve lies on or above its secant chord. -/
theorem dwtNextKnot_chord_le (E : Fin L → Fin N → ℝ) (l : Fin L) {a k : ℕ}
    (ha : a < N) (hak : a ≤ k) (hkb : k ≤ dwtNextKnot E l a) :
    ((dwtNextKnot E l a - k : ℕ) : ℝ) * cumEnergy E l a +
        ((k - a : ℕ) : ℝ) * cumEnergy E l (dwtNextKnot E l a) ≤
      ((dwtNextKnot E l a - a : ℕ) : ℝ) * cumEnergy E l k := by
  set b := dwtNextKnot E l a
  have hab : a < b := dwtNextKnot_gt E l ha
  have hbN : b ≤ N := dwtNextKnot_le E l a
  by_cases hka : k = a
  · subst hka
    simp
  · by_cases hkb_eq : k = b
    · subst hkb_eq
      simp
    · have hak_lt : a < k := lt_of_le_of_ne hak (Ne.symm hka)
      have hkb_lt : k < b := lt_of_le_of_ne hkb hkb_eq
      have hslope := dwtNextKnot_min_slope E l ha hak_lt (le_trans (le_of_lt hkb_lt) hbN)
      rw [dwtSlope, dwtSlope] at hslope
      have hba_pos : (0 : ℝ) < ((b - a : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hab)
      have hka_pos : (0 : ℝ) < ((k - a : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hak_lt)
      rw [div_le_div_iff₀ hba_pos hka_pos] at hslope
      change (cumEnergy E l b - cumEnergy E l a) * ((k - a : ℕ) : ℝ) ≤
        (cumEnergy E l k - cumEnergy E l a) * ((b - a : ℕ) : ℝ) at hslope
      have hsplit : ((b - a : ℕ) : ℝ) = ((b - k : ℕ) : ℝ) + ((k - a : ℕ) : ℝ) := by
        exact_mod_cast (Nat.sub_add_sub_cancel (le_of_lt hkb_lt) (le_of_lt hak_lt)).symm
      have hid : ((b - a : ℕ) : ℝ) * cumEnergy E l k -
          (((b - k : ℕ) : ℝ) * cumEnergy E l a + ((k - a : ℕ) : ℝ) * cumEnergy E l b) =
          (cumEnergy E l k - cumEnergy E l a) * ((b - a : ℕ) : ℝ) -
            (cumEnergy E l b - cumEnergy E l a) * ((k - a : ℕ) : ℝ) := by
        rw [hsplit]
        ring
      linarith

/-- Partition of `{0, ..., N - 1}` into `M` contiguous intervals `[knots m, knots (m + 1))`
such that every BS cumulative energy profile lies on or above its secant chord on each
interval. -/
structure IntervalPartition (E : Fin L → Fin N → ℝ) where
  /-- Number of intervals `M ≥ 1`. -/
  M : ℕ
  /-- Positivity of the interval count `M`. -/
  hM : 0 < M
  /-- Strictly increasing knot boundaries `0 = n_0 < n_1 < ... < n_M = N`. -/
  knots : Fin (M + 1) → ℕ
  /-- Initial boundary `n_0 = 0`. -/
  knots_zero : knots 0 = 0
  /-- Terminal boundary `n_M = N`. -/
  knots_last : knots (Fin.last M) = N
  /-- Strict monotonicity of the interval boundaries. -/
  knots_strictMono : StrictMono knots
  /-- Secant chord inequality on every interval `[n_m, n_{m+1}]` and every BS `l`. -/
  chord_le_cumEnergy : ∀ (l : Fin L) (m : Fin M) (k : ℕ),
    knots m.castSucc ≤ k → k ≤ knots m.succ →
      ((knots m.succ - k : ℕ) : ℝ) * cumEnergy E l (knots m.castSucc) +
        ((k - knots m.castSucc : ℕ) : ℝ) * cumEnergy E l (knots m.succ) ≤
      ((knots m.succ - knots m.castSucc : ℕ) : ℝ) * cumEnergy E l k

/-- Trivial single-slot partition `M = N`, `n_i = i`, which always satisfies the secant chord
inequality on every interval `[i, i + 1]`. -/
def unitIntervalPartition (E : Fin L → Fin N → ℝ) (hN : 0 < N) : IntervalPartition E where
  M := N
  hM := hN
  knots i := i.val
  knots_zero := rfl
  knots_last := rfl
  knots_strictMono _ _ hij := hij
  chord_le_cumEnergy l m k hak hkb := by
    have hk : k = m.val ∨ k = m.val + 1 := by
      change m.val ≤ k at hak
      change k ≤ m.val + 1 at hkb
      omega
    rcases hk with rfl | rfl <;> simp

/-- Every positive horizon `0 < N` admits a valid `IntervalPartition E`. -/
theorem exists_intervalPartition (E : Fin L → Fin N → ℝ) (hN : 0 < N) :
    Nonempty (IntervalPartition E) :=
  ⟨unitIntervalPartition E hN⟩

variable {E : Fin L → Fin N → ℝ}

/-- Length `I_m = n_{m+1} - n_m` of the `m`-th interval in `P`. -/
@[expose] def intervalLen (P : IntervalPartition E) (m : Fin P.M) : ℕ :=
  P.knots m.succ - P.knots m.castSucc

lemma intervalLen_def (P : IntervalPartition E) (m : Fin P.M) :
    intervalLen P m = P.knots m.succ - P.knots m.castSucc :=
  rfl

/-- Every interval in `P` has strictly positive length `0 < I_m`. -/
theorem intervalLen_pos (P : IntervalPartition E) (m : Fin P.M) : 0 < intervalLen P m :=
  Nat.sub_pos_of_lt (P.knots_strictMono m.castSucc_lt_succ)

private lemma knots_le_N (P : IntervalPartition E) (i : Fin (P.M + 1)) : P.knots i ≤ N :=
  calc
    P.knots i ≤ P.knots (Fin.last P.M) := P.knots_strictMono.monotone (Fin.le_last i)
    _ = N := P.knots_last

/-- Set `ℐ_m = { n : Fin N | n_m ≤ n < n_{m+1} }` of time slots in interval `m`. -/
@[expose] def intervalSlots (P : IntervalPartition E) (m : Fin P.M) : Finset (Fin N) :=
  Finset.univ.filter (fun n : Fin N ↦ P.knots m.castSucc ≤ n.val ∧ n.val < P.knots m.succ)

lemma intervalSlots_def (P : IntervalPartition E) (m : Fin P.M) :
    intervalSlots P m =
      Finset.univ.filter (fun n : Fin N ↦ P.knots m.castSucc ≤ n.val ∧ n.val < P.knots m.succ) :=
  rfl

/-- Cardinality of `intervalSlots P m` equals `intervalLen P m`. -/
theorem card_intervalSlots (P : IntervalPartition E) (m : Fin P.M) :
    (intervalSlots P m).card = intervalLen P m := by
  have hbN : P.knots m.succ ≤ N := knots_le_N P m.succ
  refine (Finset.card_bij
    (fun (n : Fin N) (hn : n ∈ intervalSlots P m) ↦
      (⟨n.val - P.knots m.castSucc, by
        have h := (Finset.mem_filter.mp hn).2
        change n.val - P.knots m.castSucc < P.knots m.succ - P.knots m.castSucc
        omega⟩ : Fin (intervalLen P m)))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun n₁ hn₁ n₂ hn₂ h ↦ by
      have h1 := (Finset.mem_filter.mp hn₁).2.1
      have h2 := (Finset.mem_filter.mp hn₂).2.1
      have hv : n₁.val - P.knots m.castSucc = n₂.val - P.knots m.castSucc :=
        congrArg Fin.val h
      exact Fin.ext (by omega))
    (fun i _ ↦
      have hi : i.val < P.knots m.succ - P.knots m.castSucc := i.isLt
      ⟨⟨P.knots m.castSucc + i.val, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
        Fin.ext (Nat.add_sub_cancel_left _ _)⟩)).trans (Finset.card_fin (intervalLen P m))

/-- Unique interval index `m : Fin P.M` containing time slot `n : Fin N`. -/
def slotInterval (P : IntervalPartition E) (n : Fin N) : Fin P.M :=
  let S := Finset.univ.filter (fun i : Fin (P.M + 1) ↦ P.knots i ≤ n.val)
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by
    rw [P.knots_zero]; exact Nat.zero_le _⟩⟩
  let i := S.max' hS
  have hi_le : P.knots i ≤ n.val := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  have hi_lt : i.val < P.M := by
    by_contra hge
    have hilast : i = Fin.last P.M := Fin.ext (by
      rw [Fin.val_last]
      omega)
    rw [hilast, P.knots_last] at hi_le
    omega
  ⟨i.val, hi_lt⟩

/-- Characterization `slotInterval P n = m ↔ n ∈ intervalSlots P m`. -/
theorem slotInterval_eq_iff (P : IntervalPartition E) (n : Fin N) (m : Fin P.M) :
    slotInterval P n = m ↔ P.knots m.castSucc ≤ n.val ∧ n.val < P.knots m.succ := by
  let S := Finset.univ.filter (fun i : Fin (P.M + 1) ↦ P.knots i ≤ n.val)
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by
    rw [P.knots_zero]; exact Nat.zero_le _⟩⟩
  let i := S.max' hS
  have hi_le : P.knots i ≤ n.val := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  have hi_lt : i.val < P.M := by
    by_contra hge
    have hilast : i = Fin.last P.M := Fin.ext (by
      rw [Fin.val_last]
      omega)
    rw [hilast, P.knots_last] at hi_le
    omega
  have hi_cast : (⟨i.val, hi_lt⟩ : Fin P.M).castSucc = i := Fin.ext rfl
  have hi_succ_not : (⟨i.val, hi_lt⟩ : Fin P.M).succ ∉ S := by
    intro hmem
    have hle := Finset.le_max' S _ hmem
    exact not_lt_of_ge hle ((⟨i.val, hi_lt⟩ : Fin P.M).castSucc_lt_succ)
  have hi_lt_succ : n.val < P.knots (⟨i.val, hi_lt⟩ : Fin P.M).succ := by
    by_contra hge
    exact hi_succ_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.not_lt.mp hge⟩)
  change (⟨i.val, hi_lt⟩ : Fin P.M) = m ↔ _
  constructor
  · rintro rfl
    exact ⟨by rw [hi_cast]; exact hi_le, hi_lt_succ⟩
  · rintro ⟨hm1, hm2⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (⟨i.val, hi_lt⟩ : Fin P.M).succ ≤ m.castSucc :=
        Fin.succ_le_castSucc_iff.mpr hlt
      have hknots := P.knots_strictMono.monotone hle
      omega
    · have hle : m.succ ≤ (⟨i.val, hi_lt⟩ : Fin P.M).castSucc :=
        Fin.succ_le_castSucc_iff.mpr hgt
      have hknots := P.knots_strictMono.monotone hle
      rw [hi_cast] at hknots
      omega

/-- Every time slot `n` belongs to `intervalSlots P (slotInterval P n)`. -/
theorem mem_intervalSlots_slotInterval (P : IntervalPartition E) (n : Fin N) :
    n ∈ intervalSlots P (slotInterval P n) :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ n, (slotInterval_eq_iff P n _).mp rfl⟩

/-- Interval-averaged transmit covariance matrix
`\widetilde{W}_m = (1 / I_m) ∑_{n ∈ ℐ_m} W_n`. -/
@[expose] noncomputable def intervalAvgCov (P : IntervalPartition E)
    (W : Fin N → Matrix (Fin L) (Fin L) ℂ) (m : Fin P.M) : Matrix (Fin L) (Fin L) ℂ :=
  (((intervalLen P m : ℕ) : ℝ)⁻¹) • ∑ n ∈ intervalSlots P m, W n

lemma intervalAvgCov_def (P : IntervalPartition E)
    (W : Fin N → Matrix (Fin L) (Fin L) ℂ) (m : Fin P.M) :
    intervalAvgCov P W m = (((intervalLen P m : ℕ) : ℝ)⁻¹) • ∑ n ∈ intervalSlots P m, W n :=
  rfl

/-- Constant-per-interval expansion `W_n = \widetilde{W}_{m(n)}` of interval covariance matrices. -/
@[expose] def expandIntervalCov (P : IntervalPartition E)
    (Wtilde : Fin P.M → Matrix (Fin L) (Fin L) ℂ) (n : Fin N) : Matrix (Fin L) (Fin L) ℂ :=
  Wtilde (slotInterval P n)

lemma expandIntervalCov_def (P : IntervalPartition E)
    (Wtilde : Fin P.M → Matrix (Fin L) (Fin L) ℂ) (n : Fin N) :
    expandIntervalCov P Wtilde n = Wtilde (slotInterval P n) :=
  rfl

/-- Primal feasibility predicate for the interval-compressed semidefinite program
(Eq. (14)). -/
@[expose] def IsPrimalIntervalCovFeasible (P : IntervalPartition E) (η : ℝ) (g : Fin L → ℂ)
    (E : Fin L → Fin N → ℝ) (q : ℝ) (Wtilde : Fin P.M → Matrix (Fin L) (Fin L) ℂ) : Prop :=
  (∀ m : Fin P.M, (Wtilde m).PosSemidef) ∧
    (∀ (l : Fin L) (m : Fin P.M),
      ∑ t ∈ Finset.Iic m, ((intervalLen P t : ℕ) : ℝ) *
        Complex.re (Matrix.trace (Wtilde t * bsSelectMat l)) ≤
          cumEnergy E l (P.knots m.succ)) ∧
    q / η ≤ Complex.re (Matrix.trace
      ((∑ m : Fin P.M, ((intervalLen P m : ℕ) : ℝ) • Wtilde m) * erChannelMat g))

lemma isPrimalIntervalCovFeasible_def (P : IntervalPartition E) (η : ℝ) (g : Fin L → ℂ)
    (E : Fin L → Fin N → ℝ) (q : ℝ) (Wtilde : Fin P.M → Matrix (Fin L) (Fin L) ℂ) :
    IsPrimalIntervalCovFeasible P η g E q Wtilde =
      ((∀ m : Fin P.M, (Wtilde m).PosSemidef) ∧
        (∀ (l : Fin L) (m : Fin P.M),
          ∑ t ∈ Finset.Iic m, ((intervalLen P t : ℕ) : ℝ) *
            Complex.re (Matrix.trace (Wtilde t * bsSelectMat l)) ≤
              cumEnergy E l (P.knots m.succ)) ∧
        q / η ≤ Complex.re (Matrix.trace
          ((∑ m : Fin P.M, ((intervalLen P m : ℕ) : ℝ) • Wtilde m) * erChannelMat g))) :=
  rfl

private lemma sum_intervalSlots_expand {α : Type*} [AddCommMonoid α] [Module ℝ α]
    (P : IntervalPartition E) (f : Fin P.M → α) (m : Fin P.M) :
    ∑ n ∈ intervalSlots P m, f (slotInterval P n) = ((intervalLen P m : ℕ) : ℝ) • f m := by
  have hcongr : ∑ n ∈ intervalSlots P m, f (slotInterval P n) =
      ∑ _n ∈ intervalSlots P m, f m := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [(slotInterval_eq_iff P n m).mpr (Finset.mem_filter.mp hn).2]
  rw [hcongr, Finset.sum_const, card_intervalSlots, ← Nat.cast_smul_eq_nsmul ℝ]

private lemma sum_biUnion_intervalSlots {α : Type*} [AddCommMonoid α]
    (P : IntervalPartition E) (S : Finset (Fin P.M)) (f : Fin N → α) :
    ∑ t ∈ S, ∑ n ∈ intervalSlots P t, f n =
      ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ slotInterval P n ∈ S), f n := by
  refine (Finset.sum_biUnion (s := S) (t := fun t ↦ intervalSlots P t) (f := f) ?_).symm.trans ?_
  · intro m₁ _ m₂ _ hne
    change Disjoint (intervalSlots P m₁) (intervalSlots P m₂)
    rw [Finset.disjoint_left]
    intro n hn₁ hn₂
    have h1 := (slotInterval_eq_iff P n m₁).mpr (Finset.mem_filter.mp hn₁).2
    have h2 := (slotInterval_eq_iff P n m₂).mpr (Finset.mem_filter.mp hn₂).2
    exact hne (h1.symm.trans h2)
  · congr 1
    ext n
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t, htS, hnt⟩
      have hsi : slotInterval P n = t :=
        (slotInterval_eq_iff P n t).mpr (Finset.mem_filter.mp hnt).2
      rwa [hsi]
    · intro hsi
      exact ⟨slotInterval P n, hsi, mem_intervalSlots_slotInterval P n⟩

private lemma sum_univ_eq_sum_intervalSlots {α : Type*} [AddCommMonoid α]
    (P : IntervalPartition E) (f : Fin N → α) :
    ∑ n : Fin N, f n = ∑ m : Fin P.M, ∑ n ∈ intervalSlots P m, f n := by
  rw [sum_biUnion_intervalSlots]
  congr 1
  ext n
  simp

private lemma sum_lt_knot_eq_sum_intervalSlots {α : Type*} [AddCommMonoid α]
    (P : IntervalPartition E) (f : Fin N → α) (m : Fin P.M) :
    ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < P.knots m.castSucc), f n =
      ∑ t ∈ Finset.Iio m, ∑ n ∈ intervalSlots P t, f n := by
  rw [sum_biUnion_intervalSlots]
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
  have hmem := (slotInterval_eq_iff P n (slotInterval P n)).mp rfl
  constructor
  · intro hn
    by_contra hge
    have hle : m.castSucc ≤ (slotInterval P n).castSucc :=
      Fin.castSucc_le_castSucc_iff.mpr (not_lt.mp hge)
    have hknots := P.knots_strictMono.monotone hle
    omega
  · intro hlt
    have hle : (slotInterval P n).succ ≤ m.castSucc := Fin.succ_le_castSucc_iff.mpr hlt
    exact lt_of_lt_of_le hmem.2 (P.knots_strictMono.monotone hle)

private lemma sum_le_knot_succ_eq_sum_intervalSlots {α : Type*} [AddCommMonoid α]
    (P : IntervalPartition E) (f : Fin N → α) (m : Fin P.M) :
    ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < P.knots m.succ), f n =
      ∑ t ∈ Finset.Iic m, ∑ n ∈ intervalSlots P t, f n := by
  rw [sum_biUnion_intervalSlots]
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
  have hmem := (slotInterval_eq_iff P n (slotInterval P n)).mp rfl
  constructor
  · intro hn
    by_contra hge
    have hle : m.succ ≤ (slotInterval P n).castSucc :=
      Fin.succ_le_castSucc_iff.mpr (not_le.mp hge)
    have hknots := P.knots_strictMono.monotone hle
    omega
  · intro hle
    have hle' : (slotInterval P n).succ ≤ m.succ := Fin.succ_le_succ_iff.mpr hle
    exact lt_of_lt_of_le hmem.2 (P.knots_strictMono.monotone hle')

/-- Equivalence between interval-compressed primal feasibility (Eq. (14)) and
slotwise primal feasibility of the expanded covariance sequence `expandIntervalCov P Wtilde`. -/
theorem isPrimalIntervalCovFeasible_iff_expand {P : IntervalPartition E} {η : ℝ}
    {g : Fin L → ℂ} {q : ℝ} {Wtilde : Fin P.M → Matrix (Fin L) (Fin L) ℂ} :
    IsPrimalIntervalCovFeasible P η g E q Wtilde ↔
      IsPrimalCovFeasible η g E q (expandIntervalCov P Wtilde) := by
  constructor
  · intro hint
    refine ⟨⟨fun n ↦ hint.1 (slotInterval P n), fun l n ↦ ?_⟩, ?_⟩
    · let m := slotInterval P n
      let a := P.knots m.castSucc
      let b := P.knots m.succ
      let k := n.val + 1
      have hmem : a ≤ n.val ∧ n.val < b := (slotInterval_eq_iff P n m).mp rfl
      have hak : a ≤ k := Nat.le_succ_of_le hmem.1
      have hkb : k ≤ b := Nat.succ_le_of_lt hmem.2
      have hba_pos : (0 : ℝ) < ((b - a : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (intervalLen_pos P m)
      have hIic_split : Finset.Iic n =
          Finset.univ.filter (fun t : Fin N ↦ t.val < a) ∪
            Finset.univ.filter (fun t : Fin N ↦ a ≤ t.val ∧ t.val < k) := by
        ext t
        simp only [Finset.mem_Iic, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          k]
        omega
      have hIic_disj : Disjoint (Finset.univ.filter (fun t : Fin N ↦ t.val < a))
          (Finset.univ.filter (fun t : Fin N ↦ a ≤ t.val ∧ t.val < k)) := by
        rw [Finset.disjoint_filter]
        intro t _ h1 h2
        omega
      let f : Fin P.M → ℝ := fun t ↦ Complex.re (Matrix.trace (Wtilde t * bsSelectMat l))
      let c' : Fin N → ℝ :=
        fun t ↦ Complex.re (Matrix.trace (expandIntervalCov P Wtilde t * bsSelectMat l))
      set Sprev := ∑ t ∈ Finset.Iio m, ((intervalLen P t : ℕ) : ℝ) * f t
      set Scurr := ∑ t ∈ Finset.Iic m, ((intervalLen P t : ℕ) : ℝ) * f t
      have hprefix : ∑ t ∈ Finset.univ.filter (fun t : Fin N ↦ t.val < a), c' t = Sprev := by
        rw [sum_lt_knot_eq_sum_intervalSlots P c' m]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        simpa [c', expandIntervalCov, f, smul_eq_mul] using sum_intervalSlots_expand P f t
      have hcard_mid :
          (Finset.univ.filter (fun t : Fin N ↦ a ≤ t.val ∧ t.val < k)).card = k - a := by
        have hbN : b ≤ N := knots_le_N P m.succ
        refine (Finset.card_bij
          (fun (t : Fin N) (ht : t ∈ Finset.univ.filter (fun t : Fin N ↦ a ≤ t.val ∧ t.val < k)) ↦
            (⟨t.val - a, by
              have h := (Finset.mem_filter.mp ht).2
              omega⟩ : Fin (k - a)))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun t₁ ht₁ t₂ ht₂ h ↦ by
            have h1 := (Finset.mem_filter.mp ht₁).2.1
            have h2 := (Finset.mem_filter.mp ht₂).2.1
            have hv : t₁.val - a = t₂.val - a := congrArg Fin.val h
            exact Fin.ext (by omega))
          (fun i _ ↦
            have hi : i.val < k - a := i.isLt
            ⟨⟨a + i.val, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
              Fin.ext (Nat.add_sub_cancel_left _ _)⟩)).trans (Finset.card_fin (k - a))
      have hmid : ∑ t ∈ Finset.univ.filter (fun t : Fin N ↦ a ≤ t.val ∧ t.val < k), c' t =
          ((k - a : ℕ) : ℝ) * f m := by
        have hcongr : ∑ t ∈ Finset.univ.filter (fun t : Fin N ↦ a ≤ t.val ∧ t.val < k), c' t =
            ∑ _t ∈ Finset.univ.filter (fun t : Fin N ↦ a ≤ t.val ∧ t.val < k), f m := by
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          have htm : a ≤ t.val ∧ t.val < b :=
            ⟨(Finset.mem_filter.mp ht).2.1, lt_of_lt_of_le (Finset.mem_filter.mp ht).2.2 hkb⟩
          have hsi : slotInterval P t = m := (slotInterval_eq_iff P t m).mpr htm
          simp [c', expandIntervalCov, f, hsi]
        rw [hcongr, Finset.sum_const, hcard_mid, nsmul_eq_mul]
      have hScurr_eq : Scurr = Sprev + ((b - a : ℕ) : ℝ) * f m := by
        dsimp [Scurr, Sprev]
        have hunion : Finset.Iic m = Finset.Iio m ∪ {m} := by
          ext t
          simp only [Finset.mem_Iic, Finset.mem_union, Finset.mem_Iio, Finset.mem_singleton]
          exact le_iff_lt_or_eq
        have hdisj : Disjoint (Finset.Iio m) {m} :=
          Finset.disjoint_singleton_right.mpr (by simp)
        rw [hunion, Finset.sum_union hdisj, Finset.sum_singleton]
        rfl
      have hSprev_le : Sprev ≤ cumEnergy E l a := by
        by_cases hm0 : m.val = 0
        · let m₀ : Fin P.M := ⟨0, P.hM⟩
          have hmz : m = m₀ := Fin.ext hm0
          have hknots0 : P.knots m₀.castSucc = 0 := P.knots_zero
          have ha0 : a = 0 := by
            dsimp [a]
            rw [hmz, hknots0]
          have hemp : Finset.Iio m₀ = ∅ := by
            ext t
            simp [Fin.lt_def, m₀]
          dsimp [Sprev]
          rw [hmz, hemp, ha0]
          simp
        · have hm_pos : 0 < m.val := Nat.pos_of_ne_zero hm0
          let m' : Fin P.M := ⟨m.val - 1, by omega⟩
          have hm'_succ : m'.succ = m.castSucc := Fin.ext (Nat.sub_add_cancel hm_pos)
          have hIio : Finset.Iio m = Finset.Iic m' := by
            ext t
            simp only [Finset.mem_Iio, Finset.mem_Iic, Fin.lt_def, Fin.le_iff_val_le_val, m']
            omega
          have hle := hint.2.1 l m'
          rw [hm'_succ] at hle
          dsimp [Sprev]
          rw [hIio]
          exact hle
      have hScurr_le : Scurr ≤ cumEnergy E l b := hint.2.1 l m
      have hsplit_ba : ((b - a : ℕ) : ℝ) = ((b - k : ℕ) : ℝ) + ((k - a : ℕ) : ℝ) := by
        exact_mod_cast (Nat.sub_add_sub_cancel hkb hak).symm
      have hLHS : ∑ t ∈ Finset.Iic n, c' t =
          (((b - k : ℕ) : ℝ) * Sprev + ((k - a : ℕ) : ℝ) * Scurr) / ((b - a : ℕ) : ℝ) := by
        rw [hIic_split, Finset.sum_union hIic_disj, hprefix, hmid]
        have hne : ((b - a : ℕ) : ℝ) ≠ 0 := ne_of_gt hba_pos
        field_simp [hne]
        have h2 : (Sprev + ((k - a : ℕ) : ℝ) * f m) * ((b - a : ℕ) : ℝ) =
            Sprev * ((b - k : ℕ) : ℝ) + ((k - a : ℕ) : ℝ) * Scurr := by
          rw [hScurr_eq, hsplit_ba]
          ring
        linarith
      rw [← cumEnergy_succ_eq_sum_Iic]
      change ∑ t ∈ Finset.Iic n, c' t ≤ cumEnergy E l k
      rw [hLHS, div_le_iff₀ hba_pos, mul_comm (cumEnergy E l k)]
      have hchord := P.chord_le_cumEnergy l m k hak hkb
      have hcomb_le : ((b - k : ℕ) : ℝ) * Sprev + ((k - a : ℕ) : ℝ) * Scurr ≤
          ((b - k : ℕ) : ℝ) * cumEnergy E l a + ((k - a : ℕ) : ℝ) * cumEnergy E l b := by
        gcongr
      exact le_trans hcomb_le hchord
    · have hsum : (∑ n : Fin N, expandIntervalCov P Wtilde n) =
          ∑ m : Fin P.M, ((intervalLen P m : ℕ) : ℝ) • Wtilde m := by
        rw [sum_univ_eq_sum_intervalSlots P (expandIntervalCov P Wtilde)]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        exact sum_intervalSlots_expand P Wtilde m
      rw [hsum]
      exact hint.2.2
  · intro hw
    refine ⟨fun m ↦ ?_, fun l m ↦ ?_, ?_⟩
    · have hpos := intervalLen_pos P m
      rw [← card_intervalSlots P m, Finset.card_pos] at hpos
      obtain ⟨n, hn⟩ := hpos
      have hsi : slotInterval P n = m := (slotInterval_eq_iff P n m).mpr (Finset.mem_filter.mp hn).2
      simpa [expandIntervalCov, hsi] using hw.1.1 n
    · have hstep : ∀ t : Fin P.M,
          ((intervalLen P t : ℕ) : ℝ) *
            Complex.re (Matrix.trace (Wtilde t * bsSelectMat l)) =
          ∑ n ∈ intervalSlots P t,
            Complex.re (Matrix.trace (expandIntervalCov P Wtilde n * bsSelectMat l)) := by
        intro t
        symm
        simpa [expandIntervalCov, smul_eq_mul] using
          sum_intervalSlots_expand P
            (fun r ↦ Complex.re (Matrix.trace (Wtilde r * bsSelectMat l))) t
      simp_rw [hstep]
      rw [← sum_le_knot_succ_eq_sum_intervalSlots]
      have hbN : P.knots m.succ ≤ N := knots_le_N P m.succ
      have hb_pos : 0 < P.knots m.succ :=
        lt_of_le_of_lt (Nat.zero_le _) (P.knots_strictMono m.succ_pos)
      let n₀ : Fin N := ⟨P.knots m.succ - 1, by omega⟩
      have hn₀ : n₀.val + 1 = P.knots m.succ := Nat.sub_add_cancel hb_pos
      have hfeas := hw.1.2 l n₀
      rw [← cumEnergy_succ_eq_sum_Iic, hn₀] at hfeas
      have hflt : Finset.univ.filter (fun n : Fin N ↦ n.val < P.knots m.succ) = Finset.Iic n₀ := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic, n₀]
        omega
      rw [hflt]
      exact hfeas
    · have hsum : (∑ m : Fin P.M, ((intervalLen P m : ℕ) : ℝ) • Wtilde m) =
          ∑ n : Fin N, expandIntervalCov P Wtilde n := by
        rw [sum_univ_eq_sum_intervalSlots P (expandIntervalCov P Wtilde)]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        symm
        exact sum_intervalSlots_expand P Wtilde m
      rw [hsum]
      exact hw.2

/-- Interval-averaged covariance matrices satisfy `IsPrimalIntervalCovFeasible` whenever `W`
satisfies `IsPrimalCovFeasible`. -/
theorem intervalAvgCov_isPrimalIntervalCovFeasible {P : IntervalPartition E} {η : ℝ}
    {g : Fin L → ℂ} {q : ℝ} {W : Fin N → Matrix (Fin L) (Fin L) ℂ}
    (hw : IsPrimalCovFeasible η g E q W) :
    IsPrimalIntervalCovFeasible P η g E q (intervalAvgCov P W) := by
  refine ⟨fun m ↦ ?_, fun l m ↦ ?_, ?_⟩
  · rw [intervalAvgCov]
    exact (Matrix.posSemidef_sum _ fun n _ ↦ hw.1.1 n).smul
      (inv_nonneg.mpr (Nat.cast_nonneg _))
  · have hstep : ∀ t : Fin P.M,
        ((intervalLen P t : ℕ) : ℝ) *
          Complex.re (Matrix.trace (intervalAvgCov P W t * bsSelectMat l)) =
        ∑ n ∈ intervalSlots P t, Complex.re (Matrix.trace (W n * bsSelectMat l)) := by
      intro t
      have hpos : ((intervalLen P t : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (ne_of_gt (intervalLen_pos P t))
      rw [intervalAvgCov, Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        ← mul_assoc, mul_inv_cancel₀ hpos, one_mul, Matrix.sum_mul, Matrix.trace_sum,
        Complex.re_sum]
    simp_rw [hstep]
    rw [← sum_le_knot_succ_eq_sum_intervalSlots]
    have hbN : P.knots m.succ ≤ N := knots_le_N P m.succ
    have hb_pos : 0 < P.knots m.succ :=
      lt_of_le_of_lt (Nat.zero_le _) (P.knots_strictMono m.succ_pos)
    let n₀ : Fin N := ⟨P.knots m.succ - 1, by omega⟩
    have hn₀ : n₀.val + 1 = P.knots m.succ := Nat.sub_add_cancel hb_pos
    have hfeas := hw.1.2 l n₀
    rw [← cumEnergy_succ_eq_sum_Iic, hn₀] at hfeas
    have hflt : Finset.univ.filter (fun n : Fin N ↦ n.val < P.knots m.succ) = Finset.Iic n₀ := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic, n₀]
      omega
    rw [hflt]
    exact hfeas
  · have hsum : (∑ m : Fin P.M, ((intervalLen P m : ℕ) : ℝ) • intervalAvgCov P W m) =
        ∑ n : Fin N, W n := by
      rw [sum_univ_eq_sum_intervalSlots P W]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hpos : ((intervalLen P m : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (ne_of_gt (intervalLen_pos P m))
      rw [intervalAvgCov, smul_smul, mul_inv_cancel₀ hpos, one_smul]
    rw [hsum]
    exact hw.2

/-- Lemma 3 (Section III-B): for any interval partition `P : IntervalPartition E`
and primal-feasible covariance sequence `W`, expanding the interval-averaged covariance matrices
`expandIntervalCov P (intervalAvgCov P W)` preserves primal feasibility, assigns constant BS
transmit power and constant ER harvested RF energy on every slot within each interval `ℐ_m`,
and achieves total covariance rate at least `∑ n, slotRate h σ (W n)`. -/
theorem equal_power_assignment_feasible_and_ge {h g : Fin L → ℂ} {σ η q : ℝ}
    (hσ : 0 < σ) (_hη : 0 < η) (P : IntervalPartition E)
    {W : Fin N → Matrix (Fin L) (Fin L) ℂ} (hw : IsPrimalCovFeasible η g E q W) :
    let W' := expandIntervalCov P (intervalAvgCov P W)
    IsPrimalCovFeasible η g E q W' ∧
      (∀ (m : Fin P.M) (n₁ n₂ : Fin N) (l : Fin L),
        n₁ ∈ intervalSlots P m → n₂ ∈ intervalSlots P m →
          Complex.re (Matrix.trace (W' n₁ * bsSelectMat l)) =
            Complex.re (Matrix.trace (W' n₂ * bsSelectMat l))) ∧
      (∀ (m : Fin P.M) (n₁ n₂ : Fin N),
        n₁ ∈ intervalSlots P m → n₂ ∈ intervalSlots P m →
          Complex.re (Matrix.trace (W' n₁ * erChannelMat g)) =
            Complex.re (Matrix.trace (W' n₂ * erChannelMat g))) ∧
      ∑ n : Fin N, slotRate h σ (W n) ≤ ∑ n : Fin N, slotRate h σ (W' n) := by
  intro W'
  refine ⟨isPrimalIntervalCovFeasible_iff_expand.mp
      (intervalAvgCov_isPrimalIntervalCovFeasible (P := P) hw), ?_, ?_, ?_⟩
  · intro m n₁ n₂ l hn₁ hn₂
    have h1 : slotInterval P n₁ = m := (slotInterval_eq_iff P n₁ m).mpr (Finset.mem_filter.mp hn₁).2
    have h2 : slotInterval P n₂ = m := (slotInterval_eq_iff P n₂ m).mpr (Finset.mem_filter.mp hn₂).2
    simp [W', expandIntervalCov, h1, h2]
  · intro m n₁ n₂ hn₁ hn₂
    have h1 : slotInterval P n₁ = m := (slotInterval_eq_iff P n₁ m).mpr (Finset.mem_filter.mp hn₁).2
    have h2 : slotInterval P n₂ = m := (slotInterval_eq_iff P n₂ m).mpr (Finset.mem_filter.mp hn₂).2
    simp [W', expandIntervalCov, h1, h2]
  · rw [sum_univ_eq_sum_intervalSlots P (fun n ↦ slotRate h σ (W n)),
      sum_univ_eq_sum_intervalSlots P (fun n ↦ slotRate h σ (W' n))]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    have hIm_pos : (0 : ℝ) < ((intervalLen P m : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (intervalLen_pos P m)
    have hIm_ne : ((intervalLen P m : ℕ) : ℝ) ≠ 0 := ne_of_gt hIm_pos
    have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
    have hrhs : ∑ n ∈ intervalSlots P m, slotRate h σ (W' n) =
        ((intervalLen P m : ℕ) : ℝ) * slotRate h σ (intervalAvgCov P W m) := by
      simpa [W', expandIntervalCov, smul_eq_mul] using
        sum_intervalSlots_expand P (fun r ↦ slotRate h σ (intervalAvgCov P W r)) m
    rw [hrhs]
    have hjensen := (StrictConcaveOn.concaveOn strictConcaveOn_log_Ioi).le_map_sum
      (t := intervalSlots P m)
      (w := fun _ ↦ ((intervalLen P m : ℕ) : ℝ)⁻¹)
      (p := fun n ↦ 1 + channelQuadForm h (W n) / σ ^ 2)
      (fun _ _ ↦ inv_nonneg.mpr (le_of_lt hIm_pos))
      (by
        rw [Finset.sum_const, card_intervalSlots, nsmul_eq_mul, mul_inv_cancel₀ hIm_ne])
      (fun n _ ↦ by
        change 0 < 1 + channelQuadForm h (W n) / σ ^ 2
        have := channelQuadForm_nonneg (hw.1.1 n) h
        positivity)
    have harg : (∑ n ∈ intervalSlots P m,
        ((intervalLen P m : ℕ) : ℝ)⁻¹ • (1 + channelQuadForm h (W n) / σ ^ 2)) =
        1 + channelQuadForm h (intervalAvgCov P W m) / σ ^ 2 := by
      simp only [smul_eq_mul, intervalAvgCov, channelQuadForm_smul]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, card_intervalSlots,
        nsmul_eq_mul, mul_one, mul_add, inv_mul_cancel₀ hIm_ne]
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul]
      have hqf_sum : channelQuadForm h (∑ n ∈ intervalSlots P m, W n) =
          ∑ n ∈ intervalSlots P m, channelQuadForm h (W n) := by
        induction intervalSlots P m using Finset.induction with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, channelQuadForm_add, ih, Finset.sum_insert ha]
      rw [hqf_sum]
      ring
    rw [harg] at hjensen
    have hscaled := mul_le_mul_of_nonneg_left hjensen (le_of_lt hIm_pos)
    rw [Finset.mul_sum] at hscaled
    have hlhs : (∑ n ∈ intervalSlots P m,
        ((intervalLen P m : ℕ) : ℝ) *
          (((intervalLen P m : ℕ) : ℝ)⁻¹ • Real.log (1 + channelQuadForm h (W n) / σ ^ 2))) =
        ∑ n ∈ intervalSlots P m, slotRate h σ (W n) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hIm_ne, one_mul, slotRate_def]
    rw [hlhs] at hscaled
    simpa [slotRate_def] using hscaled

end IntervalAssignment

end Papers.arxiv_1705_02968
