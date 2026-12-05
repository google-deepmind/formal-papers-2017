module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Tuzov, "Two-step General Linear
   Methods for Retarded Functional Differential Equations", arXiv:1704.04619,
   https://arxiv.org/abs/1704.04619. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Papers.arxiv_1704_04619.Defs

/-!
# Zero-Stability and Global Error Propagation for Two-Step Runge–Kutta Methods

Formalization of Definition 2.5, Lemma 2.6, and the global error recurrences
(Eqs. (19)–(22)) of Anton Tuzov, *Two-step General Linear Methods for Retarded
Functional Differential Equations* (`arXiv:1704.04619v1`), proved under standard Lean axioms.

## Main declarations

- `TSRKMethod.IsZeroStable`, `TSRKMethod.matM_zero_independent`: Definition 2.5 (power-boundedness
  of $M(0)$ in the $L^\infty$ operator norm) and step-size independence $M(h, 0) = M(0, 0)$ for
  $h \ge 0$.
- `TSRKMethod.matM_zero_pow`, `TSRKMethod.matM_zero_minimal_poly`, `TSRKMethod.isZeroStable_iff`:
  explicit closed-form entries of $M(0)^l$, minimal polynomial annihilation
  $(M(0) - I)(M(0) - (v_0 - 1)I)M(0) = 0$, and Lemma 2.6 ($M$ is zero-stable iff
  $0 \le \overline{u}_{s+1}(0) < 2$).
- `TSRKMethod.norm_stageRHS_sub_le`, `TSRKMethod.globalError_step_eq`,
  `TSRKMethod.globalError_step_zero_eq`, `TSRKMethod.globalError_step_extended_eq`,
  `TSRKMethod.norm_globalError_apply_le`, `TSRKMethod.globalError_zero_unrolled`,
  `TSRKMethod.norm_globalError_zero_le`: Lipschitz bound for $\Phi$, global error recurrence,
  pointwise norm estimate, and unrolled discrete error propagation at $\omega = 0$.

## Source correspondence

- `Two_step_RK_methods_for_RFDEs_Tuzov.tex` (`arXiv:1704.04619v1`), Section 2:
  - Definition 2.5 (Eq. (22)): `TSRKMethod.IsZeroStable`.
  - Lemma 2.6: `TSRKMethod.isZeroStable_iff`.
  - Global error recurrences (Eqs. (19)–(21)): `TSRKMethod.globalError_step_eq`,
    `TSRKMethod.norm_globalError_apply_le`, `TSRKMethod.globalError_zero_unrolled`.
-/

@[expose] public section

namespace Papers.arxiv_1704_04619

open Asymptotics Filter
open scoped Matrix.Norms.Operator NNReal

section Helpers

lemma linfty_opNorm_le_of_row_sum {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hrow : ∀ i : Fin m, ∑ j : Fin n, |A i j| ≤ B) :
    ‖A‖ ≤ B := by
  rw [Matrix.linfty_opNorm_def]
  have hsup : (Finset.univ.sup fun i : Fin m ↦ ∑ j : Fin n, ‖A i j‖₊) ≤ Real.toNNReal B := by
    refine Finset.sup_le fun i _ ↦ ?_
    rw [← NNReal.coe_le_coe, NNReal.coe_sum, Real.coe_toNNReal B hB]
    simpa [coe_nnNorm, Real.norm_eq_abs] using hrow i
  exact (NNReal.coe_le_coe.mpr hsup).trans_eq (Real.coe_toNNReal B hB)

private lemma norm_add3_le {E : Type*} [SeminormedAddCommGroup E] (a b c : E) :
    ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by
  linarith [norm_add_le (a + b) c, norm_add_le a b]

private lemma norm_add4_le {E : Type*} [SeminormedAddCommGroup E] (a b c d : E) :
    ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
  linarith [norm_add_le (a + b + c) d, norm_add3_le a b c]

lemma eventually_nhdsWithin_Ioi_zero_iff {P : ℝ → Prop} :
    (∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), P h) ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h < δ → P h := by
  rw [Metric.nhdsWithin_basis_ball.eventually_iff]
  simp only [Metric.mem_ball, Set.mem_inter_iff, Set.mem_Ioi, Real.dist_eq, sub_zero, and_imp]
  refine ⟨fun ⟨δ, hδ, H⟩ ↦ ⟨δ, hδ, fun h hh hlt ↦ H (by rwa [abs_of_pos hh]) hh⟩,
    fun ⟨δ, hδ, H⟩ ↦ ⟨δ, hδ, fun h habs hh ↦ H h hh (by rwa [abs_of_pos hh] at habs)⟩⟩

lemma sum_range_shift_le {m N : ℕ} (hmN : m ≤ N) (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) :
    (∑ l ∈ Finset.range m, if l < m then f (l + 1) else 0) ≤
      ∑ l ∈ Finset.Icc 1 N, f l := by
  calc
    (∑ l ∈ Finset.range m, if l < m then f (l + 1) else 0)
        ≤ ∑ l ∈ Finset.range m, f (l + 1) := by
          refine Finset.sum_le_sum fun l hl ↦ ?_
          rw [ite_eq_left_iff.mpr fun hnot ↦ absurd (Finset.mem_range.mp hl) hnot]
    _ = ∑ l ∈ Finset.Icc 1 m, f l := by
          refine Finset.sum_bij (fun l _ ↦ l + 1) ?_ ?_ ?_ ?_
          · intro l hl; rw [Finset.mem_range] at hl; rw [Finset.mem_Icc]; omega
          · intro l1 _ l2 _ h; omega
          · intro l hl; rw [Finset.mem_Icc] at hl
            exact ⟨l - 1, Finset.mem_range.mpr (by omega), by omega⟩
          · intro _ _; rfl
    _ ≤ ∑ l ∈ Finset.Icc 1 N, f l :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hmN)
            (fun _ _ _ ↦ hf _)

end Helpers

section ZeroStability

variable {s : ℕ}

/-- A TSRK method is zero-stable if $M(0)$ is power-bounded in the $L^\infty$ operator norm:
there exists $C > 0$ such that $\|M(0)^l\| \le C$ for all $l \ge 1$ (Definition 2.5). -/
def TSRKMethod.IsZeroStable (M : TSRKMethod s) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ l : ℕ, 1 ≤ l → ‖(M.matM 0 0) ^ l‖ ≤ C

/-- Definitional unfolding of `TSRKMethod.IsZeroStable`. -/
lemma TSRKMethod.isZeroStable_def (M : TSRKMethod s) :
    M.IsZeroStable ↔ ∃ C : ℝ, 0 < C ∧ ∀ l : ℕ, 1 ≤ l → ‖(M.matM 0 0) ^ l‖ ≤ C :=
  Iff.rfl

/-- For any valid TSRK method and $h \ge 0$, the propagation matrix at $\omega = 0$ is
independent of $h$: $M(h, 0) = M(0, 0)$. -/
lemma TSRKMethod.matM_zero_independent (M : TSRKMethod s) (hM : M.IsBasicValid) {h : ℝ}
    (hh : 0 ≤ h) : M.matM h 0 = M.matM 0 0 := by
  ext row col
  have hu : ∀ i : Fin (s + 1), M.uShiftedExt h i 0 = M.uShiftedExt 0 i 0 := by
    intro i
    have hci : 0 ≤ M.cExt i := M.cExt_nonneg hM i
    have hge1 : -M.cExt i * h ≤ 0 := by nlinarith
    have hge2 : -M.cExt i * 0 ≤ 0 := by simp
    rw [M.uShiftedExt_of_ge h i hge1, M.uShiftedExt_of_ge 0 i hge2]
    simp
  refine Fin.lastCases ?_ (fun i ↦ ?_) row
  · simp [matM_last]
  · simp [matM_castSucc, hu i]

/-- Geometric partial sum $\alpha_l = \sum_{k=0}^{l-1} (v_0 - 1)^k$ with $\alpha_0 = 0$ and
$\alpha_{l+1} = (v_0 - 1)\alpha_l + 1$. -/
def geomPartialSum (v0 : ℝ) : ℕ → ℝ
  | 0 => 0
  | l + 1 => (v0 - 1) * geomPartialSum v0 l + 1

@[simp, grind =] lemma geomPartialSum_zero (v0 : ℝ) : geomPartialSum v0 0 = 0 := rfl

@[simp, grind =] lemma geomPartialSum_succ (v0 : ℝ) (l : ℕ) :
    geomPartialSum v0 (l + 1) = (v0 - 1) * geomPartialSum v0 l + 1 := rfl

lemma geomPartialSum_one (v0 : ℝ) : geomPartialSum v0 1 = 1 := by
  simp [geomPartialSum]

lemma geomPartialSum_two (v0 : ℝ) : geomPartialSum v0 2 = v0 := by
  simp [geomPartialSum]

lemma geomPartialSum_succ_sub (v0 : ℝ) (l : ℕ) :
    geomPartialSum v0 (l + 1) - geomPartialSum v0 l = (v0 - 1) ^ l := by
  induction l with
  | zero => simp
  | succ l ih =>
    calc
      geomPartialSum v0 (l + 2) - geomPartialSum v0 (l + 1)
          = (v0 - 1) * (geomPartialSum v0 (l + 1) - geomPartialSum v0 l) := by
            simp only [geomPartialSum_succ]; ring
      _ = (v0 - 1) * (v0 - 1) ^ l := by rw [ih]
      _ = (v0 - 1) ^ (l + 1) := by ring

lemma two_sub_mul_geomPartialSum (v0 : ℝ) (l : ℕ) :
    (2 - v0) * geomPartialSum v0 l = 1 - (v0 - 1) ^ l := by
  induction l with
  | zero => simp
  | succ l ih =>
    calc
      (2 - v0) * geomPartialSum v0 (l + 1)
          = (v0 - 1) * ((2 - v0) * geomPartialSum v0 l) + (2 - v0) := by
            simp only [geomPartialSum_succ]; ring
      _ = (v0 - 1) * (1 - (v0 - 1) ^ l) + (2 - v0) := by rw [ih]
      _ = 1 - (v0 - 1) ^ (l + 1) := by ring

lemma geomPartialSum_of_eq_two (l : ℕ) : geomPartialSum 2 l = l := by
  induction l with
  | zero => simp
  | succ l ih =>
    simp only [geomPartialSum_succ, ih, Nat.cast_add, Nat.cast_one]
    ring

lemma abs_geomPartialSum_le {v0 : ℝ} (hv0 : 0 ≤ v0) (hv2 : v0 < 2) (l : ℕ) :
    |geomPartialSum v0 l| ≤ 2 / (2 - v0) := by
  have hden : 0 < 2 - v0 := by linarith
  have habs1 : |v0 - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hpow : |(v0 - 1) ^ l| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) habs1
  have hid : |(2 - v0) * geomPartialSum v0 l| ≤ 2 := by
    rw [two_sub_mul_geomPartialSum]
    calc
      |1 - (v0 - 1) ^ l| ≤ |(1 : ℝ)| + |(v0 - 1) ^ l| := abs_sub _ _
      _ ≤ 1 + 1 := by simp only [abs_one]; linarith
      _ = 2 := by norm_num
  rw [abs_mul, abs_of_pos hden] at hid
  exact (le_div_iff₀' hden).mpr hid

/-- Closed-form matrix with two nonzero columns $(s+1)$ and $(s+2)$ whose rows sum to $1$. -/
noncomputable def twoColUnitRowMatrix (a : Fin (s + 1) → ℝ) (b : ℝ) :
    Matrix (Fin (s + 2)) (Fin (s + 2)) ℝ :=
  fun row col ↦
    Fin.lastCases
      (if col = (Fin.last s).castSucc then b
       else if col = Fin.last (s + 1) then 1 - b
       else 0)
      (fun i ↦
        if col = (Fin.last s).castSucc then a i
        else if col = Fin.last (s + 1) then 1 - a i
        else 0)
      row

lemma twoColUnitRowMatrix_apply_last_left (a : Fin (s + 1) → ℝ) (b : ℝ) :
    twoColUnitRowMatrix a b (Fin.last (s + 1)) (Fin.last s).castSucc = b := by
  simp [twoColUnitRowMatrix]

lemma twoColUnitRowMatrix_apply_castSucc (a : Fin (s + 1) → ℝ) (b : ℝ) (i : Fin (s + 1))
    (col : Fin (s + 2)) :
    twoColUnitRowMatrix a b i.castSucc col =
      if col = (Fin.last s).castSucc then a i
      else if col = Fin.last (s + 1) then 1 - a i
      else 0 := by
  simp [twoColUnitRowMatrix]

lemma twoColUnitRowMatrix_apply_castSucc_self (a : Fin (s + 1) → ℝ) (b : ℝ) (i : Fin (s + 1)) :
    twoColUnitRowMatrix a b i.castSucc (Fin.last s).castSucc = a i := by
  simp [twoColUnitRowMatrix]

private lemma norm_matVecMul_twoColUnitRowMatrix_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (a : Fin (s + 1) → ℝ) (b : ℝ) {v : Fin (s + 2) → E}
    (hv : v (Fin.last (s + 1)) = 0) :
    ‖matVecMul (twoColUnitRowMatrix a b) v‖ ≤
      ‖twoColUnitRowMatrix a b‖ * ‖v (Fin.last s).castSucc‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  intro row
  have hrow : matVecMul (twoColUnitRowMatrix a b) v row =
      twoColUnitRowMatrix a b row (Fin.last s).castSucc • v (Fin.last s).castSucc := by
    rw [matVecMul_apply, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hzero : ∑ x : Fin s,
        twoColUnitRowMatrix a b row x.castSucc.castSucc • v x.castSucc.castSucc = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne1 : k.castSucc.castSucc ≠ (Fin.last s).castSucc := by
        intro h
        have := congrArg Fin.val h
        simp only [Fin.val_castSucc, Fin.val_last] at this
        omega
      have hne2 : k.castSucc.castSucc ≠ Fin.last (s + 1) :=
        Fin.castSucc_ne_last k.castSucc
      dsimp only [twoColUnitRowMatrix]
      refine Fin.lastCases ?_ (fun i ↦ ?_) row
      · simp [hne1, hne2]
      · simp [hne1, hne2]
    rw [hzero, hv, smul_zero, zero_add, add_zero]
  rw [hrow, norm_smul]
  exact mul_le_mul_of_nonneg_right
    (Matrix.norm_apply_le_linfty_opNorm (twoColUnitRowMatrix a b) row (Fin.last s).castSucc)
    (norm_nonneg _)

lemma norm_twoColUnitRowMatrix_le (a : Fin (s + 1) → ℝ) (b : ℝ) {Ba Bb : ℝ}
    (ha : ∀ i, |a i| ≤ Ba) (hb : |b| ≤ Bb) (_hBa : 0 ≤ Ba) (hBb : 0 ≤ Bb) :
    ‖twoColUnitRowMatrix a b‖ ≤ max (1 + 2 * Bb) (1 + 2 * Ba) := by
  refine linfty_opNorm_le_of_row_sum _ (by positivity) fun row ↦ ?_
  dsimp only [twoColUnitRowMatrix]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have hneq : (Fin.last (s + 1) : Fin (s + 2)) ≠ (Fin.last s).castSucc :=
    (Fin.castSucc_ne_last (Fin.last s)).symm
  refine Fin.lastCases ?_ (fun i ↦ ?_) row
  · simp only [Fin.lastCases_last, Fin.castSucc_inj, Fin.castSucc_ne_last, hneq, ↓reduceIte,
      abs_zero, Finset.sum_const_zero, zero_add]
    have h1b : |1 - b| ≤ 1 + Bb :=
      (abs_sub _ _).trans (by simp only [abs_one]; linarith)
    exact (add_le_add hb h1b).trans (by linarith [le_max_left (1 + 2 * Bb) (1 + 2 * Ba)])
  · simp only [Fin.lastCases_castSucc, Fin.castSucc_inj, Fin.castSucc_ne_last, hneq, ↓reduceIte,
      abs_zero, Finset.sum_const_zero, zero_add]
    have h1a : |1 - a i| ≤ 1 + Ba :=
      (abs_sub _ _).trans (by simp only [abs_one]; linarith [ha i])
    exact (add_le_add (ha i) h1a).trans (by linarith [le_max_right (1 + 2 * Bb) (1 + 2 * Ba)])

/-- Exact closed-form entries of $(M(0))^l$ for all $l \ge 1$. -/
theorem TSRKMethod.matM_zero_pow (M : TSRKMethod s) {l : ℕ} (hl : 1 ≤ l) :
    (M.matM 0 0) ^ l =
      twoColUnitRowMatrix
        (fun i ↦
          (1 - M.uShiftedExt 0 i 0) * geomPartialSum (M.uShiftedExt 0 (Fin.last s) 0) (l - 1) +
            M.uShiftedExt 0 i 0 * geomPartialSum (M.uShiftedExt 0 (Fin.last s) 0) l)
        (geomPartialSum (M.uShiftedExt 0 (Fin.last s) 0) l) := by
  set v0 := M.uShiftedExt 0 (Fin.last s) 0
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  induction m with
  | zero =>
    rw [pow_one]
    ext row col
    have hsub0 : Nat.succ 0 - 1 = 0 := rfl
    dsimp only [twoColUnitRowMatrix]
    refine Fin.lastCases ?_ (fun i ↦ ?_) row
    · simp only [Fin.lastCases_last, geomPartialSum_one, sub_self, TSRKMethod.matM_last]
      split_ifs <;> rfl
    · simp only [Fin.lastCases_castSucc, hsub0, geomPartialSum_zero, geomPartialSum_one,
        mul_zero, mul_one, zero_add, TSRKMethod.matM_castSucc]
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := by omega
    rw [pow_succ, ih hm1]
    ext row col
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hneq : (Fin.last (s + 1) : Fin (s + 2)) ≠ (Fin.last s).castSucc :=
      (Fin.castSucc_ne_last (Fin.last s)).symm
    have hmatLast : M.matM 0 0 (Fin.last (s + 1)) col =
        if col = (Fin.last s).castSucc then 1 else 0 := M.matM_last 0 0 col
    have hmatLastS : M.matM 0 0 (Fin.last s).castSucc col =
        if col = (Fin.last s).castSucc then v0
        else if col = Fin.last (s + 1) then 1 - v0
        else 0 := M.matM_castSucc 0 0 (Fin.last s) col
    dsimp only [twoColUnitRowMatrix]
    refine Fin.lastCases ?_ (fun i ↦ ?_) row
    · simp only [Fin.lastCases_last, Fin.castSucc_inj, Fin.castSucc_ne_last, hneq, ↓reduceIte,
        zero_mul, Finset.sum_const_zero, zero_add, hmatLastS, hmatLast, Nat.succ_sub_one]
      split_ifs <;> simp only [geomPartialSum_succ] <;> ring
    · simp only [Fin.lastCases_castSucc, Fin.castSucc_inj, Fin.castSucc_ne_last, hneq, ↓reduceIte,
        zero_mul, Finset.sum_const_zero, zero_add, hmatLastS, hmatLast, Nat.succ_sub_one]
      split_ifs <;> simp only [geomPartialSum_succ] <;> ring

/-- For any $k \ge 1$ and vector $v \in E^{s+2}$ with $v_{s+2} = 0$, the product $M(0)^k v$ depends
only on the $(s+1)$-st entry $v_{s+1}$: $\|M(0)^k v\| \le \|M(0)^k\| \|v_{s+1}\|$. -/
lemma TSRKMethod.norm_matVecMul_matM_zero_pow_le (M : TSRKMethod s) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ} (hk : 1 ≤ k) {v : Fin (s + 2) → E}
    (hv : v (Fin.last (s + 1)) = 0) :
    ‖matVecMul ((M.matM 0 0) ^ k) v‖ ≤ ‖(M.matM 0 0) ^ k‖ * ‖v (Fin.last s).castSucc‖ := by
  rw [M.matM_zero_pow hk]
  exact norm_matVecMul_twoColUnitRowMatrix_le _ _ hv

/-- Minimal polynomial annihilation identity $(M(0) - I)(M(0) - (v_0 - 1)I)M(0) = 0$ for
$v_0 = \overline{u}_{s+1}(0)$. -/
theorem TSRKMethod.matM_zero_minimal_poly (M : TSRKMethod s) :
    let v0 := M.uShiftedExt 0 (Fin.last s) 0
    let A := M.matM 0 0
    (A - 1) * (A - (v0 - 1) • 1) * A = 0 := by
  intro v0 A
  have hid : (A - 1) * (A - (v0 - 1) • 1) * A =
      A ^ 3 - v0 • A ^ 2 + (v0 - 1) • A := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
      pow_succ, pow_zero]
    module
  rw [hid]
  have h1 : A ^ 1 = _ := M.matM_zero_pow (by omega : 1 ≤ 1)
  have h2 : A ^ 2 = _ := M.matM_zero_pow (by omega : 1 ≤ 2)
  have h3 : A ^ 3 = _ := M.matM_zero_pow (by omega : 1 ≤ 3)
  rw [pow_one] at h1
  ext row col
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
  rw [h3, h2, h1]
  simp only [twoColUnitRowMatrix, Nat.reduceSub, Nat.sub_self]
  refine Fin.lastCases ?_ (fun i ↦ ?_) row
  · simp only [Fin.lastCases_last, geomPartialSum]
    split_ifs <;> ring
  · refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [Fin.lastCases_castSucc, geomPartialSum]
      split_ifs <;> ring
    · simp only [Fin.lastCases_castSucc, geomPartialSum]
      split_ifs <;> ring

/-- Lemma 2.6: The TSRK method is zero-stable if and only if
$0 \le \overline{u}_{s+1}(0) < 2$. -/
theorem TSRKMethod.isZeroStable_iff (M : TSRKMethod s) :
    M.IsZeroStable ↔
      0 ≤ M.uShiftedExt 0 (Fin.last s) 0 ∧ M.uShiftedExt 0 (Fin.last s) 0 < 2 := by
  set v0 := M.uShiftedExt 0 (Fin.last s) 0
  constructor
  · rintro ⟨C, hC, hbound⟩
    have hα_succ : ∀ m : ℕ, |geomPartialSum v0 (m + 1)| ≤ C := by
      intro m
      have hm : 1 ≤ m + 1 := by omega
      have hentry := Matrix.norm_apply_le_linfty_opNorm ((M.matM 0 0) ^ (m + 1))
        (Fin.last (s + 1)) (Fin.last s).castSucc
      have hpow_eq := congr_fun (congr_fun (M.matM_zero_pow hm) (Fin.last (s + 1)))
        (Fin.last s).castSucc
      rw [hpow_eq, twoColUnitRowMatrix_apply_last_left, Real.norm_eq_abs] at hentry
      exact hentry.trans (hbound (m + 1) hm)
    have hpow_bound : ∀ m : ℕ, |v0 - 1| ^ m ≤ 2 * C := by
      intro m
      rw [← abs_pow, ← geomPartialSum_succ_sub]
      cases m with
      | zero =>
        have h1C : (1 : ℝ) ≤ C := by simpa [geomPartialSum] using hα_succ 0
        simp only [geomPartialSum_succ, geomPartialSum_zero, mul_zero, zero_add, sub_zero, abs_one]
        linarith
      | succ k =>
        calc
          |geomPartialSum v0 (k + 2) - geomPartialSum v0 (k + 1)|
              ≤ |geomPartialSum v0 (k + 2)| + |geomPartialSum v0 (k + 1)| := abs_sub _ _
          _ ≤ C + C := add_le_add (hα_succ (k + 1)) (hα_succ k)
          _ = 2 * C := by ring
    have habs_le_one : |v0 - 1| ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have htend := Filter.tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hgt) (2 * C + 1)
      obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp htend
      linarith [hm m le_rfl, hpow_bound m]
    obtain ⟨hv0_lo, hv0_hi⟩ := abs_le.mp habs_le_one
    have hv0_ne_two : v0 ≠ 2 := by
      intro heq
      obtain ⟨m, hm⟩ := exists_nat_gt C
      have hαm := hα_succ m
      rw [heq, geomPartialSum_of_eq_two, abs_of_nonneg (Nat.cast_nonneg _), Nat.cast_add,
        Nat.cast_one] at hαm
      linarith
    exact ⟨by linarith, lt_of_le_of_ne (by linarith) hv0_ne_two⟩
  · rintro ⟨hv0_lo, hv0_hi⟩
    let Bα : ℝ := 2 / (2 - v0)
    have hBα_pos : 0 < Bα := div_pos zero_lt_two (by linarith)
    let Umax : ℝ := 1 + ∑ i : Fin (s + 1), |M.uShiftedExt 0 i 0|
    have hUmax_pos : 0 < Umax := by
      dsimp only [Umax]
      linarith [Finset.sum_nonneg (s := Finset.univ)
        (f := fun i : Fin (s + 1) ↦ |M.uShiftedExt 0 i 0|) (fun _ _ ↦ abs_nonneg _)]
    let Ba : ℝ := (1 + 2 * Umax) * Bα
    refine ⟨max (1 + 2 * Bα) (1 + 2 * Ba), by positivity, fun l hl ↦ ?_⟩
    rw [M.matM_zero_pow hl]
    refine norm_twoColUnitRowMatrix_le _ _ (fun i ↦ ?_)
      (abs_geomPartialSum_le hv0_lo hv0_hi l) (by positivity) hBα_pos.le
    set ui := M.uShiftedExt 0 i 0
    have hui : |ui| ≤ Umax := by
      dsimp only [Umax]
      have hle : |ui| ≤ ∑ j : Fin (s + 1), |M.uShiftedExt 0 j 0| :=
        Finset.single_le_sum (f := fun j : Fin (s + 1) ↦ |M.uShiftedExt 0 j 0|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
      linarith
    have h1ui : |1 - ui| ≤ 1 + Umax :=
      (abs_sub _ _).trans (by simp only [abs_one]; linarith)
    have hα1 : |geomPartialSum v0 l| ≤ Bα := abs_geomPartialSum_le hv0_lo hv0_hi l
    have hα0 : |geomPartialSum v0 (l - 1)| ≤ Bα := abs_geomPartialSum_le hv0_lo hv0_hi (l - 1)
    dsimp only [Ba]
    calc
      |(1 - ui) * geomPartialSum v0 (l - 1) + ui * geomPartialSum v0 l|
          ≤ |(1 - ui) * geomPartialSum v0 (l - 1)| + |ui * geomPartialSum v0 l| := abs_add_le _ _
      _ = |1 - ui| * |geomPartialSum v0 (l - 1)| + |ui| * |geomPartialSum v0 l| := by
            rw [abs_mul, abs_mul]
      _ ≤ (1 + Umax) * Bα + Umax * Bα :=
            add_le_add (mul_le_mul h1ui hα0 (abs_nonneg _) (by positivity))
              (mul_le_mul hui hα1 (abs_nonneg _) (by positivity))
      _ = (1 + 2 * Umax) * Bα := by ring

end ZeroStability

section GlobalErrorRecurrence

variable {s : ℕ}

/-- Matrix-vector multiplication bound $\|A z\| \le \|A\|_{\mathrm{op},\infty} \|z\|$ in the
supremum norm on `Fin n → E`. -/
lemma norm_matVecMul_le {m n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Matrix (Fin m) (Fin n) ℝ) (z : Fin n → E) :
    ‖matVecMul A z‖ ≤ ‖A‖ * ‖z‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg A) (norm_nonneg z))]
  intro i
  rw [matVecMul_apply]
  calc
    ‖∑ j : Fin n, A i j • z j‖ ≤ ∑ j : Fin n, ‖A i j • z j‖ := norm_sum_le _ _
    _ = ∑ j : Fin n, ‖A i j‖ * ‖z j‖ := Finset.sum_congr rfl fun j _ ↦ norm_smul _ _
    _ ≤ ∑ j : Fin n, ‖A i j‖ * ‖z‖ :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (norm_le_pi_norm z j) (norm_nonneg _)
    _ = (∑ j : Fin n, ‖A i j‖) * ‖z‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ ‖A‖ * ‖z‖ := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg z)
      have hcoe : (∑ j : Fin n, ‖A i j‖) = ((∑ j : Fin n, ‖A i j‖₊ : ℝ≥0) : ℝ) := by
        simp [coe_nnNorm]
      rw [hcoe, Matrix.linfty_opNorm_def, NNReal.coe_le_coe]
      exact Finset.le_sup (f := fun k : Fin m ↦ ∑ j : Fin n, ‖A k j‖₊) (Finset.mem_univ i)

lemma matVecMul_one {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E] (z : Fin n → E) :
    matVecMul (1 : Matrix (Fin n) (Fin n) ℝ) z = z := by
  ext i
  simp [matVecMul_apply, Matrix.one_apply]

lemma matVecMul_mul {l m n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : Matrix (Fin l) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ) (z : Fin n → E) :
    matVecMul (A * B) z = matVecMul A (matVecMul B z) := by
  ext i
  simp only [matVecMul_apply, Matrix.mul_apply, Finset.smul_sum, Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]

lemma matVecMul_add {m n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : Matrix (Fin m) (Fin n) ℝ) (u w : Fin n → E) :
    matVecMul A (u + w) = matVecMul A u + matVecMul A w := by
  ext i
  simp [matVecMul_apply, smul_add, Finset.sum_add_distrib]

lemma matVecMul_smul {m n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : Matrix (Fin m) (Fin n) ℝ) (c : ℝ) (z : Fin n → E) :
    matVecMul A (c • z) = c • matVecMul A z := by
  ext i
  simp only [matVecMul_apply, Pi.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ smul_comm _ _ _

private lemma matVecMul_sub {m k : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : Matrix (Fin m) (Fin k) ℝ) (u w : Fin k → E) :
    matVecMul A (u - w) = matVecMul A u - matVecMul A w := by
  ext j
  simp [matVecMul_apply, smul_sub, Finset.sum_sub_distrib]

/-- Lipschitz bound for the stage right-hand side vector $\Phi$:
$\|\Phi(t, Z, h) - \Phi(t, z, h)\| \le L \vvvert Z - z \vvvert$. -/
theorem TSRKMethod.norm_stageRHS_sub_le (M : TSRKMethod s) {r : ℝ} {E : Type*}
    [NormedAddCommGroup E] {f : ℝ → HistorySpace r E → E} {L : ℝ}
    (hf : IsRFDELipschitz f L) (t h : ℝ) (Z z : StageHistorySpace s r E) :
    ‖M.stageRHS f t h (stageComponent Z) - M.stageRHS f t h (stageComponent z)‖ ≤
      L * ‖Z - z‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hf.1 (norm_nonneg _))]
  intro idx
  refine Fin.lastCases ?_ (fun j ↦ ?_) idx
  · simp [mul_nonneg hf.1 (norm_nonneg _)]
  · refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · simp [mul_nonneg hf.1 (norm_nonneg _)]
    · simp only [Pi.sub_apply, stageRHS_castSucc_castSucc]
      refine (hf.2 _ _ _).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hf.1
      refine norm_historySpace_le _ (norm_nonneg _) fun θ ↦ ?_
      simpa using norm_apply_le_stageHistorySpace (Z - z) θ k.castSucc.castSucc

/-- Uniform $L^\infty$ operator norm bound on $M(h, \omega)$ for $h > 0$ and $\omega \le 0$. -/
lemma TSRKMethod.exists_norm_matM_le (M : TSRKMethod s) :
    ∃ CM : ℝ, 1 ≤ CM ∧ ∀ {h ω : ℝ}, 0 < h → ω ≤ 0 → ‖M.matM h ω‖ ≤ CM := by
  have hcomp : IsCompact (Set.Icc (-M.maxAbsNode) M.maxAbsNode) := isCompact_Icc
  have hbound : ∀ i : Fin (s + 1), ∃ Bi : ℝ, 0 ≤ Bi ∧
      ∀ x ∈ Set.Icc (-M.maxAbsNode) M.maxAbsNode, ‖(M.uExt i).eval x‖ ≤ Bi := by
    intro i
    obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn (M.uExt i).continuous.continuousOn
    exact ⟨max B 0, le_max_right _ _, fun x hx ↦ (hB x hx).trans (le_max_left _ _)⟩
  choose B hB0 hB using hbound
  let Bmax : ℝ := 1 + ∑ i : Fin (s + 1), B i
  have hBmax1 : 1 ≤ Bmax := by
    dsimp only [Bmax]
    linarith [Finset.sum_nonneg (s := Finset.univ) (f := B) (fun i _ ↦ hB0 i)]
  refine ⟨2 * (1 + Bmax), by linarith, fun {h ω} hh hω0 ↦ ?_⟩
  refine linfty_opNorm_le_of_row_sum _ (by positivity) fun row ↦ ?_
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have hneq : (Fin.last (s + 1) : Fin (s + 2)) ≠ (Fin.last s).castSucc :=
    (Fin.castSucc_ne_last (Fin.last s)).symm
  refine Fin.lastCases ?_ (fun i ↦ ?_) row
  · simp only [matM_last, Fin.castSucc_inj, Fin.castSucc_ne_last, hneq, ↓reduceIte,
      abs_zero, Finset.sum_const_zero, zero_add, abs_one]
    linarith
  · simp only [matM_castSucc, Fin.castSucc_inj, Fin.castSucc_ne_last, hneq, ↓reduceIte,
      abs_zero, Finset.sum_const_zero, zero_add]
    have hu : |M.uShiftedExt h i ω| ≤ Bmax := by
      by_cases hge : -M.cExt i * h ≤ ω
      · rw [M.uShiftedExt_of_ge h i hge]
        have harg : ω / h + M.cExt i ∈ Set.Icc (-M.maxAbsNode) M.maxAbsNode := by
          have h1 : -M.cExt i ≤ ω / h := (le_div_iff₀ hh).mpr (by linarith)
          have h2 : ω / h ≤ 0 := (div_le_iff₀ hh).mpr (by linarith)
          have hci := abs_le.mp (M.abs_cExt_le_maxAbsNode i)
          exact ⟨by linarith, by linarith⟩
        calc
          |(M.uExt i).eval (ω / h + M.cExt i)| ≤ B i := by
            simpa [Real.norm_eq_abs] using hB i _ harg
          _ ≤ ∑ j : Fin (s + 1), B j :=
            Finset.single_le_sum (fun j _ ↦ hB0 j) (Finset.mem_univ i)
          _ ≤ Bmax := by dsimp only [Bmax]; linarith
      · push Not at hge
        rw [M.uShiftedExt_of_lt h i hge, abs_one]
        exact hBmax1
    have h1u : |1 - M.uShiftedExt h i ω| ≤ 1 + Bmax :=
      (abs_sub _ _).trans (by simp only [abs_one]; linarith)
    linarith

lemma exists_norm_stageCoeffMatrix_le (M : TSRKMethod s)
    (P : Fin (s + 1) → Fin s → Polynomial ℝ) (Bnode : ℝ)
    (hBnode : 1 ≤ Bnode) (hc : ∀ i : Fin (s + 1), |M.cExt i| ≤ Bnode) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h ω : ℝ}, 0 < h → ω ≤ 0 →
      ‖Matrix.of (fun row col ↦ Fin.lastCases (0 : ℝ) (fun i ↦ Fin.lastCases 0
        (fun j ↦ Fin.lastCases 0 (fun k ↦
          if -M.cExt i * h ≤ ω then (P i k).eval (ω / h + M.cExt i) else 0) j) col) row :
        Matrix (Fin (s + 2)) (Fin (s + 2)) ℝ)‖ ≤ C := by
  have hcomp : IsCompact (Set.Icc (-Bnode) Bnode) := isCompact_Icc
  have hbound : ∀ (i : Fin (s + 1)) (k : Fin s), ∃ Bik : ℝ, 0 ≤ Bik ∧
      ∀ x ∈ Set.Icc (-Bnode) Bnode, ‖(P i k).eval x‖ ≤ Bik := by
    intro i k
    obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn (P i k).continuous.continuousOn
    exact ⟨max B 0, le_max_right _ _, fun x hx ↦ (hB x hx).trans (le_max_left _ _)⟩
  choose B hB0 hB using hbound
  refine ⟨∑ i : Fin (s + 1), ∑ k : Fin s, B i k,
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦ hB0 i k, fun {h ω} hh hω0 ↦ ?_⟩
  refine linfty_opNorm_le_of_row_sum _
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦ hB0 i k) fun row ↦ ?_
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun i ↦ ?_) row
  · simp only [Matrix.of_apply, Fin.lastCases_last, abs_zero, Finset.sum_const_zero, add_zero]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦ hB0 i k
  · simp only [Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last, abs_zero, add_zero]
    calc
      ∑ k : Fin s, |if -M.cExt i * h ≤ ω then (P i k).eval (ω / h + M.cExt i) else 0|
          ≤ ∑ k : Fin s, B i k := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        split_ifs with hge
        · have harg : ω / h + M.cExt i ∈ Set.Icc (-Bnode) Bnode := by
            have h1 : -M.cExt i ≤ ω / h := (le_div_iff₀ hh).mpr (by linarith)
            have h2 : ω / h ≤ 0 := (div_le_iff₀ hh).mpr (by linarith)
            have hci := abs_le.mp (hc i)
            exact ⟨by linarith, by linarith⟩
          simpa [Real.norm_eq_abs] using hB i k _ harg
        · simp [hB0 i k]
      _ ≤ ∑ j : Fin (s + 1), ∑ k : Fin s, B j k :=
        Finset.single_le_sum (fun j _ ↦ Finset.sum_nonneg fun k _ ↦ hB0 j k) (Finset.mem_univ i)

/-- Uniform $L^\infty$ operator norm bound on $\widetilde{\mathcal{A}}(h, \omega)$ for $h > 0$
and $\omega \le 0$. -/
lemma TSRKMethod.exists_norm_matATilde_le (M : TSRKMethod s) :
    ∃ CAT : ℝ, 0 ≤ CAT ∧ ∀ {h ω : ℝ}, 0 < h → ω ≤ 0 → ‖M.matATilde h ω‖ ≤ CAT := by
  obtain ⟨CAT, hCAT0, hCAT⟩ := exists_norm_stageCoeffMatrix_le M M.aTildeExt M.maxAbsNode
    M.one_le_maxAbsNode M.abs_cExt_le_maxAbsNode
  exact ⟨CAT, hCAT0, fun {h ω} hh hω ↦ hCAT hh hω⟩

/-- Uniform $L^\infty$ operator norm bound on $\mathcal{A}(h, \omega)$ for $h > 0$
and $\omega \le 0$. -/
lemma TSRKMethod.exists_norm_matA_le (M : TSRKMethod s) :
    ∃ CA : ℝ, 0 ≤ CA ∧ ∀ {h ω : ℝ}, 0 < h → ω ≤ 0 → ‖M.matA h ω‖ ≤ CA := by
  obtain ⟨CA, hCA0, hCA⟩ := exists_norm_stageCoeffMatrix_le M M.aExt M.maxAbsNode
    M.one_le_maxAbsNode M.abs_cExt_le_maxAbsNode
  exact ⟨CA, hCA0, fun {h ω} hh hω ↦ hCA hh hω⟩

/-- Global error step equation on $\omega \in [-c_i h, 0]$ for $i = 1, \dots, s+1$ (and on all
of $[-r, 0]$ for component $s+2$). -/
theorem TSRKMethod.globalError_step_eq (M : TSRKMethod s) (hM : M.IsBasicValid) {r : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → HistorySpace r E → E}
    {y : ℝ → E} {t0 h : ℝ} (hh : 0 < h) (n : ℕ)
    {hyPrev : ContinuousOn y (Set.Icc (t0 - r - h) (t0 + ((n : ℝ) + M.maxAbsNode) * h))}
    {hyCurr : ContinuousOn y
      (Set.Icc (t0 - r - h) (t0 + (((n + 1 : ℕ) : ℝ) + M.maxAbsNode) * h))}
    {zPrev zCurr : StageHistorySpace s r E}
    (hStep : M.IsTSRKStepMatrix hM f (t0 + (n : ℝ) * h) h hh.le zPrev zCurr)
    (ω : Set.Icc (-r) 0) :
    let ZPrev := exactStageSeq M hM y t0 h hh.le n hyPrev
    let ZCurr := exactStageSeq M hM y t0 h hh.le (n + 1) hyCurr
    let qPrev := globalError ZPrev zPrev
    let qCurr := globalError ZCurr zCurr
    let dCurr := localDefect M hM f y t0 h hh.le n hyPrev hyCurr
    let dPhiPrev := M.stageRHS f (t0 + (n : ℝ) * h) h (stageComponent ZPrev) -
      M.stageRHS f (t0 + (n : ℝ) * h) h (stageComponent zPrev)
    let dPhiCurr := M.stageRHS f (t0 + (n : ℝ) * h + h) h (stageComponent ZCurr) -
      M.stageRHS f (t0 + (n : ℝ) * h + h) h (stageComponent zCurr)
    let h0r : (0 : ℝ) ∈ Set.Icc (-r) 0 := ⟨by linarith [ω.2.1, ω.2.2], le_rfl⟩
    let rhs := matVecMul (M.matM h ω.1) (qPrev ⟨0, h0r⟩) +
      h • matVecMul (M.matATilde h ω.1) dPhiPrev +
      h • matVecMul (M.matA h ω.1) dPhiCurr +
      h • dCurr ω
    (∀ (i : Fin (s + 1)), -M.cExt i * h ≤ ω.1 → qCurr ω i.castSucc = rhs i.castSucc) ∧
      qCurr ω (Fin.last (s + 1)) = rhs (Fin.last (s + 1)) := by
  intro ZPrev ZCurr qPrev qCurr dCurr dPhiPrev dPhiCurr h0r rhs
  constructor
  · intro i hω
    have hd : dCurr ω i.castSucc =
        h⁻¹ • (ZCurr ω i.castSucc -
          (matVecMul (M.matM h ω.1) (ZPrev ⟨0, h0r⟩) +
            h • matVecMul (M.matATilde h ω.1)
              (M.stageRHS f (t0 + (n : ℝ) * h) h (stageComponent ZPrev)) +
            h • matVecMul (M.matA h ω.1)
              (M.stageRHS f (t0 + (n : ℝ) * h + h) h (stageComponent ZCurr))) i.castSucc) := by
      dsimp only [dCurr]
      rw [localDefect_apply]
      exact localDefectFun_apply_castSucc_of_ge M f (t0 + (n : ℝ) * h) h hh.ne' ZPrev ZCurr ω i hω
    have hhd : h • dCurr ω i.castSucc =
        ZCurr ω i.castSucc -
          (matVecMul (M.matM h ω.1) (ZPrev ⟨0, h0r⟩) +
            h • matVecMul (M.matATilde h ω.1)
              (M.stageRHS f (t0 + (n : ℝ) * h) h (stageComponent ZPrev)) +
            h • matVecMul (M.matA h ω.1)
              (M.stageRHS f (t0 + (n : ℝ) * h + h) h (stageComponent ZCurr))) i.castSucc := by
      rw [hd, smul_smul, mul_inv_cancel₀ hh.ne', one_smul]
    have hz := hStep.1 i ω hω
    simp only [qCurr, globalError_apply, Pi.sub_apply, rhs, qPrev, dPhiPrev, dPhiCurr,
      Pi.add_apply, Pi.smul_apply, smul_sub, hz, hhd, matVecMul_sub]
    abel
  · have hZ : ZCurr ω (Fin.last (s + 1)) = ZPrev ⟨0, h0r⟩ (Fin.last s).castSucc := by
      dsimp only [ZCurr, ZPrev]
      simp only [exactStageSeq_apply_last, exactStageSeq_apply_last_castSucc, Nat.cast_add,
        Nat.cast_one, add_zero]
      congr 1; ring
    have hz := hStep.2.2 ω
    simp [qCurr, qPrev, dCurr, rhs, hZ, hz]

/-- Global error step equation at $\omega = 0$ (all $s + 2$ components). -/
theorem TSRKMethod.globalError_step_zero_eq (M : TSRKMethod s) (hM : M.IsBasicValid) {r : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → HistorySpace r E → E}
    {y : ℝ → E} {t0 h : ℝ} (hr : 0 ≤ r) (hh : 0 < h) (n : ℕ)
    {hyPrev : ContinuousOn y (Set.Icc (t0 - r - h) (t0 + ((n : ℝ) + M.maxAbsNode) * h))}
    {hyCurr : ContinuousOn y
      (Set.Icc (t0 - r - h) (t0 + (((n + 1 : ℕ) : ℝ) + M.maxAbsNode) * h))}
    {zPrev zCurr : StageHistorySpace s r E}
    (hStep : M.IsTSRKStepMatrix hM f (t0 + (n : ℝ) * h) h hh.le zPrev zCurr) :
    let ZPrev := exactStageSeq M hM y t0 h hh.le n hyPrev
    let ZCurr := exactStageSeq M hM y t0 h hh.le (n + 1) hyCurr
    let h0r : (0 : ℝ) ∈ Set.Icc (-r) 0 := ⟨by linarith, le_rfl⟩
    let dPhiPrev := M.stageRHS f (t0 + (n : ℝ) * h) h (stageComponent ZPrev) -
      M.stageRHS f (t0 + (n : ℝ) * h) h (stageComponent zPrev)
    let dPhiCurr := M.stageRHS f (t0 + (n : ℝ) * h + h) h (stageComponent ZCurr) -
      M.stageRHS f (t0 + (n : ℝ) * h + h) h (stageComponent zCurr)
    globalError ZCurr zCurr ⟨0, h0r⟩ =
      matVecMul (M.matM 0 0) (globalError ZPrev zPrev ⟨0, h0r⟩) +
        h • matVecMul (M.matATilde h 0) dPhiPrev +
        h • matVecMul (M.matA h 0) dPhiCurr +
        h • localDefect M hM f y t0 h hh.le n hyPrev hyCurr ⟨0, h0r⟩ := by
  intro ZPrev ZCurr h0r dPhiPrev dPhiCurr
  have hmain := M.globalError_step_eq hM hh n (hyPrev := hyPrev) (hyCurr := hyCurr) hStep ⟨0, h0r⟩
  dsimp only [ZPrev, ZCurr, dPhiPrev, dPhiCurr] at hmain ⊢
  ext idx
  refine Fin.lastCases ?_ (fun i ↦ ?_) idx
  · simpa only [M.matM_zero_independent hM hh.le] using hmain.2
  · have hge : -M.cExt i * h ≤ 0 := by
      have := mul_nonneg (M.cExt_nonneg hM i) hh.le
      linarith
    simpa only [M.matM_zero_independent hM hh.le] using hmain.1 i hge

/-- Shifted history global error relation $q^{[n+1], i}(\omega) = q^{[n], s+1}(\omega + c_i h)$
for $\omega \in [-r, -c_i h]$ and $i = 1, \dots, s+1$. -/
theorem TSRKMethod.globalError_step_extended_eq (M : TSRKMethod s) (hM : M.IsBasicValid) {r : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → HistorySpace r E → E}
    {y : ℝ → E} {t0 h : ℝ} (hh : 0 ≤ h) (n : ℕ)
    {hyPrev : ContinuousOn y (Set.Icc (t0 - r - h) (t0 + ((n : ℝ) + M.maxAbsNode) * h))}
    {hyCurr : ContinuousOn y
      (Set.Icc (t0 - r - h) (t0 + (((n + 1 : ℕ) : ℝ) + M.maxAbsNode) * h))}
    {zPrev zCurr : StageHistorySpace s r E}
    (hStep : M.IsTSRKStepMatrix hM f (t0 + (n : ℝ) * h) h hh zPrev zCurr)
    (i : Fin (s + 1)) (ω : Set.Icc (-r) 0) (hω : ω.1 ≤ -M.cExt i * h) :
    let ZPrev := exactStageSeq M hM y t0 h hh n hyPrev
    let ZCurr := exactStageSeq M hM y t0 h hh (n + 1) hyCurr
    globalError ZCurr zCurr ω i.castSucc =
      globalError ZPrev zPrev ⟨ω.1 + M.cExt i * h,
        ⟨by have := mul_nonneg (M.cExt_nonneg hM i) hh; linarith [ω.2.1],
         by linarith [hω]⟩⟩ (Fin.last s).castSucc := by
  intro ZPrev ZCurr
  have hZ : ZCurr ω i.castSucc =
      ZPrev ⟨ω.1 + M.cExt i * h,
        ⟨by have := mul_nonneg (M.cExt_nonneg hM i) hh; linarith [ω.2.1],
         by linarith [hω]⟩⟩ (Fin.last s).castSucc := by
    dsimp only [ZCurr, ZPrev]
    revert hω
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · intro _; simp only [cExt_last, exactStageSeq_apply_last_castSucc, Nat.cast_add, Nat.cast_one]
      congr 1; ring
    · intro _; simp only [cExt_castSucc, exactStageSeq_apply_castSucc_castSucc,
        exactStageSeq_apply_last_castSucc, Nat.cast_add, Nat.cast_one]
      congr 1; ring
  have hz := hStep.2.1 i ω hω
  simp only [globalError_apply, Pi.sub_apply, hZ, hz]

/-- Pointwise bound on $\|q^{[n+1]}(\omega)\|$ combining the matrix-vector recurrence on
$[-c_i h, 0]$ and shifted-history propagation on $[-r, -c_i h]$. -/
theorem TSRKMethod.norm_globalError_apply_le (M : TSRKMethod s) (hM : M.IsBasicValid) {r : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → HistorySpace r E → E}
    {L : ℝ} (hf : IsRFDELipschitz f L) {y : ℝ → E} {t0 h : ℝ} (hh : 0 < h) (n : ℕ)
    {hyPrev : ContinuousOn y (Set.Icc (t0 - r - h) (t0 + ((n : ℝ) + M.maxAbsNode) * h))}
    {hyCurr : ContinuousOn y
      (Set.Icc (t0 - r - h) (t0 + (((n + 1 : ℕ) : ℝ) + M.maxAbsNode) * h))}
    {zPrev zCurr : StageHistorySpace s r E}
    (hStep : M.IsTSRKStepMatrix hM f (t0 + (n : ℝ) * h) h hh.le zPrev zCurr)
    (ω : Set.Icc (-r) 0) :
    let qPrev := globalError (exactStageSeq M hM y t0 h hh.le n hyPrev) zPrev
    let qCurr := globalError (exactStageSeq M hM y t0 h hh.le (n + 1) hyCurr) zCurr
    let dCurr := localDefect M hM f y t0 h hh.le n hyPrev hyCurr
    let h0r : (0 : ℝ) ∈ Set.Icc (-r) 0 := ⟨by linarith [ω.2.1, ω.2.2], le_rfl⟩
    ‖qCurr ω‖ ≤
      max ‖qPrev‖
        (‖M.matM h ω.1‖ * ‖qPrev ⟨0, h0r⟩‖ +
          h * ‖M.matATilde h ω.1‖ * (L * ‖qPrev‖) +
          h * ‖M.matA h ω.1‖ * (L * ‖qCurr‖) +
          h * ‖dCurr ω‖) := by
  intro qPrev qCurr dCurr h0r
  set ZPrev := exactStageSeq M hM y t0 h hh.le n hyPrev
  set ZCurr := exactStageSeq M hM y t0 h hh.le (n + 1) hyCurr
  set rhs := matVecMul (M.matM h ω.1) (qPrev ⟨0, h0r⟩) +
    h • matVecMul (M.matATilde h ω.1)
      (M.stageRHS f (t0 + (n : ℝ) * h) h (stageComponent ZPrev) -
        M.stageRHS f (t0 + (n : ℝ) * h) h (stageComponent zPrev)) +
    h • matVecMul (M.matA h ω.1)
      (M.stageRHS f (t0 + (n : ℝ) * h + h) h (stageComponent ZCurr) -
        M.stageRHS f (t0 + (n : ℝ) * h + h) h (stageComponent zCurr)) +
    h • dCurr ω
  have h1 := norm_matVecMul_le (M.matM h ω.1) (qPrev ⟨0, h0r⟩)
  have h2 : ‖h • matVecMul (M.matATilde h ω.1)
      (M.stageRHS f (t0 + (n : ℝ) * h) h (stageComponent ZPrev) -
        M.stageRHS f (t0 + (n : ℝ) * h) h (stageComponent zPrev))‖ ≤
      h * ‖M.matATilde h ω.1‖ * (L * ‖qPrev‖) := by
    rw [norm_smul, Real.norm_of_nonneg hh.le]
    have hsub2 := (norm_matVecMul_le (M.matATilde h ω.1) _).trans
      (mul_le_mul_of_nonneg_left
        (M.norm_stageRHS_sub_le hf (t0 + (n : ℝ) * h) h ZPrev zPrev) (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_left hsub2 hh.le).trans_eq (mul_assoc _ _ _).symm
  have h3 : ‖h • matVecMul (M.matA h ω.1)
      (M.stageRHS f (t0 + (n : ℝ) * h + h) h (stageComponent ZCurr) -
        M.stageRHS f (t0 + (n : ℝ) * h + h) h (stageComponent zCurr))‖ ≤
      h * ‖M.matA h ω.1‖ * (L * ‖qCurr‖) := by
    rw [norm_smul, Real.norm_of_nonneg hh.le]
    have hsub3 := (norm_matVecMul_le (M.matA h ω.1) _).trans
      (mul_le_mul_of_nonneg_left
        (M.norm_stageRHS_sub_le hf (t0 + (n : ℝ) * h + h) h ZCurr zCurr) (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_left hsub3 hh.le).trans_eq (mul_assoc _ _ _).symm
  have h4 : ‖h • dCurr ω‖ ≤ h * ‖dCurr ω‖ := by
    rw [norm_smul, Real.norm_of_nonneg hh.le]
  have hrhs_bound : ‖rhs‖ ≤
      ‖M.matM h ω.1‖ * ‖qPrev ⟨0, h0r⟩‖ +
        h * ‖M.matATilde h ω.1‖ * (L * ‖qPrev‖) +
        h * ‖M.matA h ω.1‖ * (L * ‖qCurr‖) +
        h * ‖dCurr ω‖ :=
    (norm_add4_le _ _ _ _).trans (by linarith)
  have heq := M.globalError_step_eq (y := y) (hyPrev := hyPrev) (hyCurr := hyCurr) hM hh n hStep ω
  rw [pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg qPrev))]
  intro idx
  refine Fin.lastCases ?_ (fun i ↦ ?_) idx
  · rw [heq.2]
    exact (norm_le_pi_norm rhs _).trans (hrhs_bound.trans (le_max_right _ _))
  · by_cases hge : -M.cExt i * h ≤ ω.1
    · rw [heq.1 i hge]
      exact (norm_le_pi_norm rhs _).trans (hrhs_bound.trans (le_max_right _ _))
    · push Not at hge
      rw [M.globalError_step_extended_eq hM hh.le n hStep i ω hge.le]
      exact (norm_apply_le_stageHistorySpace qPrev _ _).trans (le_max_left _ _)

/-- Unrolled discrete global error identity at $\omega = 0$ for any $m \ge 0$. -/
theorem TSRKMethod.globalError_zero_unrolled (M : TSRKMethod s) (hM : M.IsBasicValid) {r : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → HistorySpace r E → E}
    {y : ℝ → E} {t0 h : ℝ} (hr : 0 ≤ r) (hh : 0 < h) (m : ℕ)
    (hy : ∀ k ≤ m, ContinuousOn y (Set.Icc (t0 - r - h) (t0 + ((k : ℝ) + M.maxAbsNode) * h)))
    (z : ℕ → StageHistorySpace s r E)
    (hSteps : ∀ k < m, M.IsTSRKStepMatrix hM f (t0 + (k : ℝ) * h) h hh.le (z k) (z (k + 1))) :
    let h0r : (0 : ℝ) ∈ Set.Icc (-r) 0 := ⟨by linarith, le_rfl⟩
    let Z : ∀ k ≤ m, StageHistorySpace s r E :=
      fun k hk ↦ exactStageSeq M hM y t0 h hh.le k (hy k hk)
    let q0 : ∀ k ≤ m, Fin (s + 2) → E := fun k hk ↦ globalError (Z k hk) (z k) ⟨0, h0r⟩
    let d0 : ∀ k < m, Fin (s + 2) → E := fun k hk ↦
      localDefect M hM f y t0 h hh.le k (hy k hk.le) (hy (k + 1) hk) ⟨0, h0r⟩
    let dPhi : ∀ k ≤ m, Fin (s + 2) → E := fun k hk ↦
      M.stageRHS f (t0 + (k : ℝ) * h) h (stageComponent (Z k hk)) -
      M.stageRHS f (t0 + (k : ℝ) * h) h (stageComponent (z k))
    let M0 := M.matM 0 0
    q0 m le_rfl =
      matVecMul (M0 ^ m) (q0 0 (Nat.zero_le m)) +
        h • ∑ l ∈ Finset.range m,
          (if hl : l < m then
            matVecMul (M0 ^ (m - 1 - l) * M.matATilde h 0) (dPhi l hl.le) +
            matVecMul (M0 ^ (m - 1 - l) * M.matA h 0) (dPhi (l + 1) hl) +
            matVecMul (M0 ^ (m - 1 - l)) (d0 l hl)
          else 0) := by
  intro h0r Z q0 d0 dPhi M0
  induction m with
  | zero => simp [q0, matVecMul_one]
  | succ m ih =>
    have hyPrev : ∀ k ≤ m,
        ContinuousOn y (Set.Icc (t0 - r - h) (t0 + ((k : ℝ) + M.maxAbsNode) * h)) :=
      fun k hk ↦ hy k (Nat.le_succ_of_le hk)
    have hstep_m :
        (globalError (exactStageSeq M hM y t0 h hh.le (m + 1) (hy (m + 1) le_rfl))
            (z (m + 1))) ⟨0, h0r⟩ =
          matVecMul (M.matM 0 0)
              ((globalError (exactStageSeq M hM y t0 h hh.le m (hy m (Nat.le_succ m)))
                  (z m)) ⟨0, h0r⟩) +
            h • matVecMul (M.matATilde h 0)
              (M.stageRHS f (t0 + (m : ℝ) * h) h
                (stageComponent (exactStageSeq M hM y t0 h hh.le m (hy m (Nat.le_succ m)))) -
                M.stageRHS f (t0 + (m : ℝ) * h) h (stageComponent (z m))) +
            h • matVecMul (M.matA h 0)
              (M.stageRHS f (t0 + ((m + 1 : ℕ) : ℝ) * h) h
                (stageComponent (exactStageSeq M hM y t0 h hh.le (m + 1) (hy (m + 1) le_rfl))) -
                M.stageRHS f (t0 + ((m + 1 : ℕ) : ℝ) * h) h (stageComponent (z (m + 1)))) +
            h • localDefect M hM f y t0 h hh.le m (hy m (Nat.le_succ m)) (hy (m + 1) le_rfl)
              ⟨0, h0r⟩ := by
      have hmt : t0 + ((m + 1 : ℕ) : ℝ) * h = t0 + (m : ℝ) * h + h := by push_cast; ring
      simpa only [Fin.val_cast, hmt] using
        M.globalError_step_zero_eq hM hr hh m (hyPrev := hy m (Nat.le_succ m))
          (hyCurr := hy (m + 1) le_rfl) (hSteps m (Nat.lt_succ_self m))
    have hih := ih hyPrev (fun k hk ↦ hSteps k (Nat.lt_succ_of_lt hk))
    dsimp only [q0, d0, dPhi, Z] at hstep_m hih ⊢
    have hmatVecMul_sum : ∀ (A : Matrix (Fin (s + 2)) (Fin (s + 2)) ℝ)
        (g : ℕ → Fin (s + 2) → E) (S : Finset ℕ),
        matVecMul A (∑ l ∈ S, g l) = ∑ l ∈ S, matVecMul A (g l) := by
      intro A g S
      induction S using Finset.induction with
      | empty => simp only [Finset.sum_empty]; ext idx; simp [matVecMul_apply]
      | insert a s ha ih => simp [Finset.sum_insert ha, matVecMul_add, ih]
    rw [hstep_m, hih, matVecMul_add, matVecMul_smul, ← matVecMul_mul, ← pow_succ',
      Finset.sum_range_succ, hmatVecMul_sum]
    simp only [Nat.lt_succ_self, ↓reduceDIte, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
      one_mul, matVecMul_one]
    have hsum : (∑ l ∈ Finset.range m,
        matVecMul M0
          (if hl : l < m then
            matVecMul (M0 ^ (m - 1 - l) * M.matATilde h 0)
              (M.stageRHS f (t0 + (l : ℝ) * h) h
                (stageComponent (exactStageSeq M hM y t0 h hh.le l (hyPrev l hl.le))) -
              M.stageRHS f (t0 + (l : ℝ) * h) h (stageComponent (z l))) +
            matVecMul (M0 ^ (m - 1 - l) * M.matA h 0)
              (M.stageRHS f (t0 + ((l + 1 : ℕ) : ℝ) * h) h
                (stageComponent (exactStageSeq M hM y t0 h hh.le (l + 1) (hyPrev (l + 1) hl))) -
              M.stageRHS f (t0 + ((l + 1 : ℕ) : ℝ) * h) h (stageComponent (z (l + 1)))) +
            matVecMul (M0 ^ (m - 1 - l))
              (localDefect M hM f y t0 h hh.le l (hyPrev l hl.le) (hyPrev (l + 1) hl) ⟨0, h0r⟩)
          else 0)) =
        ∑ l ∈ Finset.range m,
          (if hl : l < m + 1 then
            matVecMul (M0 ^ (m - l) * M.matATilde h 0)
              (M.stageRHS f (t0 + (l : ℝ) * h) h
                (stageComponent (exactStageSeq M hM y t0 h hh.le l
                  (hy l (Nat.le_succ_of_le (Nat.le_of_lt_succ hl))))) -
              M.stageRHS f (t0 + (l : ℝ) * h) h (stageComponent (z l))) +
            matVecMul (M0 ^ (m - l) * M.matA h 0)
              (M.stageRHS f (t0 + ((l + 1 : ℕ) : ℝ) * h) h
                (stageComponent (exactStageSeq M hM y t0 h hh.le (l + 1) (hy (l + 1) hl))) -
              M.stageRHS f (t0 + ((l + 1 : ℕ) : ℝ) * h) h (stageComponent (z (l + 1)))) +
            matVecMul (M0 ^ (m - l))
              (localDefect M hM f y t0 h hh.le l
                (hy l (Nat.le_succ_of_le (Nat.le_of_lt_succ hl)))
                (hy (l + 1) hl) ⟨0, h0r⟩)
          else 0) := by
      refine Finset.sum_congr rfl fun l hl_mem ↦ ?_
      have hlm : l < m := Finset.mem_range.mp hl_mem
      have hlm1 : l < m + 1 := Nat.lt_succ_of_lt hlm
      simp only [hlm, hlm1, ↓reduceDIte]
      have hexp : m - l = (m - 1 - l) + 1 := by omega
      rw [hexp, pow_succ']
      simp only [matVecMul_add, matVecMul_mul]
    rw [hsum]
    simp only [smul_add]
    abel

/-- Norm bound on $\|q^{[m]}(0)\|$ under zero-stability and RFDE Lipschitz continuity. -/
theorem TSRKMethod.norm_globalError_zero_le (M : TSRKMethod s) (hM : M.IsBasicValid) {r : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → HistorySpace r E → E}
    {L : ℝ} (hf : IsRFDELipschitz f L) {C : ℝ} (hC1 : 1 ≤ C)
    (hPow : ∀ k : ℕ, 1 ≤ k → ‖(M.matM 0 0) ^ k‖ ≤ C)
    {y : ℝ → E} {t0 h : ℝ} (hr : 0 ≤ r) (hh : 0 < h) (m : ℕ)
    (hy : ∀ k ≤ m, ContinuousOn y (Set.Icc (t0 - r - h) (t0 + ((k : ℝ) + M.maxAbsNode) * h)))
    (z : ℕ → StageHistorySpace s r E)
    (hSteps : ∀ k < m, M.IsTSRKStepMatrix hM f (t0 + (k : ℝ) * h) h hh.le (z k) (z (k + 1))) :
    let h0r : (0 : ℝ) ∈ Set.Icc (-r) 0 := ⟨by linarith, le_rfl⟩
    let Z : ∀ k ≤ m, StageHistorySpace s r E :=
      fun k hk ↦ exactStageSeq M hM y t0 h hh.le k (hy k hk)
    let q : ∀ k ≤ m, StageHistorySpace s r E := fun k hk ↦ globalError (Z k hk) (z k)
    let d : ∀ k < m, StageHistorySpace s r E := fun k hk ↦
      localDefect M hM f y t0 h hh.le k (hy k hk.le) (hy (k + 1) hk)
    ‖q m le_rfl ⟨0, h0r⟩‖ ≤
      C * ‖q 0 (Nat.zero_le m) ⟨0, h0r⟩‖ +
        h * (C * L) * ‖M.matATilde h 0‖ * ∑ l ∈ Finset.range m,
          (if hl : l < m then ‖q l hl.le‖ else 0) +
        h * (C * L) * ‖M.matA h 0‖ * ∑ l ∈ Finset.range m,
          (if hl : l < m then ‖q (l + 1) hl‖ else 0) +
        h * C * ∑ l ∈ Finset.range m,
          (if hl : l < m then ‖d l hl ⟨0, h0r⟩‖ else 0) := by
  intro h0r Z q d
  have hPowAll : ∀ k : ℕ, ‖(M.matM 0 0) ^ k‖ ≤ C := fun k ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [hC1]
    · exact hPow k hk
  have hunroll := M.globalError_zero_unrolled hM hr hh m hy z hSteps
  dsimp only [q] at hunroll ⊢
  rw [hunroll]
  have hterm0 : ‖matVecMul ((M.matM 0 0) ^ m) (q 0 (Nat.zero_le m) ⟨0, h0r⟩)‖ ≤
      C * ‖q 0 (Nat.zero_le m) ⟨0, h0r⟩‖ :=
    (norm_matVecMul_le _ _).trans (mul_le_mul_of_nonneg_right (hPowAll m) (norm_nonneg _))
  have hsum_le : ‖∑ l ∈ Finset.range m,
      (if hl : l < m then
        matVecMul ((M.matM 0 0) ^ (m - 1 - l) * M.matATilde h 0)
          (M.stageRHS f (t0 + (l : ℝ) * h) h (stageComponent (Z l hl.le)) -
            M.stageRHS f (t0 + (l : ℝ) * h) h (stageComponent (z l))) +
        matVecMul ((M.matM 0 0) ^ (m - 1 - l) * M.matA h 0)
          (M.stageRHS f (t0 + ((l + 1 : ℕ) : ℝ) * h) h (stageComponent (Z (l + 1) hl)) -
            M.stageRHS f (t0 + ((l + 1 : ℕ) : ℝ) * h) h (stageComponent (z (l + 1)))) +
        matVecMul ((M.matM 0 0) ^ (m - 1 - l)) (d l hl ⟨0, h0r⟩)
      else 0)‖ ≤
      (C * L) * ‖M.matATilde h 0‖ * ∑ l ∈ Finset.range m, (if hl : l < m then ‖q l hl.le‖ else 0) +
      (C * L) * ‖M.matA h 0‖ * ∑ l ∈ Finset.range m, (if hl : l < m then ‖q (l + 1) hl‖ else 0) +
      C * ∑ l ∈ Finset.range m, (if hl : l < m then ‖d l hl ⟨0, h0r⟩‖ else 0) := by
    calc
      _ ≤ ∑ l ∈ Finset.range m, _ := norm_sum_le _ _
      _ ≤ ∑ l ∈ Finset.range m,
          ((C * L) * ‖M.matATilde h 0‖ * (if hl : l < m then ‖q l hl.le‖ else 0) +
           (C * L) * ‖M.matA h 0‖ * (if hl : l < m then ‖q (l + 1) hl‖ else 0) +
           C * (if hl : l < m then ‖d l hl ⟨0, h0r⟩‖ else 0)) := by
        refine Finset.sum_le_sum fun l hl_mem ↦ ?_
        have hlm : l < m := Finset.mem_range.mp hl_mem
        simp only [hlm, ↓reduceDIte]
        have ha : ‖matVecMul ((M.matM 0 0) ^ (m - 1 - l) * M.matATilde h 0)
            (M.stageRHS f (t0 + (l : ℝ) * h) h (stageComponent (Z l hlm.le)) -
              M.stageRHS f (t0 + (l : ℝ) * h) h (stageComponent (z l)))‖ ≤
            (C * L) * ‖M.matATilde h 0‖ * ‖q l hlm.le‖ := by
          refine (norm_matVecMul_le _ _).trans ?_
          have hnorm := (Matrix.linfty_opNorm_mul ((M.matM 0 0) ^ (m - 1 - l))
            (M.matATilde h 0)).trans
            (mul_le_mul_of_nonneg_right (hPowAll _) (norm_nonneg _))
          have hlip := M.norm_stageRHS_sub_le hf (t0 + (l : ℝ) * h) h (Z l hlm.le) (z l)
          calc
            _ ≤ (C * ‖M.matATilde h 0‖) * (L * ‖q l hlm.le‖) :=
                  mul_le_mul hnorm hlip (norm_nonneg _) (mul_nonneg (by linarith) (norm_nonneg _))
            _ = (C * L) * ‖M.matATilde h 0‖ * ‖q l hlm.le‖ := by ring
        have hb : ‖matVecMul ((M.matM 0 0) ^ (m - 1 - l) * M.matA h 0)
            (M.stageRHS f (t0 + ((l + 1 : ℕ) : ℝ) * h) h (stageComponent (Z (l + 1) hlm)) -
              M.stageRHS f (t0 + ((l + 1 : ℕ) : ℝ) * h) h (stageComponent (z (l + 1))))‖ ≤
            (C * L) * ‖M.matA h 0‖ * ‖q (l + 1) hlm‖ := by
          refine (norm_matVecMul_le _ _).trans ?_
          have hnorm := (Matrix.linfty_opNorm_mul ((M.matM 0 0) ^ (m - 1 - l))
            (M.matA h 0)).trans (mul_le_mul_of_nonneg_right (hPowAll _) (norm_nonneg _))
          have hlip := M.norm_stageRHS_sub_le hf (t0 + ((l + 1 : ℕ) : ℝ) * h) h
            (Z (l + 1) hlm) (z (l + 1))
          calc
            _ ≤ (C * ‖M.matA h 0‖) * (L * ‖q (l + 1) hlm‖) :=
                  mul_le_mul hnorm hlip (norm_nonneg _) (mul_nonneg (by linarith) (norm_nonneg _))
            _ = (C * L) * ‖M.matA h 0‖ * ‖q (l + 1) hlm‖ := by ring
        have hc : ‖matVecMul ((M.matM 0 0) ^ (m - 1 - l)) (d l hlm ⟨0, h0r⟩)‖ ≤
            C * ‖d l hlm ⟨0, h0r⟩‖ :=
          (norm_matVecMul_le _ _).trans (mul_le_mul_of_nonneg_right (hPowAll _) (norm_nonneg _))
        exact (norm_add3_le _ _ _).trans (by linarith)
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.mul_sum]
  calc
    ‖matVecMul ((M.matM 0 0) ^ m) (q 0 (Nat.zero_le m) ⟨0, h0r⟩) +
        h • ∑ l ∈ Finset.range m, _‖
        ≤ ‖matVecMul ((M.matM 0 0) ^ m) (q 0 (Nat.zero_le m) ⟨0, h0r⟩)‖ +
          ‖h • ∑ l ∈ Finset.range m, _‖ := norm_add_le _ _
    _ = ‖matVecMul ((M.matM 0 0) ^ m) (q 0 (Nat.zero_le m) ⟨0, h0r⟩)‖ +
          h * ‖∑ l ∈ Finset.range m, _‖ := by
      rw [norm_smul, Real.norm_of_nonneg hh.le]
    _ ≤ C * ‖q 0 (Nat.zero_le m) ⟨0, h0r⟩‖ +
        h * ((C * L) * ‖M.matATilde h 0‖ *
            ∑ l ∈ Finset.range m, (if hl : l < m then ‖q l hl.le‖ else 0) +
          (C * L) * ‖M.matA h 0‖ *
            ∑ l ∈ Finset.range m, (if hl : l < m then ‖q (l + 1) hl‖ else 0) +
          C * ∑ l ∈ Finset.range m, (if hl : l < m then ‖d l hl ⟨0, h0r⟩‖ else 0)) :=
      add_le_add hterm0 (mul_le_mul_of_nonneg_left hsum_le hh.le)
    _ = _ := by ring

/-- Refined norm bound on $\|q^{[m]}(0)\|$ resolving the defect term via $M(0)^k d^{[l]}(0)$:
all terms $l < m - 1$ depend solely on the output defect $d^{[l], s+1}(0)$, while only the single
step $l = m - 1$ uses the full vector norm $\|d^{[m-1]}(0)\|$. -/
theorem TSRKMethod.norm_globalError_zero_output_le (M : TSRKMethod s) (hM : M.IsBasicValid)
    {r : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → HistorySpace r E → E}
    {L : ℝ} (hf : IsRFDELipschitz f L) {C : ℝ} (hC1 : 1 ≤ C)
    (hPow : ∀ k : ℕ, 1 ≤ k → ‖(M.matM 0 0) ^ k‖ ≤ C)
    {y : ℝ → E} {t0 h : ℝ} (hr : 0 ≤ r) (hh : 0 < h) (m : ℕ)
    (hy : ∀ k ≤ m, ContinuousOn y (Set.Icc (t0 - r - h) (t0 + ((k : ℝ) + M.maxAbsNode) * h)))
    (z : ℕ → StageHistorySpace s r E)
    (hSteps : ∀ k < m, M.IsTSRKStepMatrix hM f (t0 + (k : ℝ) * h) h hh.le (z k) (z (k + 1))) :
    let h0r : (0 : ℝ) ∈ Set.Icc (-r) 0 := ⟨by linarith, le_rfl⟩
    let Z : ∀ k ≤ m, StageHistorySpace s r E :=
      fun k hk ↦ exactStageSeq M hM y t0 h hh.le k (hy k hk)
    let q : ∀ k ≤ m, StageHistorySpace s r E := fun k hk ↦ globalError (Z k hk) (z k)
    let d : ∀ k < m, StageHistorySpace s r E := fun k hk ↦
      localDefect M hM f y t0 h hh.le k (hy k hk.le) (hy (k + 1) hk)
    ‖q m le_rfl ⟨0, h0r⟩‖ ≤
      C * ‖q 0 (Nat.zero_le m) ⟨0, h0r⟩‖ +
        h * (C * L) * ‖M.matATilde h 0‖ * ∑ l ∈ Finset.range m,
          (if hl : l < m then ‖q l hl.le‖ else 0) +
        h * (C * L) * ‖M.matA h 0‖ * ∑ l ∈ Finset.range m,
          (if hl : l < m then ‖q (l + 1) hl‖ else 0) +
        h * C * ∑ l ∈ Finset.range (m - 1),
          (if hl : l < m then ‖d l hl ⟨0, h0r⟩ (Fin.last s).castSucc‖ else 0) +
        (if hm : 0 < m then h * ‖d (m - 1) (Nat.sub_lt hm zero_lt_one) ⟨0, h0r⟩‖ else 0) := by
  intro h0r Z q d
  have hPowAll : ∀ k : ℕ, ‖(M.matM 0 0) ^ k‖ ≤ C := fun k ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [hC1]
    · exact hPow k hk
  have hunroll := M.globalError_zero_unrolled hM hr hh m hy z hSteps
  dsimp only [q] at hunroll ⊢
  rw [hunroll]
  have hterm0 : ‖matVecMul ((M.matM 0 0) ^ m) (q 0 (Nat.zero_le m) ⟨0, h0r⟩)‖ ≤
      C * ‖q 0 (Nat.zero_le m) ⟨0, h0r⟩‖ :=
    (norm_matVecMul_le _ _).trans (mul_le_mul_of_nonneg_right (hPowAll m) (norm_nonneg _))
  have hsum_le : ‖∑ l ∈ Finset.range m,
      (if hl : l < m then
        matVecMul ((M.matM 0 0) ^ (m - 1 - l) * M.matATilde h 0)
          (M.stageRHS f (t0 + (l : ℝ) * h) h (stageComponent (Z l hl.le)) -
            M.stageRHS f (t0 + (l : ℝ) * h) h (stageComponent (z l))) +
        matVecMul ((M.matM 0 0) ^ (m - 1 - l) * M.matA h 0)
          (M.stageRHS f (t0 + ((l + 1 : ℕ) : ℝ) * h) h (stageComponent (Z (l + 1) hl)) -
            M.stageRHS f (t0 + ((l + 1 : ℕ) : ℝ) * h) h (stageComponent (z (l + 1)))) +
        matVecMul ((M.matM 0 0) ^ (m - 1 - l)) (d l hl ⟨0, h0r⟩)
      else 0)‖ ≤
      (C * L) * ‖M.matATilde h 0‖ * ∑ l ∈ Finset.range m, (if hl : l < m then ‖q l hl.le‖ else 0) +
      (C * L) * ‖M.matA h 0‖ * ∑ l ∈ Finset.range m, (if hl : l < m then ‖q (l + 1) hl‖ else 0) +
      C * ∑ l ∈ Finset.range (m - 1),
        (if hl : l < m then ‖d l hl ⟨0, h0r⟩ (Fin.last s).castSucc‖ else 0) +
      (if hm : 0 < m then ‖d (m - 1) (Nat.sub_lt hm zero_lt_one) ⟨0, h0r⟩‖ else 0) := by
    have hD_split : (∑ l ∈ Finset.range m,
        (if hl : l < m then ‖matVecMul ((M.matM 0 0) ^ (m - 1 - l)) (d l hl ⟨0, h0r⟩)‖
          else 0)) ≤
        C * ∑ l ∈ Finset.range (m - 1),
          (if hl : l < m then ‖d l hl ⟨0, h0r⟩ (Fin.last s).castSucc‖ else 0) +
        (if hm : 0 < m then ‖d (m - 1) (Nat.sub_lt hm zero_lt_one) ⟨0, h0r⟩‖ else 0) := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
        rw [Finset.sum_range_succ]
        have hksub : k + 1 - 1 = k := by omega
        simp only [hksub, Nat.lt_succ_self, ↓reduceDIte, Nat.sub_self, pow_zero, matVecMul_one,
          Nat.succ_pos]
        refine add_le_add ?_ le_rfl
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun l hl_mem ↦ ?_
        have hlk : l < k := Finset.mem_range.mp hl_mem
        have hlk1 : l < k + 1 := Nat.lt_succ_of_lt hlk
        simp only [hlk1, ↓reduceDIte]
        have hpow_pos : 1 ≤ k - l := by omega
        have hdLast : d l hlk1 ⟨0, h0r⟩ (Fin.last (s + 1)) = 0 := by
          dsimp only [d]; rw [localDefect_apply, localDefectFun_apply_last]
        have hbound := M.norm_matVecMul_matM_zero_pow_le hpow_pos hdLast
        have hpowC : ‖(M.matM 0 0) ^ (k - l)‖ ≤ C := hPow (k - l) hpow_pos
        exact hbound.trans (mul_le_mul_of_nonneg_right hpowC (norm_nonneg _))
    have hAB_sum : (∑ l ∈ Finset.range m,
        (if hl : l < m then
          ‖matVecMul ((M.matM 0 0) ^ (m - 1 - l) * M.matATilde h 0)
            (M.stageRHS f (t0 + (l : ℝ) * h) h (stageComponent (Z l hl.le)) -
              M.stageRHS f (t0 + (l : ℝ) * h) h (stageComponent (z l))) +
          matVecMul ((M.matM 0 0) ^ (m - 1 - l) * M.matA h 0)
            (M.stageRHS f (t0 + ((l + 1 : ℕ) : ℝ) * h) h (stageComponent (Z (l + 1) hl)) -
              M.stageRHS f (t0 + ((l + 1 : ℕ) : ℝ) * h) h (stageComponent (z (l + 1)))) +
          matVecMul ((M.matM 0 0) ^ (m - 1 - l)) (d l hl ⟨0, h0r⟩)‖
        else 0)) ≤
        (C * L) * ‖M.matATilde h 0‖ *
            ∑ l ∈ Finset.range m, (if hl : l < m then ‖q l hl.le‖ else 0) +
          (C * L) * ‖M.matA h 0‖ *
            ∑ l ∈ Finset.range m, (if hl : l < m then ‖q (l + 1) hl‖ else 0) +
          ∑ l ∈ Finset.range m,
            (if hl : l < m then ‖matVecMul ((M.matM 0 0) ^ (m - 1 - l)) (d l hl ⟨0, h0r⟩)‖
              else 0) := by
      have hterm : ∀ l ∈ Finset.range m,
          (if hl : l < m then
            ‖matVecMul ((M.matM 0 0) ^ (m - 1 - l) * M.matATilde h 0)
              (M.stageRHS f (t0 + (l : ℝ) * h) h (stageComponent (Z l hl.le)) -
                M.stageRHS f (t0 + (l : ℝ) * h) h (stageComponent (z l))) +
            matVecMul ((M.matM 0 0) ^ (m - 1 - l) * M.matA h 0)
              (M.stageRHS f (t0 + ((l + 1 : ℕ) : ℝ) * h) h (stageComponent (Z (l + 1) hl)) -
                M.stageRHS f (t0 + ((l + 1 : ℕ) : ℝ) * h) h (stageComponent (z (l + 1)))) +
            matVecMul ((M.matM 0 0) ^ (m - 1 - l)) (d l hl ⟨0, h0r⟩)‖
          else 0) ≤
          ((C * L) * ‖M.matATilde h 0‖ * (if hl : l < m then ‖q l hl.le‖ else 0) +
           (C * L) * ‖M.matA h 0‖ * (if hl : l < m then ‖q (l + 1) hl‖ else 0) +
           (if hl : l < m then ‖matVecMul ((M.matM 0 0) ^ (m - 1 - l)) (d l hl ⟨0, h0r⟩)‖
              else 0)) := by
        intro l hl_mem
        have hlm : l < m := Finset.mem_range.mp hl_mem
        simp only [hlm, ↓reduceDIte]
        have ha : ‖matVecMul ((M.matM 0 0) ^ (m - 1 - l) * M.matATilde h 0)
            (M.stageRHS f (t0 + (l : ℝ) * h) h (stageComponent (Z l hlm.le)) -
              M.stageRHS f (t0 + (l : ℝ) * h) h (stageComponent (z l)))‖ ≤
            (C * L) * ‖M.matATilde h 0‖ * ‖q l hlm.le‖ := by
          refine (norm_matVecMul_le _ _).trans ?_
          have hnorm := (Matrix.linfty_opNorm_mul ((M.matM 0 0) ^ (m - 1 - l))
            (M.matATilde h 0)).trans (mul_le_mul_of_nonneg_right (hPowAll _) (norm_nonneg _))
          have hlip := M.norm_stageRHS_sub_le hf (t0 + (l : ℝ) * h) h (Z l hlm.le) (z l)
          calc
            _ ≤ (C * ‖M.matATilde h 0‖) * (L * ‖q l hlm.le‖) :=
                  mul_le_mul hnorm hlip (norm_nonneg _) (mul_nonneg (by linarith) (norm_nonneg _))
            _ = (C * L) * ‖M.matATilde h 0‖ * ‖q l hlm.le‖ := by ring
        have hb : ‖matVecMul ((M.matM 0 0) ^ (m - 1 - l) * M.matA h 0)
            (M.stageRHS f (t0 + ((l + 1 : ℕ) : ℝ) * h) h (stageComponent (Z (l + 1) hlm)) -
              M.stageRHS f (t0 + ((l + 1 : ℕ) : ℝ) * h) h (stageComponent (z (l + 1))))‖ ≤
            (C * L) * ‖M.matA h 0‖ * ‖q (l + 1) hlm‖ := by
          refine (norm_matVecMul_le _ _).trans ?_
          have hnorm := (Matrix.linfty_opNorm_mul ((M.matM 0 0) ^ (m - 1 - l))
            (M.matA h 0)).trans (mul_le_mul_of_nonneg_right (hPowAll _) (norm_nonneg _))
          have hlip := M.norm_stageRHS_sub_le hf (t0 + ((l + 1 : ℕ) : ℝ) * h) h
            (Z (l + 1) hlm) (z (l + 1))
          calc
            _ ≤ (C * ‖M.matA h 0‖) * (L * ‖q (l + 1) hlm‖) :=
                  mul_le_mul hnorm hlip (norm_nonneg _) (mul_nonneg (by linarith) (norm_nonneg _))
            _ = (C * L) * ‖M.matA h 0‖ * ‖q (l + 1) hlm‖ := by ring
        exact (norm_add3_le _ _ _).trans (by linarith)
      calc
        _ ≤ ∑ l ∈ Finset.range m, _ := Finset.sum_le_sum hterm
        _ = _ := by simp only [Finset.sum_add_distrib, Finset.mul_sum]
    have hsplit : (∑ l ∈ Finset.range m,
        ‖if hl : l < m then
          matVecMul ((M.matM 0 0) ^ (m - 1 - l) * M.matATilde h 0)
            (M.stageRHS f (t0 + (l : ℝ) * h) h (stageComponent (Z l hl.le)) -
              M.stageRHS f (t0 + (l : ℝ) * h) h (stageComponent (z l))) +
          matVecMul ((M.matM 0 0) ^ (m - 1 - l) * M.matA h 0)
            (M.stageRHS f (t0 + ((l + 1 : ℕ) : ℝ) * h) h (stageComponent (Z (l + 1) hl)) -
              M.stageRHS f (t0 + ((l + 1 : ℕ) : ℝ) * h) h (stageComponent (z (l + 1)))) +
          matVecMul ((M.matM 0 0) ^ (m - 1 - l)) (d l hl ⟨0, h0r⟩)
        else 0‖) =
        ∑ l ∈ Finset.range m,
          (if hl : l < m then
            ‖matVecMul ((M.matM 0 0) ^ (m - 1 - l) * M.matATilde h 0)
              (M.stageRHS f (t0 + (l : ℝ) * h) h (stageComponent (Z l hl.le)) -
                M.stageRHS f (t0 + (l : ℝ) * h) h (stageComponent (z l))) +
            matVecMul ((M.matM 0 0) ^ (m - 1 - l) * M.matA h 0)
              (M.stageRHS f (t0 + ((l + 1 : ℕ) : ℝ) * h) h (stageComponent (Z (l + 1) hl)) -
                M.stageRHS f (t0 + ((l + 1 : ℕ) : ℝ) * h) h (stageComponent (z (l + 1)))) +
            matVecMul ((M.matM 0 0) ^ (m - 1 - l)) (d l hl ⟨0, h0r⟩)‖
          else 0) := by
      refine Finset.sum_congr rfl fun l hl_mem ↦ ?_
      have hlm : l < m := Finset.mem_range.mp hl_mem
      simp [hlm]
    exact (norm_sum_le _ _).trans (by rw [hsplit]; linarith [hAB_sum, hD_split])
  calc
    ‖matVecMul ((M.matM 0 0) ^ m) (q 0 (Nat.zero_le m) ⟨0, h0r⟩) +
        h • ∑ l ∈ Finset.range m, _‖
        ≤ ‖matVecMul ((M.matM 0 0) ^ m) (q 0 (Nat.zero_le m) ⟨0, h0r⟩)‖ +
          ‖h • ∑ l ∈ Finset.range m, _‖ := norm_add_le _ _
    _ = ‖matVecMul ((M.matM 0 0) ^ m) (q 0 (Nat.zero_le m) ⟨0, h0r⟩)‖ +
          h * ‖∑ l ∈ Finset.range m, _‖ := by
      rw [norm_smul, Real.norm_of_nonneg hh.le]
    _ ≤ C * ‖q 0 (Nat.zero_le m) ⟨0, h0r⟩‖ +
        h * ((C * L) * ‖M.matATilde h 0‖ *
            ∑ l ∈ Finset.range m, (if hl : l < m then ‖q l hl.le‖ else 0) +
          (C * L) * ‖M.matA h 0‖ *
            ∑ l ∈ Finset.range m, (if hl : l < m then ‖q (l + 1) hl‖ else 0) +
          C * ∑ l ∈ Finset.range (m - 1),
            (if hl : l < m then ‖d l hl ⟨0, h0r⟩ (Fin.last s).castSucc‖ else 0) +
          (if hm : 0 < m then ‖d (m - 1) (Nat.sub_lt hm zero_lt_one) ⟨0, h0r⟩‖ else 0)) :=
      add_le_add hterm0 (mul_le_mul_of_nonneg_left hsum_le hh.le)
    _ = _ := by
      split_ifs <;> ring

end GlobalErrorRecurrence

end Papers.arxiv_1704_04619
