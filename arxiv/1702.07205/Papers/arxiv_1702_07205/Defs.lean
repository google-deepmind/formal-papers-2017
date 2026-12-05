module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. W. Koczkodaj, J. -P. Magnot, J. Mazurek,
   J. F. Peters, H. Rakhshani, M. Soltys, D. Strzałka, J. Szybowski, A. Tozzi, "On normalization
   of inconsistency indicators in pairwise comparisons", arXiv:1702.07205,
   https://arxiv.org/abs/1702.07205. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.Order.Positive.Field
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Normalization of Inconsistency Indicators

This module formalizes the foundational objects from *On normalization of inconsistency indicators
in pairwise comparisons* (`arXiv:1702.07205`, Sections 1, 3, and 4):

- `PairwiseComparisonMatrix`: `n × n` positive reciprocal pairwise comparison (PC) matrices and
  their consistency condition (`main.tex:173-195`, eq. (5)), including reconstruction from
  `n - 1` principal generators (`main.tex:346, 383`).
- `PosTriad`: positive multiplicative triads `(x, y, z)`, triad consistency equivalences
  (`main.tex:122, 195`), and the bijection with `3 × 3` PC matrices (`main.tex:176-184, 254-259`).
- `GInconsistencyIndicator` and `GMetric`: Definition 3.6 of Koczkodaj–Szybowski–Wajch [KSW]
  (`main.tex:157-167`), Definition 6.1 (eq. (6.2)) of Cavallo–D'Apuzzo [CD] (`main.tex:275-279`),
  and the canonical equivalence between them.
- `euclideanDiscrepancy`, `additiveDiscrepancy`, `relativeError`, `relativeErrorApprox`, `kii`,
  `zeroOneIndicator`, and `counterexampleTriad`: the unnormalized distances, relative errors
  (`main.tex:205-208`, eq. (3); `main.tex:244`), Koczkodaj inconsistency indicator
  (`main.tex:291, 342, 364-366`, eq. (7)), `0-1` indicator (`main.tex:342`), and counterexample
  sequence `T_n` (`main.tex:197-201, 244`, eq. (2)).
-/

public section

namespace Papers.arxiv_1702_07205

/-! ### Pairwise comparison matrices and consistency (`main.tex:173-195, 346, 383`) -/

/-- An `n × n` positive reciprocal pairwise comparison (PC) matrix `M = [m_{ij}]`
(`main.tex:173-195`). -/
@[ext]
structure PairwiseComparisonMatrix (n : ℕ) where
  /-- The underlying `n × n` real matrix of pairwise comparison ratios. -/
  entry : Matrix (Fin n) (Fin n) ℝ
  /-- Every comparison ratio is strictly positive (`main.tex:238`). -/
  pos : ∀ i j, 0 < entry i j
  /-- Every diagonal entry equals `1` (`m_{ii} = 1`). -/
  diag_one : ∀ i, entry i i = 1
  /-- Reciprocity condition (`m_{ji} = m_{ij}⁻¹`). -/
  reciprocal : ∀ i j, entry j i = (entry i j)⁻¹

namespace PairwiseComparisonMatrix

variable {n : ℕ}

/-- Every entry of a PC matrix is nonzero. -/
theorem entry_ne_zero (M : PairwiseComparisonMatrix n) (i j : Fin n) : M.entry i j ≠ 0 :=
  (M.pos i j).ne'

/-- Every entry of a PC matrix is nonnegative. -/
theorem entry_nonneg (M : PairwiseComparisonMatrix n) (i j : Fin n) : 0 ≤ M.entry i j :=
  (M.pos i j).le

/-- The product of reciprocal entries equals `1`. -/
@[simp]
theorem mul_swap_eq_one (M : PairwiseComparisonMatrix n) (i j : Fin n) :
    M.entry i j * M.entry j i = 1 := by
  rw [M.reciprocal i j, mul_inv_cancel₀ (M.entry_ne_zero i j)]

/-- The all-ones `n × n` consistent PC matrix. -/
def constOne (n : ℕ) : PairwiseComparisonMatrix n where
  entry := Matrix.of fun _ _ ↦ (1 : ℝ)
  pos _ _ := by simp
  diag_one _ := by simp
  reciprocal _ _ := by simp

@[simp]
theorem constOne_entry (n : ℕ) (i j : Fin n) : (constOne n).entry i j = 1 := by
  rfl

instance (n : ℕ) : Inhabited (PairwiseComparisonMatrix n) := ⟨constOne n⟩

/-- The consistency condition for an `n × n` PC matrix:
`m_{ik} = m_{ij} * m_{jk}` for all `i < j < k` (`main.tex:190-193`, eq. (5)). -/
def IsConsistent (M : PairwiseComparisonMatrix n) : Prop :=
  ∀ i j k : Fin n, i < j → j < k → M.entry i k = M.entry i j * M.entry j k

/-- The all-ones PC matrix is consistent. -/
theorem constOne_isConsistent (n : ℕ) : (constOne n).IsConsistent := by
  intro i j k _ _
  simp

/-- For a positive reciprocal PC matrix, the upper-triangular consistency condition
`m_{ik} = m_{ij} * m_{jk}` for `i < j < k` (`main.tex:190-193`, eq. (5)) is equivalent to
the unrestricted transitivity condition for all triples `i, j, k : Fin n`. -/
theorem isConsistent_iff_all (M : PairwiseComparisonMatrix n) :
    M.IsConsistent ↔ ∀ i j k : Fin n, M.entry i k = M.entry i j * M.entry j k := by
  constructor
  · intro hM i j k
    by_cases hij : i = j
    · subst hij
      rw [M.diag_one, one_mul]
    by_cases hjk : j = k
    · subst hjk
      rw [M.diag_one, mul_one]
    by_cases hik : i = k
    · subst hik
      rw [M.diag_one, M.mul_swap_eq_one]
    rcases lt_or_gt_of_ne hij with hij_lt | hji_lt
    · rcases lt_or_gt_of_ne hjk with hjk_lt | hkj_lt
      · exact hM i j k hij_lt hjk_lt
      · rcases lt_or_gt_of_ne hik with hik_lt | hki_lt
        · have h := hM i k j hik_lt hkj_lt
          have hkj := M.entry_ne_zero k j
          rw [M.reciprocal k j]
          calc
            M.entry i k = M.entry i k * (M.entry k j * (M.entry k j)⁻¹) := by
              rw [mul_inv_cancel₀ hkj, mul_one]
            _ = M.entry i j * (M.entry k j)⁻¹ := by rw [← mul_assoc, ← h]
        · have h := hM k i j hki_lt hij_lt
          rw [M.reciprocal k i, M.reciprocal k j, h, mul_inv_rev]
          have hij_ne := M.entry_ne_zero i j
          field_simp [hij_ne, M.entry_ne_zero k i]
    · rcases lt_or_gt_of_ne hjk with hjk_lt | hkj_lt
      · rcases lt_or_gt_of_ne hik with hik_lt | hki_lt
        · have h := hM j i k hji_lt hik_lt
          rw [M.reciprocal j i, h]
          have hji_ne := M.entry_ne_zero j i
          field_simp [hji_ne]
        · have h := hM j k i hjk_lt hki_lt
          rw [M.reciprocal k i, M.reciprocal j i, h, mul_inv_rev]
          have hjk_ne := M.entry_ne_zero j k
          field_simp [hjk_ne, M.entry_ne_zero k i]
      · have h := hM k j i hkj_lt hji_lt
        rw [M.reciprocal k i, M.reciprocal j i, M.reciprocal k j, h, mul_inv_rev]
  · intro h i j k _ _
    exact h i j k

/-- The consistent `n × n` PC matrix generated by a positive weight vector `w` via
`m_{ij} = w i / w j` (`main.tex:122`). -/
noncomputable def ofWeights (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) :
    PairwiseComparisonMatrix n where
  entry := Matrix.of fun i j ↦ w i / w j
  pos i j := div_pos (hw i) (hw j)
  diag_one i := div_self (hw i).ne'
  reciprocal i j := by simp [inv_div]

@[simp]
theorem ofWeights_entry (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) (i j : Fin n) :
    (ofWeights w hw).entry i j = w i / w j := by
  rfl

/-- Every PC matrix generated by positive weights is consistent. -/
theorem ofWeights_isConsistent (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) :
    (ofWeights w hw).IsConsistent := by
  intro i j k _ _
  simp only [ofWeights_entry]
  have hj := (hw j).ne'
  field_simp [hj]

/-- An `n × n` PC matrix is consistent if and only if it is induced by a positive weight
vector `w : Fin n → ℝ` via `m_{ij} = w i / w j`. -/
theorem isConsistent_iff_exists_weights (M : PairwiseComparisonMatrix n) :
    M.IsConsistent ↔ ∃ (w : Fin n → ℝ) (hw : ∀ i, 0 < w i), M = ofWeights w hw := by
  constructor
  · intro hM
    cases n with
    | zero =>
      refine ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, ?_⟩
      ext i
      exact Fin.elim0 i
    | succ m =>
      have hall := (isConsistent_iff_all M).mp hM
      refine ⟨fun i ↦ M.entry i 0, fun i ↦ M.pos i 0, ?_⟩
      ext i j
      simp only [ofWeights_entry]
      have h := hall i j 0
      have hj0 := M.entry_ne_zero j 0
      rw [h]
      field_simp [hj0]
  · rintro ⟨w, hw, rfl⟩
    exact ofWeights_isConsistent w hw

/-- Reconstruction of a consistent `n × n` PC matrix from its `n - 1` superdiagonal
principal generators `g_i = m_{i, i+1} > 0` (`main.tex:346, 383`). -/
noncomputable def ofPrincipalGenerators (n : ℕ) (g : Fin (n - 1) → ℝ) (hg : ∀ i, 0 < g i) :
    PairwiseComparisonMatrix n :=
  ofWeights
    (fun i : Fin n ↦ ∏ k : Fin (n - 1), if i.val ≤ k.val then g k else 1)
    (fun i ↦ Finset.prod_pos fun k _ ↦ by split_ifs <;> [exact hg k; exact one_pos])

/-- The PC matrix reconstructed from `n - 1` principal generators is consistent
(`main.tex:346, 383`). -/
theorem ofPrincipalGenerators_isConsistent (n : ℕ) (g : Fin (n - 1) → ℝ) (hg : ∀ i, 0 < g i) :
    (ofPrincipalGenerators n g hg).IsConsistent :=
  ofWeights_isConsistent _ _

/-- The superdiagonal entries `(i, i + 1)` of `ofPrincipalGenerators n g hg` recover `g i`
(`main.tex:346, 383`). -/
theorem ofPrincipalGenerators_superdiag (n : ℕ) (g : Fin (n - 1) → ℝ) (hg : ∀ i, 0 < g i)
    (i : Fin (n - 1)) :
    (ofPrincipalGenerators n g hg).entry
      ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ = g i := by
  simp only [ofPrincipalGenerators, ofWeights_entry]
  have hden_pos :
      0 < ∏ k : Fin (n - 1), if i.val + 1 ≤ k.val then g k else (1 : ℝ) :=
    Finset.prod_pos fun k _ ↦ by split_ifs <;> [exact hg k; exact one_pos]
  rw [div_eq_iff hden_pos.ne']
  have hmul :
      g i * (∏ k : Fin (n - 1), if i.val + 1 ≤ k.val then g k else (1 : ℝ)) =
      ∏ k : Fin (n - 1),
        (if k = i then g i else (1 : ℝ)) * (if i.val + 1 ≤ k.val then g k else (1 : ℝ)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i (fun _ ↦ g i)]
    simp
  rw [hmul]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  by_cases hki : k = i
  · subst hki
    have hnot : ¬ (k.val + 1 ≤ k.val) := by omega
    simp [hnot]
  · have hiff : (i.val ≤ k.val) ↔ (i.val + 1 ≤ k.val) := by
      have hne : k.val ≠ i.val := fun h ↦ hki (Fin.ext h)
      omega
    simp [hki, hiff]

/-- A consistent `n × n` PC matrix is uniquely determined by its `n - 1` superdiagonal
principal generators `m_{i, i+1}` (`main.tex:346, 383`). -/
theorem eq_ofPrincipalGenerators_of_isConsistent (M : PairwiseComparisonMatrix n)
    (hM : M.IsConsistent) (g : Fin (n - 1) → ℝ) (hg : ∀ i, 0 < g i)
    (hgen : ∀ i : Fin (n - 1), M.entry ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ = g i) :
    M = ofPrincipalGenerators n g hg := by
  have hM_all := (isConsistent_iff_all M).mp hM
  have hP_all := (isConsistent_iff_all (ofPrincipalGenerators n g hg)).mp
    (ofPrincipalGenerators_isConsistent n g hg)
  have hstep : ∀ d : ℕ, ∀ i j : Fin n, j.val = i.val + d →
      M.entry i j = (ofPrincipalGenerators n g hg).entry i j := by
    intro d
    induction d with
    | zero =>
      intro i j hij
      have heq : i = j := Fin.ext (by omega)
      subst heq
      rw [M.diag_one, (ofPrincipalGenerators n g hg).diag_one]
    | succ d ih =>
      intro i j hij
      have hidx_lt : i.val + d < n - 1 := by omega
      let idx : Fin (n - 1) := ⟨i.val + d, hidx_lt⟩
      let m : Fin n := ⟨idx.val, by omega⟩
      have hj_eq : j = ⟨idx.val + 1, by omega⟩ := Fin.ext (by simp [idx]; omega)
      have h1 : M.entry i m = (ofPrincipalGenerators n g hg).entry i m := ih i m rfl
      have h2 : M.entry m j = (ofPrincipalGenerators n g hg).entry m j := by
        rw [hj_eq]
        exact (hgen idx).trans (ofPrincipalGenerators_superdiag n g hg idx).symm
      rw [hM_all i m j, hP_all i m j, h1, h2]
  ext i j
  rcases le_total i.val j.val with hij | hji
  · exact hstep (j.val - i.val) i j (by omega)
  · rw [M.reciprocal j i, (ofPrincipalGenerators n g hg).reciprocal j i,
      hstep (i.val - j.val) j i (by omega)]

/-- Concrete non-degenerate witness for `PairwiseComparisonMatrix 3`, `IsConsistent`, and
reconstruction from `n - 1 = 2` principal generators `(2, 3)`: the consistent matrix with
triad `(2, 6, 3)` is distinct from `constOne 3` and is uniquely recovered from its
superdiagonal entries `m_{01} = 2` and `m_{12} = 3` (`main.tex:190-195, 346, 383`). -/
theorem nonvacuity_consistent_pc_matrix_3x3 :
    ∃ M : PairwiseComparisonMatrix 3,
      M.IsConsistent ∧ M.entry 0 1 = 2 ∧ M.entry 1 2 = 3 ∧ M.entry 0 2 = 6 ∧
      M ≠ constOne 3 := by
  let g : Fin (3 - 1) → ℝ := fun i ↦ if i.val = 0 then 2 else 3
  have hg : ∀ i, 0 < g i := fun i ↦ by
    dsimp only [g]
    split_ifs <;> norm_num
  let M := ofPrincipalGenerators 3 g hg
  have hM : M.IsConsistent := ofPrincipalGenerators_isConsistent 3 g hg
  have h01 : M.entry 0 1 = 2 := by
    simpa [M, g] using ofPrincipalGenerators_superdiag 3 g hg ⟨0, by decide⟩
  have h12 : M.entry 1 2 = 3 := by
    simpa [M, g] using ofPrincipalGenerators_superdiag 3 g hg ⟨1, by decide⟩
  have h02 : M.entry 0 2 = 6 := by
    have hmul := hM 0 1 2 (by decide) (by decide)
    rw [hmul, h01, h12]
    norm_num
  refine ⟨M, hM, h01, h12, h02, ?_⟩
  intro heq
  have h1 : M.entry 0 1 = 1 := by rw [heq, constOne_entry]
  linarith

end PairwiseComparisonMatrix

/-! ### Positive multiplicative triads (`main.tex:122, 176-195`) -/

/-- A positive multiplicative triad `(x, y, z)` with `x, y, z > 0`, representing the three
upper-triangular entries `(m_{ij}, m_{ik}, m_{jk})` of a `3 × 3` PC matrix
(`main.tex:176-195`). -/
@[ext]
structure PosTriad where
  /-- First comparison ratio `x = A / B`. -/
  x : ℝ
  /-- Middle comparison ratio `y = A / C`. -/
  y : ℝ
  /-- Third comparison ratio `z = B / C`. -/
  z : ℝ
  /-- Positivity of `x`. -/
  hx : 0 < x
  /-- Positivity of `y`. -/
  hy : 0 < y
  /-- Positivity of `z`. -/
  hz : 0 < z

namespace PosTriad

/-- The unit consistent triad `(1, 1, 1)`. -/
def one : PosTriad where
  x := 1
  y := 1
  z := 1
  hx := one_pos
  hy := one_pos
  hz := one_pos

instance : Inhabited PosTriad := ⟨one⟩

/-- A triad `(x, y, z)` is consistent if its middle entry equals the product of the outer
entries: `y = x * z` (`main.tex:122, 195`). -/
def IsConsistent (t : PosTriad) : Prop := t.y = t.x * t.z

/-- Characterization of triad consistency (`main.tex:122, 195`). -/
theorem isConsistent_iff (t : PosTriad) : t.IsConsistent ↔ t.y = t.x * t.z :=
  Iff.rfl

/-- The unit triad `(1, 1, 1)` is consistent. -/
theorem one_isConsistent : one.IsConsistent := by
  simp [IsConsistent, one]

/-- Consistency of `(x, y, z)` is equivalent to `z = y / x` (`main.tex:122`). -/
theorem isConsistent_iff_z_eq (t : PosTriad) : t.IsConsistent ↔ t.z = t.y / t.x := by
  rw [IsConsistent, eq_div_iff t.hx.ne', eq_comm, mul_comm]

/-- Consistency of `(x, y, z)` is equivalent to `x = y / z` (`main.tex:122`). -/
theorem isConsistent_iff_x_eq (t : PosTriad) : t.IsConsistent ↔ t.x = t.y / t.z := by
  rw [IsConsistent, eq_div_iff t.hz.ne', eq_comm]

/-- The triad `(A / B, A / C, B / C)` formed by exact ratios of three positive quantities
`A, B, C > 0` (`main.tex:122, 261`). -/
noncomputable def ofRatios (A B C : ℝ) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) : PosTriad where
  x := A / B
  y := A / C
  z := B / C
  hx := div_pos hA hB
  hy := div_pos hA hC
  hz := div_pos hB hC

/-- Every triad of exact positive ratios `(A / B, A / C, B / C)` is consistent
(`main.tex:122`). -/
theorem ofRatios_isConsistent (A B C : ℝ) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    (ofRatios A B C hA hB hC).IsConsistent := by
  simp only [IsConsistent, ofRatios]
  have hB' := hB.ne'
  field_simp [hB']

/-- Underlying real triple `(x, y, z) ∈ ℝ³`. -/
def toRealTriple (t : PosTriad) : ℝ × ℝ × ℝ := (t.x, t.y, t.z)

@[simp]
theorem toRealTriple_fst (t : PosTriad) : t.toRealTriple.1 = t.x := by rfl

@[simp]
theorem toRealTriple_snd_fst (t : PosTriad) : t.toRealTriple.2.1 = t.y := by rfl

@[simp]
theorem toRealTriple_snd_snd (t : PosTriad) : t.toRealTriple.2.2 = t.z := by rfl

/-- Underlying triple in the multiplicative group `{r : ℝ // 0 < r}` of positive reals. -/
def toPosTriple (t : PosTriad) :
    { r : ℝ // 0 < r } × { r : ℝ // 0 < r } × { r : ℝ // 0 < r } :=
  (⟨t.x, t.hx⟩, ⟨t.y, t.hy⟩, ⟨t.z, t.hz⟩)

/-- The `3 × 3` pairwise comparison matrix generated by a triad `(x, y, z)`:
`[[1, x, y], [1/x, 1, z], [1/y, 1/z, 1]]` (`main.tex:176-184, 254-259`). -/
noncomputable def toPCMatrix (t : PosTriad) : PairwiseComparisonMatrix 3 where
  entry := Matrix.of fun i j : Fin 3 ↦
    match i.val, j.val with
    | 0, 0 => 1
    | 0, 1 => t.x
    | 0, 2 => t.y
    | 1, 0 => t.x⁻¹
    | 1, 1 => 1
    | 1, 2 => t.z
    | 2, 0 => t.y⁻¹
    | 2, 1 => t.z⁻¹
    | _, _ => 1
  pos i j := by
    fin_cases i <;> fin_cases j <;>
      simp [t.hx, t.hy, t.hz, inv_pos.mpr t.hx, inv_pos.mpr t.hy, inv_pos.mpr t.hz]
  diag_one i := by
    fin_cases i <;> rfl
  reciprocal i j := by
    fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem toPCMatrix_entry_01 (t : PosTriad) : t.toPCMatrix.entry 0 1 = t.x := by rfl

@[simp]
theorem toPCMatrix_entry_02 (t : PosTriad) : t.toPCMatrix.entry 0 2 = t.y := by rfl

@[simp]
theorem toPCMatrix_entry_12 (t : PosTriad) : t.toPCMatrix.entry 1 2 = t.z := by rfl

/-- Extract the generating triad `(m_{01}, m_{02}, m_{12})` from a `3 × 3` PC matrix
(`main.tex:183-184`). -/
def ofPCMatrix3 (M : PairwiseComparisonMatrix 3) : PosTriad where
  x := M.entry 0 1
  y := M.entry 0 2
  z := M.entry 1 2
  hx := M.pos 0 1
  hy := M.pos 0 2
  hz := M.pos 1 2

@[simp]
theorem ofPCMatrix3_toPCMatrix (t : PosTriad) : ofPCMatrix3 t.toPCMatrix = t := by
  ext <;> rfl

@[simp]
theorem toPCMatrix_ofPCMatrix3 (M : PairwiseComparisonMatrix 3) :
    (ofPCMatrix3 M).toPCMatrix = M := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact (M.diag_one 0).symm
  · rfl
  · rfl
  · exact (M.reciprocal 0 1).symm
  · exact (M.diag_one 1).symm
  · rfl
  · exact (M.reciprocal 0 2).symm
  · exact (M.reciprocal 1 2).symm
  · exact (M.diag_one 2).symm

/-- A `3 × 3` PC matrix generated by a triad `t` is consistent if and only if `t` is
consistent (`main.tex:190-195`). -/
theorem toPCMatrix_isConsistent_iff (t : PosTriad) :
    t.toPCMatrix.IsConsistent ↔ t.IsConsistent := by
  constructor
  · intro h
    exact h 0 1 2 (by decide) (by decide)
  · intro h i j k hij hjk
    have hi : i = 0 := by omega
    have hj : j = 1 := by omega
    have hk : k = 2 := by omega
    subst hi hj hk
    exact h

end PosTriad

/-! ### Group-valued inconsistency indicator maps (`main.tex:157-167, 275-279`) -/

/-- A `G`-distance-based inconsistency indicator map on a group `X` with values in a
partially ordered monoid `G`, formalizing Definition 3.6 of Koczkodaj–Szybowski–Wajch [KSW]
as quoted in `main.tex:157-167`. -/
@[ext]
structure GInconsistencyIndicator (X G : Type*) [Group X] [Monoid G] [PartialOrder G] where
  /-- Evaluation of the indicator map `T : X³ → G`. -/
  toFun : X → X → X → G
  /-- Axiom (i): `T(a, b, c) = 1_G ↔ a * c = b`. -/
  eq_one_iff : ∀ a b c : X, toFun a b c = 1 ↔ a * c = b
  /-- Axiom (ii): `T(a, b, c) = T(b, a * c, 1)`. -/
  swap_one : ∀ a b c : X, toFun a b c = toFun b (a * c) 1
  /-- Axiom (iii): `T(a, d * e, c) ≤ T(a, b, c) * T(d, b, e)`. -/
  triangle : ∀ a b c d e : X, toFun a (d * e) c ≤ toFun a b c * toFun d b e

/-- A `G`-valued metric `d_G : X × X → G` into a partially ordered monoid `G`, matching the
distance framework of Cavallo–D'Apuzzo [CD] Definition 6.1 (eq. (6.2), `main.tex:275-279`). -/
@[ext]
structure GMetric (X G : Type*) [Monoid G] [PartialOrder G] where
  /-- The `G`-valued distance function `d_G(x, y)`. -/
  dist : X → X → G
  /-- Identity of indiscernibles: `d_G(x, y) = 1_G ↔ x = y`. -/
  dist_eq_one_iff : ∀ x y : X, dist x y = 1 ↔ x = y
  /-- Symmetry: `d_G(x, y) = d_G(y, x)`. -/
  dist_comm : ∀ x y : X, dist x y = dist y x
  /-- Multiplicative triangle inequality: `d_G(x, z) ≤ d_G(x, y) * d_G(y, z)`. -/
  dist_triangle : ∀ x y z : X, dist x z ≤ dist x y * dist y z

/-- Every `G`-inconsistency indicator map `T` on a group `X` induces a `G`-metric
`d(x, y) = T(x, y, 1)`. -/
def GInconsistencyIndicator.toGMetric {X G : Type*} [Group X] [Monoid G] [PartialOrder G]
    (T : GInconsistencyIndicator X G) : GMetric X G where
  dist x y := T.toFun x y 1
  dist_eq_one_iff x y := by
    rw [T.eq_one_iff, mul_one]
  dist_comm x y := by
    rw [T.swap_one x y 1, mul_one]
  dist_triangle x y z := by
    have hcomm : T.toFun z y 1 = T.toFun y z 1 := by
      rw [T.swap_one z y 1, mul_one]
    simpa only [mul_one, hcomm] using T.triangle x y 1 z 1

/-- Every `G`-metric `d` on a group `X` defines a `G`-inconsistency indicator map
`T(a, b, c) = d(b, a * c)` (Definition 6.1 eq. (6.2) of [CD], `main.tex:275-279`). -/
def GMetric.toGInconsistencyIndicator {X G : Type*} [Group X] [Monoid G] [PartialOrder G]
    (d : GMetric X G) : GInconsistencyIndicator X G where
  toFun a b c := d.dist b (a * c)
  eq_one_iff a b c := by
    rw [d.dist_eq_one_iff, eq_comm]
  swap_one a b c := by
    rw [mul_one, d.dist_comm]
  triangle a b c d' e := by
    rw [d.dist_comm (d' * e) (a * c)]
    calc
      d.dist (a * c) (d' * e) ≤ d.dist (a * c) b * d.dist b (d' * e) :=
        d.dist_triangle (a * c) b (d' * e)
      _ = d.dist b (a * c) * d.dist b (d' * e) := by rw [d.dist_comm (a * c) b]

/-- Evaluation of the indicator induced by a `G`-metric: `T(a, b, c) = d(b, a * c)`. -/
@[simp]
theorem GMetric.toGInconsistencyIndicator_toFun {X G : Type*}
    [Group X] [Monoid G] [PartialOrder G] (d : GMetric X G) (a b c : X) :
    d.toGInconsistencyIndicator.toFun a b c = d.dist b (a * c) := by
  rfl

/-- Every `G`-inconsistency indicator map satisfies `T(a, b, c) = d(b, a * c)` for its
induced `G`-metric `d(x, y) = T(x, y, 1)`, matching [CD] eq. (6.2) (`main.tex:277`). -/
theorem GInconsistencyIndicator.toFun_eq_toGMetric_dist {X G : Type*}
    [Group X] [Monoid G] [PartialOrder G] (T : GInconsistencyIndicator X G) (a b c : X) :
    T.toFun a b c = T.toGMetric.dist b (a * c) :=
  T.swap_one a b c

@[simp]
theorem GInconsistencyIndicator.toGMetric_toGInconsistencyIndicator {X G : Type*}
    [Group X] [Monoid G] [PartialOrder G] (T : GInconsistencyIndicator X G) :
    T.toGMetric.toGInconsistencyIndicator = T := by
  ext a b c
  exact (T.swap_one a b c).symm

@[simp]
theorem GMetric.toGInconsistencyIndicator_toGMetric {X G : Type*}
    [Group X] [Monoid G] [PartialOrder G] (d : GMetric X G) :
    d.toGInconsistencyIndicator.toGMetric = d := by
  ext x y
  simp [GInconsistencyIndicator.toGMetric, GMetric.toGInconsistencyIndicator, d.dist_comm]

/-! ### Unnormalized distance, relative error, Koczkodaj indicator, and `T_n` -/

/-- The unnormalized Euclidean discrepancy `d(y, x * z) = |y - x * z|` of a multiplicative
triad `(x, y, z)` (`main.tex:203, 215, 227, 244, 271`). -/
def euclideanDiscrepancy (x y z : ℝ) : ℝ := |y - x * z|

/-- Nonnegativity of `euclideanDiscrepancy`. -/
theorem euclideanDiscrepancy_nonneg (x y z : ℝ) : 0 ≤ euclideanDiscrepancy x y z :=
  abs_nonneg _

/-- Exact formula for `euclideanDiscrepancy` when `x * z ≤ y`. -/
theorem euclideanDiscrepancy_of_le {x y z : ℝ} (h : x * z ≤ y) :
    euclideanDiscrepancy x y z = y - x * z :=
  abs_of_nonneg (sub_nonneg.mpr h)

/-- Exact formula for `euclideanDiscrepancy` when `y ≤ x * z`. -/
theorem euclideanDiscrepancy_of_ge {x y z : ℝ} (h : y ≤ x * z) :
    euclideanDiscrepancy x y z = x * z - y := by
  rw [euclideanDiscrepancy, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]

/-- `euclideanDiscrepancy` vanishes if and only if `y = x * z`. -/
theorem euclideanDiscrepancy_eq_zero_iff (x y z : ℝ) :
    euclideanDiscrepancy x y z = 0 ↔ y = x * z := by
  simp [euclideanDiscrepancy, sub_eq_zero]

/-- The additive discrepancy `|y - (x + z)|` of an additive pairwise comparison triad
`(x, y, z)` (`main.tex:281-289`). -/
def additiveDiscrepancy (x y z : ℝ) : ℝ := |y - (x + z)|

/-- Exact formula for `additiveDiscrepancy` when `x + z ≤ y`. -/
theorem additiveDiscrepancy_of_le {x y z : ℝ} (h : x + z ≤ y) :
    additiveDiscrepancy x y z = y - (x + z) :=
  abs_of_nonneg (sub_nonneg.mpr h)

/-- `additiveDiscrepancy` vanishes if and only if `y = x + z`. -/
theorem additiveDiscrepancy_eq_zero_iff (x y z : ℝ) :
    additiveDiscrepancy x y z = 0 ↔ y = x + z := by
  simp [additiveDiscrepancy, sub_eq_zero]

/-- The relative error `η = |(y - y_approx) / y|` with respect to `y`
(`main.tex:205-208`, eq. (3)). -/
noncomputable def relativeError (y yApprox : ℝ) : ℝ := |(y - yApprox) / y|

/-- Relative error formula when `0 < y` and `yApprox ≤ y`. -/
theorem relativeError_of_le {y yApprox : ℝ} (hy : 0 < y) (h : yApprox ≤ y) :
    relativeError y yApprox = (y - yApprox) / y :=
  abs_of_nonneg (div_nonneg (sub_nonneg.mpr h) hy.le)

/-- Relative error equals `|y - yApprox| / y` whenever `0 < y`. -/
theorem relativeError_eq_abs_div {y yApprox : ℝ} (hy : 0 < y) :
    relativeError y yApprox = |y - yApprox| / y := by
  rw [relativeError, abs_div, abs_of_pos hy]

/-- The relative error `|(y - y_approx) / y_approx|` with respect to `y_approx`, as used
in the stick-ratio illustration in `main.tex:244`. -/
noncomputable def relativeErrorApprox (y yApprox : ℝ) : ℝ := |(y - yApprox) / yApprox|

/-- Formula for `relativeErrorApprox` when `0 < yApprox` and `yApprox ≤ y`. -/
theorem relativeErrorApprox_of_le {y yApprox : ℝ} (hpos : 0 < yApprox) (h : yApprox ≤ y) :
    relativeErrorApprox y yApprox = (y - yApprox) / yApprox :=
  abs_of_nonneg (div_nonneg (sub_nonneg.mpr h) hpos.le)

/-- Koczkodaj's normalized inconsistency indicator for a positive triad `(x, y, z)`:
`Kii(x, y, z) = 1 - min(y / (x * z), (x * z) / y)`
(`main.tex:291, 342, 364-366`, eq. (7)). -/
noncomputable def kii (x y z : ℝ) : ℝ := 1 - min (y / (x * z)) (x * z / y)

/-- Explicit formula for `kii` when `x * z ≤ y` and `x, y, z > 0`. -/
theorem kii_of_mul_le {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (h : x * z ≤ y) :
    kii x y z = 1 - x * z / y := by
  have hxz : 0 < x * z := mul_pos hx hz
  have hle : x * z / y ≤ y / (x * z) := by
    rw [div_le_div_iff₀ hy hxz]
    nlinarith
  rw [kii, min_eq_right hle]

/-- Explicit formula for `kii` when `y ≤ x * z` and `x, y, z > 0`. -/
theorem kii_of_le_mul {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (h : y ≤ x * z) :
    kii x y z = 1 - y / (x * z) := by
  have hxz : 0 < x * z := mul_pos hx hz
  have hle : y / (x * z) ≤ x * z / y := by
    rw [div_le_div_iff₀ hxz hy]
    nlinarith
  rw [kii, min_eq_left hle]

/-- Koczkodaj's normalized inconsistency indicator evaluated on a `PosTriad`. -/
noncomputable def PosTriad.kii (t : PosTriad) : ℝ :=
  Papers.arxiv_1702_07205.kii t.x t.y t.z

/-- Evaluation of `PosTriad.kii` in terms of `kii`. -/
theorem PosTriad.kii_eq (t : PosTriad) : t.kii = Papers.arxiv_1702_07205.kii t.x t.y t.z := by
  rfl

/-- The discrete `0-1` inconsistency indicator taking value `0` on consistent triads and `1`
on inconsistent triads (`main.tex:342`). -/
noncomputable def zeroOneIndicator (t : PosTriad) : ℝ := by
  classical
  exact if t.IsConsistent then 0 else 1

/-- The `0-1` indicator vanishes on consistent triads (`main.tex:342`). -/
theorem zeroOneIndicator_of_isConsistent {t : PosTriad} (h : t.IsConsistent) :
    zeroOneIndicator t = 0 := by
  classical
  simp [zeroOneIndicator, h]

/-- The `0-1` indicator equals `1` on inconsistent triads (`main.tex:342`). -/
theorem zeroOneIndicator_of_not_isConsistent {t : PosTriad} (h : ¬ t.IsConsistent) :
    zeroOneIndicator t = 1 := by
  classical
  simp [zeroOneIndicator, h]

/-- The counterexample sequence of positive triads
`T_n(x, c) = (x^n, x^(2n) + c, x^n)` for `x > 1`, `c > 0`, and `n : ℕ`
(`main.tex:197-201`, eq. (2) for `c = 1`, and `main.tex:244` for general `c > 0`). -/
def counterexampleTriad (x c : ℝ) (hx : 1 < x) (hc : 0 < c) (n : ℕ) : PosTriad where
  x := x ^ n
  y := x ^ (2 * n) + c
  z := x ^ n
  hx := pow_pos (by linarith) n
  hy := by
    have hpow : 0 < x ^ (2 * n) := pow_pos (by linarith) (2 * n)
    linarith
  hz := pow_pos (by linarith) n

@[simp]
theorem counterexampleTriad_x (x c : ℝ) (hx : 1 < x) (hc : 0 < c) (n : ℕ) :
    (counterexampleTriad x c hx hc n).x = x ^ n := by rfl

@[simp]
theorem counterexampleTriad_y (x c : ℝ) (hx : 1 < x) (hc : 0 < c) (n : ℕ) :
    (counterexampleTriad x c hx hc n).y = x ^ (2 * n) + c := by rfl

@[simp]
theorem counterexampleTriad_z (x c : ℝ) (hx : 1 < x) (hc : 0 < c) (n : ℕ) :
    (counterexampleTriad x c hx hc n).z = x ^ n := by rfl

end Papers.arxiv_1702_07205
