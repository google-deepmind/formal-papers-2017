module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Curtis Bright, "A New Form of Williamson's
   Product Theorem", arXiv:1711.07056v1, https://arxiv.org/abs/1711.07056v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied.
   See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.Williamson
public import PaperLib.Combinatorics.HadamardMatrix.PlugIn

/-!
# Williamson Matrices, Williamson Sequences, and `2`-Compression (`arXiv:1711.07056v1`)

Core definitions, canonical carrier bridges (`Matrix.IsWilliamsonCirculant`,
`Matrix.IsWilliamsonSeq`, `Matrix.IsSymmSeq`, `Matrix.seqCompress`), `2`-compression, and
non-degenerate odd- and even-order witnesses for Curtis Bright, *A New Form of Williamson's Product
Theorem* (`arXiv:1711.07056v1`, `williamson-product-theorem.tex`), proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_1711_07056.IsPmOneSeq`: sequences `Fin n → ℤ` with entries in `{1, -1}`.
* `Papers.arxiv_1711_07056.isWilliamsonCirculant_iff_symm_rowCirculant_pmOne_sum_sq` and
  `Papers.arxiv_1711_07056.isWilliamsonCirculant_iff_symm_circulant_pmOne_sum_sq`:
  exact characterizations of `Matrix.IsWilliamsonCirculant` matching the paper's definition.
* `Papers.arxiv_1711_07056.isWilliamsonSeq_iff_rowCirculant_sum_sq` and
  `Papers.arxiv_1711_07056.isWilliamsonCirculant_rowCirculant_iff`:
  exact equivalence between `Matrix.IsWilliamsonSeq` and the circulant sum-of-squares condition.
* `Papers.arxiv_1711_07056.twoCompression` and `Papers.arxiv_1711_07056.IsTwoCompression`:
  the `2`-compression `a'_i = a_i + a_{i+m}` (`0 ≤ i < m`) built on `Matrix.seqCompress`.
* `Papers.arxiv_1711_07056.isWilliamsonSeq_five` and
  `Papers.arxiv_1711_07056.isWilliamsonSeq_six`: explicit odd-order (`n = 5`) and
  even-order (`n = 6`, four distinct sequences with non-scalar squares) Williamson sequences.

## Source correspondence

* Williamson matrices (`williamson-product-theorem.tex` lines 62–65):
  `isWilliamsonCirculant_iff_symm_rowCirculant_pmOne_sum_sq`,
  `isWilliamsonCirculant_iff_symm_circulant_pmOne_sum_sq`,
  `exists_rowCirculant_iff_exists_circulant_of_isSymm`.
* Williamson sequences (`williamson-product-theorem.tex` lines 69–74):
  `IsPmOneSeq`, `isWilliamsonSeq_iff_rowCirculant_sum_sq`,
  `isWilliamsonCirculant_rowCirculant_iff`, `exists_isWilliamsonSeq_of_isWilliamsonCirculant`.
* `2`-compression (`williamson-product-theorem.tex` lines 125–128):
  `seqCompress_two_apply`, `twoCompression`, `twoCompression_eq_seqCompress`, `IsTwoCompression`.
-/

public section

namespace Papers.arxiv_1711_07056

open Matrix

/-! ### `±1` sequences and circulant-symmetric sequences -/

/-- A sequence `x : Fin n → ℤ` has `±1` entries if `x i = 1` or `x i = -1` for every `i`. -/
def IsPmOneSeq {n : ℕ} (x : Fin n → ℤ) : Prop :=
  ∀ i : Fin n, x i = 1 ∨ x i = -1

/-- Definitional unfolding lemma for `IsPmOneSeq`. -/
theorem isPmOneSeq_def {n : ℕ} (x : Fin n → ℤ) :
    IsPmOneSeq x = (∀ i : Fin n, x i = 1 ∨ x i = -1) := by rfl

@[simp, grind =]
theorem isPmOneSeq_iff {n : ℕ} {x : Fin n → ℤ} :
    IsPmOneSeq x ↔ ∀ i : Fin n, x i = 1 ∨ x i = -1 := Iff.rfl

/-- Every entry of a `±1` sequence squares to `1`. -/
theorem IsPmOneSeq.sq_eq_one {n : ℕ} {x : Fin n → ℤ} (hx : IsPmOneSeq x) (i : Fin n) :
    x i ^ 2 = 1 := by
  rcases hx i with h | h <;> simp [h]

/-- Every entry of a `±1` sequence satisfies `x i * x i = 1`. -/
theorem IsPmOneSeq.mul_self_eq_one {n : ℕ} {x : Fin n → ℤ} (hx : IsPmOneSeq x) (i : Fin n) :
    x i * x i = 1 := by
  rcases hx i with h | h <;> simp [h]

/-- Every entry of a `±1` sequence is nonzero. -/
theorem IsPmOneSeq.ne_zero {n : ℕ} {x : Fin n → ℤ} (hx : IsPmOneSeq x) (i : Fin n) :
    x i ≠ 0 := by
  rcases hx i with h | h <;> omega

/-- The row-circulant matrix `rowCirculant x` has `±1` entries if and only if `x` is a `±1`
sequence. -/
theorem rowCirculant_pmOne_iff {n : ℕ} {x : Fin n → ℤ} :
    (∀ i j : Fin n, rowCirculant x i j = 1 ∨ rowCirculant x i j = -1) ↔ IsPmOneSeq x := by
  constructor
  · intro h j
    cases n with
    | zero => exact Fin.elim0 j
    | succ m =>
      have h0 := h 0 j
      simpa [rowCirculant_apply] using h0
  · intro hx i j
    simpa [rowCirculant_apply] using hx (j - i)

/-- `rowCirculant x` is a `±1`-matrix (`Matrix.IsPmOne`) if and only if `x` is a `±1`
sequence. -/
theorem rowCirculant_isPmOne_iff {n : ℕ} {x : Fin n → ℤ} :
    (rowCirculant x).IsPmOne ↔ IsPmOneSeq x := by
  rw [Matrix.isPmOne_iff, rowCirculant_pmOne_iff]

/-- `circulant x` is a symmetric matrix if and only if `x` satisfies `Matrix.IsSymmSeq`. -/
theorem circulant_isSymm_iff_isSymmSeq {n : ℕ} {x : Fin n → ℤ} :
    (circulant x).IsSymm ↔ Matrix.IsSymmSeq x := by
  rw [Matrix.Fin.circulant_isSymm_iff, Matrix.isSymmSeq_iff]

/-- For a symmetric sequence `x`, `rowCirculant x` coincides with `circulant x`. -/
theorem isSymmSeq_rowCirculant_eq_circulant {n : ℕ} {x : Fin n → ℤ}
    (hx : Matrix.IsSymmSeq x) :
    rowCirculant x = circulant x := by
  have hsymm : (circulant x).IsSymm := circulant_isSymm_iff_isSymmSeq.mpr hx
  rw [rowCirculant_def, hsymm.eq]

/-- For a symmetric matrix `M`, being row-circulant is equivalent to being column-circulant. -/
theorem exists_rowCirculant_iff_exists_circulant_of_isSymm {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℤ} (hM : M.IsSymm) :
    (∃ a : Fin n → ℤ, M = rowCirculant a) ↔ ∃ a : Fin n → ℤ, M = circulant a := by
  constructor
  · rintro ⟨a, rfl⟩
    have ha : Matrix.IsSymmSeq a := (Matrix.isSymm_rowCirculant_iff_isSymmSeq a).mp hM
    exact ⟨a, isSymmSeq_rowCirculant_eq_circulant ha⟩
  · rintro ⟨a, rfl⟩
    have ha : Matrix.IsSymmSeq a := circulant_isSymm_iff_isSymmSeq.mp hM
    exact ⟨a, (isSymmSeq_rowCirculant_eq_circulant ha).symm⟩

/-! ### Canonical bridges for Williamson matrices and Williamson sequences -/

/-- Exact characterization of `Matrix.IsWilliamsonCirculant A B C D` matching the paper's
definition: symmetric, row-circulant, `±1` matrices with `A^2 + B^2 + C^2 + D^2 = 4n I_n`. -/
theorem isWilliamsonCirculant_iff_symm_rowCirculant_pmOne_sum_sq {n : ℕ}
    {A B C D : Matrix (Fin n) (Fin n) ℤ} :
    Matrix.IsWilliamsonCirculant A B C D ↔
      A.IsSymm ∧ B.IsSymm ∧ C.IsSymm ∧ D.IsSymm ∧
      (∃ a : Fin n → ℤ, A = rowCirculant a) ∧
      (∃ b : Fin n → ℤ, B = rowCirculant b) ∧
      (∃ c : Fin n → ℤ, C = rowCirculant c) ∧
      (∃ d : Fin n → ℤ, D = rowCirculant d) ∧
      A.IsPmOne ∧ B.IsPmOne ∧ C.IsPmOne ∧ D.IsPmOne ∧
      A ^ 2 + B ^ 2 + C ^ 2 + D ^ 2 = (4 * (n : ℤ)) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
  rw [Matrix.isWilliamsonCirculant_iff, Matrix.isWilliamsonQuadruple_iff]
  simp only [Matrix.isPmOne_iff]
  constructor
  · rintro ⟨⟨hA1, hB1, hC1, hD1, hAs, hBs, hCs, hDs, _, _, _, _, _, _, hsq⟩,
      a, b, c, d, ha, hb, hc, hd⟩
    exact ⟨hAs, hBs, hCs, hDs, ⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩,
      hA1, hB1, hC1, hD1, hsq⟩
  · rintro ⟨hAs, hBs, hCs, hDs, ⟨a, rfl⟩, ⟨b, rfl⟩, ⟨c, rfl⟩, ⟨d, rfl⟩,
      hA1, hB1, hC1, hD1, hsq⟩
    refine ⟨⟨hA1, hB1, hC1, hD1, hAs, hBs, hCs, hDs,
      rowCirculant_mul_comm a b, rowCirculant_mul_comm a c, rowCirculant_mul_comm a d,
      rowCirculant_mul_comm b c, rowCirculant_mul_comm b d, rowCirculant_mul_comm c d,
      hsq⟩, a, b, c, d, rfl, rfl, rfl, rfl⟩

/-- Equivalent characterization of `Matrix.IsWilliamsonCirculant` using `Matrix.circulant`. -/
theorem isWilliamsonCirculant_iff_symm_circulant_pmOne_sum_sq {n : ℕ}
    {A B C D : Matrix (Fin n) (Fin n) ℤ} :
    Matrix.IsWilliamsonCirculant A B C D ↔
      A.IsSymm ∧ B.IsSymm ∧ C.IsSymm ∧ D.IsSymm ∧
      (∃ a : Fin n → ℤ, A = circulant a) ∧
      (∃ b : Fin n → ℤ, B = circulant b) ∧
      (∃ c : Fin n → ℤ, C = circulant c) ∧
      (∃ d : Fin n → ℤ, D = circulant d) ∧
      A.IsPmOne ∧ B.IsPmOne ∧ C.IsPmOne ∧ D.IsPmOne ∧
      A ^ 2 + B ^ 2 + C ^ 2 + D ^ 2 = (4 * (n : ℤ)) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
  rw [isWilliamsonCirculant_iff_symm_rowCirculant_pmOne_sum_sq]
  constructor
  · rintro ⟨hAs, hBs, hCs, hDs, ha, hb, hc, hd, hA1, hB1, hC1, hD1, hsq⟩
    exact ⟨hAs, hBs, hCs, hDs,
      (exists_rowCirculant_iff_exists_circulant_of_isSymm hAs).mp ha,
      (exists_rowCirculant_iff_exists_circulant_of_isSymm hBs).mp hb,
      (exists_rowCirculant_iff_exists_circulant_of_isSymm hCs).mp hc,
      (exists_rowCirculant_iff_exists_circulant_of_isSymm hDs).mp hd,
      hA1, hB1, hC1, hD1, hsq⟩
  · rintro ⟨hAs, hBs, hCs, hDs, ha, hb, hc, hd, hA1, hB1, hC1, hD1, hsq⟩
    exact ⟨hAs, hBs, hCs, hDs,
      (exists_rowCirculant_iff_exists_circulant_of_isSymm hAs).mpr ha,
      (exists_rowCirculant_iff_exists_circulant_of_isSymm hBs).mpr hb,
      (exists_rowCirculant_iff_exists_circulant_of_isSymm hCs).mpr hc,
      (exists_rowCirculant_iff_exists_circulant_of_isSymm hDs).mpr hd,
      hA1, hB1, hC1, hD1, hsq⟩

/-- Exact characterization of `Matrix.IsWilliamsonSeq a b c d` in terms of `±1` entries, sequence
symmetry, and the row-circulant sum-of-squares identity `A^2 + B^2 + C^2 + D^2 = 4n I_n`. -/
theorem isWilliamsonSeq_iff_rowCirculant_sum_sq {n : ℕ} {a b c d : Fin n → ℤ} :
    Matrix.IsWilliamsonSeq a b c d ↔
      IsPmOneSeq a ∧ IsPmOneSeq b ∧ IsPmOneSeq c ∧ IsPmOneSeq d ∧
      Matrix.IsSymmSeq a ∧ Matrix.IsSymmSeq b ∧ Matrix.IsSymmSeq c ∧ Matrix.IsSymmSeq d ∧
      (rowCirculant a) ^ 2 + (rowCirculant b) ^ 2 +
        (rowCirculant c) ^ 2 + (rowCirculant d) ^ 2 =
        (4 * (n : ℤ)) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
  rw [Matrix.isWilliamsonSeq_iff_isWilliamsonQuadruple_rowCirculant,
    Matrix.isWilliamsonQuadruple_iff]
  simp only [rowCirculant_pmOne_iff, Matrix.isSymm_rowCirculant_iff_isSymmSeq]
  constructor
  · rintro ⟨ha, hb, hc, hd, hsa, hsb, hsc, hsd, _, _, _, _, _, _, hsq⟩
    exact ⟨ha, hb, hc, hd, hsa, hsb, hsc, hsd, hsq⟩
  · rintro ⟨ha, hb, hc, hd, hsa, hsb, hsc, hsd, hsq⟩
    exact ⟨ha, hb, hc, hd, hsa, hsb, hsc, hsd,
      rowCirculant_mul_comm a b, rowCirculant_mul_comm a c, rowCirculant_mul_comm a d,
      rowCirculant_mul_comm b c, rowCirculant_mul_comm b d, rowCirculant_mul_comm c d, hsq⟩

/-- `rowCirculant a, rowCirculant b, rowCirculant c, rowCirculant d` form a circulant Williamson
matrix quadruple (`Matrix.IsWilliamsonCirculant`) if and only if `Matrix.IsWilliamsonSeq a b c d`.
-/
theorem isWilliamsonCirculant_rowCirculant_iff {n : ℕ} {a b c d : Fin n → ℤ} :
    Matrix.IsWilliamsonCirculant
        (rowCirculant a) (rowCirculant b) (rowCirculant c) (rowCirculant d) ↔
      Matrix.IsWilliamsonSeq a b c d := by
  rw [Matrix.isWilliamsonCirculant_iff,
    ← Matrix.isWilliamsonSeq_iff_isWilliamsonQuadruple_rowCirculant]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, a, b, c, d, rfl, rfl, rfl, rfl⟩⟩

/-- Every circulant Williamson matrix quadruple arises from a Williamson sequence quadruple. -/
theorem exists_isWilliamsonSeq_of_isWilliamsonCirculant {n : ℕ}
    {A B C D : Matrix (Fin n) (Fin n) ℤ} (hM : Matrix.IsWilliamsonCirculant A B C D) :
    ∃ a b c d : Fin n → ℤ,
      A = rowCirculant a ∧ B = rowCirculant b ∧
      C = rowCirculant c ∧ D = rowCirculant d ∧
      Matrix.IsWilliamsonSeq a b c d := by
  rw [Matrix.isWilliamsonCirculant_iff] at hM
  rcases hM with ⟨hQ, a, b, c, d, rfl, rfl, rfl, rfl⟩
  exact ⟨a, b, c, d, rfl, rfl, rfl, rfl,
    (Matrix.isWilliamsonSeq_iff_isWilliamsonQuadruple_rowCirculant a b c d).mpr hQ⟩

/-- Extracting `IsPmOneSeq` for each member of a `Matrix.IsWilliamsonSeq`. -/
theorem isPmOneSeq_of_isWilliamsonSeq {n : ℕ} {a b c d : Fin n → ℤ}
    (hW : Matrix.IsWilliamsonSeq a b c d) :
    IsPmOneSeq a ∧ IsPmOneSeq b ∧ IsPmOneSeq c ∧ IsPmOneSeq d := by
  rw [Matrix.isWilliamsonSeq_iff] at hW
  exact ⟨hW.1, hW.2.1, hW.2.2.1, hW.2.2.2.1⟩

/-- Extracting `Matrix.IsSymmSeq` for each member of a `Matrix.IsWilliamsonSeq`. -/
theorem isSymmSeq_of_isWilliamsonSeq {n : ℕ} {a b c d : Fin n → ℤ}
    (hW : Matrix.IsWilliamsonSeq a b c d) :
    Matrix.IsSymmSeq a ∧ Matrix.IsSymmSeq b ∧ Matrix.IsSymmSeq c ∧ Matrix.IsSymmSeq d := by
  rw [Matrix.isWilliamsonSeq_iff] at hW
  exact ⟨hW.2.2.2.2.1, hW.2.2.2.2.2.1, hW.2.2.2.2.2.2.1, hW.2.2.2.2.2.2.2.1⟩

/-- Extracting the row-circulant sum-of-squares identity from `Matrix.IsWilliamsonSeq`. -/
theorem rowCirculant_sum_sq_of_isWilliamsonSeq {n : ℕ} {a b c d : Fin n → ℤ}
    (hW : Matrix.IsWilliamsonSeq a b c d) :
    (rowCirculant a) ^ 2 + (rowCirculant b) ^ 2 +
      (rowCirculant c) ^ 2 + (rowCirculant d) ^ 2 =
      (4 * (n : ℤ)) • (1 : Matrix (Fin n) (Fin n) ℤ) :=
  (isWilliamsonSeq_iff_rowCirculant_sum_sq.mp hW).2.2.2.2.2.2.2.2

/-- Transporting `Matrix.IsWilliamsonSeq` along an equality of orders `hn : n = m`. -/
theorem isWilliamsonSeq_castOrder {n m : ℕ} (hn : n = m) {a b c d : Fin n → ℤ}
    (hW : Matrix.IsWilliamsonSeq a b c d) :
    Matrix.IsWilliamsonSeq (a ∘ Fin.cast hn.symm) (b ∘ Fin.cast hn.symm)
      (c ∘ Fin.cast hn.symm) (d ∘ Fin.cast hn.symm) := by
  subst hn
  exact hW

/-! ### `2`-compression via `Matrix.seqCompress` -/

/-- Entrywise evaluation of `Matrix.seqCompress` at compression factor `2`: for
`a : Fin (m * 2) → ℤ` and `i : Fin m`, `Matrix.seqCompress a i = a i + a (i + m)`. -/
theorem seqCompress_two_apply {m : ℕ} (a : Fin (m * 2) → ℤ) (i : Fin m) :
    Matrix.seqCompress (d := m) (m := 2) a i =
      a ⟨i.val, by omega⟩ + a ⟨i.val + m, by omega⟩ := by
  rw [Matrix.seqCompress_apply, Fin.sum_univ_two]
  simp

/-- The `2`-compression of a sequence `a : Fin (2 * m) → ℤ` of even length `2 * m` is the
sequence `a' : Fin m → ℤ` with entries `a' i = a i + a (i + m)` for `0 ≤ i < m`, realized via
the canonical compression operator `Matrix.seqCompress`. -/
def twoCompression {m : ℕ} (a : Fin (2 * m) → ℤ) : Fin m → ℤ :=
  Matrix.seqCompress (d := m) (m := 2) (a ∘ Fin.cast (Nat.mul_comm m 2))

/-- Definitional unfolding lemma for `twoCompression`. -/
theorem twoCompression_def {m : ℕ} (a : Fin (2 * m) → ℤ) :
    twoCompression a =
      Matrix.seqCompress (d := m) (m := 2) (a ∘ Fin.cast (Nat.mul_comm m 2)) := by rfl

/-- `twoCompression a` equals `Matrix.seqCompress` at compression factor `2`. -/
theorem twoCompression_eq_seqCompress {m : ℕ} (a : Fin (2 * m) → ℤ) :
    twoCompression a =
      Matrix.seqCompress (d := m) (m := 2) (a ∘ Fin.cast (Nat.mul_comm m 2)) :=
  twoCompression_def a

@[simp, grind =]
theorem twoCompression_apply {m : ℕ} (a : Fin (2 * m) → ℤ) (i : Fin m) :
    twoCompression a i = a ⟨i.val, by omega⟩ + a ⟨i.val + m, by omega⟩ := by
  rw [twoCompression_def, seqCompress_two_apply]
  rfl

/-- Relational form of `2`-compression for a sequence `a : Fin n → ℤ` of even length `n = 2 * m`
and compressed sequence `a' : Fin m → ℤ`: `a' i = a i + a (i + m)` for all `0 ≤ i < m`. -/
def IsTwoCompression {n m : ℕ} (hn : n = 2 * m) (a : Fin n → ℤ) (a' : Fin m → ℤ) : Prop :=
  ∀ i : Fin m, a' i = a ⟨i.val, by omega⟩ + a ⟨i.val + m, by omega⟩

/-- Definitional unfolding lemma for `IsTwoCompression`. -/
theorem isTwoCompression_def {n m : ℕ} (hn : n = 2 * m) (a : Fin n → ℤ) (a' : Fin m → ℤ) :
    IsTwoCompression hn a a' =
      (∀ i : Fin m, a' i = a ⟨i.val, by omega⟩ + a ⟨i.val + m, by omega⟩) := by rfl

@[simp, grind =]
theorem isTwoCompression_iff {n m : ℕ} {hn : n = 2 * m} {a : Fin n → ℤ} {a' : Fin m → ℤ} :
    IsTwoCompression hn a a' ↔
      ∀ i : Fin m, a' i = a ⟨i.val, by omega⟩ + a ⟨i.val + m, by omega⟩ := Iff.rfl

/-- `twoCompression a` satisfies `IsTwoCompression rfl a (twoCompression a)`. -/
theorem isTwoCompression_twoCompression {m : ℕ} (a : Fin (2 * m) → ℤ) :
    IsTwoCompression rfl a (twoCompression a) :=
  fun i ↦ twoCompression_apply a i

/-- `IsTwoCompression hn a a'` holds if and only if `a'` equals `Matrix.seqCompress` of `a`
transported to `Fin (m * 2)`. -/
theorem isTwoCompression_iff_eq_seqCompress {n m : ℕ} {hn : n = 2 * m}
    {a : Fin n → ℤ} {a' : Fin m → ℤ} :
    IsTwoCompression hn a a' ↔
      a' = Matrix.seqCompress (d := m) (m := 2) (a ∘ Fin.cast (by omega : m * 2 = n)) := by
  constructor
  · intro ha'
    ext i
    rw [ha' i, seqCompress_two_apply]
    rfl
  · intro ha' i
    rw [ha', seqCompress_two_apply]
    rfl

/-- Any sequence `a'` satisfying `IsTwoCompression hn a a'` equals `twoCompression` of the
transported sequence `a ∘ Fin.cast hn.symm`. -/
theorem isTwoCompression_eq_twoCompression_cast {n m : ℕ} {hn : n = 2 * m}
    {a : Fin n → ℤ} {a' : Fin m → ℤ} (ha' : IsTwoCompression hn a a') :
    a' = twoCompression (a ∘ Fin.cast hn.symm) := by
  subst hn
  ext i
  rw [ha' i, twoCompression_apply]
  rfl

/-! ### Non-degenerate odd- and even-order Williamson sequence witnesses -/

/-- First sequence `[1, 1, -1, -1, 1]` of an explicit odd-order (`n = 5`) Williamson sequence. -/
def williamsonFiveA : Fin 5 → ℤ := ![1, 1, -1, -1, 1]

/-- Second sequence `[1, -1, 1, 1, -1]` of an explicit odd-order (`n = 5`) Williamson sequence. -/
def williamsonFiveB : Fin 5 → ℤ := ![1, -1, 1, 1, -1]

/-- Third sequence `[1, -1, -1, -1, -1]` of an explicit odd-order (`n = 5`) Williamson sequence. -/
def williamsonFiveC : Fin 5 → ℤ := ![1, -1, -1, -1, -1]

/-- Fourth sequence `[1, -1, -1, -1, -1]` of an explicit odd-order (`n = 5`) Williamson sequence. -/
def williamsonFiveD : Fin 5 → ℤ := ![1, -1, -1, -1, -1]

/-- Explicit non-degenerate Williamson sequence of odd order `n = 5`. -/
theorem isWilliamsonSeq_five :
    Matrix.IsWilliamsonSeq williamsonFiveA williamsonFiveB williamsonFiveC williamsonFiveD := by
  rw [Matrix.isWilliamsonSeq_iff]
  simp only [Matrix.isSymmSeq_iff, Matrix.periodicAutocorrelation_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro s hs1 hs2
    fin_cases s
    · simp at hs1
    · decide
    · decide
    · simp at hs2
    · simp at hs2

/-- The individual circulant square `(rowCirculant williamsonFiveA) ^ 2` has nonzero off-diagonal
entries, witnessing a non-trivial cancellation across the four squares at `n = 5`. -/
theorem williamsonFiveA_sq_offDiag_ne_zero :
    ((rowCirculant williamsonFiveA) ^ 2) 0 1 ≠ 0 := by
  decide

/-- First sequence `[1, 1, 1, -1, 1, 1]` of an explicit even-order (`n = 6 = 2 · 3`) Williamson
sequence with four pairwise distinct members. -/
def williamsonSixA : Fin 6 → ℤ := ![1, 1, 1, -1, 1, 1]

/-- Second sequence `[1, 1, -1, 1, -1, 1]` of the `n = 6` Williamson sequence. -/
def williamsonSixB : Fin 6 → ℤ := ![1, 1, -1, 1, -1, 1]

/-- Third sequence `[1, 1, -1, -1, -1, 1]` of the `n = 6` Williamson sequence. -/
def williamsonSixC : Fin 6 → ℤ := ![1, 1, -1, -1, -1, 1]

/-- Fourth sequence `[1, -1, -1, 1, -1, -1]` of the `n = 6` Williamson sequence. -/
def williamsonSixD : Fin 6 → ℤ := ![1, -1, -1, 1, -1, -1]

/-- Explicit non-degenerate Williamson sequence of even order `n = 6 = 2 · 3`. -/
theorem isWilliamsonSeq_six :
    Matrix.IsWilliamsonSeq williamsonSixA williamsonSixB williamsonSixC williamsonSixD := by
  rw [Matrix.isWilliamsonSeq_iff]
  simp only [Matrix.isSymmSeq_iff, Matrix.periodicAutocorrelation_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro s hs1 hs2
    fin_cases s
    · simp at hs1
    · decide
    · decide
    · decide
    · simp at hs2
    · simp at hs2

/-- The four sequences in the `n = 6` witness are pairwise distinct and `(rowCirculant A)^2` has
nonzero off-diagonal entries. -/
theorem williamsonSix_distinct_and_nonScalar :
    williamsonSixA ≠ williamsonSixB ∧
    williamsonSixA ≠ williamsonSixC ∧
    williamsonSixA ≠ williamsonSixD ∧
    williamsonSixB ≠ williamsonSixC ∧
    williamsonSixB ≠ williamsonSixD ∧
    williamsonSixC ≠ williamsonSixD ∧
    ((rowCirculant williamsonSixA) ^ 2) 0 1 ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun h ↦ absurd (congrFun h 2) (by decide)
  · exact fun h ↦ absurd (congrFun h 2) (by decide)
  · exact fun h ↦ absurd (congrFun h 1) (by decide)
  · exact fun h ↦ absurd (congrFun h 3) (by decide)
  · exact fun h ↦ absurd (congrFun h 1) (by decide)
  · exact fun h ↦ absurd (congrFun h 1) (by decide)
  · simp [pow_two, Matrix.mul_apply, rowCirculant_apply, Fin.sum_univ_succ, williamsonSixA]

end Papers.arxiv_1711_07056
