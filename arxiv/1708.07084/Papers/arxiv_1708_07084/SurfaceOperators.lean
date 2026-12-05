module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bao Shou, "Symbol Invariant of Partition
   and the Construction", arXiv:1708.07084, https://arxiv.org/abs/1708.07084. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   the package README.md.
-/

public import Papers.arxiv_1708_07084.ColumnSplit
public import Papers.arxiv_1708_07084.DualMaps
public import Papers.arxiv_1708_07084.DualMapYS

import Mathlib.Tactic.IntervalCases

/-!
# $S$-Duality Maps and Symbol Decompositions for Rigid Surface Operators

This module formalizes Section 4.2 of `arXiv:1708.07084v2` on rigid semisimple and rigid unipotent
surface operators in classical Lie types $B_n$, $C_n$, and $D_n$, establishing the four-summand
even-column symbol decompositions and the symbol-preserving $S$-duality maps $WB$, $WC$, and $WD$.

## Main declarations

- **Empty partition of zero and zero-symbol identities**:
  `Papers.arxiv_1708_07084.emptyPartition`, `Papers.arxiv_1708_07084.eq_emptyPartition`,
  `Papers.arxiv_1708_07084.emptyPartition_isRigidSpecialTypeC`,
  `Papers.arxiv_1708_07084.emptyPartition_isRigidSpecialTypeD`,
  `Papers.arxiv_1708_07084.symbolC_emptyPartition`,
  `Papers.arxiv_1708_07084.symbolD_emptyPartition`,
  `Papers.arxiv_1708_07084.trimZeros_symbolC_emptyPartition`,
  `Papers.arxiv_1708_07084.trimZeros_symbolD_emptyPartition`,
  `Papers.arxiv_1708_07084.symbolEquiv_add_symbolC_emptyPartition`,
  `Papers.arxiv_1708_07084.symbolEquiv_add_symbolD_emptyPartition`.
- **Rigid semisimple surface operators, unipotent embeddings, and surface symbols**:
  `Papers.arxiv_1708_07084.RigidSemisimpleOpB`, `Papers.arxiv_1708_07084.RigidSemisimpleOpC`,
  `Papers.arxiv_1708_07084.RigidSemisimpleOpD`, `Papers.arxiv_1708_07084.unipotentOpB`,
  `Papers.arxiv_1708_07084.unipotentOpC`, `Papers.arxiv_1708_07084.unipotentOpD`,
  `Papers.arxiv_1708_07084.surfaceSymbolB`, `Papers.arxiv_1708_07084.surfaceSymbolC`,
  `Papers.arxiv_1708_07084.surfaceSymbolD`.
- **Surface-operator symbol decomposition identities**:
  `Papers.arxiv_1708_07084.symbolB_decomp_equiv`,
  `Papers.arxiv_1708_07084.symbolC_decomp_equiv`,
  `Papers.arxiv_1708_07084.symbolD_decomp_equiv`,
  `Papers.arxiv_1708_07084.symbolB_add_symbolD_decomp_equiv`,
  `Papers.arxiv_1708_07084.symbolC_add_symbolC_decomp_equiv`,
  `Papers.arxiv_1708_07084.symbolD_add_symbolD_decomp_equiv`,
  `Papers.arxiv_1708_07084.surfaceSymbolB_decomp_equiv`,
  `Papers.arxiv_1708_07084.surfaceSymbolC_decomp_equiv`,
  `Papers.arxiv_1708_07084.surfaceSymbolD_decomp_equiv`.
- **$S$-duality maps $WB$, $WC$, and $WD$ on rigid unipotent surface operators**:
  `Papers.arxiv_1708_07084.wbMap`, `Papers.arxiv_1708_07084.wbMap_preserves_symbol`,
  `Papers.arxiv_1708_07084.wcMap`, `Papers.arxiv_1708_07084.wcMap_preserves_symbol`,
  `Papers.arxiv_1708_07084.wdMap`, `Papers.arxiv_1708_07084.wdMap_preserves_symbol`.
- **Concrete non-degenerate rigid surface operators**:
  `Papers.arxiv_1708_07084.exampleRigidB2Part`, `Papers.arxiv_1708_07084.exampleRigidC5Part`,
  `Papers.arxiv_1708_07084.exampleRigidD4Part`, `Papers.arxiv_1708_07084.exampleSurfaceOpB`,
  `Papers.arxiv_1708_07084.exampleSurfaceOpC`, `Papers.arxiv_1708_07084.exampleSurfaceOpD`.

## Source correspondence

- `main.tex` (Bao Shou, *Symbol Invariant of Partition and the
  Construction*, `arXiv:1708.07084v2`, CC0 1.0):
  - Section 4.2 (lines 1554–1569): rigid semisimple surface operators as centralizer partition
    pairs $(\lambda', \lambda'')$, unipotent embedding $\lambda'' = \emptyset$, and additive
    surface-operator symbols.
  - Section 4.2 (Eqs. (4.10)–(4.12), lines 1571–1586, 1621): $S$-duality
    maps $WB$, $WC$, and $WD$ on rigid unipotent surface operators and symbol invariance.
  - Section 4.2 (Eqs. (4.15)–(4.17), lines 1605–1619): four-summand
    decompositions of rigid semisimple surface-operator symbols into rigid special type-$C$ and
    type-$D$ summands.

## Formalization notes

Minor typographical slips in prose (`main.tex:1583` writing "$C_n$ theory" before `WD`, and
`main.tex:1612, 1618, 1621` writing `Y_s` and repeating `WC (4.12)`) do not affect the
mathematical definitions or identities; see `README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1708_07084

open Nat.Partition

/-! ### 1. Empty partition of zero and zero-symbol identities -/

/-- The empty partition of `2 * 0 = 0`, representing the trivial factor $\emptyset$ in unipotent
surface operators. -/
def emptyPartition : (2 * 0).Partition := ofList [] rfl

theorem emptyPartition_def : emptyPartition = ofList [] rfl := rfl

/-- Every partition of `2 * 0` equals `emptyPartition`. -/
theorem eq_emptyPartition (μ : (2 * 0).Partition) : μ = emptyPartition :=
  Nat.Partition.ext (by simp)

/-- The multiset of parts of `emptyPartition` is `0`. -/
theorem emptyPartition_parts : emptyPartition.parts = 0 := by simp

/-- The sorted part list of `emptyPartition` is `[]`. -/
theorem emptyPartition_sort_parts : emptyPartition.parts.sort (· ≥ ·) = [] := by simp

/-- `emptyPartition` is rigid special of type $C_0$. -/
theorem emptyPartition_isRigidSpecialTypeC : emptyPartition.IsRigidSpecialTypeC := by
  have h := partitionOfCols_isRigidSpecialTypeC (n := 0) (S := []) .nil
    (by simp) (by simp) (by simp) rfl
  rwa [eq_emptyPartition (partitionOfCols [] rfl)] at h

/-- `emptyPartition` is rigid of type $C_0$. -/
theorem emptyPartition_isRigidTypeC : emptyPartition.IsRigidTypeC :=
  emptyPartition_isRigidSpecialTypeC.1

/-- `emptyPartition` is rigid special of type $D_0$. -/
theorem emptyPartition_isRigidSpecialTypeD : IsRigidSpecialTypeD emptyPartition := by
  have h := partitionOfCols_isRigidSpecialTypeD (n := 0) (S := []) .nil
    (by simp) (by simp) (by simp) rfl
  rwa [eq_emptyPartition (partitionOfCols [] rfl)] at h

/-- `emptyPartition` is rigid of type $D_0$. -/
theorem emptyPartition_isRigidTypeD : IsRigidTypeD emptyPartition :=
  emptyPartition_isRigidSpecialTypeD.1

/-- The normalized type-$C_0$ symbol of `emptyPartition` is `⟨[], []⟩`. -/
@[simp]
theorem symbolC_emptyPartition : symbolC emptyPartition = ⟨[], []⟩ := by
  rw [symbolC_def, symbolOfSeries_def, emptyPartition_sort_parts]; decide

/-- The normalized type-$D_0$ symbol of `emptyPartition` is `⟨[], [0]⟩`. -/
@[simp]
theorem symbolD_emptyPartition : symbolD emptyPartition = ⟨[], [0]⟩ := by
  rw [symbolD_def, symbolOfSeries_def, emptyPartition_sort_parts]; decide

/-- Stripping leading zeros from `symbolC emptyPartition` gives `⟨[], []⟩`. -/
theorem trimZeros_symbolC_emptyPartition : trimZeros (symbolC emptyPartition) = ⟨[], []⟩ := by
  simp [trimZeros_def]

/-- Stripping leading zeros from `symbolD emptyPartition` gives `⟨[], []⟩`. -/
theorem trimZeros_symbolD_emptyPartition : trimZeros (symbolD emptyPartition) = ⟨[], []⟩ := by
  simp [trimZeros_def]

/-- Adding `symbolC emptyPartition` on the right preserves `SymbolEquiv`. -/
theorem symbolEquiv_add_symbolC_emptyPartition (s : PartitionSymbol) :
    SymbolEquiv (s + symbolC emptyPartition) s := by
  simp [symbolEquiv_refl]

/-- Adding `symbolC emptyPartition` on the left preserves `SymbolEquiv`. -/
theorem symbolEquiv_symbolC_emptyPartition_add (s : PartitionSymbol) :
    SymbolEquiv (symbolC emptyPartition + s) s := by
  simp [symbolEquiv_refl]

/-- Adding `symbolD emptyPartition` on the right preserves `SymbolEquiv`. -/
theorem symbolEquiv_add_symbolD_emptyPartition (s : PartitionSymbol) :
    SymbolEquiv (s + symbolD emptyPartition) s := by
  rw [symbolEquiv_def, trimZeros_rightAdd, trimZeros_symbolD_emptyPartition, rightAdd_empty_right]

/-- Adding `symbolD emptyPartition` on the left preserves `SymbolEquiv`. -/
theorem symbolEquiv_symbolD_emptyPartition_add (s : PartitionSymbol) :
    SymbolEquiv (symbolD emptyPartition + s) s := by
  rw [rightAdd_comm]; exact symbolEquiv_add_symbolD_emptyPartition s

/-! ### 2. Rigid semisimple surface operators, unipotent embeddings, and surface symbols -/

/-- A rigid semisimple surface operator in the type-$B_n$ theory, corresponding to a centralizer
splitting $\mathfrak{so}_{2n+1} \to \mathfrak{so}_{2k+1} \oplus \mathfrak{so}_{2m}$ with
$k + m = n$, a rigid type-$B_k$ partition `left`, and a rigid type-$D_m$ partition `right`. -/
structure RigidSemisimpleOpB (n : ℕ) where
  /-- Rank $k$ of the $\mathfrak{so}_{2k+1}$ factor. -/
  k : ℕ
  /-- Rank $m$ of the $\mathfrak{so}_{2m}$ factor. -/
  m : ℕ
  /-- Rank decomposition $k + m = n$. -/
  rank_eq : k + m = n
  /-- Rigid partition in the type-$B_k$ factor. -/
  left : (2 * k + 1).Partition
  /-- Rigid partition in the type-$D_m$ factor. -/
  right : (2 * m).Partition
  /-- Type-$B_k$ rigidity of `left`. -/
  left_rigid : left.IsRigidTypeB
  /-- Type-$D_m$ rigidity of `right`. -/
  right_rigid : IsRigidTypeD right
  deriving DecidableEq

/-- A rigid semisimple surface operator in the type-$C_n$ theory, corresponding to a centralizer
splitting $\mathfrak{sp}_{2n} \to \mathfrak{sp}_{2k} \oplus \mathfrak{sp}_{2m}$ with $k + m = n$
and rigid type-$C$ partitions `(left, right)`. -/
structure RigidSemisimpleOpC (n : ℕ) where
  /-- Rank $k$ of the left $\mathfrak{sp}_{2k}$ factor. -/
  k : ℕ
  /-- Rank $m$ of the right $\mathfrak{sp}_{2m}$ factor. -/
  m : ℕ
  /-- Rank decomposition $k + m = n$. -/
  rank_eq : k + m = n
  /-- Rigid partition in the left type-$C_k$ factor. -/
  left : (2 * k).Partition
  /-- Rigid partition in the right type-$C_m$ factor. -/
  right : (2 * m).Partition
  /-- Type-$C_k$ rigidity of `left`. -/
  left_rigid : left.IsRigidTypeC
  /-- Type-$C_m$ rigidity of `right`. -/
  right_rigid : right.IsRigidTypeC
  deriving DecidableEq

/-- A rigid semisimple surface operator in the type-$D_n$ theory, corresponding to a centralizer
splitting $\mathfrak{so}_{2n} \to \mathfrak{so}_{2k} \oplus \mathfrak{so}_{2m}$ with $k + m = n$
and rigid type-$D$ partitions `(left, right)`. -/
structure RigidSemisimpleOpD (n : ℕ) where
  /-- Rank $k$ of the left $\mathfrak{so}_{2k}$ factor. -/
  k : ℕ
  /-- Rank $m$ of the right $\mathfrak{so}_{2m}$ factor. -/
  m : ℕ
  /-- Rank decomposition $k + m = n$. -/
  rank_eq : k + m = n
  /-- Rigid partition in the left type-$D_k$ factor. -/
  left : (2 * k).Partition
  /-- Rigid partition in the right type-$D_m$ factor. -/
  right : (2 * m).Partition
  /-- Type-$D_k$ rigidity of `left`. -/
  left_rigid : IsRigidTypeD left
  /-- Type-$D_m$ rigidity of `right`. -/
  right_rigid : IsRigidTypeD right
  deriving DecidableEq

/-- In `RigidSemisimpleOpB n`, `k ≤ n` and `m = n - k`. -/
theorem RigidSemisimpleOpB.k_le_and_m_eq {n : ℕ} (op : RigidSemisimpleOpB n) :
    op.k ≤ n ∧ op.m = n - op.k := by have := op.rank_eq; omega

/-- In `RigidSemisimpleOpC n`, `k ≤ n` and `m = n - k`. -/
theorem RigidSemisimpleOpC.k_le_and_m_eq {n : ℕ} (op : RigidSemisimpleOpC n) :
    op.k ≤ n ∧ op.m = n - op.k := by have := op.rank_eq; omega

/-- In `RigidSemisimpleOpD n`, `k ≤ n` and `m = n - k`. -/
theorem RigidSemisimpleOpD.k_le_and_m_eq {n : ℕ} (op : RigidSemisimpleOpD n) :
    op.k ≤ n ∧ op.m = n - op.k := by have := op.rank_eq; omega

/-- Embed a rigid type-$B_n$ partition `ν` as the rigid unipotent surface operator `(ν, ∅)_B`. -/
def unipotentOpB {n : ℕ} {ν : (2 * n + 1).Partition} (hν : ν.IsRigidTypeB) :
    RigidSemisimpleOpB n :=
  ⟨n, 0, Nat.add_zero n, ν, emptyPartition, hν, emptyPartition_isRigidTypeD⟩

theorem unipotentOpB_def {n : ℕ} {ν : (2 * n + 1).Partition} (hν : ν.IsRigidTypeB) :
    unipotentOpB hν =
      ⟨n, 0, Nat.add_zero n, ν, emptyPartition, hν, emptyPartition_isRigidTypeD⟩ := rfl

@[simp] theorem unipotentOpB_k {n : ℕ} {ν : (2 * n + 1).Partition} (hν : ν.IsRigidTypeB) :
    (unipotentOpB hν).k = n := rfl
@[simp] theorem unipotentOpB_m {n : ℕ} {ν : (2 * n + 1).Partition} (hν : ν.IsRigidTypeB) :
    (unipotentOpB hν).m = 0 := rfl
@[simp] theorem unipotentOpB_left {n : ℕ} {ν : (2 * n + 1).Partition} (hν : ν.IsRigidTypeB) :
    (unipotentOpB hν).left = ν := rfl
@[simp] theorem unipotentOpB_right {n : ℕ} {ν : (2 * n + 1).Partition} (hν : ν.IsRigidTypeB) :
    (unipotentOpB hν).right = emptyPartition := rfl

/-- Embed a rigid type-$C_n$ partition `μ` as the rigid unipotent surface operator `(μ, ∅)_C`. -/
def unipotentOpC {n : ℕ} {μ : (2 * n).Partition} (hμ : μ.IsRigidTypeC) :
    RigidSemisimpleOpC n :=
  ⟨n, 0, Nat.add_zero n, μ, emptyPartition, hμ, emptyPartition_isRigidTypeC⟩

theorem unipotentOpC_def {n : ℕ} {μ : (2 * n).Partition} (hμ : μ.IsRigidTypeC) :
    unipotentOpC hμ =
      ⟨n, 0, Nat.add_zero n, μ, emptyPartition, hμ, emptyPartition_isRigidTypeC⟩ := rfl

@[simp] theorem unipotentOpC_k {n : ℕ} {μ : (2 * n).Partition} (hμ : μ.IsRigidTypeC) :
    (unipotentOpC hμ).k = n := rfl
@[simp] theorem unipotentOpC_m {n : ℕ} {μ : (2 * n).Partition} (hμ : μ.IsRigidTypeC) :
    (unipotentOpC hμ).m = 0 := rfl
@[simp] theorem unipotentOpC_left {n : ℕ} {μ : (2 * n).Partition} (hμ : μ.IsRigidTypeC) :
    (unipotentOpC hμ).left = μ := rfl
@[simp] theorem unipotentOpC_right {n : ℕ} {μ : (2 * n).Partition} (hμ : μ.IsRigidTypeC) :
    (unipotentOpC hμ).right = emptyPartition := rfl

/-- Embed a rigid type-$D_n$ partition `μ` as the rigid unipotent surface operator `(μ, ∅)_D`. -/
def unipotentOpD {n : ℕ} {μ : (2 * n).Partition} (hμ : IsRigidTypeD μ) :
    RigidSemisimpleOpD n :=
  ⟨n, 0, Nat.add_zero n, μ, emptyPartition, hμ, emptyPartition_isRigidTypeD⟩

theorem unipotentOpD_def {n : ℕ} {μ : (2 * n).Partition} (hμ : IsRigidTypeD μ) :
    unipotentOpD hμ =
      ⟨n, 0, Nat.add_zero n, μ, emptyPartition, hμ, emptyPartition_isRigidTypeD⟩ := rfl

@[simp] theorem unipotentOpD_k {n : ℕ} {μ : (2 * n).Partition} (hμ : IsRigidTypeD μ) :
    (unipotentOpD hμ).k = n := rfl
@[simp] theorem unipotentOpD_m {n : ℕ} {μ : (2 * n).Partition} (hμ : IsRigidTypeD μ) :
    (unipotentOpD hμ).m = 0 := rfl
@[simp] theorem unipotentOpD_left {n : ℕ} {μ : (2 * n).Partition} (hμ : IsRigidTypeD μ) :
    (unipotentOpD hμ).left = μ := rfl
@[simp] theorem unipotentOpD_right {n : ℕ} {μ : (2 * n).Partition} (hμ : IsRigidTypeD μ) :
    (unipotentOpD hμ).right = emptyPartition := rfl

/-- Symbol $\sigma^B_{(\lambda, \rho)} = \sigma^B(\lambda) + \sigma^D(\rho)$ of a rigid semisimple
surface operator in the type-$B_n$ theory. -/
def surfaceSymbolB {n : ℕ} (op : RigidSemisimpleOpB n) : PartitionSymbol :=
  symbolB op.left + symbolD op.right

theorem surfaceSymbolB_def {n : ℕ} (op : RigidSemisimpleOpB n) :
    surfaceSymbolB op = symbolB op.left + symbolD op.right := rfl

/-- Symbol $\sigma^C_{(\lambda, \rho)} = \sigma^C(\lambda) + \sigma^C(\rho)$ of a rigid semisimple
surface operator in the type-$C_n$ theory. -/
def surfaceSymbolC {n : ℕ} (op : RigidSemisimpleOpC n) : PartitionSymbol :=
  symbolC op.left + symbolC op.right

theorem surfaceSymbolC_def {n : ℕ} (op : RigidSemisimpleOpC n) :
    surfaceSymbolC op = symbolC op.left + symbolC op.right := rfl

/-- Symbol $\sigma^D_{(\lambda, \rho)} = \sigma^D(\lambda) + \sigma^D(\rho)$ of a rigid semisimple
surface operator in the type-$D_n$ theory. -/
def surfaceSymbolD {n : ℕ} (op : RigidSemisimpleOpD n) : PartitionSymbol :=
  symbolD op.left + symbolD op.right

theorem surfaceSymbolD_def {n : ℕ} (op : RigidSemisimpleOpD n) :
    surfaceSymbolD op = symbolD op.left + symbolD op.right := rfl

/-- On `(ν, ∅)_B`, `surfaceSymbolB` agrees with `symbolB ν` up to leading zeros. -/
theorem surfaceSymbolB_unipotentOpB_equiv {n : ℕ} {ν : (2 * n + 1).Partition}
    (hν : ν.IsRigidTypeB) : SymbolEquiv (surfaceSymbolB (unipotentOpB hν)) (symbolB ν) := by
  rw [surfaceSymbolB_def, unipotentOpB_left, unipotentOpB_right]
  exact symbolEquiv_add_symbolD_emptyPartition (symbolB ν)

/-- On `(μ, ∅)_C`, `surfaceSymbolC` equals `symbolC μ`. -/
@[simp]
theorem surfaceSymbolC_unipotentOpC {n : ℕ} {μ : (2 * n).Partition} (hμ : μ.IsRigidTypeC) :
    surfaceSymbolC (unipotentOpC hμ) = symbolC μ := by simp [surfaceSymbolC_def]

/-- On `(μ, ∅)_C`, `surfaceSymbolC` is `SymbolEquiv` to `symbolC μ`. -/
theorem surfaceSymbolC_unipotentOpC_equiv {n : ℕ} {μ : (2 * n).Partition}
    (hμ : μ.IsRigidTypeC) : SymbolEquiv (surfaceSymbolC (unipotentOpC hμ)) (symbolC μ) := by
  simp [symbolEquiv_refl]

/-- On `(μ, ∅)_D`, `surfaceSymbolD` agrees with `symbolD μ` up to leading zeros. -/
theorem surfaceSymbolD_unipotentOpD_equiv {n : ℕ} {μ : (2 * n).Partition}
    (hμ : IsRigidTypeD μ) : SymbolEquiv (surfaceSymbolD (unipotentOpD hμ)) (symbolD μ) := by
  rw [surfaceSymbolD_def, unipotentOpD_left, unipotentOpD_right]
  exact symbolEquiv_add_symbolD_emptyPartition (symbolD μ)

/-! ### 3. Semisimple surface-operator symbol decomposition identities -/

/-- Decomposition of `symbolB ν` into two rigid special type-$C$ symbols. -/
theorem symbolB_decomp_equiv {n : ℕ} {ν : (2 * n + 1).Partition} (hν : ν.IsRigidTypeB) :
    SymbolEquiv (symbolB ν)
      (symbolC (splitEvenPartB hν) + symbolC (mapXS (splitOddPartB_isRigidSpecialTypeB hν))) := by
  refine (symbolB_split_equiv hν).trans ?_
  rw [rightAdd_comm]
  exact symbolEquiv_add (symbolEquiv_refl _)
    (symbolEquiv_mapXS (splitOddPartB_isRigidSpecialTypeB hν))

/-- Decomposition of `symbolC μ` into a rigid special type-$C$ symbol and a rigid special type-$D$
symbol. -/
theorem symbolC_decomp_equiv {n : ℕ} {μ : (2 * n).Partition} (hμ : μ.IsRigidTypeC) :
    SymbolEquiv (symbolC μ)
      (symbolC (splitEvenPartC hμ) +
        symbolD (mapYS (splitOddPartC_isRigidTypeC_oddCols hμ).1
          (splitOddPartC_isRigidTypeC_oddCols hμ).2)) := by
  refine (symbolC_split_equiv hμ).trans ?_
  rw [rightAdd_comm]
  exact symbolEquiv_add (symbolEquiv_refl _)
    (symbolEquiv_mapYS (splitOddPartC_isRigidTypeC_oddCols hμ).1
      (splitOddPartC_isRigidTypeC_oddCols hμ).2)

/-- Decomposition of `symbolD μ` into two rigid special type-$D$ symbols. -/
theorem symbolD_decomp_equiv {n : ℕ} {μ : (2 * n).Partition} (hμ : IsRigidTypeD μ) :
    SymbolEquiv (symbolD μ)
      (symbolD (splitEvenPartD hμ) +
        symbolD (mapYS (splitOddPartD_isRigidTypeC_oddCols hμ).1
          (splitOddPartD_isRigidTypeC_oddCols hμ).2)) :=
  (symbolD_split_equiv hμ).trans (symbolEquiv_add (symbolEquiv_refl _)
    (symbolEquiv_mapYS (splitOddPartD_isRigidTypeC_oddCols hμ).1
      (splitOddPartD_isRigidTypeC_oddCols hμ).2))

/-- Four-summand symbol decomposition for a pair `(ν, ρ)` of rigid partitions in types $B_k$ and
$D_m$. -/
theorem symbolB_add_symbolD_decomp_equiv {k m : ℕ} {ν : (2 * k + 1).Partition}
    {ρ : (2 * m).Partition} (hν : ν.IsRigidTypeB) (hρ : IsRigidTypeD ρ) :
    SymbolEquiv (symbolB ν + symbolD ρ)
      (symbolC (splitEvenPartB hν) +
        symbolC (mapXS (splitOddPartB_isRigidSpecialTypeB hν)) +
        symbolD (splitEvenPartD hρ) +
        symbolD (mapYS (splitOddPartD_isRigidTypeC_oddCols hρ).1
          (splitOddPartD_isRigidTypeC_oddCols hρ).2)) := by
  rw [rightAdd_assoc
    (symbolC (splitEvenPartB hν) + symbolC (mapXS (splitOddPartB_isRigidSpecialTypeB hν)))]
  exact symbolEquiv_add (symbolB_decomp_equiv hν) (symbolD_decomp_equiv hρ)

/-- Four-summand symbol decomposition for a rigid semisimple surface operator in type $B_n$. -/
theorem surfaceSymbolB_decomp_equiv {n : ℕ} (op : RigidSemisimpleOpB n) :
    SymbolEquiv (surfaceSymbolB op)
      (symbolC (splitEvenPartB op.left_rigid) +
        symbolC (mapXS (splitOddPartB_isRigidSpecialTypeB op.left_rigid)) +
        (symbolD (splitEvenPartD op.right_rigid) +
          symbolD (mapYS (splitOddPartD_isRigidTypeC_oddCols op.right_rigid).1
            (splitOddPartD_isRigidTypeC_oddCols op.right_rigid).2))) :=
  symbolEquiv_add (symbolB_decomp_equiv op.left_rigid) (symbolD_decomp_equiv op.right_rigid)

/-- Every partition summand in `surfaceSymbolB_decomp_equiv` is rigid special. -/
theorem surfaceSymbolB_decomp_summands_rigidSpecial {n : ℕ} (op : RigidSemisimpleOpB n) :
    (splitEvenPartB op.left_rigid).IsRigidSpecialTypeC ∧
      (mapXS (splitOddPartB_isRigidSpecialTypeB op.left_rigid)).IsRigidSpecialTypeC ∧
      IsRigidSpecialTypeD (splitEvenPartD op.right_rigid) ∧
      IsRigidSpecialTypeD (mapYS (splitOddPartD_isRigidTypeC_oddCols op.right_rigid).1
        (splitOddPartD_isRigidTypeC_oddCols op.right_rigid).2) :=
  ⟨splitEvenPartB_isRigidSpecialTypeC op.left_rigid,
    mapXS_isRigidSpecialTypeC (splitOddPartB_isRigidSpecialTypeB op.left_rigid),
    splitEvenPartD_isRigidSpecialTypeD op.right_rigid,
    mapYS_isRigidSpecialTypeD (splitOddPartD_isRigidTypeC_oddCols op.right_rigid).1
      (splitOddPartD_isRigidTypeC_oddCols op.right_rigid).2⟩

/-- Four-summand symbol decomposition for a pair `(μ, ρ)` of rigid type-$C$ partitions. -/
theorem symbolC_add_symbolC_decomp_equiv {k m : ℕ} {μ : (2 * k).Partition}
    {ρ : (2 * m).Partition} (hμ : μ.IsRigidTypeC) (hρ : ρ.IsRigidTypeC) :
    SymbolEquiv (symbolC μ + symbolC ρ)
      (symbolC (splitEvenPartC hμ) +
        symbolD (mapYS (splitOddPartC_isRigidTypeC_oddCols hμ).1
          (splitOddPartC_isRigidTypeC_oddCols hμ).2) +
        symbolC (splitEvenPartC hρ) +
        symbolD (mapYS (splitOddPartC_isRigidTypeC_oddCols hρ).1
          (splitOddPartC_isRigidTypeC_oddCols hρ).2)) := by
  rw [rightAdd_assoc
    (symbolC (splitEvenPartC hμ) +
      symbolD (mapYS (splitOddPartC_isRigidTypeC_oddCols hμ).1
        (splitOddPartC_isRigidTypeC_oddCols hμ).2))]
  exact symbolEquiv_add (symbolC_decomp_equiv hμ) (symbolC_decomp_equiv hρ)

/-- Four-summand symbol decomposition for a rigid semisimple surface operator in type $C_n$. -/
theorem surfaceSymbolC_decomp_equiv {n : ℕ} (op : RigidSemisimpleOpC n) :
    SymbolEquiv (surfaceSymbolC op)
      (symbolC (splitEvenPartC op.left_rigid) +
        symbolD (mapYS (splitOddPartC_isRigidTypeC_oddCols op.left_rigid).1
          (splitOddPartC_isRigidTypeC_oddCols op.left_rigid).2) +
        (symbolC (splitEvenPartC op.right_rigid) +
          symbolD (mapYS (splitOddPartC_isRigidTypeC_oddCols op.right_rigid).1
            (splitOddPartC_isRigidTypeC_oddCols op.right_rigid).2))) :=
  symbolEquiv_add (symbolC_decomp_equiv op.left_rigid) (symbolC_decomp_equiv op.right_rigid)

/-- Every partition summand in `surfaceSymbolC_decomp_equiv` is rigid special. -/
theorem surfaceSymbolC_decomp_summands_rigidSpecial {n : ℕ} (op : RigidSemisimpleOpC n) :
    (splitEvenPartC op.left_rigid).IsRigidSpecialTypeC ∧
      IsRigidSpecialTypeD (mapYS (splitOddPartC_isRigidTypeC_oddCols op.left_rigid).1
        (splitOddPartC_isRigidTypeC_oddCols op.left_rigid).2) ∧
      (splitEvenPartC op.right_rigid).IsRigidSpecialTypeC ∧
      IsRigidSpecialTypeD (mapYS (splitOddPartC_isRigidTypeC_oddCols op.right_rigid).1
        (splitOddPartC_isRigidTypeC_oddCols op.right_rigid).2) :=
  ⟨splitEvenPartC_isRigidSpecialTypeC op.left_rigid,
    mapYS_isRigidSpecialTypeD (splitOddPartC_isRigidTypeC_oddCols op.left_rigid).1
      (splitOddPartC_isRigidTypeC_oddCols op.left_rigid).2,
    splitEvenPartC_isRigidSpecialTypeC op.right_rigid,
    mapYS_isRigidSpecialTypeD (splitOddPartC_isRigidTypeC_oddCols op.right_rigid).1
      (splitOddPartC_isRigidTypeC_oddCols op.right_rigid).2⟩

/-- Four-summand symbol decomposition for a pair `(μ, ρ)` of rigid type-$D$ partitions. -/
theorem symbolD_add_symbolD_decomp_equiv {k m : ℕ} {μ : (2 * k).Partition}
    {ρ : (2 * m).Partition} (hμ : IsRigidTypeD μ) (hρ : IsRigidTypeD ρ) :
    SymbolEquiv (symbolD μ + symbolD ρ)
      (symbolD (splitEvenPartD hμ) +
        symbolD (mapYS (splitOddPartD_isRigidTypeC_oddCols hμ).1
          (splitOddPartD_isRigidTypeC_oddCols hμ).2) +
        symbolD (splitEvenPartD hρ) +
        symbolD (mapYS (splitOddPartD_isRigidTypeC_oddCols hρ).1
          (splitOddPartD_isRigidTypeC_oddCols hρ).2)) := by
  rw [rightAdd_assoc
    (symbolD (splitEvenPartD hμ) +
      symbolD (mapYS (splitOddPartD_isRigidTypeC_oddCols hμ).1
        (splitOddPartD_isRigidTypeC_oddCols hμ).2))]
  exact symbolEquiv_add (symbolD_decomp_equiv hμ) (symbolD_decomp_equiv hρ)

/-- Four-summand symbol decomposition for a rigid semisimple surface operator in type $D_n$. -/
theorem surfaceSymbolD_decomp_equiv {n : ℕ} (op : RigidSemisimpleOpD n) :
    SymbolEquiv (surfaceSymbolD op)
      (symbolD (splitEvenPartD op.left_rigid) +
        symbolD (mapYS (splitOddPartD_isRigidTypeC_oddCols op.left_rigid).1
          (splitOddPartD_isRigidTypeC_oddCols op.left_rigid).2) +
        (symbolD (splitEvenPartD op.right_rigid) +
          symbolD (mapYS (splitOddPartD_isRigidTypeC_oddCols op.right_rigid).1
            (splitOddPartD_isRigidTypeC_oddCols op.right_rigid).2))) :=
  symbolEquiv_add (symbolD_decomp_equiv op.left_rigid) (symbolD_decomp_equiv op.right_rigid)

/-- Every partition summand in `surfaceSymbolD_decomp_equiv` is rigid special of type $D$. -/
theorem surfaceSymbolD_decomp_summands_rigidSpecial {n : ℕ} (op : RigidSemisimpleOpD n) :
    IsRigidSpecialTypeD (splitEvenPartD op.left_rigid) ∧
      IsRigidSpecialTypeD (mapYS (splitOddPartD_isRigidTypeC_oddCols op.left_rigid).1
        (splitOddPartD_isRigidTypeC_oddCols op.left_rigid).2) ∧
      IsRigidSpecialTypeD (splitEvenPartD op.right_rigid) ∧
      IsRigidSpecialTypeD (mapYS (splitOddPartD_isRigidTypeC_oddCols op.right_rigid).1
        (splitOddPartD_isRigidTypeC_oddCols op.right_rigid).2) :=
  ⟨splitEvenPartD_isRigidSpecialTypeD op.left_rigid,
    mapYS_isRigidSpecialTypeD (splitOddPartD_isRigidTypeC_oddCols op.left_rigid).1
      (splitOddPartD_isRigidTypeC_oddCols op.left_rigid).2,
    splitEvenPartD_isRigidSpecialTypeD op.right_rigid,
    mapYS_isRigidSpecialTypeD (splitOddPartD_isRigidTypeC_oddCols op.right_rigid).1
      (splitOddPartD_isRigidTypeC_oddCols op.right_rigid).2⟩

/-! ### 4. $S$-duality maps $WB$, $WC$, and $WD$ on rigid unipotent surface operators -/

/-- The $S$-duality map $WB : (\nu, \emptyset)_B \mapsto (X_S \nu_{\mathrm{odd}},
\nu_{\mathrm{even}})_C$ from rigid unipotent type-$B_n$ surface operators to rigid semisimple
type-$C_n$ surface operators. -/
def wbMap {n : ℕ} {ν : (2 * n + 1).Partition} (hν : ν.IsRigidTypeB) :
    RigidSemisimpleOpC n where
  k := splitOddRankB ν
  m := n - splitOddRankB ν
  rank_eq := Nat.add_sub_of_le (splitOddRankB_le hν)
  left := mapXS (splitOddPartB_isRigidSpecialTypeB hν)
  right := splitEvenPartB hν
  left_rigid := (mapXS_isRigidSpecialTypeC (splitOddPartB_isRigidSpecialTypeB hν)).1
  right_rigid := (splitEvenPartB_isRigidSpecialTypeC hν).1

theorem wbMap_def {n : ℕ} {ν : (2 * n + 1).Partition} (hν : ν.IsRigidTypeB) :
    wbMap hν = ⟨splitOddRankB ν, n - splitOddRankB ν, Nat.add_sub_of_le (splitOddRankB_le hν),
      mapXS (splitOddPartB_isRigidSpecialTypeB hν), splitEvenPartB hν,
      (mapXS_isRigidSpecialTypeC (splitOddPartB_isRigidSpecialTypeB hν)).1,
      (splitEvenPartB_isRigidSpecialTypeC hν).1⟩ := rfl

@[simp] theorem wbMap_k {n : ℕ} {ν : (2 * n + 1).Partition} (hν : ν.IsRigidTypeB) :
    (wbMap hν).k = splitOddRankB ν := rfl
@[simp] theorem wbMap_m {n : ℕ} {ν : (2 * n + 1).Partition} (hν : ν.IsRigidTypeB) :
    (wbMap hν).m = n - splitOddRankB ν := rfl
@[simp] theorem wbMap_left {n : ℕ} {ν : (2 * n + 1).Partition} (hν : ν.IsRigidTypeB) :
    (wbMap hν).left = mapXS (splitOddPartB_isRigidSpecialTypeB hν) := rfl
@[simp] theorem wbMap_right {n : ℕ} {ν : (2 * n + 1).Partition} (hν : ν.IsRigidTypeB) :
    (wbMap hν).right = splitEvenPartB hν := rfl

/-- The left component $X_S \nu_{\mathrm{odd}}$ of `wbMap hν` is rigid special of type $C_k$. -/
theorem wbMap_left_isRigidSpecialTypeC {n : ℕ} {ν : (2 * n + 1).Partition}
    (hν : ν.IsRigidTypeB) : (wbMap hν).left.IsRigidSpecialTypeC :=
  mapXS_isRigidSpecialTypeC (splitOddPartB_isRigidSpecialTypeB hν)

/-- The right component $\nu_{\mathrm{even}}$ of `wbMap hν` is rigid special of type $C_{n-k}$. -/
theorem wbMap_right_isRigidSpecialTypeC {n : ℕ} {ν : (2 * n + 1).Partition}
    (hν : ν.IsRigidTypeB) : (wbMap hν).right.IsRigidSpecialTypeC :=
  splitEvenPartB_isRigidSpecialTypeC hν

/-- Symbol preservation for $WB$: `surfaceSymbolC (wbMap hν)` agrees with `symbolB ν` up to leading
zeros. -/
theorem wbMap_preserves_symbol {n : ℕ} {ν : (2 * n + 1).Partition} (hν : ν.IsRigidTypeB) :
    SymbolEquiv (surfaceSymbolC (wbMap hν)) (symbolB ν) := by
  rw [surfaceSymbolC_def, wbMap_left, wbMap_right, rightAdd_comm]
  exact (symbolB_decomp_equiv hν).symm

/-- Unipotent surface-symbol invariance for $WB$. -/
theorem wbMap_unipotent_symbolEquiv {n : ℕ} {ν : (2 * n + 1).Partition} (hν : ν.IsRigidTypeB) :
    SymbolEquiv (surfaceSymbolC (wbMap hν)) (surfaceSymbolB (unipotentOpB hν)) :=
  (wbMap_preserves_symbol hν).trans (surfaceSymbolB_unipotentOpB_equiv hν).symm

/-- The $S$-duality map $WC : (\mu, \emptyset)_C \mapsto (X_S^{-1} \mu_{\mathrm{even}},
Y_S \mu_{\mathrm{odd}})_B$ from rigid unipotent type-$C_n$ surface operators to rigid semisimple
type-$B_n$ surface operators. -/
def wcMap {n : ℕ} {μ : (2 * n).Partition} (hμ : μ.IsRigidTypeC) :
    RigidSemisimpleOpB n where
  k := n - splitOddRankC μ
  m := splitOddRankC μ
  rank_eq := Nat.sub_add_cancel (splitOddRankC_le hμ)
  left := mapXSInv (splitEvenPartC_isRigidSpecialTypeC hμ)
  right := mapYS (splitOddPartC_isRigidTypeC_oddCols hμ).1 (splitOddPartC_isRigidTypeC_oddCols hμ).2
  left_rigid := (mapXSInv_isRigidSpecialTypeB (splitEvenPartC_isRigidSpecialTypeC hμ)).1
  right_rigid := (mapYS_isRigidSpecialTypeD (splitOddPartC_isRigidTypeC_oddCols hμ).1
    (splitOddPartC_isRigidTypeC_oddCols hμ).2).1

theorem wcMap_def {n : ℕ} {μ : (2 * n).Partition} (hμ : μ.IsRigidTypeC) :
    wcMap hμ = ⟨n - splitOddRankC μ, splitOddRankC μ, Nat.sub_add_cancel (splitOddRankC_le hμ),
      mapXSInv (splitEvenPartC_isRigidSpecialTypeC hμ),
      mapYS (splitOddPartC_isRigidTypeC_oddCols hμ).1 (splitOddPartC_isRigidTypeC_oddCols hμ).2,
      (mapXSInv_isRigidSpecialTypeB (splitEvenPartC_isRigidSpecialTypeC hμ)).1,
      (mapYS_isRigidSpecialTypeD (splitOddPartC_isRigidTypeC_oddCols hμ).1
        (splitOddPartC_isRigidTypeC_oddCols hμ).2).1⟩ := rfl

@[simp] theorem wcMap_k {n : ℕ} {μ : (2 * n).Partition} (hμ : μ.IsRigidTypeC) :
    (wcMap hμ).k = n - splitOddRankC μ := rfl
@[simp] theorem wcMap_m {n : ℕ} {μ : (2 * n).Partition} (hμ : μ.IsRigidTypeC) :
    (wcMap hμ).m = splitOddRankC μ := rfl
@[simp] theorem wcMap_left {n : ℕ} {μ : (2 * n).Partition} (hμ : μ.IsRigidTypeC) :
    (wcMap hμ).left = mapXSInv (splitEvenPartC_isRigidSpecialTypeC hμ) := rfl
@[simp] theorem wcMap_right {n : ℕ} {μ : (2 * n).Partition} (hμ : μ.IsRigidTypeC) :
    (wcMap hμ).right = mapYS (splitOddPartC_isRigidTypeC_oddCols hμ).1
      (splitOddPartC_isRigidTypeC_oddCols hμ).2 := rfl

/-- The left component $X_S^{-1} \mu_{\mathrm{even}}$ of `wcMap hμ` is rigid special of type
$B_{n-k}$. -/
theorem wcMap_left_isRigidSpecialTypeB {n : ℕ} {μ : (2 * n).Partition}
    (hμ : μ.IsRigidTypeC) : (wcMap hμ).left.IsRigidSpecialTypeB :=
  mapXSInv_isRigidSpecialTypeB (splitEvenPartC_isRigidSpecialTypeC hμ)

/-- The right component $Y_S \mu_{\mathrm{odd}}$ of `wcMap hμ` is rigid special of type $D_k$. -/
theorem wcMap_right_isRigidSpecialTypeD {n : ℕ} {μ : (2 * n).Partition}
    (hμ : μ.IsRigidTypeC) : IsRigidSpecialTypeD (wcMap hμ).right :=
  mapYS_isRigidSpecialTypeD (splitOddPartC_isRigidTypeC_oddCols hμ).1
    (splitOddPartC_isRigidTypeC_oddCols hμ).2

/-- Symbol preservation for $WC$: `surfaceSymbolB (wcMap hμ)` agrees with `symbolC μ` up to leading
zeros. -/
theorem wcMap_preserves_symbol {n : ℕ} {μ : (2 * n).Partition} (hμ : μ.IsRigidTypeC) :
    SymbolEquiv (surfaceSymbolB (wcMap hμ)) (symbolC μ) := by
  rw [surfaceSymbolB_def, wcMap_left, wcMap_right]
  exact (symbolEquiv_add (symbolEquiv_mapXSInv (splitEvenPartC_isRigidSpecialTypeC hμ)).symm
    (symbolEquiv_refl _)).trans (symbolC_decomp_equiv hμ).symm

/-- Unipotent surface-symbol invariance for $WC$. -/
theorem wcMap_unipotent_symbolEquiv {n : ℕ} {μ : (2 * n).Partition} (hμ : μ.IsRigidTypeC) :
    SymbolEquiv (surfaceSymbolB (wcMap hμ)) (surfaceSymbolC (unipotentOpC hμ)) := by
  rw [surfaceSymbolC_unipotentOpC]; exact wcMap_preserves_symbol hμ

/-- The $S$-duality map $WD : (\mu, \emptyset)_D \mapsto (\mu_{\mathrm{even}},
Y_S \mu_{\mathrm{odd}})_D$ from rigid unipotent type-$D_n$ surface operators to rigid semisimple
type-$D_n$ surface operators. -/
def wdMap {n : ℕ} {μ : (2 * n).Partition} (hμ : IsRigidTypeD μ) :
    RigidSemisimpleOpD n where
  k := n - splitOddRankD μ
  m := splitOddRankD μ
  rank_eq := Nat.sub_add_cancel (splitOddRankD_le hμ)
  left := splitEvenPartD hμ
  right := mapYS (splitOddPartD_isRigidTypeC_oddCols hμ).1 (splitOddPartD_isRigidTypeC_oddCols hμ).2
  left_rigid := (splitEvenPartD_isRigidSpecialTypeD hμ).1
  right_rigid := (mapYS_isRigidSpecialTypeD (splitOddPartD_isRigidTypeC_oddCols hμ).1
    (splitOddPartD_isRigidTypeC_oddCols hμ).2).1

theorem wdMap_def {n : ℕ} {μ : (2 * n).Partition} (hμ : IsRigidTypeD μ) :
    wdMap hμ = ⟨n - splitOddRankD μ, splitOddRankD μ, Nat.sub_add_cancel (splitOddRankD_le hμ),
      splitEvenPartD hμ,
      mapYS (splitOddPartD_isRigidTypeC_oddCols hμ).1 (splitOddPartD_isRigidTypeC_oddCols hμ).2,
      (splitEvenPartD_isRigidSpecialTypeD hμ).1,
      (mapYS_isRigidSpecialTypeD (splitOddPartD_isRigidTypeC_oddCols hμ).1
        (splitOddPartD_isRigidTypeC_oddCols hμ).2).1⟩ := rfl

@[simp] theorem wdMap_k {n : ℕ} {μ : (2 * n).Partition} (hμ : IsRigidTypeD μ) :
    (wdMap hμ).k = n - splitOddRankD μ := rfl
@[simp] theorem wdMap_m {n : ℕ} {μ : (2 * n).Partition} (hμ : IsRigidTypeD μ) :
    (wdMap hμ).m = splitOddRankD μ := rfl
@[simp] theorem wdMap_left {n : ℕ} {μ : (2 * n).Partition} (hμ : IsRigidTypeD μ) :
    (wdMap hμ).left = splitEvenPartD hμ := rfl
@[simp] theorem wdMap_right {n : ℕ} {μ : (2 * n).Partition} (hμ : IsRigidTypeD μ) :
    (wdMap hμ).right = mapYS (splitOddPartD_isRigidTypeC_oddCols hμ).1
      (splitOddPartD_isRigidTypeC_oddCols hμ).2 := rfl

/-- The left component $\mu_{\mathrm{even}}$ of `wdMap hμ` is rigid special of type $D_{n-k}$. -/
theorem wdMap_left_isRigidSpecialTypeD {n : ℕ} {μ : (2 * n).Partition}
    (hμ : IsRigidTypeD μ) : IsRigidSpecialTypeD (wdMap hμ).left :=
  splitEvenPartD_isRigidSpecialTypeD hμ

/-- The right component $Y_S \mu_{\mathrm{odd}}$ of `wdMap hμ` is rigid special of type $D_k$. -/
theorem wdMap_right_isRigidSpecialTypeD {n : ℕ} {μ : (2 * n).Partition}
    (hμ : IsRigidTypeD μ) : IsRigidSpecialTypeD (wdMap hμ).right :=
  mapYS_isRigidSpecialTypeD (splitOddPartD_isRigidTypeC_oddCols hμ).1
    (splitOddPartD_isRigidTypeC_oddCols hμ).2

/-- Symbol preservation for $WD$: `surfaceSymbolD (wdMap hμ)` agrees with `symbolD μ` up to leading
zeros. -/
theorem wdMap_preserves_symbol {n : ℕ} {μ : (2 * n).Partition} (hμ : IsRigidTypeD μ) :
    SymbolEquiv (surfaceSymbolD (wdMap hμ)) (symbolD μ) := by
  rw [surfaceSymbolD_def, wdMap_left, wdMap_right]; exact (symbolD_decomp_equiv hμ).symm

/-- Unipotent surface-symbol invariance for $WD$. -/
theorem wdMap_unipotent_symbolEquiv {n : ℕ} {μ : (2 * n).Partition} (hμ : IsRigidTypeD μ) :
    SymbolEquiv (surfaceSymbolD (wdMap hμ)) (surfaceSymbolD (unipotentOpD hμ)) :=
  (wdMap_preserves_symbol hμ).trans (surfaceSymbolD_unipotentOpD_equiv hμ).symm

/-! ### 5. Concrete non-degenerate rigid surface operators and dual images -/

/-- Non-special rigid type-$B_2$ partition `2^2 1` of `5 = 2 * 2 + 1` with column lengths `[3, 2]`.
-/
def exampleRigidB2Part : (2 * 2 + 1).Partition := ofList [2, 2, 1] rfl

/-- Non-special rigid type-$C_5$ partition `3^2 2 1^2` of `10 = 2 * 5` with column lengths
`[5, 3, 2]`. -/
def exampleRigidC5Part : (2 * 5).Partition := ofList [3, 3, 2, 1, 1] rfl

/-- Non-special rigid type-$D_4$ partition `3 2^2 1` of `8 = 2 * 4` with column lengths
`[4, 3, 1]`. -/
def exampleRigidD4Part : (2 * 4).Partition := ofList [3, 2, 2, 1] rfl

private lemma conj_sort_ofList {n : ℕ} {L C : List ℕ} (hpos : ∀ x ∈ L, 0 < x)
    (hsortL : L.SortedGE) (hsum : L.sum = n) (hlen : L.getD 0 0 = C.length)
    (hcard : ∀ (i : ℕ) (hi : i < C.length), ((L : Multiset ℕ).filter (i < ·)).card = C[i]'hi) :
    (ofList L hsum).conjugate.parts.sort (· ≥ ·) = C := by
  have hp := ofList_parts_of_pos L hpos hsum
  have hs := sort_ofList_of_sortedGE_pos L hpos hsortL hsum
  refine List.ext_getElem (by rw [conjugate_sort_length_eq_head, hs, hlen]) fun i hi1 hi2 ↦ ?_
  have h0 := conjugate_sort_getD_eq_card_filter_lt (ofList L hsum) i
  rw [List.getD_eq_getElem _ _ hi1, hp] at h0
  exact h0.trans (hcard i hi2)

private lemma exampleRigidB2Part_conj_sort :
    exampleRigidB2Part.conjugate.parts.sort (· ≥ ·) = [3, 2] :=
  conj_sort_ofList (by decide) (by decide) rfl rfl fun i hi ↦ by
    simp only [List.length_cons, List.length_nil] at hi
    interval_cases i <;> simp only [List.getElem_cons_zero, List.getElem_cons_succ] <;> decide

private lemma exampleRigidC5Part_conj_sort :
    exampleRigidC5Part.conjugate.parts.sort (· ≥ ·) = [5, 3, 2] :=
  conj_sort_ofList (by decide) (by decide) rfl rfl fun i hi ↦ by
    simp only [List.length_cons, List.length_nil] at hi
    interval_cases i <;> simp only [List.getElem_cons_zero, List.getElem_cons_succ] <;> decide

private lemma exampleRigidD4Part_conj_sort :
    exampleRigidD4Part.conjugate.parts.sort (· ≥ ·) = [4, 3, 1] :=
  conj_sort_ofList (by decide) (by decide) rfl rfl fun i hi ↦ by
    simp only [List.length_cons, List.length_nil] at hi
    interval_cases i <;> simp only [List.getElem_cons_zero, List.getElem_cons_succ] <;> decide

/-- `exampleRigidB2Part` (`2^2 1`) is rigid of type $B_2$. -/
theorem exampleRigidB2Part_isRigid : exampleRigidB2Part.IsRigidTypeB := by
  have hp : exampleRigidB2Part.parts = ([2, 2, 1] : Multiset ℕ) :=
    ofList_parts_of_pos [2, 2, 1] (by decide) rfl
  have hs : exampleRigidB2Part.parts.sort (· ≥ ·) = [2, 2, 1] :=
    sort_ofList_of_sortedGE_pos [2, 2, 1] (by decide) (by decide) rfl
  refine ⟨fun k hk ↦ ?_, fun i ↦ ?_, fun a ha ↦ ?_⟩
  · rw [hp]; rcases le_or_gt k 3 with h | h
    · interval_cases k <;> first | decide | exact absurd hk (by decide)
    · rw [Multiset.count_eq_zero.mpr (by simp; omega)]; exact Even.zero
  · rw [hs]; rcases lt_or_ge i 3 with h | h
    · interval_cases i <;> decide
    · rw [List.getD_eq_default _ _ (by simp [h])]; exact Nat.zero_le _
  · rw [hp]; have := Nat.odd_iff.mp ha; rcases le_or_gt a 3 with h | h
    · rcases (by omega : a = 1 ∨ a = 3) with rfl | rfl <;> decide
    · rw [Multiset.count_eq_zero.mpr (by simp; omega)]; omega

/-- `exampleRigidC5Part` (`3^2 2 1^2`) is rigid of type $C_5$. -/
theorem exampleRigidC5Part_isRigid : exampleRigidC5Part.IsRigidTypeC := by
  have hp : exampleRigidC5Part.parts = ([3, 3, 2, 1, 1] : Multiset ℕ) :=
    ofList_parts_of_pos [3, 3, 2, 1, 1] (by decide) rfl
  have hs : exampleRigidC5Part.parts.sort (· ≥ ·) = [3, 3, 2, 1, 1] :=
    sort_ofList_of_sortedGE_pos [3, 3, 2, 1, 1] (by decide) (by decide) rfl
  refine ⟨fun k hk ↦ ?_, fun i ↦ ?_, fun a ha ↦ ?_⟩
  · rw [hp]; rcases le_or_gt k 4 with h | h
    · interval_cases k <;> first | decide | exact absurd hk (by decide)
    · rw [Multiset.count_eq_zero.mpr (by simp; omega)]; exact Even.zero
  · rw [hs]; rcases lt_or_ge i 5 with h | h
    · interval_cases i <;> decide
    · rw [List.getD_eq_default _ _ (by simp [h])]; exact Nat.zero_le _
  · rw [hp]; have := Nat.even_iff.mp ha; rcases le_or_gt a 4 with h | h
    · rcases (by omega : a = 0 ∨ a = 2 ∨ a = 4) with rfl | rfl | rfl <;> decide
    · rw [Multiset.count_eq_zero.mpr (by simp; omega)]; omega

/-- `exampleRigidD4Part` (`3 2^2 1`) is rigid of type $D_4$. -/
theorem exampleRigidD4Part_isRigid : IsRigidTypeD exampleRigidD4Part := by
  have hp : exampleRigidD4Part.parts = ([3, 2, 2, 1] : Multiset ℕ) :=
    ofList_parts_of_pos [3, 2, 2, 1] (by decide) rfl
  have hs : exampleRigidD4Part.parts.sort (· ≥ ·) = [3, 2, 2, 1] :=
    sort_ofList_of_sortedGE_pos [3, 2, 2, 1] (by decide) (by decide) rfl
  refine ⟨fun k hk ↦ ?_, fun i ↦ ?_, fun a ha ↦ ?_⟩
  · rw [hp]; rcases le_or_gt k 4 with h | h
    · interval_cases k <;> first | decide | exact absurd hk (by decide)
    · rw [Multiset.count_eq_zero.mpr (by simp; omega)]; exact Even.zero
  · rw [hs]; rcases lt_or_ge i 4 with h | h
    · interval_cases i <;> decide
    · rw [List.getD_eq_default _ _ (by simp [h])]; exact Nat.zero_le _
  · rw [hp]; have := Nat.odd_iff.mp ha; rcases le_or_gt a 4 with h | h
    · rcases (by omega : a = 1 ∨ a = 3) with rfl | rfl <;> decide
    · rw [Multiset.count_eq_zero.mpr (by simp; omega)]; omega

/-- All three concrete rigid partitions are genuinely non-special in their respective types. -/
theorem exampleRigidParts_not_special :
    ¬ exampleRigidB2Part.IsSpecialTypeB ∧
      ¬ exampleRigidC5Part.IsSpecialTypeC ∧
      ¬ exampleRigidD4Part.IsSpecialTypeD := by
  refine ⟨fun hB ↦ ?_, fun hC ↦ ?_, fun hD ↦ ?_⟩
  · have hodd := isRigidSpecialTypeB_hasOnlyOddCols ⟨exampleRigidB2Part_isRigid, hB⟩ 1
      (by rw [← conjugate_sort_length_eq_head, exampleRigidB2Part_conj_sort]; decide)
    rw [conjRowLen_def, exampleRigidB2Part_conj_sort] at hodd
    exact absurd hodd (by decide)
  · have hev := (isRigidSpecialTypeC_iff_hasOnlyEvenCols exampleRigidC5Part_isRigid).mp hC 0
    rw [conjRowLen_def, exampleRigidC5Part_conj_sort] at hev
    exact absurd hev (by decide)
  · have hev := (isRigidSpecialTypeD_iff_hasOnlyEvenCols exampleRigidD4Part_isRigid).mp hD 1
    rw [conjRowLen_def, exampleRigidD4Part_conj_sort] at hev
    exact absurd hev (by decide)

/-- Non-unipotent rigid semisimple surface operator in $B_6$ (`k = 2, m = 4`) whose factors both
possess non-empty odd and even column subpartitions. -/
def exampleSurfaceOpB : RigidSemisimpleOpB 6 :=
  ⟨2, 4, rfl, exampleRigidB2Part, exampleRigidD4Part,
    exampleRigidB2Part_isRigid, exampleRigidD4Part_isRigid⟩

/-- Non-unipotent rigid semisimple surface operator in $C_{10}$ (`k = 5, m = 5`) whose factors both
possess non-empty odd and even column subpartitions. -/
def exampleSurfaceOpC : RigidSemisimpleOpC 10 :=
  ⟨5, 5, rfl, exampleRigidC5Part, exampleRigidC5Part,
    exampleRigidC5Part_isRigid, exampleRigidC5Part_isRigid⟩

/-- Non-unipotent rigid semisimple surface operator in $D_{14}$ (`k = 4, m = 10`) combining
`exampleRigidD4Part` and `exampleD10Part`. -/
def exampleSurfaceOpD : RigidSemisimpleOpD 14 :=
  ⟨4, 10, rfl, exampleRigidD4Part, exampleD10Part,
    exampleRigidD4Part_isRigid, example_D10_isRigid⟩

/-- Non-triviality of the dual images `wbMap`, `wcMap`, and `wdMap` on `exampleRigidB2Part`,
`exampleRigidC5Part`, and `exampleRigidD4Part`: both centralizer subranks are strictly positive. -/
theorem exampleDualMaps_splitRanks_pos :
    (wbMap exampleRigidB2Part_isRigid).k = 1 ∧
      (wbMap exampleRigidB2Part_isRigid).m = 1 ∧
      (wcMap exampleRigidC5Part_isRigid).k = 1 ∧
      (wcMap exampleRigidC5Part_isRigid).m = 4 ∧
      (wdMap exampleRigidD4Part_isRigid).k = 2 ∧
      (wdMap exampleRigidD4Part_isRigid).m = 2 := by
  simp only [wbMap_k, wbMap_m, wcMap_k, wcMap_m, wdMap_k, wdMap_m,
    splitOddRankB_def, splitOddRankC_def, splitOddRankD_def,
    exampleRigidB2Part_conj_sort, exampleRigidC5Part_conj_sort, exampleRigidD4Part_conj_sort]
  decide

end Papers.arxiv_1708_07084
