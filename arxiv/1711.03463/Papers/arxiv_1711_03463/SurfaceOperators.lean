/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import «Papers».arxiv_1711_03463.SymbolDecomposition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rigid Surface Operators, Dimensions, and Symbols in Classical $\mathcal{N}=4$ SYM

This module formalizes Section 2 (Sections 2.1–2.2) of Chuanzhong Li and Bao Shou,
*Rigid Surface Operator and Symbol Invariant of Partitions* (`arXiv:1711.03463v3`):

- Canonical partition-pair carriers for rigid semisimple surface operators in types $B_n$
  (`RigidSurfaceOpB`), $C_n$ (`RigidSurfaceOpC`), and $D_n$ (`RigidSurfaceOpD`), built directly
  on Mathlib's `Nat.Partition` and `PaperLib`'s classical rigidity predicates
  `IsRigidTypeB` and `IsRigidTypeC`, together with `IsRigidTypeD`.
- Unipotent embeddings (`ofUnipotent`) and factor-swap involutions (`swap`) for types $C_n$ and
  $D_n$, together with the unordered-pair equivalence `UnorderedEquiv`.
- Propositions 2.1, 2.2, and 2.3 characterizing the conjugate-row parity structure of rigid
  partitions in types $B_n$, $C_n$, and $D_n$.
- Dimension formulas (`dim : ℚ`) matching Section 2.2 (Eq. (2.11)), exact agreement with
  `nilpotentOrbitDimB`/`C`/`D` on unipotent operators, additive splitting into semisimple factors
  plus cross-rank terms, and swap invariance.
- Symbol invariant of rigid surface operators (`symbol` via right-aligned addition, Eq. (2.12)),
  illustrated by Eq. (2.13), and its exact `swap` invariance and row-contribution characterization.

## Main declarations

- `Papers.arxiv_1711_03463.RigidSurfaceOpB`, `Papers.arxiv_1711_03463.RigidSurfaceOpC`,
  `Papers.arxiv_1711_03463.RigidSurfaceOpD`
- `Papers.arxiv_1711_03463.prop_Pb`, `Papers.arxiv_1711_03463.prop_Pc`,
  `Papers.arxiv_1711_03463.prop_Pd`
- `Papers.arxiv_1711_03463.RigidSurfaceOpB.dim`, `Papers.arxiv_1711_03463.RigidSurfaceOpC.dim`,
  `Papers.arxiv_1711_03463.RigidSurfaceOpD.dim`
- `Papers.arxiv_1711_03463.RigidSurfaceOpB.symbol`,
  `Papers.arxiv_1711_03463.RigidSurfaceOpC.symbol`,
  `Papers.arxiv_1711_03463.RigidSurfaceOpD.symbol`
- `Papers.arxiv_1711_03463.example_symboladd`

## Source correspondence

- `arXiv:1711.03463v3` (`Rigid_surface_operators_and_Symbol_Invariant_of_Partitions.tex`):
  - Section 2.1 (Propositions 2.1–2.3, L370–399) ↔ `prop_Pb`, `prop_Pc`, `prop_Pd`,
    `RigidSurfaceOpB`, `RigidSurfaceOpC`, `RigidSurfaceOpD`
  - Section 2.2 (Eqs. (2.11)–(2.13), L404–431) ↔ `dim`, `symbol`, `example_symboladd`
-/

public section

open Nat.Partition

namespace Papers.arxiv_1711_03463

/-! ### 1. Conjugate-row parity properties of rigid partitions -/

/-- In a rigid $B_n$ partition $\nu \in \mathcal{P}_1(2n+1)$, the longest conjugate row has odd
length, consecutive pairs $(s_{2k+2}, s_{2k+3})$ (`0`-indexed: `2 * k + 1` and `2 * k + 2`) have
equal parity, and if the number of conjugate rows is even then the shortest conjugate row has even
length. -/
theorem prop_Pb {n : ℕ} {ν : (2 * n + 1).Partition} (h : ν.IsRigidTypeB) :
    Odd (conjRow ν 0) ∧
      (∀ k : ℕ, conjRow ν (2 * k + 1) % 2 = conjRow ν (2 * k + 2) % 2) ∧
      (Even (conjRows ν).length → Even (conjRow ν ((conjRows ν).length - 1))) := by
  refine ⟨?_, (isEvenPartEvenMult_iff_conjRow_mod_two ν).mp h.1, ?_⟩
  · rw [conjRow_zero_eq_card]
    exact odd_card_parts_of_isEvenPartEvenMult h.1
  · intro heven
    exact even_conjRow_last_of_isRigidTypeB h heven

/-- In a rigid $C_n$ partition $\mu \in \mathcal{P}_{-1}(2n)$, consecutive conjugate-row pairs
$(s_{2k+1}, s_{2k+2})$ (`0`-indexed: `2 * k` and `2 * k + 1`) have equal parity, and if the number
of conjugate rows is odd then the shortest conjugate row has even length. -/
theorem prop_Pc {n : ℕ} {μ : (2 * n).Partition} (h : μ.IsRigidTypeC) :
    (∀ k : ℕ, conjRow μ (2 * k) % 2 = conjRow μ (2 * k + 1) % 2) ∧
      (Odd (conjRows μ).length → Even (conjRow μ ((conjRows μ).length - 1))) :=
  ⟨(isOddPartEvenMult_iff_conjRow_mod_two μ).mp h.1,
    fun hodd ↦ even_conjRow_last_of_isRigidTypeC h hodd⟩

/-- In a rigid $D_n$ partition $\mu \in \mathcal{P}_1(2n)$, the longest conjugate row has even
length, consecutive pairs $(s_{2k+2}, s_{2k+3})$ (`0`-indexed: `2 * k + 1` and `2 * k + 2`) have
equal parity, and if the number of conjugate rows is even then the shortest conjugate row has even
length. -/
theorem prop_Pd {n : ℕ} {μ : (2 * n).Partition} (h : IsRigidTypeD μ) :
    Even (conjRow μ 0) ∧
      (∀ k : ℕ, conjRow μ (2 * k + 1) % 2 = conjRow μ (2 * k + 2) % 2) ∧
      (Even (conjRows μ).length → Even (conjRow μ ((conjRows μ).length - 1))) := by
  refine ⟨?_, (isEvenPartEvenMult_iff_conjRow_mod_two μ).mp h.1, ?_⟩
  · rw [conjRow_zero_eq_card]
    exact even_card_parts_of_isEvenPartEvenMult h.1
  · intro heven
    by_cases hlen : 0 < (conjRows μ).length
    · exact even_conjRow_last_of_isRigidTypeD h hlen heven
    · have h0 : (conjRows μ).length = 0 := Nat.eq_zero_of_not_pos hlen
      rw [h0, Nat.zero_sub, conjRow_zero_eq_card]
      exact even_card_parts_of_isEvenPartEvenMult h.1

/-! ### 2. Rigid semisimple surface operators in types $B_n$, $C_n$, and $D_n$ -/

/-- The empty partition of `2 * 0 = 0`, representing the trivial semisimple factor $\emptyset$. -/
@[expose] def emptyEvenPartition : (2 * 0).Partition :=
  Nat.Partition.ofList [] rfl

theorem emptyEvenPartition_parts : emptyEvenPartition.parts = 0 := rfl

theorem emptyEvenPartition_conjRows : conjRows emptyEvenPartition = [] :=
  conjRows_eq_nil_iff.mpr rfl

theorem isRigidTypeC_emptyEvenPartition : emptyEvenPartition.IsRigidTypeC := by
  rw [isRigidTypeC_iff_conjRows, emptyEvenPartition_conjRows]
  refine ⟨by simp, fun k ↦ by simp [conjRow_def, emptyEvenPartition_conjRows], fun k ↦ ?_⟩
  simp [conjRow_def, emptyEvenPartition_conjRows]

theorem isRigidTypeD_emptyEvenPartition : IsRigidTypeD emptyEvenPartition := by
  rw [isRigidTypeD_iff_conjRows, emptyEvenPartition_conjRows]
  refine ⟨by simp, by simp [conjRow_def, emptyEvenPartition_conjRows],
    fun k ↦ by simp [conjRow_def, emptyEvenPartition_conjRows], fun k ↦ ?_⟩
  simp [conjRow_def, emptyEvenPartition_conjRows]

/-- A rigid semisimple surface operator in the $B_n$ ($\mathrm{SO}(2n+1)$) theory: a pair
$(\lambda'; \lambda'')$ where $\lambda'$ is a rigid $B_k$ partition of $2k+1$ and $\lambda''$ is
a rigid $D_{n-k}$ partition of $2(n-k)$, with $k \le n$. -/
structure RigidSurfaceOpB (n : ℕ) where
  /-- Rank `k ≤ n` of the orthogonal factor $\mathfrak{so}(2k+1)$. -/
  k : ℕ
  /-- Bound `k ≤ n` ensuring $2(n - k) \ge 0$. -/
  hk : k ≤ n
  /-- Rigid $B_k$ partition $\lambda' \in \mathcal{P}_1(2k+1)$. -/
  fst : (2 * k + 1).Partition
  /-- Rigid $D_{n-k}$ partition $\lambda'' \in \mathcal{P}_1(2(n-k))$. -/
  snd : (2 * (n - k)).Partition
  /-- Rigidity of $\lambda'$ in type $B_k$. -/
  fst_rigid : fst.IsRigidTypeB
  /-- Rigidity of $\lambda''$ in type $D_{n-k}$. -/
  snd_rigid : IsRigidTypeD snd

/-- A rigid semisimple surface operator in the $C_n$ ($\mathrm{Sp}(2n)$) theory: an ordered pair
$(\lambda'; \lambda'')$ where $\lambda'$ is a rigid $C_k$ partition of $2k$ and $\lambda''$ is a
rigid $C_{n-k}$ partition of $2(n-k)$, with $k \le n$. (Physical $C_n$ operators are unordered
pairs, identified via `RigidSurfaceOpC.UnorderedEquiv`.) -/
structure RigidSurfaceOpC (n : ℕ) where
  /-- Rank `k ≤ n` of the first symplectic factor $\mathfrak{sp}(2k)$. -/
  k : ℕ
  /-- Bound `k ≤ n`. -/
  hk : k ≤ n
  /-- Rigid $C_k$ partition $\lambda' \in \mathcal{P}_{-1}(2k)$. -/
  fst : (2 * k).Partition
  /-- Rigid $C_{n-k}$ partition $\lambda'' \in \mathcal{P}_{-1}(2(n-k))$. -/
  snd : (2 * (n - k)).Partition
  /-- Rigidity of $\lambda'$ in type $C_k$. -/
  fst_rigid : fst.IsRigidTypeC
  /-- Rigidity of $\lambda''$ in type $C_{n-k}$. -/
  snd_rigid : snd.IsRigidTypeC

/-- A rigid semisimple surface operator in the $D_n$ ($\mathrm{SO}(2n)$) theory: an ordered pair
$(\lambda'; \lambda'')$ where $\lambda'$ is a rigid $D_k$ partition of $2k$ and $\lambda''$ is a
rigid $D_{n-k}$ partition of $2(n-k)$, with $k \le n$. -/
structure RigidSurfaceOpD (n : ℕ) where
  /-- Rank `k ≤ n` of the first orthogonal factor $\mathfrak{so}(2k)$. -/
  k : ℕ
  /-- Bound `k ≤ n`. -/
  hk : k ≤ n
  /-- Rigid $D_k$ partition $\lambda' \in \mathcal{P}_1(2k)$. -/
  fst : (2 * k).Partition
  /-- Rigid $D_{n-k}$ partition $\lambda'' \in \mathcal{P}_1(2(n-k))$. -/
  snd : (2 * (n - k)).Partition
  /-- Rigidity of $\lambda'$ in type $D_k$. -/
  fst_rigid : IsRigidTypeD fst
  /-- Rigidity of $\lambda''$ in type $D_{n-k}$. -/
  snd_rigid : IsRigidTypeD snd

/-- Helper casting a partition along an equality of sizes while preserving its `parts` multiset. -/
@[expose] def castPartition {a b : ℕ} (h : a = b) (μ : a.Partition) : b.Partition :=
  ⟨μ.parts, fun hx ↦ μ.parts_pos hx, μ.parts_sum.trans h⟩

@[simp]
theorem castPartition_parts {a b : ℕ} (h : a = b) (μ : a.Partition) :
    (castPartition h μ).parts = μ.parts := rfl

@[simp]
theorem castPartition_conjRows {a b : ℕ} (h : a = b) (μ : a.Partition) :
    conjRows (castPartition h μ) = conjRows μ := by
  subst h; rfl

theorem castPartition_isRigidTypeC {k₁ k₂ : ℕ} (h : k₁ = k₂) {μ : (2 * k₁).Partition}
    (hr : μ.IsRigidTypeC) : (castPartition (congrArg (2 * ·) h) μ).IsRigidTypeC := by
  subst h; exact hr

theorem castPartition_isRigidTypeD {k₁ k₂ : ℕ} (h : k₁ = k₂) {μ : (2 * k₁).Partition}
    (hr : IsRigidTypeD μ) : IsRigidTypeD (castPartition (congrArg (2 * ·) h) μ) := by
  subst h; exact hr

namespace RigidSurfaceOpB

/-- Embed a rigid unipotent $B_n$ partition as the surface operator $(\lambda; \emptyset)_B$. -/
@[expose] def ofUnipotent {n : ℕ} (ν : (2 * n + 1).Partition) (h : ν.IsRigidTypeB) :
    RigidSurfaceOpB n where
  k := n
  hk := le_rfl
  fst := ν
  snd := castPartition (congrArg (2 * ·) (Nat.sub_self n).symm) emptyEvenPartition
  fst_rigid := h
  snd_rigid := castPartition_isRigidTypeD (Nat.sub_self n).symm isRigidTypeD_emptyEvenPartition

/-- Whether a $B_n$ surface operator is unipotent ($\lambda'' = \emptyset$, i.e. $k = n$). -/
@[expose] def IsUnipotent {n : ℕ} (op : RigidSurfaceOpB n) : Prop := op.k = n

end RigidSurfaceOpB

namespace RigidSurfaceOpC

/-- Embed a rigid unipotent $C_n$ partition as the surface operator $(\lambda; \emptyset)_C$. -/
@[expose] def ofUnipotent {n : ℕ} (μ : (2 * n).Partition) (h : μ.IsRigidTypeC) :
    RigidSurfaceOpC n where
  k := n
  hk := le_rfl
  fst := μ
  snd := castPartition (congrArg (2 * ·) (Nat.sub_self n).symm) emptyEvenPartition
  fst_rigid := h
  snd_rigid := castPartition_isRigidTypeC (Nat.sub_self n).symm isRigidTypeC_emptyEvenPartition

/-- Swap the two symplectic factors $(\lambda'; \lambda'')_C \mapsto (\lambda''; \lambda')_C$. -/
@[expose] def swap {n : ℕ} (op : RigidSurfaceOpC n) : RigidSurfaceOpC n where
  k := n - op.k
  hk := Nat.sub_le n op.k
  fst := op.snd
  snd := castPartition (congrArg (2 * ·) (Nat.sub_sub_self op.hk).symm) op.fst
  fst_rigid := op.snd_rigid
  snd_rigid := castPartition_isRigidTypeC (Nat.sub_sub_self op.hk).symm op.fst_rigid

/-- Unordered-pair equivalence on $C_n$ rigid surface operators: two operators represent the same
physical $\mathrm{Sp}(2n)$ surface operator if their underlying multisets of parts agree up to
swapping the two factors. -/
@[expose] def UnorderedEquiv {n : ℕ} (op₁ op₂ : RigidSurfaceOpC n) : Prop :=
  (op₁.fst.parts = op₂.fst.parts ∧ op₁.snd.parts = op₂.snd.parts) ∨
    (op₁.fst.parts = op₂.snd.parts ∧ op₁.snd.parts = op₂.fst.parts)

theorem unorderedEquiv_swap {n : ℕ} (op : RigidSurfaceOpC n) :
    op.UnorderedEquiv op.swap :=
  Or.inr ⟨rfl, rfl⟩

theorem swap_swap_parts {n : ℕ} (op : RigidSurfaceOpC n) :
    op.swap.swap.fst.parts = op.fst.parts ∧ op.swap.swap.snd.parts = op.snd.parts :=
  ⟨rfl, rfl⟩

end RigidSurfaceOpC

namespace RigidSurfaceOpD

/-- Embed a rigid unipotent $D_n$ partition as the surface operator $(\lambda; \emptyset)_D$. -/
@[expose] def ofUnipotent {n : ℕ} (μ : (2 * n).Partition) (h : IsRigidTypeD μ) :
    RigidSurfaceOpD n where
  k := n
  hk := le_rfl
  fst := μ
  snd := castPartition (congrArg (2 * ·) (Nat.sub_self n).symm) emptyEvenPartition
  fst_rigid := h
  snd_rigid := castPartition_isRigidTypeD (Nat.sub_self n).symm isRigidTypeD_emptyEvenPartition

/-- Swap the two orthogonal factors $(\lambda'; \lambda'')_D \mapsto (\lambda''; \lambda')_D$. -/
@[expose] def swap {n : ℕ} (op : RigidSurfaceOpD n) : RigidSurfaceOpD n where
  k := n - op.k
  hk := Nat.sub_le n op.k
  fst := op.snd
  snd := castPartition (congrArg (2 * ·) (Nat.sub_sub_self op.hk).symm) op.fst
  fst_rigid := op.snd_rigid
  snd_rigid := castPartition_isRigidTypeD (Nat.sub_sub_self op.hk).symm op.fst_rigid

/-- Unordered-pair equivalence on $D_n$ rigid surface operators. -/
@[expose] def UnorderedEquiv {n : ℕ} (op₁ op₂ : RigidSurfaceOpD n) : Prop :=
  (op₁.fst.parts = op₂.fst.parts ∧ op₁.snd.parts = op₂.snd.parts) ∨
    (op₁.fst.parts = op₂.snd.parts ∧ op₁.snd.parts = op₂.fst.parts)

theorem unorderedEquiv_swap {n : ℕ} (op : RigidSurfaceOpD n) :
    op.UnorderedEquiv op.swap :=
  Or.inr ⟨rfl, rfl⟩

end RigidSurfaceOpD

/-! ### 3. Dimension invariant (Section 2.2, Eq. (2.11)) -/

/-- Sum of squares of conjugate row lengths $\sum_j s_j^2$ of a partition `μ`. -/
@[expose] def sumSqConjRows {N : ℕ} (μ : N.Partition) : ℕ :=
  ((conjRows μ).map fun s ↦ s * s).sum

theorem sumSqConjRows_def {N : ℕ} (μ : N.Partition) :
    sumSqConjRows μ = ((conjRows μ).map fun s ↦ s * s).sum := rfl

/-- Number of odd parts $\sum_{k \text{ odd}} r_k$ of a partition `μ` (computable via the sorted
part list). -/
@[expose] def oddPartCount {N : ℕ} (μ : N.Partition) : ℕ :=
  ((μ.parts.sort (· ≥ ·)).filter (fun a ↦ a % 2 == 1)).length

theorem sumSqConjRows_eq_finset_sum {N : ℕ} (μ : N.Partition) :
    (sumSqConjRows μ : ℚ) =
      (Finset.range (μ.conjugate.parts.sort (· ≥ ·)).length).sum fun i ↦
        ((μ.conjugate.parts.sort (· ≥ ·)).getD i 0 : ℚ) ^ 2 := by
  have hlist : ∀ l : List ℕ,
      (((l.map fun s ↦ s * s).sum : ℕ) : ℚ) =
        (Finset.range l.length).sum fun i ↦ (l.getD i 0 : ℚ) ^ 2 := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.map_cons, List.sum_cons, Nat.cast_add, ih, List.length_cons,
        Finset.sum_range_succ']
      simp [sq, add_comm]
  exact hlist (conjRows μ)

theorem oddPartCount_eq_multiset_card {N : ℕ} (μ : N.Partition) :
    oddPartCount μ = (μ.parts.filter Odd).card := by
  unfold oddPartCount
  have hsort : (μ.parts.sort (· ≥ ·) : Multiset ℕ) = μ.parts := Multiset.sort_eq μ.parts (· ≥ ·)
  conv_rhs => rw [← hsort]
  rw [Multiset.filter_coe, Multiset.coe_card]
  exact congrArg List.length (List.filter_congr fun a _ ↦ by
    simp only [Nat.odd_iff, beq_eq_decide])

@[simp]
theorem sumSqConjRows_castPartition {a b : ℕ} (h : a = b) (μ : a.Partition) :
    sumSqConjRows (castPartition h μ) = sumSqConjRows μ := by
  subst h; rfl

@[simp]
theorem oddPartCount_castPartition {a b : ℕ} (h : a = b) (μ : a.Partition) :
    oddPartCount (castPartition h μ) = oddPartCount μ := by
  subst h; rfl

/-- Complex dimension of a rigid $B_n$ surface operator $(\lambda'; \lambda'')_B$:
$$d = 2n^2 + n - \tfrac{1}{2}\sum_k (s'_k)^2 - \tfrac{1}{2}\sum_k (s''_k)^2
+ \tfrac{1}{2}\sum_{k\text{ odd}} r'_k + \tfrac{1}{2}\sum_{k\text{ odd}} r''_k.$$ -/
@[expose] def RigidSurfaceOpB.dim {n : ℕ} (op : RigidSurfaceOpB n) : ℚ :=
  2 * (n : ℚ) ^ 2 + n -
    (sumSqConjRows op.fst : ℚ) / 2 - (sumSqConjRows op.snd : ℚ) / 2 +
    (oddPartCount op.fst : ℚ) / 2 + (oddPartCount op.snd : ℚ) / 2

theorem RigidSurfaceOpB.dim_def {n : ℕ} (op : RigidSurfaceOpB n) :
    op.dim = 2 * (n : ℚ) ^ 2 + n -
      (sumSqConjRows op.fst : ℚ) / 2 - (sumSqConjRows op.snd : ℚ) / 2 +
      (oddPartCount op.fst : ℚ) / 2 + (oddPartCount op.snd : ℚ) / 2 := rfl

/-- Complex dimension of a rigid $C_n$ surface operator $(\lambda'; \lambda'')_C$:
$$d = 2n^2 + n - \tfrac{1}{2}\sum_k (s'_k)^2 - \tfrac{1}{2}\sum_k (s''_k)^2
- \tfrac{1}{2}\sum_{k\text{ odd}} r'_k - \tfrac{1}{2}\sum_{k\text{ odd}} r''_k.$$ -/
@[expose] def RigidSurfaceOpC.dim {n : ℕ} (op : RigidSurfaceOpC n) : ℚ :=
  2 * (n : ℚ) ^ 2 + n -
    (sumSqConjRows op.fst : ℚ) / 2 - (sumSqConjRows op.snd : ℚ) / 2 -
    (oddPartCount op.fst : ℚ) / 2 - (oddPartCount op.snd : ℚ) / 2

theorem RigidSurfaceOpC.dim_def {n : ℕ} (op : RigidSurfaceOpC n) :
    op.dim = 2 * (n : ℚ) ^ 2 + n -
      (sumSqConjRows op.fst : ℚ) / 2 - (sumSqConjRows op.snd : ℚ) / 2 -
      (oddPartCount op.fst : ℚ) / 2 - (oddPartCount op.snd : ℚ) / 2 := rfl

/-- Complex dimension of a rigid $D_n$ surface operator $(\lambda'; \lambda'')_D$:
$$d = 2n^2 - n - \tfrac{1}{2}\sum_k (s'_k)^2 - \tfrac{1}{2}\sum_k (s''_k)^2
+ \tfrac{1}{2}\sum_{k\text{ odd}} r'_k + \tfrac{1}{2}\sum_{k\text{ odd}} r''_k.$$ -/
@[expose] def RigidSurfaceOpD.dim {n : ℕ} (op : RigidSurfaceOpD n) : ℚ :=
  2 * (n : ℚ) ^ 2 - n -
    (sumSqConjRows op.fst : ℚ) / 2 - (sumSqConjRows op.snd : ℚ) / 2 +
    (oddPartCount op.fst : ℚ) / 2 + (oddPartCount op.snd : ℚ) / 2

theorem RigidSurfaceOpD.dim_def {n : ℕ} (op : RigidSurfaceOpD n) :
    op.dim = 2 * (n : ℚ) ^ 2 - n -
      (sumSqConjRows op.fst : ℚ) / 2 - (sumSqConjRows op.snd : ℚ) / 2 +
      (oddPartCount op.fst : ℚ) / 2 + (oddPartCount op.snd : ℚ) / 2 := rfl

/-- Semisimple splitting formula for the $B_n$ surface-operator dimension:
`d(λ'; λ'') = dim_B(λ') + dim_D(λ'') + 2 (n - k) (2 k + 1)`. -/
theorem RigidSurfaceOpB.dim_eq_orbitDims {n : ℕ} (op : RigidSurfaceOpB n) :
    op.dim = op.fst.nilpotentOrbitDimB + op.snd.nilpotentOrbitDimD +
      2 * ((n - op.k : ℕ) : ℚ) * (2 * (op.k : ℚ) + 1) := by
  have hnk : ((n - op.k : ℕ) : ℚ) = (n : ℚ) - (op.k : ℚ) := Nat.cast_sub op.hk
  rw [RigidSurfaceOpB.dim, nilpotentOrbitDimB_def, nilpotentOrbitDimD_def,
    ← sumSqConjRows_eq_finset_sum, ← sumSqConjRows_eq_finset_sum,
    ← oddPartCount_eq_multiset_card, ← oddPartCount_eq_multiset_card, hnk]
  ring

/-- Semisimple splitting formula for the $C_n$ surface-operator dimension:
`d(λ'; λ'') = dim_C(λ') + dim_C(λ'') + 4 k (n - k)`. -/
theorem RigidSurfaceOpC.dim_eq_orbitDims {n : ℕ} (op : RigidSurfaceOpC n) :
    op.dim = op.fst.nilpotentOrbitDimC + op.snd.nilpotentOrbitDimC +
      4 * (op.k : ℚ) * ((n - op.k : ℕ) : ℚ) := by
  have hnk : ((n - op.k : ℕ) : ℚ) = (n : ℚ) - (op.k : ℚ) := Nat.cast_sub op.hk
  rw [RigidSurfaceOpC.dim, nilpotentOrbitDimC_def, nilpotentOrbitDimC_def,
    ← sumSqConjRows_eq_finset_sum, ← sumSqConjRows_eq_finset_sum,
    ← oddPartCount_eq_multiset_card, ← oddPartCount_eq_multiset_card, hnk]
  ring

/-- Semisimple splitting formula for the $D_n$ surface-operator dimension:
`d(λ'; λ'') = dim_D(λ') + dim_D(λ'') + 4 k (n - k)`. -/
theorem RigidSurfaceOpD.dim_eq_orbitDims {n : ℕ} (op : RigidSurfaceOpD n) :
    op.dim = op.fst.nilpotentOrbitDimD + op.snd.nilpotentOrbitDimD +
      4 * (op.k : ℚ) * ((n - op.k : ℕ) : ℚ) := by
  have hnk : ((n - op.k : ℕ) : ℚ) = (n : ℚ) - (op.k : ℚ) := Nat.cast_sub op.hk
  rw [RigidSurfaceOpD.dim, nilpotentOrbitDimD_def, nilpotentOrbitDimD_def,
    ← sumSqConjRows_eq_finset_sum, ← sumSqConjRows_eq_finset_sum,
    ← oddPartCount_eq_multiset_card, ← oddPartCount_eq_multiset_card, hnk]
  ring

theorem RigidSurfaceOpB.dim_ofUnipotent {n : ℕ} (ν : (2 * n + 1).Partition)
    (h : ν.IsRigidTypeB) :
    (RigidSurfaceOpB.ofUnipotent ν h).dim = ν.nilpotentOrbitDimB := by
  rw [RigidSurfaceOpB.dim_eq_orbitDims]
  have hsub : n - n = 0 := Nat.sub_self n
  have hzero : (RigidSurfaceOpB.ofUnipotent ν h).snd.nilpotentOrbitDimD = 0 := by
    have h0 : ((RigidSurfaceOpB.ofUnipotent ν h).snd).parts = 0 := rfl
    have hcr : conjRows (RigidSurfaceOpB.ofUnipotent ν h).snd = [] := by
      change conjRows (castPartition (congrArg (2 * ·) (Nat.sub_self n).symm)
        emptyEvenPartition) = []
      rw [castPartition_conjRows, emptyEvenPartition_conjRows]
    have hcard : (RigidSurfaceOpB.ofUnipotent ν h).snd.conjugate.parts = 0 := by
      have hsort := Multiset.sort_eq (RigidSurfaceOpB.ofUnipotent ν h).snd.conjugate.parts (· ≥ ·)
      rw [← hsort]
      have hnil : (RigidSurfaceOpB.ofUnipotent ν h).snd.conjugate.parts.sort (· ≥ ·) = [] := hcr
      rw [hnil]; rfl
    have hk0 : n - (RigidSurfaceOpB.ofUnipotent ν h).k = 0 := Nat.sub_self n
    rw [nilpotentOrbitDimD_def, h0, hcard, hk0]
    simp
  change ν.nilpotentOrbitDimB + (RigidSurfaceOpB.ofUnipotent ν h).snd.nilpotentOrbitDimD +
      2 * ((n - n : ℕ) : ℚ) * (2 * (n : ℚ) + 1) = ν.nilpotentOrbitDimB
  rw [hzero, hsub]
  simp

theorem RigidSurfaceOpC.dim_swap {n : ℕ} (op : RigidSurfaceOpC n) :
    op.swap.dim = op.dim := by
  simp only [RigidSurfaceOpC.dim, RigidSurfaceOpC.swap, sumSqConjRows_castPartition,
    oddPartCount_castPartition]
  ring

theorem RigidSurfaceOpD.dim_swap {n : ℕ} (op : RigidSurfaceOpD n) :
    op.swap.dim = op.dim := by
  simp only [RigidSurfaceOpD.dim, RigidSurfaceOpD.swap, sumSqConjRows_castPartition,
    oddPartCount_castPartition]
  ring

/-! ### 4. Symbol invariant of rigid surface operators -/

/-- Symbol invariant of a rigid $B_n$ surface operator $(\lambda'; \lambda'')_B$, given by the
right-aligned sum $\sigma_B(\lambda') + \sigma_D(\lambda'')$. -/
@[expose] def RigidSurfaceOpB.symbol {n : ℕ} (op : RigidSurfaceOpB n) : ClassicalSymbol :=
  symbolB op.fst + symbolD op.snd

/-- Symbol invariant of a rigid $C_n$ surface operator $(\lambda'; \lambda'')_C$, given by the
right-aligned sum $\sigma_C(\lambda') + \sigma_C(\lambda'')$. -/
@[expose] def RigidSurfaceOpC.symbol {n : ℕ} (op : RigidSurfaceOpC n) : ClassicalSymbol :=
  symbolC op.fst + symbolC op.snd

/-- Symbol invariant of a rigid $D_n$ surface operator $(\lambda'; \lambda'')_D$, given by the
right-aligned sum $\sigma_D(\lambda') + \sigma_D(\lambda'')$. -/
@[expose] def RigidSurfaceOpD.symbol {n : ℕ} (op : RigidSurfaceOpD n) : ClassicalSymbol :=
  symbolD op.fst + symbolD op.snd

/-- Row-contribution evaluation of `RigidSurfaceOpB.symbol`: every rigid $B_n$ surface operator
has symbol equivalent to `symbolFromConjRows .B (conjRows op.fst) + symbolFromConjRows .D
(conjRows op.snd)`. -/
theorem RigidSurfaceOpB.symbol_equiv_conjRows {n : ℕ} (op : RigidSurfaceOpB n) :
    op.symbol.Equiv
      (symbolFromConjRows .B (conjRows op.fst) + symbolFromConjRows .D (conjRows op.snd)) :=
  ClassicalSymbol.equiv_add
    (symbolB_equiv_symbolFromConjRows op.fst_rigid.1)
    (symbolD_equiv_symbolFromConjRows_of_isRigidTypeD op.snd_rigid)

/-- Row-contribution evaluation of `RigidSurfaceOpC.symbol`. -/
theorem RigidSurfaceOpC.symbol_equiv_conjRows {n : ℕ} (op : RigidSurfaceOpC n) :
    op.symbol.Equiv
      (symbolFromConjRows .C (conjRows op.fst) + symbolFromConjRows .C (conjRows op.snd)) :=
  ClassicalSymbol.equiv_add
    (symbolC_equiv_symbolFromConjRows op.fst_rigid.1)
    (symbolC_equiv_symbolFromConjRows op.snd_rigid.1)

/-- Row-contribution evaluation of `RigidSurfaceOpD.symbol`. -/
theorem RigidSurfaceOpD.symbol_equiv_conjRows {n : ℕ} (op : RigidSurfaceOpD n) :
    op.symbol.Equiv
      (symbolFromConjRows .D (conjRows op.fst) + symbolFromConjRows .D (conjRows op.snd)) :=
  ClassicalSymbol.equiv_add
    (symbolD_equiv_symbolFromConjRows_of_isRigidTypeD op.fst_rigid)
    (symbolD_equiv_symbolFromConjRows_of_isRigidTypeD op.snd_rigid)

theorem RigidSurfaceOpC.symbol_swap {n : ℕ} (op : RigidSurfaceOpC n) :
    op.swap.symbol = op.symbol := by
  have hcast : ∀ {k₁ k₂ : ℕ} (h : k₁ = k₂) (μ : (2 * k₁).Partition),
      symbolC (castPartition (congrArg (2 * ·) h) μ) = symbolC μ := by
    intro k₁ k₂ h μ; subst h; rfl
  change symbolC op.snd +
      symbolC (castPartition (congrArg (2 * ·) (Nat.sub_sub_self op.hk).symm) op.fst) =
    symbolC op.fst + symbolC op.snd
  rw [hcast (Nat.sub_sub_self op.hk).symm op.fst, ClassicalSymbol.add_comm]

theorem RigidSurfaceOpD.symbol_swap {n : ℕ} (op : RigidSurfaceOpD n) :
    op.swap.symbol = op.symbol := by
  have hcast : ∀ {k₁ k₂ : ℕ} (h : k₁ = k₂) (μ : (2 * k₁).Partition),
      symbolD (castPartition (congrArg (2 * ·) h) μ) = symbolD μ := by
    intro k₁ k₂ h μ; subst h; rfl
  change symbolD op.snd +
      symbolD (castPartition (congrArg (2 * ·) (Nat.sub_sub_self op.hk).symm) op.fst) =
    symbolD op.fst + symbolD op.snd
  rw [hcast (Nat.sub_sub_self op.hk).symm op.fst, ClassicalSymbol.add_comm]

/-- Concrete verification of right-aligned classical symbol addition:
`⟨[0, 0, 0, 0, 0, 1, 1], [1, 1, 1, 1, 1, 2]⟩ + ⟨[0, 0, 0, 1, 1, 1], [1, 1, 1, 1, 1]⟩ =
⟨[0, 0, 0, 0, 1, 2, 2], [1, 2, 2, 2, 2, 3]⟩`. -/
theorem example_symboladd :
    (⟨[0, 0, 0, 0, 0, 1, 1], [1, 1, 1, 1, 1, 2]⟩ : ClassicalSymbol) +
      ⟨[0, 0, 0, 1, 1, 1], [1, 1, 1, 1, 1]⟩ =
      ⟨[0, 0, 0, 0, 1, 2, 2], [1, 2, 2, 2, 2, 3]⟩ := by
  ext <;> rfl

/-- Computable odd-part count directly from conjugate rows `rows`: the sum of `rows[2k] -
rows[2k+1]`. -/
theorem oddPartCount_eq_sum_odd_mults {N : ℕ} (μ : N.Partition) :
    oddPartCount μ =
      (Finset.range (conjRows μ).length).sum fun i ↦
        if i % 2 = 0 then conjRow μ i - conjRow μ (i + 1) else 0 := by
  rw [oddPartCount_eq_multiset_card]
  have hbound : ∀ a ∈ μ.parts, a ≤ (conjRows μ).length := by
    intro a ha
    have hpos : 0 < a := μ.parts_pos ha
    have hlt : a - 1 < (conjRows μ).length := by
      have h1 : 0 < conjRow μ (a - 1) := by
        rw [conjRow_eq_card_filter_lt]
        exact Multiset.card_pos_iff_exists_mem.mpr ⟨a, Multiset.mem_filter.mpr ⟨ha, by omega⟩⟩
      by_contra hge
      have h0 : conjRow μ (a - 1) = 0 := by
        rw [conjRow_def, List.getD_eq_default _ _ (Nat.le_of_not_lt hge)]
      omega
    omega
  have hsum : (μ.parts.filter Odd).card =
      (Finset.range (conjRows μ).length).sum fun i ↦
        if i % 2 = 0 then μ.parts.count (i + 1) else 0 := by
    have h1 : (μ.parts.filter Odd).card =
        (Finset.range ((conjRows μ).length + 1)).sum fun a ↦
          if Odd a then μ.parts.count a else 0 := by
      have hsub : ∀ a ∈ μ.parts.filter Odd, a ∈ Finset.range ((conjRows μ).length + 1) := by
        intro a ha
        rw [Finset.mem_range]
        exact Nat.lt_succ_of_le (hbound a (Multiset.mem_filter.mp ha).1)
      have hcard : ∀ s : Multiset ℕ, (∀ a ∈ s, a ∈ Finset.range ((conjRows μ).length + 1)) →
          s.card = (Finset.range ((conjRows μ).length + 1)).sum (fun a ↦ s.count a) := by
        intro s hs
        induction s using Multiset.induction_on with
        | empty => simp
        | cons x t ih =>
          rw [Multiset.card_cons, ih (fun a ha ↦ hs a (Multiset.mem_cons_of_mem ha))]
          have hx : x ∈ Finset.range ((conjRows μ).length + 1) := hs x (Multiset.mem_cons_self ..)
          simp only [Multiset.count_cons, Finset.sum_add_distrib, Finset.sum_ite_eq', hx,
            ↓reduceIte]
      rw [hcard _ hsub]
      apply Finset.sum_congr rfl
      intro a _
      by_cases ho : Odd a <;> simp [ho]
    rw [h1, Finset.sum_range_succ']
    simp only [Nat.not_odd_zero, ↓reduceIte, add_zero]
    apply Finset.sum_congr rfl
    intro i _
    have hpar : Odd (i + 1) ↔ i % 2 = 0 := by rw [Nat.odd_iff]; omega
    simp [hpar]
  rw [hsum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i % 2 = 0 <;> simp [hi, count_succ_eq_conjRow_sub]

/-- Any strictly decreasing list (`IsChain (· > ·)`) is weakly decreasing (`SortedGE`). -/
theorem sortedGE_of_isChain_gt {l : List ℕ} (h : l.IsChain (· > ·)) : l.SortedGE := by
  rw [List.sortedGE_iff_pairwise]
  exact (List.isChain_iff_pairwise.mp h).imp fun {a b} hab ↦ Nat.le_of_lt hab

/-- Helper constructing a rigid $B_k$ partition from its conjugate-row list `rows`. -/
theorem isRigidTypeB_ofConjRows {k : ℕ} (rows : List ℕ)
    (hpos : ∀ x ∈ rows, 0 < x) (hsum : rows.sum = 2 * k + 1)
    (hchain : rows.IsChain (· > ·)) (hodd0 : Odd (rows.getD 0 0))
    (hpar : ∀ j : ℕ, rows.getD (2 * j + 1) 0 % 2 = rows.getD (2 * j + 2) 0 % 2)
    (hdiff : ∀ j : ℕ, rows.getD (2 * j) 0 - rows.getD (2 * j + 1) 0 ≠ 2) :
    (ofConjRows rows hsum).IsRigidTypeB := by
  have hcr : conjRows (ofConjRows rows hsum) = rows :=
    conjRows_ofConjRows_of_pos rows hpos (sortedGE_of_isChain_gt hchain) hsum
  rw [isRigidTypeB_iff_conjRows, hcr]
  refine ⟨hchain, ?_, ?_, ?_⟩
  · simpa only [conjRow_def, hcr] using hodd0
  · intro j; simpa only [conjRow_def, hcr] using hpar j
  · intro j; simpa only [conjRow_def, hcr] using hdiff j

/-- Helper constructing a rigid $D_k$ partition from its conjugate-row list `rows`. -/
theorem isRigidTypeD_ofConjRows {k : ℕ} (rows : List ℕ)
    (hpos : ∀ x ∈ rows, 0 < x) (hsum : rows.sum = 2 * k)
    (hchain : rows.IsChain (· > ·)) (heven0 : Even (rows.getD 0 0))
    (hpar : ∀ j : ℕ, rows.getD (2 * j + 1) 0 % 2 = rows.getD (2 * j + 2) 0 % 2)
    (hdiff : ∀ j : ℕ, rows.getD (2 * j) 0 - rows.getD (2 * j + 1) 0 ≠ 2) :
    IsRigidTypeD (ofConjRows rows hsum) := by
  have hcr : conjRows (ofConjRows rows hsum) = rows :=
    conjRows_ofConjRows_of_pos rows hpos (sortedGE_of_isChain_gt hchain) hsum
  rw [isRigidTypeD_iff_conjRows, hcr]
  refine ⟨hchain, ?_, ?_, ?_⟩
  · simpa only [conjRow_def, hcr] using heven0
  · intro j; simpa only [conjRow_def, hcr] using hpar j
  · intro j; simpa only [conjRow_def, hcr] using hdiff j

/-- Helper constructing a rigid $C_k$ partition from its conjugate-row list `rows`. -/
theorem isRigidTypeC_ofConjRows {k : ℕ} (rows : List ℕ)
    (hpos : ∀ x ∈ rows, 0 < x) (hsum : rows.sum = 2 * k)
    (hchain : rows.IsChain (· > ·))
    (hpar : ∀ j : ℕ, rows.getD (2 * j) 0 % 2 = rows.getD (2 * j + 1) 0 % 2)
    (hdiff : ∀ j : ℕ, rows.getD (2 * j + 1) 0 - rows.getD (2 * j + 2) 0 ≠ 2) :
    (ofConjRows rows hsum).IsRigidTypeC := by
  have hcr : conjRows (ofConjRows rows hsum) = rows :=
    conjRows_ofConjRows_of_pos rows hpos (sortedGE_of_isChain_gt hchain) hsum
  rw [isRigidTypeC_iff_conjRows, hcr]
  refine ⟨hchain, ?_, ?_⟩
  · intro j; simpa only [conjRow_def, hcr] using hpar j
  · intro j; simpa only [conjRow_def, hcr] using hdiff j

/-- Non-vacuity witness: a nontrivial rigid semisimple $B_6$ surface operator `(2^2 1^3; 1^6)`
(`k = 3`, `n = 6`, conjugate rows `([5, 2], [6])`) with dimension `50` and normalized symbol
`⟨[1, 1, 1], [1, 2]⟩`. -/
theorem exists_nontrivial_rigidSurfaceOpB :
    ∃ op : RigidSurfaceOpB 6,
      op.k = 3 ∧ op.dim = 50 ∧ op.symbol.Equiv ⟨[1, 1, 1], [1, 2]⟩ := by
  let p1 : (2 * 3 + 1).Partition := ofConjRows [5, 2] rfl
  let p2 : (2 * (6 - 3)).Partition := ofConjRows [6] rfl
  have hc1 : conjRows p1 = [5, 2] :=
    conjRows_ofConjRows_of_pos [5, 2] (by decide) (sortedGE_of_isChain_gt (by decide)) rfl
  have hc2 : conjRows p2 = [6] :=
    conjRows_ofConjRows_of_pos [6] (by decide) (sortedGE_of_isChain_gt (by decide)) rfl
  have hp1 : p1.IsRigidTypeB := isRigidTypeB_ofConjRows [5, 2]
    (by decide) rfl (by decide) (by decide)
    (fun j ↦ by rcases j with _ | j <;> simp [List.getD])
    (fun j ↦ by
      rcases j with _ | j
      · decide
      · rw [List.getD_eq_default _ _ (by dsimp; omega),
            List.getD_eq_default _ _ (by dsimp; omega)]
        decide)
  have hp2 : IsRigidTypeD p2 := isRigidTypeD_ofConjRows [6]
    (by decide) rfl (by decide) (by decide)
    (fun j ↦ by simp [List.getD])
    (fun j ↦ by
      rcases j with _ | j
      · decide
      · rw [List.getD_eq_default _ _ (by dsimp; omega),
            List.getD_eq_default _ _ (by dsimp; omega)]
        decide)
  let op : RigidSurfaceOpB 6 := ⟨3, by omega, p1, p2, hp1, hp2⟩
  refine ⟨op, rfl, ?_, ?_⟩
  · have hodd1 : oddPartCount p1 = 3 := by
      rw [oddPartCount_eq_sum_odd_mults, hc1]
      simp [conjRow_def, hc1, Finset.sum_range_succ]
    have hodd2 : oddPartCount p2 = 6 := by
      rw [oddPartCount_eq_sum_odd_mults, hc2]
      simp [conjRow_def, hc2]
    simp [op, RigidSurfaceOpB.dim, sumSqConjRows, hc1, hc2, hodd1, hodd2]
    norm_num
  · refine op.symbol_equiv_conjRows.trans ?_
    change (symbolFromConjRows .B (conjRows p1) + symbolFromConjRows .D (conjRows p2)).Equiv
      ⟨[1, 1, 1], [1, 2]⟩
    rw [hc1, hc2]
    ext <;> rfl

end Papers.arxiv_1711_03463
