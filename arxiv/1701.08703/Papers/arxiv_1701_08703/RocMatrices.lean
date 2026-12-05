module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manfred Droste, Werner Kuich, "Weighted
   omega-Restricted One Counter Automata", arXiv:1701.08703, https://arxiv.org/abs/1701.08703,
   DOI: https://doi.org/10.23638/LMCS-14(1:21)2018. Original paper copyright (c) 2017 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Finite.Basic
public import Papers.arxiv_1701_08703.CompleteSemiring

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Restricted One-Counter Matrices and Star Factorization

This module formalizes the first part of Section 2 (`main.tex:373-471`) of Manfred Droste and
Werner Kuich, *Weighted omega-Restricted One Counter Automata* (`arXiv:1701.08703`, LMCS
14(1:21), 2018).

## Main definitions

- `infMatMul`, `infMatOne`, `infMatPow`, `infMatStar`, `infMatPlus`: block-matrix multiplication,
  powers, Kleene star `M^*`, and plus `M^+` on infinite matrices over a complete semiring.
- `PushdownMatrix`: pushdown transition matrix `M ∈ (S^{n × n})^{Γ^* × Γ^*}` (`main.tex:383-398`).
- `RocMatrix` and `IsRocMatrix`: restricted one-counter (roc) matrix `M ∈ (S^{n × n})^{p^* × p^*}`
  with push/keep/pop blocks `A = M_{p, p^2}`, `C = M_{p, p}`, `B = M_{p, ε}` (`main.tex:402-422`).
- `ValidFinPath`: valid counter trajectories for roc-matrix finite paths.

## Main results

- `RocMatrix.toPushdownMatrix`: every roc-matrix is a pushdown transition matrix (`main.tex:680`).
- `thm_2_1`: `(M^*)_{p^{i+1}, ε} = (M^*)_{p, ε} (M^*)_{p^i, ε}`.
- `cor_2_2`: `(M^*)_{p^i, ε} = ((M^*)_{p, ε})^i`.
-/

public section

namespace Papers.arxiv_1701_08703

universe u v w

/-! ### Infinite block matrices and path expansions -/

section InfMatrix

variable {Q : Type*} [Small.{u} Q] {A : Type w} [Semiring A] [CompleteSemiring.{u} A]

/-- Block-matrix multiplication `(M * N)_{r, s} = ∑_t M_{r, t} * N_{t, s}` on `Q × Q` matrices. -/
noncomputable def infMatMul (M N : Q → Q → A) (r s : Q) : A :=
  csum.{u} (fun t : Q ↦ M r t * N t s)

/-- Entrywise expansion of infinite matrix multiplication. -/
theorem infMatMul_apply (M N : Q → Q → A) (r s : Q) :
    infMatMul.{u} M N r s = csum.{u} (fun t : Q ↦ M r t * N t s) := by rfl

/-- Identity infinite matrix `1_{r, s} = if r = s then 1 else 0`. -/
noncomputable def infMatOne (r s : Q) : A := by
  classical
  exact if r = s then 1 else 0

/-- Powers `M^m` of an infinite matrix `M : Q → Q → A`. -/
noncomputable def infMatPow (M : Q → Q → A) : ℕ → Q → Q → A
  | 0 => infMatOne
  | m + 1 => infMatMul.{u} M (infMatPow M m)

/-- Kleene star `M^* = ∑_{m ≥ 0} M^m` of an infinite matrix `M : Q → Q → A`. -/
noncomputable def infMatStar (M : Q → Q → A) (r s : Q) : A :=
  csum.{u} (fun m : ℕ ↦ infMatPow.{u} M m r s)

/-- Kleene plus `M^+ = ∑_{m ≥ 0} M^{m + 1}` of an infinite matrix `M : Q → Q → A`. -/
noncomputable def infMatPlus (M : Q → Q → A) (r s : Q) : A :=
  csum.{u} (fun m : ℕ ↦ infMatPow.{u} M (m + 1) r s)

/-- Expansion of `infMatStar` as a sum of powers. -/
theorem infMatStar_eq_csum (M : Q → Q → A) (r s : Q) :
    infMatStar.{u} M r s = csum.{u} (fun m : ℕ ↦ infMatPow.{u} M m r s) := by rfl

/-- Expansion of `infMatPlus` as a sum of positive powers. -/
theorem infMatPlus_eq_csum (M : Q → Q → A) (r s : Q) :
    infMatPlus.{u} M r s = csum.{u} (fun m : ℕ ↦ infMatPow.{u} M (m + 1) r s) := by rfl

omit [Small.{u} Q] [CompleteSemiring.{u} A] in
/-- Diagonal entry of `infMatOne`. -/
@[simp]
theorem infMatOne_self (r : Q) : infMatOne (A := A) r r = 1 := by
  classical
  simp [infMatOne]

omit [Small.{u} Q] [CompleteSemiring.{u} A] in
/-- Off-diagonal entry of `infMatOne`. -/
theorem infMatOne_of_ne {r s : Q} (h : r ≠ s) : infMatOne (A := A) r s = 0 := by
  classical
  simp [infMatOne, h]

/-- Zero-th power is the identity matrix. -/
@[simp]
theorem infMatPow_zero (M : Q → Q → A) (r s : Q) :
    infMatPow.{u} M 0 r s = infMatOne r s := by rfl

/-- Successor power unfolds as left multiplication by `M`. -/
theorem infMatPow_succ (M : Q → Q → A) (m : ℕ) (r s : Q) :
    infMatPow.{u} M (m + 1) r s = csum.{u} (fun t : Q ↦ M r t * infMatPow.{u} M m t s) := by rfl

/-- First power equals `M`. -/
@[simp]
theorem infMatPow_one (M : Q → Q → A) (r s : Q) :
    infMatPow.{u} M 1 r s = M r s := by
  classical
  rw [infMatPow_succ]
  simp_rw [infMatPow_zero]
  have h : (fun t : Q ↦ M r t * infMatOne t s) = (fun t : Q ↦ if t = s then M r s else 0) := by
    funext t
    by_cases hts : t = s
    · subst hts; simp [infMatOne]
    · simp [infMatOne, hts]
  rw [h, csum_ite_eq]

/-- Star splits into identity plus `M^+`. -/
theorem infMatStar_eq_one_add_plus (M : Q → Q → A) (r s : Q) :
    infMatStar.{u} M r s = infMatOne r s + infMatPlus.{u} M r s := by
  unfold infMatStar infMatPlus
  exact csum_nat_succ (fun m ↦ infMatPow.{u} M m r s)

/-- `M * M^* = M^+`. -/
theorem infMatMul_star_eq_plus (M : Q → Q → A) (r s : Q) :
    infMatMul.{u} M (infMatStar.{u} M) r s = infMatPlus.{u} M r s := by
  unfold infMatMul infMatStar infMatPlus
  simp_rw [mul_csum]
  rw [csum_comm]
  rfl

/-- Weight of a finite path `(r, p 0, p 1, ..., p (m - 1), s)` of length `m + 1`. -/
def pathWeight (M : Q → Q → A) (r s : Q) : {m : ℕ} → (Fin m → Q) → A
  | 0, _ => M r s
  | _ + 1, p => M r (p 0) * pathWeight M (p 0) s (fun t ↦ p t.succ)

/-- Path expansion of `M^{m + 1}` (`main.tex:437-440`). -/
theorem infMatPow_succ_eq_csum_pathWeight (M : Q → Q → A) (m : ℕ) (r s : Q) :
    infMatPow.{u} M (m + 1) r s = csum.{u} (fun p : Fin m → Q ↦ pathWeight M r s p) := by
  induction m generalizing r with
  | zero =>
    rw [infMatPow_one]
    let _ : Unique (Fin 0 → Q) :=
      { default := Fin.elim0
        uniq := fun f ↦ funext (fun x ↦ x.elim0) }
    rw [csum_unique]
    rfl
  | succ m ih =>
    rw [infMatPow_succ]
    simp_rw [ih, mul_csum]
    let e : (Σ t : Q, Fin m → Q) ≃ (Fin (m + 1) → Q) :=
      { toFun := fun ⟨t, p⟩ ↦ Fin.cons t p
        invFun := fun q ↦ ⟨q 0, fun i ↦ q i.succ⟩
        left_inv := fun ⟨t, p⟩ ↦ by
          refine Sigma.ext rfl (heq_of_eq ?_)
          funext i; rfl
        right_inv := fun q ↦ by
          funext i
          cases i using Fin.cases with
          | zero => rfl
          | succ j => rfl }
    rw [← csum_sigma_equiv e]
    refine csum_congr (fun t ↦ csum_congr (fun p ↦ ?_))
    rfl

/-- `k`-th vertex of the path `(r, p 0, ..., p (m - 1), s)` for `0 ≤ k ≤ m + 1`. -/
def pathVertex {Q : Type*} (r s : Q) {m : ℕ} (p : Fin m → Q) (k : ℕ) : Q :=
  if k = 0 then r
  else if hk : k - 1 < m then p ⟨k - 1, hk⟩
  else s

@[simp]
theorem pathVertex_zero {Q : Type*} (r s : Q) {m : ℕ} (p : Fin m → Q) :
    pathVertex r s p 0 = r := by
  simp [pathVertex]

theorem pathVertex_mid {Q : Type*} (r s : Q) {m : ℕ} (p : Fin m → Q) {k : ℕ} (hk : k < m) :
    pathVertex r s p (k + 1) = p ⟨k, hk⟩ := by
  simp [pathVertex, hk]

theorem pathVertex_end {Q : Type*} (r s : Q) {m : ℕ} (p : Fin m → Q) :
    pathVertex r s p (m + 1) = s := by
  simp [pathVertex]

private theorem pathVertex_succ_shift {Q : Type*} (r s : Q) {m : ℕ} (p : Fin (m + 1) → Q) (k : ℕ) :
    pathVertex r s p (k + 1) = pathVertex (p 0) s (fun t ↦ p t.succ) k := by
  cases k with
  | zero => simp [pathVertex]
  | succ k' =>
    by_cases hk : k' < m
    · have hk1 : k' + 1 < m + 1 := by omega
      rw [pathVertex_mid _ _ _ hk1, pathVertex_mid _ _ _ hk]
      rfl
    · have h1 : ¬ k' + 1 < m + 1 := by omega
      simp [pathVertex, hk, h1]

omit [Small.{u} Q] [CompleteSemiring.{u} A] in
/-- Relate `pathWeight` to `listProdRange` along a step sequence. -/
theorem pathWeight_eq_listProdRange (M : Q → Q → A) (r s : Q) {m : ℕ} (p : Fin m → Q) :
    pathWeight M r s p =
      listProdRange (fun k ↦ M (pathVertex r s p k) (pathVertex r s p (k + 1))) 0 (m + 1) := by
  induction m generalizing r with
  | zero =>
    rw [listProdRange_succ_right _ (Nat.zero_le 0), listProdRange_self, one_mul]
    simp [pathWeight, pathVertex]
  | succ m ih =>
    rw [listProdRange_succ_left _ (Nat.zero_lt_succ _)]
    change M r (p 0) * pathWeight M (p 0) s (fun t ↦ p t.succ) =
      M (pathVertex r s p 0) (pathVertex r s p 1) *
        listProdRange (fun k ↦ M (pathVertex r s p k) (pathVertex r s p (k + 1))) 1 (m + 1 + 1)
    rw [pathVertex_zero, pathVertex_mid r s p (Nat.zero_lt_succ m)]
    congr 1
    rw [ih (p 0) (fun t ↦ p t.succ)]
    have hsh := listProdRange_shift
      (fun k ↦ M (pathVertex r s p k) (pathVertex r s p (k + 1))) 0 (m + 1) 1
    have h01 : (0 : ℕ) + 1 = 1 := rfl
    rw [h01] at hsh
    rw [hsh]
    refine listProdRange_congr (fun k _ _ ↦ ?_)
    rw [pathVertex_succ_shift, pathVertex_succ_shift]

omit [Small.{u} Q] [CompleteSemiring.{u} A] in
/-- Splitting `pathWeight` at an intermediate vertex `p ⟨m₁, _⟩ = c`. -/
theorem pathWeight_split (M : Q → Q → A) (r c s : Q) {m₁ m₂ : ℕ}
    (p : Fin (m₁ + 1 + m₂) → Q) (hc : p ⟨m₁, by omega⟩ = c) :
    pathWeight M r s p =
      pathWeight M r c (fun t : Fin m₁ ↦ p ⟨t.1, by omega⟩) *
        pathWeight M c s (fun t : Fin m₂ ↦ p ⟨m₁ + 1 + t.1, by omega⟩) := by
  rw [pathWeight_eq_listProdRange, pathWeight_eq_listProdRange, pathWeight_eq_listProdRange]
  rw [← listProdRange_mul_listProdRange _ (Nat.zero_le (m₁ + 1))
    (by omega : m₁ + 1 ≤ m₁ + 1 + m₂ + 1)]
  have hleft : ∀ k ≤ m₁ + 1,
      pathVertex r s p k = pathVertex r c (fun t : Fin m₁ ↦ p ⟨t.1, by omega⟩) k := by
    intro k hk
    cases k with
    | zero => simp
    | succ k' =>
      by_cases hlt : k' < m₁
      · rw [pathVertex_mid _ _ _ (by omega), pathVertex_mid _ _ _ hlt]
      · have heq : k' = m₁ := by omega
        rw [heq, pathVertex_mid _ _ _ (by omega), pathVertex_end, hc]
  have hright : ∀ k ≤ m₂ + 1,
      pathVertex r s p (k + (m₁ + 1)) =
        pathVertex c s (fun t : Fin m₂ ↦ p ⟨m₁ + 1 + t.1, by omega⟩) k := by
    intro k hk
    cases k with
    | zero =>
      rw [Nat.zero_add, pathVertex_mid _ _ _ (by omega), pathVertex_zero, hc]
    | succ k' =>
      by_cases hlt : k' < m₂
      · rw [show k' + 1 + (m₁ + 1) = (m₁ + 1 + k') + 1 by omega,
          pathVertex_mid _ _ _ (by omega), pathVertex_mid _ _ _ hlt]
      · have heq : k' = m₂ := by omega
        rw [heq, show m₂ + 1 + (m₁ + 1) = m₁ + 1 + m₂ + 1 by omega, pathVertex_end, pathVertex_end]
  congr 1
  · refine listProdRange_congr (fun k _ hkm ↦ ?_)
    rw [hleft k (by omega), hleft (k + 1) (by omega)]
  · have hsh := listProdRange_shift
      (fun k ↦ M (pathVertex r s p k) (pathVertex r s p (k + 1))) 0 (m₂ + 1) (m₁ + 1)
    have h0a : 0 + (m₁ + 1) = m₁ + 1 := Nat.zero_add _
    have h1a : m₂ + 1 + (m₁ + 1) = m₁ + 1 + m₂ + 1 := by omega
    rw [h0a, h1a] at hsh
    rw [hsh]
    refine listProdRange_congr (fun k _ hkm ↦ ?_)
    rw [hright k (by omega), show k + (m₁ + 1) + 1 = (k + 1) + (m₁ + 1) by omega,
      hright (k + 1) (by omega)]

omit [Small.{u} Q] [CompleteSemiring.{u} A] in
/-- Congruence for `pathWeight` when all step weights coincide. -/
theorem pathWeight_congr {M₁ M₂ : Q → Q → A} {r₁ r₂ s₁ s₂ : Q} {m : ℕ}
    {p₁ p₂ : Fin m → Q}
    (hstep : ∀ k : Fin (m + 1),
      M₁ (pathVertex r₁ s₁ p₁ k.1) (pathVertex r₁ s₁ p₁ (k.1 + 1)) =
      M₂ (pathVertex r₂ s₂ p₂ k.1) (pathVertex r₂ s₂ p₂ (k.1 + 1))) :
    pathWeight M₁ r₁ s₁ p₁ = pathWeight M₂ r₂ s₂ p₂ := by
  rw [pathWeight_eq_listProdRange, pathWeight_eq_listProdRange]
  exact listProdRange_congr (fun k _ hkm ↦ hstep ⟨k, hkm⟩)

end InfMatrix

/-! ### Pushdown transition matrices and restricted one-counter (roc) matrices -/

/-- A pushdown transition matrix `M ∈ (S^{n × n})^{Γ^* × Γ^*}` with pushdown alphabet `Γ`
and state set `Fin n` (`main.tex:383-398`). -/
@[ext]
structure PushdownMatrix (S : Type w) [Semiring S] (n : ℕ) (Γ : Type*) where
  /-- Block entry `M_{π₁, π₂} ∈ S^{n × n}`. -/
  toFun : List Γ → List Γ → Matrix (Fin n) (Fin n) S
  /-- For each `p ∈ Γ`, only finitely many blocks `M_{[p], π}` are nonzero. -/
  finite_support : ∀ p : Γ, Set.Finite {π : List Γ | toFun [p] π ≠ 0}
  /-- Pushdown block-shift condition (ii). -/
  pushdown_rule : ∀ π₁ π₂ : List Γ,
    toFun π₁ π₂ =
      match π₁ with
      | [] => 0
      | p :: π' =>
        @dite _ (∃ π, π₂ = π ++ π') (Classical.propDecidable _)
          (fun h ↦ toFun [p] (Classical.choose h)) (fun _ ↦ 0)

/-- Simplification of `PushdownMatrix.toFun` on the empty stack `[]`. -/
@[simp]
theorem PushdownMatrix.toFun_nil {S : Type w} [Semiring S] {n : ℕ} {Γ : Type*}
    (M : PushdownMatrix S n Γ) (π₂ : List Γ) : M.toFun [] π₂ = 0 :=
  M.pushdown_rule [] π₂

/-- Simplification of `PushdownMatrix.toFun` on a matching suffix `(p :: π', π ++ π')`. -/
theorem PushdownMatrix.toFun_cons_append {S : Type w} [Semiring S] {n : ℕ} {Γ : Type*}
    (M : PushdownMatrix S n Γ) (p : Γ) (π π' : List Γ) :
    M.toFun (p :: π') (π ++ π') = M.toFun [p] π := by
  classical
  rw [M.pushdown_rule]
  have hex : ∃ π₀, π ++ π' = π₀ ++ π' := ⟨π, rfl⟩
  dsimp only
  simp only [hex, ↓reduceDIte]
  have huniq : Classical.choose hex = π := List.append_cancel_right (Classical.choose_spec hex).symm
  rw [huniq]

/-- Predicate characterizing restricted one-counter (roc) matrices in `(S^{n × n})^{p^* × p^*}`
(indexing `p^k` by `k : ℕ`, `main.tex:402-418`). -/
def IsRocMatrix {S : Type w} [Semiring S] {n : ℕ}
    (M : ℕ → ℕ → Matrix (Fin n) (Fin n) S) : Prop :=
  ∃ A B C : Matrix (Fin n) (Fin n) S,
    (∀ j, M 0 j = 0) ∧
    (∀ k ≥ 1, M k (k + 1) = A ∧ M k k = C ∧ M k (k - 1) = B ∧
      ∀ j, j ≠ k + 1 → j ≠ k → j ≠ k - 1 → M k j = 0)

/-- A restricted one-counter (roc) matrix `M ∈ (S^{n × n})^{p^* × p^*}` determined by its
push block `A = M_{p, p^2}`, keep block `C = M_{p, p}`, and pop block `B = M_{p, ε}`
(`main.tex:402-422`). -/
@[ext]
structure RocMatrix (S : Type w) [Semiring S] (n : ℕ) where
  /-- Push transition block `A = M_{p, p^2}`. -/
  pushA : Matrix (Fin n) (Fin n) S
  /-- No-change transition block `C = M_{p, p}`. -/
  keepC : Matrix (Fin n) (Fin n) S
  /-- Pop transition block `B = M_{p, ε}`. -/
  popB : Matrix (Fin n) (Fin n) S

section RocMatrixBasic

variable {S : Type w} [Semiring S] {n : ℕ}

/-- Block matrix `M_{p^i, p^j}` of a `RocMatrix`. -/
def RocMatrix.toBlock (M : RocMatrix S n) : ℕ → ℕ → Matrix (Fin n) (Fin n) S
  | 0, _ => 0
  | k + 1, j =>
    if j = k + 2 then M.pushA
    else if j = k + 1 then M.keepC
    else if j = k then M.popB
    else 0

@[simp]
theorem RocMatrix.toBlock_zero_left (M : RocMatrix S n) (j : ℕ) : M.toBlock 0 j = 0 := by rfl

@[simp]
theorem RocMatrix.toBlock_push (M : RocMatrix S n) (k : ℕ) :
    M.toBlock (k + 1) (k + 2) = M.pushA := by
  simp [RocMatrix.toBlock]

@[simp]
theorem RocMatrix.toBlock_keep (M : RocMatrix S n) (k : ℕ) :
    M.toBlock (k + 1) (k + 1) = M.keepC := by
  simp [RocMatrix.toBlock]

@[simp]
theorem RocMatrix.toBlock_pop (M : RocMatrix S n) (k : ℕ) :
    M.toBlock (k + 1) k = M.popB := by
  simp [RocMatrix.toBlock]

/-- `M.toBlock 1 2 = M.pushA` (`M_{p, p^2}`). -/
theorem RocMatrix.toBlock_one_two (M : RocMatrix S n) : M.toBlock 1 2 = M.pushA :=
  M.toBlock_push 0

/-- `M.toBlock 1 1 = M.keepC` (`M_{p, p}`). -/
theorem RocMatrix.toBlock_one_one (M : RocMatrix S n) : M.toBlock 1 1 = M.keepC :=
  M.toBlock_keep 0

/-- `M.toBlock 1 0 = M.popB` (`M_{p, ε}`). -/
theorem RocMatrix.toBlock_one_zero (M : RocMatrix S n) : M.toBlock 1 0 = M.popB :=
  M.toBlock_pop 0

/-- Shift invariance of a roc-matrix: `M_{p^{k+d}, p^{j+d}} = M_{p^k, p^j}` for `k ≥ 1`. -/
theorem RocMatrix.toBlock_shift (M : RocMatrix S n) {k j : ℕ} (hk : 1 ≤ k) (d : ℕ) :
    M.toBlock (k + d) (j + d) = M.toBlock k j := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have h1 : k' + 1 + d = (k' + d) + 1 := by omega
  rw [h1]
  unfold RocMatrix.toBlock
  by_cases h2 : j = k' + 2
  · rw [h2]; simp [show k' + 2 + d = k' + d + 2 by omega]
  · by_cases h3 : j = k' + 1
    · rw [h3]; simp [show k' + 1 + d = k' + d + 1 by omega]
    · by_cases h4 : j = k'
      · rw [h4]; simp
      · have hn1 : j + d ≠ k' + d + 2 := by omega
        have hn2 : j + d ≠ k' + d + 1 := by omega
        simp [h2, h3, h4, hn1, hn2]

/-- A roc-matrix cannot drop the counter by more than `1` in a single step. -/
theorem RocMatrix.toBlock_eq_zero_of_lt (M : RocMatrix S n) {k j : ℕ} (h : j + 1 < k) :
    M.toBlock k j = 0 := by
  cases k with
  | zero => omega
  | succ k' =>
    have hn1 : j ≠ k' + 2 := by omega
    have hn2 : j ≠ k' + 1 := by omega
    have hn3 : j ≠ k' := by omega
    simp [RocMatrix.toBlock, hn1, hn2, hn3]

/-- A roc-matrix cannot increase the counter by more than `1` in a single step. -/
theorem RocMatrix.toBlock_eq_zero_of_gt (M : RocMatrix S n) {k j : ℕ} (h : k + 1 < j) :
    M.toBlock k j = 0 := by
  cases k with
  | zero => rfl
  | succ k' =>
    have hn1 : j ≠ k' + 2 := by omega
    have hn2 : j ≠ k' + 1 := by omega
    have hn3 : j ≠ k' := by omega
    simp [RocMatrix.toBlock, hn1, hn2, hn3]

/-- Every `RocMatrix` satisfies `IsRocMatrix`. -/
theorem RocMatrix.isRocMatrix_toBlock (M : RocMatrix S n) : IsRocMatrix M.toBlock := by
  refine ⟨M.pushA, M.popB, M.keepC, fun _ ↦ rfl, fun k hk ↦ ?_⟩
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  refine ⟨M.toBlock_push k', M.toBlock_keep k', M.toBlock_pop k', fun j h1 h2 h3 ↦ ?_⟩
  have h3' : j ≠ k' := by simpa using h3
  simp [RocMatrix.toBlock, h1, h2, h3']

/-- Every block matrix satisfying `IsRocMatrix` is the `toBlock` of a unique `RocMatrix`. -/
theorem IsRocMatrix.eq_toBlock {M : ℕ → ℕ → Matrix (Fin n) (Fin n) S} (hM : IsRocMatrix M) :
    M = (RocMatrix.mk (M 1 2) (M 1 1) (M 1 0)).toBlock := by
  rcases hM with ⟨A, B, C, h0, hk⟩
  have h1 := hk 1 (le_refl 1)
  funext r j
  cases r with
  | zero => exact h0 j
  | succ r' =>
    have hr := hk (r' + 1) (Nat.succ_le_succ (Nat.zero_le r'))
    have hr_pop : M (r' + 1) r' = B := by simpa using hr.2.2.1
    have h1_pop : M 1 0 = B := by simpa using h1.2.2.1
    unfold RocMatrix.toBlock
    by_cases hj1 : j = r' + 2
    · rw [hj1]; simp [hr.1, h1.1]
    · by_cases hj2 : j = r' + 1
      · rw [hj2]; simp [hr.2.1, h1.2.1]
      · by_cases hj3 : j = r'
        · rw [hj3]; simp [hr_pop, h1_pop]
        · have hj3' : j ≠ r' + 1 - 1 := by omega
          simp [hj1, hj2, hj3, hr.2.2.2 j hj1 hj2 hj3']

/-- Every roc-matrix is a pushdown transition matrix with pushdown alphabet `Unit`
(`main.tex:680`). -/
def RocMatrix.toPushdownMatrix (M : RocMatrix S n) : PushdownMatrix S n Unit where
  toFun π₁ π₂ := M.toBlock π₁.length π₂.length
  finite_support _ := by
    refine Set.Finite.subset
      (show Set.Finite {π : List Unit | π = [] ∨ π = [()] ∨ π = [(), ()]} by
        exact (Set.finite_singleton []).union
          ((Set.finite_singleton [()]).union (Set.finite_singleton [(), ()]))) ?_
    intro π hπ
    simp only [Set.mem_ofPred_eq, List.length_singleton] at hπ ⊢
    by_cases hlen : π.length ≤ 2
    · match π with
      | [] => left; rfl
      | [()] => right; left; rfl
      | [(), ()] => right; right; rfl
      | _ :: _ :: _ :: _ => simp at hlen
    · exfalso
      exact hπ (M.toBlock_eq_zero_of_gt (by omega))
  pushdown_rule π₁ π₂ := by
    classical
    cases π₁ with
    | nil => rfl
    | cons _ π' =>
      dsimp only
      by_cases h : ∃ π : List Unit, π₂ = π ++ π'
      · simp only [h, ↓reduceDIte]
        have hlen : π₂.length = (Classical.choose h).length + π'.length := by
          have := congrArg List.length (Classical.choose_spec h)
          rwa [List.length_append] at this
        rw [List.length_cons, hlen, List.length_singleton]
        have hsh := M.toBlock_shift (k := 1) (j := (Classical.choose h).length)
          (le_refl 1) π'.length
        simpa [Nat.add_comm] using hsh
      · simp only [h, ↓reduceDIte]
        have hlt : π₂.length < π'.length := by
          by_contra hge
          apply h
          refine ⟨List.replicate (π₂.length - π'.length) (), ?_⟩
          apply List.ext_getElem
          · simp; omega
          · intro _ _ _; rfl
        exact M.toBlock_eq_zero_of_lt (by rw [List.length_cons]; omega)

/-- Entry formula for `RocMatrix.toPushdownMatrix`. -/
theorem RocMatrix.toPushdownMatrix_toFun (M : RocMatrix S n) (π₁ π₂ : List Unit) :
    M.toPushdownMatrix.toFun π₁ π₂ = M.toBlock π₁.length π₂.length := by rfl

end RocMatrixBasic

/-! ### Valid paths and Theorem 2.1 / Corollary 2.2 -/

section Section2Star

variable {S : Type w} [Semiring S] [CompleteSemiring.{u} S] {n : ℕ}

/-- `(M^*)_{ε, ε} = 1` for every roc-matrix `M`. -/
theorem rocMatrix_star_zero_zero (M : RocMatrix S n) :
    infMatStar.{u} M.toBlock 0 0 = 1 := by
  rw [infMatStar_eq_one_add_plus]
  have hone : infMatOne (A := Matrix (Fin n) (Fin n) S) (0 : ℕ) 0 = 1 := by
    simp [infMatOne]
  have hplus : infMatPlus.{u} M.toBlock 0 0 = 0 := by
    unfold infMatPlus
    calc
      csum.{u} (fun m : ℕ ↦ infMatPow.{u} M.toBlock (m + 1) 0 0) =
          csum.{u} (fun _ : ℕ ↦ (0 : Matrix (Fin n) (Fin n) S)) := by
        refine csum_congr (fun m ↦ ?_)
        rw [infMatPow_succ]
        calc
          csum.{u} (fun t : ℕ ↦ M.toBlock 0 t * infMatPow.{u} M.toBlock m t 0) =
              csum.{u} (fun _ : ℕ ↦ (0 : Matrix (Fin n) (Fin n) S)) :=
            csum_congr (fun t ↦ by simp)
          _ = 0 := csum_zero
      _ = 0 := csum_zero
  rw [hone, hplus, add_zero]

/-- `(M^*)_{p^{i+1}, ε} = (M^+)_{p^{i+1}, ε}` for all `i ≥ 0`. -/
theorem rocMatrix_star_succ_eq_plus (M : RocMatrix S n) (i : ℕ) :
    infMatStar.{u} M.toBlock (i + 1) 0 = infMatPlus.{u} M.toBlock (i + 1) 0 := by
  rw [infMatStar_eq_one_add_plus]
  have hzero : infMatOne (A := Matrix (Fin n) (Fin n) S) (i + 1) 0 = 0 := by
    simp [infMatOne]
  rw [hzero, zero_add]

/-- A finite path `p : Fin m → ℕ` from `r` to `s` is valid for a roc-matrix if every intermediate
vertex is `≥ 1` and each step drops the counter by at most `1`. -/
def ValidFinPath (r s : ℕ) {m : ℕ} (p : Fin m → ℕ) : Prop :=
  (∀ t : Fin m, 1 ≤ p t) ∧
  (∀ k : Fin (m + 1), pathVertex r s p k.1 ≤ pathVertex r s p (k.1 + 1) + 1)

/-- Constructor for `ValidFinPath`. -/
theorem ValidFinPath.intro {r s m : ℕ} {p : Fin m → ℕ}
    (hpos : ∀ t : Fin m, 1 ≤ p t)
    (hstep : ∀ k : Fin (m + 1), pathVertex r s p k.1 ≤ pathVertex r s p (k.1 + 1) + 1) :
    ValidFinPath r s p :=
  ⟨hpos, hstep⟩

/-- Every intermediate vertex of a `ValidFinPath` is at least `1`. -/
theorem ValidFinPath.pos {r s m : ℕ} {p : Fin m → ℕ} (hv : ValidFinPath r s p) (t : Fin m) :
    1 ≤ p t :=
  hv.1 t

/-- Every step of a `ValidFinPath` drops the counter by at most `1`. -/
theorem ValidFinPath.step {r s m : ℕ} {p : Fin m → ℕ} (hv : ValidFinPath r s p) (k : Fin (m + 1)) :
    pathVertex r s p k.1 ≤ pathVertex r s p (k.1 + 1) + 1 :=
  hv.2 k

omit [CompleteSemiring.{u} S] in
/-- Invalid finite paths from `r ≥ 1` to `s` have zero `pathWeight`. -/
theorem pathWeight_eq_zero_of_not_valid (M : RocMatrix S n) {r s m : ℕ} {p : Fin m → ℕ}
    (hv : ¬ ValidFinPath r s p) :
    pathWeight M.toBlock r s p = 0 := by
  rw [pathWeight_eq_listProdRange]
  apply listProdRange_eq_zero_of_exists
  unfold ValidFinPath at hv
  push Not at hv
  by_cases h1 : ∀ t : Fin m, 1 ≤ p t
  · obtain ⟨k, hk⟩ := hv h1
    exact ⟨k.1, Nat.zero_le _, k.2, M.toBlock_eq_zero_of_lt hk⟩
  · push Not at h1
    obtain ⟨t, ht⟩ := h1
    have ht0 : p t = 0 := by omega
    refine ⟨t.1 + 1, Nat.zero_le _, by omega, ?_⟩
    rw [pathVertex_mid r s p t.2, ht0, RocMatrix.toBlock_zero_left]

/-- Discrete intermediate value theorem for `ValidFinPath`: any valid path from `i + 1` to `0`
(with `i ≥ 1`) visits `i`. -/
private theorem exists_visit_of_validFinPath {i m : ℕ} (hi : 1 ≤ i) {p : Fin m → ℕ}
    (hv : ValidFinPath (i + 1) 0 p) : ∃ k : ℕ, ∃ hk : k < m, p ⟨k, hk⟩ = i := by
  by_contra hno
  push Not at hno
  have hge : ∀ k : ℕ, k ≤ m → i + 1 ≤ pathVertex (i + 1) 0 p k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hstep := hv.2 ⟨k, by omega⟩
      dsimp only at hstep
      have hmid := pathVertex_mid (i + 1) 0 p (show k < m by omega)
      have hne_i : p ⟨k, by omega⟩ ≠ i := hno k (by omega)
      rw [hmid] at hstep ⊢
      omega
  have hlast := hv.2 ⟨m, Nat.lt_succ_self m⟩
  dsimp only at hlast
  have hprev := hge m (le_refl m)
  rw [pathVertex_end] at hlast
  omega

/-- Gluing a shifted path from `1` to `0` with a path from `i` to `0`. -/
private def glueFin (i m₁ m₂ : ℕ) (p₁ : Fin m₁ → ℕ) (p₂ : Fin m₂ → ℕ) : Fin (m₁ + 1 + m₂) → ℕ :=
  fun t ↦
    if h1 : t.1 < m₁ then p₁ ⟨t.1, h1⟩ + i
    else if h2 : t.1 = m₁ then i
    else p₂ ⟨t.1 - (m₁ + 1), by omega⟩

private theorem pathVertex_glueFin (i m₁ m₂ : ℕ) (p₁ : Fin m₁ → ℕ) (p₂ : Fin m₂ → ℕ)
    (k : ℕ) (hk : k ≤ m₁ + 1 + m₂ + 1) :
    pathVertex (i + 1) 0 (glueFin i m₁ m₂ p₁ p₂) k =
      if k ≤ m₁ then pathVertex 1 0 p₁ k + i
      else pathVertex i 0 p₂ (k - (m₁ + 1)) := by
  cases k with
  | zero => simp [pathVertex, Nat.add_comm]
  | succ k' =>
    by_cases h1 : k' < m₁
    · have hle : k' + 1 ≤ m₁ := by omega
      rw [pathVertex_mid _ _ _ (by omega), pathVertex_mid _ _ _ h1]
      simp [glueFin, h1, hle]
    · by_cases h2 : k' = m₁
      · subst h2
        have hnle : ¬ (k' + 1 ≤ k') := by omega
        rw [pathVertex_mid _ _ _ (by omega)]
        simp [glueFin, hnle, pathVertex]
      · have hnle : ¬ (k' + 1 ≤ m₁) := by omega
        by_cases h3 : k' < m₁ + 1 + m₂
        · rw [pathVertex_mid _ _ _ h3]
          have hsub : k' + 1 - (m₁ + 1) = (k' - (m₁ + 1)) + 1 := by omega
          simp only [hnle, ↓reduceIte]
          rw [hsub, pathVertex_mid _ _ _ (by omega)]
          simp [glueFin, h1, h2]
        · have heq : k' = m₁ + 1 + m₂ := by omega
          subst heq
          have hsub : m₁ + 1 + m₂ + 1 - (m₁ + 1) = m₂ + 1 := by omega
          simp only [hnle, ↓reduceIte]
          rw [pathVertex_end, hsub, pathVertex_end]

/-- First index where a path `p` hits `i`. -/
private noncomputable def firstVisit (i : ℕ) {m : ℕ} (p : Fin m → ℕ)
    (hex : ∃ k : ℕ, ∃ hk : k < m, p ⟨k, hk⟩ = i) : ℕ := by
  classical
  exact Nat.find hex

private theorem firstVisit_spec (i : ℕ) {m : ℕ} (p : Fin m → ℕ)
    (hex : ∃ k : ℕ, ∃ hk : k < m, p ⟨k, hk⟩ = i) :
    ∃ hk : firstVisit i p hex < m, p ⟨firstVisit i p hex, hk⟩ = i := by
  classical
  unfold firstVisit
  exact Nat.find_spec hex

private theorem firstVisit_min (i : ℕ) {m : ℕ} (p : Fin m → ℕ)
    (hex : ∃ k : ℕ, ∃ hk : k < m, p ⟨k, hk⟩ = i) {k : ℕ} (hk : k < firstVisit i p hex)
    (hkm : k < m) : p ⟨k, hkm⟩ ≠ i := by
  classical
  unfold firstVisit at hk
  intro heq
  exact Nat.find_min hex hk ⟨hkm, heq⟩

private theorem firstVisit_ge_succ {i m : ℕ} {p : Fin m → ℕ}
    (hv : ValidFinPath (i + 1) 0 p)
    (hex : ∃ k : ℕ, ∃ hk : k < m, p ⟨k, hk⟩ = i) :
    ∀ k (hk : k < firstVisit i p hex), i + 1 ≤ p ⟨k, lt_trans hk (firstVisit_spec i p hex).1⟩ := by
  have hm₁_lt : firstVisit i p hex < m := (firstVisit_spec i p hex).1
  intro k hk
  induction k with
  | zero =>
    have hstep := hv.2 ⟨0, Nat.zero_lt_succ m⟩
    dsimp only at hstep
    rw [pathVertex_zero, pathVertex_mid _ _ _ (lt_trans hk hm₁_lt)] at hstep
    have hne := firstVisit_min i p hex hk (lt_trans hk hm₁_lt)
    omega
  | succ k ih =>
    have hprev := ih (by omega)
    have hstep := hv.2 ⟨k + 1, by omega⟩
    dsimp only at hstep
    rw [pathVertex_mid _ _ _ (by omega), pathVertex_mid _ _ _ (lt_trans hk hm₁_lt)] at hstep
    have hne := firstVisit_min i p hex hk (lt_trans hk hm₁_lt)
    omega

private theorem firstVisit_glueFin {i m₁ m₂ : ℕ} {p₁ : Fin m₁ → ℕ} {p₂ : Fin m₂ → ℕ}
    (hv₁ : ValidFinPath 1 0 p₁)
    (hex : ∃ k : ℕ, ∃ hk : k < m₁ + 1 + m₂, glueFin i m₁ m₂ p₁ p₂ ⟨k, hk⟩ = i) :
    firstVisit i (glueFin i m₁ m₂ p₁ p₂) hex = m₁ := by
  classical
  unfold firstVisit
  rw [Nat.find_eq_iff]
  refine ⟨⟨by omega, by simp [glueFin]⟩, fun k hk ↦ ?_⟩
  rintro ⟨_, heq⟩
  simp only [glueFin, hk, ↓reduceDIte] at heq
  have hp1 := hv₁.1 ⟨k, hk⟩
  omega

/-- Extensionality for dependent pairs `Σ m : ℕ, Fin m → α`. -/
theorem sigma_fin_ext {α : Type*} {m₁ m₂ : ℕ} {f₁ : Fin m₁ → α} {f₂ : Fin m₂ → α}
    (hm : m₁ = m₂) (hf : ∀ k (hk₁ : k < m₁) (hk₂ : k < m₂), f₁ ⟨k, hk₁⟩ = f₂ ⟨k, hk₂⟩) :
    (⟨m₁, f₁⟩ : Σ m : ℕ, Fin m → α) = ⟨m₂, f₂⟩ := by
  subst hm
  exact congrArg (Sigma.mk m₁) (funext (fun k ↦ hf k.1 k.2 k.2))

private theorem glueFin_valid {i m₁ m₂ : ℕ} (hi : 1 ≤ i) {p₁ : Fin m₁ → ℕ} {p₂ : Fin m₂ → ℕ}
    (hv₁ : ValidFinPath 1 0 p₁) (hv₂ : ValidFinPath i 0 p₂) :
    ValidFinPath (i + 1) 0 (glueFin i m₁ m₂ p₁ p₂) := by
  constructor
  · intro t
    dsimp only [glueFin]
    by_cases h1 : t.1 < m₁
    · simp only [h1, ↓reduceDIte]; have := hv₁.1 ⟨t.1, h1⟩; omega
    · by_cases h2 : t.1 = m₁
      · simp only [h2, lt_self_iff_false, ↓reduceDIte]; exact hi
      · simp only [h1, h2, ↓reduceDIte]; exact hv₂.1 ⟨t.1 - (m₁ + 1), by omega⟩
  · intro k
    rw [pathVertex_glueFin i m₁ m₂ p₁ p₂ k.1 (by omega),
      pathVertex_glueFin i m₁ m₂ p₁ p₂ (k.1 + 1) (by omega)]
    by_cases h1 : k.1 < m₁
    · have hle1 : k.1 ≤ m₁ := le_of_lt h1
      have hle2 : k.1 + 1 ≤ m₁ := h1
      simp only [hle1, hle2, ↓reduceIte]
      have hs := hv₁.2 ⟨k.1, by omega⟩
      dsimp only at hs
      omega
    · by_cases h2 : k.1 = m₁
      · have hnle : ¬ (k.1 + 1 ≤ m₁) := by omega
        have hle1 : k.1 ≤ m₁ := le_of_eq h2
        simp only [hle1, hnle, ↓reduceIte]
        have hsub : k.1 + 1 - (m₁ + 1) = 0 := by omega
        rw [hsub, pathVertex_zero, h2]
        have hs := hv₁.2 ⟨m₁, Nat.lt_succ_self m₁⟩
        dsimp only at hs
        rw [pathVertex_end] at hs
        omega
      · have hnle1 : ¬ (k.1 ≤ m₁) := by omega
        have hnle2 : ¬ (k.1 + 1 ≤ m₁) := by omega
        simp only [hnle1, hnle2, ↓reduceIte]
        have hsub : k.1 + 1 - (m₁ + 1) = (k.1 - (m₁ + 1)) + 1 := by omega
        rw [hsub]
        exact hv₂.2 ⟨k.1 - (m₁ + 1), by omega⟩

/-- **Theorem 2.1** (`\label{thm:2.1}`, `main.tex:425-431`): for a complete starsemiring `S` and
a roc-matrix `M`, `(M^*)_{p^{i+1}, ε} = (M^*)_{p, ε} (M^*)_{p^i, ε}` for all `i ≥ 0`. -/
theorem thm_2_1 (M : RocMatrix S n) (i : ℕ) :
    infMatStar.{u} M.toBlock (i + 1) 0 =
      infMatStar.{u} M.toBlock 1 0 * infMatStar.{u} M.toBlock i 0 := by
  classical
  cases i with
  | zero =>
    rw [rocMatrix_star_zero_zero, mul_one]
  | succ i' =>
    set i := i' + 1
    have hi : 1 ≤ i := Nat.succ_le_succ (Nat.zero_le i')
    rw [rocMatrix_star_succ_eq_plus M i, rocMatrix_star_succ_eq_plus M 0,
      rocMatrix_star_succ_eq_plus M i']
    unfold infMatPlus
    simp_rw [infMatPow_succ_eq_csum_pathWeight]
    rw [csum_sigma (fun x : Σ m : ℕ, Fin m → ℕ ↦ pathWeight M.toBlock (i + 1) 0 x.2),
      csum_sigma (fun x : Σ m : ℕ, Fin m → ℕ ↦ pathWeight M.toBlock 1 0 x.2),
      csum_sigma (fun x : Σ m : ℕ, Fin m → ℕ ↦ pathWeight M.toBlock i 0 x.2)]
    rw [← csum_subtype_eq_of_support (fun x : Σ m : ℕ, Fin m → ℕ ↦ ValidFinPath (i + 1) 0 x.2)
        _ (fun x hx ↦ pathWeight_eq_zero_of_not_valid M hx),
      ← csum_subtype_eq_of_support (fun x : Σ m : ℕ, Fin m → ℕ ↦ ValidFinPath 1 0 x.2)
        _ (fun x hx ↦ pathWeight_eq_zero_of_not_valid M hx),
      ← csum_subtype_eq_of_support (fun x : Σ m : ℕ, Fin m → ℕ ↦ ValidFinPath i 0 x.2)
        _ (fun x hx ↦ pathWeight_eq_zero_of_not_valid M hx)]
    rw [csum_mul_csum, ← csum_prod (fun p :
        {x : Σ m : ℕ, Fin m → ℕ // ValidFinPath 1 0 x.2} ×
        {y : Σ m : ℕ, Fin m → ℕ // ValidFinPath i 0 y.2} ↦
      pathWeight M.toBlock 1 0 p.1.1.2 * pathWeight M.toBlock i 0 p.2.1.2)]
    let e : ({x : Σ m : ℕ, Fin m → ℕ // ValidFinPath 1 0 x.2} ×
             {y : Σ m : ℕ, Fin m → ℕ // ValidFinPath i 0 y.2}) ≃
            {z : Σ m : ℕ, Fin m → ℕ // ValidFinPath (i + 1) 0 z.2} :=
      { toFun := fun ⟨⟨⟨m₁, p₁⟩, hv₁⟩, ⟨⟨m₂, p₂⟩, hv₂⟩⟩ ↦
          ⟨⟨m₁ + 1 + m₂, glueFin i m₁ m₂ p₁ p₂⟩, glueFin_valid hi hv₁ hv₂⟩
        invFun := fun ⟨⟨m, p⟩, hv⟩ ↦
          let hex := exists_visit_of_validFinPath hi (p := p) hv
          let m₁ := firstVisit i p hex
          have hm₁_lt : m₁ < m := (firstVisit_spec i p hex).1
          have hm₁_eq : p ⟨m₁, hm₁_lt⟩ = i := (firstVisit_spec i p hex).2
          have hm₁_min : ∀ k (hk : k < m₁), i + 1 ≤ p ⟨k, lt_trans hk hm₁_lt⟩ :=
            firstVisit_ge_succ (p := p) hv hex
          ⟨⟨⟨m₁, fun t ↦ p ⟨t.1, lt_trans t.2 hm₁_lt⟩ - i⟩,
            by
              dsimp only at hv ⊢
              constructor
              · intro t; dsimp only; have := hm₁_min t.1 t.2; omega
              · intro k
                have hstep := hv.2 ⟨k.1, by omega⟩
                dsimp only at hstep
                have hsrc : pathVertex 1 0 (fun t : Fin m₁ ↦ p ⟨t.1, lt_trans t.2 hm₁_lt⟩ - i) k.1 +
                    i = pathVertex (i + 1) 0 p k.1 := by
                  cases hk0 : k.1 with
                  | zero => simp [pathVertex, Nat.add_comm]
                  | succ k' =>
                    have hk' : k' < m₁ := by omega
                    rw [pathVertex_mid _ _ _ hk', pathVertex_mid _ _ _ (lt_trans hk' hm₁_lt)]
                    dsimp only
                    have hge := hm₁_min k' hk'
                    omega
                have hdst : pathVertex 1 0 (fun t : Fin m₁ ↦ p ⟨t.1, lt_trans t.2 hm₁_lt⟩ - i)
                    (k.1 + 1) + i = pathVertex (i + 1) 0 p (k.1 + 1) := by
                  by_cases hk : k.1 < m₁
                  · rw [pathVertex_mid _ _ _ hk, pathVertex_mid _ _ _ (lt_trans hk hm₁_lt)]
                    dsimp only
                    have hge := hm₁_min k.1 hk
                    omega
                  · have hkeq : k.1 = m₁ := by omega
                    rw [hkeq, pathVertex_end, pathVertex_mid _ _ _ hm₁_lt, hm₁_eq, zero_add]
                omega⟩,
           ⟨⟨m - (m₁ + 1), fun t ↦ p ⟨m₁ + 1 + t.1, by omega⟩⟩,
            by
              dsimp only at hv ⊢
              constructor
              · intro t; exact hv.1 ⟨m₁ + 1 + t.1, by omega⟩
              · intro k
                have hstep := hv.2 ⟨m₁ + 1 + k.1, by omega⟩
                dsimp only at hstep
                have hv_eq : ∀ j : ℕ, j ≤ m - (m₁ + 1) + 1 →
                    pathVertex i 0 (fun t : Fin (m - (m₁ + 1)) ↦ p ⟨m₁ + 1 + t.1, by omega⟩) j =
                      pathVertex (i + 1) 0 p (m₁ + 1 + j) := by
                  intro j hj
                  cases j with
                  | zero => rw [pathVertex_zero, Nat.add_zero, pathVertex_mid _ _ _ hm₁_lt, hm₁_eq]
                  | succ j' =>
                    by_cases hlt : j' < m - (m₁ + 1)
                    · rw [pathVertex_mid _ _ _ hlt,
                        show m₁ + 1 + (j' + 1) = (m₁ + 1 + j') + 1 by omega,
                        pathVertex_mid _ _ _ (by omega)]
                    · have hj' : j' = m - (m₁ + 1) := by omega
                      rw [hj', pathVertex_end,
                        show m₁ + 1 + (m - (m₁ + 1) + 1) = m + 1 by omega, pathVertex_end]
                rw [hv_eq k.1 (by omega), hv_eq (k.1 + 1) (by omega),
                  show m₁ + 1 + (k.1 + 1) = (m₁ + 1 + k.1) + 1 by omega]
                exact hstep⟩⟩
        left_inv := by
          rintro ⟨⟨⟨m₁, p₁⟩, hv₁⟩, ⟨⟨m₂, p₂⟩, hv₂⟩⟩
          dsimp only at hv₁ hv₂ ⊢
          set hex := exists_visit_of_validFinPath hi (p := glueFin i m₁ m₂ p₁ p₂)
            (glueFin_valid hi hv₁ hv₂)
          have hfind : firstVisit i (glueFin i m₁ m₂ p₁ p₂) hex = m₁ :=
            firstVisit_glueFin (i := i) (p₂ := p₂) hv₁ hex
          apply Prod.ext
          · apply Subtype.ext
            refine sigma_fin_ext hfind (fun k hk₁ hk₂ ↦ ?_)
            simp only [glueFin, hk₂, ↓reduceDIte, Nat.add_sub_cancel]
          · apply Subtype.ext
            have hm₂ : m₁ + 1 + m₂ - (firstVisit i (glueFin i m₁ m₂ p₁ p₂) hex + 1) = m₂ := by
              rw [hfind]; omega
            refine sigma_fin_ext hm₂ (fun k hk₁ hk₂ ↦ ?_)
            have hn1 : ¬ (firstVisit i (glueFin i m₁ m₂ p₁ p₂) hex + 1 + k < m₁) := by
              rw [hfind]; omega
            have hn2 : firstVisit i (glueFin i m₁ m₂ p₁ p₂) hex + 1 + k ≠ m₁ := by
              rw [hfind]; omega
            simp only [glueFin, hn1, hn2, ↓reduceDIte]
            exact congrArg p₂ (Fin.ext (by dsimp only; omega))
        right_inv := by
          rintro ⟨⟨m, p⟩, hv⟩
          dsimp only at hv ⊢
          set hex := exists_visit_of_validFinPath hi (p := p) hv
          have hm₁_lt : firstVisit i p hex < m := (firstVisit_spec i p hex).1
          have hm₁_eq : p ⟨firstVisit i p hex, hm₁_lt⟩ = i := (firstVisit_spec i p hex).2
          have htot : firstVisit i p hex + 1 + (m - (firstVisit i p hex + 1)) = m := by omega
          apply Subtype.ext
          refine sigma_fin_ext htot (fun k hk₁ hk₂ ↦ ?_)
          dsimp only [glueFin]
          by_cases h1 : k < firstVisit i p hex
          · simp only [h1, ↓reduceDIte]
            have hge := firstVisit_ge_succ (p := p) hv hex k h1
            have : p ⟨k, lt_trans h1 hm₁_lt⟩ - i + i = p ⟨k, lt_trans h1 hm₁_lt⟩ := by omega
            exact this
          · by_cases h2 : k = firstVisit i p hex
            · simp only [h2, lt_self_iff_false, ↓reduceDIte]
              exact hm₁_eq.symm
            · simp only [h1, h2, ↓reduceDIte]
              exact congrArg p (Fin.ext (by dsimp only; omega)) }
    rw [← csum_equiv e]
    refine csum_congr (fun ⟨⟨⟨m₁, p₁⟩, hv₁⟩, ⟨⟨m₂, p₂⟩, hv₂⟩⟩ ↦ ?_)
    dsimp only [e, Equiv.coe_fn_mk]
    have hsplit := pathWeight_split M.toBlock (i + 1) i 0
      (m₁ := m₁) (m₂ := m₂) (glueFin i m₁ m₂ p₁ p₂) (by simp [glueFin])
    rw [hsplit]
    congr 1
    · refine (pathWeight_congr (M₁ := M.toBlock) (M₂ := M.toBlock) ?_).symm
      intro k
      have hsrc : pathVertex (i + 1) i (fun t : Fin m₁ ↦ glueFin i m₁ m₂ p₁ p₂ ⟨t.1, by omega⟩)
          k.1 = pathVertex 1 0 p₁ k.1 + i := by
        cases hk0 : k.1 with
        | zero => simp [pathVertex, Nat.add_comm]
        | succ k' =>
          have hk' : k' < m₁ := by omega
          rw [pathVertex_mid _ _ _ hk', pathVertex_mid _ _ _ hk']
          simp [glueFin, hk']
      have hdst : pathVertex (i + 1) i (fun t : Fin m₁ ↦ glueFin i m₁ m₂ p₁ p₂ ⟨t.1, by omega⟩)
          (k.1 + 1) = pathVertex 1 0 p₁ (k.1 + 1) + i := by
        by_cases hk : k.1 < m₁
        · rw [pathVertex_mid _ _ _ hk, pathVertex_mid _ _ _ hk]
          simp [glueFin, hk]
        · have hkeq : k.1 = m₁ := by omega
          rw [hkeq, pathVertex_end, pathVertex_end, zero_add]
      have hge1 : 1 ≤ pathVertex 1 0 p₁ k.1 := by
        cases hk0 : k.1 with
        | zero => simp
        | succ k' =>
          have hk' : k' < m₁ := by omega
          rw [pathVertex_mid _ _ _ hk']
          exact hv₁.1 ⟨k', hk'⟩
      rw [hsrc, hdst]
      exact (M.toBlock_shift hge1 i).symm
    · congr 1
      funext t
      have hn1 : ¬ (m₁ + 1 + t.1 < m₁) := by omega
      have hn2 : m₁ + 1 + t.1 ≠ m₁ := by omega
      simp only [glueFin, hn1, hn2, ↓reduceDIte]
      exact congrArg p₂ (Fin.ext (by dsimp; omega))

/-- **Corollary 2.2** (`\label{cor:2.2}`, `main.tex:467-470`): for all `i ≥ 0`,
`(M^*)_{p^i, ε} = ((M^*)_{p, ε})^i`. -/
theorem cor_2_2 (M : RocMatrix S n) (i : ℕ) :
    infMatStar.{u} M.toBlock i 0 = (infMatStar.{u} M.toBlock 1 0) ^ i := by
  induction i with
  | zero =>
    rw [pow_zero, rocMatrix_star_zero_zero]
  | succ i ih =>
    rw [thm_2_1, ih, pow_succ']

end Section2Star

end Papers.arxiv_1701_08703
