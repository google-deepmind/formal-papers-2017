module

public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_1704_08136.BipartiteMatchingTM

/-!
# Encodings and Sudoku Completion Subroutines

Formalization of injective polynomial-size encodings of partial and completed Sudoku rectangles
and executable Stage 1 bipartite matching and Stage 2 peeling subroutines supporting Section 4
of Mohammad Mahdian and Ebadollah S. Mahmoodian, *Sudoku Rectangle Completion*
(`arXiv:1704.08136v1`).

## Main declarations

- `Papers.arxiv_1704_08136.rectToBools`, `Papers.arxiv_1704_08136.matrixToBools`,
  `Papers.arxiv_1704_08136.boolsToMatrix`, `Papers.arxiv_1704_08136.normalizeCellBools`,
  `Papers.arxiv_1704_08136.encodeSudokuRect`,
  `Papers.arxiv_1704_08136.encodeSudokuCompletion`: injective polynomial-size encodings between
  `k² × k²` (partial) Sudoku matrices and `List (Unit ⊕ Bool)`.
- `Papers.arxiv_1704_08136.encodeSudokuRect_injective`,
  `Papers.arxiv_1704_08136.encodeSudokuCompletion_injective`,
  `Papers.arxiv_1704_08136.length_encodeSudokuRect`: injectivity and `k + k ^ 6` length formula.
- `Papers.arxiv_1704_08136.rectNumRows`, `Papers.arxiv_1704_08136.isAvailBlk`,
  `Papers.arxiv_1704_08136.availBlkRank`, `Papers.arxiv_1704_08136.notInCol`,
  `Papers.arxiv_1704_08136.stage1Adj`, `Papers.arxiv_1704_08136.decideGrid`,
  `Papers.arxiv_1704_08136.decideSudokuRect`: executable Stage 1 bipartite-matching decision
  procedure.
- `Papers.arxiv_1704_08136.copyGrid`, `Papers.arxiv_1704_08136.stage1BlockAssignRows`,
  `Papers.arxiv_1704_08136.stage1AssignGrid`, `Papers.arxiv_1704_08136.stage2Step`,
  `Papers.arxiv_1704_08136.completeRowBlock`, `Papers.arxiv_1704_08136.completeRawGrid`,
  `Papers.arxiv_1704_08136.completeGrid`, `Papers.arxiv_1704_08136.completeSudokuRect`:
  executable Stage 1 + Stage 2 peeling completion solver.

## Source correspondence

Corresponds to Section 4 (Theorem 4) of `main.tex` (`arXiv:1704.08136v1`), providing the
polynomial-size encodings and executable Stage 1/Stage 2 procedures (complexity bounds are proved
in `Papers.arxiv_1704_08136.AlgorithmComplexity`).
-/

@[expose] public section

namespace Papers.arxiv_1704_08136

open Computability

/-! ### Arithmetic and list helpers -/

private lemma mul_add_lt_mul {a b m n : ℕ} (ha : a < m) (hb : b < n) : a * n + b < m * n :=
  calc a * n + b < a * n + n := Nat.add_lt_add_left hb _
    _ = (a + 1) * n := (Nat.add_one_mul a n).symm
    _ ≤ m * n := Nat.mul_le_mul_right n ha

private lemma mul_add_div_eq {n v u : ℕ} (hu : u < n) : (v * n + u) / n = v := by
  rw [Nat.mul_comm, Nat.mul_add_div (Nat.lt_of_le_of_lt (Nat.zero_le _) hu),
    Nat.div_eq_of_lt hu, Nat.add_zero]

private lemma mul_add_mod_eq {n v u : ℕ} (hu : u < n) : (v * n + u) % n = u := by
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hu]

private lemma sq_mul_sq (k : ℕ) : (k * k) * (k * k) = k ^ 4 := by
  simp only [pow_succ, pow_zero, one_mul, mul_assoc]
private lemma sq_mul_sq_mul_sq (k : ℕ) : (k * k) * (k * k) * (k * k) = k ^ 6 := by
  simp only [pow_succ, pow_zero, one_mul, mul_assoc]
private lemma pow4_mul_sq (k : ℕ) : k ^ 4 * (k * k) = k ^ 6 := by
  simp only [pow_succ, pow_zero, one_mul, mul_assoc]

private lemma getD_map_range {f : ℕ → Bool} {n i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i false = f i := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, Option.getD_some]

private lemma getD_append_left {L₁ L₂ : List Bool} {i : ℕ} (hi : i < L₁.length) :
    (L₁ ++ L₂).getD i false = L₁.getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma getD_append_right {L₁ L₂ : List Bool} {i : ℕ} (hi : L₁.length ≤ i) :
    (L₁ ++ L₂).getD i false = L₂.getD (i - L₁.length) false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

private lemma length_flatMap_range {k m : ℕ} {f : ℕ → List Bool} (hf : ∀ i < k, (f i).length = m) :
    ((List.range k).flatMap f).length = k * m := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_append]
    rw [ih (fun i hi ↦ hf i (Nat.lt_succ_of_lt hi)), hf k (Nat.lt_succ_self k), Nat.add_one_mul]

private lemma getD_flatMap_range {k m b idx : ℕ} {f : ℕ → List Bool}
    (hf : ∀ i < k, (f i).length = m) (hb : b < k) (hidx : idx < m) :
    ((List.range k).flatMap f).getD (b * m + idx) false = (f b).getD idx false := by
  induction k with
  | zero => exact absurd hb (Nat.not_lt_zero _)
  | succ k ih =>
    simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    have hlen : ((List.range k).flatMap f).length = k * m :=
      length_flatMap_range fun i hi ↦ hf i (Nat.lt_succ_of_lt hi)
    by_cases hbk : b < k
    · rw [getD_append_left (hlen.symm ▸ mul_add_lt_mul hbk hidx)]
      exact ih (fun i hi ↦ hf i (Nat.lt_succ_of_lt hi)) hbk
    · obtain rfl : b = k := by omega
      rw [getD_append_right (hlen.symm ▸ Nat.le_add_right _ _), hlen, Nat.add_sub_cancel_left]

private lemma find?_range_eq_some_iff {n s₀ : ℕ} {p : ℕ → Bool} :
    (List.range n).find? p = some s₀ ↔ s₀ < n ∧ p s₀ = true ∧ ∀ s < s₀, p s = false := by
  induction n generalizing s₀ with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.find?_append]
    cases h : (List.range n).find? p with
    | some x =>
      simp only [Option.some_or, Option.some.injEq]
      have hx := ih.mp h
      constructor
      · rintro rfl; exact ⟨Nat.lt_succ_of_lt hx.1, hx.2⟩
      · rintro ⟨_, hps, hmin⟩
        by_contra hne
        cases lt_or_gt_of_ne hne with
        | inl hlt => exact Bool.false_ne_true ((hmin x hlt).symm.trans hx.2.1)
        | inr hgt => exact Bool.false_ne_true ((hx.2.2 s₀ hgt).symm.trans hps)
    | none =>
      have hnone : ∀ s < n, p s = false := fun s hs ↦
        Bool.eq_false_iff.mpr (List.find?_eq_none.mp h s (List.mem_range.mpr hs))
      simp only [Option.none_or, List.find?_cons, List.find?_nil]
      cases hpn : p n
      · simp only [reduceCtorEq, false_iff, not_and, not_forall, Bool.not_eq_false]
        intro hlt hps
        have hlt' : s₀ < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) fun heq ↦ by
          subst heq; rw [hpn] at hps; exact Bool.false_ne_true hps
        exact absurd hps (Bool.eq_false_iff.mp (hnone s₀ hlt'))
      · simp only [Option.some.injEq]
        constructor
        · rintro rfl; exact ⟨Nat.lt_succ_self n, hpn, hnone⟩
        · rintro ⟨hlt, hps, _⟩
          by_contra hne
          have hlt' : s₀ < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) (Ne.symm hne)
          exact Bool.false_ne_true ((hnone s₀ hlt').symm.trans hps)

private lemma list_ext_getD {L₁ L₂ : List Bool} (hl : L₁.length = L₂.length)
    (h : ∀ i < L₁.length, L₁.getD i false = L₂.getD i false) : L₁ = L₂ := by
  refine List.ext_getElem hl fun i hi _ ↦ ?_
  have hg := h i hi
  rwa [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (hl ▸ hi)] at hg

/-! ### Polynomial-size injective encodings -/

/-- Encodes a partial `k² × k²` matrix `R` over `Option (Fin (k ^ 2))` as a Boolean list of length
`k ^ 6`, placing `decide (R i j = some s)` at index `(i * k² + j) * k² + s`. -/
def rectToBools (k : ℕ)
    (R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))) : List Bool :=
  let n := k ^ 2
  (List.range (n * n * n)).map fun idx ↦
    let ij := idx / n; let s := idx % n; let i := ij / n; let j := ij % n
    if hi : i < n then if hj : j < n then if hs : s < n then
      decide (R ⟨i, hi⟩ ⟨j, hj⟩ = some ⟨s, hs⟩) else false else false else false

lemma rectToBools_def (k : ℕ)
    (R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))) :
    rectToBools k R = let n := k ^ 2
      (List.range (n * n * n)).map fun idx ↦
        let ij := idx / n; let s := idx % n; let i := ij / n; let j := ij % n
        if hi : i < n then if hj : j < n then if hs : s < n then
          decide (R ⟨i, hi⟩ ⟨j, hj⟩ = some ⟨s, hs⟩) else false else false else false := rfl

/-- Encodes a total `k² × k²` matrix `M` over `Fin (k ^ 2)` as a Boolean list of length `k ^ 6`,
placing `decide (M i j = s)` at index `(i * k² + j) * k² + s`. -/
def matrixToBools (k : ℕ)
    (M : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Fin (k ^ 2))) : List Bool :=
  let n := k ^ 2
  (List.range (n * n * n)).map fun idx ↦
    let ij := idx / n; let s := idx % n; let i := ij / n; let j := ij % n
    if hi : i < n then if hj : j < n then if hs : s < n then
      decide (M ⟨i, hi⟩ ⟨j, hj⟩ = ⟨s, hs⟩) else false else false else false

lemma matrixToBools_def (k : ℕ)
    (M : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Fin (k ^ 2))) :
    matrixToBools k M = let n := k ^ 2
      (List.range (n * n * n)).map fun idx ↦
        let ij := idx / n; let s := idx % n; let i := ij / n; let j := ij % n
        if hi : i < n then if hj : j < n then if hs : s < n then
          decide (M ⟨i, hi⟩ ⟨j, hj⟩ = ⟨s, hs⟩) else false else false else false := rfl

/-- Decodes a Boolean list `L` back into a `k² × k²` matrix over `Fin (k ^ 2)` by selecting, for
each cell `(i, j)`, the first `s < k²` with `L.getD ((i * k² + j) * k² + s) false = true`
(defaulting to `0` if none is set). -/
def boolsToMatrix (k : ℕ) (L : List Bool) :
    Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Fin (k ^ 2)) :=
  let n := k ^ 2
  Matrix.of fun i j ↦
    ⟨((List.range n).find? fun s ↦ L.getD ((i.1 * n + j.1) * n + s) false).getD 0, by
      cases h : (List.range n).find? fun s ↦ L.getD ((i.1 * n + j.1) * n + s) false with
      | none => exact Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
      | some s => exact List.mem_range.mp (List.mem_of_find?_eq_some h)⟩

@[simp, grind =]
lemma boolsToMatrix_apply (k : ℕ) (L : List Bool) (i j : Fin (k ^ 2)) :
    boolsToMatrix k L i j =
      ⟨((List.range (k ^ 2)).find? fun s ↦ L.getD ((i.1 * k ^ 2 + j.1) * k ^ 2 + s) false).getD
        0, by
        cases h : (List.range (k ^ 2)).find?
            fun s ↦ L.getD ((i.1 * k ^ 2 + j.1) * k ^ 2 + s) false with
        | none => exact Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
        | some s => exact List.mem_range.mp (List.mem_of_find?_eq_some h)⟩ := rfl

/-- If `s₀` is the least symbol index `< k²` marked `true` in cell `(i, j)` of `L`, then
`boolsToMatrix k L i j = s₀`. -/
lemma boolsToMatrix_apply_eq {k : ℕ} {L : List Bool} {i j s₀ : Fin (k ^ 2)}
    (hs₀ : L.getD ((i.1 * k ^ 2 + j.1) * k ^ 2 + s₀.1) false = true)
    (hmin : ∀ s : Fin (k ^ 2), s.1 < s₀.1 →
      L.getD ((i.1 * k ^ 2 + j.1) * k ^ 2 + s.1) false = false) :
    boolsToMatrix k L i j = s₀ := by
  rw [boolsToMatrix_apply]
  have hfind : (List.range (k ^ 2)).find?
      (fun s ↦ L.getD ((i.1 * k ^ 2 + j.1) * k ^ 2 + s) false) = some s₀.1 :=
    find?_range_eq_some_iff.mpr ⟨s₀.isLt, hs₀, fun s hs ↦ hmin ⟨s, hs.trans s₀.isLt⟩ hs⟩
  exact Fin.ext (by simp only [hfind, Option.getD_some])

/-- Canonicalizes each `k²`-bit cell slice of `L : List Bool` so that at most one (and exactly one)
bit is `true` at the position selected by `boolsToMatrix k L`. -/
def normalizeCellBools (k : ℕ) (L : List Bool) : List Bool :=
  let n := k * k
  (List.range (n * n * n)).map fun idx ↦
    let ij := idx / n; let s := idx % n
    (L.getD (ij * n + s) false && !((List.range s).any fun s' ↦ L.getD (ij * n + s') false)) ||
      (decide (s = 0) && !((List.range n).any fun s' ↦ L.getD (ij * n + s') false))

lemma normalizeCellBools_def (k : ℕ) (L : List Bool) :
    normalizeCellBools k L = let n := k * k
      (List.range (n * n * n)).map fun idx ↦
        let ij := idx / n; let s := idx % n
        (L.getD (ij * n + s) false &&
          !((List.range s).any fun s' ↦ L.getD (ij * n + s') false)) ||
        (decide (s = 0) && !((List.range n).any fun s' ↦ L.getD (ij * n + s') false)) := rfl

/-- Polynomial-size encoding of partial `k² × k²` Sudoku matrices `(k, R)` as lists over
`Unit ⊕ Bool` via `encodeProdList unaryUnit id`. -/
def encodeSudokuRect
    (x : Σ k : ℕ, Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))) :
    List (Unit ⊕ Bool) :=
  encodeProdList unaryUnit (id : List Bool → List Bool) (x.1, rectToBools x.1 x.2)

lemma encodeSudokuRect_def
    (x : Σ k : ℕ, Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))) :
    encodeSudokuRect x =
      encodeProdList unaryUnit (id : List Bool → List Bool) (x.1, rectToBools x.1 x.2) := rfl

/-- Polynomial-size encoding of optional `k² × k²` Sudoku completions `(k, o)` as lists over
`Unit ⊕ Bool` via `encodeProdList unaryUnit id`, mapping `none` to `(k, [false])` and `some M`
to `(k, true :: matrixToBools k M)`. -/
def encodeSudokuCompletion
    (x : Σ k : ℕ, Option (Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Fin (k ^ 2)))) :
    List (Unit ⊕ Bool) :=
  encodeProdList unaryUnit (id : List Bool → List Bool)
    (x.1, match x.2 with | none => [false] | some M => true :: matrixToBools x.1 M)

lemma encodeSudokuCompletion_def
    (x : Σ k : ℕ, Option (Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Fin (k ^ 2)))) :
    encodeSudokuCompletion x = encodeProdList unaryUnit (id : List Bool → List Bool)
      (x.1, match x.2 with | none => [false] | some M => true :: matrixToBools x.1 M) := rfl

@[simp]
lemma length_rectToBools (k : ℕ)
    (R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))) :
    (rectToBools k R).length = k ^ 6 := by
  simp only [rectToBools, List.length_map, List.length_range]; rw [← pow_add, ← pow_add]

@[simp]
lemma length_matrixToBools (k : ℕ)
    (M : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Fin (k ^ 2))) :
    (matrixToBools k M).length = k ^ 6 := by
  simp only [matrixToBools, List.length_map, List.length_range]; rw [← pow_add, ← pow_add]

/-- Evaluates `rectToBools k R` at cell `(i, j)` and symbol `s`. -/
lemma getD_rectToBools {k : ℕ}
    (R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))) (i j s : Fin (k ^ 2)) :
    (rectToBools k R).getD ((i.1 * k ^ 2 + j.1) * k ^ 2 + s.1) false =
      decide (R i j = some s) := by
  let n := k ^ 2
  have hlt := mul_add_lt_mul (mul_add_lt_mul i.isLt j.isLt) s.isLt
  dsimp only [rectToBools]
  rw [getD_map_range hlt, mul_add_div_eq s.isLt, mul_add_mod_eq s.isLt,
    mul_add_div_eq j.isLt, mul_add_mod_eq j.isLt]
  simp [i.isLt, j.isLt, s.isLt]

/-- Evaluates `matrixToBools k M` at cell `(i, j)` and symbol `s`. -/
lemma getD_matrixToBools {k : ℕ}
    (M : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Fin (k ^ 2))) (i j s : Fin (k ^ 2)) :
    (matrixToBools k M).getD ((i.1 * k ^ 2 + j.1) * k ^ 2 + s.1) false = decide (M i j = s) := by
  let n := k ^ 2
  have hlt := mul_add_lt_mul (mul_add_lt_mul i.isLt j.isLt) s.isLt
  dsimp only [matrixToBools]
  rw [getD_map_range hlt, mul_add_div_eq s.isLt, mul_add_mod_eq s.isLt,
    mul_add_div_eq j.isLt, mul_add_mod_eq j.isLt]
  simp [i.isLt, j.isLt, s.isLt]

/-- Exact length formula `(encodeSudokuRect ⟨k, R⟩).length = k + k ^ 6`. -/
theorem length_encodeSudokuRect (k : ℕ)
    (R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))) :
    (encodeSudokuRect ⟨k, R⟩).length = k + k ^ 6 := by
  dsimp only [encodeSudokuRect]
  rw [length_encodeProdList, length_unaryUnit, id_eq, length_rectToBools]

private lemma encodeProdList_unaryUnit_id_inj {p₁ p₂ : ℕ × List Bool}
    (h : encodeProdList unaryUnit (id : List Bool → List Bool) p₁ =
      encodeProdList unaryUnit (id : List Bool → List Bool) p₂) : p₁ = p₂ := by
  have hL : ∀ p : ℕ × List Bool,
      ((encodeProdList unaryUnit (id : List Bool → List Bool) p).filterMap Sum.getLeft?).length =
        p.1 := fun p ↦ by
    rw [encodeProdList_apply, List.filterMap_append, List.filterMap_map, List.filterMap_map]
    simp [Function.comp_def, length_unaryUnit]
  have hR : ∀ p : ℕ × List Bool,
      (encodeProdList unaryUnit (id : List Bool → List Bool) p).filterMap Sum.getRight? = p.2 :=
    fun p ↦ by
      rw [encodeProdList_apply, List.filterMap_append, List.filterMap_map, List.filterMap_map]
      simp [Function.comp_def]
  have hf := congrArg (fun L ↦ (L.filterMap Sum.getLeft?).length) h
  have hs := congrArg (fun L ↦ L.filterMap Sum.getRight?) h
  rw [hL, hL] at hf
  rw [hR, hR] at hs
  exact Prod.ext hf hs

/-- `encodeSudokuRect` is injective. -/
theorem encodeSudokuRect_injective : Function.Injective encodeSudokuRect := by
  rintro ⟨k₁, R₁⟩ ⟨k₂, R₂⟩ h
  dsimp only [encodeSudokuRect] at h
  have hp := encodeProdList_unaryUnit_id_inj h
  have hk : k₁ = k₂ := congrArg Prod.fst hp
  subst hk
  have hg : rectToBools k₁ R₁ = rectToBools k₁ R₂ := congrArg Prod.snd hp
  refine Sigma.ext rfl (heq_of_eq (Matrix.ext fun i j ↦ ?_))
  dsimp only
  cases hR₁ : R₁ i j with
  | some s =>
    have hget := congrArg
      (fun L : List Bool ↦ L.getD ((i.1 * k₁ ^ 2 + j.1) * k₁ ^ 2 + s.1) false) hg
    rw [getD_rectToBools, getD_rectToBools, hR₁] at hget
    simp only [decide_true] at hget
    exact (of_decide_eq_true hget.symm).symm
  | none =>
    cases hR₂ : R₂ i j with
    | none => rfl
    | some s =>
      have hget := congrArg
        (fun L : List Bool ↦ L.getD ((i.1 * k₁ ^ 2 + j.1) * k₁ ^ 2 + s.1) false) hg
      rw [getD_rectToBools, getD_rectToBools, hR₁, hR₂] at hget
      simp at hget

/-- `encodeSudokuCompletion` is injective. -/
theorem encodeSudokuCompletion_injective : Function.Injective encodeSudokuCompletion := by
  rintro ⟨k₁, o₁⟩ ⟨k₂, o₂⟩ h
  dsimp only [encodeSudokuCompletion] at h
  have hp := encodeProdList_unaryUnit_id_inj h
  have hk : k₁ = k₂ := congrArg Prod.fst hp
  subst hk
  have hg := congrArg Prod.snd hp
  dsimp only at hg
  refine Sigma.ext rfl (heq_of_eq ?_)
  dsimp only
  rcases o₁ with _ | M₁ <;> rcases o₂ with _ | M₂
  · rfl
  · simp at hg
  · simp at hg
  · dsimp only at hg
    have hm : matrixToBools k₁ M₁ = matrixToBools k₁ M₂ := (List.cons.inj hg).2
    refine congrArg some (Matrix.ext fun i j ↦ ?_)
    have hget := congrArg
      (fun L : List Bool ↦ L.getD ((i.1 * k₁ ^ 2 + j.1) * k₁ ^ 2 + (M₁ i j).1) false) hm
    rw [getD_matrixToBools, getD_matrixToBools] at hget
    simp only [decide_true] at hget
    exact (of_decide_eq_true hget.symm).symm

/-- Encoding the decoded matrix `boolsToMatrix k L` yields the cell-normalized bit list
`normalizeCellBools k L`. -/
lemma matrixToBools_boolsToMatrix_eq_normalizeCellBools (k : ℕ) (L : List Bool) :
    matrixToBools k (boolsToMatrix k L) = normalizeCellBools k L := by
  let n := k ^ 2
  have hn_sq : k * k = n := (sq k).symm
  have hmul3 : n * n * n = k ^ 6 := by simp only [n, ← pow_add]
  refine list_ext_getD (by simp only [length_matrixToBools, normalizeCellBools, List.length_map,
      List.length_range, hn_sq, hmul3]) fun idx hidx ↦ ?_
  rw [length_matrixToBools, ← hmul3] at hidx
  have hn_pos : 0 < n := by
    by_contra hn0; have : n = 0 := by omega
    rw [this, mul_zero] at hidx; exact Nat.not_lt_zero _ hidx
  let ij := idx / n; let s := idx % n; let i := ij / n; let j := ij % n
  have hs_lt : s < n := Nat.mod_lt _ hn_pos
  have hij_lt : ij < n * n := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have hj_lt : j < n := Nat.mod_lt _ hn_pos
  have hi_lt : i < n := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have hij_eq : i * n + j = ij := by rw [mul_comm]; exact Nat.div_add_mod ij n
  dsimp only [matrixToBools, normalizeCellBools]
  rw [getD_map_range hidx, getD_map_range (by simpa only [hn_sq] using hidx)]
  dsimp only [n, ij, s, i, j] at hi_lt hj_lt hs_lt hij_eq ⊢
  simp only [hn_sq, hi_lt, hj_lt, hs_lt, ↓reduceDIte]
  dsimp only [boolsToMatrix, Matrix.of_apply]
  simp only [Fin.ext_iff, hij_eq]
  change decide ((((List.range n).find? fun s' ↦ L.getD (ij * n + s') false).getD 0) = s) =
    ((L.getD (ij * n + s) false && !((List.range s).any fun s' ↦ L.getD (ij * n + s') false)) ||
      (decide (s = 0) && !((List.range n).any fun s' ↦ L.getD (ij * n + s') false)))
  cases hfind : (List.range n).find? fun s' ↦ L.getD (ij * n + s') false with
  | none =>
    have hnone : ∀ s' < n, L.getD (ij * n + s') false = false := fun s' hs' ↦
      Bool.eq_false_iff.mpr (List.find?_eq_none.mp hfind s' (List.mem_range.mpr hs'))
    have h1 : (List.range n).any (fun s' ↦ L.getD (ij * n + s') false) = false :=
      Bool.eq_false_iff.mpr fun h ↦ by
        obtain ⟨s', hs', htrue⟩ := List.any_eq_true.mp h
        rw [hnone s' (List.mem_range.mp hs')] at htrue; exact Bool.false_ne_true htrue
    rw [Option.getD_none, hnone s hs_lt, Bool.false_and, Bool.false_or, h1, Bool.not_false,
      Bool.and_true, decide_eq_decide, eq_comm]
  | some s₀ =>
    obtain ⟨hs₀_lt, hs₀_true, hs₀_min⟩ := find?_range_eq_some_iff.mp hfind
    have h1 : (List.range n).any (fun s' ↦ L.getD (ij * n + s') false) = true :=
      List.any_eq_true.mpr ⟨s₀, List.mem_range.mpr hs₀_lt, hs₀_true⟩
    rw [Option.getD_some, h1, Bool.not_true, Bool.and_false, Bool.or_false]
    by_cases heq : s₀ = s
    · subst heq
      have h2 : (List.range s).any (fun s' ↦ L.getD (ij * n + s') false) = false :=
        Bool.eq_false_iff.mpr fun h ↦ by
          obtain ⟨s', hs', htrue⟩ := List.any_eq_true.mp h
          rw [hs₀_min s' (List.mem_range.mp hs')] at htrue; exact Bool.false_ne_true htrue
      rw [decide_eq_true rfl, hs₀_true, h2]; rfl
    · rw [decide_eq_false heq]; symm; rw [Bool.and_eq_false_iff, Bool.not_eq_false']
      cases lt_or_gt_of_ne heq with
      | inl hlt => exact Or.inr (List.any_eq_true.mpr ⟨s₀, List.mem_range.mpr hlt, hs₀_true⟩)
      | inr hgt => exact Or.inl (hs₀_min s hgt)

/-! ### Polynomial-time Sudoku decision and completion algorithm -/

/-- Recovers the number `m` of filled rows from the flattened `k⁶`-bit encoding `grid` by
counting rows `i < k²` whose column-`0` cell contains some symbol `s < k²`. -/
def rectNumRows (k : ℕ) (grid : List Bool) : ℕ :=
  let n := k * k
  ((List.range n).filter fun i ↦
    (List.range n).any fun s ↦ grid.getD ((i * n + 0) * n + s) false).length

lemma rectNumRows_def (k : ℕ) (grid : List Bool) :
    rectNumRows k grid = let n := k * k
      ((List.range n).filter fun i ↦
        (List.range n).any fun s ↦ grid.getD ((i * n + 0) * n + s) false).length := rfl

/-- Decides whether symbol `s` is absent from the `r` partially filled rows of block `(l, b)` in
`grid`. -/
def isAvailBlk (k : ℕ) (grid : List Bool) (l r b s : ℕ) : Bool :=
  let n := k * k
  !((List.range r).any fun rOff ↦
    (List.range k).any fun j₀ ↦
      grid.getD (((l * k + rOff) * n + (b * k + j₀)) * n + s) false)

lemma isAvailBlk_def (k : ℕ) (grid : List Bool) (l r b s : ℕ) :
    isAvailBlk k grid l r b s = let n := k * k
      !((List.range r).any fun rOff ↦ (List.range k).any fun j₀ ↦
        grid.getD (((l * k + rOff) * n + (b * k + j₀)) * n + s) false) := rfl

/-- Computes the 0-based index of symbol `s` among the symbols with `isAvailBlk = true` in block
`(l, b)`. -/
def availBlkRank (k : ℕ) (grid : List Bool) (l r b s : ℕ) : ℕ :=
  ((List.range s).filter fun s' ↦ isAvailBlk k grid l r b s').length

lemma availBlkRank_def (k : ℕ) (grid : List Bool) (l r b s : ℕ) :
    availBlkRank k grid l r b s =
      ((List.range s).filter fun s' ↦ isAvailBlk k grid l r b s').length := rfl

/-- Decides whether symbol `s` does not appear in column `c` of `grid`. -/
def notInCol (k : ℕ) (grid : List Bool) (c s : ℕ) : Bool :=
  let n := k * k
  !((List.range n).any fun i ↦ grid.getD ((i * n + c) * n + s) false)

lemma notInCol_def (k : ℕ) (grid : List Bool) (c s : ℕ) :
    notInCol k grid c s =
      let n := k * k; !((List.range n).any fun i ↦ grid.getD ((i * n + c) * n + s) false) := rfl

/-- Builds the `(k * (k - r)) × (k * (k - r))` Stage 1 bipartite adjacency matrix for column
block `b` when extending row block `l` with `r` pre-filled rows. -/
def stage1Adj (k : ℕ) (grid : List Bool) (l r b : ℕ) : List Bool :=
  let n := k * k
  let d := k - r
  let N₁ := k * d
  (List.range (N₁ * N₁)).map fun idx ↦
    let u := idx / N₁
    let v := idx % N₁
    let j := u / d
    (List.range n).any fun s ↦
      isAvailBlk k grid l r b s &&
        decide (availBlkRank k grid l r b s = v) &&
        notInCol k grid (b * k + j) s

lemma stage1Adj_def (k : ℕ) (grid : List Bool) (l r b : ℕ) :
    stage1Adj k grid l r b = let n := k * k; let d := k - r; let N₁ := k * d
      (List.range (N₁ * N₁)).map fun idx ↦
        (List.range n).any fun s ↦ isAvailBlk k grid l r b s &&
          decide (availBlkRank k grid l r b s = idx % N₁) &&
          notInCol k grid (b * k + idx / N₁ / d) s := rfl

/-- Decides whether the flattened grid `grid` of order `k²` passes the Stage 1 perfect-matching
test across all `k` column blocks. -/
def decideGrid (k : ℕ) (grid : List Bool) : Bool :=
  let m := rectNumRows k grid
  let l := m / k
  let r := m % k
  decide (0 < k) &&
    (List.range k).all fun b ↦
      bipHasPerfectMatch (k * (k - r)) (stage1Adj k grid l r b)

lemma decideGrid_def (k : ℕ) (grid : List Bool) :
    decideGrid k grid = let m := rectNumRows k grid; let l := m / k; let r := m % k
      decide (0 < k) && (List.range k).all fun b ↦
        bipHasPerfectMatch (k * (k - r)) (stage1Adj k grid l r b) := rfl

/-- Polynomial-time decision procedure for Sudoku rectangle completability. -/
def decideSudokuRect
    (x : Σ k : ℕ, Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))) : Bool :=
  decideGrid x.1 (rectToBools x.1 x.2)

lemma decideSudokuRect_def
    (x : Σ k : ℕ, Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))) :
    decideSudokuRect x = decideGrid x.1 (rectToBools x.1 x.2) := rfl

/-- Copies the first `k⁶` Booleans of `grid` (padding with `false`). -/
def copyGrid (k : ℕ) (grid : List Bool) : List Bool :=
  let n := k * k
  (List.range (n * n * n)).map fun idx ↦ grid.getD idx false

lemma copyGrid_def (k : ℕ) (grid : List Bool) :
    copyGrid k grid = let n := k * k
      (List.range (n * n * n)).map fun idx ↦ grid.getD idx false := rfl

@[simp]
lemma length_copyGrid (k : ℕ) (grid : List Bool) : (copyGrid k grid).length = k ^ 6 := by
  simp only [copyGrid, List.length_map, List.length_range, sq_mul_sq_mul_sq]

/-- `copyGrid k grid` is the identity whenever `grid.length = k ^ 6`. -/
lemma copyGrid_eq_of_length {k : ℕ} {grid : List Bool} (hlen : grid.length = k ^ 6) :
    copyGrid k grid = grid := by
  refine list_ext_getD (by rw [length_copyGrid, hlen]) fun idx hidx ↦ ?_
  rw [length_copyGrid, ← sq_mul_sq_mul_sq k] at hidx
  dsimp only [copyGrid]
  exact getD_map_range hidx

/-- Extracts the `k × k²` Boolean assignment rows for column block `b` from the Stage 1 bipartite
matching `bipMaxMatch`. -/
def stage1BlockAssignRows (k : ℕ) (grid : List Bool) (l r b : ℕ) : List Bool :=
  let n := k * k
  let d := k - r
  let N₁ := k * d
  let mat := bipMaxMatch N₁ (stage1Adj k grid l r b)
  (List.range (k * n)).map fun idx ↦
    let j := idx / n
    let s := idx % n
    isAvailBlk k grid l r b s &&
      (List.range d).any fun t ↦
        mat.getD ((j * d + t) * N₁ + availBlkRank k grid l r b s) false

lemma stage1BlockAssignRows_def (k : ℕ) (grid : List Bool) (l r b : ℕ) :
    stage1BlockAssignRows k grid l r b = let n := k * k; let d := k - r; let N₁ := k * d
      let mat := bipMaxMatch N₁ (stage1Adj k grid l r b)
      (List.range (k * n)).map fun idx ↦
        let j := idx / n; let s := idx % n
        isAvailBlk k grid l r b s &&
          (List.range d).any fun t ↦
            mat.getD ((j * d + t) * N₁ + availBlkRank k grid l r b s) false := rfl

@[simp]
lemma length_stage1BlockAssignRows (k : ℕ) (grid : List Bool) (l r b : ℕ) :
    (stage1BlockAssignRows k grid l r b).length = k * k ^ 2 := by
  simp [stage1BlockAssignRows, ← sq]

/-- Assembles the `k² × k²` Boolean Stage 1 assignment matrix across all `k` column blocks. -/
def stage1AssignGrid (k : ℕ) (grid : List Bool) (l r : ℕ) : List Bool :=
  (List.range k).flatMap fun b ↦ stage1BlockAssignRows k grid l r b

lemma stage1AssignGrid_def (k : ℕ) (grid : List Bool) (l r : ℕ) :
    stage1AssignGrid k grid l r =
      (List.range k).flatMap fun b ↦ stage1BlockAssignRows k grid l r b := rfl

@[simp]
lemma length_stage1AssignGrid (k : ℕ) (grid : List Bool) (l r : ℕ) :
    (stage1AssignGrid k grid l r).length = k ^ 4 := by
  dsimp only [stage1AssignGrid]
  rw [length_flatMap_range (fun b _ ↦ length_stage1BlockAssignRows k grid l r b),
    sq, ← mul_assoc, sq_mul_sq]

/-- Evaluates `stage1AssignGrid k grid l r` at column `(b, j)` and symbol `s`. -/
lemma getD_stage1AssignGrid {k l r : ℕ} {grid : List Bool} {b j : Fin k} {s : Fin (k ^ 2)} :
    (stage1AssignGrid k grid l r).getD ((b.1 * k + j.1) * k ^ 2 + s.1) false =
      (isAvailBlk k grid l r b.1 s.1 &&
        (List.range (k - r)).any fun t ↦
          (bipMaxMatch (k * (k - r)) (stage1Adj k grid l r b.1)).getD
            ((j.1 * (k - r) + t) * (k * (k - r)) + availBlkRank k grid l r b.1 s.1) false) := by
  have hsq : k * k = k ^ 2 := (sq k).symm
  have hidx : (b.1 * k + j.1) * k ^ 2 + s.1 = b.1 * (k * k ^ 2) + (j.1 * k ^ 2 + s.1) := by
    rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  dsimp only [stage1AssignGrid]
  rw [hidx, getD_flatMap_range (fun b _ ↦ length_stage1BlockAssignRows k grid l r b) b.isLt
    (mul_add_lt_mul j.isLt s.isLt)]
  dsimp only [stage1BlockAssignRows]
  rw [getD_map_range (by rw [hsq]; exact mul_add_lt_mul j.isLt s.isLt), hsq,
    mul_add_div_eq s.isLt, mul_add_mod_eq s.isLt]

/-- Executes one Stage 2 peeling iteration on `st = currAssign ++ currGrid`: computes a maximum
matching `mat` in `currAssign`, deletes `mat` from `currAssign`, and writes `mat` into row
`l' * k + r' + t` of `currGrid`. -/
def stage2Step (k l' r' t : ℕ) (st : List Bool) : List Bool :=
  let n := k * k
  let row := l' * k + r' + t
  let currAssign := (List.range (n * n)).map fun idx ↦ st.getD idx false
  let mat := bipMaxMatch n currAssign
  let nextAssign := (List.range (n * n)).map fun idx ↦
    st.getD idx false && !(mat.getD idx false)
  let nextGrid := (List.range (n * n * n)).map fun idx ↦
    let ij := idx / n
    let s := idx % n
    let i := ij / n
    let j := ij % n
    if decide (i = row) then mat.getD (j * n + s) false
    else st.getD (n * n + idx) false
  nextAssign ++ nextGrid

lemma stage2Step_def (k l' r' t : ℕ) (st : List Bool) :
    stage2Step k l' r' t st =
      let n := k * k; let row := l' * k + r' + t
      let currAssign := (List.range (n * n)).map fun idx ↦ st.getD idx false
      let mat := bipMaxMatch n currAssign
      let nextAssign := (List.range (n * n)).map fun idx ↦
        st.getD idx false && !(mat.getD idx false)
      let nextGrid := (List.range (n * n * n)).map fun idx ↦
        let ij := idx / n; let s := idx % n; let i := ij / n; let j := ij % n
        if decide (i = row) then mat.getD (j * n + s) false
        else st.getD (n * n + idx) false
      nextAssign ++ nextGrid := rfl

@[simp]
lemma length_stage2Step (k l' r' t : ℕ) (st : List Bool) :
    (stage2Step k l' r' t st).length = k ^ 4 + k ^ 6 := by
  simp only [stage2Step, List.length_append, List.length_map, List.length_range,
    sq_mul_sq, pow4_mul_sq]

/-- Left-half (assignment) projection of `stage2Step` at index `idx < k ^ 4`. -/
lemma getD_stage2Step_left {k l' r' t idx : ℕ} (st : List Bool) (hidx : idx < k ^ 4) :
    (stage2Step k l' r' t st).getD idx false =
      (st.getD idx false &&
        !((bipMaxMatch (k ^ 2) ((List.range (k ^ 4)).map fun i ↦ st.getD i false)).getD
          idx false)) := by
  have h4 : (k * k) * (k * k) = k ^ 4 := sq_mul_sq k
  have hsq : k * k = k ^ 2 := (sq k).symm
  dsimp only [stage2Step]
  rw [getD_append_left (by simp [h4, hidx]), getD_map_range (by rwa [h4]), h4, hsq]

/-- Right-half (grid) projection of `stage2Step` at index `k ^ 4 + idx` (`idx < k ^ 6`). -/
lemma getD_stage2Step_right {k l' r' t idx : ℕ} (st : List Bool) (hidx : idx < k ^ 6) :
    (stage2Step k l' r' t st).getD (k ^ 4 + idx) false =
      if decide (idx / (k ^ 2 * k ^ 2) = l' * k + r' + t) then
        (bipMaxMatch (k ^ 2) ((List.range (k ^ 4)).map fun i ↦ st.getD i false)).getD
          ((idx / k ^ 2 % k ^ 2) * k ^ 2 + idx % k ^ 2) false
      else st.getD (k ^ 4 + idx) false := by
  have h4 : (k * k) * (k * k) = k ^ 4 := sq_mul_sq k
  have hsq : k * k = k ^ 2 := (sq k).symm
  dsimp only [stage2Step]
  rw [getD_append_right (by simp [h4]), List.length_map, List.length_range, h4,
    Nat.add_sub_cancel_left, getD_map_range (by rwa [pow4_mul_sq])]
  simp only [hsq, Nat.div_div_eq_div_mul]

/-- Completes row block `l'` (with `r'` rows already filled) by running Stage 1 extraction
followed by `k - r'` rounds of Stage 2 matching peeling. -/
def completeRowBlock (k l' r' : ℕ) (grid : List Bool) : List Bool :=
  let n := k * k
  let finalSt := iterUnary
    (fun q ↦ stage2Step q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.1.2 q.2)
    (fun x ↦ stage1AssignGrid x.1.1.1 x.2 x.1.1.2 x.1.2 ++ copyGrid x.1.1.1 x.2)
    (((k, l'), r'), grid) (k - r')
  (List.range (n * n * n)).map fun idx ↦ finalSt.getD (n * n + idx) false

lemma completeRowBlock_def_mul (k l' r' : ℕ) (grid : List Bool) :
    completeRowBlock k l' r' grid =
      let n := k * k
      let finalSt := iterUnary
        (fun q ↦ stage2Step q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.1.2 q.2)
        (fun x ↦ stage1AssignGrid x.1.1.1 x.2 x.1.1.2 x.1.2 ++ copyGrid x.1.1.1 x.2)
        (((k, l'), r'), grid) (k - r')
      (List.range (n * n * n)).map fun idx ↦ finalSt.getD (n * n + idx) false := rfl

lemma completeRowBlock_def (k l' r' : ℕ) (grid : List Bool) :
    completeRowBlock k l' r' grid =
      (List.range (k ^ 6)).map fun idx ↦
        (iterUnary (fun q ↦ stage2Step q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.1.2 q.2)
          (fun x ↦ stage1AssignGrid x.1.1.1 x.2 x.1.1.2 x.1.2 ++ copyGrid x.1.1.1 x.2)
          (((k, l'), r'), grid) (k - r')).getD (k ^ 4 + idx) false := by
  dsimp only [completeRowBlock]
  rw [sq_mul_sq_mul_sq, sq_mul_sq]

@[simp]
lemma length_completeRowBlock (k l' r' : ℕ) (grid : List Bool) :
    (completeRowBlock k l' r' grid).length = k ^ 6 := by
  rw [completeRowBlock_def, List.length_map, List.length_range]

/-- Completes all remaining row blocks `l, l + 1, ..., k - 1` of `grid` by iterating
`completeRowBlock`. -/
def completeRawGrid (k : ℕ) (grid : List Bool) : List Bool :=
  let m := rectNumRows k grid
  let l := m / k
  let r := m % k
  iterUnary
    (fun q ↦ completeRowBlock q.1.1.1.1.1 (q.1.1.1.1.2 + q.1.2)
      (if decide (q.1.2 = 0) then q.1.1.1.2 else 0) q.2)
    (fun x ↦ copyGrid x.1.1.1 x.2)
    (((k, l), r), grid) (k - l)

lemma completeRawGrid_def (k : ℕ) (grid : List Bool) :
    completeRawGrid k grid = let m := rectNumRows k grid; let l := m / k; let r := m % k
      iterUnary (fun q ↦ completeRowBlock q.1.1.1.1.1 (q.1.1.1.1.2 + q.1.2)
          (if decide (q.1.2 = 0) then q.1.1.1.2 else 0) q.2)
        (fun x ↦ copyGrid x.1.1.1 x.2) (((k, l), r), grid) (k - l) := rfl

@[simp]
lemma length_completeRawGrid (k : ℕ) (grid : List Bool) :
    (completeRawGrid k grid).length = k ^ 6 := by
  rw [completeRawGrid_def]; dsimp only
  cases k - rectNumRows k grid / k <;> simp [iterUnary_zero, iterUnary_succ]

/-- Computes the encoded `List Bool` completion payload (`[false]` if uncompletable, or
`true :: normalizedGrid` if completable). -/
def completeGrid (k : ℕ) (grid : List Bool) : List Bool :=
  if decideGrid k grid then true :: normalizeCellBools k (completeRawGrid k grid)
  else [false]

lemma completeGrid_def (k : ℕ) (grid : List Bool) :
    completeGrid k grid = if decideGrid k grid then
      true :: normalizeCellBools k (completeRawGrid k grid) else [false] := rfl

/-- Polynomial-time Sudoku rectangle completion solver returning `none` when uncompletable and
`some M` extending `R` to a `k² × k²` Sudoku matrix when completable. -/
def completeSudokuRect
    (x : Σ k : ℕ, Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))) :
    Σ k : ℕ, Option (Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Fin (k ^ 2))) :=
  let grid := rectToBools x.1 x.2
  ⟨x.1, if decideGrid x.1 grid then
    some (boolsToMatrix x.1 (completeRawGrid x.1 grid)) else none⟩

lemma completeSudokuRect_def
    (x : Σ k : ℕ, Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))) :
    completeSudokuRect x = let grid := rectToBools x.1 x.2
      ⟨x.1, if decideGrid x.1 grid then
        some (boolsToMatrix x.1 (completeRawGrid x.1 grid)) else none⟩ := rfl
end Papers.arxiv_1704_08136
