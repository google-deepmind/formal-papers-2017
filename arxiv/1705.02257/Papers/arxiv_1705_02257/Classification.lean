module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Axtmann, Sascha Witt, Daniel
   Ferizovic, Peter Sanders, "In-place Parallel Super Scalar Samplesort (IPS$^4$o)",
   arXiv:1705.02257, https://arxiv.org/abs/1705.02257. Original paper copyright (c) 2017 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Monotone.Basic
public import Papers.arxiv_1705_02257.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Eytzinger Search Tree, Equality Buckets, and Local Classification

This module formalizes Sections 3, 4.1, and 4.4 of Axtmann, Witt, Ferizovic, and Sanders,
*In-place Parallel Super Scalar Samplesort (IPS$^4$o)* (`arXiv:1705.02257`):

* **Section 3 (`main.tex:226-235`)**: Correctness, ordering, and uniqueness of branchless
  classification in the heap-indexed complete binary search tree (`eytzingerTree` / `classifyTree`).
* **Section 4.4 (`main.tex:432-440`)**: Correctness of equality-bucket classification
  (`classifyWithEq`), proving that every equality bucket is homogeneous (hence sorted and safely
  skipped during recursion) and that deduplicated (`StrictMono`) splitters yield strict
  inter-bucket separation.
* **Section 4.1 (`main.tex:261-303`)**: Operational model of stripe-based local classification
  (`LocalClassifyState`, `localClassifyStep`, `localClassifyRun`), proving the stripe overwrite
  safety invariant (`main.tex:292-293`), block homogeneity, exact permutation/multiset
  conservation, exact per-bucket element count accounting, and the `≤ k` bound on empty blocks
  per stripe.

## Main results

* `Papers.arxiv_1705_02257.classifyTree_spec`: exact interval characterization of Eytzinger
  branchless classification.
* `Papers.arxiv_1705_02257.classifyWithEq_eq_bucket`,
  `Papers.arxiv_1705_02257.classifyWithEq_nonEq_bucket`,
  `Papers.arxiv_1705_02257.classifyWithEq_strict_of_strictMono`: equality-bucket semantics and
  strict bucket separation.
* `Papers.arxiv_1705_02257.localClassify_flush_space_safety`: flushing a full buffer into the
  local stripe never overwrites unscanned elements.
* `Papers.arxiv_1705_02257.localClassifyRun_spec`,
  `Papers.arxiv_1705_02257.localClassify_bucket_count`,
  `Papers.arxiv_1705_02257.localClassify_empty_blocks_le_k`: postconditions of local
  classification.
-/

public section

namespace Papers.arxiv_1705_02257

/-! ### Section 3: Eytzinger Complete Binary Search Tree Definitions and Correctness -/

/-- In-order splitter index stored at 1-based heap node `i` (`1 ≤ i < 2 ^ h`) in the
complete binary search tree of height `h` (`main.tex:231-234`). -/
@[expose] def eytzingerRank (h i : ℕ) : ℕ :=
  let d := Nat.log 2 i
  let r := i - 2 ^ d
  (2 * r + 1) * 2 ^ (h - 1 - d) - 1

/-- Every valid 1-based node `1 ≤ i < 2 ^ h` maps to a valid splitter index `< 2 ^ h - 1`. -/
theorem eytzingerRank_lt {h i : ℕ} (hi1 : 1 ≤ i) (hih : i < 2 ^ h) :
    eytzingerRank h i < 2 ^ h - 1 := by
  unfold eytzingerRank
  set d := Nat.log 2 i
  have hd_lt : d < h := (Nat.log_lt_iff_lt_pow (by decide) (by omega)).2 hih
  have hpow_le : 2 ^ d ≤ i := Nat.pow_log_le_self 2 (by omega)
  have hlt_pow : i < 2 ^ (d + 1) := Nat.lt_pow_succ_log_self (by decide) i
  set r := i - 2 ^ d
  have hr_lt : r < 2 ^ d := by
    have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
    omega
  have h2r : 2 * r + 1 ≤ 2 ^ (d + 1) - 1 := by
    have : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ]; omega
    omega
  have hpow_pos : 0 < 2 ^ (h - 1 - d) := Nat.pow_pos (by decide)
  have hprod_eq : 2 ^ (d + 1) * 2 ^ (h - 1 - d) = 2 ^ h := by
    rw [← pow_add]
    congr 1
    omega
  have hprod_le : (2 * r + 1) * 2 ^ (h - 1 - d) ≤ 2 ^ h - 2 ^ (h - 1 - d) := by
    have h1 : (2 * r + 1) * 2 ^ (h - 1 - d) + 2 ^ (h - 1 - d) ≤
        2 ^ (d + 1) * 2 ^ (h - 1 - d) := by
      have : 2 * r + 1 + 1 ≤ 2 ^ (d + 1) := by
        have hpos : 0 < 2 ^ (d + 1) := Nat.pow_pos (by decide)
        omega
      calc
        (2 * r + 1) * 2 ^ (h - 1 - d) + 2 ^ (h - 1 - d)
            = (2 * r + 1 + 1) * 2 ^ (h - 1 - d) := by ring
        _ ≤ 2 ^ (d + 1) * 2 ^ (h - 1 - d) := Nat.mul_le_mul_right _ this
    omega
  change (2 * r + 1) * 2 ^ (h - 1 - d) - 1 < 2 ^ h - 1
  have h1 : 1 ≤ (2 * r + 1) * 2 ^ (h - 1 - d) := Nat.mul_pos (by omega) hpow_pos
  omega

/-- Value stored at 1-based Eytzinger tree node `i` (`1 ≤ i < 2 ^ h`) from sorted splitters `s`. -/
@[expose] def eytzingerNode {α : Type*} {h : ℕ} (s : Fin (2 ^ h - 1) → α)
    (i : ℕ) (hi1 : 1 ≤ i) (hih : i < 2 ^ h) : α :=
  s ⟨eytzingerRank h i, eytzingerRank_lt hi1 hih⟩

/-- Single branchless navigation step down the Eytzinger tree: go to `2 * i` if `e < a[i]`, else
to `2 * i + 1` (`main.tex:233-235`). -/
@[expose] def classifyStep {α : Type*} [LT α] [DecidableLT α] {h : ℕ}
    (s : Fin (2 ^ h - 1) → α) (e : α) (i : ℕ) (hi1 : 1 ≤ i) (hih : i < 2 ^ h) : ℕ :=
  if e < eytzingerNode s i hi1 hih then 2 * i else 2 * i + 1

/-- Iterate `d` branchless steps down the Eytzinger tree starting from root `1`, returning the
1-based cursor in `[2 ^ d, 2 ^ (d + 1))`. -/
@[expose] def classifyLoop {α : Type*} [LT α] [DecidableLT α] {h : ℕ}
    (s : Fin (2 ^ h - 1) → α) (e : α) :
    (d : ℕ) → d ≤ h → { i : ℕ // 2 ^ d ≤ i ∧ i < 2 ^ (d + 1) }
  | 0, _ => ⟨1, by norm_num, by norm_num⟩
  | d + 1, hd =>
    let prev := classifyLoop s e d (Nat.le_of_succ_le hd)
    have h1 : 1 ≤ prev.1 := by
      have : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
      exact this.trans prev.2.1
    have hh : prev.1 < 2 ^ h := by
      exact lt_of_lt_of_le prev.2.2 (Nat.pow_le_pow_right (by decide) hd)
    let nxt := classifyStep s e prev.1 h1 hh
    ⟨nxt, by
      have hlo := prev.2.1
      have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      unfold nxt classifyStep
      split_ifs <;> omega, by
      have hhi := prev.2.2
      have hpow : 2 ^ (d + 1 + 1) = 2 * 2 ^ (d + 1) := by ring
      unfold nxt classifyStep
      split_ifs <;> omega⟩

/-- Branchless Eytzinger tree classification into `2 ^ h` buckets `Fin (2 ^ h)`
(`main.tex:231-235`). -/
@[expose] def classifyTree {α : Type*} [LT α] [DecidableLT α] {h : ℕ}
    (s : Fin (2 ^ h - 1) → α) (e : α) : Fin (2 ^ h) :=
  let res := classifyLoop s e h le_rfl
  ⟨res.1 - 2 ^ h, by
    have h2 : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by rw [pow_succ]; omega
    omega⟩

/-- Section 4.4 (`main.tex:432-440`) classification with interleaved equality buckets:
given `2 ^ h - 1` sorted splitters `s`, returns one of `2 * 2 ^ h - 1` buckets where
even index `2 * j` is the strict non-equality bucket `(s_{j-1}, s_j)` and odd index
`2 * j + 1` is the equality bucket `{e | e = s_j}`, using a single extra comparison
after `classifyTree`. -/
@[expose] def classifyWithEq {α : Type*} [LinearOrder α] {h : ℕ}
    (s : Fin (2 ^ h - 1) → α) (e : α) : Fin (2 * 2 ^ h - 1) :=
  let b := classifyTree s e
  if hb : b.1 = 0 then
    ⟨0, by
      have : 1 ≤ 2 ^ h := Nat.one_le_pow h 2 (by decide)
      omega⟩
  else
    have hidx : b.1 - 1 < 2 ^ h - 1 := by omega
    if e ≤ s ⟨b.1 - 1, hidx⟩ then
      ⟨2 * (b.1 - 1) + 1, by omega⟩
    else
      ⟨2 * b.1, by omega⟩

private theorem log_two_eq_of_bounds {d i : ℕ} (hlo : 2 ^ d ≤ i) (hhi : i < 2 ^ (d + 1)) :
    Nat.log 2 i = d := by
  have hi0 : i ≠ 0 := by
    have : 0 < 2 ^ d := Nat.pow_pos (by decide)
    omega
  have hge : d ≤ Nat.log 2 i := (Nat.le_log_iff_pow_le (by decide) hi0).2 hlo
  have hlt : Nat.log 2 i < d + 1 := (Nat.log_lt_iff_lt_pow (by decide) hi0).2 hhi
  omega

/-- Loop invariant for `d` steps of `classifyLoop` on monotone splitters `s`: the cursor `2^d + r`
narrows the candidate bucket range to `[r * 2^(h - d), (r + 1) * 2^(h - d))`. -/
theorem classifyLoop_spec {α : Type*} [LinearOrder α] {h : ℕ}
    {s : Fin (2 ^ h - 1) → α} (hs : Monotone s) (e : α) :
    ∀ (d : ℕ) (hd : d ≤ h),
      let r := (classifyLoop s e d hd).1 - 2 ^ d
      (∀ m : Fin (2 ^ h - 1), m.1 < r * 2 ^ (h - d) → s m ≤ e) ∧
      (∀ m : Fin (2 ^ h - 1), (r + 1) * 2 ^ (h - d) - 1 ≤ m.1 → e < s m) := by
  intro d
  induction d with
  | zero =>
    intro hd
    dsimp only [classifyLoop]
    have hr : 1 - 2 ^ 0 = 0 := by norm_num
    rw [hr]
    constructor
    · intro m hm
      simp at hm
    · intro m hm
      simp only [zero_add, one_mul, Nat.sub_zero] at hm
      omega
  | succ d ih =>
    intro hd
    have hd' : d ≤ h := Nat.le_of_succ_le hd
    have ⟨hlo_ih, hhi_ih⟩ := ih hd'
    set prev := classifyLoop s e d hd'
    have hprev_lo : 2 ^ d ≤ prev.1 := prev.2.1
    have hprev_hi : prev.1 < 2 ^ (d + 1) := prev.2.2
    have hlog : Nat.log 2 prev.1 = d := log_two_eq_of_bounds hprev_lo hprev_hi
    set r := prev.1 - 2 ^ d
    have h1 : 1 ≤ prev.1 := (Nat.one_le_pow d 2 (by decide)).trans hprev_lo
    have hh : prev.1 < 2 ^ h :=
      lt_of_lt_of_le hprev_hi (Nat.pow_le_pow_right (by decide) hd)
    have hpow_split : 2 ^ (h - d) = 2 * 2 ^ (h - (d + 1)) := by
      have hexp : h - d = (h - (d + 1)) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    have hrank : eytzingerRank h prev.1 = (2 * r + 1) * 2 ^ (h - (d + 1)) - 1 := by
      unfold eytzingerRank
      dsimp only
      rw [hlog]
      have hsub : h - 1 - d = h - (d + 1) := by omega
      rw [hsub]
    have hrank_lt : eytzingerRank h prev.1 < 2 ^ h - 1 := eytzingerRank_lt h1 hh
    set mid : Fin (2 ^ h - 1) := ⟨eytzingerRank h prev.1, hrank_lt⟩
    have hpow_pos : 0 < 2 ^ (h - (d + 1)) := Nat.pow_pos (by decide)
    have hmid_val : mid.1 = (2 * r + 1) * 2 ^ (h - (d + 1)) - 1 := hrank
    have hmid_pos : 1 ≤ (2 * r + 1) * 2 ^ (h - (d + 1)) := Nat.mul_pos (by omega) hpow_pos
    change (∀ m : Fin (2 ^ h - 1),
        m.1 < (classifyStep s e prev.1 h1 hh - 2 ^ (d + 1)) * 2 ^ (h - (d + 1)) → s m ≤ e) ∧
      (∀ m : Fin (2 ^ h - 1),
        (classifyStep s e prev.1 h1 hh - 2 ^ (d + 1) + 1) * 2 ^ (h - (d + 1)) - 1 ≤ m.1 →
          e < s m)
    unfold classifyStep eytzingerNode
    by_cases hcmp : e < s mid
    · simp only [mid, hcmp, ↓reduceIte]
      have hnext_r : 2 * prev.1 - 2 ^ (d + 1) = 2 * r := by
        have hp2 : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
        omega
      rw [hnext_r]
      constructor
      · intro m hm
        apply hlo_ih m
        rw [hpow_split]
        linarith
      · intro m hm
        have hmid_le : mid ≤ m := by
          change mid.1 ≤ m.1
          omega
        exact lt_of_lt_of_le hcmp (hs hmid_le)
    · simp only [mid, hcmp, ↓reduceIte]
      have hle_e : s mid ≤ e := le_of_not_gt hcmp
      have hnext_r : 2 * prev.1 + 1 - 2 ^ (d + 1) = 2 * r + 1 := by
        have hp2 : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
        omega
      rw [hnext_r]
      constructor
      · intro m hm
        have hm_le : m ≤ mid := by
          change m.1 ≤ mid.1
          omega
        exact (hs hm_le).trans hle_e
      · intro m hm
        apply hhi_ih m
        rw [hpow_split]
        have : (r + 1) * (2 * 2 ^ (h - (d + 1))) = (2 * r + 1 + 1) * 2 ^ (h - (d + 1)) := by ring
        omega

/-- **Eytzinger tree classification correctness (`main.tex:229-235`)**:
For any monotone splitter vector `s : Fin (2^h - 1) → α`, branchless navigation `classifyTree s e`
returns the bucket index `j : Fin (2^h)` with `s m ≤ e` for all `m < j` and `e < s m` for all
`j ≤ m`. -/
theorem classifyTree_spec {α : Type*} [LinearOrder α] {h : ℕ}
    {s : Fin (2 ^ h - 1) → α} (hs : Monotone s) (e : α) :
    (∀ m : Fin (2 ^ h - 1), m.1 < (classifyTree s e).1 → s m ≤ e) ∧
    (∀ m : Fin (2 ^ h - 1), (classifyTree s e).1 ≤ m.1 → e < s m) := by
  have hspec := classifyLoop_spec hs e h le_rfl
  simpa [classifyTree, Nat.sub_self, pow_zero] using hspec

/-- Bucket ordering: if `e₁` is classified into a strictly smaller bucket than `e₂`, then
`e₁ < e₂` (`main.tex:242`). -/
theorem classifyTree_lt_of_lt {α : Type*} [LinearOrder α] {h : ℕ}
    {s : Fin (2 ^ h - 1) → α} (hs : Monotone s) {e₁ e₂ : α}
    (hbucket : classifyTree s e₁ < classifyTree s e₂) : e₁ < e₂ := by
  have h1 := (classifyTree_spec hs e₁).2
  have h2 := (classifyTree_spec hs e₂).1
  have hlt : (classifyTree s e₁).1 < 2 ^ h - 1 := by
    have : (classifyTree s e₁).1 < (classifyTree s e₂).1 := hbucket
    omega
  let m : Fin (2 ^ h - 1) := ⟨(classifyTree s e₁).1, hlt⟩
  exact lt_of_lt_of_le (h1 m le_rfl) (h2 m hbucket)

/-- Uniqueness of the Eytzinger bucket index: any `j` satisfying the bucket interval bounds
equals `classifyTree s e`. -/
theorem classifyTree_eq_of_spec {α : Type*} [LinearOrder α] {h : ℕ}
    {s : Fin (2 ^ h - 1) → α} (hs : Monotone s) (e : α) (j : Fin (2 ^ h))
    (hlo : ∀ m : Fin (2 ^ h - 1), m.1 < j.1 → s m ≤ e)
    (hhi : ∀ m : Fin (2 ^ h - 1), j.1 ≤ m.1 → e < s m) :
    j = classifyTree s e := by
  have ⟨hlo', hhi'⟩ := classifyTree_spec hs e
  apply Fin.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hm : j.1 < 2 ^ h - 1 := by omega
    have h1 : e < s ⟨j.1, hm⟩ := hhi ⟨j.1, hm⟩ le_rfl
    have h2 : s ⟨j.1, hm⟩ ≤ e := hlo' ⟨j.1, hm⟩ hlt
    exact not_lt_of_ge h2 h1
  · have hm : (classifyTree s e).1 < 2 ^ h - 1 := by omega
    have h1 : e < s ⟨(classifyTree s e).1, hm⟩ := hhi' ⟨(classifyTree s e).1, hm⟩ le_rfl
    have h2 : s ⟨(classifyTree s e).1, hm⟩ ≤ e := hlo ⟨(classifyTree s e).1, hm⟩ hgt
    exact not_lt_of_ge h2 h1

/-! ### Section 4.4: Equality-Bucket Classification -/

/-- Every element routed to an odd equality bucket `2 * i + 1` by `classifyWithEq` is equal to
splitter `s i` (`main.tex:436-440`). -/
theorem classifyWithEq_eq_bucket {α : Type*} [LinearOrder α] {h : ℕ}
    {s : Fin (2 ^ h - 1) → α} (hs : Monotone s) {e : α} {i : Fin (2 ^ h - 1)}
    (heq : (classifyWithEq s e).1 = 2 * i.1 + 1) : e = s i := by
  have hlo := (classifyTree_spec hs e).1
  unfold classifyWithEq at heq
  by_cases hb : (classifyTree s e).1 = 0
  · simp only [hb, ↓reduceDIte] at heq
    omega
  · simp only [hb, ↓reduceDIte] at heq
    have hidx : (classifyTree s e).1 - 1 < 2 ^ h - 1 := by omega
    by_cases hle : e ≤ s ⟨(classifyTree s e).1 - 1, hidx⟩
    · simp only [hle, ↓reduceIte] at heq
      have hi_eq : (classifyTree s e).1 - 1 = i.1 := by omega
      have hfin : (⟨(classifyTree s e).1 - 1, hidx⟩ : Fin (2 ^ h - 1)) = i := Fin.ext hi_eq
      rw [hfin] at hle
      have hge : s i ≤ e := hlo i (by omega)
      exact le_antisymm hle hge
    · simp only [hle, ↓reduceIte] at heq
      omega

/-- Every element routed to an even non-equality bucket `2 * j` by `classifyWithEq` lies strictly
between the adjacent splitters: `s (j - 1) < e` (when `0 < j`) and `e < s j` (when `j < 2^h - 1`)
(`main.tex:436-440`). -/
theorem classifyWithEq_nonEq_bucket {α : Type*} [LinearOrder α] {h : ℕ}
    {s : Fin (2 ^ h - 1) → α} (hs : Monotone s) {e : α} {j : ℕ}
    (heq : (classifyWithEq s e).1 = 2 * j) :
    (0 < j → ∀ (hjm : j - 1 < 2 ^ h - 1), s ⟨j - 1, hjm⟩ < e) ∧
    (∀ (hjm : j < 2 ^ h - 1), e < s ⟨j, hjm⟩) := by
  have ⟨_, hhi⟩ := classifyTree_spec hs e
  unfold classifyWithEq at heq
  by_cases hb : (classifyTree s e).1 = 0
  · simp only [hb, ↓reduceDIte] at heq
    have hj0 : j = 0 := by omega
    subst hj0
    constructor
    · intro h0; omega
    · intro hjm
      exact hhi ⟨0, hjm⟩ (by omega)
  · simp only [hb, ↓reduceDIte] at heq
    have hidx : (classifyTree s e).1 - 1 < 2 ^ h - 1 := by omega
    by_cases hle : e ≤ s ⟨(classifyTree s e).1 - 1, hidx⟩
    · simp only [hle, ↓reduceIte] at heq
      omega
    · simp only [hle, ↓reduceIte] at heq
      have hbj : (classifyTree s e).1 = j := by omega
      constructor
      · intro _ hjm
        have hgt : s ⟨(classifyTree s e).1 - 1, hidx⟩ < e := lt_of_not_ge hle
        have hfin : (⟨(classifyTree s e).1 - 1, hidx⟩ : Fin (2 ^ h - 1)) = ⟨j - 1, hjm⟩ := by
          apply Fin.ext; dsimp only; omega
        rwa [← hfin]
      · intro hjm
        exact hhi ⟨j, hjm⟩ (by dsimp only; omega)

/-- Any list whose elements all map into a single equality bucket `2 * i + 1` is already sorted
(`List.Pairwise (· ≤ ·)`), justifying skipping equality buckets during recursion
(`main.tex:440`). -/
theorem classifyWithEq_eq_bucket_sorted {α : Type*} [LinearOrder α] {h : ℕ}
    {s : Fin (2 ^ h - 1) → α} (hs : Monotone s) (i : Fin (2 ^ h - 1)) (L : List α)
    (hL : ∀ x ∈ L, (classifyWithEq s x).1 = 2 * i.1 + 1) :
    L.Pairwise (· ≤ ·) := by
  induction L with
  | nil => exact List.Pairwise.nil
  | cons a tl ih =>
    refine List.Pairwise.cons ?_ (ih fun x hx ↦ hL x (List.mem_cons_of_mem a hx))
    intro b hb
    have ha : a = s i := classifyWithEq_eq_bucket hs (hL a List.mem_cons_self)
    have hb' : b = s i := classifyWithEq_eq_bucket hs (hL b (List.mem_cons_of_mem a hb))
    rw [ha, hb']

/-- Monotonicity of `classifyWithEq` on monotone splitters: elements in smaller buckets are `≤`
elements in larger buckets. -/
theorem classifyWithEq_le_of_lt {α : Type*} [LinearOrder α] {h : ℕ}
    {s : Fin (2 ^ h - 1) → α} (hs : Monotone s) {e₁ e₂ : α}
    (hlt : classifyWithEq s e₁ < classifyWithEq s e₂) : e₁ ≤ e₂ := by
  have hval : (classifyWithEq s e₁).1 < (classifyWithEq s e₂).1 := hlt
  set c₁ := (classifyWithEq s e₁).1
  set c₂ := (classifyWithEq s e₂).1
  have hc₁_eq : (classifyWithEq s e₁).1 = c₁ := rfl
  have hc₂_eq : (classifyWithEq s e₂).1 = c₂ := rfl
  have hbound : c₂ < 2 * 2 ^ h - 1 := (classifyWithEq s e₂).2
  rcases Nat.even_or_odd c₁ with ⟨j₁, hj₁⟩ | ⟨i₁, hi₁⟩
  · have hc₁_2 : (classifyWithEq s e₁).1 = 2 * j₁ := by omega
    have h₁_hi := (classifyWithEq_nonEq_bucket hs hc₁_2).2
    have hj₁_lt : j₁ < 2 ^ h - 1 := by omega
    have he₁ : e₁ < s ⟨j₁, hj₁_lt⟩ := h₁_hi hj₁_lt
    rcases Nat.even_or_odd c₂ with ⟨j₂, hj₂⟩ | ⟨i₂, hi₂⟩
    · have hc₂_2 : (classifyWithEq s e₂).1 = 2 * j₂ := by omega
      have h₂_lo := (classifyWithEq_nonEq_bucket hs hc₂_2).1
      have hj₂_pos : 0 < j₂ := by omega
      have hj₂_lt : j₂ - 1 < 2 ^ h - 1 := by omega
      have he₂ : s ⟨j₂ - 1, hj₂_lt⟩ < e₂ := h₂_lo hj₂_pos hj₂_lt
      have hsm : s ⟨j₁, hj₁_lt⟩ ≤ s ⟨j₂ - 1, hj₂_lt⟩ := hs (by change j₁ ≤ j₂ - 1; omega)
      exact le_of_lt (lt_of_lt_of_le he₁ (hsm.trans (le_of_lt he₂)))
    · have hc₂_2 : (classifyWithEq s e₂).1 = 2 * i₂ + 1 := by omega
      have hi₂_lt : i₂ < 2 ^ h - 1 := by omega
      have he₂ : e₂ = s ⟨i₂, hi₂_lt⟩ := classifyWithEq_eq_bucket hs (i := ⟨i₂, hi₂_lt⟩) hc₂_2
      have hsm : s ⟨j₁, hj₁_lt⟩ ≤ s ⟨i₂, hi₂_lt⟩ := hs (by change j₁ ≤ i₂; omega)
      rw [he₂]
      exact le_of_lt (lt_of_lt_of_le he₁ hsm)
  · have hc₁_2 : (classifyWithEq s e₁).1 = 2 * i₁ + 1 := by omega
    have hi₁_lt : i₁ < 2 ^ h - 1 := by omega
    have he₁ : e₁ = s ⟨i₁, hi₁_lt⟩ := classifyWithEq_eq_bucket hs (i := ⟨i₁, hi₁_lt⟩) hc₁_2
    rcases Nat.even_or_odd c₂ with ⟨j₂, hj₂⟩ | ⟨i₂, hi₂⟩
    · have hc₂_2 : (classifyWithEq s e₂).1 = 2 * j₂ := by omega
      have h₂_lo := (classifyWithEq_nonEq_bucket hs hc₂_2).1
      have hj₂_pos : 0 < j₂ := by omega
      have hj₂_lt : j₂ - 1 < 2 ^ h - 1 := by omega
      have he₂ : s ⟨j₂ - 1, hj₂_lt⟩ < e₂ := h₂_lo hj₂_pos hj₂_lt
      have hsm : s ⟨i₁, hi₁_lt⟩ ≤ s ⟨j₂ - 1, hj₂_lt⟩ := hs (by change i₁ ≤ j₂ - 1; omega)
      rw [he₁]
      exact hsm.trans (le_of_lt he₂)
    · have hc₂_2 : (classifyWithEq s e₂).1 = 2 * i₂ + 1 := by omega
      have hi₂_lt : i₂ < 2 ^ h - 1 := by omega
      have he₂ : e₂ = s ⟨i₂, hi₂_lt⟩ := classifyWithEq_eq_bucket hs (i := ⟨i₂, hi₂_lt⟩) hc₂_2
      have hsm : s ⟨i₁, hi₁_lt⟩ ≤ s ⟨i₂, hi₂_lt⟩ := hs (by change i₁ ≤ i₂; omega)
      rw [he₁, he₂]
      exact hsm

/-- Strict inter-bucket separation for deduplicated (`StrictMono`) splitters (`main.tex:436-440`,
`main.tex:500`): elements in smaller buckets are strictly less than elements in larger buckets. -/
theorem classifyWithEq_strict_of_strictMono {α : Type*} [LinearOrder α] {h : ℕ}
    {s : Fin (2 ^ h - 1) → α} (hs : StrictMono s) {e₁ e₂ : α}
    (hlt : classifyWithEq s e₁ < classifyWithEq s e₂) : e₁ < e₂ := by
  have hmono : Monotone s := hs.monotone
  have hval : (classifyWithEq s e₁).1 < (classifyWithEq s e₂).1 := hlt
  set c₁ := (classifyWithEq s e₁).1
  set c₂ := (classifyWithEq s e₂).1
  have hbound : c₂ < 2 * 2 ^ h - 1 := (classifyWithEq s e₂).2
  rcases Nat.even_or_odd c₁ with ⟨j₁, hj₁⟩ | ⟨i₁, hi₁⟩
  · have hc₁_2 : (classifyWithEq s e₁).1 = 2 * j₁ := by omega
    have h₁_hi := (classifyWithEq_nonEq_bucket hmono hc₁_2).2
    have hj₁_lt : j₁ < 2 ^ h - 1 := by omega
    have he₁ : e₁ < s ⟨j₁, hj₁_lt⟩ := h₁_hi hj₁_lt
    rcases Nat.even_or_odd c₂ with ⟨j₂, hj₂⟩ | ⟨i₂, hi₂⟩
    · have hc₂_2 : (classifyWithEq s e₂).1 = 2 * j₂ := by omega
      have h₂_lo := (classifyWithEq_nonEq_bucket hmono hc₂_2).1
      have hj₂_pos : 0 < j₂ := by omega
      have hj₂_lt : j₂ - 1 < 2 ^ h - 1 := by omega
      have he₂ : s ⟨j₂ - 1, hj₂_lt⟩ < e₂ := h₂_lo hj₂_pos hj₂_lt
      have hsm : s ⟨j₁, hj₁_lt⟩ ≤ s ⟨j₂ - 1, hj₂_lt⟩ := hmono (by change j₁ ≤ j₂ - 1; omega)
      exact lt_of_lt_of_le he₁ (hsm.trans (le_of_lt he₂))
    · have hc₂_2 : (classifyWithEq s e₂).1 = 2 * i₂ + 1 := by omega
      have hi₂_lt : i₂ < 2 ^ h - 1 := by omega
      have he₂ : e₂ = s ⟨i₂, hi₂_lt⟩ := classifyWithEq_eq_bucket hmono (i := ⟨i₂, hi₂_lt⟩) hc₂_2
      have hsm : s ⟨j₁, hj₁_lt⟩ ≤ s ⟨i₂, hi₂_lt⟩ := hmono (by change j₁ ≤ i₂; omega)
      rw [he₂]
      exact lt_of_lt_of_le he₁ hsm
  · have hc₁_2 : (classifyWithEq s e₁).1 = 2 * i₁ + 1 := by omega
    have hi₁_lt : i₁ < 2 ^ h - 1 := by omega
    have he₁ : e₁ = s ⟨i₁, hi₁_lt⟩ := classifyWithEq_eq_bucket hmono (i := ⟨i₁, hi₁_lt⟩) hc₁_2
    rcases Nat.even_or_odd c₂ with ⟨j₂, hj₂⟩ | ⟨i₂, hi₂⟩
    · have hc₂_2 : (classifyWithEq s e₂).1 = 2 * j₂ := by omega
      have h₂_lo := (classifyWithEq_nonEq_bucket hmono hc₂_2).1
      have hj₂_pos : 0 < j₂ := by omega
      have hj₂_lt : j₂ - 1 < 2 ^ h - 1 := by omega
      have he₂ : s ⟨j₂ - 1, hj₂_lt⟩ < e₂ := h₂_lo hj₂_pos hj₂_lt
      have hsm : s ⟨i₁, hi₁_lt⟩ ≤ s ⟨j₂ - 1, hj₂_lt⟩ := hmono (by change i₁ ≤ j₂ - 1; omega)
      rw [he₁]
      exact lt_of_le_of_lt hsm he₂
    · have hc₂_2 : (classifyWithEq s e₂).1 = 2 * i₂ + 1 := by omega
      have hi₂_lt : i₂ < 2 ^ h - 1 := by omega
      have he₂ : e₂ = s ⟨i₂, hi₂_lt⟩ := classifyWithEq_eq_bucket hmono (i := ⟨i₂, hi₂_lt⟩) hc₂_2
      have hsm : s ⟨i₁, hi₁_lt⟩ < s ⟨i₂, hi₂_lt⟩ := hs (by change i₁ < i₂; omega)
      rw [he₁, he₂]
      exact hsm

/-! ### Section 4.1: Local Classification Operational Model & Invariants -/

/-- A full flushed block of `b` elements assigned to a single bucket `bucket : Fin k`
(`main.tex:295`). -/
@[ext] structure FullBlock (α : Type*) (k b : ℕ) where
  /-- Target bucket index of this block. -/
  bucket : Fin k
  /-- The `b` elements stored in this block. -/
  elems : List α
  /-- Exact block length `b`. -/
  length_eq : elems.length = b

/-- Homogeneity predicate: every element in a `FullBlock` classifies into its recorded bucket. -/
@[expose] def FullBlock.Homogeneous {α : Type*} {k b : ℕ} (cls : α → Fin k)
    (blk : FullBlock α k b) : Prop :=
  ∀ x ∈ blk.elems, cls x = blk.bucket

/-- State of one thread during the local classification phase (`main.tex:285-302`). -/
@[ext] structure LocalClassifyState (α : Type*) (k b : ℕ) where
  /-- Number of elements scanned from the thread's stripe so far. -/
  scanned : ℕ
  /-- Full blocks flushed sequentially into the front of the local stripe. -/
  flushed : List (FullBlock α k b)
  /-- Per-bucket local buffer blocks (`k` buffers, each of capacity `b`). -/
  buffers : Fin k → List α

/-- Initial state before scanning a stripe: `0` scanned elements, no flushed blocks, and empty
buffers. -/
@[expose] def LocalClassifyState.init (α : Type*) (k b : ℕ) : LocalClassifyState α k b where
  scanned := 0
  flushed := []
  buffers := fun _ ↦ []

/-- Flattened list of all elements currently held across all flushed blocks and local buffers. -/
@[expose] def LocalClassifyState.allElems {α : Type*} {k b : ℕ}
    (st : LocalClassifyState α k b) : List α :=
  st.flushed.flatMap (·.elems) ++ (List.finRange k).flatMap st.buffers

/-- Single step of local classification (`main.tex:289-291`): classify `e` to bucket `c`; if
buffer `c` already holds `b` elements, flush it into `flushed` and place `[e]` into buffer `c`,
otherwise append `e` to buffer `c`. -/
@[expose] def localClassifyStep {α : Type*} {k b : ℕ} (cls : α → Fin k)
    (st : LocalClassifyState α k b) (e : α) : LocalClassifyState α k b :=
  let c := cls e
  if hfull : (st.buffers c).length = b then
    { scanned := st.scanned + 1
      flushed := st.flushed ++ [⟨c, st.buffers c, hfull⟩]
      buffers := fun j ↦ if j = c then [e] else st.buffers j }
  else
    { scanned := st.scanned + 1
      flushed := st.flushed
      buffers := fun j ↦ if j = c then st.buffers j ++ [e] else st.buffers j }

/-- Run local classification sequentially over an entire stripe `stripe : List α`. -/
@[expose] def localClassifyRun {α : Type*} {k b : ℕ} (cls : α → Fin k) (stripe : List α) :
    LocalClassifyState α k b :=
  stripe.foldl (localClassifyStep cls) (LocalClassifyState.init α k b)

/-- Core invariant maintained throughout local classification (`main.tex:289-302`). -/
structure LocalClassifyInv {α : Type*} {k b : ℕ} (cls : α → Fin k)
    (stripePrefix : List α) (st : LocalClassifyState α k b) : Prop where
  /-- Scanned counter equals the prefix length. -/
  scanned_eq : st.scanned = stripePrefix.length
  /-- Every local buffer holds at most `b` elements. -/
  buffer_le : ∀ c : Fin k, (st.buffers c).length ≤ b
  /-- Every element in buffer `c` classifies into bucket `c`. -/
  buffer_hom : ∀ (c : Fin k) (x : α), x ∈ st.buffers c → cls x = c
  /-- Every flushed block is homogeneous for its bucket. -/
  flushed_hom : ∀ blk ∈ st.flushed, blk.Homogeneous cls
  /-- Exact multiset/permutation conservation of all scanned elements. -/
  perm : st.allElems.Perm stripePrefix

private theorem flatMap_length_eq_sum {α β : Type*} (l : List α) (f : α → List β) :
    (l.flatMap f).length = (l.map fun a ↦ (f a).length).sum := by
  induction l with
  | nil => rfl
  | cons a tl ih => simp [List.flatMap_cons, ih]

private theorem flushed_elems_length {α : Type*} {k b : ℕ} (flushed : List (FullBlock α k b)) :
    (flushed.flatMap (·.elems)).length = b * flushed.length := by
  induction flushed with
  | nil => simp
  | cons blk tl ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, blk.length_eq, ih]
    ring

private theorem sum_finRange_eq_finset {k : ℕ} (f : Fin k → ℕ) :
    ((List.finRange k).map f).sum = ∑ c : Fin k, f c := by
  rw [← Fin.sum_univ_def]

/-- Exact element-count conservation identity: `b * flushed.length + ∑ c, (buffers c).length =
scanned`. -/
theorem localClassify_count_eq {α : Type*} {k b : ℕ} {cls : α → Fin k}
    {stripePrefix : List α} {st : LocalClassifyState α k b}
    (hinv : LocalClassifyInv cls stripePrefix st) :
    b * st.flushed.length + ∑ c : Fin k, (st.buffers c).length = st.scanned := by
  have hlen : st.allElems.length = stripePrefix.length := hinv.perm.length_eq
  rw [hinv.scanned_eq, ← hlen]
  unfold LocalClassifyState.allElems
  rw [List.length_append, flushed_elems_length, flatMap_length_eq_sum, sum_finRange_eq_finset]

/-- **Stripe Space Safety Theorem (`main.tex:292-293`)**:
Whenever any local buffer `c` is full (`(st.buffers c).length = b`), at least `b` more elements
have been scanned from the stripe than have been written back as flushed blocks, i.e.,
`b * (st.flushed.length + 1) ≤ st.scanned`. Hence flushing buffer `c` into the next block slot of
the local stripe can never overwrite unscanned elements. -/
theorem localClassify_flush_space_safety {α : Type*} {k b : ℕ} {cls : α → Fin k}
    {stripePrefix : List α} {st : LocalClassifyState α k b}
    (hinv : LocalClassifyInv cls stripePrefix st) {c : Fin k}
    (hfull : (st.buffers c).length = b) :
    b * (st.flushed.length + 1) ≤ st.scanned := by
  have hcnt := localClassify_count_eq hinv
  have hle : (st.buffers c).length ≤ ∑ j : Fin k, (st.buffers j).length :=
    Finset.single_le_sum (f := fun j ↦ (st.buffers j).length) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ c)
  rw [hfull] at hle
  linarith

private theorem flatMap_update_perm {α : Type*} {k : ℕ} (f : Fin k → List α)
    (c : Fin k) (v : List α) :
    ((List.finRange k).flatMap (fun j ↦ if j = c then v else f j) ++ f c).Perm
      ((List.finRange k).flatMap f ++ v) := by
  have hnodup : (List.finRange k).Nodup := List.nodup_finRange k
  have hmem : c ∈ List.finRange k := List.mem_finRange c
  suffices ∀ (L : List (Fin k)), L.Nodup → c ∈ L →
      (L.flatMap (fun j ↦ if j = c then v else f j) ++ f c).Perm (L.flatMap f ++ v) from
    this (List.finRange k) hnodup hmem
  intro L
  induction L with
  | nil => intro _ hc; simp at hc
  | cons a tl ih =>
    intro hnd hc
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.1 hc with rfl | hctl
    · have heq : tl.flatMap (fun j ↦ if j = c then v else f j) = tl.flatMap f := by
        apply List.flatMap_congr
        intro j hj
        have hja : j ≠ c := fun h ↦ hnd.1 (h ▸ hj)
        simp [hja]
      simp only [List.flatMap_cons, ↓reduceIte]
      rw [heq]
      refine List.perm_append_comm.trans ?_
      refine (List.Perm.append_left (f c) List.perm_append_comm).trans ?_
      rw [List.append_assoc]
    · have hac : a ≠ c := fun h ↦ hnd.1 (h ▸ hctl)
      simp only [List.flatMap_cons, hac, ↓reduceIte, List.append_assoc]
      exact List.Perm.append_left (f a) (ih hnd.2 hctl)

/-- Each `localClassifyStep` preserves `LocalClassifyInv` (provided `0 < b`). -/
theorem localClassifyStep_preserves_inv {α : Type*} {k b : ℕ} (hb : 0 < b)
    (cls : α → Fin k) {stripePrefix : List α} {st : LocalClassifyState α k b}
    (hinv : LocalClassifyInv cls stripePrefix st) (e : α) :
    LocalClassifyInv cls (stripePrefix ++ [e]) (localClassifyStep cls st e) := by
  set c := cls e
  unfold localClassifyStep
  dsimp only
  split_ifs with hfull
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [hinv.scanned_eq]
    · intro j
      dsimp only
      split_ifs with hj
      · simpa using Nat.succ_le_of_lt hb
      · exact hinv.buffer_le j
    · intro j x hx
      dsimp only at hx
      split_ifs at hx with hj
      · simp only [List.mem_singleton] at hx
        subst hx
        exact hj.symm
      · exact hinv.buffer_hom j x hx
    · intro blk hblk
      dsimp only at hblk
      rcases List.mem_append.1 hblk with h1 | h2
      · exact hinv.flushed_hom blk h1
      · simp only [List.mem_singleton] at h2
        subst h2
        intro x hx
        exact hinv.buffer_hom c x hx
    · unfold LocalClassifyState.allElems
      dsimp only
      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      set F := st.flushed.flatMap (·.elems)
      set B' := (List.finRange k).flatMap (fun j ↦ if j = c then [e] else st.buffers j)
      have hupd : (B' ++ st.buffers c).Perm ((List.finRange k).flatMap st.buffers ++ [e]) :=
        flatMap_update_perm st.buffers c [e]
      have h1 : ((F ++ st.buffers c) ++ B').Perm (F ++ (st.buffers c ++ B')) := by
        rw [List.append_assoc]
      have h2 : (F ++ (st.buffers c ++ B')).Perm (F ++ (B' ++ st.buffers c)) :=
        List.Perm.append_left F List.perm_append_comm
      have h3 : (F ++ (B' ++ st.buffers c)).Perm
          (F ++ ((List.finRange k).flatMap st.buffers ++ [e])) :=
        List.Perm.append_left F hupd
      have h4 : (F ++ ((List.finRange k).flatMap st.buffers ++ [e])).Perm
          (st.allElems ++ [e]) := by
        rw [← List.append_assoc]
        rfl
      exact ((h1.trans h2).trans h3).trans (h4.trans (hinv.perm.append_right [e]))
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [hinv.scanned_eq]
    · intro j
      dsimp only
      split_ifs with hj
      · have hle := hinv.buffer_le j
        rw [hj] at hle ⊢
        simp only [List.length_append, List.length_singleton]
        omega
      · exact hinv.buffer_le j
    · intro j x hx
      dsimp only at hx
      split_ifs at hx with hj
      · rcases List.mem_append.1 hx with h1 | h2
        · exact hinv.buffer_hom j x h1
        · simp only [List.mem_singleton] at h2
          subst h2
          exact hj.symm
      · exact hinv.buffer_hom j x hx
    · exact hinv.flushed_hom
    · unfold LocalClassifyState.allElems
      dsimp only
      set F := st.flushed.flatMap (·.elems)
      have hupd : ((List.finRange k).flatMap
            (fun j ↦ if j = c then st.buffers j ++ [e] else st.buffers j) ++ st.buffers c).Perm
            ((List.finRange k).flatMap st.buffers ++ (st.buffers c ++ [e])) := by
        have hcongr : (List.finRange k).flatMap
            (fun j ↦ if j = c then st.buffers j ++ [e] else st.buffers j) =
            (List.finRange k).flatMap
            (fun j ↦ if j = c then st.buffers c ++ [e] else st.buffers j) := by
          apply List.flatMap_congr
          intro j _
          split_ifs with hj
          · rw [hj]
          · rfl
        rw [hcongr]
        exact flatMap_update_perm st.buffers c (st.buffers c ++ [e])
      have hupd' : ((List.finRange k).flatMap
            (fun j ↦ if j = c then st.buffers j ++ [e] else st.buffers j)).Perm
            ((List.finRange k).flatMap st.buffers ++ [e]) := by
        have h1 : ((List.finRange k).flatMap
            (fun j ↦ if j = c then st.buffers j ++ [e] else st.buffers j) ++ st.buffers c).Perm
            (((List.finRange k).flatMap st.buffers ++ [e]) ++ st.buffers c) := by
          refine hupd.trans ?_
          refine (List.Perm.append_left _ List.perm_append_comm).trans ?_
          rw [← List.append_assoc]
        exact (List.perm_append_right_iff (st.buffers c)).1 h1
      have h2 : (F ++ (List.finRange k).flatMap
            (fun j ↦ if j = c then st.buffers j ++ [e] else st.buffers j)).Perm
          (st.allElems ++ [e]) := by
        refine (List.Perm.append_left F hupd').trans ?_
        rw [← List.append_assoc]
        rfl
      exact h2.trans (hinv.perm.append_right [e])

/-- **Postcondition of `localClassifyRun` (`main.tex:295-302`)**:
Running local classification over any stripe satisfies `LocalClassifyInv` (block homogeneity,
buffer capacity `≤ b`, and exact permutation conservation). -/
theorem localClassifyRun_spec {α : Type*} {k : ℕ} (b : ℕ) (hb : 0 < b) (cls : α → Fin k)
    (stripe : List α) :
    LocalClassifyInv cls stripe (localClassifyRun (b := b) cls stripe) := by
  have hinit : LocalClassifyInv cls [] (LocalClassifyState.init α k b) := by
    refine ⟨rfl, fun _ ↦ Nat.zero_le b, fun _ _ hx ↦ (List.not_mem_nil hx).elim,
      fun _ h ↦ (List.not_mem_nil h).elim, ?_⟩
    unfold LocalClassifyState.allElems LocalClassifyState.init
    simp only [List.flatMap_nil, List.nil_append]
    have hflat : (List.finRange k).flatMap (fun _ : Fin k ↦ ([] : List α)) = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro _ _
      rfl
    rw [hflat]
  have hgen : ∀ (xs acc : List α) (st : LocalClassifyState α k b),
      LocalClassifyInv cls acc st →
      LocalClassifyInv cls (acc ++ xs) (xs.foldl (localClassifyStep cls) st) := by
    intro xs
    induction xs with
    | nil => intro acc st h; simpa using h
    | cons e tl ih =>
      intro acc st h
      have hstep := localClassifyStep_preserves_inv hb cls h e
      simpa [List.foldl_cons, List.append_assoc] using ih (acc ++ [e]) _ hstep
  simpa [localClassifyRun] using hgen stripe [] _ hinit

private theorem countP_flatMap {α β : Type*} (p : β → Bool) (l : List α) (f : α → List β) :
    (l.flatMap f).countP p = (l.map fun a ↦ (f a).countP p).sum := by
  induction l with
  | nil => rfl
  | cons a tl ih => simp [List.flatMap_cons, List.countP_append, ih]

/-- **Per-bucket element count identity (`main.tex:298-299`)**:
For every bucket `c : Fin k`, the number of elements in `stripe` belonging to bucket `c` equals
`b * (# flushed blocks of bucket c) + (st.buffers c).length`. -/
theorem localClassify_bucket_count {α : Type*} {k b : ℕ} {cls : α → Fin k}
    {stripe : List α} {st : LocalClassifyState α k b}
    (hinv : LocalClassifyInv cls stripe st) (c : Fin k) :
    stripe.countP (fun x ↦ cls x == c) =
      b * st.flushed.countP (fun blk ↦ blk.bucket == c) + (st.buffers c).length := by
  have hperm := hinv.perm.countP_eq (fun x ↦ cls x == c)
  rw [← hperm]
  unfold LocalClassifyState.allElems
  rw [List.countP_append, countP_flatMap, countP_flatMap]
  have hflushed : (st.flushed.map fun blk ↦ blk.elems.countP (fun x ↦ cls x == c)).sum =
      b * st.flushed.countP (fun blk ↦ blk.bucket == c) := by
    have hfl := hinv.flushed_hom
    generalize st.flushed = fl at hfl ⊢
    induction fl with
    | nil => simp
    | cons blk tl ih =>
      have hblk_hom := hfl blk List.mem_cons_self
      have htl_hom : ∀ blk' ∈ tl, blk'.Homogeneous cls :=
        fun blk' h ↦ hfl blk' (List.mem_cons_of_mem blk h)
      have hblk_cnt : blk.elems.countP (fun x ↦ cls x == c) =
          if blk.bucket == c then b else 0 := by
        by_cases hbc : blk.bucket = c
        · simp only [hbc, beq_self_eq_true, ↓reduceIte]
          rw [List.countP_eq_length.2 (fun x hx ↦ by simp [hblk_hom x hx, hbc]), blk.length_eq]
        · have hbeq : (blk.bucket == c) = false := beq_false_of_ne hbc
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
          rw [List.countP_eq_zero]
          intro x hx
          simp [hblk_hom x hx, hbc]
      simp only [List.map_cons, List.sum_cons, List.countP_cons, hblk_cnt, ih htl_hom]
      split_ifs <;> ring
  have hbufs : ((List.finRange k).map fun j ↦ (st.buffers j).countP (fun x ↦ cls x == c)).sum =
      (st.buffers c).length := by
    rw [sum_finRange_eq_finset]
    rw [Finset.sum_eq_single c]
    · exact List.countP_eq_length.2 (fun x hx ↦ by simp [hinv.buffer_hom c x hx])
    · intro j _ hjc
      rw [List.countP_eq_zero]
      intro x hx
      simp [hinv.buffer_hom j x hx, hjc]
    · intro hc; exact (hc (Finset.mem_univ c)).elim
  rw [hflushed, hbufs]

/-- **Empty-block bound per stripe (`main.tex:301`, Appendix A `main.tex:682-690`)**:
In a stripe of `m * b` elements, at most `k` block slots remain empty after local classification
(since each of the `k` local buffers holds at most `b` elements). -/
theorem localClassify_empty_blocks_le_k {α : Type*} {k b m : ℕ} (hb : 0 < b)
    {cls : α → Fin k} {stripe : List α} {st : LocalClassifyState α k b}
    (hinv : LocalClassifyInv cls stripe st) (hlen : stripe.length = m * b) :
    m - st.flushed.length ≤ k := by
  have hcnt := localClassify_count_eq hinv
  rw [hinv.scanned_eq, hlen] at hcnt
  have hsum_le : ∑ c : Fin k, (st.buffers c).length ≤ k * b := by
    calc
      ∑ c : Fin k, (st.buffers c).length ≤ ∑ _ : Fin k, b :=
        Finset.sum_le_sum fun c _ ↦ hinv.buffer_le c
      _ = k * b := by simp
  have hmul : (m - st.flushed.length) * b ≤ k * b := by
    rw [Nat.sub_mul]
    have hcomm : b * st.flushed.length = st.flushed.length * b := Nat.mul_comm _ _
    omega
  exact Nat.le_of_mul_le_mul_right hmul hb

end Papers.arxiv_1705_02257
