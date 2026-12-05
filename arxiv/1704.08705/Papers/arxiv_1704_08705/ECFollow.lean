module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moses Ganardi, Markus Lohrey, "A universal
   tree balancing theorem", arXiv:1704.08705, https://arxiv.org/abs/1704.08705. Original paper
   copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1704_08705.ECRep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
# Tuple Address Arithmetic and Logarithmic-Depth Path Following in EC-Representation

Formalizes pure-FO `D`-tuple address-string arithmetic (`tupleIsZeroL`, `tupleEqL`, `tupleBitL`,
`tupleSuccL`, `tupleAddConstL`, `tupleAddL`, `tupleMulConstL`, `tupleEmbedFinL`,
`tupleHasDigitAtL`, `tupleHighBitL`, `isValidTupleAddrWithHighL`, `tupleAddrIsPrefixL`,
`tupleAddrIsChildL`) and `O(log n)`-length path following in EC-representation (`ecAtomicStepFOM`,
`ecFollowSliceFOM`, `ecFollowTupleFOM`) for `arXiv:1704.08705` (used by Lemmas 3.3, 3.6, and 3.8).
-/

public section

namespace Papers.arxiv_1704_08705

open FirstOrder Language Structure
open Cslib.Logic.FO.Ordered (lexEquiv lexRank lexRank_apply lexRank_lt)

/-! ### Pure `IsFO` `D`-tuple address arithmetic over any relational language `L` -/

section TupleAddrFO

variable {L : FirstOrder.Language}

/-- Pure `IsFO` formula asserting `lexRank x = 0` on `D`-tuples (valid for all `n ≥ 1`). -/
noncomputable def tupleIsZeroL {α : Type} (D : ℕ) (x : Fin D → α) : FOMFormula L α :=
  FOMFormula.iAnd fun i : Fin D => FOMFormula.isZero (x i)

theorem isFO_tupleIsZeroL {α : Type} (D : ℕ) (x : Fin D → α) :
    FOMFormula.IsFO (tupleIsZeroL (L := L) D x) :=
  FOMFormula.isFO_iAnd _ fun _ => FOMFormula.isFO_isZero _

theorem realize_tupleIsZeroL {n : ℕ} (hn : 0 < n) [L.Structure (Fin n)] {α : Type}
    (D : ℕ) (x : Fin D → α) (env : α → Fin n) :
    (tupleIsZeroL (L := L) D x).Realize env ↔ lexRank (fun i => env (x i)) = 0 := by
  have h0 : (tupleIsZeroL (L := L) D x).Realize env ↔ ∀ i : Fin D, (env (x i)).val = 0 := by
    simp [tupleIsZeroL]
  rw [h0]
  constructor
  · intro h; simp [lexRank_apply, h]
  · intro h i
    have hsum : ∑ j : Fin D, (env (x j)).val * n ^ j.rev.val = 0 := by
      simpa [lexRank_apply] using h
    have hterm : (env (x i)).val * n ^ i.rev.val = 0 :=
      Nat.eq_zero_of_le_zero (hsum ▸
        Finset.single_le_sum (f := fun j : Fin D => (env (x j)).val * n ^ j.rev.val)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    exact (Nat.mul_eq_zero.mp hterm).resolve_right (Nat.pos_iff_ne_zero.mp (Nat.pow_pos hn))

/-- Pure `IsFO` formula asserting `x = y` componentwise on `D`-tuples. -/
noncomputable def tupleEqL {α : Type} (D : ℕ) (x y : Fin D → α) : FOMFormula L α :=
  FOMFormula.iAnd fun i : Fin D => FOMFormula.eq (x i) (y i)

theorem isFO_tupleEqL {α : Type} (D : ℕ) (x y : Fin D → α) :
    FOMFormula.IsFO (tupleEqL (L := L) D x y) :=
  FOMFormula.isFO_iAnd _ fun _ => FOMFormula.isFO_eq _ _

theorem realize_tupleEqL {n : ℕ} [L.Structure (Fin n)] {α : Type}
    (D : ℕ) (x y : Fin D → α) (env : α → Fin n) :
    (tupleEqL (L := L) D x y).Realize env ↔
      lexRank (fun i => env (x i)) = lexRank (fun i => env (y i)) := by
  simp only [tupleEqL, FOMFormula.realize_iAnd, FOMFormula.realize_eq]
  constructor
  · intro h; exact congrArg lexRank (funext h)
  · intro h i
    have hfeq : (fun j => env (x j)) = (fun j => env (y j)) :=
      lexEquiv.injective (Fin.ext h)
    exact congrFun hfeq i

/-- Pure `IsFO` formula asserting `lexRank y = lexRank x + 1` on `D`-tuples (`n ≥ 1`). -/
noncomputable def tupleSuccL {α : Type} (D : ℕ) (x y : Fin D → α) : FOMFormula L α :=
  (liftEmpty (L := L) (tupleSuccFOM D)).relabel (Sum.elim x y)

theorem isFO_tupleSuccL {α : Type} (D : ℕ) (x y : Fin D → α) :
    FOMFormula.IsFO (tupleSuccL (L := L) D x y) :=
  FOMFormula.isFO_relabel _ _ (isFO_liftEmpty _ (isFO_tupleSuccFOM D))

theorem realize_tupleSuccL {n : ℕ} [L.Structure (Fin n)] {α : Type}
    (D : ℕ) (x y : Fin D → α) (env : α → Fin n) :
    (tupleSuccL (L := L) D x y).Realize env ↔
      lexRank (fun i => env (y i)) = lexRank (fun i => env (x i)) + 1 := by
  unfold tupleSuccL
  rw [FOMFormula.realize_relabel, realize_liftEmpty]
  have hcomp : env ∘ Sum.elim x y = Sum.elim (fun i => env (x i)) (fun i => env (y i)) := by
    funext z; cases z <;> rfl
  rw [hcomp, realize_tupleSuccFOM]

/-- Pure `IsFO` formula asserting `lexRank y = lexRank x + c` for constant `c : ℕ` (`n ≥ 1`). -/
noncomputable def tupleAddConstL {α : Type} (D : ℕ) :
    ℕ → (Fin D → α) → (Fin D → α) → FOMFormula L α
  | 0, x, y => tupleEqL D x y
  | c + 1, x, y =>
      FOMFormula.exs D (FOMFormula.and
        (tupleAddConstL D c (fun i => .inl (x i)) Sum.inr)
        (tupleSuccL D Sum.inr (fun i => .inl (y i))))

theorem isFO_tupleAddConstL {α : Type} (D : ℕ) :
    ∀ (c : ℕ) (x y : Fin D → α), FOMFormula.IsFO (tupleAddConstL (L := L) D c x y)
  | 0, x, y => isFO_tupleEqL D x y
  | c + 1, _, _ =>
      FOMFormula.isFO_exs D _ ⟨isFO_tupleAddConstL D c _ _, isFO_tupleSuccL D _ _⟩

theorem realize_tupleAddConstL {n : ℕ} [L.Structure (Fin n)] {α : Type} (D : ℕ) :
    ∀ (c : ℕ) (x y : Fin D → α) (env : α → Fin n),
      (tupleAddConstL (L := L) D c x y).Realize env ↔
        lexRank (fun i => env (y i)) = lexRank (fun i => env (x i)) + c
  | 0, x, y, env => by
      simp only [tupleAddConstL, realize_tupleEqL, add_zero, eq_comm]
  | c + 1, x, y, env => by
      simp only [tupleAddConstL, FOMFormula.realize_exs, FOMFormula.realize_and,
        realize_tupleAddConstL D c, realize_tupleSuccL, Sum.elim_inl, Sum.elim_inr]
      constructor
      · rintro ⟨z, h1, h2⟩; omega
      · intro hy
        have hlt : lexRank (fun i => env (x i)) + c < n ^ D := by
          have := lexRank_lt (fun i => env (y i)); omega
        let z : Fin D → Fin n := lexEquiv.symm ⟨lexRank (fun i => env (x i)) + c, hlt⟩
        have hz : lexRank z = lexRank (fun i => env (x i)) + c :=
          congrArg Fin.val (lexEquiv.apply_symm_apply _)
        refine ⟨z, hz, ?_⟩
        change lexRank (fun i => env (y i)) = lexRank z + 1
        omega

/-- Pure `IsFO` formula asserting `lexRank x + lexRank y = lexRank z` for ALL `n ≥ 1`. -/
noncomputable def tupleAddL {α : Type} (D : ℕ) (x y z : Fin D → α) : FOMFormula L α :=
  FOMFormula.or
    (FOMFormula.and FOMFormula.isSingleton FOMFormula.top)
    (FOMFormula.and (FOMFormula.not FOMFormula.isSingleton)
      ((liftEmpty (L := L) (tupleAddFOM D)).relabel (Sum.elim (Sum.elim x y) z)))

theorem isFO_tupleAddL {α : Type} (D : ℕ) (x y z : Fin D → α) :
    FOMFormula.IsFO (tupleAddL (L := L) D x y z) :=
  ⟨⟨FOMFormula.isFO_isSingleton, FOMFormula.isFO_top⟩,
    ⟨FOMFormula.isFO_isSingleton,
      FOMFormula.isFO_relabel _ _ (isFO_liftEmpty _ (isFO_tupleAddFOM D))⟩⟩

theorem realize_tupleAddL {n : ℕ} (hn : 0 < n) [L.Structure (Fin n)] {α : Type}
    (D : ℕ) (x y z : Fin D → α) (env : α → Fin n) :
    (tupleAddL (L := L) D x y z).Realize env ↔
      lexRank (fun i => env (x i)) + lexRank (fun i => env (y i)) =
        lexRank (fun i => env (z i)) := by
  unfold tupleAddL
  simp only [FOMFormula.realize_or, FOMFormula.realize_and, FOMFormula.realize_not,
    FOMFormula.realize_top, FOMFormula.realize_isSingleton hn, FOMFormula.realize_relabel,
    realize_liftEmpty]
  by_cases hn1 : n = 1
  · subst hn1
    have h0 : ∀ t : Fin D → Fin 1, lexRank t = 0 := fun t =>
      Nat.lt_one_iff.mp (by simpa using lexRank_lt t)
    simp [h0]
  · have hn2 : 2 ≤ n := by omega
    have hcomp : env ∘ Sum.elim (Sum.elim x y) z =
        Sum.elim (Sum.elim (fun i => env (x i)) (fun i => env (y i))) (fun i => env (z i)) := by
      funext w; rcases w with (w | w) | w <;> rfl
    simp only [hn1, false_and, not_false_eq_true, true_and, false_or, hcomp,
      realize_tupleAddFOM hn2]

/-- Pure `IsFO` formula asserting `lexRank y = c * lexRank x` for ALL `n ≥ 1`. -/
noncomputable def tupleMulConstL {α : Type} (D c : ℕ) (x y : Fin D → α) : FOMFormula L α :=
  FOMFormula.or
    (FOMFormula.and FOMFormula.isSingleton FOMFormula.top)
    (FOMFormula.and (FOMFormula.not FOMFormula.isSingleton)
      ((liftEmpty (L := L) (tupleMulConstFOM D c)).relabel (Sum.elim x y)))

theorem isFO_tupleMulConstL {α : Type} (D c : ℕ) (x y : Fin D → α) :
    FOMFormula.IsFO (tupleMulConstL (L := L) D c x y) :=
  ⟨⟨FOMFormula.isFO_isSingleton, FOMFormula.isFO_top⟩,
    ⟨FOMFormula.isFO_isSingleton,
      FOMFormula.isFO_relabel _ _ (isFO_liftEmpty _ (isFO_tupleMulConstFOM D c))⟩⟩

theorem realize_tupleMulConstL {n : ℕ} (hn : 0 < n) [L.Structure (Fin n)] {α : Type}
    (D c : ℕ) (x y : Fin D → α) (env : α → Fin n) :
    (tupleMulConstL (L := L) D c x y).Realize env ↔
      lexRank (fun i => env (y i)) = c * lexRank (fun i => env (x i)) := by
  unfold tupleMulConstL
  simp only [FOMFormula.realize_or, FOMFormula.realize_and, FOMFormula.realize_not,
    FOMFormula.realize_top, FOMFormula.realize_isSingleton hn, FOMFormula.realize_relabel,
    realize_liftEmpty]
  by_cases hn1 : n = 1
  · subst hn1
    have h0 : ∀ t : Fin D → Fin 1, lexRank t = 0 := fun t =>
      Nat.lt_one_iff.mp (by simpa using lexRank_lt t)
    simp [h0]
  · have hn2 : 2 ≤ n := by omega
    have hcomp : env ∘ Sum.elim x y = Sum.elim (fun i => env (x i)) (fun i => env (y i)) := by
      funext w; cases w <;> rfl
    simp only [hn1, false_and, not_false_eq_true, true_and, false_or, hcomp,
      realize_tupleMulConstFOM hn2]

/-- Pure `IsFO` formula asserting that the `D`-tuple `x` encodes the single element `a : Fin n`,
i.e., `lexRank x = (env a).val` (valid for all `D ≥ 1`, `n ≥ 1`). -/
noncomputable def tupleEmbedFinL {α : Type} (D : ℕ) (a : α) (x : Fin D → α) : FOMFormula L α :=
  FOMFormula.iAnd fun i : Fin D =>
    if i.rev.val = 0 then FOMFormula.eq (x i) a else FOMFormula.isZero (x i)

theorem isFO_tupleEmbedFinL {α : Type} (D : ℕ) (a : α) (x : Fin D → α) :
    FOMFormula.IsFO (tupleEmbedFinL (L := L) D a x) :=
  FOMFormula.isFO_iAnd _ fun i => by split_ifs <;> simp

theorem realize_tupleEmbedFinL {n : ℕ} (hn : 0 < n) [L.Structure (Fin n)] {α : Type}
    {D : ℕ} (hD : 0 < D) (a : α) (x : Fin D → α) (env : α → Fin n) :
    (tupleEmbedFinL (L := L) D a x).Realize env ↔ lexRank (fun i => env (x i)) = (env a).val := by
  let i₀ : Fin D := (⟨0, hD⟩ : Fin D).rev
  have hi₀ : i₀.rev.val = 0 := by simp [i₀]
  have hi₀_sub : D - (i₀.val + 1) = 0 := by simpa [Fin.val_rev] using hi₀
  let target : Fin D → Fin n := fun i => if i = i₀ then env a else ⟨0, hn⟩
  have htarget : lexRank target = (env a).val := by
    rw [lexRank_apply, Finset.sum_eq_single i₀]
    · simp [target, Fin.val_rev, hi₀_sub]
    · intro i _ hne; simp [target, hne]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  simp only [tupleEmbedFinL, FOMFormula.realize_iAnd]
  constructor
  · intro h
    have heq : (fun i => env (x i)) = target := funext fun i => by
      by_cases hi : i = i₀
      · subst hi
        have := h i₀; simp only [hi₀, ↓reduceIte, FOMFormula.realize_eq] at this
        simpa [target] using this
      · have hne : i.rev.val ≠ 0 := fun hz => hi (by
          have : i.rev = ⟨0, hD⟩ := Fin.ext hz
          simpa [i₀] using congrArg Fin.rev this)
        have := h i; simp only [hne, ↓reduceIte, FOMFormula.realize_isZero] at this
        exact Fin.ext (by simpa [target, hi] using this)
    rw [heq, htarget]
  · intro hlr i
    have heq : (fun j => env (x j)) = target :=
      lexEquiv.injective (Fin.ext (hlr.trans htarget.symm))
    have hi_eq := congrFun heq i
    by_cases hi : i.rev.val = 0
    · have hii₀ : i = i₀ := by
        have : i.rev = ⟨0, hD⟩ := Fin.ext hi
        simpa [i₀] using congrArg Fin.rev this
      simp only [hi, ↓reduceIte, FOMFormula.realize_eq]
      simpa [target, hii₀] using hi_eq
    · have hine : i ≠ i₀ := fun h => hi (h ▸ hi₀)
      simp only [hi, ↓reduceIte, FOMFormula.realize_isZero]
      simp [hi_eq, target, hine]

variable [L.IsRelational]

/-- Pure `IsFO` bit test `(lexRank x).testBit (lexRank p) = true` over any language `L`
(`n ≥ 1`). -/
noncomputable def tupleBitL {α : Type} (D : ℕ) (x p : Fin D → α) : FOMFormula L α :=
  (FOMFormula.tupleBitFOM (L := L) D).relabel fun q => if q.1 = 0 then x q.2 else p q.2

theorem isFO_tupleBitL {α : Type} (D : ℕ) (x p : Fin D → α) :
    FOMFormula.IsFO (tupleBitL (L := L) D x p) :=
  FOMFormula.isFO_relabel _ _ (FOMFormula.isFO_tupleBitFOM D)

theorem realize_tupleBitL {n : ℕ} (hn : 0 < n) [L.Structure (Fin n)] {α : Type}
    (D : ℕ) (x p : Fin D → α) (env : α → Fin n) :
    (tupleBitL (L := L) D x p).Realize env ↔
      (lexRank (fun i => env (x i))).testBit (lexRank (fun i => env (p i))) = true := by
  unfold tupleBitL
  rw [FOMFormula.realize_relabel, FOMFormula.realize_tupleBitFOM hn]
  rfl

/-- Pure `IsFO` formula asserting that the `bitWidth k` bits of `lexRank x` starting at `lexRank jb`
equal `d : Fin k`. -/
noncomputable def tupleHasDigitAtL {α : Type} (k D : ℕ) (d : Fin k) (x jb : Fin D → α) :
    FOMFormula L α :=
  FOMFormula.iAnd fun t : Fin (bitWidth k) =>
    FOMFormula.exs D (FOMFormula.and
      (tupleAddConstL D t.val (fun i => .inl (jb i)) Sum.inr)
      (if d.val.testBit t.val then tupleBitL D (fun i => .inl (x i)) Sum.inr
       else FOMFormula.not (tupleBitL D (fun i => .inl (x i)) Sum.inr)))

theorem isFO_tupleHasDigitAtL {α : Type} (k D : ℕ) (d : Fin k) (x jb : Fin D → α) :
    FOMFormula.IsFO (tupleHasDigitAtL (L := L) k D d x jb) :=
  FOMFormula.isFO_iAnd _ fun t =>
    FOMFormula.isFO_exs D _ ⟨isFO_tupleAddConstL D t.val _ _, by
      split_ifs
      · exact isFO_tupleBitL D _ _
      · exact isFO_tupleBitL D _ _⟩

theorem realize_tupleHasDigitAtL {n : ℕ} (hn : 0 < n) [L.Structure (Fin n)] {α : Type}
    (k D : ℕ) (d : Fin k) (x jb : Fin D → α) (env : α → Fin n)
    (hbd : lexRank (fun i => env (jb i)) + bitWidth k ≤ n ^ D) :
    (tupleHasDigitAtL (L := L) k D d x jb).Realize env ↔
      ∀ t : ℕ, t < bitWidth k →
        (lexRank (fun i => env (x i))).testBit (lexRank (fun i => env (jb i)) + t) =
          d.val.testBit t := by
  simp only [tupleHasDigitAtL, FOMFormula.realize_iAnd, FOMFormula.realize_exs,
    FOMFormula.realize_and, realize_tupleAddConstL, Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro h t ht
    obtain ⟨pos, hpos, hb⟩ := h ⟨t, ht⟩
    rw [← hpos]
    cases hdt : d.val.testBit t
    · simp only [hdt, Bool.false_eq_true, ↓reduceIte, FOMFormula.realize_not,
        realize_tupleBitL hn, Sum.elim_inl, Sum.elim_inr] at hb
      exact Bool.eq_false_iff.mpr hb
    · simp only [hdt, ↓reduceIte, realize_tupleBitL hn, Sum.elim_inl, Sum.elim_inr] at hb
      exact hb
  · intro h t
    have hlt : lexRank (fun i => env (jb i)) + t.val < n ^ D := by have := t.isLt; omega
    let pos : Fin D → Fin n := lexEquiv.symm ⟨lexRank (fun i => env (jb i)) + t.val, hlt⟩
    have hpos : lexRank pos = lexRank (fun i => env (jb i)) + t.val :=
      congrArg Fin.val (lexEquiv.apply_symm_apply _)
    refine ⟨pos, hpos, ?_⟩
    have ht := h t.val t.isLt
    cases hdt : d.val.testBit t.val
    · simp only [Bool.false_eq_true, ↓reduceIte, FOMFormula.realize_not,
        realize_tupleBitL hn, Sum.elim_inl, Sum.elim_inr]
      rw [hpos, ht, hdt]; simp
    · simp only [↓reduceIte, realize_tupleBitL hn, Sum.elim_inl, Sum.elim_inr]
      rw [hpos, ht, hdt]

/-- Pure `IsFO` formula asserting that `lexRank h = Nat.log 2 (lexRank x)` (highest set bit of a
positive `D`-tuple `x`), valid for all `n ≥ 1`. -/
noncomputable def tupleHighBitL {α : Type} (D : ℕ) (x h : Fin D → α) : FOMFormula L α :=
  FOMFormula.and (tupleBitL D x h)
    (FOMFormula.alls D (FOMFormula.imp
      (FOMFormula.tupleLt (fun i => .inl (h i)) Sum.inr)
      (FOMFormula.not (tupleBitL D (fun i => .inl (x i)) Sum.inr))))

theorem isFO_tupleHighBitL {α : Type} (D : ℕ) (x h : Fin D → α) :
    FOMFormula.IsFO (tupleHighBitL (L := L) D x h) :=
  ⟨isFO_tupleBitL D x h,
    FOMFormula.isFO_alls D _ ⟨FOMFormula.isFO_tupleLt _ _, isFO_tupleBitL D _ _⟩⟩

theorem realize_tupleHighBitL {n : ℕ} (hn : 0 < n) [L.Structure (Fin n)] {α : Type}
    (D : ℕ) (x h : Fin D → α) (env : α → Fin n) :
    (tupleHighBitL (L := L) D x h).Realize env ↔
      2 ^ lexRank (fun i => env (h i)) ≤ lexRank (fun i => env (x i)) ∧
      lexRank (fun i => env (x i)) < 2 ^ (lexRank (fun i => env (h i)) + 1) := by
  simp only [tupleHighBitL, FOMFormula.realize_and, realize_tupleBitL hn, FOMFormula.realize_alls,
    FOMFormula.realize_imp, FOMFormula.realize_tupleLt, FOMFormula.realize_not,
    Sum.elim_inl, Sum.elim_inr]
  set xv := lexRank (fun i => env (x i))
  set hv := lexRank (fun i => env (h i))
  constructor
  · rintro ⟨hbit, hnone⟩
    have hge : 2 ^ hv ≤ xv := by
      by_contra hlt; push Not at hlt
      rw [testBit_eq_false_of_lt hlt] at hbit; cases hbit
    have hlt : xv < 2 ^ (hv + 1) := by
      by_contra hge2; push Not at hge2
      have hxv_pos : 0 < xv := lt_of_lt_of_le (Nat.pow_pos (by decide)) hge2
      set m := Nat.log 2 xv
      have hm_ge : hv + 1 ≤ m := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hge2
      have hm_lt : m < n ^ D := by
        have h1 : 2 ^ m ≤ xv := Nat.pow_log_le_self 2 (by omega)
        have h2 : m < 2 ^ m := Nat.lt_two_pow_self
        have h3 : xv < n ^ D := lexRank_lt _
        omega
      let p : Fin D → Fin n := lexEquiv.symm ⟨m, hm_lt⟩
      have hp : lexRank p = m := congrArg Fin.val (lexEquiv.apply_symm_apply _)
      have hbitm : xv.testBit m = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have h1 : 2 ^ m ≤ xv := Nat.pow_log_le_self 2 (by omega)
        have h2 : xv < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) xv
        rw [pow_succ, mul_two] at h2
        have hdiv : xv / 2 ^ m = 1 :=
          Nat.div_eq_of_lt_le (by simpa using h1) (by simpa [two_mul] using h2)
        simp [hdiv]
      exact hnone p (by change hv < lexRank p; omega)
        (by change xv.testBit (lexRank p) = true; rw [hp]; exact hbitm)
    exact ⟨hge, hlt⟩
  · rintro ⟨hge, hlt⟩
    refine ⟨?_, fun p hp hbit => ?_⟩
    · rw [Nat.testBit_eq_decide_div_mod_eq]
      rw [pow_succ, mul_two] at hlt
      have hdiv : xv / 2 ^ hv = 1 :=
        Nat.div_eq_of_lt_le (by simpa using hge) (by simpa [two_mul] using hlt)
      simp [hdiv]
    · have hle : 2 ^ (hv + 1) ≤ 2 ^ lexRank p := Nat.pow_le_pow_right (by decide) hp
      rw [testBit_eq_false_of_lt (lt_of_lt_of_le hlt hle)] at hbit; cases hbit

/-- Pure `IsFO` formula asserting that `x` encodes a valid (possibly empty) address string
`ρ ∈ (Fin k)*` with bit-length `lexRank h = |ρ| · bitWidth k`. -/
noncomputable def isValidTupleAddrWithHighL {α : Type} (k D : ℕ) (x h : Fin D → α) :
    FOMFormula L α :=
  FOMFormula.or
    (FOMFormula.and (tupleIsZeroL D x) (tupleIsZeroL D h))
    (FOMFormula.and (FOMFormula.not (tupleIsZeroL D x))
      (FOMFormula.and (tupleHighBitL D x h)
        (FOMFormula.and (FOMFormula.not (tupleIsZeroL D h))
          (FOMFormula.and
            (FOMFormula.exs D (tupleMulConstL D (bitWidth k) Sum.inr (fun i => .inl (h i))))
            (FOMFormula.alls D (FOMFormula.imp
              (FOMFormula.and (FOMFormula.tupleLt Sum.inr (fun i => .inl (h i)))
                (FOMFormula.exs D (tupleMulConstL D (bitWidth k) Sum.inr (fun i => .inl (.inr i)))))
              (FOMFormula.iOr fun d : Fin k =>
                tupleHasDigitAtL k D d (fun i => .inl (x i)) Sum.inr)))))))

theorem isFO_isValidTupleAddrWithHighL {α : Type} (k D : ℕ) (x h : Fin D → α) :
    FOMFormula.IsFO (isValidTupleAddrWithHighL (L := L) k D x h) :=
  ⟨⟨isFO_tupleIsZeroL D x, isFO_tupleIsZeroL D h⟩,
    ⟨isFO_tupleIsZeroL D x,
      ⟨isFO_tupleHighBitL D x h,
        ⟨isFO_tupleIsZeroL D h,
          ⟨FOMFormula.isFO_exs D _ (isFO_tupleMulConstL D _ _ _),
            FOMFormula.isFO_alls D _
              ⟨⟨FOMFormula.isFO_tupleLt _ _, FOMFormula.isFO_exs D _ (isFO_tupleMulConstL D _ _ _)⟩,
                FOMFormula.isFO_iOr _ fun d => isFO_tupleHasDigitAtL k D d _ _⟩⟩⟩⟩⟩⟩

theorem realize_isValidTupleAddrWithHighL {n : ℕ} (hn : 0 < n) [L.Structure (Fin n)] {α : Type}
    (k D : ℕ) (x h : Fin D → α) (env : α → Fin n) :
    (isValidTupleAddrWithHighL (L := L) k D x h).Realize env ↔
      ∃ ρ : List (Fin k),
        addrCode k ρ = lexRank (fun i => env (x i)) ∧
        lexRank (fun i => env (h i)) = ρ.length * bitWidth k := by
  have hb := bitWidth_pos k
  simp only [isValidTupleAddrWithHighL, FOMFormula.realize_or, FOMFormula.realize_and,
    FOMFormula.realize_not, realize_tupleIsZeroL hn, realize_tupleHighBitL hn,
    FOMFormula.realize_exs, realize_tupleMulConstL hn, FOMFormula.realize_alls,
    FOMFormula.realize_imp, FOMFormula.realize_tupleLt, FOMFormula.realize_iOr,
    Sum.elim_inl, Sum.elim_inr]
  set xv := lexRank (fun i => env (x i))
  set hv := lexRank (fun i => env (h i))
  constructor
  · rintro (⟨hx0, hh0⟩ | ⟨hx0, hhi, hh0, ⟨q, hq⟩, hdig⟩)
    · exact ⟨[], hx0.symm, by simp [hh0]⟩
    · change hv = bitWidth k * lexRank q at hq
      have hmod : hv % bitWidth k = 0 := by rw [hq]; exact Nat.mul_mod_right _ _
      have hdiv_eq : hv / bitWidth k = lexRank q := by
        rw [hq, mul_comm]; exact Nat.mul_div_cancel _ hb
      have hdig' : ∀ j : ℕ, j < hv / bitWidth k →
          ∃ d : Fin k, ∀ t : ℕ, t < bitWidth k →
            xv.testBit (j * bitWidth k + t) = d.val.testBit t := by
        intro j hj
        have hj_lt_q : j < lexRank q := hdiv_eq ▸ hj
        have hjb_lt_h : j * bitWidth k < hv := by
          have : (j + 1) * bitWidth k ≤ lexRank q * bitWidth k := Nat.mul_le_mul_right _ hj_lt_q
          rw [Nat.add_mul, one_mul] at this; rw [hq, mul_comm (bitWidth k)]; omega
        have hjb_lt : j * bitWidth k < n ^ D := lt_trans hjb_lt_h (lexRank_lt _)
        let jb : Fin D → Fin n := lexEquiv.symm ⟨j * bitWidth k, hjb_lt⟩
        have hjb : lexRank jb = j * bitWidth k := congrArg Fin.val (lexEquiv.apply_symm_apply _)
        have hj_lt_nD : j < n ^ D :=
          lt_of_le_of_lt (Nat.le_mul_of_pos_right j hb) hjb_lt
        let jq : Fin D → Fin n := lexEquiv.symm ⟨j, hj_lt_nD⟩
        have hjq : lexRank jq = j := congrArg Fin.val (lexEquiv.apply_symm_apply _)
        obtain ⟨d, hd⟩ := hdig jb
          ⟨by change lexRank jb < hv; omega,
           ⟨jq, by change lexRank jb = bitWidth k * lexRank jq; rw [hjb, hjq, mul_comm]⟩⟩
        have hjb_bd : lexRank jb + bitWidth k ≤ n ^ D := by
          have : (j + 1) * bitWidth k ≤ hv := by
            have := Nat.mul_le_mul_right (bitWidth k) hj_lt_q
            rw [hq, mul_comm (bitWidth k)]; exact this
          rw [Nat.add_mul, one_mul] at this
          have := lexRank_lt (fun i => env (h i)); omega
        refine ⟨d, ?_⟩
        have hbits := (realize_tupleHasDigitAtL hn k D d (fun i => .inl (x i)) Sum.inr
          (Sum.elim env jb) hjb_bd).mp hd
        simpa only [Sum.elim_inl, Sum.elim_inr, hjb] using hbits
      obtain ⟨ρ, hlen, hcode⟩ := exists_addrCode_of_bits hhi (by omega) hmod hdig'
      exact ⟨ρ, hcode, by rw [hlen, hdiv_eq, hq, mul_comm]⟩
  · rintro ⟨ρ, hcode, hh⟩
    by_cases hρ : ρ = []
    · subst hρ; left; exact ⟨hcode.symm, by simpa using hh⟩
    · right
      have hpos := addrCode_pos_of_ne_nil hρ
      have hlen_pos : 0 < ρ.length := List.length_pos_iff.mpr hρ
      have hbounds := addrCode_bounds hρ
      have hq_lt : ρ.length < n ^ D :=
        lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hb) (hh ▸ lexRank_lt _)
      let q : Fin D → Fin n := lexEquiv.symm ⟨ρ.length, hq_lt⟩
      have hq : lexRank q = ρ.length := congrArg Fin.val (lexEquiv.apply_symm_apply _)
      refine ⟨by omega,
        ⟨by rw [← hcode, hh]; exact hbounds.1, by rw [← hcode, hh]; exact hbounds.2⟩,
        by have := Nat.mul_pos hlen_pos hb; omega,
        ⟨q, by change hv = bitWidth k * lexRank q; rw [hh, hq, mul_comm]⟩, ?_⟩
      intro jb ⟨hjb_lt, jq, hjq⟩
      change lexRank jb < hv at hjb_lt
      change lexRank jb = bitWidth k * lexRank jq at hjq
      have hj_lt : lexRank jq < ρ.length := by
        by_contra hge; push Not at hge
        have : ρ.length * bitWidth k ≤ lexRank jq * bitWidth k := Nat.mul_le_mul_right _ hge
        rw [mul_comm] at hjq; omega
      have hjb_bd : lexRank jb + bitWidth k ≤ n ^ D := by
        have : (lexRank jq + 1) * bitWidth k ≤ ρ.length * bitWidth k :=
          Nat.mul_le_mul_right _ hj_lt
        rw [Nat.add_mul, one_mul, mul_comm (lexRank jq)] at this
        have := lexRank_lt (fun i => env (h i)); omega
      refine ⟨ρ[lexRank jq]'hj_lt, ?_⟩
      rw [realize_tupleHasDigitAtL hn k D _ (fun i => .inl (x i)) Sum.inr (Sum.elim env jb)
        (by simpa only [Sum.elim_inr] using hjb_bd)]
      intro t ht
      simp only [Sum.elim_inl, Sum.elim_inr]
      change xv.testBit (lexRank jb + t) = _
      rw [hjq, mul_comm (bitWidth k), ← hcode]
      exact addrCode_testBit_lt (k := k) (ρ := ρ) ⟨lexRank jq, hj_lt⟩ ht

/-- Pure `IsFO` formula asserting that the valid address code `(x, hx)` is a prefix of `(y, hy)`. -/
noncomputable def tupleAddrIsPrefixL {α : Type} (D : ℕ) (x hx y hy : Fin D → α) : FOMFormula L α :=
  FOMFormula.or (tupleIsZeroL D x)
    (FOMFormula.and (FOMFormula.tupleLe hx hy)
      (FOMFormula.alls D (FOMFormula.imp
        (FOMFormula.tupleLt Sum.inr (fun i => .inl (hx i)))
        (FOMFormula.iff
          (tupleBitL D (fun i => .inl (x i)) Sum.inr)
          (tupleBitL D (fun i => .inl (y i)) Sum.inr)))))

theorem isFO_tupleAddrIsPrefixL {α : Type} (D : ℕ) (x hx y hy : Fin D → α) :
    FOMFormula.IsFO (tupleAddrIsPrefixL (L := L) D x hx y hy) :=
  ⟨isFO_tupleIsZeroL D x,
    ⟨FOMFormula.isFO_tupleLe hx hy,
      FOMFormula.isFO_alls D _
        ⟨FOMFormula.isFO_tupleLt _ _,
          ⟨⟨isFO_tupleBitL D _ _, isFO_tupleBitL D _ _⟩,
            ⟨isFO_tupleBitL D _ _, isFO_tupleBitL D _ _⟩⟩⟩⟩⟩

theorem realize_tupleAddrIsPrefixL {n : ℕ} (hn : 0 < n) [L.Structure (Fin n)] {α : Type}
    (k D : ℕ) (x hx y hy : Fin D → α) (env : α → Fin n)
    {ρ₁ ρ₂ : List (Fin k)}
    (hx_code : addrCode k ρ₁ = lexRank (fun i => env (x i)))
    (hhx : lexRank (fun i => env (hx i)) = ρ₁.length * bitWidth k)
    (hy_code : addrCode k ρ₂ = lexRank (fun i => env (y i)))
    (hhy : lexRank (fun i => env (hy i)) = ρ₂.length * bitWidth k) :
    (tupleAddrIsPrefixL (L := L) D x hx y hy).Realize env ↔ ρ₁ <+: ρ₂ := by
  have hb := bitWidth_pos k
  simp only [tupleAddrIsPrefixL, FOMFormula.realize_or, FOMFormula.realize_and,
    realize_tupleIsZeroL hn, FOMFormula.realize_tupleLe, FOMFormula.realize_alls,
    FOMFormula.realize_imp, FOMFormula.realize_tupleLt, FOMFormula.realize_iff,
    realize_tupleBitL hn, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro (hx0 | ⟨hle, hbits⟩)
    · have : ρ₁ = [] := addrCode_eq_zero_iff.mp (hx_code.trans hx0)
      subst this; exact List.nil_prefix
    · have hlen : ρ₁.length ≤ ρ₂.length := by
        rw [hhx, hhy] at hle; exact Nat.le_of_mul_le_mul_right hle hb
      rw [List.prefix_iff_eq_take]
      refine List.ext_getElem (by rw [List.length_take, Nat.min_eq_left hlen]) fun j hj1 hj2 => ?_
      rw [List.getElem_take]
      apply Fin.ext
      refine Nat.eq_of_testBit_eq fun t => ?_
      by_cases ht : t < bitWidth k
      · have hp_lt : j * bitWidth k + t < ρ₁.length * bitWidth k := by
          have : (j + 1) * bitWidth k ≤ ρ₁.length * bitWidth k := Nat.mul_le_mul_right _ hj1
          rw [Nat.add_mul, one_mul] at this; omega
        have hp_lt_nD : j * bitWidth k + t < n ^ D := lt_trans (hhx ▸ hp_lt) (lexRank_lt _)
        let pt : Fin D → Fin n := lexEquiv.symm ⟨j * bitWidth k + t, hp_lt_nD⟩
        have hpt : lexRank pt = j * bitWidth k + t := congrArg Fin.val (lexEquiv.apply_symm_apply _)
        have hiff := hbits pt (by change lexRank pt < lexRank (fun i => env (hx i)); omega)
        rw [hpt, ← hx_code, ← hy_code,
          addrCode_testBit_lt (k := k) (ρ := ρ₁) ⟨j, hj1⟩ ht,
          addrCode_testBit_lt (k := k) (ρ := ρ₂) ⟨j, lt_of_lt_of_le hj1 hlen⟩ ht] at hiff
        exact Bool.eq_iff_iff.mpr hiff
      · have h1 : (ρ₁[j]'hj1).val < 2 ^ t :=
          lt_of_lt_of_le (fin_lt_two_pow_bitWidth _) (Nat.pow_le_pow_right (by decide) (by omega))
        have h2 : (ρ₂[j]'(lt_of_lt_of_le hj1 hlen)).val < 2 ^ t :=
          lt_of_lt_of_le (fin_lt_two_pow_bitWidth _) (Nat.pow_le_pow_right (by decide) (by omega))
        rw [testBit_eq_false_of_lt h1, testBit_eq_false_of_lt h2]
  · intro hpref
    by_cases hρ₁ : ρ₁ = []
    · subst hρ₁; left; exact hx_code.symm
    · right
      obtain ⟨rest, rfl⟩ := hpref
      refine ⟨by rw [hhx, hhy,
        List.length_append]; exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _),
        fun pt hpt => ?_⟩
      set p := lexRank pt
      have hp_lt : p < ρ₁.length * bitWidth k := hhx ▸ hpt
      have hj_lt : p / bitWidth k < ρ₁.length := (Nat.div_lt_iff_lt_mul hb).mpr hp_lt
      have ht_lt : p % bitWidth k < bitWidth k := Nat.mod_lt p hb
      have hp_eq : p = (p / bitWidth k) * bitWidth k + p % bitWidth k := by
        have := Nat.div_add_mod p (bitWidth k); rw [mul_comm]; omega
      rw [← hx_code, ← hy_code, hp_eq,
        addrCode_testBit_lt (k := k) (ρ := ρ₁) ⟨p / bitWidth k, hj_lt⟩ ht_lt,
        addrCode_testBit_lt (k := k) (ρ := ρ₁ ++ rest)
          ⟨p / bitWidth k, by rw [List.length_append]; omega⟩ ht_lt,
        List.getElem_append_left hj_lt]

/-- Pure `IsFO` formula asserting that `(y, hy)` encodes `ρ₁ ++ [d]` where `(x, hx)` encodes
`ρ₁`. -/
noncomputable def tupleAddrIsChildL {α : Type} (k D : ℕ) (d : Fin k)
    (x hx y hy : Fin D → α) : FOMFormula L α :=
  FOMFormula.and (tupleAddConstL D (bitWidth k) hx hy)
    (FOMFormula.and (tupleAddrIsPrefixL D x hx y hy)
      (tupleHasDigitAtL k D d y hx))

theorem isFO_tupleAddrIsChildL {α : Type} (k D : ℕ) (d : Fin k) (x hx y hy : Fin D → α) :
    FOMFormula.IsFO (tupleAddrIsChildL (L := L) k D d x hx y hy) :=
  ⟨isFO_tupleAddConstL D _ hx hy, ⟨isFO_tupleAddrIsPrefixL D x hx y hy,
    isFO_tupleHasDigitAtL k D d y hx⟩⟩

theorem realize_tupleAddrIsChildL {n : ℕ} (hn : 0 < n) [L.Structure (Fin n)] {α : Type}
    (k D : ℕ) (d : Fin k) (x hx y hy : Fin D → α) (env : α → Fin n)
    {ρ₁ ρ₂ : List (Fin k)}
    (hx_code : addrCode k ρ₁ = lexRank (fun i => env (x i)))
    (hhx : lexRank (fun i => env (hx i)) = ρ₁.length * bitWidth k)
    (hy_code : addrCode k ρ₂ = lexRank (fun i => env (y i)))
    (hhy : lexRank (fun i => env (hy i)) = ρ₂.length * bitWidth k) :
    (tupleAddrIsChildL (L := L) k D d x hx y hy).Realize env ↔ ρ₂ = ρ₁ ++ [d] := by
  have hb := bitWidth_pos k
  simp only [tupleAddrIsChildL, FOMFormula.realize_and, realize_tupleAddConstL,
    realize_tupleAddrIsPrefixL hn k D x hx y hy env hx_code hhx hy_code hhy]
  constructor
  · rintro ⟨hadd, hpref, hdig⟩
    have hlen : ρ₂.length = ρ₁.length + 1 := by
      have : ρ₂.length * bitWidth k = (ρ₁.length + 1) * bitWidth k := by
        rw [Nat.add_mul, one_mul]; omega
      exact Nat.eq_of_mul_eq_mul_right hb this
    obtain ⟨rest, hrest⟩ := hpref
    have hrest_len : rest.length = 1 := by
      have := congrArg List.length hrest; rw [List.length_append] at this; omega
    obtain ⟨d', rfl⟩ := List.length_eq_one_iff.mp hrest_len
    have hbd : lexRank (fun i => env (hx i)) + bitWidth k ≤ n ^ D := by
      have := lexRank_lt (fun i => env (hy i)); omega
    have hbits := (realize_tupleHasDigitAtL hn k D d y hx env hbd).mp hdig
    have hd_eq : d' = d := by
      apply Fin.ext
      refine Nat.eq_of_testBit_eq fun t => ?_
      by_cases ht : t < bitWidth k
      · have h1 := hbits t ht
        rw [hhx, ← hy_code, ← hrest] at h1
        have h2 := addrCode_testBit_lt (k := k) (ρ := ρ₁ ++ [d'])
          ⟨ρ₁.length, by simp⟩ ht
        simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton] at h2
        rw [← h2, h1]
      · have h1 : d'.val < 2 ^ t :=
          lt_of_lt_of_le (fin_lt_two_pow_bitWidth _) (Nat.pow_le_pow_right (by decide) (by omega))
        have h2 : d.val < 2 ^ t :=
          lt_of_lt_of_le (fin_lt_two_pow_bitWidth _) (Nat.pow_le_pow_right (by decide) (by omega))
        rw [testBit_eq_false_of_lt h1, testBit_eq_false_of_lt h2]
    rw [← hrest, hd_eq]
  · intro heq
    have hadd : lexRank (fun i => env (hy i)) = lexRank (fun i => env (hx i)) + bitWidth k := by
      rw [hhy, hhx, heq, List.length_append, List.length_singleton, Nat.add_mul, one_mul]
    have hbd : lexRank (fun i => env (hx i)) + bitWidth k ≤ n ^ D := by
      have := lexRank_lt (fun i => env (hy i)); omega
    refine ⟨hadd, heq ▸ List.prefix_append ρ₁ [d], ?_⟩
    rw [realize_tupleHasDigitAtL hn k D d y hx env hbd]
    intro t ht
    rw [hhx, ← hy_code, heq]
    have h2 := addrCode_testBit_lt (k := k) (ρ := ρ₁ ++ [d]) ⟨ρ₁.length, by simp⟩ ht
    simpa only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton] using h2

end TupleAddrFO

/-! ### Pure `IsFO` `O(log n)`-length path following in EC-representation -/

section ECFollow

variable {k : ℕ} {A : Type*}

/-- One atomic step along a `D`-tuple address string `x` from bit-offset `p` to `r` taking node `u`
to `v` in `ec(G)`: stay (`r = p, v = u`), single edge `d`, or one non-empty EC-tuple `(u, c, v)`. -/
noncomputable def ecAtomicStepFOM {α : Type} (k D : ℕ) (u v : α) (x p r : Fin D → α) :
    FOMFormula (ecLanguage k A) α :=
  FOMFormula.or
    (FOMFormula.and (tupleEqL D r p) (FOMFormula.eq v u))
    (FOMFormula.or
      (FOMFormula.iOr fun d : Fin k =>
        FOMFormula.and (tupleAddConstL D (bitWidth k) p r)
          (FOMFormula.and (tupleHasDigitAtL k D d x p)
            (FOMFormula.inputRel (L := ecLanguage k A) (ECRel.edge d)
              (fun j : Fin 2 => if j.val = 0 then u else v))))
      (FOMFormula.ex (FOMFormula.ex (FOMFormula.and
        (isValidNonEmptyECAddrWithHighFOM k (some none) none)
        (FOMFormula.and
          (FOMFormula.exs D (FOMFormula.and
            (tupleEmbedFinL D (.inl none) Sum.inr)
            (tupleAddL D (fun i => .inl (some (some (p i)))) Sum.inr
              (fun i => .inl (some (some (r i)))))))
          (FOMFormula.and
            (FOMFormula.all (FOMFormula.imp (FOMFormula.lt none (some none))
              (FOMFormula.exs D (FOMFormula.exs D (FOMFormula.and
                (tupleEmbedFinL D (.inl (.inl none)) (fun i => .inl (.inr i)))
                (FOMFormula.and
                  (tupleAddL D (fun i => .inl (.inl (some (some (some (p i))))))
                    (fun i => .inl (.inr i)) Sum.inr)
                  (FOMFormula.iff
                    (FOMFormula.bit (.inl (.inl (some (some none)))) (.inl (.inl none)))
                    (tupleBitL D (fun i => .inl (.inl (some (some (some (x i)))))) Sum.inr))))))))
            (FOMFormula.inputRel (L := ecLanguage k A) ECRel.ec
              (fun j : Fin 3 =>
                if j.val = 0 then some (some u)
                else if j.val = 1 then some none
                else some (some v)))))))))

theorem isFO_ecAtomicStepFOM {α : Type} (k D : ℕ) (u v : α) (x p r : Fin D → α) :
    FOMFormula.IsFO (ecAtomicStepFOM (A := A) k D u v x p r) :=
  ⟨⟨isFO_tupleEqL D r p, FOMFormula.isFO_eq v u⟩,
    ⟨FOMFormula.isFO_iOr _ fun d =>
      ⟨isFO_tupleAddConstL D _ p r, ⟨isFO_tupleHasDigitAtL k D d x p,
        FOMFormula.isFO_inputRel _ _⟩⟩,
      ⟨isFO_isValidNonEmptyECAddrWithHighFOM k _ _,
        ⟨FOMFormula.isFO_exs D _ ⟨isFO_tupleEmbedFinL D _ _, isFO_tupleAddL D _ _ _⟩,
          ⟨⟨FOMFormula.isFO_lt _ _,
            FOMFormula.isFO_exs D _ (FOMFormula.isFO_exs D _
              ⟨isFO_tupleEmbedFinL D _ _,
                ⟨isFO_tupleAddL D _ _ _,
                  ⟨⟨FOMFormula.isFO_bit _ _, isFO_tupleBitL D _ _⟩,
                    ⟨isFO_tupleBitL D _ _, FOMFormula.isFO_bit _ _⟩⟩⟩⟩)⟩,
            FOMFormula.isFO_inputRel _ _⟩⟩⟩⟩⟩

private theorem realize_ecAtomicStepFOM_sound {n : ℕ} (G : KOrderedGraph k A n)
    {D : ℕ} (hD : 0 < D) {α : Type} (u v : α) (x p r : Fin D → α) (env : α → Fin n)
    {ρ : List (Fin k)} (hx : addrCode k ρ = lexRank (fun i => env (x i)))
    {a : ℕ} (ha_le : a ≤ ρ.length) (hp : lexRank (fun i => env (p i)) = a * bitWidth k)
    (hr_le : lexRank (fun i => env (r i)) ≤ ρ.length * bitWidth k)
    (hstep : (ecAtomicStepFOM (A := A) k D u v x p r).Realize (inst := G.toECStructure) env) :
    ∃ b : ℕ, a ≤ b ∧ b ≤ ρ.length ∧ lexRank (fun i => env (r i)) = b * bitWidth k ∧
      G.follow (env u) ((ρ.drop a).take (b - a)) = some (env v) := by
  let _ := G.toECStructure
  have hn := G.size_pos
  have hb := bitWidth_pos k
  simp only [ecAtomicStepFOM, FOMFormula.realize_or, FOMFormula.realize_and, realize_tupleEqL,
    FOMFormula.realize_eq, FOMFormula.realize_iOr, realize_tupleAddConstL, realize_ecEdge,
    FOMFormula.realize_ex, realize_isValidNonEmptyECAddrWithHighFOM hn, FOMFormula.realize_exs,
    realize_tupleEmbedFinL hn hD, realize_tupleAddL hn, FOMFormula.realize_all,
    FOMFormula.realize_imp, FOMFormula.realize_lt, FOMFormula.realize_iff, FOMFormula.realize_bit,
    realize_tupleBitL hn, realize_ecRel, Sum.elim_inl, Sum.elim_inr,
    Option.elim_some, Option.elim_none] at hstep
  rcases hstep with ⟨hrp, hvu⟩ | ⟨d, hadd, hdig, hsucc⟩ | ⟨c, hc, ⟨σ, hσne, hσle, hσcode, hhc⟩,
      ⟨hct, hhct, hadd⟩, hmatch, ⟨σ', _, hσ'code, hfol⟩⟩
  · exact ⟨a, le_rfl, ha_le, hrp.trans hp, by simp [hvu]⟩
  · have ha_lt : a < ρ.length := by
      have : (a + 1) * bitWidth k ≤ ρ.length * bitWidth k := by
        rw [Nat.add_mul, one_mul]; omega
      exact Nat.lt_of_mul_lt_mul_right (by omega : a * bitWidth k < ρ.length * bitWidth k)
    have hbd : lexRank (fun i => env (p i)) + bitWidth k ≤ n ^ D := by
      have := lexRank_lt (fun i => env (r i)); omega
    have hbits := (realize_tupleHasDigitAtL hn k D d x p env hbd).mp hdig
    have hd_eq : ρ[a]'ha_lt = d := by
      apply Fin.ext
      refine Nat.eq_of_testBit_eq fun t => ?_
      by_cases ht : t < bitWidth k
      · have h1 := hbits t ht
        rw [hp, ← hx] at h1
        exact (addrCode_testBit_lt (k := k) (ρ := ρ) ⟨a, ha_lt⟩ ht).symm.trans h1
      · have h1 : (ρ[a]'ha_lt).val < 2 ^ t :=
          lt_of_lt_of_le (fin_lt_two_pow_bitWidth _) (Nat.pow_le_pow_right (by decide) (by omega))
        have h2 : d.val < 2 ^ t :=
          lt_of_lt_of_le (fin_lt_two_pow_bitWidth _) (Nat.pow_le_pow_right (by decide) (by omega))
        rw [testBit_eq_false_of_lt h1, testBit_eq_false_of_lt h2]
    refine ⟨a + 1, Nat.le_succ a, ha_lt, by rw [Nat.add_mul, one_mul]; omega, ?_⟩
    have hslice : (ρ.drop a).take (a + 1 - a) = [d] := by
      rw [Nat.add_sub_cancel_left, List.drop_eq_getElem_cons ha_lt, List.take_succ_cons,
        List.take_zero, hd_eq]
    rw [hslice]; simp [KOrderedGraph.follow_cons, hsucc]
  · have hσ_eq : σ = σ' := addrCode_injective k (hσcode.trans hσ'code.symm)
    subst hσ_eq
    have hlen_le : a + σ.length ≤ ρ.length := by
      have : (a + σ.length) * bitWidth k ≤ ρ.length * bitWidth k := by
        rw [Nat.add_mul]; omega
      exact Nat.le_of_mul_le_mul_right this hb
    have hslice : (ρ.drop a).take σ.length = σ := by
      refine List.ext_getElem (by rw [List.length_take, List.length_drop]; omega)
        fun j hj1 hj2 => ?_
      rw [List.getElem_take, List.getElem_drop]
      apply Fin.ext
      refine Nat.eq_of_testBit_eq fun t => ?_
      by_cases ht : t < bitWidth k
      · have hjt_lt : j * bitWidth k + t < hc.val := by
          rw [hhc]
          have : (j + 1) * bitWidth k ≤ σ.length * bitWidth k := Nat.mul_le_mul_right _ hj2
          rw [Nat.add_mul, one_mul] at this; omega
        have hjt_lt_n : j * bitWidth k + t < n := lt_trans hjt_lt hc.isLt
        obtain ⟨tt, pt, htt, hpt, hiff⟩ := hmatch ⟨j * bitWidth k + t, hjt_lt_n⟩ hjt_lt
        change lexRank tt = j * bitWidth k + t at htt
        change lexRank (fun i => env (p i)) + lexRank tt = lexRank pt at hpt
        have hpt_eq : lexRank pt = (a + j) * bitWidth k + t := by
          rw [Nat.add_mul]; omega
        change c.val.testBit (j * bitWidth k + t) = true ↔
          (lexRank (fun i => env (x i))).testBit (lexRank pt) = true at hiff
        rw [← hσcode, hpt_eq, ← hx,
          addrCode_testBit_lt (k := k) (ρ := σ) ⟨j, hj2⟩ ht,
          addrCode_testBit_lt (k := k) (ρ := ρ) ⟨a + j, by omega⟩ ht] at hiff
        exact (Bool.eq_iff_iff.mpr hiff).symm
      · have h1 : (ρ[a + j]'(by omega)).val < 2 ^ t :=
          lt_of_lt_of_le (fin_lt_two_pow_bitWidth _) (Nat.pow_le_pow_right (by decide) (by omega))
        have h2 : (σ[j]'hj2).val < 2 ^ t :=
          lt_of_lt_of_le (fin_lt_two_pow_bitWidth _) (Nat.pow_le_pow_right (by decide) (by omega))
        rw [testBit_eq_false_of_lt h1, testBit_eq_false_of_lt h2]
    refine ⟨a + σ.length, Nat.le_add_right _ _, hlen_le, by rw [Nat.add_mul]; omega, ?_⟩
    rw [Nat.add_sub_cancel_left, hslice]; exact hfol

private theorem realize_ecAtomicStepFOM_complete {n : ℕ} (G : KOrderedGraph k A n)
    {D : ℕ} (hD : 0 < D) {α : Type} (u v : α) (x p r : Fin D → α) (env : α → Fin n)
    {ρ : List (Fin k)} (hx : addrCode k ρ = lexRank (fun i => env (x i)))
    {a b : ℕ} (hab : a ≤ b) (hb_le : b ≤ ρ.length) (hstep_len : b - a ≤ max 1 (ecMaxLen k n))
    (hp : lexRank (fun i => env (p i)) = a * bitWidth k)
    (hr : lexRank (fun i => env (r i)) = b * bitWidth k)
    (hfol : G.follow (env u) ((ρ.drop a).take (b - a)) = some (env v)) :
    (ecAtomicStepFOM (A := A) k D u v x p r).Realize (inst := G.toECStructure) env := by
  let _ := G.toECStructure
  have hn := G.size_pos
  have hbw := bitWidth_pos k
  simp only [ecAtomicStepFOM, FOMFormula.realize_or, FOMFormula.realize_and, realize_tupleEqL,
    FOMFormula.realize_eq, FOMFormula.realize_iOr, realize_tupleAddConstL, realize_ecEdge,
    FOMFormula.realize_ex, realize_isValidNonEmptyECAddrWithHighFOM hn, FOMFormula.realize_exs,
    realize_tupleEmbedFinL hn hD, realize_tupleAddL hn, FOMFormula.realize_all,
    FOMFormula.realize_imp, FOMFormula.realize_lt, FOMFormula.realize_iff, FOMFormula.realize_bit,
    realize_tupleBitL hn, realize_ecRel, Sum.elim_inl, Sum.elim_inr,
    Option.elim_some, Option.elim_none]
  by_cases heq : a = b
  · subst heq; left
    simp only [Nat.sub_self, List.take_zero, KOrderedGraph.follow_nil, Option.some.injEq] at hfol
    exact ⟨hr.trans hp.symm, hfol.symm⟩
  · by_cases h1 : b - a = 1
    · right; left
      have ha_lt : a < ρ.length := by omega
      have hslice : (ρ.drop a).take (b - a) = [ρ[a]'ha_lt] := by
        rw [h1, List.drop_eq_getElem_cons ha_lt, List.take_succ_cons, List.take_zero]
      rw [hslice] at hfol
      simp only [KOrderedGraph.follow_cons, KOrderedGraph.follow_nil] at hfol
      have hsucc : G.succ (env u) (ρ[a]'ha_lt) = some (env v) := by
        cases hs : G.succ (env u) (ρ[a]'ha_lt) with
        | none => simp [hs] at hfol
        | some w =>
            simp only [hs, Option.some.injEq] at hfol
            subst hfol; rfl
      have hbd : lexRank (fun i => env (p i)) + bitWidth k ≤ n ^ D := by
        have h1' : b = a + 1 := by omega
        have := lexRank_lt (fun i => env (r i))
        rw [h1', Nat.add_mul, one_mul] at hr; omega
      refine ⟨ρ[a]'ha_lt, by rw [show b =
        a + 1 by omega, Nat.add_mul, one_mul] at hr; omega, ?_, hsucc⟩
      rw [realize_tupleHasDigitAtL hn k D _ x p env hbd]
      intro t ht; rw [hp, ← hx]; exact addrCode_testBit_lt (k := k) (ρ := ρ) ⟨a, ha_lt⟩ ht
    · right; right
      set σ := (ρ.drop a).take (b - a)
      have hσ_len : σ.length = b - a := by rw [List.length_take, List.length_drop]; omega
      have hσ_ne : σ ≠ [] := List.length_pos_iff.mp (by omega)
      have hσ_le : σ.length ≤ ecMaxLen k n := by
        rw [hσ_len]; rcases max_cases 1 (ecMaxLen k n) with ⟨hmax, _⟩ | ⟨hmax, _⟩ <;> omega
      have hcode_lt : addrCode k σ < n := addrCode_lt_of_length_le_ecMaxLen hn hσ_le
      have hhc_lt : σ.length * bitWidth k < n :=
        lt_trans Nat.lt_two_pow_self (lt_of_le_of_lt (addrCode_bounds hσ_ne).1 hcode_lt)
      have hhc_lt_nD : σ.length * bitWidth k < n ^ D := by
        have h1' : n ≤ n ^ D := by
          simpa using Nat.pow_le_pow_right hn hD
        omega
      let hct : Fin D → Fin n := lexEquiv.symm ⟨σ.length * bitWidth k, hhc_lt_nD⟩
      have hhct : lexRank hct = σ.length * bitWidth k :=
        congrArg Fin.val (lexEquiv.apply_symm_apply _)
      refine ⟨⟨addrCode k σ, hcode_lt⟩, ⟨σ.length * bitWidth k, hhc_lt⟩,
        ⟨σ, hσ_ne, hσ_le, rfl, rfl⟩, ⟨hct, hhct, ?_⟩, ?_, ⟨σ, hσ_le, rfl, hfol⟩⟩
      · change lexRank (fun i => env (p i)) + lexRank hct = lexRank (fun i => env (r i))
        have : b = a + σ.length := by omega
        rw [this, Nat.add_mul] at hr; omega
      · intro t ht
        have ht_lt : t.val < σ.length * bitWidth k := ht
        have ht_lt_nD : t.val < n ^ D := lt_trans ht_lt hhc_lt_nD
        have hpt_lt_nD : lexRank (fun i => env (p i)) + t.val < n ^ D := by
          have : b = a + σ.length := by omega
          rw [this, Nat.add_mul] at hr
          have := lexRank_lt (fun i => env (r i)); omega
        let tt : Fin D → Fin n := lexEquiv.symm ⟨t.val, ht_lt_nD⟩
        let pt : Fin D → Fin n := lexEquiv.symm ⟨lexRank (fun i => env (p i)) + t.val, hpt_lt_nD⟩
        have htt : lexRank tt = t.val := congrArg Fin.val (lexEquiv.apply_symm_apply _)
        have hpt : lexRank pt = lexRank (fun i => env (p i)) + t.val :=
          congrArg Fin.val (lexEquiv.apply_symm_apply _)
        refine ⟨tt, pt, htt, ?_, ?_⟩
        · change lexRank (fun i => env (p i)) + lexRank tt = lexRank pt; omega
        set j := t.val / bitWidth k
        set rem := t.val % bitWidth k
        have hj_lt : j < σ.length := (Nat.div_lt_iff_lt_mul hbw).mpr ht_lt
        have hrem_lt : rem < bitWidth k := Nat.mod_lt t.val hbw
        have ht_eq : t.val = j * bitWidth k + rem := by
          have := Nat.div_add_mod t.val (bitWidth k)
          rw [mul_comm] at this
          exact this.symm
        have hpt_eq : lexRank pt = (a + j) * bitWidth k + rem := by
          rw [Nat.add_mul]; omega
        dsimp only
        rw [hpt_eq, ← hx, ht_eq,
          addrCode_testBit_lt (k := k) (ρ := σ) ⟨j, hj_lt⟩ hrem_lt,
          addrCode_testBit_lt (k := k) (ρ := ρ) ⟨a + j, by omega⟩ hrem_lt]
        have hget : σ[j]'hj_lt = ρ[a + j]'(by omega) := by
          simp only [σ, List.getElem_take, List.getElem_drop]
        rw [hget]

/-- Pure `IsFO` formula following the bit-slice `[p, q)` of a `D`-tuple address string `x` from node
`u` to node `v` in `ec(G)` in at most `M` atomic steps. -/
noncomputable def ecFollowSliceFOM {α : Type} (k D : ℕ) :
    ℕ → α → α → (Fin D → α) → (Fin D → α) → (Fin D → α) → FOMFormula (ecLanguage k A) α
  | 0, u, v, _, p, q => FOMFormula.and (tupleEqL D p q) (FOMFormula.eq u v)
  | M + 1, u, v, x, p, q =>
      FOMFormula.ex (FOMFormula.exs D (FOMFormula.and
        (ecAtomicStepFOM k D (.inl (some u)) (.inl none)
          (fun i => .inl (some (x i))) (fun i => .inl (some (p i))) Sum.inr)
        (ecFollowSliceFOM k D M (.inl none) (.inl (some v))
          (fun i => .inl (some (x i))) Sum.inr (fun i => .inl (some (q i))))))

theorem isFO_ecFollowSliceFOM {α : Type} (k D : ℕ) :
    ∀ (M : ℕ) (u v : α) (x p q : Fin D → α),
      FOMFormula.IsFO (ecFollowSliceFOM (A := A) k D M u v x p q)
  | 0, u, v, _, p, q => ⟨isFO_tupleEqL D p q, FOMFormula.isFO_eq u v⟩
  | M + 1, _, _, _, _, _ =>
      FOMFormula.isFO_exs D _
        ⟨isFO_ecAtomicStepFOM k D _ _ _ _ _, isFO_ecFollowSliceFOM k D M _ _ _ _ _⟩

private theorem realize_ecFollowSliceFOM_sound {n : ℕ} (G : KOrderedGraph k A n)
    {D : ℕ} (hD : 0 < D) :
    ∀ (M : ℕ) {α : Type} (u v : α) (x p q : Fin D → α) (env : α → Fin n)
      {ρ : List (Fin k)} (_hx : addrCode k ρ = lexRank (fun i => env (x i)))
      {a : ℕ} (_ha_le : a ≤ ρ.length) (_hp : lexRank (fun i => env (p i)) = a * bitWidth k)
      (_hq : lexRank (fun i => env (q i)) = ρ.length * bitWidth k),
      ((ecFollowSliceFOM (A := A) k D M u v x p q).Realize (inst := G.toECStructure) env) →
      G.follow (env u) (ρ.drop a) = some (env v)
  | 0, _, u, v, _, p, q, env, ρ, _, a, _, hp, hq, h => by
      let _ := G.toECStructure
      dsimp only [ecFollowSliceFOM] at h
      simp only [FOMFormula.realize_and, realize_tupleEqL, FOMFormula.realize_eq] at h
      have ha_eq : a = ρ.length := Nat.eq_of_mul_eq_mul_right (bitWidth_pos k) (by omega)
      subst ha_eq; simp [h.2]
  | M + 1, _, u, v, x, p, q, env, ρ, hx, a, ha_le, hp, hq, h => by
      let _ := G.toECStructure
      dsimp only [ecFollowSliceFOM] at h
      simp only [FOMFormula.realize_ex, FOMFormula.realize_exs, FOMFormula.realize_and] at h
      obtain ⟨w, r, hstep, hrest⟩ := h
      have hr_le : lexRank r ≤ ρ.length * bitWidth k := by
        -- Prove monotonicity of `r` along the remaining steps by induction
        have hmono : ∀ (K : ℕ) {β : Type} (a' b' : β) (x' p' q' : Fin D → β) (e' : β → Fin n),
            (ecFollowSliceFOM (A := A) k D K a' b' x' p' q').Realize e' →
            lexRank (fun i => e' (p' i)) ≤ lexRank (fun i => e' (q' i)) := by
          intro K
          induction K with
          | zero =>
              intro β a' b' x' p' q' e' hk
              dsimp only [ecFollowSliceFOM] at hk
              simp only [FOMFormula.realize_and, realize_tupleEqL] at hk
              exact le_of_eq hk.1
          | succ K ih =>
              intro β a' b' x' p' q' e' hk
              dsimp only [ecFollowSliceFOM] at hk
              simp only [FOMFormula.realize_ex, FOMFormula.realize_exs,
                FOMFormula.realize_and] at hk
              obtain ⟨w', r', hs', hr'⟩ := hk
              have hle1 : lexRank (fun i => e' (p' i)) ≤ lexRank (fun i => r' i) := by
                have hn := G.size_pos
                simp only [ecAtomicStepFOM, FOMFormula.realize_or, FOMFormula.realize_and,
                  realize_tupleEqL, FOMFormula.realize_iOr, realize_tupleAddConstL,
                  FOMFormula.realize_ex, FOMFormula.realize_exs, realize_tupleEmbedFinL hn hD,
                  realize_tupleAddL hn, Sum.elim_inl, Sum.elim_inr,
                  Option.elim_some, Option.elim_none] at hs'
                rcases hs' with ⟨heq, _⟩ | ⟨_, hadd, _⟩ | ⟨_, _, _, ⟨_, _, hadd⟩, _⟩ <;> omega
              have hle2 := ih _ _ _ _ _ _ hr'
              simp only [Sum.elim_inl, Sum.elim_inr, Option.elim_some] at hle2
              exact hle1.trans hle2
        have hle := hmono M _ _ _ _ _ _ hrest
        simp only [Sum.elim_inl, Sum.elim_inr, Option.elim_some] at hle
        exact le_trans hle (le_of_eq hq)
      obtain ⟨b, hab, hb_le, hr, hfol1⟩ := realize_ecAtomicStepFOM_sound G hD
        (Sum.inl (some u)) (Sum.inl none) (fun i => Sum.inl (some (x i)))
        (fun i => Sum.inl (some (p i))) Sum.inr (Sum.elim (Option.elim · w env) r)
        hx ha_le hp hr_le hstep
      simp only [Sum.elim_inl, Sum.elim_inr, Option.elim_some, Option.elim_none] at hr hfol1
      have hfol2 := realize_ecFollowSliceFOM_sound G hD M
        (Sum.inl none) (Sum.inl (some v)) (fun i => Sum.inl (some (x i)))
        Sum.inr (fun i => Sum.inl (some (q i))) (Sum.elim (Option.elim · w env) r)
        hx hb_le hr hq hrest
      simp only [Sum.elim_inl, Option.elim_some, Option.elim_none] at hfol2
      have hsplit : ρ.drop a = (ρ.drop a).take (b - a) ++ ρ.drop b := by
        have h1 := List.take_append_drop (b - a) (ρ.drop a)
        rw [List.drop_drop, Nat.add_sub_cancel' hab] at h1; exact h1.symm
      rw [hsplit, KOrderedGraph.follow_append, hfol1]; exact hfol2

private theorem realize_ecFollowSliceFOM_complete {n : ℕ} (G : KOrderedGraph k A n)
    {D : ℕ} (hD : 0 < D) :
    ∀ (M : ℕ) {α : Type} (u v : α) (x p q : Fin D → α) (env : α → Fin n)
      {ρ : List (Fin k)} (_hx : addrCode k ρ = lexRank (fun i => env (x i)))
      {a : ℕ} (_ha_le : a ≤ ρ.length) (_hrem : ρ.length - a ≤ M * max 1 (ecMaxLen k n))
      (_hp : lexRank (fun i => env (p i)) = a * bitWidth k)
      (_hq : lexRank (fun i => env (q i)) = ρ.length * bitWidth k),
      G.follow (env u) (ρ.drop a) = some (env v) →
      ((ecFollowSliceFOM (A := A) k D M u v x p q).Realize (inst := G.toECStructure) env)
  | 0, _, u, v, _, p, q, env, ρ, _, a, ha_le, hrem, hp, hq, hfol => by
      let _ := G.toECStructure
      have ha_eq : a = ρ.length := by simp at hrem; omega
      subst ha_eq
      simp only [List.drop_length, KOrderedGraph.follow_nil, Option.some.injEq] at hfol
      dsimp only [ecFollowSliceFOM]
      simp only [FOMFormula.realize_and, realize_tupleEqL, FOMFormula.realize_eq]
      exact ⟨hp.trans hq.symm, hfol⟩
  | M + 1, _, u, v, x, p, q, env, ρ, hx, a, ha_le, hrem, hp, hq, hfol => by
      let _ := G.toECStructure
      set L := max 1 (ecMaxLen k n)
      set b := min ρ.length (a + L)
      have hab : a ≤ b := by omega
      have hb_le : b ≤ ρ.length := Nat.min_le_left _ _
      have hstep_len : b - a ≤ L := by omega
      have hrem' : ρ.length - b ≤ M * L := by
        rw [Nat.succ_mul] at hrem; omega
      have hsplit : ρ.drop a = (ρ.drop a).take (b - a) ++ ρ.drop b := by
        have h1 := List.take_append_drop (b - a) (ρ.drop a)
        rw [List.drop_drop, Nat.add_sub_cancel' hab] at h1; exact h1.symm
      rw [hsplit, KOrderedGraph.follow_append] at hfol
      cases h1 : G.follow (env u) ((ρ.drop a).take (b - a)) with
      | none => simp [h1] at hfol
      | some w =>
          rw [h1, Option.bind_some] at hfol
          have hr_lt : b * bitWidth k < n ^ D := by
            have : b * bitWidth k ≤ ρ.length * bitWidth k := Nat.mul_le_mul_right _ hb_le
            have := lexRank_lt (fun i => env (q i)); omega
          let r : Fin D → Fin n := lexEquiv.symm ⟨b * bitWidth k, hr_lt⟩
          have hr : lexRank r = b * bitWidth k := congrArg Fin.val (lexEquiv.apply_symm_apply _)
          dsimp only [ecFollowSliceFOM]
          simp only [FOMFormula.realize_ex, FOMFormula.realize_exs, FOMFormula.realize_and]
          refine ⟨w, r, ?_, ?_⟩
          · exact realize_ecAtomicStepFOM_complete G hD
              (Sum.inl (some u)) (Sum.inl none) (fun i => Sum.inl (some (x i)))
              (fun i => Sum.inl (some (p i))) Sum.inr (Sum.elim (Option.elim · w env) r)
              hx hab hb_le hstep_len hp hr h1
          · exact realize_ecFollowSliceFOM_complete G hD M
              (Sum.inl none) (Sum.inl (some v)) (fun i => Sum.inl (some (x i)))
              Sum.inr (fun i => Sum.inl (some (q i))) (Sum.elim (Option.elim · w env) r)
              hx hb_le hrem' hr hq hfol

/-- Pure `IsFO` formula asserting that the `D`-tuple `x` encodes a valid address string `ρ` such
that following `ρ` from `u` in `ec(G)` reaches `v` in at most `M` atomic steps. -/
noncomputable def ecFollowTupleFOM {α : Type} (k D M : ℕ) (u v : α) (x : Fin D → α) :
    FOMFormula (ecLanguage k A) α :=
  FOMFormula.exs D (FOMFormula.and
    (isValidTupleAddrWithHighL k D (fun i => .inl (x i)) Sum.inr)
    (FOMFormula.exs D (FOMFormula.and
      (tupleIsZeroL D Sum.inr)
      (ecFollowSliceFOM k D M (.inl (.inl u)) (.inl (.inl v))
        (fun i => .inl (.inl (x i))) Sum.inr (fun i => .inl (.inr i))))))

theorem isFO_ecFollowTupleFOM {α : Type} (k D M : ℕ) (u v : α) (x : Fin D → α) :
    FOMFormula.IsFO (ecFollowTupleFOM (A := A) k D M u v x) :=
  FOMFormula.isFO_exs D _ ⟨isFO_isValidTupleAddrWithHighL k D _ _,
    FOMFormula.isFO_exs D _ ⟨isFO_tupleIsZeroL D _, isFO_ecFollowSliceFOM k D M _ _ _ _ _⟩⟩

theorem realize_ecFollowTupleFOM_sound {n : ℕ} (G : KOrderedGraph k A n)
    {D : ℕ} (hD : 0 < D) (M : ℕ) {α : Type} (u v : α) (x : Fin D → α) (env : α → Fin n) :
    ((ecFollowTupleFOM (A := A) k D M u v x).Realize (inst := G.toECStructure) env) →
    ∃ ρ : List (Fin k), addrCode k ρ = lexRank (fun i => env (x i)) ∧
      G.follow (env u) ρ = some (env v) := by
  let _ := G.toECStructure
  have hn := G.size_pos
  simp only [ecFollowTupleFOM, FOMFormula.realize_exs, FOMFormula.realize_and,
    realize_isValidTupleAddrWithHighL hn, realize_tupleIsZeroL hn,
    Sum.elim_inl, Sum.elim_inr]
  rintro ⟨h, ⟨ρ, hcode, hh⟩, z, hz, hslice⟩
  have hfol := realize_ecFollowSliceFOM_sound G hD M
    (Sum.inl (Sum.inl u)) (Sum.inl (Sum.inl v)) (fun i => Sum.inl (Sum.inl (x i)))
    Sum.inr (fun i => Sum.inl (Sum.inr i)) (Sum.elim (Sum.elim env h) z)
    hcode (Nat.zero_le _) (by simpa only [Sum.elim_inr, zero_mul] using hz) hh hslice
  simp only [List.drop_zero, Sum.elim_inl] at hfol
  exact ⟨ρ, hcode, hfol⟩

theorem realize_ecFollowTupleFOM_complete {n : ℕ} (G : KOrderedGraph k A n)
    {D : ℕ} (hD : 0 < D) (M : ℕ) {α : Type} (u v : α) (x : Fin D → α) (env : α → Fin n)
    {ρ : List (Fin k)} (hcode : addrCode k ρ = lexRank (fun i => env (x i)))
    (hlen : ρ.length ≤ M * max 1 (ecMaxLen k n))
    (hfol : G.follow (env u) ρ = some (env v)) :
    (ecFollowTupleFOM (A := A) k D M u v x).Realize (inst := G.toECStructure) env := by
  let _ := G.toECStructure
  have hn := G.size_pos
  simp only [ecFollowTupleFOM, FOMFormula.realize_exs, FOMFormula.realize_and,
    realize_isValidTupleAddrWithHighL hn, realize_tupleIsZeroL hn,
    Sum.elim_inl, Sum.elim_inr]
  have hh_lt : ρ.length * bitWidth k < n ^ D := by
    by_cases hρ : ρ = []
    · subst hρ; simp [Nat.pow_pos hn]
    · exact lt_trans Nat.lt_two_pow_self
        (lt_of_le_of_lt (addrCode_bounds hρ).1 (hcode ▸ lexRank_lt _))
  let h : Fin D → Fin n := lexEquiv.symm ⟨ρ.length * bitWidth k, hh_lt⟩
  let z : Fin D → Fin n := fun _ => ⟨0, hn⟩
  have hh : lexRank h = ρ.length * bitWidth k := congrArg Fin.val (lexEquiv.apply_symm_apply _)
  have hz : lexRank z = 0 := by simp [z, lexRank_apply]
  refine ⟨h, ⟨ρ, hcode, hh⟩, z, hz, ?_⟩
  exact realize_ecFollowSliceFOM_complete G hD M
    (Sum.inl (Sum.inl u)) (Sum.inl (Sum.inl v)) (fun i => Sum.inl (Sum.inl (x i)))
    Sum.inr (fun i => Sum.inl (Sum.inr i)) (Sum.elim (Sum.elim env h) z)
    hcode (Nat.zero_le _) (by simpa using hlen)
    (by simpa only [Sum.elim_inr, zero_mul] using hz) hh (by simpa using hfol)

theorem realize_ecFollowTupleFOM_of_depth {n c d : ℕ} (G : KOrderedGraph k A n)
    (hG : G.IsAcyclic) (hdepth : G.dagDepth hG ≤ c * Nat.log 2 n + d)
    {α : Type} (u v : α) (x : Fin (addrTupleDim k c d) → α) (env : α → Fin n) :
    (ecFollowTupleFOM (A := A) k (addrTupleDim k c d) (ecStepBudget k c d) u v x).Realize
      (inst := G.toECStructure) env ↔
      ∃ ρ : List (Fin k), addrCode k ρ = lexRank (fun i => env (x i)) ∧
        G.follow (env u) ρ = some (env v) := by
  refine ⟨realize_ecFollowTupleFOM_sound G (addrTupleDim_pos k c d) _ u v x env, ?_⟩
  rintro ⟨ρ, hcode, hfol⟩
  have hlen := (G.length_le_dagDepth_of_follow hG hfol).trans hdepth
  exact realize_ecFollowTupleFOM_complete G (addrTupleDim_pos k c d) _ u v x env hcode
    (ec_step_bound G.size_pos hlen) hfol

end ECFollow

end Papers.arxiv_1704_08705
