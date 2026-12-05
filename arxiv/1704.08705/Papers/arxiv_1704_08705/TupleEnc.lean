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

public import Papers.arxiv_1704_08705.Connectors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tuple Padding, Power-of-Two Tests, and Binary Color Encoding

Shared pure-`IsFO` tuple encoding primitives used by both guarded graph transductions (Lemma 3.7)
and copy-gate elimination (Lemma 3.8): `isOneFOM`, big-endian binary color encoding `colorTuple` /
`isColorTupleFOM`, zero-padded tuple lifts `tuplePadEqL` / `padTuple`, pure-`IsFO` power-of-two
predicate `tupleIsPow2L`, and exact EC address-length characterizations
`le_ecMaxLen_iff_two_pow_lt` and `ecMaxLen_le_of_le_mul_pow`.
-/

public section

namespace Papers.arxiv_1704_08705

open FirstOrder Language Structure
open Cslib.Logic.FO.Ordered (lexEquiv lexRank lexRank_apply lexRank_lt)

section TupleEnc

/-- Pure `IsFO` formula testing whether `(env v).val = 1` (valid for all `n ≥ 1`). -/
noncomputable def isOneFOM {L : FirstOrder.Language} {α : Type} (v : α) : FOMFormula L α :=
  FOMFormula.and (FOMFormula.not (FOMFormula.isZero v))
    (FOMFormula.all (FOMFormula.imp (FOMFormula.lt none (some v)) (FOMFormula.isZero none)))

theorem isFO_isOneFOM {L : FirstOrder.Language} {α : Type} (v : α) :
    FOMFormula.IsFO (isOneFOM (L := L) v) :=
  ⟨FOMFormula.isFO_isZero _, ⟨FOMFormula.isFO_lt _ _, FOMFormula.isFO_isZero _⟩⟩

theorem realize_isOneFOM {L : FirstOrder.Language} {n : ℕ} [L.Structure (Fin n)]
    {α : Type} (v : α) (env : α → Fin n) :
    (isOneFOM (L := L) v).Realize env ↔ (env v).val = 1 := by
  simp only [isOneFOM, FOMFormula.realize_and, FOMFormula.realize_not, FOMFormula.realize_isZero,
    FOMFormula.realize_all, FOMFormula.realize_imp, FOMFormula.realize_lt, Option.elim_none,
    Option.elim_some]
  constructor
  · rintro ⟨hne, hall⟩
    by_contra h1
    have hlt : 1 < n := by have := (env v).isLt; omega
    have h0 := hall ⟨1, hlt⟩ (by change 1 < (env v).val; omega)
    exact absurd h0 (by change ¬ (1 = 0); omega)
  · intro h1
    exact ⟨by omega, fun x hx => by omega⟩

/-- Binary big-endian encoding of a color `a : Fin c` into `bitWidth c` coordinates of `Fin n`. -/
@[expose] def colorTuple (n : ℕ) (hn : 0 < n) (c : ℕ) (a : Fin c) : Fin (bitWidth c) → Fin n :=
  fun j =>
    if a.val.testBit (bitWidth c - 1 - j.val) then ⟨min 1 (n - 1), by omega⟩ else ⟨0, hn⟩

theorem colorTuple_apply (n : ℕ) (hn : 0 < n) (c : ℕ) (a : Fin c) (j : Fin (bitWidth c)) :
    colorTuple n hn c a j =
      if a.val.testBit (bitWidth c - 1 - j.val) then ⟨min 1 (n - 1), by omega⟩ else ⟨0, hn⟩ := by
  rfl

/-- Pure `IsFO` formula testing whether tuple `x : Fin (bitWidth c) → α` encodes color `a`. -/
noncomputable def isColorTupleFOM {L : FirstOrder.Language} {α : Type} (c : ℕ) (a : Fin c)
    (x : Fin (bitWidth c) → α) : FOMFormula L α :=
  FOMFormula.iAnd fun j : Fin (bitWidth c) =>
    if a.val.testBit (bitWidth c - 1 - j.val) then isOneFOM (x j) else FOMFormula.isZero (x j)

theorem isFO_isColorTupleFOM {L : FirstOrder.Language} {α : Type} (c : ℕ) (a : Fin c)
    (x : Fin (bitWidth c) → α) :
    FOMFormula.IsFO (isColorTupleFOM (L := L) c a x) :=
  FOMFormula.isFO_iAnd _ fun j => by
    split_ifs
    · exact isFO_isOneFOM _
    · exact FOMFormula.isFO_isZero _

theorem realize_isColorTupleFOM_of_ge_two {L : FirstOrder.Language} {n : ℕ} (hn2 : 2 ≤ n)
    [L.Structure (Fin n)] {α : Type} (c : ℕ) (a : Fin c) (x : Fin (bitWidth c) → α)
    (env : α → Fin n) :
    (isColorTupleFOM (L := L) c a x).Realize env ↔
      (fun j => env (x j)) = colorTuple n (by omega) c a := by
  simp only [isColorTupleFOM, FOMFormula.realize_iAnd]
  constructor
  · intro hall
    funext j
    have hj := hall j
    unfold colorTuple
    apply Fin.ext
    split_ifs at hj ⊢ with hb
    · rw [realize_isOneFOM] at hj; dsimp only; omega
    · rw [FOMFormula.realize_isZero] at hj; exact hj
  · intro heq j
    have hj : env (x j) = colorTuple n (by omega) c a j := congrFun heq j
    unfold colorTuple at hj
    split_ifs at hj ⊢ with hb
    · rw [realize_isOneFOM, hj]; dsimp only; omega
    · rw [FOMFormula.realize_isZero, hj]

theorem realize_isColorTupleFOM_of_eq_one {L : FirstOrder.Language} [L.Structure (Fin 1)]
    {α : Type} (c : ℕ) (a : Fin c) (x : Fin (bitWidth c) → α) (env : α → Fin 1) :
    (isColorTupleFOM (L := L) c a x).Realize env ↔ a.val = 0 := by
  simp only [isColorTupleFOM, FOMFormula.realize_iAnd]
  constructor
  · intro hall
    by_contra hne
    have hex : ∃ p < bitWidth c, a.val.testBit p = true := by
      by_contra hno
      have ha0 : a.val = 0 := Nat.eq_of_testBit_eq fun p => by
        by_cases hp : p < bitWidth c
        · simp [Bool.eq_false_iff.mpr fun h => hno ⟨p, hp, h⟩]
        · have hlt : a.val < 2 ^ p :=
            lt_of_lt_of_le (fin_lt_two_pow_bitWidth a)
              (Nat.pow_le_pow_right (by decide) (by omega))
          simp [testBit_eq_false_of_lt hlt]
      exact hne ha0
    obtain ⟨p, hp, hbit⟩ := hex
    let j : Fin (bitWidth c) := ⟨bitWidth c - 1 - p, by omega⟩
    have hj := hall j
    have hidx : bitWidth c - 1 - j.val = p := by dsimp [j]; omega
    rw [hidx, hbit] at hj
    simp only [↓reduceIte, realize_isOneFOM] at hj
    have := (env (x j)).isLt; omega
  · intro ha0 j
    have hb : a.val.testBit (bitWidth c - 1 - j.val) = false := by rw [ha0]; simp
    simp only [hb, Bool.false_eq_true, ↓reduceIte, FOMFormula.realize_isZero]
    have := (env (x j)).isLt; omega

/-- Strict monotonicity of `lexRank` from first differing coordinate. -/
theorem lexRank_lt_of_first_diff {d n : ℕ} {x y : Fin d → Fin n} (j₀ : Fin d)
    (heq : ∀ j : Fin d, j.val < j₀.val → x j = y j) (hlt : (x j₀).val < (y j₀).val) :
    lexRank x < lexRank y := by
  induction d with
  | zero => exact j₀.elim0
  | succ d ih =>
      have hsplit : ∀ f : Fin (d + 1) → Fin n,
          lexRank f = (f 0).val * n ^ d + lexRank (fun i : Fin d => f i.succ) := fun f => by
        simp only [lexRank_apply, Fin.sum_univ_succ, Fin.val_rev, Fin.val_zero, Fin.val_succ]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 2; omega
      rw [hsplit x, hsplit y]
      cases hj0 : j₀.val with
      | zero =>
          have hj0' : j₀ = 0 := Fin.ext hj0
          subst hj0'
          have htail := lexRank_lt (fun i : Fin d => x i.succ)
          have hmul : ((x 0).val + 1) * n ^ d ≤ (y 0).val * n ^ d :=
            Nat.mul_le_mul_right _ hlt
          rw [Nat.add_mul, one_mul] at hmul
          omega
      | succ k =>
          have h0 : x 0 = y 0 := heq 0 (by simp [hj0])
          rw [h0]
          have hrec := ih (x := fun i : Fin d => x i.succ) (y := fun i : Fin d => y i.succ)
            ⟨k, by have := j₀.isLt; omega⟩
            (fun j hj => heq j.succ (by simp only [Fin.val_succ, hj0]; exact Nat.succ_lt_succ hj))
            (by
              have heq_j : (⟨k, by have := j₀.isLt; omega⟩ : Fin d).succ = j₀ :=
                Fin.ext (by simp [hj0])
              simpa only [heq_j] using hlt)
          omega

/-- Binary big-endian `colorTuple` is strictly monotone in `lexRank` for `n ≥ 2`. -/
theorem strictMono_lexRank_colorTuple {n c : ℕ} (hn2 : 2 ≤ n) :
    StrictMono (fun a : Fin c => lexRank (colorTuple n (by omega) c a)) := by
  intro a₁ a₂ hlt
  have hlt_val : a₁.val < a₂.val := hlt
  set b := bitWidth c
  classical
  let S := (Finset.range b).filter (fun p => a₁.val.testBit p ≠ a₂.val.testBit p)
  have hne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have heq : a₁.val = a₂.val := Nat.eq_of_testBit_eq fun p => by
      by_cases hp : p < b
      · by_contra hdiff
        have : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp, hdiff⟩
        rw [hemp] at this; exact Finset.notMem_empty p this
      · have h1 : a₁.val < 2 ^ p :=
          lt_of_lt_of_le (fin_lt_two_pow_bitWidth a₁)
            (Nat.pow_le_pow_right (by decide) (by omega))
        have h2 : a₂.val < 2 ^ p :=
          lt_of_lt_of_le (fin_lt_two_pow_bitWidth a₂)
            (Nat.pow_le_pow_right (by decide) (by omega))
        rw [testBit_eq_false_of_lt h1, testBit_eq_false_of_lt h2]
    omega
  let p := S.max' hne
  have hp_mem : p ∈ S := Finset.max'_mem S hne
  have hp_lt : p < b := Finset.mem_range.mp (Finset.mem_filter.mp hp_mem).1
  have hp_diff : a₁.val.testBit p ≠ a₂.val.testBit p := (Finset.mem_filter.mp hp_mem).2
  have hp_above : ∀ q, p < q → a₁.val.testBit q = a₂.val.testBit q := by
    intro q hq
    by_cases hqb : q < b
    · by_contra hdiff
      have hq_mem : q ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hqb, hdiff⟩
      have := Finset.le_max' S q hq_mem; omega
    · have h1 : a₁.val < 2 ^ q :=
        lt_of_lt_of_le (fin_lt_two_pow_bitWidth a₁)
          (Nat.pow_le_pow_right (by decide) (by omega))
      have h2 : a₂.val < 2 ^ q :=
        lt_of_lt_of_le (fin_lt_two_pow_bitWidth a₂)
          (Nat.pow_le_pow_right (by decide) (by omega))
      rw [testBit_eq_false_of_lt h1, testBit_eq_false_of_lt h2]
  have hbits : a₁.val.testBit p = false ∧ a₂.val.testBit p = true := by
    cases h1 : a₁.val.testBit p <;> cases h2 : a₂.val.testBit p
    · exact absurd (h1.trans h2.symm) hp_diff
    · exact ⟨rfl, rfl⟩
    · exfalso
      have hdiv_eq : a₁.val / 2 ^ (p + 1) = a₂.val / 2 ^ (p + 1) := by
        refine Nat.eq_of_testBit_eq fun r => ?_
        rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, Nat.add_comm r (p + 1)]
        exact hp_above (p + 1 + r) (by omega)
      have hmod1 : 2 ^ p ≤ a₁.val % 2 ^ (p + 1) := by
        have h1' : (a₁.val % 2 ^ (p + 1)).testBit p = true := by
          rw [Nat.testBit_mod_two_pow]; simpa using h1
        by_contra hltp
        have := testBit_eq_false_of_lt (m := a₁.val % 2 ^ (p + 1)) (i := p) (by omega)
        rw [this] at h1'; cases h1'
      have hmod2 : a₂.val % 2 ^ (p + 1) < 2 ^ p := by
        have h2' : (a₂.val % 2 ^ (p + 1)).testBit p = false := by
          rw [Nat.testBit_mod_two_pow]; simpa using h2
        have hlt2 : a₂.val % 2 ^ (p + 1) < 2 ^ p + 2 ^ p :=
          lt_of_lt_of_eq (Nat.mod_lt a₂.val (Nat.pow_pos (by decide : 0 < 2) (n := p + 1)))
            (by rw [pow_succ, mul_two])
        by_contra hge
        have hdiv1 : (a₂.val % 2 ^ (p + 1)) / 2 ^ p = 1 :=
          Nat.div_eq_of_lt_le (by simpa using (not_lt.mp hge))
            (by rw [show (1 + 1) * 2 ^ p = 2 ^ p + 2 ^ p by ring]; exact hlt2)
        rw [Nat.testBit_eq_decide_div_mod_eq, hdiv1] at h2'
        simp at h2'
      have ha1 := (Nat.div_add_mod a₁.val (2 ^ (p + 1))).symm
      rw [hdiv_eq] at ha1
      have ha2 := (Nat.div_add_mod a₂.val (2 ^ (p + 1))).symm
      omega
    · exact absurd (h1.trans h2.symm) hp_diff
  let j₀ : Fin b := ⟨b - 1 - p, by omega⟩
  refine lexRank_lt_of_first_diff j₀ (fun j hj => ?_) ?_
  · unfold colorTuple
    have hgt : p < bitWidth c - 1 - j.val := by dsimp [j₀, b] at hj ⊢; omega
    simp only [hp_above (bitWidth c - 1 - j.val) hgt]
  · unfold colorTuple
    have hidx : bitWidth c - 1 - j₀.val = p := by dsimp [j₀, b]; omega
    simp only [hidx, hbits.1, hbits.2, Bool.false_eq_true, ↓reduceIte]
    omega

/-- `lexRank` of concatenated tuples `Fin.append u t` equals `lexRank u * n ^ b + lexRank t`. -/
theorem lexRank_finAppend {m b n : ℕ} (u : Fin m → Fin n) (t : Fin b → Fin n) :
    lexRank (Fin.append u t) = lexRank u * n ^ b + lexRank t := by
  simp only [lexRank_apply, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
    Fin.val_rev, Fin.val_castAdd, Fin.val_natAdd, Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, ← pow_add]
    congr 2; omega
  · refine Finset.sum_congr rfl fun j _ => ?_
    congr 2; omega

/-- Pure `IsFO` formula testing if `y : Fin D → α` is the zero-padded lift of `x : Fin d → α`. -/
noncomputable def tuplePadEqL {L : FirstOrder.Language} {α : Type} (d D : ℕ) (hd : d ≤ D)
    (x : Fin d → α) (y : Fin D → α) : FOMFormula L α :=
  FOMFormula.iAnd fun i : Fin D =>
    if h : i.val < D - d then FOMFormula.isZero (y i)
    else FOMFormula.eq (y i) (x ⟨i.val - (D - d), by omega⟩)

theorem isFO_tuplePadEqL {L : FirstOrder.Language} {α : Type} (d D : ℕ) (hd : d ≤ D)
    (x : Fin d → α) (y : Fin D → α) :
    FOMFormula.IsFO (tuplePadEqL (L := L) d D hd x y) :=
  FOMFormula.isFO_iAnd _ fun i => by
    split_ifs
    · exact FOMFormula.isFO_isZero _
    · exact FOMFormula.isFO_eq _ _

/-- Zero-pad a `d`-tuple on the left to a `D`-tuple (`d ≤ D`) preserving `lexRank`. -/
@[expose] def padTupleLeft {n : ℕ} (hn : 0 < n) (d D : ℕ) (hd : d ≤ D) (x : Fin d → Fin n) :
    Fin D → Fin n :=
  fun i => if h : i.val < D - d then ⟨0, hn⟩ else x ⟨i.val - (D - d), by omega⟩

theorem lexRank_padTupleLeft {n : ℕ} (hn : 0 < n) (d D : ℕ) (hd : d ≤ D) (x : Fin d → Fin n) :
    lexRank (padTupleLeft hn d D hd x) = lexRank x := by
  have heq : Fin.append (fun _ : Fin (D - d) => (⟨0, hn⟩ : Fin n)) x =
      padTupleLeft hn d D hd x ∘ Fin.cast (Nat.sub_add_cancel hd) := by
    funext i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · simp only [Fin.append_left, Function.comp_apply, padTupleLeft, Fin.val_cast,
        Fin.val_castAdd, a.isLt, ↓reduceDIte]
    · simp only [Fin.append_right, Function.comp_apply, padTupleLeft, Fin.val_cast,
        Fin.val_natAdd, show ¬ (D - d + b.val < D - d) by omega, ↓reduceDIte]
      congr 1; exact Fin.ext (by simp)
  have hcast : ∀ {a b : ℕ} (h : a = b) (f : Fin b → Fin n),
      lexRank (f ∘ Fin.cast h) = lexRank f := by
    rintro _ _ rfl _; rfl
  rw [← hcast (Nat.sub_add_cancel hd) (padTupleLeft hn d D hd x), ← heq, lexRank_finAppend]
  have hz : lexRank (fun _ : Fin (D - d) => (⟨0, hn⟩ : Fin n)) = 0 := by simp [lexRank_apply]
  rw [hz, zero_mul, zero_add]

theorem realize_tuplePadEqL {L : FirstOrder.Language} {n : ℕ} (hn : 0 < n) [L.Structure (Fin n)]
    {α : Type} (d D : ℕ) (hd : d ≤ D) (x : Fin d → α) (y : Fin D → α) (env : α → Fin n) :
    (tuplePadEqL (L := L) d D hd x y).Realize env ↔
      (fun i => env (y i)) = padTupleLeft hn d D hd (fun j => env (x j)) := by
  simp only [tuplePadEqL, FOMFormula.realize_iAnd]
  constructor
  · intro hall
    funext i
    have hi := hall i
    unfold padTupleLeft
    split_ifs at hi ⊢ with h
    · rw [FOMFormula.realize_isZero] at hi; exact Fin.ext hi
    · rw [FOMFormula.realize_eq] at hi; exact hi
  · intro heq i
    have hi : env (y i) = padTupleLeft hn d D hd (fun j => env (x j)) i := congrFun heq i
    unfold padTupleLeft at hi
    split_ifs at hi ⊢ with h
    · rw [FOMFormula.realize_isZero, hi]
    · rw [FOMFormula.realize_eq, hi]

/-- Pure `IsFO` formula testing `lexRank x = 2 ^ lexRank e` (valid for all `n ≥ 1, D ≥ 1`). -/
noncomputable def tupleIsPow2L {L : FirstOrder.Language} [L.IsRelational] {α : Type} (D : ℕ)
    (x e : Fin D → α) : FOMFormula L α :=
  FOMFormula.and
    (tupleBitL D x e)
    (FOMFormula.alls D (FOMFormula.imp
      (FOMFormula.not (tupleEqL D Sum.inr (fun i => Sum.inl (e i))))
      (FOMFormula.not (tupleBitL D (fun i => Sum.inl (x i)) Sum.inr))))

theorem isFO_tupleIsPow2L {L : FirstOrder.Language} [L.IsRelational] {α : Type} (D : ℕ)
    (x e : Fin D → α) :
    FOMFormula.IsFO (tupleIsPow2L (L := L) D x e) :=
  ⟨isFO_tupleBitL D x e,
    FOMFormula.isFO_alls D _ ⟨isFO_tupleEqL D _ _, isFO_tupleBitL D _ _⟩⟩

theorem realize_tupleIsPow2L {L : FirstOrder.Language} [L.IsRelational] {n : ℕ} (hn : 0 < n)
    [L.Structure (Fin n)] {α : Type} (D : ℕ) (x e : Fin D → α) (env : α → Fin n) :
    (tupleIsPow2L (L := L) D x e).Realize env ↔
      lexRank (fun i => env (x i)) = 2 ^ lexRank (fun i => env (e i)) := by
  simp only [tupleIsPow2L, FOMFormula.realize_and, realize_tupleBitL hn, FOMFormula.realize_alls,
    FOMFormula.realize_imp, FOMFormula.realize_not, realize_tupleEqL, Sum.elim_inl, Sum.elim_inr]
  set xv := lexRank (fun i => env (x i))
  set ev := lexRank (fun i => env (e i))
  constructor
  · rintro ⟨he, hother⟩
    refine Nat.eq_of_testBit_eq fun p => ?_
    rw [Nat.testBit_two_pow]
    by_cases hpe : ev = p
    · subst hpe; simp [he]
    · simp only [decide_eq_false hpe]
      by_cases hplt : p < n ^ D
      · let pt : Fin D → Fin n := lexEquiv.symm ⟨p, hplt⟩
        have hpt : lexRank pt = p := congrArg Fin.val (lexEquiv.apply_symm_apply _)
        have h1 := hother pt (by change ¬ lexRank pt = ev; omega)
        change ¬ xv.testBit (lexRank pt) = true at h1
        rw [hpt] at h1
        exact Bool.eq_false_iff.mpr h1
      · have hxlt : xv < 2 ^ p :=
          lt_of_lt_of_le (lt_trans (lexRank_lt (fun i => env (x i))) Nat.lt_two_pow_self)
            (Nat.pow_le_pow_right (by decide) (by omega))
        exact testBit_eq_false_of_lt hxlt
  · intro heq
    rw [heq]
    refine ⟨by simp, fun pt hne => ?_⟩
    change ¬ lexRank pt = ev at hne
    change ¬ (2 ^ ev).testBit (lexRank pt) = true
    rw [Nat.testBit_two_pow]
    simp [Ne.symm hne]

/-- Exact characterization of `s ≤ ecMaxLen k N` for `s ≥ 1` via `2 ^ (s * bitWidth k + 1) < N`. -/
theorem le_ecMaxLen_iff_two_pow_lt {k N s : ℕ} (hs : 1 ≤ s) :
    s ≤ ecMaxLen k N ↔ 2 ^ (s * bitWidth k + 1) < N := by
  have hb := bitWidth_pos k
  have hmul_pos : 1 ≤ s * bitWidth k := Nat.mul_pos hs hb
  by_cases hN : N ≤ 1
  · rw [ecMaxLen_eq]
    simp only [hN, ↓reduceIte]
    have hpow : 4 ≤ 2 ^ (s * bitWidth k + 1) :=
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ (s * bitWidth k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · rw [ecMaxLen_eq]
    simp only [hN, ↓reduceIte]
    rw [Nat.le_div_iff_mul_le hb]
    have hN1 : N - 1 ≠ 0 := by omega
    constructor
    · intro hle
      have hlog : s * bitWidth k + 1 ≤ Nat.log 2 (N - 1) := by omega
      have hpow := (Nat.le_log_iff_pow_le (by decide : 1 < 2) hN1).mp hlog
      omega
    · intro hlt
      have hlog : s * bitWidth k + 1 ≤ Nat.log 2 (N - 1) :=
        (Nat.le_log_iff_pow_le (by decide : 1 < 2) hN1).mpr (by omega)
      omega

/-- Target EC length bound for `N ≤ c * n ^ m`:
`ecMaxLen k' N ≤ m * Nat.log 2 n + (m + Nat.log 2 c + 1)`. -/
theorem ecMaxLen_le_of_le_mul_pow {k' N n m c : ℕ} (hn : 0 < n) (_hc : 0 < c)
    (hN : N ≤ c * n ^ m) :
    ecMaxLen k' N ≤ m * Nat.log 2 n + (m + Nat.log 2 c + 1) := by
  by_cases hN1 : N ≤ 1
  · rw [ecMaxLen_eq]; simp [hN1]
  · rw [ecMaxLen_eq]
    simp only [hN1, ↓reduceIte]
    have h1 : (Nat.log 2 (N - 1) - 1) / bitWidth k' ≤ Nat.log 2 (N - 1) :=
      (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
    have hn_lt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
    have hc_lt : c < 2 ^ (Nat.log 2 c + 1) := Nat.lt_pow_succ_log_self (by decide) c
    have hpow_m : n ^ m ≤ (2 ^ (Nat.log 2 n + 1)) ^ m := Nat.pow_le_pow_left (le_of_lt hn_lt) m
    have hprod_lt : c * n ^ m < 2 ^ (m * Nat.log 2 n + (m + Nat.log 2 c + 1)) := by
      have hexp : 2 ^ (Nat.log 2 c + 1) * (2 ^ (Nat.log 2 n + 1)) ^ m =
          2 ^ (m * Nat.log 2 n + (m + Nat.log 2 c + 1)) := by
        rw [← pow_mul, ← pow_add]; congr 1; ring
      rw [← hexp]
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hc_lt (Nat.pow_pos hn))
        (Nat.mul_le_mul_left _ hpow_m)
    have hN_lt : N - 1 < 2 ^ (m * Nat.log 2 n + (m + Nat.log 2 c + 1)) := by omega
    have hlog_lt : Nat.log 2 (N - 1) < m * Nat.log 2 n + (m + Nat.log 2 c + 1) :=
      Nat.log_lt_of_lt_pow (by omega) hN_lt
    omega

end TupleEnc

end Papers.arxiv_1704_08705
