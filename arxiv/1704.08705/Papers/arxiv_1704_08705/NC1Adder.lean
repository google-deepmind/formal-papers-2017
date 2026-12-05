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

public import Papers.arxiv_1704_08705.NC1TreeOps

/-!
# DLOGTIME-Uniform `NC¹` Full-Adder Template, CSA Identities, and Ripple-Carry Adder

Provides:
- Pure Boolean full-adder arithmetic (`faSum`, `faCarry`, `fa_arith`), 4-to-2 carry-save adder
  telescoping identity (`csa4to2_sum`), and ripple-carry sum identity (`rippleAdd_sum`);
- Reusable 10-gate fan-in-2 full-adder gadget (`FAInput`, `faKind`, `faRelLevel`, `faChild`,
  `eval_faStage`) of depth `6`;
- `UniformBoolNC1MultiFamily.rippleAdd`, adding two `W`-bit binary integers computed by a uniform
  `NC¹` family in depth `O(W)`.
-/

public section

namespace Papers.arxiv_1704_08705

open Cslib.Logic.FO.Ordered (lexEquiv lexRank)

/-! ### Full-adder, 4-to-2 CSA, and ripple-carry arithmetic identities -/

/-- Cast `Bool` to `0` or `1` in `ℕ`. -/
@[expose] def boolToNat (b : Bool) : ℕ := if b then 1 else 0
theorem boolToNat_eq (b : Bool) : boolToNat b = if b then 1 else 0 := by rfl

/-- Full-adder sum bit `a ⊕ b ⊕ c`. -/
@[expose] def faSum (a b c : Bool) : Bool := xor (xor a b) c

/-- Full-adder carry bit `(a ∧ b) ∨ (c ∧ (a ∨ b))`. -/
@[expose] def faCarry (a b c : Bool) : Bool := (a && b) || (c && (a || b))

theorem fa_arith (a b c : Bool) :
    boolToNat a + boolToNat b + boolToNat c =
      boolToNat (faSum a b c) + 2 * boolToNat (faCarry a b c) := by
  cases a <;> cases b <;> cases c <;> decide

theorem bitStreamVal_succ_boolToNat (f : ℕ → Bool) (r : ℕ) :
    bitStreamVal f (r + 1) = bitStreamVal f r + boolToNat (f r) * 2 ^ r := by
  rw [bitStreamVal_succ]
  cases f r <;> simp [boolToNat]

/-- Exact carry-conservation identity for a 4-to-2 CSA step over the low `r` bits. -/
theorem csa4to2_sum_aux (a b c d : ℕ → Bool) :
    ∀ r : ℕ,
      let u := fun j => faSum (a j) (b j) (c j)
      let v := fun j => faCarry (a j) (b j) (c j)
      let vPrev := fun j => if j = 0 then false else v (j - 1)
      let s := fun j => faSum (u j) (d j) (vPrev j)
      let w := fun j => faCarry (u j) (d j) (vPrev j)
      let cOut := fun j => if j = 0 then false else w (j - 1)
      bitStreamVal s r + bitStreamVal cOut r +
        (if r = 0 then 0 else (boolToNat (v (r - 1)) + boolToNat (w (r - 1))) * 2 ^ r) =
      bitStreamVal a r + bitStreamVal b r + bitStreamVal c r + bitStreamVal d r
  | 0 => by simp [bitStreamVal_zero]
  | r + 1 => by
      dsimp only
      have ih := csa4to2_sum_aux a b c d r
      dsimp only at ih
      have hfa1 := fa_arith (a r) (b r) (c r)
      have hfa2 := fa_arith (faSum (a r) (b r) (c r)) (d r)
        (if r = 0 then false else faCarry (a (r - 1)) (b (r - 1)) (c (r - 1)))
      rw [bitStreamVal_succ_boolToNat, bitStreamVal_succ_boolToNat, bitStreamVal_succ_boolToNat,
        bitStreamVal_succ_boolToNat, bitStreamVal_succ_boolToNat, bitStreamVal_succ_boolToNat]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have h2r : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ, mul_comm]
      rw [h2r]
      have h1m : (boolToNat (a r) + boolToNat (b r) + boolToNat (c r)) * 2 ^ r =
          (boolToNat (faSum (a r) (b r) (c r)) + 2 * boolToNat (faCarry (a r) (b r) (c r))) *
            2 ^ r := congrArg (· * 2 ^ r) hfa1
      have h2m : (boolToNat (faSum (a r) (b r) (c r)) + boolToNat (d r) +
          boolToNat (if r = 0 then false else faCarry (a (r - 1)) (b (r - 1)) (c (r - 1)))) *
            2 ^ r =
          (boolToNat (faSum (faSum (a r) (b r) (c r)) (d r)
              (if r = 0 then false else faCarry (a (r - 1)) (b (r - 1)) (c (r - 1)))) +
            2 * boolToNat (faCarry (faSum (a r) (b r) (c r)) (d r)
              (if r = 0 then false else faCarry (a (r - 1)) (b (r - 1)) (c (r - 1))))) * 2 ^ r :=
        congrArg (· * 2 ^ r) hfa2
      cases r with
      | zero =>
          have hbf : boolToNat false = 0 := rfl
          simp only [↓reduceIte, hbf, add_zero, zero_mul] at ih h2m ⊢
          ring_nf at ih h1m h2m ⊢; linarith
      | succ k =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at ih h2m ⊢
          ring_nf at ih h1m h2m ⊢; linarith

/-- Overflow-free 4-to-2 CSA sum conservation when the 4-way sum is strictly below `2 ^ W`. -/
theorem csa4to2_sum {W : ℕ} (a b c d : ℕ → Bool)
    (hbd : bitStreamVal a W + bitStreamVal b W + bitStreamVal c W + bitStreamVal d W < 2 ^ W) :
    let u := fun j => faSum (a j) (b j) (c j)
    let v := fun j => faCarry (a j) (b j) (c j)
    let vPrev := fun j => if j = 0 then false else v (j - 1)
    let s := fun j => faSum (u j) (d j) (vPrev j)
    let w := fun j => faCarry (u j) (d j) (vPrev j)
    let cOut := fun j => if j = 0 then false else w (j - 1)
    bitStreamVal s W + bitStreamVal cOut W =
      bitStreamVal a W + bitStreamVal b W + bitStreamVal c W + bitStreamVal d W := by
  dsimp only
  have haux := csa4to2_sum_aux a b c d W
  dsimp only at haux
  cases W with
  | zero => simpa using haux
  | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at haux
      have hzero : boolToNat (faCarry (a k) (b k) (c k)) +
          boolToNat (faCarry (faSum (a k) (b k) (c k)) (d k)
            (if k = 0 then false else faCarry (a (k - 1)) (b (k - 1)) (c (k - 1)))) = 0 := by
        by_contra hne
        have hpos : 1 ≤ boolToNat (faCarry (a k) (b k) (c k)) +
            boolToNat (faCarry (faSum (a k) (b k) (c k)) (d k)
              (if k = 0 then false else faCarry (a (k - 1)) (b (k - 1)) (c (k - 1)))) := by omega
        have hmul : 2 ^ (k + 1) ≤ (boolToNat (faCarry (a k) (b k) (c k)) +
            boolToNat (faCarry (faSum (a k) (b k) (c k)) (d k)
              (if k = 0 then false else faCarry (a (k - 1)) (b (k - 1)) (c (k - 1))))) *
              2 ^ (k + 1) :=
          Nat.le_mul_of_pos_left _ hpos
        omega
      rw [hzero, zero_mul, add_zero] at haux
      exact haux

/-- Carry sequence of a ripple-carry adder on bit streams `a` and `b`. -/
@[expose] def rippleCarry (a b : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | j + 1 => faCarry (a j) (b j) (rippleCarry a b j)

/-- Sum bit `j` of a ripple-carry adder on bit streams `a` and `b`. -/
@[expose] def rippleSumBit (a b : ℕ → Bool) (j : ℕ) : Bool :=
  faSum (a j) (b j) (rippleCarry a b j)
theorem rippleSumBit_eq (a b : ℕ → Bool) (j : ℕ) :
    rippleSumBit a b j = faSum (a j) (b j) (rippleCarry a b j) := by rfl

theorem rippleAdd_sum_aux (a b : ℕ → Bool) :
    ∀ r : ℕ, bitStreamVal (rippleSumBit a b) r + boolToNat (rippleCarry a b r) * 2 ^ r =
      bitStreamVal a r + bitStreamVal b r
  | 0 => by simp [bitStreamVal_zero, rippleCarry, boolToNat]
  | r + 1 => by
      have ih := rippleAdd_sum_aux a b r
      have hfa := fa_arith (a r) (b r) (rippleCarry a b r)
      rw [bitStreamVal_succ_boolToNat, bitStreamVal_succ_boolToNat, bitStreamVal_succ_boolToNat]
      simp only [rippleSumBit, rippleCarry]
      have h2r : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ, mul_comm]
      rw [h2r]
      have h1m : (boolToNat (a r) + boolToNat (b r) + boolToNat (rippleCarry a b r)) * 2 ^ r =
          (boolToNat (faSum (a r) (b r) (rippleCarry a b r)) +
            2 * boolToNat (faCarry (a r) (b r) (rippleCarry a b r))) * 2 ^ r :=
        congrArg (· * 2 ^ r) hfa
      ring_nf at ih h1m ⊢; linarith

/-- Overflow-free ripple-carry addition identity when `val(a) + val(b) < 2 ^ W`. -/
theorem rippleAdd_sum {W : ℕ} (a b : ℕ → Bool)
    (hbd : bitStreamVal a W + bitStreamVal b W < 2 ^ W) :
    bitStreamVal (rippleSumBit a b) W = bitStreamVal a W + bitStreamVal b W := by
  have haux := rippleAdd_sum_aux a b W
  cases hc : rippleCarry a b W with
  | false =>
      simp only [hc, boolToNat, Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero] at haux
      exact haux
  | true =>
      simp only [hc, boolToNat, ↓reduceIte, one_mul] at haux
      omega

/-! ### Reusable 10-gate fan-in-2 full-adder gadget (depth 6) -/

/-- Wiring targets for the 10-gate fan-in-2 full-adder template. -/
inductive FAInput : Type where
  | inA : FAInput
  | inB : FAInput
  | inC : FAInput
  | internal (q : Fin 10) : FAInput
  deriving DecidableEq

/-- Gate kind of each of the 10 gates in a fan-in-2 full adder. -/
@[expose] def faKind : Fin 10 → BoolNC1GateKind
  | ⟨0, _⟩ => .and
  | ⟨1, _⟩ => .or
  | ⟨2, _⟩ => .not
  | ⟨3, _⟩ => .and
  | ⟨4, _⟩ => .and
  | ⟨5, _⟩ => .or
  | ⟨6, _⟩ => .or
  | ⟨7, _⟩ => .and
  | ⟨8, _⟩ => .not
  | ⟨9, _⟩ => .and

theorem faKind_ne_const_false (q : Fin 10) : faKind q ≠ .const false := by
  fin_cases q <;> simp [faKind]
theorem faKind_ne_input (q : Fin 10) : faKind q ≠ .input := by
  fin_cases q <;> simp [faKind]

/-- Relative topological layer (`1..6`) of each gate in the 10-gate full adder. -/
@[expose] def faRelLevel : Fin 10 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 3
  | ⟨4, _⟩ => 2
  | ⟨5, _⟩ => 3
  | ⟨6, _⟩ => 4
  | ⟨7, _⟩ => 4
  | ⟨8, _⟩ => 5
  | ⟨9, _⟩ => 6

/-- Child wire specification (`p = 0` left, `p = 1` right) for each gate in the full adder. -/
@[expose] def faChild : Fin 10 → Fin 2 → FAInput
  | ⟨0, _⟩, ⟨0, _⟩ => .inA
  | ⟨0, _⟩, ⟨1, _⟩ => .inB
  | ⟨1, _⟩, ⟨0, _⟩ => .inA
  | ⟨1, _⟩, ⟨1, _⟩ => .inB
  | ⟨2, _⟩, _ => .internal 0
  | ⟨3, _⟩, ⟨0, _⟩ => .internal 1
  | ⟨3, _⟩, ⟨1, _⟩ => .internal 2
  | ⟨4, _⟩, ⟨0, _⟩ => .inC
  | ⟨4, _⟩, ⟨1, _⟩ => .internal 1
  | ⟨5, _⟩, ⟨0, _⟩ => .internal 0
  | ⟨5, _⟩, ⟨1, _⟩ => .internal 4
  | ⟨6, _⟩, ⟨0, _⟩ => .internal 3
  | ⟨6, _⟩, ⟨1, _⟩ => .inC
  | ⟨7, _⟩, ⟨0, _⟩ => .internal 3
  | ⟨7, _⟩, ⟨1, _⟩ => .inC
  | ⟨8, _⟩, _ => .internal 7
  | ⟨9, _⟩, ⟨0, _⟩ => .internal 6
  | ⟨9, _⟩, ⟨1, _⟩ => .internal 8

theorem faRelLevel_pos (q : Fin 10) : 0 < faRelLevel q := by
  fin_cases q <;> decide

theorem faRelLevel_le (q : Fin 10) : faRelLevel q ≤ 6 := by
  fin_cases q <;> decide

theorem faChild_internal_lt (q q' : Fin 10) (p : Fin 2) (h : faChild q p = .internal q') :
    faRelLevel q' < faRelLevel q := by
  fin_cases q <;> fin_cases p <;>
    simp only [faChild, reduceCtorEq, FAInput.internal.injEq] at h <;> subst h <;> decide

/-- Evaluating any 10-gate full-adder instance yields `faCarry` at gate `5` and `faSum` at
gate `9`. -/
theorem eval_faStage {Gate : Type} [Fintype Gate] [DecidableEq Gate] {n : ℕ}
    (C : BoolNC1Circuit Gate n) (x : Fin n → Bool) (emb : Fin 10 → Gate) (gA gB gC : Gate)
    (hkind : ∀ q : Fin 10, C.kind (emb q) = faKind q)
    (hchild : ∀ (q : Fin 10) (p : Fin 2), C.child (emb q) p = match faChild q p with
      | .inA => gA
      | .inB => gB
      | .inC => gC
      | .internal q' => emb q') :
    C.evalGate x (emb 5) = faCarry (C.evalGate x gA) (C.evalGate x gB) (C.evalGate x gC) ∧
    C.evalGate x (emb 9) = faSum (C.evalGate x gA) (C.evalGate x gB) (C.evalGate x gC) := by
  have h0 : C.evalGate x (emb 0) = (C.evalGate x gA && C.evalGate x gB) := by
    rw [C.evalGate_and x (hkind 0), hchild 0 0, hchild 0 1]; rfl
  have h1 : C.evalGate x (emb 1) = (C.evalGate x gA || C.evalGate x gB) := by
    rw [C.evalGate_or x (hkind 1), hchild 1 0, hchild 1 1]; rfl
  have h2 : C.evalGate x (emb 2) = !(C.evalGate x (emb 0)) := by
    rw [C.evalGate_not x (hkind 2), hchild 2 0]; rfl
  have h3 : C.evalGate x (emb 3) = (C.evalGate x (emb 1) && C.evalGate x (emb 2)) := by
    rw [C.evalGate_and x (hkind 3), hchild 3 0, hchild 3 1]; rfl
  have h4 : C.evalGate x (emb 4) = (C.evalGate x gC && C.evalGate x (emb 1)) := by
    rw [C.evalGate_and x (hkind 4), hchild 4 0, hchild 4 1]; rfl
  have h5 : C.evalGate x (emb 5) = (C.evalGate x (emb 0) || C.evalGate x (emb 4)) := by
    rw [C.evalGate_or x (hkind 5), hchild 5 0, hchild 5 1]; rfl
  have h6 : C.evalGate x (emb 6) = (C.evalGate x (emb 3) || C.evalGate x gC) := by
    rw [C.evalGate_or x (hkind 6), hchild 6 0, hchild 6 1]; rfl
  have h7 : C.evalGate x (emb 7) = (C.evalGate x (emb 3) && C.evalGate x gC) := by
    rw [C.evalGate_and x (hkind 7), hchild 7 0, hchild 7 1]; rfl
  have h8 : C.evalGate x (emb 8) = !(C.evalGate x (emb 7)) := by
    rw [C.evalGate_not x (hkind 8), hchild 8 0]; rfl
  have h9 : C.evalGate x (emb 9) = (C.evalGate x (emb 6) && C.evalGate x (emb 8)) := by
    rw [C.evalGate_and x (hkind 9), hchild 9 0, hchild 9 1]; rfl
  rw [h5, h9, h8, h7, h6, h4, h3, h2, h1, h0]
  cases C.evalGate x gA <;> cases C.evalGate x gB <;> cases C.evalGate x gC <;> decide

/-! ### Generic `W`-bit ripple-carry adder in DLOGTIME-uniform `NC¹` -/

namespace UniformBoolNC1MultiFamily

section RippleAdd

variable {m H : ℕ} {P : ∀ n, 0 < n → (Fin n → Bool) → (Fin (m + H + 1) → Fin n) → Prop}

private abbrev raD (F : UniformBoolNC1MultiFamily (m + H + 1) P) : ℕ := max F.dim (m + H + 1)

private def raToOld (F : UniformBoolNC1MultiFamily (m + H + 1) P) : Fin F.dim → Fin (raD F) :=
  fun i => ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_max_left _ _)⟩

private def raToFree (F : UniformBoolNC1MultiFamily (m + H + 1) P) : Fin m → Fin (raD F) :=
  fun i => ⟨i.val, lt_of_lt_of_le (by omega) (Nat.le_max_right F.dim (m + H + 1))⟩

private def raToBit (F : UniformBoolNC1MultiFamily (m + H + 1) P) : Fin H → Fin (raD F) :=
  fun i => ⟨m + i.val, lt_of_lt_of_le (by omega) (Nat.le_max_right F.dim (m + H + 1))⟩

private def raMkBitTuple (F : UniformBoolNC1MultiFamily (m + H + 1) P) {n : ℕ} (hn : 0 < n)
    (v : Fin m → Fin n) (j : Fin H → Fin n) : Fin (raD F) → Fin n :=
  padTuple (d := raD F) hn (Fin.append v j)

private def raMkSelTuple (F : UniformBoolNC1MultiFamily (m + H + 1) P) {n : ℕ} (hn : 0 < n)
    (v : Fin m → Fin n) (j : Fin H → Fin n) (sel : Fin n) : Fin (raD F) → Fin n :=
  padTuple (d := raD F) hn (Fin.snoc (Fin.append v j) sel)

private theorem raMkBitTuple_comp_toFree (F : UniformBoolNC1MultiFamily (m + H + 1) P) {n : ℕ}
    (hn : 0 < n) (v : Fin m → Fin n) (j : Fin H → Fin n) :
    raMkBitTuple F hn v j ∘ raToFree F = v := by
  funext i
  simp only [Function.comp_apply, raMkBitTuple, padTuple_apply, raToFree,
    show i.val < m + H by omega, ↓reduceDIte]
  have : (⟨i.val, by omega⟩ : Fin (m + H)) = Fin.castAdd H i := rfl
  rw [this, Fin.append_left]

private theorem raMkBitTuple_comp_toBit (F : UniformBoolNC1MultiFamily (m + H + 1) P) {n : ℕ}
    (hn : 0 < n) (v : Fin m → Fin n) (j : Fin H → Fin n) :
    raMkBitTuple F hn v j ∘ raToBit F = j := by
  funext i
  simp only [Function.comp_apply, raMkBitTuple, padTuple_apply, raToBit,
    show m + i.val < m + H by omega, ↓reduceDIte]
  have : (⟨m + i.val, by omega⟩ : Fin (m + H)) = Fin.natAdd m i := rfl
  rw [this, Fin.append_right]

private theorem raMkBitTuple_eq_iff (F : UniformBoolNC1MultiFamily (m + H + 1) P) {n : ℕ}
    (hn : 0 < n) (v : Fin m → Fin n) (j : Fin H → Fin n) (u : Fin (raD F) → Fin n) :
    raMkBitTuple F hn v j = u ↔
      (∀ i : Fin m, v i = u (raToFree F i)) ∧
      (∀ i : Fin H, j i = u (raToBit F i)) ∧
      (∀ i : Fin (raD F), m + H ≤ i.val → (u i).val = 0) := by
  constructor
  · intro hu
    refine ⟨fun i => ?_, fun i => ?_, fun i hi => by
      rw [← hu]; simp [raMkBitTuple, padTuple_apply, Nat.not_lt.mpr hi]⟩
    · have hci := congrFun hu (raToFree F i)
      simp only [raMkBitTuple, padTuple_apply, raToFree,
        show i.val < m + H by omega, ↓reduceDIte] at hci
      have : (⟨i.val, by omega⟩ : Fin (m + H)) = Fin.castAdd H i := rfl
      rw [this, Fin.append_left] at hci; exact hci
    · have hci := congrFun hu (raToBit F i)
      simp only [raMkBitTuple, padTuple_apply, raToBit,
        show m + i.val < m + H by omega, ↓reduceDIte] at hci
      have : (⟨m + i.val, by omega⟩ : Fin (m + H)) = Fin.natAdd m i := rfl
      rw [this, Fin.append_right] at hci; exact hci
  · rintro ⟨hv, hj, ht⟩
    funext i
    by_cases hi : i.val < m + H
    · simp only [raMkBitTuple, padTuple_apply, hi, ↓reduceDIte]
      by_cases him : i.val < m
      · have : (⟨i.val, hi⟩ : Fin (m + H)) = Fin.castAdd H ⟨i.val, him⟩ := rfl
        rw [this, Fin.append_left]; exact hv ⟨i.val, him⟩
      · have : (⟨i.val, hi⟩ : Fin (m + H)) = Fin.natAdd m ⟨i.val - m, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [this, Fin.append_right]
        have hbi := hj ⟨i.val - m, by omega⟩
        have hi' : raToBit F ⟨i.val - m, by omega⟩ = i := Fin.ext (by dsimp [raToBit]; omega)
        rwa [hi'] at hbi
    · simp only [raMkBitTuple, padTuple_apply, hi, ↓reduceDIte]
      exact Fin.ext (ht i (Nat.le_of_not_lt hi)).symm

private theorem raMkSelTuple_eq_iff (F : UniformBoolNC1MultiFamily (m + H + 1) P) {n : ℕ}
    (hn : 0 < n) (v : Fin m → Fin n) (j : Fin H → Fin n) (sel : Fin n)
    (u : Fin (raD F) → Fin n) :
    raMkSelTuple F hn v j sel = u ↔
      (∀ i : Fin m, v i = u (raToFree F i)) ∧
      (∀ i : Fin H, j i = u (raToBit F i)) ∧
      sel = u ⟨m + H, lt_of_lt_of_le (by omega) (Nat.le_max_right F.dim (m + H + 1))⟩ ∧
      (∀ i : Fin (raD F), m + H + 1 ≤ i.val → (u i).val = 0) := by
  have hmH1 : m + H + 1 ≤ raD F := Nat.le_max_right _ _
  constructor
  · intro hu
    refine ⟨fun i => ?_, fun i => ?_, ?_, fun i hi => by
      rw [← hu]; simp [raMkSelTuple, padTuple_apply, Nat.not_lt.mpr hi]⟩
    · have hci := congrFun hu (raToFree F i)
      simp only [raMkSelTuple, padTuple_apply, raToFree,
        show i.val < m + H + 1 by omega, ↓reduceDIte] at hci
      have h1 : (⟨i.val, by omega⟩ : Fin (m + H + 1)) = Fin.castSucc ⟨i.val, by omega⟩ := rfl
      have h2 : (⟨i.val, by omega⟩ : Fin (m + H)) = Fin.castAdd H i := rfl
      rw [h1, Fin.snoc_castSucc, h2, Fin.append_left] at hci; exact hci
    · have hci := congrFun hu (raToBit F i)
      simp only [raMkSelTuple, padTuple_apply, raToBit,
        show m + i.val < m + H + 1 by omega, ↓reduceDIte] at hci
      have h1 : (⟨m + i.val, by omega⟩ : Fin (m + H + 1)) =
          Fin.castSucc ⟨m + i.val, by omega⟩ := rfl
      have h2 : (⟨m + i.val, by omega⟩ : Fin (m + H)) = Fin.natAdd m i := rfl
      rw [h1, Fin.snoc_castSucc, h2, Fin.append_right] at hci; exact hci
    · have hci := congrFun hu ⟨m + H, by omega⟩
      simp only [raMkSelTuple, padTuple_apply, show m + H < m + H + 1 by omega, ↓reduceDIte] at hci
      have h1 : (⟨m + H, by omega⟩ : Fin (m + H + 1)) = Fin.last (m + H) := rfl
      rw [h1, Fin.snoc_last] at hci; exact hci
  · rintro ⟨hv, hj, hsel, ht⟩
    funext i
    by_cases hi : i.val < m + H + 1
    · simp only [raMkSelTuple, padTuple_apply, hi, ↓reduceDIte]
      by_cases hi2 : i.val < m + H
      · have h1 : (⟨i.val, hi⟩ : Fin (m + H + 1)) = Fin.castSucc ⟨i.val, hi2⟩ := rfl
        rw [h1, Fin.snoc_castSucc]
        by_cases him : i.val < m
        · have h2 : (⟨i.val, hi2⟩ : Fin (m + H)) = Fin.castAdd H ⟨i.val, him⟩ := rfl
          rw [h2, Fin.append_left]; exact hv ⟨i.val, him⟩
        · have h2 : (⟨i.val, hi2⟩ : Fin (m + H)) = Fin.natAdd m ⟨i.val - m, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [h2, Fin.append_right]
          have hbi := hj ⟨i.val - m, by omega⟩
          have hi' : raToBit F ⟨i.val - m, by omega⟩ = i := Fin.ext (by dsimp [raToBit]; omega)
          rwa [hi'] at hbi
      · have h1 : (⟨i.val, hi⟩ : Fin (m + H + 1)) = Fin.last (m + H) := Fin.ext (by dsimp; omega)
        rw [h1, Fin.snoc_last]
        have hi' : (⟨m + H, by omega⟩ : Fin (raD F)) = i := Fin.ext (by dsimp; omega)
        rwa [hi'] at hsel
    · simp only [raMkSelTuple, padTuple_apply, hi, ↓reduceDIte]
      exact Fin.ext (ht i (Nat.le_of_not_lt hi)).symm

private def raTagEquiv (F : UniformBoolNC1MultiFamily (m + H + 1) P) :
    Fin (F.tags + 10 + 1) ≃ (Fin F.tags ⊕ Fin 10) ⊕ Unit :=
  (finSuccEquivLast.trans (Equiv.optionEquivSumPUnit _)).trans
    (finSumFinEquiv.symm.sumCongr (Equiv.refl Unit))

private def raFaTag (F : UniformBoolNC1MultiFamily (m + H + 1) P) (q : Fin 10) :
    Fin (F.tags + 10 + 1) :=
  (raTagEquiv F).symm (.inl (.inr q))

private def raZeroTag (F : UniformBoolNC1MultiFamily (m + H + 1) P) : Fin (F.tags + 10 + 1) :=
  (raTagEquiv F).symm (.inr ())

private noncomputable def raLtWFOM (isWidthFOM : FOMFormula emptyLanguage (Fin H)) :
    FOMFormula emptyLanguage (Fin H) :=
  FOMFormula.exs H (FOMFormula.and (isWidthFOM.relabel Sum.inr)
    (FOMFormula.tupleLt Sum.inl Sum.inr))

private theorem raLtWFOM_isFO {isWidthFOM : FOMFormula emptyLanguage (Fin H)}
    (hW_isFO : FOMFormula.IsFO isWidthFOM) : FOMFormula.IsFO (raLtWFOM isWidthFOM) :=
  FOMFormula.isFO_exs _ _ ⟨FOMFormula.isFO_relabel _ _ hW_isFO, FOMFormula.isFO_tupleLt _ _⟩

private theorem raLtWFOM_realize {W : ℕ → ℕ} (hW_lt : ∀ n, 2 ≤ n → W n < n ^ H)
    {isWidthFOM : FOMFormula emptyLanguage (Fin H)}
    (hW_spec : ∀ n, 2 ≤ n → ∀ w : Fin H → Fin n, isWidthFOM.Realize w ↔ lexRank w = W n)
    {n : ℕ} (hn : 2 ≤ n) (j : Fin H → Fin n) :
    (raLtWFOM isWidthFOM).Realize j ↔ lexRank j < W n := by
  simp only [raLtWFOM, FOMFormula.realize_exs, FOMFormula.realize_and, FOMFormula.realize_relabel,
    FOMFormula.realize_tupleLt, Sum.elim_inl, Sum.elim_inr]
  have c1 : ∀ w : Fin H → Fin n,
      (Sum.elim j w ∘ (Sum.inr : Fin H → Fin H ⊕ Fin H)) = w := fun _ => by funext i; rfl
  simp_rw [c1, hW_spec n hn]
  change (∃ w : Fin H → Fin n, lexRank w = W n ∧ lexRank j < lexRank w) ↔ _
  constructor
  · rintro ⟨w, hw, hlt⟩; omega
  · intro hlt
    let w : Fin H → Fin n := lexEquiv.symm ⟨W n, hW_lt n hn⟩
    have hw : lexRank w = W n := by
      change (lexEquiv (lexEquiv.symm _)).val = _; rw [lexEquiv.apply_symm_apply]
    exact ⟨w, hw, by omega⟩

private noncomputable def raCirc (W : ℕ → ℕ)
    (hW_lt : ∀ n, 2 ≤ n → W n < n ^ H)
    (F : UniformBoolNC1MultiFamily (m + H + 1) P) (n : ℕ) (hn : 0 < n) :
    BoolNC1Circuit (Fin (F.tags + 10 + 1) × (Fin (raD F) → Fin n)) n :=
  let d0 := (F.circuit n hn).depth
  if hn2 : 2 ≤ n then
    have hWlt := hW_lt n hn2
    { depth := d0 + 6 * W n
      level := fun g => match raTagEquiv F g.1 with
        | .inl (.inl s) =>
            ⟨((F.circuit n hn).level (s, g.2 ∘ raToOld F)).val, by
              have := ((F.circuit n hn).level (s, g.2 ∘ raToOld F)).isLt; omega⟩
        | .inl (.inr q) =>
            let j := lexRank (g.2 ∘ raToBit F)
            if hj : j < W n then ⟨d0 + 6 * j + faRelLevel q, by
              have := faRelLevel_le q; omega⟩
            else ⟨0, by omega⟩
        | .inr () => ⟨0, by omega⟩
      kind := fun g => match raTagEquiv F g.1 with
        | .inl (.inl s) => (F.circuit n hn).kind (s, g.2 ∘ raToOld F)
        | .inl (.inr q) =>
            if lexRank (g.2 ∘ raToBit F) < W n then faKind q else .const false
        | .inr () => .const false
      inputPos := fun g => match raTagEquiv F g.1 with
        | .inl (.inl s) => (F.circuit n hn).inputPos (s, g.2 ∘ raToOld F)
        | .inl (.inr _) => ⟨0, hn⟩
        | .inr () => ⟨0, hn⟩
      child := fun g p => match raTagEquiv F g.1 with
        | .inl (.inl s) =>
            let ch := (F.circuit n hn).child (s, g.2 ∘ raToOld F) p
            ((raTagEquiv F).symm (.inl (.inl ch.1)), padTuple (d := raD F) hn ch.2)
        | .inl (.inr q) =>
            let j := lexRank (g.2 ∘ raToBit F)
            if hj : j < W n then
              match faChild q p with
              | .inA =>
                  ((raTagEquiv F).symm (.inl (.inl F.outTag)),
                    raMkSelTuple F hn (g.2 ∘ raToFree F) (g.2 ∘ raToBit F) ⟨0, hn⟩)
              | .inB =>
                  ((raTagEquiv F).symm (.inl (.inl F.outTag)),
                    raMkSelTuple F hn (g.2 ∘ raToFree F) (g.2 ∘ raToBit F) ⟨1, by omega⟩)
              | .inC =>
                  if j = 0 then
                    (raZeroTag F, raMkBitTuple F hn (g.2 ∘ raToFree F) (g.2 ∘ raToBit F))
                  else (raFaTag F 5, raMkBitTuple F hn (g.2 ∘ raToFree F)
                    (lexEquiv.symm ⟨j - 1, by omega⟩))
              | .internal q' =>
                  (raFaTag F q', raMkBitTuple F hn (g.2 ∘ raToFree F) (g.2 ∘ raToBit F))
            else g
        | .inr () => g
      level_lt_left := fun g hg => by
        cases ht : raTagEquiv F g.1 with
        | inl ab => cases ab with
          | inl s =>
              simp only [ht] at hg ⊢
              rw [Fin.lt_def]; dsimp only
              have hlt := (F.circuit n hn).level_lt_left (s, g.2 ∘ raToOld F) hg
              have hpad : padTuple (d := raD F) hn
                  ((F.circuit n hn).child (s, g.2 ∘ raToOld F) 0).2 ∘ raToOld F =
                  ((F.circuit n hn).child (s, g.2 ∘ raToOld F) 0).2 :=
                funext fun i => by simp [padTuple_apply, raToOld, i.isLt]
              simp only [Equiv.apply_symm_apply, hpad]; exact hlt
          | inr q =>
              simp only [ht] at hg ⊢
              by_cases hj : lexRank (g.2 ∘ raToBit F) < W n
              · simp only [hj, ↓reduceDIte]
                fin_cases q <;> simp only [faChild]
                all_goals first
                  | (simp only [Equiv.apply_symm_apply]; rw [Fin.lt_def];
                     dsimp only [faRelLevel]; exact Nat.lt_of_lt_of_le (Fin.isLt _) (by omega))
                  | (simp only [raFaTag, Equiv.apply_symm_apply, raMkBitTuple_comp_toBit, hj,
                       ↓reduceDIte]; rw [Fin.lt_def]; dsimp only [faRelLevel]; omega)
                  | (by_cases hj0 : lexRank (g.2 ∘ raToBit F) = 0
                     · simp only [hj0, ↓reduceIte, raZeroTag, Equiv.apply_symm_apply]
                       rw [Fin.lt_def]; dsimp only [faRelLevel]; omega
                     · have hpred : lexRank (lexEquiv.symm ⟨lexRank (g.2 ∘ raToBit F) - 1,
                           by omega⟩ : Fin H → Fin n) = lexRank (g.2 ∘ raToBit F) - 1 := by
                         change (lexEquiv (lexEquiv.symm _)).val = _; rw [lexEquiv.apply_symm_apply]
                       have hlt1 : lexRank (g.2 ∘ raToBit F) - 1 < W n := by omega
                       simp only [hj0, ↓reduceIte, raFaTag, Equiv.apply_symm_apply,
                         raMkBitTuple_comp_toBit, hpred, hlt1, ↓reduceDIte]
                       rw [Fin.lt_def]; dsimp only [faRelLevel]; omega)
              · simp only [hj, ↓reduceIte] at hg; rcases hg with h | h | h <;> cases h
        | inr _ => simp only [ht] at hg; rcases hg with h | h | h <;> cases h
      level_lt_right := fun g hg => by
        cases ht : raTagEquiv F g.1 with
        | inl ab => cases ab with
          | inl s =>
              simp only [ht] at hg ⊢
              rw [Fin.lt_def]; dsimp only
              have hlt := (F.circuit n hn).level_lt_right (s, g.2 ∘ raToOld F) hg
              have hpad : padTuple (d := raD F) hn
                  ((F.circuit n hn).child (s, g.2 ∘ raToOld F) 1).2 ∘ raToOld F =
                  ((F.circuit n hn).child (s, g.2 ∘ raToOld F) 1).2 :=
                funext fun i => by simp [padTuple_apply, raToOld, i.isLt]
              simp only [Equiv.apply_symm_apply, hpad]; exact hlt
          | inr q =>
              simp only [ht] at hg ⊢
              by_cases hj : lexRank (g.2 ∘ raToBit F) < W n
              · simp only [hj, ↓reduceDIte]
                fin_cases q <;> simp only [faChild]
                all_goals first
                  | (simp only [Equiv.apply_symm_apply]; rw [Fin.lt_def];
                     dsimp only [faRelLevel]; exact Nat.lt_of_lt_of_le (Fin.isLt _) (by omega))
                  | (simp only [raFaTag, Equiv.apply_symm_apply, raMkBitTuple_comp_toBit, hj,
                       ↓reduceDIte]; rw [Fin.lt_def]; dsimp only [faRelLevel]; omega)
                  | (by_cases hj0 : lexRank (g.2 ∘ raToBit F) = 0
                     · simp only [hj0, ↓reduceIte, raZeroTag, Equiv.apply_symm_apply]
                       rw [Fin.lt_def]; dsimp only [faRelLevel]; omega
                     · have hpred : lexRank (lexEquiv.symm ⟨lexRank (g.2 ∘ raToBit F) - 1,
                           by omega⟩ : Fin H → Fin n) = lexRank (g.2 ∘ raToBit F) - 1 := by
                         change (lexEquiv (lexEquiv.symm _)).val = _; rw [lexEquiv.apply_symm_apply]
                       have hlt1 : lexRank (g.2 ∘ raToBit F) - 1 < W n := by omega
                       simp only [hj0, ↓reduceIte, raFaTag, Equiv.apply_symm_apply,
                         raMkBitTuple_comp_toBit, hpred, hlt1, ↓reduceDIte]
                       rw [Fin.lt_def]; dsimp only [faRelLevel]; omega)
              · simp only [hj, ↓reduceIte] at hg; rcases hg with h | h <;> cases h
        | inr _ => simp only [ht] at hg; rcases hg with h | h <;> cases h }
  else
    { depth := d0
      level := fun g => match raTagEquiv F g.1 with
        | .inl (.inl s) =>
            ⟨((F.circuit n hn).level (s, g.2 ∘ raToOld F)).val, by
              have := ((F.circuit n hn).level (s, g.2 ∘ raToOld F)).isLt; omega⟩
        | .inl (.inr _) => ⟨0, by omega⟩
        | .inr () => ⟨0, by omega⟩
      kind := fun g => match raTagEquiv F g.1 with
        | .inl (.inl s) => (F.circuit n hn).kind (s, g.2 ∘ raToOld F)
        | .inl (.inr _) => .const false
        | .inr () => .const false
      inputPos := fun g => match raTagEquiv F g.1 with
        | .inl (.inl s) => (F.circuit n hn).inputPos (s, g.2 ∘ raToOld F)
        | .inl (.inr _) => ⟨0, hn⟩
        | .inr () => ⟨0, hn⟩
      child := fun g p => match raTagEquiv F g.1 with
        | .inl (.inl s) =>
            let ch := (F.circuit n hn).child (s, g.2 ∘ raToOld F) p
            ((raTagEquiv F).symm (.inl (.inl ch.1)), padTuple (d := raD F) hn ch.2)
        | .inl (.inr _) => g
        | .inr () => g
      level_lt_left := fun g hg => by
        cases ht : raTagEquiv F g.1 with
        | inl ab => cases ab with
          | inl s =>
              simp only [ht] at hg ⊢
              rw [Fin.lt_def]; dsimp only
              have hlt := (F.circuit n hn).level_lt_left (s, g.2 ∘ raToOld F) hg
              have hpad : padTuple (d := raD F) hn
                  ((F.circuit n hn).child (s, g.2 ∘ raToOld F) 0).2 ∘ raToOld F =
                  ((F.circuit n hn).child (s, g.2 ∘ raToOld F) 0).2 :=
                funext fun i => by simp [padTuple_apply, raToOld, i.isLt]
              simp only [Equiv.apply_symm_apply, hpad]; exact hlt
          | inr _ => simp only [ht] at hg; rcases hg with h | h | h <;> cases h
        | inr _ => simp only [ht] at hg; rcases hg with h | h | h <;> cases h
      level_lt_right := fun g hg => by
        cases ht : raTagEquiv F g.1 with
        | inl ab => cases ab with
          | inl s =>
              simp only [ht] at hg ⊢
              rw [Fin.lt_def]; dsimp only
              have hlt := (F.circuit n hn).level_lt_right (s, g.2 ∘ raToOld F) hg
              have hpad : padTuple (d := raD F) hn
                  ((F.circuit n hn).child (s, g.2 ∘ raToOld F) 1).2 ∘ raToOld F =
                  ((F.circuit n hn).child (s, g.2 ∘ raToOld F) 1).2 :=
                funext fun i => by simp [padTuple_apply, raToOld, i.isLt]
              simp only [Equiv.apply_symm_apply, hpad]; exact hlt
          | inr _ => simp only [ht] at hg; rcases hg with h | h <;> cases h
        | inr _ => simp only [ht] at hg; rcases hg with h | h <;> cases h }

private noncomputable def raEqFreeFOM (F : UniformBoolNC1MultiFamily (m + H + 1) P) :
    FOMFormula emptyLanguage (Fin (raD F) ⊕ Fin (raD F)) :=
  FOMFormula.iAnd fun i : Fin m => FOMFormula.eq (.inl (raToFree F i)) (.inr (raToFree F i))

private noncomputable def raEqPrefFOM (F : UniformBoolNC1MultiFamily (m + H + 1) P) :
    FOMFormula emptyLanguage (Fin (raD F) ⊕ Fin (raD F)) :=
  FOMFormula.iAnd fun i : Fin (m + H) =>
    FOMFormula.eq (.inl ⟨i.val, lt_of_lt_of_le (by omega) (Nat.le_max_right F.dim (m + H + 1))⟩)
      (.inr ⟨i.val, lt_of_lt_of_le (by omega) (Nat.le_max_right F.dim (m + H + 1))⟩)

private noncomputable def raEqSelfFOM (F : UniformBoolNC1MultiFamily (m + H + 1) P) :
    FOMFormula emptyLanguage (Fin (raD F) ⊕ Fin (raD F)) :=
  FOMFormula.iAnd fun i : Fin (raD F) => FOMFormula.eq (.inl i) (.inr i)

private noncomputable def raKindFormula (isWidthFOM : FOMFormula emptyLanguage (Fin H))
    (F : UniformBoolNC1MultiFamily (m + H + 1) P)
    (t : Fin (F.tags + 10 + 1)) (k : BoolNC1GateKind) : FOMFormula emptyLanguage (Fin (raD F)) :=
  match raTagEquiv F t with
  | .inl (.inl s) => (F.kindFormula s k).relabel (raToOld F)
  | .inl (.inr q) =>
      let active := FOMFormula.and (isGeTwoFOM.relabel (Fin.elim0 : Fin 0 → Fin (raD F)))
        ((raLtWFOM isWidthFOM).relabel (raToBit F))
      if k = faKind q then active
      else if k = .const false then FOMFormula.not active
      else .bot
  | .inr () => if k = .const false then .top else .bot

private theorem ra_kind_isFO {isWidthFOM : FOMFormula emptyLanguage (Fin H)}
    (hW_isFO : FOMFormula.IsFO isWidthFOM)
    (F : UniformBoolNC1MultiFamily (m + H + 1) P)
    (t : Fin (F.tags + 10 + 1)) (k : BoolNC1GateKind) :
    FOMFormula.IsFO (raKindFormula isWidthFOM F t k) := by
  unfold raKindFormula
  cases raTagEquiv F t with
  | inl ab => cases ab with
    | inl s => exact FOMFormula.isFO_relabel _ _ (F.kind_isFO s k)
    | inr q =>
        have hA : FOMFormula.IsFO
            (FOMFormula.and (isGeTwoFOM.relabel (Fin.elim0 : Fin 0 → Fin (raD F)))
              ((raLtWFOM isWidthFOM).relabel (raToBit F))) :=
          ⟨FOMFormula.isFO_relabel _ _ isFO_isGeTwoFOM,
            FOMFormula.isFO_relabel _ _ (raLtWFOM_isFO hW_isFO)⟩
        dsimp only; split_ifs
        · exact hA
        · exact hA
        · exact FOMFormula.isFO_bot
  | inr u => cases u; dsimp only; split_ifs <;> simp

private theorem ra_kind_spec {W : ℕ → ℕ}
    (hW_lt : ∀ n, 2 ≤ n → W n < n ^ H)
    {isWidthFOM : FOMFormula emptyLanguage (Fin H)}
    (hW_spec : ∀ n, 2 ≤ n → ∀ w : Fin H → Fin n, isWidthFOM.Realize w ↔ lexRank w = W n)
    (F : UniformBoolNC1MultiFamily (m + H + 1) P)
    (n : ℕ) (hn : 0 < n) (t : Fin (F.tags + 10 + 1)) (k : BoolNC1GateKind)
    (u : Fin (raD F) → Fin n) :
    (raCirc W hW_lt F n hn).kind (t, u) = k ↔
      FOMFormula.Realize (raKindFormula isWidthFOM F t k) u := by
  unfold raKindFormula
  cases h : raTagEquiv F t with
  | inl ab => cases ab with
    | inl s =>
        by_cases hn2 : 2 ≤ n <;>
          simpa [raCirc, hn2, h, FOMFormula.realize_relabel] using
            F.kind_spec n hn s k (u ∘ raToOld F)
    | inr q =>
        have hne : faKind q ≠ .const false := by fin_cases q <;> simp [faKind]
        by_cases hn2 : 2 ≤ n
        · simp only [raCirc, hn2, ↓reduceDIte, h]
          have hA : (FOMFormula.and (isGeTwoFOM.relabel (Fin.elim0 : Fin 0 → Fin (raD F)))
              ((raLtWFOM isWidthFOM).relabel (raToBit F))).Realize u ↔
                lexRank (u ∘ raToBit F) < W n := by
            simp [FOMFormula.realize_and, FOMFormula.realize_relabel,
              realize_isGeTwoFOM hn, hn2, raLtWFOM_realize hW_lt hW_spec hn2]
          by_cases hk1 : k = faKind q
          · subst hk1; simp only [↓reduceIte, hA]
            by_cases hj : lexRank (u ∘ raToBit F) < W n <;> simp [hj, hne.symm]
          · by_cases hk2 : k = .const false
            · subst hk2; simp only [hk1, ↓reduceIte, FOMFormula.realize_not, hA]
              by_cases hj : lexRank (u ∘ raToBit F) < W n <;> simp [hj, hne]
            · simp only [hk1, hk2, ↓reduceIte, FOMFormula.realize_bot, iff_false]
              by_cases hj : lexRank (u ∘ raToBit F) < W n <;> simp [hj, Ne.symm hk1, Ne.symm hk2]
        · simp only [raCirc, hn2, ↓reduceDIte, h]
          have hA : ¬ (FOMFormula.and (isGeTwoFOM.relabel (Fin.elim0 : Fin 0 → Fin (raD F)))
              ((raLtWFOM isWidthFOM).relabel (raToBit F))).Realize u := by
            simp [FOMFormula.realize_and, FOMFormula.realize_relabel,
              realize_isGeTwoFOM hn, hn2]
          by_cases hk1 : k = faKind q
          · subst hk1; simp [hne.symm, hA]
          · by_cases hk2 : k = .const false
            · subst hk2; simp [hk1, hA]
            · simp [hk1, hk2, Ne.symm hk2]
  | inr u =>
      cases u
      by_cases hn2 : 2 ≤ n <;>
        · simp only [raCirc, hn2, ↓reduceDIte, h]
          by_cases hk : k = .const false <;> simp [hk, eq_comm]

private noncomputable def raInputFormula (F : UniformBoolNC1MultiFamily (m + H + 1) P)
    (t : Fin (F.tags + 10 + 1)) : FOMFormula emptyLanguage (Fin (raD F) ⊕ Fin 1) :=
  match raTagEquiv F t with
  | .inl (.inl s) => (F.inputFormula s).relabel (Sum.map (raToOld F) id)
  | _ => .bot

private theorem ra_input_spec {W : ℕ → ℕ}
    (hW_lt : ∀ n, 2 ≤ n → W n < n ^ H)
    (F : UniformBoolNC1MultiFamily (m + H + 1) P)
    (n : ℕ) (hn : 0 < n) (t : Fin (F.tags + 10 + 1)) (u : Fin (raD F) → Fin n) (i : Fin n)
    (hk : (raCirc W hW_lt F n hn).kind (t, u) = .input) :
    (raCirc W hW_lt F n hn).inputPos (t, u) = i ↔
      FOMFormula.Realize (raInputFormula F t) (Sum.elim u fun _ => i) := by
  unfold raInputFormula
  cases h : raTagEquiv F t with
  | inl ab => cases ab with
    | inl s =>
        have hc : (Sum.elim u (fun _ : Fin 1 => i) ∘ Sum.map (raToOld F) id) =
            Sum.elim (u ∘ raToOld F) (fun _ => i) := by funext z; cases z <;> rfl
        by_cases hn2 : 2 ≤ n <;>
          (simp only [raCirc, hn2, ↓reduceDIte, h] at hk ⊢;
           rw [FOMFormula.realize_relabel, hc]; exact F.input_spec n hn s (u ∘ raToOld F) i hk)
    | inr q =>
        have hni : faKind q ≠ .input := by fin_cases q <;> simp [faKind]
        by_cases hn2 : 2 ≤ n
        · simp only [raCirc, hn2, ↓reduceDIte, h] at hk; split_ifs at hk; exact absurd hk hni
        · simp [raCirc, hn2, h] at hk
  | inr _ => by_cases hn2 : 2 ≤ n <;> simp [raCirc, hn2, h] at hk

private noncomputable def raChildFormula (isWidthFOM : FOMFormula emptyLanguage (Fin H))
    (F : UniformBoolNC1MultiFamily (m + H + 1) P)
    (t₁ t₂ : Fin (F.tags + 10 + 1)) (p : Fin 2) :
    FOMFormula emptyLanguage (Fin (raD F) ⊕ Fin (raD F)) :=
  match raTagEquiv F t₁, raTagEquiv F t₂ with
  | .inl (.inl s₁), .inl (.inl s₂) =>
      FOMFormula.and ((F.childFormula s₁ s₂ p).relabel (Sum.map (raToOld F) (raToOld F)))
        ((isZeroTailFOM F.dim (raD F)).relabel Sum.inr)
  | .inl (.inr q₁), .inl (.inl s₂) =>
      if s₂ = F.outTag then
        let active := FOMFormula.and
          (isGeTwoFOM.relabel (Fin.elim0 : Fin 0 → Fin (raD F) ⊕ Fin (raD F)))
          ((raLtWFOM isWidthFOM).relabel ((Sum.inl : Fin (raD F) → _) ∘ raToBit F))
        match faChild q₁ p with
        | .inA => FOMFormula.and active (FOMFormula.and (raEqPrefFOM F)
            (FOMFormula.and
              (FOMFormula.isZero
                (.inr ⟨m + H, lt_of_lt_of_le (by omega) (Nat.le_max_right F.dim (m + H + 1))⟩))
              ((isZeroTailFOM (m + H + 1) (raD F)).relabel Sum.inr)))
        | .inB => FOMFormula.and active (FOMFormula.and (raEqPrefFOM F)
            (FOMFormula.and
              (FOMFormula.isOne
                (.inr ⟨m + H, lt_of_lt_of_le (by omega) (Nat.le_max_right F.dim (m + H + 1))⟩))
              ((isZeroTailFOM (m + H + 1) (raD F)).relabel Sum.inr)))
        | _ => .bot
      else .bot
  | .inl (.inr q₁), .inl (.inr q₂) =>
      let active := FOMFormula.and
        (isGeTwoFOM.relabel (Fin.elim0 : Fin 0 → Fin (raD F) ⊕ Fin (raD F)))
        ((raLtWFOM isWidthFOM).relabel ((Sum.inl : Fin (raD F) → _) ∘ raToBit F))
      let stepSelf := if q₁ = q₂ then FOMFormula.and (FOMFormula.not active) (raEqSelfFOM F)
        else .bot
      let stepAct := match faChild q₁ p with
        | .inC =>
            if q₂ = 5 then
              FOMFormula.and active (FOMFormula.and
                (FOMFormula.not
                  ((tupleIsZeroFOM H).relabel ((Sum.inl : Fin (raD F) → _) ∘ raToBit F)))
                (FOMFormula.and (raEqFreeFOM F) (FOMFormula.and
                  ((tupleSuccFOM H).relabel
                    (Sum.elim ((Sum.inr : Fin (raD F) → _) ∘ raToBit F)
                      ((Sum.inl : Fin (raD F) → _) ∘ raToBit F)))
                  ((isZeroTailFOM (m + H) (raD F)).relabel Sum.inr))))
            else .bot
        | .internal q' =>
            if q₂ = q' then
              FOMFormula.and active (FOMFormula.and (raEqPrefFOM F)
                ((isZeroTailFOM (m + H) (raD F)).relabel Sum.inr))
            else .bot
        | _ => .bot
      FOMFormula.or stepAct stepSelf
  | .inl (.inr q₁), .inr () =>
      match faChild q₁ p with
      | .inC =>
          FOMFormula.and (isGeTwoFOM.relabel Fin.elim0)
            (FOMFormula.and
              ((raLtWFOM isWidthFOM).relabel ((Sum.inl : Fin (raD F) → _) ∘ raToBit F))
              (FOMFormula.and
                ((tupleIsZeroFOM H).relabel ((Sum.inl : Fin (raD F) → _) ∘ raToBit F))
                (FOMFormula.and (raEqPrefFOM F)
                  ((isZeroTailFOM (m + H) (raD F)).relabel Sum.inr))))
      | _ => .bot
  | .inr (), .inr () => raEqSelfFOM F
  | _, _ => .bot

private theorem ra_child_isFO {isWidthFOM : FOMFormula emptyLanguage (Fin H)}
    (hW_isFO : FOMFormula.IsFO isWidthFOM)
    (F : UniformBoolNC1MultiFamily (m + H + 1) P)
    (t₁ t₂ : Fin (F.tags + 10 + 1)) (p : Fin 2) :
    FOMFormula.IsFO (raChildFormula isWidthFOM F t₁ t₂ p) := by
  unfold raChildFormula
  have hEqF : FOMFormula.IsFO (raEqFreeFOM F) :=
    FOMFormula.isFO_iAnd _ fun _ => FOMFormula.isFO_eq _ _
  have hEqP : FOMFormula.IsFO (raEqPrefFOM F) :=
    FOMFormula.isFO_iAnd _ fun _ => FOMFormula.isFO_eq _ _
  have hEqS : FOMFormula.IsFO (raEqSelfFOM F) :=
    FOMFormula.isFO_iAnd _ fun _ => FOMFormula.isFO_eq _ _
  have hG : FOMFormula.IsFO (isGeTwoFOM.relabel (Fin.elim0 : Fin 0 → Fin (raD F) ⊕ Fin (raD F))) :=
    FOMFormula.isFO_relabel _ _ isFO_isGeTwoFOM
  have hL : FOMFormula.IsFO
      ((raLtWFOM isWidthFOM).relabel
        ((Sum.inl : Fin (raD F) → Fin (raD F) ⊕ Fin (raD F)) ∘ raToBit F)) :=
    FOMFormula.isFO_relabel _ _ (raLtWFOM_isFO hW_isFO)
  have hZ : FOMFormula.IsFO
      ((tupleIsZeroFOM H).relabel
        ((Sum.inl : Fin (raD F) → Fin (raD F) ⊕ Fin (raD F)) ∘ raToBit F)) :=
    FOMFormula.isFO_relabel _ _ (isFO_tupleIsZeroFOM H)
  cases raTagEquiv F t₁ with
  | inl ab₁ => cases ab₁ with
    | inl s₁ => cases raTagEquiv F t₂ with
      | inl ab₂ => cases ab₂ with
        | inl s₂ =>
            exact ⟨FOMFormula.isFO_relabel _ _ (F.child_isFO s₁ s₂ p),
              FOMFormula.isFO_relabel _ _ (isFO_isZeroTailFOM _ _)⟩
        | inr _ => exact FOMFormula.isFO_bot
      | inr _ => exact FOMFormula.isFO_bot
    | inr q₁ => cases raTagEquiv F t₂ with
      | inl ab₂ => cases ab₂ with
        | inl s₂ =>
            dsimp only; split_ifs
            · cases faChild q₁ p with
              | inA => exact ⟨⟨hG, hL⟩, ⟨hEqP, ⟨FOMFormula.isFO_isZero _,
                  FOMFormula.isFO_relabel _ _ (isFO_isZeroTailFOM _ _)⟩⟩⟩
              | inB => exact ⟨⟨hG, hL⟩, ⟨hEqP, ⟨FOMFormula.isFO_isOne _,
                  FOMFormula.isFO_relabel _ _ (isFO_isZeroTailFOM _ _)⟩⟩⟩
              | inC | internal _ => exact FOMFormula.isFO_bot
            · exact FOMFormula.isFO_bot
        | inr q₂ =>
            refine ⟨?_, ?_⟩
            · cases faChild q₁ p with
              | inA | inB => exact FOMFormula.isFO_bot
              | inC =>
                  dsimp only; split_ifs
                  · exact ⟨⟨hG, hL⟩, ⟨hZ, ⟨hEqF,
                      ⟨FOMFormula.isFO_relabel _ _ (isFO_tupleSuccFOM H),
                        FOMFormula.isFO_relabel _ _ (isFO_isZeroTailFOM _ _)⟩⟩⟩⟩
                  · exact FOMFormula.isFO_bot
              | internal q' =>
                  dsimp only; split_ifs
                  · exact ⟨⟨hG, hL⟩, ⟨hEqP,
                      FOMFormula.isFO_relabel _ _ (isFO_isZeroTailFOM _ _)⟩⟩
                  · exact FOMFormula.isFO_bot
            · split_ifs
              · exact ⟨⟨hG, hL⟩, hEqS⟩
              · exact FOMFormula.isFO_bot
      | inr u =>
          cases u
          dsimp only
          cases faChild q₁ p with
          | inC => exact ⟨hG, ⟨hL, ⟨hZ, ⟨hEqP,
              FOMFormula.isFO_relabel _ _ (isFO_isZeroTailFOM _ _)⟩⟩⟩⟩
          | inA | inB | internal _ => exact FOMFormula.isFO_bot
  | inr u =>
      cases u
      cases raTagEquiv F t₂ with
      | inl _ => exact FOMFormula.isFO_bot
      | inr u₂ => cases u₂; exact hEqS

private theorem ra_child_spec {W : ℕ → ℕ}
    (hW_lt : ∀ n, 2 ≤ n → W n < n ^ H)
    {isWidthFOM : FOMFormula emptyLanguage (Fin H)}
    (hW_spec : ∀ n, 2 ≤ n → ∀ w : Fin H → Fin n, isWidthFOM.Realize w ↔ lexRank w = W n)
    (F : UniformBoolNC1MultiFamily (m + H + 1) P)
    (n : ℕ) (hn : 0 < n) (t₁ t₂ : Fin (F.tags + 10 + 1)) (p : Fin 2)
    (u₁ u₂ : Fin (raD F) → Fin n) :
    (raCirc W hW_lt F n hn).child (t₁, u₁) p = (t₂, u₂) ↔
      FOMFormula.Realize (raChildFormula isWidthFOM F t₁ t₂ p) (Sum.elim u₁ u₂) := by
  have hmH1 : m + H + 1 ≤ raD F := Nat.le_max_right _ _
  have hmH : m + H ≤ raD F := le_trans (Nat.le_succ _) hmH1
  have hpref_iff : ∀ u : Fin (raD F) → Fin n,
      (∀ i : Fin (m + H), u₁ ⟨i.val, lt_of_lt_of_le (by omega) hmH1⟩ =
        u ⟨i.val, lt_of_lt_of_le (by omega) hmH1⟩) ↔
      ((∀ i : Fin m, u₁ (raToFree F i) = u (raToFree F i)) ∧
       (∀ i : Fin H, u₁ (raToBit F i) = u (raToBit F i))) := fun u => by
    constructor
    · intro hp; exact ⟨fun i => hp ⟨i.val, by omega⟩, fun i => hp ⟨m + i.val, by omega⟩⟩
    · rintro ⟨hf, hb⟩ i
      by_cases hi : i.val < m
      · exact hf ⟨i.val, hi⟩
      · have := hb ⟨i.val - m, by omega⟩
        have hi' : raToBit F ⟨i.val - m, by omega⟩ = ⟨i.val, lt_of_lt_of_le (by omega) hmH1⟩ :=
          Fin.ext (by dsimp [raToBit]; omega)
        rwa [hi'] at this
  have cL : (Sum.elim u₁ u₂ ∘ ((Sum.inl : Fin (raD F) → _) ∘ raToBit F)) = u₁ ∘ raToBit F := by
    funext i; rfl
  have cS : (Sum.elim u₁ u₂ ∘
      Sum.elim ((Sum.inr : Fin (raD F) → _) ∘ raToBit F)
        ((Sum.inl : Fin (raD F) → _) ∘ raToBit F)) =
      Sum.elim (u₂ ∘ raToBit F) (u₁ ∘ raToBit F) := by funext z; cases z <;> rfl
  unfold raChildFormula
  cases h1 : raTagEquiv F t₁ with
  | inl ab₁ => cases ab₁ with
    | inl s₁ => cases h2 : raTagEquiv F t₂ with
      | inl ab₂ => cases ab₂ with
        | inl s₂ =>
            have hc : (Sum.elim u₁ u₂ ∘ Sum.map (raToOld F) (raToOld F)) =
                Sum.elim (u₁ ∘ raToOld F) (u₂ ∘ raToOld F) := by funext z; cases z <;> rfl
            by_cases hn2 : 2 ≤ n <;>
              · simp only [raCirc, hn2, ↓reduceDIte, h1, Prod.mk.injEq,
                  FOMFormula.realize_and, FOMFormula.realize_relabel]
                rw [hc, realize_isZeroTailFOM,
                  ← F.child_spec n hn s₁ s₂ p (u₁ ∘ raToOld F) (u₂ ∘ raToOld F)]
                constructor
                · rintro ⟨ht, hu⟩
                  have hs : ((F.circuit n hn).child (s₁, u₁ ∘ raToOld F) p).1 = s₂ := by
                    have := congrArg (raTagEquiv F) ht
                    simp only [Equiv.apply_symm_apply, h2] at this
                    injection this with h'; injection h'
                  refine ⟨Prod.ext hs (funext fun i => ?_), fun i hi => by
                    rw [← hu]; simp [padTuple_apply, Nat.not_lt.mpr hi]⟩
                  have hci := congrFun hu (raToOld F i)
                  simp only [padTuple_apply, raToOld, i.isLt, ↓reduceDIte] at hci; exact hci
                · rintro ⟨hch, hzero⟩
                  refine ⟨(raTagEquiv F).injective (by simp [(Prod.mk.inj hch).1, h2]),
                    funext fun i => ?_⟩
                  by_cases hi : i.val < F.dim
                  · rw [(Prod.mk.inj hch).2, padTuple_apply_lt hn _ hi]; rfl
                  · rw [padTuple_apply_ge hn _ (Nat.le_of_not_lt hi)]
                    exact Fin.ext (hzero i (Nat.le_of_not_lt hi)).symm
        | inr _ =>
            by_cases hn2 : 2 ≤ n <;>
              (simp only [raCirc, hn2, ↓reduceDIte, h1, Prod.mk.injEq, FOMFormula.realize_bot,
                iff_false, not_and];
               intro ht _; have := congrArg (raTagEquiv F) ht; simp [h2] at this)
      | inr _ =>
          by_cases hn2 : 2 ≤ n <;>
            (simp only [raCirc, hn2, ↓reduceDIte, h1, Prod.mk.injEq, FOMFormula.realize_bot,
              iff_false, not_and];
             intro ht _; have := congrArg (raTagEquiv F) ht; simp [h2] at this)
    | inr q₁ => cases h2 : raTagEquiv F t₂ with
      | inl ab₂ => cases ab₂ with
        | inl s₂ =>
            have hnot_self : t₁ ≠ t₂ := fun h => by
              have := congrArg (raTagEquiv F) h; simp [h1, h2] at this
            have hnot_fa : ∀ q, raFaTag F q ≠ t₂ := fun q h => by
              have := congrArg (raTagEquiv F) h; simp [raFaTag, h2] at this
            have hnot_z : raZeroTag F ≠ t₂ := fun h => by
              have := congrArg (raTagEquiv F) h; simp [raZeroTag, h2] at this
            by_cases hn2 : 2 ≤ n
            · simp only [raCirc, hn2, ↓reduceDIte, h1]
              by_cases hs : s₂ = F.outTag
              · subst hs
                have htag : (raTagEquiv F).symm (.inl (.inl F.outTag)) = t₂ :=
                  (raTagEquiv F).injective (by simp [h2])
                simp only [↓reduceIte]
                cases hfc : faChild q₁ p with
                | inA =>
                    simp only [FOMFormula.realize_and, FOMFormula.realize_relabel,
                      realize_isGeTwoFOM hn, hn2, true_and, cL, raLtWFOM_realize hW_lt hW_spec hn2,
                      raEqPrefFOM, FOMFormula.realize_iAnd, FOMFormula.realize_eq,
                      FOMFormula.realize_isZero, realize_isZeroTailFOM,
                      Sum.elim_inl, Sum.elim_inr, hpref_iff]
                    by_cases hj : lexRank (u₁ ∘ raToBit F) < W n
                    · simp only [hj, ↓reduceDIte, Prod.mk.injEq, htag, true_and,
                        raMkSelTuple_eq_iff F hn]
                      constructor
                      · rintro ⟨hf, hb, hsel, ht⟩; exact ⟨⟨hf, hb⟩, by rw [← hsel], ht⟩
                      · rintro ⟨⟨hf, hb⟩, hsel, ht⟩; exact ⟨hf, hb, Fin.ext hsel.symm, ht⟩
                    · simp [hj, hnot_self]
                | inB =>
                    simp only [FOMFormula.realize_and, FOMFormula.realize_relabel,
                      realize_isGeTwoFOM hn, hn2, true_and, cL, raLtWFOM_realize hW_lt hW_spec hn2,
                      raEqPrefFOM, FOMFormula.realize_iAnd, FOMFormula.realize_eq,
                      FOMFormula.realize_isOne, realize_isZeroTailFOM,
                      Sum.elim_inl, Sum.elim_inr, hpref_iff]
                    by_cases hj : lexRank (u₁ ∘ raToBit F) < W n
                    · simp only [hj, ↓reduceDIte, Prod.mk.injEq, htag, true_and,
                        raMkSelTuple_eq_iff F hn]
                      constructor
                      · rintro ⟨hf, hb, hsel, ht⟩; exact ⟨⟨hf, hb⟩, by rw [← hsel], ht⟩
                      · rintro ⟨⟨hf, hb⟩, hsel, ht⟩; exact ⟨hf, hb, Fin.ext hsel.symm, ht⟩
                    · simp [hj, hnot_self]
                | inC =>
                    simp only [FOMFormula.realize_bot, iff_false]
                    split_ifs <;> simp [hnot_self, hnot_fa, hnot_z]
                | internal q' =>
                    simp only [FOMFormula.realize_bot, iff_false]
                    split_ifs <;> simp [hnot_self, hnot_fa]
              · simp only [hs, ↓reduceIte, FOMFormula.realize_bot, iff_false]
                have hnot_out : (raTagEquiv F).symm (.inl (.inl F.outTag)) ≠ t₂ := fun h => by
                  have := congrArg (raTagEquiv F) h; simp [h2, Ne.symm hs] at this
                cases faChild q₁ p <;> split_ifs <;>
                  simp [hnot_self, hnot_fa, hnot_z, hnot_out]
            · simp only [raCirc, hn2, ↓reduceDIte, h1, Prod.mk.injEq, hnot_self, false_and,
                false_iff]
              by_cases hs : s₂ = F.outTag
              · simp only [hs, ↓reduceIte]
                cases faChild q₁ p <;>
                  simp [FOMFormula.realize_and, FOMFormula.realize_relabel,
                    realize_isGeTwoFOM hn, hn2]
              · simp [hs]
        | inr q₂ =>
            have hnot_out : (raTagEquiv F).symm (.inl (.inl F.outTag)) ≠ t₂ := fun h => by
              have := congrArg (raTagEquiv F) h; simp [h2] at this
            have hnot_z : raZeroTag F ≠ t₂ := fun h => by
              have := congrArg (raTagEquiv F) h; simp [raZeroTag, h2] at this
            have hfa_eq : ∀ q, raFaTag F q = t₂ ↔ q = q₂ := fun q =>
              ⟨fun h => by
                have := congrArg (raTagEquiv F) h
                simp only [raFaTag, Equiv.apply_symm_apply, h2] at this
                injection this with h'; injection h',
               fun h => (raTagEquiv F).injective (by simp [raFaTag, h, h2])⟩
            have ht12_iff : t₁ = t₂ ↔ q₁ = q₂ :=
              ⟨fun h => by
                have := congrArg (raTagEquiv F) h; simp only [h1, h2] at this
                injection this with h'; injection h',
               fun h => (raTagEquiv F).injective (by simp [h1, h2, h])⟩
            by_cases hn2 : 2 ≤ n
            · simp only [raCirc, hn2, ↓reduceDIte, h1, FOMFormula.realize_or]
              by_cases hj : lexRank (u₁ ∘ raToBit F) < W n
              · have hA : FOMFormula.Realize (FOMFormula.and
                    (isGeTwoFOM.relabel (Fin.elim0 : Fin 0 → Fin (raD F) ⊕ Fin (raD F)))
                    ((raLtWFOM isWidthFOM).relabel ((Sum.inl : Fin (raD F) → _) ∘ raToBit F)))
                    (Sum.elim u₁ u₂) := by
                  simp [FOMFormula.realize_and, FOMFormula.realize_relabel,
                    realize_isGeTwoFOM hn, hn2, cL, raLtWFOM_realize hW_lt hW_spec hn2, hj]
                have hself_f : ¬ FOMFormula.Realize (if q₁ = q₂ then
                    FOMFormula.and (FOMFormula.not (FOMFormula.and
                      (isGeTwoFOM.relabel (Fin.elim0 : Fin 0 → Fin (raD F) ⊕ Fin (raD F)))
                      ((raLtWFOM isWidthFOM).relabel ((Sum.inl : Fin (raD F) → _) ∘ raToBit F))))
                      (raEqSelfFOM F)
                    else .bot) (Sum.elim u₁ u₂) := by
                  by_cases hq : q₁ = q₂
                  · simp only [hq, ↓reduceIte, FOMFormula.realize_and, FOMFormula.realize_not]
                    exact fun ⟨h, _⟩ => h hA
                  · simp [hq]
                simp only [hj, ↓reduceDIte, hself_f, or_false]
                cases hfc : faChild q₁ p with
                | inA | inB => simp [Prod.mk.injEq, hnot_out]
                | inC =>
                    by_cases hj0 : lexRank (u₁ ∘ raToBit F) = 0
                    · simp only [hj0, ↓reduceIte, Prod.mk.injEq, hnot_z, false_and, false_iff]
                      by_cases hq5 : q₂ = 5
                      · simp [hq5, FOMFormula.realize_and, FOMFormula.realize_not,
                          FOMFormula.realize_relabel, cL, realize_tupleIsZeroFOM hn H, hj0]
                      · simp [hq5]
                    · simp only [hj0, ↓reduceIte, Prod.mk.injEq, hfa_eq 5]
                      by_cases hq5 : q₂ = 5
                      · subst hq5
                        simp only [↓reduceIte, true_and, FOMFormula.realize_and,
                          FOMFormula.realize_not, FOMFormula.realize_relabel,
                          realize_isGeTwoFOM hn, hn2, cL, cS, raLtWFOM_realize hW_lt hW_spec hn2,
                          hj, realize_tupleIsZeroFOM hn H, hj0, not_false_eq_true,
                          realize_tupleSuccFOM, realize_isZeroTailFOM, raEqFreeFOM,
                          FOMFormula.realize_iAnd, FOMFormula.realize_eq,
                          Sum.elim_inl, Sum.elim_inr, raMkBitTuple_eq_iff F hn]
                        constructor
                        · rintro ⟨hf, hb, ht⟩
                          refine ⟨hf, ?_, ht⟩
                          have hlt1 : lexRank (u₁ ∘ raToBit F) - 1 < n ^ H := by
                            have := hW_lt n hn2; omega
                          have heq : u₂ ∘ raToBit F =
                              lexEquiv.symm ⟨lexRank (u₁ ∘ raToBit F) - 1, hlt1⟩ :=
                            funext fun i => (hb i).symm
                          rw [heq]
                          have hr : lexRank (lexEquiv.symm
                              ⟨lexRank (u₁ ∘ raToBit F) - 1, hlt1⟩ : Fin H → Fin n) =
                              lexRank (u₁ ∘ raToBit F) - 1 := by
                            change (lexEquiv (lexEquiv.symm _)).val = _
                            rw [lexEquiv.apply_symm_apply]
                          omega
                        · rintro ⟨hf, hsucc, ht⟩
                          refine ⟨hf, fun i => ?_, ht⟩
                          have hlt1 : lexRank (u₁ ∘ raToBit F) - 1 < n ^ H := by
                            have := hW_lt n hn2; omega
                          have heq : lexEquiv.symm ⟨lexRank (u₁ ∘ raToBit F) - 1, hlt1⟩ =
                              u₂ ∘ raToBit F :=
                            lexEquiv.injective (Fin.ext (by
                              change (lexEquiv (lexEquiv.symm _)).val = lexRank (u₂ ∘ raToBit F)
                              rw [lexEquiv.apply_symm_apply]; dsimp only; omega))
                          exact congrFun heq i
                      · simp [hq5, Ne.symm hq5]
                | internal q' =>
                    simp only [Prod.mk.injEq, hfa_eq q']
                    by_cases hqq : q₂ = q'
                    · subst hqq
                      simp only [↓reduceIte, true_and, FOMFormula.realize_and,
                        FOMFormula.realize_relabel, realize_isGeTwoFOM hn, hn2, cL,
                        raLtWFOM_realize hW_lt hW_spec hn2, hj, realize_isZeroTailFOM, raEqPrefFOM,
                        FOMFormula.realize_iAnd, FOMFormula.realize_eq,
                        Sum.elim_inl, Sum.elim_inr, hpref_iff, raMkBitTuple_eq_iff F hn]
                      tauto
                    · simp [hqq, Ne.symm hqq]
              · have hA_f : ¬ FOMFormula.Realize (FOMFormula.and
                    (isGeTwoFOM.relabel (Fin.elim0 : Fin 0 → Fin (raD F) ⊕ Fin (raD F)))
                    ((raLtWFOM isWidthFOM).relabel ((Sum.inl : Fin (raD F) → _) ∘ raToBit F)))
                    (Sum.elim u₁ u₂) := by
                  simp [FOMFormula.realize_and, FOMFormula.realize_relabel,
                    realize_isGeTwoFOM hn, hn2, cL, raLtWFOM_realize hW_lt hW_spec hn2, hj]
                have hact_f : ¬ FOMFormula.Realize (match faChild q₁ p with
                    | .inC =>
                        if q₂ = 5 then
                          FOMFormula.and (FOMFormula.and
                            (isGeTwoFOM.relabel (Fin.elim0 : Fin 0 → Fin (raD F) ⊕ Fin (raD F)))
                            ((raLtWFOM isWidthFOM).relabel ((Sum.inl : Fin (raD F) → _) ∘
                              raToBit F)))
                            (FOMFormula.and (FOMFormula.not ((tupleIsZeroFOM H).relabel
                              ((Sum.inl : Fin (raD F) → _) ∘ raToBit F)))
                            (FOMFormula.and (raEqFreeFOM F) (FOMFormula.and
                              ((tupleSuccFOM H).relabel
                                (Sum.elim ((Sum.inr : Fin (raD F) → _) ∘ raToBit F)
                                  ((Sum.inl : Fin (raD F) → _) ∘ raToBit F)))
                              ((isZeroTailFOM (m + H) (raD F)).relabel Sum.inr))))
                        else .bot
                    | .internal q' =>
                        if q₂ = q' then
                          FOMFormula.and (FOMFormula.and
                            (isGeTwoFOM.relabel (Fin.elim0 : Fin 0 → Fin (raD F) ⊕ Fin (raD F)))
                            ((raLtWFOM isWidthFOM).relabel ((Sum.inl : Fin (raD F) → _) ∘
                              raToBit F)))
                            (FOMFormula.and (raEqPrefFOM F)
                              ((isZeroTailFOM (m + H) (raD F)).relabel Sum.inr))
                        else .bot
                    | _ => .bot) (Sum.elim u₁ u₂) := by
                  cases faChild q₁ p with
                  | inA | inB => simp
                  | inC =>
                      by_cases hq5 : q₂ = 5 <;> simp only [hq5, ↓reduceIte]
                      · rw [FOMFormula.realize_and]; exact fun h => hA_f h.1
                      · simp
                  | internal q' =>
                      by_cases hqq : q₂ = q' <;> simp only [hqq, ↓reduceIte]
                      · rw [FOMFormula.realize_and]; exact fun h => hA_f h.1
                      · simp
                simp only [hj, ↓reduceDIte, Prod.mk.injEq, ht12_iff, hact_f, false_or]
                by_cases hqq : q₁ = q₂
                · simp only [hqq, ↓reduceIte, true_and, FOMFormula.realize_and,
                    FOMFormula.realize_not, hA_f, not_false_eq_true, raEqSelfFOM,
                    FOMFormula.realize_iAnd, FOMFormula.realize_eq, Sum.elim_inl, Sum.elim_inr]
                  exact ⟨fun h i => congrFun h i, fun h => funext h⟩
                · simp [hqq]
            · have hA_f : ¬ FOMFormula.Realize (FOMFormula.and
                  (isGeTwoFOM.relabel (Fin.elim0 : Fin 0 → Fin (raD F) ⊕ Fin (raD F)))
                  ((raLtWFOM isWidthFOM).relabel ((Sum.inl : Fin (raD F) → _) ∘ raToBit F)))
                  (Sum.elim u₁ u₂) := by
                simp [FOMFormula.realize_and, FOMFormula.realize_relabel,
                  realize_isGeTwoFOM hn, hn2]
              have hact_f : ¬ FOMFormula.Realize (match faChild q₁ p with
                  | .inC =>
                      if q₂ = 5 then
                        FOMFormula.and (FOMFormula.and
                          (isGeTwoFOM.relabel (Fin.elim0 : Fin 0 → Fin (raD F) ⊕ Fin (raD F)))
                          ((raLtWFOM isWidthFOM).relabel ((Sum.inl : Fin (raD F) → _) ∘
                            raToBit F)))
                          (FOMFormula.and (FOMFormula.not ((tupleIsZeroFOM H).relabel
                            ((Sum.inl : Fin (raD F) → _) ∘ raToBit F)))
                          (FOMFormula.and (raEqFreeFOM F) (FOMFormula.and
                            ((tupleSuccFOM H).relabel
                              (Sum.elim ((Sum.inr : Fin (raD F) → _) ∘ raToBit F)
                                ((Sum.inl : Fin (raD F) → _) ∘ raToBit F)))
                            ((isZeroTailFOM (m + H) (raD F)).relabel Sum.inr))))
                      else .bot
                  | .internal q' =>
                      if q₂ = q' then
                        FOMFormula.and (FOMFormula.and
                          (isGeTwoFOM.relabel (Fin.elim0 : Fin 0 → Fin (raD F) ⊕ Fin (raD F)))
                          ((raLtWFOM isWidthFOM).relabel ((Sum.inl : Fin (raD F) → _) ∘
                            raToBit F)))
                          (FOMFormula.and (raEqPrefFOM F)
                            ((isZeroTailFOM (m + H) (raD F)).relabel Sum.inr))
                      else .bot
                  | _ => .bot) (Sum.elim u₁ u₂) := by
                cases faChild q₁ p with
                | inA | inB => simp
                | inC =>
                    by_cases hq5 : q₂ = 5 <;> simp only [hq5, ↓reduceIte]
                    · rw [FOMFormula.realize_and]; exact fun h => hA_f h.1
                    · simp
                | internal q' =>
                    by_cases hqq : q₂ = q' <;> simp only [hqq, ↓reduceIte]
                    · rw [FOMFormula.realize_and]; exact fun h => hA_f h.1
                    · simp
              simp only [raCirc, hn2, ↓reduceDIte, h1, Prod.mk.injEq, ht12_iff,
                FOMFormula.realize_or, hact_f, false_or]
              by_cases hqq : q₁ = q₂
              · simp only [hqq, ↓reduceIte, true_and, FOMFormula.realize_and,
                  FOMFormula.realize_not, hA_f, not_false_eq_true, raEqSelfFOM,
                  FOMFormula.realize_iAnd, FOMFormula.realize_eq, Sum.elim_inl, Sum.elim_inr]
                exact ⟨fun h i => congrFun h i, fun h => funext h⟩
              · simp [hqq]
      | inr u =>
          cases u
          have hnot_self : t₁ ≠ t₂ := fun h => by
            have := congrArg (raTagEquiv F) h; simp [h1, h2] at this
          have hnot_out : (raTagEquiv F).symm (.inl (.inl F.outTag)) ≠ t₂ := fun h => by
            have := congrArg (raTagEquiv F) h; simp [h2] at this
          have hnot_fa : ∀ q, raFaTag F q ≠ t₂ := fun q h => by
            have := congrArg (raTagEquiv F) h; simp [raFaTag, h2] at this
          have ht_z : raZeroTag F = t₂ := (raTagEquiv F).injective (by simp [raZeroTag, h2])
          by_cases hn2 : 2 ≤ n
          · simp only [raCirc, hn2, ↓reduceDIte, h1]
            cases hfc : faChild q₁ p with
            | inA | inB | internal _ =>
                simp only [FOMFormula.realize_bot, iff_false]
                split_ifs <;> simp [hnot_self, hnot_out, hnot_fa]
            | inC =>
                simp only [FOMFormula.realize_and, FOMFormula.realize_relabel,
                  realize_isGeTwoFOM hn, hn2, true_and, cL, raLtWFOM_realize hW_lt hW_spec hn2,
                  realize_tupleIsZeroFOM hn H, raEqPrefFOM, FOMFormula.realize_iAnd,
                  FOMFormula.realize_eq, realize_isZeroTailFOM, Sum.elim_inl, Sum.elim_inr,
                  hpref_iff]
                by_cases hj : lexRank (u₁ ∘ raToBit F) < W n
                · by_cases hj0 : lexRank (u₁ ∘ raToBit F) = 0
                  · simp only [hj, ↓reduceDIte]
                    simp only [hj0, ↓reduceIte, Prod.mk.injEq, ht_z, true_and,
                      raMkBitTuple_eq_iff F hn]
                    tauto
                  · simp [hj, hj0, hnot_fa]
                · simp [hj, hnot_self]
          · simp only [raCirc, hn2, ↓reduceDIte, h1, Prod.mk.injEq, hnot_self, false_and,
              false_iff]
            cases faChild q₁ p <;>
              simp [FOMFormula.realize_and, FOMFormula.realize_relabel,
                realize_isGeTwoFOM hn, hn2]
  | inr u =>
      cases u
      cases h2 : raTagEquiv F t₂ with
      | inl _ =>
          have hne : t₁ ≠ t₂ := fun h => by
            have := congrArg (raTagEquiv F) h; simp [h1, h2] at this
          by_cases hn2 : 2 ≤ n <;> simp [raCirc, hn2, h1, hne]
      | inr u₂ =>
          cases u₂
          have ht12 : t₁ = t₂ := (raTagEquiv F).injective (h1.trans h2.symm)
          by_cases hn2 : 2 ≤ n <;>
            · simp only [raCirc, hn2, ↓reduceDIte, h1]
              simp only [Prod.mk.injEq, ht12, true_and,
                raEqSelfFOM, FOMFormula.realize_iAnd, FOMFormula.realize_eq,
                Sum.elim_inl, Sum.elim_inr]
              exact ⟨fun h i => congrFun h i, fun h => funext h⟩

private theorem ra_computes {W : ℕ → ℕ}
    (hW_lt : ∀ n, 2 ≤ n → W n < n ^ H)
    (F : UniformBoolNC1MultiFamily (m + H + 1) P)
    (n : ℕ) (hn : 0 < n) (x : Fin n → Bool) (vj : Fin (m + H) → Fin n) :
    (raCirc W hW_lt F n hn).evalGate x (raFaTag F 9, padTuple (d := raD F) hn vj) = true ↔
      (2 ≤ n ∧ lexRank (fun i : Fin H => vj (Fin.natAdd m i)) < W n ∧
        rippleSumBit
          (fun j => if hj : j < n ^ H then
            @decide (P n hn x (Fin.snoc (Fin.append (fun i : Fin m => vj (Fin.castAdd H i))
              (lexEquiv.symm ⟨j, hj⟩)) ⟨0, hn⟩)) (Classical.propDecidable _)
            else false)
          (fun j => if hj : j < n ^ H then
            if h2 : 2 ≤ n then
              @decide (P n hn x (Fin.snoc (Fin.append (fun i : Fin m => vj (Fin.castAdd H i))
                (lexEquiv.symm ⟨j, hj⟩)) ⟨1, by omega⟩)) (Classical.propDecidable _)
            else false
            else false)
          (lexRank (fun i : Fin H => vj (Fin.natAdd m i))) = true) := by
  have hFdim : F.dim ≤ raD F := Nat.le_max_left _ _
  let v : Fin m → Fin n := fun i => vj (Fin.castAdd H i)
  let j₀ : Fin H → Fin n := fun i => vj (Fin.natAdd m i)
  have hp_vj : padTuple (d := raD F) hn vj = raMkBitTuple F hn v j₀ := by
    have hvj : vj = Fin.append v j₀ := by
      funext i
      by_cases hi : i.val < m
      · have h1 : i = Fin.castAdd H ⟨i.val, hi⟩ := Fin.ext rfl
        rw [h1, Fin.append_left]
      · have h1 : i = Fin.natAdd m ⟨i.val - m, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [h1, Fin.append_right]
    simp [raMkBitTuple, hvj]
  by_cases hn2 : 2 ≤ n
  · have hold : ∀ (s : Fin F.tags) (u : Fin (raD F) → Fin n),
        (raCirc W hW_lt F n hn).evalGate x ((raTagEquiv F).symm (.inl (.inl s)), u) =
          (F.circuit n hn).evalGate x (s, u ∘ raToOld F) := by
      let S : Fin (F.tags + 10 + 1) × (Fin (raD F) → Fin n) → Prop :=
        fun g => ∃ s, raTagEquiv F g.1 = .inl (.inl s)
      let proj : ∀ g, S g → Fin F.tags × (Fin F.dim → Fin n) :=
        fun g hg => (hg.choose, g.2 ∘ raToOld F)
      have hpt : ∀ g (hg : S g), raTagEquiv F g.1 = .inl (.inl (proj g hg).1) :=
        fun _ hg => hg.choose_spec
      let emb : Fin F.tags × (Fin F.dim → Fin n) → Fin (F.tags + 10 + 1) × (Fin (raD F) → Fin n) :=
        fun h => ((raTagEquiv F).symm (.inl (.inl h.1)), padTuple (d := raD F) hn h.2)
      have hemb : ∀ h, S (emb h) := fun h => ⟨h.1, by simp [emb]⟩
      have hpe : ∀ h, proj (emb h) (hemb h) = h := fun h => Prod.ext (by
        have := hpt (emb h) (hemb h); simp only [emb, Equiv.apply_symm_apply] at this
        injection this with h'; injection h' with h''; exact h''.symm)
        (funext fun i => by simp [proj, emb, padTuple_apply, raToOld, i.isLt])
      have hsim := BoolNC1Circuit.evalGate_eq_of_embed (F.circuit n hn) (raCirc W hW_lt F n hn) x
        S proj emb hemb hpe
        (fun g hg => by
          have hL : ∀ {p : Prop} [Decidable p]
              {a : p → BoolNC1Circuit (Fin (F.tags + 10 + 1) × (Fin (raD F) → Fin n)) n}
              {b : ¬ p → BoolNC1Circuit (Fin (F.tags + 10 + 1) × (Fin (raD F) → Fin n)) n} (hp : p),
              ((dite p a b).level g).val = ((a hp).level g).val := by
            intro p hdec a b hp; cases hdec with | isFalse h => exact absurd hp h | isTrue _ => rfl
          unfold raCirc; dsimp only; rw [hL hn2]; simp only [hpt g hg]; rfl)
        (fun g hg => by simp only [raCirc, hn2, ↓reduceDIte, hpt g hg]; rfl)
        (fun g hg => by simp only [raCirc, hn2, ↓reduceDIte, hpt g hg]; rfl)
        (fun g hg _ => by simp only [raCirc, hn2, ↓reduceDIte, hpt g hg, emb]; rfl)
        (fun g hg _ => by simp only [raCirc, hn2, ↓reduceDIte, hpt g hg, emb]; rfl)
      intro s u
      have hS : S ((raTagEquiv F).symm (.inl (.inl s)), u) := ⟨s, by simp⟩
      have h1 := hsim _ hS
      have hpr : proj _ hS = (s, u ∘ raToOld F) := Prod.ext (by
        have h2 := hpt _ hS; simp only [Equiv.apply_symm_apply] at h2
        injection h2 with h2'; injection h2' with h2''; exact h2''.symm) rfl
      rwa [hpr] at h1
    let a : ℕ → Bool := fun j =>
      if hj : j < n ^ H then
        @decide (P n hn x (Fin.snoc (Fin.append v (lexEquiv.symm ⟨j, hj⟩)) ⟨0, hn⟩))
          (Classical.propDecidable _)
      else false
    let b : ℕ → Bool := fun j =>
      if hj : j < n ^ H then
        @decide (P n hn x (Fin.snoc (Fin.append v (lexEquiv.symm ⟨j, hj⟩)) ⟨1, by omega⟩))
          (Classical.propDecidable _)
      else false
    have ha_eval : ∀ (j : ℕ) (hj : j < n ^ H),
        (raCirc W hW_lt F n hn).evalGate x ((raTagEquiv F).symm (.inl (.inl F.outTag)),
          raMkSelTuple F hn v (lexEquiv.symm ⟨j, hj⟩) ⟨0, hn⟩) = a j := by
      intro j hj
      have hp : raMkSelTuple F hn v (lexEquiv.symm ⟨j, hj⟩) ⟨0, hn⟩ ∘ raToOld F =
          padTuple (d := F.dim) hn (Fin.snoc (Fin.append v (lexEquiv.symm ⟨j, hj⟩)) ⟨0, hn⟩) :=
        padTuple_proj_eq hn hFdim _
      rw [hold, hp]; apply Bool.eq_iff_iff.mpr; rw [F.computes]; simp [a, hj]
    have hb_eval : ∀ (j : ℕ) (hj : j < n ^ H),
        (raCirc W hW_lt F n hn).evalGate x ((raTagEquiv F).symm (.inl (.inl F.outTag)),
          raMkSelTuple F hn v (lexEquiv.symm ⟨j, hj⟩) ⟨1, by omega⟩) = b j := by
      intro j hj
      have hp : raMkSelTuple F hn v (lexEquiv.symm ⟨j, hj⟩) ⟨1, by omega⟩ ∘ raToOld F =
          padTuple (d := F.dim) hn
            (Fin.snoc (Fin.append v (lexEquiv.symm ⟨j, hj⟩)) ⟨1, by omega⟩) :=
        padTuple_proj_eq hn hFdim _
      rw [hold, hp]; apply Bool.eq_iff_iff.mpr; rw [F.computes]; simp [b, hj]
    have hrip : ∀ (j : ℕ) (hj : j < W n),
        let jt : Fin H → Fin n := lexEquiv.symm ⟨j, lt_trans hj (hW_lt n hn2)⟩
        (raCirc W hW_lt F n hn).evalGate x (raFaTag F 5, raMkBitTuple F hn v jt) =
          rippleCarry a b (j + 1) ∧
        (raCirc W hW_lt F n hn).evalGate x (raFaTag F 9, raMkBitTuple F hn v jt) =
          rippleSumBit a b j := by
      intro j
      induction j with
      | zero =>
          intro hj
          have hjlt : 0 < n ^ H := lt_trans hj (hW_lt n hn2)
          let jt : Fin H → Fin n := lexEquiv.symm ⟨0, hjlt⟩
          have hjt : lexRank jt = 0 := by
            change (lexEquiv (lexEquiv.symm _)).val = _; rw [lexEquiv.apply_symm_apply]
          have hstage := eval_faStage (raCirc W hW_lt F n hn) x
            (fun q => (raFaTag F q, raMkBitTuple F hn v jt))
            ((raTagEquiv F).symm (.inl (.inl F.outTag)), raMkSelTuple F hn v jt ⟨0, hn⟩)
            ((raTagEquiv F).symm (.inl (.inl F.outTag)), raMkSelTuple F hn v jt ⟨1, by omega⟩)
            (raZeroTag F, raMkBitTuple F hn v jt)
            (fun q => by simp [raCirc, hn2, raFaTag, raMkBitTuple_comp_toBit, hjt, hj])
            (fun q p => by
              cases hfc : faChild q p <;>
                simp [raCirc, hn2, raFaTag, hfc, raMkBitTuple_comp_toFree,
                  raMkBitTuple_comp_toBit, hjt, hj])
          have hz : (raCirc W hW_lt F n hn).evalGate x (raZeroTag F, raMkBitTuple F hn v jt) =
              false := (raCirc W hW_lt F n hn).evalGate_const x (by simp [raCirc, hn2, raZeroTag])
          rw [ha_eval 0 hjlt, hb_eval 0 hjlt, hz] at hstage
          exact hstage
      | succ j ih =>
          intro hj
          have hjlt : j + 1 < n ^ H := lt_trans hj (hW_lt n hn2)
          let jt : Fin H → Fin n := lexEquiv.symm ⟨j + 1, hjlt⟩
          let jprev : Fin H → Fin n := lexEquiv.symm ⟨j, lt_trans (by omega) (hW_lt n hn2)⟩
          have hjt : lexRank jt = j + 1 := by
            change (lexEquiv (lexEquiv.symm _)).val = _; rw [lexEquiv.apply_symm_apply]
          have hstage := eval_faStage (raCirc W hW_lt F n hn) x
            (fun q => (raFaTag F q, raMkBitTuple F hn v jt))
            ((raTagEquiv F).symm (.inl (.inl F.outTag)), raMkSelTuple F hn v jt ⟨0, hn⟩)
            ((raTagEquiv F).symm (.inl (.inl F.outTag)), raMkSelTuple F hn v jt ⟨1, by omega⟩)
            (raFaTag F 5, raMkBitTuple F hn v jprev)
            (fun q => by simp [raCirc, hn2, raFaTag, raMkBitTuple_comp_toBit, hjt, hj])
            (fun q p => by
              cases hfc : faChild q p <;>
                simp [raCirc, hn2, raFaTag, hfc, raMkBitTuple_comp_toFree,
                  raMkBitTuple_comp_toBit, hjt, hj, jprev])
          have hcarry := (ih (by omega)).1
          rw [ha_eval (j + 1) hjlt, hb_eval (j + 1) hjlt, hcarry] at hstage
          exact hstage
    rw [hp_vj]
    have hb_eq : (fun j => if hj : j < n ^ H then
        if h2 : 2 ≤ n then
          @decide (P n hn x (Fin.snoc (Fin.append v (lexEquiv.symm ⟨j, hj⟩)) ⟨1, by omega⟩))
            (Classical.propDecidable _)
        else false
        else false) = b := by
      funext j; by_cases hj : j < n ^ H <;> simp [b, hj, hn2]
    rw [hb_eq]
    by_cases hj : lexRank j₀ < W n
    · have hj_eq : j₀ = lexEquiv.symm ⟨lexRank j₀, lt_trans hj (hW_lt n hn2)⟩ :=
        lexEquiv.injective (Fin.ext (by
          change lexRank j₀ = (lexEquiv (lexEquiv.symm _)).val
          rw [lexEquiv.apply_symm_apply]))
      conv_lhs => rw [hj_eq]
      rw [(hrip (lexRank j₀) hj).2]
      simp [hn2, hj, a, v, j₀]
    · have hr : lexRank (raMkBitTuple F hn v j₀ ∘ raToBit F) = lexRank j₀ := by
        rw [raMkBitTuple_comp_toBit]
      rw [(raCirc W hW_lt F n hn).evalGate_const x (b := false)
        (by simp [raCirc, hn2, raFaTag, hr, hj])]
      simp [hn2, hj, j₀]
  · rw [(raCirc W hW_lt F n hn).evalGate_const x (b := false) (by simp [raCirc, hn2, raFaTag])]
    simp [hn2]

/-- Given a uniform `NC¹` family `F` of arity `m + H + 1` providing two `W n`-bit binary integers
(`sel = 0` for the first summand `A`, `sel = 1` for the second summand `B`), produce a uniform
`NC¹` family of arity `m + H` outputting bit `j` (`0 ≤ lexRank j < W n`) of their ripple-carry sum
in depth `+ 6 * W n` (for `2 ≤ n`; `false` for `n = 1` or `W n ≤ lexRank j`). -/
noncomputable def rippleAdd (_hH : 2 ≤ H)
    (W : ℕ → ℕ) (W_slope W_const : ℕ)
    (_hW_pos : ∀ n, 2 ≤ n → 1 ≤ W n)
    (hW_lt : ∀ n, 2 ≤ n → W n < n ^ H)
    (hW_bound : ∀ n, 2 ≤ n → W n ≤ W_slope * Nat.log 2 n + W_const)
    (isWidthFOM : FOMFormula emptyLanguage (Fin H))
    (hW_isFO : FOMFormula.IsFO isWidthFOM)
    (hW_spec : ∀ n, 2 ≤ n → ∀ w : Fin H → Fin n, isWidthFOM.Realize w ↔ lexRank w = W n)
    (F : UniformBoolNC1MultiFamily (m + H + 1) P) :
    UniformBoolNC1MultiFamily (m + H) (fun n hn x vj =>
      2 ≤ n ∧ lexRank (fun i : Fin H => vj (Fin.natAdd m i)) < W n ∧
        rippleSumBit
          (fun j => if hj : j < n ^ H then
            @decide (P n hn x (Fin.snoc (Fin.append (fun i : Fin m => vj (Fin.castAdd H i))
              (lexEquiv.symm ⟨j, hj⟩)) ⟨0, hn⟩)) (Classical.propDecidable _)
            else false)
          (fun j => if hj : j < n ^ H then
            if h2 : 2 ≤ n then
              @decide (P n hn x (Fin.snoc (Fin.append (fun i : Fin m => vj (Fin.castAdd H i))
                (lexEquiv.symm ⟨j, hj⟩)) ⟨1, by omega⟩)) (Classical.propDecidable _)
            else false
            else false)
          (lexRank (fun i : Fin H => vj (Fin.natAdd m i))) = true) :=
  { tags := F.tags + 10 + 1
    dim := raD F
    dim_ge := le_trans (Nat.le_succ _) (Nat.le_max_right _ _)
    outTag := raFaTag F 9
    depthSlope := F.depthSlope + 6 * W_slope
    depthConst := F.depthConst + 6 * W_const
    circuit := raCirc W hW_lt F
    depth_le := fun n hn => by
      have hF := F.depth_le n hn
      dsimp only [raCirc]
      split_ifs with hn2
      · have hW := hW_bound n hn2
        dsimp only; rw [Nat.add_mul, mul_assoc]; omega
      · dsimp only; rw [Nat.add_mul]; omega
    kindFormula := raKindFormula isWidthFOM F
    kind_isFO := ra_kind_isFO hW_isFO F
    kind_spec := ra_kind_spec hW_lt hW_spec F
    inputFormula := raInputFormula F
    input_isFO := fun t => by
      unfold raInputFormula
      cases raTagEquiv F t with
      | inl ab => cases ab with
        | inl s => exact FOMFormula.isFO_relabel _ _ (F.input_isFO s)
        | inr _ => exact FOMFormula.isFO_bot
      | inr _ => exact FOMFormula.isFO_bot
    input_spec := ra_input_spec hW_lt F
    childFormula := raChildFormula isWidthFOM F
    child_isFO := ra_child_isFO hW_isFO F
    child_spec := ra_child_spec hW_lt hW_spec F
    computes := ra_computes hW_lt F }

end RippleAdd

end UniformBoolNC1MultiFamily

end Papers.arxiv_1704_08705
