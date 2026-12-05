module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cody D. Murray and R. Ryan Williams, "On the
   (Non) NP-Hardness of Computing Circuit Complexity", toc-v013a004, DOI:
   https://doi.org/10.4086/toc.2017.v013a004. Original paper copyright (c) the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.toc_v013a004.Defs
public import Papers.toc_v013a004.ObliviousStack
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pippenger–Fischer `O(T (log T + log N))` Circuit Simulation of `RATM`s on Zero Oracles

This module simulates any `k`-tape `RATM` running for `T` steps on the all-zeros oracle
`listOracle (List.replicate N false)` with auxiliary input `prefixBits ++ List.ofFn y` by a De
Morgan circuit of size `O_M(T * (log(T + 2) + log(N + 2) + 1) + 1)`.

Each work tape `j : Fin k` is represented by two `LevelStack 2 L` oblivious stacks (`leftStack j`,
`rightStack j`) and a current-cell register `cur j : BitVec 2`. The binary address register is
represented by a `W = Nat.clog 2 (N + 2)`-bit shift register `(lowPres, lowVal)` together with a
`LevelStack 3 L` overflow stack storing `(evictedPres, evictedVal, hasTrueAbove)`, enabling an
exact `addrVal addr < N` check via `Synthesis.word_ult` in `O(W)` gates per step.

Used in Section 3 (Claims 3.3 and 3.5, Theorems 1.3 and 1.5) of Murray and Williams (2017) to
upper-bound the circuit complexity of `R'(0^n, ·)` by `Õ(t(n))`.

## Main results

* `Papers.«toc-v013a004».pippenger_fischer_ratm_zero_oracle`: De Morgan circuit complexity bound
  `O_M(T * (Nat.clog 2 (T + 2) + Nat.clog 2 (N + 2) + 1) + 1)` for any `RATM` predicate on the
  all-zeros oracle `0^N`.
-/

public section

namespace Papers.toc_v013a004

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

/-! ### Bit-level cell and word helpers -/

/-- Two-bit encoding of an optional Boolean tape symbol (`none ↦ 0`, `some false ↦ 1`,
`some true ↦ 3`). -/
@[expose] def encOptBool : Option Bool → BitVec 2
  | none => 0#2
  | some false => 1#2
  | some true => 3#2

/-- Decoding of a two-bit tape symbol. -/
@[expose] def decOptBool (v : BitVec 2) : Option Bool :=
  if v.getLsbD 0 then some (v.getLsbD 1) else none

private theorem decOptBool_encOptBool (o : Option Bool) : decOptBool (encOptBool o) = o := by
  cases o with
  | none => decide
  | some b => cases b <;> decide

/-- Pack `(pres, val, hasTrueAbove)` into a 3-bit word for the address overflow stack. -/
@[expose] def packOvf (b0 b1 b2 : Bool) : BitVec 3 :=
  BitVec.ofNat 3 (b0.toNat + 2 * b1.toNat + 4 * b2.toNat)

private theorem getLsbD_packOvf (b0 b1 b2 : Bool) :
    (packOvf b0 b1 b2).getLsbD 0 = b0 ∧
    (packOvf b0 b1 b2).getLsbD 1 = b1 ∧
    (packOvf b0 b1 b2).getLsbD 2 = b2 := by
  cases b0 <;> cases b1 <;> cases b2 <;> decide

/-- Shift a `W`-bit word toward higher bit indices, inserting `b` at LSB `0`. -/
@[expose] def shiftUp {W : ℕ} (b : Bool) (v : BitVec W) : BitVec W :=
  BitString.equivBitVec fun i : Fin W => if i.val = 0 then b else v.getLsbD (i.val - 1)

/-- Shift a `W`-bit word toward lower bit indices, inserting `hi` at MSB `W - 1`. -/
@[expose] def shiftDown {W : ℕ} (hi : Bool) (v : BitVec W) : BitVec W :=
  BitString.equivBitVec fun i : Fin W => if i.val + 1 < W then v.getLsbD (i.val + 1) else hi

private theorem getLsbD_shiftUp {W : ℕ} (b : Bool) (v : BitVec W) (i : Fin W) :
    (shiftUp b v).getLsbD i.val = if i.val = 0 then b else v.getLsbD (i.val - 1) :=
  BitString.getLsbD_equivBitVec _ i

private theorem getLsbD_shiftDown {W : ℕ} (hi : Bool) (v : BitVec W) (i : Fin W) :
    (shiftDown hi v).getLsbD i.val = if i.val + 1 < W then v.getLsbD (i.val + 1) else hi :=
  BitString.getLsbD_equivBitVec _ i

private theorem addrVal_eq_zero_iff (l : List Bool) :
    addrVal l = 0 ↔ ∀ u : ℕ, l[u]? ≠ some true := by
  induction l with
  | nil => simp
  | cons b tl ih =>
    rw [addrVal_cons]
    constructor
    · intro h u
      have hb : b = false := by cases b <;> simp_all
      have htl : addrVal tl = 0 := by omega
      cases u with
      | zero => simp [hb]
      | succ u' => exact ih.1 htl u'
    · intro hall
      have hb : b = false := by
        have h0 := hall 0
        cases b <;> simp_all
      have htl : addrVal tl = 0 := ih.2 fun u => hall (u + 1)
      simp [hb, htl]

private theorem addrVal_eq_lowVal_add {W : ℕ} (a : List Bool) (lv : BitVec W)
    (hlv : ∀ i : Fin W, lv.getLsbD i.val = (a[i.val]?).getD false) :
    addrVal a = lv.toNat + 2 ^ W * addrVal (a.drop W) := by
  induction W generalizing a with
  | zero =>
    have h0 : lv.toNat = 0 := by omega
    simp [h0]
  | succ m ih =>
    let lv' : BitVec m := BitString.equivBitVec fun i : Fin m => lv.getLsbD (i.val + 1)
    have hconcat : lv = lv'.concat (lv.getLsbD 0) := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [BitVec.getLsbD_concat]
      cases i with
      | zero => simp
      | succ j =>
        simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        have hj : j < m := by omega
        exact (BitString.getLsbD_equivBitVec (fun i : Fin m => lv.getLsbD (i.val + 1)) ⟨j, hj⟩).symm
    have htoNat : lv.toNat = 2 * lv'.toNat + (lv.getLsbD 0).toNat := by
      rw [hconcat, BitVec.toNat_concat]
      cases lv.getLsbD 0 <;> simp <;> omega
    cases a with
    | nil =>
      have hlv0 : lv.getLsbD 0 = false := by simpa using hlv ⟨0, Nat.succ_pos m⟩
      have hih := ih [] lv' fun i => by
        rw [BitString.getLsbD_equivBitVec]
        simpa using hlv ⟨i.val + 1, by omega⟩
      simp only [addrVal_nil, List.drop_nil] at hih ⊢
      have hlv'0 : lv'.toNat = 0 := by omega
      rw [htoNat, hlv0, hlv'0]
      simp
    | cons b tl =>
      have hlv0 : lv.getLsbD 0 = b := by simpa using hlv ⟨0, Nat.succ_pos m⟩
      have hih := ih tl lv' fun i => by
        rw [BitString.getLsbD_equivBitVec]
        simpa using hlv ⟨i.val + 1, by omega⟩
      rw [addrVal_cons, hih, htoNat, hlv0, List.drop_succ_cons, pow_succ']
      ring

private theorem listOracle_replicate_false (N a : ℕ) :
    listOracle (List.replicate N false) a = if a < N then some false else none := by
  simp only [listOracle_eq_getElem?]
  by_cases ha : a < N
  · simp [ha]
  · rw [List.getElem?_eq_none (by simp; omega)]
    simp [ha]

/-! ### Oblivious simulation state and step function -/

/-- Oblivious state representing a `k`-tape `RATM` configuration with `L`-level stacks and
`W`-bit low address shift register. -/
structure SimState (k : ℕ) (State : Type) (L W : ℕ) where
  /-- Current control state. -/
  state : State
  /-- Left half-stacks for each work tape (top is cell `head - 1`). -/
  leftStack : Fin k → LevelStack 2 L
  /-- Right half-stacks for each work tape (top is cell `head + 1`). -/
  rightStack : Fin k → LevelStack 2 L
  /-- Current cell under the head of each work tape. -/
  cur : Fin k → BitVec 2
  /-- Presence flags for the lowest `W` address positions. -/
  lowPres : BitVec W
  /-- Bit values for the lowest `W` address positions (`false` when absent). -/
  lowVal : BitVec W
  /-- Overflow stack for address positions `≥ W`, storing `(pres, val, hasTrueAbove)`. -/
  ovf : LevelStack 3 L

/-- Initial oblivious simulation state for `M.initCfg aux`. -/
@[expose] def SimState.init {k L W : ℕ} {State : Type} (M : RATM k State) (aux : List Bool) :
    SimState k State L W where
  state := M.start
  leftStack _ := LevelStack.init (fun _ => 0#2)
  rightStack j :=
    if j.val = 0 then LevelStack.init (fun m => encOptBool aux[m + 1]?)
    else LevelStack.init (fun _ => 0#2)
  cur j := if j.val = 0 then encOptBool aux[0]? else 0#2
  lowPres := 0#W
  lowVal := 0#W
  ovf := LevelStack.init (fun _ => 0#3)

/-- Semantic invariant relating `S : SimState k State L W` at step `t ≤ T` to an `RATM.Cfg`. -/
structure SimState.Matches {k L W : ℕ} {State : Type} (T t : ℕ)
    (S : SimState k State L W) (cfg : RATM.Cfg k State) : Prop where
  state_eq : S.state = cfg.state
  left_bal : ∀ j, (S.leftStack j).Balanced t
  right_bal : ∀ j, (S.rightStack j).Balanced t
  ovf_bal : S.ovf.Balanced t
  left_len : ∀ j, T - t < (S.leftStack j).toList.length
  right_len : ∀ j, T - t < (S.rightStack j).toList.length
  ovf_len : T - t < S.ovf.toList.length
  left_cells : ∀ j (m : ℕ) (hm : m < (S.leftStack j).toList.length),
    (S.leftStack j).toList[m] = encOptBool (cfg.tapes j (cfg.heads j - 1 - (m : ℤ)))
  right_cells : ∀ j (m : ℕ) (hm : m < (S.rightStack j).toList.length),
    (S.rightStack j).toList[m] = encOptBool (cfg.tapes j (cfg.heads j + 1 + (m : ℤ)))
  cur_eq : ∀ j, S.cur j = encOptBool (cfg.tapes j (cfg.heads j))
  lowPres_eq : ∀ i : Fin W, S.lowPres.getLsbD i.val = (cfg.addr[i.val]?).isSome
  lowVal_eq : ∀ i : Fin W, S.lowVal.getLsbD i.val = (cfg.addr[i.val]?).getD false
  ovf_cells : ∀ (m : ℕ) (hm : m < S.ovf.toList.length), S.ovf.toList[m] =
      packOvf (cfg.addr[W + m]?).isSome ((cfg.addr[W + m]?).getD false)
        ((cfg.addr.drop (W + m)).any id)

/-- Initial state satisfies `Matches T 0` whenever `T < 2 * (2 ^ L - 1)`. -/
theorem SimState.matches_init {k L W : ℕ} {State : Type} (M : RATM k State) (aux : List Bool)
    {T : ℕ} (hLT : T < 2 * (2 ^ L - 1)) :
    (SimState.init (L := L) (W := W) M aux).Matches T 0 (M.initCfg aux) where
  state_eq := rfl
  left_bal _ := LevelStack.balanced_init _
  right_bal j := by dsimp [SimState.init]; split_ifs <;> exact LevelStack.balanced_init _
  ovf_bal := LevelStack.balanced_init _
  left_len _ := by simp [SimState.init, LevelStack.toList_init]; omega
  right_len j := by dsimp [SimState.init]; split_ifs <;> simp [LevelStack.toList_init] <;> omega
  ovf_len := by simp [SimState.init, LevelStack.toList_init]; omega
  left_cells j m hm := by
    simp only [SimState.init, LevelStack.toList_init, List.getElem_ofFn,
      RATM.initCfg_heads, RATM.initCfg_tapes]
    have hneg : ¬ (0 ≤ (0 : ℤ) - 1 - (m : ℤ)) := by omega
    split_ifs <;> simp [encOptBool]
  right_cells j m hm := by
    simp only [SimState.init, RATM.initCfg_heads, RATM.initCfg_tapes]
    by_cases hj : j.val = 0
    · simp only [hj, ↓reduceIte, LevelStack.toList_init, List.getElem_ofFn]
      have hpos : (0 : ℤ) ≤ 1 + (m : ℤ) := by omega
      have hto : ((1 : ℤ) + (m : ℤ)).toNat = m + 1 := by omega
      simp [hpos, hto]
    · simp [hj, LevelStack.toList_init, encOptBool]
  cur_eq j := by
    simp only [SimState.init, RATM.initCfg_heads, RATM.initCfg_tapes]
    by_cases hj : j.val = 0 <;> simp [hj, encOptBool]
  lowPres_eq i := by simp [SimState.init]
  lowVal_eq i := by simp [SimState.init]
  ovf_cells m hm := by
    simp only [SimState.init, LevelStack.toList_init, List.getElem_ofFn, RATM.initCfg_addr,
      List.drop_nil, List.any_nil]
    rfl

/-- One oblivious simulation step at 1-indexed time `t` (`1 ≤ t`), for zero-oracle length `N`
with `1 ≤ W` and `N < 2 ^ W`. -/
@[expose] def SimState.step {k L W : ℕ} {State : Type} (M : RATM k State) (N : ℕ)
    (hL : 2 ≤ L) (_hW : 1 ≤ W) (t : ℕ) (S : SimState k State L W) : SimState k State L W :=
  let ovfTop : BitVec 3 := (S.ovf ⟨0, by omega⟩).blk 0 0
  let inBounds : Bool := !(ovfTop.getLsbD 2) && S.lowVal.ult (BitVec.ofNat W N)
  let aHead : Option Bool :=
    if S.lowPres.getLsbD 0 then some (S.lowVal.getLsbD 0) else none
  let syms : Fin k → Option Bool := fun j => decOptBool (S.cur j)
  let qbit : Option Bool :=
    if M.wantsQuery S.state then (if inBounds then some false else none) else none
  let halted : Bool := (M.halt S.state).isSome
  let tr := M.trans S.state syms aHead qbit
  let nextState : State := if halted then S.state else tr.1
  let writes : Fin k → Option Bool := fun j => if halted then syms j else tr.2.1 j
  let moves : Fin k → TapeDir := fun j => if halted then .stay else tr.2.2.1 j
  let aop : AddrOp := if halted then .hold else tr.2.2.2
  let opL : Fin k → StackOp (BitVec 2) := fun j =>
    match moves j with
    | .left => .pop
    | .stay => .nop
    | .right => .push (encOptBool (writes j))
  let opR : Fin k → StackOp (BitVec 2) := fun j =>
    match moves j with
    | .left => .push (encOptBool (writes j))
    | .stay => .nop
    | .right => .pop
  let stepL := fun j => LevelStack.step hL t (opL j) (S.leftStack j)
  let stepR := fun j => LevelStack.step hL t (opR j) (S.rightStack j)
  let nextCur : Fin k → BitVec 2 := fun j =>
    match moves j with
    | .left => (stepL j).2
    | .stay => encOptBool (writes j)
    | .right => (stepR j).2
  let evictPres : Bool := S.lowPres.getLsbD (W - 1)
  let evictVal : Bool := S.lowVal.getLsbD (W - 1)
  let ovfOp : StackOp (BitVec 3) :=
    match aop with
    | .hold => .nop
    | .push _ => .push (packOvf evictPres evictVal ((evictPres && evictVal) || ovfTop.getLsbD 2))
    | .pop => .pop
  let stepOvf := LevelStack.step hL t ovfOp S.ovf
  let nextLowPres : BitVec W :=
    match aop with
    | .hold => S.lowPres
    | .push _ => shiftUp true S.lowPres
    | .pop => shiftDown (ovfTop.getLsbD 0) S.lowPres
  let nextLowVal : BitVec W :=
    match aop with
    | .hold => S.lowVal
    | .push b => shiftUp b S.lowVal
    | .pop => shiftDown (ovfTop.getLsbD 1) S.lowVal
  { state := nextState
    leftStack := fun j => (stepL j).1
    rightStack := fun j => (stepR j).1
    cur := nextCur
    lowPres := nextLowPres
    lowVal := nextLowVal
    ovf := stepOvf.1 }

/-- `SimState.step` preserves `Matches` across `t ↦ t + 1` (for `t < T`, `t + 1 < 2 ^ (L - 1)`). -/
theorem SimState.matches_step {k L W : ℕ} {State : Type} (M : RATM k State) {N T t : ℕ}
    (hL : 2 ≤ L) (hW : 1 ≤ W) (hNW : N < 2 ^ W) (htT : t < T) (htL : t + 1 < 2 ^ (L - 1))
    {S : SimState k State L W} {cfg : RATM.Cfg k State} (hM : S.Matches T t cfg) :
    (S.step M N hL hW (t + 1)).Matches T (t + 1)
      (M.step (listOracle (List.replicate N false)) cfg) := by
  have step_toList : ∀ {b : ℕ} (op : StackOp (BitVec b)) (S' : LevelStack b L),
      S'.Balanced t → (LevelStack.step hL (t + 1) op S').1.toList = op.applyList S'.toList :=
    fun op S' hb => (LevelStack.step_spec hL htL op S' hb).1
  have step_bal : ∀ {b : ℕ} (op : StackOp (BitVec b)) (S' : LevelStack b L),
      S'.Balanced t → (LevelStack.step hL (t + 1) op S').1.Balanced (t + 1) :=
    fun op S' hb => (LevelStack.step_spec hL htL op S' hb).2.2
  have step_head : ∀ {b : ℕ} (op : StackOp (BitVec b)) (S' : LevelStack b L),
      S'.Balanced t → S'.toList.head? = some (LevelStack.step hL (t + 1) op S').2 :=
    fun op S' hb => (LevelStack.step_spec hL htL op S' hb).2.1
  have hovf_top_eq : S.ovf.toList.head? = some ((S.ovf ⟨0, by omega⟩).blk 0 0) :=
    step_head .nop S.ovf hM.ovf_bal
  have hovf_pos : 0 < S.ovf.toList.length := by have := hM.ovf_len; omega
  have hovf_0 : (S.ovf ⟨0, by omega⟩).blk 0 0 = S.ovf.toList[0] := by
    have h0 := hovf_top_eq
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hovf_pos] at h0
    exact (Option.some.inj h0).symm
  have hovf0_val := hM.ovf_cells 0 hovf_pos
  rw [← hovf_0, Nat.add_zero] at hovf0_val
  have hpack := getLsbD_packOvf (cfg.addr[W]?).isSome ((cfg.addr[W]?).getD false)
    ((cfg.addr.drop W).any id)
  rw [← hovf0_val] at hpack
  -- Verify `inBounds = decide (addrVal cfg.addr < N)`
  have haddr := addrVal_eq_lowVal_add cfg.addr S.lowVal hM.lowVal_eq
  have hany_iff : ∀ l : List Bool, l.any id = true ↔ addrVal l ≠ 0 := by
    intro l
    rw [List.any_eq_true, ne_eq, addrVal_eq_zero_iff]
    push Not
    constructor
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨r, hr, hget⟩ := List.getElem_of_mem hb
      exact ⟨r, by rw [List.getElem?_eq_getElem hr, hget]⟩
    · rintro ⟨r, hr⟩
      exact ⟨true, List.mem_of_getElem? hr, rfl⟩
  have hinBounds : (!(((S.ovf ⟨0, by omega⟩).blk 0 0).getLsbD 2) &&
      S.lowVal.ult (BitVec.ofNat W N)) = decide (addrVal cfg.addr < N) := by
    rw [hpack.2.2]
    have hult : S.lowVal.ult (BitVec.ofNat W N) = decide (S.lowVal.toNat < N) := by
      simp [BitVec.ult, Nat.mod_eq_of_lt hNW]
    rw [hult]
    cases hdrop : (cfg.addr.drop W).any id
    · have hdrop0 : addrVal (cfg.addr.drop W) = 0 := by
        by_contra hne
        exact Bool.noConfusion ((hany_iff _).2 hne ▸ hdrop)
      rw [haddr, hdrop0, mul_zero, add_zero]; simp
    · have hdrop_ne : addrVal (cfg.addr.drop W) ≠ 0 := (hany_iff _).1 hdrop
      have hge : N ≤ addrVal cfg.addr := by
        rw [haddr]; have : 1 ≤ addrVal (cfg.addr.drop W) := by omega
        nlinarith
      simp [show ¬ (addrVal cfg.addr < N) by omega]
  -- Verify `aHead = cfg.addr.head?` and `syms j = cfg.tapes j (cfg.heads j)`
  have haHead : (if S.lowPres.getLsbD 0 then some (S.lowVal.getLsbD 0) else none) =
      cfg.addr.head? := by
    have hp0 := hM.lowPres_eq ⟨0, hW⟩
    have hv0 := hM.lowVal_eq ⟨0, hW⟩
    cases h : cfg.addr with
    | nil => simp [hp0, h]
    | cons b tl => simp [hp0, hv0, h]
  have hsyms : (fun j => decOptBool (S.cur j)) = fun j => cfg.tapes j (cfg.heads j) := by
    funext j; rw [hM.cur_eq j, decOptBool_encOptBool]
  have hqbit :
      (if M.wantsQuery S.state then
          (if (!(((S.ovf ⟨0, by omega⟩).blk 0 0).getLsbD 2) &&
            S.lowVal.ult (BitVec.ofNat W N)) then some false else none)
        else none) =
      if M.wantsQuery cfg.state then listOracle (List.replicate N false) (addrVal cfg.addr)
      else none := by
    rw [hM.state_eq, hinBounds, listOracle_replicate_false]
    by_cases hwq : M.wantsQuery cfg.state = true <;>
      by_cases hlt : addrVal cfg.addr < N <;> simp [hwq, hlt]
  -- Now handle halted vs non-halted uniformly
  cases hhalt : M.halt cfg.state with
  | some out =>
    have hstep_cfg : M.step (listOracle (List.replicate N false)) cfg = cfg :=
      M.step_of_halt _ hhalt
    rw [hstep_cfg]
    have hhalted : (M.halt S.state).isSome = true := by rw [hM.state_eq, hhalt]; rfl
    have hstep_sim : S.step M N hL hW (t + 1) =
        { state := S.state
          leftStack := fun j => (LevelStack.step hL (t + 1) .nop (S.leftStack j)).1
          rightStack := fun j => (LevelStack.step hL (t + 1) .nop (S.rightStack j)).1
          cur := fun j => encOptBool (decOptBool (S.cur j))
          lowPres := S.lowPres
          lowVal := S.lowVal
          ovf := (LevelStack.step hL (t + 1) .nop S.ovf).1 } := by
      simp only [SimState.step, hhalted, ↓reduceIte]
    rw [hstep_sim]
    refine ⟨hM.state_eq, fun j => step_bal .nop _ (hM.left_bal j),
      fun j => step_bal .nop _ (hM.right_bal j), step_bal .nop _ hM.ovf_bal,
      ?_, ?_, ?_, ?_, ?_, ?_, hM.lowPres_eq, hM.lowVal_eq, ?_⟩
    · intro j; dsimp only
      have heq : (LevelStack.step hL (t + 1) .nop (S.leftStack j)).1.toList =
          (S.leftStack j).toList := step_toList .nop _ (hM.left_bal j)
      rw [heq]; have := hM.left_len j; omega
    · intro j; dsimp only
      have heq : (LevelStack.step hL (t + 1) .nop (S.rightStack j)).1.toList =
          (S.rightStack j).toList := step_toList .nop _ (hM.right_bal j)
      rw [heq]; have := hM.right_len j; omega
    · dsimp only
      have heq : (LevelStack.step hL (t + 1) .nop S.ovf).1.toList = S.ovf.toList :=
        step_toList .nop _ hM.ovf_bal
      rw [heq]; have := hM.ovf_len; omega
    · intro j m hm; dsimp only at hm ⊢
      have heq : (LevelStack.step hL (t + 1) .nop (S.leftStack j)).1.toList =
          (S.leftStack j).toList := step_toList .nop _ (hM.left_bal j)
      simpa [heq] using hM.left_cells j m (by rwa [← heq])
    · intro j m hm; dsimp only at hm ⊢
      have heq : (LevelStack.step hL (t + 1) .nop (S.rightStack j)).1.toList =
          (S.rightStack j).toList := step_toList .nop _ (hM.right_bal j)
      simpa [heq] using hM.right_cells j m (by rwa [← heq])
    · intro j; dsimp only; rw [hM.cur_eq j, decOptBool_encOptBool]
    · intro m hm; dsimp only at hm ⊢
      have heq : (LevelStack.step hL (t + 1) .nop S.ovf).1.toList = S.ovf.toList :=
        step_toList .nop _ hM.ovf_bal
      simpa [heq] using hM.ovf_cells m (by rwa [← heq])
  | none =>
    have hhalted : (M.halt S.state).isSome = false := by rw [hM.state_eq, hhalt]; rfl
    rcases htr : M.trans cfg.state (fun j => cfg.tapes j (cfg.heads j)) cfg.addr.head?
        (if M.wantsQuery cfg.state then listOracle (List.replicate N false) (addrVal cfg.addr)
          else none) with ⟨q', writes, moves, aop⟩
    have htr_sim : M.trans S.state (fun j => decOptBool (S.cur j))
        (if S.lowPres.getLsbD 0 then some (S.lowVal.getLsbD 0) else none)
        (if M.wantsQuery S.state then
          (if (!(((S.ovf ⟨0, by omega⟩).blk 0 0).getLsbD 2) &&
            S.lowVal.ult (BitVec.ofNat W N)) then some false else none)
        else none) = (q', writes, moves, aop) := by
      rw [hqbit, hM.state_eq, hsyms, haHead, htr]
    have hstep_cfg : M.step (listOracle (List.replicate N false)) cfg =
        { state := q'
          tapes := fun j z => if z = cfg.heads j then writes j else cfg.tapes j z
          heads := fun j => moveHead (cfg.heads j) (moves j)
          addr := applyAddrOp aop cfg.addr } := by
      rw [M.step_of_not_halt _ hhalt]
      simp only [htr]
    rw [hstep_cfg]
    let opL : Fin k → StackOp (BitVec 2) := fun j =>
      match moves j with | .left => .pop | .stay => .nop | .right => .push (encOptBool (writes j))
    let opR : Fin k → StackOp (BitVec 2) := fun j =>
      match moves j with | .left => .push (encOptBool (writes j)) | .stay => .nop | .right => .pop
    let ovfOp : StackOp (BitVec 3) :=
      match aop with
      | .hold => .nop
      | .push _ =>
        .push (packOvf (S.lowPres.getLsbD (W - 1)) (S.lowVal.getLsbD (W - 1))
          ((S.lowPres.getLsbD (W - 1) && S.lowVal.getLsbD (W - 1)) ||
            ((S.ovf ⟨0, by omega⟩).blk 0 0).getLsbD 2))
      | .pop => .pop
    have hS_step : S.step M N hL hW (t + 1) =
        { state := q'
          leftStack := fun j => (LevelStack.step hL (t + 1) (opL j) (S.leftStack j)).1
          rightStack := fun j => (LevelStack.step hL (t + 1) (opR j) (S.rightStack j)).1
          cur := fun j =>
            match moves j with
            | .left => (LevelStack.step hL (t + 1) (opL j) (S.leftStack j)).2
            | .stay => encOptBool (writes j)
            | .right => (LevelStack.step hL (t + 1) (opR j) (S.rightStack j)).2
          lowPres :=
            match aop with
            | .hold => S.lowPres
            | .push _ => shiftUp true S.lowPres
            | .pop => shiftDown (((S.ovf ⟨0, by omega⟩).blk 0 0).getLsbD 0) S.lowPres
          lowVal :=
            match aop with
            | .hold => S.lowVal
            | .push b => shiftUp b S.lowVal
            | .pop => shiftDown (((S.ovf ⟨0, by omega⟩).blk 0 0).getLsbD 1) S.lowVal
          ovf := (LevelStack.step hL (t + 1) ovfOp S.ovf).1 } := by
      simp only [SimState.step, hhalted, Bool.false_eq_true, ↓reduceIte, htr_sim, opL, opR, ovfOp]
    rw [hS_step]
    refine ⟨rfl, fun j => step_bal (opL j) _ (hM.left_bal j),
      fun j => step_bal (opR j) _ (hM.right_bal j), step_bal ovfOp _ hM.ovf_bal,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j; dsimp only; rw [step_toList (opL j) _ (hM.left_bal j)]
      have hlen := hM.left_len j
      cases hmj : moves j <;> simp [opL, hmj] <;> omega
    · intro j; dsimp only; rw [step_toList (opR j) _ (hM.right_bal j)]
      have hlen := hM.right_len j
      cases hmj : moves j <;> simp [opR, hmj] <;> omega
    · dsimp only; rw [step_toList ovfOp _ hM.ovf_bal]
      have hlen := hM.ovf_len
      cases aop <;> simp [ovfOp] <;> omega
    · intro j m hm; dsimp only at hm ⊢
      have hlist := step_toList (opL j) _ (hM.left_bal j)
      cases hmj : moves j with
      | left =>
        simp only [opL, hmj] at hlist hm ⊢; simp only [StackOp.applyList_pop] at hlist
        have hm' : m + 1 < (S.leftStack j).toList.length := by
          rw [hlist, List.length_tail] at hm; omega
        have hget : (LevelStack.step hL (t + 1) .pop (S.leftStack j)).1.toList[m] =
            (S.leftStack j).toList[m + 1] := by simp [hlist]
        rw [hget, hM.left_cells j (m + 1) hm']
        have hne : cfg.heads j - 1 - 1 - (m : ℤ) ≠ cfg.heads j := by omega
        have hidx : cfg.heads j - 1 - ((m : ℤ) + 1) = cfg.heads j - 1 - 1 - (m : ℤ) := by omega
        simp [hne, hidx]
      | stay =>
        simp only [opL, hmj] at hlist hm ⊢; simp only [StackOp.applyList_nop] at hlist
        have hm' : m < (S.leftStack j).toList.length := by rwa [← hlist]
        have hget : (LevelStack.step hL (t + 1) .nop (S.leftStack j)).1.toList[m] =
            (S.leftStack j).toList[m] := by simp [hlist]
        rw [hget, hM.left_cells j m hm']
        simp [show cfg.heads j - 1 - (m : ℤ) ≠ cfg.heads j by omega]
      | right =>
        simp only [opL, hmj] at hlist hm ⊢; simp only [StackOp.applyList_push] at hlist
        cases m with
        | zero =>
          have hget : (LevelStack.step hL (t + 1) (.push (encOptBool (writes j)))
              (S.leftStack j)).1.toList[0] = encOptBool (writes j) := by simp [hlist]
          rw [hget]; simp
        | succ m' =>
          have hm' : m' < (S.leftStack j).toList.length := by
            rw [hlist, List.length_cons] at hm; omega
          have hget : (LevelStack.step hL (t + 1) (.push (encOptBool (writes j)))
              (S.leftStack j)).1.toList[m' + 1] = (S.leftStack j).toList[m'] := by simp [hlist]
          rw [hget, hM.left_cells j m' hm']
          have hne : (m' : ℤ) + 1 ≠ 0 := by omega
          have hidx : cfg.heads j - 1 - (m' : ℤ) = cfg.heads j - ((m' : ℤ) + 1) := by omega
          simp [hne, hidx]
    · intro j m hm; dsimp only at hm ⊢
      have hlist := step_toList (opR j) _ (hM.right_bal j)
      cases hmj : moves j with
      | left =>
        simp only [opR, hmj] at hlist hm ⊢; simp only [StackOp.applyList_push] at hlist
        cases m with
        | zero =>
          have hget : (LevelStack.step hL (t + 1) (.push (encOptBool (writes j)))
              (S.rightStack j)).1.toList[0] = encOptBool (writes j) := by simp [hlist]
          rw [hget]; simp
        | succ m' =>
          have hm' : m' < (S.rightStack j).toList.length := by
            rw [hlist, List.length_cons] at hm; omega
          have hget : (LevelStack.step hL (t + 1) (.push (encOptBool (writes j)))
              (S.rightStack j)).1.toList[m' + 1] = (S.rightStack j).toList[m'] := by simp [hlist]
          rw [hget, hM.right_cells j m' hm']
          have hne : (m' : ℤ) + 1 ≠ 0 := by omega
          have hidx : cfg.heads j + 1 + (m' : ℤ) = cfg.heads j + ((m' : ℤ) + 1) := by omega
          simp [hne, hidx]
      | stay =>
        simp only [opR, hmj] at hlist hm ⊢; simp only [StackOp.applyList_nop] at hlist
        have hm' : m < (S.rightStack j).toList.length := by rwa [← hlist]
        have hget : (LevelStack.step hL (t + 1) .nop (S.rightStack j)).1.toList[m] =
            (S.rightStack j).toList[m] := by simp [hlist]
        rw [hget, hM.right_cells j m hm']
        simp [show cfg.heads j + 1 + (m : ℤ) ≠ cfg.heads j by omega]
      | right =>
        simp only [opR, hmj] at hlist hm ⊢; simp only [StackOp.applyList_pop] at hlist
        have hm' : m + 1 < (S.rightStack j).toList.length := by
          rw [hlist, List.length_tail] at hm; omega
        have hget : (LevelStack.step hL (t + 1) .pop (S.rightStack j)).1.toList[m] =
            (S.rightStack j).toList[m + 1] := by simp [hlist]
        rw [hget, hM.right_cells j (m + 1) hm']
        have hne : cfg.heads j + 1 + 1 + (m : ℤ) ≠ cfg.heads j := by omega
        have hidx : cfg.heads j + 1 + ((m : ℤ) + 1) = cfg.heads j + 1 + 1 + (m : ℤ) := by omega
        simp [hne, hidx]
    · intro j; dsimp only
      cases hmj : moves j with
      | left =>
        have hpos : 0 < (S.leftStack j).toList.length := by have := hM.left_len j; omega
        have htop := step_head (opL j) _ (hM.left_bal j)
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpos] at htop
        rw [(Option.some.inj htop).symm, hM.left_cells j 0 hpos]; simp
      | stay => simp
      | right =>
        have hpos : 0 < (S.rightStack j).toList.length := by have := hM.right_len j; omega
        have htop := step_head (opR j) _ (hM.right_bal j)
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpos] at htop
        rw [(Option.some.inj htop).symm, hM.right_cells j 0 hpos]; simp
    · intro i; dsimp only
      cases aop with
      | hold => exact hM.lowPres_eq i
      | push b =>
        rw [getLsbD_shiftUp]
        rcases i with ⟨iv, hiv⟩
        cases iv with
        | zero => simp
        | succ r =>
          simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel, applyAddrOp_push, List.getElem?_cons_succ]
          exact hM.lowPres_eq ⟨r, by omega⟩
      | pop =>
        rw [getLsbD_shiftDown]
        have htail_get : ∀ u, (applyAddrOp .pop cfg.addr)[u]? = cfg.addr[u + 1]? := by
          intro u; cases cfg.addr <;> simp
        rw [htail_get]
        by_cases hi : i.val + 1 < W
        · simp only [hi, ↓reduceIte]; exact hM.lowPres_eq ⟨i.val + 1, hi⟩
        · have heq : i.val + 1 = W := by omega
          simp only [hi, ↓reduceIte]; rw [heq, hpack.1]
    · intro i; dsimp only
      cases aop with
      | hold => exact hM.lowVal_eq i
      | push b =>
        rw [getLsbD_shiftUp]
        rcases i with ⟨iv, hiv⟩
        cases iv with
        | zero => simp
        | succ r =>
          simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel, applyAddrOp_push, List.getElem?_cons_succ]
          exact hM.lowVal_eq ⟨r, by omega⟩
      | pop =>
        rw [getLsbD_shiftDown]
        have htail_get : ∀ u, (applyAddrOp .pop cfg.addr)[u]? = cfg.addr[u + 1]? := by
          intro u; cases cfg.addr <;> simp
        rw [htail_get]
        by_cases hi : i.val + 1 < W
        · simp only [hi, ↓reduceIte]; exact hM.lowVal_eq ⟨i.val + 1, hi⟩
        · have heq : i.val + 1 = W := by omega
          simp only [hi, ↓reduceIte]; rw [heq, hpack.2.1]
    · intro m hm; dsimp only at hm ⊢
      have hlist := step_toList ovfOp _ hM.ovf_bal
      cases haop : aop with
      | hold =>
        simp only [ovfOp, haop] at hlist hm ⊢; simp only [StackOp.applyList_nop] at hlist
        have hm' : m < S.ovf.toList.length := by rwa [← hlist]
        have hget : (LevelStack.step hL (t + 1) .nop S.ovf).1.toList[m] = S.ovf.toList[m] := by
          simp [hlist]
        rw [hget, hM.ovf_cells m hm']; rfl
      | push b =>
        simp only [ovfOp, haop] at hlist hm ⊢; simp only [StackOp.applyList_push] at hlist
        cases m with
        | zero =>
          have hget : (LevelStack.step hL (t + 1)
              (.push (packOvf (S.lowPres.getLsbD (W - 1)) (S.lowVal.getLsbD (W - 1))
                ((S.lowPres.getLsbD (W - 1) && S.lowVal.getLsbD (W - 1)) ||
                  ((S.ovf ⟨0, by omega⟩).blk 0 0).getLsbD 2)))
              S.ovf).1.toList[0] =
              packOvf (S.lowPres.getLsbD (W - 1)) (S.lowVal.getLsbD (W - 1))
                ((S.lowPres.getLsbD (W - 1) && S.lowVal.getLsbD (W - 1)) ||
                  ((S.ovf ⟨0, by omega⟩).blk 0 0).getLsbD 2) := by
            simp only [hlist, List.getElem_cons_zero]
          rw [hget, Nat.add_zero, hM.lowPres_eq ⟨W - 1, by omega⟩, hM.lowVal_eq ⟨W - 1, by omega⟩,
            hpack.2.2]
          have hW_eq : W - 1 + 1 = W := by omega
          have hgetW : (b :: cfg.addr)[W]? = cfg.addr[W - 1]? := by
            conv_lhs => rw [← hW_eq]
            rfl
          simp only [applyAddrOp_push, hgetW]
          congr 1
          conv_rhs => rw [← hW_eq, List.drop_succ_cons]
          cases hdrop : cfg.addr[W - 1]? with
          | none =>
            have hnil : cfg.addr.drop (W - 1) = [] :=
              List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.1 hdrop)
            have hnil2 : cfg.addr.drop W = [] :=
              List.drop_eq_nil_of_le (by have := List.getElem?_eq_none_iff.1 hdrop; omega)
            simp [hnil, hnil2]
          | some bit =>
            have hlt : W - 1 < cfg.addr.length := by
              by_contra hge
              rw [List.getElem?_eq_none (by omega)] at hdrop; cases hdrop
            have hcons_d : cfg.addr.drop (W - 1) = bit :: cfg.addr.drop W := by
              rw [List.drop_eq_getElem_cons hlt, hW_eq]; congr 1
              rw [List.getElem?_eq_getElem hlt] at hdrop; exact Option.some.inj hdrop
            rw [hcons_d]; simp
        | succ m' =>
          have hm' : m' < S.ovf.toList.length := by rw [hlist, List.length_cons] at hm; omega
          have hget : (LevelStack.step hL (t + 1)
              (.push (packOvf (S.lowPres.getLsbD (W - 1)) (S.lowVal.getLsbD (W - 1))
                ((S.lowPres.getLsbD (W - 1) && S.lowVal.getLsbD (W - 1)) ||
                  ((S.ovf ⟨0, by omega⟩).blk 0 0).getLsbD 2)))
              S.ovf).1.toList[m' + 1] = S.ovf.toList[m'] := by
            simp only [hlist, List.getElem_cons_succ]
          rw [hget, hM.ovf_cells m' hm']
          simp only [applyAddrOp_push, show W + (m' + 1) = (W + m') + 1 by omega,
            List.getElem?_cons_succ, List.drop_succ_cons]
      | pop =>
        simp only [ovfOp, haop] at hlist hm ⊢; simp only [StackOp.applyList_pop] at hlist
        have hm' : m + 1 < S.ovf.toList.length := by rw [hlist, List.length_tail] at hm; omega
        have hget : (LevelStack.step hL (t + 1) .pop S.ovf).1.toList[m] =
            S.ovf.toList[m + 1] := by simp [hlist]
        rw [hget, hM.ovf_cells (m + 1) hm']
        have htail_get : ∀ u, (applyAddrOp .pop cfg.addr)[u]? = cfg.addr[u + 1]? := by
          intro u; cases cfg.addr <;> simp
        rw [htail_get, show W + (m + 1) = W + m + 1 by omega]; congr 1
        cases cfg.addr <;> simp [List.drop_succ_cons]

/-! ### Wire sets and per-step De Morgan synthesis -/

/-- Wire set of all bits in a `SimState k State L W`, encoding `State` via `e`. -/
@[expose] def simWires {n k L W : ℕ} {State : Type} [Fintype State]
    (e : State ≃ Fin (Fintype.card State)) (S : BitString n → SimState k State L W) :
    Set (BooleanFunction n) :=
  (Set.range fun b : Fin (Nat.clog 2 (Fintype.card State + 1)) =>
      fun x => (e (S x).state).val.testBit b.val) ∪
  (⋃ j : Fin k, stackWires (fun x => (S x).leftStack j)) ∪
  (⋃ j : Fin k, stackWires (fun x => (S x).rightStack j)) ∪
  (⋃ j : Fin k, wordWires (fun x => (S x).cur j)) ∪
  wordWires (fun x => (S x).lowPres) ∪
  wordWires (fun x => (S x).lowVal) ∪
  stackWires (fun x => (S x).ovf)

/-- Zero-gate initialization of `SimState.init` on `prefixBits ++ List.ofFn y` from
`inputs w ∪ {const false, const true}`. -/
theorem simWires_init_subset {k L W w : ℕ} {State : Type} [Fintype State]
    (e : State ≃ Fin (Fintype.card State)) (M : RATM k State) (prefixBits : List Bool) :
    simWires e (fun y : BitString w => SimState.init (L := L) (W := W) M
      (prefixBits ++ List.ofFn y)) ⊆
      inputs w ∪ {fun _ => false, fun _ => true} := by
  set base : Set (BooleanFunction w) := inputs w ∪ {fun _ => false, fun _ => true}
  have hF : (fun _ : BitString w => false) ∈ base := Or.inr (Set.mem_insert _ _)
  have hT : (fun _ : BitString w => true) ∈ base :=
    Or.inr (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hconst_mem : ∀ b : Bool, (fun _ : BitString w => b) ∈ base := by
    intro b; cases b
    · exact hF
    · exact hT
  have haux_bit : ∀ (m : ℕ) (q : Fin 2), (fun y : BitString w =>
        (encOptBool (prefixBits ++ List.ofFn y)[m]?).getLsbD q.val) ∈ base := by
    intro m q
    by_cases h1 : m < prefixBits.length
    · have heq : (fun y : BitString w =>
          (encOptBool (prefixBits ++ List.ofFn y)[m]?).getLsbD q.val) =
          fun _ => (encOptBool (some prefixBits[m])).getLsbD q.val := by
        funext y; rw [List.getElem?_append_left h1, List.getElem?_eq_getElem h1]
      rw [heq]; exact hconst_mem _
    · by_cases h2 : m - prefixBits.length < w
      · have heq : ∀ y : BitString w,
            (prefixBits ++ List.ofFn y)[m]? = some (y ⟨m - prefixBits.length, h2⟩) := fun y => by
          rw [List.getElem?_append_right (by omega), List.getElem?_ofFn]
          simp [h2]
        fin_cases q
        · have hf : (fun y : BitString w =>
              (encOptBool (prefixBits ++ List.ofFn y)[m]?).getLsbD 0) = fun _ => true := by
            funext y; rw [heq y]; cases y ⟨m - prefixBits.length, h2⟩ <;> decide
          rw [hf]; exact hT
        · have hf : (fun y : BitString w =>
              (encOptBool (prefixBits ++ List.ofFn y)[m]?).getLsbD 1) =
              fun y => y ⟨m - prefixBits.length, h2⟩ := by
            funext y; rw [heq y]; cases y ⟨m - prefixBits.length, h2⟩ <;> decide
          rw [hf]; exact Or.inl ⟨⟨m - prefixBits.length, h2⟩, rfl⟩
      · have heq : (fun y : BitString w =>
            (encOptBool (prefixBits ++ List.ofFn y)[m]?).getLsbD q.val) = fun _ => false := by
          funext y
          rw [List.getElem?_eq_none (by simp; omega)]
          fin_cases q <;> decide
        rw [heq]; exact hF
  have hzero2 : ∀ (m : ℕ) (q : Fin 2), (fun _ : BitString w => (0#2).getLsbD q.val) ∈ base :=
    fun _ q => hconst_mem _
  have hzero3 : ∀ (m : ℕ) (q : Fin 3), (fun _ : BitString w => (0#3).getLsbD q.val) ∈ base :=
    fun _ q => hconst_mem _
  refine Set.union_subset (Set.union_subset (Set.union_subset (Set.union_subset
    (Set.union_subset (Set.union_subset ?_ ?_) ?_) ?_) ?_) ?_) ?_
  · rintro _ ⟨b, rfl⟩
    simpa [SimState.init] using hconst_mem ((e M.start).val.testBit b.val)
  · refine Set.iUnion_subset fun j => ?_
    exact stackWires_init_subset (fun _ _ => 0#2) hF hT hzero2
  · refine Set.iUnion_subset fun j => ?_
    by_cases hj : j.val = 0
    · have heq : (fun y : BitString w => (SimState.init (L := L) (W := W) M
          (prefixBits ++ List.ofFn y)).rightStack j) =
          fun y => LevelStack.init (L :=
            L) (fun m => encOptBool (prefixBits ++ List.ofFn y)[m + 1]?) := by
        funext y; simp [SimState.init, hj]
      rw [heq]
      exact stackWires_init_subset _ hF hT fun m q => haux_bit (m + 1) q
    · have heq : (fun y : BitString w => (SimState.init (L := L) (W := W) M
          (prefixBits ++ List.ofFn y)).rightStack j) =
          fun _ => LevelStack.init (L := L) (fun _ => 0#2) := by
        funext y; simp [SimState.init, hj]
      rw [heq]
      exact stackWires_init_subset (fun _ _ => 0#2) hF hT hzero2
  · refine Set.iUnion_subset fun j => ?_
    rintro _ ⟨q, rfl⟩
    by_cases hj : j.val = 0
    · simpa [SimState.init, hj] using haux_bit 0 q
    · simpa [SimState.init, hj] using hconst_mem ((0#2).getLsbD q.val)
  · rintro _ ⟨i, rfl⟩; simpa [SimState.init] using hF
  · rintro _ ⟨i, rfl⟩; simpa [SimState.init] using hF
  · exact stackWires_init_subset (fun _ _ => 0#3) hF hT hzero3

/-- Decode `Sbits` bits back into `State` (defaulting to `dflt` if out of range). -/
private def decodeState {State : Type} [Fintype State] (e : State ≃ Fin (Fintype.card State))
    (dflt : State) (v : BitString (Nat.clog 2 (Fintype.card State + 1))) : State :=
  let n := ∑ b : Fin (Nat.clog 2 (Fintype.card State + 1)), if v b then 2 ^ b.val else 0
  if h : n < Fintype.card State then e.symm ⟨n, h⟩ else dflt

private theorem decodeState_testBit {State : Type} [Fintype State]
    (e : State ≃ Fin (Fintype.card State)) (dflt st : State) :
    decodeState e dflt (fun b => (e st).val.testBit b.val) = st := by
  have hsum : ∀ (m x : ℕ), x < 2 ^ m →
      (∑ b : Fin m, if x.testBit b.val then 2 ^ b.val else 0) = x := by
    intro m
    induction m with
    | zero => intro x hx; simp at hx ⊢; omega
    | succ r ih =>
      intro x hx
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ', Nat.testBit_succ]
      have hmul : (∑ b : Fin r, if (x / 2).testBit b.val then 2 * 2 ^ b.val else 0) =
          2 * ∑ b : Fin r, if (x / 2).testBit b.val then 2 ^ b.val else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        split_ifs <;> ring
      rw [hmul, ih (x / 2) (by rw [pow_succ'] at hx; omega)]
      rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h] <;> omega
  have hlt : (e st).val < 2 ^ Nat.clog 2 (Fintype.card State + 1) := by
    have h1 := (e st).isLt
    have h2 : Fintype.card State + 1 ≤ 2 ^ Nat.clog 2 (Fintype.card State + 1) :=
      Nat.le_pow_clog (by norm_num) _
    omega
  simp only [decodeState, hsum _ _ hlt, (e st).isLt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]

/-- Per-step constant transition-table gate budget (depends only on `k` and `cardState`). -/
@[expose] def transStepCost (k cardState : ℕ) : ℕ :=
  let sBits := Nat.clog 2 (cardState + 1)
  let mCtrl := sBits + 2 * k + 3
  let fCost := 2 ^ mCtrl * (2 * mCtrl + 2) + 1
  (sBits + 12 * k + 3) * fCost + 16 * k + 9

/-- Synthesis of one oblivious simulation step `SimState.step` at 1-indexed time `t`. -/
theorem synthesis_simStep {n k L W : ℕ} {State : Type} [Fintype State]
    (e : State ≃ Fin (Fintype.card State)) (M : RATM k State) (N : ℕ)
    (hL : 2 ≤ L) (hW : 1 ≤ W) (t : ℕ) {s : Set (BooleanFunction n)}
    (S : BitString n → SimState k State L W)
    (hS : simWires e S ⊆ s)
    (hN : wordWires (fun _ : BitString n => BitVec.ofNat W N) ⊆ s)
    (_ : (fun _ : BitString n => false) ∈ s)
    (hT : (fun _ : BitString n => true) ∈ s) :
    Synthesis interpretation s (simWires e (fun x => (S x).step M N hL hW t))
      (transStepCost k (Fintype.card State) + 21 * W +
        2 * k * levelStackStepCost 2 L t + levelStackStepCost 3 L t) := by
  set sBits := Nat.clog 2 (Fintype.card State + 1)
  set mCtrl := sBits + 2 * k + 3
  set fCost := 2 ^ mCtrl * (2 * mCtrl + 2) + 1
  -- Extract availability of components of `S` in `s`
  have hSt : ∀ b : Fin sBits, (fun x => (e (S x).state).val.testBit b.val) ∈ s :=
    fun b => hS (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨b, rfl⟩))))))
  have hLS : ∀ j : Fin k, stackWires (fun x => (S x).leftStack j) ⊆ s :=
    fun j f hf => hS (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨j,
      hf⟩)))))))
  have hRS : ∀ j : Fin k, stackWires (fun x => (S x).rightStack j) ⊆ s :=
    fun j f hf => hS (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨j, hf⟩))))))
  have hCur : ∀ j : Fin k, wordWires (fun x => (S x).cur j) ⊆ s :=
    fun j f hf => hS (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨j, hf⟩)))))
  have hLP : wordWires (fun x => (S x).lowPres) ⊆ s := fun _ hf => hS (Or.inl (Or.inl (Or.inr hf)))
  have hLV : wordWires (fun x => (S x).lowVal) ⊆ s := fun _ hf => hS (Or.inl (Or.inr hf))
  have hOvf : stackWires (fun x => (S x).ovf) ⊆ s := fun _ hf => hS (Or.inr hf)
  have hovfTop_mem : ∀ q : Fin 3,
      (fun x => (((S x).ovf ⟨0, by omega⟩).blk 0 0).getLsbD q.val) ∈ s :=
    fun q => hOvf (Set.mem_iUnion.2 ⟨⟨0, by omega⟩, Or.inr ⟨(0, 0, q), rfl⟩⟩)
  -- Step 1: `inBounds` in `5 * W + 4` gates
  let inBounds : BooleanFunction n := fun x =>
    !((((S x).ovf ⟨0, by omega⟩).blk 0 0).getLsbD 2) && (S x).lowVal.ult (BitVec.ofNat W N)
  have hinB_syn : Synthesis interpretation s {inBounds} (5 * W + 4) := by
    have hult := Synthesis.word_ult (s := s) (fun x => (S x).lowVal) (fun _ => BitVec.ofNat W N)
      (fun i => hLV ⟨i, rfl⟩) (fun i => hN ⟨i, rfl⟩)
    have hnot := (Synthesis.of_mem (hovfTop_mem 2)).not
    exact (hnot.and hult).mono Set.Subset.rfl Set.Subset.rfl (by omega)
  -- Step 2: control inputs `wCtrl : Fin mCtrl → BooleanFunction n` in `s₁ := s ∪ {inBounds}`
  set s₁ := s ∪ {inBounds}
  let wCtrl : Fin mCtrl → BooleanFunction n := fun idx =>
    if h1 : idx.val < sBits then fun x => (e (S x).state).val.testBit idx.val
    else if h2 : idx.val < sBits + 2 * k then
      let off := idx.val - sBits
      fun x => ((S x).cur ⟨off / 2, by omega⟩).getLsbD (off % 2)
    else if idx.val = sBits + 2 * k then fun x => (S x).lowPres.getLsbD 0
    else if idx.val = sBits + 2 * k + 1 then fun x => (S x).lowVal.getLsbD 0
    else inBounds
  have hwCtrl : ∀ idx, wCtrl idx ∈ s₁ := fun idx => by
    dsimp only [wCtrl]
    split_ifs with h1 h2 h3 h4
    · exact Or.inl (hSt ⟨idx.val, h1⟩)
    · exact Or.inl (hCur ⟨(idx.val - sBits) / 2, by omega⟩ ⟨⟨(idx.val - sBits) % 2, by omega⟩, rfl⟩)
    · exact Or.inl (hLP ⟨⟨0, hW⟩, rfl⟩)
    · exact Or.inl (hLV ⟨⟨0, hW⟩, rfl⟩)
    · exact Or.inr rfl
  -- Helper decoding a `BitString mCtrl` back to `(state, syms, aHead, qbit)` and evaluating
  -- `M.trans`
  let evalCtrl (v : BitString mCtrl) :
      State × (Fin k → Option Bool) × (Fin k → TapeDir) × AddrOp :=
    let st := decodeState e M.start fun b => v ⟨b.val, by omega⟩
    let syms : Fin k → Option Bool := fun j =>
      if v ⟨sBits + 2 * j.val, by omega⟩ then some (v ⟨sBits + 2 * j.val + 1, by omega⟩) else none
    let aHead : Option Bool :=
      if v ⟨sBits + 2 * k, by omega⟩ then some (v ⟨sBits + 2 * k + 1, by omega⟩) else none
    let inB := v ⟨sBits + 2 * k + 2, by omega⟩
    let qbit : Option Bool := if M.wantsQuery st then (if inB then some false else none) else none
    if (M.halt st).isSome then (st, syms, fun _ => .stay, .hold)
    else M.trans st syms aHead qbit
  have hevalCtrl : ∀ x : BitString n, evalCtrl (fun idx => wCtrl idx x) =
        let ovfTop := ((S x).ovf ⟨0, by omega⟩).blk 0 0
        let inB := !(ovfTop.getLsbD 2) && (S x).lowVal.ult (BitVec.ofNat W N)
        let aHead := if (S x).lowPres.getLsbD 0 then some ((S x).lowVal.getLsbD 0) else none
        let syms := fun j => decOptBool ((S x).cur j)
        let qbit := if M.wantsQuery (S x).state then (if inB then some false else none) else none
        if (M.halt (S x).state).isSome then ((S x).state, syms, fun _ => .stay, .hold)
        else M.trans (S x).state syms aHead qbit := by
    intro x
    have hst_eq : decodeState e M.start (fun b => wCtrl ⟨b.val, by omega⟩ x) = (S x).state := by
      have hfun : (fun b : Fin sBits => wCtrl ⟨b.val, by omega⟩ x) =
          fun b => (e (S x).state).val.testBit b.val := by
        funext b; simp [wCtrl, b.isLt]
      rw [hfun, decodeState_testBit]
    have hsyms_eq : (fun j : Fin k =>
          if wCtrl ⟨sBits + 2 * j.val, by omega⟩ x then
            some (wCtrl ⟨sBits + 2 * j.val + 1, by omega⟩ x)
          else none) = fun j => decOptBool ((S x).cur j) := by
      funext j
      have h0 : wCtrl ⟨sBits + 2 * j.val, by omega⟩ x = ((S x).cur j).getLsbD 0 := by
        simp only [wCtrl, show ¬ (sBits + 2 * j.val < sBits) by omega, ↓reduceDIte,
          show sBits + 2 * j.val < sBits + 2 * k by omega, Nat.add_sub_cancel_left]
        have hd : 2 * j.val / 2 = j.val := by omega
        have hm : 2 * j.val % 2 = 0 := by omega
        simp [hd, hm]
      have h1 : wCtrl ⟨sBits + 2 * j.val + 1, by omega⟩ x = ((S x).cur j).getLsbD 1 := by
        simp only [wCtrl, show ¬ (sBits + 2 * j.val + 1 < sBits) by omega, ↓reduceDIte,
          show sBits + 2 * j.val + 1 < sBits + 2 * k by omega]
        have hs : sBits + 2 * j.val + 1 - sBits = 2 * j.val + 1 := by omega
        have hd : (2 * j.val + 1) / 2 = j.val := by omega
        have hm : (2 * j.val + 1) % 2 = 1 := by omega
        simp [hs, hd, hm]
      rw [h0, h1]; rfl
    have haHead_eq :
        (if wCtrl ⟨sBits + 2 * k, by omega⟩ x then some (wCtrl ⟨sBits + 2 * k + 1, by omega⟩ x)
          else none) =
        (if (S x).lowPres.getLsbD 0 then some ((S x).lowVal.getLsbD 0) else none) := by
      have h0 : wCtrl ⟨sBits + 2 * k, by omega⟩ x = (S x).lowPres.getLsbD 0 := by
        simp [wCtrl, show ¬ (sBits + 2 * k < sBits) by omega]
      have h1 : wCtrl ⟨sBits + 2 * k + 1, by omega⟩ x = (S x).lowVal.getLsbD 0 := by
        simp [wCtrl, show ¬ (sBits + 2 * k + 1 < sBits) by omega,
          show ¬ (sBits + 2 * k + 1 < sBits + 2 * k) by omega]
      rw [h0, h1]
    have hinB_eq : wCtrl ⟨sBits + 2 * k + 2, by omega⟩ x = inBounds x := by
      simp [wCtrl, show ¬ (sBits + 2 * k + 2 < sBits) by omega,
        show ¬ (sBits + 2 * k + 2 < sBits + 2 * k) by omega]
    simp only [evalCtrl, hst_eq, hsyms_eq, haHead_eq, hinB_eq, inBounds]
  -- Helper: any function of `evalCtrl (wCtrl · x)` synthesizes from `s₁` in `fCost` gates!
  have hofCtrl : ∀ φ : (State × (Fin k → Option Bool) × (Fin k → TapeDir) × AddrOp) → Bool,
      Synthesis interpretation s₁ {fun x => φ (evalCtrl fun idx => wCtrl idx x)} fCost :=
    fun φ => synthesis_of_factors wCtrl hwCtrl fun v => φ (evalCtrl v)
  -- Define exact step operations in terms of `evalCtrl`
  let stNextWires : Set (BooleanFunction n) :=
    Set.range fun b : Fin sBits =>
      fun x => (e (evalCtrl fun idx => wCtrl idx x).1).val.testBit b.val
  let opL_fn (j : Fin k) (x : BitString n) : StackOp (BitVec 2) :=
    match (evalCtrl fun idx => wCtrl idx x).2.2.1 j with
    | .left => .pop
    | .stay => .nop
    | .right => .push (encOptBool ((evalCtrl fun idx => wCtrl idx x).2.1 j))
  let opR_fn (j : Fin k) (x : BitString n) : StackOp (BitVec 2) :=
    match (evalCtrl fun idx => wCtrl idx x).2.2.1 j with
    | .left => .push (encOptBool ((evalCtrl fun idx => wCtrl idx x).2.1 j))
    | .stay => .nop
    | .right => .pop
  let isLeft (j : Fin k) : BooleanFunction n := fun x =>
    decide ((evalCtrl fun idx => wCtrl idx x).2.2.1 j = .left)
  let isRight (j : Fin k) : BooleanFunction n := fun x =>
    decide ((evalCtrl fun idx => wCtrl idx x).2.2.1 j = .right)
  let wrBit (j : Fin k) (q : Fin 2) : BooleanFunction n := fun x =>
    (encOptBool ((evalCtrl fun idx => wCtrl idx x).2.1 j)).getLsbD q.val
  let isAddrPush : BooleanFunction n := fun x =>
    match (evalCtrl fun idx => wCtrl idx x).2.2.2 with | .push _ => true | _ => false
  let addrPushB : BooleanFunction n := fun x =>
    match (evalCtrl fun idx => wCtrl idx x).2.2.2 with | .push b => b | _ => false
  let isAddrPop : BooleanFunction n := fun x =>
    match (evalCtrl fun idx => wCtrl idx x).2.2.2 with | .pop => true | _ => false
  -- Synthesize all `sBits + 12 * k + 3` control outputs in `(sBits + 12 * k + 3) * fCost` gates!
  let ctrlOut : Set (BooleanFunction n) :=
    stNextWires ∪
    (⋃ j : Fin k, opWires (opL_fn j) ∪ opWires (opR_fn j) ∪
      {isLeft j, isRight j, wrBit j 0, wrBit j 1}) ∪
    {isAddrPush, addrPushB, isAddrPop}
  have hctrlOut_syn : Synthesis interpretation s₁ ctrlOut ((sBits + 12 * k + 3) * fCost) := by
    have hSt_syn : Synthesis interpretation s₁ stNextWires (sBits * fCost) := by
      refine (Synthesis.family (I := interpretation) (s := s₁)
        (fun b : Fin sBits => fun x => (e (evalCtrl fun idx => wCtrl idx x).1).val.testBit b.val)
        (fun _ => fCost) fun b => hofCtrl fun r => (e r.1).val.testBit b.val).mono
        Set.Subset.rfl Set.Subset.rfl (by simp)
    have hTape_syn : Synthesis interpretation s₁
        (⋃ j : Fin k, opWires (opL_fn j) ∪ opWires (opR_fn j) ∪
          {isLeft j, isRight j, wrBit j 0, wrBit j 1}) (12 * k * fCost) := by
      refine (Synthesis.iUnion (I := interpretation) (s := s₁)
        (fun j : Fin k => opWires (opL_fn j) ∪ opWires (opR_fn j) ∪
          {isLeft j, isRight j, wrBit j 0, wrBit j 1})
        (fun _ => 12 * fCost) fun j => ?_).mono Set.Subset.rfl Set.Subset.rfl
        (by simp [Nat.mul_comm, Nat.mul_left_comm])
      let f12 : Fin 12 → BooleanFunction n := fun
        | ⟨0, _⟩ => fun x => match opL_fn j x with | .push _ => true | _ => false
        | ⟨1, _⟩ => fun x => match opL_fn j x with | .pop => true | _ => false
        | ⟨2, _⟩ => fun x => match opL_fn j x with | .push v => v.getLsbD 0 | _ => false
        | ⟨3, _⟩ => fun x => match opL_fn j x with | .push v => v.getLsbD 1 | _ => false
        | ⟨4, _⟩ => fun x => match opR_fn j x with | .push _ => true | _ => false
        | ⟨5, _⟩ => fun x => match opR_fn j x with | .pop => true | _ => false
        | ⟨6, _⟩ => fun x => match opR_fn j x with | .push v => v.getLsbD 0 | _ => false
        | ⟨7, _⟩ => fun x => match opR_fn j x with | .push v => v.getLsbD 1 | _ => false
        | ⟨8, _⟩ => isLeft j
        | ⟨9, _⟩ => isRight j
        | ⟨10, _⟩ => wrBit j 0
        | ⟨11, _⟩ => wrBit j 1
      refine (Synthesis.family (I := interpretation) (s :=
        s₁) f12 (fun _ => fCost) fun i => ?_).mono
        Set.Subset.rfl ?_ (by simp)
      · fin_cases i
        · convert hofCtrl (fun r => match r.2.2.1 j with | .right => true | _ => false) using 2
          funext x; dsimp only [f12,
            opL_fn]; cases (evalCtrl fun idx => wCtrl idx x).2.2.1 j <;> rfl
        · convert hofCtrl (fun r => match r.2.2.1 j with | .left => true | _ => false) using 2
          funext x; dsimp only [f12,
            opL_fn]; cases (evalCtrl fun idx => wCtrl idx x).2.2.1 j <;> rfl
        · convert hofCtrl (fun r => match r.2.2.1 j with
            | .right => (encOptBool (r.2.1 j)).getLsbD 0 | _ => false) using 2
          funext x; dsimp only [f12,
            opL_fn]; cases (evalCtrl fun idx => wCtrl idx x).2.2.1 j <;> rfl
        · convert hofCtrl (fun r => match r.2.2.1 j with
            | .right => (encOptBool (r.2.1 j)).getLsbD 1 | _ => false) using 2
          funext x; dsimp only [f12,
            opL_fn]; cases (evalCtrl fun idx => wCtrl idx x).2.2.1 j <;> rfl
        · convert hofCtrl (fun r => match r.2.2.1 j with | .left => true | _ => false) using 2
          funext x; dsimp only [f12,
            opR_fn]; cases (evalCtrl fun idx => wCtrl idx x).2.2.1 j <;> rfl
        · convert hofCtrl (fun r => match r.2.2.1 j with | .right => true | _ => false) using 2
          funext x; dsimp only [f12,
            opR_fn]; cases (evalCtrl fun idx => wCtrl idx x).2.2.1 j <;> rfl
        · convert hofCtrl (fun r => match r.2.2.1 j with
            | .left => (encOptBool (r.2.1 j)).getLsbD 0 | _ => false) using 2
          funext x; dsimp only [f12,
            opR_fn]; cases (evalCtrl fun idx => wCtrl idx x).2.2.1 j <;> rfl
        · convert hofCtrl (fun r => match r.2.2.1 j with
            | .left => (encOptBool (r.2.1 j)).getLsbD 1 | _ => false) using 2
          funext x; dsimp only [f12,
            opR_fn]; cases (evalCtrl fun idx => wCtrl idx x).2.2.1 j <;> rfl
        · exact hofCtrl fun r => decide (r.2.2.1 j = .left)
        · exact hofCtrl fun r => decide (r.2.2.1 j = .right)
        · exact hofCtrl fun r => (encOptBool (r.2.1 j)).getLsbD 0
        · exact hofCtrl fun r => (encOptBool (r.2.1 j)).getLsbD 1
      · rintro f (((hf | ⟨q, rfl⟩) | (hf | ⟨q, rfl⟩)) | hf)
        · rcases hf with rfl | rfl
          · exact ⟨⟨0, by decide⟩, funext fun x => by dsimp only [f12]; cases opL_fn j x <;> rfl⟩
          · exact ⟨⟨1, by decide⟩, funext fun x => by dsimp only [f12]; cases opL_fn j x <;> rfl⟩
        · fin_cases q
          · exact ⟨⟨2, by decide⟩, funext fun x => by dsimp only [f12]; cases opL_fn j x <;> rfl⟩
          · exact ⟨⟨3, by decide⟩, funext fun x => by dsimp only [f12]; cases opL_fn j x <;> rfl⟩
        · rcases hf with rfl | rfl
          · exact ⟨⟨4, by decide⟩, funext fun x => by dsimp only [f12]; cases opR_fn j x <;> rfl⟩
          · exact ⟨⟨5, by decide⟩, funext fun x => by dsimp only [f12]; cases opR_fn j x <;> rfl⟩
        · fin_cases q
          · exact ⟨⟨6, by decide⟩, funext fun x => by dsimp only [f12]; cases opR_fn j x <;> rfl⟩
          · exact ⟨⟨7, by decide⟩, funext fun x => by dsimp only [f12]; cases opR_fn j x <;> rfl⟩
        · rcases hf with rfl | rfl | rfl | rfl
          · exact ⟨⟨8, by decide⟩, rfl⟩
          · exact ⟨⟨9, by decide⟩, rfl⟩
          · exact ⟨⟨10, by decide⟩, rfl⟩
          · exact ⟨⟨11, by decide⟩, rfl⟩
    have hAddr_syn : Synthesis interpretation s₁ {isAddrPush, addrPushB,
      isAddrPop} (3 * fCost) := by
      have h1 := hofCtrl fun r => match r.2.2.2 with | .push _ => true | _ => false
      have h2 := hofCtrl fun r => match r.2.2.2 with | .push b => b | _ => false
      have h3 := hofCtrl fun r => match r.2.2.2 with | .pop => true | _ => false
      refine ((h1.union h2).union h3).mono Set.Subset.rfl ?_ (by omega)
      rintro f (rfl | rfl | rfl)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr rfl
    exact ((hSt_syn.union hTape_syn).union hAddr_syn).mono Set.Subset.rfl Set.Subset.rfl
      (by ring_nf; omega)
  -- Step 3: from `s₂ := s₁ ∪ ctrlOut`, synthesize `ovfOp` (`5` gates), all `2 * k` tape stack
  -- steps,
  -- `ovf` stack step, `nextCur` (`16 * k` gates), and `nextLowPres`/`nextLowVal` (`16 * W` gates)!
  set s₂ := s₁ ∪ ctrlOut
  have hs_s₂ : s ⊆ s₂ := Set.subset_union_left.trans Set.subset_union_left
  have hPush_m : isAddrPush ∈ s₂ := Or.inr (Or.inr (Set.mem_insert _ _))
  have hPushB_m : addrPushB ∈ s₂ := Or.inr (Or.inr (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  have hPop_m : isAddrPop ∈ s₂ :=
    Or.inr (Or.inr (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  let ovfOp_fn (x : BitString n) : StackOp (BitVec 3) :=
    match (evalCtrl fun idx => wCtrl idx x).2.2.2 with
    | .hold => .nop
    | .push _ =>
      let ep := (S x).lowPres.getLsbD (W - 1)
      let ev := (S x).lowVal.getLsbD (W - 1)
      .push (packOvf ep ev ((ep && ev) || (((S x).ovf ⟨0, by omega⟩).blk 0 0).getLsbD 2))
    | .pop => .pop
  have hovfOp_syn : Synthesis interpretation s₂ (opWires ovfOp_fn) 5 := by
    let bit0 : BooleanFunction n := fun x =>
      isAddrPush x && (S x).lowPres.getLsbD (W - 1)
    let bit1 : BooleanFunction n := fun x =>
      isAddrPush x && (S x).lowVal.getLsbD (W - 1)
    let hasT : BooleanFunction n := fun x =>
      ((S x).lowPres.getLsbD (W - 1) && (S x).lowVal.getLsbD (W - 1)) ||
        (((S x).ovf ⟨0, by omega⟩).blk 0 0).getLsbD 2
    let bit2 : BooleanFunction n := fun x => isAddrPush x && hasT x
    have h0 : Synthesis interpretation s₂ {bit0} 1 :=
      (Synthesis.of_mem hPush_m).and (Synthesis.of_mem (hs_s₂ (hLP ⟨⟨W - 1, by omega⟩, rfl⟩)))
    have h1 : Synthesis interpretation s₂ {bit1} 1 :=
      (Synthesis.of_mem hPush_m).and (Synthesis.of_mem (hs_s₂ (hLV ⟨⟨W - 1, by omega⟩, rfl⟩)))
    have hhas : Synthesis interpretation s₂ {hasT} 2 :=
      ((Synthesis.of_mem (hs_s₂ (hLP ⟨⟨W - 1, by omega⟩, rfl⟩))).and
        (Synthesis.of_mem (hs_s₂ (hLV ⟨⟨W - 1, by omega⟩, rfl⟩)))).or
        (Synthesis.of_mem (hs_s₂ (hovfTop_mem 2)))
    have h2 : Synthesis interpretation s₂ {bit2} 3 :=
      (Synthesis.of_mem hPush_m).and hhas
    have hcomb := (((Synthesis.of_mem hPush_m).union (Synthesis.of_mem hPop_m)).union
      ((h0.union h1).union h2))
    refine hcomb.mono Set.Subset.rfl ?_ (by omega)
    rintro f ((h | h) | ⟨q, rfl⟩)
    · have hf : f = isAddrPush := by
        rw [h]; funext x; dsimp only [ovfOp_fn, isAddrPush]
        cases (evalCtrl fun idx => wCtrl idx x).2.2.2 <;> rfl
      rw [hf]; exact Or.inl (Or.inl rfl)
    · have hf : f = isAddrPop := by
        rw [h]; funext x; dsimp only [ovfOp_fn, isAddrPop]
        cases (evalCtrl fun idx => wCtrl idx x).2.2.2 <;> rfl
      rw [hf]; exact Or.inl (Or.inr rfl)
    · fin_cases q
      · refine Or.inr (Or.inl (Or.inl ?_))
        funext x; dsimp only [ovfOp_fn, bit0, isAddrPush]
        cases (evalCtrl fun idx => wCtrl idx x).2.2.2 <;>
          simp only [getLsbD_packOvf, Bool.false_and, Bool.true_and]
      · refine Or.inr (Or.inl (Or.inr ?_))
        funext x; dsimp only [ovfOp_fn, bit1, isAddrPush]
        cases (evalCtrl fun idx => wCtrl idx x).2.2.2 <;>
          simp only [getLsbD_packOvf, Bool.false_and, Bool.true_and]
      · refine Or.inr (Or.inr ?_)
        funext x; dsimp only [ovfOp_fn, bit2, hasT, isAddrPush]
        cases (evalCtrl fun idx => wCtrl idx x).2.2.2 <;>
          simp only [getLsbD_packOvf, Bool.false_and, Bool.true_and]
  -- Step 3b: `leftStack` and `rightStack` updates (`2 * k * levelStackStepCost 2 L t`)
  have hLS_syn : Synthesis interpretation s₂
      (⋃ j : Fin k,
        stackWires (fun x => (LevelStack.step hL t (opL_fn j x) ((S x).leftStack j)).1) ∪
        wordWires (fun x => (LevelStack.step hL t (opL_fn j x) ((S x).leftStack j)).2))
      (k * levelStackStepCost 2 L t) := by
    refine (Synthesis.iUnion (I := interpretation) (s := s₂) _ (fun _ => levelStackStepCost 2 L t)
      fun j => synthesis_levelStack_step hL t (opL_fn j) (fun x => (S x).leftStack j) ?_
        ((hLS j).trans hs_s₂)).mono Set.Subset.rfl Set.Subset.rfl (by simp)
    intro f hf
    exact Or.inr (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨j, Or.inl (Or.inl hf)⟩)))
  have hRS_syn : Synthesis interpretation s₂
      (⋃ j : Fin k,
        stackWires (fun x => (LevelStack.step hL t (opR_fn j x) ((S x).rightStack j)).1) ∪
        wordWires (fun x => (LevelStack.step hL t (opR_fn j x) ((S x).rightStack j)).2))
      (k * levelStackStepCost 2 L t) := by
    refine (Synthesis.iUnion (I := interpretation) (s := s₂) _ (fun _ => levelStackStepCost 2 L t)
      fun j => synthesis_levelStack_step hL t (opR_fn j) (fun x => (S x).rightStack j) ?_
        ((hRS j).trans hs_s₂)).mono Set.Subset.rfl Set.Subset.rfl (by simp)
    intro f hf
    exact Or.inr (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨j, Or.inl (Or.inr hf)⟩)))
  -- Step 3c: `ovf` stack update (`5 + levelStackStepCost 3 L t`)
  have hOvf_syn : Synthesis interpretation s₂
      (stackWires (fun x => (LevelStack.step hL t (ovfOp_fn x) (S x).ovf).1))
      (5 + levelStackStepCost 3 L t) := by
    have hst := synthesis_levelStack_step (s := s₂ ∪ opWires ovfOp_fn) hL t ovfOp_fn
      (fun x => (S x).ovf) Set.subset_union_right ((hOvf.trans hs_s₂).trans Set.subset_union_left)
    exact (hovfOp_syn.trans hst).mono Set.Subset.rfl Set.subset_union_left le_rfl
  -- Step 3d: `nextCur` (`16 * k` gates) — note `(stepL j).2 = ((S x).leftStack j 0).blk 0 0 ∈ s₂`!
  have hCur_syn : Synthesis interpretation s₂
      (⋃ j : Fin k, wordWires fun x => ((S x).step M N hL hW t).cur j) (16 * k) := by
    refine (Synthesis.iUnion (I := interpretation) (s := s₂) _ (fun _ => 16) fun j => ?_).mono
      Set.Subset.rfl Set.Subset.rfl (by simp [Nat.mul_comm])
    refine (Synthesis.family (I := interpretation) (s := s₂)
      (fun q : Fin 2 => fun x => (((S x).step M N hL hW t).cur j).getLsbD q.val)
      (fun _ => 8) fun q => ?_).mono Set.Subset.rfl Set.Subset.rfl (by simp)
    have hisL : isLeft j ∈ s₂ :=
      Or.inr (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨j, Or.inr (Set.mem_insert _ _)⟩)))
    have hisR : isRight j ∈ s₂ :=
      Or.inr (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨j, Or.inr (Set.mem_insert_of_mem _
        (Set.mem_insert _ _))⟩)))
    have hwr : wrBit j q ∈ s₂ := by
      fin_cases q
      · exact Or.inr (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨j, Or.inr (Set.mem_insert_of_mem _
          (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))⟩)))
      · exact Or.inr (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨j, Or.inr (Set.mem_insert_of_mem _
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))))⟩)))
    have htopL : (fun x => (((S x).leftStack j ⟨0, by omega⟩).blk 0 0).getLsbD q.val) ∈ s₂ :=
      hs_s₂ (hLS j (Set.mem_iUnion.2 ⟨⟨0, by omega⟩, Or.inr ⟨(0, 0, q), rfl⟩⟩))
    have htopR : (fun x => (((S x).rightStack j ⟨0, by omega⟩).blk 0 0).getLsbD q.val) ∈ s₂ :=
      hs_s₂ (hRS j (Set.mem_iUnion.2 ⟨⟨0, by omega⟩, Or.inr ⟨(0, 0, q), rfl⟩⟩))
    have hm1 := Synthesis.mux hisR htopR hwr
    have hm := hm1.trans (Synthesis.mux (Or.inl hisL) (Or.inl htopL) (Or.inr rfl))
    refine hm.mono Set.Subset.rfl ?_ (by omega)
    rw [Set.singleton_subset_iff]
    have heq : (fun x => (((S x).step M N hL hW t).cur j).getLsbD q.val) =
        fun x => if isLeft j x then (((S x).leftStack j ⟨0, by omega⟩).blk 0 0).getLsbD q.val
          else if isRight j x then (((S x).rightStack j ⟨0, by omega⟩).blk 0 0).getLsbD q.val
          else wrBit j q x := by
      funext x
      have hc := hevalCtrl x
      simp only [SimState.step, isLeft, isRight, wrBit, hc]
      cases hhal : (M.halt (S x).state).isSome
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases hmv : (M.trans (S x).state (fun j => decOptBool ((S x).cur j))
          (if (S x).lowPres.getLsbD 0 then some ((S x).lowVal.getLsbD 0) else none)
          (if M.wantsQuery (S x).state then
            if (!(((S x).ovf ⟨0, by omega⟩).blk 0 0).getLsbD 2 &&
              (S x).lowVal.ult (BitVec.ofNat W N)) = true then some false else none
          else none)).2.2.1 j <;> simp [LevelStack.step_snd, levelZeroStep_snd]
      · simp
    rw [heq]; exact Set.mem_singleton _
  -- Step 3e: `nextLowPres` and `nextLowVal` (`8 * W + 8 * W = 16 * W` gates)
  have hLP_syn : Synthesis interpretation s₂
      (wordWires fun x => ((S x).step M N hL hW t).lowPres) (8 * W) := by
    refine (Synthesis.family (I := interpretation) (s := s₂)
      (fun i : Fin W => fun x => (((S x).step M N hL hW t).lowPres).getLsbD i.val)
      (fun _ => 8) fun i => ?_).mono Set.Subset.rfl Set.Subset.rfl (by simp [Nat.mul_comm])
    let pushSrc : BooleanFunction n :=
      if h0 : i.val = 0 then fun _ => true else fun x => (S x).lowPres.getLsbD (i.val - 1)
    let popSrc : BooleanFunction n :=
      if h1 : i.val + 1 < W then fun x => (S x).lowPres.getLsbD (i.val + 1)
      else fun x => (((S x).ovf ⟨0, by omega⟩).blk 0 0).getLsbD 0
    have hps : pushSrc ∈ s₂ := by
      dsimp only [pushSrc]; split_ifs with h0
      · exact hs_s₂ hT
      · exact hs_s₂ (hLP ⟨⟨i.val - 1, by omega⟩, rfl⟩)
    have hpo : popSrc ∈ s₂ := by
      dsimp only [popSrc]; split_ifs with h1
      · exact hs_s₂ (hLP ⟨⟨i.val + 1, h1⟩, rfl⟩)
      · exact hs_s₂ (hovfTop_mem 0)
    have hstay : (fun x => (S x).lowPres.getLsbD i.val) ∈ s₂ := hs_s₂ (hLP ⟨i, rfl⟩)
    have hm1 := Synthesis.mux hPop_m hpo hstay
    have hm := hm1.trans (Synthesis.mux (Or.inl hPush_m) (Or.inl hps) (Or.inr rfl))
    refine hm.mono Set.Subset.rfl ?_ (by omega)
    rw [Set.singleton_subset_iff]
    have heq : (fun x => (((S x).step M N hL hW t).lowPres).getLsbD i.val) =
        fun x => if isAddrPush x then pushSrc x else if isAddrPop x then popSrc x
          else (S x).lowPres.getLsbD i.val := by
      funext x
      have hc := hevalCtrl x
      simp only [SimState.step, pushSrc, popSrc, isAddrPush, isAddrPop, hc]
      cases hhal : (M.halt (S x).state).isSome
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases (M.trans (S x).state (fun j => decOptBool ((S x).cur j))
          (if (S x).lowPres.getLsbD 0 then some ((S x).lowVal.getLsbD 0) else none)
          (if M.wantsQuery (S x).state then
            if (!(((S x).ovf ⟨0, by omega⟩).blk 0 0).getLsbD 2 &&
              (S x).lowVal.ult (BitVec.ofNat W N)) = true then some false else none
          else none)).2.2.2 with
        | hold => simp
        | push _ => simp only [getLsbD_shiftUp, ↓reduceIte]; split_ifs <;> rfl
        | pop => simp only [getLsbD_shiftDown, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> rfl
      · simp
    rw [heq]; exact Set.mem_singleton _
  have hLV_syn : Synthesis interpretation s₂
      (wordWires fun x => ((S x).step M N hL hW t).lowVal) (8 * W) := by
    refine (Synthesis.family (I := interpretation) (s := s₂)
      (fun i : Fin W => fun x => (((S x).step M N hL hW t).lowVal).getLsbD i.val)
      (fun _ => 8) fun i => ?_).mono Set.Subset.rfl Set.Subset.rfl (by simp [Nat.mul_comm])
    let pushSrc : BooleanFunction n :=
      if h0 : i.val = 0 then addrPushB else fun x => (S x).lowVal.getLsbD (i.val - 1)
    let popSrc : BooleanFunction n :=
      if h1 : i.val + 1 < W then fun x => (S x).lowVal.getLsbD (i.val + 1)
      else fun x => (((S x).ovf ⟨0, by omega⟩).blk 0 0).getLsbD 1
    have hps : pushSrc ∈ s₂ := by
      dsimp only [pushSrc]; split_ifs with h0
      · exact hPushB_m
      · exact hs_s₂ (hLV ⟨⟨i.val - 1, by omega⟩, rfl⟩)
    have hpo : popSrc ∈ s₂ := by
      dsimp only [popSrc]; split_ifs with h1
      · exact hs_s₂ (hLV ⟨⟨i.val + 1, h1⟩, rfl⟩)
      · exact hs_s₂ (hovfTop_mem 1)
    have hstay : (fun x => (S x).lowVal.getLsbD i.val) ∈ s₂ := hs_s₂ (hLV ⟨i, rfl⟩)
    have hm1 := Synthesis.mux hPop_m hpo hstay
    have hm := hm1.trans (Synthesis.mux (Or.inl hPush_m) (Or.inl hps) (Or.inr rfl))
    refine hm.mono Set.Subset.rfl ?_ (by omega)
    rw [Set.singleton_subset_iff]
    have heq : (fun x => (((S x).step M N hL hW t).lowVal).getLsbD i.val) =
        fun x => if isAddrPush x then pushSrc x else if isAddrPop x then popSrc x
          else (S x).lowVal.getLsbD i.val := by
      funext x
      have hc := hevalCtrl x
      simp only [SimState.step, pushSrc, popSrc, isAddrPush, isAddrPop, addrPushB, hc]
      cases hhal : (M.halt (S x).state).isSome
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases haop : (M.trans (S x).state (fun j => decOptBool ((S x).cur j))
          (if (S x).lowPres.getLsbD 0 then some ((S x).lowVal.getLsbD 0) else none)
          (if M.wantsQuery (S x).state then
            if (!(((S x).ovf ⟨0, by omega⟩).blk 0 0).getLsbD 2 &&
              (S x).lowVal.ult (BitVec.ofNat W N)) = true then some false else none
          else none)).2.2.2 with
        | hold => simp
        | push b =>
          simp only [getLsbD_shiftUp, ↓reduceIte]
          split_ifs with h0
          · simp only [hc, hhal, Bool.false_eq_true, ↓reduceIte, haop]
          · rfl
        | pop => simp only [getLsbD_shiftDown, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> rfl
      · simp
    rw [heq]; exact Set.mem_singleton _
  -- Step 4: combine Steps 1–3 via `comp` / `union` and match every field of `simWires`!
  have h12 := hinB_syn.comp hctrlOut_syn
  have h3all := ((((hLS_syn.union hRS_syn).union hOvf_syn).union hCur_syn).union hLP_syn).union
    hLV_syn
  have hs2_sub : s₂ ⊆ s ∪ ({inBounds} ∪ ctrlOut) := fun _ hf =>
    hf.elim (fun h => h.elim Or.inl (Or.inr ∘ Or.inl)) (Or.inr ∘ Or.inr)
  have h123 := h12.comp (h3all.mono hs2_sub Set.Subset.rfl le_rfl)
  refine h123.mono Set.Subset.rfl ?_ (by
    simp only [transStepCost, sBits, mCtrl, fCost]; ring_nf; omega)
  rintro f ((((((hf | hf) | hf) | hf) | hf) | hf) | hf)
  · rcases hf with ⟨b, rfl⟩
    dsimp only
    have heq : (fun x => (e ((S x).step M N hL hW t).state).val.testBit b.val) =
        fun x => (e (evalCtrl fun idx => wCtrl idx x).1).val.testBit b.val := by
      funext x; dsimp only [SimState.step]; rw [hevalCtrl x]
      cases (M.halt (S x).state).isSome <;> simp
    rw [heq]; exact Or.inl (Or.inr (Or.inl (Or.inl ⟨b, rfl⟩)))
  · rcases Set.mem_iUnion.1 hf with ⟨j, hj⟩
    have heq : (fun x => ((S x).step M N hL hW t).leftStack j) =
        fun x => (LevelStack.step hL t (opL_fn j x) ((S x).leftStack j)).1 := by
      funext x; dsimp only [SimState.step, opL_fn]; rw [hevalCtrl x]
      cases (M.halt (S x).state).isSome <;> simp
    rw [heq] at hj
    exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Set.mem_iUnion.2 ⟨j, Or.inl hj⟩))))))
  · rcases Set.mem_iUnion.1 hf with ⟨j, hj⟩
    have heq : (fun x => ((S x).step M N hL hW t).rightStack j) =
        fun x => (LevelStack.step hL t (opR_fn j x) ((S x).rightStack j)).1 := by
      funext x; dsimp only [SimState.step, opR_fn]; rw [hevalCtrl x]
      cases (M.halt (S x).state).isSome <;> simp
    rw [heq] at hj
    exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨j, Or.inl hj⟩))))))
  · exact Or.inr (Or.inl (Or.inl (Or.inr hf)))
  · exact Or.inr (Or.inl (Or.inr hf))
  · exact Or.inr (Or.inr hf)
  · have heq : (fun x => ((S x).step M N hL hW t).ovf) =
        fun x => (LevelStack.step hL t (ovfOp_fn x) (S x).ovf).1 := by
      funext x; dsimp only [SimState.step, ovfOp_fn]; rw [hevalCtrl x]
      cases (M.halt (S x).state).isSome <;> simp
    rw [heq] at hf
    exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr hf))))

/-! ### Main theorem: `O_M(T (log T + log N))` circuit simulation of `RATM`s on `0^N` -/

/-- **Pippenger–Fischer simulation of `RATM`s on the all-zeros oracle `0^N`**: for any `k`-tape
`RATM` `M`, there is a constant `C_M` depending only on `k` and `Fintype.card State` such that for
all `N, T, w`, any fixed `prefixBits : List Bool`, and any state predicate `outPred : State → Bool`,
the Boolean function `y ↦ outPred (M.run (listOracle (0^N)) (prefixBits ++ y) T).state` has
De Morgan circuit complexity `≤ C_M * (T * (Nat.clog 2 (T + 2) + Nat.clog 2 (N + 2) + 1) + 1)`.
-/
theorem pippenger_fischer_ratm_zero_oracle {k : ℕ} {State : Type} [Finite State]
    (M : RATM k State) :
    ∃ C_M : ℕ, ∀ (N T w : ℕ) (prefixBits : List Bool) (outPred : State → Bool),
      complexity interpretation (single fun y : BitString w =>
        outPred (M.run (listOracle (List.replicate N false)) (prefixBits ++ List.ofFn y) T).state) ≤
        C_M * (T * (Nat.clog 2 (T + 2) + Nat.clog 2 (N + 2) + 1) + 1) := by
  have : Fintype State := Fintype.ofFinite State
  let sBits := Nat.clog 2 (Fintype.card State + 1)
  let outCost := 2 ^ sBits * (2 * sBits + 2) + 1
  let baseC := transStepCost k (Fintype.card State) + 22 +
    2 * k * (1500 + 96 + 9600 * 3) + (1500 + 144 + 9900 * 3) + outCost + 10
  refine ⟨baseC, fun N T w prefixBits outPred => ?_⟩
  by_cases hT0 : T = 0
  · subst hT0
    have hconst : Synthesis interpretation (inputs w)
        {fun _ : BitString w => outPred M.start} 1 := Synthesis.const (outPred M.start)
    have hle := hconst.complexity_le
    have h1 : 1 ≤ baseC * (0 * (Nat.clog 2 (0 + 2) + Nat.clog 2 (N + 2) + 1) + 1) := by
      simp only [zero_mul, zero_add, mul_one, baseC]; omega
    exact hle.trans h1
  · have hTpos : 1 ≤ T := by omega
    let e : State ≃ Fin (Fintype.card State) := Fintype.equivFin State
    let L : ℕ := Nat.clog 2 (T + 2) + 2
    let W : ℕ := Nat.clog 2 (N + 2)
    have hL2 : 2 ≤ L := by omega
    have hW1 : 1 ≤ W := by
      have : 2 ≤ 2 ^ W := (show 2 ≤ N + 2 by omega).trans (Nat.le_pow_clog (b :=
        2) (by norm_num) (N + 2))
      by_contra h0; rw [show W = 0 by omega] at this; omega
    have hNW : N < 2 ^ W := by
      have := Nat.le_pow_clog (b := 2) (by norm_num) (N + 2); dsimp only [W]; omega
    have hTL : T < 2 ^ (L - 1) := by
      have := Nat.le_pow_clog (b := 2) (by norm_num) (T + 2)
      rw [show L - 1 = Nat.clog 2 (T + 2) + 1 by omega, pow_succ']; omega
    have hLT_init : T < 2 * (2 ^ L - 1) := by
      have := Nat.pow_le_pow_right (n := 2) (by norm_num) (show L - 1 ≤ L by omega)
      have := Nat.one_le_two_pow (n := L); omega
    let S_rec : ℕ → BitString w → SimState k State L W := fun t =>
      Nat.rec (fun y => SimState.init (L := L) (W := W) M (prefixBits ++ List.ofFn y))
        (fun r prev y => (prev y).step M N hL2 hW1 (r + 1)) t
    have hMatch : ∀ t ≤ T, ∀ y : BitString w, (S_rec t y).Matches T t
          (M.run (listOracle (List.replicate N false)) (prefixBits ++ List.ofFn y) t) := by
      intro t ht y
      induction t with
      | zero => exact SimState.matches_init M _ hLT_init
      | succ r ih =>
        have hrun : M.run (listOracle (List.replicate N false)) (prefixBits ++ List.ofFn y)
            (r + 1) = M.step (listOracle (List.replicate N false))
              (M.run (listOracle (List.replicate N false)) (prefixBits ++ List.ofFn y) r) := by
          simp only [RATM.run_eq_runFrom]; rw [M.runFrom_add _ r 1]; rfl
        rw [hrun]
        exact SimState.matches_step M hL2 hW1 hNW (by omega) (by omega) (ih (by omega))
    let baseWires : Set (BooleanFunction w) :=
      {fun _ => false, fun _ => true} ∪ wordWires (fun _ : BitString w => BitVec.ofNat W N)
    have hBase_syn : Synthesis interpretation (inputs w) baseWires (2 + W) := by
      refine (((Synthesis.const (n := w) (s := inputs w) false).union
        (Synthesis.const (n := w) (s := inputs w) true)).union
        (Synthesis.word_const (n := w) (s := inputs w) (BitVec.ofNat W N))).mono
        Set.Subset.rfl ?_ (by omega)
      rintro f ((rfl | rfl) | hf)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr hf
    set s0 : Set (BooleanFunction w) := inputs w ∪ baseWires
    have hF0 : (fun _ : BitString w => false) ∈ s0 := Or.inr (Or.inl (Set.mem_insert _ _))
    have hT0' : (fun _ : BitString w => true) ∈ s0 :=
      Or.inr (Or.inl (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    have hN0 : wordWires (fun _ : BitString w => BitVec.ofNat W N) ⊆ s0 :=
      Set.subset_union_right.trans Set.subset_union_right
    have hStep_syn : ∀ t : ℕ, Synthesis interpretation s0 (simWires e (S_rec t))
          (∑ r ∈ Finset.Icc 1 t, (transStepCost k (Fintype.card State) + 21 * W +
              2 * k * levelStackStepCost 2 L r + levelStackStepCost 3 L r)) := by
      intro t
      induction t with
      | zero =>
        simp only [Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty]
        exact Synthesis.of_subset ((simWires_init_subset e M prefixBits).trans fun f hf =>
          hf.elim Or.inl (Or.inr ∘ Or.inl))
      | succ r ih =>
        have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        have hstep := synthesis_simStep (s := s0 ∪ simWires e (S_rec r)) e M N hL2 hW1 (r + 1)
          (S_rec r) Set.subset_union_right (hN0.trans Set.subset_union_left)
          (Or.inl hF0) (Or.inl hT0')
        exact (ih.trans hstep).mono Set.Subset.rfl Set.Subset.rfl (by omega)
    have hOut_syn : Synthesis interpretation (s0 ∪ simWires e (S_rec T))
        {fun y : BitString w => outPred (S_rec T y).state} outCost := by
      let wS : Fin sBits → BooleanFunction w := fun b y => (e (S_rec T y).state).val.testBit b.val
      have hwS : ∀ b, wS b ∈ s0 ∪ simWires e (S_rec T) :=
        fun b => Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨b, rfl⟩))))))
      convert synthesis_of_factors wS hwS (fun v => outPred (decodeState e M.start v)) using 2
      funext y; dsimp only [wS]; rw [decodeState_testBit]
    have hFull := hBase_syn.trans ((hStep_syn T).trans hOut_syn)
    have hFun_eq : (fun y : BitString w => outPred (S_rec T y).state) = fun y : BitString w =>
        outPred (M.run (listOracle (List.replicate N false))
          (prefixBits ++ List.ofFn y) T).state := funext fun y => by
      rw [(hMatch T le_rfl y).state_eq]
    rw [hFun_eq] at hFull
    refine hFull.complexity_le.trans ?_
    have hsum2 := sum_levelStackStepCost_le 2 L T
    have hsum3 := sum_levelStackStepCost_le 3 L T
    have hsum_split :
        (∑ r ∈ Finset.Icc 1 T, (transStepCost k (Fintype.card State) + 21 * W +
            2 * k * levelStackStepCost 2 L r + levelStackStepCost 3 L r)) =
        (transStepCost k (Fintype.card State) + 21 * W) * T +
          2 * k * (∑ r ∈ Finset.Icc 1 T, levelStackStepCost 2 L r) +
          (∑ r ∈ Finset.Icc 1 T, levelStackStepCost 3 L r) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
        smul_eq_mul, ← Finset.mul_sum]; ring
    rw [hsum_split]
    set A := Nat.clog 2 (T + 2)
    have hL_le : L ≤ 3 * (A + 1) := by simp only [L, A]; omega
    have hW_T : W ≤ T * W := Nat.le_mul_of_pos_left W hTpos
    have h2_inner : 1500 + 48 * 2 + (9000 + 300 * 2) * L ≤ (1500 + 96 + 9600 * 3) * (A + 1) :=
      (Nat.add_le_add (Nat.le_mul_of_pos_right 1596 (show 0 < A + 1 by omega))
        (Nat.mul_le_mul_left 9600 hL_le)).trans_eq (by ring)
    have h3_inner : 1500 + 48 * 3 + (9000 + 300 * 3) * L ≤ (1500 + 144 + 9900 * 3) * (A + 1) :=
      (Nat.add_le_add (Nat.le_mul_of_pos_right 1644 (show 0 < A + 1 by omega))
        (Nat.mul_le_mul_left 9900 hL_le)).trans_eq (by ring)
    set M_sz := T * (A + W + 1)
    have hA_le : (A + 1) * T ≤ M_sz :=
      (Nat.mul_comm (A + 1) T).le.trans (Nat.mul_le_mul_left T (by omega))
    have hT_le : T ≤ M_sz := Nat.le_mul_of_pos_right T (by omega)
    have hWT_le : W * T ≤ M_sz :=
      (Nat.mul_comm W T).le.trans (Nat.mul_le_mul_left T (by omega))
    set tc := transStepCost k (Fintype.card State)
    have h2'' : 2 * k * (∑ r ∈ Finset.Icc 1 T, levelStackStepCost 2 L r) ≤
        (2 * k * (1500 + 96 + 9600 * 3)) * M_sz :=
      ((Nat.mul_le_mul_left _ (hsum2.trans (Nat.mul_le_mul_right T h2_inner))).trans_eq
        (by ring)).trans (Nat.mul_le_mul_left _ hA_le)
    have h3'' : (∑ r ∈ Finset.Icc 1 T, levelStackStepCost 3 L r) ≤
        (1500 + 144 + 9900 * 3) * M_sz :=
      ((hsum3.trans (Nat.mul_le_mul_right T h3_inner)).trans_eq (by ring)).trans
        (Nat.mul_le_mul_left _ hA_le)
    have htc : (tc + 21 * W) * T ≤ (tc + 21) * M_sz := by
      rw [Nat.add_mul, Nat.add_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left tc hT_le)
        (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 21 hWT_le)
    have hW_le : W ≤ M_sz := hW_T.trans (by rw [Nat.mul_comm]; exact hWT_le)
    set B0 := tc + 22 + 2 * k * (1500 + 96 + 9600 * 3) + (1500 + 144 + 9900 * 3)
    have hsum_m : M_sz + ((tc + 21) * M_sz + (2 * k * (1500 + 96 + 9600 * 3)) * M_sz +
        (1500 + 144 + 9900 * 3) * M_sz) = B0 * M_sz := by dsimp only [B0]; ring
    have hmul_m : B0 * M_sz ≤ B0 * (M_sz + 1) := Nat.mul_le_mul_left B0 (Nat.le_succ _)
    have hout_le : outCost ≤ outCost * (M_sz + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have hbase_eq : baseC * (M_sz + 1) =
        B0 * (M_sz + 1) + outCost * (M_sz + 1) + 10 * (M_sz + 1) := by dsimp only [baseC, B0]; ring
    omega

end Papers.toc_v013a004
