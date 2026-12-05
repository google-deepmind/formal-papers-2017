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

public import CslibFrontier.Computability.Circuit.Boolean.AC0
public import CslibFrontier.Computability.Circuit.Boolean.ModGates
public import CslibFrontier.Computability.Circuit.Boolean.Nondeterminism
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Encoding
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Classes.PH
public import CslibFrontier.Computability.Complexity.Classes.Space
public import CslibFrontier.Computability.Complexity.Classes.Sparse
public import CslibFrontier.Computability.Complexity.Classes.ZPP
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.MCSP.Basic
public import CslibFrontier.Computability.MCSP.NP
public import CslibFrontier.Foundations.Data.BitString.List
public import CslibFrontier.Foundations.Data.BitString.Parity
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Murray and Williams (2017)

This module defines the computational models, encodings of MCSP and NMCSP, subpolynomial-time
deterministic and randomized local reductions, uniform constant-depth circuit reductions, and
complexity classes used in the formalization of Cody D. Murray and R. Ryan Williams,
*On the (Non) NP-Hardness of Computing Circuit Complexity* (Theory of Computing 13(4), 2017,
`doi:10.4086/toc.2017.v013a004`).

## Main definitions

* `Papers.«toc-v013a004».PARITY`: the parity language over `{0, 1}`.
* `Papers.«toc-v013a004».padFunction`, `Papers.«toc-v013a004».stringCC`: the Boolean function `f_T`
  and circuit complexity `CC(T)` of an arbitrary binary string `T`.
* `Papers.«toc-v013a004».MCSPUnary`, `Papers.«toc-v013a004».MCSPBinary`,
  `Papers.«toc-v013a004».MCSPFixed`: the unary, binary, and fixed-parameter encodings of MCSP
  from Section 2.
* `Papers.«toc-v013a004».RATM`: multi-tape random-access Turing machine with a binary address
  register for random access to read-only input strings.
* `Papers.«toc-v013a004».IsTimeReduction`, `Papers.«toc-v013a004».IsRandTimeReduction`,
  `Papers.«toc-v013a004».IsNaturalTimeReduction`,
  `Papers.«toc-v013a004».IsNaturalRandTimeReduction`: Definitions 1.1, 1.4, and 3.2.
* `Papers.«toc-v013a004».IOSize`, `Papers.«toc-v013a004».PUniformAC0Reducible`,
  `Papers.«toc-v013a004».PUniformNC0Reducible`,
  `Papers.«toc-v013a004».LogTimeUniformAC0Reducible`: infinitely-often circuit size and uniform
  constant-depth circuit reductions for Section 4.2.
* `Papers.«toc-v013a004».nondetComplexity`, `Papers.«toc-v013a004».NMCSP`,
  `Papers.«toc-v013a004».NMCSPDepthTwo`, `Papers.«toc-v013a004».MATIME`,
  `Papers.«toc-v013a004».MAEXP`: nondeterministic circuit complexity, NMCSP, and exponential-time
  Merlin–Arthur classes for Section 4.3.
-/

public section

namespace Papers.toc_v013a004

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Turing.MultiTapeTM Filter

/-! ### PARITY language and basic properties -/

/-- The language `PARITY` of binary strings containing an odd number of `true` (`1`) bits. -/
@[expose] def PARITY : Language Bool :=
  Language.ofSlices Cslib.parity

/-- Membership in `PARITY` is decided by folding XOR (`bne`) over the bit list. -/
theorem mem_PARITY_iff_foldl_bne (w : List Bool) :
    w ∈ PARITY ↔ w.foldl bne false = true := by
  change Cslib.parity w.length (fun i => w[i]) = true ↔ w.foldl bne false = true
  rw [Cslib.foldl_bne_eq_parity]

/-- Every all-zero string has even parity and therefore does not belong to `PARITY`. -/
theorem replicate_false_notMem_PARITY (n : ℕ) : List.replicate n false ∉ PARITY := by
  rw [mem_PARITY_iff_foldl_bne]
  induction n with
  | zero => simp
  | succ k ih => simpa [List.replicate_succ] using ih

/-- `PARITY` belongs to `AC0[2]`. -/
theorem PARITY_mem_AC0Mod_two : PARITY ∈ AC0Mod 2 := by
  refine ⟨1, fun _ => 1, PolynomiallyBounded.const 1, fun n => ?_⟩
  refine ⟨Circuit.oneGate (.gate n) id, ?_, ?_, ?_⟩
  · refine Circuit.computes_single_iff.2 fun x => ?_
    change Cslib.Circuits.Boolean.modGate 2 n x = PARITY.slice n x
    rw [modGate_two_eq_parity]
    exact (Language.slice_ofSlices Cslib.parity n).symm ▸ rfl
  · exact (Circuit.depth_le_size _).trans (by simp [Circuit.size_oneGate])
  · simp [Circuit.size_oneGate]

/-- `PARITY` is in `P`. -/
theorem PARITY_mem_P : (PARITY : Set (List Bool)) ∈ P encBits := by
  refine ⟨fun w => w.foldl bne false, ?_, mem_PARITY_iff_foldl_bne⟩
  have hstep : ComputableInPolyTime (fun p : Bool × Bool => bne p.1 p.2)
      (encPair encBool encBool) encBool := by
    have hf : (fun p : Bool × Bool => bne p.1 p.2) =
        fun p => (!p.1 && p.2) || (p.1 && !p.2) := by
      funext ⟨a, b⟩; cases a <;> cases b <;> rfl
    rw [hf]
    fun_prop
  exact ComputableInPolyTime.foldl' (encA := encBool) (encB := encBool) (encL := encBits)
    (list := id) (init := fun _ => false) (step := bne)
    .id' (.const false) hstep (B := fun _ => 1) (PolyBounded.const 1)
    (fun _ _ _ => by simp [encBool_apply])

/-- `PARITY` is in `NP`. -/
theorem PARITY_mem_NP : (PARITY : Set (List Bool)) ∈ NP encBits :=
  P_subset_NP PARITY_mem_P

/-! ### String truth tables, circuit complexity `CC(T)`, and Section 2 MCSP encodings -/

/-- The Boolean function `f_T` encoded by a binary string `T`, whose truth table is
`T` padded with trailing `false` (`0`) bits to length `2 ^ Nat.clog 2 T.length` (Section 2). -/
@[expose] def padFunction (T : List Bool) : BooleanFunction (Nat.clog 2 T.length) :=
  fun x => T.getD (BitString.equivFin (Nat.clog 2 T.length) x).val false

theorem padFunction_eval (T : List Bool) (x : BitString (Nat.clog 2 T.length)) :
    padFunction T x = T.getD (BitString.equivFin (Nat.clog 2 T.length) x).val false :=
  rfl

/-- The circuit complexity `CC(T) = CC(f_T)` of a binary string `T` over the De Morgan basis
(Section 2). -/
@[expose] noncomputable def stringCC (T : List Bool) : ℕ :=
  complexity interpretation (single (padFunction T))

theorem stringCC_eq_complexity (T : List Bool) :
    stringCC T = complexity interpretation (single (padFunction T)) :=
  rfl

private theorem val_equivFin_cast {m n : ℕ} (h : m = n) (x : BitString n) :
    (BitString.equivFin m (x ∘ Fin.cast h)).val = (BitString.equivFin n x).val := by
  subst h; rfl

private theorem complexity_comp_cast {m n : ℕ} (h : m = n) (f : BooleanFunction m) :
    complexity interpretation (single f) =
      complexity interpretation (single (f ∘ fun x => x ∘ Fin.cast h)) := by
  subst h; rfl

/-- When `T` has power-of-two length `2 ^ ℓ`, `padFunction T` agrees with `MCSP.tableFunction`. -/
theorem padFunction_ofFn_eq_symm {ℓ : ℕ} (T : BitString (2 ^ ℓ)) :
    ∀ x : BitString ℓ,
      padFunction (List.ofFn T)
        (x ∘ Fin.cast (by rw [List.length_ofFn, Nat.clog_pow _ _ (by omega)]))
        = (MCSP.truthTable ℓ).symm T x := by
  intro x
  have hclog : Nat.clog 2 (List.ofFn T).length = ℓ := by
    rw [List.length_ofFn, Nat.clog_pow _ _ (by omega)]
  unfold padFunction
  rw [val_equivFin_cast hclog x]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, (BitString.equivFin ℓ x).isLt,
    ↓reduceDIte, Option.getD_some]
  rfl

/-- For a `2 ^ ℓ`-bit truth table `T`, `stringCC (List.ofFn T)` equals the De Morgan circuit
complexity of `(MCSP.truthTable ℓ).symm T`. -/
theorem stringCC_ofFn {ℓ : ℕ} (T : BitString (2 ^ ℓ)) :
    stringCC (List.ofFn T) = complexity interpretation (single ((MCSP.truthTable ℓ).symm T)) := by
  have hclog : Nat.clog 2 (List.ofFn T).length = ℓ := by
    rw [List.length_ofFn, Nat.clog_pow _ _ (by omega)]
  unfold stringCC
  rw [complexity_comp_cast hclog (padFunction (List.ofFn T))]
  congr 2
  funext x
  exact padFunction_ofFn_eq_symm T x

/-- Big-endian binary decoding of a bit list (`[] ↦ 0`). -/
@[expose] def msbNat (bs : List Bool) : ℕ :=
  bs.foldl (fun acc b => 2 * acc + b.toNat) 0

@[simp] theorem msbNat_nil : msbNat [] = 0 := rfl

@[simp] theorem msbNat_singleton (b : Bool) : msbNat [b] = b.toNat := by
  simp [msbNat]

/-- Big-endian binary encoding of a positive integer `k` with most significant bit `true`
(and `[]` for `0`). -/
@[expose] def toMsbBits (k : ℕ) : List Bool :=
  (Nat.bits k).reverse

theorem toMsbBits_eq_reverse_bits (k : ℕ) : toMsbBits k = (Nat.bits k).reverse := rfl

theorem msbNat_append (u v : List Bool) :
    msbNat (u ++ v) = msbNat u * 2 ^ v.length + msbNat v := by
  unfold msbNat
  rw [List.foldl_append]
  suffices ∀ (init : ℕ) (l : List Bool),
      l.foldl (fun acc b => 2 * acc + b.toNat) init =
        init * 2 ^ l.length + l.foldl (fun acc b => 2 * acc + b.toNat) 0 by
    exact this _ v
  intro init l
  induction l generalizing init with
  | nil => simp
  | cons b tl ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih (2 * init + b.toNat), ih (2 * 0 + b.toNat)]
    ring

theorem msbNat_cons (b : Bool) (bs : List Bool) :
    msbNat (b :: bs) = b.toNat * 2 ^ bs.length + msbNat bs := by
  simpa [msbNat_singleton] using msbNat_append [b] bs

theorem msbNat_append_singleton (bs : List Bool) (b : Bool) :
    msbNat (bs ++ [b]) = 2 * msbNat bs + b.toNat := by
  rw [msbNat_append, List.length_singleton, pow_one, mul_comm, msbNat_singleton]

theorem msbNat_toMsbBits (k : ℕ) : msbNat (toMsbBits k) = k := by
  induction k using Nat.binaryRec with
  | zero => simp [toMsbBits, msbNat]
  | bit b n ih =>
    by_cases h : n = 0 ∧ b = false
    · rcases h with ⟨rfl, rfl⟩
      simp [toMsbBits, msbNat]
    · have hbits : Nat.bits (Nat.bit b n) = b :: Nat.bits n := by
        cases b
        · have hn : n ≠ 0 := fun hn0 => h ⟨hn0, rfl⟩
          exact Nat.bits_append_bit n false (fun hn0 => absurd hn0 hn)
        · exact Nat.bits_append_bit n true (fun _ => rfl)
      simp only [toMsbBits, hbits, List.reverse_cons, msbNat_append]
      rw [show msbNat (Nat.bits n).reverse = n from ih]
      cases b <;> simp [msbNat, Nat.bit] <;> omega

theorem head?_toMsbBits_of_pos {k : ℕ} (hk : 0 < k) :
    (toMsbBits k).head? = some true := by
  induction k using Nat.binaryRec with
  | zero => omega
  | bit b n ih =>
    by_cases hn : n = 0
    · subst hn
      cases b
      · simp [Nat.bit] at hk
      · simp [toMsbBits, Nat.bit]
    · have hbits : Nat.bits (Nat.bit b n) = b :: Nat.bits n := by
        cases b
        · exact Nat.bits_append_bit n false (fun hn0 => absurd hn0 hn)
        · exact Nat.bits_append_bit n true (fun _ => rfl)
      simp only [toMsbBits, hbits, List.reverse_cons]
      have hpos : 0 < n := Nat.pos_of_ne_zero hn
      have hne : (Nat.bits n).reverse ≠ [] := by
        intro hnil
        have := ih hpos
        simp [toMsbBits, hnil] at this
      rw [List.head?_append_of_ne_nil _ hne]
      exact ih hpos

/-- Length of the truth-table prefix in the Section 2 encodings: the largest power of two
strictly less than `m` (meaningful for `m ≥ 2`). -/
@[expose] def prefixPow2 (m : ℕ) : ℕ :=
  2 ^ Nat.log 2 (m - 1)

theorem prefixPow2_eq (m : ℕ) : prefixPow2 m = 2 ^ Nat.log 2 (m - 1) := rfl

theorem prefixPow2_lt {m : ℕ} (hm : 2 ≤ m) : prefixPow2 m < m := by
  have hle : 2 ^ Nat.log 2 (m - 1) ≤ m - 1 := Nat.pow_log_le_self 2 (by omega)
  unfold prefixPow2
  omega

theorem le_two_mul_prefixPow2 {m : ℕ} (hm : 2 ≤ m) : m ≤ 2 * prefixPow2 m := by
  have hlt : m - 1 < 2 ^ (Nat.log 2 (m - 1) + 1) := Nat.lt_pow_succ_log_self (by norm_num) (m - 1)
  unfold prefixPow2
  rw [pow_succ'] at hlt
  omega

/-- Unary encoding of MCSP (Section 2): strings `T ++ x` where `|T| = 2 ^ ℓ` is the largest
power of two strictly less than `|T ++ x|` and `CC(f_T) ≤ |x|`. -/
@[expose] def MCSPUnary : Language Bool :=
  {w : List Bool | 2 ≤ w.length ∧ stringCC (w.take (prefixPow2 w.length)) ≤
    w.length - prefixPow2 w.length}

theorem mem_MCSPUnary_iff (w : List Bool) :
    w ∈ MCSPUnary ↔ 2 ≤ w.length ∧
      stringCC (w.take (prefixPow2 w.length)) ≤ w.length - prefixPow2 w.length :=
  Iff.rfl

/-- Binary encoding of MCSP (Section 2): strings `T ++ kBits` where `|T| = 2 ^ ℓ` is the largest
power of two strictly less than `|T ++ kBits|`, `kBits` has most significant bit `1`, and
`CC(f_T) ≤ msbNat kBits`. -/
@[expose] def MCSPBinary : Language Bool :=
  {w : List Bool | 2 ≤ w.length ∧ (w.drop (prefixPow2 w.length)).head? = some true ∧
    stringCC (w.take (prefixPow2 w.length)) ≤ msbNat (w.drop (prefixPow2 w.length))}

theorem mem_MCSPBinary_iff (w : List Bool) :
    w ∈ MCSPBinary ↔ 2 ≤ w.length ∧ (w.drop (prefixPow2 w.length)).head? = some true ∧
      stringCC (w.take (prefixPow2 w.length)) ≤ msbNat (w.drop (prefixPow2 w.length)) :=
  Iff.rfl

/-- Fixed-parameter variant `MCSP'` with threshold `|T| ^ (1 / 2)` (Section 2). -/
@[expose] def MCSPFixed : Language Bool :=
  {T : List Bool | (stringCC T) ^ 2 ≤ T.length}

/-- Membership characterization for `MCSPUnary` in terms of `Cslib.MCSP`. -/
theorem mem_MCSPUnary_iff_mem_MCSP (w : List Bool) :
    w ∈ MCSPUnary ↔ 2 ≤ w.length ∧
      (⟨Nat.log 2 (w.length - 1),
        BitString.ofList (2 ^ Nat.log 2 (w.length - 1)) (w.take (prefixPow2 w.length)),
        w.length - prefixPow2 w.length⟩ : MCSP.Instance) ∈ MCSP := by
  constructor
  · rintro ⟨h2, hcc⟩
    refine ⟨h2, ?_⟩
    have hlen : (w.take (prefixPow2 w.length)).length = 2 ^ Nat.log 2 (w.length - 1) := by
      rw [List.length_take, min_eq_left (prefixPow2_lt h2).le]; rfl
    rw [MCSP.mem_iff]
    have hof := stringCC_ofFn (BitString.ofList (2 ^ Nat.log 2 (w.length - 1))
      (w.take (prefixPow2 w.length)))
    rw [BitString.ofFn_ofList hlen] at hof
    simpa [MCSP.Instance.function, ← hof] using hcc
  · rintro ⟨h2, hm⟩
    refine ⟨h2, ?_⟩
    have hlen : (w.take (prefixPow2 w.length)).length = 2 ^ Nat.log 2 (w.length - 1) := by
      rw [List.length_take, min_eq_left (prefixPow2_lt h2).le]; rfl
    rw [MCSP.mem_iff] at hm
    have hof := stringCC_ofFn (BitString.ofList (2 ^ Nat.log 2 (w.length - 1))
      (w.take (prefixPow2 w.length)))
    rw [BitString.ofFn_ofList hlen] at hof
    simpa [MCSP.Instance.function, ← hof] using hm

/-! ### Random-Access Turing Machines (`RATM`) and Local Reductions (Definitions 1.1, 1.4, 3.2) -/

/-- Head movement direction on a two-way binary work tape. -/
inductive TapeDir : Type
  | left
  | stay
  | right
  deriving DecidableEq

/-- Operation on the binary address register of a random-access Turing machine. -/
inductive AddrOp : Type
  | hold
  | push (b : Bool)
  | pop
  deriving DecidableEq

/-- Output alphabet `{0, 1, ⋆}` of a local reduction (Definition 1.1). -/
inductive LocalOut : Type
  | bit (b : Bool)
  | oob
  deriving DecidableEq

/-- Value of a binary address stack (head is least significant bit, `[] ↦ 0`). -/
@[expose] def addrVal : List Bool → ℕ
  | [] => 0
  | b :: rest => 2 * addrVal rest + b.toNat

/-- Apply one `AddrOp` to a binary address stack. -/
@[expose] def applyAddrOp : AddrOp → List Bool → List Bool
  | .hold, a => a
  | .push b, a => b :: a
  | .pop, [] => []
  | .pop, _ :: rest => rest

@[simp] theorem applyAddrOp_hold (a : List Bool) : applyAddrOp .hold a = a := rfl

@[simp] theorem applyAddrOp_push (b : Bool) (a : List Bool) :
    applyAddrOp (.push b) a = b :: a := rfl

@[simp] theorem applyAddrOp_pop_nil : applyAddrOp .pop [] = [] := rfl

@[simp] theorem applyAddrOp_pop_cons (b : Bool) (rest : List Bool) :
    applyAddrOp .pop (b :: rest) = rest := rfl

theorem applyAddrOp_pop_eq_tail (a : List Bool) : applyAddrOp .pop a = a.tail := by
  cases a <;> rfl

@[simp] theorem addrVal_nil : addrVal [] = 0 := rfl

@[simp] theorem addrVal_cons (b : Bool) (rest : List Bool) :
    addrVal (b :: rest) = 2 * addrVal rest + b.toNat := rfl

theorem addrVal_applyAddrOp_hold (a : List Bool) :
    addrVal (applyAddrOp .hold a) = addrVal a := rfl

theorem addrVal_applyAddrOp_push (b : Bool) (a : List Bool) :
    addrVal (applyAddrOp (.push b) a) = 2 * addrVal a + b.toNat := rfl

@[simp] theorem addrVal_applyAddrOp_pop (a : List Bool) :
    addrVal (applyAddrOp .pop a) = addrVal a / 2 := by
  cases a with
  | nil => simp
  | cons b rest =>
    cases b
    · simp
    · simp; omega

/-- Random-access read-only input oracle associated with a binary string `x`. -/
@[expose] def listOracle (x : List Bool) : ℕ → Option Bool :=
  fun i => x[i]?

@[simp] theorem listOracle_nil (i : ℕ) : listOracle [] i = none := rfl

@[simp] theorem listOracle_cons_zero (b : Bool) (bs : List Bool) :
    listOracle (b :: bs) 0 = some b := rfl

@[simp] theorem listOracle_cons_succ (b : Bool) (bs : List Bool) (i : ℕ) :
    listOracle (b :: bs) (i + 1) = listOracle bs i := rfl

theorem listOracle_eq_getElem? (x : List Bool) (i : ℕ) : listOracle x i = x[i]? := rfl

theorem listOracle_eq_some {x : List Bool} {i : ℕ} (hi : i < x.length) :
    listOracle x i = some x[i] := List.getElem?_eq_getElem hi

theorem listOracle_eq_none {x : List Bool} {i : ℕ} (hi : x.length ≤ i) :
    listOracle x i = none := List.getElem?_eq_none hi

/-- A `k`-tape Random-Access Turing Machine (Section 2, "Machine model"):
`k` standard two-way binary work tapes plus a readable/writable binary address register
giving one-step random access to a read-only input oracle when `wantsQuery q = true`. -/
structure RATM (k : ℕ) (State : Type) where
  /-- Initial control state. -/
  start : State
  /-- Halting output predicate (`none` means non-halting). -/
  halt : State → Option LocalOut
  /-- Whether state `q` queries the random-access input at `addrVal addr`. -/
  wantsQuery : State → Bool
  /-- Transition function taking `(state, work-tape symbols, address LSB, queried input bit)`
  to `(next state, work-tape writes, work-tape moves, address operation)`. -/
  trans : State → (Fin k → Option Bool) → Option Bool → Option Bool →
    State × (Fin k → Option Bool) × (Fin k → TapeDir) × AddrOp

/-- Configuration of a `k`-tape `RATM`: control state, work-tape contents and heads,
and binary address register. -/
structure RATM.Cfg (k : ℕ) (State : Type) where
  /-- Current control state. -/
  state : State
  /-- Contents of each work tape (indexed by `ℤ`). -/
  tapes : Fin k → ℤ → Option Bool
  /-- Head position on each work tape. -/
  heads : Fin k → ℤ
  /-- Binary address register (LSB at head). -/
  addr : List Bool

/-- Initial configuration of an `RATM` with auxiliary input `aux` placed on tape `0` (if `0 < k`)
starting at cell `0`, all other cells blank, all heads at `0`, and address register `0`. -/
@[expose] def RATM.initCfg {k : ℕ} {State : Type} (M : RATM k State) (aux : List Bool) :
    RATM.Cfg k State where
  state := M.start
  tapes j z :=
    if j.val = 0 then
      if 0 ≤ z then aux[z.toNat]? else none
    else none
  heads _ := 0
  addr := []

@[simp] theorem RATM.initCfg_state {k : ℕ} {State : Type} (M : RATM k State) (aux : List Bool) :
    (M.initCfg aux).state = M.start := rfl

@[simp] theorem RATM.initCfg_heads {k : ℕ} {State : Type} (M : RATM k State)
    (aux : List Bool) (j : Fin k) : (M.initCfg aux).heads j = 0 := rfl

@[simp] theorem RATM.initCfg_addr {k : ℕ} {State : Type} (M : RATM k State) (aux : List Bool) :
    (M.initCfg aux).addr = [] := rfl

@[simp] theorem RATM.initCfg_tapes {k : ℕ} {State : Type} (M : RATM k State)
    (aux : List Bool) (j : Fin k) (z : ℤ) :
    (M.initCfg aux).tapes j z =
      if j.val = 0 then (if 0 ≤ z then aux[z.toNat]? else none) else none := rfl

/-- Move an integer tape head according to `TapeDir`. -/
@[expose] def moveHead (z : ℤ) : TapeDir → ℤ
  | .left => z - 1
  | .stay => z
  | .right => z + 1

@[simp] theorem moveHead_left (z : ℤ) : moveHead z .left = z - 1 := rfl

@[simp] theorem moveHead_stay (z : ℤ) : moveHead z .stay = z := rfl

@[simp] theorem moveHead_right (z : ℤ) : moveHead z .right = z + 1 := rfl

/-- One deterministic step of `M` with random-access oracle `inp`. Halted configurations stay
fixed. -/
@[expose] def RATM.step {k : ℕ} {State : Type} (M : RATM k State)
    (inp : ℕ → Option Bool) (cfg : RATM.Cfg k State) : RATM.Cfg k State :=
  match M.halt cfg.state with
  | some _ => cfg
  | none =>
    let syms : Fin k → Option Bool := fun j => cfg.tapes j (cfg.heads j)
    let qbit : Option Bool := if M.wantsQuery cfg.state then inp (addrVal cfg.addr) else none
    let (q', writes, moves, aop) := M.trans cfg.state syms cfg.addr.head? qbit
    { state := q'
      tapes := fun j z => if z = cfg.heads j then writes j else cfg.tapes j z
      heads := fun j => moveHead (cfg.heads j) (moves j)
      addr := applyAddrOp aop cfg.addr }

theorem RATM.step_of_not_halt {k : ℕ} {State : Type} (M : RATM k State)
    (inp : ℕ → Option Bool) {cfg : RATM.Cfg k State} (h : M.halt cfg.state = none) :
    M.step inp cfg =
      let syms : Fin k → Option Bool := fun j => cfg.tapes j (cfg.heads j)
      let qbit : Option Bool := if M.wantsQuery cfg.state then inp (addrVal cfg.addr) else none
      let (q', writes, moves, aop) := M.trans cfg.state syms cfg.addr.head? qbit
      { state := q'
        tapes := fun j z => if z = cfg.heads j then writes j else cfg.tapes j z
        heads := fun j => moveHead (cfg.heads j) (moves j)
        addr := applyAddrOp aop cfg.addr } := by
  simp [RATM.step, h]

/-- Run `M` for `t` steps starting from `cfg`. -/
@[expose] def RATM.runFrom {k : ℕ} {State : Type} (M : RATM k State)
    (inp : ℕ → Option Bool) : ℕ → RATM.Cfg k State → RATM.Cfg k State
  | 0, cfg => cfg
  | t + 1, cfg => M.runFrom inp t (M.step inp cfg)

@[simp] theorem RATM.runFrom_zero {k : ℕ} {State : Type} (M : RATM k State)
    (inp : ℕ → Option Bool) (cfg : RATM.Cfg k State) : M.runFrom inp 0 cfg = cfg := rfl

@[simp] theorem RATM.runFrom_succ {k : ℕ} {State : Type} (M : RATM k State)
    (inp : ℕ → Option Bool) (t : ℕ) (cfg : RATM.Cfg k State) :
    M.runFrom inp (t + 1) cfg = M.runFrom inp t (M.step inp cfg) := rfl

/-- Run `M` for `t` steps from the initial configuration for auxiliary input `aux`. -/
@[expose] def RATM.run {k : ℕ} {State : Type} (M : RATM k State)
    (inp : ℕ → Option Bool) (aux : List Bool) (t : ℕ) : RATM.Cfg k State :=
  M.runFrom inp t (M.initCfg aux)

theorem RATM.run_eq_runFrom {k : ℕ} {State : Type} (M : RATM k State)
    (inp : ℕ → Option Bool) (aux : List Bool) (t : ℕ) :
    M.run inp aux t = M.runFrom inp t (M.initCfg aux) := rfl

@[simp] theorem RATM.run_zero {k : ℕ} {State : Type} (M : RATM k State)
    (inp : ℕ → Option Bool) (aux : List Bool) : M.run inp aux 0 = M.initCfg aux := rfl

/-- The set of input addresses queried by `M` during `t` steps starting from `cfg`. -/
@[expose] def RATM.queriesFrom {k : ℕ} {State : Type} (M : RATM k State)
    (inp : ℕ → Option Bool) : ℕ → RATM.Cfg k State → Finset ℕ
  | 0, _ => ∅
  | t + 1, cfg =>
    match M.halt cfg.state with
    | some _ => ∅
    | none =>
      let here : Finset ℕ := if M.wantsQuery cfg.state then {addrVal cfg.addr} else ∅
      here ∪ M.queriesFrom inp t (M.step inp cfg)

/-- The set of input addresses queried by `M` in `t` steps on `(inp, aux)`. -/
@[expose] def RATM.queries {k : ℕ} {State : Type} (M : RATM k State)
    (inp : ℕ → Option Bool) (aux : List Bool) (t : ℕ) : Finset ℕ :=
  M.queriesFrom inp t (M.initCfg aux)

theorem RATM.step_of_halt {k : ℕ} {State : Type} (M : RATM k State)
    (inp : ℕ → Option Bool) {cfg : RATM.Cfg k State} {out : LocalOut}
    (h : M.halt cfg.state = some out) : M.step inp cfg = cfg := by
  simp [RATM.step, h]

theorem RATM.runFrom_of_halt {k : ℕ} {State : Type} (M : RATM k State)
    (inp : ℕ → Option Bool) {cfg : RATM.Cfg k State} {out : LocalOut}
    (h : M.halt cfg.state = some out) (t : ℕ) : M.runFrom inp t cfg = cfg := by
  induction t with
  | zero => rfl
  | succ m ih => rw [RATM.runFrom, M.step_of_halt inp h, ih]

theorem RATM.runFrom_add {k : ℕ} {State : Type} (M : RATM k State)
    (inp : ℕ → Option Bool) (t₁ t₂ : ℕ) (cfg : RATM.Cfg k State) :
    M.runFrom inp (t₁ + t₂) cfg = M.runFrom inp t₂ (M.runFrom inp t₁ cfg) := by
  induction t₁ generalizing cfg with
  | zero => simp [RATM.runFrom]
  | succ m ih => simp [Nat.succ_add, RATM.runFrom, ih]

theorem RATM.run_succ {k : ℕ} {State : Type} (M : RATM k State)
    (inp : ℕ → Option Bool) (aux : List Bool) (t : ℕ) :
    M.run inp aux (t + 1) = M.step inp (M.run inp aux t) := by
  rw [RATM.run_eq_runFrom, RATM.runFrom_add, RATM.runFrom_succ, RATM.runFrom_zero]
  rfl

theorem RATM.run_add {k : ℕ} {State : Type} (M : RATM k State)
    (inp : ℕ → Option Bool) (aux : List Bool) (t₁ t₂ : ℕ) :
    M.run inp aux (t₁ + t₂) = M.runFrom inp t₂ (M.run inp aux t₁) := by
  rw [RATM.run_eq_runFrom, RATM.run_eq_runFrom, RATM.runFrom_add]

theorem RATM.card_queriesFrom_le {k : ℕ} {State : Type} (M : RATM k State)
    (inp : ℕ → Option Bool) (t : ℕ) (cfg : RATM.Cfg k State) :
    (M.queriesFrom inp t cfg).card ≤ t := by
  induction t generalizing cfg with
  | zero => simp [RATM.queriesFrom]
  | succ m ih =>
    unfold RATM.queriesFrom
    cases M.halt cfg.state with
    | some _ => simp
    | none =>
      calc ((if M.wantsQuery cfg.state then {addrVal cfg.addr} else ∅) ∪
              M.queriesFrom inp m (M.step inp cfg)).card
          ≤ (if M.wantsQuery cfg.state then ({addrVal cfg.addr} : Finset ℕ) else ∅).card +
              (M.queriesFrom inp m (M.step inp cfg)).card := Finset.card_union_le _ _
        _ ≤ 1 + m := Nat.add_le_add (by split_ifs <;> simp) (ih _)
        _ = m + 1 := Nat.add_comm 1 m

theorem RATM.card_queries_le {k : ℕ} {State : Type} (M : RATM k State)
    (inp : ℕ → Option Bool) (aux : List Bool) (t : ℕ) :
    (M.queries inp aux t).card ≤ t :=
  M.card_queriesFrom_le inp t (M.initCfg aux)

/-- If two oracles agree on every address queried during a run of `M`, they yield the exact
same final configuration and the exact same query set. -/
theorem RATM.runFrom_congr_of_queriesFrom {k : ℕ} {State : Type} (M : RATM k State)
    {inp₁ inp₂ : ℕ → Option Bool} (t : ℕ) (cfg : RATM.Cfg k State)
    (hagree : ∀ a ∈ M.queriesFrom inp₁ t cfg, inp₁ a = inp₂ a) :
    M.runFrom inp₁ t cfg = M.runFrom inp₂ t cfg ∧
      M.queriesFrom inp₁ t cfg = M.queriesFrom inp₂ t cfg := by
  induction t generalizing cfg with
  | zero => simp [RATM.runFrom, RATM.queriesFrom]
  | succ m ih =>
    cases hh : M.halt cfg.state with
    | some out =>
      simp [RATM.runFrom, RATM.queriesFrom, hh, M.step_of_halt _ hh, M.runFrom_of_halt _ hh]
    | none =>
      have hstep : M.step inp₁ cfg = M.step inp₂ cfg := by
        unfold RATM.step
        rw [hh]
        dsimp only
        by_cases hq : M.wantsQuery cfg.state = true
        · have hmem : addrVal cfg.addr ∈ M.queriesFrom inp₁ (m + 1) cfg := by
            simp [RATM.queriesFrom, hh, hq]
          simp only [hq, ↓reduceIte, hagree _ hmem]
        · simp [hq]
      have hagree' : ∀ a ∈ M.queriesFrom inp₁ m (M.step inp₁ cfg), inp₁ a = inp₂ a := by
        intro a ha
        apply hagree
        simp [RATM.queriesFrom, hh, ha]
      obtain ⟨hrun, hqs⟩ := ih (M.step inp₁ cfg) hagree'
      constructor
      · simp only [RATM.runFrom, ← hstep, hrun]
      · simp only [RATM.queriesFrom, hh, ← hstep, hqs]

/-- Fixed-width LSB-first binary encoding of `i` in `w` bits. -/
@[expose] def fixedBits (w i : ℕ) : List Bool :=
  List.ofFn fun j : Fin w => i.testBit j.val

@[simp] theorem length_fixedBits (w i : ℕ) : (fixedBits w i).length = w := by
  simp [fixedBits]

@[simp] theorem getElem?_fixedBits (w i k : ℕ) :
    (fixedBits w i)[k]? = if k < w then some (i.testBit k) else none := by
  simp [fixedBits]

@[simp] theorem getElem_fixedBits (w i k : ℕ) (hk : k < (fixedBits w i).length) :
    (fixedBits w i)[k] = i.testBit k := by
  simp [fixedBits]

@[simp] theorem fixedBits_zero (i : ℕ) : fixedBits 0 i = [] := rfl

theorem fixedBits_eq_ofFn (w i : ℕ) :
    fixedBits w i = List.ofFn fun j : Fin w => i.testBit j.val := rfl

/-- Index bit-width `2 * c * Nat.clog 2 (n + 2)` used in Definitions 1.1 and 1.4. -/
@[expose] def indexWidth (c n : ℕ) : ℕ :=
  2 * c * Nat.clog 2 (n + 2)

theorem indexWidth_eq (c n : ℕ) : indexWidth c n = 2 * c * Nat.clog 2 (n + 2) := rfl

theorem le_two_pow_indexWidth {c n : ℕ} (hc : 1 ≤ c) :
    n ^ c + c < 2 ^ indexWidth c n := by
  have h1 : n + 2 ≤ 2 ^ Nat.clog 2 (n + 2) := Nat.le_pow_clog (by norm_num) (n + 2)
  have hpow : (n + 2) ^ (2 * c) ≤ 2 ^ indexWidth c n :=
    calc (n + 2) ^ (2 * c)
        ≤ (2 ^ Nat.clog 2 (n + 2)) ^ (2 * c) := Nat.pow_le_pow_left h1 (2 * c)
      _ = 2 ^ (Nat.clog 2 (n + 2) * (2 * c)) := (pow_mul _ _ _).symm
      _ = 2 ^ indexWidth c n := by rw [indexWidth, Nat.mul_comm]
  have h2 : n ^ c + c < (n + 2) ^ (2 * c) := by
    have ha : n ^ c ≤ (n + 2) ^ c := Nat.pow_le_pow_left (by omega) c
    have hb : 2 ≤ (n + 2) ^ c := by
      calc 2 ≤ n + 2 := by omega
        _ = (n + 2) ^ 1 := (pow_one _).symm
        _ ≤ (n + 2) ^ c := Nat.pow_le_pow_right (by omega) hc
    have hmul : (n + 2) ^ (2 * c) = (n + 2) ^ c * (n + 2) ^ c := by
      rw [two_mul, pow_add]
    have hc_le : c < (n + 2) ^ c := by
      have : c < 2 ^ c := Nat.lt_two_pow_self
      exact this.trans_le (Nat.pow_le_pow_left (by omega) c)
    rw [hmul]
    nlinarith
  exact lt_of_lt_of_le h2 hpow

/-- Extract the output bitstring of length `ℓ` produced by an `RATM` `M` running in time `T`
on oracle `inp` with auxiliary prefix `prefixAux` and index width `w`. -/
@[expose] def RATM.outputWord {k : ℕ} {State : Type} (M : RATM k State)
    (inp : ℕ → Option Bool) (prefixAux : List Bool) (w T ℓ : ℕ) : List Bool :=
  List.ofFn fun i : Fin ℓ =>
    match M.halt (M.run inp (prefixAux ++ fixedBits w i.val) T).state with
    | some (.bit b) => b
    | _ => false

@[simp] theorem RATM.length_outputWord {k : ℕ} {State : Type} (M : RATM k State)
    (inp : ℕ → Option Bool) (prefixAux : List Bool) (w T ℓ : ℕ) :
    (M.outputWord inp prefixAux w T ℓ).length = ℓ := by
  simp [RATM.outputWord]

@[simp] theorem RATM.getElem_outputWord {k : ℕ} {State : Type} (M : RATM k State)
    (inp : ℕ → Option Bool) (prefixAux : List Bool) (w T ℓ i : ℕ)
    (hi : i < (M.outputWord inp prefixAux w T ℓ).length) :
    (M.outputWord inp prefixAux w T ℓ)[i] =
      match M.halt (M.run inp (prefixAux ++ fixedBits w i) T).state with
      | some (.bit b) => b
      | _ => false := by
  simp [RATM.outputWord]

theorem RATM.outputWord_eq_ofFn {k : ℕ} {State : Type} (M : RATM k State)
    (inp : ℕ → Option Bool) (prefixAux : List Bool) (w T ℓ : ℕ) :
    M.outputWord inp prefixAux w T ℓ =
      List.ofFn fun i : Fin ℓ =>
        match M.halt (M.run inp (prefixAux ++ fixedBits w i.val) T).state with
        | some (.bit b) => b
        | _ => false := rfl

/-- Witness structure for a `TIME(t(n))` local reduction from `L` to `L'` (Definition 1.1). -/
structure TimeReduction (t : ℕ → ℕ) (L L' : Language Bool) where
  /-- Number of work tapes. -/
  tapes : ℕ
  /-- Finite state type of the `RATM`. -/
  State : Type
  /-- Finiteness of states. -/
  [finState : Fintype State]
  /-- Decidable equality on states. -/
  [decState : DecidableEq State]
  /-- The underlying random-access Turing machine. -/
  machine : RATM tapes State
  /-- Polynomial output-length exponent `c ≥ 1`. -/
  polyExp : ℕ
  /-- Lower bound `1 ≤ c`. -/
  polyExp_pos : 1 ≤ polyExp
  /-- Constant factor in `O(t(|x|))` running time. -/
  timeConst : ℕ
  /-- Output length `ℓ_x` on input `x`. -/
  outLen : List Bool → ℕ
  /-- Polynomial bound `ℓ_x ≤ |x| ^ c + c`. -/
  outLen_le : ∀ x : List Bool, outLen x ≤ x.length ^ polyExp + polyExp
  /-- For every valid index `i < 2 ^ indexWidth c |x|`, the machine halts within
  `timeConst * t |x| + timeConst` steps, outputting a bit for `i < ℓ_x` and `⋆` for `i ≥ ℓ_x`. -/
  halts_spec : ∀ (x : List Bool) (i : ℕ), i < 2 ^ indexWidth polyExp x.length →
    let T := timeConst * t x.length + timeConst
    let st := (machine.run (listOracle x) (fixedBits (indexWidth polyExp x.length) i) T).state
    if i < outLen x then ∃ b, machine.halt st = some (.bit b)
    else machine.halt st = some .oob
  /-- Reduction correctness: `x ∈ L ↔ R(x) ∈ L'`. -/
  mem_iff : ∀ x : List Bool,
    x ∈ L ↔ machine.outputWord (listOracle x) [] (indexWidth polyExp x.length)
      (timeConst * t x.length + timeConst) (outLen x) ∈ L'

/-- Existence of a `TIME(t(n))` local reduction from `L` to `L'` (Definition 1.1). -/
@[expose] def IsTimeReduction (t : ℕ → ℕ) (L L' : Language Bool) : Prop :=
  Nonempty (TimeReduction t L L')

/-- A `TIME(t(n))` reduction `R` from `L` to `MCSPUnary` is *natural* (Definition 3.2) if the
output length (and hence both the truth-table length and size parameter `k`) depends only on
the input length `|x|`. -/
@[expose] def TimeReduction.IsNatural {t : ℕ → ℕ} {L : Language Bool}
    (R : TimeReduction t L MCSPUnary) : Prop :=
  ∃ lenFn : ℕ → ℕ, ∀ x : List Bool, R.outLen x = lenFn x.length

/-- The fixed size parameter `k(n)` of a natural reduction to `MCSPUnary`. -/
@[expose] def unaryThreshold (ℓ : ℕ) : ℕ :=
  ℓ - prefixPow2 ℓ

theorem unaryThreshold_eq (ℓ : ℕ) : unaryThreshold ℓ = ℓ - prefixPow2 ℓ := rfl

/-- Witness structure for a `TIME(t(n))` randomized local reduction from `L` to `L'`
(Definition 1.4). -/
structure RandTimeReduction (t : ℕ → ℕ) (L L' : Language Bool) where
  /-- Number of work tapes. -/
  tapes : ℕ
  /-- Finite state type of the `RATM`. -/
  State : Type
  /-- Finiteness of states. -/
  [finState : Fintype State]
  /-- Decidable equality on states. -/
  [decState : DecidableEq State]
  /-- The underlying random-access Turing machine. -/
  machine : RATM tapes State
  /-- Polynomial output-length exponent `c ≥ 1`. -/
  polyExp : ℕ
  /-- Lower bound `1 ≤ c`. -/
  polyExp_pos : 1 ≤ polyExp
  /-- Constant factor in `O(t(|x|))` time and randomness bounds. -/
  timeConst : ℕ
  /-- Error probability `p < 1 / 2`. -/
  errProb : ℝ
  /-- Nonnegativity of `errProb`. -/
  errProb_nonneg : 0 ≤ errProb
  /-- Error bound `errProb < 1 / 2`. -/
  errProb_lt : errProb < 1 / 2
  /-- Number of random bits used on inputs of length `n`. -/
  randBits : ℕ → ℕ
  /-- Bound `|r| ≤ O(t(n))`. -/
  randBits_le : ∀ n, randBits n ≤ timeConst * t n + timeConst
  /-- Output length `ℓ_x` on input `x` (independent of `r`, per Definition 1.4). -/
  outLen : List Bool → ℕ
  /-- Polynomial bound `ℓ_x ≤ |x| ^ c + c`. -/
  outLen_le : ∀ x : List Bool, outLen x ≤ x.length ^ polyExp + polyExp
  /-- Halting specification for all `(x, r, i)`. -/
  halts_spec : ∀ (x : List Bool) (r : BitString (randBits x.length)) (i : ℕ),
    i < 2 ^ indexWidth polyExp x.length →
    let T := timeConst * t x.length + timeConst
    let aux := List.ofFn r ++ fixedBits (indexWidth polyExp x.length) i
    let st := (machine.run (listOracle x) aux T).state
    if i < outLen x then ∃ b, machine.halt st = some (.bit b)
    else machine.halt st = some .oob
  /-- Completeness: `x ∈ L → Pr_r[R(x, r) ∈ L'] ≥ 1 - p`. -/
  complete : ∀ x : List Bool, x ∈ L →
    (1 - errProb) * (2 : ℝ) ^ randBits x.length ≤
      ({r : BitString (randBits x.length) |
        machine.outputWord (listOracle x) (List.ofFn r)
          (indexWidth polyExp x.length)
          (timeConst * t x.length + timeConst) (outLen x) ∈ L'}.ncard : ℝ)
  /-- Soundness: `x ∉ L → Pr_r[R(x, r) ∈ L'] ≤ p`. -/
  sound : ∀ x : List Bool, x ∉ L →
    ({r : BitString (randBits x.length) |
      machine.outputWord (listOracle x) (List.ofFn r)
        (indexWidth polyExp x.length)
        (timeConst * t x.length + timeConst) (outLen x) ∈ L'}.ncard : ℝ) ≤
      errProb * (2 : ℝ) ^ randBits x.length

/-- Existence of a `TIME(t(n))` randomized local reduction from `L` to `L'` (Definition 1.4). -/
@[expose] def IsRandTimeReduction (t : ℕ → ℕ) (L L' : Language Bool) : Prop :=
  Nonempty (RandTimeReduction t L L')

/-- A randomized reduction to `MCSPUnary` is *natural* (Claim 3.5 / Section 3.2) if there is
a fixed length/parameter schedule `lenFn : ℕ → ℕ` and error `p' < 1 / 2` such that for every
input `x`, with probability at least `1 - p'` over `r`, the output length is `lenFn |x|` and
the produced MCSP instance matches `x ∈ L`. -/
structure NaturalRandReduction (t : ℕ → ℕ) (L : Language Bool) where
  /-- Number of work tapes. -/
  tapes : ℕ
  /-- Finite state type. -/
  State : Type
  /-- Finiteness of states. -/
  [finState : Fintype State]
  /-- Decidable equality on states. -/
  [decState : DecidableEq State]
  /-- The underlying `RATM`. -/
  machine : RATM tapes State
  /-- Polynomial output-length exponent `c ≥ 1`. -/
  polyExp : ℕ
  /-- Lower bound `1 ≤ c`. -/
  polyExp_pos : 1 ≤ polyExp
  /-- Constant factor in running time and randomness bounds. -/
  timeConst : ℕ
  /-- Error probability `p' < 1 / 2`. -/
  errProb : ℝ
  /-- Nonnegativity of `errProb`. -/
  errProb_nonneg : 0 ≤ errProb
  /-- Error bound `errProb < 1 / 2`. -/
  errProb_lt : errProb < 1 / 2
  /-- Number of random bits on inputs of length `n`. -/
  randBits : ℕ → ℕ
  /-- Bound `|r| ≤ O(t(n))`. -/
  randBits_le : ∀ n, randBits n ≤ timeConst * t n + timeConst
  /-- Fixed output length depending only on input length `n`. -/
  fixedLen : ℕ → ℕ
  /-- Polynomial bound on `fixedLen`. -/
  fixedLen_le : ∀ n, fixedLen n ≤ n ^ polyExp + polyExp
  /-- Halting within `O(t(n))` steps on valid indices. -/
  halts_spec : ∀ (x : List Bool) (r : BitString (randBits x.length)) (i : ℕ),
    i < 2 ^ indexWidth polyExp x.length →
    let T := timeConst * t x.length + timeConst
    let aux := List.ofFn r ++ fixedBits (indexWidth polyExp x.length) i
    (machine.halt (machine.run (listOracle x) aux T).state).isSome = true
  /-- Completeness using the fixed natural length `fixedLen |x|`. -/
  complete : ∀ x : List Bool, x ∈ L →
    (1 - errProb) * (2 : ℝ) ^ randBits x.length ≤
      ({r : BitString (randBits x.length) |
        machine.outputWord (listOracle x) (List.ofFn r)
          (indexWidth polyExp x.length) (timeConst * t x.length + timeConst)
          (fixedLen x.length) ∈ MCSPUnary}.ncard : ℝ)
  /-- Soundness using the fixed natural length `fixedLen |x|`. -/
  sound : ∀ x : List Bool, x ∉ L →
    ({r : BitString (randBits x.length) |
      machine.outputWord (listOracle x) (List.ofFn r)
        (indexWidth polyExp x.length) (timeConst * t x.length + timeConst)
        (fixedLen x.length) ∈ MCSPUnary}.ncard : ℝ) ≤
      errProb * (2 : ℝ) ^ randBits x.length

/-! ### Infinitely-often circuit size and uniform `AC0` / `NC0` reductions (Section 4.2) -/

/-- Infinitely-often circuit size class `i.o.-SIZE(s)`: languages whose `n`-th slice has
De Morgan circuit complexity at most `s n` for infinitely many input lengths `n`. -/
@[expose] def IOSize (s : ℕ → ℕ) : Set (Language Bool) :=
  {L : Language Bool | ∃ᶠ n in atTop, complexity interpretation (single (L.slice n)) ≤ s n}

/-- A language is outside `i.o.-SIZE(s)` iff its slices eventually require more than `s n`
gates. -/
theorem notMem_IOSize_iff {s : ℕ → ℕ} {L : Language Bool} :
    L ∉ IOSize s ↔ ∀ᶠ n in atTop, s n < complexity interpretation (single (L.slice n)) := by
  simp [IOSize, Filter.not_frequently]

/-- Encoded description of an unbounded fan-in multi-output Boolean circuit:
`(inputCount, outputCount, gateList, outputWires)` where each gate in `gateList` is an
`Unbounded.Op` paired with its list of input wire indices. -/
abbrev EncodedAC0Circuit : Type :=
  (ℕ × ℕ) × (List (Unbounded.Op × List ℕ) × List ℕ)

/-- Canonical bitstring encoding of `EncodedAC0Circuit`. -/
abbrev encAC0Circuit : EncodedAC0Circuit ↪ List Bool :=
  encPair (encPair encNat encNat)
    (encPair (encList (encPair Unbounded.encOp (encList encNat))) (encList encNat))

/-- Extract the `EncodedAC0Circuit` code of an unbounded-fan-in `Circuit`. -/
@[expose] def encodeUnboundedCircuit {n m : ℕ} (C : Circuit Unbounded.signature n m) :
    EncodedAC0Circuit :=
  ((n, m), C.code)

theorem encodeUnboundedCircuit_eq {n m : ℕ} (C : Circuit Unbounded.signature n m) :
    encodeUnboundedCircuit C = ((n, m), C.code) := rfl

/-- A `P`-uniform `AC0` many-one reduction from `(encA, A)` to `(encB, B)`: a constant-depth,
polynomial-size family of unbounded fan-in circuits `C_n` generated in deterministic polynomial
time from `1^n` that maps `encA a` to a string belonging to `encB '' B` iff `a ∈ A`. -/
@[expose] def PUniformAC0Reducible {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (A : Set α) (B : Set β) : Prop :=
  ∃ (d : ℕ) (outLen : ℕ → ℕ) (C : ∀ n, Circuit Unbounded.signature n (outLen n))
    (p : Polynomial ℕ),
    ComputableInPolyTime (fun n => encodeUnboundedCircuit (C n)) encUnary encAC0Circuit ∧
    (∀ n, (C n).depth ≤ d ∧ (C n).size ≤ p.eval n ∧ outLen n ≤ p.eval n) ∧
    (∀ a : α, a ∈ A ↔
      List.ofFn ((C (encA a).length).eval Unbounded.interpretation
        (BitString.ofList (encA a).length (encA a))) ∈ encB '' B)

/-- A `P`-uniform `NC0` many-one reduction: a `P`-uniform `AC0` reduction whose circuits have
fan-in at most `2` (so each output bit depends on at most `2 ^ d = O(1)` input bits). -/
@[expose] def PUniformNC0Reducible {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (A : Set α) (B : Set β) : Prop :=
  ∃ (d : ℕ) (outLen : ℕ → ℕ) (C : ∀ n, Circuit Unbounded.signature n (outLen n))
    (p : Polynomial ℕ),
    ComputableInPolyTime (fun n => encodeUnboundedCircuit (C n)) encUnary encAC0Circuit ∧
    (∀ n, (C n).depth ≤ d ∧ (C n).FanInAtMost 2 ∧ (C n).size ≤ p.eval n ∧
      outLen n ≤ p.eval n) ∧
    (∀ a : α, a ∈ A ↔
      List.ofFn ((C (encA a).length).eval Unbounded.interpretation
        (BitString.ofList (encA a).length (encA a))) ∈ encB '' B)

/-- Gate kind in a layered direct-connection `AC0` circuit: constant, input wire, negation,
unbounded AND, or unbounded OR. -/
inductive LayerGateKind : Type
  | const (b : Bool)
  | input
  | not
  | and
  | or
  deriving DecidableEq

/-- Canonical bitstring encoding of `LayerGateKind`. -/
@[expose] def encLayerGateKind : LayerGateKind ↪ List Bool where
  toFun
    | .const false => [false, false, false]
    | .const true  => [false, false, true]
    | .input       => [false, true, false]
    | .not         => [false, true, true]
    | .and         => [true, false, false]
    | .or          => [true, false, true]
  inj' a b h := by
    cases a with
    | const b₁ =>
      cases b₁ <;> cases b with
      | const b₂ => cases b₂ <;> simp_all
      | _ => simp_all
    | _ =>
      cases b with
      | const b₂ => cases b₂ <;> simp_all
      | _ => simp_all

/-- Semantics of a layered direct-connection circuit of depth `d` with width `W` per layer
(layer `0` is inputs/constants; layer `ℓ + 1` reads wires from layer `ℓ`). -/
@[expose] def evalLayeredDC (kind : ℕ → ℕ → LayerGateKind) (wire : ℕ → ℕ → ℕ → Bool)
    (W : ℕ) (x : List Bool) : ℕ → ℕ → Bool
  | 0, g =>
    match kind 0 g with
    | .const b => b
    | .input => x.getD g false
    | _ => false
  | ℓ + 1, g =>
    match kind (ℓ + 1) g with
    | .const b => b
    | .input => x.getD g false
    | .not => !(List.range W).any fun h => wire (ℓ + 1) g h && evalLayeredDC kind wire W x ℓ h
    | .and => (List.range W).all fun h => !wire (ℓ + 1) g h || evalLayeredDC kind wire W x ℓ h
    | .or => (List.range W).any fun h => wire (ℓ + 1) g h && evalLayeredDC kind wire W x ℓ h

theorem evalLayeredDC_zero (kind : ℕ → ℕ → LayerGateKind) (wire : ℕ → ℕ → ℕ → Bool)
    (W : ℕ) (x : List Bool) (g : ℕ) :
    evalLayeredDC kind wire W x 0 g =
      match kind 0 g with
      | .const b => b
      | .input => x.getD g false
      | _ => false := rfl

theorem evalLayeredDC_succ (kind : ℕ → ℕ → LayerGateKind) (wire : ℕ → ℕ → ℕ → Bool)
    (W : ℕ) (x : List Bool) (ℓ g : ℕ) :
    evalLayeredDC kind wire W x (ℓ + 1) g =
      match kind (ℓ + 1) g with
      | .const b => b
      | .input => x.getD g false
      | .not => !(List.range W).any fun h => wire (ℓ + 1) g h && evalLayeredDC kind wire W x ℓ h
      | .and => (List.range W).all fun h => !wire (ℓ + 1) g h || evalLayeredDC kind wire W x ℓ h
      | .or =>
        (List.range W).any fun h => wire (ℓ + 1) g h && evalLayeredDC kind wire W x ℓ h := rfl

/-- A `DLOGTIME`-uniform (logtime-uniform) `AC0` many-one reduction from `(encA, A)` to
`(encB, B)`: a constant-depth `d`, polynomial-width `W(n)` layered unbounded fan-in circuit
family whose output length, width, gate-kind, and direct-connection wire predicates are
computable in time linear in the binary input length (i.e., `O(log n)` time). -/
@[expose] def LogTimeUniformAC0Reducible {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (A : Set α) (B : Set β) : Prop :=
  ∃ (d c : ℕ) (width outLen : ℕ → ℕ)
    (kind : ℕ → ℕ → ℕ → LayerGateKind) (wire : ℕ → ℕ → ℕ → ℕ → Bool),
    (∀ n, width n ≤ (n + 2) ^ c ∧ outLen n ≤ width n) ∧
    ComputableInPolyTime width encNat encNat ∧
    ComputableInPolyTime outLen encNat encNat ∧
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => kind p.1.1 p.1.2 p.2)
      (encPair (encPair encNat encNat) encNat) encLayerGateKind ∧
    ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => wire p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encNat encNat) encNat) encNat) encBool ∧
    (∀ a : α, a ∈ A ↔
      List.ofFn (fun i : Fin (outLen (encA a).length) =>
        evalLayeredDC (kind (encA a).length) (wire (encA a).length) (width (encA a).length)
          (encA a) d i.val) ∈ encB '' B)

/-- `C`-hardness under `P`-uniform `AC0` reductions. -/
@[expose] def PUniformAC0Hard (C : ∀ {α : Type}, (α ↪ List Bool) → Set (Set α))
    {β : Type} (encB : β ↪ List Bool) (B : Set β) : Prop :=
  ∀ {α : Type} (encA : α ↪ List Bool) (A : Set α), A ∈ C encA →
    PUniformAC0Reducible encA encB A B

/-- `C`-hardness under `P`-uniform `NC0` reductions. -/
@[expose] def PUniformNC0Hard (C : ∀ {α : Type}, (α ↪ List Bool) → Set (Set α))
    {β : Type} (encB : β ↪ List Bool) (B : Set β) : Prop :=
  ∀ {α : Type} (encA : α ↪ List Bool) (A : Set α), A ∈ C encA →
    PUniformNC0Reducible encA encB A B

/-- `C`-hardness under logtime-uniform `AC0` reductions. -/
@[expose] def LogTimeUniformAC0Hard (C : ∀ {α : Type}, (α ↪ List Bool) → Set (Set α))
    {β : Type} (encB : β ↪ List Bool) (B : Set β) : Prop :=
  ∀ {α : Type} (encA : α ↪ List Bool) (A : Set α), A ∈ C encA →
    LogTimeUniformAC0Reducible encA encB A B

/-! ### Nondeterministic circuit complexity, `NMCSP`, and `MAEXP` (Section 4.3) -/

/-- A Boolean function `f` on `n` inputs has a nondeterministic De Morgan circuit of size at
most `s` if there exist `m ≤ s` and a circuit `C` of size at most `s` on `n + m` inputs such
that `f(x) = 1 ↔ ∃ y ∈ {0, 1}^m, C(x, y) = 1` (Section 4.3). -/
@[expose] def HasNondetCircuitSize {n : ℕ} (f : BooleanFunction n) (s : ℕ) : Prop :=
  ∃ (m : ℕ) (C : Circuit signature (n + m) 1),
    m ≤ s ∧ C.size ≤ s ∧
    ∀ x : BitString n, f x = true ↔
      ∃ y : BitString m, C.eval interpretation (Fin.append x y) 0 = true

/-- Every deterministic circuit of size `≤ s` is a nondeterministic circuit of size `≤ s`
(with `0` auxiliary inputs). -/
theorem hasNondetCircuitSize_of_complexity_le {n s : ℕ} {f : BooleanFunction n}
    (hf : complexity interpretation (single f) ≤ s) : HasNondetCircuitSize f s := by
  obtain ⟨C, hC, hsize⟩ := complexity_le_iff.1 hf
  refine ⟨0, C, Nat.zero_le s, hsize, fun x => ?_⟩
  constructor
  · intro hx
    refine ⟨Fin.elim0, ?_⟩
    have hcomp := Circuit.computes_single_iff.1 hC x
    have happ : Fin.append x Fin.elim0 = x := by
      funext i; simp [Fin.append, Fin.addCases]; rfl
    rw [happ, hcomp, hx]
  · rintro ⟨y, hy⟩
    have hcomp := Circuit.computes_single_iff.1 hC x
    have happ : Fin.append x y = x := by
      funext i; simp [Fin.append, Fin.addCases]; rfl
    rw [happ, hcomp] at hy
    exact hy

/-- Every Boolean function on `n` inputs has a nondeterministic circuit of finite size. -/
theorem exists_hasNondetCircuitSize {n : ℕ} (f : BooleanFunction n) :
    ∃ s, HasNondetCircuitSize f s :=
  ⟨complexity interpretation (single f), hasNondetCircuitSize_of_complexity_le le_rfl⟩

/-- The nondeterministic circuit complexity of a Boolean function `f` (Section 4.3). -/
@[expose] noncomputable def nondetComplexity {n : ℕ} (f : BooleanFunction n) : ℕ := by
  classical
  exact Nat.find (exists_hasNondetCircuitSize f)

theorem nondetComplexity_le_iff {n s : ℕ} {f : BooleanFunction n} :
    nondetComplexity f ≤ s ↔ HasNondetCircuitSize f s := by
  classical
  constructor
  · intro h
    obtain ⟨m, C, hm, hC, heval⟩ := Nat.find_spec (exists_hasNondetCircuitSize f)
    exact ⟨m, C, hm.trans h, hC.trans h, heval⟩
  · intro h
    exact Nat.find_min' (exists_hasNondetCircuitSize f) h

theorem nondetComplexity_le_complexity {n : ℕ} (f : BooleanFunction n) :
    nondetComplexity f ≤ complexity interpretation (single f) :=
  nondetComplexity_le_iff.2 (hasNondetCircuitSize_of_complexity_le le_rfl)

/-- **The Nondeterministic Minimum Circuit Size Problem (`NMCSP`)** (Section 4.3):
instances `⟨n, T, s⟩` whose function has nondeterministic De Morgan circuit complexity at
most `s`. -/
@[expose] def NMCSP : Set MCSP.Instance :=
  {x | nondetComplexity x.function ≤ x.threshold}

theorem mem_NMCSP_iff {x : MCSP.Instance} :
    x ∈ NMCSP ↔ HasNondetCircuitSize x.function x.threshold :=
  nondetComplexity_le_iff

/-- Depth-two unbounded fan-in nondeterministic circuit complexity predicate (Section 4.3). -/
@[expose] def HasNondetDepthTwoSize {n : ℕ} (f : BooleanFunction n) (s : ℕ) : Prop :=
  ∃ (m : ℕ) (C : Circuit Unbounded.signature (n + m) 1),
    m ≤ s ∧ C.depthWith Unbounded.andOrCost ≤ 2 ∧ C.size ≤ s ∧
    ∀ x : BitString n, f x = true ↔
      ∃ y : BitString m, C.eval Unbounded.interpretation (Fin.append x y) 0 = true

/-- Depth-two unbounded fan-in variant of `NMCSP` (Section 4.3). -/
@[expose] def NMCSPDepthTwo : Set MCSP.Instance :=
  {x | HasNondetDepthTwoSize x.function x.threshold}

/-- `MA`-time verifier running in time `t(n)` (Section 4.3, `MATIME(t(n))`). -/
@[expose] def IsMATimeVerifier {α : Type} (enc : α ↪ List Bool) (q p : ℕ → ℕ)
    (V : α × List Bool → Bool) (A : Set α) : Prop :=
  ∀ a : α,
    let n := (enc a).length
    (a ∈ A → ∃ w : List Bool, w.length = q n ∧
      2 * 2 ^ p n ≤ 3 * (Finset.univ.filter fun r : BitString (p n) =>
        V (a, w ++ List.ofFn r) = true).card) ∧
    (a ∉ A → ∀ w : List Bool, w.length = q n →
      3 * (Finset.univ.filter fun r : BitString (p n) =>
        V (a, w ++ List.ofFn r) = true).card ≤ 2 ^ p n)

/-- The Merlin–Arthur time complexity class `MATIME(t(n))` (Section 4.3). -/
@[expose] def MATIME {α : Type} (enc : α ↪ List Bool) (t : ℕ → ℕ) : Set (Set α) :=
  {A : Set α | ∃ (q p : ℕ → ℕ) (V : α × List Bool → Bool) (C : ℕ),
    (∀ n, q n ≤ C * t n + C) ∧ (∀ n, p n ≤ C * t n + C) ∧
    ComputableInO V (encPair enc encBits) encBool
      (fun x => C * t (enc x.1).length + C * x.2.length + C)
      (fun x => C * t (enc x.1).length + C * x.2.length + C) ∧
    IsMATimeVerifier enc q p V A}

/-- Exponential-time Merlin–Arthur games `MAEXP = ⋃ k, MATIME(2 ^ n ^ k)` (Section 4.3). -/
@[expose] def MAEXP {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ k : ℕ, MATIME enc fun n => 2 ^ n ^ k

theorem mem_MAEXP_iff {α : Type} {enc : α ↪ List Bool} {A : Set α} :
    A ∈ MAEXP enc ↔ ∃ k, A ∈ MATIME enc fun n => 2 ^ n ^ k :=
  Set.mem_iUnion

end Papers.toc_v013a004
