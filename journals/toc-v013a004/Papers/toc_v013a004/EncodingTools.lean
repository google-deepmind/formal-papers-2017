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
public import Papers.toc_v013a004.RATMTools
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared RATM & Bit-Encoding Tools for MCSP Encoding Equivalence (Proposition 2.2 / A.1)

This module provides the `Reaches` operational reachability combinator, binary/MSB bit-vector
arithmetic lemmas, and shared 4-tape `RATM` subroutines (`classifyIndexSub`, `queryLowPrefixSub`,
`checkLtTwoSub`) used by both directions of Proposition 2.2 / A.1.
-/

public section

namespace Papers.toc_v013a004

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM

/-! ### Tape and configuration equality helpers -/

/-- Overwriting a tape cell at each head with its existing value leaves all tapes unchanged. -/
theorem tape_write_self {k : ℕ} (tapes : Fin k → ℤ → Option Bool) (heads : Fin k → ℤ) :
    (fun i z => if z = heads i then tapes i (heads i) else tapes i z) = tapes := by
  funext i z
  split_ifs with hz
  · rw [hz]
  · rfl

/-- Componentwise equality of `RATM.Cfg` values. -/
theorem cfg_mk_eq {k : ℕ} {S : Type} {s₁ s₂ : S}
    {t₁ t₂ : Fin k → ℤ → Option Bool} {h₁ h₂ : Fin k → ℤ} {a₁ a₂ : List Bool}
    (hs : s₁ = s₂) (ht : t₁ = t₂) (hh : h₁ = h₂) (ha : a₁ = a₂) :
    (⟨s₁, t₁, h₁, a₁⟩ : RATM.Cfg k S) = ⟨s₂, t₂, h₂, a₂⟩ := by
  subst hs; subst ht; subst hh; subst ha; rfl

/-! ### Reachability combinator for direct multi-phase `RATMSub` proofs -/

/-- Configuration `c₂` is reachable from `c₁` in at most `T` steps of subroutine `M`. -/
@[expose] def Reaches {k : ℕ} {S R : Type} (M : RATMSub k S R) (inp : ℕ → Option Bool)
    (c₁ c₂ : RATM.Cfg k S) (T : ℕ) : Prop :=
  ∃ t ≤ T, M.runFrom inp t c₁ = c₂

/-- Reflexivity of `Reaches`. -/
theorem Reaches.refl {k : ℕ} {S R : Type} (M : RATMSub k S R) (inp : ℕ → Option Bool)
    (c : RATM.Cfg k S) : Reaches M inp c c 0 :=
  ⟨0, le_rfl, rfl⟩

/-- Single step of `Reaches`. -/
theorem Reaches.step {k : ℕ} {S R : Type} (M : RATMSub k S R) (inp : ℕ → Option Bool)
    (c : RATM.Cfg k S) : Reaches M inp c (M.step inp c) 1 :=
  ⟨1, le_rfl, rfl⟩

/-- Transitivity of `Reaches`. -/
theorem Reaches.trans {k : ℕ} {S R : Type} {M : RATMSub k S R} {inp : ℕ → Option Bool}
    {c₁ c₂ c₃ : RATM.Cfg k S} {T₁ T₂ : ℕ}
    (h₁ : Reaches M inp c₁ c₂ T₁) (h₂ : Reaches M inp c₂ c₃ T₂) :
    Reaches M inp c₁ c₃ (T₁ + T₂) := by
  obtain ⟨t₁, ht₁, hr₁⟩ := h₁
  obtain ⟨t₂, ht₂, hr₂⟩ := h₂
  refine ⟨t₁ + t₂, Nat.add_le_add ht₁ ht₂, ?_⟩
  rw [M.runFrom_add, hr₁, hr₂]

/-- Monotonicity of `Reaches` in the step bound. -/
theorem Reaches.mono {k : ℕ} {S R : Type} {M : RATMSub k S R} {inp : ℕ → Option Bool}
    {c₁ c₂ : RATM.Cfg k S} {T₁ T₂ : ℕ} (h : Reaches M inp c₁ c₂ T₁) (hle : T₁ ≤ T₂) :
    Reaches M inp c₁ c₂ T₂ := by
  obtain ⟨t, ht, hr⟩ := h
  exact ⟨t, ht.trans hle, hr⟩

/-- Convert reachability to a halted state into `RATMSub.Computes`. -/
theorem Reaches.toComputes {k : ℕ} {S R : Type} {M : RATMSub k S R}
    {inp : ℕ → Option Bool} {tapes tapes' : Fin k → ℤ → Option Bool} {heads heads' : Fin k → ℤ}
    {addr addr' : List Bool} {T : ℕ} {q' : S} {r : R}
    (h : Reaches M inp ⟨M.start, tapes, heads, addr⟩ ⟨q', tapes', heads', addr'⟩ T)
    (hd : M.done q' = some r) :
    M.Computes inp tapes heads addr T r tapes' heads' addr' := by
  obtain ⟨t, ht, hr⟩ := h
  have hadd : T = t + (T - t) := (Nat.add_sub_cancel' ht).symm
  have hrun : M.runFrom inp T ⟨M.start, tapes, heads, addr⟩ = ⟨q', tapes', heads', addr'⟩ := by
    rw [hadd, M.runFrom_add, hr, M.runFrom_of_done inp hd]
  exact ⟨by rw [hrun]; exact hd, by rw [hrun], by rw [hrun], by rw [hrun]⟩

/-- Extract the halted `RATM` output from a subroutine `Computes` certificate. -/
theorem toRATM_halt_of_computes {k : ℕ} {S : Type} (M : RATMSub k S LocalOut)
    (inp : ℕ → Option Bool) (aux : List Bool) {T T' : ℕ} (hT : T ≤ T') {r : LocalOut}
    {tapes' : Fin k → ℤ → Option Bool} {heads' : Fin k → ℤ} {addr' : List Bool}
    (h : M.Computes inp (M.toRATM.initCfg aux).tapes (M.toRATM.initCfg aux).heads
      (M.toRATM.initCfg aux).addr T r tapes' heads' addr') :
    M.toRATM.halt (M.toRATM.run inp aux T').state = some r := by
  have h' := (h.mono hT).1
  have htr := M.toRATM_runFrom inp T' (M.toRATM.initCfg aux)
  change M.done (M.toRATM.runFrom inp T' (M.toRATM.initCfg aux)).state = some r
  rw [htr]
  exact h'

/-! ### Encoding & bit-level arithmetic lemmas -/

/-- `[false, false]` is a trivial YES-instance of `MCSPUnary`. -/
theorem false_false_mem_MCSPUnary : [false, false] ∈ MCSPUnary := by
  refine ⟨by decide, ?_⟩
  have hp : prefixPow2 [false, false].length = 1 := by decide
  rw [hp]
  change stringCC [false] ≤ 2 - 1
  simp only [stringCC_eq_complexity]
  refine complexity_le_iff.2 ⟨Circuit.oneGate (.const false) Fin.elim0,
    Circuit.computes_single_iff.2 fun x => by
      simp only [padFunction_eval, Circuit.eval_oneGate, interpretation]
      cases (BitString.equivFin (Nat.clog 2 [false].length) x).val <;> rfl,
    by simp [Circuit.size_oneGate]⟩

/-- The empty string is not in `MCSPUnary`. -/
theorem nil_notMem_MCSPUnary : ([] : List Bool) ∉ MCSPUnary := by
  rintro ⟨h, _⟩; simp at h

/-- The empty string is not in `MCSPBinary`. -/
theorem nil_notMem_MCSPBinary : ([] : List Bool) ∉ MCSPBinary := by
  rintro ⟨h, _⟩; simp at h

/-- For all `ℓ`, `ℓ + 1 ≤ 2 ^ ℓ`. -/
theorem add_one_le_two_pow (ℓ : ℕ) : ℓ + 1 ≤ 2 ^ ℓ := by
  induction ℓ with
  | zero => simp
  | succ m ih =>
    rw [pow_succ']
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    omega

/-- Upper bound on the MSB binary length of `k ≤ 2 ^ ℓ`. -/
theorem length_toMsbBits_le {k ℓ : ℕ} (hk : k ≤ 2 ^ ℓ) :
    (toMsbBits k).length ≤ ℓ + 1 := by
  simp only [toMsbBits_eq_reverse_bits, List.length_reverse, Nat.size_eq_bits_len]
  refine Nat.size_le.mpr ?_
  rw [pow_succ']
  have : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
  omega

/-- Every positive integer has at least one MSB binary digit. -/
theorem length_toMsbBits_pos {k : ℕ} (hk : 0 < k) : 1 ≤ (toMsbBits k).length := by
  have h := head?_toMsbBits_of_pos hk
  cases hbits : toMsbBits k with
  | nil => simp [hbits] at h
  | cons _ _ => simp

/-- Appending a non-empty suffix of length `≤ 2 ^ ℓ` to a `2 ^ ℓ`-bit prefix preserves
`prefixPow2 = 2 ^ ℓ`. -/
theorem prefixPow2_append_kBits {T kBits : List Bool} {ℓ : ℕ}
    (hT : T.length = 2 ^ ℓ) (hk1 : 1 ≤ kBits.length) (hk2 : kBits.length ≤ 2 ^ ℓ) :
    prefixPow2 (T ++ kBits).length = 2 ^ ℓ := by
  simp only [prefixPow2_eq]
  have hlen : (T ++ kBits).length = 2 ^ ℓ + kBits.length := by rw [List.length_append, hT]
  rw [hlen]
  have hlog : Nat.log 2 (2 ^ ℓ + kBits.length - 1) = ℓ := by
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · omega
    · rw [pow_succ']; omega
  rw [hlog]

/-- `msbNat bs < 2 ^ bs.length`. -/
theorem msbNat_lt_two_pow (bs : List Bool) : msbNat bs < 2 ^ bs.length := by
  induction bs using List.reverseRecOn with
  | nil => simp [msbNat_nil]
  | append_singleton l b ih =>
    rw [msbNat_append, List.length_append, List.length_singleton, pow_add, pow_one]
    have hb : msbNat [b] ≤ 1 := by cases b <;> decide
    omega

/-- If the most significant bit of `bs` is `true`, then `2 ^ (bs.length - 1) ≤ msbNat bs`. -/
theorem two_pow_le_msbNat_of_head?_true {bs : List Bool}
    (hhead : bs.head? = some true) : 2 ^ (bs.length - 1) ≤ msbNat bs := by
  cases bs with
  | nil => simp at hhead
  | cons b tl =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    have hcons : true :: tl = [true] ++ tl := rfl
    rw [hcons, msbNat_append, List.length_append, List.length_singleton]
    have h1 : msbNat [true] = 1 := rfl
    rw [h1, Nat.one_mul, Nat.add_sub_cancel_left]
    exact Nat.le_add_right _ _

/-- `addrVal (fixedBits ℓ i) = i % 2 ^ ℓ`. -/
theorem addrVal_fixedBits (ℓ i : ℕ) : addrVal (fixedBits ℓ i) = i % 2 ^ ℓ := by
  induction ℓ generalizing i with
  | zero => simp [Nat.mod_one]
  | succ m ih =>
    have hcons : fixedBits (m + 1) i = i.testBit 0 :: fixedBits m (i / 2) := by
      simp only [fixedBits_eq_ofFn, List.ofFn_succ, Fin.val_zero, Fin.val_succ, Nat.testBit_succ]
    rw [hcons, addrVal_cons, ih (i / 2), pow_succ']
    have htb : (i.testBit 0).toNat = i % 2 := by
      rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [h]
    rw [htb]
    have hdiv : i % (2 * 2 ^ m) = 2 * ((i / 2) % 2 ^ m) + i % 2 := by
      rw [Nat.mod_mul, Nat.add_comm]
    omega

/-- Characterization of `i < 2 ^ ℓ` via vanishing high bits of `fixedBits w i`. -/
theorem fixedBits_high_false_iff {w ℓ i : ℕ} (hi : i < 2 ^ w) (hℓ : ℓ ≤ w) :
    (∀ j, ℓ ≤ j → j < w → i.testBit j = false) ↔ i < 2 ^ ℓ := by
  constructor
  · intro hall
    by_contra hge
    have hne : i / 2 ^ ℓ ≠ 0 := by
      intro h0
      exact hge ((Nat.div_eq_zero_iff_lt (by positivity)).1 h0)
    set q := i / 2 ^ ℓ
    have hq_lt : q < 2 ^ (w - ℓ) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hℓ]
      exact hi
    have hlog_lt : Nat.log 2 q < w - ℓ := by
      have hle : 2 ^ Nat.log 2 q ≤ q := Nat.pow_log_le_self 2 hne
      exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 (lt_of_le_of_lt hle hq_lt)
    have hq_div : q / 2 ^ Nat.log 2 q = 1 := by
      have h1 : 1 ≤ q / 2 ^ Nat.log 2 q := Nat.div_pos (Nat.pow_log_le_self 2 hne) (by positivity)
      have h2 : q / 2 ^ Nat.log 2 q < 2 := by
        rw [Nat.div_lt_iff_lt_mul (by positivity), Nat.mul_comm, ← pow_succ]
        exact Nat.lt_pow_succ_log_self (by norm_num) q
      omega
    have hbit : i.testBit (ℓ + Nat.log 2 q) = true := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, pow_add, ← Nat.div_div_eq_div_mul]
      change (1 &&& q / 2 ^ Nat.log 2 q != 0) = true
      rw [hq_div]
      rfl
    have hfalse := hall (ℓ + Nat.log 2 q) (Nat.le_add_right _ _) (by omega)
    rw [hbit] at hfalse
    exact Bool.noConfusion hfalse
  · intro hlt j hj _
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) hj))

/-- Characterization of `2 ^ ℓ ≤ i < 2 ^ (ℓ + 1)` via bit `ℓ` and high bits. -/
theorem fixedBits_mid_iff {w ℓ i : ℕ} (hi : i < 2 ^ w) (hℓ : ℓ + 1 ≤ w) :
    (i.testBit ℓ = true ∧ ∀ j, ℓ + 1 ≤ j → j < w → i.testBit j = false) ↔
      (2 ^ ℓ ≤ i ∧ i < 2 ^ (ℓ + 1)) := by
  rw [fixedBits_high_false_iff hi hℓ]
  constructor
  · rintro ⟨hb, hlt⟩
    refine ⟨?_, hlt⟩
    by_contra hlt2
    have hf : i.testBit ℓ = false := Nat.testBit_lt_two_pow (by omega)
    rw [hf] at hb; exact Bool.noConfusion hb
  · rintro ⟨hge, hlt⟩
    refine ⟨?_, hlt⟩
    have hdiv : i / 2 ^ ℓ = 1 := by
      have h1 : 1 ≤ i / 2 ^ ℓ := Nat.div_pos hge (by positivity)
      have h2 : i / 2 ^ ℓ < 2 := by
        rw [Nat.div_lt_iff_lt_mul (by positivity), Nat.mul_comm, ← pow_succ]
        exact hlt
      omega
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
    rfl

/-- Adding `2 ^ ℓ` does not change the low `ℓ` bits `fixedBits ℓ`. -/
theorem fixedBits_of_sub_two_pow {ℓ r : ℕ} :
    fixedBits ℓ (2 ^ ℓ + r) = fixedBits ℓ r := by
  simp only [fixedBits_eq_ofFn]
  congr 1; funext j
  rw [Nat.testBit_two_pow_add_gt j.isLt]

/-- Carry-out increment of an all-`true` MSB-first bit list. -/
theorem msbNat_inc_carry {bs : List Bool}
    (hrep : bs = List.replicate bs.length true) :
    msbNat (true :: List.replicate bs.length false) = msbNat bs + 1 := by
  have h1 : msbNat (List.replicate bs.length true) = 2 ^ bs.length - 1 := by
    induction bs.length with
    | zero => simp [msbNat_nil]
    | succ m ih =>
      rw [List.replicate_succ', msbNat_append, ih, List.length_singleton, pow_one, pow_succ]
      have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have ht : msbNat [true] = 1 := rfl
      rw [ht]; omega
  have h2 : msbNat (true :: List.replicate bs.length false) = 2 ^ bs.length := by
    have hcons :
        true :: List.replicate bs.length false = [true] ++ List.replicate bs.length false := rfl
    rw [hcons, msbNat_append, List.length_replicate]
    have ht : msbNat [true] = 1 := rfl
    have hz : msbNat (List.replicate bs.length false) = 0 := by
      induction bs.length with
      | zero => simp [msbNat_nil]
      | succ m ih =>
        rw [List.replicate_succ', msbNat_append, ih]
        rfl
    rw [ht, hz]; ring
  have hbs : msbNat bs = 2 ^ bs.length - 1 := by conv_lhs => rw [hrep]; exact h1
  rw [h2, hbs]
  have : 1 ≤ 2 ^ bs.length := Nat.one_le_two_pow
  omega

/-- Dropping leading `false` bits from any nonzero MSB-first bitstring yields `toMsbBits`. -/
theorem toMsbBits_eq_dropWhile_false {bs : List Bool} (hpos : 0 < msbNat bs) :
    toMsbBits (msbNat bs) = bs.dropWhile (!·) := by
  have hdrop : ∀ l : List Bool, msbNat (l.dropWhile (!·)) = msbNat l := by
    intro l
    induction l with
    | nil => simp
    | cons b tl ih =>
      cases b
      · simp only [List.dropWhile_cons, Bool.not_false, ↓reduceIte]
        have hcons : false :: tl = [false] ++ tl := rfl
        rw [ih, hcons, msbNat_append]
        simp [msbNat_nil, msbNat_cons]
      · simp
  have hdrop_bs := hdrop bs
  have hhead : (bs.dropWhile (!·)).head? = some true := by
    cases hd : bs.dropWhile (!·) with
    | nil =>
      rw [hd] at hdrop_bs
      have h0 : msbNat [] = 0 := rfl
      rw [h0] at hdrop_bs
      omega
    | cons b tl =>
      cases b
      · exfalso
        have h1 : (bs.dropWhile (!·)).head? = some false := by simp [hd]
        have hne : ∀ l : List Bool, (l.dropWhile (!·)).head? ≠ some false := by
          intro l; induction l with
          | nil => simp
          | cons c cs ihc => cases c <;> simp [ihc]
        exact hne bs h1
      · rfl
  have hinj : ∀ (u v : List Bool), u.head? = some true → v.head? = some true →
      msbNat u = msbNat v → u = v := by
    intro u v hu hv heq
    have hrev : u.reverse = v.reverse := by
      have hbits_eq : ∀ w : List Bool, w.head? = some true → w.reverse = (msbNat w).bits := by
        intro w hw
        have hval : ofBits w.reverse = msbNat w := by
          have : ∀ l : List Bool, ofBits l.reverse = msbNat l := by
            intro l
            induction l using List.reverseRecOn with
            | nil => simp [ofBits, msbNat_nil]
            | append_singleton xs b ih =>
              rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
                ofBits, List.foldr_cons, ← ofBits, ih, msbNat_append, List.length_singleton,
                pow_one, Nat.bit_val]
              cases b <;> simp [msbNat_nil, msbNat_cons] <;> ring
          exact this w
        rw [← hval]
        have hrdrop : w.reverse.rdropWhile (!·) = w.reverse := by
          rw [List.rdropWhile, List.reverse_reverse]
          cases w with
          | nil => simp at hw
          | cons b tl =>
            simp only [List.head?_cons, Option.some.injEq] at hw
            subst hw
            simp
        have hbo := bits_ofBits w.reverse
        rw [hrdrop] at hbo
        exact hbo.symm
      rw [hbits_eq u hu, hbits_eq v hv, heq]
    exact List.reverse_injective hrev
  exact hinj _ _ (head?_toMsbBits_of_pos hpos) hhead (by rw [msbNat_toMsbBits, hdrop_bs])

/-- LSB-to-MSB comparison fold decides `r < msbNat kBits`. -/
theorem lsbCompare_step {ℓ : ℕ} (r : ℕ) (kBits : List Bool) (hr : r < 2 ^ ℓ)
    (hk : kBits.length ≤ ℓ) :
    let step (j : ℕ) (lt : Bool) : Bool :=
      let rb := r.testBit j
      let kb := if j < kBits.length then kBits[kBits.length - 1 - j]! else false
      if rb = kb then lt else !rb
    (List.range ℓ).foldl (fun lt j => step j lt) false = decide (r < msbNat kBits) := by
  intro step
  have hkb_bit : ∀ l : List Bool, ∀ j, (msbNat l).testBit j =
      if j < l.length then l[l.length - 1 - j]! else false := by
    intro l
    induction l using List.reverseRecOn with
    | nil => intro j; simp [msbNat_nil]
    | append_singleton xs b ih =>
      intro j
      rw [msbNat_append, List.length_append, List.length_singleton, pow_one]
      have hb : msbNat [b] = b.toNat := by cases b <;> rfl
      rw [hb]
      cases j with
      | zero =>
        simp only [Nat.testBit_zero, Nat.zero_lt_succ, ↓reduceIte, Nat.add_sub_cancel,
          Nat.sub_zero, List.getElem!_eq_getElem?_getD, List.getElem?_append_right le_rfl,
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        cases b <;> simp
      | succ m =>
        have hdiv : (msbNat xs * 2 + b.toNat) / 2 = msbNat xs := by
          cases b
          · simp
          · simp; omega
        rw [Nat.testBit_succ, hdiv, ih m]
        by_cases hm : m < xs.length
        · have hm' : m + 1 < xs.length + 1 := by omega
          simp only [hm, hm', ↓reduceIte, List.getElem!_eq_getElem?_getD]
          have hidx : xs.length + 1 - 1 - (m + 1) = xs.length - 1 - m := by omega
          rw [hidx, List.getElem?_append_left (by omega)]
        · have hm' : ¬ (m + 1 < xs.length + 1) := by omega
          simp [hm, hm']
  have hfold : ∀ n, (List.range n).foldl (fun lt j => step j lt) false =
      decide (r % 2 ^ n < msbNat kBits % 2 ^ n) := by
    intro n
    induction n with
    | zero => simp [Nat.mod_one]
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      simp only [step, ← hkb_bit kBits m]
      set rm := r % 2 ^ m
      set km := msbNat kBits % 2 ^ m
      have hrm : rm < 2 ^ m := Nat.mod_lt _ (by positivity)
      have hkm : km < 2 ^ m := Nat.mod_lt _ (by positivity)
      have hsplit_r : r % 2 ^ (m + 1) = (r.testBit m).toNat * 2 ^ m + rm := by
        rw [pow_succ, Nat.mod_mul, Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hmod2 : (r / 2 ^ m) % 2 = (1 &&& r / 2 ^ m != 0).toNat := by
          rw [Nat.and_comm, Nat.and_one_is_mod]
          rcases Nat.mod_two_eq_zero_or_one (r / 2 ^ m) with h | h <;> simp [h]
        rw [← hmod2, Nat.mul_comm, Nat.add_comm]
      have hsplit_k : msbNat kBits % 2 ^ (m + 1) =
          ((msbNat kBits).testBit m).toNat * 2 ^ m + km := by
        rw [pow_succ, Nat.mod_mul, Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hmod2 : (msbNat kBits / 2 ^ m) % 2 = (1 &&& msbNat kBits / 2 ^ m != 0).toNat := by
          rw [Nat.and_comm, Nat.and_one_is_mod]
          rcases Nat.mod_two_eq_zero_or_one (msbNat kBits / 2 ^ m) with h | h <;> simp [h]
        rw [← hmod2, Nat.mul_comm, Nat.add_comm]
      rw [hsplit_r, hsplit_k]
      cases r.testBit m <;> cases (msbNat kBits).testBit m <;> simp
      · omega
      · omega
  rw [hfold ℓ, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt (lt_of_lt_of_le (msbNat_lt_two_pow kBits)
      (Nat.pow_le_pow_right (by norm_num) hk))]

/-! ### Shared 4-tape `RATM` subroutines (`classifyIndex`, `queryLowPrefix`, `checkLtTwo`) -/

/-- States for `classifyScanSub`. -/
inductive ClassifyState : Type
  /-- Walking right along tape `0` and tape `1` simultaneously. -/
  | walkLen
  /-- Scanning bits at positions `> ℓ` on tape `0`. -/
  | scanHigh (bEll : Bool)
  /-- Halted with classification result. -/
  | finish (res : Option Bool)
  deriving DecidableEq

instance : Fintype ClassifyState :=
  Fintype.ofEquiv (Unit ⊕ Bool ⊕ Option Bool)
    { toFun := fun
        | .inl () => .walkLen
        | .inr (.inl b) => .scanHigh b
        | .inr (.inr r) => .finish r
      invFun := fun
        | .walkLen => .inl ()
        | .scanHigh b => .inr (.inl b)
        | .finish r => .inr (.inr r)
      left_inv := by rintro (_ | _ | _) <;> rfl
      right_inv := by rintro (_ | _ | _) <;> rfl }

/-- Scan tape `0` (`fixedBits w i`) against tape `1` (`List.replicate ℓ true`), returning
`some false` if `i < 2 ^ ℓ`, `some true` if `2 ^ ℓ ≤ i < 2 ^ (ℓ + 1)`, and `none` if
`2 ^ (ℓ + 1) ≤ i`. -/
@[expose] def classifyScanSub : RATMSub 4 ClassifyState (Option Bool) where
  start := .walkLen
  done
    | .finish r => some r
    | _ => none
  wantsQuery _ := false
  trans st syms _ _ :=
    match st with
    | .walkLen =>
      match syms 1 with
      | some true =>
        (.walkLen, syms, fun t => if t = 0 ∨ t = 1 then .right else .stay, .hold)
      | _ =>
        (.scanHigh ((syms 0).getD false), syms, fun t => if t = 0 then .right else .stay, .hold)
    | .scanHigh bEll =>
      match syms 0 with
      | none => (.finish (some bEll), syms, fun _ => .stay, .hold)
      | some true => (.finish none, syms, fun _ => .stay, .hold)
      | some false => (.scanHigh bEll, syms, fun t => if t = 0 then .right else .stay, .hold)
    | .finish r => (.finish r, syms, fun _ => .stay, .hold)

/-- Classify index `i` against `2 ^ ℓ` and `2 ^ (ℓ + 1)` and rewind tapes `0` and `1` to `0`. -/
@[expose] def classifyIndexSub :=
  classifyScanSub.bind fun r =>
    (rewindTapeSub (0 : Fin 4)).bind fun _ =>
      (rewindTapeSub (1 : Fin 4)).mapRet fun _ => r

/-- Operational specification of `classifyIndexSub`. -/
theorem computes_classifyIndexSub (inp : ℕ → Option Bool)
    (tapes : Fin 4 → ℤ → Option Bool) (heads : Fin 4 → ℤ) (addr : List Bool)
    {w ℓ i : ℕ} (hi : i < 2 ^ w) (hℓ : ℓ + 1 ≤ w)
    (ht0 : tapes 0 = tapeOfList (fixedBits w i))
    (ht1 : tapes 1 = tapeOfList (List.replicate ℓ true))
    (hh0 : heads 0 = 0) (hh1 : heads 1 = 0) :
    let res : Option Bool :=
      if i < 2 ^ ℓ then some false
      else if i < 2 ^ (ℓ + 1) then some true
      else none
    classifyIndexSub.Computes inp tapes heads addr (4 * w + 4 * ℓ + 25) res tapes heads addr := by
  intro res
  -- Phase 1: walk `0` and `1` right `ℓ` steps
  have hwalk : ∀ p ≤ ℓ, Reaches classifyScanSub inp
        ⟨.walkLen, tapes, Function.update (Function.update heads 0 (p : ℤ)) 1 (p : ℤ), addr⟩
        ⟨.walkLen, tapes, Function.update (Function.update heads 0 (ℓ : ℤ)) 1 (ℓ : ℤ), addr⟩
        (ℓ - p) := by
    intro p hp
    generalize hd : ℓ - p = rem
    induction rem generalizing p with
    | zero =>
      have : p = ℓ := by omega
      subst this; exact Reaches.refl _ _ _
    | succ m ih =>
      have hplt : p < ℓ := by omega
      have hs := Reaches.step classifyScanSub inp
        ⟨.walkLen, tapes, Function.update (Function.update heads 0 (p : ℤ)) 1 (p : ℤ), addr⟩
      have hread1 : tapes 1 (Function.update (Function.update heads 0 (p : ℤ)) 1 (p : ℤ) 1) =
          some true := by
        simp [ht1, tapeOfList_ofNat, hplt]
      have hstep : classifyScanSub.step inp
          ⟨.walkLen, tapes, Function.update (Function.update heads 0 (p : ℤ)) 1 (p : ℤ), addr⟩ =
          ⟨.walkLen, tapes,
            Function.update (Function.update heads 0 ((p + 1 : ℕ) : ℤ)) 1 ((p + 1 : ℕ) : ℤ),
            addr⟩ := by
        rw [RATMSub.step_of_not_done _ _ rfl]
        simp only [classifyScanSub, hread1, applyAddrOp_hold, tape_write_self]
        refine cfg_mk_eq rfl rfl ?_ rfl
        funext t; fin_cases t <;> simp
      rw [hstep] at hs
      exact (hs.trans (ih (p + 1) (by omega) (by omega))).mono (by omega)
  -- Phase 2: step at `ℓ` reading `i.testBit ℓ`
  have hstep_mid : classifyScanSub.step inp
      ⟨.walkLen, tapes, Function.update (Function.update heads 0 (ℓ : ℤ)) 1 (ℓ : ℤ), addr⟩ =
      ⟨.scanHigh (i.testBit ℓ), tapes,
        Function.update (Function.update heads 0 ((ℓ + 1 : ℕ) : ℤ)) 1 (ℓ : ℤ), addr⟩ := by
    have hr1 : tapes 1 (Function.update (Function.update heads 0 (ℓ : ℤ)) 1 (ℓ : ℤ) 1) = none := by
      rw [Function.update_self, ht1]; exact tapeOfList_of_ge (by simp)
    have hr0 : tapes 0 (Function.update (Function.update heads 0 (ℓ : ℤ)) 1 (ℓ : ℤ) 0) =
        some (i.testBit ℓ) := by
      simp [ht0, tapeOfList_ofNat, show ℓ < w by omega]
    rw [RATMSub.step_of_not_done _ _ rfl]
    simp only [classifyScanSub, hr1, hr0, Option.getD_some, applyAddrOp_hold, tape_write_self]
    refine cfg_mk_eq rfl rfl ?_ rfl
    funext t; fin_cases t <;> simp
  -- Phase 3: scan high bits `p .. w`
  have hscan : ∀ p, ℓ + 1 ≤ p → p ≤ w →
      ∃ pos, pos ≤ w ∧
        Reaches classifyScanSub inp
          ⟨.scanHigh (i.testBit ℓ), tapes,
            Function.update (Function.update heads 0 (p : ℤ)) 1 (ℓ : ℤ), addr⟩
          ⟨.finish (if ∀ j, p ≤ j → j < w → i.testBit j = false then some (i.testBit ℓ) else none),
            tapes, Function.update (Function.update heads 0 (pos : ℤ)) 1 (ℓ : ℤ), addr⟩
          (w - p + 1) := by
    intro p hp1 hpw
    generalize hd : w - p = rem
    induction rem generalizing p with
    | zero =>
      have hpeq : p = w := by omega
      subst p
      refine ⟨w, le_rfl, ?_⟩
      have hs := Reaches.step classifyScanSub inp
        ⟨.scanHigh (i.testBit ℓ), tapes,
          Function.update (Function.update heads 0 (w : ℤ)) 1 (ℓ : ℤ), addr⟩
      have hr0 : tapes 0 (Function.update (Function.update heads 0 (w : ℤ)) 1 (ℓ : ℤ) 0) =
        none := by
        simp only [Fin.isValue, ne_eq, zero_ne_one, not_false_eq_true, Function.update_of_ne,
          Function.update_self, ht0]
        exact tapeOfList_of_ge (by simp)
      have hst : classifyScanSub.step inp
          ⟨.scanHigh (i.testBit ℓ), tapes,
            Function.update (Function.update heads 0 (w : ℤ)) 1 (ℓ : ℤ), addr⟩ =
          ⟨.finish (some (i.testBit ℓ)), tapes,
            Function.update (Function.update heads 0 (w : ℤ)) 1 (ℓ : ℤ), addr⟩ := by
        rw [RATMSub.step_of_not_done _ _ rfl]
        simp only [classifyScanSub, hr0, applyAddrOp_hold, tape_write_self]
        refine cfg_mk_eq rfl rfl ?_ rfl
        funext t; simp
      rw [hst] at hs
      have hvac : (∀ j, w ≤ j → j < w → i.testBit j = false) := fun _ h1 h2 => absurd h2 (by omega)
      have hite :
          (if ∀ j, w ≤ j → j < w → i.testBit j = false then some (i.testBit ℓ) else none) =
            some (i.testBit ℓ) :=
        ite_eq_left_iff.2 fun h => absurd hvac h
      rw [hite]
      exact hs.mono (by omega)
    | succ m ih =>
      have hplt : p < w := by omega
      have hr0 : tapes 0 (Function.update (Function.update heads 0 (p : ℤ)) 1 (ℓ : ℤ) 0) =
          some (i.testBit p) := by
        simp [ht0, tapeOfList_ofNat, hplt]
      cases hbit : i.testBit p
      · have hs := Reaches.step classifyScanSub inp
          ⟨.scanHigh (i.testBit ℓ), tapes,
            Function.update (Function.update heads 0 (p : ℤ)) 1 (ℓ : ℤ), addr⟩
        have hst : classifyScanSub.step inp
            ⟨.scanHigh (i.testBit ℓ), tapes,
              Function.update (Function.update heads 0 (p : ℤ)) 1 (ℓ : ℤ), addr⟩ =
            ⟨.scanHigh (i.testBit ℓ), tapes,
              Function.update (Function.update heads 0 ((p + 1 : ℕ) : ℤ)) 1 (ℓ : ℤ), addr⟩ := by
          rw [RATMSub.step_of_not_done _ _ rfl]
          simp only [classifyScanSub, hr0, hbit, applyAddrOp_hold, tape_write_self]
          refine cfg_mk_eq rfl rfl ?_ rfl
          funext t; fin_cases t <;> simp
        rw [hst] at hs
        obtain ⟨pos, hpos, hrec⟩ := ih (p + 1) (by omega) (by omega) (by omega)
        refine ⟨pos, hpos, ?_⟩
        have hiff : (∀ j, p ≤ j → j < w → i.testBit j = false) ↔
            (∀ j, p + 1 ≤ j → j < w → i.testBit j = false) := by
          constructor
          · intro h j hj1 hj2; exact h j (by omega) hj2
          · intro h j hj1 hj2
            by_cases hjp : j = p
            · subst hjp; exact hbit
            · exact h j (by omega) hj2
        simp only [hiff]
        exact (hs.trans hrec).mono (by omega)
      · refine ⟨p, hpw, ?_⟩
        have hs := Reaches.step classifyScanSub inp
          ⟨.scanHigh (i.testBit ℓ), tapes,
            Function.update (Function.update heads 0 (p : ℤ)) 1 (ℓ : ℤ), addr⟩
        have hst : classifyScanSub.step inp
            ⟨.scanHigh (i.testBit ℓ), tapes,
              Function.update (Function.update heads 0 (p : ℤ)) 1 (ℓ : ℤ), addr⟩ =
            ⟨.finish none, tapes,
              Function.update (Function.update heads 0 (p : ℤ)) 1 (ℓ : ℤ), addr⟩ := by
          rw [RATMSub.step_of_not_done _ _ rfl]
          simp only [classifyScanSub, hr0, hbit, applyAddrOp_hold, tape_write_self]
          refine cfg_mk_eq rfl rfl ?_ rfl
          funext t; simp
        rw [hst] at hs
        have hnot : ¬ (∀ j, p ≤ j → j < w → i.testBit j = false) := by
          intro h; have := h p le_rfl hplt; rw [hbit] at this; exact Bool.noConfusion this
        simpa [hnot] using hs.mono (by omega)
  -- Combine phases 1, 2, 3 and match `res`
  have hheads0 : Function.update (Function.update heads 0 (0 : ℤ)) 1 (0 : ℤ) = heads := by
    funext t; fin_cases t <;> simp [hh0, hh1]
  have h1 := hwalk 0 (Nat.zero_le ℓ)
  simp only [Nat.cast_zero, Nat.sub_zero, hheads0] at h1
  have h2 := Reaches.step classifyScanSub inp
    ⟨.walkLen, tapes, Function.update (Function.update heads 0 (ℓ : ℤ)) 1 (ℓ : ℤ), addr⟩
  rw [hstep_mid] at h2
  obtain ⟨pos, hpos, h3⟩ := hscan (ℓ + 1) le_rfl hℓ
  have hres_eq :
      (if ∀ j, ℓ + 1 ≤ j → j < w →
        i.testBit j = false then some (i.testBit ℓ) else none) = res := by
    simp only [res, fixedBits_high_false_iff hi hℓ]
    by_cases hlt1 : i < 2 ^ ℓ
    · have hlt2 : i < 2 ^ (ℓ + 1) :=
      lt_trans hlt1 (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self ℓ))
      have hb : i.testBit ℓ = false := Nat.testBit_lt_two_pow hlt1
      simp [hlt1, hlt2, hb]
    · by_cases hlt2 : i < 2 ^ (ℓ + 1)
      · have hmid := (fixedBits_mid_iff hi hℓ).2 ⟨by omega, hlt2⟩
        simp [hlt1, hlt2, hmid.1]
      · simp [hlt1, hlt2]
  rw [hres_eq] at h3
  have hscan_comp : classifyScanSub.Computes inp tapes heads addr (w + ℓ + 2) res tapes
      (Function.update (Function.update heads 0 (pos : ℤ)) 1 (ℓ : ℤ)) addr :=
    (((h1.trans h2).trans h3).mono (by omega)).toComputes rfl
  have hrew0 := computes_rewindTapeSub (0 : Fin 4) inp tapes
    (Function.update (Function.update heads 0 (pos : ℤ)) 1 (ℓ : ℤ)) addr (fixedBits w i)
    ht0 pos (by simp [hpos]) (by simp)
  have hh0_upd : Function.update
      (Function.update (Function.update heads 0 (pos : ℤ)) 1 (ℓ : ℤ)) 0 0 =
      Function.update heads 1 (ℓ : ℤ) := by
    funext t; fin_cases t <;> simp [hh0]
  rw [hh0_upd] at hrew0
  have hrew1 := computes_rewindTapeSub (1 : Fin 4) inp tapes
    (Function.update heads 1 (ℓ : ℤ)) addr (List.replicate ℓ true)
    ht1 ℓ (by simp) (by simp)
  have hh1_upd : Function.update (Function.update heads 1 (ℓ : ℤ)) 1 0 = heads := by
    funext t; fin_cases t <;> simp [hh1]
  rw [hh1_upd] at hrew1
  have hall := hscan_comp.bind
    (M₂ := fun r => (rewindTapeSub (0 : Fin 4)).bind fun _ =>
      (rewindTapeSub (1 : Fin 4)).mapRet fun _ => r)
    (hrew0.bind (M₂ := fun _ => (rewindTapeSub (1 : Fin 4)).mapRet fun _ => res)
      (hrew1.mapRet fun _ => res))
  exact hall.mono (t' := 4 * w + 4 * ℓ + 25) (by omega)

/-- States for `queryLowPrefixSub`. -/
inductive QueryLowState : Type
  /-- Walking right `ℓ` cells on tapes `0` and `1`. -/
  | seekRight
  /-- Walking left `ℓ` cells pushing bits of tape `0` onto `addr`. -/
  | pushLeft
  /-- Querying `inp (addrVal addr)`. -/
  | doQuery
  /-- Halted with queried output. -/
  | finish (out : LocalOut)
  deriving DecidableEq

instance : Fintype QueryLowState :=
  Fintype.ofEquiv (Fin 6)
    { toFun := fun i =>
        match i.val with
        | 0 => .seekRight | 1 => .pushLeft | 2 => .doQuery
        | 3 => .finish (.bit false) | 4 => .finish (.bit true) | _ => .finish .oob
      invFun := fun
        | .seekRight => 0 | .pushLeft => 1 | .doQuery => 2
        | .finish (.bit false) => 3 | .finish (.bit true) => 4 | .finish .oob => 5
      left_inv := by intro i; fin_cases i <;> rfl
      right_inv := by
        rintro (_ | _ | _ | o)
        · rfl
        · rfl
        · rfl
        · cases o with
          | bit b => cases b <;> rfl
          | oob => rfl }

/-- Given `i < 2 ^ ℓ` (`ℓ ≤ w`), pushes `i.testBit (ℓ - 1), ..., i.testBit 0` onto `addr = []`,
queries `inp i`, and returns `(inp i).elim .oob .bit` in `O(ℓ)` steps. -/
@[expose] def queryLowPrefixSub : RATMSub 4 QueryLowState LocalOut where
  start := .seekRight
  done
    | .finish o => some o
    | _ => none
  wantsQuery
    | .doQuery => true
    | _ => false
  trans st syms _ qbit :=
    match st with
    | .seekRight =>
      match syms 1 with
      | some true => (.seekRight, syms, fun t => if t = 0 ∨ t = 1 then .right else .stay, .hold)
      | _ => (.pushLeft, syms, fun t => if t = 0 ∨ t = 1 then .left else .stay, .hold)
    | .pushLeft =>
      match syms 1 with
      | some true =>
        (.pushLeft, syms, fun t => if t = 0 ∨ t = 1 then .left else .stay,
          .push ((syms 0).getD false))
      | _ => (.doQuery, syms, fun t => if t = 0 ∨ t = 1 then .right else .stay, .hold)
    | .doQuery =>
      (.finish (match qbit with | some b => .bit b | none => .oob), syms, fun _ => .stay, .hold)
    | .finish o => (.finish o, syms, fun _ => .stay, .hold)

/-- Operational specification of `queryLowPrefixSub`. -/
theorem computes_queryLowPrefixSub (inp : ℕ → Option Bool)
    (tapes : Fin 4 → ℤ → Option Bool) (heads : Fin 4 → ℤ)
    {w ℓ i : ℕ} (hi : i < 2 ^ ℓ) (hℓ : ℓ ≤ w)
    (ht0 : tapes 0 = tapeOfList (fixedBits w i))
    (ht1 : tapes 1 = tapeOfList (List.replicate ℓ true))
    (hh0 : heads 0 = 0) (hh1 : heads 1 = 0) :
    queryLowPrefixSub.Computes inp tapes heads [] (2 * ℓ + 5)
      (match inp i with | some b => .bit b | none => .oob)
      tapes heads (fixedBits ℓ i) := by
  -- Phase 1: walk right `ℓ` steps
  have hwalk : ∀ p ≤ ℓ, Reaches queryLowPrefixSub inp
        ⟨.seekRight, tapes, Function.update (Function.update heads 0 (p : ℤ)) 1 (p : ℤ), []⟩
        ⟨.seekRight, tapes, Function.update (Function.update heads 0 (ℓ : ℤ)) 1 (ℓ : ℤ), []⟩
        (ℓ - p) := by
    intro p hp
    generalize hd : ℓ - p = rem
    induction rem generalizing p with
    | zero =>
      have : p = ℓ := by omega
      subst this; exact Reaches.refl _ _ _
    | succ m ih =>
      have hplt : p < ℓ := by omega
      have hs := Reaches.step queryLowPrefixSub inp
        ⟨.seekRight, tapes, Function.update (Function.update heads 0 (p : ℤ)) 1 (p : ℤ), []⟩
      have hr1 : tapes 1 (Function.update (Function.update heads 0 (p : ℤ)) 1 (p : ℤ) 1) =
          some true := by simp [ht1, tapeOfList_ofNat, hplt]
      have hst : queryLowPrefixSub.step inp
          ⟨.seekRight, tapes, Function.update (Function.update heads 0 (p : ℤ)) 1 (p : ℤ), []⟩ =
          ⟨.seekRight, tapes,
            Function.update (Function.update heads 0 ((p + 1 : ℕ) : ℤ)) 1 ((p + 1 : ℕ) : ℤ),
            []⟩ := by
        rw [RATMSub.step_of_not_done _ _ rfl]
        simp only [queryLowPrefixSub, hr1, applyAddrOp_hold, tape_write_self]
        refine cfg_mk_eq rfl rfl ?_ rfl
        funext t; fin_cases t <;> simp
      rw [hst] at hs
      exact (hs.trans (ih (p + 1) (by omega) (by omega))).mono (by omega)
  -- Phase 2: turn left from `ℓ` to `ℓ - 1`
  have hturn : queryLowPrefixSub.step inp
      ⟨.seekRight, tapes, Function.update (Function.update heads 0 (ℓ : ℤ)) 1 (ℓ : ℤ), []⟩ =
      ⟨.pushLeft, tapes, Function.update (Function.update heads 0 ((ℓ : ℤ) - 1)) 1 ((ℓ : ℤ) - 1),
        []⟩ := by
    have hr1 : tapes 1 (Function.update (Function.update heads 0 (ℓ : ℤ)) 1 (ℓ : ℤ) 1) = none := by
      rw [Function.update_self, ht1]; exact tapeOfList_of_ge (by simp)
    rw [RATMSub.step_of_not_done _ _ rfl]
    simp only [queryLowPrefixSub, hr1, applyAddrOp_hold, tape_write_self]
    refine cfg_mk_eq rfl rfl ?_ rfl
    funext t; fin_cases t <;> simp
  -- Phase 3: walk left from `p - 1` down to `-1` pushing `fixedBits ℓ i`
  have hpush : ∀ p ≤ ℓ, Reaches queryLowPrefixSub inp
        ⟨.pushLeft, tapes, Function.update (Function.update heads 0 ((p : ℤ) - 1)) 1 ((p : ℤ) - 1),
          (fixedBits ℓ i).drop p⟩
        ⟨.pushLeft, tapes, Function.update (Function.update heads 0 (-1)) 1 (-1), fixedBits ℓ i⟩
        p := by
    intro p hp
    induction p with
    | zero => simpa using Reaches.refl queryLowPrefixSub inp _
    | succ m ih =>
      have hmlt : m < ℓ := by omega
      have hmw : m < w := lt_of_lt_of_le hmlt hℓ
      have hr1 : tapes 1 (Function.update (Function.update heads 0 (m : ℤ)) 1 (m : ℤ) 1) =
          some true := by simp [ht1, tapeOfList_ofNat, hmlt]
      have hr0 : tapes 0 (Function.update (Function.update heads 0 (m : ℤ)) 1 (m : ℤ) 0) =
          some (i.testBit m) := by simp [ht0, tapeOfList_ofNat, hmw]
      have hcast : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
      have hs := Reaches.step queryLowPrefixSub inp
        ⟨.pushLeft, tapes, Function.update (Function.update heads 0 (m : ℤ)) 1 (m : ℤ),
          (fixedBits ℓ i).drop (m + 1)⟩
      have hdrop : i.testBit m :: (fixedBits ℓ i).drop (m + 1) = (fixedBits ℓ i).drop m := by
        have hlen_fb : m < (fixedBits ℓ i).length := by simp [hmlt]
        rw [List.drop_eq_getElem_cons hlen_fb]
        simp
      have hst : queryLowPrefixSub.step inp
          ⟨.pushLeft, tapes, Function.update (Function.update heads 0 (m : ℤ)) 1 (m : ℤ),
            (fixedBits ℓ i).drop (m + 1)⟩ =
          ⟨.pushLeft, tapes,
            Function.update (Function.update heads 0 ((m : ℤ) - 1)) 1 ((m : ℤ) - 1),
            (fixedBits ℓ i).drop m⟩ := by
        rw [RATMSub.step_of_not_done _ _ rfl]
        simp only [queryLowPrefixSub, hr1, hr0, Option.getD_some, applyAddrOp_push, tape_write_self,
          hdrop]
        refine cfg_mk_eq rfl rfl ?_ rfl
        funext t; fin_cases t <;> simp
      rw [hcast]
      rw [hst] at hs
      exact (hs.trans (ih (by omega))).mono (by omega)
  -- Phase 4: step at `-1` back to `0` into `.doQuery`, then query
  have hback : queryLowPrefixSub.step inp
      ⟨.pushLeft, tapes, Function.update (Function.update heads 0 (-1)) 1 (-1), fixedBits ℓ i⟩ =
      ⟨.doQuery, tapes, heads, fixedBits ℓ i⟩ := by
    have hr1 : tapes 1 (Function.update (Function.update heads 0 (-1)) 1 (-1) 1) = none := by
      rw [Function.update_self, ht1]; exact tapeOfList_of_neg (by omega)
    rw [RATMSub.step_of_not_done _ _ rfl]
    simp only [queryLowPrefixSub, hr1, applyAddrOp_hold, tape_write_self]
    refine cfg_mk_eq rfl rfl ?_ rfl
    funext t; fin_cases t <;> simp [hh0, hh1]
  have hqry : queryLowPrefixSub.step inp ⟨.doQuery, tapes, heads, fixedBits ℓ i⟩ =
      ⟨.finish (match inp i with | some b => .bit b | none => .oob), tapes, heads,
        fixedBits ℓ i⟩ := by
    rw [RATMSub.step_of_not_done _ _ rfl]
    simp only [queryLowPrefixSub, ↓reduceIte, addrVal_fixedBits, Nat.mod_eq_of_lt hi,
      applyAddrOp_hold, tape_write_self]
    refine cfg_mk_eq rfl rfl ?_ rfl
    funext t; simp
  have hheads0 : Function.update (Function.update heads 0 (0 : ℤ)) 1 (0 : ℤ) = heads := by
    funext t; fin_cases t <;> simp [hh0, hh1]
  have h1 := hwalk 0 (Nat.zero_le ℓ)
  simp only [Nat.cast_zero, Nat.sub_zero, hheads0] at h1
  have h2 := Reaches.step queryLowPrefixSub inp
    ⟨.seekRight, tapes, Function.update (Function.update heads 0 (ℓ : ℤ)) 1 (ℓ : ℤ), []⟩
  rw [hturn] at h2
  have h3 := hpush ℓ le_rfl
  rw [show (fixedBits ℓ i).drop ℓ = [] by simp] at h3
  have h4 := Reaches.step queryLowPrefixSub inp
    ⟨.pushLeft, tapes, Function.update (Function.update heads 0 (-1)) 1 (-1), fixedBits ℓ i⟩
  rw [hback] at h4
  have h5 := Reaches.step queryLowPrefixSub inp ⟨.doQuery, tapes, heads, fixedBits ℓ i⟩
  rw [hqry] at h5
  exact (((((h1.trans h2).trans h3).trans h4).trans h5).mono (by omega)).toComputes rfl

/-- States for `checkLtTwoSub`. -/
inductive CheckLtTwoState : Type
  /-- Skipping bit `0` of `fixedBits w i`. -/
  | skip0
  /-- Scanning bits `1 .. w - 1` for any `true`. -/
  | scan
  /-- Halted with output `.bit false` (if `i < 2`) or `.oob`. -/
  | finish (out : LocalOut)
  deriving DecidableEq

instance : Fintype CheckLtTwoState :=
  Fintype.ofEquiv (Fin 5)
    { toFun := fun i =>
        match i.val with
        | 0 => .skip0 | 1 => .scan
        | 2 => .finish (.bit false) | 3 => .finish (.bit true) | _ => .finish .oob
      invFun := fun
        | .skip0 => 0 | .scan => 1
        | .finish (.bit false) => 2 | .finish (.bit true) => 3 | .finish .oob => 4
      left_inv := by intro i; fin_cases i <;> rfl
      right_inv := by
        rintro (_ | _ | o)
        · rfl
        · rfl
        · cases o with
          | bit b => cases b <;> rfl
          | oob => rfl }

/-- Outputs `.bit false` if `i < 2` and `.oob` otherwise, given `fixedBits w i` on tape `0`
with `2 ≤ w` and `i < 2 ^ w` (encodes the trivial YES-instance `[false, false] ∈ MCSPUnary`). -/
@[expose] def checkLtTwoSub : RATMSub 4 CheckLtTwoState LocalOut where
  start := .skip0
  done
    | .finish o => some o
    | _ => none
  wantsQuery _ := false
  trans st syms _ _ :=
    match st with
    | .skip0 => (.scan, syms, fun t => if t = 0 then .right else .stay, .hold)
    | .scan =>
      match syms 0 with
      | none => (.finish (.bit false), syms, fun _ => .stay, .hold)
      | some true => (.finish .oob, syms, fun _ => .stay, .hold)
      | some false => (.scan, syms, fun t => if t = 0 then .right else .stay, .hold)
    | .finish o => (.finish o, syms, fun _ => .stay, .hold)

/-- Operational specification of `checkLtTwoSub`. -/
theorem computes_checkLtTwoSub (inp : ℕ → Option Bool)
    (tapes : Fin 4 → ℤ → Option Bool) (heads : Fin 4 → ℤ) (addr : List Bool)
    {w i : ℕ} (hi : i < 2 ^ w) (hw : 2 ≤ w)
    (ht0 : tapes 0 = tapeOfList (fixedBits w i)) (hh0 : heads 0 = 0) :
    ∃ pos ≤ w, checkLtTwoSub.Computes inp tapes heads addr (w + 2)
      (if i < 2 then .bit false else .oob) tapes (Function.update heads 0 (pos : ℤ)) addr := by
  have h1 : checkLtTwoSub.step inp ⟨.skip0, tapes, heads, addr⟩ =
      ⟨.scan, tapes, Function.update heads 0 1, addr⟩ := by
    rw [RATMSub.step_of_not_done _ _ rfl]
    simp only [checkLtTwoSub, applyAddrOp_hold, tape_write_self]
    refine cfg_mk_eq rfl rfl ?_ rfl
    funext t; fin_cases t <;> simp [hh0]
  have hscan : ∀ p, 1 ≤ p → p ≤ w →
      ∃ pos ≤ w, Reaches checkLtTwoSub inp
          ⟨.scan, tapes, Function.update heads 0 (p : ℤ), addr⟩
          ⟨.finish (if ∀ j, p ≤ j → j < w → i.testBit j = false then .bit false else .oob),
            tapes, Function.update heads 0 (pos : ℤ), addr⟩
          (w - p + 1) := by
    intro p hp1 hpw
    generalize hd : w - p = rem
    induction rem generalizing p with
    | zero =>
      have hpeq : p = w := by omega
      subst p
      refine ⟨w, le_rfl, ?_⟩
      have hr0 : tapes 0 (Function.update heads 0 (w : ℤ) 0) = none := by
        simp only [Fin.isValue, Function.update_self, ht0]
        exact tapeOfList_of_ge (by simp)
      have hs := Reaches.step checkLtTwoSub inp ⟨.scan, tapes, Function.update heads 0 (w : ℤ),
        addr⟩
      have hst : checkLtTwoSub.step inp ⟨.scan, tapes, Function.update heads 0 (w : ℤ), addr⟩ =
          ⟨.finish (.bit false), tapes, Function.update heads 0 (w : ℤ), addr⟩ := by
        rw [RATMSub.step_of_not_done _ _ rfl]
        simp only [checkLtTwoSub, hr0, applyAddrOp_hold, tape_write_self]
        refine cfg_mk_eq rfl rfl ?_ rfl
        funext t; simp
      rw [hst] at hs
      have hvac : ∀ j, w ≤ j → j < w → i.testBit j = false := fun _ h1 h2 => absurd h2 (by omega)
      have hite :
          (if ∀ j, w ≤ j → j < w → i.testBit j = false then LocalOut.bit false else LocalOut.oob) =
            LocalOut.bit false :=
        ite_eq_left_iff.2 fun h => absurd hvac h
      rw [hite]
      exact hs.mono (by omega)
    | succ m ih =>
      have hplt : p < w := by omega
      have hr0 : tapes 0 (Function.update heads 0 (p : ℤ) 0) = some (i.testBit p) := by
        simp [ht0, tapeOfList_ofNat, hplt]
      cases hbit : i.testBit p
      · have hs := Reaches.step checkLtTwoSub inp
          ⟨.scan, tapes, Function.update heads 0 (p : ℤ), addr⟩
        have hst : checkLtTwoSub.step inp
            ⟨.scan, tapes, Function.update heads 0 (p : ℤ), addr⟩ =
            ⟨.scan, tapes, Function.update heads 0 ((p + 1 : ℕ) : ℤ), addr⟩ := by
          rw [RATMSub.step_of_not_done _ _ rfl]
          simp only [checkLtTwoSub, hr0, hbit, applyAddrOp_hold, tape_write_self]
          refine cfg_mk_eq rfl rfl ?_ rfl
          funext t; fin_cases t <;> simp
        rw [hst] at hs
        obtain ⟨pos, hpos, hrec⟩ := ih (p + 1) (by omega) (by omega) (by omega)
        refine ⟨pos, hpos, ?_⟩
        have hiff : (∀ j, p ≤ j → j < w → i.testBit j = false) ↔
            (∀ j, p + 1 ≤ j → j < w → i.testBit j = false) := by
          constructor
          · intro h j hj1 hj2; exact h j (by omega) hj2
          · intro h j hj1 hj2
            by_cases hjp : j = p
            · subst hjp; exact hbit
            · exact h j (by omega) hj2
        simp only [hiff]
        exact (hs.trans hrec).mono (by omega)
      · refine ⟨p, hpw, ?_⟩
        have hs := Reaches.step checkLtTwoSub inp
          ⟨.scan, tapes, Function.update heads 0 (p : ℤ), addr⟩
        have hst : checkLtTwoSub.step inp ⟨.scan, tapes, Function.update heads 0 (p : ℤ), addr⟩ =
            ⟨.finish .oob, tapes, Function.update heads 0 (p : ℤ), addr⟩ := by
          rw [RATMSub.step_of_not_done _ _ rfl]
          simp only [checkLtTwoSub, hr0, hbit, applyAddrOp_hold, tape_write_self]
          refine cfg_mk_eq rfl rfl ?_ rfl
          funext t; simp
        rw [hst] at hs
        have hnot : ¬ (∀ j, p ≤ j → j < w → i.testBit j = false) := by
          intro h; have := h p le_rfl hplt; rw [hbit] at this; exact Bool.noConfusion this
        simpa [hnot] using hs.mono (by omega)
  obtain ⟨pos, hpos, hs2⟩ := hscan 1 le_rfl (by omega)
  have hiff := fixedBits_high_false_iff (ℓ := 1) hi (by omega)
  simp only [pow_one] at hiff
  simp only [hiff, Nat.cast_one] at hs2
  have hs1 := Reaches.step checkLtTwoSub inp ⟨.skip0, tapes, heads, addr⟩
  rw [h1] at hs1
  exact ⟨pos, hpos, ((hs1.trans hs2).mono (by omega)).toComputes rfl⟩


end Papers.toc_v013a004
