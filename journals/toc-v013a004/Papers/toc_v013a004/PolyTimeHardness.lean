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
public import CslibFrontier.Computability.Complexity.Classes.Padding
import CslibFrontier.Computability.Circuit.Boolean.Advice
import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
import CslibFrontier.Computability.Circuit.Boolean.Substitution
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.Nondeterministic
import CslibFrontier.Computability.Complexity.Classes.Inclusions
import CslibFrontier.Computability.MCSP.HardnessConsequences
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Foundations.Data.BitString.WordsOfLength
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Hardness Consequences for MCSP (Section 4.1)

This module proves the structural complexity consequences of polynomial-time hardness of `MCSP`
from Sections 1 and 4.1 of Murray and Williams (2017):

* **Theorem 4.1** (in full sparse-`NP` generality): if every sparse language in `NP` reduces in
  polynomial time to `MCSP`, then `EXP ⊆ P/poly → EXP = NEXP`.
* **Theorem 1.6**: if `MCSP` is `NP`-hard (or even hard for sparse `NP` languages) under
  polynomial-time reductions, then `EXP ≠ NP ∩ P/poly` and `EXP ≠ ZPP`.

## Main definitions

* `Papers.«toc-v013a004».isSparsePadded`: recognizer for exponentially padded strings of exact
  length `2 * |x| + 1 + 2 ^ (|x| ^ (k + 1) + 1)`.
* `Papers.«toc-v013a004».sparsePadded`: the sparse exponentially padded `NP` language associated
  with a nondeterministic Turing machine.

## Main results

* `Papers.«toc-v013a004».sparsePadded_mem_NP`: `sparsePadded ntm c k ∈ NP encBits`.
* `Papers.«toc-v013a004».sparsePadded_mem_SPARSE`: `sparsePadded ntm c k ∈ SPARSE encBits`.
* `Papers.«toc-v013a004».theorem_4_1_sparse_np_hardness`: Theorem 4.1 in full sparse-`NP`
  generality (`EXP ⊆ P/poly → EXP = NEXP`).
* `Papers.«toc-v013a004».theorem_1_6_of_sparse_np_hardness`: Theorem 1.6 from sparse-`NP` hardness.
* `Papers.«toc-v013a004».theorem_1_6_poly_time_hardness`: Theorem 1.6 (`EXP ≠ NP ∩ P/poly` and
  `EXP ≠ ZPP`).
-/

public section

namespace Papers.toc_v013a004

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Cslib.MCSP
open Turing Turing.MultiTapeTM

/-! ### Sparse exponentially padded `NP` language for Theorem 4.1 and Corollary 4.2 -/

/-- Recognizer for strings of the exact exponentially padded shape
`frame x ++ List.replicate (2 ^ (x.length ^ (k + 1) + 1)) true`. -/
@[expose] def isSparsePadded (k : ℕ) (w : List Bool) : Bool :=
  let x := unframe w
  let e := x.length ^ (k + 1) + 1
  decide (e ≤ Nat.log 2 w.length) &&
    decide (w = frame x ++ List.replicate (2 ^ min e (Nat.log 2 w.length)) true)

/-- The sparse exponentially padded language associated with a nondeterministic Turing machine
`ntm`, time-padding multiplier `c`, and exponent parameter `k`. -/
@[expose] def sparsePadded {k_tapes : ℕ} {State : Type} [Finite State]
    (ntm : MultiTapeNTM k_tapes Bool State) (c k : ℕ) : Set (List Bool) :=
  {w : List Bool | isSparsePadded k w = true ∧ w ∈ ntm.padded c}

/-- Every string of the exact padded form `frame x ++ 1^{2^(|x|^(k+1)+1)}` satisfies
`isSparsePadded k`. -/
theorem isSparsePadded_frame_append (k : ℕ) (x : List Bool) :
    isSparsePadded k (frame x ++ List.replicate (2 ^ (x.length ^ (k + 1) + 1)) true) = true := by
  set e := x.length ^ (k + 1) + 1
  set w := frame x ++ List.replicate (2 ^ e) true
  have huf : unframe w = x := unframe_frame_append x _
  have hlen : 2 ^ e ≤ w.length := by
    simp only [w, List.length_append, length_frame, List.length_replicate]
    omega
  have hlog : e ≤ Nat.log 2 w.length :=
    Nat.le_log_of_pow_le (by norm_num) hlen
  simp only [isSparsePadded, huf, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hlog, by rw [Nat.min_eq_left hlog]⟩

private theorem computableInPolyTime_two_pow_min_log (k : ℕ) :
    ComputableInPolyTime
      (fun w : List Bool => 2 ^ min ((unframe w).length ^ (k + 1) + 1) (Nat.log 2 w.length))
      encBits encUnary := by
  let g : List Bool → ℕ := fun w => min ((unframe w).length ^ (k + 1) + 1) (Nat.log 2 w.length)
  have hg : ComputableInPolyTime g encBits encUnary := by
    have hu : ComputableInPolyTime (fun w : List Bool => (unframe w).length) encBits encUnary :=
      ComputableInPolyTime.length_bits.comp ComputableInPolyTime.unframe
    have he : ComputableInPolyTime (fun w : List Bool => (unframe w).length ^ (k + 1) + 1)
        encBits encUnary :=
      ((ComputableInPolyTime.unary_pow (k + 1)).comp hu).unary_add' (.const 1)
    have hlog : ComputableInPolyTime (fun w : List Bool => Nat.log 2 w.length) encBits encUnary :=
      ComputableInPolyTime.unary_log_two.comp ComputableInPolyTime.length_bits
    exact ComputableInPolyTime.unary_min.comp (he.prod hlog)
  have hstep : ComputableInPolyTime (fun p : ℕ × Bool => p.1 + p.1)
      (encPair encUnary encBool) encUnary :=
    (ComputableInPolyTime.fst encUnary encBool).unary_add'
      (ComputableInPolyTime.fst encUnary encBool)
  have hfold := ComputableInPolyTime.foldl'
    (encA := encBool) (encB := encUnary) (encL := encBits)
    (list := fun w : List Bool => List.replicate (g w) true)
    (init := fun _ : List Bool => 1)
    (step := fun acc _ => acc + acc)
    (hg.of_enc_eq fun _ => rfl) (.const 1) hstep
    (B := fun w => w.length + 1) (PolyBounded.self.add (.const 1))
    (fun w l hl => by
      have hlen_le : l ≤ g w := by simpa using hl
      have hval : ((List.replicate (g w) true).take l).foldl (fun acc (_ : Bool) => acc + acc) 1 =
          2 ^ ((List.replicate (g w) true).take l).length := by
        suffices ∀ (init : ℕ) (xs : List Bool),
            xs.foldl (fun acc (_ : Bool) => acc + acc) init = init * 2 ^ xs.length by
          simpa using this 1 ((List.replicate (g w) true).take l)
        intro init xs
        induction xs generalizing init with
        | nil => simp
        | cons _ tl ih =>
          simp only [List.foldl_cons, List.length_cons]
          rw [ih (init + init), pow_succ']
          ring
      rw [encUnary_apply, List.length_replicate, hval, List.length_take, List.length_replicate,
        Nat.min_eq_left hlen_le]
      have hpow_le : 2 ^ l ≤ 2 ^ Nat.log 2 w.length :=
        Nat.pow_le_pow_right (by norm_num) (hlen_le.trans (Nat.min_le_right _ _))
      by_cases hw : w.length = 0
      · simp [hw] at hpow_le; omega
      · exact (hpow_le.trans (Nat.pow_log_le_self 2 hw)).trans (Nat.le_succ _))
  have hEq : (fun w : List Bool =>
      (List.replicate (g w) true).foldl (fun acc (_ : Bool) => acc + acc) 1) =
      fun w : List Bool => 2 ^ g w := by
    funext w
    suffices ∀ (init : ℕ) (m : ℕ),
        (List.replicate m true).foldl (fun acc (_ : Bool) => acc + acc) init = init * 2 ^ m by
      simpa using this 1 (g w)
    intro init m
    induction m generalizing init with
    | zero => simp
    | succ r ih =>
      simp only [List.replicate_succ, List.foldl_cons]
      rw [ih (init + init), pow_succ']
      ring
  exact hEq ▸ hfold

private theorem computableInPolyTime_isSparsePadded (k : ℕ) :
    ComputableInPolyTime (isSparsePadded k) encBits encBool := by
  have hu : ComputableInPolyTime (fun w : List Bool => (unframe w).length) encBits encUnary :=
    ComputableInPolyTime.length_bits.comp ComputableInPolyTime.unframe
  have he : ComputableInPolyTime (fun w : List Bool => (unframe w).length ^ (k + 1) + 1)
      encBits encUnary :=
    ((ComputableInPolyTime.unary_pow (k + 1)).comp hu).unary_add' (.const 1)
  have hlog : ComputableInPolyTime (fun w : List Bool => Nat.log 2 w.length) encBits encUnary :=
    ComputableInPolyTime.unary_log_two.comp ComputableInPolyTime.length_bits
  have hle : ComputableInPolyTime
      (fun w : List Bool => decide ((unframe w).length ^ (k + 1) + 1 ≤ Nat.log 2 w.length))
      encBits encBool := by
    have hsub : ComputableInPolyTime
        (fun w : List Bool => ((unframe w).length ^ (k + 1) + 1) - Nat.log 2 w.length)
        encBits encUnary := he.unary_sub' hlog
    have h0 := ComputableInPolyTime.unary_beq hsub (.const 0)
    have hEq : (fun w : List Bool =>
        (((unframe w).length ^ (k + 1) + 1) - Nat.log 2 w.length == 0)) =
        fun w : List Bool => decide ((unframe w).length ^ (k + 1) + 1 ≤ Nat.log 2 w.length) := by
      funext w
      rw [Bool.eq_iff_iff, beq_iff_eq, Nat.sub_eq_zero_iff_le, decide_eq_true_eq]
    exact hEq ▸ h0
  have hframe : ComputableInPolyTime (fun w : List Bool => frame (unframe w)) encBits encBits :=
    ComputableInPolyTime.frame.comp ComputableInPolyTime.unframe
  have hrep : ComputableInPolyTime
      (fun w : List Bool =>
        List.replicate (2 ^ min ((unframe w).length ^ (k + 1) + 1) (Nat.log 2 w.length)) true)
      encBits encBits :=
    (computableInPolyTime_two_pow_min_log k).of_enc_eq fun _ => rfl
  have hrhs : ComputableInPolyTime
      (fun w : List Bool =>
        frame (unframe w) ++
          List.replicate (2 ^ min ((unframe w).length ^ (k + 1) + 1) (Nat.log 2 w.length)) true)
      encBits encBits :=
    ComputableInPolyTime.bitsAppend hframe hrep
  have heq : ComputableInPolyTime
      (fun w : List Bool =>
        decide (w = frame (unframe w) ++
          List.replicate (2 ^ min ((unframe w).length ^ (k + 1) + 1) (Nat.log 2 w.length)) true))
      encBits encBool := by
    have h0 := ComputableInPolyTime.beq (.id') hrhs
    have hEq : (fun w : List Bool =>
        (w == frame (unframe w) ++
          List.replicate (2 ^ min ((unframe w).length ^ (k + 1) + 1) (Nat.log 2 w.length)) true)) =
        fun w : List Bool =>
          decide (w = frame (unframe w) ++
            List.replicate
              (2 ^ min ((unframe w).length ^ (k + 1) + 1) (Nat.log 2 w.length)) true) := by
      funext w
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    exact hEq ▸ h0
  exact hle.bool_and' heq

/-- The sparse exponentially padded language lies in `NP`. -/
theorem sparsePadded_mem_NP {k_tapes : ℕ} {State : Type} [Finite State]
    (ntm : MultiTapeNTM k_tapes Bool State) (c k : ℕ) :
    sparsePadded ntm c k ∈ NP encBits := by
  obtain ⟨p, V, hV_pt, hV_ver⟩ := Cslib.Complexity.mem_NP.1 (ntm.padded_mem_NP c)
  refine Cslib.Complexity.mem_NP.2 ⟨p, fun q => isSparsePadded k q.1 && V q, ?_, hV_ver.guard⟩
  exact ((computableInPolyTime_isSparsePadded k).comp
    (ComputableInPolyTime.fst encBits encBits)).bool_and' hV_pt

/-- The sparse exponentially padded language is sparse: at most `2 * n + 1` strings of length
`≤ n` belong to `sparsePadded ntm c k`. -/
theorem sparsePadded_mem_SPARSE {k_tapes : ℕ} {State : Type} [Finite State]
    (ntm : MultiTapeNTM k_tapes Bool State) (c k : ℕ) :
    sparsePadded ntm c k ∈ SPARSE encBits := by
  refine mem_SPARSE.2 ⟨fun n => 2 * n + 1, ?_, fun n => ?_⟩
  · exact ((PolynomiallyBounded.const 2).mul PolynomiallyBounded.id).add (.const 1)
  · let S : Set (List Bool) := {w ∈ sparsePadded ntm c k | (encBits w).length ≤ n}
    let U : Finset (List Bool) :=
      (Finset.range (Nat.log 2 n + 1)).biUnion fun m => BitString.wordsOfLength m
    have hsub : S ⊆ (fun x : List Bool =>
        frame x ++ List.replicate (2 ^ (x.length ^ (k + 1) + 1)) true) ''
        (U : Set (List Bool)) := by
      rintro w ⟨⟨hsp, _⟩, hlen⟩
      simp only [encBits_apply] at hlen
      simp only [isSparsePadded, Bool.and_eq_true, decide_eq_true_eq] at hsp
      rcases hsp with ⟨hle_log, hw_eq⟩
      rw [Nat.min_eq_left hle_log] at hw_eq
      refine ⟨unframe w, ?_, hw_eq.symm⟩
      simp only [Finset.mem_coe, U, Finset.mem_biUnion, Finset.mem_range,
        BitString.mem_wordsOfLength]
      refine ⟨(unframe w).length, ?_, rfl⟩
      have hpow_le : 2 ^ ((unframe w).length ^ (k + 1) + 1) ≤ n := by
        have hw_len : 2 ^ ((unframe w).length ^ (k + 1) + 1) ≤ w.length := by
          conv_rhs => rw [hw_eq]
          rw [List.length_append, length_frame, List.length_replicate]
          omega
        exact hw_len.trans hlen
      have hself : (unframe w).length ≤ (unframe w).length ^ (k + 1) :=
        Nat.le_self_pow (by omega) _
      have h2x : 2 ^ (unframe w).length ≤ n :=
        (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hpow_le
      have hlogx : (unframe w).length ≤ Nat.log 2 n :=
        Nat.le_log_of_pow_le (by norm_num) h2x
      omega
    have hcard_U : U.card ≤ 2 * n + 1 := by
      calc U.card
          ≤ ∑ m ∈ Finset.range (Nat.log 2 n + 1), (BitString.wordsOfLength m).card :=
            Finset.card_biUnion_le
        _ = ∑ m ∈ Finset.range (Nat.log 2 n + 1), 2 ^ m := by
            refine Finset.sum_congr rfl fun m _ => BitString.card_wordsOfLength m
        _ = 2 ^ (Nat.log 2 n + 1) - 1 := by
            clear hsub
            induction (Nat.log 2 n + 1) with
            | zero => simp
            | succ r ih =>
              rw [Finset.sum_range_succ, pow_succ']
              have hpos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
              omega
        _ ≤ 2 * n + 1 := by
            by_cases hn0 : n = 0
            · simp [hn0]
            · have hle : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn0
              rw [pow_succ']
              omega
    calc S.encard
        ≤ ((fun x : List Bool =>
            frame x ++ List.replicate (2 ^ (x.length ^ (k + 1) + 1)) true) ''
              (U : Set (List Bool))).encard := Set.encard_le_encard hsub
      _ ≤ (U : Set (List Bool)).encard := Set.encard_image_le _ _
      _ = (U.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard U
      _ ≤ ((2 * n + 1 : ℕ) : ℕ∞) := Nat.cast_le.mpr hcard_U

/-! ### Theorem 4.1 (full sparse-`NP` generality) and Theorem 1.6 -/

private theorem length_encPair_decPair_le :
    ∀ w : List Bool, (encPair encBits encBits (unframe w, dropFrame w)).length ≤ w.length + 1
  | [] => by simp [unframe, dropFrame]
  | [false] => by simp [unframe, dropFrame]
  | [true] => by simp [unframe, dropFrame]
  | false :: _ :: _ => by simp [unframe, dropFrame]
  | true :: _ :: v => by
    have ih := length_encPair_decPair_le v
    enc_len [unframe, dropFrame] at ih ⊢

/-- **Theorem 4.1** (Murray and Williams, Section 4.1, full sparse-`NP` generality):
if every sparse language in `NP` has a polynomial-time many-one reduction to `MCSP`, then
`EXP ⊆ P/poly → EXP = NEXP` (for every encoding `enc`). -/
theorem theorem_4_1_sparse_np_hardness
    (hSparse : ∀ L : Set (List Bool), L ∈ SPARSE encBits → L ∈ NP encBits →
      PolyTimeReducible encBits MCSP.encInstance L MCSP)
    (hEXP : EXP encBits ⊆ PPolyOn encBits)
    {α : Type} (enc : α ↪ List Bool) :
    EXP enc = NEXP enc := by
  refine EXP_subset_NEXP.antisymm fun A hA => ?_
  obtain ⟨k, hk⟩ := mem_NEXP_iff.mp hA
  obtain ⟨c₁, c₂, k_tapes, State, hfinite, ntm, hdec⟩ := hk
  let := hfinite
  set c := Nat.card (Turing.Action k_tapes Bool State) * (c₁ + c₂)
  obtain ⟨R, hR, hR_iff⟩ := hSparse (sparsePadded ntm c k)
    (sparsePadded_mem_SPARSE ntm c k) (sparsePadded_mem_NP ntm c k)
  let f (n : ℕ) : ℕ := n ^ (k + 1) + 1
  have hf : ComputableInPolyTime f encUnary encUnary := by
    unfold f
    fun_prop
  have hnf (n : ℕ) : n ≤ f n :=
    (Nat.le_self_pow (by omega) n).trans (Nat.le_succ _)
  let z (x : List Bool) : List Bool := frame x ++ List.replicate (2 ^ f x.length) true
  have hR_pair : ComputableInPolyTime
      (fun w : List Bool => (List.ofFn (R w).table, (R w).threshold))
      encBits (encPair encBits encNat) :=
    hR.of_enc_eq (encD := encPair encBits encNat) fun _ => rfl
  have hR_table : ComputableInPolyTime (fun w : List Bool => List.ofFn (R w).table)
      encBits encBits :=
    (ComputableInPolyTime.fst encBits encNat).comp hR_pair
  have hR_thresh : ComputableInPolyTime (fun w : List Bool => (R w).threshold)
      encBits encNat :=
    (ComputableInPolyTime.snd encBits encNat).comp hR_pair
  let B_bit : Set (List Bool × List Bool) :=
    {q : List Bool × List Bool | tableValue (List.ofFn (R q.1).table) q.2 = true}
  have hB_bit : B_bit ∈ P (encPair encBits encBits) :=
    ⟨fun q => tableValue (List.ofFn (R q.1).table) q.2,
      computableInPolyTime_tableValue.comp
        ((hR_table.comp (ComputableInPolyTime.fst encBits encBits)).prod
          (ComputableInPolyTime.snd encBits encBits)),
      fun _ => Iff.rfl⟩
  let L_pad : Set (List Bool × List Bool) :=
    (fun p : List Bool × List Bool => (z p.1, p.2)) ⁻¹' B_bit
  have hL_pad_EXP : L_pad ∈ EXP (encPair encBits encBits) :=
    preimage_pad_prod_id_mem_EXP (enc := encBits) hB_bit hf
  have hL_pad_PPoly : L_pad ∈ PPolyOn (encPair encBits encBits) := by
    let decPair (w : List Bool) : List Bool × List Bool := (unframe w, dropFrame w)
    obtain ⟨kp, hkp⟩ := mem_EXP_iff.mp hL_pad_EXP
    have hkp' : L_pad ∈ DTIME (encPair encBits encBits) fun m => 2 ^ m ^ (kp + 1) :=
      DTIME_mono_of_eventually_le (Filter.eventually_atTop.mpr ⟨1, fun m hm =>
        Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right hm (Nat.le_succ kp))⟩) hkp
    have hdecO : ComputableInO decPair encBits (encPair encBits encBits)
        (fun w => w.length + w.length) (fun w => w.length + w.length) := by
      unfold decPair; fun_prop
    have hpre : decPair ⁻¹' L_pad ∈ DTIME encBits fun n => 2 ^ (n + 1) ^ (kp + 1) := by
      refine preimage_mem_DTIME (C := 3) hkp' hdecO fun w => ?_
      set n := w.length
      have h₁ : n + 1 ≤ 2 ^ (n + 1) ^ (kp + 1) :=
        (Nat.le_self_pow (by omega) (n + 1)).trans Nat.lt_two_pow_self.le
      have h₄ : 2 ^ (encPair encBits encBits (decPair w)).length ^ (kp + 1) ≤
          2 ^ (n + 1) ^ (kp + 1) :=
        Nat.pow_le_pow_right (by norm_num)
          (Nat.pow_le_pow_left (length_encPair_decPair_le w) (kp + 1))
      change n + n + 2 ^ (encPair encBits encBits (decPair w)).length ^ (kp + 1) ≤
        3 * 2 ^ (n + 1) ^ (kp + 1) + 3
      omega
    have hpre_PPoly : decPair ⁻¹' L_pad ∈ PPolyOn encBits :=
      hEXP (DTIME_two_pow_subset_EXP (by fun_prop) hpre)
    exact PolyTimeReducible.mem_PPolyOn
      ⟨encPair encBits encBits, .of_eq fun _ => rfl, fun p => by
        change p ∈ L_pad ↔ decPair (encPair encBits encBits p) ∈ L_pad
        simp [decPair]⟩ hpre_PPoly
  obtain ⟨M, hM_PPoly, hM⟩ := mem_PPolyOn.1 hL_pad_PPoly
  obtain ⟨c_R, d_R, hR_len⟩ := hR.polyBounded_length.exists_le
  simp only [encBits_apply] at hR_len
  obtain ⟨c_M, d_M, hM_size⟩ := polynomiallyBounded_iff_le.mp (mem_PPoly.1 hM_PPoly)
  let m_bound (n : ℕ) : ℕ := c_R + (f n + 2) * d_R
  let s_bound (n : ℕ) : ℕ := c_M * (2 * n + 1 + m_bound n + 1) ^ d_M + 2
  let g (n : ℕ) : ℕ := certLength (m_bound n) (s_bound n) + n
  have harity (x : List Bool) : (R (z x)).arity ≤ m_bound x.length := by
    set n := x.length
    have h2_arity : 2 ^ (R (z x)).arity ≤ (MCSP.encInstance (R (z x))).length := by
      enc_len [MCSP.encInstance_apply, List.length_ofFn]
    have hn_le : n + 1 ≤ 2 ^ f n :=
      (Nat.lt_two_pow_self (n := n)).trans_le (Nat.pow_le_pow_right (by norm_num) (hnf n))
    have hzx_len : (z x).length + 1 ≤ 2 ^ (f n + 2) := by
      simp only [z, List.length_append, length_frame, List.length_replicate, pow_add]
      change 2 * n + 1 + 2 ^ f n + 1 ≤ 2 ^ f n * 4
      omega
    have hpow_le : 2 ^ (R (z x)).arity ≤ 2 ^ m_bound n := by
      calc 2 ^ (R (z x)).arity
          ≤ (MCSP.encInstance (R (z x))).length := h2_arity
        _ ≤ c_R * ((z x).length + 1) ^ d_R := hR_len (z x)
        _ ≤ 2 ^ c_R * (2 ^ (f n + 2)) ^ d_R :=
            Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hzx_len d_R)
        _ = 2 ^ m_bound n := by simp only [m_bound, ← pow_mul, ← pow_add]
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow_le
  have hcomp_le (x : List Bool) :
      complexity interpretation (single (R (z x)).function) ≤ s_bound x.length := by
    let a_frame : Fin (frame x).length → Bool := fun j => (frame x)[j]
    have ha_frame : List.ofFn a_frame = frame x := List.ofFn_getElem
    have hslice : (R (z x)).function =
        fun y => M.slice ((frame x).length + (R (z x)).arity)
          (substitute (prependInputs a_frame) y) := by
      funext y
      have hMx := hM (x, List.ofFn y)
      rw [encPair_apply, encBits_apply] at hMx
      rw [Bool.eq_iff_iff, ← tableValue_ofFn, Language.slice_eq_true_iff,
        substitute_prependInputs, List.ofFn_fin_append, ha_frame]
      exact hMx
    have hc : complexity interpretation (single (R (z x)).function) ≤
        complexity interpretation (single (M.slice (2 * x.length + 1 + (R (z x)).arity))) + 2 := by
      have hc₀ := complexity_substitute_le (prependInputs a_frame)
        (M.slice ((frame x).length + (R (z x)).arity))
      rwa [← hslice, length_frame] at hc₀
    have hm_le := harity x
    calc complexity interpretation (single (R (z x)).function)
        ≤ complexity interpretation
            (single (M.slice (2 * x.length + 1 + (R (z x)).arity))) + 2 := hc
      _ ≤ c_M * (2 * x.length + 1 + (R (z x)).arity + 1) ^ d_M + 2 :=
          Nat.add_le_add_right (hM_size _) 2
      _ ≤ c_M * (2 * x.length + 1 + m_bound x.length + 1) ^ d_M + 2 := by gcongr
  have hid : ComputableInPolyTime (fun n : ℕ => n) encUnary encUnary := .id'
  have hc (a : ℕ) : ComputableInPolyTime (fun _ : ℕ => a) encUnary encUnary := .const a
  have hm_bound : ComputableInPolyTime m_bound encUnary encUnary :=
    (hc c_R).unary_add' ((hf.unary_add' (hc 2)).unary_mul' (hc d_R))
  have hs_bound : ComputableInPolyTime s_bound encUnary encUnary := by
    have hbase : ComputableInPolyTime (fun n => 2 * n + 1 + m_bound n + 1) encUnary encUnary :=
      ((((hc 2).unary_mul' hid).unary_add' (hc 1)).unary_add' hm_bound).unary_add' (hc 1)
    exact ((hc c_M).unary_mul' ((ComputableInPolyTime.unary_pow d_M).comp hbase)).unary_add'
      (hc 2)
  have hg : ComputableInPolyTime g encUnary encUnary := by
    have hns := hm_bound.unary_add' hs_bound
    exact ((hs_bound.unary_add' hns).unary_add'
      (hs_bound.unary_mul' ((hc 3).unary_add' ((hc 2).unary_mul' hns)))).unary_add' hid
  let B_search : Set (List Bool × ℕ) :=
    {p : List Bool × ℕ |
      boundedMCSPSearch (List.ofFn (R p.1).table)
        (min (s_bound (unframe p.1).length) (R p.1).threshold) p.2 = true}
  have hB_search : B_search ∈ P (encPair encBits encUnary) := by
    let encIn := encPair encBits encUnary
    have hunframe_len : ComputableInPolyTime (fun p : List Bool × ℕ => (unframe p.1).length)
        encIn encUnary :=
      ComputableInPolyTime.length_bits.comp
        (ComputableInPolyTime.unframe.comp (ComputableInPolyTime.fst encBits encUnary))
    have hcap : ComputableInPolyTime
        (fun p : List Bool × ℕ => s_bound (unframe p.1).length) encIn encUnary :=
      hs_bound.comp hunframe_len
    have hS : ComputableInPolyTime
        (fun p : List Bool × ℕ => min (s_bound (unframe p.1).length) (R p.1).threshold)
        encIn encUnary :=
      ComputableInPolyTime.binary_min_unary' hcap
        (hR_thresh.comp (ComputableInPolyTime.fst encBits encUnary))
    exact ⟨_, computableInPolyTime_boundedMCSPSearch
      (hR_table.comp (ComputableInPolyTime.fst encBits encUnary))
      hS (ComputableInPolyTime.snd encBits encUnary), fun _ => Iff.rfl⟩
  have hEXP_pre :
      (fun a : α => (z (enc a), 2 ^ g (enc a).length)) ⁻¹' B_search ∈ EXP enc :=
    preimage_pad_prod_two_pow_mem_EXP hB_search hf hnf hg
  have hA_eq : A = (fun a : α => (z (enc a), 2 ^ g (enc a).length)) ⁻¹' B_search := by
    ext a
    set x := enc a
    set n := x.length
    have hcert_le :
        certLength (R (z x)).arity (min (s_bound n) (R (z x)).threshold) ≤
          Nat.log 2 (2 ^ g n) := by
      rw [Nat.log_pow Nat.one_lt_two]
      have hmono : certLength (R (z x)).arity (min (s_bound n) (R (z x)).threshold) ≤
          certLength (m_bound n) (s_bound n) := by
        unfold certLength
        have h1 := harity x
        have h2 := Nat.min_le_left (s_bound n) (R (z x)).threshold
        gcongr
      exact hmono.trans (Nat.le_add_right _ n)
    have hsearch_iff : (z x, 2 ^ g n) ∈ B_search ↔ R (z x) ∈ MCSP := by
      change boundedMCSPSearch (List.ofFn (R (z x)).table)
        (min (s_bound (unframe (z x)).length) (R (z x)).threshold) (2 ^ g n) = true ↔
        R (z x) ∈ MCSP
      simp only [z, unframe_frame_append, n]
      rw [boundedMCSPSearch_ofFn_eq_true_iff (R (z x)) hcert_le, le_min_iff, MCSP.mem_iff]
      exact ⟨And.right, fun h => ⟨hcomp_le x, h⟩⟩
    have hpad_iff : a ∈ A ↔ z x ∈ sparsePadded ntm c k := by
      have hp : a ∈ A ↔ z x ∈ ntm.padded c := by
        refine (hdec.frame_append_mem_padded_iff ?_).symm
        change Nat.card (Turing.Action k_tapes Bool State) * (c₁ * 2 ^ n ^ k + c₂) ≤
          c * (frame x ++ List.replicate (2 ^ f n) true).length
        simp only [List.length_append, length_frame, List.length_replicate]
        have hpow_le : 2 ^ n ^ k ≤ 2 ^ f n := by
          refine Nat.pow_le_pow_right (by norm_num) ?_
          rcases Nat.eq_zero_or_pos n with h0 | hpos
          · cases k <;> simp [f, h0]
          · exact (Nat.pow_le_pow_right hpos (Nat.le_succ k)).trans (Nat.le_succ _)
        have h1 : 1 ≤ 2 * n + 1 + 2 ^ f n := Nat.succ_le_of_lt (by positivity)
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (by nlinarith)
      exact hp.trans ⟨fun h => ⟨isSparsePadded_frame_append k x, h⟩, And.right⟩
    exact (hpad_iff.trans (hR_iff (z x))).trans hsearch_iff.symm
  exact hA_eq ▸ hEXP_pre

/-- **Theorem 1.6** (sparse-`NP` strength): if every sparse language in `NP` reduces in
polynomial time to `MCSP`, then `EXP ≠ NP ∩ P/poly` and `EXP ≠ ZPP`. -/
theorem theorem_1_6_of_sparse_np_hardness
    (hSparse : ∀ L : Set (List Bool), L ∈ SPARSE encBits → L ∈ NP encBits →
      PolyTimeReducible encBits MCSP.encInstance L MCSP) :
    EXP encBits ≠ NP encBits ∩ PPolyOn encBits ∧ EXP encBits ≠ ZPP encBits := by
  have hnot_inter : ¬ (EXP encBits ⊆ NP encBits ∩ PPolyOn encBits) := by
    intro h
    have heq := theorem_4_1_sparse_np_hardness hSparse (fun _ hA => (h hA).2) encBits
    exact not_NEXP_subset_NP (heq.symm.subset.trans fun _ hA => (h hA).1)
  refine ⟨fun h => hnot_inter h.le, fun h => hnot_inter ?_⟩
  intro A hA
  have hRP : A ∈ RP encBits := ZPP_subset_RP (h ▸ hA)
  exact ⟨RP_subset_NP hRP, RP_subset_PPolyOn hRP⟩

/-- **Theorem 1.6** (Murray and Williams, Section 1): if `MCSP` is `NP`-hard under
polynomial-time reductions, then `EXP ≠ NP ∩ P/poly` and `EXP ≠ ZPP`. -/
theorem theorem_1_6_poly_time_hardness (hHard : NPHard MCSP.encInstance MCSP) :
    EXP encBits ≠ NP encBits ∩ PPolyOn encBits ∧ EXP encBits ≠ ZPP encBits :=
  ⟨EXP_ne_NP_inter_PPolyOn_of_MCSP_npHard hHard, EXP_ne_ZPP_of_MCSP_npHard hHard⟩

end Papers.toc_v013a004
