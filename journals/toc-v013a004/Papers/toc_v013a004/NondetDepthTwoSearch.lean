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
public import Papers.toc_v013a004.DepthTwoCert
import CslibFrontier.Computability.MCSP.NP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounded Brute-Force Search for Depth-Two Nondeterministic MCSP

This module defines the bounded brute-force decider `boundedNMCSPDepthTwoSearch` for
`NMCSPDepthTwo`, proves its exact equivalence to `HasNondetDepthTwoSize` whenever the enumeration
budget `K` dominates the certificate bit-length, and proves its polynomial-time computability in
the unary budget `K`. Used in the proof of the depth-two variant of Theorem 1.9 in Section 4.3.

## Main definitions

* `Papers.«toc-v013a004».boundedNMCSPDepthTwoSearch`: bounded brute-force search over canonical
  depth-two bitmask certificates.

## Main results

* `Papers.«toc-v013a004».boundedNMCSPDepthTwoSearch_ofFn_eq_true_iff`: exact soundness and
  completeness of `boundedNMCSPDepthTwoSearch`.
* `Papers.«toc-v013a004».computableInPolyTime_boundedNMCSPDepthTwoSearch`: polynomial-time
  computability of `boundedNMCSPDepthTwoSearch` in the unary budget `K`.
-/

public section

namespace Papers.toc_v013a004

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Cslib.MCSP
open Turing Turing.MultiTapeTM

private theorem two_pow_mul_le_of_le_log_d2 {c B : ℕ} (h : c ≤ Nat.log 2 B) :
    2 ^ c * (2 * c + 1) ≤ 2 * (B + 1) ^ 2 := by
  have hpow : 2 ^ c ≤ B + 1 :=
    (Nat.pow_le_pow_right (by norm_num) h).trans (Nat.pow_log_le_add_one 2 B)
  have hlin : 2 * c + 1 ≤ 2 * (B + 1) := by
    have := Nat.log_le_self 2 B
    omega
  calc 2 ^ c * (2 * c + 1) ≤ (B + 1) * (2 * (B + 1)) := Nat.mul_le_mul hpow hlin
    _ = 2 * (B + 1) ^ 2 := by ring

/-- Bounded brute-force search for `NMCSPDepthTwo` over canonical depth-two bitmask certificates
with at most `min S (Nat.log 2 K)` auxiliary inputs and gates and certificate length capped by
`Nat.log 2 K`. -/
@[expose] def boundedNMCSPDepthTwoSearch (T : List Bool) (S K : ℕ) : Bool :=
  let n := Nat.log 2 T.length
  let logK := Nat.log 2 K
  let mMax := min S logK
  (List.range (mMax + 1)).any fun m =>
    (List.range (mMax + 1)).any fun g =>
      let cLen := min (d2CertLen (n + m) S) logK
      (BitString.enumList cLen).any fun u =>
        validD2Cert (n + m) g S u &&
        (BitString.enumList n).all fun x =>
          MCSP.tableValue T x ==
            (BitString.enumList m).any fun y =>
              evalD2Cert (n + m) g S u (x ++ y)

/-- Whenever `S` and `d2CertLen (inst.arity + S) S` are at most `Nat.log 2 K`,
`boundedNMCSPDepthTwoSearch` decides `HasNondetDepthTwoSize inst.function S`. -/
theorem boundedNMCSPDepthTwoSearch_ofFn_eq_true_iff (inst : MCSP.Instance) {S K : ℕ}
    (hS : S ≤ Nat.log 2 K) (hcert : d2CertLen (inst.arity + S) S ≤ Nat.log 2 K) :
    boundedNMCSPDepthTwoSearch (List.ofFn inst.table) S K = true ↔
      HasNondetDepthTwoSize inst.function S := by
  have hlogT : Nat.log 2 (List.ofFn inst.table).length = inst.arity := by
    rw [List.length_ofFn, Nat.log_pow Nat.one_lt_two]
  have hmMax : min S (Nat.log 2 K) = S := Nat.min_eq_left hS
  unfold boundedNMCSPDepthTwoSearch
  simp only [hlogT, hmMax, List.any_eq_true, List.mem_range, Nat.lt_succ_iff, Bool.and_eq_true,
    List.all_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨m, hm, g, hg, u, _, hvalid, hall⟩
    obtain ⟨C, hC_sz, hC_dep, hC_ev⟩ := exists_d2_circuit_of_validD2Cert hvalid
    refine ⟨m, C, hm, hC_dep, hC_sz.le.trans hg, fun x => ?_⟩
    have hx := hall (List.ofFn x) (BitString.mem_enumList.2 List.length_ofFn)
    rw [MCSP.tableValue_ofFn] at hx
    rw [hx, List.any_eq_true]
    constructor
    · rintro ⟨y, hy, hev⟩
      have hy_len : y.length = m := BitString.mem_enumList.1 hy
      refine ⟨BitString.ofList m y, ?_⟩
      rw [hC_ev, List.ofFn_fin_append, BitString.ofFn_ofList hy_len]
      exact hev
    · rintro ⟨y, hy⟩
      refine ⟨List.ofFn y, BitString.mem_enumList.2 List.length_ofFn, ?_⟩
      rw [← List.ofFn_fin_append, ← hC_ev]
      exact hy
  · rintro ⟨m, C, hm, hC_dep, hC_sz, hev⟩
    have hc_le : d2CertLen (inst.arity + m) S ≤ Nat.log 2 K := by
      have hmono : d2CertLen (inst.arity + m) S ≤ d2CertLen (inst.arity + S) S := by
        simp only [d2CertLen_eq, d2SlotWidth_eq]; gcongr
      exact hmono.trans hcert
    obtain ⟨hu_len, hvalid, hu_ev⟩ := encodeD2Cert_valid_and_eval C hC_sz hC_dep
    refine ⟨m, hm, C.size, hC_sz, encodeD2Cert S C,
      BitString.mem_enumList.2 (by rw [Nat.min_eq_left hc_le]; exact hu_len), hvalid,
      fun x hx => ?_⟩
    have hx_len : x.length = inst.arity := BitString.mem_enumList.1 hx
    let x' : BitString inst.arity := BitString.ofList inst.arity x
    have hx' : List.ofFn x' = x := BitString.ofFn_ofList hx_len
    rw [← hx', MCSP.tableValue_ofFn, Bool.eq_iff_iff, hev x', List.any_eq_true]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨List.ofFn y, BitString.mem_enumList.2 List.length_ofFn, ?_⟩
      rw [← List.ofFn_fin_append, hu_ev]
      exact hy
    · rintro ⟨y, hy, hval⟩
      have hy_len : y.length = m := BitString.mem_enumList.1 hy
      refine ⟨BitString.ofList m y, ?_⟩
      rw [← hu_ev, List.ofFn_fin_append, BitString.ofFn_ofList hy_len]
      exact hval

section DepthTwoPolyTime

open ComputableInPolyTime

attribute [local irreducible] ComputableInPolyTime

private lemma d2FirstTrue_pt {γ : Type} {encIn : γ ↪ List Bool}
    {w : γ → List Bool} {offset bound : γ → ℕ}
    (hw : ComputableInPolyTime w encIn encBits)
    (hoff : ComputableInPolyTime offset encIn encUnary)
    (hbd : ComputableInPolyTime bound encIn encUnary) :
    ComputableInPolyTime (fun x => d2FirstTrue (w x) (offset x) (bound x)) encIn
      (encOption encUnary) := by
  simp only [d2FirstTrue_eq]
  have hpred : ComputableInPolyTime
      (fun p : γ × ℕ => (w p.1).getD (offset p.1 + p.2) false)
      (encPair encIn encUnary) encBool :=
    bitsGetDWithInput (hw.comp (fst _ _)) ((hoff.comp (fst _ _)).unary_add' (snd _ _)) false
  exact findWithInput (range.comp hbd) hpred

private lemma d2DepthsAndOk_pt {γ : Type} {encIn : γ ↪ List Bool}
    {N g S : γ → ℕ} {w : γ → List Bool}
    (hN : ComputableInPolyTime N encIn encUnary)
    (hg : ComputableInPolyTime g encIn encUnary)
    (hS : ComputableInPolyTime S encIn encUnary)
    (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun x => d2DepthsAndOk (N x) (g x) (S x) (w x)) encIn
      (encPair (encList encUnary) encBool) := by
  simp only [d2DepthsAndOk_eq]
  let encSt := encPair (encList encUnary) encBool
  have hinit : ComputableInPolyTime (fun x => (List.replicate (N x) 0, true)) encIn encSt :=
    (replicate (encA := encUnary) hN (const 0)).prod (const true)
  have hstep : ComputableInPolyTime
      (fun q : (γ × (List ℕ × Bool)) × ℕ =>
        d2DepthStep (N q.1.1) (S q.1.1) (w q.1.1) q.1.2 q.2)
      (encPair (encPair encIn encSt) encUnary) encSt := by
    let encQ := encPair (encPair encIn encSt) encUnary
    have hx : ComputableInPolyTime (fun q : (γ × (List ℕ × Bool)) × ℕ => q.1.1) encQ encIn :=
      (fst _ _).comp (fst _ _)
    have hds : ComputableInPolyTime (fun q : (γ × (List ℕ × Bool)) × ℕ => q.1.2.1)
        encQ (encList encUnary) := (fst _ _).comp ((snd _ _).comp (fst _ _))
    have hok : ComputableInPolyTime (fun q : (γ × (List ℕ × Bool)) × ℕ => q.1.2.2)
        encQ encBool := (snd _ _).comp ((snd _ _).comp (fst _ _))
    have hk : ComputableInPolyTime (fun q : (γ × (List ℕ × Bool)) × ℕ => q.2) encQ encUnary :=
      snd _ _
    have hNx := hN.comp hx
    have hSx := hS.comp hx
    have hwx := hw.comp hx
    have hbase : ComputableInPolyTime
        (fun q : (γ × (List ℕ × Bool)) × ℕ => q.2 * d2SlotWidth (N q.1.1) (S q.1.1))
        encQ encUnary :=
      hk.unary_mul' ((const 2).unary_add' (hNx.unary_add' hSx))
    have hb0 : ComputableInPolyTime
        (fun q : (γ × (List ℕ × Bool)) × ℕ =>
          (w q.1.1).getD (q.2 * d2SlotWidth (N q.1.1) (S q.1.1)) false) encQ encBool :=
      bitsGetDWithInput hwx hbase false
    have hb1 : ComputableInPolyTime
        (fun q : (γ × (List ℕ × Bool)) × ℕ =>
          (w q.1.1).getD (q.2 * d2SlotWidth (N q.1.1) (S q.1.1) + 1) false) encQ encBool :=
      bitsGetDWithInput hwx (hbase.unary_add' (const 1)) false
    have hft := d2FirstTrue_pt hwx (hbase.unary_add' (const 2)) (hNx.unary_add' hk)
    have hbr1 : ComputableInPolyTime
        (fun q : (γ × (List ℕ × Bool)) × ℕ =>
          (d2FirstTrue (w q.1.1) (q.2 * d2SlotWidth (N q.1.1) (S q.1.1) + 2)
              (N q.1.1 + q.2)).elim
            (q.1.2.1 ++ [3], false)
            (fun j => (q.1.2.1 ++ [min 3 (q.1.2.1.getD j 0)], q.1.2.2))) encQ encSt := by
      have hnone : ComputableInPolyTime
          (fun q : (γ × (List ℕ × Bool)) × ℕ => (q.1.2.1 ++ [3], false)) encQ encSt :=
        ((listAppend encUnary).comp (hds.prod (const [3]))).prod (const false)
      have hsome : ComputableInPolyTime
          (fun p : ((γ × (List ℕ × Bool)) × ℕ) × ℕ =>
            (p.1.1.2.1 ++ [min 3 (p.1.1.2.1.getD p.2 0)], p.1.1.2.2))
          (encPair encQ encUnary) encSt := by
        have hget : ComputableInPolyTime
            (fun p : ((γ × (List ℕ × Bool)) × ℕ) × ℕ => p.1.1.2.1.getD p.2 0)
            (encPair encQ encUnary) encUnary :=
          listGetDWithInput (hds.comp (fst _ _)) (snd _ _) 0
        have hmin3 : ComputableInPolyTime
            (fun p : ((γ × (List ℕ × Bool)) × ℕ) × ℕ => min 3 (p.1.1.2.1.getD p.2 0))
            (encPair encQ encUnary) encUnary := by
          simpa only [Nat.min_def] using ite_decide (unary_le' (const 3) hget) (const 3) hget
        have hsing : ComputableInPolyTime
            (fun p : ((γ × (List ℕ × Bool)) × ℕ) × ℕ => [min 3 (p.1.1.2.1.getD p.2 0)])
            (encPair encQ encUnary) (encList encUnary) :=
          (cons encUnary).comp (hmin3.prod (const []))
        exact ((listAppend encUnary).comp ((hds.comp (fst _ _)).prod hsing)).prod
          (hok.comp (fst _ _))
      exact optionElimWithInput hft hnone hsome
    have hdIn : ComputableInPolyTime
        (fun q : (γ × (List ℕ × Bool)) × ℕ =>
          (List.range (N q.1.1 + q.2)).foldl (fun acc j =>
            if (w q.1.1).getD (q.2 * d2SlotWidth (N q.1.1) (S q.1.1) + 2 + j) false then
              max acc (q.1.2.1.getD j 0)
            else acc) 0) encQ encUnary := by
      have hfstep : ComputableInPolyTime
          (fun r : (((γ × (List ℕ × Bool)) × ℕ) × ℕ) × ℕ =>
            if (w r.1.1.1.1).getD (r.1.1.2 * d2SlotWidth (N r.1.1.1.1) (S r.1.1.1.1) + 2 + r.2)
                false then
              max r.1.2 (r.1.1.1.2.1.getD r.2 0)
            else r.1.2)
          (encPair (encPair encQ encUnary) encUnary) encUnary := by
        have hcond : ComputableInPolyTime
            (fun r : (((γ × (List ℕ × Bool)) × ℕ) × ℕ) × ℕ =>
              (w r.1.1.1.1).getD (r.1.1.2 * d2SlotWidth (N r.1.1.1.1) (S r.1.1.1.1) + 2 + r.2)
                false)
            (encPair (encPair encQ encUnary) encUnary) encBool :=
          bitsGetDWithInput (hwx.comp ((fst _ _).comp (fst _ _)))
            (((hbase.comp ((fst _ _).comp (fst _ _))).unary_add' (const 2)).unary_add' (snd _ _))
            false
        have hacc : ComputableInPolyTime
            (fun r : (((γ × (List ℕ × Bool)) × ℕ) × ℕ) × ℕ => r.1.2)
            (encPair (encPair encQ encUnary) encUnary) encUnary := (snd _ _).comp (fst _ _)
        have hget : ComputableInPolyTime
            (fun r : (((γ × (List ℕ × Bool)) × ℕ) × ℕ) × ℕ => r.1.1.1.2.1.getD r.2 0)
            (encPair (encPair encQ encUnary) encUnary) encUnary :=
          listGetDWithInput (hds.comp ((fst _ _).comp (fst _ _))) (snd _ _) 0
        have hmax : ComputableInPolyTime
            (fun r : (((γ × (List ℕ × Bool)) × ℕ) × ℕ) × ℕ =>
              max r.1.2 (r.1.1.1.2.1.getD r.2 0))
            (encPair (encPair encQ encUnary) encUnary) encUnary := by
          simpa only [Nat.max_def] using ite_decide (unary_le' hacc hget) hget hacc
        exact ite' hcond hmax hacc
      refine foldlWith (encA := encUnary) (encL := encList encUnary) (encP := encQ)
        (encB := encUnary) (par := id) (list := fun q => List.range (N q.1.1 + q.2))
        (init := fun _ => 0)
        (step := fun q acc j =>
          if (w q.1.1).getD (q.2 * d2SlotWidth (N q.1.1) (S q.1.1) + 2 + j) false then
            max acc (q.1.2.1.getD j 0)
          else acc)
        id' (range.comp (hNx.unary_add' hk)) (const 0) hfstep
        (B := fun q => (encList encUnary q.1.2.1).length)
        hds.polyBounded_length fun q k _ => ?_
      simp only [encUnary_apply, List.length_replicate]
      have hfold_le : ∀ (l : List ℕ) (init : ℕ), init ≤ (encList encUnary q.1.2.1).length →
          l.foldl (fun acc j =>
            if (w q.1.1).getD (q.2 * d2SlotWidth (N q.1.1) (S q.1.1) + 2 + j) false then
              max acc (q.1.2.1.getD j 0)
            else acc) init ≤ (encList encUnary q.1.2.1).length := by
        intro l
        induction l with
        | nil => intro init hi; exact hi
        | cons a as ih =>
          intro init hi
          rw [List.foldl_cons]
          apply ih
          split_ifs
          · refine max_le hi ?_
            by_cases ha : a < q.1.2.1.length
            · rw [List.getD_eq_getElem _ _ ha, length_encList]
              have hmem : 2 * (encUnary q.1.2.1[a]).length + 1 ∈
                  q.1.2.1.map fun b => 2 * (encUnary b).length + 1 :=
                List.mem_map.2 ⟨q.1.2.1[a], List.getElem_mem ha, rfl⟩
              have hle := List.le_sum_of_mem hmem
              simp only [encUnary_apply, List.length_replicate] at hle ⊢
              omega
            · rw [List.getD_eq_default _ _ (not_lt.1 ha)]; omega
          · exact hi
      exact hfold_le _ 0 (Nat.zero_le _)
    have hbr2 : ComputableInPolyTime
        (fun q : (γ × (List ℕ × Bool)) × ℕ =>
          let dIn := (List.range (N q.1.1 + q.2)).foldl (fun acc j =>
            if (w q.1.1).getD (q.2 * d2SlotWidth (N q.1.1) (S q.1.1) + 2 + j) false then
              max acc (q.1.2.1.getD j 0)
            else acc) 0
          (q.1.2.1 ++ [min 3 (dIn + 1)], q.1.2.2)) encQ encSt := by
      have hmin3 : ComputableInPolyTime
          (fun q : (γ × (List ℕ × Bool)) × ℕ =>
            min 3 (((List.range (N q.1.1 + q.2)).foldl (fun acc j =>
              if (w q.1.1).getD (q.2 * d2SlotWidth (N q.1.1) (S q.1.1) + 2 + j) false then
                max acc (q.1.2.1.getD j 0)
              else acc) 0) + 1)) encQ encUnary := by
        have hd1 := hdIn.unary_add' (const 1)
        simpa only [Nat.min_def] using ite_decide (unary_le' (const 3) hd1) (const 3) hd1
      have hsing : ComputableInPolyTime
          (fun q : (γ × (List ℕ × Bool)) × ℕ =>
            [min 3 (((List.range (N q.1.1 + q.2)).foldl (fun acc j =>
              if (w q.1.1).getD (q.2 * d2SlotWidth (N q.1.1) (S q.1.1) + 2 + j) false then
                max acc (q.1.2.1.getD j 0)
              else acc) 0) + 1)]) encQ (encList encUnary) :=
        (cons encUnary).comp (hmin3.prod (const []))
      exact ((listAppend encUnary).comp (hds.prod hsing)).prod hok
    have hbr3 : ComputableInPolyTime
        (fun q : (γ × (List ℕ × Bool)) × ℕ => (q.1.2.1 ++ [3], false)) encQ encSt :=
      ((listAppend encUnary).comp (hds.prod (const [3]))).prod (const false)
    have hite := ite' ((bool_not.comp' hb0).bool_and' (bool_not.comp' hb1)) hbr1
      (ite' (((bool_not.comp' hb0).bool_and' hb1).bool_or' (hb0.bool_and' (bool_not.comp' hb1)))
        hbr2 hbr3)
    refine hite.of_enc_eq fun q => ?_
    congr 1
    simp only [d2DepthStep_eq]
    split_ifs
    · cases d2FirstTrue (w q.1.1) (q.2 * d2SlotWidth (N q.1.1) (S q.1.1) + 2) (N q.1.1 + q.2) <;>
        rfl
    · rfl
    · rfl
  refine foldlWith (encA := encUnary) (encL := encList encUnary) (encP := encIn) (encB := encSt)
    (par := id) (list := fun x => List.range (g x))
    (init := fun x => (List.replicate (N x) 0, true))
    (step := fun x st k => d2DepthStep (N x) (S x) (w x) st k)
    id' (range.comp hg) hinit hstep
    (B := fun x => 2 * ((N x + g x) * 7) + 2)
    (((PolyBounded.const 2).mul (((polyBounded hN).add (polyBounded hg)).mul (.const 7))).add
      (.const 2))
    fun x k hk => ?_
  have hk_le : k ≤ g x := by simpa using hk
  have htake : (List.range (g x)).take k = List.range k := by
    rw [List.take_range, Nat.min_eq_left hk_le]
  rw [htake]
  change (encPair (encList encUnary) encBool (d2DepthsAndOk (N x) k (S x) (w x))).length ≤ _
  rw [length_encPair, encBool_apply, List.length_singleton]
  have hds_le : (encList encUnary (d2DepthsAndOk (N x) k (S x) (w x)).1).length ≤
      (N x + k) * 7 := by
    have h1 := length_encList_le encUnary (d2DepthsAndOk (N x) k (S x) (w x)).1 fun d hd => by
      simp only [encUnary_apply, List.length_replicate]
      exact d2DepthsAndOk_le_three (N x) k (S x) (w x) d hd
    rw [length_d2DepthsAndOk] at h1
    exact h1
  have hnk : (N x + k) * 7 ≤ (N x + g x) * 7 := Nat.mul_le_mul_right 7 (by omega)
  omega

private lemma validD2Cert_pt {γ : Type} {encIn : γ ↪ List Bool}
    {N g S : γ → ℕ} {w : γ → List Bool}
    (hN : ComputableInPolyTime N encIn encUnary)
    (hg : ComputableInPolyTime g encIn encUnary)
    (hS : ComputableInPolyTime S encIn encUnary)
    (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun x => validD2Cert (N x) (g x) (S x) (w x)) encIn encBool := by
  have hst := d2DepthsAndOk_pt hN hg hS hw
  have hft := d2FirstTrue_pt hw
    (hS.unary_mul' ((const 2).unary_add' (hN.unary_add' hS))) (hN.unary_add' hg)
  have hsome : ComputableInPolyTime
      (fun p : γ × ℕ =>
        (d2DepthsAndOk (N p.1) (g p.1) (S p.1) (w p.1)).2 &&
          decide ((d2DepthsAndOk (N p.1) (g p.1) (S p.1) (w p.1)).1.getD p.2 3 ≤ 2))
      (encPair encIn encUnary) encBool := by
    have hst1 := hst.comp (fst encIn encUnary)
    have hget : ComputableInPolyTime
        (fun p : γ × ℕ => (d2DepthsAndOk (N p.1) (g p.1) (S p.1) (w p.1)).1.getD p.2 3)
        (encPair encIn encUnary) encUnary :=
      listGetDWithInput ((fst _ _).comp hst1) (snd _ _) 3
    exact ((snd _ _).comp hst1).bool_and' (unary_le' hget (const 2))
  refine (optionElimWithInput
    (body := fun x out =>
      (d2DepthsAndOk (N x) (g x) (S x) (w x)).2 &&
        decide ((d2DepthsAndOk (N x) (g x) (S x) (w x)).1.getD out 3 ≤ 2))
    hft (const false) hsome).of_enc_eq fun x => ?_
  congr 1
  simp only [validD2Cert_eq, d2SlotWidth_eq]
  cases d2FirstTrue (w x) (S x * (2 + (N x + S x))) (N x + g x) <;> rfl

private lemma d2EvalWires_pt {γ : Type} {encIn : γ ↪ List Bool}
    {N g S : γ → ℕ} {w inp : γ → List Bool}
    (hN : ComputableInPolyTime N encIn encUnary)
    (hg : ComputableInPolyTime g encIn encUnary)
    (hS : ComputableInPolyTime S encIn encUnary)
    (hw : ComputableInPolyTime w encIn encBits)
    (hinp : ComputableInPolyTime inp encIn encBits) :
    ComputableInPolyTime (fun x => d2EvalWires (N x) (g x) (S x) (w x) (inp x)) encIn encBits := by
  simp only [d2EvalWires_eq]
  have hinit : ComputableInPolyTime
      (fun x => (List.range (N x)).map fun i => (inp x).getD i false) encIn encBits :=
    (bits_encList_polyTime encBool).2.comp
      (mapWithInput (range.comp hN) (bitsGetDWithInput (hinp.comp (fst _ _)) (snd _ _) false))
  have hstep : ComputableInPolyTime
      (fun q : (γ × List Bool) × ℕ =>
        d2EvalStep (N q.1.1) (S q.1.1) (w q.1.1) q.1.2 q.2)
      (encPair (encPair encIn encBits) encUnary) encBits := by
    let encQ := encPair (encPair encIn encBits) encUnary
    have hx : ComputableInPolyTime (fun q : (γ × List Bool) × ℕ => q.1.1) encQ encIn :=
      (fst _ _).comp (fst _ _)
    have hvals : ComputableInPolyTime (fun q : (γ × List Bool) × ℕ => q.1.2) encQ encBits :=
      (snd _ _).comp (fst _ _)
    have hk : ComputableInPolyTime (fun q : (γ × List Bool) × ℕ => q.2) encQ encUnary := snd _ _
    have hNx := hN.comp hx
    have hSx := hS.comp hx
    have hwx := hw.comp hx
    have hbase : ComputableInPolyTime
        (fun q : (γ × List Bool) × ℕ => q.2 * d2SlotWidth (N q.1.1) (S q.1.1)) encQ encUnary :=
      hk.unary_mul' ((const 2).unary_add' (hNx.unary_add' hSx))
    have hb0 : ComputableInPolyTime
        (fun q : (γ × List Bool) × ℕ =>
          (w q.1.1).getD (q.2 * d2SlotWidth (N q.1.1) (S q.1.1)) false) encQ encBool :=
      bitsGetDWithInput hwx hbase false
    have hb1 : ComputableInPolyTime
        (fun q : (γ × List Bool) × ℕ =>
          (w q.1.1).getD (q.2 * d2SlotWidth (N q.1.1) (S q.1.1) + 1) false) encQ encBool :=
      bitsGetDWithInput hwx (hbase.unary_add' (const 1)) false
    have hft := d2FirstTrue_pt hwx (hbase.unary_add' (const 2)) (hNx.unary_add' hk)
    have hv1 : ComputableInPolyTime
        (fun q : (γ × List Bool) × ℕ =>
          (d2FirstTrue (w q.1.1) (q.2 * d2SlotWidth (N q.1.1) (S q.1.1) + 2)
              (N q.1.1 + q.2)).elim
            false (fun j => !(q.1.2.getD j false))) encQ encBool :=
      optionElimWithInput hft (const false)
        (bool_not.comp' (bitsGetDWithInput (hvals.comp (fst _ _)) (snd _ _) false))
    have hmask : ComputableInPolyTime
        (fun p : ((γ × List Bool) × ℕ) × ℕ =>
          (w p.1.1.1).getD (p.1.2 * d2SlotWidth (N p.1.1.1) (S p.1.1.1) + 2 + p.2) false)
        (encPair encQ encUnary) encBool :=
      bitsGetDWithInput (hwx.comp (fst _ _))
        (((hbase.comp (fst _ _)).unary_add' (const 2)).unary_add' (snd _ _)) false
    have hvget : ComputableInPolyTime
        (fun p : ((γ × List Bool) × ℕ) × ℕ => p.1.1.2.getD p.2 false)
        (encPair encQ encUnary) encBool :=
      bitsGetDWithInput (hvals.comp (fst _ _)) (snd _ _) false
    have hv2 : ComputableInPolyTime
        (fun q : (γ × List Bool) × ℕ =>
          (List.range (N q.1.1 + q.2)).all fun j =>
            !(w q.1.1).getD (q.2 * d2SlotWidth (N q.1.1) (S q.1.1) + 2 + j) false ||
              q.1.2.getD j false) encQ encBool :=
      allWithInput (range.comp (hNx.unary_add' hk)) ((bool_not.comp' hmask).bool_or' hvget)
    have hv3 : ComputableInPolyTime
        (fun q : (γ × List Bool) × ℕ =>
          (List.range (N q.1.1 + q.2)).any fun j =>
            (w q.1.1).getD (q.2 * d2SlotWidth (N q.1.1) (S q.1.1) + 2 + j) false &&
              q.1.2.getD j false) encQ encBool :=
      anyWithInput (range.comp (hNx.unary_add' hk)) (hmask.bool_and' hvget)
    have hval := ite' ((bool_not.comp' hb0).bool_and' (bool_not.comp' hb1)) hv1
      (ite' ((bool_not.comp' hb0).bool_and' hb1) hv2
        (ite' (hb0.bool_and' (bool_not.comp' hb1)) hv3 (const false)))
    have hsing : ComputableInPolyTime
        (fun q : (γ × List Bool) × ℕ =>
          [if !((w q.1.1).getD (q.2 * d2SlotWidth (N q.1.1) (S q.1.1)) false) &&
              !((w q.1.1).getD (q.2 * d2SlotWidth (N q.1.1) (S q.1.1) + 1) false) then
            (d2FirstTrue (w q.1.1) (q.2 * d2SlotWidth (N q.1.1) (S q.1.1) + 2)
                (N q.1.1 + q.2)).elim false (fun j => !(q.1.2.getD j false))
          else if !((w q.1.1).getD (q.2 * d2SlotWidth (N q.1.1) (S q.1.1)) false) &&
              (w q.1.1).getD (q.2 * d2SlotWidth (N q.1.1) (S q.1.1) + 1) false then
            (List.range (N q.1.1 + q.2)).all fun j =>
              !(w q.1.1).getD (q.2 * d2SlotWidth (N q.1.1) (S q.1.1) + 2 + j) false ||
                q.1.2.getD j false
          else if (w q.1.1).getD (q.2 * d2SlotWidth (N q.1.1) (S q.1.1)) false &&
              !((w q.1.1).getD (q.2 * d2SlotWidth (N q.1.1) (S q.1.1) + 1) false) then
            (List.range (N q.1.1 + q.2)).any fun j =>
              (w q.1.1).getD (q.2 * d2SlotWidth (N q.1.1) (S q.1.1) + 2 + j) false &&
                q.1.2.getD j false
          else false]) encQ encBits :=
      hval.of_enc_eq fun _ => rfl
    refine (bitsAppend hvals hsing).of_enc_eq fun q => ?_
    congr 1
    simp only [d2EvalStep_eq]
    congr 2
    split_ifs
    · cases d2FirstTrue (w q.1.1) (q.2 * d2SlotWidth (N q.1.1) (S q.1.1) + 2) (N q.1.1 + q.2) <;>
        rfl
    · rfl
    · rfl
    · rfl
  refine foldlWith (encA := encUnary) (encL := encList encUnary) (encP := encIn) (encB := encBits)
    (par := id) (list := fun x => List.range (g x))
    (init := fun x => (List.range (N x)).map fun i => (inp x).getD i false)
    (step := fun x vals k => d2EvalStep (N x) (S x) (w x) vals k)
    id' (range.comp hg) hinit hstep
    (B := fun x => N x + g x) ((polyBounded hN).add (polyBounded hg)) fun x k hk => ?_
  have hk_le : k ≤ g x := by simpa using hk
  have htake : (List.range (g x)).take k = List.range k := by
    rw [List.take_range, Nat.min_eq_left hk_le]
  rw [htake]
  change (d2EvalWires (N x) k (S x) (w x) (inp x)).length ≤ N x + g x
  rw [length_d2EvalWires]
  omega

private lemma evalD2Cert_pt {γ : Type} {encIn : γ ↪ List Bool}
    {N g S : γ → ℕ} {w inp : γ → List Bool}
    (hN : ComputableInPolyTime N encIn encUnary)
    (hg : ComputableInPolyTime g encIn encUnary)
    (hS : ComputableInPolyTime S encIn encUnary)
    (hw : ComputableInPolyTime w encIn encBits)
    (hinp : ComputableInPolyTime inp encIn encBits) :
    ComputableInPolyTime (fun x => evalD2Cert (N x) (g x) (S x) (w x) (inp x)) encIn encBool := by
  have hvals := d2EvalWires_pt hN hg hS hw hinp
  have hft := d2FirstTrue_pt hw
    (hS.unary_mul' ((const 2).unary_add' (hN.unary_add' hS))) (hN.unary_add' hg)
  have hbody : ComputableInPolyTime
      (fun p : γ × ℕ => (d2EvalWires (N p.1) (g p.1) (S p.1) (w p.1) (inp p.1)).getD p.2 false)
      (encPair encIn encUnary) encBool :=
    bitsGetDWithInput (hvals.comp (fst encIn encUnary)) (snd encIn encUnary) false
  refine (optionElimWithInput
    (body := fun x out => (d2EvalWires (N x) (g x) (S x) (w x) (inp x)).getD out false)
    hft (const false) hbody).of_enc_eq fun x => ?_
  congr 1
  simp only [evalD2Cert_eq, d2SlotWidth_eq]
  cases d2FirstTrue (w x) (S x * (2 + (N x + S x))) (N x + g x) <;> rfl

/-- Polynomial-time computability of `boundedNMCSPDepthTwoSearch` in the unary budget `K`. -/
theorem computableInPolyTime_boundedNMCSPDepthTwoSearch {γ : Type} {encIn : γ ↪ List Bool}
    {T : γ → List Bool} {S K : γ → ℕ}
    (hT : ComputableInPolyTime T encIn encBits)
    (hS : ComputableInPolyTime S encIn encUnary)
    (hK : ComputableInPolyTime K encIn encUnary) :
    ComputableInPolyTime (fun a => boundedNMCSPDepthTwoSearch (T a) (S a) (K a)) encIn encBool := by
  let n (a : γ) : ℕ := Nat.log 2 (T a).length
  let logK (a : γ) : ℕ := Nat.log 2 (K a)
  let mMax (a : γ) : ℕ := min (S a) (logK a)
  have hn : ComputableInPolyTime n encIn encUnary :=
    binary_log_two.comp (unary_to_binary.comp (length_bits.comp hT))
  have hlogK : ComputableInPolyTime logK encIn encUnary :=
    binary_log_two.comp (unary_to_binary.comp hK)
  have hmMax : ComputableInPolyTime mMax encIn encUnary := by
    change ComputableInPolyTime (fun a => min (S a) (logK a)) encIn encUnary
    simpa only [Nat.min_def] using ite_decide (unary_le' hS hlogK) hS hlogK
  obtain ⟨c_K, d_K, hK_len⟩ := hK.polyBounded_length.exists_le
  simp only [encUnary_apply, List.length_replicate] at hK_len
  obtain ⟨c_T, d_T, hT_len⟩ := hT.polyBounded_length.exists_le
  simp only [encBits_apply] at hT_len
  let sizeK (L : ℕ) : ℕ := 2 * (c_K * (L + 1) ^ d_K + 1) ^ 2
  have hsizeK : PolynomiallyBounded sizeK := by unfold sizeK; fun_prop
  let sizeT (L : ℕ) : ℕ := 2 * (c_T * (L + 1) ^ d_T + 1) ^ 2
  have hsizeT : PolynomiallyBounded sizeT := by unfold sizeT; fun_prop
  let enc1 := encPair encIn encUnary
  let enc2 := encPair enc1 encUnary
  let enc3 := encPair enc2 encBits
  let enc4 := encPair enc3 encBits
  have hm_cap : ComputableInPolyTime
      (fun r : (((γ × ℕ) × ℕ) × List Bool) × List Bool => min r.1.1.1.2 (logK r.1.1.1.1))
      enc4 encUnary := by
    have h1 : ComputableInPolyTime
        (fun r : (((γ × ℕ) × ℕ) × List Bool) × List Bool => r.1.1.1.2) enc4 encUnary :=
      (snd encIn encUnary).comp
        ((fst enc1 encUnary).comp ((fst enc2 encBits).comp (fst enc3 encBits)))
    have h2 : ComputableInPolyTime
        (fun r : (((γ × ℕ) × ℕ) × List Bool) × List Bool => logK r.1.1.1.1) enc4 encUnary :=
      hlogK.comp ((fst encIn encUnary).comp
        ((fst enc1 encUnary).comp ((fst enc2 encBits).comp (fst enc3 encBits))))
    simpa only [Nat.min_def] using ite_decide (unary_le' h1 h2) h1 h2
  have henumY : ComputableInPolyTime
      (fun r : (((γ × ℕ) × ℕ) × List Bool) × List Bool =>
        BitString.enumList (min r.1.1.1.2 (logK r.1.1.1.1))) enc4 (encList encBits) := by
    refine bitsEnumList hm_cap hsizeK fun r => ?_
    have hlen_a : (encIn r.1.1.1.1).length ≤ (enc4 r).length :=
      (length_le_encPair_left _ _ _).trans
        ((length_le_encPair_left _ _ _).trans
          ((length_le_encPair_left _ _ _).trans (length_le_encPair_left _ _ _)))
    have hKa : K r.1.1.1.1 + 1 ≤ c_K * ((enc4 r).length + 1) ^ d_K + 1 :=
      Nat.add_le_add_right ((hK_len r.1.1.1.1).trans (by gcongr)) 1
    calc 2 ^ min r.1.1.1.2 (logK r.1.1.1.1) * (2 * min r.1.1.1.2 (logK r.1.1.1.1) + 1)
        ≤ 2 * (K r.1.1.1.1 + 1) ^ 2 := two_pow_mul_le_of_le_log_d2 (Nat.min_le_right _ _)
      _ ≤ sizeK (enc4 r).length := by unfold sizeK; gcongr
  have hevalY : ComputableInPolyTime
      (fun q : ((((γ × ℕ) × ℕ) × List Bool) × List Bool) × List Bool =>
        evalD2Cert (n q.1.1.1.1.1 + q.1.1.1.1.2) q.1.1.1.2 (S q.1.1.1.1.1) q.1.1.2
          (q.1.2 ++ q.2))
      (encPair enc4 encBits) encBool := by
    let p4 := fst enc4 encBits
    let p3 := (fst enc3 encBits).comp p4
    let p2 := (fst enc2 encBits).comp p3
    let p1 := (fst enc1 encUnary).comp p2
    have h_a : ComputableInPolyTime
        (fun q : ((((γ × ℕ) × ℕ) × List Bool) × List Bool) × List Bool => q.1.1.1.1.1)
        (encPair enc4 encBits) encIn := (fst encIn encUnary).comp p1
    have h_m : ComputableInPolyTime
        (fun q : ((((γ × ℕ) × ℕ) × List Bool) × List Bool) × List Bool => q.1.1.1.1.2)
        (encPair enc4 encBits) encUnary := (snd encIn encUnary).comp p1
    have h_g : ComputableInPolyTime
        (fun q : ((((γ × ℕ) × ℕ) × List Bool) × List Bool) × List Bool => q.1.1.1.2)
        (encPair enc4 encBits) encUnary := (snd enc1 encUnary).comp p2
    have h_u : ComputableInPolyTime
        (fun q : ((((γ × ℕ) × ℕ) × List Bool) × List Bool) × List Bool => q.1.1.2)
        (encPair enc4 encBits) encBits := (snd enc2 encBits).comp p3
    have h_xy : ComputableInPolyTime
        (fun q : ((((γ × ℕ) × ℕ) × List Bool) × List Bool) × List Bool => q.1.2 ++ q.2)
        (encPair enc4 encBits) encBits := bitsAppend ((snd enc3 encBits).comp p4) (snd enc4 encBits)
    exact evalD2Cert_pt ((hn.comp h_a).unary_add' h_m) h_g (hS.comp h_a) h_u h_xy
  have hcheckX : ComputableInPolyTime
      (fun r : (((γ × ℕ) × ℕ) × List Bool) × List Bool =>
        MCSP.tableValue (T r.1.1.1.1) r.2 ==
          (BitString.enumList (min r.1.1.1.2 (logK r.1.1.1.1))).any fun y =>
            evalD2Cert (n r.1.1.1.1 + r.1.1.1.2) r.1.1.2 (S r.1.1.1.1) r.1.2 (r.2 ++ y))
      enc4 encBool := by
    have h_a : ComputableInPolyTime
        (fun r : (((γ × ℕ) × ℕ) × List Bool) × List Bool => r.1.1.1.1) enc4 encIn :=
      (fst encIn encUnary).comp
        ((fst enc1 encUnary).comp ((fst enc2 encBits).comp (fst enc3 encBits)))
    have htv : ComputableInPolyTime
        (fun r : (((γ × ℕ) × ℕ) × List Bool) × List Bool => MCSP.tableValue (T r.1.1.1.1) r.2)
        enc4 encBool :=
      MCSP.computableInPolyTime_tableValue.comp ((hT.comp h_a).prod (snd _ _))
    exact htv.beq (anyWithInput henumY hevalY)
  have henumX : ComputableInPolyTime
      (fun p : ((γ × ℕ) × ℕ) × List Bool => BitString.enumList (n p.1.1.1))
      enc3 (encList encBits) := by
    have h_a : ComputableInPolyTime (fun p : ((γ × ℕ) × ℕ) × List Bool => p.1.1.1) enc3 encIn :=
      (fst encIn encUnary).comp ((fst enc1 encUnary).comp (fst enc2 encBits))
    refine bitsEnumList (hn.comp h_a) hsizeT fun p => ?_
    have hlen_a : (encIn p.1.1.1).length ≤ (enc3 p).length :=
      (length_le_encPair_left _ _ _).trans
        ((length_le_encPair_left _ _ _).trans (length_le_encPair_left _ _ _))
    have hTa : (T p.1.1.1).length + 1 ≤ c_T * ((enc3 p).length + 1) ^ d_T + 1 :=
      Nat.add_le_add_right ((hT_len p.1.1.1).trans (by gcongr)) 1
    calc 2 ^ n p.1.1.1 * (2 * n p.1.1.1 + 1)
        ≤ 2 * ((T p.1.1.1).length + 1) ^ 2 := two_pow_mul_le_of_le_log_d2 le_rfl
      _ ≤ sizeT (enc3 p).length := by unfold sizeT; gcongr
  have hcheckU : ComputableInPolyTime
      (fun p : ((γ × ℕ) × ℕ) × List Bool =>
        validD2Cert (n p.1.1.1 + p.1.1.2) p.1.2 (S p.1.1.1) p.2 &&
        (BitString.enumList (n p.1.1.1)).all fun x =>
          MCSP.tableValue (T p.1.1.1) x ==
            (BitString.enumList (min p.1.1.2 (logK p.1.1.1))).any fun y =>
              evalD2Cert (n p.1.1.1 + p.1.1.2) p.1.2 (S p.1.1.1) p.2 (x ++ y))
      enc3 encBool := by
    have h_a : ComputableInPolyTime (fun p : ((γ × ℕ) × ℕ) × List Bool => p.1.1.1) enc3 encIn :=
      (fst encIn encUnary).comp ((fst enc1 encUnary).comp (fst enc2 encBits))
    have h_m : ComputableInPolyTime (fun p : ((γ × ℕ) × ℕ) × List Bool => p.1.1.2) enc3 encUnary :=
      (snd encIn encUnary).comp ((fst enc1 encUnary).comp (fst enc2 encBits))
    have h_g : ComputableInPolyTime (fun p : ((γ × ℕ) × ℕ) × List Bool => p.1.2) enc3 encUnary :=
      (snd enc1 encUnary).comp (fst enc2 encBits)
    have hval := validD2Cert_pt ((hn.comp h_a).unary_add' h_m) h_g (hS.comp h_a) (snd _ _)
    exact hval.bool_and' (allWithInput henumX hcheckX)
  have hcLen : ComputableInPolyTime
      (fun p : (γ × ℕ) × ℕ => min (d2CertLen (n p.1.1 + p.1.2) (S p.1.1)) (logK p.1.1))
      enc2 encUnary := by
    have h_a : ComputableInPolyTime (fun p : (γ × ℕ) × ℕ => p.1.1) enc2 encIn :=
      (fst _ _).comp (fst _ _)
    have hcert : ComputableInPolyTime
        (fun p : (γ × ℕ) × ℕ => d2CertLen (n p.1.1 + p.1.2) (S p.1.1)) enc2 encUnary := by
      have hnm : ComputableInPolyTime (fun p : (γ × ℕ) × ℕ => n p.1.1 + p.1.2) enc2 encUnary :=
        (hn.comp h_a).unary_add' ((snd _ _).comp (fst _ _))
      have hSp := hS.comp h_a
      have hns := hnm.unary_add' hSp
      simp only [d2CertLen_eq, d2SlotWidth_eq]
      exact (hSp.unary_mul' ((const 2).unary_add' hns)).unary_add' hns
    have hlk : ComputableInPolyTime (fun p : (γ × ℕ) × ℕ => logK p.1.1) enc2 encUnary :=
      hlogK.comp h_a
    simpa only [Nat.min_def] using ite_decide (unary_le' hcert hlk) hcert hlk
  have henumU : ComputableInPolyTime
      (fun p : (γ × ℕ) × ℕ =>
        BitString.enumList (min (d2CertLen (n p.1.1 + p.1.2) (S p.1.1)) (logK p.1.1)))
      enc2 (encList encBits) := by
    refine bitsEnumList hcLen hsizeK fun p => ?_
    have hlen_a : (encIn p.1.1).length ≤ (enc2 p).length :=
      (length_le_encPair_left _ _ _).trans (length_le_encPair_left _ _ _)
    have hKa : K p.1.1 + 1 ≤ c_K * ((enc2 p).length + 1) ^ d_K + 1 :=
      Nat.add_le_add_right ((hK_len p.1.1).trans (by gcongr)) 1
    calc 2 ^ min (d2CertLen (n p.1.1 + p.1.2) (S p.1.1)) (logK p.1.1) *
          (2 * min (d2CertLen (n p.1.1 + p.1.2) (S p.1.1)) (logK p.1.1) + 1)
        ≤ 2 * (K p.1.1 + 1) ^ 2 := two_pow_mul_le_of_le_log_d2 (Nat.min_le_right _ _)
      _ ≤ sizeK (enc2 p).length := by unfold sizeK; gcongr
  have hcheckG : ComputableInPolyTime
      (fun p : (γ × ℕ) × ℕ =>
        (BitString.enumList (min (d2CertLen (n p.1.1 + p.1.2) (S p.1.1)) (logK p.1.1))).any
          fun u =>
            validD2Cert (n p.1.1 + p.1.2) p.2 (S p.1.1) u &&
            (BitString.enumList (n p.1.1)).all fun x =>
              MCSP.tableValue (T p.1.1) x ==
                (BitString.enumList (min p.1.2 (logK p.1.1))).any fun y =>
                  evalD2Cert (n p.1.1 + p.1.2) p.2 (S p.1.1) u (x ++ y))
      (encPair enc1 encUnary) encBool :=
    anyWithInput henumU hcheckU
  have hinner : ComputableInPolyTime
      (fun q : γ × ℕ =>
        (List.range (mMax q.1 + 1)).any fun g =>
          (BitString.enumList (min (d2CertLen (n q.1 + q.2) (S q.1)) (logK q.1))).any fun u =>
            validD2Cert (n q.1 + q.2) g (S q.1) u &&
            (BitString.enumList (n q.1)).all fun x =>
              MCSP.tableValue (T q.1) x ==
                (BitString.enumList (min q.2 (logK q.1))).any fun y =>
                  evalD2Cert (n q.1 + q.2) g (S q.1) u (x ++ y))
      (encPair encIn encUnary) encBool :=
    anyWithInput (range.comp ((hmMax.comp (fst encIn encUnary)).unary_add' (const 1))) hcheckG
  have hmain := anyWithInput
    (test := fun a m =>
      (List.range (mMax a + 1)).any fun g =>
        (BitString.enumList (min (d2CertLen (n a + m) (S a)) (logK a))).any fun u =>
          validD2Cert (n a + m) g (S a) u &&
          (BitString.enumList (n a)).all fun x =>
            MCSP.tableValue (T a) x ==
              (BitString.enumList (min m (logK a))).any fun y =>
                evalD2Cert (n a + m) g (S a) u (x ++ y))
    (range.comp (hmMax.unary_add' (const 1))) hinner
  refine hmain.of_enc_eq fun a => ?_
  congr 1
  unfold boundedNMCSPDepthTwoSearch
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true]
  refine exists_congr fun m => and_congr_right fun hm => ?_
  have hm_le : m ≤ logK a := by
    have hlt := List.mem_range.1 hm
    dsimp only [logK]
    omega
  simp only [Nat.min_eq_left hm_le]
  exact Iff.rfl

end DepthTwoPolyTime

end Papers.toc_v013a004
