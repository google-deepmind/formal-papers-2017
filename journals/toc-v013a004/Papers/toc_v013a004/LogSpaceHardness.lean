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

public import Papers.toc_v013a004.PolyTimeHardness
import Papers.toc_v013a004.SmallSpacePadding
import CslibFrontier.Computability.Circuit.Boolean.Advice
import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
import CslibFrontier.Computability.Circuit.Boolean.Substitution
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.Nondeterministic
import CslibFrontier.Computability.Complexity.Classes.Inclusions
import CslibFrontier.Computability.Complexity.Classes.Space.Closure
import CslibFrontier.Computability.MCSP.NP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Foundations.Data.Nat.Bits
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Logspace Hardness Consequences for MCSP (Section 4.1)

This module proves the structural complexity consequences of logspace hardness of `MCSP` from
Sections 1 and 4.1 of Murray and Williams (2017):

* **Corollary 4.2** (in full sparse-`NP` generality): if every sparse language in `NP` reduces in
  logspace to `MCSP`, then `PSPACE ⊆ P/poly → NEXP = PSPACE`.
* **Theorem 1.7**: if `MCSP` is `NP`-hard under logspace reductions, then `PSPACE ≠ ZPP`.

## Main results

* `Papers.«toc-v013a004».corollary_4_2_sparse_logspace_hardness`: Corollary 4.2 in full
  sparse-`NP` generality (`PSPACE ⊆ P/poly → NEXP = PSPACE`).
* `Papers.«toc-v013a004».corollary_4_2_logspace_hardness`: Corollary 4.2 from logspace
  `NP`-hardness of `MCSP`.
* `Papers.«toc-v013a004».theorem_1_7_logspace_hardness`: Theorem 1.7 (`PSPACE ≠ ZPP`).
-/

public section

namespace Papers.toc_v013a004

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Cslib.MCSP
open Turing Turing.MultiTapeTM

/-! ### Factored `PSPACE` oracle, capped-threshold, and certificate-verification lemmas -/

private theorem logSpace_pad_tableBit_ps
    {f : ℕ → ℕ} (hf : ComputableInPolyTime f encUnary encUnary)
    {R : List Bool → MCSP.Instance} (hR_tab_ls : ComputableInLogSpace
      (fun w => List.ofFn (R w).table) encBits encBits) :
    ComputableInPolySpace
      (fun p : List Bool × ℕ =>
        (List.ofFn (R (frame p.1 ++ List.replicate (2 ^ f p.1.length) true)).table).getD
          p.2 false)
      (encPair encBits encNat) encBool :=
  exists_polySpace_from_padPair_logSpace hf
    (computableInLogSpace_bitsGetD.comp'
      ((hR_tab_ls.comp' (ComputableInLogSpace.fst encBits encUnary)).pair
        (ComputableInLogSpace.snd encBits encUnary)))
    ((PolyBounded.const 1).mono fun _ => by simp [encBool_apply])

private theorem logSpace_pad_circuit_bound
    {f : ℕ → ℕ} {m_bound : ℕ → ℕ} {R : List Bool → MCSP.Instance}
    (hPSPACE : PSPACE encBits ⊆ PPolyOn encBits)
    (hbit_ps : ComputableInPolySpace
      (fun p : List Bool × ℕ =>
        (List.ofFn (R (frame p.1 ++ List.replicate (2 ^ f p.1.length) true)).table).getD
          p.2 false)
      (encPair encBits encNat) encBool)
    (harity : ∀ x : List Bool,
      (R (frame x ++ List.replicate (2 ^ f x.length) true)).arity ≤ m_bound x.length) :
    ∃ c_M d_M, ∀ x : List Bool,
      complexity interpretation
        (single (R (frame x ++ List.replicate (2 ^ f x.length) true)).function) ≤
        c_M * (2 * x.length + 1 + m_bound x.length + 1) ^ d_M + 2 := by
  let z (x : List Bool) : List Bool := frame x ++ List.replicate (2 ^ f x.length) true
  let L_bit : Set (List Bool × List Bool) :=
    {q : List Bool × List Bool | (List.ofFn (R (z q.1)).table).getD (ofBits q.2) false = true}
  have hL_bit_PSPACE : L_bit ∈ PSPACE (encPair encBits encBits) := by
    have harg : ComputableInPolySpace (fun q : List Bool × List Bool => (q.1, ofBits q.2))
        (encPair encBits encBits) (encPair encBits encNat) :=
      ComputableInPolySpace.of_polyTime
        ((ComputableInPolyTime.fst encBits encBits).prod
          (ComputableInPolyTime.bitsToNat.comp (ComputableInPolyTime.snd encBits encBits)))
    exact mem_PSPACE.2 ⟨_, hbit_ps.comp harg, fun _ => Iff.rfl⟩
  have hL_bit_PPoly : L_bit ∈ PPolyOn (encPair encBits encBits) := by
    let decPair (w : List Bool) : List Bool × List Bool := (unframe w, dropFrame w)
    have hpre_PS : decPair ⁻¹' L_bit ∈ PSPACE encBits :=
      PolyTimeReducible.mem_PSPACE
        ⟨decPair, ComputableInPolyTime.unframe.prod ComputableInPolyTime.dropFrame,
          fun _ => Iff.rfl⟩ hL_bit_PSPACE
    obtain ⟨M, hM_PPoly, hM⟩ := mem_PPolyOn.1 (hPSPACE hpre_PS)
    exact mem_PPolyOn.2 ⟨M, hM_PPoly, fun p => by
      simpa [decPair] using hM (encPair encBits encBits p)⟩
  obtain ⟨M, hM_PPoly, hM⟩ := mem_PPolyOn.1 hL_bit_PPoly
  obtain ⟨c_M, d_M, hM_size⟩ := polynomiallyBounded_iff_le.mp (mem_PPoly.1 hM_PPoly)
  refine ⟨c_M, d_M, fun x => ?_⟩
  let a_frame : Fin (frame x).length → Bool := fun j => (frame x)[j]
  have ha_frame : List.ofFn a_frame = frame x := List.ofFn_getElem
  have hslice : (R (z x)).function =
      fun y => M.slice ((frame x).length + (R (z x)).arity)
        (substitute (prependInputs a_frame) y) := by
    funext y
    have hMx := hM (x, List.ofFn y)
    rw [encPair_apply, encBits_apply] at hMx
    have hval : (List.ofFn (R (z x)).table).getD (ofBits (List.ofFn y)) false =
        (R (z x)).function y := by
      rw [ofBits_ofFn_eq_equivFin y, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      simp [(BitString.equivFin _ y).isLt]
      rfl
    rw [Bool.eq_iff_iff, ← hval, Language.slice_eq_true_iff,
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

private theorem logSpace_pad_cap_ps
    {f : ℕ → ℕ} (hf : ComputableInPolyTime f encUnary encUnary)
    {s_bound : ℕ → ℕ} (hs_bound_pt : ComputableInPolyTime s_bound encUnary encUnary)
    {R : List Bool → MCSP.Instance}
    (hR_thresh_ls : ComputableInLogSpace (fun w => (R w).threshold) encBits encNat) :
    ComputableInPolySpace
      (fun x : List Bool =>
        min (s_bound x.length) (R (frame x ++ List.replicate (2 ^ f x.length) true)).threshold)
      encBits encUnary := by
  let z (x : List Bool) : List Bool := frame x ++ List.replicate (2 ^ f x.length) true
  have hs_bound_x : ComputableInPolyTime (fun x : List Bool => s_bound x.length)
      encBits encUnary :=
    hs_bound_pt.comp ComputableInPolyTime.length_bits
  have hs_bound_succ_x : ComputableInPolyTime (fun x : List Bool => s_bound x.length + 1)
      encBits encUnary :=
    hs_bound_x.unary_add' (.const 1)
  have hR_thr_bits_ls : ComputableInLogSpace (fun w : List Bool => (R w).threshold.bits)
      encBits encBits := hR_thresh_ls.congr fun w => by simp [encBits_apply, encNat_apply]
  let isLarge (x : List Bool) : Bool :=
    !((R (z x)).threshold.bits.drop (s_bound x.length + 1)).isEmpty
  let shortBits (x : List Bool) : List Bool :=
    (R (z x)).threshold.bits.take (s_bound x.length + 1)
  have hisLarge_ps : ComputableInPolySpace isLarge encBits encBool :=
    exists_polySpace_from_padWithUnary_logSpace hf hs_bound_succ_x
      (ComputableInLogSpace.bool_not
        ((ComputableInLogSpace.of_isEmpty (f := List.isEmpty) fun _ => rfl).comp'
          (ComputableInLogSpace.bitsDrop'
            (hR_thr_bits_ls.comp' (ComputableInLogSpace.fst encBits encUnary))
            (ComputableInLogSpace.snd encBits encUnary))))
      ((PolyBounded.const 1).mono fun _ => by simp [encBool_apply])
  have hshortBits_ps : ComputableInPolySpace shortBits encBits encBits :=
    exists_polySpace_from_padWithUnary_logSpace hf hs_bound_succ_x
      (ComputableInLogSpace.bitsTake'
        (hR_thr_bits_ls.comp' (ComputableInLogSpace.fst encBits encUnary))
        (ComputableInLogSpace.snd encBits encUnary))
      (hs_bound_succ_x.polyBounded_length.mono fun x => by
        simp [encBits_apply, encUnary_apply])
  have hcapFn_eq (x : List Bool) :
      min (s_bound x.length) (R (z x)).threshold =
        if isLarge x then s_bound x.length
        else min (s_bound x.length) (ofBits (shortBits x)) := by
    set kb := s_bound x.length
    set m := (R (z x)).threshold
    by_cases hlg : (m.bits.drop (kb + 1)).isEmpty
    · have hlen_le : m.bits.length ≤ kb + 1 :=
        List.drop_eq_nil_iff.mp (List.isEmpty_iff.mp hlg)
      have htake : shortBits x = m.bits := List.take_of_length_le hlen_le
      simp only [isLarge, hlg, Bool.not_true, Bool.false_eq_true, ↓reduceIte, htake, m, kb]
      rw [ofBits, Nat.foldr_bit_bits]
    · have hlt : kb + 1 < m.bits.length := by
        by_contra hge
        have hle : m.bits.length ≤ kb + 1 := Nat.le_of_not_lt hge
        exact hlg (by simp [List.drop_eq_nil_iff.mpr hle])
      have hsz : kb + 2 ≤ m.size := by rw [← Nat.size_eq_bits_len]; omega
      have h2 : 2 ^ kb ≤ m := by
        by_contra hlt'
        have := Nat.size_le.mpr (Nat.lt_of_not_ge hlt')
        omega
      have hkb_le : kb ≤ m := le_trans (Nat.lt_two_pow_self).le h2
      simp only [isLarge, hlg, Bool.not_false, ↓reduceIte, m, kb]
      exact Nat.min_eq_left hkb_le
  have hmin_ps : ComputableInPolySpace
      (fun x : List Bool => min (s_bound x.length) (ofBits (shortBits x))) encBits encUnary :=
    (ComputableInPolySpace.of_polyTime ComputableInPolyTime.binary_min_unary).comp
      ((ComputableInPolySpace.of_polyTime hs_bound_x).prod
        ((ComputableInPolySpace.of_polyTime ComputableInPolyTime.bitsToNat).comp hshortBits_ps))
  exact (ComputableInPolySpace.ite hisLarge_ps (ComputableInPolySpace.of_polyTime hs_bound_x)
    hmin_ps).congr fun x => (hcapFn_eq x).symm

private theorem logSpace_pad_verify_pspace
    {m_bound s_bound : ℕ → ℕ} {G : List Bool → MCSP.Instance}
    (hm_bound_pt : ComputableInPolyTime m_bound encUnary encUnary)
    (hs_bound_pt : ComputableInPolyTime s_bound encUnary encUnary)
    (harity : ∀ x : List Bool, (G x).arity ≤ m_bound x.length)
    (harity_ps : ComputableInPolySpace (fun x : List Bool => (G x).arity) encBits encUnary)
    (hcap_ps : ComputableInPolySpace
      (fun x : List Bool => min (s_bound x.length) (G x).threshold) encBits encUnary)
    (hbit_ps : ComputableInPolySpace
      (fun p : List Bool × ℕ => (List.ofFn (G p.1).table).getD p.2 false)
      (encPair encBits encNat) encBool) :
    {x : List Bool |
      complexity interpretation (single (G x).function) ≤
        min (s_bound x.length) (G x).threshold} ∈
      PSPACE encBits := by
  let capFn (x : List Bool) : ℕ := min (s_bound x.length) (G x).threshold
  let cLenFn (x : List Bool) : ℕ := certLength (G x).arity (capFn x)
  have hcLen_ps : ComputableInPolySpace cLenFn encBits encUnary := by
    have hcert_pt : ComputableInPolyTime (fun p : ℕ × ℕ => certLength p.1 p.2)
        (encPair encUnary encUnary) encUnary := by
      unfold certLength; fun_prop
    exact (ComputableInPolySpace.of_polyTime hcert_pt).comp (harity_ps.prod hcap_ps)
  let encQW := encPair encBits encBits
  let wTrim (q : List Bool × List Bool) : List Bool := q.2.take (cLenFn q.1)
  have hwTrim_ps : ComputableInPolySpace wTrim encQW encBits :=
    (ComputableInPolySpace.of_polyTime ComputableInPolyTime.bitsTake).comp
      ((ComputableInPolySpace.of_polyTime (ComputableInPolyTime.snd encBits encBits)).prod
        (hcLen_ps.comp
          (ComputableInPolySpace.of_polyTime (ComputableInPolyTime.fst encBits encBits))))
  let initCheck (q : List Bool × List Bool) : Bool :=
    validCertificate (G q.1).arity (capFn q.1) (wTrim q)
  have hinit_ps : ComputableInPolySpace initCheck encQW encBool := by
    have hval_pt : ComputableInPolyTime
        (fun t : (ℕ × ℕ) × List Bool => validCertificate t.1.1 t.1.2 t.2)
        (encPair (encPair encUnary encUnary) encBits) encBool :=
      computableInPolyTime_validCertificate
        ((ComputableInPolyTime.fst encUnary encUnary).comp (ComputableInPolyTime.fst _ _))
        ((ComputableInPolyTime.snd encUnary encUnary).comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _)
    have hfst : ComputableInPolySpace (Prod.fst : List Bool × List Bool →
      List Bool) encQW encBits :=
      ComputableInPolySpace.of_polyTime (ComputableInPolyTime.fst encBits encBits)
    exact (ComputableInPolySpace.of_polyTime hval_pt).comp
      (((harity_ps.comp hfst).prod (hcap_ps.comp hfst)).prod hwTrim_ps)
  let stepCheck (q : List Bool × List Bool) (i : ℕ) (acc : Bool) : Bool :=
    acc &&
      (!decide (i < 2 ^ (G q.1).arity) ||
        (evalCertificate (G q.1).arity (capFn q.1) (wTrim q)
          (BitString.lowBits (G q.1).arity i) ==
          (List.ofFn (G q.1).table).getD i false))
  have hstep_ps : ComputableInPolySpace (fun p : (List Bool × List Bool) × ℕ × Bool =>
      stepCheck p.1 p.2.1 p.2.2) (encPair encQW (encPair encNat encBool)) encBool := by
    let encS := encPair encQW (encPair encNat encBool)
    have hq : ComputableInPolySpace (fun p : (List Bool × List Bool) × ℕ × Bool => p.1)
        encS encQW := ComputableInPolySpace.of_polyTime (ComputableInPolyTime.fst _ _)
    have hx : ComputableInPolySpace (fun p : (List Bool × List Bool) × ℕ × Bool => p.1.1)
        encS encBits :=
      (ComputableInPolySpace.of_polyTime (ComputableInPolyTime.fst encBits encBits)).comp hq
    have hi : ComputableInPolySpace (fun p : (List Bool × List Bool) × ℕ × Bool => p.2.1)
        encS encNat :=
      (ComputableInPolySpace.of_polyTime (ComputableInPolyTime.fst encNat encBool)).comp
        (ComputableInPolySpace.of_polyTime (ComputableInPolyTime.snd _ _))
    have hacc : ComputableInPolySpace (fun p : (List Bool × List Bool) × ℕ × Bool => p.2.2)
        encS encBool :=
      (ComputableInPolySpace.of_polyTime (ComputableInPolyTime.snd encNat encBool)).comp
        (ComputableInPolySpace.of_polyTime (ComputableInPolyTime.snd _ _))
    have har : ComputableInPolySpace (fun p : (List Bool × List Bool) × ℕ × Bool =>
        (G p.1.1).arity) encS encUnary := harity_ps.comp hx
    have hcp : ComputableInPolySpace (fun p : (List Bool × List Bool) × ℕ × Bool =>
        capFn p.1.1) encS encUnary := hcap_ps.comp hx
    have hwt : ComputableInPolySpace (fun p : (List Bool × List Bool) × ℕ × Bool =>
        wTrim p.1) encS encBits := hwTrim_ps.comp hq
    have hpow : ComputableInPolySpace (fun p : (List Bool × List Bool) × ℕ × Bool =>
        2 ^ (G p.1.1).arity) encS encNat :=
      (ComputableInPolySpace.of_polyTime ComputableInPolyTime.binary_two_pow).comp har
    have hlt_b : ComputableInPolySpace (fun p : (List Bool × List Bool) × ℕ × Bool =>
        decide (p.2.1 < 2 ^ (G p.1.1).arity)) encS encBool :=
      (ComputableInPolySpace.of_polyTime
        (ComputableInPolyTime.binary_lt' (ComputableInPolyTime.fst encNat encNat)
          (ComputableInPolyTime.snd encNat encNat))).comp (hi.prod hpow)
    have hlow : ComputableInPolySpace (fun p : (List Bool × List Bool) × ℕ × Bool =>
        BitString.lowBits (G p.1.1).arity p.2.1) encS encBits :=
      (ComputableInPolySpace.of_polyTime computableInPolyTime_lowBits).comp (har.prod hi)
    have heval_pt : ComputableInPolyTime
        (fun t : ((ℕ × ℕ) × List Bool) × List Bool => evalCertificate t.1.1.1 t.1.1.2 t.1.2 t.2)
        (encPair (encPair (encPair encUnary encUnary) encBits) encBits) encBool :=
      computableInPolyTime_evalCertificate
        ((ComputableInPolyTime.fst encUnary encUnary).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
        ((ComputableInPolyTime.snd encUnary encUnary).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _)
    have heval : ComputableInPolySpace (fun p : (List Bool × List Bool) × ℕ × Bool =>
        evalCertificate (G p.1.1).arity (capFn p.1.1) (wTrim p.1)
          (BitString.lowBits (G p.1.1).arity p.2.1)) encS encBool :=
      (ComputableInPolySpace.of_polyTime heval_pt).comp (((har.prod hcp).prod hwt).prod hlow)
    have htb : ComputableInPolySpace (fun p : (List Bool × List Bool) × ℕ × Bool =>
        (List.ofFn (G p.1.1).table).getD p.2.1 false) encS encBool :=
      hbit_ps.comp (hx.prod hi)
    have heq_b : ComputableInPolySpace (fun p : (List Bool × List Bool) × ℕ × Bool =>
        evalCertificate (G p.1.1).arity (capFn p.1.1) (wTrim p.1)
          (BitString.lowBits (G p.1.1).arity p.2.1) ==
          (List.ofFn (G p.1.1).table).getD p.2.1 false) encS encBool :=
      (ComputableInPolySpace.of_polyTime
        ((ComputableInPolyTime.fst encBool encBool).beq
          (ComputableInPolyTime.snd encBool encBool))).comp (heval.prod htb)
    have hinner : ComputableInPolySpace (fun p : (List Bool × List Bool) × ℕ × Bool =>
        if decide (p.2.1 < 2 ^ (G p.1.1).arity) then
          (evalCertificate (G p.1.1).arity (capFn p.1.1) (wTrim p.1)
            (BitString.lowBits (G p.1.1).arity p.2.1) ==
            (List.ofFn (G p.1.1).table).getD p.2.1 false)
        else true) encS encBool :=
      ComputableInPolySpace.ite hlt_b heq_b (ComputableInPolySpace.of_polyTime (.const true))
    exact (ComputableInPolySpace.ite hacc hinner
      (ComputableInPolySpace.of_polyTime (.const false))).congr fun p => by
        simp only [stepCheck]
        cases p.2.2 <;> cases decide (p.2.1 < 2 ^ (G p.1.1).arity) <;> simp
  let countFn (q : List Bool × List Bool) : ℕ := 2 ^ m_bound q.1.length
  have hcount_pt : ComputableInPolyTime countFn encQW encNat :=
    ComputableInPolyTime.binary_two_pow.comp
      (hm_bound_pt.comp
        (ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.fst encBits encBits)))
  let inv (q : List Bool × List Bool) (j : ℕ) (b : Bool) : Prop :=
    b = true ↔
      validCertificate (G q.1).arity (capFn q.1) (wTrim q) = true ∧
      ∀ i < j, i < 2 ^ (G q.1).arity →
        evalCertificate (G q.1).arity (capFn q.1) (wTrim q)
          (BitString.lowBits (G q.1).arity i) =
          (List.ofFn (G q.1).table).getD i false
  obtain ⟨hfold_ps, hfold_inv⟩ := ComputableInPolySpace.natFold_spec
    (encIn := encQW) (encState := encBool)
    (step := stepCheck) (init := initCheck) (count := countFn) (bound := fun _ => 1)
    hcount_pt hinit_ps hstep_ps inv
    (fun q => by simp [inv, initCheck])
    (fun q j a _ ha => by
      simp only [inv] at ha
      simp only [inv, stepCheck, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, beq_iff_eq]
      rw [ha]
      constructor
      · rintro ⟨⟨hv, hall⟩, hcur⟩
        refine ⟨hv, fun i hi hi_ar => ?_⟩
        by_cases hij : i < j
        · exact hall i hij hi_ar
        · have rfl_i : i = j := by omega
          subst rfl_i
          rcases hcur with hge | heq
          · exact absurd hi_ar hge
          · exact heq
      · rintro ⟨hv, hall⟩
        refine ⟨⟨hv, fun i hij hi_ar => hall i (by omega) hi_ar⟩, ?_⟩
        by_cases hj_ar : j < 2 ^ (G q.1).arity
        · exact Or.inr (hall j (Nat.lt_succ_self j) hj_ar)
        · exact Or.inl hj_ar)
    (PolyBounded.const 1)
    (fun _ _ _ _ _ => by simp [encBool_apply])
  let B_bits : Set (List Bool × List Bool) :=
    {q : List Bool × List Bool |
      (countFn q).fold (fun i _ a => stepCheck q i a) (initCheck q) = true}
  have hB_bits_PS : B_bits ∈ PSPACE encQW := mem_PSPACE.2 ⟨_, hfold_ps, fun _ => Iff.rfl⟩
  let ℓ (x : List Bool) : ℕ := certLength (m_bound x.length) (s_bound x.length)
  have hℓ_pt : ComputableInPolyTime ℓ encBits encUnary := by
    have hcert_pt : ComputableInPolyTime (fun n => certLength (m_bound n) (s_bound n))
        encUnary encUnary := by
      have hns := hm_bound_pt.unary_add' hs_bound_pt
      exact (hs_bound_pt.unary_add' hns).unary_add'
        (hs_bound_pt.unary_mul' ((ComputableInPolyTime.const 3).unary_add'
          ((ComputableInPolyTime.const 2).unary_mul' hns)))
    exact hcert_pt.comp ComputableInPolyTime.length_bits
  have hEx_PS := setOf_exists_mem_PSPACE hB_bits_PS hℓ_pt
  have hset_eq : {x : List Bool |
      complexity interpretation (single (G x).function) ≤ capFn x} =
      {x : List Bool | ∃ w : List Bool, w.length = ℓ x ∧ (x, w) ∈ B_bits} := by
    ext x
    simp only [Set.mem_ofPred_eq, B_bits]
    constructor
    · intro hcomp_cap
      obtain ⟨C, hC_eval, hC_size⟩ := complexity_le_iff.mp hcomp_cap
      obtain ⟨u, hu_len, hu_val, hu_eval⟩ := exists_validCertificate_of_circuit C hC_size
      have hu_le : u.length ≤ ℓ x := by
        rw [hu_len]
        change certLength (G x).arity (capFn x) ≤ certLength (m_bound x.length) (s_bound x.length)
        unfold certLength
        have h1 := harity x
        have h2 : capFn x ≤ s_bound x.length := Nat.min_le_left _ _
        gcongr
      refine ⟨u ++ List.replicate (ℓ x - u.length) false, by simp [hu_le], ?_⟩
      have hinv_u := hfold_inv (x, u ++ List.replicate (ℓ x - u.length) false)
      simp only [inv] at hinv_u
      rw [hinv_u]
      have htrim : wTrim (x, u ++ List.replicate (ℓ x - u.length) false) = u := by
        simp only [wTrim, cLenFn, ← hu_len]
        exact List.take_left
      rw [htrim]
      refine ⟨hu_val, fun i _ hi_ar => ?_⟩
      let y : BitString (G x).arity := (BitString.equivFin _).symm ⟨i, hi_ar⟩
      have hi_eq : (BitString.equivFin _ y).val = i := by simp [y]
      rw [← hi_eq, lowBits_equivFin y, hu_eval y]
      have hC_y : C.eval interpretation y 0 = (G x).function y :=
        Circuit.computes_single_iff.1 hC_eval y
      rw [hC_y, hi_eq, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      simp only [hi_ar, ↓reduceDIte, Option.getD_some]
      change (G x).table (BitString.equivFin _ y) = (G x).table ⟨i, hi_ar⟩
      congr 1
      exact Fin.ext hi_eq
    · rintro ⟨w, _, hw_acc⟩
      have hinv_w := hfold_inv (x, w)
      simp only [inv] at hinv_w
      rw [hinv_w] at hw_acc
      obtain ⟨hw_val, hw_all⟩ := hw_acc
      obtain ⟨C, hC_size, hC_eval⟩ := exists_circuit_of_validCertificate hw_val
      refine complexity_le_iff.mpr ⟨C, Circuit.computes_single_iff.2 fun y => ?_, hC_size⟩
      rw [hC_eval y]
      set i := (BitString.equivFin _ y).val
      have hi_ar : i < 2 ^ (G x).arity := (BitString.equivFin _ y).isLt
      have hi_cnt : i < countFn (x, w) :=
        lt_of_lt_of_le hi_ar (Nat.pow_le_pow_right (by norm_num) (harity x))
      have hev := hw_all i hi_cnt hi_ar
      rw [lowBits_equivFin y] at hev
      rw [hev, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      simp only [hi_ar, ↓reduceDIte, Option.getD_some]
      rfl
  exact hset_eq ▸ hEx_PS

/-! ### Corollary 4.2 and Theorem 1.7 -/

/-- **Corollary 4.2** (Murray and Williams, Section 4.1, sparse-`NP` strength):
if every sparse language in `NP` reduces in logspace to `MCSP`, then
`PSPACE ⊆ P/poly → NEXP = PSPACE` (for every encoding `enc`). -/
theorem corollary_4_2_sparse_logspace_hardness
    (hSparse : ∀ L : Set (List Bool), L ∈ SPARSE encBits → L ∈ NP encBits →
      LogSpaceReducible encBits MCSP.encInstance L MCSP)
    (hPSPACE : PSPACE encBits ⊆ PPolyOn encBits)
    {α : Type} (enc : α ↪ List Bool) :
    NEXP enc = PSPACE enc := by
  refine subset_antisymm (fun A hA => ?_) (PSPACE_subset_EXP.trans EXP_subset_NEXP)
  obtain ⟨k, hk⟩ := mem_NEXP_iff.mp hA
  obtain ⟨c₁, c₂, k_tapes, State, hfinite, ntm, hdec⟩ := hk
  let := hfinite
  set c := Nat.card (Turing.Action k_tapes Bool State) * (c₁ + c₂)
  obtain ⟨R, hR, hR_iff⟩ := hSparse (sparsePadded ntm c k)
    (sparsePadded_mem_SPARSE ntm c k) (sparsePadded_mem_NP ntm c k)
  let f (n : ℕ) : ℕ := n ^ (k + 1) + 1
  have hf : ComputableInPolyTime f encUnary encUnary := by unfold f; fun_prop
  have hnf (n : ℕ) : n ≤ f n := (Nat.le_self_pow (by omega) n).trans (Nat.le_succ _)
  let z (x : List Bool) : List Bool := frame x ++ List.replicate (2 ^ f x.length) true
  obtain ⟨hR_tab_ls, hR_arity_ls, hR_thresh_ls⟩ := logSpace_mcsp_fields hR
  obtain ⟨c_R, d_R, hR_len⟩ := hR.polyBounded_length.exists_le
  simp only [encBits_apply] at hR_len
  let m_bound (n : ℕ) : ℕ := c_R + (f n + 2) * d_R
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
  have hbit_ps := logSpace_pad_tableBit_ps hf hR_tab_ls
  obtain ⟨c_M, d_M, hcomp_le⟩ := logSpace_pad_circuit_bound hPSPACE hbit_ps harity
  let s_bound (n : ℕ) : ℕ := c_M * (2 * n + 1 + m_bound n + 1) ^ d_M + 2
  have hid : ComputableInPolyTime (fun n : ℕ => n) encUnary encUnary := .id'
  have hc (a : ℕ) : ComputableInPolyTime (fun _ : ℕ => a) encUnary encUnary := .const a
  have hm_bound_pt : ComputableInPolyTime m_bound encUnary encUnary :=
    (hc c_R).unary_add' ((hf.unary_add' (hc 2)).unary_mul' (hc d_R))
  have hs_bound_pt : ComputableInPolyTime s_bound encUnary encUnary := by
    have hbase : ComputableInPolyTime (fun n => 2 * n + 1 + m_bound n + 1) encUnary encUnary :=
      ((((hc 2).unary_mul' hid).unary_add' (hc 1)).unary_add' hm_bound_pt).unary_add' (hc 1)
    exact ((hc c_M).unary_mul' ((ComputableInPolyTime.unary_pow d_M).comp hbase)).unary_add'
      (hc 2)
  have harity_ps : ComputableInPolySpace (fun x : List Bool => (R (z x)).arity)
      encBits encUnary :=
    exists_polySpace_from_pad_logSpace hf hR_arity_ls
      ((hm_bound_pt.comp ComputableInPolyTime.length_bits).polyBounded_length.mono fun x => by
        simpa [encUnary_apply] using harity x)
  have hcap_ps := logSpace_pad_cap_ps hf hs_bound_pt hR_thresh_ls
  have hS_PS := logSpace_pad_verify_pspace (G := fun x => R (z x))
    hm_bound_pt hs_bound_pt harity harity_ps hcap_ps hbit_ps
  refine PolyTimeReducible.mem_PSPACE ⟨enc, .of_eq fun _ => rfl, fun a => ?_⟩ hS_PS
  set x := enc a
  set n := x.length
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
  rw [hpad_iff, hR_iff (z x), MCSP.mem_iff]
  simp only [Set.mem_ofPred_eq, le_min_iff]
  exact ⟨fun h => ⟨hcomp_le x, h⟩, And.right⟩

/-- **Corollary 4.2** (Murray and Williams, Section 4.1): if `MCSP` is `NP`-hard under logspace
reductions, then `PSPACE ⊆ P/poly → NEXP = PSPACE`. -/
theorem corollary_4_2_logspace_hardness
    (hHard : LogSpaceHard NP MCSP.encInstance MCSP)
    (hPSPACE : PSPACE encBits ⊆ PPolyOn encBits)
    {α : Type} (enc : α ↪ List Bool) :
    NEXP enc = PSPACE enc :=
  corollary_4_2_sparse_logspace_hardness (fun L _ hNP => hHard encBits L hNP) hPSPACE enc

/-- **Theorem 1.7** (Murray and Williams, Section 1): if `MCSP` is `NP`-hard under logspace
reductions, then `PSPACE ≠ ZPP`. -/
theorem theorem_1_7_logspace_hardness (hHard : LogSpaceHard NP MCSP.encInstance MCSP) :
    PSPACE encBits ≠ ZPP encBits := by
  intro hEq
  have hPS_PPoly : PSPACE encBits ⊆ PPolyOn encBits := fun A hA =>
    RP_subset_PPolyOn (ZPP_subset_RP (hEq ▸ hA))
  have hNEXP_PS : NEXP encBits = PSPACE encBits :=
    corollary_4_2_logspace_hardness hHard hPS_PPoly encBits
  have hPS_NP : PSPACE encBits ⊆ NP encBits := fun A hA =>
    RP_subset_NP (ZPP_subset_RP (hEq ▸ hA))
  exact not_NEXP_subset_NP (hNEXP_PS ▸ hPS_NP)

end Papers.toc_v013a004
