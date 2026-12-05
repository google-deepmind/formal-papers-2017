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
public import Papers.toc_v013a004.LogTimeAC0Compile
import Papers.toc_v013a004.LogTimeAC0Alternation
import Papers.toc_v013a004.PolyTimeHardness
import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
import CslibFrontier.Computability.Circuit.Boolean.Substitution
import CslibFrontier.Computability.Circuit.Encoding.Basic
import CslibFrontier.Computability.Complexity.Classes.PH
import CslibFrontier.Computability.Complexity.Classes.PH.KarpLipton
import CslibFrontier.Computability.Complexity.Classes.Padding
import CslibFrontier.Computability.MCSP.NP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.BitString.List.Binary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Logtime-Uniform `AC0` Hardness Collapse Theorem (Section 4.2, Theorem 4.3)

## Main results

* `Papers.«toc-v013a004».theorem_4_3_logtime_ac0_collapse`: **Theorem 4.3** — if `MCSP` is
  `NP`-hard under logtime-uniform `AC0` reductions, then `NP ⊆ P/poly → NEXP ⊆ P/poly`.
-/

public section

namespace Papers.toc_v013a004

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Cslib.MCSP
open Turing Turing.MultiTapeTM Polynomial

/-- **Theorem 4.3** (Murray and Williams, Section 4.2): if `MCSP` is `NP`-hard under
logtime-uniform `AC0` reductions and `NP ⊆ P/poly`, then `NEXP ⊆ P/poly`. -/
theorem theorem_4_3_logtime_ac0_collapse
    (hHard : LogTimeUniformAC0Hard (@NP) MCSP.encInstance MCSP)
    (hNP : NP encBits ⊆ PPolyOn encBits)
    {α : Type} (enc : α ↪ List Bool) :
    NEXP enc ⊆ PPolyOn enc := by
  intro A hA
  obtain ⟨k, hk⟩ := mem_NEXP_iff.mp hA
  obtain ⟨c₁, c₂, k_tapes, State, hfinite, ntm, hdec⟩ := hk
  let := hfinite
  set c := Nat.card (Turing.Action k_tapes Bool State) * (c₁ + c₂)
  obtain ⟨d, c_R, width, outLen, kind, wire, hbd, hW_pt, hout_pt, hkind_pt, hwire_pt, hR_iff⟩ :=
    hHard encBits (sparsePadded ntm c k) (sparsePadded_mem_NP ntm c k)
  let f (n : ℕ) : ℕ := n ^ (k + 1) + 1
  let z (x : List Bool) : List Bool := frame x ++ List.replicate (2 ^ f x.length) true
  let N_fn (x : List Bool) : ℕ := 2 * x.length + 1 + 2 ^ f x.length
  have hz_len (x : List Bool) : (z x).length = N_fn x := by
    simp [z, N_fn, length_frame]
  have hpad_iff (a : α) : a ∈ A ↔ z (enc a) ∈ sparsePadded ntm c k := by
    set x := enc a
    set n := x.length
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
  -- Polynomial-time computability of `N_fn` and `zBit`
  have hN_pt : ComputableInPolyTime N_fn encBits encNat := by
    have hlen : ComputableInPolyTime (fun x : List Bool => x.length) encBits encUnary :=
      ComputableInPolyTime.length_bits
    have h2n1 : ComputableInPolyTime (fun x : List Bool => 2 * x.length + 1) encBits encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        (((ComputableInPolyTime.const 2).unary_mul' hlen).unary_add' (.const 1))
    have hf_u : ComputableInPolyTime (fun x : List Bool => f x.length) encBits encUnary :=
      ((ComputableInPolyTime.unary_pow (k + 1)).comp hlen).unary_add' (.const 1)
    exact h2n1.binary_add' (ComputableInPolyTime.binary_two_pow.comp hf_u)
  let zBit (p : List Bool × ℕ) : Bool :=
    if p.2 < 2 * p.1.length + 1 then (frame p.1).getD (min p.2 (2 * p.1.length + 1)) false
    else decide (p.2 < N_fn p.1)
  have hzBit_eq (x : List Bool) (g : ℕ) : zBit (x, g) = (z x).getD g false := by
    simp only [zBit, z]
    split_ifs with hlt
    · rw [Nat.min_eq_left hlt.le, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by rw [length_frame]; exact hlt)]
    · rw [List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by rw [length_frame]; omega), length_frame,
        List.getElem?_replicate]
      by_cases hltN : g < N_fn x
      · have hsub : g - (2 * x.length + 1) < 2 ^ f x.length := by dsimp only [N_fn] at hltN; omega
        simp [hltN, hsub]
      · have hsub : ¬ g - (2 * x.length + 1) < 2 ^ f x.length := by dsimp only [N_fn] at hltN; omega
        simp [hltN, hsub]
  have hzBit_pt : ComputableInPolyTime zBit (encPair encBits encNat) encBool := by
    have hx : ComputableInPolyTime (fun p : List Bool × ℕ => p.1)
      (encPair encBits encNat) encBits :=
      ComputableInPolyTime.fst encBits encNat
    have hg : ComputableInPolyTime (fun p : List Bool × ℕ => p.2) (encPair encBits encNat) encNat :=
      ComputableInPolyTime.snd encBits encNat
    have h2n1_u : ComputableInPolyTime (fun p : List Bool × ℕ => 2 * p.1.length + 1)
        (encPair encBits encNat) encUnary :=
      ((ComputableInPolyTime.const 2).unary_mul'
        (ComputableInPolyTime.length_bits.comp hx)).unary_add' (.const 1)
    have h2n1_b : ComputableInPolyTime (fun p : List Bool × ℕ => 2 * p.1.length + 1)
        (encPair encBits encNat) encNat := ComputableInPolyTime.unary_to_binary.comp h2n1_u
    have hlt1 : ComputableInPolyTime (fun p : List Bool × ℕ => decide (p.2 < 2 * p.1.length + 1))
        (encPair encBits encNat) encBool := ComputableInPolyTime.binary_lt' hg h2n1_b
    have hmin_u : ComputableInPolyTime
        (fun p : List Bool × ℕ => min (2 * p.1.length + 1) p.2)
        (encPair encBits encNat) encUnary :=
      ComputableInPolyTime.binary_min_unary' h2n1_u hg
    have hmin_u' : ComputableInPolyTime
        (fun p : List Bool × ℕ => min p.2 (2 * p.1.length + 1))
        (encPair encBits encNat) encUnary := by
      have heq : (fun p : List Bool × ℕ => min p.2 (2 * p.1.length + 1)) =
          fun p => min (2 * p.1.length + 1) p.2 := funext fun p => Nat.min_comm _ _
      rw [heq]; exact hmin_u
    have hframeBit : ComputableInPolyTime
        (fun p : List Bool × ℕ => (frame p.1).getD (min p.2 (2 * p.1.length + 1)) false)
        (encPair encBits encNat) encBool :=
      ComputableInPolyTime.bitsGetDWithInput (ComputableInPolyTime.frame.comp hx) hmin_u' false
    have hlt2 : ComputableInPolyTime (fun p : List Bool × ℕ => decide (p.2 < N_fn p.1))
        (encPair encBits encNat) encBool :=
      ComputableInPolyTime.binary_lt' hg (hN_pt.comp hx)
    simpa only [zBit, decide_eq_true_eq] using hlt1.ite hframeBit hlt2
  -- Polynomial bound `width (N_fn x) ≤ 2 ^ B_fn x.length`
  let B_fn (n : ℕ) : ℕ := c_R * (f n + 3) + 1
  have hW_le_pow (x : List Bool) : width (N_fn x) ≤ 2 ^ B_fn x.length := by
    set n := x.length
    have hn_le : n + 1 ≤ 2 ^ f n :=
      (Nat.lt_two_pow_self (n := n)).trans_le
        (Nat.pow_le_pow_right (by norm_num) ((Nat.le_self_pow (by omega) n).trans (Nat.le_succ _)))
    have hN2 : N_fn x + 2 ≤ 2 ^ (f n + 3) := by
      have hpow : 2 ^ (f n + 3) = 8 * 2 ^ f n := by rw [pow_add]; ring
      change 2 * n + 1 + 2 ^ f n + 2 ≤ 2 ^ (f n + 3)
      omega
    calc width (N_fn x)
        ≤ (N_fn x + 2) ^ c_R := (hbd (N_fn x)).1
      _ ≤ (2 ^ (f n + 3)) ^ c_R := Nat.pow_le_pow_left hN2 c_R
      _ = 2 ^ (c_R * (f n + 3)) := by rw [← pow_mul, Nat.mul_comm]
      _ ≤ 2 ^ B_fn n := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)
  -- Step 1: `TableBit ∈ SigmaP (3 * d) (encPair encBits encBits) ⊆ PPolyOn (encPair encBits
  -- encBits)`
  let TableBit : Set (List Bool × List Bool) :=
    {p | evalLayeredDC (kind (N_fn p.1)) (wire (N_fn p.1)) (width (N_fn p.1)) (z p.1) d
      (2 * BitString.binaryValue p.2.reverse + 1) = true}
  have hTableBit_SigmaP : TableBit ∈ SigmaP (3 * d) (encPair encBits encBits) := by
    let Q_tb : Polynomial ℕ := C c_R * (X ^ (k + 1) + C 4) + C 1
    let V_tb : (List Bool × List Bool) × List Bool → Bool := fun p =>
      layerVer N_fn zBit width kind wire d
        ((p.1.1, 2 * BitString.binaryValue p.1.2.reverse + 1),
          Q_tb.eval (encPair encBits encBits p.1).length, p.2)
    refine mem_SigmaP.2 ⟨List.replicate (3 * d) Q_tb, V_tb, by simp, ?_, ?_⟩
    · have hp1 : ComputableInPolyTime (fun p : (List Bool × List Bool) × List Bool => p.1)
          (encPair (encPair encBits encBits) encBits) (encPair encBits encBits) :=
        ComputableInPolyTime.fst _ _
      have hx : ComputableInPolyTime (fun p : (List Bool × List Bool) × List Bool => p.1.1)
          (encPair (encPair encBits encBits) encBits) encBits :=
        (ComputableInPolyTime.fst encBits encBits).comp hp1
      have hy : ComputableInPolyTime (fun p : (List Bool × List Bool) × List Bool => p.1.2)
          (encPair (encPair encBits encBits) encBits) encBits :=
        (ComputableInPolyTime.snd encBits encBits).comp hp1
      have hg : ComputableInPolyTime
          (fun p : (List Bool × List Bool) × List Bool =>
            2 * BitString.binaryValue p.1.2.reverse + 1)
          (encPair (encPair encBits encBits) encBits) encNat :=
        ((ComputableInPolyTime.const 2).binary_mul'
          (ComputableInPolyTime.bitsBinaryValue.comp
            (ComputableInPolyTime.bitsReverse.comp hy))).binary_add' (.const 1)
      have hL : ComputableInPolyTime
          (fun p : (List Bool × List Bool) × List Bool =>
            Q_tb.eval (encPair encBits encBits p.1).length)
          (encPair (encPair encBits encBits) encBits) encUnary :=
        (ComputableInPolyTime.unary_eval Q_tb).comp
          ((ComputableInPolyTime.encoding_length (encPair encBits encBits)).comp hp1)
      have hw : ComputableInPolyTime (fun p : (List Bool × List Bool) × List Bool => p.2)
          (encPair (encPair encBits encBits) encBits) encBits :=
        ComputableInPolyTime.snd _ _
      exact (computableInPolyTime_layerVer hN_pt hzBit_pt hW_pt hkind_pt hwire_pt d).comp
        ((hx.prod hg).prod (hL.prod hw))
    · intro p
      have hlen_le : p.1.length ≤ (encPair encBits encBits p).length :=
        length_le_encPair_left encBits encBits p
      have hB_le : B_fn p.1.length ≤ Q_tb.eval (encPair encBits encBits p).length := by
        simp only [B_fn, f, Q_tb, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        have hpow : p.1.length ^ (k + 1) ≤ (encPair encBits encBits p).length ^ (k + 1) :=
          Nat.pow_le_pow_left hlen_le (k + 1)
        nlinarith
      have hWL : width (N_fn p.1) ≤ 2 ^ Q_tb.eval (encPair encBits encBits p).length :=
        (hW_le_pow p.1).trans (Nat.pow_le_pow_right (by norm_num) hB_le)
      have hmap : (List.replicate (3 * d) Q_tb).map
            (fun q => q.eval (encPair encBits encBits p).length) =
          List.replicate (3 * d) (Q_tb.eval (encPair encBits encBits p).length) := by
        simp [List.map_replicate]
      rw [hmap]
      exact evalLayeredDC_iff_alternation_layerVer hzBit_eq p.1 _ hWL d _
  have hTableBit_PPoly : TableBit ∈ PPolyOn (encPair encBits encBits) :=
    SigmaP_subset_PPolyOn_of_NP_subset_PPoly hNP (3 * d) hTableBit_SigmaP
  obtain ⟨M, hM_PPoly, hM⟩ := mem_PPolyOn.1 hTableBit_PPoly
  obtain ⟨c_M, d_M, hM_size⟩ := polynomiallyBounded_iff_le.mp (mem_PPoly.1 hM_PPoly)
  -- Polynomial bounds `m_bound n` (arity) and `s_bound n` (circuit size of any produced MCSP
  -- instance)
  let m_bound (n : ℕ) : ℕ := B_fn n
  let s_bound (n : ℕ) : ℕ := c_M * (2 * n + 1 + m_bound n + 1) ^ d_M + 2
  have hinst_bounds : ∀ (x : List Bool) (inst : MCSP.Instance),
      List.ofFn (fun i : Fin (outLen (N_fn x)) =>
        evalLayeredDC (kind (N_fn x)) (wire (N_fn x)) (width (N_fn x)) (z x) d i.val) =
      MCSP.encInstance inst →
      inst.arity ≤ m_bound x.length ∧
      complexity interpretation (single inst.function) ≤ s_bound x.length := by
    intro x inst heq
    have hlen_eq : outLen (N_fn x) = (MCSP.encInstance inst).length := by
      simpa using congrArg List.length heq
    have harity : inst.arity ≤ m_bound x.length := by
      have h2m : 2 ^ inst.arity ≤ (MCSP.encInstance inst).length := by
        rw [MCSP.encInstance_apply, length_encPair, encBits_apply, List.length_ofFn]; omega
      have hle_pow : 2 ^ inst.arity ≤ 2 ^ m_bound x.length := by
        calc 2 ^ inst.arity ≤ outLen (N_fn x) := by omega
          _ ≤ width (N_fn x) := (hbd (N_fn x)).2
          _ ≤ 2 ^ m_bound x.length := hW_le_pow x
      exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 hle_pow
    refine ⟨harity, ?_⟩
    let a_frame : Fin (frame x).length → Bool := fun j => (frame x)[j]
    have ha_frame : List.ofFn a_frame = frame x := List.ofFn_getElem
    have hslice : inst.function =
        fun y => M.slice ((frame x).length + inst.arity)
          (substitute (prependInputs a_frame) y) := by
      funext y
      have hMx := hM (x, List.ofFn y)
      simp only [encPair_apply, encBits_apply] at hMx
      rw [Bool.eq_iff_iff, Language.slice_eq_true_iff, substitute_prependInputs,
        List.ofFn_fin_append, ha_frame, ← hMx]
      set idx := (BitString.equivFin inst.arity y).val
      have hidx_lt : idx < 2 ^ inst.arity := (BitString.equivFin inst.arity y).isLt
      have hpos_lt : 2 * idx + 1 < outLen (N_fn x) := by
        rw [hlen_eq, MCSP.encInstance_apply, length_encPair, encBits_apply, List.length_ofFn]
        omega
      have hbit_eq : evalLayeredDC (kind (N_fn x)) (wire (N_fn x)) (width (N_fn x)) (z x) d
            (2 * idx + 1) = (MCSP.encInstance inst)[2 * idx + 1]'(by omega) := by
        have := congrArg (fun l => l[2 * idx + 1]?) heq
        simp only [List.getElem?_ofFn, hpos_lt, ↓reduceDIte,
          List.getElem?_eq_getElem (by omega : 2 * idx +
            1 < (MCSP.encInstance inst).length)] at this
        exact Option.some.inj this
      have hframe_bit : (MCSP.encInstance inst)[2 * idx + 1]'(by omega) = inst.function y := by
        simp only [MCSP.encInstance_apply, encPair_apply, encBits_apply]
        rw [List.getElem_append_left (by rw [length_frame, List.length_ofFn]; omega),
          getElem_frame]
        have hlt2 : 2 * idx + 1 < 2 * (List.ofFn inst.table).length := by simp; omega
        have hmod : ¬ (2 * idx + 1) % 2 = 0 := by omega
        have hdiv : (2 * idx + 1) / 2 = idx := by omega
        simp only [hlt2, ↓reduceDIte, hmod, ↓reduceIte, hdiv, List.getElem_ofFn,
          MCSP.Instance.function, idx]
        rfl
      have hbv : BitString.binaryValue (List.ofFn y).reverse = idx :=
        BitString.binaryValue_reverse_ofFn y
      change inst.function y = true ↔
        evalLayeredDC (kind (N_fn x)) (wire (N_fn x)) (width (N_fn x)) (z x) d
          (2 * BitString.binaryValue (List.ofFn y).reverse + 1) = true
      rw [hbv, hbit_eq, hframe_bit]
    have hc : complexity interpretation (single inst.function) ≤
        complexity interpretation (single (M.slice (2 * x.length + 1 + inst.arity))) + 2 := by
      have hc₀ := complexity_substitute_le (prependInputs a_frame)
        (M.slice ((frame x).length + inst.arity))
      rwa [← hslice, length_frame] at hc₀
    calc complexity interpretation (single inst.function)
        ≤ complexity interpretation (single (M.slice (2 * x.length + 1 + inst.arity))) + 2 := hc
      _ ≤ c_M * (2 * x.length + 1 + inst.arity + 1) ^ d_M + 2 :=
          Nat.add_le_add_right (hM_size _) 2
      _ ≤ c_M * (2 * x.length + 1 + m_bound x.length + 1) ^ d_M + 2 := by gcongr
  -- Step 2: `A ∈ SigmaP (3 * d + 3) enc`
  have hA_SigmaP : A ∈ SigmaP (3 * d + 3) enc := by
    -- Uniform polynomial `Q_all` bounding witness & query blocks at `n = (enc a).length`
    let mPoly : Polynomial ℕ := C c_R * (X ^ (k + 1) + C 4) + C 1
    let sPoly : Polynomial ℕ := C c_M * (C 2 * X + mPoly + C 2) ^ d_M + C 2
    let Q_all : Polynomial ℕ :=
      mPoly + C 3 * (mPoly + sPoly + C 1) ^ 2 + sPoly + C 10
    have hm_eq (n : ℕ) : mPoly.eval n = m_bound n := by
      simp [mPoly, m_bound, B_fn, f]
    have hs_eq (n : ℕ) : sPoly.eval n = s_bound n := by
      simp only [sPoly, s_bound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X, hm_eq]
      ring
    have hQ_ge (n : ℕ) :
        m_bound n + certLength (m_bound n) (s_bound n) + (s_bound n + 2) + 8 ≤ Q_all.eval n := by
      have hcert := certLength_le_three_mul_sq (m_bound n) (s_bound n)
      simp only [Q_all, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, hm_eq, hs_eq]
      omega
    -- Final verifier for `(true, List.replicate (3 * d + 3) Q_all)`
    let V_final : α × List Bool → Bool := fun p =>
      let x := enc p.1
      let n := x.length
      let L_blk := Q_all.eval n
      let L_out := outLen (N_fn x)
      let w_ex := p.2.take L_blk
      let w_fa := (p.2.drop L_blk).take L_blk
      let w_bit := p.2.drop (2 * L_blk)
      let m := (w_ex.take (m_bound n)).count true
      let cOff := m_bound n
      let tOff := m_bound n + certLength (m_bound n) (s_bound n)
      let certBits := (w_ex.drop cOff).take (certLength m (s_bound n))
      let frameEnd := 2 * 2 ^ m + 1
      let L_th := L_out - frameEnd
      let thCap := min L_th (s_bound n + 2)
      let thBits := (w_ex.drop tOff).take thCap
      let c_gates := (readCertificate m (s_bound n) certBits).1.length
      let headOk :=
        decide (frameEnd ≤ L_out) &&
        MCSP.validCertificate m (s_bound n) certBits &&
        if L_th ≤ s_bound n + 2 then
          (decide (L_th = 0) || thBits.getD (L_th - 1) false) &&
            decide (c_gates ≤ ofBits thBits)
        else true
      let tag := BitString.binaryValue (w_fa.take 3)
      let yBits := (w_fa.drop 3).take m
      let idxY := BitString.binaryValue yBits.reverse
      let jTh := ((w_fa.drop 3).take (s_bound n + 2)).count true
      let checkBit (pos : ℕ) (val : Bool) : Bool :=
        if val then layerVer N_fn zBit width kind wire d ((x, pos), L_blk,
          w_bit.take (3 * d * L_blk))
        else !(layerVer N_fn zBit width kind wire d ((x, pos), L_blk, w_bit.drop L_blk))
      headOk &&
        if tag = 0 then checkBit (2 * idxY) true
        else if tag = 1 then
          checkBit (2 * idxY + 1) (MCSP.evalCertificate m (s_bound n) certBits yBits)
        else if tag = 2 then checkBit (2 * 2 ^ m) false
        else if tag = 3 then
          if L_th ≤ s_bound n + 2 then
            if jTh < L_th then checkBit (frameEnd + jTh) (thBits.getD jTh false) else true
          else true
        else if tag = 4 then
          if L_th ≤ s_bound n + 2 then true else checkBit (L_out - 1) true
        else true
    refine mem_SigmaP.2 ⟨List.replicate (3 * d + 3) Q_all, V_final, by simp, ?_, ?_⟩
    · -- Polynomial-time computability of `V_final`
      let encIn := encPair enc encBits
      have hx : ComputableInPolyTime (fun p : α × List Bool => enc p.1) encIn encBits :=
        (ComputableInPolyTime.of_eq (encOut := encBits) fun _ => rfl).comp
          (ComputableInPolyTime.fst enc encBits)
      have hw : ComputableInPolyTime (fun p : α × List Bool => p.2) encIn encBits :=
        ComputableInPolyTime.snd enc encBits
      have hn_u : ComputableInPolyTime (fun p : α × List Bool => (enc p.1).length)
          encIn encUnary := ComputableInPolyTime.length_bits.comp hx
      have hL_blk : ComputableInPolyTime (fun p : α × List Bool => Q_all.eval (enc p.1).length)
          encIn encUnary := (ComputableInPolyTime.unary_eval Q_all).comp hn_u
      have hL_out : ComputableInPolyTime (fun p : α × List Bool => outLen (N_fn (enc p.1)))
          encIn encNat := hout_pt.comp (hN_pt.comp hx)
      have hw_ex : ComputableInPolyTime
          (fun p : α × List Bool => p.2.take (Q_all.eval (enc p.1).length)) encIn encBits :=
        ComputableInPolyTime.bitsTakeWithInput hw hL_blk
      have hw_fa : ComputableInPolyTime
          (fun p : α × List Bool =>
            (p.2.drop (Q_all.eval (enc p.1).length)).take (Q_all.eval (enc p.1).length))
          encIn encBits :=
        ComputableInPolyTime.bitsTakeWithInput
          (ComputableInPolyTime.bitsDropWithInput hw hL_blk) hL_blk
      have hw_bit : ComputableInPolyTime
          (fun p : α × List Bool => p.2.drop (2 * Q_all.eval (enc p.1).length)) encIn encBits :=
        ComputableInPolyTime.bitsDropWithInput hw
          ((ComputableInPolyTime.const 2).unary_mul' hL_blk)
      have hm_bd : ComputableInPolyTime (fun p : α × List Bool => m_bound (enc p.1).length)
          encIn encUnary := by
        have heq : (fun p : α × List Bool => m_bound (enc p.1).length) =
            fun p => mPoly.eval (enc p.1).length := funext fun p => (hm_eq _).symm
        rw [heq]; exact (ComputableInPolyTime.unary_eval mPoly).comp hn_u
      have hs_bd : ComputableInPolyTime (fun p : α × List Bool => s_bound (enc p.1).length)
          encIn encUnary := by
        have heq : (fun p : α × List Bool => s_bound (enc p.1).length) =
            fun p => sPoly.eval (enc p.1).length := funext fun p => (hs_eq _).symm
        rw [heq]; exact (ComputableInPolyTime.unary_eval sPoly).comp hn_u
      have hm_u : ComputableInPolyTime
          (fun p : α × List Bool =>
            ((p.2.take (Q_all.eval (enc p.1).length)).take (m_bound (enc p.1).length)).count true)
          encIn encUnary :=
        ComputableInPolyTime.bitsCountWithInput
          (ComputableInPolyTime.bitsTakeWithInput hw_ex hm_bd) (.const true)
      have hcertLen_fn : ∀ {f1 f2 : α × List Bool → ℕ},
          ComputableInPolyTime f1 encIn encUnary → ComputableInPolyTime f2 encIn encUnary →
          ComputableInPolyTime (fun p => certLength (f1 p) (f2 p)) encIn encUnary := by
        intro f1 f2 hf1 hf2
        unfold certLength
        exact (hf2.unary_add' (hf1.unary_add' hf2)).unary_add'
          (hf2.unary_mul' ((ComputableInPolyTime.const 3).unary_add'
            ((ComputableInPolyTime.const 2).unary_mul' (hf1.unary_add' hf2))))
      have hcertBits : ComputableInPolyTime
          (fun p : α × List Bool =>
            ((p.2.take (Q_all.eval (enc p.1).length)).drop (m_bound (enc p.1).length)).take
              (certLength
                (((p.2.take (Q_all.eval (enc p.1).length)).take (m_bound (enc p.1).length)).count
                  true)
                (s_bound (enc p.1).length)))
          encIn encBits :=
        ComputableInPolyTime.bitsTakeWithInput
          (ComputableInPolyTime.bitsDropWithInput hw_ex hm_bd) (hcertLen_fn hm_u hs_bd)
      have h2m_b : ComputableInPolyTime
          (fun p : α × List Bool =>
            2 ^ (((p.2.take (Q_all.eval (enc p.1).length)).take
              (m_bound (enc p.1).length)).count true))
          encIn encNat := ComputableInPolyTime.binary_two_pow.comp hm_u
      have hframeEnd_b : ComputableInPolyTime
          (fun p : α × List Bool =>
            2 * 2 ^ (((p.2.take (Q_all.eval (enc p.1).length)).take
              (m_bound (enc p.1).length)).count true) + 1)
          encIn encNat :=
        ((ComputableInPolyTime.const 2).binary_mul' h2m_b).binary_add' (.const 1)
      have hLth_b : ComputableInPolyTime
          (fun p : α × List Bool =>
            outLen (N_fn (enc p.1)) -
              (2 * 2 ^ (((p.2.take (Q_all.eval (enc p.1).length)).take
                (m_bound (enc p.1).length)).count true) + 1))
          encIn encNat := hL_out.binary_sub' hframeEnd_b
      have hs2_u : ComputableInPolyTime (fun p : α × List Bool => s_bound (enc p.1).length + 2)
          encIn encUnary := hs_bd.unary_add' (.const 2)
      have hs2_b : ComputableInPolyTime (fun p : α × List Bool => s_bound (enc p.1).length + 2)
          encIn encNat := ComputableInPolyTime.unary_to_binary.comp hs2_u
      have hthCap_u : ComputableInPolyTime
          (fun p : α × List Bool =>
            min (outLen (N_fn (enc p.1)) -
              (2 * 2 ^ (((p.2.take (Q_all.eval (enc p.1).length)).take
                (m_bound (enc p.1).length)).count true) + 1))
              (s_bound (enc p.1).length + 2))
          encIn encUnary := by
        have h1 := ComputableInPolyTime.binary_min_unary' hs2_u hLth_b
        have heq : (fun p : α × List Bool =>
            min (outLen (N_fn (enc p.1)) -
              (2 * 2 ^ (((p.2.take (Q_all.eval (enc p.1).length)).take
                (m_bound (enc p.1).length)).count true) + 1))
              (s_bound (enc p.1).length + 2)) =
          fun p => min (s_bound (enc p.1).length + 2)
            (outLen (N_fn (enc p.1)) -
              (2 * 2 ^ (((p.2.take (Q_all.eval (enc p.1).length)).take
                (m_bound (enc p.1).length)).count true) + 1)) := funext fun _ => Nat.min_comm _ _
        rw [heq]; exact h1
      have hthBits : ComputableInPolyTime
          (fun p : α × List Bool =>
            ((p.2.take (Q_all.eval (enc p.1).length)).drop
              (m_bound (enc p.1).length +
                certLength (m_bound (enc p.1).length) (s_bound (enc p.1).length))).take
              (min (outLen (N_fn (enc p.1)) -
                (2 * 2 ^ (((p.2.take (Q_all.eval (enc p.1).length)).take
                  (m_bound (enc p.1).length)).count true) + 1))
                (s_bound (enc p.1).length + 2)))
          encIn encBits :=
        ComputableInPolyTime.bitsTakeWithInput
          (ComputableInPolyTime.bitsDropWithInput hw_ex
            (hm_bd.unary_add' (hcertLen_fn hm_bd hs_bd))) hthCap_u
      have hLth_le : ComputableInPolyTime
          (fun p : α × List Bool =>
            decide (outLen (N_fn (enc p.1)) -
              (2 * 2 ^ (((p.2.take (Q_all.eval (enc p.1).length)).take
                (m_bound (enc p.1).length)).count true) + 1) ≤ s_bound (enc p.1).length + 2))
          encIn encBool := ComputableInPolyTime.binary_le' hLth_b hs2_b
      have hcgates_b : ComputableInPolyTime
          (fun p : α × List Bool =>
            (readCertificate
              (((p.2.take (Q_all.eval (enc p.1).length)).take
                (m_bound (enc p.1).length)).count true)
              (s_bound (enc p.1).length)
              (((p.2.take (Q_all.eval (enc p.1).length)).drop (m_bound (enc p.1).length)).take
                (certLength
                  (((p.2.take (Q_all.eval (enc p.1).length)).take
                    (m_bound (enc p.1).length)).count true)
                  (s_bound (enc p.1).length)))).1.length)
          encIn encNat :=
        ComputableInPolyTime.unary_to_binary.comp
          ((ComputableInPolyTime.length_list encGate).comp
            ((ComputableInPolyTime.fst (encList encGate) encNat).comp
              (computableInPolyTime_readCertificate hm_u hs_bd hcertBits)))
      have hheadOk : ComputableInPolyTime
          (fun p : α × List Bool =>
            let n := (enc p.1).length
            let w_ex := p.2.take (Q_all.eval n)
            let m := (w_ex.take (m_bound n)).count true
            let certBits := (w_ex.drop (m_bound n)).take (certLength m (s_bound n))
            let frameEnd := 2 * 2 ^ m + 1
            let L_th := outLen (N_fn (enc p.1)) - frameEnd
            let thBits := (w_ex.drop (m_bound n + certLength (m_bound n) (s_bound n))).take
              (min L_th (s_bound n + 2))
            decide (frameEnd ≤ outLen (N_fn (enc p.1))) &&
            MCSP.validCertificate m (s_bound n) certBits &&
            if L_th ≤ s_bound n + 2 then
              (decide (L_th = 0) || thBits.getD (L_th - 1) false) &&
                decide ((readCertificate m (s_bound n) certBits).1.length ≤ ofBits thBits)
            else true)
          encIn encBool := by
        have h1 : ComputableInPolyTime
            (fun p : α × List Bool =>
              decide (2 * 2 ^ (((p.2.take (Q_all.eval (enc p.1).length)).take
                (m_bound (enc p.1).length)).count true) + 1 ≤ outLen (N_fn (enc p.1))))
            encIn encBool := ComputableInPolyTime.binary_le' hframeEnd_b hL_out
        have h2 := MCSP.computableInPolyTime_validCertificate hm_u hs_bd hcertBits
        have h3 : ComputableInPolyTime
            (fun p : α × List Bool =>
              let n := (enc p.1).length
              let w_ex := p.2.take (Q_all.eval n)
              let m := (w_ex.take (m_bound n)).count true
              let frameEnd := 2 * 2 ^ m + 1
              let L_th := outLen (N_fn (enc p.1)) - frameEnd
              let thBits := (w_ex.drop (m_bound n + certLength (m_bound n) (s_bound n))).take
                (min L_th (s_bound n + 2))
              if L_th ≤ s_bound n + 2 then
                (decide (L_th = 0) || thBits.getD (L_th - 1) false) &&
                  decide ((readCertificate m (s_bound n)
                    ((w_ex.drop (m_bound n)).take (certLength m (s_bound n)))).1.length ≤
                    ofBits thBits)
              else true)
            encIn encBool := by
          have hLth0 : ComputableInPolyTime
              (fun p : α × List Bool =>
                decide (outLen (N_fn (enc p.1)) -
                  (2 * 2 ^ (((p.2.take (Q_all.eval (enc p.1).length)).take
                    (m_bound (enc p.1).length)).count true) + 1) = 0))
              encIn encBool := by
            convert ComputableInPolyTime.binary_le' hLth_b (.const 0) using 1
            funext p; simp
          have hlast_idx : ComputableInPolyTime
              (fun p : α × List Bool =>
                (min (outLen (N_fn (enc p.1)) -
                  (2 * 2 ^ (((p.2.take (Q_all.eval (enc p.1).length)).take
                    (m_bound (enc p.1).length)).count true) + 1))
                  (s_bound (enc p.1).length + 2)) - 1)
              encIn encUnary := hthCap_u.unary_sub' (.const 1)
          have hlastBit : ComputableInPolyTime
              (fun p : α × List Bool =>
                let n := (enc p.1).length
                let w_ex := p.2.take (Q_all.eval n)
                let m := (w_ex.take (m_bound n)).count true
                let L_th := outLen (N_fn (enc p.1)) - (2 * 2 ^ m + 1)
                let thBits := (w_ex.drop (m_bound n + certLength (m_bound n) (s_bound n))).take
                  (min L_th (s_bound n + 2))
                thBits.getD (min L_th (s_bound n + 2) - 1) false)
              encIn encBool :=
            ComputableInPolyTime.bitsGetDWithInput hthBits hlast_idx false
          have hsz_le : ComputableInPolyTime
              (fun p : α × List Bool =>
                decide ((readCertificate
                  (((p.2.take (Q_all.eval (enc p.1).length)).take
                    (m_bound (enc p.1).length)).count true)
                  (s_bound (enc p.1).length)
                  (((p.2.take (Q_all.eval (enc p.1).length)).drop
                    (m_bound (enc p.1).length)).take
                    (certLength
                      (((p.2.take (Q_all.eval (enc p.1).length)).take
                        (m_bound (enc p.1).length)).count true)
                      (s_bound (enc p.1).length)))).1.length ≤
                  ofBits (((p.2.take (Q_all.eval (enc p.1).length)).drop
                    (m_bound (enc p.1).length +
                      certLength (m_bound (enc p.1).length) (s_bound (enc p.1).length))).take
                    (min (outLen (N_fn (enc p.1)) -
                      (2 * 2 ^ (((p.2.take (Q_all.eval (enc p.1).length)).take
                        (m_bound (enc p.1).length)).count true) + 1))
                      (s_bound (enc p.1).length + 2)))))
              encIn encBool :=
            ComputableInPolyTime.binary_le' hcgates_b (ComputableInPolyTime.bitsToNat.comp hthBits)
          have hite := hLth_le.ite ((hLth0.bool_or' hlastBit).bool_and' hsz_le) (.const true)
          convert hite using 1
          funext p
          dsimp only
          simp only [decide_eq_true_eq]
          split_ifs with hle
          · simp [Nat.min_eq_left hle]
          · rfl
        exact (h1.bool_and' h2).bool_and' h3
      have hcheckBit : ∀ {posFn : α × List Bool → ℕ} {valFn : α × List Bool → Bool},
          ComputableInPolyTime posFn encIn encNat → ComputableInPolyTime valFn encIn encBool →
          ComputableInPolyTime (fun p : α × List Bool =>
            if valFn p then
              layerVer N_fn zBit width kind wire d
                ((enc p.1, posFn p), Q_all.eval (enc p.1).length,
                  (p.2.drop (2 * Q_all.eval (enc p.1).length)).take
                    (3 * d * Q_all.eval (enc p.1).length))
            else
              !(layerVer N_fn zBit width kind wire d
                ((enc p.1, posFn p), Q_all.eval (enc p.1).length,
                  (p.2.drop (2 * Q_all.eval (enc p.1).length)).drop
                    (Q_all.eval (enc p.1).length))))
            encIn encBool := by
        intro posFn valFn hpos hval
        have hlay := computableInPolyTime_layerVer hN_pt hzBit_pt hW_pt hkind_pt hwire_pt d
        have hT := hlay.comp ((hx.prod hpos).prod
          (hL_blk.prod (ComputableInPolyTime.bitsTakeWithInput hw_bit
            ((ComputableInPolyTime.const (3 * d)).unary_mul' hL_blk))))
        have hF := ComputableInPolyTime.bool_not.comp (hlay.comp ((hx.prod hpos).prod
          (hL_blk.prod (ComputableInPolyTime.bitsDropWithInput hw_bit hL_blk))))
        exact hval.ite hT hF
      have htag : ComputableInPolyTime
          (fun p : α × List Bool =>
            BitString.binaryValue (((p.2.drop (Q_all.eval (enc p.1).length)).take
              (Q_all.eval (enc p.1).length)).take 3))
          encIn encNat :=
        ComputableInPolyTime.bitsBinaryValue.comp
          (ComputableInPolyTime.bitsTakeWithInput hw_fa (.const 3))
      have hyBits : ComputableInPolyTime
          (fun p : α × List Bool =>
            (((p.2.drop (Q_all.eval (enc p.1).length)).take
              (Q_all.eval (enc p.1).length)).drop 3).take
              (((p.2.take (Q_all.eval (enc p.1).length)).take
                (m_bound (enc p.1).length)).count true))
          encIn encBits :=
        ComputableInPolyTime.bitsTakeWithInput
          (ComputableInPolyTime.bitsDropWithInput hw_fa (.const 3)) hm_u
      have hidxY : ComputableInPolyTime
          (fun p : α × List Bool =>
            BitString.binaryValue
              (((((p.2.drop (Q_all.eval (enc p.1).length)).take
                (Q_all.eval (enc p.1).length)).drop 3).take
                (((p.2.take (Q_all.eval (enc p.1).length)).take
                  (m_bound (enc p.1).length)).count true)).reverse))
          encIn encNat :=
        ComputableInPolyTime.bitsBinaryValue.comp
          (ComputableInPolyTime.bitsReverse.comp hyBits)
      have hjTh_u : ComputableInPolyTime
          (fun p : α × List Bool =>
            ((((p.2.drop (Q_all.eval (enc p.1).length)).take
              (Q_all.eval (enc p.1).length)).drop 3).take
              (s_bound (enc p.1).length + 2)).count true)
          encIn encUnary :=
        ComputableInPolyTime.bitsCountWithInput
          (ComputableInPolyTime.bitsTakeWithInput
            (ComputableInPolyTime.bitsDropWithInput hw_fa (.const 3)) hs2_u) (.const true)
      have hjTh_b : ComputableInPolyTime
          (fun p : α × List Bool =>
            ((((p.2.drop (Q_all.eval (enc p.1).length)).take
              (Q_all.eval (enc p.1).length)).drop 3).take
              (s_bound (enc p.1).length + 2)).count true)
          encIn encNat := ComputableInPolyTime.unary_to_binary.comp hjTh_u
      have hb0 := hcheckBit ((ComputableInPolyTime.const 2).binary_mul' hidxY) (.const true)
      have hb1 := hcheckBit
        (((ComputableInPolyTime.const 2).binary_mul' hidxY).binary_add' (.const 1))
        (MCSP.computableInPolyTime_evalCertificate hm_u hs_bd hcertBits hyBits)
      have hb2 := hcheckBit ((ComputableInPolyTime.const 2).binary_mul' h2m_b) (.const false)
      have hb3_inner := hcheckBit (hframeEnd_b.binary_add' hjTh_b)
        (ComputableInPolyTime.bitsGetDWithInput hthBits hjTh_u false)
      have hb3 := hLth_le.ite
        ((ComputableInPolyTime.binary_lt' hjTh_b hLth_b).ite hb3_inner (.const true))
        (.const true)
      have hb4 := hLth_le.ite (.const true)
        (hcheckBit (hL_out.binary_sub' (.const 1)) (.const true))
      have hbody :=
        (htag.decide_eq' (.const 0)).ite hb0
          ((htag.decide_eq' (.const 1)).ite hb1
            ((htag.decide_eq' (.const 2)).ite hb2
              ((htag.decide_eq' (.const 3)).ite hb3
                ((htag.decide_eq' (.const 4)).ite hb4 (.const true)))))
      convert hheadOk.bool_and' hbody using 1
      funext p; simp [V_final, decide_eq_true_eq]
    · -- Correctness of `V_final`
      intro a
      set x := enc a
      set n := x.length
      set L_blk := Q_all.eval n
      set L_out := outLen (N_fn x)
      have hWL : width (N_fn x) ≤ 2 ^ L_blk := by
        have hq := hQ_ge n
        dsimp only [m_bound] at hq
        have hW : width (N_fn x) ≤ 2 ^ B_fn n := hW_le_pow x
        exact hW.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hbit_alt : ∀ (pos : ℕ) (val : Bool),
          evalLayeredDC (kind (N_fn x)) (wire (N_fn x)) (width (N_fn x)) (z x) d pos = val ↔
          Alternation true (List.replicate (3 * d + 1) L_blk) fun w_bit =>
            (if val then layerVer N_fn zBit width kind wire d
                ((x, pos), L_blk, w_bit.take (3 * d * L_blk))
              else !(layerVer N_fn zBit width kind wire d
                ((x, pos), L_blk, w_bit.drop L_blk))) = true := by
        intro pos val
        cases val
        · have hrep : List.replicate (3 * d + 1) L_blk = L_blk :: List.replicate (3 * d) L_blk := by
            rw [List.replicate_succ]
          rw [hrep]
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true', Bool.eq_false_iff]
          rw [alternation_ignore_head (P := fun v =>
                ¬ layerVer N_fn zBit width kind wire d ((x, pos), L_blk, v) = true),
            ← not_alternation,
            ← evalLayeredDC_iff_alternation_layerVer hzBit_eq x L_blk hWL d pos]
        · have hrep : List.replicate (3 * d + 1) L_blk =
          List.replicate (3 * d) L_blk ++ [L_blk] := by
            rw [List.replicate_succ']
          have hsum : (List.replicate (3 * d) L_blk).sum = 3 * d * L_blk := by
            simp [List.sum_replicate]
          rw [hrep]
          simp only [↓reduceIte, ← hsum]
          rw [alternation_ignore_last (P := fun v =>
            layerVer N_fn zBit width kind wire d ((x, pos), L_blk, v) = true)]
          exact evalLayeredDC_iff_alternation_layerVer hzBit_eq x L_blk hWL d pos
      have hbit_true : ∀ pos : ℕ,
          evalLayeredDC (kind (N_fn x)) (wire (N_fn x)) (width (N_fn x)) (z x) d pos = true ↔
          Alternation true (List.replicate (3 * d + 1) L_blk) fun w_bit =>
            layerVer N_fn zBit width kind wire d
              ((x, pos), L_blk, w_bit.take (3 * d * L_blk)) = true := fun pos => by
        simpa only [↓reduceIte] using hbit_alt pos true
      have hbit_false : ∀ pos : ℕ,
          evalLayeredDC (kind (N_fn x)) (wire (N_fn x)) (width (N_fn x)) (z x) d pos = false ↔
          Alternation true (List.replicate (3 * d + 1) L_blk) fun w_bit =>
            (!(layerVer N_fn zBit width kind wire d
              ((x, pos), L_blk, w_bit.drop L_blk))) = true := fun pos => by
        simpa only [Bool.false_eq_true, ↓reduceIte] using hbit_alt pos false
      have hrep_top :
          (List.replicate (3 * d + 3) Q_all).map (fun q => q.eval n) =
            L_blk :: L_blk :: List.replicate (3 * d + 1) L_blk := by
        rw [List.map_replicate, show 3 * d + 3 = 1 + 1 + (3 * d + 1) by omega]
        simp [List.replicate_add, L_blk]
      rw [hrep_top, hpad_iff a, hR_iff (z x), encBits_apply, hz_len x]
      simp only [alternation_true_cons, alternation_false_cons, Set.mem_image]
      constructor
      · rintro ⟨inst, hinst_mem, hinst_eq⟩
        obtain ⟨hm_le, hcomp_le⟩ := hinst_bounds x inst hinst_eq.symm
        have hlen_out : L_out = (MCSP.encInstance inst).length := by
          simpa using congrArg List.length hinst_eq.symm
        have hframe_le : 2 * 2 ^ inst.arity + 1 ≤ L_out := by
          rw [hlen_out, MCSP.encInstance_apply, length_encPair, encBits_apply, List.length_ofFn]
          omega
        set m := inst.arity
        set S_cap := min (s_bound n) inst.threshold
        have hC_le : complexity interpretation (single inst.function) ≤ S_cap :=
          le_min hcomp_le hinst_mem
        obtain ⟨C, hC_comp, hC_sz⟩ := complexity_le_iff.1 hC_le
        have hC_sb : C.size ≤ s_bound n := hC_sz.trans (Nat.min_le_left _ _)
        have hC_th : C.size ≤ inst.threshold := hC_sz.trans (Nat.min_le_right _ _)
        set uCert := certificate m (s_bound n) C.code.1 (C.outputs 0).toNat
        have huCert_len : uCert.length = certLength m (s_bound n) :=
          length_certificate_code C hC_sb
        have hread : readCertificate m (s_bound n) uCert = (C.code.1, (C.outputs 0).toNat) := by
          simpa using readCertificate_certificate_code_append C hC_sb []
        have huCert_valid : MCSP.validCertificate m (s_bound n) uCert = true := by
          simp only [MCSP.validCertificate, hread, Bool.and_eq_true, codeCheck_eq_true_iff,
            decide_eq_true_eq]
          have hcode_ok : Program.IsCodeFrom signature m 0 C.code.1 :=
            (Circuit.isSome_ofCode_iff.1 (by simp : (Circuit.ofCode m 1 C.code).isSome)).1
          exact ⟨hcode_ok, by rw [Circuit.length_code_fst]; exact (C.outputs 0).toNat_lt⟩
        have huCert_eval : ∀ y : BitString m,
            MCSP.evalCertificate m (s_bound n) uCert (List.ofFn y) = inst.function y := by
          intro y
          simp only [MCSP.evalCertificate, hread, ← Circuit.eval_eq_evalOutput]
          exact Circuit.computes_single_iff.1 hC_comp y
        set L_th := L_out - (2 * 2 ^ m + 1)
        have hLth_eq : L_th = (encNat inst.threshold).length := by
          dsimp only [L_th, m]
          rw [hlen_out, MCSP.encInstance_apply, length_encPair, encBits_apply, List.length_ofFn]
          simp only []
          omega
        set uArity := unaryField (m_bound n) m
        set certDiff := certLength (m_bound n) (s_bound n) - certLength m (s_bound n)
        set uCertPad := uCert ++ List.replicate certDiff false
        set thCap := min L_th (s_bound n + 2)
        set uTh := (encNat inst.threshold).take thCap
        have huArity_len : uArity.length = m_bound n := length_unaryField _ _ hm_le
        have hcertMono : certLength m (s_bound n) ≤ certLength (m_bound n) (s_bound n) :=
          certLength_mono_left hm_le (s_bound n)
        have huCertPad_len : uCertPad.length = certLength (m_bound n) (s_bound n) := by
          simp [uCertPad, huCert_len, certDiff]; omega
        have huTh_len : uTh.length = thCap := by
          simp only [uTh, List.length_take, thCap]
          omega
        have htot_le : uArity.length + uCertPad.length + uTh.length ≤ L_blk := by
          rw [huArity_len, huCertPad_len, huTh_len]
          have hq := hQ_ge n
          have : thCap ≤ s_bound n + 2 := Nat.min_le_right _ _
          omega
        set w_ex := uArity ++ uCertPad ++ uTh ++
          List.replicate (L_blk - (uArity.length + uCertPad.length + uTh.length)) false
        have hw_ex_len : w_ex.length = L_blk := by
          simp only [w_ex, List.length_append, List.length_replicate]; omega
        have hm_read : (w_ex.take (m_bound n)).count true = m := by
          have : w_ex.take (m_bound n) = uArity := by
            simp only [w_ex, List.append_assoc]
            rw [List.take_left' huArity_len]
          rw [this]; exact count_unaryField _ _
        have hcert_read : (w_ex.drop (m_bound n)).take (certLength m (s_bound n)) = uCert := by
          simp only [w_ex, uCertPad, List.append_assoc]
          rw [List.drop_left' huArity_len, List.take_left' huCert_len]
        have hth_read :
            (w_ex.drop (m_bound n + certLength (m_bound n) (s_bound n))).take thCap = uTh := by
          have hpref : (uArity ++ uCertPad).length =
              m_bound n + certLength (m_bound n) (s_bound n) := by
            rw [List.length_append, huArity_len, huCertPad_len]
          simp only [w_ex, List.append_assoc]
          rw [← List.append_assoc uArity uCertPad, List.drop_left' hpref,
            List.take_left' huTh_len]
        have hhead_true :
            (decide (2 * 2 ^ m + 1 ≤ L_out) &&
              MCSP.validCertificate m (s_bound n) uCert &&
              if L_th ≤ s_bound n + 2 then
                (decide (L_th = 0) || uTh.getD (L_th - 1) false) &&
                  decide ((readCertificate m (s_bound n) uCert).1.length ≤ ofBits uTh)
              else true) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, hframe_le, huCert_valid, true_and]
          split_ifs with hle
          · have huTh_eq : uTh = inst.threshold.bits := by
              simp only [uTh, thCap, Nat.min_eq_left hle, hLth_eq, List.take_length, encNat_apply]
            rw [huTh_eq, hread, Circuit.length_code_fst, ofBits_eq_self_bits]
            simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
            refine ⟨?_, hC_th⟩
            rcases Nat.eq_zero_or_pos inst.threshold with h0 | hpos
            · left; rw [hLth_eq, encNat_apply, h0]; simp
            · right
              have hlen_bits : L_th = inst.threshold.bits.length := by
                rw [hLth_eq, encNat_apply]
              rw [hlen_bits]
              exact getD_bits_last_true hpos
          · rfl
        have hout_at : ∀ (pos : ℕ) (hpos : pos < L_out),
            evalLayeredDC (kind (N_fn x)) (wire (N_fn x)) (width (N_fn x)) (z x) d pos =
              (MCSP.encInstance inst)[pos]'(by omega) := by
          intro pos hpos
          have hpos' : pos < outLen (N_fn x) := hpos
          have := congrArg (fun l => l[pos]?) hinst_eq.symm
          simp only [List.getElem?_ofFn, hpos', ↓reduceDIte,
            List.getElem?_eq_getElem (by omega : pos < (MCSP.encInstance inst).length)] at this
          exact Option.some.inj this
        refine ⟨w_ex, hw_ex_len, fun w_fa hw_fa => ?_⟩
        -- Normalize `w_ex`, `w_fa`, `w_bit` inside `V_final`
        have hcongr_v : ∀ v : List Bool,
            let w := w_ex ++ (w_fa ++ v)
            w.take L_blk = w_ex ∧ (w.drop L_blk).take L_blk = w_fa ∧ w.drop (2 * L_blk) = v := by
          intro v
          refine ⟨List.take_left' hw_ex_len, ?_, ?_⟩
          · rw [List.drop_left' hw_ex_len, List.take_left' hw_fa]
          · rw [two_mul, ← List.drop_drop, List.drop_left' hw_ex_len, List.drop_left' hw_fa]
        have hgoal_congr :
            Alternation true (List.replicate (3 * d + 1) L_blk)
              (fun v => V_final (a, w_ex ++ (w_fa ++ v)) = true) ↔
            Alternation true (List.replicate (3 * d + 1) L_blk) (fun v =>
              let tag := BitString.binaryValue (w_fa.take 3)
              let yBits := (w_fa.drop 3).take m
              let idxY := BitString.binaryValue yBits.reverse
              let jTh := ((w_fa.drop 3).take (s_bound n + 2)).count true
              let checkBit (pos : ℕ) (val : Bool) : Bool :=
                if val then layerVer N_fn zBit width kind wire d
                    ((x, pos), L_blk, v.take (3 * d * L_blk))
                else !(layerVer N_fn zBit width kind wire d ((x, pos), L_blk, v.drop L_blk))
              (if tag = 0 then checkBit (2 * idxY) true
                else if tag = 1 then
                  checkBit (2 * idxY + 1) (MCSP.evalCertificate m (s_bound n) uCert yBits)
                else if tag = 2 then checkBit (2 * 2 ^ m) false
                else if tag = 3 then
                  if L_th ≤ s_bound n + 2 then
                    if jTh < L_th then checkBit (2 * 2 ^ m + 1 + jTh) (uTh.getD jTh false)
                    else true
                  else true
                else if tag = 4 then
                  if L_th ≤ s_bound n + 2 then true else checkBit (L_out - 1) true
                else true) = true) := by
          refine alternation_congr fun v => ?_
          obtain ⟨ht1, ht2, hd2⟩ := hcongr_v v
          simp only [V_final, ht1, ht2, hd2, hm_read, hcert_read, hth_read, hhead_true,
            Bool.true_and, x, n, L_blk, L_out, L_th, thCap]
        rw [hgoal_congr]
        set tag := BitString.binaryValue (w_fa.take 3)
        set yBits := (w_fa.drop 3).take m
        set idxY := BitString.binaryValue yBits.reverse
        set jTh := ((w_fa.drop 3).take (s_bound n + 2)).count true
        have hyBits_len : yBits.length = m := by
          have hm_le' : m ≤ m_bound n := hm_le
          have hq := hQ_ge n
          have : m + 3 ≤ L_blk := by omega
          simp [yBits, hw_fa]; omega
        let yBS : BitString m := fun j => yBits[j.val]'(by omega)
        have hyBS_ofFn : List.ofFn yBS = yBits := by
          apply List.ext_getElem (by simp [hyBits_len]) fun i hi1 hi2 => by simp [yBS]
        have hidxY_eq : idxY = (BitString.equivFin m yBS).val := by
          simp only [idxY, ← hyBS_ofFn, BitString.binaryValue_reverse_ofFn]
        have hidxY_lt : idxY < 2 ^ m := by rw [hidxY_eq]; exact (BitString.equivFin m yBS).isLt
        change Alternation true (List.replicate (3 * d + 1) L_blk) (fun v =>
          let checkBit (pos : ℕ) (val : Bool) : Bool :=
            if val then layerVer N_fn zBit width kind wire d
                ((x, pos), L_blk, v.take (3 * d * L_blk))
            else !(layerVer N_fn zBit width kind wire d ((x, pos), L_blk, v.drop L_blk))
          (if tag = 0 then checkBit (2 * idxY) true
            else if tag = 1 then
              checkBit (2 * idxY + 1) (MCSP.evalCertificate m (s_bound n) uCert yBits)
            else if tag = 2 then checkBit (2 * 2 ^ m) false
            else if tag = 3 then
              if L_th ≤ s_bound n + 2 then
                if jTh < L_th then checkBit (2 * 2 ^ m + 1 + jTh) (uTh.getD jTh false)
                else true
              else true
            else if tag = 4 then
              if L_th ≤ s_bound n + 2 then true else checkBit (L_out - 1) true
            else true) = true)
        by_cases ht0 : tag = 0
        · simp only [ht0, ↓reduceIte]
          rw [← hbit_true (2 * idxY), hout_at (2 * idxY) (by omega)]
          simp only [MCSP.encInstance_apply, encPair_apply, encBits_apply]
          have hidx_a : idxY < 2 ^ inst.arity := hidxY_lt
          rw [List.getElem_append_left (by rw [length_frame, List.length_ofFn]; omega),
            getElem_frame]
          simp [hidx_a]
        · by_cases ht1 : tag = 1
          · simp only [ht1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
            rw [← hbit_alt (2 * idxY + 1) _, hout_at (2 * idxY + 1) (by omega),
              ← hyBS_ofFn, huCert_eval yBS]
            simp only [MCSP.encInstance_apply, encPair_apply, encBits_apply]
            have hidx_a : idxY < 2 ^ inst.arity := hidxY_lt
            rw [List.getElem_append_left (by rw [length_frame, List.length_ofFn]; omega),
              getElem_frame]
            have hlt2 : 2 * idxY + 1 < 2 * (List.ofFn inst.table).length := by simp; omega
            have hmod : ¬ (2 * idxY + 1) % 2 = 0 := by omega
            have hdiv : (2 * idxY + 1) / 2 = idxY := by omega
            simp only [hlt2, ↓reduceDIte, hmod, ↓reduceIte, hdiv, List.getElem_ofFn,
              MCSP.Instance.function]
            exact congrArg inst.table (Fin.ext hidxY_eq)
          · by_cases ht2 : tag = 2
            · simp only [ht2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
                Bool.false_eq_true, ↓reduceIte]
              rw [← hbit_false (2 * 2 ^ m), hout_at (2 * 2 ^ m) (by omega)]
              simp only [MCSP.encInstance_apply, encPair_apply, encBits_apply]
              have hm_eq_a : 2 ^ m = 2 ^ inst.arity := rfl
              rw [List.getElem_append_left (by rw [length_frame, List.length_ofFn]; omega),
                getElem_frame]
              simp [hm_eq_a]
            · by_cases ht3 : tag = 3
              · simp only [ht3, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
                  show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
                by_cases hle : L_th ≤ s_bound n + 2
                · simp only [hle, ↓reduceIte]
                  by_cases hj : jTh < L_th
                  · simp only [hj, ↓reduceIte]
                    rw [← hbit_alt (2 * 2 ^ m + 1 + jTh) _,
                      hout_at (2 * 2 ^ m + 1 + jTh) (by omega)]
                    simp only [MCSP.encInstance_apply, encPair_apply, encBits_apply]
                    have hm_eq_a : 2 ^ m = 2 ^ inst.arity := rfl
                    rw [List.getElem_append_right (by rw [length_frame, List.length_ofFn]; omega)]
                    have hsub : 2 * 2 ^ m + 1 + jTh - (frame (List.ofFn inst.table)).length =
                        jTh := by rw [length_frame, List.length_ofFn]; omega
                    simp only [hsub, uTh, thCap, Nat.min_eq_left hle, hLth_eq, List.take_length,
                      List.getD_eq_getElem?_getD,
                      List.getElem?_eq_getElem (by omega : jTh < (encNat inst.threshold).length),
                      Option.getD_some]
                  · simp only [hj, ↓reduceIte]; exact alternation_const.2 trivial
                · simp only [hle, ↓reduceIte]; exact alternation_const.2 trivial
              · by_cases ht4 : tag = 4
                · simp only [ht4, show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide,
                    show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide, ↓reduceIte]
                  by_cases hle : L_th ≤ s_bound n + 2
                  · simp only [hle, ↓reduceIte]; exact alternation_const.2 trivial
                  · simp only [hle, ↓reduceIte]
                    have hLth_pos : 0 < L_th := by omega
                    have hth_pos : 0 < inst.threshold := by
                      by_contra h0; push Not at h0
                      have : inst.threshold = 0 := by omega
                      rw [this, encNat_apply, Nat.zero_bits] at hLth_eq
                      simp at hLth_eq; omega
                    rw [← hbit_true (L_out - 1), hout_at (L_out - 1) (by omega)]
                    simp only [MCSP.encInstance_apply, encPair_apply, encBits_apply]
                    have hm_eq_a : 2 ^ m = 2 ^ inst.arity := rfl
                    rw [List.getElem_append_right (by rw [length_frame, List.length_ofFn]; omega)]
                    have hsub : L_out - 1 - (frame (List.ofFn inst.table)).length =
                        inst.threshold.bits.length - 1 := by
                      rw [length_frame, List.length_ofFn]
                      have : L_th = inst.threshold.bits.length := by rw [hLth_eq, encNat_apply]
                      omega
                    have hlt_b : L_out - 1 - (frame (List.ofFn inst.table)).length <
                        (encNat inst.threshold).length := by
                      rw [encNat_apply, hsub]; have := hLth_eq; rw [encNat_apply] at this; omega
                    have hlast := getD_bits_last_true hth_pos
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by
                      have := hLth_eq; rw [encNat_apply] at this; omega), Option.getD_some] at hlast
                    simpa only [encNat_apply, hsub] using hlast
                · simp only [ht0, ht1, ht2, ht3, ht4, ↓reduceIte]
                  exact alternation_const.2 trivial
      · -- Backward direction: reconstruct `inst ∈ MCSP` with `MCSP.encInstance inst = Out(z x)`
        rintro ⟨w_ex, hw_ex, hall⟩
        set m := (w_ex.take (m_bound n)).count true
        have hm_le : m ≤ m_bound n :=
          (List.count_le_length ..).trans (List.length_take_le _ _)
        set certBits := (w_ex.drop (m_bound n)).take (certLength m (s_bound n))
        set frameEnd := 2 * 2 ^ m + 1
        set L_th := L_out - frameEnd
        set thCap := min L_th (s_bound n + 2)
        set thBits := (w_ex.drop (m_bound n + certLength (m_bound n) (s_bound n))).take thCap
        have hLblk_ge : m_bound n + certLength (m_bound n) (s_bound n) + (s_bound n + 2) + 8 ≤
            L_blk := hQ_ge n
        -- Extract `headOk = true` using `w_fa = List.replicate L_blk true` (tag = 7)
        have hhead_true :
            (decide (frameEnd ≤ L_out) &&
              MCSP.validCertificate m (s_bound n) certBits &&
              if L_th ≤ s_bound n + 2 then
                (decide (L_th = 0) || thBits.getD (L_th - 1) false) &&
                  decide ((readCertificate m (s_bound n) certBits).1.length ≤ ofBits thBits)
              else true) = true := by
          have h7 := hall (List.replicate L_blk true) List.length_replicate
          have htag7 : BitString.binaryValue ((List.replicate L_blk true).take 3) = 7 := by
            rw [List.take_replicate, Nat.min_eq_left (by omega : 3 ≤ L_blk)]
            decide
          have hcongr7 :
              Alternation true (List.replicate (3 * d + 1) L_blk)
                (fun v => V_final (a, w_ex ++ (List.replicate L_blk true ++ v)) = true) ↔
              Alternation true (List.replicate (3 * d + 1) L_blk)
                (fun _ =>
                  (decide (frameEnd ≤ L_out) &&
                    MCSP.validCertificate m (s_bound n) certBits &&
                    if L_th ≤ s_bound n + 2 then
                      (decide (L_th = 0) || thBits.getD (L_th - 1) false) &&
                        decide ((readCertificate m (s_bound n) certBits).1.length ≤ ofBits thBits)
                    else true) = true) := by
            refine alternation_congr fun v => ?_
            have ht1 : (w_ex ++ (List.replicate L_blk true ++ v)).take L_blk = w_ex :=
              List.take_left' hw_ex
            have ht2 : ((w_ex ++ (List.replicate L_blk true ++ v)).drop L_blk).take L_blk =
                List.replicate L_blk true := by
              rw [List.drop_left' hw_ex, List.take_left' List.length_replicate]
            simp only [V_final, ht1, ht2, htag7, x, n, L_blk, L_out, m, certBits, frameEnd, L_th,
              thCap, thBits]
            norm_num
          rw [hcongr7, alternation_const] at h7
          exact h7
        have hhead_raw := hhead_true
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hhead_true
        rcases hhead_true with ⟨⟨hframe_le, hvalid⟩, hth_cond⟩
        -- Decode `C : Circuit signature m 1` from `certBits` with EXACT size `r.1.length`
        set r := readCertificate m (s_bound n) certBits
        have hvalid' := hvalid
        simp only [MCSP.validCertificate, Bool.and_eq_true, codeCheck_eq_true_iff,
          decide_eq_true_eq] at hvalid'
        have hsomeC : (Circuit.ofCode m 1 (r.1, [r.2]) : Option (Circuit signature m 1)).isSome :=
          Circuit.isSome_ofCode_iff.2 ⟨hvalid'.1, rfl, by simpa using hvalid'.2⟩
        obtain ⟨C, hC_some⟩ := Option.isSome_iff_exists.1 hsomeC
        have hC_code : C.code = (r.1, [r.2]) := Circuit.code_of_ofCode_eq_some hC_some
        have hC_sz_eq : C.size = r.1.length := by rw [← Circuit.length_code_fst, hC_code]
        have hC_sz_sb : C.size ≤ s_bound n := hC_sz_eq ▸ length_readCertificate_le _ _ _
        have hC_eval : ∀ y : BitString m,
            C.eval interpretation y 0 =
              MCSP.evalCertificate m (s_bound n) certBits (List.ofFn y) := by
          intro y
          have hout0 : (C.outputs 0).toNat = r.2 := by
            have := congrArg (fun p => p.2.headD 0) hC_code
            simpa [Circuit.code] using this
          rw [Circuit.eval_eq_evalOutput, hout0, show C.code.1 = r.1 by rw [hC_code]]
          rfl
        -- Helper to extract bit checks for any `w_fa` of length `L_blk`
        have hfa_extract : ∀ (w_fa : List Bool) (hw_fa : w_fa.length = L_blk),
            Alternation true (List.replicate (3 * d + 1) L_blk) fun v =>
              let tag := BitString.binaryValue (w_fa.take 3)
              let yBits := (w_fa.drop 3).take m
              let idxY := BitString.binaryValue yBits.reverse
              let jTh := ((w_fa.drop 3).take (s_bound n + 2)).count true
              let checkBit (pos : ℕ) (val : Bool) : Bool :=
                if val then layerVer N_fn zBit width kind wire d
                    ((x, pos), L_blk, v.take (3 * d * L_blk))
                else !(layerVer N_fn zBit width kind wire d ((x, pos), L_blk, v.drop L_blk))
              (if tag = 0 then checkBit (2 * idxY) true
                else if tag = 1 then
                  checkBit (2 * idxY + 1) (MCSP.evalCertificate m (s_bound n) certBits yBits)
                else if tag = 2 then checkBit (2 * 2 ^ m) false
                else if tag = 3 then
                  if L_th ≤ s_bound n + 2 then
                    if jTh < L_th then checkBit (frameEnd + jTh) (thBits.getD jTh false) else true
                  else true
                else if tag = 4 then
                  if L_th ≤ s_bound n + 2 then true else checkBit (L_out - 1) true
                else true) = true := by
          intro w_fa hw_fa
          have hfa := hall w_fa hw_fa
          refine (alternation_congr fun v => ?_).1 hfa
          have ht1 : (w_ex ++ (w_fa ++ v)).take L_blk = w_ex := List.take_left' hw_ex
          have ht2 : ((w_ex ++ (w_fa ++ v)).drop L_blk).take L_blk = w_fa := by
            rw [List.drop_left' hw_ex, List.take_left' hw_fa]
          have hd2 : (w_ex ++ (w_fa ++ v)).drop (2 * L_blk) = v := by
            rw [two_mul, ← List.drop_drop, List.drop_left' hw_ex, List.drop_left' hw_fa]
          simp only [V_final, ht1, ht2, hd2, x, n, L_blk, L_out, m, certBits, frameEnd, L_th,
            thCap, thBits]
          simp only [m, certBits, frameEnd, L_th, thCap, thBits, L_out, n, x] at hhead_raw
          rw [hhead_raw, Bool.true_and]
        -- Extract all 5 tag properties
        have hbit_even : ∀ y : BitString m,
            evalLayeredDC (kind (N_fn x)) (wire (N_fn x)) (width (N_fn x)) (z x) d
              (2 * (BitString.equivFin m y).val) = true := by
          intro y
          let w_fa := [false, false, false] ++ List.ofFn y ++
            List.replicate (L_blk - (3 + m)) false
          have hlen : w_fa.length = L_blk := by simp [w_fa]; omega
          have h0 := hfa_extract w_fa hlen
          have htag0 : BitString.binaryValue (w_fa.take 3) = 0 := by
            simp only [w_fa, List.append_assoc]
            rw [List.take_left' (show ([false, false, false] : List Bool).length = 3 by rfl)]
            decide
          have hy0 : (w_fa.drop 3).take m = List.ofFn y := by
            simp only [w_fa, List.append_assoc]
            rw [List.drop_left' (show ([false, false, false] : List Bool).length = 3 by rfl),
              List.take_left' List.length_ofFn]
          simp only [htag0, hy0, BitString.binaryValue_reverse_ofFn, ↓reduceIte] at h0
          exact (hbit_true _).2 h0
        have hbit_odd : ∀ y : BitString m,
            evalLayeredDC (kind (N_fn x)) (wire (N_fn x)) (width (N_fn x)) (z x) d
              (2 * (BitString.equivFin m y).val + 1) = C.eval interpretation y 0 := by
          intro y
          let w_fa := [false, false, true] ++ List.ofFn y ++
            List.replicate (L_blk - (3 + m)) false
          have hlen : w_fa.length = L_blk := by simp [w_fa]; omega
          have h1 := hfa_extract w_fa hlen
          have htag1 : BitString.binaryValue (w_fa.take 3) = 1 := by
            simp only [w_fa, List.append_assoc]
            rw [List.take_left' (show ([false, false, true] : List Bool).length = 3 by rfl)]
            decide
          have hy1 : (w_fa.drop 3).take m = List.ofFn y := by
            simp only [w_fa, List.append_assoc]
            rw [List.drop_left' (show ([false, false, true] : List Bool).length = 3 by rfl),
              List.take_left' List.length_ofFn]
          simp only [htag1, hy1, BitString.binaryValue_reverse_ofFn, ↓reduceIte,
            show (1 : ℕ) ≠ 0 by decide] at h1
          rw [hC_eval y]
          exact (hbit_alt _ _).2 h1
        have hbit_sep :
            evalLayeredDC (kind (N_fn x)) (wire (N_fn x)) (width (N_fn x)) (z x) d
              (2 * 2 ^ m) = false := by
          let w_fa := [false, true, false] ++ List.replicate (L_blk - 3) false
          have hlen : w_fa.length = L_blk := by simp [w_fa]; omega
          have h2 := hfa_extract w_fa hlen
          have htag2 : BitString.binaryValue (w_fa.take 3) = 2 := by
            rw [List.take_left' (show ([false, true, false] : List Bool).length = 3 by rfl)]
            decide
          simp only [htag2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠
            1 by decide, ↓reduceIte] at h2
          exact (hbit_false _).2 h2
        set outList := List.ofFn fun i : Fin L_out =>
          evalLayeredDC (kind (N_fn x)) (wire (N_fn x)) (width (N_fn x)) (z x) d i.val
        set thRaw := outList.drop frameEnd
        have hthRaw_len : thRaw.length = L_th := by simp [thRaw, outList, L_th]
        set th := ofBits thRaw
        have hth_props : th.bits = thRaw ∧ C.size ≤ th := by
          by_cases hle : L_th ≤ s_bound n + 2
          · simp only [hle, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
              decide_eq_true_eq] at hth_cond
            have hthBits_len : thBits.length = L_th := by
              have hlen_w : (w_ex.drop (m_bound n + certLength (m_bound n) (s_bound n))).length =
                  L_blk - (m_bound n + certLength (m_bound n) (s_bound n)) := by
                simp [hw_ex]
              simp only [thBits, List.length_take, hlen_w, thCap, Nat.min_eq_left hle]
              omega
            have hraw_eq : thRaw = thBits := by
              apply List.ext_getElem (by rw [hthRaw_len, hthBits_len])
              intro j hj1 hj2
              have hjL : j < L_th := by omega
              let w_fa := [false, true, true] ++ unaryField (s_bound n + 2) j ++
                List.replicate (L_blk - (3 + (s_bound n + 2))) false
              have hlen : w_fa.length = L_blk := by
                simp only [w_fa, List.length_append, List.length_cons, List.length_nil,
                  length_unaryField _ _ (by omega : j ≤ s_bound n + 2), List.length_replicate]
                omega
              have h3 := hfa_extract w_fa hlen
              have htag3 : BitString.binaryValue (w_fa.take 3) = 3 := by
                simp only [w_fa, List.append_assoc]
                rw [List.take_left' (show ([false, true, true] : List Bool).length = 3 by rfl)]
                decide
              have hj3 : ((w_fa.drop 3).take (s_bound n + 2)).count true = j := by
                simp only [w_fa, List.append_assoc]
                rw [List.drop_left' (show ([false, true, true] : List Bool).length = 3 by rfl),
                  List.take_left' (length_unaryField _ _ (by omega : j ≤ s_bound n + 2)),
                  count_unaryField]
              simp only [htag3, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
                show (3 : ℕ) ≠ 2 by decide, hle, hj3, hjL, ↓reduceIte] at h3
              have hbit := (hbit_alt (frameEnd + j) (thBits.getD j false)).2 h3
              have hget_raw : thRaw[j] =
                  evalLayeredDC (kind (N_fn x)) (wire (N_fn x)) (width (N_fn x)) (z x) d
                    (frameEnd + j) := by
                simp [thRaw, outList]
              rw [hget_raw, hbit, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2,
                Option.getD_some]
            have hth_eq : th = ofBits thBits := by rw [← hraw_eq]
            rw [hth_eq, hraw_eq]
            refine ⟨ofBits_bits_eq thBits ?_, ?_⟩
            · rw [hthBits_len]; exact hth_cond.1
            · rw [hC_sz_eq]; exact hth_cond.2
          · let w_fa := [true, false, false] ++ List.replicate (L_blk - 3) false
            have hlen : w_fa.length = L_blk := by simp [w_fa]; omega
            have h4 := hfa_extract w_fa hlen
            have htag4 : BitString.binaryValue (w_fa.take 3) = 4 := by
              rw [List.take_left' (show ([true, false, false] : List Bool).length = 3 by rfl)]
              decide
            simp only [htag4, show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide,
              show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide, hle, ↓reduceIte] at h4
            have hlast_ev := (hbit_true (L_out - 1)).2 h4
            have hlast_raw : thRaw.getD (thRaw.length - 1) false = true := by
              rw [hthRaw_len, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
                Option.getD_some]
              simp only [thRaw, outList, List.getElem_drop, List.getElem_ofFn]
              have heq_pos : frameEnd + (L_th - 1) = L_out - 1 := by omega
              rw [heq_pos]; exact hlast_ev
            refine ⟨ofBits_bits_eq thRaw (Or.inr hlast_raw), ?_⟩
            have hpow := two_pow_le_ofBits_of_last_true thRaw (by omega) hlast_raw
            have hsb_lt : s_bound n < 2 ^ (thRaw.length - 1) := by
              have h1 : s_bound n < 2 ^ (s_bound n) := Nat.lt_two_pow_self
              have h2 : s_bound n ≤ thRaw.length - 1 := by omega
              exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) h2)
            omega
        let inst : MCSP.Instance :=
          ⟨m, MCSP.truthTable m (fun y => C.eval interpretation y 0), th⟩
        refine ⟨inst, ?_, ?_⟩
        · exact MCSP.mem_iff_exists_circuit.2
            ⟨C, Circuit.computes_single_iff.2 fun y => by simp [inst, MCSP.Instance.function],
              hth_props.2⟩
        · apply List.ext_getElem
          · simp only [MCSP.encInstance_apply, length_encPair, encBits_apply, List.length_ofFn,
              encNat_apply, inst, hth_props.1, hthRaw_len, outList, L_th, frameEnd]
            omega
          · intro i hi1 hi2
            simp only [outList, List.length_ofFn] at hi2
            simp only [MCSP.encInstance_apply, encPair_apply, encBits_apply, encNat_apply,
              hth_props.1, inst]
            by_cases hltF : i < frameEnd
            · rw [List.getElem_append_left (by rw [length_frame, List.length_ofFn]; exact hltF),
                getElem_frame]
              by_cases hlt2m : i < 2 * 2 ^ m
              · have hlt2m' : i < 2 * (List.ofFn (MCSP.truthTable m
                    (fun y => C.eval interpretation y 0))).length := by simp; omega
                simp only [hlt2m', ↓reduceDIte]
                set q := i / 2
                have hq : q < 2 ^ m := by omega
                let y := (BitString.equivFin m).symm ⟨q, hq⟩
                have hy_eq : (BitString.equivFin m y).val = q := by simp [y]
                by_cases hev : i % 2 = 0
                · simp only [hev, ↓reduceIte, outList, List.getElem_ofFn]
                  have hi_eq : i = 2 * (BitString.equivFin m y).val := by omega
                  rw [hi_eq, hbit_even y]
                · simp only [hev, ↓reduceIte, List.getElem_ofFn, MCSP.truthTable_apply,
                    outList]
                  have hi_eq : i = 2 * (BitString.equivFin m y).val + 1 := by omega
                  have hodd := hbit_odd y
                  rw [← hi_eq] at hodd
                  rw [hodd]
              · have hlt2m' : ¬ i < 2 * (List.ofFn (MCSP.truthTable m
                    (fun y => C.eval interpretation y 0))).length := by simp; omega
                simp only [hlt2m', ↓reduceDIte, outList, List.getElem_ofFn]
                have hi_eq : i = 2 * 2 ^ m := by omega
                rw [hi_eq, hbit_sep]
            · rw [List.getElem_append_right (by rw [length_frame, List.length_ofFn]; omega)]
              have hsub : i - (frame (List.ofFn (MCSP.truthTable m
                  (fun y => C.eval interpretation y 0)))).length = i - frameEnd := by
                rw [length_frame, List.length_ofFn]
              simp only [thRaw, outList, List.getElem_drop, List.getElem_ofFn, hsub]
              exact congrArg
                (evalLayeredDC (kind (N_fn x)) (wire (N_fn x)) (width (N_fn x)) (z x) d)
                (by omega)
  exact SigmaP_subset_PPolyOn_of_NP_subset_PPoly hNP (3 * d + 3) hA_SigmaP

end Papers.toc_v013a004
