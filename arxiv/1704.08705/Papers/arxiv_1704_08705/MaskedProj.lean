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

public import Papers.arxiv_1704_08705.ECFollow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pure-FO Popcount and Masked Sequence Projection

Formalizes pure-`IsFO` popcount on `D`-tuple bitmasks (`tuplePopCountSliceFOM`,
`tuplePopCountPrefixFOM`) using `FOMFormula.bitSumFOM` on `O(1)` chunks of width
`≤ max 1 (Nat.log 2 (n - 1))`, and pure-`IsFO` masked subsequence projection
(`tupleMaskedProjFOM`), valid for all `n ≥ 1` (used in Lemmas 3.6 and 3.8).
-/

public section

namespace Papers.arxiv_1704_08705

open FirstOrder Language Structure
open Cslib.Logic.FO.Ordered (lexEquiv lexRank lexRank_apply lexRank_lt)

/-! ### Pure `IsFO` popcount and masked projection on `D`-tuple bitstrings -/

section MaskedProj

/-- Number of set bits of `z : ℕ` in the half-open index range `[a, b)`. -/
def bitRangeCount (z a b : ℕ) : ℕ :=
  (Finset.Ico a b).filter (fun i => z.testBit i = true) |>.card

theorem bitRangeCount_self (z a : ℕ) : bitRangeCount z a a = 0 := by
  simp [bitRangeCount]

theorem bitRangeCount_add {z a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    bitRangeCount z a c = bitRangeCount z a b + bitRangeCount z b c := by
  unfold bitRangeCount
  have hunion : Finset.Ico a c = Finset.Ico a b ∪ Finset.Ico b c :=
    (Finset.Ico_union_Ico_eq_Ico hab hbc).symm
  have hdisj : Disjoint (Finset.Ico a b) (Finset.Ico b c) :=
    Finset.Ico_disjoint_Ico_consecutive a b c
  rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint
    (Finset.disjoint_filter_filter hdisj)]

theorem bitRangeCount_succ (z a : ℕ) :
    bitRangeCount z a (a + 1) = if z.testBit a then 1 else 0 := by
  unfold bitRangeCount
  rw [Nat.Ico_succ_singleton]
  cases h : z.testBit a <;> simp [Finset.filter_singleton, h]

theorem bitRangeCount_le_sub (z a b : ℕ) : bitRangeCount z a b ≤ b - a := by
  unfold bitRangeCount
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- Popcount of a natural number `m < 2^w` equals `bitRangeCount m 0 w`. -/
theorem bitIndices_length_eq_bitRangeCount {m w : ℕ} (hm : m < 2 ^ w) :
    m.bitIndices.length = bitRangeCount m 0 w := by
  unfold bitRangeCount
  have hnodup : m.bitIndices.Nodup := Nat.bitIndices_nodup
  have htoFinset : m.bitIndices.toFinset = (Finset.Ico 0 w).filter (fun i => m.testBit i =
    true) := by
    ext i
    simp only [List.mem_toFinset, Nat.mem_bitIndices, Finset.mem_filter,
      Finset.mem_Ico, Nat.zero_le, true_and]
    refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
    by_contra hge; push Not at hge
    have hlt : m < 2 ^ i := lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) hge)
    rw [testBit_eq_false_of_lt hlt] at h; cases h
  rw [← htoFinset, List.toFinset_card_of_nodup hnodup]

/-- Maximum bitmask chunk width stored in a single `Fin n` element (`max 1 (Nat.log 2 (n - 1))`). -/
@[expose] def maskChunkWidth (n : ℕ) : ℕ :=
  if n ≤ 1 then 1 else max 1 (Nat.log 2 (n - 1))

theorem maskChunkWidth_pos (n : ℕ) : 0 < maskChunkWidth n := by
  unfold maskChunkWidth; split_ifs <;> omega

/-- Number of mask chunks sufficient for any bitstring of length `≤ c * Nat.log 2 n + d`. -/
@[expose] def maskChunkBudget (c d : ℕ) : ℕ :=
  2 * c + d

theorem mask_chunk_bound {n c d s : ℕ} (hn : 0 < n) (hs : s ≤ c * Nat.log 2 n + d) :
    s ≤ maskChunkBudget c d * maskChunkWidth n := by
  by_cases hn1 : n = 1
  · subst hn1
    have hlog : Nat.log 2 1 = 0 := by decide
    rw [hlog, mul_zero, zero_add] at hs
    unfold maskChunkBudget maskChunkWidth; simp; omega
  · have hn2 : 2 ≤ n := by omega
    set hmax := Nat.log 2 (n - 1)
    have hlog_le : Nat.log 2 n ≤ hmax + 1 := by
      have hlt : n - 1 < 2 ^ (hmax + 1) := Nat.lt_pow_succ_log_self (by decide) (n - 1)
      by_cases heq : n = 2 ^ (hmax + 1)
      · rw [heq, Nat.log_pow (by decide)]
      · have := Nat.log_lt_of_lt_pow (by omega) (by omega : n < 2 ^ (hmax + 1)); omega
    have hw : maskChunkWidth n = max 1 hmax := by
      unfold maskChunkWidth; simp only [show ¬ n ≤ 1 by omega, ↓reduceIte]; rfl
    rw [hw]; unfold maskChunkBudget
    have hle1 : Nat.log 2 n ≤ 2 * max 1 hmax := by
      rcases max_cases 1 hmax with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    have hle2 : 1 ≤ max 1 hmax := le_max_left _ _
    have hmul1 : c * Nat.log 2 n ≤ (2 * c) * max 1 hmax := by
      calc c * Nat.log 2 n ≤ c * (2 * max 1 hmax) := Nat.mul_le_mul_left c hle1
        _ = (2 * c) * max 1 hmax := by ring
    have hmul2 : d ≤ d * max 1 hmax := by simpa using Nat.mul_le_mul_left d hle2
    calc s ≤ c * Nat.log 2 n + d := hs
      _ ≤ (2 * c) * max 1 hmax + d * max 1 hmax := Nat.add_le_add hmul1 hmul2
      _ = (2 * c + d) * max 1 hmax := by ring

section PopCountFO

variable {L : FirstOrder.Language} [L.IsRelational]

/-- One atomic popcount step on bitstring `z` over bit range `[p, r)` adding `δ` to running total
`acc` to get `acc'`: stay (`r = p, acc' = acc`), single bit (`r = p + 1`), or a `Fin n` chunk `m`
of width `w ≤ Nat.log 2 (n - 1)` using `FOMFormula.bitSumFOM`. -/
noncomputable def popCountStepFOM {α : Type} (D : ℕ) (z p r acc acc' : Fin D →
    α) : FOMFormula L α :=
  FOMFormula.or
    (FOMFormula.and (tupleEqL D r p) (tupleEqL D acc' acc))
    (FOMFormula.or
      (FOMFormula.and (tupleSuccL D p r)
        (FOMFormula.or
          (FOMFormula.and (tupleBitL D z p) (tupleSuccL D acc acc'))
          (FOMFormula.and (FOMFormula.not (tupleBitL D z p)) (tupleEqL D acc' acc))))
      (FOMFormula.ex (FOMFormula.ex (FOMFormula.ex (FOMFormula.ex (FOMFormula.ex (FOMFormula.and
        (FOMFormula.isMax (some (some (some (some none)))))
        (FOMFormula.and
          (FOMFormula.highestBitFOM (some (some (some (some none)))) (some (some (some none))))
          (FOMFormula.and
            (FOMFormula.le (some (some none)) (some (some (some none))))
            (FOMFormula.and
              (FOMFormula.not (FOMFormula.isZero (some (some none))))
              (FOMFormula.and
                (FOMFormula.bitSumFOM (some none) none)
                (FOMFormula.and
                  (FOMFormula.all (FOMFormula.imp
                    (FOMFormula.le (some (some (some none))) none)
                    (FOMFormula.not (FOMFormula.bit (some (some none)) none))))
                  (FOMFormula.and
                    (FOMFormula.exs D (FOMFormula.and
                      (tupleEmbedFinL D (.inl (some (some none))) Sum.inr)
                      (tupleAddL D (fun i => .inl (some (some (some (some (some (p i)))))))
                        Sum.inr (fun i => .inl (some (some (some (some (some (r i))))))))))
                    (FOMFormula.and
                      (FOMFormula.exs D (FOMFormula.and
                        (tupleEmbedFinL D (.inl none) Sum.inr)
                        (tupleAddL D (fun i => .inl (some (some (some (some (some (acc i)))))))
                          Sum.inr (fun i => .inl (some (some (some (some (some (acc' i))))))))))
                      (FOMFormula.all (FOMFormula.imp
                        (FOMFormula.lt none (some (some (some none))))
                        (FOMFormula.exs D (FOMFormula.exs D (FOMFormula.and
                          (tupleEmbedFinL D (.inl (.inl none)) (fun i => .inl (.inr i)))
                          (FOMFormula.and
                            (tupleAddL D
                              (fun i => .inl (.inl (some (some (some (some (some (some (p i)))))))))
                              (fun i => .inl (.inr i)) Sum.inr)
                            (FOMFormula.iff
                              (FOMFormula.bit (.inl (.inl (some (some none)))) (.inl (.inl none)))
                              (tupleBitL D
                                (fun i =>
                                  .inl (.inl (some (some (some (some (some (some (z i)))))))))
                                Sum.inr))))))))))))))))))))))

theorem isFO_popCountStepFOM {α : Type} (D : ℕ) (z p r acc acc' : Fin D → α) :
    FOMFormula.IsFO (popCountStepFOM (L := L) D z p r acc acc') :=
  ⟨⟨isFO_tupleEqL D _ _, isFO_tupleEqL D _ _⟩,
    ⟨⟨isFO_tupleSuccL D _ _,
      ⟨⟨isFO_tupleBitL D _ _, isFO_tupleSuccL D _ _⟩,
        ⟨isFO_tupleBitL D _ _, isFO_tupleEqL D _ _⟩⟩⟩,
      ⟨FOMFormula.isFO_isMax _,
        ⟨FOMFormula.isFO_highestBitFOM _ _,
          ⟨FOMFormula.isFO_le _ _,
            ⟨FOMFormula.isFO_isZero _,
              ⟨FOMFormula.isFO_bitSumFOM _ _,
                ⟨⟨FOMFormula.isFO_le _ _, FOMFormula.isFO_bit _ _⟩,
                  ⟨FOMFormula.isFO_exs D _ ⟨isFO_tupleEmbedFinL D _ _, isFO_tupleAddL D _ _ _⟩,
                    ⟨FOMFormula.isFO_exs D _ ⟨isFO_tupleEmbedFinL D _ _, isFO_tupleAddL D _ _ _⟩,
                      ⟨FOMFormula.isFO_lt _ _,
                        FOMFormula.isFO_exs D _ (FOMFormula.isFO_exs D _
                          ⟨isFO_tupleEmbedFinL D _ _,
                            ⟨isFO_tupleAddL D _ _ _,
                              ⟨⟨FOMFormula.isFO_bit _ _, isFO_tupleBitL D _ _⟩,
                                ⟨isFO_tupleBitL D _ _, FOMFormula.isFO_bit _ _⟩⟩⟩⟩)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem realize_popCountStepFOM_sound {n : ℕ} (hn : 0 < n) [L.Structure (Fin n)]
    {D : ℕ} (hD : 0 < D) {α : Type} (z p r acc acc' : Fin D → α) (env : α → Fin n)
    (hstep : (popCountStepFOM (L := L) D z p r acc acc').Realize env) :
    lexRank (fun i => env (p i)) ≤ lexRank (fun i => env (r i)) ∧
    lexRank (fun i => env (acc' i)) = lexRank (fun i => env (acc i)) +
      bitRangeCount (lexRank (fun i => env (z i)))
        (lexRank (fun i => env (p i))) (lexRank (fun i => env (r i))) := by
  simp only [popCountStepFOM, FOMFormula.realize_or, FOMFormula.realize_and, realize_tupleEqL,
    realize_tupleSuccL, realize_tupleBitL hn, FOMFormula.realize_not, FOMFormula.realize_ex,
    FOMFormula.realize_isMax, FOMFormula.realize_highestBitFOM hn, FOMFormula.realize_le,
    FOMFormula.realize_isZero, FOMFormula.realize_bitSumFOM hn, FOMFormula.realize_all,
    FOMFormula.realize_imp, FOMFormula.realize_bit, FOMFormula.realize_exs,
    realize_tupleEmbedFinL hn hD, realize_tupleAddL hn, FOMFormula.realize_lt,
    FOMFormula.realize_iff, Sum.elim_inl, Sum.elim_inr,
    Option.elim_some, Option.elim_none] at hstep
  set zv := lexRank (fun i => env (z i))
  set pv := lexRank (fun i => env (p i))
  set rv := lexRank (fun i => env (r i))
  set av := lexRank (fun i => env (acc i))
  set av' := lexRank (fun i => env (acc' i))
  rcases hstep with ⟨hrp, haa⟩ | ⟨hsucc, ⟨hbit, hasucc⟩ | ⟨hnbit, haa⟩⟩ |
      ⟨mx, hmax, w, m, pc, hmx, hhmax, hw_le, hw0, hpc, hhi_zero,
        ⟨wt, hwt, hadd_r⟩, ⟨pct, hpct, hadd_a⟩, hmatch⟩
  · rw [hrp, bitRangeCount_self]; exact ⟨le_rfl, by omega⟩
  · rw [hsucc, bitRangeCount_succ, hbit]; simp; omega
  · rw [hsucc, bitRangeCount_succ, Bool.eq_false_iff.mpr hnbit]; simp; omega
  · have hm_lt : m.val < 2 ^ w.val := by
      by_contra hge; push Not at hge
      set hm := Nat.log 2 m.val
      have hm_ge : w.val ≤ hm :=
        (Nat.le_log_iff_pow_le (by decide)
          (by have := Nat.pow_pos (a := 2) (n := w.val) (by decide); omega)).mpr hge
      have hm_lt_n : hm < n := by
        have h1 : 2 ^ hm ≤ m.val := Nat.pow_log_le_self 2 (by
          have := Nat.pow_pos (a := 2) (n := w.val) (by decide); omega)
        have h2 : hm < 2 ^ hm := Nat.lt_two_pow_self
        have h3 := m.isLt; omega
      have hbit_hm : m.val.testBit hm = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have h1 : 2 ^ hm ≤ m.val := Nat.pow_log_le_self 2 (by
          have := Nat.pow_pos (a := 2) (n := w.val) (by decide); omega)
        have h2 : m.val < 2 ^ (hm + 1) := Nat.lt_pow_succ_log_self (by decide) m.val
        rw [pow_succ, mul_two] at h2
        have hdiv : m.val / 2 ^ hm = 1 :=
          Nat.div_eq_of_lt_le (by simpa using h1) (by simpa [two_mul] using h2)
        simp [hdiv]
      exact hhi_zero ⟨hm, hm_lt_n⟩ hm_ge hbit_hm
    have hpc_eq : pc.val = bitRangeCount m.val 0 w.val :=
      hpc.trans (bitIndices_length_eq_bitRangeCount hm_lt)
    have hcnt_eq : bitRangeCount m.val 0 w.val = bitRangeCount zv pv (pv + w.val) := by
      unfold bitRangeCount
      refine Finset.card_bij (fun i _ => pv + i)
        (fun i hi => by
          have hi' := Finset.mem_filter.mp hi
          have hilt : i < w.val := (Finset.mem_Ico.mp hi'.1).2
          obtain ⟨tt, pt, htt, hpt, hiff⟩ := hmatch ⟨i, lt_trans hilt w.isLt⟩ hilt
          change lexRank tt = i at htt
          change pv + lexRank tt = lexRank pt at hpt
          have hpt_eq : lexRank pt = pv + i := by omega
          change m.val.testBit i = true ↔ zv.testBit (lexRank pt) = true at hiff
          rw [hpt_eq] at hiff
          exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hiff.mp hi'.2⟩)
        (fun _ _ _ _ h => by omega)
        (fun j hj => by
          have hj' := Finset.mem_filter.mp hj
          have hj_ico := Finset.mem_Ico.mp hj'.1
          have hilt : j - pv < w.val := by omega
          obtain ⟨tt, pt, htt, hpt, hiff⟩ := hmatch ⟨j - pv, lt_trans hilt w.isLt⟩ hilt
          change lexRank tt = j - pv at htt
          change pv + lexRank tt = lexRank pt at hpt
          have hpt_eq : lexRank pt = j := by omega
          change m.val.testBit (j - pv) = true ↔ zv.testBit (lexRank pt) = true at hiff
          rw [hpt_eq] at hiff
          refine ⟨j - pv, Finset.mem_filter.mpr
            ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, hilt⟩, hiff.mpr hj'.2⟩, by omega⟩)
    change lexRank wt = w.val at hwt
    change pv + lexRank wt = rv at hadd_r
    change lexRank pct = pc.val at hpct
    change av + lexRank pct = av' at hadd_a
    have hrv_eq : rv = pv + w.val := by omega
    rw [hrv_eq, ← hcnt_eq, ← hpc_eq]
    exact ⟨by omega, by omega⟩

private theorem realize_popCountStepFOM_complete {n : ℕ} (hn : 0 < n) [L.Structure (Fin n)]
    {D : ℕ} (hD : 0 < D) {α : Type} (z p r acc acc' : Fin D → α) (env : α → Fin n)
    (hle : lexRank (fun i => env (p i)) ≤ lexRank (fun i => env (r i)))
    (hw_le : lexRank (fun i => env (r i)) - lexRank (fun i => env (p i)) ≤ maskChunkWidth n)
    (hacc : lexRank (fun i => env (acc' i)) = lexRank (fun i => env (acc i)) +
      bitRangeCount (lexRank (fun i => env (z i)))
        (lexRank (fun i => env (p i))) (lexRank (fun i => env (r i)))) :
    (popCountStepFOM (L := L) D z p r acc acc').Realize env := by
  simp only [popCountStepFOM, FOMFormula.realize_or, FOMFormula.realize_and, realize_tupleEqL,
    realize_tupleSuccL, realize_tupleBitL hn, FOMFormula.realize_not, FOMFormula.realize_ex,
    FOMFormula.realize_isMax, FOMFormula.realize_highestBitFOM hn, FOMFormula.realize_le,
    FOMFormula.realize_isZero, FOMFormula.realize_bitSumFOM hn, FOMFormula.realize_all,
    FOMFormula.realize_imp, FOMFormula.realize_bit, FOMFormula.realize_exs,
    realize_tupleEmbedFinL hn hD, realize_tupleAddL hn, FOMFormula.realize_lt,
    FOMFormula.realize_iff, Sum.elim_inl, Sum.elim_inr,
    Option.elim_some, Option.elim_none]
  set zv := lexRank (fun i => env (z i))
  set pv := lexRank (fun i => env (p i))
  set rv := lexRank (fun i => env (r i))
  set av := lexRank (fun i => env (acc i))
  set av' := lexRank (fun i => env (acc' i))
  by_cases heq : pv = rv
  · left; rw [heq, bitRangeCount_self, add_zero] at hacc; exact ⟨heq.symm, hacc⟩
  · by_cases h1 : rv - pv = 1
    · right; left
      have hrv : rv = pv + 1 := by omega
      rw [hrv, bitRangeCount_succ] at hacc
      refine ⟨hrv, ?_⟩
      cases hbit : zv.testBit pv
      · right; rw [hbit] at hacc; simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hacc
        exact ⟨by decide, hacc⟩
      · left; rw [hbit] at hacc; simp only [↓reduceIte] at hacc
        exact ⟨rfl, hacc⟩
    · right; right
      set w := rv - pv
      have hw_ge2 : 2 ≤ w := by omega
      have hn2 : 2 ≤ n := by
        by_contra h; unfold maskChunkWidth at hw_le; simp [show n ≤ 1 by omega] at hw_le; omega
      have hw_log : w ≤ Nat.log 2 (n - 1) := by
        unfold maskChunkWidth at hw_le; simp only [show ¬ n ≤ 1 by omega, ↓reduceIte] at hw_le
        rcases max_cases 1 (Nat.log 2 (n - 1)) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      have hlog_lt : Nat.log 2 (n - 1) < n := by
        have h1' : 2 ^ Nat.log 2 (n - 1) ≤ n - 1 := Nat.pow_log_le_self 2 (by omega)
        have h2' : Nat.log 2 (n - 1) < 2 ^ Nat.log 2 (n - 1) := Nat.lt_two_pow_self
        omega
      -- Construct `m = (zv / 2 ^ pv) % 2 ^ w < 2 ^ w ≤ n - 1 < n`
      set m := (zv / 2 ^ pv) % 2 ^ w
      have hm_lt_pow : m < 2 ^ w := Nat.mod_lt _ (Nat.pow_pos (by decide))
      have hm_lt_n : m < n := by
        have h1' : 2 ^ w ≤ 2 ^ Nat.log 2 (n - 1) := Nat.pow_le_pow_right (by decide) hw_log
        have h2' : 2 ^ Nat.log 2 (n - 1) ≤ n - 1 := Nat.pow_log_le_self 2 (by omega)
        omega
      have hm_testBit : ∀ t : ℕ, m.testBit t = if t < w then zv.testBit (pv + t) else false := by
        intro t
        by_cases ht : t < w
        · simp only [ht, ↓reduceIte, m]
          rw [Nat.testBit_mod_two_pow, decide_eq_true ht, Bool.true_and, Nat.testBit_div_two_pow,
            add_comm]
        · simp only [ht, ↓reduceIte]
          exact testBit_eq_false_of_lt (lt_of_lt_of_le hm_lt_pow
            (Nat.pow_le_pow_right (by decide) (by omega)))
      have hpc_eq : m.bitIndices.length = bitRangeCount zv pv rv := by
        rw [bitIndices_length_eq_bitRangeCount hm_lt_pow]
        unfold bitRangeCount
        refine Finset.card_bij (fun i _ => pv + i)
          (fun i hi => by
            have hi' := Finset.mem_filter.mp hi
            have hilt : i < w := (Finset.mem_Ico.mp hi'.1).2
            rw [hm_testBit, ite_eq_left hilt] at hi'
            exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hi'.2⟩)
          (fun _ _ _ _ h => by omega)
          (fun j hj => by
            have hj' := Finset.mem_filter.mp hj
            have hj_ico := Finset.mem_Ico.mp hj'.1
            have hilt : j - pv < w := by omega
            refine ⟨j - pv, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, hilt⟩, ?_⟩,
              by omega⟩
            rw [hm_testBit, ite_eq_left hilt]
            simpa [show pv + (j - pv) = j by omega] using hj'.2)
      have hpc_lt_n : m.bitIndices.length < n := by
        rw [hpc_eq]; have := bitRangeCount_le_sub zv pv rv; omega
      have hn_le_nD : n ≤ n ^ D := by simpa using Nat.pow_le_pow_right hn hD
      let wt : Fin D → Fin n := lexEquiv.symm ⟨w, by omega⟩
      let pct : Fin D → Fin n := lexEquiv.symm ⟨m.bitIndices.length, by omega⟩
      have hwt : lexRank wt = w := congrArg Fin.val (lexEquiv.apply_symm_apply _)
      have hpct : lexRank pct = m.bitIndices.length :=
        congrArg Fin.val (lexEquiv.apply_symm_apply _)
      refine ⟨⟨n - 1, by omega⟩, ⟨Nat.log 2 (n - 1), hlog_lt⟩, ⟨w, by omega⟩,
        ⟨m, hm_lt_n⟩, ⟨m.bitIndices.length, hpc_lt_n⟩,
        rfl, ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by decide) (n - 1)⟩,
        hw_log, by change w ≠ 0; omega, rfl, fun t ht => ?_,
        ⟨wt, hwt, by change pv + lexRank wt = rv; omega⟩,
        ⟨pct, hpct, by change av + lexRank pct = av'; omega⟩, fun t ht => ?_⟩
      · change ¬ m.testBit t.val = true
        change w ≤ t.val at ht
        rw [hm_testBit, ite_eq_right (by omega : ¬ t.val < w)]; simp
      · have ht_lt : t.val < w := ht
        have hpt_lt : pv + t.val < n ^ D := by
          have := lexRank_lt (fun i => env (r i)); omega
        let tt : Fin D → Fin n := lexEquiv.symm ⟨t.val, by omega⟩
        let pt : Fin D → Fin n := lexEquiv.symm ⟨pv + t.val, hpt_lt⟩
        have htt : lexRank tt = t.val := congrArg Fin.val (lexEquiv.apply_symm_apply _)
        have hpt : lexRank pt = pv + t.val := congrArg Fin.val (lexEquiv.apply_symm_apply _)
        refine ⟨tt, pt, htt, ?_, ?_⟩
        · change pv + lexRank tt = lexRank pt; omega
        · change m.testBit t.val = true ↔ zv.testBit (lexRank pt) = true
          rw [hpt, hm_testBit, ite_eq_left ht_lt]

/-- Pure `IsFO` formula accumulating popcount over `[p, q)` in at most `K` chunks. -/
noncomputable def popCountSliceFOM {α : Type} (D : ℕ) :
    ℕ → (Fin D → α) → (Fin D → α) → (Fin D → α) → (Fin D → α) → (Fin D → α) → FOMFormula L α
  | 0, _, p, q, acc, out => FOMFormula.and (tupleEqL D p q) (tupleEqL D acc out)
  | K + 1, z, p, q, acc, out =>
      FOMFormula.exs D (FOMFormula.exs D (FOMFormula.and
        (popCountStepFOM D (fun i => .inl (.inl (z i))) (fun i => .inl (.inl (p i)))
          (fun i => .inl (.inr i)) (fun i => .inl (.inl (acc i))) Sum.inr)
        (popCountSliceFOM D K (fun i => .inl (.inl (z i))) (fun i => .inl (.inr i))
          (fun i => .inl (.inl (q i))) Sum.inr (fun i => .inl (.inl (out i))))))

theorem isFO_popCountSliceFOM {α : Type} (D : ℕ) :
    ∀ (K : ℕ) (z p q acc out : Fin D → α),
      FOMFormula.IsFO (popCountSliceFOM (L := L) D K z p q acc out)
  | 0, _, _, _, _, _ => ⟨isFO_tupleEqL D _ _, isFO_tupleEqL D _ _⟩
  | K + 1, _, _, _, _, _ =>
      FOMFormula.isFO_exs D _ (FOMFormula.isFO_exs D _
        ⟨isFO_popCountStepFOM D _ _ _ _ _, isFO_popCountSliceFOM D K _ _ _ _ _⟩)

private theorem realize_popCountSliceFOM_sound {n : ℕ} (hn : 0 < n) [L.Structure (Fin n)]
    {D : ℕ} (hD : 0 < D) :
    ∀ (K : ℕ) {α : Type} (z p q acc out : Fin D → α) (env : α → Fin n),
      (popCountSliceFOM (L := L) D K z p q acc out).Realize env →
      lexRank (fun i => env (p i)) ≤ lexRank (fun i => env (q i)) ∧
      lexRank (fun i => env (out i)) = lexRank (fun i => env (acc i)) +
        bitRangeCount (lexRank (fun i => env (z i)))
          (lexRank (fun i => env (p i))) (lexRank (fun i => env (q i)))
  | 0, _, _, p, q, acc, out, env, h => by
      simp only [popCountSliceFOM, FOMFormula.realize_and, realize_tupleEqL] at h
      rw [h.1, bitRangeCount_self]; exact ⟨le_rfl, by omega⟩
  | K + 1, _, z, p, q, acc, out, env, h => by
      simp only [popCountSliceFOM, FOMFormula.realize_exs, FOMFormula.realize_and] at h
      obtain ⟨r, acc', h1, h2⟩ := h
      obtain ⟨hle1, heq1⟩ := realize_popCountStepFOM_sound hn hD _ _ _ _ _ _ h1
      obtain ⟨hle2, heq2⟩ := realize_popCountSliceFOM_sound hn hD K _ _ _ _ _ _ h2
      simp only [Sum.elim_inl, Sum.elim_inr] at hle1 heq1 hle2 heq2
      rw [bitRangeCount_add hle1 hle2]
      exact ⟨hle1.trans hle2, by omega⟩

private theorem realize_popCountSliceFOM_complete {n : ℕ} (hn : 0 < n) [L.Structure (Fin n)]
    {D : ℕ} (hD : 0 < D) :
    ∀ (K : ℕ) {α : Type} (z p q acc out : Fin D → α) (env : α → Fin n),
      lexRank (fun i => env (p i)) ≤ lexRank (fun i => env (q i)) →
      lexRank (fun i => env (q i)) - lexRank (fun i => env (p i)) ≤ K * maskChunkWidth n →
      lexRank (fun i => env (out i)) = lexRank (fun i => env (acc i)) +
        bitRangeCount (lexRank (fun i => env (z i)))
          (lexRank (fun i => env (p i))) (lexRank (fun i => env (q i))) →
      (popCountSliceFOM (L := L) D K z p q acc out).Realize env
  | 0, _, _, p, q, acc, out, env, hle, hrem, hout => by
      have heq : lexRank (fun i => env (p i)) = lexRank (fun i => env (q i)) := by
        simp at hrem; omega
      rw [heq, bitRangeCount_self, add_zero] at hout
      simp only [popCountSliceFOM, FOMFormula.realize_and, realize_tupleEqL]
      exact ⟨heq, hout.symm⟩
  | K + 1, _, z, p, q, acc, out, env, hle, hrem, hout => by
      set W := maskChunkWidth n
      set pv := lexRank (fun i => env (p i))
      set qv := lexRank (fun i => env (q i))
      set zv := lexRank (fun i => env (z i))
      set av := lexRank (fun i => env (acc i))
      set rv := min qv (pv + W)
      have hpr : pv ≤ rv := by omega
      have hrq : rv ≤ qv := Nat.min_le_left _ _
      have hrem' : qv - rv ≤ K * W := by rw [Nat.succ_mul] at hrem; omega
      have hrv_lt : rv < n ^ D := lt_of_le_of_lt hrq (lexRank_lt _)
      have hav'_lt : av + bitRangeCount zv pv rv < n ^ D := by
        rw [bitRangeCount_add hpr hrq] at hout
        have := lexRank_lt (fun i => env (out i)); omega
      let r : Fin D → Fin n := lexEquiv.symm ⟨rv, hrv_lt⟩
      let acc' : Fin D → Fin n := lexEquiv.symm ⟨av + bitRangeCount zv pv rv, hav'_lt⟩
      have hr : lexRank r = rv := congrArg Fin.val (lexEquiv.apply_symm_apply _)
      have hacc' : lexRank acc' = av + bitRangeCount zv pv rv :=
        congrArg Fin.val (lexEquiv.apply_symm_apply _)
      dsimp only [popCountSliceFOM]
      simp only [FOMFormula.realize_exs, FOMFormula.realize_and]
      refine ⟨r, acc', ?_, ?_⟩
      · exact realize_popCountStepFOM_complete hn hD
          (fun i => Sum.inl (Sum.inl (z i))) (fun i => Sum.inl (Sum.inl (p i)))
          (fun i => Sum.inl (Sum.inr i)) (fun i => Sum.inl (Sum.inl (acc i))) Sum.inr
          (Sum.elim (Sum.elim env r) acc')
          (by simpa only [Sum.elim_inl, Sum.elim_inr, hr] using hpr)
          (by simpa only [Sum.elim_inl, Sum.elim_inr, hr] using (by omega : rv - pv ≤ W))
          (by
            simp only [Sum.elim_inl, Sum.elim_inr]
            change lexRank acc' = av + bitRangeCount zv pv (lexRank r)
            rw [hr, hacc'])
      · exact realize_popCountSliceFOM_complete hn hD K
          (fun i => Sum.inl (Sum.inl (z i))) (fun i => Sum.inl (Sum.inr i))
          (fun i => Sum.inl (Sum.inl (q i))) Sum.inr (fun i => Sum.inl (Sum.inl (out i)))
          (Sum.elim (Sum.elim env r) acc')
          (by simpa only [Sum.elim_inl, Sum.elim_inr, hr] using hrq)
          (by simpa only [Sum.elim_inl, Sum.elim_inr, hr] using hrem')
          (by
            simp only [Sum.elim_inl, Sum.elim_inr]
            change lexRank (fun i => env (out i)) = lexRank acc' + bitRangeCount zv (lexRank r) qv
            rw [hr, hacc']
            rw [bitRangeCount_add hpr hrq] at hout
            omega)

/-- Pure `IsFO` formula asserting `lexRank out = bitRangeCount (lexRank z) 0 (lexRank j)` in at
most `K` mask chunks. -/
noncomputable def tuplePopCountPrefixFOM {α : Type} (D K : ℕ) (z j out : Fin D → α) :
    FOMFormula L α :=
  FOMFormula.exs D (FOMFormula.and (tupleIsZeroL D Sum.inr)
    (popCountSliceFOM D K (fun i => .inl (z i)) Sum.inr (fun i => .inl (j i))
      Sum.inr (fun i => .inl (out i))))

theorem isFO_tuplePopCountPrefixFOM {α : Type} (D K : ℕ) (z j out : Fin D → α) :
    FOMFormula.IsFO (tuplePopCountPrefixFOM (L := L) D K z j out) :=
  FOMFormula.isFO_exs D _ ⟨isFO_tupleIsZeroL D _, isFO_popCountSliceFOM D K _ _ _ _ _⟩

theorem realize_tuplePopCountPrefixFOM {n : ℕ} (hn : 0 < n) [L.Structure (Fin n)]
    {D : ℕ} (hD : 0 < D) (K : ℕ) {α : Type} (z j out : Fin D → α) (env : α → Fin n)
    (hbd : lexRank (fun i => env (j i)) ≤ K * maskChunkWidth n) :
    (tuplePopCountPrefixFOM (L := L) D K z j out).Realize env ↔
      lexRank (fun i => env (out i)) =
        bitRangeCount (lexRank (fun i => env (z i))) 0 (lexRank (fun i => env (j i))) := by
  simp only [tuplePopCountPrefixFOM, FOMFormula.realize_exs, FOMFormula.realize_and,
    realize_tupleIsZeroL hn, Sum.elim_inr]
  constructor
  · rintro ⟨z0, hz0, hslice⟩
    have := (realize_popCountSliceFOM_sound hn hD K
      (fun i => Sum.inl (z i)) Sum.inr (fun i => Sum.inl (j i)) Sum.inr (fun i => Sum.inl (out i))
      (Sum.elim env z0) hslice).2
    simp only [Sum.elim_inl, Sum.elim_inr, hz0, zero_add] at this; exact this
  · intro hout
    let z0 : Fin D → Fin n := fun _ => ⟨0, hn⟩
    have hz0 : lexRank z0 = 0 := by simp [z0, lexRank_apply]
    refine ⟨z0, hz0, ?_⟩
    exact realize_popCountSliceFOM_complete hn hD K
      (fun i => Sum.inl (z i)) Sum.inr (fun i => Sum.inl (j i)) Sum.inr (fun i => Sum.inl (out i))
      (Sum.elim env z0)
      (by simp [hz0]) (by simpa [hz0] using hbd) (by simpa [hz0] using hout)

/-- Project a list `xs : List (Fin q)` along a partial map `f : Fin q → Option (Fin k)` and a
boolean predicate `keep : ℕ → Bool` on positions (`keep j = true` selects `f xs[j]`). -/
def maskProjectList {q k : ℕ} (f : Fin q → Option (Fin k)) (z : ℕ) (xs : List (Fin q)) :
    List (Fin k) :=
  (xs.zipIdx.filter fun p => z.testBit p.2).filterMap fun p => f p.1

/-- Pure `IsFO` formula asserting that the valid `k`-address string `(y, hy)` is the subsequence
projection of the valid `q`-address string `(x, hx)` (of length `s`) via
`f : Fin q → Option (Fin k)` selected by bitmask `z` (for all `j < s`, `z.testBit j = true` iff
`(f xs[j]).isSome`, and the kept symbols appear in order in `y`), using `K` popcount chunks. -/
noncomputable def tupleMaskedProjFOM {α : Type} {q k : ℕ} (f : Fin q → Option (Fin k))
    (D K : ℕ) (x s z y hy : Fin D → α) : FOMFormula L α :=
  FOMFormula.and
    (FOMFormula.exs D (FOMFormula.and
      (tuplePopCountPrefixFOM D K (fun i => .inl (z i)) (fun i => .inl (s i)) Sum.inr)
      (tupleMulConstL D (bitWidth k) Sum.inr (fun i => .inl (hy i)))))
    (FOMFormula.alls D (FOMFormula.imp
      (FOMFormula.tupleLt Sum.inr (fun i => .inl (s i)))
      (FOMFormula.exs D (FOMFormula.and
        (tupleMulConstL D (bitWidth q) (fun i => .inl (.inr i)) Sum.inr)
        (FOMFormula.iOr fun a : Fin q =>
          FOMFormula.and (tupleHasDigitAtL q D a (fun i => .inl (.inl (x i))) Sum.inr)
            (match f a with
            | none =>
                FOMFormula.not
                  (tupleBitL D (fun i => .inl (.inl (z i))) (fun i => .inl (.inr i)))
            | some d =>
                FOMFormula.and (tupleBitL D (fun i => .inl (.inl (z i))) (fun i => .inl (.inr i)))
                  (FOMFormula.exs D (FOMFormula.and
                    (tuplePopCountPrefixFOM D K (fun i => .inl (.inl (.inl (z i))))
                      (fun i => .inl (.inl (.inr i))) Sum.inr)
                    (FOMFormula.exs D (FOMFormula.and
                      (tupleMulConstL D (bitWidth k) (fun i => .inl (.inr i)) Sum.inr)
                      (tupleHasDigitAtL k D d (fun i => .inl (.inl (.inl (.inl (y i)))))
                        Sum.inr)))))))))))

theorem isFO_tupleMaskedProjFOM {α : Type} {q k : ℕ} (f : Fin q → Option (Fin k))
    (D K : ℕ) (x s z y hy : Fin D → α) :
    FOMFormula.IsFO (tupleMaskedProjFOM (L := L) f D K x s z y hy) :=
  ⟨FOMFormula.isFO_exs D _ ⟨isFO_tuplePopCountPrefixFOM D K _ _ _, isFO_tupleMulConstL D _ _ _⟩,
    FOMFormula.isFO_alls D _ ⟨FOMFormula.isFO_tupleLt _ _,
      FOMFormula.isFO_exs D _ ⟨isFO_tupleMulConstL D _ _ _,
        FOMFormula.isFO_iOr _ fun a => ⟨isFO_tupleHasDigitAtL q D a _ _, by
          cases f a with
          | none => exact isFO_tupleBitL D _ _
          | some d =>
              exact ⟨isFO_tupleBitL D _ _,
                FOMFormula.isFO_exs D _ ⟨isFO_tuplePopCountPrefixFOM D K _ _ _,
                  FOMFormula.isFO_exs D _ ⟨isFO_tupleMulConstL D _ _ _,
                    isFO_tupleHasDigitAtL k D d _ _⟩⟩⟩⟩⟩⟩⟩

theorem realize_tupleMaskedProjFOM {n : ℕ} (hn : 0 < n) [L.Structure (Fin n)]
    {D : ℕ} (hD : 0 < D) (K : ℕ) {q k : ℕ} (f : Fin q → Option (Fin k))
    {α : Type} (x s z y hy : Fin D → α) (env : α → Fin n)
    {xs : List (Fin q)} {ys : List (Fin k)}
    (hx : addrCode q xs = lexRank (fun i => env (x i)))
    (hs : lexRank (fun i => env (s i)) = xs.length)
    (hs_bd : xs.length ≤ K * maskChunkWidth n)
    (hxs_bd : xs.length * bitWidth q < n ^ D)
    (hy_code : addrCode k ys = lexRank (fun i => env (y i)))
    (hhy : lexRank (fun i => env (hy i)) = ys.length * bitWidth k) :
    (tupleMaskedProjFOM (L := L) f D K x s z y hy).Realize env ↔
      (∀ j : Fin xs.length,
        (lexRank (fun i => env (z i))).testBit j.val = (f (xs[j.val])).isSome) ∧
      ys = xs.filterMap f := by
  have hbq := bitWidth_pos q
  have hbk := bitWidth_pos k
  set zv := lexRank (fun i => env (z i))
  -- Combinatorial helper relating `zs.filterMap f` and `bitRangeCount` when `z` matches `f`
  have hfm_len : ∀ (zs : List (Fin q)),
      (∀ j : Fin zs.length, zv.testBit j.val = (f (zs[j.val])).isSome) →
      (zs.filterMap f).length = bitRangeCount zv 0 zs.length ∧
      ∀ (j : Fin zs.length) (d : Fin k), f (zs[j.val]) = some d →
        ∃ hlt : bitRangeCount zv 0 j.val < (zs.filterMap f).length,
          (zs.filterMap f)[bitRangeCount zv 0 j.val]'hlt = d := by
    intro zs
    induction zs using List.reverseRecOn with
    | nil =>
        intro _; refine ⟨by simp [bitRangeCount_self], fun j => j.elim0⟩
    | append_singleton pre a ih =>
        intro hmatch
        have hpre : ∀ j : Fin pre.length, zv.testBit j.val = (f (pre[j.val])).isSome := by
          intro j
          have h1 := hmatch ⟨j.val, by simp⟩
          simpa [List.getElem_append_left j.isLt] using h1
        obtain ⟨hlen_p, hget_p⟩ := ih hpre
        have hlast : zv.testBit pre.length = (f a).isSome := by
          have h1 := hmatch ⟨pre.length, by simp⟩
          simpa [List.getElem_append_right le_rfl] using h1
        have hcnt_step : bitRangeCount zv 0 (pre.length + 1) =
            bitRangeCount zv 0 pre.length + if zv.testBit pre.length then 1 else 0 := by
          rw [bitRangeCount_add (Nat.zero_le pre.length) (Nat.le_succ _), bitRangeCount_succ]
        have hlen_app : (pre ++ [a]).length = pre.length + 1 := by simp
        cases hfa : f a with
        | none =>
            have hfm_eq : (pre ++ [a]).filterMap f = pre.filterMap f := by
              rw [List.filterMap_append]; simp [hfa]
            have hcnt_eq : bitRangeCount zv 0 (pre ++ [a]).length =
                bitRangeCount zv 0 pre.length := by
              rw [hlen_app, hcnt_step, hlast, hfa]; simp
            refine ⟨by rw [hfm_eq, hcnt_eq, hlen_p], fun j d hjd => ?_⟩
            by_cases hj : j.val < pre.length
            · simp only [List.getElem_append_left hj] at hjd
              obtain ⟨hlt, hget⟩ := hget_p ⟨j.val, hj⟩ d hjd
              exact ⟨by rw [hfm_eq]; exact hlt, by simp only [hfm_eq]; exact hget⟩
            · have hjeq : j.val = pre.length := by
                have hjl : j.val < (pre ++ [a]).length := j.isLt
                omega
              simp only [hjeq, List.getElem_append_right le_rfl, Nat.sub_self,
                List.getElem_singleton, hfa] at hjd
              cases hjd
        | some d₀ =>
            have hfm_eq : (pre ++ [a]).filterMap f = pre.filterMap f ++ [d₀] := by
              rw [List.filterMap_append]; simp [hfa]
            have hcnt_eq : bitRangeCount zv 0 (pre ++ [a]).length =
                bitRangeCount zv 0 pre.length + 1 := by
              rw [hlen_app, hcnt_step, hlast, hfa]; simp
            refine ⟨by rw [hfm_eq, hcnt_eq, List.length_append, List.length_singleton, hlen_p],
              fun j d hjd => ?_⟩
            have hlen_fm1 : (List.filterMap f pre ++ [d₀]).length =
                (List.filterMap f pre).length + 1 := by simp
            by_cases hj : j.val < pre.length
            · simp only [List.getElem_append_left hj] at hjd
              obtain ⟨hlt, hget⟩ := hget_p ⟨j.val, hj⟩ d hjd
              have hlt' : bitRangeCount zv 0 j.val < (List.filterMap f (pre ++ [a])).length := by
                rw [hfm_eq, hlen_fm1]
                dsimp only at hlt; omega
              refine ⟨hlt', ?_⟩
              simp only [hfm_eq, List.getElem_append_left hlt]; exact hget
            · have hjeq : j.val = pre.length := by
                have hjl : j.val < (pre ++ [a]).length := j.isLt
                omega
              simp only [hjeq, List.getElem_append_right le_rfl, Nat.sub_self,
                List.getElem_singleton, hfa, Option.some.injEq] at hjd
              subst hjd
              have hlt' : bitRangeCount zv 0 j.val < (List.filterMap f (pre ++ [a])).length := by
                rw [hfm_eq, hlen_fm1, hjeq, hlen_p]; omega
              refine ⟨hlt', ?_⟩
              simp only [hfm_eq, hjeq, ← hlen_p, List.getElem_append_right le_rfl, Nat.sub_self,
                List.getElem_singleton]
  simp only [tupleMaskedProjFOM, FOMFormula.realize_and, FOMFormula.realize_exs,
    realize_tupleMulConstL hn, FOMFormula.realize_alls, FOMFormula.realize_imp,
    FOMFormula.realize_tupleLt, FOMFormula.realize_iOr, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨⟨pcTot, hpcTot, hhy_eq⟩, hstep⟩
    have hpcTot_eq : lexRank pcTot = bitRangeCount zv 0 xs.length := by
      have h1 := (realize_tuplePopCountPrefixFOM hn hD K
        (fun i => Sum.inl (z i)) (fun i => Sum.inl (s i)) Sum.inr (Sum.elim env pcTot)
        (by simpa only [Sum.elim_inl, hs] using hs_bd)).mp hpcTot
      simpa only [Sum.elim_inl, Sum.elim_inr, hs] using h1
    have hys_len : ys.length = bitRangeCount zv 0 xs.length := by
      have : ys.length * bitWidth k = bitRangeCount zv 0 xs.length * bitWidth k := by
        change lexRank (fun i => env (hy i)) = bitWidth k * lexRank pcTot at hhy_eq
        rw [← hhy, hhy_eq, hpcTot_eq, mul_comm]
      exact Nat.eq_of_mul_eq_mul_right hbk this
    have hper : ∀ j : Fin xs.length,
        zv.testBit j.val = (f (xs[j.val])).isSome ∧
        ∀ d : Fin k, f (xs[j.val]) = some d →
          ∃ hlt : bitRangeCount zv 0 j.val < ys.length, ys[bitRangeCount zv 0 j.val]'hlt = d := by
      intro j
      have hj_lt_nD : j.val < n ^ D := by
        have := lexRank_lt (fun i => env (s i)); omega
      let jt : Fin D → Fin n := lexEquiv.symm ⟨j.val, hj_lt_nD⟩
      have hjt : lexRank jt = j.val := congrArg Fin.val (lexEquiv.apply_symm_apply _)
      obtain ⟨jb, hjb, a, hdig, hbr⟩ :=
        hstep jt (by change lexRank jt < lexRank (fun i => env (s i)); omega)
      change lexRank jb = bitWidth q * lexRank jt at hjb
      have hjb_eq : lexRank jb = j.val * bitWidth q := by rw [hjb, hjt, mul_comm]
      have hjb_bd : lexRank jb + bitWidth q ≤ n ^ D := by
        have : (j.val + 1) * bitWidth q ≤ xs.length * bitWidth q := Nat.mul_le_mul_right _ j.isLt
        rw [Nat.add_mul, one_mul] at this; omega
      have hbits := (realize_tupleHasDigitAtL hn q D a
        (fun i => Sum.inl (Sum.inl (x i))) Sum.inr (Sum.elim (Sum.elim env jt) jb)
        (by simpa only [Sum.elim_inr] using hjb_bd)).mp hdig
      have ha_eq : a = xs[j.val] := by
        apply Fin.ext; refine Nat.eq_of_testBit_eq fun t => ?_
        by_cases ht : t < bitWidth q
        · have h1 := hbits t ht
          simp only [Sum.elim_inl, Sum.elim_inr] at h1
          change (lexRank (fun i => env (x i))).testBit (lexRank jb + t) = a.val.testBit t at h1
          rw [hjb_eq, ← hx] at h1
          exact ((addrCode_testBit_lt (k := q) (ρ := xs) j ht).symm.trans h1).symm
        · have h1 : a.val < 2 ^ t :=
            lt_of_lt_of_le (fin_lt_two_pow_bitWidth _) (Nat.pow_le_pow_right (by decide) (by omega))
          have h2 : (xs[j.val]).val < 2 ^ t :=
            lt_of_lt_of_le (fin_lt_two_pow_bitWidth _) (Nat.pow_le_pow_right (by decide) (by omega))
          rw [testBit_eq_false_of_lt h1, testBit_eq_false_of_lt h2]
      subst ha_eq
      cases hfa : f (xs[j.val]) with
      | none =>
          simp only [hfa, FOMFormula.realize_not, realize_tupleBitL hn,
            Sum.elim_inl, Sum.elim_inr] at hbr
          change ¬ zv.testBit (lexRank jt) = true at hbr
          rw [hjt] at hbr
          exact ⟨Bool.eq_false_iff.mpr hbr, fun d hd => by cases hd⟩
      | some d₀ =>
          simp only [hfa, FOMFormula.realize_and, realize_tupleBitL hn, FOMFormula.realize_exs,
            Sum.elim_inl, Sum.elim_inr] at hbr
          obtain ⟨hbit, pos, hpos, pb, hpb, hdigy⟩ := hbr
          change zv.testBit (lexRank jt) = true at hbit
          rw [hjt] at hbit
          have hpos_eq : lexRank pos = bitRangeCount zv 0 j.val := by
            have h1 := (realize_tuplePopCountPrefixFOM hn hD K
              (fun i => Sum.inl (Sum.inl (Sum.inl (z i))))
              (fun i => Sum.inl (Sum.inl (Sum.inr i))) Sum.inr
              (Sum.elim (Sum.elim (Sum.elim env jt) jb) pos)
              (by simp only [Sum.elim_inl, Sum.elim_inr]; change lexRank jt ≤ _; omega)).mp hpos
            simp only [Sum.elim_inl, Sum.elim_inr] at h1
            change lexRank pos = bitRangeCount zv 0 (lexRank jt) at h1
            rwa [hjt] at h1
          have hlt_y : bitRangeCount zv 0 j.val < ys.length := by
            have h1 : bitRangeCount zv 0 (j.val + 1) ≤ bitRangeCount zv 0 xs.length := by
              rw [bitRangeCount_add (Nat.zero_le (j.val + 1)) j.isLt]; omega
            rw [bitRangeCount_add (Nat.zero_le j.val) (Nat.le_succ _), bitRangeCount_succ,
              hbit] at h1
            simp at h1; omega
          rw [realize_tupleMulConstL hn] at hpb
          simp only [Sum.elim_inl, Sum.elim_inr] at hpb
          change lexRank pb = bitWidth k * lexRank pos at hpb
          have hpb_eq : lexRank pb = bitRangeCount zv 0 j.val * bitWidth k := by
            rw [hpb, hpos_eq, mul_comm]
          have hpb_bd : lexRank pb + bitWidth k ≤ n ^ D := by
            have : (bitRangeCount zv 0 j.val + 1) * bitWidth k ≤ ys.length * bitWidth k :=
              Nat.mul_le_mul_right _ hlt_y
            rw [Nat.add_mul, one_mul] at this
            have := lexRank_lt (fun i => env (hy i)); omega
          have hbits_y := (realize_tupleHasDigitAtL hn k D d₀
            (fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inl (y i))))) Sum.inr
            (Sum.elim (Sum.elim (Sum.elim (Sum.elim env jt) jb) pos) pb)
            (by simpa only [Sum.elim_inr] using hpb_bd)).mp hdigy
          have hy_get : ys[bitRangeCount zv 0 j.val]'hlt_y = d₀ := by
            apply Fin.ext; refine Nat.eq_of_testBit_eq fun t => ?_
            by_cases ht : t < bitWidth k
            · have h1 := hbits_y t ht
              simp only [Sum.elim_inl, Sum.elim_inr] at h1
              change (lexRank (fun i => env (y i))).testBit (lexRank pb + t) =
                d₀.val.testBit t at h1
              rw [hpb_eq, ← hy_code] at h1
              exact (addrCode_testBit_lt (k := k) (ρ := ys) ⟨_, hlt_y⟩ ht).symm.trans h1
            · have h1 : (ys[bitRangeCount zv 0 j.val]'hlt_y).val < 2 ^ t :=
                lt_of_lt_of_le (fin_lt_two_pow_bitWidth _)
                  (Nat.pow_le_pow_right (by decide) (by omega))
              have h2 : d₀.val < 2 ^ t :=
                lt_of_lt_of_le (fin_lt_two_pow_bitWidth _)
                  (Nat.pow_le_pow_right (by decide) (by omega))
              rw [testBit_eq_false_of_lt h1, testBit_eq_false_of_lt h2]
          exact ⟨by simp [hbit], fun d hd => by injection hd with hd'; exact ⟨hlt_y, hd' ▸ hy_get⟩⟩
    have hmatch : ∀ j : Fin xs.length, zv.testBit j.val = (f (xs[j.val])).isSome :=
      fun j => (hper j).1
    obtain ⟨hlen_fm, hget_fm⟩ := hfm_len xs hmatch
    refine ⟨hmatch, List.ext_getElem (by omega) fun idx hi1 hi2 => ?_⟩
    -- Find the unique `j` with `f xs[j] = some _` and `bitRangeCount zv 0 j = idx`
    have hex_j : ∃ j : Fin xs.length, zv.testBit j.val = true ∧ bitRangeCount zv 0 j.val = idx := by
      have hidx_lt : idx < bitRangeCount zv 0 xs.length := by omega
      let S := (Finset.Ico 0 xs.length).filter (fun i => zv.testBit i = true)
      have hcardS : S.card = bitRangeCount zv 0 xs.length := rfl
      let eS := S.orderEmbOfFin hcardS
      let jv := eS ⟨idx, hidx_lt⟩
      have hjv_mem : jv ∈ S := Finset.orderEmbOfFin_mem S hcardS ⟨idx, hidx_lt⟩
      have hjv_lt : jv < xs.length := (Finset.mem_Ico.mp (Finset.mem_filter.mp hjv_mem).1).2
      have hjv_bit : zv.testBit jv = true := (Finset.mem_filter.mp hjv_mem).2
      have hmem_range : ∀ {i : ℕ}, i ∈ S → ∃ r : Fin (bitRangeCount zv 0 xs.length), eS r = i := by
        intro i hi
        have hcoe : i ∈ (S : Set ℕ) := Finset.mem_coe.mpr hi
        rw [← Finset.range_orderEmbOfFin S hcardS] at hcoe
        exact Set.mem_range.mp hcoe
      refine ⟨⟨jv, hjv_lt⟩, hjv_bit, ?_⟩
      unfold bitRangeCount
      refine (Finset.card_bij (fun i hi => by
          have hi' := Finset.mem_filter.mp hi
          have hi_in : i ∈ S := Finset.mem_filter.mpr
            ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, lt_trans (Finset.mem_Ico.mp hi'.1).2 hjv_lt⟩, hi'.2⟩
          exact (Classical.choose (hmem_range hi_in)).val)
        (fun i hi => by
          have hi' := Finset.mem_filter.mp hi
          have hi_in : i ∈ S := Finset.mem_filter.mpr
            ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, lt_trans (Finset.mem_Ico.mp hi'.1).2 hjv_lt⟩, hi'.2⟩
          have hspec := Classical.choose_spec (hmem_range hi_in)
          have hlt : eS (Classical.choose (hmem_range hi_in)) < eS ⟨idx, hidx_lt⟩ :=
            hspec.symm ▸ (Finset.mem_Ico.mp hi'.1).2
          exact Finset.mem_range.mpr (eS.strictMono.lt_iff_lt.mp hlt))
        (fun i₁ hi₁ i₂ hi₂ heq => by
          have hi1_in : i₁ ∈ S := Finset.mem_filter.mpr
            ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _,
              lt_trans (Finset.mem_Ico.mp (Finset.mem_filter.mp hi₁).1).2 hjv_lt⟩,
              (Finset.mem_filter.mp hi₁).2⟩
          have hi2_in : i₂ ∈ S := Finset.mem_filter.mpr
            ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _,
              lt_trans (Finset.mem_Ico.mp (Finset.mem_filter.mp hi₂).1).2 hjv_lt⟩,
              (Finset.mem_filter.mp hi₂).2⟩
          have h1 := Classical.choose_spec (hmem_range hi1_in)
          have h2 := Classical.choose_spec (hmem_range hi2_in)
          rw [← h1, ← h2, Fin.ext heq])
        (fun r hr => by
          have hr' := Finset.mem_range.mp hr
          let i := eS ⟨r, lt_trans hr' hidx_lt⟩
          have hi_mem : i ∈ S := Finset.orderEmbOfFin_mem S hcardS ⟨r, lt_trans hr' hidx_lt⟩
          have hi_lt : i < jv := eS.strictMono hr'
          refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, hi_lt⟩,
            (Finset.mem_filter.mp hi_mem).2⟩, ?_⟩
          have hspec := Classical.choose_spec (hmem_range hi_mem)
          exact congrArg Fin.val (eS.injective hspec))).trans (Finset.card_range idx)
    obtain ⟨j, hjbit, hjcnt⟩ := hex_j
    have hsome : (f (xs[j.val])).isSome := (hmatch j).symm.trans hjbit
    obtain ⟨d, hfd⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨_, hy1⟩ := (hper j).2 d hfd
    obtain ⟨_, hy2⟩ := hget_fm j d hfd
    simp only [hjcnt] at hy1 hy2
    exact hy1.trans hy2.symm
  · rintro ⟨hmatch, hys_eq⟩
    obtain ⟨hlen_fm, hget_fm⟩ := hfm_len xs hmatch
    have hys_len : ys.length = bitRangeCount zv 0 xs.length := by rw [hys_eq, hlen_fm]
    have hpc_lt : bitRangeCount zv 0 xs.length < n ^ D := by
      have : bitRangeCount zv 0 xs.length ≤ xs.length := by
        simpa using bitRangeCount_le_sub zv 0 xs.length
      have := lexRank_lt (fun i => env (s i)); omega
    let pcTot : Fin D → Fin n := lexEquiv.symm ⟨bitRangeCount zv 0 xs.length, hpc_lt⟩
    have hpcTot : lexRank pcTot = bitRangeCount zv 0 xs.length :=
      congrArg Fin.val (lexEquiv.apply_symm_apply _)
    refine ⟨⟨pcTot,
      (realize_tuplePopCountPrefixFOM hn hD K
        (fun i => Sum.inl (z i)) (fun i => Sum.inl (s i)) Sum.inr (Sum.elim env pcTot)
        (by simpa only [Sum.elim_inl, hs] using hs_bd)).mpr
        (by simpa only [Sum.elim_inl, Sum.elim_inr, hs] using hpcTot),
      by
        change lexRank (fun i => env (hy i)) = bitWidth k * lexRank pcTot
        rw [hhy, hys_len, hpcTot, mul_comm]⟩,
      fun jt hjt => ?_⟩
    change lexRank jt < lexRank (fun i => env (s i)) at hjt
    have hj_lt : lexRank jt < xs.length := by omega
    have hjb_lt : lexRank jt * bitWidth q < n ^ D := by
      have : lexRank jt * bitWidth q < xs.length * bitWidth q :=
        Nat.mul_lt_mul_of_pos_right hj_lt hbq
      omega
    let jb : Fin D → Fin n := lexEquiv.symm ⟨lexRank jt * bitWidth q, hjb_lt⟩
    have hjb : lexRank jb = lexRank jt * bitWidth q :=
      congrArg Fin.val (lexEquiv.apply_symm_apply _)
    have hjb_bd : lexRank jb + bitWidth q ≤ n ^ D := by
      have : (lexRank jt + 1) * bitWidth q ≤ xs.length * bitWidth q := Nat.mul_le_mul_right _ hj_lt
      rw [Nat.add_mul, one_mul] at this; omega
    refine ⟨jb, by change lexRank jb = bitWidth q * lexRank jt; rw [hjb, mul_comm],
      xs[lexRank jt]'hj_lt, ?_, ?_⟩
    · rw [realize_tupleHasDigitAtL hn q D _ (fun i => Sum.inl (Sum.inl (x i))) Sum.inr
        (Sum.elim (Sum.elim env jt) jb) (by simpa only [Sum.elim_inr] using hjb_bd)]
      intro t ht; simp only [Sum.elim_inl, Sum.elim_inr]
      change (lexRank (fun i => env (x i))).testBit (lexRank jb + t) = _
      rw [hjb, ← hx]
      exact addrCode_testBit_lt (k := q) (ρ := xs) ⟨lexRank jt, hj_lt⟩ ht
    · have hm_j := hmatch ⟨lexRank jt, hj_lt⟩
      cases hfa : f (xs[lexRank jt]'hj_lt) with
      | none =>
          simp only [FOMFormula.realize_not, realize_tupleBitL hn, Sum.elim_inl, Sum.elim_inr]
          change ¬ zv.testBit (lexRank jt) = true
          rw [hfa] at hm_j; simp only [Option.isSome_none] at hm_j
          simp [hm_j]
      | some d₀ =>
          simp only [FOMFormula.realize_and, realize_tupleBitL hn, FOMFormula.realize_exs,
            Sum.elim_inl, Sum.elim_inr]
          rw [hfa] at hm_j; simp only [Option.isSome_some] at hm_j
          obtain ⟨hlt_fm, hget_d⟩ := hget_fm ⟨lexRank jt, hj_lt⟩ d₀ hfa
          have hlt_ys : bitRangeCount zv 0 (lexRank jt) < ys.length := by rw [hys_eq]; exact hlt_fm
          have hpos_lt : bitRangeCount zv 0 (lexRank jt) < n ^ D := by
            have := bitRangeCount_le_sub zv 0 (lexRank jt)
            have := lexRank_lt (fun i => env (s i)); omega
          have hpb_lt : bitRangeCount zv 0 (lexRank jt) * bitWidth k < n ^ D := by
            have : bitRangeCount zv 0 (lexRank jt) * bitWidth k < ys.length * bitWidth k :=
              Nat.mul_lt_mul_of_pos_right hlt_ys hbk
            have := lexRank_lt (fun i => env (hy i)); omega
          let pos : Fin D → Fin n := lexEquiv.symm ⟨bitRangeCount zv 0 (lexRank jt), hpos_lt⟩
          let pb : Fin D → Fin n :=
            lexEquiv.symm ⟨bitRangeCount zv 0 (lexRank jt) * bitWidth k, hpb_lt⟩
          have hpos : lexRank pos = bitRangeCount zv 0 (lexRank jt) :=
            congrArg Fin.val (lexEquiv.apply_symm_apply _)
          have hpb : lexRank pb = bitRangeCount zv 0 (lexRank jt) * bitWidth k :=
            congrArg Fin.val (lexEquiv.apply_symm_apply _)
          have hpb_bd : lexRank pb + bitWidth k ≤ n ^ D := by
            have : (bitRangeCount zv 0 (lexRank jt) + 1) * bitWidth k ≤ ys.length * bitWidth k :=
              Nat.mul_le_mul_right _ hlt_ys
            rw [Nat.add_mul, one_mul] at this
            have := lexRank_lt (fun i => env (hy i)); omega
          refine ⟨by change zv.testBit (lexRank jt) = true; exact hm_j, pos,
            (realize_tuplePopCountPrefixFOM hn hD K
              (fun i => Sum.inl (Sum.inl (Sum.inl (z i))))
              (fun i => Sum.inl (Sum.inl (Sum.inr i))) Sum.inr
              (Sum.elim (Sum.elim (Sum.elim env jt) jb) pos)
              (by simp only [Sum.elim_inl, Sum.elim_inr]; change lexRank jt ≤ _; omega)).mpr
              (by simpa only [Sum.elim_inl, Sum.elim_inr] using hpos),
            pb, by
              rw [realize_tupleMulConstL hn]
              simp only [Sum.elim_inl, Sum.elim_inr]
              change lexRank pb = bitWidth k * lexRank pos
              rw [hpb, hpos, mul_comm], ?_⟩
          rw [realize_tupleHasDigitAtL hn k D d₀
            (fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inl (y i))))) Sum.inr
            (Sum.elim (Sum.elim (Sum.elim (Sum.elim env jt) jb) pos) pb)
            (by simpa only [Sum.elim_inr] using hpb_bd)]
          intro t ht
          simp only [Sum.elim_inl, Sum.elim_inr]
          change (lexRank (fun i => env (y i))).testBit (lexRank pb + t) = _
          rw [hpb, ← hy_code,
            addrCode_testBit_lt (k := k) (ρ := ys) ⟨bitRangeCount zv 0 (lexRank jt), hlt_ys⟩ ht]
          have : ys[bitRangeCount zv 0 (lexRank jt)]'hlt_ys = d₀ := by
            subst hys_eq; exact hget_d
          rw [this]

end PopCountFO

end MaskedProj


end Papers.arxiv_1704_08705
