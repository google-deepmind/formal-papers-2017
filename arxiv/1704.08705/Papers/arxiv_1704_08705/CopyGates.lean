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

public import Papers.arxiv_1704_08705.CopyElim
public import Papers.arxiv_1704_08705.TupleEnc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Copy-Gate Elimination in EC-Representation (Lemma 3.8)

Formalizes **Lemma 3.8 (`lem:copy-gates`)**: for any constants `c, d : ℕ`, mapping a circuit `C`
with copy gates of size `n` and depth `≤ c · log₂ n + d` (in EC-representation) to the equivalent
copy-free circuit `C.elimCopyGates` (in EC-representation) with `size ≤ C.size` and
`depth ≤ C.depth` is FOM-computable (`copyGates_elim_fomComputable`).
-/

public section

namespace Papers.arxiv_1704_08705

open FirstOrder Language Structure
open Cslib.Logic.FO.Ordered (lexEquiv lexRank lexRank_apply lexRank_lt)

/-! ### Pure-`IsFO` subformulas for copy-gate elimination (Lemma 3.8) -/

section CopyElimFO

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Pure `IsFO` formula testing that vertex `v` is a non-copy gate in `C.toECOrderedStruct`. -/
private noncomputable def nonCopyFOM {σ : SortedSignature S} {α : Type} (v : α) :
    FOMFormula (ecLanguage (max 1 σ.maxRank) (Option (CircuitLabel σ))) α :=
  FOMFormula.not (FOMFormula.inputRel (ECRel.label (some .copy)) ![v])

private theorem isFO_nonCopyFOM {σ : SortedSignature S} {α : Type} (v : α) :
    FOMFormula.IsFO (nonCopyFOM (σ := σ) v) :=
  FOMFormula.isFO_inputRel _ _

private theorem realize_nonCopyFOM {σ : SortedSignature S} (C : SortedCircuit σ) {α : Type}
    (v : α) (env : α → Fin C.size) :
    (nonCopyFOM (σ := σ) v).Realize (inst := (C.graph.withMarked C.out).toECStructure) env ↔
      C.gateLabel (env v) ≠ .copy := by
  let _ := (C.graph.withMarked C.out).toECStructure
  simp only [nonCopyFOM, FOMFormula.realize_not]
  change ¬ (C.graph.withMarked C.out).label (env v) (some .copy) ↔ _
  simp only [KOrderedGraph.withMarked_label_some, C.label_iff]

private theorem withMarked_follow {k n : ℕ} {A : Type*} (G : KOrderedGraph k A n)
    (m u : Fin n) (ρ : List (Fin k)) :
    (G.withMarked m).follow u ρ = G.follow u ρ := by
  induction ρ generalizing u with
  | nil => rfl
  | cons d r ih =>
      simp only [KOrderedGraph.follow_cons]
      have hsucc : (G.withMarked m).succ u d = G.succ u d := rfl
      rw [hsucc]
      cases G.succ u d with
      | none => rfl
      | some v => exact ih v

/-- Pure `IsFO` formula testing that `prefCode` encodes the prefix of `ρCode` of bit-length `jb`. -/
private noncomputable def isPrefixAtFOM {L : FirstOrder.Language} [L.IsRelational] {α : Type}
    (k D : ℕ) (ρCode prefCode jb : Fin D → α) : FOMFormula L α :=
  FOMFormula.and
    (isValidTupleAddrWithHighL k D prefCode jb)
    (FOMFormula.alls D (FOMFormula.imp
      (FOMFormula.tupleLt Sum.inr (fun i => .inl (jb i)))
      (FOMFormula.iff
        (tupleBitL D (fun i => .inl (prefCode i)) Sum.inr)
        (tupleBitL D (fun i => .inl (ρCode i)) Sum.inr))))

private theorem isFO_isPrefixAtFOM {L : FirstOrder.Language} [L.IsRelational] {α : Type}
    (k D : ℕ) (ρCode prefCode jb : Fin D → α) :
    FOMFormula.IsFO (isPrefixAtFOM (L := L) k D ρCode prefCode jb) :=
  ⟨isFO_isValidTupleAddrWithHighL k D _ _,
    FOMFormula.isFO_alls D _ ⟨FOMFormula.isFO_tupleLt _ _,
      ⟨⟨isFO_tupleBitL D _ _, isFO_tupleBitL D _ _⟩,
       ⟨isFO_tupleBitL D _ _, isFO_tupleBitL D _ _⟩⟩⟩⟩

private theorem realize_isPrefixAtFOM {L : FirstOrder.Language} [L.IsRelational] {n : ℕ}
    (hn : 0 < n) [L.Structure (Fin n)] {α : Type} (k D : ℕ) (ρCode prefCode jb : Fin D → α)
    (env : α → Fin n) {ρ : List (Fin k)} {j : ℕ}
    (hρ : addrCode k ρ = lexRank (fun i => env (ρCode i)))
    (hjb : lexRank (fun i => env (jb i)) = j * bitWidth k)
    (hj : j ≤ ρ.length) :
    (isPrefixAtFOM (L := L) k D ρCode prefCode jb).Realize env ↔
      lexRank (fun i => env (prefCode i)) = addrCode k (ρ.take j) := by
  have hbk := bitWidth_pos k
  simp only [isPrefixAtFOM, FOMFormula.realize_and, realize_isValidTupleAddrWithHighL hn,
    FOMFormula.realize_alls, FOMFormula.realize_imp, FOMFormula.realize_tupleLt,
    FOMFormula.realize_iff, realize_tupleBitL hn, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨⟨π, hπ_code, hπ_high⟩, hbits⟩
    have hπ_len : π.length = j := Nat.eq_of_mul_eq_mul_right hbk (hπ_high.symm.trans hjb)
    have hπ_eq : π = ρ.take j := by
      refine List.ext_getElem (by rw [List.length_take]; omega) fun r hr1 hr2 => ?_
      apply Fin.ext; refine Nat.eq_of_testBit_eq fun b => ?_
      by_cases hb : b < bitWidth k
      · have hpos_lt : r * bitWidth k + b < j * bitWidth k := by
          have : (r + 1) * bitWidth k ≤ j * bitWidth k := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at this; omega
        have hpos_nD : r * bitWidth k + b < n ^ D :=
          lt_trans (hjb ▸ hpos_lt) (lexRank_lt (fun i => env (jb i)))
        obtain ⟨bt, hbt⟩ : ∃ bt : Fin D → Fin n, lexRank bt = r * bitWidth k + b :=
          ⟨lexEquiv.symm ⟨r * bitWidth k + b, hpos_nD⟩,
            congrArg Fin.val (lexEquiv.apply_symm_apply _)⟩
        have hiff := hbits bt (by change lexRank bt < _; omega)
        change (lexRank (fun i => env (prefCode i))).testBit (lexRank bt) = true ↔
          (lexRank (fun i => env (ρCode i))).testBit (lexRank bt) = true at hiff
        rw [hbt, ← hπ_code, ← hρ,
          addrCode_testBit_lt (k := k) (ρ := π) ⟨r, hr1⟩ hb,
          addrCode_testBit_lt (k := k) (ρ := ρ) ⟨r, by omega⟩ hb] at hiff
        simpa [List.getElem_take] using Bool.eq_iff_iff.mpr hiff
      · have h1 : (π[r]'hr1).val < 2 ^ b :=
          lt_of_lt_of_le (fin_lt_two_pow_bitWidth _) (Nat.pow_le_pow_right (by decide) (by omega))
        have h2 : ((ρ.take j)[r]'hr2).val < 2 ^ b :=
          lt_of_lt_of_le (fin_lt_two_pow_bitWidth _) (Nat.pow_le_pow_right (by decide) (by omega))
        rw [testBit_eq_false_of_lt h1, testBit_eq_false_of_lt h2]
    rw [← hπ_code, hπ_eq]
  · intro heq
    have hlen : (ρ.take j).length = j := by rw [List.length_take]; omega
    refine ⟨⟨ρ.take j, heq.symm, by rw [hjb, hlen]⟩, fun bt hbt => ?_⟩
    change lexRank bt < lexRank (fun i => env (jb i)) at hbt
    have hlt : lexRank bt < j * bitWidth k := by omega
    let r := lexRank bt / bitWidth k
    let b := lexRank bt % bitWidth k
    have hr_lt : r < j := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hb_lt : b < bitWidth k := Nat.mod_lt _ hbk
    have hdecomp : lexRank bt = r * bitWidth k + b := by
      have hdm := (Nat.div_add_mod (lexRank bt) (bitWidth k)).symm
      rw [mul_comm] at hdm
      exact hdm
    change (lexRank (fun i => env (prefCode i))).testBit (lexRank bt) = true ↔
      (lexRank (fun i => env (ρCode i))).testBit (lexRank bt) = true
    rw [heq, ← hρ, hdecomp,
      addrCode_testBit_lt (k := k) (ρ := ρ.take j) ⟨r, by omega⟩ hb_lt,
      addrCode_testBit_lt (k := k) (ρ := ρ) ⟨r, by omega⟩ hb_lt,
      List.getElem_take]

/-- Pure `IsFO` formula asserting `C.resolveCopy u = v` for circuits of depth `≤ c · log₂ n + d`. -/
private noncomputable def resolveCopyFOM (σ : SortedSignature S) (c d : ℕ) {α : Type} (u v : α) :
    FOMFormula (ecLanguage (max 1 σ.maxRank) (Option (CircuitLabel σ))) α :=
  let k := max 1 σ.maxRank
  let D := addrTupleDim k c d
  let M := ecStepBudget k c d
  FOMFormula.and (nonCopyFOM (σ := σ) v)
    (FOMFormula.exs D (FOMFormula.exs D (FOMFormula.exs D
      -- `ρCode` (2), `hρ` (1), `sLen` (0)
      (FOMFormula.and
        (isValidTupleAddrWithHighL k D (fun i => .inl (.inl (.inr i))) (fun i => .inl (.inr i)))
        (FOMFormula.and
          (tupleMulConstL D (bitWidth k) Sum.inr (fun i => .inl (.inr i)))
          (FOMFormula.and
            (ecFollowTupleFOM k D M (.inl (.inl (.inl u))) (.inl (.inl (.inl v)))
              (fun i => .inl (.inl (.inr i))))
            (FOMFormula.alls D (FOMFormula.imp
              (FOMFormula.tupleLt Sum.inr (fun i => .inl (.inr i)))
              (FOMFormula.exs D (FOMFormula.exs D (FOMFormula.ex
                -- `jb` (2), `prefCode` (1), `w` (0)
                (FOMFormula.and
                  (tupleMulConstL D (bitWidth k)
                    (fun i => some (.inl (.inl (.inr i)))) (fun i => some (.inl (.inr i))))
                  (FOMFormula.and
                    (isPrefixAtFOM k D
                      (fun i => some (.inl (.inl (.inl (.inl (.inl (.inr i)))))))
                      (fun i => some (.inr i))
                      (fun i => some (.inl (.inr i))))
                    (FOMFormula.and
                      (ecFollowTupleFOM k D M
                        (some (.inl (.inl (.inl (.inl (.inl (.inl u)))))))
                        none
                        (fun i => some (.inr i)))
                      (FOMFormula.not (nonCopyFOM (σ := σ) none))))))))))))))))

private theorem isFO_resolveCopyFOM (σ : SortedSignature S) (c d : ℕ) {α : Type} (u v : α) :
    FOMFormula.IsFO (resolveCopyFOM σ c d u v) :=
  ⟨isFO_nonCopyFOM v,
    FOMFormula.isFO_exs _ _ (FOMFormula.isFO_exs _ _ (FOMFormula.isFO_exs _ _
      ⟨isFO_isValidTupleAddrWithHighL _ _ _ _,
        ⟨isFO_tupleMulConstL _ _ _ _,
          ⟨isFO_ecFollowTupleFOM _ _ _ _ _ _,
            FOMFormula.isFO_alls _ _ ⟨FOMFormula.isFO_tupleLt _ _,
              FOMFormula.isFO_exs _ _ (FOMFormula.isFO_exs _ _
                ⟨isFO_tupleMulConstL _ _ _ _,
                  ⟨isFO_isPrefixAtFOM _ _ _ _ _,
                    ⟨isFO_ecFollowTupleFOM _ _ _ _ _ _,
                      isFO_nonCopyFOM none⟩⟩⟩)⟩⟩⟩⟩))⟩

private theorem realize_resolveCopyFOM {σ : SortedSignature S} (C : SortedCircuit σ) {c d : ℕ}
    (hdepth : C.depth ≤ c * Nat.log 2 C.size + d) {α : Type} (u v : α) (env : α → Fin C.size) :
    (resolveCopyFOM σ c d u v).Realize (inst := (C.graph.withMarked C.out).toECStructure) env ↔
      C.resolveCopy (env u) = env v := by
  let _ := (C.graph.withMarked C.out).toECStructure
  have hn := C.graph.size_pos
  let k := max 1 σ.maxRank
  let D := addrTupleDim k c d
  let M := ecStepBudget k c d
  have hD : 0 < D := addrTupleDim_pos k c d
  have hbk := bitWidth_pos k
  rw [C.resolveCopy_eq_iff_pureCopyPath]
  unfold resolveCopyFOM; rw [SortedCircuit.pureCopyPath_iff]
  simp only [FOMFormula.realize_and, realize_nonCopyFOM C, FOMFormula.realize_exs,
    realize_isValidTupleAddrWithHighL hn, realize_tupleMulConstL hn,
    FOMFormula.realize_alls, FOMFormula.realize_imp, FOMFormula.realize_tupleLt,
    FOMFormula.realize_ex, FOMFormula.realize_not, Sum.elim_inl, Sum.elim_inr,
    Option.elim_none, Option.elim_some]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨ρCode, hρ, sLen, ⟨ρ, hρ_code, hhρ⟩, hmul, hfol, hall⟩
    have hs_eq : lexRank sLen = ρ.length :=
      Nat.eq_of_mul_eq_mul_right hbk (by rw [← hhρ, hmul, mul_comm])
    let env3 := Sum.elim (Sum.elim (Sum.elim env ρCode) hρ) sLen
    obtain ⟨ρ', hρ'_code, hρ'_fol⟩ := realize_ecFollowTupleFOM_sound (C.graph.withMarked C.out)
      hD M (.inl (.inl (.inl u))) (.inl (.inl (.inl v))) (fun i => .inl (.inl (.inr i))) env3 hfol
    simp only [env3, Sum.elim_inl, Sum.elim_inr] at hρ'_code hρ'_fol
    have hρ'_eq : ρ' = ρ := addrCode_injective k (hρ'_code.trans hρ_code.symm)
    rw [hρ'_eq, withMarked_follow] at hρ'_fol
    refine ⟨ρ, hρ'_fol, fun j hj => ?_⟩
    have hj_nD : j < C.size ^ D := lt_trans (hs_eq ▸ hj) (lexRank_lt sLen)
    obtain ⟨jt, hjt⟩ : ∃ jt : Fin D → Fin C.size, lexRank jt = j :=
      ⟨lexEquiv.symm ⟨j, hj_nD⟩, congrArg Fin.val (lexEquiv.apply_symm_apply _)⟩
    obtain ⟨jb, prefCode, w, hjb, hpref, hfolP, hnotNC⟩ :=
      hall jt (by change lexRank jt < lexRank sLen; omega)
    have hjb_eq : lexRank jb = j * bitWidth k := by rw [hjb, hjt, mul_comm]
    let env6 := fun x => Option.elim x w (Sum.elim (Sum.elim (Sum.elim env3 jt) jb) prefCode)
    have hpref_eq := (realize_isPrefixAtFOM hn k D
      (fun i => some (.inl (.inl (.inl (.inl (.inl (.inr i)))))))
      (fun i => some (.inr i)) (fun i => some (.inl (.inr i))) env6
      (by simpa only [env6, env3, Option.elim_some, Sum.elim_inl, Sum.elim_inr] using hρ_code)
      (by simpa only [env6, env3, Option.elim_some, Sum.elim_inl, Sum.elim_inr] using hjb_eq)
      (le_of_lt hj)).mp hpref
    simp only [env6, Option.elim_some, Sum.elim_inr] at hpref_eq
    obtain ⟨π, hπ_code, hπ_fol⟩ := realize_ecFollowTupleFOM_sound (C.graph.withMarked C.out)
      hD M (some (.inl (.inl (.inl (.inl (.inl (.inl u))))))) none (fun i => some (.inr i))
      env6 hfolP
    simp only [env6, env3, Option.elim_none, Option.elim_some, Sum.elim_inl, Sum.elim_inr,
      withMarked_follow] at hπ_code hπ_fol
    have hπ_eq : π = ρ.take j := addrCode_injective k (hπ_code.trans hpref_eq)
    subst hπ_eq
    refine ⟨w, hπ_fol, ?_⟩
    by_contra hne; exact hnotNC hne
  · rintro ⟨ρ, hfol, hcopy⟩
    have hρ_le : ρ.length ≤ c * Nat.log 2 C.size + d :=
      (C.graph.length_le_dagDepth_of_follow C.acyclic hfol).trans
        (by rw [← SortedCircuit.depth_eq_dagDepth]; exact hdepth)
    have hρ_code_lt : addrCode k ρ < C.size ^ D := by
      by_cases hn1 : C.size = 1
      · have hρ0 : ρ = [] := by
          cases ρ with
          | nil => rfl
          | cons d' rest =>
              simp only [KOrderedGraph.follow_cons] at hfol
              cases hs : C.graph.succ (env u) d' with
              | none => simp [hs] at hfol
              | some w =>
                  have hweq : w = env u := Fin.ext (by omega)
                  exact absurd (Relation.TransGen.single ⟨d', hweq ▸ hs⟩) (C.acyclic (env u))
        rw [hρ0, addrCode_nil]; exact Nat.pow_pos hn
      · exact addrCode_lt_pow_dim (k := k) (by omega) hρ_le
    have hhρ_lt : ρ.length * bitWidth k < C.size ^ D := by
      by_cases hρ0 : ρ = []
      · rw [hρ0, List.length_nil, zero_mul]; exact Nat.pow_pos hn
      · exact lt_trans Nat.lt_two_pow_self (lt_of_le_of_lt (addrCode_bounds hρ0).1 hρ_code_lt)
    have hs_lt : ρ.length < C.size ^ D :=
      lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hbk) hhρ_lt
    obtain ⟨ρCode, hρCode_rk⟩ : ∃ ρCode : Fin D → Fin C.size, lexRank ρCode = addrCode k ρ :=
      ⟨lexEquiv.symm ⟨addrCode k ρ, hρ_code_lt⟩, congrArg Fin.val (lexEquiv.apply_symm_apply _)⟩
    obtain ⟨hρ, hhρ_rk⟩ : ∃ hρ : Fin D → Fin C.size, lexRank hρ = ρ.length * bitWidth k :=
      ⟨lexEquiv.symm ⟨ρ.length * bitWidth k, hhρ_lt⟩,
        congrArg Fin.val (lexEquiv.apply_symm_apply _)⟩
    obtain ⟨sLen, hsLen_rk⟩ : ∃ sLen : Fin D → Fin C.size, lexRank sLen = ρ.length :=
      ⟨lexEquiv.symm ⟨ρ.length, hs_lt⟩, congrArg Fin.val (lexEquiv.apply_symm_apply _)⟩
    let env3 := Sum.elim (Sum.elim (Sum.elim env ρCode) hρ) sLen
    refine ⟨ρCode, hρ, sLen, ⟨ρ, hρCode_rk.symm, hhρ_rk⟩, by rw [hhρ_rk, hsLen_rk, mul_comm],
      ?_, ?_⟩
    · exact realize_ecFollowTupleFOM_complete (C.graph.withMarked C.out) hD M
        (.inl (.inl (.inl u))) (.inl (.inl (.inl v))) (fun i => .inl (.inl (.inr i))) env3
        (by simpa only [env3, Sum.elim_inl, Sum.elim_inr] using hρCode_rk.symm)
        (ec_step_bound hn hρ_le)
        (by simpa only [env3, Sum.elim_inl, Sum.elim_inr, withMarked_follow] using hfol)
    · intro jt hjt
      change lexRank jt < lexRank sLen at hjt
      have hj_lt : lexRank jt < ρ.length := by omega
      obtain ⟨w, hw_fol, hw_copy⟩ := hcopy (lexRank jt) hj_lt
      have hjb_lt : lexRank jt * bitWidth k < C.size ^ D :=
        lt_trans (Nat.mul_lt_mul_of_pos_right hj_lt hbk) hhρ_lt
      have hpref_le : (ρ.take (lexRank jt)).length ≤ c * Nat.log 2 C.size + d := by
        rw [List.length_take]; omega
      have hpref_lt : addrCode k (ρ.take (lexRank jt)) < C.size ^ D := by
        by_cases h0 : ρ.take (lexRank jt) = []
        · rw [h0, addrCode_nil]; exact Nat.pow_pos hn
        · have hn2 : 2 ≤ C.size := by
            by_contra h1; have heq1 : C.size = 1 := by omega
            have hlt : lexRank jt < C.size ^ D := lexRank_lt jt
            have hpow : C.size ^ D = 1 := by rw [heq1, one_pow]
            have hj0 : lexRank jt = 0 := by omega
            rw [hj0, List.take_zero] at h0; exact h0 rfl
          exact addrCode_lt_pow_dim (k := k) hn2 hpref_le
      obtain ⟨jb, hjb_rk⟩ : ∃ jb : Fin D → Fin C.size, lexRank jb = lexRank jt * bitWidth k :=
        ⟨lexEquiv.symm ⟨lexRank jt * bitWidth k, hjb_lt⟩,
          congrArg Fin.val (lexEquiv.apply_symm_apply _)⟩
      obtain ⟨prefCode, hpref_rk⟩ : ∃ prefCode : Fin D → Fin C.size,
          lexRank prefCode = addrCode k (ρ.take (lexRank jt)) :=
        ⟨lexEquiv.symm ⟨addrCode k (ρ.take (lexRank jt)), hpref_lt⟩,
          congrArg Fin.val (lexEquiv.apply_symm_apply _)⟩
      let env6 := fun x => Option.elim x w (Sum.elim (Sum.elim (Sum.elim env3 jt) jb) prefCode)
      refine ⟨jb, prefCode, w, by rw [hjb_rk, mul_comm], ?_, ?_, by simp [hw_copy]⟩
      · exact (realize_isPrefixAtFOM
          (L := ecLanguage (max 1 σ.maxRank) (Option (CircuitLabel σ))) hn k D
          (fun i => some (.inl (.inl (.inl (.inl (.inl (.inr i)))))))
          (fun i => some (.inr i)) (fun i => some (.inl (.inr i))) env6
          (by simpa only [env6, env3, Option.elim_some, Sum.elim_inl, Sum.elim_inr] using
            hρCode_rk.symm)
          (by simpa only [env6, env3, Option.elim_some, Sum.elim_inl, Sum.elim_inr] using hjb_rk)
          (le_of_lt hj_lt)).mpr
          (by simpa only [env6, Option.elim_some, Sum.elim_inl, Sum.elim_inr] using hpref_rk)
      · exact realize_ecFollowTupleFOM_complete (C.graph.withMarked C.out) hD M
          (some (.inl (.inl (.inl (.inl (.inl (.inl u))))))) none (fun i => some (.inr i)) env6
          (by simpa only [env6, Option.elim_some, Sum.elim_inl, Sum.elim_inr] using hpref_rk.symm)
          (ec_step_bound hn hpref_le)
          (by simpa only [env6, env3, Option.elim_none, Option.elim_some, Sum.elim_inl,
            Sum.elim_inr, withMarked_follow] using hw_fol)

/-- Pure `IsFO` formula asserting that for every `j < sLen`, bit `j` of `zMask` is set iff the
vertex reached along `ρ.take j` from `u` is a non-copy gate. -/
private noncomputable def maskMatchNonCopyFOM (σ : SortedSignature S) (c d : ℕ) {α : Type}
    (u : α) (ρCode sLen zMask : Fin (addrTupleDim (max 1 σ.maxRank) c d) → α) :
    FOMFormula (ecLanguage (max 1 σ.maxRank) (Option (CircuitLabel σ))) α :=
  let k := max 1 σ.maxRank
  let D := addrTupleDim k c d
  let M := ecStepBudget k c d
  FOMFormula.alls D (FOMFormula.imp
    (FOMFormula.tupleLt Sum.inr (fun i => .inl (sLen i)))
    (FOMFormula.exs D (FOMFormula.exs D (FOMFormula.ex
      -- `jb` (2), `prefCode` (1), `w` (0)
      (FOMFormula.and
        (tupleMulConstL D (bitWidth k)
          (fun i => some (.inl (.inl (.inr i)))) (fun i => some (.inl (.inr i))))
        (FOMFormula.and
          (isPrefixAtFOM k D
            (fun i => some (.inl (.inl (.inl (ρCode i)))))
            (fun i => some (.inr i))
            (fun i => some (.inl (.inr i))))
          (FOMFormula.and
            (ecFollowTupleFOM k D M (some (.inl (.inl (.inl u)))) none (fun i => some (.inr i)))
            (FOMFormula.iff
              (tupleBitL D
                (fun i => some (.inl (.inl (.inl (zMask i)))))
                (fun i => some (.inl (.inl (.inr i)))))
              (nonCopyFOM (σ := σ) none)))))))))

private theorem isFO_maskMatchNonCopyFOM (σ : SortedSignature S) (c d : ℕ) {α : Type}
    (u : α) (ρCode sLen zMask : Fin (addrTupleDim (max 1 σ.maxRank) c d) → α) :
    FOMFormula.IsFO (maskMatchNonCopyFOM σ c d u ρCode sLen zMask) :=
  FOMFormula.isFO_alls _ _ ⟨FOMFormula.isFO_tupleLt _ _,
    FOMFormula.isFO_exs _ _ (FOMFormula.isFO_exs _ _
      ⟨isFO_tupleMulConstL _ _ _ _,
        ⟨isFO_isPrefixAtFOM _ _ _ _ _,
          ⟨isFO_ecFollowTupleFOM _ _ _ _ _ _,
            ⟨⟨isFO_tupleBitL _ _ _, isFO_nonCopyFOM none⟩,
             ⟨isFO_nonCopyFOM none, isFO_tupleBitL _ _ _⟩⟩⟩⟩⟩)⟩

private theorem realize_maskMatchNonCopyFOM {σ : SortedSignature S} (C : SortedCircuit σ) {c d : ℕ}
    (hdepth : C.depth ≤ c * Nat.log 2 C.size + d) {α : Type}
    (u : α) (ρCode sLen zMask : Fin (addrTupleDim (max 1 σ.maxRank) c d) → α) (env : α → Fin C.size)
    {ρ : List (Fin (max 1 σ.maxRank))} {v : Fin C.size}
    (hfol : C.graph.follow (env u) ρ = some v)
    (hρ : addrCode (max 1 σ.maxRank) ρ = lexRank (fun i => env (ρCode i)))
    (hs : lexRank (fun i => env (sLen i)) = ρ.length) :
    (maskMatchNonCopyFOM σ c d u ρCode sLen zMask).Realize
      (inst := (C.graph.withMarked C.out).toECStructure) env ↔
      ∀ j : Fin ρ.length,
        (lexRank (fun i => env (zMask i))).testBit j.val = true ↔
          ∃ w, C.graph.follow (env u) (ρ.take j.val) = some w ∧ C.gateLabel w ≠ .copy := by
  let _ := (C.graph.withMarked C.out).toECStructure
  have hn := C.graph.size_pos
  let k := max 1 σ.maxRank
  let D := addrTupleDim k c d
  let M := ecStepBudget k c d
  have hD : 0 < D := addrTupleDim_pos k c d
  have hbk := bitWidth_pos k
  have hρ_le : ρ.length ≤ c * Nat.log 2 C.size + d :=
    (C.graph.length_le_dagDepth_of_follow C.acyclic hfol).trans
      (by rw [← SortedCircuit.depth_eq_dagDepth]; exact hdepth)
  unfold maskMatchNonCopyFOM
  simp only [FOMFormula.realize_alls, FOMFormula.realize_imp, FOMFormula.realize_tupleLt,
    FOMFormula.realize_exs, FOMFormula.realize_ex, FOMFormula.realize_and,
    realize_tupleMulConstL hn, FOMFormula.realize_iff, realize_tupleBitL hn,
    realize_nonCopyFOM C, Sum.elim_inl, Sum.elim_inr, Option.elim_none, Option.elim_some]
  constructor
  · intro hall j
    have hj_nD : j.val < C.size ^ D :=
      lt_trans (by have := j.isLt; omega : j.val < lexRank (fun i => env (sLen i))) (lexRank_lt _)
    obtain ⟨jt, hjt⟩ : ∃ jt : Fin D → Fin C.size, lexRank jt = j.val :=
      ⟨lexEquiv.symm ⟨j.val, hj_nD⟩, congrArg Fin.val (lexEquiv.apply_symm_apply _)⟩
    obtain ⟨jb, prefCode, w, hjb, hpref, hfolP, hiff⟩ := hall jt (by change lexRank jt < _; omega)
    have hjb_eq : lexRank jb = j.val * bitWidth k := by rw [hjb, hjt, mul_comm]
    let env4 := fun x => Option.elim x w (Sum.elim (Sum.elim (Sum.elim env jt) jb) prefCode)
    have hpref_eq := (realize_isPrefixAtFOM hn k D
      (fun i => some (.inl (.inl (.inl (ρCode i)))))
      (fun i => some (.inr i)) (fun i => some (.inl (.inr i))) env4
      (by simpa only [env4, Option.elim_some, Sum.elim_inl, Sum.elim_inr] using hρ)
      (by simpa only [env4, Option.elim_some, Sum.elim_inl, Sum.elim_inr] using hjb_eq)
      (le_of_lt j.isLt)).mp hpref
    simp only [env4, Option.elim_some, Sum.elim_inr] at hpref_eq
    obtain ⟨π, hπ_code, hπ_fol⟩ := realize_ecFollowTupleFOM_sound (C.graph.withMarked C.out)
      hD M (some (.inl (.inl (.inl u)))) none (fun i => some (.inr i)) env4 hfolP
    simp only [env4, Option.elim_none, Option.elim_some, Sum.elim_inl, Sum.elim_inr,
      withMarked_follow] at hπ_code hπ_fol
    have hπ_eq : π = ρ.take j.val := addrCode_injective k (hπ_code.trans hpref_eq)
    subst hπ_eq
    change (lexRank (fun i => env (zMask i))).testBit (lexRank jt) = true ↔
      C.gateLabel w ≠ .copy at hiff
    rw [hjt] at hiff
    refine hiff.trans ⟨fun hnc => ⟨w, hπ_fol, hnc⟩, fun ⟨w', hw', hnc⟩ => ?_⟩
    have : w = w' := Option.some.inj (hπ_fol.symm.trans hw')
    rwa [this]
  · intro hmatch jt hjt
    change lexRank jt < lexRank (fun i => env (sLen i)) at hjt
    have hj_lt : lexRank jt < ρ.length := by omega
    have hsp : ρ = ρ.take (lexRank jt) ++ ρ.drop (lexRank jt) :=
      (List.take_append_drop (lexRank jt) ρ).symm
    have hw_ex : ∃ w, C.graph.follow (env u) (ρ.take (lexRank jt)) = some w := by
      have h1 := hfol; rw [hsp, KOrderedGraph.follow_append] at h1
      cases hf : C.graph.follow (env u) (ρ.take (lexRank jt)) with
      | none => simp [hf] at h1
      | some w => exact ⟨w, rfl⟩
    obtain ⟨w, hw_fol⟩ := hw_ex
    have hn2 : 2 ≤ C.size := by
      by_contra h1; have heq1 : C.size = 1 := by omega
      have hlt : lexRank (fun i => env (sLen i)) < C.size ^ D := lexRank_lt _
      have hpow : C.size ^ D = 1 := by rw [heq1, one_pow]
      omega
    have hhρ_lt : ρ.length * bitWidth k < C.size ^ D :=
      lt_trans Nat.lt_two_pow_self
        (lt_of_le_of_lt (addrCode_bounds (List.length_pos_iff.mp (by omega))).1
          (addrCode_lt_pow_dim (k := k) hn2 hρ_le))
    have hjb_lt : lexRank jt * bitWidth k < C.size ^ D :=
      lt_trans (Nat.mul_lt_mul_of_pos_right hj_lt hbk) hhρ_lt
    have hpref_le : (ρ.take (lexRank jt)).length ≤ c * Nat.log 2 C.size + d := by
      rw [List.length_take]; omega
    have hpref_lt : addrCode k (ρ.take (lexRank jt)) < C.size ^ D :=
      addrCode_lt_pow_dim (k := k) hn2 hpref_le
    obtain ⟨jb, hjb_rk⟩ : ∃ jb : Fin D → Fin C.size, lexRank jb = lexRank jt * bitWidth k :=
      ⟨lexEquiv.symm ⟨lexRank jt * bitWidth k, hjb_lt⟩,
        congrArg Fin.val (lexEquiv.apply_symm_apply _)⟩
    obtain ⟨prefCode, hpref_rk⟩ : ∃ prefCode : Fin D → Fin C.size,
        lexRank prefCode = addrCode k (ρ.take (lexRank jt)) :=
      ⟨lexEquiv.symm ⟨addrCode k (ρ.take (lexRank jt)), hpref_lt⟩,
        congrArg Fin.val (lexEquiv.apply_symm_apply _)⟩
    let env4 := fun x => Option.elim x w (Sum.elim (Sum.elim (Sum.elim env jt) jb) prefCode)
    refine ⟨jb, prefCode, w, by rw [hjb_rk, mul_comm], ?_, ?_, ?_⟩
    · exact (realize_isPrefixAtFOM
        (L := ecLanguage (max 1 σ.maxRank) (Option (CircuitLabel σ))) hn k D
        (fun i => some (.inl (.inl (.inl (ρCode i)))))
        (fun i => some (.inr i)) (fun i => some (.inl (.inr i))) env4
        (by simpa only [env4, Option.elim_some, Sum.elim_inl, Sum.elim_inr] using hρ)
        (by simpa only [env4, Option.elim_some, Sum.elim_inl, Sum.elim_inr] using hjb_rk)
        (le_of_lt hj_lt)).mpr
        (by simpa only [env4, Option.elim_some, Sum.elim_inl, Sum.elim_inr] using hpref_rk)
    · exact realize_ecFollowTupleFOM_complete (C.graph.withMarked C.out) hD M
        (some (.inl (.inl (.inl u)))) none (fun i => some (.inr i)) env4
        (by simpa only [env4, Option.elim_some, Sum.elim_inl, Sum.elim_inr] using hpref_rk.symm)
        (ec_step_bound hn hpref_le)
        (by simpa only [env4, Option.elim_none, Option.elim_some, Sum.elim_inl, Sum.elim_inr,
          withMarked_follow] using hw_fol)
    · have hm := hmatch ⟨lexRank jt, hj_lt⟩
      change (lexRank (fun i => env (zMask i))).testBit (lexRank jt) = true ↔ C.gateLabel w ≠ .copy
      refine hm.trans ⟨fun ⟨w', hw', hnc⟩ => ?_, fun hnc => ⟨w, hw_fol, hnc⟩⟩
      have : w' = w := Option.some.inj (hw'.symm.trans hw_fol)
      rwa [← this]

/-- Pure `IsFO` formula asserting that `(y, hy)` is the bitmask-selected subsequence of `(x, s)`
under arbitrary bitmask `z` (using `K` popcount chunks). -/
private noncomputable def maskSubseqFOM {L : FirstOrder.Language} [L.IsRelational] {α : Type}
    (k D K : ℕ) (x s z y hy : Fin D → α) : FOMFormula L α :=
  FOMFormula.and
    (FOMFormula.exs D (FOMFormula.and
      (tuplePopCountPrefixFOM D K (fun i => .inl (z i)) (fun i => .inl (s i)) Sum.inr)
      (tupleMulConstL D (bitWidth k) Sum.inr (fun i => .inl (hy i)))))
    (FOMFormula.alls D (FOMFormula.imp
      (FOMFormula.and
        (FOMFormula.tupleLt Sum.inr (fun i => .inl (s i)))
        (tupleBitL D (fun i => .inl (z i)) Sum.inr))
      (FOMFormula.exs D (FOMFormula.exs D (FOMFormula.exs D
        -- `pos` (2), `jb` (1), `pb` (0)
        (FOMFormula.and
          (tuplePopCountPrefixFOM D K
            (fun i => .inl (.inl (.inl (.inl (z i)))))
            (fun i => .inl (.inl (.inl (.inr i))))
            (fun i => .inl (.inl (.inr i))))
          (FOMFormula.and
            (tupleMulConstL D (bitWidth k)
              (fun i => .inl (.inl (.inl (.inr i)))) (fun i => .inl (.inr i)))
            (FOMFormula.and
              (tupleMulConstL D (bitWidth k) (fun i => .inl (.inl (.inr i))) Sum.inr)
              (FOMFormula.iOr fun d : Fin k =>
                FOMFormula.and
                  (tupleHasDigitAtL k D d
                    (fun i => .inl (.inl (.inl (.inl (x i))))) (fun i => .inl (.inr i)))
                  (tupleHasDigitAtL k D d
                    (fun i => .inl (.inl (.inl (.inl (y i))))) Sum.inr))))))))))

private theorem isFO_maskSubseqFOM {L : FirstOrder.Language} [L.IsRelational] {α : Type}
    (k D K : ℕ) (x s z y hy : Fin D → α) :
    FOMFormula.IsFO (maskSubseqFOM (L := L) k D K x s z y hy) :=
  ⟨FOMFormula.isFO_exs D _ ⟨isFO_tuplePopCountPrefixFOM D K _ _ _, isFO_tupleMulConstL D _ _ _⟩,
    FOMFormula.isFO_alls D _ ⟨⟨FOMFormula.isFO_tupleLt _ _, isFO_tupleBitL D _ _⟩,
      FOMFormula.isFO_exs D _ (FOMFormula.isFO_exs D _ (FOMFormula.isFO_exs D _
        ⟨isFO_tuplePopCountPrefixFOM D K _ _ _,
          ⟨isFO_tupleMulConstL D _ _ _,
            ⟨isFO_tupleMulConstL D _ _ _,
              FOMFormula.isFO_iOr _ fun d =>
                ⟨isFO_tupleHasDigitAtL k D d _ _, isFO_tupleHasDigitAtL k D d _ _⟩⟩⟩⟩))⟩⟩

private theorem maskProj_spec {k : ℕ} (z : ℕ) (xs : List (Fin k)) :
    ((xs.zipIdx.filter fun p => z.testBit p.2).map Prod.fst).length =
      bitRangeCount z 0 xs.length ∧
    ∀ j : Fin xs.length, z.testBit j.val = true →
      ∃ hlt : bitRangeCount z 0 j.val <
          ((xs.zipIdx.filter fun p => z.testBit p.2).map Prod.fst).length,
        ((xs.zipIdx.filter fun p => z.testBit p.2).map Prod.fst)[bitRangeCount z 0 j.val]'hlt =
          xs[j.val] := by
  induction xs using List.reverseRecOn with
  | nil => exact ⟨by simp [bitRangeCount_self], fun j => j.elim0⟩
  | append_singleton pre a ih =>
      obtain ⟨hlen, hget⟩ := ih
      have hzip : ((pre ++ [a]).zipIdx.filter fun p => z.testBit p.2).map Prod.fst =
          ((pre.zipIdx.filter fun p => z.testBit p.2).map Prod.fst) ++
            if z.testBit pre.length then [a] else [] := by
        rw [List.zipIdx_append, List.filter_append, List.map_append]
        simp only [List.zipIdx_cons, List.zipIdx_nil, zero_add]
        cases hz : z.testBit pre.length <;> simp [hz]
      have hcnt : bitRangeCount z 0 (pre.length + 1) =
          bitRangeCount z 0 pre.length + if z.testBit pre.length then 1 else 0 := by
        rw [bitRangeCount_add (Nat.zero_le _) (Nat.le_succ _), bitRangeCount_succ]
      rw [hzip]
      refine ⟨(by
          rw [List.length_append, hlen, List.length_append, List.length_singleton, hcnt]
          cases z.testBit pre.length <;> simp), fun j hj => ?_⟩
      by_cases hjlt : j.val < pre.length
      · obtain ⟨hlt0, hget0⟩ := hget ⟨j.val, hjlt⟩ hj
        refine ⟨lt_of_lt_of_le hlt0 (by simp), ?_⟩
        rw [List.getElem_append_left hlt0, hget0, List.getElem_append_left hjlt]
      · have hjeq : j.val = pre.length := by have := j.isLt; simp at this; omega
        rw [hjeq] at hj
        simp only [hjeq, hj, ↓reduceIte]
        refine ⟨by rw [List.length_append, hlen]; simp, ?_⟩
        rw [List.getElem_append_right (by omega)]
        simp [hlen]

private theorem card_filter_testBit_eq_bitRangeCount (z b : ℕ) :
    ((Finset.Ico 0 b).filter (fun i => z.testBit i = true)).card = bitRangeCount z 0 b := by
  induction b with
  | zero => simp [bitRangeCount_self]
  | succ b ih =>
      rw [bitRangeCount_add (Nat.zero_le b) (Nat.le_succ b), bitRangeCount_succ, ← ih]
      have hunion : Finset.Ico 0 (b + 1) = Finset.Ico 0 b ∪ {b} := by
        ext i; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
      have hdisj : Disjoint (Finset.Ico 0 b) {b} := by simp
      rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter hdisj)]
      cases h : z.testBit b <;> simp [Finset.filter_singleton, h]

private theorem realize_maskSubseqFOM {L : FirstOrder.Language} [L.IsRelational] {n : ℕ}
    (hn : 0 < n) [L.Structure (Fin n)] {D : ℕ} (hD : 0 < D) (K k : ℕ) {α : Type}
    (x s z y hy : Fin D → α) (env : α → Fin n)
    {xs ys : List (Fin k)}
    (hx : addrCode k xs = lexRank (fun i => env (x i)))
    (hs : lexRank (fun i => env (s i)) = xs.length)
    (hs_bd : xs.length ≤ K * maskChunkWidth n)
    (hxs_bd : xs.length * bitWidth k < n ^ D)
    (hy_code : addrCode k ys = lexRank (fun i => env (y i)))
    (hhy : lexRank (fun i => env (hy i)) = ys.length * bitWidth k) :
    (maskSubseqFOM (L := L) k D K x s z y hy).Realize env ↔
      ys = (xs.zipIdx.filter fun p => (lexRank (fun i => env (z i))).testBit p.2).map Prod.fst := by
  have hbk := bitWidth_pos k
  set zv := lexRank (fun i => env (z i))
  obtain ⟨hlen_proj, hget_proj⟩ := maskProj_spec zv xs
  unfold maskSubseqFOM
  simp only [FOMFormula.realize_and, FOMFormula.realize_exs, realize_tupleMulConstL hn,
    FOMFormula.realize_alls, FOMFormula.realize_imp, FOMFormula.realize_tupleLt,
    realize_tupleBitL hn, FOMFormula.realize_iOr, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨⟨pcTot, hpcTot, hhy_eq⟩, hall⟩
    have hpc_val := (realize_tuplePopCountPrefixFOM hn hD K
      (fun i => .inl (z i)) (fun i => .inl (s i)) Sum.inr (Sum.elim env pcTot)
      (by simpa only [Sum.elim_inl, hs] using hs_bd)).mp hpcTot
    simp only [Sum.elim_inl, Sum.elim_inr, hs] at hpc_val
    have hys_len : ys.length = bitRangeCount zv 0 xs.length := by
      have : ys.length * bitWidth k = bitRangeCount zv 0 xs.length * bitWidth k := by
        rw [← hhy, hhy_eq, hpc_val, mul_comm]
      exact Nat.eq_of_mul_eq_mul_right hbk this
    refine List.ext_getElem (hys_len.trans hlen_proj.symm) fun idx hidx1 hidx2 => ?_
    have hidx_lt : idx < bitRangeCount zv 0 xs.length := by omega
    let S := (Finset.Ico 0 xs.length).filter (fun i => zv.testBit i = true)
    have hcardS : S.card = bitRangeCount zv 0 xs.length :=
      card_filter_testBit_eq_bitRangeCount zv xs.length
    let eS := S.orderEmbOfFin hcardS
    let jv := eS ⟨idx, hidx_lt⟩
    have hjv_mem : jv ∈ S := Finset.orderEmbOfFin_mem S hcardS ⟨idx, hidx_lt⟩
    have hjv_lt : jv < xs.length := (Finset.mem_Ico.mp (Finset.mem_filter.mp hjv_mem).1).2
    have hjv_bit : zv.testBit jv = true := (Finset.mem_filter.mp hjv_mem).2
    have hjv_cnt : bitRangeCount zv 0 jv = idx := by
      have hmem_range : ∀ {i : ℕ}, i ∈ S → ∃ r : Fin (bitRangeCount zv 0 xs.length), eS r = i := by
        intro i hi
        have hcoe : i ∈ (S : Set ℕ) := Finset.mem_coe.mpr hi
        rw [← Finset.range_orderEmbOfFin S hcardS] at hcoe
        exact Set.mem_range.mp hcoe
      rw [← card_filter_testBit_eq_bitRangeCount]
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
          rw [← Classical.choose_spec (hmem_range hi1_in),
            ← Classical.choose_spec (hmem_range hi2_in), Fin.ext heq])
        (fun r hr => by
          have hr' := Finset.mem_range.mp hr
          let i := eS ⟨r, lt_trans hr' hidx_lt⟩
          have hi_mem : i ∈ S := Finset.orderEmbOfFin_mem S hcardS ⟨r, lt_trans hr' hidx_lt⟩
          refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, eS.strictMono hr'⟩,
            (Finset.mem_filter.mp hi_mem).2⟩,
            congrArg Fin.val (eS.injective (Classical.choose_spec (hmem_range hi_mem)))⟩)).trans
        (Finset.card_range idx)
    have hjv_nD : jv < n ^ D := lt_trans (hs ▸ hjv_lt) (lexRank_lt _)
    obtain ⟨jt, hjt⟩ : ∃ jt : Fin D → Fin n, lexRank jt = jv :=
      ⟨lexEquiv.symm ⟨jv, hjv_nD⟩, congrArg Fin.val (lexEquiv.apply_symm_apply _)⟩
    obtain ⟨pos, jb, pb, hpos, hjb, hpb, d, hdx, hdy⟩ := hall jt
      ⟨by change lexRank jt < _; omega,
        by change zv.testBit (lexRank jt) = true; rw [hjt]; exact hjv_bit⟩
    let env4 := Sum.elim (Sum.elim (Sum.elim (Sum.elim env jt) pos) jb) pb
    have hpos_val := (realize_tuplePopCountPrefixFOM hn hD K
      (fun i => .inl (.inl (.inl (.inl (z i))))) (fun i => .inl (.inl (.inl (.inr i))))
      (fun i => .inl (.inl (.inr i))) env4
      (by simp only [env4, Sum.elim_inl, Sum.elim_inr, hjt]; omega)).mp hpos
    simp only [env4, Sum.elim_inl, Sum.elim_inr, hjt] at hpos_val
    change lexRank pos = bitRangeCount zv 0 jv at hpos_val
    rw [hjv_cnt] at hpos_val
    have hjb_eq : lexRank jb = jv * bitWidth k := by rw [hjb, hjt, mul_comm]
    have hpb_eq : lexRank pb = idx * bitWidth k := by rw [hpb, hpos_val, mul_comm]
    have hjb_bd : lexRank jb + bitWidth k ≤ n ^ D := by
      have : (jv + 1) * bitWidth k ≤ xs.length * bitWidth k := Nat.mul_le_mul_right _ hjv_lt
      rw [Nat.add_mul, one_mul] at this; omega
    have hpb_bd : lexRank pb + bitWidth k ≤ n ^ D := by
      have : (idx + 1) * bitWidth k ≤ ys.length * bitWidth k := Nat.mul_le_mul_right _ hidx1
      rw [Nat.add_mul, one_mul] at this; have := lexRank_lt (fun i => env (hy i)); omega
    have hdx_bits := (realize_tupleHasDigitAtL hn k D d
      (fun i => .inl (.inl (.inl (.inl (x i))))) (fun i => .inl (.inr i)) env4
      (by simpa only [env4, Sum.elim_inl, Sum.elim_inr] using hjb_bd)).mp hdx
    have hdy_bits := (realize_tupleHasDigitAtL hn k D d
      (fun i => .inl (.inl (.inl (.inl (y i))))) Sum.inr env4
      (by simpa only [env4, Sum.elim_inl, Sum.elim_inr] using hpb_bd)).mp hdy
    have hys_eq_xs : ys[idx]'hidx1 = xs[jv]'hjv_lt := by
      apply Fin.ext; refine Nat.eq_of_testBit_eq fun t => ?_
      by_cases ht : t < bitWidth k
      · have h1 := hdx_bits t ht
        have h2 := hdy_bits t ht
        simp only [env4, Sum.elim_inl, Sum.elim_inr, hjb_eq, hpb_eq, ← hx, ← hy_code] at h1 h2
        rw [addrCode_testBit_lt (k := k) (ρ := xs) ⟨jv, hjv_lt⟩ ht] at h1
        rw [addrCode_testBit_lt (k := k) (ρ := ys) ⟨idx, hidx1⟩ ht] at h2
        exact h2.trans h1.symm
      · have h1 : (ys[idx]'hidx1).val < 2 ^ t :=
          lt_of_lt_of_le (fin_lt_two_pow_bitWidth _) (Nat.pow_le_pow_right (by decide) (by omega))
        have h2 : (xs[jv]'hjv_lt).val < 2 ^ t :=
          lt_of_lt_of_le (fin_lt_two_pow_bitWidth _) (Nat.pow_le_pow_right (by decide) (by omega))
        rw [testBit_eq_false_of_lt h1, testBit_eq_false_of_lt h2]
    obtain ⟨_, hgp⟩ := hget_proj ⟨jv, hjv_lt⟩ hjv_bit
    simp only [hjv_cnt] at hgp
    exact hys_eq_xs.trans hgp.symm
  · intro hys_eq
    have hys_len : ys.length = bitRangeCount zv 0 xs.length := by rw [hys_eq, hlen_proj]
    have hpc_lt : bitRangeCount zv 0 xs.length < n ^ D := by
      have : bitRangeCount zv 0 xs.length ≤ xs.length := by
        simpa using bitRangeCount_le_sub zv 0 xs.length
      have := lexRank_lt (fun i => env (s i)); omega
    obtain ⟨pcTot, hpcTot⟩ : ∃ pcTot : Fin D → Fin n,
        lexRank pcTot = bitRangeCount zv 0 xs.length :=
      ⟨lexEquiv.symm ⟨bitRangeCount zv 0 xs.length, hpc_lt⟩,
        congrArg Fin.val (lexEquiv.apply_symm_apply _)⟩
    refine ⟨⟨pcTot,
      (realize_tuplePopCountPrefixFOM hn hD K
        (fun i => .inl (z i)) (fun i => .inl (s i)) Sum.inr (Sum.elim env pcTot)
        (by simpa only [Sum.elim_inl, hs] using hs_bd)).mpr
        (by simpa only [Sum.elim_inl, Sum.elim_inr, hs] using hpcTot),
      by change lexRank (fun i => env (hy i)) = bitWidth k * lexRank pcTot;
         rw [hhy, hys_len, hpcTot, mul_comm]⟩,
      fun jt ⟨hjt_lt, hjt_bit⟩ => ?_⟩
    change lexRank jt < lexRank (fun i => env (s i)) at hjt_lt
    change zv.testBit (lexRank jt) = true at hjt_bit
    have hj_lt : lexRank jt < xs.length := by omega
    obtain ⟨hlt_proj, hgp⟩ := hget_proj ⟨lexRank jt, hj_lt⟩ hjt_bit
    have hlt_ys : bitRangeCount zv 0 (lexRank jt) < ys.length := by rw [hys_eq]; exact hlt_proj
    have hpos_lt : bitRangeCount zv 0 (lexRank jt) < n ^ D := by
      have := bitRangeCount_le_sub zv 0 (lexRank jt)
      have := lexRank_lt (fun i => env (s i)); omega
    have hjb_lt : lexRank jt * bitWidth k < n ^ D :=
      lt_trans (Nat.mul_lt_mul_of_pos_right hj_lt hbk) hxs_bd
    have hpb_lt : bitRangeCount zv 0 (lexRank jt) * bitWidth k < n ^ D := by
      have : bitRangeCount zv 0 (lexRank jt) * bitWidth k < ys.length * bitWidth k :=
        Nat.mul_lt_mul_of_pos_right hlt_ys hbk
      have := lexRank_lt (fun i => env (hy i)); omega
    obtain ⟨pos, hpos⟩ : ∃ pos : Fin D → Fin n, lexRank pos = bitRangeCount zv 0 (lexRank jt) :=
      ⟨lexEquiv.symm ⟨bitRangeCount zv 0 (lexRank jt), hpos_lt⟩,
        congrArg Fin.val (lexEquiv.apply_symm_apply _)⟩
    obtain ⟨jb, hjb⟩ : ∃ jb : Fin D → Fin n, lexRank jb = lexRank jt * bitWidth k :=
      ⟨lexEquiv.symm ⟨lexRank jt * bitWidth k, hjb_lt⟩,
        congrArg Fin.val (lexEquiv.apply_symm_apply _)⟩
    obtain ⟨pb, hpb⟩ : ∃ pb : Fin D → Fin n,
        lexRank pb = bitRangeCount zv 0 (lexRank jt) * bitWidth k :=
      ⟨lexEquiv.symm ⟨bitRangeCount zv 0 (lexRank jt) * bitWidth k, hpb_lt⟩,
        congrArg Fin.val (lexEquiv.apply_symm_apply _)⟩
    let env4 := Sum.elim (Sum.elim (Sum.elim (Sum.elim env jt) pos) jb) pb
    have hjb_bd : lexRank jb + bitWidth k ≤ n ^ D := by
      have : (lexRank jt + 1) * bitWidth k ≤ xs.length * bitWidth k := Nat.mul_le_mul_right _ hj_lt
      rw [Nat.add_mul, one_mul] at this; omega
    have hpb_bd : lexRank pb + bitWidth k ≤ n ^ D := by
      have : (bitRangeCount zv 0 (lexRank jt) + 1) * bitWidth k ≤ ys.length * bitWidth k :=
        Nat.mul_le_mul_right _ hlt_ys
      rw [Nat.add_mul, one_mul] at this; have := lexRank_lt (fun i => env (hy i)); omega
    refine ⟨pos, jb, pb,
      (realize_tuplePopCountPrefixFOM hn hD K
        (fun i => .inl (.inl (.inl (.inl (z i))))) (fun i => .inl (.inl (.inl (.inr i))))
        (fun i => .inl (.inl (.inr i))) env4
        (by simp only [env4, Sum.elim_inl, Sum.elim_inr]; omega)).mpr
        (by simpa only [env4, Sum.elim_inl, Sum.elim_inr] using hpos),
      by rw [hjb, mul_comm], by rw [hpb, hpos, mul_comm], xs[lexRank jt]'hj_lt, ?_, ?_⟩
    · rw [realize_tupleHasDigitAtL hn k D _ (fun i => .inl (.inl (.inl (.inl (x i)))))
        (fun i => .inl (.inr i)) env4
        (by simpa only [env4, Sum.elim_inl, Sum.elim_inr] using hjb_bd)]
      intro t ht; simp only [env4, Sum.elim_inl, Sum.elim_inr, hjb, ← hx]
      exact addrCode_testBit_lt (k := k) (ρ := xs) ⟨lexRank jt, hj_lt⟩ ht
    · rw [realize_tupleHasDigitAtL hn k D _ (fun i => .inl (.inl (.inl (.inl (y i))))) Sum.inr env4
        (by simpa only [env4, Sum.elim_inl, Sum.elim_inr] using hpb_bd)]
      intro t ht; simp only [env4, Sum.elim_inl, Sum.elim_inr, hpb, ← hy_code]
      rw [addrCode_testBit_lt (k := k) (ρ := ys) ⟨bitRangeCount zv 0 (lexRank jt), hlt_ys⟩ ht]
      have : ys[bitRangeCount zv 0 (lexRank jt)]'hlt_ys = xs[lexRank jt]'hj_lt := by
        subst hys_eq; exact hgp
      rw [this]

/-! ### FOM interpretation for Lemma 3.8 (`lem:copy-gates`) -/

/-- Auxiliary 1-dimensional FOM interpretation selecting non-copy gates (for `rankFormula`). -/
private noncomputable def copyElimBaseInterp (σ : SortedSignature S) :
    FOMInterp (ecLanguage (max 1 σ.maxRank) (Option (CircuitLabel σ)))
      (ecLanguage (max 1 σ.maxRank) (Option (CircuitLabel σ))) 1 where
  domain := nonCopyFOM (σ := σ) 0
  rel {_} _ := FOMFormula.bot

private theorem copyElimInterp_unrank_aux {σ : SortedSignature S} (C : SortedCircuit σ)
    {L' : FirstOrder.Language}
    (I : FOMInterp (ecLanguage (max 1 σ.maxRank) (Option (CircuitLabel σ))) L' 1)
    (hdom : I.domain = nonCopyFOM (σ := σ) 0) :
    ∃ hc : I.card C.toECOrderedStruct = C.elimCopyGates.size,
      ∀ i : Fin (I.card C.toECOrderedStruct),
        I.unrank C.toECOrderedStruct i = fun _ => C.nonCopyEmb (Fin.cast hc i) := by
  cases I with
  | mk dom rel =>
      dsimp only at hdom
      subst hdom
      let _ := (C.graph.withMarked C.out).toECStructure
      refine FOMInterp.unrank_eq_of_strictMono (M := C.toECOrderedStruct)
        (fun u' _ => C.nonCopyEmb u') ?_ ?_ ?_
      · intro u'
        exact (realize_nonCopyFOM C (0 : Fin 1) (fun _ => C.nonCopyEmb u')).mpr
          (C.nonCopyEmb_ne_copy u')
      · intro x hx
        have hx' : C.gateLabel (x 0) ≠ .copy :=
          (realize_nonCopyFOM C (0 : Fin 1) (x : Fin 1 → Fin C.size)).mp hx
        refine ⟨C.nonCopyIdx (x 0) hx', funext fun j => ?_⟩
        exact (C.nonCopyEmb_nonCopyIdx hx').trans (congrArg x (Subsingleton.elim 0 j))
      · intro u' v' hlt
        have hlr : ∀ a : Fin C.size, lexRank (fun _ : Fin 1 => a) = a.val := fun a => by
          simp [lexRank_apply]
        change lexRank (fun _ : Fin 1 => C.nonCopyEmb u') <
          lexRank (fun _ : Fin 1 => C.nonCopyEmb v')
        rw [hlr, hlr]
        exact Fin.lt_def.mp (C.nonCopyEmb.strictMono hlt)

/-- FOM formula for the `ec` relation of `C.elimCopyGates` (Lemma 3.8). -/
private noncomputable def copyElimECFormula (σ : SortedSignature S) (c d : ℕ) :
    FOMFormula (ecLanguage (max 1 σ.maxRank) (Option (CircuitLabel σ))) (Fin 3 × Fin 1) :=
  let k := max 1 σ.maxRank
  let D := addrTupleDim k c d
  let M := ecStepBudget k c d
  let K := maskChunkBudget c d
  have h1D : 1 ≤ D := addrTupleDim_pos k c d
  -- Guess `r1 : Fin 1` (`rank_dom(x₁)`) and padded `rD : Fin D`
  FOMFormula.exs 1 (FOMFormula.exs D (FOMFormula.and
    ((copyElimBaseInterp σ).rankFormula.relabel
      (Sum.elim (fun j => .inl (.inl (1, j))) (fun j => .inl (.inr j))))
    (FOMFormula.and
      (tuplePadEqL 1 D h1D (fun j => .inl (.inr j)) Sum.inr)
      (FOMFormula.or
        (FOMFormula.and (tupleIsZeroL D Sum.inr)
          (FOMFormula.eq (.inl (.inl (0, 0))) (.inl (.inl (2, 0)))))
        (FOMFormula.and (FOMFormula.not (tupleIsZeroL D Sum.inr))
          (FOMFormula.exs D (FOMFormula.exs D (FOMFormula.exs D
            (FOMFormula.exs D (FOMFormula.exs D (FOMFormula.exs D
              -- Bindings outside-in:
              -- `rD` (6), `hρ'` (5), `s'` (4), `ρCode` (3), `hρ` (2), `sLen` (1), `zMask` (0)
              (let vRD := fun i => .inl (.inl (.inl (.inl (.inl (.inl (.inr i))))))
               let vHρ' := fun i => .inl (.inl (.inl (.inl (.inl (.inr i)))))
               let vS' := fun i => .inl (.inl (.inl (.inl (.inr i))))
               let vρCode := fun i => .inl (.inl (.inl (.inr i)))
               let vHρ := fun i => .inl (.inl (.inr i))
               let vSLen := fun i => .inl (.inr i)
               let vZ := fun i => Sum.inr i
               let vX0 := .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (0, 0))))))))
               let vX2 := .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (2, 0))))))))
               let lenCheck :=
                 FOMFormula.exs D (FOMFormula.exs 1 (FOMFormula.exs 1 (FOMFormula.exs D
                   -- `h1` (3), `zPow` (2), `rPow` (1), `rPowD` (0)
                   (FOMFormula.and
                     (tupleSuccL D (fun i => .inl (.inl (.inl (.inl (vHρ' i)))))
                       (fun i => .inl (.inl (.inl (.inr i)))))
                     (FOMFormula.and
                       ((copyElimBaseInterp σ).domain.relabel fun j => .inl (.inl (.inr j)))
                       (FOMFormula.and
                         ((copyElimBaseInterp σ).rankFormula.relabel
                           (Sum.elim (fun j => .inl (.inl (.inr j))) (fun j => .inl (.inr j))))
                         (FOMFormula.and
                           (tuplePadEqL 1 D h1D (fun j => .inl (.inr j)) Sum.inr)
                           (tupleIsPow2L D Sum.inr
                             (fun i => .inl (.inl (.inl (.inr i))))))))))))
               FOMFormula.and
                 (isValidTupleAddrWithHighL k D vRD vHρ')
                 (FOMFormula.and
                   (tupleMulConstL D (bitWidth k) vS' vHρ')
                   (FOMFormula.and lenCheck
                     (FOMFormula.and
                       (isValidTupleAddrWithHighL k D vρCode vHρ)
                       (FOMFormula.and
                         (tupleMulConstL D (bitWidth k) vSLen vHρ)
                         (FOMFormula.and
                           (ecFollowTupleFOM k D M vX0 vX2 vρCode)
                           (FOMFormula.and
                             (maskMatchNonCopyFOM σ c d vX0 vρCode vSLen vZ)
                             (maskSubseqFOM k D K vρCode vSLen vZ vRD
                               vHρ')))))))))))))))))))

/-- FOM interpretation mapping `C.toECOrderedStruct` to `C.elimCopyGates.toECOrderedStruct`
for every circuit `C` of depth `≤ c · log₂ |C| + d` (Lemma 3.8, `lem:copy-gates`). -/
noncomputable def copyElimInterp (σ : SortedSignature S) (c d : ℕ) :
    FOMInterp (ecLanguage (max 1 σ.maxRank) (Option (CircuitLabel σ)))
      (ecLanguage (max 1 σ.maxRank) (Option (CircuitLabel σ))) 1 where
  domain := nonCopyFOM (σ := σ) 0
  rel {r} R := match r, R with
    | _, .edge i =>
        FOMFormula.ex (FOMFormula.and
          (FOMFormula.inputRel (ECRel.edge i) ![some (0, 0), none])
          (resolveCopyFOM σ c d none (some (1, 0))))
    | _, .label none =>
        FOMFormula.ex (FOMFormula.and
          (FOMFormula.inputRel (ECRel.label none) ![none])
          (resolveCopyFOM σ c d none (some (0, 0))))
    | _, .label (some l) =>
        FOMFormula.inputRel (ECRel.label (some l)) ![(0, 0)]
    | _, .ec => copyElimECFormula σ c d

/-- **Lemma 3.8 (`lem:copy-gates`) — semantic soundness**: `copyElimInterp σ c d` maps
`C.toECOrderedStruct` to `C.elimCopyGates.toECOrderedStruct` for every circuit `C` of depth
`≤ c · log₂ |C| + d`. -/
theorem copyElimInterp_map {σ : SortedSignature S} (C : SortedCircuit σ) {c d : ℕ}
    (hdepth : C.depth ≤ c * Nat.log 2 C.size + d) :
    ∃ hpos : 0 < (copyElimInterp σ c d).card C.toECOrderedStruct,
      (copyElimInterp σ c d).mapOfPos C.toECOrderedStruct hpos =
        C.elimCopyGates.toECOrderedStruct := by
  classical
  let _ := (C.graph.withMarked C.out).toECStructure
  have hn := C.graph.size_pos
  obtain ⟨hc, hu⟩ := copyElimInterp_unrank_aux C (copyElimInterp σ c d) rfl
  obtain ⟨hcB, huB⟩ := copyElimInterp_unrank_aux C (copyElimBaseInterp σ) rfl
  have hbase_card : (copyElimInterp σ c d).card C.toECOrderedStruct =
      (copyElimBaseInterp σ).card C.toECOrderedStruct := hc.trans hcB.symm
  have hbase_unr : ∀ i, (copyElimInterp σ c d).unrank C.toECOrderedStruct i =
      (copyElimBaseInterp σ).unrank C.toECOrderedStruct (Fin.cast hbase_card i) := fun i => by
    rw [hu i, huB (Fin.cast hbase_card i)]; rfl
  have hpos : 0 < (copyElimInterp σ c d).card C.toECOrderedStruct := by
    rw [hc]; exact C.nonCopyCard_pos
  refine ⟨hpos, OrderedStruct.ext hc fun {r} R x => ?_⟩
  let x' : Fin r → Fin C.elimCopyGates.size := fun p => Fin.cast hc (x p)
  let env : Fin r × Fin 1 → Fin C.size :=
    fun p => (copyElimInterp σ c d).unrank C.toECOrderedStruct (x p.1) p.2
  have hunr : ∀ p : Fin r, env (p, 0) = C.nonCopyEmb (x' p) :=
    fun p => congrFun (hu (x p)) 0
  cases R with
  | edge i =>
      have hrel_eq : (copyElimInterp σ c d).rel (ECRel.edge i) =
          FOMFormula.ex (FOMFormula.and
            (FOMFormula.inputRel (L := ecLanguage (max 1 σ.maxRank) (Option (CircuitLabel σ)))
              (ECRel.edge i) ![some (0, 0), none])
            (resolveCopyFOM σ c d none (some (1, 0)))) := rfl
      change ((copyElimInterp σ c d).rel (ECRel.edge i)).Realize env ↔
        C.elimCopyGates.graph.succ (x' 0) i = some (x' 1)
      rw [hrel_eq, FOMFormula.realize_ex]
      refine Iff.trans ?_ (C.elimCopyGraph_succ_iff (x' 0) (x' 1) i).symm
      simp only [FOMFormula.realize_and, realize_resolveCopyFOM C hdepth,
        Option.elim_none, Option.elim_some]
      refine exists_congr fun w => and_congr ?_ ?_
      · refine (FOMFormula.realize_inputRel
          (L := ecLanguage (max 1 σ.maxRank) (Option (CircuitLabel σ)))
          (ECRel.edge i) _ _).trans ?_
        change C.graph.succ (env (0, 0)) i = some w ↔ _
        rw [hunr 0]
      · rw [hunr 1]
  | label a =>
      cases a with
      | none =>
          have hrel_eq : (copyElimInterp σ c d).rel (ECRel.label none) =
              FOMFormula.ex (FOMFormula.and
                (FOMFormula.inputRel (L := ecLanguage (max 1 σ.maxRank) (Option (CircuitLabel σ)))
                  (ECRel.label none) ![none])
                (resolveCopyFOM σ c d none (some (0, 0)))) := rfl
          change ((copyElimInterp σ c d).rel (ECRel.label none)).Realize env ↔
            x' 0 = C.elimCopyGates.out
          rw [hrel_eq, FOMFormula.realize_ex]
          simp only [FOMFormula.realize_and, realize_resolveCopyFOM C hdepth,
            Option.elim_none, Option.elim_some]
          constructor
          · rintro ⟨u, hu_out, hres⟩
            have hu_eq : u = C.out :=
              (FOMFormula.realize_inputRel
                (L := ecLanguage (max 1 σ.maxRank) (Option (CircuitLabel σ)))
                (ECRel.label none) _ _).mp hu_out
            subst hu_eq
            rw [hunr 0] at hres
            apply C.nonCopyEmb.injective
            rw [← hres]; exact (C.nonCopyEmb_nonCopyIdx _).symm
          · intro h0
            refine ⟨C.out, (FOMFormula.realize_inputRel
              (L := ecLanguage (max 1 σ.maxRank) (Option (CircuitLabel σ)))
              (ECRel.label none) _ _).mpr rfl, ?_⟩
            rw [hunr 0, h0]
            exact (C.nonCopyEmb_nonCopyIdx _).symm
      | some l =>
          have hrel_eq : (copyElimInterp σ c d).rel (ECRel.label (some l)) =
              FOMFormula.inputRel (L := ecLanguage (max 1 σ.maxRank) (Option (CircuitLabel σ)))
                (ECRel.label (some l)) ![(0, 0)] := rfl
          change ((copyElimInterp σ c d).rel (ECRel.label (some l))).Realize env ↔
            C.elimCopyGates.graph.label (x' 0) l
          rw [hrel_eq]
          refine (FOMFormula.realize_inputRel
            (L := ecLanguage (max 1 σ.maxRank) (Option (CircuitLabel σ)))
            (ECRel.label (some l)) _ _).trans ?_
          change C.graph.label (env (0, 0)) l ↔ C.elimCopyGraph.label (x' 0) l
          rw [hunr 0]
          exact (C.elimCopyGraph_label (x' 0) l).symm
  | ec =>
      change (copyElimECFormula σ c d).Realize env ↔
        ∃ ρ' : List (Fin (max 1 σ.maxRank)),
          ρ'.length ≤ ecMaxLen (max 1 σ.maxRank) C.elimCopyGates.size ∧
          addrCode (max 1 σ.maxRank) ρ' = (x' 1).val ∧
          (C.elimCopyGates.graph.withMarked C.elimCopyGates.out).follow (x' 0) ρ' = some (x' 2)
      simp_rw [withMarked_follow]
      let k := max 1 σ.maxRank
      let D := addrTupleDim k c d
      let M := ecStepBudget k c d
      let K := maskChunkBudget c d
      have hD : 0 < D := addrTupleDim_pos k c d
      have h1D : 1 ≤ D := hD
      have hbk := bitWidth_pos k
      have hN_le : C.elimCopyGates.size ≤ C.size ^ 1 := by
        simpa only [pow_one] using C.elimCopyGates_size_le
      let env0 : Fin 3 × Fin 1 → Fin C.size := env
      let xC : Fin 3 → Fin ((copyElimInterp σ c d).card C.toECOrderedStruct) := x
      have hrank_iff : ∀ r1 : Fin 1 → Fin C.size,
          (copyElimBaseInterp σ).rankFormula.Realize
            (Sum.elim (fun j => env0 (1, j)) r1) ↔ (x' 1).val = lexRank r1 := fun r1 => by
        have h1 : (fun j => env0 (1, j)) =
            (copyElimBaseInterp σ).unrank C.toECOrderedStruct (Fin.cast hbase_card (xC 1)) :=
          funext fun j => congrFun (hbase_unr (xC 1)) j
        rw [h1]
        exact (copyElimBaseInterp σ).realize_rankFormula C.toECOrderedStruct
          (Fin.cast hbase_card (xC 1)) r1
      unfold copyElimECFormula
      simp only [FOMFormula.realize_exs, FOMFormula.realize_and, FOMFormula.realize_relabel,
        realize_tuplePadEqL hn, FOMFormula.realize_or, realize_tupleIsZeroL hn,
        FOMFormula.realize_eq, FOMFormula.realize_not, Sum.elim_inl, Sum.elim_inr]
      constructor
      · rintro ⟨r1, rD, hr1, hrD, hcases⟩
        have hcomp_rk : (Sum.elim (Sum.elim env0 r1) rD ∘
            Sum.elim (fun j => Sum.inl (Sum.inl (1, j))) (fun j => Sum.inl (Sum.inr j))) =
            Sum.elim (fun j => env0 (1, j)) r1 := by funext s; cases s <;> rfl
        rw [hcomp_rk] at hr1
        have hx1_eq : (x' 1).val = lexRank r1 := (hrank_iff r1).mp hr1
        have hrD_rk : lexRank rD = (x' 1).val := by
          have : rD = padTupleLeft hn 1 D h1D r1 := hrD
          rw [this, lexRank_padTupleLeft, hx1_eq]
        rcases hcases with ⟨hrD0, heq02⟩ | ⟨hrDne, hρ', s', ρCode, hρ, sLen, zMask,
            hvalρ', hmulρ', hbdN, hvalρ, hmulρ, hfolρ, hmatchZ, hsubseq⟩
        · have hx02 : x' 0 = x' 2 := C.nonCopyEmb.injective (by
            have h0 := hunr 0; have h2 := hunr 2
            change env0 (0, 0) = env0 (2, 0) at heq02; rw [← h0, ← h2]; exact heq02)
          exact ⟨[], Nat.zero_le _, hrD0.symm.trans hrD_rk, by rw [hx02]; rfl⟩
        · let env8 := Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim
            (Sum.elim (Sum.elim env0 r1) rD) hρ') s') ρCode) hρ) sLen) zMask
          obtain ⟨ρ', hρ'_code, hhρ'⟩ := (realize_isValidTupleAddrWithHighL hn k D
            (fun i => .inl (.inl (.inl (.inl (.inl (.inl (.inr i)))))))
            (fun i => .inl (.inl (.inl (.inl (.inl (.inr i)))))) env8).mp hvalρ'
          simp only [env8, Sum.elim_inl, Sum.elim_inr] at hρ'_code hhρ'
          have hρ'_ne : ρ' ≠ [] := fun h0 => by
            rw [h0, addrCode_nil] at hρ'_code
            change 0 = lexRank rD at hρ'_code; change lexRank rD ≠ 0 at hrDne
            exact hrDne hρ'_code.symm
          have hρ'_pos : 1 ≤ ρ'.length := List.length_pos_iff.mpr hρ'_ne
          have hρ'_le_ec : ρ'.length ≤ ecMaxLen k C.elimCopyGates.size := by
            simp only [realize_tupleSuccL, realize_tupleIsPow2L hn,
              Sum.elim_inl, Sum.elim_inr] at hbdN
            obtain ⟨h1, zPow, rPow, rPowD, hh1, hzDom, hzRk, hrPowD, hpow2⟩ := hbdN
            change lexRank h1 = lexRank hρ' + 1 at hh1
            have hzDom' : (let _ := C.toECOrderedStruct.input;
                (copyElimBaseInterp σ).domain.Realize zPow) := hzDom
            obtain ⟨iPow, hiPow⟩ := FOMInterp.exists_unrank_eq (I := copyElimBaseInterp σ)
              (M := C.toECOrderedStruct) hzDom'
            have hzRk' : iPow.val = lexRank rPow := by
              have hzRk0 : (let _ := C.toECOrderedStruct.input;
                  (copyElimBaseInterp σ).rankFormula.Realize
                    (Sum.elim ((copyElimBaseInterp σ).unrank C.toECOrderedStruct iPow) rPow)) := by
                rw [hiPow]
                have hcomp : (Sum.elim (Sum.elim (Sum.elim (Sum.elim env8 h1) zPow) rPow) rPowD ∘
                    Sum.elim (fun j => Sum.inl (Sum.inl (Sum.inr j)))
                      (fun j => Sum.inl (Sum.inr j))) = Sum.elim zPow rPow := by
                  funext s; cases s <;> rfl
                rwa [hcomp] at hzRk
              exact ((copyElimBaseInterp σ).realize_rankFormula C.toECOrderedStruct iPow rPow).mp
                hzRk0
            have hrPowD_rk : lexRank rPowD = lexRank rPow := by
              have : rPowD = padTupleLeft hn 1 D h1D rPow := hrPowD
              rw [this, lexRank_padTupleLeft]
            change lexRank rPowD = 2 ^ lexRank h1 at hpow2
            rw [hh1, hhρ'] at hpow2
            have hi_lt : iPow.val < C.elimCopyGates.size := hcB ▸ iPow.isLt
            exact (le_ecMaxLen_iff_two_pow_lt hρ'_pos).mpr (by omega)
          obtain ⟨ρ, hρ_code, hhρ⟩ := (realize_isValidTupleAddrWithHighL hn k D
            (fun i => .inl (.inl (.inl (.inr i))))
            (fun i => .inl (.inl (.inr i))) env8).mp hvalρ
          simp only [env8, Sum.elim_inl, Sum.elim_inr] at hρ_code hhρ
          rw [realize_tupleMulConstL hn] at hmulρ
          simp only [Sum.elim_inl, Sum.elim_inr] at hmulρ
          change lexRank hρ = bitWidth k * lexRank sLen at hmulρ
          have hs_eq : lexRank sLen = ρ.length :=
            Nat.eq_of_mul_eq_mul_right hbk (by rw [← hhρ, hmulρ, mul_comm])
          obtain ⟨ρ2, hρ2_code, hρ2_fol⟩ := realize_ecFollowTupleFOM_sound
            (C.graph.withMarked C.out) hD M
            (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (0, 0)))))))))
            (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (2, 0)))))))))
            (fun i => .inl (.inl (.inl (.inr i)))) env8 hfolρ
          simp only [env8, Sum.elim_inl, Sum.elim_inr, env0, hunr 0, hunr 2,
            withMarked_follow] at hρ2_code hρ2_fol
          have hρ2_eq : ρ2 = ρ := addrCode_injective k (hρ2_code.trans hρ_code.symm)
          rw [hρ2_eq] at hρ2_fol
          have hρ_le : ρ.length ≤ c * Nat.log 2 C.size + d :=
            (C.graph.length_le_dagDepth_of_follow C.acyclic hρ2_fol).trans
              (by rw [← SortedCircuit.depth_eq_dagDepth]; exact hdepth)
          have hmatch := (realize_maskMatchNonCopyFOM C hdepth
            (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (0, 0)))))))))
            (fun i => .inl (.inl (.inl (.inr i)))) (fun i => .inl (.inr i)) Sum.inr env8
            (by simpa only [env8, Sum.elim_inl, Sum.elim_inr, env0, hunr 0] using hρ2_fol)
            (by simpa only [env8, Sum.elim_inl, Sum.elim_inr] using hρ_code)
            (by simpa only [env8, Sum.elim_inl, Sum.elim_inr] using hs_eq)).mp hmatchZ
          simp only [env8, Sum.elim_inl, Sum.elim_inr, env0, hunr 0] at hmatch
          have hproj := (realize_maskSubseqFOM hn hD K k
            (fun i => .inl (.inl (.inl (.inr i)))) (fun i => .inl (.inr i)) Sum.inr
            (fun i => .inl (.inl (.inl (.inl (.inl (.inl (.inr i)))))))
            (fun i => .inl (.inl (.inl (.inl (.inl (.inr i)))))) env8
            (by simpa only [env8, Sum.elim_inl, Sum.elim_inr] using hρ_code)
            (by simpa only [env8, Sum.elim_inl, Sum.elim_inr] using hs_eq)
            (mask_chunk_bound hn hρ_le) (by rw [← hhρ]; exact lexRank_lt hρ)
            (by simpa only [env8, Sum.elim_inl, Sum.elim_inr] using hρ'_code)
            (by simpa only [env8, Sum.elim_inl, Sum.elim_inr] using hhρ')).mp hsubseq
          simp only [env8, Sum.elim_inr] at hproj
          have hcon : C.contractPath (C.nonCopyEmb (x' 0)) ρ = ρ' :=
            (C.contractPath_eq_maskProj hρ2_fol (lexRank zMask) hmatch).trans hproj.symm
          exact ⟨ρ', hρ'_le_ec, hρ'_code.trans hrD_rk,
            (C.elimCopyGates_follow_iff (x' 0) (x' 2) ρ').mpr ⟨ρ, hρ2_fol, hcon⟩⟩
      · rintro ⟨ρ', hρ'_le_ec, hρ'_code, hfol'⟩
        have hx1_lt : (x' 1).val < C.size ^ 1 := lt_of_lt_of_le (x' 1).isLt hN_le
        obtain ⟨r1, hr1_rk⟩ : ∃ r1 : Fin 1 → Fin C.size, lexRank r1 = (x' 1).val :=
          ⟨lexEquiv.symm ⟨(x' 1).val, hx1_lt⟩, congrArg Fin.val (lexEquiv.apply_symm_apply _)⟩
        let rD : Fin D → Fin C.size := padTupleLeft hn 1 D h1D r1
        have hrD_rk : lexRank rD = (x' 1).val := by rw [lexRank_padTupleLeft, hr1_rk]
        refine ⟨r1, rD, ?_, rfl, ?_⟩
        · have hcomp_rk : (Sum.elim (Sum.elim env0 r1) rD ∘
              Sum.elim (fun j => Sum.inl (Sum.inl (1, j))) (fun j => Sum.inl (Sum.inr j))) =
              Sum.elim (fun j => env0 (1, j)) r1 := by funext s; cases s <;> rfl
          rw [hcomp_rk]; exact (hrank_iff r1).mpr hr1_rk.symm
        · by_cases hρ'0 : ρ' = []
          · left
            subst hρ'0
            simp only [KOrderedGraph.follow_nil, Option.some.injEq] at hfol'
            refine ⟨by rw [hrD_rk, ← hρ'_code, addrCode_nil], ?_⟩
            change env0 (0, 0) = env0 (2, 0)
            simp only [env0, hunr 0, hunr 2, hfol']
          · right
            have hρ'_pos : 1 ≤ ρ'.length := List.length_pos_iff.mpr hρ'0
            have hrD_pos : 0 < lexRank rD := by
              rw [hrD_rk, ← hρ'_code]; exact addrCode_pos_of_ne_nil hρ'0
            have hpow_lt_N : 2 ^ (ρ'.length * bitWidth k + 1) < C.elimCopyGates.size :=
              (le_ecMaxLen_iff_two_pow_lt hρ'_pos).mp hρ'_le_ec
            have hn2 : 2 ≤ C.size := by
              have h1 := C.elimCopyGates_size_le
              have : 4 ≤ 2 ^ (ρ'.length * bitWidth k + 1) :=
                calc 4 = 2 ^ 2 := by decide
                  _ ≤ 2 ^ (ρ'.length * bitWidth k + 1) :=
                      Nat.pow_le_pow_right (by decide)
                        (by have := Nat.mul_pos hρ'_pos hbk; omega)
              omega
            obtain ⟨ρ, hρ_fol, hρ_con⟩ := (C.elimCopyGates_follow_iff (x' 0) (x' 2) ρ').mp hfol'
            have hρ_le : ρ.length ≤ c * Nat.log 2 C.size + d :=
              (C.graph.length_le_dagDepth_of_follow C.acyclic hρ_fol).trans
                (by rw [← SortedCircuit.depth_eq_dagDepth]; exact hdepth)
            have hρ_ne : ρ ≠ [] := fun h0 => by
              rw [h0, SortedCircuit.contractPath_nil] at hρ_con; exact hρ'0 hρ_con.symm
            have hρ_code_lt : addrCode k ρ < C.size ^ D := addrCode_lt_pow_dim (k := k) hn2 hρ_le
            have hhρ_lt : ρ.length * bitWidth k < C.size ^ D :=
              lt_trans Nat.lt_two_pow_self (lt_of_le_of_lt (addrCode_bounds hρ_ne).1 hρ_code_lt)
            have hs_lt : ρ.length < C.size ^ D :=
              lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hbk) hhρ_lt
            have hD_ge_1 : C.size ^ 1 ≤ C.size ^ D := Nat.pow_le_pow_right hn h1D
            have hhρ'1_lt : ρ'.length * bitWidth k + 1 < C.size ^ D :=
              lt_of_lt_of_le (lt_trans Nat.lt_two_pow_self hpow_lt_N) (hN_le.trans hD_ge_1)
            have hs'_lt : ρ'.length < C.size ^ D :=
              lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hbk) (by omega)
            -- Build bitmask `zNat` marking non-copy positions along `ρ`
            let isNC : Fin ρ.length → Bool := fun j =>
              decide (∃ w, C.graph.follow (C.nonCopyEmb (x' 0)) (ρ.take j.val) = some w ∧
                C.gateLabel w ≠ .copy)
            let zNat : ℕ := ∑ j : Fin ρ.length, if isNC j then 2 ^ j.val else 0
            have hz_lt_pow : zNat < 2 ^ ρ.length := by
              have hsum : ∀ (r : ℕ) (f : Fin r → Bool),
                  (∑ i : Fin r, if f i then 2 ^ i.val else 0) < 2 ^ r := by
                intro r f; induction r with
                | zero => simp
                | succ r ih =>
                    rw [Fin.sum_univ_castSucc, Fin.val_last, pow_succ, mul_two]
                    have := ih (fun i => f i.castSucc)
                    simp only [Fin.val_castSucc]; split_ifs <;> omega
              exact hsum ρ.length isNC
            have hz_lt_nD : zNat < C.size ^ D := by
              have h1 : 2 ^ ρ.length ≤ 2 ^ (ρ.length * bitWidth k) :=
                Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ hbk)
              exact lt_trans (lt_of_lt_of_le hz_lt_pow h1)
                (lt_of_le_of_lt (addrCode_bounds hρ_ne).1 hρ_code_lt)
            have hz_testBit : ∀ j : Fin ρ.length,
                zNat.testBit j.val = true ↔
                  ∃ w, C.graph.follow (C.nonCopyEmb (x' 0)) (ρ.take j.val) = some w ∧
                    C.gateLabel w ≠ .copy := by
              intro j
              have h1 := testBit_sum_digits (b := 1) (s := ρ.length)
                (fun r : Fin ρ.length => if isNC r then 1 else 0)
                (fun r => by split_ifs <;> omega) j 0 (by decide)
              have hsum_eq : (∑ r : Fin ρ.length,
                  (if isNC r then 1 else 0) * 2 ^ (r.val * 1)) = zNat :=
                Finset.sum_congr rfl fun r _ => by split_ifs <;> simp
              rw [hsum_eq, mul_one, add_zero] at h1
              rw [h1]; simp only [isNC]
              by_cases hP : ∃ w, C.graph.follow (C.nonCopyEmb (x' 0)) (ρ.take j.val) = some w ∧
                  C.gateLabel w ≠ .copy <;> simp [hP]
            obtain ⟨hρ', hhρ'_rk⟩ : ∃ hρ' : Fin D → Fin C.size,
                lexRank hρ' = ρ'.length * bitWidth k :=
              ⟨lexEquiv.symm ⟨ρ'.length * bitWidth k, by omega⟩,
                congrArg Fin.val (lexEquiv.apply_symm_apply _)⟩
            obtain ⟨s', hs'_rk⟩ : ∃ s' : Fin D → Fin C.size, lexRank s' = ρ'.length :=
              ⟨lexEquiv.symm ⟨ρ'.length, hs'_lt⟩, congrArg Fin.val (lexEquiv.apply_symm_apply _)⟩
            obtain ⟨ρCode, hρCode_rk⟩ : ∃ ρCode : Fin D → Fin C.size,
                lexRank ρCode = addrCode k ρ :=
              ⟨lexEquiv.symm ⟨addrCode k ρ, hρ_code_lt⟩,
                congrArg Fin.val (lexEquiv.apply_symm_apply _)⟩
            obtain ⟨hρ, hhρ_rk⟩ : ∃ hρ : Fin D → Fin C.size,
                lexRank hρ = ρ.length * bitWidth k :=
              ⟨lexEquiv.symm ⟨ρ.length * bitWidth k, hhρ_lt⟩,
                congrArg Fin.val (lexEquiv.apply_symm_apply _)⟩
            obtain ⟨sLen, hsLen_rk⟩ : ∃ sLen : Fin D → Fin C.size, lexRank sLen = ρ.length :=
              ⟨lexEquiv.symm ⟨ρ.length, hs_lt⟩, congrArg Fin.val (lexEquiv.apply_symm_apply _)⟩
            obtain ⟨zMask, hzMask_rk⟩ : ∃ zMask : Fin D → Fin C.size, lexRank zMask = zNat :=
              ⟨lexEquiv.symm ⟨zNat, hz_lt_nD⟩, congrArg Fin.val (lexEquiv.apply_symm_apply _)⟩
            let env8 := Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim
              (Sum.elim (Sum.elim env0 r1) rD) hρ') s') ρCode) hρ) sLen) zMask
            refine ⟨by change lexRank rD ≠ 0; omega,
              hρ', s', ρCode, hρ, sLen, zMask, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · exact (realize_isValidTupleAddrWithHighL
                (L := ecLanguage (max 1 σ.maxRank) (Option (CircuitLabel σ))) hn k D
                (fun i => .inl (.inl (.inl (.inl (.inl (.inl (.inr i)))))))
                (fun i => .inl (.inl (.inl (.inl (.inl (.inr i)))))) env8).mpr
                ⟨ρ', by simpa only [env8, Sum.elim_inl, Sum.elim_inr, hrD_rk] using hρ'_code,
                  by simpa only [env8, Sum.elim_inl, Sum.elim_inr] using hhρ'_rk⟩
            · rw [realize_tupleMulConstL hn]; simp only [Sum.elim_inl, Sum.elim_inr]
              change lexRank hρ' = bitWidth k * lexRank s'
              rw [hhρ'_rk, hs'_rk, mul_comm]
            · simp only [realize_tupleSuccL, realize_tupleIsPow2L hn, Sum.elim_inl, Sum.elim_inr]
              obtain ⟨h1, hh1_rk⟩ : ∃ h1 : Fin D → Fin C.size,
                  lexRank h1 = ρ'.length * bitWidth k + 1 :=
                ⟨lexEquiv.symm ⟨ρ'.length * bitWidth k + 1, hhρ'1_lt⟩,
                  congrArg Fin.val (lexEquiv.apply_symm_apply _)⟩
              let iPow : Fin ((copyElimBaseInterp σ).card C.toECOrderedStruct) :=
                ⟨2 ^ (ρ'.length * bitWidth k + 1), hcB.symm ▸ hpow_lt_N⟩
              let zPow : Fin 1 → Fin C.size :=
                (copyElimBaseInterp σ).unrank C.toECOrderedStruct iPow
              obtain ⟨rPow, hrPow_rk⟩ : ∃ rPow : Fin 1 → Fin C.size,
                  lexRank rPow = 2 ^ (ρ'.length * bitWidth k + 1) :=
                ⟨lexEquiv.symm ⟨2 ^ (ρ'.length * bitWidth k + 1), lt_of_lt_of_le hpow_lt_N hN_le⟩,
                  congrArg Fin.val (lexEquiv.apply_symm_apply _)⟩
              let rPowD := padTupleLeft hn 1 D h1D rPow
              refine ⟨h1, zPow, rPow, rPowD, by change lexRank h1 = lexRank hρ' + 1; omega,
                ?_, ?_, rfl, ?_⟩
              · exact FOMInterp.realize_domain_unrank (I := copyElimBaseInterp σ)
                  (M := C.toECOrderedStruct) iPow
              · have h1' : (copyElimBaseInterp σ).rankFormula.Realize (Sum.elim zPow rPow) :=
                  ((copyElimBaseInterp σ).realize_rankFormula C.toECOrderedStruct iPow rPow).mpr
                    hrPow_rk.symm
                have hcomp : (Sum.elim (Sum.elim (Sum.elim (Sum.elim env8 h1) zPow) rPow) rPowD ∘
                    Sum.elim (fun j => Sum.inl (Sum.inl (Sum.inr j)))
                      (fun j => Sum.inl (Sum.inr j))) = Sum.elim zPow rPow := by
                  funext s; cases s <;> rfl
                rw [hcomp]; exact h1'
              · change lexRank rPowD = 2 ^ lexRank h1
                rw [lexRank_padTupleLeft, hrPow_rk, hh1_rk]
            · exact (realize_isValidTupleAddrWithHighL
                (L := ecLanguage (max 1 σ.maxRank) (Option (CircuitLabel σ))) hn k D
                (fun i => .inl (.inl (.inl (.inr i))))
                (fun i => .inl (.inl (.inr i))) env8).mpr
                ⟨ρ, by simpa only [env8, Sum.elim_inl, Sum.elim_inr] using hρCode_rk.symm,
                  by simpa only [env8, Sum.elim_inl, Sum.elim_inr] using hhρ_rk⟩
            · rw [realize_tupleMulConstL hn]; simp only [Sum.elim_inl, Sum.elim_inr]
              change lexRank hρ = bitWidth k * lexRank sLen
              rw [hhρ_rk, hsLen_rk, mul_comm]
            · exact realize_ecFollowTupleFOM_complete (C.graph.withMarked C.out) hD M
                (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (0, 0)))))))))
                (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (2, 0)))))))))
                (fun i => .inl (.inl (.inl (.inr i)))) env8
                (by simpa only [env8, Sum.elim_inl, Sum.elim_inr] using hρCode_rk.symm)
                (ec_step_bound hn hρ_le)
                (by simpa only [env8, Sum.elim_inl, Sum.elim_inr, env0, hunr 0, hunr 2,
                  withMarked_follow] using hρ_fol)
            · exact (realize_maskMatchNonCopyFOM C hdepth
                (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (0, 0)))))))))
                (fun i => .inl (.inl (.inl (.inr i)))) (fun i => .inl (.inr i)) Sum.inr env8
                (by simpa only [env8, Sum.elim_inl, Sum.elim_inr, env0, hunr 0] using hρ_fol)
                (by simpa only [env8, Sum.elim_inl, Sum.elim_inr] using hρCode_rk.symm)
                (by simpa only [env8, Sum.elim_inl, Sum.elim_inr] using hsLen_rk)).mpr
                (by simpa only [env8, Sum.elim_inl, Sum.elim_inr, env0, hunr 0, hzMask_rk]
                  using hz_testBit)
            · refine (realize_maskSubseqFOM
                (L := ecLanguage (max 1 σ.maxRank) (Option (CircuitLabel σ))) hn hD K k
                (fun i => .inl (.inl (.inl (.inr i)))) (fun i => .inl (.inr i)) Sum.inr
                (fun i => .inl (.inl (.inl (.inl (.inl (.inl (.inr i)))))))
                (fun i => .inl (.inl (.inl (.inl (.inl (.inr i)))))) env8
                (by simpa only [env8, Sum.elim_inl, Sum.elim_inr] using hρCode_rk.symm)
                (by simpa only [env8, Sum.elim_inl, Sum.elim_inr] using hsLen_rk)
                (mask_chunk_bound hn hρ_le) hhρ_lt
                (by simpa only [env8, Sum.elim_inl, Sum.elim_inr, hrD_rk] using hρ'_code)
                (by simpa only [env8, Sum.elim_inl, Sum.elim_inr] using hhρ'_rk)).mpr ?_
              simp only [env8, Sum.elim_inr, hzMask_rk]
              exact hρ_con.symm.trans (C.contractPath_eq_maskProj hρ_fol zNat hz_testBit)

/-- **Lemma 3.8 (`lem:copy-gates`)**: For any constants `c, d : ℕ`, eliminating all copy gates
from a circuit `C` of size `n` and depth `≤ c · log₂ n + d` (producing the equivalent copy-free
circuit `C.elimCopyGates` of size `≤ n` and depth `≤ C.depth`, both in EC-representation) is
FOM-computable. -/
theorem copyGates_elim_fomComputable (σ : SortedSignature S) (c d : ℕ) :
    FOMComputableOn
      (fun M : OrderedStruct (ecLanguage (max 1 σ.maxRank) (Option (CircuitLabel σ))) =>
        ∃ (C : SortedCircuit σ), C.depth ≤ c * Nat.log 2 C.size + d ∧ M = C.toECOrderedStruct)
      (fun _M hM => (Classical.choose hM).elimCopyGates.toECOrderedStruct) := by
  refine FOMComputableOn.of_interp (copyElimInterp σ c d)
    (fun M hM => by
      obtain ⟨hdepth, hMeq⟩ := Classical.choose_spec hM
      rw [hMeq]; exact (copyElimInterp_map _ hdepth).1)
    (fun M hM => by
      obtain ⟨hdepth, hMeq⟩ := Classical.choose_spec hM
      obtain ⟨hpos', hmap'⟩ := copyElimInterp_map (Classical.choose hM) hdepth
      have hcast : ∀ {M₁ M₂ :
            OrderedStruct (ecLanguage (max 1 σ.maxRank) (Option (CircuitLabel σ)))}
          (h : M₁ = M₂) (h1 : 0 < (copyElimInterp σ c d).card M₁)
          (h2 : 0 < (copyElimInterp σ c d).card M₂),
          (copyElimInterp σ c d).mapOfPos M₁ h1 = (copyElimInterp σ c d).mapOfPos M₂ h2 := by
        rintro _ _ rfl _ _; rfl
      exact (hcast hMeq _ hpos').trans hmap')

end CopyElimFO

end Papers.arxiv_1704_08705
