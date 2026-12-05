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
public import Papers.toc_v013a004.ZeroInsertion
public import Papers.toc_v013a004.DepthThreeAndAjtai
import Papers.toc_v013a004.PippengerFischer
import Papers.toc_v013a004.SubstringAndEncodings
import CslibFrontier.Foundations.Data.BitString.BitVec
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Subpolynomial-Time Non-Hardness of MCSP (Section 3.1)

This module proves **Claim 3.3** and **Theorem 1.3** of Murray and Williams (2017):

1. **Projected `RATM` decision-tree-to-CNF** (`ratmCNFProj`): any predicate on the configuration
   of a `k`-tape `RATM` after `t` steps on an oracle that is a fixed projection of `x : BitString n`
   is computed by a depth-2 CNF (`AltFormula n 2`) of size at most `2 ^ t + 1`.
2. **All-zeros `RATM` output complexity bound** (`stringCC_outputWord_prefix_le`): combining the
   Pippenger–Fischer simulation (`pippenger_fischer_ratm_zero_oracle`) with Lemma 2.3
   (`lemma_2_3_substring_complexity`), any prefix of the output word of an `RATM` on `0^N` has De
   Morgan circuit complexity `O_M(T (log T + log N) + w)`.
3. **Claim 3.3** (`claim_3_3_naturalize_parity_reduction`): any `TIME(t(n))` reduction from
   `PARITY` to `MCSPUnary` naturalizes on length `n` (whenever `2 * T(2n) ≤ n`) via a sorted zero-
   insertion set `S_n` of size `≤ 2 * T(2n)` using Proposition 3.1 (`zeroInsertMachine`), fixing the
   output length to `L_n` and bounding the size parameter `k_n = unaryThreshold L_n` by
   `Õ(t(2n))`.
4. **Theorem 1.3** (`theorem_1_3_no_subpoly_parity_reduction`,
   `theorem_1_3_no_subpoly_parity_reduction_binary`): for every `δ < 1 / 2`, there is no
   `TIME(n ^ δ)` deterministic reduction from `PARITY` to `MCSPUnary` or `MCSPBinary`, and hence
   neither encoding is `AC0[2]`-hard under `TIME(n ^ δ)` reductions.

## Main results

* `Papers.«toc-v013a004».eval_ratmCNFProj`, `Papers.«toc-v013a004».size_ratmCNFProj_le`:
  depth-2 CNF representation of projected `RATM` runs.
* `Papers.«toc-v013a004».stringCC_outputWord_prefix_le`: `Õ(T)` De Morgan circuit complexity bound
  on prefixes of an `RATM`'s output word on `0^N`.
* `Papers.«toc-v013a004».eventually_polylog_rpow_le`: reusable asymptotic bound
  `A * ((K * n) ^ δ + 1) * (clog (n + 2) + 1) ^ d + B ≤ ε * n ^ α` for `δ < α`.
* `Papers.«toc-v013a004».claim_3_3_naturalize_parity_reduction`: **Claim 3.3**.
* `Papers.«toc-v013a004».theorem_1_3_no_subpoly_parity_reduction`: **Theorem 1.3** (`MCSPUnary`).
* `Papers.«toc-v013a004».theorem_1_3_no_subpoly_parity_reduction_binary`: **Theorem 1.3**
  (`MCSPBinary`).
* `Papers.«toc-v013a004».theorem_1_3_not_ac0mod2_hard_unary`,
  `Papers.«toc-v013a004».theorem_1_3_not_ac0mod2_hard_binary`: `AC0[2]` non-hardness corollaries.
-/

public section

namespace Papers.toc_v013a004

attribute [local instance] TimeReduction.finState TimeReduction.decState

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Filter Finset

/-! ### Part 1: Projected `RATM` decision-tree-to-CNF -/

/-- Oracle induced by a fixed projection `proj : ℕ → Option (Fin n ⊕ Bool)` applied to `x`. -/
@[expose] def projOracle {n : ℕ} (proj : ℕ → Option (Fin n ⊕ Bool)) (x : BitString n) :
    ℕ → Option Bool :=
  fun a => (proj a).map (Sum.elim x id)

theorem projOracle_eq {n : ℕ} (proj : ℕ → Option (Fin n ⊕ Bool)) (x : BitString n) (a : ℕ) :
    projOracle proj x a = (proj a).map (Sum.elim x id) := rfl

/-- Depth-2 CNF (`AltFormula n 2`, root `.and`) computing `p (M.runFrom (projOracle proj x) t cfg)`
with at most `2 ^ t` clauses. -/
@[expose] def ratmCNFProj {k n : ℕ} {State : Type} (M : RATM k State)
    (proj : ℕ → Option (Fin n ⊕ Bool)) (p : RATM.Cfg k State → Bool) :
    ℕ → RATM.Cfg k State → AltFormula n 2
  | 0, cfg => if p cfg then [] else [[]]
  | t + 1, cfg =>
    match M.halt cfg.state with
    | some _ => ratmCNFProj M proj p t cfg
    | none =>
      if M.wantsQuery cfg.state then
        match proj (addrVal cfg.addr) with
        | some (.inl idx) =>
          prependLit (idx, true) (ratmCNFProj M proj p t (ratmStepAns M cfg (some false))) ++
          prependLit (idx, false) (ratmCNFProj M proj p t (ratmStepAns M cfg (some true)))
        | some (.inr b) => ratmCNFProj M proj p t (ratmStepAns M cfg (some b))
        | none => ratmCNFProj M proj p t (ratmStepAns M cfg none)
      else
        ratmCNFProj M proj p t (ratmStepAns M cfg none)

private theorem size_altFormula_two_eq {n : ℕ} (f : AltFormula n 2) :
    AltFormula.size f = 1 + f.length := by
  have hsum : ∀ cs : List (AltFormula n 1), (cs.map AltFormula.size).sum = cs.length := by
    intro cs
    induction cs with
    | nil => simp
    | cons c tl ih =>
      have hc : AltFormula.size c = 1 := by
        have h0 : ∀ ls : List (AltFormula n 0), (ls.map AltFormula.size).sum = 0 := by
          intro ls; induction ls with
          | nil => rfl
          | cons _ _ _ => simp [AltFormula.size]
        change 1 + (c.map AltFormula.size).sum = 1
        rw [h0]
      simp [hc, ih, Nat.add_comm]
  change 1 + (f.map AltFormula.size).sum = 1 + f.length
  rw [hsum]

private theorem eval_prependLit_proj {n : ℕ} (lit : Logic.PL.Literal (Fin n))
    (f : AltFormula n 2) (x : BitString n) :
    AltFormula.eval .and (prependLit lit f) x =
      (Logic.PL.Literal.eval x lit || AltFormula.eval .and f x) := by
  induction f with
  | nil => simp [prependLit_eq_map, AltFormula.eval]
  | cons c cs ih =>
    simp only [prependLit_eq_map, List.map_cons, AltFormula.eval, List.all_cons, List.any_cons]
    cases hlit : Logic.PL.Literal.eval x lit
    · simp only [Bool.false_or]
      simpa [prependLit_eq_map, AltFormula.eval, hlit] using congrArg (c.any _ && ·) ih
    · simp only [Bool.true_or, Bool.true_and]
      have := ih; simp only [hlit, Bool.true_or] at this; exact this

/-- `ratmCNFProj` has at most `2 ^ t` clauses. -/
theorem length_ratmCNFProj_le {k n : ℕ} {State : Type} (M : RATM k State)
    (proj : ℕ → Option (Fin n ⊕ Bool)) (p : RATM.Cfg k State → Bool) (t : ℕ)
    (cfg : RATM.Cfg k State) :
    (ratmCNFProj M proj p t cfg).length ≤ 2 ^ t := by
  induction t generalizing cfg with
  | zero =>
    simp only [ratmCNFProj, pow_zero]
    split_ifs <;> simp
  | succ m ih =>
    simp only [ratmCNFProj]
    cases M.halt cfg.state with
    | some _ => exact (ih cfg).trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m))
    | none =>
      split_ifs with hq
      · cases proj (addrVal cfg.addr) with
        | none => exact (ih _).trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m))
        | some s =>
          cases s with
          | inl idx =>
            rw [List.length_append, prependLit_eq_map, prependLit_eq_map, List.length_map,
              List.length_map,
              pow_succ']
            have h1 := ih (ratmStepAns M cfg (some false))
            have h2 := ih (ratmStepAns M cfg (some true))
            omega
          | inr b => exact (ih _).trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m))
      · exact (ih _).trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m))

/-- `ratmCNFProj` has gate size at most `2 ^ t + 1`. -/
theorem size_ratmCNFProj_le {k n : ℕ} {State : Type} (M : RATM k State)
    (proj : ℕ → Option (Fin n ⊕ Bool)) (p : RATM.Cfg k State → Bool) (t : ℕ)
    (cfg : RATM.Cfg k State) :
    AltFormula.size (ratmCNFProj M proj p t cfg) ≤ 2 ^ t + 1 := by
  rw [size_altFormula_two_eq]
  have := length_ratmCNFProj_le M proj p t cfg
  omega

/-- Correctness of `ratmCNFProj`: evaluating with root `.and` equals `p` after `t` steps on
`projOracle proj x`. -/
theorem eval_ratmCNFProj {k n : ℕ} {State : Type} (M : RATM k State)
    (proj : ℕ → Option (Fin n ⊕ Bool)) (p : RATM.Cfg k State → Bool) (t : ℕ)
    (cfg : RATM.Cfg k State) (x : BitString n) :
    AltFormula.eval .and (ratmCNFProj M proj p t cfg) x =
      p (M.runFrom (projOracle proj x) t cfg) := by
  induction t generalizing cfg with
  | zero =>
    simp only [ratmCNFProj, RATM.runFrom_zero]
    cases p cfg <;> simp [AltFormula.eval]
  | succ m ih =>
    simp only [ratmCNFProj, RATM.runFrom_succ]
    have hstep_eq : M.step (projOracle proj x) cfg =
        ratmStepAns M cfg
          (if M.wantsQuery cfg.state then projOracle proj x (addrVal cfg.addr) else none) := rfl
    rw [hstep_eq]
    cases hh : M.halt cfg.state with
    | some r =>
      have hst : ratmStepAns M cfg
          (if M.wantsQuery cfg.state then projOracle proj x (addrVal cfg.addr) else none) =
          cfg := by rw [← hstep_eq]; exact M.step_of_halt (projOracle proj x) hh
      rw [hst]
      exact ih cfg
    | none =>
      by_cases hq : M.wantsQuery cfg.state
      · simp only [hq, ↓reduceIte]
        cases hp : proj (addrVal cfg.addr) with
        | none =>
          have ho : projOracle proj x (addrVal cfg.addr) = none := by simp [projOracle, hp]
          rw [ho]; exact ih _
        | some s =>
          cases s with
          | inl idx =>
            have ho : projOracle proj x (addrVal cfg.addr) = some (x idx) := by
              simp [projOracle, hp]
            rw [ho]
            have happ : ∀ (f₁ f₂ : AltFormula n 2),
                AltFormula.eval .and (f₁ ++ f₂) x =
                  (AltFormula.eval .and f₁ x && AltFormula.eval .and f₂ x) := fun f₁ f₂ => by
              simp [AltFormula.eval, List.all_append]
            rw [happ, eval_prependLit_proj, eval_prependLit_proj, ih, ih]
            cases hx : x idx <;> simp [Logic.PL.Literal.eval, hx]
          | inr b =>
            have ho : projOracle proj x (addrVal cfg.addr) = some b := by simp [projOracle, hp]
            rw [ho]; exact ih _
      · simp only [hq, Bool.false_eq_true, ↓reduceIte]
        exact ih _

/-- Fixed projection corresponding to `insertZerosFinset (List.ofFn x) S totLen`. -/
@[expose] def zeroInsertProj (S : Finset ℕ) (n totLen : ℕ) : ℕ → Option (Fin n ⊕ Bool) :=
  fun a =>
    if a < totLen then
      if a ∈ S then some (.inr false)
      else if h : nonZeroRank S a < n then some (.inl ⟨nonZeroRank S a, h⟩)
      else some (.inr false)
    else none

/-- `projOracle (zeroInsertProj S n totLen) x` agrees identically with the oracle of
`insertZerosFinset (List.ofFn x) S totLen`. -/
theorem projOracle_zeroInsertProj (S : Finset ℕ) (n totLen : ℕ) (x : BitString n) :
    projOracle (zeroInsertProj S n totLen) x =
      listOracle (insertZerosFinset (List.ofFn x) S totLen) := by
  funext a
  simp only [projOracle, zeroInsertProj, listOracle_eq_getElem?, getElem?_insertZerosFinset]
  split_ifs with hlt ha hr
  · rfl
  · simp only [Option.map_some, Sum.elim_inl, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      hr, ↓reduceDIte, Option.getD_some]
  · simp only [Option.map_some, Sum.elim_inr, id_eq, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      hr, ↓reduceDIte, Option.getD_none]
  · rfl

/-! ### Part 2: Basic `PARITY` facts, `RATM` output complexity, and asymptotics -/

/-- Every positive length `n ≥ 1` has a string in `PARITY` (namely `true :: 0^(n-1)`). -/
theorem exists_mem_PARITY {n : ℕ} (hn : 1 ≤ n) : ∃ x : List Bool, x.length = n ∧ x ∈ PARITY := by
  refine ⟨true :: List.replicate (n - 1) false, by simp; omega, ?_⟩
  rw [mem_PARITY_iff_foldl_bne]
  have hfold : ∀ m : ℕ, (List.replicate m false).foldl bne true = true := by
    intro m; induction m with
    | zero => rfl
    | succ r ih => simp [List.replicate_succ, ih]
  simp [hfold]

/-- Equivalence between `BitString.equivFin w` and LSB-first `fixedBits w`. -/
theorem ofFn_equivFin_symm_eq_fixedBits (w : ℕ) (i : Fin (2 ^ w)) :
    List.ofFn ((BitString.equivFin w).symm i) = fixedBits w i.val := by
  apply List.ext_getElem
  · simp
  · intro j hj1 hj2
    have hjw : j < w := by simpa using hj1
    simp only [List.getElem_ofFn, fixedBits_eq_ofFn]
    have h1 := BitString.getLsbD_equivBitVec ((BitString.equivFin w).symm i) ⟨j, hjw⟩
    rw [← h1, BitVec.getLsbD, BitString.toNat_equivBitVec_eq_equivFin, Equiv.apply_symm_apply]

/-- **All-zeros `RATM` output prefix complexity bound**: combining Pippenger–Fischer
(`pippenger_fischer_ratm_zero_oracle`) with Lemma 2.3 (`lemma_2_3_substring_complexity`), any
prefix of length `ℓ ≤ 2 ^ w` of `M.outputWord (listOracle (0^N)) prefixBits w T L` has De Morgan
circuit complexity `≤ C_M * (T * (Nat.clog 2 (T + 2) + Nat.clog 2 (N + 2) + 1) + 1) + 19 * w + 5`.
-/
theorem stringCC_outputWord_prefix_le {k : ℕ} {State : Type} [Finite State] (M : RATM k State) :
    ∃ C_M : ℕ, ∀ (N T w L m : ℕ) (prefixBits : List Bool),
      L ≤ 2 ^ w → m ≤ L →
      stringCC ((M.outputWord (listOracle (List.replicate N false)) prefixBits w T L).take m) ≤
        C_M * (T * (Nat.clog 2 (T + 2) + Nat.clog 2 (N + 2) + 1) + 1) + 19 * w + 5 := by
  obtain ⟨C_M, hPF⟩ := pippenger_fischer_ratm_zero_oracle M
  refine ⟨C_M, fun N T w L m prefixBits hLw hmL => ?_⟩
  let outPred : State → Bool := fun st =>
    match M.halt st with
    | some (.bit b) => b
    | _ => false
  let fullFn : BooleanFunction w := fun y =>
    outPred (M.run (listOracle (List.replicate N false)) (prefixBits ++ List.ofFn y) T).state
  let fullWord : List Bool :=
    List.ofFn fun i : Fin (2 ^ w) => fullFn ((BitString.equivFin w).symm i)
  have hfullLen : fullWord.length = 2 ^ w := by simp [fullWord]
  have hclogFull : Nat.clog 2 fullWord.length = w := by
    rw [hfullLen, Nat.clog_pow _ _ (by norm_num)]
  have hpad : stringCC fullWord ≤
      C_M * (T * (Nat.clog 2 (T + 2) + Nat.clog 2 (N + 2) + 1) + 1) := by
    have hcomp := hPF N T w prefixBits outPred
    obtain ⟨C, hC_comp, hC_sz⟩ := complexity_le_iff.1 hcomp
    simp only [stringCC_eq_complexity]
    refine complexity_le_iff.2 ⟨hclogFull.symm ▸ C, ?_, ?_⟩
    · refine Circuit.computes_single_iff.2 fun x => ?_
      have hcast : ∀ {a b : ℕ} (h : a = b) (D : Circuit Boolean.signature a 1) (z : BitString b),
          (h ▸ D).eval interpretation z 0 = D.eval interpretation (h.symm ▸ z) 0 := by
        intro a b h; subst h; intro _ _; rfl
      rw [hcast hclogFull.symm C x, Circuit.computes_single_iff.1 hC_comp]
      simp only [padFunction_eval]
      have hval : ∀ {a b : ℕ} (h : a = b) (z : BitString a),
          (BitString.equivFin b (h ▸ z)).val = (BitString.equivFin a z).val := by
        intro a b h; subst h; intro _; rfl
      set idx : Fin (2 ^ w) := BitString.equivFin w (hclogFull ▸ x)
      have hidx_eq : (BitString.equivFin (Nat.clog 2 fullWord.length) x).val = idx.val :=
        (hval hclogFull x).symm
      rw [hidx_eq, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [hfullLen]; exact idx.isLt), Option.getD_some]
      simp only [fullWord, List.getElem_ofFn]
      have hsym : (BitString.equivFin w).symm idx = hclogFull ▸ x := Equiv.symm_apply_apply _ _
      rw [hsym]
    · have hsz : ∀ {a b : ℕ} (h : a = b) (D : Circuit Boolean.signature a 1),
          (h ▸ D).size = D.size := by intro a b h; subst h; intro _; rfl
      rw [hsz hclogFull.symm C]
      exact hC_sz
  have htake_eq :
      (M.outputWord (listOracle (List.replicate N false)) prefixBits w T L).take m =
        (fullWord.drop 0).take m := by
    apply List.ext_getElem
    · simp [fullWord, hmL, hmL.trans hLw]
    · intro i hi1 hi2
      have him : i < m := by
        simp only [List.length_take, RATM.length_outputWord, Nat.min_eq_left hmL] at hi1
        exact hi1
      have hiL : i < L := lt_of_lt_of_le him hmL
      have hiW : i < 2 ^ w := lt_of_lt_of_le hiL hLw
      simp only [List.getElem_take, List.drop_zero, RATM.outputWord_eq_ofFn, fullWord,
        List.getElem_ofFn,
        fullFn, outPred]
      rw [ofFn_equivFin_symm_eq_fixedBits w ⟨i, hiW⟩]
      rfl
  rw [htake_eq]
  have hsub := lemma_2_3_substring_complexity fullWord 0 m (by rw [zero_add, hfullLen]; omega)
  rw [hclogFull] at hsub
  omega

/-- Subadditivity of `Nat.clog 2` under multiplication. -/
theorem clog_two_mul_le (a b : ℕ) : Nat.clog 2 (a * b) ≤ Nat.clog 2 a + Nat.clog 2 b := by
  refine (Nat.clog_le_iff_le_pow (by norm_num)).2 ?_
  rw [pow_add]
  exact Nat.mul_le_mul (Nat.le_pow_clog (by norm_num) a) (Nat.le_pow_clog (by norm_num) b)

/-- Pure-`Nat` power-of-two upper bound on the depth-3 formula size from
`exists_depth_three_stringCC_le`. -/
theorem depth_three_size_le_two_pow (ℓ k T n : ℕ) :
    1 + (5 * (ℓ + k + 1) ^ 2) ^ (k + 1) * (1 + 2 ^ ℓ * max (2 ^ T + 1) 2) + n ≤
      2 ^ (3 * (k + 1) * (Nat.clog 2 (ℓ + k + 2) + 2) + ℓ + T + Nat.clog 2 (n + 2) + 3) := by
  have hc1 : ℓ + k + 1 ≤ 2 ^ Nat.clog 2 (ℓ + k + 2) :=
    le_trans (by omega) (Nat.le_pow_clog (by norm_num) (ℓ + k + 2))
  have hbase : 5 * (ℓ + k + 1) ^ 2 ≤ 2 ^ (3 * (Nat.clog 2 (ℓ + k + 2) + 2)) := by
    calc 5 * (ℓ + k + 1) ^ 2
        ≤ 8 * (2 ^ Nat.clog 2 (ℓ + k + 2)) ^ 2 := by
          exact Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left hc1 2)
      _ = 2 ^ (2 * Nat.clog 2 (ℓ + k + 2) + 3) := by
          rw [← pow_mul, show 8 = 2 ^ 3 by decide, ← pow_add]; ring_nf
      _ ≤ 2 ^ (3 * (Nat.clog 2 (ℓ + k + 2) + 2)) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpow1 : (5 * (ℓ + k + 1) ^ 2) ^ (k + 1) ≤
      2 ^ (3 * (k + 1) * (Nat.clog 2 (ℓ + k + 2) + 2)) := by
    calc (5 * (ℓ + k + 1) ^ 2) ^ (k + 1)
        ≤ (2 ^ (3 * (Nat.clog 2 (ℓ + k + 2) + 2))) ^ (k + 1) := Nat.pow_le_pow_left hbase (k + 1)
      _ = 2 ^ (3 * (k + 1) * (Nat.clog 2 (ℓ + k + 2) + 2)) := by rw [← pow_mul]; ring_nf
  have hmax : max (2 ^ T + 1) 2 ≤ 2 ^ (T + 1) := by
    rw [pow_succ']
    have h1 : 1 ≤ 2 ^ T := Nat.one_le_two_pow
    omega
  have hinner : 1 + 2 ^ ℓ * max (2 ^ T + 1) 2 ≤ 2 ^ (ℓ + T + 2) := by
    have h1 : 2 ^ ℓ * max (2 ^ T + 1) 2 ≤ 2 ^ (ℓ + T + 1) := by
      calc 2 ^ ℓ * max (2 ^ T + 1) 2 ≤ 2 ^ ℓ * 2 ^ (T + 1) := Nat.mul_le_mul_left _ hmax
        _ = 2 ^ (ℓ + T + 1) := by rw [← pow_add]; ring_nf
    have hpos : 1 ≤ 2 ^ (ℓ + T + 1) := Nat.one_le_two_pow
    rw [show ℓ + T + 2 = (ℓ + T + 1) + 1 by omega, pow_succ']
    omega
  set E₁ := 3 * (k + 1) * (Nat.clog 2 (ℓ + k + 2) + 2) + ℓ + T + 2
  have hprod : (5 * (ℓ + k + 1) ^ 2) ^ (k + 1) * (1 + 2 ^ ℓ * max (2 ^ T + 1) 2) ≤ 2 ^ E₁ := by
    calc (5 * (ℓ + k + 1) ^ 2) ^ (k + 1) * (1 + 2 ^ ℓ * max (2 ^ T + 1) 2)
        ≤ 2 ^ (3 * (k + 1) * (Nat.clog 2 (ℓ + k + 2) + 2)) * 2 ^ (ℓ + T + 2) :=
          Nat.mul_le_mul hpow1 hinner
      _ = 2 ^ E₁ := by rw [← pow_add]; simp only [E₁]; ring_nf
  have hn_le : 1 + n ≤ 2 ^ Nat.clog 2 (n + 2) :=
    le_trans (by omega) (Nat.le_pow_clog (by norm_num) (n + 2))
  have hle1 : 2 ^ E₁ ≤ 2 ^ (E₁ + Nat.clog 2 (n + 2)) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)
  have hle2 : 2 ^ Nat.clog 2 (n + 2) ≤ 2 ^ (E₁ + Nat.clog 2 (n + 2)) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _)
  have hsum : 1 + (5 * (ℓ + k + 1) ^ 2) ^ (k + 1) * (1 + 2 ^ ℓ * max (2 ^ T + 1) 2) + n ≤
      2 ^ (E₁ + Nat.clog 2 (n + 2) + 1) := by
    have hrearr :
        1 + (5 * (ℓ + k + 1) ^ 2) ^ (k + 1) * (1 + 2 ^ ℓ * max (2 ^ T + 1) 2) + n =
          (5 * (ℓ + k + 1) ^ 2) ^ (k + 1) * (1 + 2 ^ ℓ * max (2 ^ T + 1) 2) + (1 + n) := by ring
    rw [hrearr]
    rw [show 2 ^ (E₁ + Nat.clog 2 (n + 2) + 1) =
        2 ^ (E₁ + Nat.clog 2 (n + 2)) + 2 ^ (E₁ + Nat.clog 2 (n + 2)) by rw [pow_succ', two_mul]]
    exact Nat.add_le_add (hprod.trans hle1) (hn_le.trans hle2)
  have hexp : E₁ + Nat.clog 2 (n + 2) + 1 =
      3 * (k + 1) * (Nat.clog 2 (ℓ + k + 2) + 2) + ℓ + T + Nat.clog 2 (n + 2) + 3 := by
    dsimp only [E₁]; ring
  rwa [hexp] at hsum

/-- Elementary bound `Nat.clog 2 (n + 2) ≤ 2 * Real.log (n + 2) + 2`. -/
theorem clog_two_le_two_mul_log (n : ℕ) :
    (Nat.clog 2 (n + 2) : ℝ) ≤ 2 * Real.log ((n + 2 : ℕ) : ℝ) + 2 := by
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have hexp : Real.exp (1 / 2 : ℝ) < 2 := by
      have h1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
        rw [sq, ← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have := Real.log_lt_log (Real.exp_pos _) hexp
    rwa [Real.log_exp] at this
  rcases hc : Nat.clog 2 (n + 2) with _ | m
  · have hpos : (0 : ℝ) ≤ Real.log ((n + 2 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ n + 2 by omega))
    simp only [Nat.cast_zero]; linarith
  · have hlt : 2 ^ m < n + 2 := by
      by_contra hge; push Not at hge
      have hle : Nat.clog 2 (n + 2) ≤ m := (Nat.clog_le_iff_le_pow (by norm_num)).2 hge
      omega
    have hlt_r : ((2 : ℝ) ^ m) < ((n + 2 : ℕ) : ℝ) := by exact_mod_cast hlt
    have hlog := Real.log_lt_log (by positivity) hlt_r
    rw [Real.log_pow] at hlog
    have hm_le : (m : ℝ) * (1 / 2 : ℝ) ≤ (m : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left hlog2.le (Nat.cast_nonneg m)
    rw [Nat.cast_succ]
    linarith

/-- Reusable asymptotic bound: whenever `δ < α` and `0 < α`, for any constants `A B K d : ℕ` and
`ε > 0`, eventually `A * (⌊(K * n) ^ δ⌋₊ + 1) * (clog (n + 2) + 1) ^ d + B ≤ ε * n ^ α`. -/
theorem eventually_polylog_rpow_le {δ α : ℝ} (hδα : δ < α) (hα : 0 < α)
    (A B K d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ((A : ℝ) * ((⌊((K * n : ℕ) : ℝ) ^ δ⌋₊ : ℝ) + 1) *
        ((Nat.clog 2 (n + 2) : ℝ) + 1) ^ d + (B : ℝ)) ≤ ε * (n : ℝ) ^ α := by
  set δ' : ℝ := max δ 0
  have hδ'α : δ' < α := max_lt hδα hα
  have hδ'0 : 0 ≤ δ' := le_max_right δ 0
  set η : ℝ := (α - δ') / 2
  have hη : 0 < η := by dsimp only [η]; linarith
  set r : ℝ := η / ((d + 1 : ℕ) : ℝ)
  have hr : 0 < r := div_pos hη (by positivity)
  have hlog_o := isLittleO_log_rpow_atTop hr
  have hlog_ev : ∀ᶠ x : ℝ in atTop, Real.log x ≤ x ^ r := by
    have hb := hlog_o.bound (show (0 : ℝ) < 1 by norm_num)
    filter_upwards [hb, eventually_ge_atTop (1 : ℝ)] with x hx hx1
    have h1 : 0 ≤ Real.log x := Real.log_nonneg hx1
    have h2 : 0 ≤ x ^ r := Real.rpow_nonneg (by linarith) r
    rw [Real.norm_of_nonneg h1, Real.norm_of_nonneg h2, one_mul] at hx
    exact hx
  have hlog_nat : ∀ᶠ n : ℕ in atTop, Real.log ((n + 2 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ r := by
    have htend : Tendsto (fun n : ℕ => ((n + 2 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
    exact htend.eventually hlog_ev
  set C_coef : ℝ := (A : ℝ) * (((K : ℝ) ^ δ' + 2) * (5 * (2 : ℝ) ^ r) ^ d) + (B : ℝ)
  have hpow_o : ∀ᶠ n : ℕ in atTop, C_coef * (n : ℝ) ^ (δ' + η) ≤ ε * (n : ℝ) ^ α := by
    have hgap : 0 < α - (δ' + η) := by dsimp only [η]; linarith
    set C0 : ℝ := C_coef / ε + 1
    have htend : Tendsto (fun n : ℕ => (n : ℝ) ^ (α - (δ' + η))) atTop atTop :=
      (tendsto_rpow_atTop hgap).comp tendsto_natCast_atTop_atTop
    filter_upwards [htend.eventually (eventually_ge_atTop C0), eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hmul : C0 * (n : ℝ) ^ (δ' + η) ≤ (n : ℝ) ^ (α - (δ' + η)) * (n : ℝ) ^ (δ' + η) :=
      mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg hn_pos.le _)
    rw [← Real.rpow_add hn_pos, sub_add_cancel] at hmul
    have hC1 : C_coef / ε ≤ C0 := by dsimp only [C0]; linarith
    have hstep := mul_le_mul_of_nonneg_right hC1 (Real.rpow_nonneg hn_pos.le (δ' + η))
    have hfin := hstep.trans hmul
    rw [div_mul_eq_mul_div, div_le_iff₀ hε] at hfin
    linarith
  filter_upwards [hlog_nat, hpow_o, eventually_ge_atTop 2] with n hlogn hpow hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn2_le : ((n + 2 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
    have : n + 2 ≤ 2 * n := by omega
    exact_mod_cast this
  have hclog_le : (Nat.clog 2 (n + 2) : ℝ) + 1 ≤ 5 * ((n + 2 : ℕ) : ℝ) ^ r := by
    have h1 := clog_two_le_two_mul_log n
    have h2 : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ r :=
      Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n + 2 by omega)) hr.le
    linarith
  have hrpow_n2 : ((n + 2 : ℕ) : ℝ) ^ r ≤ (2 : ℝ) ^ r * (n : ℝ) ^ r := by
    have h1 : ((n + 2 : ℕ) : ℝ) ^ r ≤ (2 * (n : ℝ)) ^ r :=
      Real.rpow_le_rpow (by positivity) hn2_le hr.le
    rwa [Real.mul_rpow (by norm_num) hn_pos.le] at h1
  have hclog_pow : ((Nat.clog 2 (n + 2) : ℝ) + 1) ^ d ≤
      (5 * (2 : ℝ) ^ r) ^ d * (n : ℝ) ^ η := by
    have hbase : (Nat.clog 2 (n + 2) : ℝ) + 1 ≤ (5 * (2 : ℝ) ^ r) * (n : ℝ) ^ r := by
      calc (Nat.clog 2 (n + 2) : ℝ) + 1 ≤ 5 * ((n + 2 : ℕ) : ℝ) ^ r := hclog_le
        _ ≤ 5 * ((2 : ℝ) ^ r * (n : ℝ) ^ r) := by gcongr
        _ = (5 * (2 : ℝ) ^ r) * (n : ℝ) ^ r := by ring
    have hpow1 : ((Nat.clog 2 (n + 2) : ℝ) + 1) ^ d ≤
        (5 * (2 : ℝ) ^ r) ^ d * ((n : ℝ) ^ r) ^ d := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hbase d
    have hrd : r * (d : ℝ) ≤ η := by
      have hd1 : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
      have hd_le : (d : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ d
      calc r * (d : ℝ) = η / ((d + 1 : ℕ) : ℝ) * (d : ℝ) := rfl
        _ ≤ η / ((d + 1 : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ) := by gcongr
        _ = η := div_mul_cancel₀ η hd1.ne'
    have hnr : ((n : ℝ) ^ r) ^ d ≤ (n : ℝ) ^ η := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le hn1 hrd
    exact hpow1.trans (mul_le_mul_of_nonneg_left hnr (by positivity))
  have hfloor : (⌊((K * n : ℕ) : ℝ) ^ δ⌋₊ : ℝ) + 1 ≤ ((K : ℝ) ^ δ' + 2) * (n : ℝ) ^ δ' := by
    have hfl : (⌊((K * n : ℕ) : ℝ) ^ δ⌋₊ : ℝ) ≤ ((K * n : ℕ) : ℝ) ^ δ :=
      Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) δ)
    have hnδ' : (1 : ℝ) ≤ (n : ℝ) ^ δ' := Real.one_le_rpow hn1 hδ'0
    have hKn : ((K * n : ℕ) : ℝ) ^ δ ≤ ((K : ℝ) ^ δ' + 1) * (n : ℝ) ^ δ' := by
      rcases Nat.eq_zero_or_pos K with rfl | hK
      · have h0 : ((0 * n : ℕ) : ℝ) ^ δ ≤ 1 := by
          simp only [zero_mul, Nat.cast_zero]
          by_cases hδ0 : δ = 0
          · subst hδ0; simp
          · rw [Real.zero_rpow hδ0]; norm_num
        have hK0 : (0 : ℝ) ≤ ((0 : ℕ) : ℝ) ^ δ' := Real.rpow_nonneg (Nat.cast_nonneg 0) δ'
        nlinarith
      · have hKn1 : (1 : ℝ) ≤ ((K * n : ℕ) : ℝ) := by
          exact_mod_cast (show 1 ≤ K * n by nlinarith)
        have h1 : ((K * n : ℕ) : ℝ) ^ δ ≤ ((K * n : ℕ) : ℝ) ^ δ' :=
          Real.rpow_le_rpow_of_exponent_le hKn1 (le_max_left δ 0)
        have h2 : ((K * n : ℕ) : ℝ) ^ δ' = (K : ℝ) ^ δ' * (n : ℝ) ^ δ' := by
          push_cast; exact Real.mul_rpow (Nat.cast_nonneg K) hn_pos.le
        nlinarith
    nlinarith
  have hprod : ((⌊((K * n : ℕ) : ℝ) ^ δ⌋₊ : ℝ) + 1) * ((Nat.clog 2 (n + 2) : ℝ) + 1) ^ d ≤
      (((K : ℝ) ^ δ' + 2) * (5 * (2 : ℝ) ^ r) ^ d) * (n : ℝ) ^ (δ' + η) := by
    calc ((⌊((K * n : ℕ) : ℝ) ^ δ⌋₊ : ℝ) + 1) * ((Nat.clog 2 (n + 2) : ℝ) + 1) ^ d
        ≤ (((K : ℝ) ^ δ' + 2) * (n : ℝ) ^ δ') *
            ((5 * (2 : ℝ) ^ r) ^ d * (n : ℝ) ^ η) :=
          mul_le_mul hfloor hclog_pow (by positivity) (by positivity)
      _ = (((K : ℝ) ^ δ' + 2) * (5 * (2 : ℝ) ^ r) ^ d) *
            ((n : ℝ) ^ δ' * (n : ℝ) ^ η) := by ring
      _ = (((K : ℝ) ^ δ' + 2) * (5 * (2 : ℝ) ^ r) ^ d) * (n : ℝ) ^ (δ' + η) := by
          rw [← Real.rpow_add hn_pos]
  have hB : (B : ℝ) ≤ (B : ℝ) * (n : ℝ) ^ (δ' + η) :=
    le_mul_of_one_le_right (Nat.cast_nonneg B) (Real.one_le_rpow hn1 (by linarith))
  have hA := mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg A)
  have hsum : (A : ℝ) * ((⌊((K * n : ℕ) : ℝ) ^ δ⌋₊ : ℝ) + 1) *
        ((Nat.clog 2 (n + 2) : ℝ) + 1) ^ d + (B : ℝ) ≤
      C_coef * (n : ℝ) ^ (δ' + η) := by
    rw [mul_assoc]
    dsimp only [C_coef]
    linarith
  exact hsum.trans hpow

/-! ### Part 3: Claim 3.3 and Theorem 1.3 -/

private theorem pairwise_lt_finset_sort (S : Finset ℕ) :
    (S.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle := S.pairwise_sort (· ≤ ·)
  have hnd := S.sort_nodup (· ≤ ·)
  rw [List.pairwise_iff_getElem] at hle ⊢
  intro i j hi hj hij
  have hne : (S.sort (· ≤ ·))[i] ≠ (S.sort (· ≤ ·))[j] := by
    intro heq
    have := (List.nodup_iff_injective_getElem.1 hnd) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq
    exact absurd (congrArg Fin.val this) (Nat.ne_of_lt hij)
  exact lt_of_le_of_ne (hle i j hi hj hij) hne

private theorem run_insertZerosFinset_eq_zero {k : ℕ} {State : Type} (M : RATM k State)
    (N T : ℕ) (aux : List Bool) (S : Finset ℕ) (x : List Bool)
    (hS : (Finset.range N) ∩ M.queries (listOracle (List.replicate N false)) aux T ⊆ S) :
    M.run (listOracle (insertZerosFinset x S N)) aux T =
      M.run (listOracle (List.replicate N false)) aux T := by
  refine (M.runFrom_congr_of_queriesFrom T (M.initCfg aux) fun a ha => ?_).1.symm
  by_cases hlt : a < N
  · have haS : a ∈ S := hS (Finset.mem_inter.2 ⟨Finset.mem_range.2 hlt, ha⟩)
    simp only [listOracle_eq_getElem?, getElem?_insertZerosFinset, hlt, haS, ↓reduceIte,
      List.getElem?_replicate]
  · simp only [listOracle_eq_getElem?, getElem?_insertZerosFinset, hlt, ↓reduceIte,
    List.getElem?_replicate]

private theorem outLen_insertZerosFinset_eq {t : ℕ → ℕ} {L L' : Language Bool}
    (R : TimeReduction t L L') (N : ℕ) (S : Finset ℕ) (x : List Bool)
    (hS : (Finset.range N) ∩
      (R.machine.queries (listOracle (List.replicate N false))
          (fixedBits (indexWidth R.polyExp N) (R.outLen (List.replicate N false)))
          (R.timeConst * t N + R.timeConst) ∪
        if 0 < R.outLen (List.replicate N false) then
          R.machine.queries (listOracle (List.replicate N false))
            (fixedBits (indexWidth R.polyExp N) (R.outLen (List.replicate N false) - 1))
            (R.timeConst * t N + R.timeConst)
        else ∅) ⊆ S) :
    R.outLen (insertZerosFinset x S N) = R.outLen (List.replicate N false) := by
  set z₀ := List.replicate N false
  set L₀ := R.outLen z₀
  set w := indexWidth R.polyExp N
  set T := R.timeConst * t N + R.timeConst
  set x' := insertZerosFinset x S N
  have hx'len : x'.length = N := length_insertZerosFinset x S N
  have hz0len : z₀.length = N := List.length_replicate
  have hL0_lt : L₀ < 2 ^ w :=
    lt_of_le_of_lt (by simpa [hz0len] using R.outLen_le z₀) (le_two_pow_indexWidth R.polyExp_pos)
  have hrunL : R.machine.run (listOracle x') (fixedBits w L₀) T =
      R.machine.run (listOracle z₀) (fixedBits w L₀) T := by
    refine run_insertZerosFinset_eq_zero R.machine N T (fixedBits w L₀) S x ?_
    intro a ha
    refine hS (Finset.mem_inter.2 ⟨(Finset.mem_inter.1 ha).1,
      Finset.mem_union_left _ (Finset.mem_inter.1 ha).2⟩)
  have hspecL_z0 : R.machine.halt (R.machine.run (listOracle z₀) (fixedBits w L₀) T).state =
      some .oob := by
    have h := R.halts_spec z₀ L₀ (by simpa [hz0len] using hL0_lt)
    simp only [hz0len] at h
    have hnot : ¬ L₀ < R.outLen z₀ := by dsimp only [L₀]; omega
    simp only [hnot, ↓reduceIte] at h
    exact h
  have hspecL_x' := R.halts_spec x' L₀ (by simpa [hx'len] using hL0_lt)
  simp only [hx'len] at hspecL_x'
  have hle : R.outLen x' ≤ L₀ := by
    by_contra hgt
    have hlt : L₀ < R.outLen x' := by omega
    simp only [hlt, ↓reduceIte] at hspecL_x'
    obtain ⟨b, hb⟩ := hspecL_x'
    change R.machine.halt (R.machine.run (listOracle x') (fixedBits w L₀) T).state =
      some (.bit b) at hb
    rw [hrunL, hspecL_z0] at hb
    cases hb
  rcases Nat.eq_zero_or_pos L₀ with h0 | hpos
  · omega
  · have hrunP : R.machine.run (listOracle x') (fixedBits w (L₀ - 1)) T =
        R.machine.run (listOracle z₀) (fixedBits w (L₀ - 1)) T := by
      refine run_insertZerosFinset_eq_zero R.machine N T (fixedBits w (L₀ - 1)) S x ?_
      intro a ha
      refine hS (Finset.mem_inter.2 ⟨(Finset.mem_inter.1 ha).1, Finset.mem_union_right _ ?_⟩)
      simp only [hpos, ↓reduceIte]
      exact (Finset.mem_inter.1 ha).2
    have hPm_lt : L₀ - 1 < 2 ^ w := lt_of_lt_of_le (by omega) hL0_lt.le
    have hspecP_z0 : ∃ b, R.machine.halt
        (R.machine.run (listOracle z₀) (fixedBits w (L₀ - 1)) T).state = some (.bit b) := by
      have h := R.halts_spec z₀ (L₀ - 1) (by simpa [hz0len] using hPm_lt)
      simp only [hz0len] at h
      have hlt' : L₀ - 1 < R.outLen z₀ := by dsimp only [L₀]; omega
      simp only [hlt', ↓reduceIte] at h
      exact h
    have hspecP_x' := R.halts_spec x' (L₀ - 1) (by simpa [hx'len] using hPm_lt)
    simp only [hx'len] at hspecP_x'
    have hge : L₀ ≤ R.outLen x' := by
      by_contra hlt
      have hnot : ¬ L₀ - 1 < R.outLen x' := by omega
      simp only [hnot, ↓reduceIte] at hspecP_x'
      change R.machine.halt (R.machine.run (listOracle x') (fixedBits w (L₀ - 1)) T).state =
        some .oob at hspecP_x'
      rw [hrunP] at hspecP_x'
      obtain ⟨b, hb⟩ := hspecP_z0
      rw [hspecP_x'] at hb
      cases hb
    omega

/-- **Claim 3.3**: given any `TIME(t(n))` reduction `R` from `PARITY` to `MCSPUnary`, there is a
constant `C` depending only on `R` such that for every input length `n ≥ 1` satisfying
`2 * (R.timeConst * t (2 * n) + R.timeConst) ≤ n`, there exists a sorted zero-insertion tuple
`S_n` (`|S_n| ≤ 2 * T(2n)`), a fixed natural output length `L_n` (`2 ≤ L_n ≤ (2n)^c + c`), and
fixed threshold `k_n = unaryThreshold L_n ≤ Õ(T(2n))` such that:
1. `zeroInsertMachine` (Proposition 3.1) computes every bit `j < n + |S_n|` of `x' = insertZeros x
   S_n (2 * n)` in `O(log^2 n)` steps;
2. for every `x` of length `n`, `R.outLen (insertZeros x S_n (2 * n)) = L_n` (natural: independent
   of `x`), and `x ∈ PARITY ↔ R(insertZeros x S_n (2 * n)) ∈ MCSPUnary`. -/
theorem claim_3_3_naturalize_parity_reduction {t : ℕ → ℕ}
    (R : TimeReduction t PARITY MCSPUnary) :
    ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n →
      let T := R.timeConst * t (2 * n) + R.timeConst
      let w := indexWidth R.polyExp (2 * n)
      2 * T ≤ n →
      ∃ (S : List ℕ) (L : ℕ),
        S.Pairwise (· < ·) ∧
        S.length ≤ 2 * T ∧
        (∀ a ∈ S, a < 2 * n) ∧
        2 ≤ L ∧ L ≤ (2 * n) ^ R.polyExp + R.polyExp ∧
        unaryThreshold L ≤
          C * (T * (Nat.clog 2 (T + 2) + Nat.clog 2 (2 * n + 2) + 1) + 1) + 19 * w + 5 ∧
        (∀ (x : List Bool), x.length = n →
          let xPad := x ++ List.replicate (n - S.length) false
          R.outLen (insertZeros x S (2 * n)) = L ∧
          (x ∈ PARITY ↔ R.machine.outputWord (listOracle (insertZeros x S (2 * n))) [] w T L ∈
            MCSPUnary) ∧
          (∀ j < 2 * n,
            let w₀ := Nat.clog 2 (2 * n + 2)
            let b₀ := Nat.clog 2 (w₀ + 1)
            zeroInsertMachine.halt
              (zeroInsertMachine.run (packedZeroInsertOracle xPad S w₀ b₀)
                (zeroInsertAux w₀ b₀ S.length j) (100 * w₀ ^ 2 + 25)).state =
              some (.bit (insertZerosAt x S j)))) := by
  obtain ⟨C_M, hCC⟩ := stringCC_outputWord_prefix_le R.machine
  refine ⟨C_M, ?_⟩
  intro n hn T w h2T
  set z₀ := List.replicate (2 * n) false
  set L := R.outLen z₀
  set Q : Finset ℕ := (Finset.range (2 * n)) ∩
    (R.machine.queries (listOracle z₀) (fixedBits w L) T ∪
      if 0 < L then R.machine.queries (listOracle z₀) (fixedBits w (L - 1)) T else ∅)
  set S : List ℕ := Q.sort (· ≤ ·)
  have hQ_card : Q.card ≤ 2 * T := by
    calc Q.card
        ≤ (R.machine.queries (listOracle z₀) (fixedBits w L) T ∪
            if 0 < L then R.machine.queries (listOracle z₀) (fixedBits w (L - 1)) T else ∅).card :=
          Finset.card_le_card Finset.inter_subset_right
      _ ≤ (R.machine.queries (listOracle z₀) (fixedBits w L) T).card +
            (if 0 < L then R.machine.queries (listOracle z₀) (fixedBits w (L - 1)) T else ∅).card :=
          Finset.card_union_le _ _
      _ ≤ T + T := Nat.add_le_add (R.machine.card_queries_le _ _ _)
            (by by_cases h : 0 < L <;> simp [h, R.machine.card_queries_le])
      _ = 2 * T := by omega
  have hS_sort : S.Pairwise (· < ·) := pairwise_lt_finset_sort Q
  have hS_nd : S.Nodup := Q.sort_nodup (· ≤ ·)
  have hS_len : S.length ≤ 2 * T := by simpa [S, Finset.length_sort] using hQ_card
  have hS_toFinset : S.toFinset = Q := by ext a; simp [S]
  have hS_lt : ∀ a ∈ S, a < 2 * n := fun a ha => by
    have : a ∈ Q := (Finset.mem_sort (· ≤ ·)).1 ha
    exact Finset.mem_range.1 (Finset.mem_inter.1 this).1
  have hL_le : L ≤ (2 * n) ^ R.polyExp + R.polyExp := by
    simpa [z₀] using R.outLen_le z₀
  have houtLen : ∀ x : List Bool, R.outLen (insertZeros x S (2 * n)) = L := fun x => by
    rw [insertZeros_eq_insertZerosFinset x hS_nd, hS_toFinset]
    exact outLen_insertZerosFinset_eq R (2 * n) Q x Subset.rfl
  have hmem_iff : ∀ x : List Bool, x.length = n →
      (x ∈ PARITY ↔ R.machine.outputWord (listOracle (insertZeros x S (2 * n))) [] w T L ∈
        MCSPUnary) := fun x hxn => by
    have hpar := insertZeros_mem_PARITY_iff x hS_nd hS_lt (by omega)
    rw [← hpar, R.mem_iff]
    simp [houtLen x, w, T]
  have hL2 : 2 ≤ L := by
    obtain ⟨x₁, hx₁len, hx₁par⟩ := exists_mem_PARITY hn
    have hmem := (hmem_iff x₁ hx₁len).1 hx₁par
    simpa [mem_MCSPUnary_iff] using hmem.1
  have hk_bound : unaryThreshold L ≤
      C_M * (T * (Nat.clog 2 (T + 2) + Nat.clog 2 (2 * n + 2) + 1) + 1) + 19 * w + 5 := by
    have hz0_not : z₀ ∉ PARITY := replicate_false_notMem_PARITY (2 * n)
    have hz0_not_mcsp : R.machine.outputWord (listOracle z₀) [] w T L ∉ MCSPUnary := by
      have h := R.mem_iff z₀
      simp only [z₀, List.length_replicate] at h
      exact fun hm => hz0_not (h.2 hm)
    have hcc_gt : unaryThreshold L <
        stringCC ((R.machine.outputWord (listOracle z₀) [] w T L).take (prefixPow2 L)) := by
      by_contra hle
      push Not at hle
      exact hz0_not_mcsp ⟨by simpa using hL2, by simpa [unaryThreshold_eq] using hle⟩
    have hLw : L ≤ 2 ^ w := (lt_of_le_of_lt hL_le (le_two_pow_indexWidth R.polyExp_pos)).le
    have hpf := hCC (2 * n) T w L (prefixPow2 L) [] hLw (prefixPow2_lt hL2).le
    dsimp only [z₀] at hcc_gt
    omega
  refine ⟨S, L, hS_sort, hS_len, hS_lt, hL2, hL_le, hk_bound, fun x hxn => ?_⟩
  intro xPad
  refine ⟨houtLen x, hmem_iff x hxn, fun j hj => ?_⟩
  have hxPad_len : xPad.length + S.length = 2 * n := by
    simp only [xPad, List.length_append, List.length_replicate]; omega
  have hS_lt' : ∀ a ∈ S, a < xPad.length + S.length := fun a ha => by
    rw [hxPad_len]; exact hS_lt a ha
  have hrun := proposition_3_1_log_sq xPad hS_sort hS_lt' (by rwa [hxPad_len])
  have hins_eq : insertZerosAt xPad S j = insertZerosAt x S j := by
    simp only [insertZerosAt_eq]
    split_ifs with hmem
    · rfl
    · set idx := j - S.countP (· < j)
      simp only [xPad, List.getD_eq_getElem?_getD]
      by_cases hidx : idx < x.length
      · rw [List.getElem?_append_left hidx]
      · have hle_idx : x.length ≤ idx := Nat.le_of_not_lt hidx
        rw [List.getElem?_append_right hle_idx, List.getElem?_eq_none hle_idx, Option.getD_none,
          List.getElem?_replicate]
        split_ifs <;> rfl
  rw [hins_eq] at hrun
  simpa only [hxPad_len] using hrun

private theorem depth_three_circuit_of_natural_prefix {t : ℕ → ℕ} {L' : Language Bool}
    (R : TimeReduction t PARITY L') (n : ℕ) (S : Finset ℕ) (L₀ k : ℕ)
    (hL0 : 2 ≤ L₀)
    (hiff : ∀ x : BitString n,
      PARITY.slice n x =
        decide (stringCC ((R.machine.outputWord
          (listOracle (insertZerosFinset (List.ofFn x) S (2 * n))) []
          (indexWidth R.polyExp (2 * n)) (R.timeConst * t (2 * n) + R.timeConst) L₀).take
          (prefixPow2 L₀)) ≤ k)) :
    let P := prefixPow2 L₀
    let ℓ := Nat.clog 2 P
    let T := R.timeConst * t (2 * n) + R.timeConst
    ∃ C : Circuit Unbounded.signature n 1,
      C.Computes Unbounded.interpretation (single (PARITY.slice n)) ∧
      C.depthWith Unbounded.andOrCost ≤ 3 ∧
      C.size ≤ 2 ^ (3 * (k + 1) * (Nat.clog 2 (ℓ + k + 2) + 2) + ℓ + T + Nat.clog 2 (n + 2) +
        3) := by
  intro P ℓ T
  set w := indexWidth R.polyExp (2 * n)
  let table : BitString n → List Bool := fun x =>
    (R.machine.outputWord (listOracle (insertZerosFinset (List.ofFn x) S (2 * n))) [] w T L₀).take P
  have hPlt : P < L₀ := prefixPow2_lt hL0
  have hlen : ∀ x, (table x).length = P := fun x => by
    simp [table, hPlt.le]
  have hcnf : ∀ (i : Fin P) (b : Bool), ∃ F : AltFormula n 2,
      AltFormula.size F ≤ 2 ^ T + 1 ∧
      ∀ x, AltFormula.eval .and F x = decide ((table x).getD i.val false = b) := by
    intro i b
    let p : RATM.Cfg R.tapes R.State → Bool := fun cfg =>
      decide ((match R.machine.halt cfg.state with | some (.bit b') => b' | _ => false) = b)
    refine ⟨ratmCNFProj R.machine (zeroInsertProj S n (2 * n)) p T
        (R.machine.initCfg (fixedBits w i.val)),
      size_ratmCNFProj_le _ _ _ _ _, fun x => ?_⟩
    rw [eval_ratmCNFProj, projOracle_zeroInsertProj]
    have hiL : i.val < L₀ := lt_trans i.isLt hPlt
    have hget : (table x).getD i.val false =
        (match R.machine.halt (R.machine.run
            (listOracle (insertZerosFinset (List.ofFn x) S (2 * n)))
              (fixedBits w i.val) T).state with
          | some (.bit b') => b' | _ => false) := by
      simp [table, List.getD_eq_getElem?_getD, i.isLt, RATM.outputWord_eq_ofFn, hiL]
      rfl
    rw [hget]
    rfl
  obtain ⟨G, hG_sz, hG_ev⟩ := exists_depth_three_stringCC_le table hlen rfl hcnf
  obtain ⟨C, hC_comp, hC_dep, _, hC_sz⟩ := AltFormula.exists_circuit .or G
  refine ⟨C, ?_, hC_dep, ?_⟩
  · refine Circuit.computes_single_iff.2 fun x => ?_
    rw [Circuit.computes_single_iff.1 hC_comp, hG_ev x, ← hiff x]
  · rw [hC_sz]
    exact (Nat.add_le_add_right hG_sz n).trans (depth_three_size_le_two_pow ℓ k T n)

private theorem clog_two_two_mul_add_two_le (n : ℕ) :
    Nat.clog 2 (2 * n + 2) ≤ Nat.clog 2 (n + 2) + 1 := by
  have h1 : 2 * n + 2 ≤ 2 * (n + 2) := by omega
  calc Nat.clog 2 (2 * n + 2)
      ≤ Nat.clog 2 (2 * (n + 2)) := Nat.clog_mono_right 2 h1
    _ ≤ Nat.clog 2 2 + Nat.clog 2 (n + 2) := clog_two_mul_le 2 (n + 2)
    _ = Nat.clog 2 (n + 2) + 1 := by
        have h2 : Nat.clog 2 2 = 1 := by decide
        omega

private theorem floor_rpow_le_linear {δ : ℝ} (hδ : δ < 1) (K n : ℕ) (hn : 1 ≤ n) :
    ⌊((K * n : ℕ) : ℝ) ^ δ⌋₊ ≤ K * n + 1 := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp only [zero_mul, Nat.cast_zero, zero_add]
    by_cases h0 : δ = 0
    · subst h0; simp
    · rw [Real.zero_rpow h0]; simp
  · have h1 : (1 : ℝ) ≤ ((K * n : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ K * n by nlinarith)
    have hle : ((K * n : ℕ) : ℝ) ^ δ ≤ ((K * n : ℕ) : ℝ) := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h1 hδ.le
    have hfl : (⌊((K * n : ℕ) : ℝ) ^ δ⌋₊ : ℝ) ≤ ((K * n + 1 : ℕ) : ℝ) := by
      have hfl0 := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg (K * n)) δ)
      have h1' : ((K * n : ℕ) : ℝ) ≤ ((K * n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (K * n)
      linarith
    exact_mod_cast hfl

private theorem exponent_bound_det (C_M pExp tc n F k T w ℓ : ℕ) (hn2 : 2 ≤ n)
    (hF_lin : F ≤ 2 * (n + 2)) (hF1 : 1 ≤ F)
    (hw_le : w ≤ 2 * pExp * (Nat.clog 2 (n + 2) + 1))
    (hℓ_le : ℓ ≤ w) (hT_le : T ≤ tc * F)
    (hk_le_pf : k ≤ C_M * (T * (Nat.clog 2 (T + 2) + Nat.clog 2 (2 * n + 2) + 1) + 1) +
      19 * w + 5) :
    let K_clogT := Nat.clog 2 (2 * tc + 2) + 1
    let A_k := C_M * (tc + 1) * (K_clogT + 3) + 38 * pExp + 6
    let C_logk := Nat.clog 2 (2 * pExp + 4 * A_k + 4) + 4
    let A_E := 3 * (A_k + 1) * (C_logk + 3) + 2 * pExp + tc + 2
    let B_E := 6 * C_logk + 15
    Nat.clog 2 (ℓ + k + 2) + 2 ≤ (C_logk + 2) * (Nat.clog 2 (n + 2) + 1) ∧
    3 * (k + 1) * (Nat.clog 2 (ℓ + k + 2) + 2) + ℓ + T + Nat.clog 2 (n + 2) + 3 ≤
      A_E * F * (Nat.clog 2 (n + 2) + 1) ^ 2 + B_E := by
  intro K_clogT A_k C_logk A_E B_E
  set cl := Nat.clog 2 (n + 2) + 1
  have hcl1 : 1 ≤ cl := by omega
  have hFcl1 : 1 ≤ F * cl := Nat.mul_le_mul hF1 hcl1
  have h2n_cl : Nat.clog 2 (2 * n + 2) ≤ cl := clog_two_two_mul_add_two_le n
  have hT_lin : T + 2 ≤ (2 * tc + 2) * (n + 2) := by
    calc T + 2 ≤ tc * (2 * (n + 2)) + 2 :=
      Nat.add_le_add_right (hT_le.trans (Nat.mul_le_mul_left tc hF_lin)) 2
      _ ≤ tc * (2 * (n + 2)) + 2 * (n + 2) := Nat.add_le_add_left (by omega) _
      _ = (2 * tc + 2) * (n + 2) := by ring
  have hclogT : Nat.clog 2 (T + 2) ≤ K_clogT * cl := by
    have h1 : Nat.clog 2 (T + 2) ≤ Nat.clog 2 (2 * tc + 2) + Nat.clog 2 (n + 2) :=
      (Nat.clog_mono_right 2 hT_lin).trans (clog_two_mul_le _ _)
    calc Nat.clog 2 (T + 2)
        ≤ Nat.clog 2 (2 * tc + 2) * 1 + 1 * cl := by dsimp only [cl]; omega
      _ ≤ Nat.clog 2 (2 * tc + 2) * cl + 1 * cl :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ hcl1) _
      _ = K_clogT * cl := by dsimp only [K_clogT]; ring
  have hk_le : k ≤ A_k * F * cl := by
    have hsum_cl : Nat.clog 2 (T + 2) + Nat.clog 2 (2 * n + 2) + 1 ≤ (K_clogT + 2) * cl := by
      calc Nat.clog 2 (T + 2) + Nat.clog 2 (2 * n + 2) + 1
          ≤ K_clogT * cl + cl + cl := by omega
        _ = (K_clogT + 2) * cl := by ring
    have hmul1 : T * (Nat.clog 2 (T + 2) + Nat.clog 2 (2 * n + 2) + 1) + 1 ≤
        (tc + 1) * (K_clogT + 3) * F * cl := by
      have h1 : T * (Nat.clog 2 (T + 2) + Nat.clog 2 (2 * n + 2) + 1) ≤
          (tc * F) * ((K_clogT + 2) * cl) := Nat.mul_le_mul hT_le hsum_cl
      have h2 : (tc * F) * ((K_clogT + 2) * cl) + 1 ≤
          tc * (K_clogT + 2) * (F * cl) + 1 * (F * cl) := by
        calc (tc * F) * ((K_clogT + 2) * cl) + 1
            = tc * (K_clogT + 2) * (F * cl) + 1 := by ring
          _ ≤ tc * (K_clogT + 2) * (F * cl) + 1 * (F * cl) := by omega
      have hcoef : tc * (K_clogT + 2) + 1 ≤ (tc + 1) * (K_clogT + 3) := by
        have : (tc + 1) * (K_clogT + 3) = tc * (K_clogT + 2) + tc + K_clogT + 3 := by ring
        omega
      calc T * (Nat.clog 2 (T + 2) + Nat.clog 2 (2 * n + 2) + 1) + 1
          ≤ tc * (K_clogT + 2) * (F * cl) + 1 * (F * cl) :=
            (Nat.add_le_add_right h1 1).trans h2
        _ = (tc * (K_clogT + 2) + 1) * (F * cl) := by ring
        _ ≤ (tc + 1) * (K_clogT + 3) * (F * cl) := Nat.mul_le_mul_right _ hcoef
        _ = (tc + 1) * (K_clogT + 3) * F * cl := by ring
    have h19w : 19 * w + 5 ≤ (38 * pExp + 6) * F * cl := by
      have hw1 : w ≤ 2 * pExp * (F * cl) := by
        calc w ≤ 2 * pExp * cl := hw_le
          _ = 2 * pExp * (1 * cl) := by ring
          _ ≤ 2 * pExp * (F * cl) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right cl hF1)
      calc 19 * w + 5 ≤ 19 * (2 * pExp * (F * cl)) + 6 * (F * cl) := by omega
        _ = (38 * pExp + 6) * F * cl := by ring
    calc k ≤ C_M * (T * (Nat.clog 2 (T + 2) + Nat.clog 2 (2 * n + 2) + 1) + 1) + (19 * w + 5) := by
          omega
      _ ≤ C_M * ((tc + 1) * (K_clogT + 3) * F * cl) + (38 * pExp + 6) * F * cl :=
          Nat.add_le_add (Nat.mul_le_mul_left C_M hmul1) h19w
      _ = A_k * F * cl := by dsimp only [A_k]; ring
  have hlogk : Nat.clog 2 (ℓ + k + 2) + 2 ≤ (C_logk + 2) * cl := by
    have hcl_lin : cl ≤ 2 * (n + 2) := by
      have h1 : Nat.clog 2 (n + 2) ≤ n + 2 :=
        (Nat.clog_le_iff_le_pow (by norm_num)).2 (Nat.le_of_lt Nat.lt_two_pow_self)
      dsimp only [cl]; omega
    have hn2_ge1 : 1 ≤ n + 2 := by omega
    have hsq_ge1 : 1 ≤ (n + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul hn2_ge1 hn2_ge1
    have hcl_sq_le : cl ≤ 2 * (n + 2) ^ 2 := by
      calc cl ≤ 2 * (n + 2) := hcl_lin
        _ = 2 * ((n + 2) * 1) := by ring
        _ ≤ 2 * ((n + 2) * (n + 2)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hn2_ge1)
        _ = 2 * (n + 2) ^ 2 := by ring
    have hFcl_le : F * cl ≤ 4 * (n + 2) ^ 2 := by
      calc F * cl ≤ (2 * (n + 2)) * (2 * (n + 2)) := Nat.mul_le_mul hF_lin hcl_lin
        _ = 4 * (n + 2) ^ 2 := by ring
    have harg : ℓ + k + 2 ≤ (4 * pExp + 4 * A_k + 4) * (n + 2) ^ 2 := by
      have hℓ1 : ℓ ≤ 4 * pExp * (n + 2) ^ 2 := by
        calc ℓ ≤ 2 * pExp * cl := hℓ_le.trans hw_le
          _ ≤ 2 * pExp * (2 * (n + 2) ^ 2) := Nat.mul_le_mul_left _ hcl_sq_le
          _ = 4 * pExp * (n + 2) ^ 2 := by ring
      have hk1 : k ≤ 4 * A_k * (n + 2) ^ 2 := by
        calc k ≤ A_k * (F * cl) := by rw [← mul_assoc]; exact hk_le
          _ ≤ A_k * (4 * (n + 2) ^ 2) := Nat.mul_le_mul_left A_k hFcl_le
          _ = 4 * A_k * (n + 2) ^ 2 := by ring
      calc ℓ + k + 2 ≤ 4 * pExp * (n + 2) ^ 2 + 4 * A_k * (n + 2) ^ 2 + 4 * (n + 2) ^ 2 := by omega
        _ = (4 * pExp + 4 * A_k + 4) * (n + 2) ^ 2 := by ring
    have hcl_sq : Nat.clog 2 ((n + 2) ^ 2) ≤ 2 * Nat.clog 2 (n + 2) := by
      rw [sq]; have := clog_two_mul_le (n + 2) (n + 2); omega
    have harg2 : ℓ + k + 2 ≤ 2 * ((2 * pExp + 4 * A_k + 4) * (n + 2) ^ 2) := by
      have hcoef : 4 * pExp + 4 * A_k + 4 ≤ 2 * (2 * pExp + 4 * A_k + 4) := by omega
      calc ℓ + k + 2 ≤ (4 * pExp + 4 * A_k + 4) * (n + 2) ^ 2 := harg
        _ ≤ (2 * (2 * pExp + 4 * A_k + 4)) * (n + 2) ^ 2 := Nat.mul_le_mul_right _ hcoef
        _ = 2 * ((2 * pExp + 4 * A_k + 4) * (n + 2) ^ 2) := by ring
    have hcl_arg : Nat.clog 2 (ℓ + k + 2) ≤
        1 + Nat.clog 2 (2 * pExp + 4 * A_k + 4) + 2 * Nat.clog 2 (n + 2) := by
      have h1 := (Nat.clog_mono_right 2 harg2).trans (clog_two_mul_le 2 _)
      have h2 : Nat.clog 2 2 = 1 := by decide
      have h3 := (clog_two_mul_le (2 * pExp + 4 * A_k + 4) ((n + 2) ^ 2)).trans
        (Nat.add_le_add_left hcl_sq _)
      omega
    calc Nat.clog 2 (ℓ + k + 2) + 2
        ≤ (Nat.clog 2 (2 * pExp + 4 * A_k + 4) + 4) * 1 + 2 * cl := by dsimp only [cl]; omega
      _ ≤ (Nat.clog 2 (2 * pExp + 4 * A_k + 4) + 4) * cl + 2 * cl :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ hcl1) _
      _ = (C_logk + 2) * cl := by dsimp only [C_logk]; ring
  refine ⟨hlogk, ?_⟩
  have hmain : 3 * (k + 1) * (Nat.clog 2 (ℓ + k + 2) + 2) ≤
      3 * (A_k + 1) * (C_logk + 2) * F * cl ^ 2 := by
    have hk1 : k + 1 ≤ (A_k + 1) * F * cl := by
      calc k + 1 ≤ A_k * (F * cl) + 1 * (F * cl) := by rw [← mul_assoc]; omega
        _ = (A_k + 1) * F * cl := by ring
    calc 3 * (k + 1) * (Nat.clog 2 (ℓ + k + 2) + 2)
        ≤ 3 * ((A_k + 1) * F * cl) * ((C_logk + 2) * cl) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 3 hk1) hlogk
      _ = 3 * (A_k + 1) * (C_logk + 2) * F * cl ^ 2 := by ring
  have hcl_le_sq : cl ≤ cl ^ 2 := by
    rw [sq]; exact Nat.le_mul_of_pos_right cl (by omega)
  have hcl_sq_ge1 : 1 ≤ cl ^ 2 := hcl1.trans hcl_le_sq
  have hFcl2_ge1 : 1 ≤ F * cl ^ 2 := Nat.mul_le_mul hF1 hcl_sq_ge1
  have hcl_le_Fcl2 : cl ≤ F * cl ^ 2 := by
    calc cl = 1 * cl := by ring
      _ ≤ F * cl ^ 2 := Nat.mul_le_mul hF1 hcl_le_sq
  have hF_le_Fcl2 : F ≤ F * cl ^ 2 := Nat.le_mul_of_pos_right F (by omega)
  have htail : ℓ + T + Nat.clog 2 (n + 2) + 3 ≤ (2 * pExp + tc + 2) * F * cl ^ 2 + B_E := by
    have hℓ_bd : ℓ ≤ 2 * pExp * (F * cl ^ 2) :=
      (hℓ_le.trans hw_le).trans (Nat.mul_le_mul_left _ hcl_le_Fcl2)
    have hT_bd : T ≤ tc * (F * cl ^ 2) := hT_le.trans (Nat.mul_le_mul_left tc hF_le_Fcl2)
    have hcl_n : Nat.clog 2 (n + 2) ≤ F * cl ^ 2 :=
      (by dsimp only [cl]; omega : _ ≤ cl).trans hcl_le_Fcl2
    have hB : 3 ≤ B_E := by dsimp only [B_E]; omega
    calc ℓ + T + Nat.clog 2 (n + 2) + 3
        ≤ 2 * pExp * (F * cl ^ 2) + tc * (F * cl ^ 2) + F * cl ^ 2 + B_E := by omega
      _ ≤ 2 * pExp * (F * cl ^ 2) + tc * (F * cl ^ 2) + 2 * (F * cl ^ 2) + B_E := by omega
      _ = (2 * pExp + tc + 2) * F * cl ^ 2 + B_E := by ring
  have hA_eq : 3 * (A_k + 1) * (C_logk + 2) + (2 * pExp + tc + 2) ≤ A_E := by
    have h1 : 3 * (A_k + 1) * (C_logk + 2) ≤ 3 * (A_k + 1) * (C_logk + 3) :=
      Nat.mul_le_mul_left _ (Nat.le_succ _)
    change 3 * (A_k + 1) * (C_logk + 2) + (2 * pExp + tc + 2) ≤
      3 * (A_k + 1) * (C_logk + 3) + 2 * pExp + tc + 2
    rw [← Nat.add_assoc, ← Nat.add_assoc]
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right h1 _) _) _
  calc 3 * (k + 1) * (Nat.clog 2 (ℓ + k + 2) + 2) + ℓ + T + Nat.clog 2 (n + 2) + 3
      = 3 * (k + 1) * (Nat.clog 2 (ℓ + k + 2) + 2) + (ℓ + T + Nat.clog 2 (n + 2) + 3) := by ring
    _ ≤ 3 * (A_k + 1) * (C_logk + 2) * F * cl ^ 2 + ((2 * pExp + tc + 2) * F * cl ^ 2 + B_E) :=
        Nat.add_le_add hmain htail
    _ = (3 * (A_k + 1) * (C_logk + 2) + (2 * pExp + tc + 2)) * (F * cl ^ 2) + B_E := by ring
    _ ≤ A_E * (F * cl ^ 2) + B_E := Nat.add_le_add_right (Nat.mul_le_mul_right _ hA_eq) B_E
    _ = A_E * F * cl ^ 2 + B_E := by ring

/-- **Theorem 1.3** (`MCSPUnary`): for every `δ < 1 / 2`, there is no deterministic
`TIME(n ^ δ)` local reduction from `PARITY` to `MCSPUnary`. -/
theorem theorem_1_3_no_subpoly_parity_reduction {δ : ℝ} (hδ : δ < 1 / 2) :
    ¬ IsTimeReduction (fun n => ⌊(n : ℝ) ^ δ⌋₊) PARITY MCSPUnary := by
  rintro ⟨R⟩
  obtain ⟨C_M, hCC⟩ := stringCC_outputWord_prefix_le R.machine
  let Tfn : ℕ → ℕ := fun n => R.timeConst * ⌊((2 * n : ℕ) : ℝ) ^ δ⌋₊ + R.timeConst
  let wfn : ℕ → ℕ := fun n => indexWidth R.polyExp (2 * n)
  let K_clogT : ℕ := Nat.clog 2 (2 * R.timeConst + 2) + 1
  -- Asymptotic bound for `2 * T(2n) ≤ n`
  have h2T_ev : ∀ᶠ n : ℕ in atTop, 2 * Tfn n ≤ n := by
    have hev := eventually_polylog_rpow_le (δ := δ) (α := 1) (by linarith) (by norm_num)
      (2 * R.timeConst) 0 2 0 (ε := 1) (by norm_num)
    filter_upwards [hev, eventually_ge_atTop 1] with n hn _
    have hle : ((2 * Tfn n : ℕ) : ℝ) ≤ (n : ℝ) := by
      have h1 : ((2 * Tfn n : ℕ) : ℝ) =
          ((2 * R.timeConst : ℕ) : ℝ) * ((⌊((2 * n : ℕ) : ℝ) ^ δ⌋₊ : ℝ) + 1) *
            ((Nat.clog 2 (n + 2) : ℝ) + 1) ^ 0 + (0 : ℕ) := by
        simp only [Tfn]; push_cast; ring
      rw [h1]
      simpa using hn
    exact_mod_cast hle
  -- Explicit polylog-times-`n^δ` upper bound on the depth-3 circuit exponent `E(n)`
  let A_k : ℕ := C_M * (R.timeConst + 1) * (K_clogT + 3) + 38 * R.polyExp + 6
  let C_logk : ℕ := Nat.clog 2 (2 * R.polyExp + 4 * A_k + 4) + 4
  let A_E : ℕ := 3 * (A_k + 1) * (C_logk + 3) + 2 * R.polyExp + R.timeConst + 2
  let B_E : ℕ := 6 * C_logk + 15
  let Efn : ℕ → ℕ := fun n =>
    A_E * (⌊((2 * n : ℕ) : ℝ) ^ δ⌋₊ + 1) * (Nat.clog 2 (n + 2) + 1) ^ 2 + B_E
  have hbuild : ∀ᶠ n : ℕ in atTop,
      ∃ C : Circuit Unbounded.signature n 1,
        C.Computes Unbounded.interpretation (single (PARITY.slice n)) ∧
        C.depthWith Unbounded.andOrCost ≤ 3 ∧
        C.size ≤ 2 ^ Efn n := by
    filter_upwards [h2T_ev, eventually_ge_atTop 2] with n h2T hn2
    set z₀ := List.replicate (2 * n) false
    set L₀ := R.outLen z₀
    set T := Tfn n
    set w := wfn n
    set Q : Finset ℕ := (Finset.range (2 * n)) ∩
      (R.machine.queries (listOracle z₀) (fixedBits w L₀) T ∪
        if 0 < L₀ then R.machine.queries (listOracle z₀) (fixedBits w (L₀ - 1)) T else ∅)
    have hQ_card : Q.card ≤ 2 * T := by
      calc Q.card
          ≤ (R.machine.queries (listOracle z₀) (fixedBits w L₀) T ∪
              if 0 < L₀ then R.machine.queries (listOracle z₀) (fixedBits w (L₀ -
                1)) T else ∅).card :=
            Finset.card_le_card Finset.inter_subset_right
        _ ≤ T + T := (Finset.card_union_le _ _).trans (Nat.add_le_add
              (R.machine.card_queries_le _ _ _)
              (by by_cases h : 0 < L₀ <;> simp [h, R.machine.card_queries_le]))
        _ = 2 * T := by omega
    have houtLen : ∀ x : List Bool, R.outLen (insertZerosFinset x Q (2 * n)) = L₀ := fun x =>
      outLen_insertZerosFinset_eq R (2 * n) Q x Subset.rfl
    have hL2 : 2 ≤ L₀ := by
      obtain ⟨x₁, hx₁len, hx₁par⟩ := exists_mem_PARITY (show 1 ≤ n by omega)
      have hpar' :=
        (insertZerosFinset_mem_PARITY_iff x₁ (S := Q) (totLen := 2 * n) Finset.inter_subset_left
          (by omega)).2 hx₁par
      have hmem := (R.mem_iff (insertZerosFinset x₁ Q (2 * n))).1 hpar'
      simpa [mem_MCSPUnary_iff, houtLen x₁] using hmem.1
    set k := unaryThreshold L₀
    have hk_le_pf : k ≤
        C_M * (T * (Nat.clog 2 (T + 2) + Nat.clog 2 (2 * n + 2) + 1) + 1) + 19 * w + 5 := by
      have hz0_not : z₀ ∉ PARITY := replicate_false_notMem_PARITY (2 * n)
      have hz0_not_mcsp : R.machine.outputWord (listOracle z₀) [] w T L₀ ∉ MCSPUnary := by
        have h := R.mem_iff z₀
        simp only [z₀, List.length_replicate] at h
        exact fun hm => hz0_not (h.2 hm)
      have hcc_gt : k <
          stringCC ((R.machine.outputWord (listOracle z₀) [] w T L₀).take (prefixPow2 L₀)) := by
        by_contra hle; push Not at hle
        exact hz0_not_mcsp ⟨by simpa using hL2, by simpa [k, unaryThreshold_eq] using hle⟩
      have hLw : L₀ ≤ 2 ^ w :=
        (lt_of_le_of_lt (by simpa [z₀] using R.outLen_le z₀)
          (le_two_pow_indexWidth R.polyExp_pos)).le
      have hpf := hCC (2 * n) T w L₀ (prefixPow2 L₀) [] hLw (prefixPow2_lt hL2).le
      dsimp only [z₀] at hcc_gt
      omega
    have hiff : ∀ x : BitString n,
        PARITY.slice n x =
          decide (stringCC ((R.machine.outputWord
            (listOracle (insertZerosFinset (List.ofFn x) Q (2 * n))) [] w T L₀).take
            (prefixPow2 L₀)) ≤ k) := by
      intro x
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      have hslice : PARITY.slice n x = true ↔ List.ofFn x ∈ PARITY := by
        simp [Language.slice]
      rw [hslice,
        ← insertZerosFinset_mem_PARITY_iff (List.ofFn x) (S := Q) (totLen := 2 * n)
          Finset.inter_subset_left (by simp; omega),
        R.mem_iff, length_insertZerosFinset, houtLen (List.ofFn x)]
      constructor
      · intro h
        simpa only [RATM.length_outputWord, k, unaryThreshold_eq, w, wfn, T, Tfn] using h.2
      · intro h
        exact ⟨by simpa only [RATM.length_outputWord] using hL2,
          by simpa only [RATM.length_outputWord, k, unaryThreshold_eq, w, wfn, T, Tfn] using h⟩
    obtain ⟨C, hC_comp, hC_dep, hC_sz⟩ := depth_three_circuit_of_natural_prefix R n Q L₀ k hL2 hiff
    refine ⟨C, hC_comp, hC_dep, hC_sz.trans (Nat.pow_le_pow_right (by norm_num) ?_)⟩
    -- Bound the exponent by `Efn n` via `exponent_bound_det`
    set F := ⌊((2 * n : ℕ) : ℝ) ^ δ⌋₊ + 1
    have hF_lin : F ≤ 2 * (n + 2) := by
      have hfl := floor_rpow_le_linear (by linarith : δ < 1) 2 n (by omega)
      dsimp only [F]; omega
    have hw_le : w ≤ 2 * R.polyExp * (Nat.clog 2 (n + 2) + 1) := by
      simp only [w, wfn, indexWidth_eq]
      exact Nat.mul_le_mul_left _ (clog_two_two_mul_add_two_le n)
    have hℓ_le : Nat.clog 2 (prefixPow2 L₀) ≤ w := by
      refine (Nat.clog_le_iff_le_pow (by norm_num)).2 ?_
      exact (prefixPow2_lt hL2).le.trans
        (lt_of_le_of_lt (by simpa [z₀] using R.outLen_le z₀)
          (le_two_pow_indexWidth R.polyExp_pos)).le
    have hT_le_F : T ≤ R.timeConst * F := by
      dsimp only [T, Tfn, F]; rw [Nat.mul_add, mul_one]
    exact (exponent_bound_det C_M R.polyExp R.timeConst n F k T w (Nat.clog 2 (prefixPow2 L₀))
      hn2 hF_lin (by omega) hw_le hℓ_le hT_le_F hk_le_pf).2
  have hs_small : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ((2 ^ Efn n : ℕ) : ℝ) ≤ (2 : ℝ) ^ (ε * (n : ℝ) ^ (((3 - 1 : ℕ) : ℝ)⁻¹)) := by
    intro ε hε
    have hev := eventually_polylog_rpow_le (δ := δ) (α := ((3 - 1 : ℕ) : ℝ)⁻¹)
      (by norm_num; linarith) (by norm_num) A_E B_E 2 2 hε
    filter_upwards [hev] with n hn
    have hE_le : (Efn n : ℝ) ≤ ε * (n : ℝ) ^ (((3 - 1 : ℕ) : ℝ)⁻¹) := by
      have hcast : (Efn n : ℝ) =
          (A_E : ℝ) * ((⌊((2 * n : ℕ) : ℝ) ^ δ⌋₊ : ℝ) + 1) *
            ((Nat.clog 2 (n + 2) : ℝ) + 1) ^ 2 + (B_E : ℝ) := by
        simp only [Efn]; push_cast; rfl
      rw [hcast]
      exact hn
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hE_le
  exact not_frequently_subexp_ac0_parity 3 (by norm_num) (fun n => 2 ^ Efn n) hs_small
    hbuild.frequently

/-- **Theorem 1.3** (`MCSPBinary`): for every `δ < 1 / 2`, there is no deterministic
`TIME(n ^ δ)` local reduction from `PARITY` to `MCSPBinary`. -/
theorem theorem_1_3_no_subpoly_parity_reduction_binary {δ : ℝ} (hδ : δ < 1 / 2) :
    ¬ IsTimeReduction (fun n => ⌊(n : ℝ) ^ δ⌋₊) PARITY MCSPBinary := by
  rintro ⟨R⟩
  obtain ⟨C_M, hCC⟩ := stringCC_outputWord_prefix_le R.machine
  let Tfn : ℕ → ℕ := fun n => R.timeConst * ⌊((2 * n : ℕ) : ℝ) ^ δ⌋₊ + R.timeConst
  let wfn : ℕ → ℕ := fun n => indexWidth R.polyExp (2 * n)
  let K_clogT : ℕ := Nat.clog 2 (2 * R.timeConst + 2) + 1
  let A_k : ℕ := C_M * (R.timeConst + 1) * (K_clogT + 3) + 38 * R.polyExp + 6
  let C_logk : ℕ := Nat.clog 2 (2 * R.polyExp + 4 * A_k + 4) + 4
  let A_E : ℕ := 3 * (A_k + 1) * (C_logk + 3) + 2 * R.polyExp + R.timeConst + 2
  let B_E : ℕ := 6 * C_logk + 15
  let Efn : ℕ → ℕ := fun n =>
    A_E * (⌊((2 * n : ℕ) : ℝ) ^ δ⌋₊ + 1) * (Nat.clog 2 (n + 2) + 1) ^ 2 + B_E
  -- Asymptotic bound `(C_logk + 5) * (clog (n + 2) + 1) * T(2n) ≤ n`
  have hS_ev : ∀ᶠ n : ℕ in atTop,
      ((C_logk + 5) * (Nat.clog 2 (n + 2) + 1)) * Tfn n ≤ n := by
    have hev := eventually_polylog_rpow_le (δ := δ) (α := 1) (by linarith) (by norm_num)
      ((C_logk + 5) * R.timeConst) 0 2 1 (ε := 1) (by norm_num)
    filter_upwards [hev] with n hn
    have hle : ((((C_logk + 5) * (Nat.clog 2 (n + 2) + 1)) * Tfn n : ℕ) : ℝ) ≤ (n : ℝ) := by
      have h1 : ((((C_logk + 5) * (Nat.clog 2 (n + 2) + 1)) * Tfn n : ℕ) : ℝ) =
          (((C_logk + 5) * R.timeConst : ℕ) : ℝ) * ((⌊((2 * n : ℕ) : ℝ) ^ δ⌋₊ : ℝ) + 1) *
            ((Nat.clog 2 (n + 2) : ℝ) + 1) ^ 1 + (0 : ℕ) := by
        simp only [Tfn]; push_cast; ring
      rw [h1]
      simpa using hn
    exact_mod_cast hle
  have hbuild : ∀ᶠ n : ℕ in atTop,
      ∃ C : Circuit Unbounded.signature n 1,
        C.Computes Unbounded.interpretation (single (PARITY.slice n)) ∧
        C.depthWith Unbounded.andOrCost ≤ 3 ∧
        C.size ≤ 2 ^ Efn n := by
    filter_upwards [hS_ev, eventually_ge_atTop 2] with n hSbound hn2
    set z₀ := List.replicate (2 * n) false
    set L₀ := R.outLen z₀
    set T := Tfn n
    set w := wfn n
    set F := ⌊((2 * n : ℕ) : ℝ) ^ δ⌋₊ + 1
    set cl := Nat.clog 2 (n + 2) + 1
    have hcl_ge1 : 1 ≤ cl := by omega
    have hF_ge1 : 1 ≤ F := by omega
    have h3T : 3 * T ≤ n := by
      have h3le : 3 ≤ (C_logk + 5) * cl :=
        (by omega : 3 ≤ C_logk + 5).trans (Nat.le_mul_of_pos_right _ hcl_ge1)
      exact (Nat.mul_le_mul_right T h3le).trans hSbound
    -- First show `2 ≤ L₀` by fixing `{L₀, L₀ - 1}`
    set Q_len : Finset ℕ := (Finset.range (2 * n)) ∩
      (R.machine.queries (listOracle z₀) (fixedBits w L₀) T ∪
        if 0 < L₀ then R.machine.queries (listOracle z₀) (fixedBits w (L₀ - 1)) T else ∅)
    have hQlen_card : Q_len.card ≤ 2 * T := by
      calc Q_len.card
          ≤ (R.machine.queries (listOracle z₀) (fixedBits w L₀) T ∪
              if 0 < L₀ then R.machine.queries (listOracle z₀) (fixedBits w (L₀ -
                1)) T else ∅).card :=
            Finset.card_le_card Finset.inter_subset_right
        _ ≤ T + T := (Finset.card_union_le _ _).trans (Nat.add_le_add
              (R.machine.card_queries_le _ _ _)
              (by by_cases h : 0 < L₀ <;> simp [h, R.machine.card_queries_le]))
        _ = 2 * T := by omega
    have hL2 : 2 ≤ L₀ := by
      obtain ⟨x₁, hx₁len, hx₁par⟩ := exists_mem_PARITY (show 1 ≤ n by omega)
      have hpar' :=
        (insertZerosFinset_mem_PARITY_iff x₁ (S := Q_len) (totLen := 2 * n)
          Finset.inter_subset_left (by omega)).2 hx₁par
      have hmem := (R.mem_iff (insertZerosFinset x₁ Q_len (2 * n))).1 hpar'
      have hout := outLen_insertZerosFinset_eq R (2 * n) Q_len x₁ Subset.rfl
      simpa [mem_MCSPBinary_iff, hout] using hmem.1
    set P := prefixPow2 L₀
    have hPlt : P < L₀ := prefixPow2_lt hL2
    -- Next show `((R(z₀)).drop P).head? = some true` by fixing `{L₀, L₀ - 1, P}`
    have hhead_true :
        ((R.machine.outputWord (listOracle z₀) [] w T L₀).drop P).head? = some true := by
      set Q3 := Q_len ∪
        ((Finset.range (2 * n)) ∩ R.machine.queries (listOracle z₀) (fixedBits w P) T)
      have hQ3_card : Q3.card ≤ 3 * T := by
        calc Q3.card
            ≤ Q_len.card + ((Finset.range (2 * n)) ∩
                R.machine.queries (listOracle z₀) (fixedBits w P) T).card :=
                  Finset.card_union_le _ _
          _ ≤ 2 * T + T := Nat.add_le_add hQlen_card
                ((Finset.card_le_card Finset.inter_subset_right).trans
                  (R.machine.card_queries_le _ _ _))
          _ = 3 * T := by omega
      obtain ⟨x₁, hx₁len, hx₁par⟩ := exists_mem_PARITY (show 1 ≤ n by omega)
      have hpar' :=
        (insertZerosFinset_mem_PARITY_iff x₁ (S := Q3) (totLen := 2 * n)
          (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
          (by omega)).2 hx₁par
      have hmem := (R.mem_iff (insertZerosFinset x₁ Q3 (2 * n))).1 hpar'
      have hout := outLen_insertZerosFinset_eq R (2 * n) Q3 x₁ Finset.subset_union_left
      have hrunP := run_insertZerosFinset_eq_zero R.machine (2 * n) T (fixedBits w P) Q3 x₁
        Finset.subset_union_right
      have hbit_eq :
          (R.machine.outputWord (listOracle (insertZerosFinset x₁ Q3 (2 * n))) [] w T L₀)[P]? =
          (R.machine.outputWord (listOracle z₀) [] w T L₀)[P]? := by
        simp [RATM.outputWord_eq_ofFn, hPlt, hrunP, z₀]
      have hhead_x1 :
          ((R.machine.outputWord (listOracle (insertZerosFinset x₁ Q3 (2 * n))) [] w T L₀).drop
            P).head? = some true := by
        rw [length_insertZerosFinset, hout] at hmem
        simpa only [RATM.length_outputWord] using hmem.2.1
      rw [List.head?_drop] at hhead_x1 ⊢
      rwa [← hbit_eq]
    -- Bound `k = msbNat ((R(z₀)).drop P)` and `kLen = L₀ - P`
    set kBits := (R.machine.outputWord (listOracle z₀) [] w T L₀).drop P
    set k := msbNat kBits
    have hk_le_pf : k ≤
        C_M * (T * (Nat.clog 2 (T + 2) + Nat.clog 2 (2 * n + 2) + 1) + 1) + 19 * w + 5 := by
      have hz0_not : z₀ ∉ PARITY := replicate_false_notMem_PARITY (2 * n)
      have hz0_not_mcsp : R.machine.outputWord (listOracle z₀) [] w T L₀ ∉ MCSPBinary := by
        have h := R.mem_iff z₀
        simp only [z₀, List.length_replicate] at h
        exact fun hm => hz0_not (h.2 hm)
      have hcc_gt : k < stringCC ((R.machine.outputWord (listOracle z₀) [] w T L₀).take P) := by
        by_contra hle; push Not at hle
        exact hz0_not_mcsp ⟨by simpa using hL2,
          by simpa only [P, RATM.length_outputWord] using hhead_true,
          by simpa [k, kBits, P] using hle⟩
      have hLw : L₀ ≤ 2 ^ w :=
        (lt_of_le_of_lt (by simpa [z₀] using R.outLen_le z₀)
          (le_two_pow_indexWidth R.polyExp_pos)).le
      have hpf := hCC (2 * n) T w L₀ P [] hLw hPlt.le
      dsimp only [z₀] at hcc_gt
      omega
    -- Bound `log k` and the depth-3 exponent via `exponent_bound_det`
    have hF_lin : F ≤ 2 * (n + 2) := by
      have hfl := floor_rpow_le_linear (by linarith : δ < 1) 2 n (by omega)
      dsimp only [F]; omega
    have hw_le : w ≤ 2 * R.polyExp * cl := by
      simp only [w, wfn, indexWidth_eq]; exact Nat.mul_le_mul_left _ (clog_two_two_mul_add_two_le n)
    have hℓ_le : Nat.clog 2 P ≤ w := by
      refine (Nat.clog_le_iff_le_pow (by norm_num)).2 ?_
      exact hPlt.le.trans (lt_of_le_of_lt (by simpa [z₀] using R.outLen_le z₀)
        (le_two_pow_indexWidth R.polyExp_pos)).le
    have hT_le_F : T ≤ R.timeConst * F := by
      dsimp only [T, Tfn, F]; rw [Nat.mul_add, mul_one]
    have ⟨hlogk, hE_bd⟩ := exponent_bound_det C_M R.polyExp R.timeConst n F k T w (Nat.clog 2 P)
      hn2 hF_lin hF_ge1 hw_le hℓ_le hT_le_F hk_le_pf
    have hkLen_le : L₀ - P ≤ (C_logk + 3) * cl := by
      have hlen_kb : kBits.length = L₀ - P := by simp [kBits]
      have hpow_le : 2 ^ (L₀ - P - 1) ≤ k := by
        simpa [hlen_kb, k] using two_pow_le_msbNat_of_head?_true hhead_true
      have hlt_pow : L₀ - P - 1 ≤ Nat.clog 2 (Nat.clog 2 P + k + 2) := by
        by_contra hgt; push Not at hgt
        have h1 : Nat.clog 2 P + k + 2 ≤ 2 ^ Nat.clog 2 (Nat.clog 2 P + k + 2) :=
          Nat.le_pow_clog (by norm_num) _
        have h2 : 2 ^ Nat.clog 2 (Nat.clog 2 P + k + 2) < 2 ^ (L₀ - P - 1) :=
          Nat.pow_lt_pow_right (by norm_num) hgt
        omega
      have hlogk' : Nat.clog 2 (Nat.clog 2 P + k + 2) + 2 ≤ (C_logk + 2) * cl := hlogk
      have hstep : (C_logk + 2) * cl ≤ (C_logk + 3) * cl :=
        Nat.mul_le_mul_right cl (Nat.le_succ _)
      omega
    -- Fix all queries for `{L₀, L₀ - 1}` and every index `i ∈ [P, L₀)`
    set Q_k : Finset ℕ := (Finset.Ico P L₀).biUnion fun i =>
      (Finset.range (2 * n)) ∩ R.machine.queries (listOracle z₀) (fixedBits w i) T
    set Q_all : Finset ℕ := Q_len ∪ Q_k
    have hQall_card : Q_all.card ≤ n := by
      have hQk_card : Q_k.card ≤ (L₀ - P) * T := by
        calc Q_k.card
            ≤ ∑ i ∈ Finset.Ico P L₀,
                ((Finset.range (2 * n)) ∩ R.machine.queries (listOracle z₀)
                  (fixedBits w i) T).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _i ∈ Finset.Ico P L₀, T := Finset.sum_le_sum fun i _ =>
                (Finset.card_le_card Finset.inter_subset_right).trans
                  (R.machine.card_queries_le _ _ _)
          _ = (L₀ - P) * T := by simp
      have hsum : Q_all.card ≤ (2 + (L₀ - P)) * T := by
        calc Q_all.card ≤ Q_len.card + Q_k.card := Finset.card_union_le _ _
          _ ≤ 2 * T + (L₀ - P) * T := Nat.add_le_add hQlen_card hQk_card
          _ = (2 + (L₀ - P)) * T := by ring
      have hcoef : 2 + (L₀ - P) ≤ (C_logk + 5) * cl := by
        calc 2 + (L₀ - P) ≤ 2 * cl + (C_logk + 3) * cl := by omega
          _ = (C_logk + 5) * cl := by ring
      exact hsum.trans ((Nat.mul_le_mul_right T hcoef).trans hSbound)
    have hiff : ∀ x : BitString n,
        PARITY.slice n x =
          decide (stringCC ((R.machine.outputWord
            (listOracle (insertZerosFinset (List.ofFn x) Q_all (2 * n))) [] w T L₀).take P) ≤
              k) := by
      intro x
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      have hslice : PARITY.slice n x = true ↔ List.ofFn x ∈ PARITY := by simp [Language.slice]
      rw [hslice,
        ← insertZerosFinset_mem_PARITY_iff (List.ofFn x) (S := Q_all) (totLen := 2 * n)
          (Finset.union_subset Finset.inter_subset_left
            (Finset.biUnion_subset.2 fun _ _ => Finset.inter_subset_left))
          (by simp; omega),
        R.mem_iff]
      have hout := outLen_insertZerosFinset_eq R (2 * n) Q_all (List.ofFn x)
        Finset.subset_union_left
      have hdrop_eq :
          (R.machine.outputWord (listOracle (insertZerosFinset (List.ofFn x) Q_all (2 * n)))
              [] w T L₀).drop P = kBits := by
        apply List.ext_getElem
        · simp [kBits]
        · intro j hj1 hj2
          have hj_lt : P + j < L₀ := by simp at hj1; omega
          have hmem_Ico : P + j ∈ Finset.Ico P L₀ := Finset.mem_Ico.2 ⟨by omega, hj_lt⟩
          have hrunj := run_insertZerosFinset_eq_zero R.machine (2 * n) T (fixedBits w (P + j))
            Q_all (List.ofFn x)
            (fun a ha => Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨P + j, hmem_Ico, ha⟩))
          simp [kBits, RATM.outputWord_eq_ofFn, hrunj, z₀]
      rw [length_insertZerosFinset, hout]
      constructor
      · intro h
        have h2 := h.2.2
        simp only [RATM.length_outputWord] at h2
        change stringCC ((R.machine.outputWord
            (listOracle (insertZerosFinset (List.ofFn x) Q_all (2 * n))) [] w T L₀).take P) ≤
          msbNat ((R.machine.outputWord
            (listOracle (insertZerosFinset (List.ofFn x) Q_all (2 * n))) [] w T L₀).drop P) at h2
        rwa [hdrop_eq] at h2
      · intro h
        refine ⟨by simpa only [RATM.length_outputWord] using hL2, ?_, ?_⟩
        · have h1 : ((R.machine.outputWord
              (listOracle (insertZerosFinset (List.ofFn x) Q_all (2 * n))) [] w T L₀).drop
              P).head? = some true := by rwa [hdrop_eq]
          simpa only [RATM.length_outputWord] using h1
        · have h2 : stringCC ((R.machine.outputWord
              (listOracle (insertZerosFinset (List.ofFn x) Q_all (2 * n))) [] w T L₀).take P) ≤
            msbNat ((R.machine.outputWord
              (listOracle (insertZerosFinset (List.ofFn x) Q_all (2 * n))) [] w T L₀).drop P) := by
            rwa [hdrop_eq]
          simpa only [RATM.length_outputWord] using h2
    obtain ⟨C, hC_comp, hC_dep, hC_sz⟩ :=
      depth_three_circuit_of_natural_prefix R n Q_all L₀ k hL2 hiff
    exact ⟨C, hC_comp, hC_dep, hC_sz.trans (Nat.pow_le_pow_right (by norm_num) hE_bd)⟩
  have hs_small : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ((2 ^ Efn n : ℕ) : ℝ) ≤ (2 : ℝ) ^ (ε * (n : ℝ) ^ (((3 - 1 : ℕ) : ℝ)⁻¹)) := by
    intro ε hε
    have hev := eventually_polylog_rpow_le (δ := δ) (α := ((3 - 1 : ℕ) : ℝ)⁻¹)
      (by norm_num; linarith) (by norm_num) A_E B_E 2 2 hε
    filter_upwards [hev] with n hn
    have hE_le : (Efn n : ℝ) ≤ ε * (n : ℝ) ^ (((3 - 1 : ℕ) : ℝ)⁻¹) := by
      have hcast : (Efn n : ℝ) =
          (A_E : ℝ) * ((⌊((2 * n : ℕ) : ℝ) ^ δ⌋₊ : ℝ) + 1) *
            ((Nat.clog 2 (n + 2) : ℝ) + 1) ^ 2 + (B_E : ℝ) := by
        simp only [Efn]; push_cast; rfl
      rw [hcast]; exact hn
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hE_le
  exact not_frequently_subexp_ac0_parity 3 (by norm_num) (fun n => 2 ^ Efn n) hs_small
    hbuild.frequently

/-- **Theorem 1.3** (`AC0[2]` non-hardness, unary encoding): for every `δ < 1 / 2`, `MCSPUnary`
is not `AC0[2]`-hard under deterministic `TIME(n ^ δ)` reductions. -/
theorem theorem_1_3_not_ac0mod2_hard_unary {δ : ℝ} (hδ : δ < 1 / 2) :
    ¬ (∀ L ∈ AC0Mod 2, IsTimeReduction (fun n => ⌊(n : ℝ) ^ δ⌋₊) L MCSPUnary) :=
  fun h => theorem_1_3_no_subpoly_parity_reduction hδ (h PARITY PARITY_mem_AC0Mod_two)

/-- **Theorem 1.3** (`AC0[2]` non-hardness, binary encoding): for every `δ < 1 / 2`, `MCSPBinary`
is not `AC0[2]`-hard under deterministic `TIME(n ^ δ)` reductions. -/
theorem theorem_1_3_not_ac0mod2_hard_binary {δ : ℝ} (hδ : δ < 1 / 2) :
    ¬ (∀ L ∈ AC0Mod 2, IsTimeReduction (fun n => ⌊(n : ℝ) ^ δ⌋₊) L MCSPBinary) :=
  fun h => theorem_1_3_no_subpoly_parity_reduction_binary hδ (h PARITY PARITY_mem_AC0Mod_two)

end Papers.toc_v013a004
