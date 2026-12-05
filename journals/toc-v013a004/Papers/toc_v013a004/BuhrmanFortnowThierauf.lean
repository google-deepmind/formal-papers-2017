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
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.Space
import Papers.toc_v013a004.HonestProverPSPACE
import CslibFrontier.Computability.Circuit.Boolean.Advice
import CslibFrontier.Computability.Circuit.Boolean.NaturalProof
import CslibFrontier.Computability.Complexity.Classes.IP.TQBF
import CslibFrontier.Computability.Complexity.Classes.Inclusions
import CslibFrontier.Computability.Complexity.Classes.PH
import CslibFrontier.Computability.Complexity.Classes.Space.TQBF
import CslibFrontier.Computability.MCSP.NP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString.Cut
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Prime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Search
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Probabilistic.PPT
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Languages.Probabilistic.Oracle.Run
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.BitString
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Buhrman–Fortnow–Thierauf Theorem: `MAEXP ⊄ P/poly` (Section 4.3)

Proves the two classical complexity-theoretic ingredients invoked in Section 4.3 of Murray and
Williams (2017) on standard Lean axioms:

* **Babai–Fortnow–Lund collapse** (`PSPACE ⊆ P/poly → PSPACE ⊆ MA`): if `PSPACE ⊆ P/poly`, then the
  honest prover bit language `honestBitLang ∈ PSPACE` has polynomial-size circuits; Merlin sends the
  corresponding advice string to Arthur, who simulates Shamir/Shen's `TQBF` verifier against the
  advice-driven prover.
* **Buhrman–Fortnow–Thierauf (1998)** (`MAEXP ⊄ P/poly`): if `MAEXP ⊆ P/poly`, then
  `PSPACE ⊆ EXP ⊆ MAEXP ⊆ P/poly`, so `PSPACE ⊆ MA`. Diagonalizing against circuits of size
  `2 ^ n / (5 * n)` produces a language `expDiagLang ∉ P/poly` whose exponentially padded version
  lies in `Σ₃ ⊆ PSPACE ⊆ MA`, which unpads back into `MATIME(2 ^ n ^ 2) ⊆ MAEXP ⊆ P/poly`,
  a contradiction.

## Main results

* `Papers.«toc-v013a004».PSPACE_subset_MA_of_PSPACE_subset_PPoly`: if `PSPACE encBits ⊆ PPolyOn
  encBits`, then `PSPACE enc ⊆ MA enc` for every encoding `enc`.
* `Papers.«toc-v013a004».EXP_subset_MAEXP`: `EXP enc ⊆ MAEXP enc`.
* `Papers.«toc-v013a004».not_MAEXP_subset_PPoly`: `¬ (MAEXP encBits ⊆ PPolyOn encBits)`.
-/

public section

namespace Papers.toc_v013a004

open Cslib Cslib.Logic.PL Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Cslib.Complexity.QBFProtocol Cslib.Complexity.QBFProtocol.Machine Cslib.Probability
open Cslib.ProbOracleComp
open Turing Turing.MultiTapeTM Polynomial Filter
open scoped ENNReal

/-! ### Part 1: `PSPACE ⊆ P/poly → PSPACE ⊆ MA` -/

/-- Padding a reply word with trailing `false` bits up to `replyLimit p D` does not change
`decodeReply p D`. -/
private theorem decodeReply_pad_false (p D : ℕ) {w : List Bool} (hw : w.length ≤ replyLimit p D) :
    decodeReply p D (w ++ List.replicate (replyLimit p D - w.length) false) =
      decodeReply p D (w.take (replyLimit p D)) := by
  rw [List.take_of_length_le hw]
  unfold decodeReply BitString.listRows
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun i hi => ?_
  have hi_lt : i < D + 1 := List.mem_range.1 hi
  dsimp only [Function.comp_apply]
  congr 2
  apply List.ext_getElem (by simp)
  intro k hk1 hk2
  simp only [BitString.length_listRow] at hk1
  simp only [BitString.listRow, List.getElem_take, List.getElem_append, List.length_drop,
    List.getElem_drop, List.getElem_replicate]
  by_cases h1 : i * width p + k < w.length
  · have hlt1 :
        k < (w ++ List.replicate (replyLimit p D - w.length) false).length - i * width p := by
      simp only [List.length_append, List.length_replicate]
      omega
    have hlt2 : k < w.length - i * width p := by omega
    simp only [hlt1, hlt2, ↓reduceDIte, h1]
  · have hlt2 : ¬ (k < w.length - i * width p) := by omega
    simp only [hlt2, h1, ↓reduceDIte]
    split_ifs <;> rfl

/-- Variant of `QBFProtocol.run_verifyAt_of_agreesAt` tracking the token-suffix invariant
`e.tokens ++ rest <:+ I_toks` and degree bound `e.maxRoundDegree ≤ D`. -/
private theorem run_verifyAt_of_agreesAt_suffix {F : Type} [CommRing F] [DecidableEq F]
    (sampler : ProbComp F) (D : ℕ) (f : QueryAt F → List F) (xs : List ℕ)
    (I_toks : List (ArithQBF.Kind × ℕ))
    (hf : ∀ q : QueryAt F, (∀ w ∈ q.formula.vars, w ∈ xs) →
      q.formula.maxRoundDegree ≤ D → q.formula.tokens ++ q.rest <:+ I_toks →
      AgreesAt D (f q) q.formula q.point)
    (e : ArithQBF ℕ) (he : ∀ w ∈ e.vars, w ∈ xs) (hD : e.maxRoundDegree ≤ D)
    (rest : List (ArithQBF.Kind × ℕ)) (hsuf : e.tokens ++ rest <:+ I_toks)
    (r : ℕ → F) (s : Unit) :
    runWith (fun q s => PMF.pure (f q, s)) (verifyAt sampler D e rest r (e.eval r)) s =
      PMF.pure (true, s) := by
  induction e generalizing rest r with
  | var _ | top | bot =>
    simp only [verifyAt, ArithQBF.eval_var, ArithQBF.eval_top, ArithQBF.eval_bot, decide_true,
      ProbOracleComp.runWith_pure]
  | not e ih =>
    have hsuf' : e.tokens ++ rest <:+ I_toks := by
      rw [ArithQBF.tokens, List.cons_append] at hsuf
      exact (List.suffix_cons (.not, 0) (e.tokens ++ rest)).trans hsuf
    rw [verifyAt, ArithQBF.eval_not, sub_sub_cancel, ih he hD rest hsuf']
  | bin o e₁ e₂ ih₁ ih₂ =>
    have hD' := hD
    rw [ArithQBF.maxRoundDegree, max_le_iff] at hD'
    have he₁ : ∀ w ∈ e₁.vars, w ∈ xs := fun w hw => he w (List.mem_append_left _ hw)
    have he₂ : ∀ w ∈ e₂.vars, w ∈ xs := fun w hw => he w (List.mem_append_right _ hw)
    have hsuf₁ : e₁.tokens ++ (e₂.tokens ++ rest) <:+ I_toks := by
      rw [← List.append_assoc]
      cases o <;> exact (List.suffix_cons _ _).trans hsuf
    have hsuf₂ : e₂.tokens ++ rest <:+ I_toks :=
      (List.suffix_append e₁.tokens (e₂.tokens ++ rest)).trans hsuf₁
    obtain ⟨h₁, h₂⟩ := hf ⟨.bin o e₁ e₂, rest, r⟩ he hD hsuf
    rw [verifyAt, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
    simp only [PMF.pure_bind, h₁, h₂, ArithQBF.eval_bin, ↓reduceIte]
    rw [ProbOracleComp.runWith_bind, ih₁ he₁ hD'.1 _ hsuf₁, PMF.pure_bind]
    exact ih₂ he₂ hD'.2 rest hsuf₂ r
  | op o v e ih =>
    have hD' := hD
    rw [ArithQBF.maxRoundDegree, max_le_iff] at hD'
    have he' : ∀ w ∈ e.vars, w ∈ xs := fun w hw => he w (List.mem_cons_of_mem v hw)
    have hsuf' : e.tokens ++ rest <:+ I_toks := by
      cases o <;> exact (List.suffix_cons _ _).trans hsuf
    have hlist : (f ⟨.op o v e, rest, r⟩).take (D + 1) = coeffsBelow (e.restrict r v) (D + 1) :=
      hf ⟨.op o v e, rest, r⟩ he hD hsuf
    rw [verifyAt, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
    have hval (z : F) : evalCoeffList z (coeffsBelow (e.restrict r v) (D + 1)) =
        e.eval (Function.update r v z) := by
      rw [← eval_ofCoeffList, ofCoeffList_coeffsBelow (Nat.lt_succ_of_le
        ((e.natDegree_restrict_le r v).trans hD'.1)), ArithQBF.eval_restrict]
    simp only [PMF.pure_bind, hlist, hval, ArithQBF.eval_op, ↓reduceIte]
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map]
    simp only [Function.comp_def, ih he' hD'.2 rest hsuf']
    exact PMF.bind_const _ _

/-- Upper bound on the encoded length of any `ArithQBF.Kind`. -/
private def maxArithKindLen : ℕ :=
  (FinEnum.toList ArithQBF.Kind).foldl (fun m k => max m (encFinEnum ArithQBF.Kind k).length) 0

private theorem length_encArithKind_le (k : ArithQBF.Kind) :
    (encFinEnum ArithQBF.Kind k).length ≤ maxArithKindLen := by
  have hgen : ∀ (l : List ArithQBF.Kind) (acc : ℕ),
      (∀ x ∈ l, (encFinEnum ArithQBF.Kind x).length ≤
        l.foldl (fun m y => max m (encFinEnum ArithQBF.Kind y).length) acc) ∧
      acc ≤ l.foldl (fun m y => max m (encFinEnum ArithQBF.Kind y).length) acc := by
    intro l
    induction l with
    | nil => intro acc; exact ⟨fun _ h => by simp at h, le_rfl⟩
    | cons a as ih =>
      intro acc
      obtain ⟨h1, h2⟩ := ih (max acc (encFinEnum ArithQBF.Kind a).length)
      refine ⟨fun x hx => ?_, (le_max_left _ _).trans h2⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact (le_max_right _ _).trans h2
      · exact h1 x hx
  exact (hgen _ 0).1 k (FinEnum.mem_toList k)

private theorem length_encNat_le_of_mem_linVars {ψ : QBF ℕ} {v : ℕ} (hv : v ∈ linVars ψ) :
    (encNat v).length ≤ (encQBF ψ).length := by
  unfold linVars at hv
  rcases List.mem_map.1 hv with ⟨t, ht, rfl⟩
  have hsub : List.Sublist [t] ψ.tokens := List.singleton_sublist.2 ht
  have hlen := length_encList_sublist TQBF.encToken hsub
  rw [encList_cons, encList_nil, List.append_nil, length_frame, TQBF.encToken, length_encPair]
    at hlen
  rw [encQBF_apply]
  dsimp only [TQBF.encToken]
  omega

private theorem mem_linVars_of_mem_vars (ψ : QBF ℕ) {w : ℕ} (h : w ∈ ψ.vars) :
    w ∈ linVars ψ := by
  unfold linVars
  induction ψ with
  | var u => simp_all [QBF.vars, QBF.tokens]
  | top | bot => simp_all [QBF.vars]
  | not φ ih => exact List.mem_cons_of_mem _ (ih h)
  | and φ χ ihφ ihχ | or φ χ ihφ ihχ =>
    simpa only [QBF.tokens, List.map_cons, List.map_append, List.mem_cons,
      List.mem_append] using Or.inr ((List.mem_append.1 h).imp ihφ ihχ)
  | ex u φ ih | all u φ ih =>
    simpa only [QBF.tokens, List.map_cons, List.mem_cons] using
      (List.mem_cons.1 h).imp id ih

/-- Polynomial bounding the bitlength of every reachable query
`encPair encQBF (encPair encBits encUnary) (ψ, (queryMessage (loopInput ψ) q, idx))`. -/
private noncomputable def queryLenPoly : Polynomial ℕ :=
  let C := 2 * maxArithKindLen + 1
  let X := Polynomial.X
  let modPoly := Polynomial.C 24 * X ^ 2 * (X + 1)
  let tokPoly := X * (X + 1) * (Polynomial.C (2 * C + 1) + Polynomial.C 2 * X)
  let ptPoly := X * (Polynomial.C 4 * X + Polynomial.C 3 + Polynomial.C 2 * modPoly)
  let msgPoly := Polynomial.C 2 * tokPoly + 1 + ptPoly
  let limPoly := (Polynomial.C 2 * X + 1) * (modPoly + 1)
  Polynomial.C 2 * X + 1 + (Polynomial.C 2 * msgPoly + 1 + limPoly)

private theorem length_rawQuery_le (ψ : QBF ℕ) (q : QueryAt (ZMod (loopInput ψ).modulus))
    (hsuf : q.formula.tokens ++ q.rest <:+ (loopInput ψ).tokens)
    {idx : ℕ} (hidx : idx < replyLimit (loopInput ψ).modulus (loopInput ψ).degree) :
    (encPair encQBF (encPair encBits encUnary)
      (ψ, (queryMessage (loopInput ψ) q, idx))).length ≤ queryLenPoly.eval (encQBF ψ).length := by
  set n := (encQBF ψ).length
  set k := ψ.tokens.length
  have hk_le : k ≤ n := by
    have := three_mul_length_tokens_le ψ; omega
  have hmod_le : (loopInput ψ).modulus ≤ 24 * n ^ 2 * (n + 1) := by
    have hp_eq : (loopInput ψ).modulus = QBFProtocol.modulus ψ :=
      Nat.sub_add_cancel (prime_modulus ψ).1.one_lt.le
    rw [hp_eq]
    have h1 : QBFProtocol.modulus ψ ≤ 2 * primeBound ψ := Nat.findGreatest_le _
    dsimp only [primeBound] at h1
    have h2 : 12 * k ^ 2 * (k + 1) ≤ 12 * n ^ 2 * (n + 1) := by gcongr
    calc QBFProtocol.modulus ψ
        ≤ 2 * (12 * k ^ 2 * (k + 1)) := h1
      _ ≤ 2 * (12 * n ^ 2 * (n + 1)) := Nat.mul_le_mul_left 2 h2
      _ = 24 * n ^ 2 * (n + 1) := by ring
  have hdeg_le : (loopInput ψ).degree ≤ 2 * n := by
    dsimp only [loopInput, degreeBound]; omega
  have hlim_le : replyLimit (loopInput ψ).modulus (loopInput ψ).degree ≤
      (2 * n + 1) * (24 * n ^ 2 * (n + 1) + 1) := by
    unfold replyLimit width
    have hw : Nat.log 2 (loopInput ψ).modulus + 1 ≤ (loopInput ψ).modulus + 1 :=
      Nat.add_le_add_right (Nat.log_le_self 2 _) 1
    exact Nat.mul_le_mul (by omega) (hw.trans (by omega))
  have htoks_len : (loopInput ψ).tokens.length ≤ n * (n + 1) := by
    have hflat : (loopInput ψ).tokens.length ≤ ψ.tokens.length * (k + 1) := by
      change (ψ.tokens.flatMap (QBF.expandToken (linVars ψ))).length ≤ _
      have hgen : ∀ l : List (QBF.Kind × ℕ),
          (l.flatMap (QBF.expandToken (linVars ψ))).length ≤ l.length * (k + 1) := by
        intro l
        induction l with
        | nil => simp
        | cons t ts ih =>
          rw [List.flatMap_cons, List.length_append, List.length_cons]
          have ht : (QBF.expandToken (linVars ψ) t).length ≤ k + 1 := by
            unfold QBF.expandToken linVars
            cases t.1.isQuantifier <;> simp [k]
          have : (ts.length + 1) * (k + 1) = ts.length * (k + 1) + (k + 1) := by ring
          omega
      exact hgen ψ.tokens
    exact hflat.trans (Nat.mul_le_mul hk_le (by omega))
  have htok_mem : ∀ t ∈ (loopInput ψ).tokens,
      (encArithToken t).length ≤ 2 * maxArithKindLen + 1 + n := by
    intro t ht
    have hv_mem : t.2 ∈ linVars ψ := by
      change t ∈ ψ.tokens.flatMap (QBF.expandToken (linVars ψ)) at ht
      rcases List.mem_flatMap.1 ht with ⟨u, hu, htu⟩
      unfold QBF.expandToken at htu
      simp only [List.mem_append, List.mem_singleton] at htu
      rcases htu with hlin | rfl
      · cases hq : u.1.isQuantifier
        · simp [hq] at hlin
        · simp only [hq, ↓reduceIte, List.mem_map] at hlin
          rcases hlin with ⟨x, hx, rfl⟩
          exact hx
      · exact List.mem_map.2 ⟨u, hu, rfl⟩
    rw [encArithToken, length_encPair]
    have h1 := length_encArithKind_le t.1
    have h2 := length_encNat_le_of_mem_linVars hv_mem
    omega
  have hlist_tok : (encList encArithToken (q.formula.tokens ++ q.rest)).length ≤
      n * (n + 1) * (2 * (2 * maxArithKindLen + 1) + 1 + 2 * n) := by
    refine (length_encList_sublist encArithToken hsuf.sublist).trans ?_
    refine (length_encList_le encArithToken (loopInput ψ).tokens htok_mem).trans ?_
    have : 2 * (2 * maxArithKindLen + 1 + n) + 1 =
        2 * (2 * maxArithKindLen + 1) + 1 + 2 * n := by ring
    rw [this]
    exact Nat.mul_le_mul_right _ htoks_len
  have hpt_le : (encPt (canonPt (loopInput ψ).xs q.point)).length ≤
      n * (4 * n + 3 + 2 * (24 * n ^ 2 * (n + 1))) := by
    have hmem : ∀ p ∈ canonPt (loopInput ψ).xs q.point,
        (encPair encNat encUnary p).length ≤ 2 * n + 1 + 24 * n ^ 2 * (n + 1) := by
      intro p hp
      rcases List.mem_map.1 hp with ⟨v, hv, rfl⟩
      rw [length_encPair, encUnary_apply, List.length_replicate]
      have h1 := length_encNat_le_of_mem_linVars hv
      have h2 : (q.point v).val ≤ (loopInput ψ).modulus := (ZMod.val_lt _).le
      dsimp only
      omega
    refine (length_encList_le (encPair encNat encUnary) _ hmem).trans ?_
    have hlen_pt : (canonPt (loopInput ψ).xs q.point).length ≤ n := by
      simp only [canonPt, List.length_map, loopInput, linVars]; exact hk_le
    have : 2 * (2 * n + 1 + 24 * n ^ 2 * (n + 1)) + 1 =
        4 * n + 3 + 2 * (24 * n ^ 2 * (n + 1)) := by ring
    rw [this]
    exact Nat.mul_le_mul_right _ hlen_pt
  simp only [length_encPair, encBits_apply, encUnary_apply, List.length_replicate, queryMessage,
    queryLenPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one]
  omega

/-- Deterministic advice-driven reply function for the `TQBF` verifier. -/
private def adviceReply (S W : Polynomial ℕ) (p : QBF ℕ × List Bool) (msg : List Bool) :
    List Bool :=
  let n := (encQBF p.1).length
  let nTok := (frames (encQBF p.1)).length
  let D := 2 * nTok
  let modP := Nat.findGreatest Nat.Prime (2 * (12 * nTok ^ 2 * (nTok + 1)))
  let lim := replyLimit modP D
  (List.range lim).map fun idx =>
    evalAdvice (S.eval n) (W.eval n) p.2
      (encPair encQBF (encPair encBits encUnary) (p.1, (msg, idx)))

private theorem computableInPolyTime_adviceReply (S W : Polynomial ℕ) :
    ComputableInPolyTime
      (fun q : (QBF ℕ × List Bool) × (Unit × List Bool) => adviceReply S W q.1 q.2.2)
      (encPair (encPair encQBF encBits) (encPair (encFinEnum Unit) encBits)) encBits := by
  set encIn := encPair (encPair encQBF encBits) (encPair (encFinEnum Unit) encBits)
  unfold adviceReply
  have hψ : ComputableInPolyTime (fun q : (QBF ℕ × List Bool) × (Unit × List Bool) => q.1.1)
      encIn encQBF := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hadv : ComputableInPolyTime (fun q : (QBF ℕ × List Bool) × (Unit × List Bool) => q.1.2)
      encIn encBits := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hmsg : ComputableInPolyTime (fun q : (QBF ℕ × List Bool) × (Unit × List Bool) => q.2.2)
      encIn encBits := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hψBits : ComputableInPolyTime
      (fun q : (QBF ℕ × List Bool) × (Unit × List Bool) => encQBF q.1.1) encIn encBits :=
    (ComputableInPolyTime.of_eq (encIn := encQBF) (encOut := encBits) fun _ => rfl).comp hψ
  have hn : ComputableInPolyTime
      (fun q : (QBF ℕ × List Bool) × (Unit × List Bool) => (encQBF q.1.1).length)
      encIn encUnary := ComputableInPolyTime.length_bits.comp hψBits
  have hnTok : ComputableInPolyTime
      (fun q : (QBF ℕ × List Bool) × (Unit × List Bool) => (frames (encQBF q.1.1)).length)
      encIn encUnary :=
    (ComputableInPolyTime.length_list encBits).comp (computableInPolyTime_frames.comp hψBits)
  have hD : ComputableInPolyTime
      (fun q : (QBF ℕ × List Bool) × (Unit × List Bool) => 2 * (frames (encQBF q.1.1)).length)
      encIn encUnary := by fun_prop
  have hmod : ComputableInPolyTime
      (fun q : (QBF ℕ × List Bool) × (Unit × List Bool) =>
        Nat.findGreatest Nat.Prime (2 * (12 * (frames (encQBF q.1.1)).length ^ 2 *
          ((frames (encQBF q.1.1)).length + 1))))
      encIn encUnary :=
    ComputableInPolyTime.findGreatest (by fun_prop)
      (ComputableInPolyTime.unary_decide_prime.comp (ComputableInPolyTime.snd _ _))
  have hlim : ComputableInPolyTime
      (fun q : (QBF ℕ × List Bool) × (Unit × List Bool) =>
        replyLimit (Nat.findGreatest Nat.Prime (2 * (12 * (frames (encQBF q.1.1)).length ^ 2 *
          ((frames (encQBF q.1.1)).length + 1)))) (2 * (frames (encQBF q.1.1)).length))
      encIn encUnary := by
    unfold replyLimit
    have hw := computableInPolyTime_width hmod
    fun_prop
  have hbody : ComputableInPolyTime
      (fun r : ((QBF ℕ × List Bool) × (Unit × List Bool)) × ℕ =>
        evalAdvice (S.eval (encQBF r.1.1.1).length) (W.eval (encQBF r.1.1.1).length) r.1.1.2
          (encPair encQBF (encPair encBits encUnary) (r.1.1.1, (r.1.2.2, r.2))))
      (encPair encIn encUnary) encBool := by
    have hq_bits : ComputableInPolyTime
        (fun r : ((QBF ℕ × List Bool) × (Unit × List Bool)) × ℕ =>
          encPair encQBF (encPair encBits encUnary) (r.1.1.1, (r.1.2.2, r.2)))
        (encPair encIn encUnary) encBits :=
      (ComputableInPolyTime.of_eq (encIn := encPair encQBF (encPair encBits encUnary))
        (encOut := encBits) fun _ => rfl).comp
        ((hψ.comp (.fst _ _)).prod ((hmsg.comp (.fst _ _)).prod (.snd _ _)))
    exact computableInPolyTime_evalAdvice_eval S W (hn.comp (.fst _ _))
      (hadv.comp (.fst _ _)) hq_bits
  exact (bits_encList_polyTime encBool).2.comp
    (ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hlim) hbody)

/-- Running a word-oracle verifier against a deterministic oracle `fun req => pure (f req)` has
the exact same acceptance probability as `Complexity.acceptProb` against the stateless prover. -/
private theorem eval_run_pure_eq_acceptProb (prog : WordOracleComp Unit Bool)
    (f : Unit × List Bool → List Bool) :
    let P : Prover Unit := { State := Unit, init := (), respond := fun q s => PMF.pure (f q, s) }
    ProbComp.eval (prog.run fun req => pure (f req)) true = Complexity.acceptProb prog P := by
  intro P
  rw [Complexity.acceptProb, Prover.run_eq_runWith]
  have hread : ProbOracleComp.runWith P.respond prog () =
      (OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle fun q => PMF.pure (f q))
        prog).map (·, ()) := by
    have := ProbOracleComp.runWith_readOnly (fun q (_ : Unit) => PMF.pure (f q)) prog ()
    simpa only [P, PMF.pure_map] using this
  rw [hread, PMF.map_comp, ProbOracleComp.eval_run]
  simp only [Function.comp_def, ProbComp.eval_pure]
  rw [show (fun x : Bool => x) = id from rfl, PMF.map_id, OracleComp.evalWith_eq_interpret]

/-- Converting an `ENNReal` probability lower bound `2 / 3 ≤ card / 2 ^ L` into the `ℕ` inequality
`2 * 2 ^ L ≤ 3 * card`. -/
private theorem nat_two_thirds_of_ennreal {card L : ℕ}
    (h : (2 : ℝ≥0∞) / 3 ≤ (card : ℝ≥0∞) / (2 ^ L : ℕ)) :
    2 * 2 ^ L ≤ 3 * card := by
  have h2ne : ((2 ^ L : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.two_pow_pos L).ne'
  have h2top : ((2 ^ L : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [ENNReal.div_le_iff (by norm_num) (by norm_num),
    mul_comm ((card : ℝ≥0∞) / _), ← mul_div_assoc,
    ENNReal.le_div_iff_mul_le (Or.inl h2ne) (Or.inl h2top)] at h
  exact_mod_cast h

/-- Converting an `ENNReal` upper bound `card / 2 ^ L ≤ 1 / 3` into `3 * card ≤ 2 ^ L`. -/
private theorem nat_one_third_of_ennreal {card L : ℕ}
    (h : (card : ℝ≥0∞) / (2 ^ L : ℕ) ≤ 1 / 3) :
    3 * card ≤ 2 ^ L := by
  have h2ne : ((2 ^ L : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.two_pow_pos L).ne'
  have h2top : ((2 ^ L : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [ENNReal.div_le_iff h2ne h2top, one_div, ← ENNReal.div_eq_inv_mul,
    ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num)),
    mul_comm] at h
  exact_mod_cast h

/-- **Babai–Fortnow–Lund collapse**: if `PSPACE ⊆ P/poly`, then `PSPACE ⊆ MA` for every encoding. -/
theorem PSPACE_subset_MA_of_PSPACE_subset_PPoly
    (hP : PSPACE encBits ⊆ PPolyOn encBits)
    {α : Type} (enc : α ↪ List Bool) :
    PSPACE enc ⊆ MA enc := by
  have hTQBF_MA : TQBF ∈ MA encQBF := by
    have hHonestPPoly : honestBitLang ∈ PPoly := by
      obtain ⟨M, hM, hpre⟩ := hP honestBitLang_mem_PSPACE
      have heq : honestBitLang = M := Set.ext fun x => hpre x
      rwa [heq]
    obtain ⟨S, W, P_adv, α_adv, hα_len, -, hα_eval⟩ :=
      PPoly.exists_evalAdvice hHonestPPoly queryLenPoly
    let prog : QBF ℕ × List Bool → ProbComp Bool :=
      fun p => (QBFProtocol.verifier p.1).run fun req => pure (adviceReply S W p req.2)
    have hprog_ppt : IsPPTOn (encPair encQBF encBits) encBool prog :=
      QBFProtocol.isOraclePPTOn_verifier.isPPTOn_run
        (ComputableInPolyTime.fst encQBF encBits)
        (computableInPolyTime_adviceReply S W).isPPTOn
    obtain ⟨c, d, evaluate, heval_pt, -, heval_law⟩ := hprog_ppt.exists_total_seeded_evaluator
    let p_ma : Polynomial ℕ :=
      Polynomial.C c * (Polynomial.C 2 * Polynomial.X + Polynomial.C 2 + P_adv) ^ d
    let V_ma : QBF ℕ × List Bool → Bool := fun z =>
      let qlen := P_adv.eval (encQBF z.1).length
      evaluate (z.1, z.2.take qlen) (z.2.drop qlen)
    have hV_pt : ComputableInPolyTime V_ma (encPair encQBF encBits) encBool := by
      have hqlen :
          ComputableInPolyTime (fun z : QBF ℕ × List Bool => P_adv.eval (encQBF z.1).length)
          (encPair encQBF encBits) encUnary :=
        ((ComputableInPolyTime.unary_eval P_adv).comp
          (ComputableInPolyTime.encoding_length encQBF)).comp (.fst _ _)
      have htake := ComputableInPolyTime.bitsTakeWithInput (.snd encQBF encBits) hqlen
      have hdrop := ComputableInPolyTime.bitsDropWithInput (.snd encQBF encBits) hqlen
      exact heval_pt.comp (((ComputableInPolyTime.fst encQBF encBits).prod htake).prod hdrop)
    refine ⟨P_adv, p_ma, V_ma, hV_pt, fun ψ => ?_⟩
    set n := (encQBF ψ).length
    have hbudget (y : Fin (P_adv.eval n) → Bool) :
        c * ((encPair encQBF encBits (ψ, List.ofFn y)).length + 1) ^ d ≤ p_ma.eval n := by
      simp only [p_ma, length_encPair, encBits_apply, List.length_ofFn, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X]
      have : 2 * n + 1 + P_adv.eval n + 1 = 2 * n + 2 + P_adv.eval n := by omega
      rw [this]
    have hV_eq (y : Fin (P_adv.eval n) → Bool) (r : Fin (p_ma.eval n) → Bool) :
        V_ma (ψ, List.ofFn y ++ List.ofFn r) = evaluate (ψ, List.ofFn y) (List.ofFn r) := by
      simp only [V_ma, n, List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn]
    have hprob_eq (y : Fin (P_adv.eval n) → Bool) :
        let Py : Prover Unit :=
          { State := Unit, init := (),
            respond := fun req s => PMF.pure (adviceReply S W (ψ, List.ofFn y) req.2, s) }
        Complexity.acceptProb (QBFProtocol.verifier ψ) Py =
          ((Finset.univ.filter fun r : Fin (p_ma.eval n) → Bool =>
            V_ma (ψ, List.ofFn y ++ List.ofFn r) = true).card : ℝ≥0∞) / (2 ^ p_ma.eval n : ℕ) := by
      intro Py
      rw [← eval_run_pure_eq_acceptProb (QBFProtocol.verifier ψ)
          (fun req => adviceReply S W (ψ, List.ofFn y) req.2)]
      change ProbComp.eval (prog (ψ, List.ofFn y)) true = _
      rw [heval_law (ψ, List.ofFn y) (p_ma.eval n) (hbudget y),
        BitString.uniformList_map_apply]
      congr 1
      · congr 2
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hV_eq]
      · simp
    constructor
    · intro hψ
      let y₀ : Fin (P_adv.eval n) → Bool := BitString.ofList (P_adv.eval n) (α_adv n)
      have hy₀ : List.ofFn y₀ = α_adv n := BitString.ofFn_ofList (hα_len n)
      refine ⟨y₀, ?_⟩
      rw [boundedErrorAt_true_iff]
      let Py₀ : Prover Unit :=
        { State := Unit, init := (),
          respond := fun req s => PMF.pure (adviceReply S W (ψ, List.ofFn y₀) req.2, s) }
      have hacc1 : Complexity.acceptProb (QBFProtocol.verifier ψ) Py₀ = 1 := by
        rw [QBFProtocol.acceptProb_verifier_eq ψ hψ.1 Py₀]
        set f : QueryAt (ZMod (loopInput ψ).modulus) → List (ZMod (loopInput ψ).modulus) :=
          fun q => decodeTyped (loopInput ψ)
            (adviceReply S W (ψ, α_adv n) (queryMessage (loopInput ψ) q))
        have htyped : typedRespond (loopInput ψ) Py₀.respond = fun q s => PMF.pure (f q, s) := by
          funext q s
          simp [typedRespond, Py₀, hy₀, f, PMF.pure_map]
        have hf_agrees : ∀ q : QueryAt (ZMod (loopInput ψ).modulus),
            (∀ w ∈ q.formula.vars, w ∈ (loopInput ψ).xs) →
            q.formula.maxRoundDegree ≤ (loopInput ψ).degree →
            q.formula.tokens ++ q.rest <:+ (loopInput ψ).tokens →
            AgreesAt (loopInput ψ).degree (f q) q.formula q.point := by
          intro q hvars hdeg hsuf
          have hp_eq : (loopInput ψ).modulus = QBFProtocol.modulus ψ :=
            Nat.sub_add_cancel (prime_modulus ψ).1.one_lt.le
          have hfr : (frames (encQBF ψ)).length = ψ.tokens.length := by
            rw [encQBF_apply, frames_encList, List.length_map]
          have hlim_eq :
              replyLimit (Nat.findGreatest Nat.Prime (2 * (12 * (frames (encQBF ψ)).length ^ 2 *
                ((frames (encQBF ψ)).length + 1)))) (2 * (frames (encQBF ψ)).length) =
              replyLimit (loopInput ψ).modulus (loopInput ψ).degree := by
            rw [hfr, hp_eq]; rfl
          set w0 := encodeReply (loopInput ψ).modulus
            ((honestReplyAt (loopInput ψ).degree q.formula q.point).map ZMod.val)
          have hw0_len : w0.length ≤ replyLimit (loopInput ψ).modulus (loopInput ψ).degree := by
            have hlen := length_honestReplyRaw_le ψ q hvars hdeg 0
            dsimp only at hlen
            rwa [honestReplyRaw_eq_encodeReply ψ q hvars hdeg 0] at hlen
          have hrep_eq : adviceReply S W (ψ, α_adv n) (queryMessage (loopInput ψ) q) =
              w0 ++ List.replicate
                (replyLimit (loopInput ψ).modulus (loopInput ψ).degree - w0.length) false := by
            apply List.ext_getElem
            · simp only [adviceReply, List.length_map, List.length_range, List.length_append,
                List.length_replicate, hlim_eq]
              omega
            · intro idx h1 h2
              have hidx : idx < replyLimit (loopInput ψ).modulus (loopInput ψ).degree := by
                simpa only [adviceReply, List.length_map, List.length_range, hlim_eq] using h1
              simp only [adviceReply, List.getElem_map, List.getElem_range]
              set raw := encPair encQBF (encPair encBits encUnary)
                (ψ, (queryMessage (loopInput ψ) q, idx))
              have hraw_len : raw.length ≤ queryLenPoly.eval n :=
                length_rawQuery_le ψ q hsuf hidx
              have heval_bit : evalAdvice (S.eval n) (W.eval n) (α_adv n) raw =
                  w0.getD idx false := by
                have hbit : evalAdvice (S.eval n) (W.eval n) (α_adv n) raw = true ↔
                    honestBitRaw raw = true :=
                  (hα_eval n raw hraw_len).trans (mem_honestBitLang_iff raw)
                rw [Bool.eq_iff_iff, hbit, honestBitRaw_enc,
                  honestReplyRaw_eq_encodeReply ψ q hvars hdeg idx]
              rw [heval_bit]
              by_cases hlt : idx < w0.length
              · rw [List.getElem_append_left hlt, List.getD_eq_getElem _ _ hlt]
              · rw [List.getElem_append_right (not_lt.1 hlt), List.getElem_replicate,
                  List.getD_eq_default _ _ (not_lt.1 hlt)]
          have hdec_eq : f q =
              ((List.range ((loopInput ψ).degree + 1)).map fun i =>
                ((honestReplyAt (loopInput ψ).degree q.formula q.point).map ZMod.val).getD i 0).map
                Nat.cast := by
            have hdeg_pos : 1 ≤ (loopInput ψ).degree :=
              Nat.succ_le_of_lt (Nat.mul_pos zero_lt_two
                (List.length_pos_of_ne_nil (QBF.tokens_ne_nil ψ)))
            have hlen_hr : (honestReplyAt (loopInput ψ).degree q.formula q.point).length ≤
                (loopInput ψ).degree + 1 := by
              cases q.formula <;> simp only [honestReplyAt, length_coeffsBelow, List.length_cons,
                List.length_nil] <;> omega
            dsimp only [f, decodeTyped]
            rw [hrep_eq, List.take_of_length_le (by simp; omega),
              decodeReply_pad_false _ _ hw0_len, decodeReply_encodeReply]
            · exact fun _ ha => Exists.elim (List.mem_map.1 ha) fun b hb => hb.2 ▸ ZMod.val_lt b
            · simpa only [List.length_map] using hlen_hr
          have hlen_fq : (f q).length = (loopInput ψ).degree + 1 := by
            rw [hdec_eq, List.length_map, List.length_map, List.length_range]
          have hget_fq (i : ℕ) : (f q).getD i 0 =
              (honestReplyAt (loopInput ψ).degree q.formula q.point).getD i 0 := by
            have hdeg_pos : 1 ≤ (loopInput ψ).degree :=
              Nat.succ_le_of_lt (Nat.mul_pos zero_lt_two
                (List.length_pos_of_ne_nil (QBF.tokens_ne_nil ψ)))
            have hlen_hr : (honestReplyAt (loopInput ψ).degree q.formula q.point).length ≤
                (loopInput ψ).degree + 1 := by
              cases q.formula <;> simp only [honestReplyAt, length_coeffsBelow, List.length_cons,
                List.length_nil] <;> omega
            rw [hdec_eq]
            by_cases hi : i < (loopInput ψ).degree + 1
            · rw [List.getD_eq_getElem _ _ (by simp [hi])]
              simp only [List.getElem_map, List.getElem_range]
              rw [← Nat.cast_zero (R := ZMod (loopInput ψ).modulus),
                ← List.getD_map (f := (Nat.cast : ℕ → ZMod (loopInput ψ).modulus)), List.map_map]
              simp [Function.comp_def]
            · rw [List.getD_eq_default _ _ (by simp; omega),
                List.getD_eq_default _ _ (by omega)]
          cases hform : q.formula with
          | bin o e₁ e₂ =>
            have h0 := hget_fq 0; have h1 := hget_fq 1
            rw [hform] at h0 h1; exact ⟨h0, h1⟩
          | op o v e =>
            refine (List.take_of_length_le hlen_fq.le).trans
              (List.ext_getElem (hlen_fq.trans (length_coeffsBelow _ _).symm) fun i h₁ h₂ => ?_)
            have hi := hget_fq i
            rw [hform] at hi
            rw [← List.getD_eq_getElem _ _ h₁, hi, honestReplyAt, List.getD_eq_getElem _ _ h₂]
          | _ => trivial
        have heval : (arithOf ψ).eval 0 = (1 : ZMod (loopInput ψ).modulus) := by
          simp [arithOf, QBF.eval_arithmetize_zero _ hψ.1 (fun _ => false), hψ.2]
        have hψ_vars : ∀ w ∈ ψ.vars, w ∈ (loopInput ψ).xs := fun _ h =>
          mem_linVars_of_mem_vars ψ h
        have hvars_top : ∀ w ∈ (arithOf ψ).vars, w ∈ (loopInput ψ).xs := fun w hw =>
          (QBF.mem_vars_arithmetize hw).elim (hψ_vars w) id
        have hdeg_top : (arithOf ψ).maxRoundDegree ≤ (loopInput ψ).degree := by
          refine (QBF.maxRoundDegree_arithmetize_le hψ_vars).trans (le_of_eq ?_)
          rw [loopInput, degreeBound, QBF.length_tokens]
        have hsuf_top : (arithOf ψ).tokens ++ [] <:+ (loopInput ψ).tokens := by
          rw [List.append_nil, arithOf, QBF.tokens_arithmetize]; exact List.suffix_refl _
        have hrun := run_verifyAt_of_agreesAt_suffix (samplerOf (loopInput ψ))
          (loopInput ψ).degree f (loopInput ψ).xs (loopInput ψ).tokens hf_agrees
          (arithOf ψ) hvars_top hdeg_top [] hsuf_top 0 ()
        rw [htyped, acceptProbWith]
        dsimp only [Py₀]
        exact (congrArg (fun μ => PMF.map Prod.fst μ true) (heval ▸ hrun)).trans
          (by rw [PMF.pure_map, PMF.pure_apply_self])
      have hprob := hprob_eq y₀
      dsimp only at hprob
      change Complexity.acceptProb (QBFProtocol.verifier ψ) Py₀ = _ at hprob
      rw [hacc1] at hprob
      have hge : (2 : ℝ≥0∞) / 3 ≤
          ((Finset.univ.filter fun r : Fin (p_ma.eval n) → Bool =>
            V_ma (ψ, List.ofFn y₀ ++ List.ofFn r) = true).card : ℝ≥0∞) / (2 ^ p_ma.eval n : ℕ) := by
        rw [← hprob]; exact ENNReal.div_le_of_le_mul (by norm_num)
      exact nat_two_thirds_of_ennreal hge
    · intro hψ y
      rw [boundedErrorAt_false_iff]
      let Py : Prover Unit :=
        { State := Unit, init := (),
          respond := fun req s => PMF.pure (adviceReply S W (ψ, List.ofFn y) req.2, s) }
      have hle := QBFProtocol.acceptProb_verifier_le ψ hψ Py
      rw [hprob_eq y] at hle
      exact nat_one_third_of_ennreal hle
  exact fun A hA => (TQBF_pspaceHard enc A hA).mem_MA hTQBF_MA

/-! ### Part 2: `EXP ⊆ MAEXP` -/

/-- Every deterministic exponential-time problem lies in `MAEXP` (zero proof and coin bits). -/
theorem EXP_subset_MAEXP {α : Type} (enc : α ↪ List Bool) :
    EXP enc ⊆ MAEXP enc := by
  intro A hA
  obtain ⟨k, hk⟩ := mem_EXP_iff.1 hA
  have hfst := (ComputableInDegree.fst enc encBits).inO
  have hmem_k1 : A ∈ DTIME enc fun n => 2 ^ n ^ (max k 1) :=
    DTIME_mono_of_eventually_le (Filter.eventually_atTop.2 ⟨1, fun n hn =>
      Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right hn (le_max_left k 1))⟩) hk
  have hind1 := computableInO_indicator_of_mem_DTIME hmem_k1
  have hcomp1 := hind1.comp hfst
  refine mem_MAEXP_iff.2 ⟨max k 1, fun _ => 0, fun _ => 0, fun p => indicator A p.1, 4,
    fun _ => Nat.zero_le _, fun _ => Nat.zero_le _, ?_, fun a => ?_⟩
  · refine hcomp1.mono_le (fun p => ?_) (fun p => ?_)
    all_goals
      dsimp only
      rw [pow_one, length_encPair, encBits_apply]
      have hpow_ge : (enc p.1).length ≤ 2 ^ (enc p.1).length ^ (max k 1) :=
        (Nat.le_self_pow (by omega) _).trans Nat.lt_two_pow_self.le
      omega
  · constructor
    · intro ha
      refine ⟨[], rfl, ?_⟩
      have hcard : (Finset.univ.filter fun _ : BitString 0 =>
          indicator A a = true).card = 1 := by
        simp [indicator_eq_true_iff.2 ha]
      dsimp only
      rw [hcard]
      decide
    · intro ha w _
      have hcard : (Finset.univ.filter fun _ : BitString 0 =>
          indicator A a = true).card = 0 := by
        simp [indicator_eq_false_iff.2 ha]
      dsimp only
      rw [hcard]
      decide

/-! ### Part 3: Exponential Circuit Diagonalization in `PSPACE` and `MAEXP ⊄ P/poly` -/

/-- Exponential circuit-size threshold `2 ^ n / (5 * n)`. -/
private def expThreshold (n : ℕ) : ℕ := 2 ^ n / (5 * n)

/-- `T` is a truth table on `n` inputs requiring more than `2 ^ n / (5 * n)` De Morgan gates. -/
private def IsHardExp (n : ℕ) (T : List Bool) : Prop :=
  T.length = 2 ^ n ∧ expThreshold n < complexity interpretation (single (MCSP.tableFunction n T))

/-- `T` is the lexicographically first hard truth table on `n` inputs. -/
private def IsFirstHardExp (n : ℕ) (T : List Bool) : Prop :=
  IsHardExp n T ∧ ∀ T', IsHardExp n T' → BitString.binaryValue T ≤ BitString.binaryValue T'

/-- The diagonalizing language `expDiagLang`: for `n ≥ 16`, its `n`-bit slice is the
lexicographically first truth table requiring more than `2 ^ n / (5 * n)` gates. -/
def expDiagLang : Language Bool :=
  {x : List Bool | 16 ≤ x.length ∧ ∃ T, IsFirstHardExp x.length T ∧ MCSP.tableValue T x = true}

private theorem IsFirstHardExp.unique {n : ℕ} {T₁ T₂ : List Bool}
    (h₁ : IsFirstHardExp n T₁) (h₂ : IsFirstHardExp n T₂) : T₁ = T₂ :=
  BitString.binaryValue_injective_of_length_eq (h₁.1.1.trans h₂.1.1.symm)
    ((h₁.2 _ h₂.1).antisymm (h₂.2 _ h₁.1))

private theorem exists_isFirstHardExp {n : ℕ} (hn : 16 ≤ n) : ∃ T, IsFirstHardExp n T := by
  classical
  have hpos : 0 < {f : BooleanFunction n |
      expThreshold n < complexity interpretation (single f)}.ncard := by
    have h := two_pow_two_pow_le_two_mul_ncard_setOf_lt_complexity hn
    have h2 : 0 < 2 ^ 2 ^ n := Nat.two_pow_pos _
    unfold expThreshold
    omega
  obtain ⟨f, hf⟩ := Set.nonempty_of_ncard_ne_zero hpos.ne'
  have hex0 : ∃ T, IsHardExp n T := by
    refine ⟨List.ofFn (MCSP.truthTable n f), by simp, ?_⟩
    rw [MCSP.tableFunction_ofFn_truthTable]
    exact hf
  have hex : ∃ v, ∃ T, IsHardExp n T ∧ BitString.binaryValue T = v :=
    let ⟨T, hT⟩ := hex0; ⟨_, T, hT, rfl⟩
  obtain ⟨T, hT, hv⟩ := Nat.find_spec hex
  exact ⟨T, hT, fun T' hT' => hv ▸ Nat.find_min' hex ⟨T', hT', rfl⟩⟩

/-- `expDiagLang` does not have polynomial-size circuits (`expDiagLang ∉ PPoly`). -/
theorem expDiagLang_notMem_PPoly : expDiagLang ∉ PPoly := by
  intro hP
  obtain ⟨C, s, hs, hC⟩ := mem_PPoly_iff_exists_circuits.1 hP
  have hpoly : PolynomiallyBounded fun n => 5 * n * (s n + 1) := by fun_prop
  obtain ⟨n, hn_lt, hn16⟩ :=
    (hpoly.eventually_lt_two_pow.and (Filter.eventually_ge_atTop 16)).exists
  obtain ⟨T, hT⟩ := exists_isFirstHardExp hn16
  have hslice : expDiagLang.slice n = MCSP.tableFunction n T := by
    funext x
    rw [Bool.eq_iff_iff, Language.slice_eq_true_iff]
    change (16 ≤ (List.ofFn x).length ∧
      ∃ T', IsFirstHardExp (List.ofFn x).length T' ∧ MCSP.tableValue T' (List.ofFn x) = true) ↔ _
    simp only [List.length_ofFn, hn16, true_and]
    exact ⟨fun ⟨T', hT', hval⟩ => hT.unique hT' ▸ hval, fun hval => ⟨T, hT, hval⟩⟩
  have hcc_le : complexity interpretation (single (MCSP.tableFunction n T)) ≤ s n := by
    rw [← hslice]
    exact (complexity_le_of_computes (C n) (hC n).2).trans (hC n).1
  have hs_lt : s n < expThreshold n := by
    unfold expThreshold
    exact Nat.lt_iff_add_one_le.2 ((Nat.le_div_iff_mul_le (by omega)).2
      (Nat.mul_comm (5 * n) (s n + 1) ▸ hn_lt.le))
  have hlt := hT.1.2
  omega

/-- Exponentially padded version of `expDiagLang`: `(x, 2 ^ |x|)` with `x ∈ expDiagLang`. -/
def expDiagPad : Set (List Bool × ℕ) :=
  {p : List Bool × ℕ | p.2 = 2 ^ p.1.length ∧ p.1 ∈ expDiagLang}

/-- Membership in `expDiagPad` holds iff `p.2 = 2 ^ p.1.length` and `p.1 ∈ expDiagLang`. -/
theorem mem_expDiagPad_iff (p : List Bool × ℕ) :
    p ∈ expDiagPad ↔ p.2 = 2 ^ p.1.length ∧ p.1 ∈ expDiagLang :=
  Iff.rfl

private noncomputable def padCertPoly : Polynomial ℕ :=
  Polynomial.X + (Polynomial.X + Polynomial.X) +
    Polynomial.X * (Polynomial.C 3 + Polynomial.C 2 * (Polynomial.X + Polynomial.X))

private def padCertBound (N : ℕ) : ℕ := certLength N N

private theorem eval_padCertPoly (N : ℕ) : padCertPoly.eval N = padCertBound N := by
  simp [padCertPoly, padCertBound, certLength]

/-- The `Σ₃` verifier for `expDiagPad` under `encPair encBits encUnary`. -/
private def expDiagVerifier (q : (List Bool × ℕ) × List Bool) : Bool :=
  let x := q.1.1
  let pad := q.1.2
  let N := (encPair encBits encUnary q.1).length
  let w := q.2
  let T := w.take pad
  let T' := (w.drop N).take pad
  let c := w.drop (2 * N)
  let c' := w.drop (2 * N + padCertBound N)
  let s := pad / (5 * x.length)
  decide (pad = 2 ^ x.length) && decide (16 ≤ x.length) &&
    (!MCSP.tableVerifier ((T, s), c) &&
      (!decide (BitString.binaryValue T' < BitString.binaryValue T) ||
        MCSP.tableVerifier ((T', s), c'))) &&
    MCSP.tableValue T x

private theorem expDiagVerifier_append (x : List Bool) (pad : ℕ) {w₁ w₂ : List Bool}
    (h₁ : w₁.length = (encPair encBits encUnary (x, pad)).length)
    (h₂ : w₂.length = (encPair encBits encUnary (x, pad)).length +
      padCertBound (encPair encBits encUnary (x, pad)).length) (w₃ : List Bool) :
    let N := (encPair encBits encUnary (x, pad)).length
    expDiagVerifier ((x, pad), w₁ ++ (w₂ ++ w₃)) =
      (decide (pad = 2 ^ x.length) && decide (16 ≤ x.length) &&
        (!MCSP.tableVerifier ((w₁.take pad, pad / (5 * x.length)), w₂.drop N ++ w₃) &&
          (!decide (BitString.binaryValue (w₂.take pad) < BitString.binaryValue (w₁.take pad)) ||
            MCSP.tableVerifier ((w₂.take pad, pad / (5 * x.length)), w₃))) &&
        MCSP.tableValue (w₁.take pad) x) := by
  intro N
  change w₁.length = N at h₁
  change w₂.length = N + padCertBound N at h₂
  have hpad_le : pad ≤ N := by
    simp only [N, length_encPair, encUnary_apply, List.length_replicate]; omega
  have hw₁ : (w₁ ++ (w₂ ++ w₃)).take pad = w₁.take pad :=
    List.take_append_of_le_length (by rw [h₁]; exact hpad_le)
  have hw₂ : ((w₁ ++ (w₂ ++ w₃)).drop N).take pad = w₂.take pad := by
    rw [← h₁, List.drop_left]
    exact List.take_append_of_le_length (by rw [h₂]; exact hpad_le.trans (Nat.le_add_right _ _))
  have hc : (w₁ ++ (w₂ ++ w₃)).drop (2 * N) = w₂.drop N ++ w₃ := by
    rw [Nat.two_mul, ← List.drop_drop, ← h₁, List.drop_left, h₁,
      List.drop_append_of_le_length (by rw [h₂]; exact Nat.le_add_right _ _)]
  have hc' : (w₁ ++ (w₂ ++ w₃)).drop (2 * N + padCertBound N) = w₃ := by
    rw [← List.append_assoc]
    exact List.drop_left' (by rw [List.length_append, h₁, h₂]; ring)
  unfold expDiagVerifier
  dsimp only
  change (decide (pad = 2 ^ x.length) && decide (16 ≤ x.length) &&
      (!MCSP.tableVerifier (((w₁ ++ (w₂ ++ w₃)).take pad, pad / (5 * x.length)),
          (w₁ ++ (w₂ ++ w₃)).drop (2 * N)) &&
        (!decide (BitString.binaryValue (((w₁ ++ (w₂ ++ w₃)).drop N).take pad) <
            BitString.binaryValue ((w₁ ++ (w₂ ++ w₃)).take pad)) ||
          MCSP.tableVerifier ((((w₁ ++ (w₂ ++ w₃)).drop N).take pad, pad / (5 * x.length)),
            (w₁ ++ (w₂ ++ w₃)).drop (2 * N + padCertBound N)))) &&
      MCSP.tableValue ((w₁ ++ (w₂ ++ w₃)).take pad) x) = _
  rw [hw₁, hw₂, hc, hc']

private theorem computableInPolyTime_expDiagVerifier :
    ComputableInPolyTime expDiagVerifier (encPair (encPair encBits encUnary) encBits) encBool := by
  set encA := encPair encBits encUnary
  set encIn := encPair encA encBits
  have hx : ComputableInPolyTime (fun q : (List Bool × ℕ) × List Bool => q.1.1) encIn encBits :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hpad : ComputableInPolyTime (fun q : (List Bool × ℕ) × List Bool => q.1.2) encIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hw : ComputableInPolyTime (fun q : (List Bool × ℕ) × List Bool => q.2) encIn encBits :=
    ComputableInPolyTime.snd _ _
  have hN : ComputableInPolyTime (fun q : (List Bool × ℕ) × List Bool => (encA q.1).length)
      encIn encUnary :=
    (ComputableInPolyTime.encoding_length encA).comp (ComputableInPolyTime.fst _ _)
  have hxlen : ComputableInPolyTime (fun q : (List Bool × ℕ) × List Bool => q.1.1.length)
      encIn encUnary := ComputableInPolyTime.length_bits.comp hx
  have hcb : ComputableInPolyTime
      (fun q : (List Bool × ℕ) × List Bool => padCertBound (encA q.1).length) encIn encUnary := by
    unfold padCertBound certLength
    fun_prop
  have hs : ComputableInPolyTime
      (fun q : (List Bool × ℕ) × List Bool => q.1.2 / (5 * q.1.1.length)) encIn encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
  have hT := ComputableInPolyTime.bitsTakeWithInput hw hpad
  have hT' := ComputableInPolyTime.bitsTakeWithInput
    (ComputableInPolyTime.bitsDropWithInput hw hN) hpad
  have hc := ComputableInPolyTime.bitsDropWithInput hw
    (show ComputableInPolyTime (fun q : (List Bool × ℕ) × List Bool => 2 * (encA q.1).length)
      encIn encUnary by fun_prop)
  have hc' := ComputableInPolyTime.bitsDropWithInput hw
    (show ComputableInPolyTime
      (fun q : (List Bool × ℕ) × List Bool =>
        2 * (encA q.1).length + padCertBound (encA q.1).length) encIn encUnary by fun_prop)
  have hpowEq : ComputableInPolyTime
      (fun q : (List Bool × ℕ) × List Bool => decide (q.1.2 = 2 ^ q.1.1.length)) encIn encBool := by
    have h1 : ComputableInPolyTime (fun q : (List Bool × ℕ) × List Bool => q.1.2) encIn encNat :=
      ComputableInPolyTime.unary_to_binary.comp hpad
    have h2 : ComputableInPolyTime (fun q : (List Bool × ℕ) × List Bool => 2 ^ q.1.1.length)
        encIn encNat := ComputableInPolyTime.binary_two_pow.comp hxlen
    exact (h1.beq h2).of_enc_eq fun q => by
      congr 1
  have h16 : ComputableInPolyTime
      (fun q : (List Bool × ℕ) × List Bool => decide (16 ≤ q.1.1.length)) encIn encBool := by
    fun_prop
  have hval := MCSP.computableInPolyTime_tableValue.comp (hT.prod hx)
  unfold expDiagVerifier
  have hnotV := ComputableInPolyTime.bool_not.comp'
    (MCSP.computableInPolyTime_tableVerifier.comp' ((hT.prod hs).prod hc))
  have hlt := ComputableInPolyTime.bool_not.comp'
    (ComputableInPolyTime.binary_lt'
      (ComputableInPolyTime.bitsBinaryValue.comp' hT')
      (ComputableInPolyTime.bitsBinaryValue.comp' hT))
  have hV' := MCSP.computableInPolyTime_tableVerifier.comp' ((hT'.prod hs).prod hc')
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hpowEq h16)
      (ComputableInPolyTime.bool_and' hnotV (ComputableInPolyTime.bool_or' hlt hV'))) hval

/-- The exponentially padded diagonalizing language `expDiagPad` lies in `PSPACE`. -/
theorem expDiagPad_mem_PSPACE : expDiagPad ∈ PSPACE (encPair encBits encUnary) := by
  refine SigmaP_subset_PSPACE 3 ⟨[Polynomial.X, Polynomial.X + padCertPoly, padCertPoly],
    expDiagVerifier, rfl, computableInPolyTime_expDiagVerifier, fun ⟨x, pad⟩ => ?_⟩
  set N := (encPair encBits encUnary (x, pad)).length
  have hx_le : x.length ≤ N := by
    simp only [N, length_encPair, encBits_apply]; omega
  have hpad_le : pad ≤ N := by
    simp only [N, length_encPair, encUnary_apply, List.length_replicate]; omega
  simp only [List.map_cons, List.map_nil, Polynomial.eval_add, Polynomial.eval_X, eval_padCertPoly,
    alternation_true_cons, alternation_false_cons, alternation_nil, List.append_nil]
  constructor
  · rintro ⟨hpad_eq, h16, T, hT, hval⟩
    dsimp only at hpad_eq h16 hT hval
    have hcert_le : certLength x.length (MCSP.budget x.length (expThreshold x.length)) ≤
        padCertBound N := by
      have hs_le : MCSP.budget x.length (expThreshold x.length) ≤ N := by
        have h1 : MCSP.budget x.length (expThreshold x.length) ≤ expThreshold x.length :=
          Nat.min_le_left _ _
        have h2 : expThreshold x.length ≤ pad := by
          unfold expThreshold; rw [← hpad_eq]; exact Nat.div_le_self _ _
        omega
      unfold padCertBound certLength
      gcongr
    have hTpad_len : (T ++ List.replicate (N - pad) false).length = N := by
      simp only [List.length_append, List.length_replicate, hT.1.1, ← hpad_eq]; omega
    refine ⟨T ++ List.replicate (N - pad) false, hTpad_len, fun w₂ h₂ => ?_⟩
    have hT'_len : (w₂.take pad).length = 2 ^ x.length := by
      rw [List.length_take, h₂, Nat.min_eq_left (hpad_le.trans (Nat.le_add_right _ _)), hpad_eq]
    obtain ⟨w₃, h₃, hw₃⟩ : ∃ w₃ : List Bool, w₃.length = padCertBound N ∧
        (BitString.binaryValue (w₂.take pad) < BitString.binaryValue T →
          MCSP.tableVerifier ((w₂.take pad, expThreshold x.length), w₃) = true) := by
      by_cases hlt : BitString.binaryValue (w₂.take pad) < BitString.binaryValue T
      · have heasy :
            complexity interpretation (single (MCSP.tableFunction x.length (w₂.take pad))) ≤
            expThreshold x.length :=
          not_lt.1 fun h => absurd (hT.2 _ ⟨hT'_len, h⟩) (not_le.2 hlt)
        obtain ⟨u, hu, hV⟩ := MCSP.exists_tableVerifier_append hT'_len heasy
        refine ⟨u ++ List.replicate (padCertBound N - u.length) false, ?_, fun _ => hV _⟩
        simp only [List.length_append, List.length_replicate]; omega
      · exact ⟨List.replicate (padCertBound N) false, by simp, fun h => absurd h hlt⟩
    refine ⟨w₃, h₃, ?_⟩
    rw [expDiagVerifier_append x pad hTpad_len h₂]
    have htakeT : (T ++ List.replicate (N - pad) false).take pad = T := by
      rw [hpad_eq, ← hT.1.1, List.take_left]
    rw [htakeT]
    have hs_eq : pad / (5 * x.length) = expThreshold x.length := by rw [hpad_eq]; rfl
    rw [hs_eq]
    have hdec1 : decide (pad = 2 ^ x.length) = true := decide_eq_true hpad_eq
    have hdec2 : decide (16 ≤ x.length) = true := decide_eq_true h16
    simp only [hdec1, hdec2, Bool.and_true, Bool.true_and, Bool.and_eq_true,
      Bool.not_eq_true', Bool.or_eq_true, decide_eq_false_iff_not, not_lt]
    refine ⟨⟨?_, ?_⟩, hval⟩
    · cases hc : MCSP.tableVerifier ((T, expThreshold x.length), w₂.drop N ++ w₃)
      · rfl
      · exact absurd (MCSP.complexity_le_of_tableVerifier hT.1.1 hc) (not_le.2 hT.1.2)
    · by_cases hlt : BitString.binaryValue (w₂.take pad) < BitString.binaryValue T
      · exact Or.inr (hw₃ hlt)
      · exact Or.inl (not_lt.1 hlt)
  · rintro ⟨w₁, h₁, h⟩
    have key (w₂ : List Bool) (h₂ : w₂.length = N + padCertBound N) :
        ∃ w₃ : List Bool, w₃.length = padCertBound N ∧
          pad = 2 ^ x.length ∧ 16 ≤ x.length ∧
          MCSP.tableVerifier ((w₁.take pad, pad / (5 * x.length)), w₂.drop N ++ w₃) = false ∧
          (BitString.binaryValue (w₂.take pad) < BitString.binaryValue (w₁.take pad) →
            MCSP.tableVerifier ((w₂.take pad, pad / (5 * x.length)), w₃) = true) ∧
          MCSP.tableValue (w₁.take pad) x = true := by
      obtain ⟨w₃, h₃, hV⟩ := h w₂ h₂
      rw [expDiagVerifier_append x pad h₁ h₂] at hV
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, decide_eq_true_eq,
        decide_eq_false_iff_not, not_lt] at hV
      exact ⟨w₃, h₃, hV.1.1.1, hV.1.1.2, hV.1.2.1,
        fun hlt => hV.1.2.2.resolve_left (not_le.2 hlt), hV.2⟩
    have hpadW (u : List Bool) (hu : u.length ≤ N + padCertBound N) :
        (u ++ List.replicate (N + padCertBound N - u.length) false).length =
          N + padCertBound N := by
      simp only [List.length_append, List.length_replicate]; omega
    obtain ⟨_, -, hpad_eq, h16, -, -, hval⟩ := key _ (hpadW [] (Nat.zero_le _))
    have hT_len : (w₁.take pad).length = 2 ^ x.length := by
      rw [List.length_take, h₁, Nat.min_eq_left hpad_le, hpad_eq]
    have hs_eq : pad / (5 * x.length) = expThreshold x.length := by rw [hpad_eq]; rfl
    have hcert_le : certLength x.length (MCSP.budget x.length (expThreshold x.length)) ≤
        padCertBound N := by
      have hs_le : MCSP.budget x.length (expThreshold x.length) ≤ N :=
        (Nat.min_le_left _ _).trans
          ((show expThreshold x.length ≤ pad by rw [← hs_eq]; exact Nat.div_le_self _ _).trans
            hpad_le)
      unfold padCertBound certLength; gcongr
    change pad = 2 ^ x.length ∧ 16 ≤ x.length ∧
      ∃ T, IsFirstHardExp x.length T ∧ MCSP.tableValue T x = true
    refine ⟨hpad_eq, h16, w₁.take pad, ⟨⟨hT_len, ?_⟩, fun T' hT' => ?_⟩, hval⟩
    · by_contra hle
      obtain ⟨u, hu, hV⟩ := MCSP.exists_tableVerifier_append hT_len (not_lt.1 hle)
      have hlen : (List.replicate N false ++ u).length ≤ N + padCertBound N := by
        simp only [List.length_append, List.length_replicate]; omega
      obtain ⟨w₃, -, -, -, hw, -, -⟩ := key _ (hpadW _ hlen)
      rw [hs_eq, List.append_assoc, List.drop_left' (by simp), List.append_assoc, hV] at hw
      exact Bool.noConfusion hw
    · by_contra hlt
      have hlen : T'.length ≤ N + padCertBound N := by
        rw [hT'.1, ← hpad_eq]; exact hpad_le.trans (Nat.le_add_right _ _)
      obtain ⟨w₃, -, -, -, -, hw, -⟩ := key _ (hpadW _ hlen)
      have htakeT' :
          (T' ++ List.replicate (N + padCertBound N - T'.length) false).take pad = T' := by
        rw [hpad_eq, ← hT'.1, List.take_left]
      rw [hs_eq, htakeT'] at hw
      exact absurd (MCSP.complexity_le_of_tableVerifier hT'.1 (hw (not_le.1 hlt)))
        (not_le.2 hT'.2)

/-- Unpadding `expDiagPad ∈ MA (encPair encBits encUnary)` places `expDiagLang` in
`MATIME encBits (fun n => 2 ^ n ^ 2) ⊆ MAEXP encBits`. -/
private theorem expDiagLang_mem_MAEXP_of_pad_mem_MA
    (hMA : expDiagPad ∈ MA (encPair encBits encUnary)) :
    expDiagLang ∈ MAEXP encBits := by
  obtain ⟨q, p, V, hV_pt, hV_ma⟩ := hMA
  let padLen : ℕ → ℕ := fun n => 2 * n + 1 + 2 ^ n
  let q' : ℕ → ℕ := fun n => q.eval (padLen n)
  let p' : ℕ → ℕ := fun n => p.eval (padLen n)
  let cutLen : ℕ → ℕ := fun n => q' n + p' n
  let V' : List Bool × List Bool → Bool := fun z =>
    V ((z.1, 2 ^ z.1.length), z.2.take (cutLen z.1.length))
  -- Polynomial bounds for `q'`, `p'`, and `cutLen` in terms of `2 ^ n`
  have hpoly_cut : ∃ c_q d_q : ℕ, ∀ n, cutLen n ≤ c_q * 2 ^ (d_q * (n + 1)) := by
    have hpb : PolyBounded (fun m : ℕ => m) (fun m => q.eval m + p.eval m) := by
      have h1 : PolyBounded (fun m : ℕ => m) (fun m => q.eval m) := by
        simpa only [encUnary_apply, List.length_replicate] using
          (ComputableInPolyTime.unary_eval q).polyBounded
      have h2 : PolyBounded (fun m : ℕ => m) (fun m => p.eval m) := by
        simpa only [encUnary_apply, List.length_replicate] using
          (ComputableInPolyTime.unary_eval p).polyBounded
      exact h1.add h2
    obtain ⟨c, d, hcd⟩ := hpb.exists_le
    refine ⟨c * 4 ^ d, d, fun n => ?_⟩
    have h1 := hcd (padLen n)
    have h2 : padLen n + 1 ≤ 4 * 2 ^ (n + 1) := by
      have hn : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
      have h2pos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      dsimp only [padLen]
      rw [pow_succ]; omega
    calc cutLen n ≤ c * (padLen n + 1) ^ d := h1
      _ ≤ c * (4 * 2 ^ (n + 1)) ^ d := Nat.mul_le_mul_left c (Nat.pow_le_pow_left h2 d)
      _ = c * 4 ^ d * 2 ^ (d * (n + 1)) := by
          rw [mul_pow, ← pow_mul, mul_comm (n + 1) d]; ring
  -- Stage 1: compute `(x, 2 ^ |x|)` and `cutLen |x|` from `x` in `2 ^ (D_1 * |x|)` time & space
  have hstage1_pt : ComputableInPolyTime
      (fun u : List Bool × ℕ => ((u.1, u.2),
        q.eval (2 * u.1.length + 1 + u.2) + p.eval (2 * u.1.length + 1 + u.2)))
      (encPair encBits encUnary) (encPair (encPair encBits encUnary) encUnary) := by
    have hx := ComputableInPolyTime.fst encBits encUnary
    have hpad := ComputableInPolyTime.snd encBits encUnary
    have hL : ComputableInPolyTime (fun u : List Bool × ℕ => 2 * u.1.length + 1 + u.2)
        (encPair encBits encUnary) encUnary := by fun_prop
    exact (ComputableInPolyTime.id').prod
      (ComputableInPolyTime.unary_add.comp
        (((ComputableInPolyTime.unary_eval q).comp hL).prod
          ((ComputableInPolyTime.unary_eval p).comp hL)))
  obtain ⟨C₁, D₁, hstage1O⟩ :=
    hstage1_pt.exists_computableInO_pad ComputableInPolyTime.length_bits
  -- Stage 2: given `(x, y)`, compute `((x, 2 ^ |x|), y.take (cutLen |x|))` with linear `|y|`
  have hpair_cut : ∃ C₂ D₂ : ℕ, ComputableInO
      (fun z : List Bool × List Bool => ((z.1, 2 ^ z.1.length), z.2.take (cutLen z.1.length)))
      (encPair encBits encBits) (encPair (encPair encBits encUnary) encBits)
      (fun z => C₂ * 2 ^ (D₂ * (z.1.length + 1)) + C₂ * z.2.length + C₂)
      (fun z => C₂ * 2 ^ (D₂ * (z.1.length + 1)) + C₂ * z.2.length + C₂) := by
    have hfstO := (ComputableInDegree.fst encBits encBits).inO
    have hsndO := (ComputableInDegree.snd encBits encBits).inO
    have hprep : ComputableInO
        (fun z : List Bool × List Bool =>
          (((z.1, 2 ^ z.1.length), cutLen z.1.length), z.2))
        (encPair encBits encBits)
        (encPair (encPair (encPair encBits encUnary) encUnary) encBits) _ _ :=
      (hstage1O.comp hfstO).prod hsndO
    have hpost : ComputableInDegree
        (fun t : ((List Bool × ℕ) × ℕ) × List Bool => (t.1.1, t.2.take t.1.2))
        (encPair (encPair (encPair encBits encUnary) encUnary) encBits)
        (encPair (encPair encBits encUnary) encBits) 1 1 :=
      ((ComputableInDegree.fst _ _).comp (ComputableInDegree.fst _ _)).prod
        (ComputableInDegree.bitsTake.comp
          ((ComputableInDegree.snd _ _).prod
            ((ComputableInDegree.snd _ _).comp (ComputableInDegree.fst _ _))))
    have hcomb := hpost.inO.comp hprep
    obtain ⟨c_q, d_q, hcut_le⟩ := hpoly_cut
    set D₂ := max (D₁ + D₁ + 2) (d_q + 2)
    refine ⟨16 * (C₁ + c_q + 4), D₂, hcomb.mono_le (fun z => ?_) (fun z => ?_)⟩
    all_goals
      have hlen1 : (encPair encBits encBits z).length = 2 * z.1.length + 1 + z.2.length := by
        simp
      have hlen_out : (encPair (encPair (encPair encBits encUnary) encUnary) encBits
          (((z.1, 2 ^ z.1.length), cutLen z.1.length), z.2)).length =
          2 * (2 * (2 * z.1.length + 1 + 2 ^ z.1.length) + 1 + cutLen z.1.length) + 1 +
            z.2.length := by
        simp [encUnary_apply]
      have hpow1 : 2 ^ (D₁ * z.1.length) * (z.1.length + 1) ^ D₁ ≤
          2 ^ (D₂ * (z.1.length + 1)) := by
        have h1 : (z.1.length + 1) ^ D₁ ≤ 2 ^ (D₁ * (z.1.length + 1)) := by
          rw [mul_comm, pow_mul]
          exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le D₁
        have h2 : 2 ^ (D₁ * z.1.length) * 2 ^ (D₁ * (z.1.length + 1)) ≤
            2 ^ (D₂ * (z.1.length + 1)) := by
          rw [← pow_add]
          exact Nat.pow_le_pow_right (by norm_num) (by
            have : D₁ + D₁ ≤ D₂ := by omega
            nlinarith only [this])
        exact (Nat.mul_le_mul_left _ h1).trans h2
      have hD2_pos : 2 ≤ D₂ := by omega
      have hpow_n : z.1.length ≤ 2 ^ (D₂ * (z.1.length + 1)) :=
        (by nlinarith only [hD2_pos] : z.1.length ≤ D₂ * (z.1.length + 1)).trans
          Nat.lt_two_pow_self.le
      have hpow_2 : 2 ^ z.1.length ≤ 2 ^ (D₂ * (z.1.length + 1)) :=
        Nat.pow_le_pow_right (by norm_num) (by nlinarith only [hD2_pos])
      have hpow_q : cutLen z.1.length ≤ c_q * 2 ^ (D₂ * (z.1.length + 1)) :=
        (hcut_le z.1.length).trans (Nat.mul_le_mul_left c_q
          (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by omega))))
      rw [pow_one, pow_one, hlen1, hlen_out]
      simp only [encBits_apply]
      have hpos : 1 ≤ 2 ^ (D₂ * (z.1.length + 1)) := Nat.one_le_two_pow
      have hC1 : C₁ * 2 ^ (D₁ * z.1.length) * (z.1.length + 1) ^ D₁ ≤
          C₁ * 2 ^ (D₂ * (z.1.length + 1)) := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left C₁ hpow1
      nlinarith only [hC1, hpow_n, hpow_2, hpow_q, hpos]
  obtain ⟨C₂, D₂, hpairO⟩ := hpair_cut
  obtain ⟨Tv, Sv, hTv, hSv, hVO⟩ := hV_pt.exists_computableInO
  obtain ⟨cT, dT, hT_le⟩ := hTv.exists_le
  obtain ⟨cS, dS, hS_le⟩ := hSv.exists_le
  obtain ⟨c_q, d_q, hcut_le⟩ := hpoly_cut
  have hV'O := hVO.comp hpairO
  -- Bound `V'` time/space in terms of `2 ^ (n ^ 2)` + linear `|y|`
  set dV := max dT dS
  set D₃ := max D₂ (max d_q 2 * (dV + 1) + dV + 1)
  have hexp_sq : ∃ C_exp : ℕ, ∀ n : ℕ, 2 ^ (D₃ * (n + 1)) ≤ C_exp * 2 ^ (n ^ 2) := by
    refine ⟨2 ^ (D₃ * (D₃ + 2)), fun n => ?_⟩
    rw [← pow_add]
    refine Nat.pow_le_pow_right (by norm_num) ?_
    by_cases hn : n ≤ D₃ + 1
    · nlinarith
    · nlinarith
  obtain ⟨C_exp, hC_exp⟩ := hexp_sq
  have hcut_exp : ∃ C_q : ℕ, ∀ n, cutLen n ≤ C_q * 2 ^ (n ^ 2) := by
    refine ⟨c_q * C_exp, fun n => ?_⟩
    have hdq_le : d_q ≤ D₃ := by
      have h1 : d_q ≤ max d_q 2 := le_max_left _ _
      have h2 : max d_q 2 ≤ max d_q 2 * (dV + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      have h3 : max d_q 2 * (dV + 1) + dV + 1 ≤ D₃ := le_max_right _ _
      omega
    have h1 : 2 ^ (d_q * (n + 1)) ≤ 2 ^ (D₃ * (n + 1)) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ hdq_le)
    calc cutLen n ≤ c_q * 2 ^ (d_q * (n + 1)) := hcut_le n
      _ ≤ c_q * 2 ^ (D₃ * (n + 1)) := Nat.mul_le_mul_left _ h1
      _ ≤ c_q * (C_exp * 2 ^ (n ^ 2)) := Nat.mul_le_mul_left _ (hC_exp n)
      _ = (c_q * C_exp) * 2 ^ (n ^ 2) := by ring
  obtain ⟨C_q, hC_q⟩ := hcut_exp
  set C_tot := C_q + C₂ * C_exp + C₂ + (cT + cS + 1) * (c_q + 10) ^ dV * C_exp + 4
  refine mem_MAEXP_iff.2 ⟨2, q', p', V', C_tot,
    fun n => (Nat.le_add_right _ _).trans ((hC_q n).trans (by
      exact (Nat.mul_le_mul_right _ (by omega : C_q ≤ C_tot)).trans (Nat.le_add_right _ _))),
    fun n => (Nat.le_add_left _ _).trans ((hC_q n).trans (by
      exact (Nat.mul_le_mul_right _ (by omega : C_q ≤ C_tot)).trans (Nat.le_add_right _ _))),
    ?_, fun x => ?_⟩
  · refine hV'O.mono_le (fun z => ?_) (fun z => ?_)
    all_goals
      have hlen_arg : (encPair (encPair encBits encUnary) encBits
          ((z.1, 2 ^ z.1.length), z.2.take (cutLen z.1.length))).length + 1 ≤
          (c_q + 10) * 2 ^ ((max d_q 2) * (z.1.length + 1)) := by
        rw [length_encPair, length_encPair, encBits_apply, encBits_apply, encUnary_apply,
          List.length_replicate]
        dsimp only
        have htk : (z.2.take (cutLen z.1.length)).length ≤ cutLen z.1.length :=
          List.length_take_le _ _
        have hpow_q := hcut_le z.1.length
        have h1 : 2 ^ (d_q * (z.1.length + 1)) ≤ 2 ^ (max d_q 2 * (z.1.length + 1)) :=
          Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (le_max_left _ _))
        have hcq_le : cutLen z.1.length ≤ c_q * 2 ^ (max d_q 2 * (z.1.length + 1)) :=
          hpow_q.trans (Nat.mul_le_mul_left c_q h1)
        have hmd : 2 ≤ max d_q 2 := le_max_right _ _
        have h2 : z.1.length ≤ 2 ^ (max d_q 2 * (z.1.length + 1)) :=
          (by nlinarith only [hmd] : z.1.length ≤ max d_q 2 * (z.1.length + 1)).trans
            Nat.lt_two_pow_self.le
        have h3 : 2 ^ z.1.length ≤ 2 ^ (max d_q 2 * (z.1.length + 1)) :=
          Nat.pow_le_pow_right (by norm_num) (by nlinarith only [hmd])
        have hpos : 1 ≤ 2 ^ (max d_q 2 * (z.1.length + 1)) := Nat.one_le_two_pow
        have h10 : 4 * z.1.length + 4 + 2 * 2 ^ z.1.length + cutLen z.1.length ≤
            (c_q + 10) * 2 ^ (max d_q 2 * (z.1.length + 1)) := by
          linarith only [hcq_le, h2, h3, hpos]
        linarith only [htk, h10]
      have hpow_dV : ((c_q + 10) * 2 ^ (max d_q 2 * (z.1.length + 1))) ^ dV ≤
          (c_q + 10) ^ dV * 2 ^ (D₃ * (z.1.length + 1)) := by
        rw [mul_pow, ← pow_mul]
        refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) ?_)
        have : max d_q 2 * (z.1.length + 1) * dV = (max d_q 2 * dV) * (z.1.length + 1) := by ring
        rw [this]
        have hle : max d_q 2 * dV ≤ D₃ := by
          have h1 : max d_q 2 * dV ≤ max d_q 2 * (dV + 1) :=
            Nat.mul_le_mul_left _ (Nat.le_succ dV)
          have h2 : max d_q 2 * (dV + 1) + dV + 1 ≤ D₃ := le_max_right _ _
          omega
        exact Nat.mul_le_mul_right _ hle
      have hD2_le : 2 ^ (D₂ * (z.1.length + 1)) ≤ 2 ^ (D₃ * (z.1.length + 1)) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (le_max_left _ _))
      have hTv_bd : Tv ((z.1, 2 ^ z.1.length), z.2.take (cutLen z.1.length)) ≤
          (cT + cS + 1) * (c_q + 10) ^ dV * C_exp * 2 ^ (z.1.length ^ 2) := by
        have h1 := hT_le ((z.1, 2 ^ z.1.length), z.2.take (cutLen z.1.length))
        have h2 : ((encPair (encPair encBits encUnary) encBits
            ((z.1, 2 ^ z.1.length), z.2.take (cutLen z.1.length))).length + 1) ^ dT ≤
            ((c_q + 10) * 2 ^ (max d_q 2 * (z.1.length + 1))) ^ dV :=
          (Nat.pow_le_pow_left hlen_arg dT).trans
            (Nat.pow_le_pow_right (Nat.mul_pos (by omega) (Nat.two_pow_pos _)) (le_max_left _ _))
        calc Tv _ ≤ cT * ((c_q + 10) ^ dV * 2 ^ (D₃ * (z.1.length + 1))) :=
              h1.trans (Nat.mul_le_mul_left cT (h2.trans hpow_dV))
          _ ≤ (cT + cS + 1) * ((c_q + 10) ^ dV * (C_exp * 2 ^ (z.1.length ^ 2))) :=
              Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (hC_exp z.1.length))
          _ = _ := by ring
      have hSv_bd : Sv ((z.1, 2 ^ z.1.length), z.2.take (cutLen z.1.length)) ≤
          (cT + cS + 1) * (c_q + 10) ^ dV * C_exp * 2 ^ (z.1.length ^ 2) := by
        have h1 := hS_le ((z.1, 2 ^ z.1.length), z.2.take (cutLen z.1.length))
        have h2 : ((encPair (encPair encBits encUnary) encBits
            ((z.1, 2 ^ z.1.length), z.2.take (cutLen z.1.length))).length + 1) ^ dS ≤
            ((c_q + 10) * 2 ^ (max d_q 2 * (z.1.length + 1))) ^ dV :=
          (Nat.pow_le_pow_left hlen_arg dS).trans
            (Nat.pow_le_pow_right (Nat.mul_pos (by omega) (Nat.two_pow_pos _)) (le_max_right _ _))
        calc Sv _ ≤ cS * ((c_q + 10) ^ dV * 2 ^ (D₃ * (z.1.length + 1))) :=
              h1.trans (Nat.mul_le_mul_left cS (h2.trans hpow_dV))
          _ ≤ (cT + cS + 1) * ((c_q + 10) ^ dV * (C_exp * 2 ^ (z.1.length ^ 2))) :=
              Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (hC_exp z.1.length))
          _ = _ := by ring
      have hC2_bd : C₂ * 2 ^ (D₂ * (z.1.length + 1)) ≤ C₂ * C_exp * 2 ^ (z.1.length ^ 2) := by
        calc C₂ * 2 ^ (D₂ * (z.1.length + 1))
            ≤ C₂ * 2 ^ (D₃ * (z.1.length + 1)) := Nat.mul_le_mul_left _ hD2_le
          _ ≤ C₂ * (C_exp * 2 ^ (z.1.length ^ 2)) := Nat.mul_le_mul_left _ (hC_exp z.1.length)
          _ = _ := by ring
      simp only [encBits_apply]
      have hCtot_exp : C₂ * C_exp + (cT + cS + 1) * (c_q + 10) ^ dV * C_exp ≤ C_tot := by
        dsimp only [C_tot]; omega
      have hC2_tot : C₂ ≤ C_tot := by dsimp only [C_tot]; omega
      have h1_le : (C₂ * C_exp + (cT + cS + 1) * (c_q + 10) ^ dV * C_exp) *
          2 ^ (z.1.length ^ 2) ≤ C_tot * 2 ^ (z.1.length ^ 2) :=
        Nat.mul_le_mul_right _ hCtot_exp
      have h2_le : C₂ * z.2.length ≤ C_tot * z.2.length := Nat.mul_le_mul_right _ hC2_tot
      linarith only [hTv_bd, hSv_bd, hC2_bd, h1_le, h2_le, hC2_tot]
  · have hV'_eq (w : List Bool) (hw : w.length = q' x.length) (r : BitString (p' x.length)) :
        V' (x, w ++ List.ofFn r) = V ((x, 2 ^ x.length), w ++ List.ofFn r) := by
      simp only [V', cutLen]
      rw [List.take_of_length_le (by simp [hw])]
    obtain ⟨hcomp_ma, hsound_ma⟩ := hV_ma (x, 2 ^ x.length)
    have hqeq : q.eval (encPair encBits encUnary (x, 2 ^ x.length)).length = q' x.length := by
      simp [q', padLen, encUnary_apply]
    have hpeq : p.eval (encPair encBits encUnary (x, 2 ^ x.length)).length = p' x.length := by
      simp [p', padLen, encUnary_apply]
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := hcomp_ma ⟨rfl, hx⟩
      refine ⟨List.ofFn y, by simpa only [List.length_ofFn, encBits_apply] using hqeq, ?_⟩
      rw [boundedErrorAt_true_iff] at hy
      change 2 * 2 ^ p' x.length ≤
        3 * (Finset.univ.filter fun r : BitString (p' x.length) =>
          V' (x, List.ofFn y ++ List.ofFn r) = true).card
      have hcard_eq : (Finset.univ.filter fun r : BitString (p' x.length) =>
          V' (x, List.ofFn y ++ List.ofFn r) = true).card =
          acceptCount (fun z => V (z.1, List.ofFn y ++ z.2)) (x, 2 ^ x.length)
            (p.eval (encPair encBits encUnary (x, 2 ^ x.length)).length) := by
        rw [hpeq]
        unfold acceptCount
        congr 1; ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hV'_eq (List.ofFn y) (by simpa only [List.length_ofFn] using hqeq) r]
      rw [hcard_eq, ← hpeq]
      exact hy
    · intro hx w hw
      have hw' : w.length = q' x.length := hw
      have hnot : (x, 2 ^ x.length) ∉ expDiagPad := fun h => hx h.2
      let y : Fin (q.eval (encPair encBits encUnary (x, 2 ^ x.length)).length) → Bool :=
        BitString.ofList _ w
      have hy : List.ofFn y = w := BitString.ofFn_ofList (hw'.trans hqeq.symm)
      have hs := hsound_ma hnot y
      rw [boundedErrorAt_false_iff] at hs
      change 3 * (Finset.univ.filter fun r : BitString (p' x.length) =>
          V' (x, w ++ List.ofFn r) = true).card ≤ 2 ^ p' x.length
      have hcard_eq : (Finset.univ.filter fun r : BitString (p' x.length) =>
          V' (x, w ++ List.ofFn r) = true).card =
          acceptCount (fun z => V (z.1, List.ofFn y ++ z.2)) (x, 2 ^ x.length)
            (p.eval (encPair encBits encUnary (x, 2 ^ x.length)).length) := by
        rw [hpeq]
        unfold acceptCount
        congr 1; ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hV'_eq w hw' r, hy]
      rw [hcard_eq, ← hpeq]
      exact hs

/-- **Buhrman–Fortnow–Thierauf theorem (1998)**: `MAEXP` does not have polynomial-size circuits
(`MAEXP ⊄ P/poly`). -/
theorem not_MAEXP_subset_PPoly : ¬ (MAEXP encBits ⊆ PPolyOn encBits) := by
  intro hMAEXP
  have hPSPACE_PPoly : PSPACE encBits ⊆ PPolyOn encBits :=
    PSPACE_subset_EXP.trans ((EXP_subset_MAEXP encBits).trans hMAEXP)
  have hPad_MA : expDiagPad ∈ MA (encPair encBits encUnary) :=
    PSPACE_subset_MA_of_PSPACE_subset_PPoly hPSPACE_PPoly (encPair encBits encUnary)
      expDiagPad_mem_PSPACE
  have hDiag_MAEXP : expDiagLang ∈ MAEXP encBits :=
    expDiagLang_mem_MAEXP_of_pad_mem_MA hPad_MA
  have hDiag_PPoly : expDiagLang ∈ PPoly := by
    obtain ⟨M, hM, hpre⟩ := hMAEXP hDiag_MAEXP
    have heq : expDiagLang = M := Set.ext fun x => hpre x
    rwa [heq]
  exact expDiagLang_notMem_PPoly hDiag_PPoly

end Papers.toc_v013a004
