module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linda Anticoli, Carla Piazza, Leonardo
   Taglialegne, Paolo Zuliani, "Verifying Quantum Programs: From Quipper to QPMC",
   arXiv:1708.06312, https://arxiv.org/abs/1708.06312. Original paper copyright (c) 2017 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1708_06312.QMC
public import Papers.arxiv_1708_06312.NormalForms
public import CslibFrontier.Foundations.Quantum.Measurement.Classical
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# From Strong Normal Form Circuits to Quantum Markov Chains (Definition `def:QC`, Lemma `QMCQC`,
and Algorithm `Translate`)

Formalization of Sections 3.2 and 3.3 (`main.tex:530-608`) from Anticoli, Piazza, Taglialegne, and
Zuliani, *Verifying Quantum Programs: From Quipper to QPMC* (`arXiv:1708.06312`):

* Big-endian binary encoding `binEncode : (Fin h → Bool) ≃ Fin (2 ^ h)` (`main.tex:560`).
* Measurement projector `measOp k h hle m = M_m^h ⊗ I^{k-h}` (`main.tex:542`) and its Kraus
  superoperator `measSuperop`.
* Definition `def:QC` (`main.tex:535-546`): the QMC `associatedQMC S` associated to an SNF circuit
  `S`, with absorbing identity self-loops on terminal states `t_m` (repairing the trace-preservation
  gap of `main.tex:532`, accompanied by the compiling counterexample
  `not_tracePreserving_without_terminal_selfLoops`).
* Lemma `QMCQC` (`main.tex:556-574`):
  - Part (1): forward implication (`lemma_QMCQC_part1_mp`), sharp phase-aware equivalence
    (`lemma_QMCQC_part1_iff`), and compiling counterexample to the literal reverse implication
    (`not_lemma_QMCQC_part1_literal_iff`).
  - Part (2): exact measurement probability identity (`lemma_QMCQC_part2_prob`, `main.tex:563`),
    unnormalized and normalized post-measurement pure states
    (`lemma_QMCQC_part2_postState_unnormalized`, `lemma_QMCQC_part2_postState_normalized`), and
    compiling counterexample to the unnormalized unit-state claim at `main.tex:567`
    (`not_lemma_QMCQC_part2_literal_unit_state`).
* End-to-end finite-path and bounded-until QPMC reachability correspondence (`main.tex:575-576`).
* Section 3.3 Algorithm `Translate` (`translateBinarySwap`, `translateGenSwap`) with end-to-end
  correctness and `O(n * k^2)` vs. `O(n)` internal-state bounds (`main.tex:590-608`).

## References

* L. Anticoli, C. Piazza, L. Taglialegne, P. Zuliani,
  *Verifying Quantum Programs: From Quipper to QPMC*, arXiv:1708.06312 (2017).
-/

public section

namespace Papers.arxiv_1708_06312

open Matrix Finset Cslib.Quantum
open scoped Kronecker ComplexOrder

section BinaryEncoding

/-- Big-endian natural value `bin(b₁ ... bₕ) ∈ {0, ..., 2^h - 1}` of a bitstring `b : Fin h → Bool`
(`main.tex:560`). -/
def binEncodeVal : ∀ {h : ℕ}, (Fin h → Bool) → ℕ
  | 0, _ => 0
  | h + 1, b => (if b 0 then 2 ^ h else 0) + binEncodeVal (fun i : Fin h => b i.succ)

/-- Base equation for `binEncodeVal` on `0`-bit strings. -/
theorem binEncodeVal_zero (b : Fin 0 → Bool) : binEncodeVal b = 0 := by
  rfl

/-- Recursive step equation for `binEncodeVal` on `(h + 1)`-bit strings. -/
theorem binEncodeVal_succ {h : ℕ} (b : Fin (h + 1) → Bool) :
    binEncodeVal b = (if b 0 then 2 ^ h else 0) + binEncodeVal (fun i : Fin h => b i.succ) := by
  rfl

/-- `binEncodeVal b < 2 ^ h` for every `h`-bit string `b`. -/
theorem binEncodeVal_lt : ∀ {h : ℕ} (b : Fin h → Bool), binEncodeVal b < 2 ^ h
  | 0, _ => Nat.zero_lt_one
  | h + 1, b => by
    have ih := binEncodeVal_lt (fun i : Fin h => b i.succ)
    rw [binEncodeVal, Nat.pow_succ']
    split_ifs <;> omega

/-- Inverse big-endian decoding from `Fin (2 ^ h)` to `Fin h → Bool`. -/
def binDecode : ∀ {h : ℕ}, Fin (2 ^ h) → (Fin h → Bool)
  | 0, _ => Fin.elim0
  | h + 1, m =>
    Fin.cons (decide (2 ^ h ≤ m.1))
      (binDecode ⟨m.1 % 2 ^ h, Nat.mod_lt _ (Nat.two_pow_pos h)⟩)

private theorem binDecode_binEncodeVal :
    ∀ {h : ℕ} (b : Fin h → Bool),
      binDecode ⟨binEncodeVal b, binEncodeVal_lt b⟩ = b
  | 0, b => funext fun i => Fin.elim0 i
  | h + 1, b => by
    have hr := binEncodeVal_lt (fun i : Fin h => b i.succ)
    funext i
    refine Fin.cases ?_ ?_ i
    · simp only [binDecode, binEncodeVal, Fin.cons_zero]
      by_cases hb : b 0 = true
      · simp only [hb, ↓reduceIte, decide_eq_true_eq]
        omega
      · have hbf : b 0 = false := Bool.eq_false_iff.mpr hb
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, zero_add, decide_eq_false_iff_not, not_le]
        exact hr
    · intro j
      simp only [binDecode, binEncodeVal, Fin.cons_succ]
      have hmod :
          ((if b 0 then 2 ^ h else 0) + binEncodeVal (fun t : Fin h => b t.succ)) % 2 ^ h =
            binEncodeVal (fun t : Fin h => b t.succ) := by
        cases b 0
        · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
          exact Nat.mod_eq_of_lt hr
        · simp only [↓reduceIte, Nat.add_mod_left]
          exact Nat.mod_eq_of_lt hr
      have hfin :
          (⟨((if b 0 then 2 ^ h else 0) + binEncodeVal (fun t : Fin h => b t.succ)) % 2 ^ h,
              Nat.mod_lt _ (Nat.two_pow_pos h)⟩ : Fin (2 ^ h)) =
            ⟨binEncodeVal (fun t : Fin h => b t.succ), hr⟩ := Fin.ext hmod
      rw [hfin, binDecode_binEncodeVal]

private theorem binEncodeVal_binDecode :
    ∀ {h : ℕ} (m : Fin (2 ^ h)), binEncodeVal (binDecode m) = m.1
  | 0, m => by
    have hm : m.1 < 1 := m.2
    simp only [binEncodeVal]
    omega
  | h + 1, m => by
    have hm : m.1 < 2 * 2 ^ h := Nat.lt_of_lt_of_eq m.2 Nat.pow_succ'
    simp only [binEncodeVal, binDecode, Fin.cons_zero, Fin.cons_succ, decide_eq_true_eq]
    rw [binEncodeVal_binDecode]
    dsimp only
    by_cases hge : 2 ^ h ≤ m.1
    · rw [ite_eq_left hge]
      have hsub : m.1 % 2 ^ h = m.1 - 2 ^ h := by
        have h1 : m.1 = 2 ^ h + (m.1 - 2 ^ h) := by omega
        conv_lhs => rw [h1]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [ite_eq_right hge, zero_add]
      exact Nat.mod_eq_of_lt (by omega)

/-- Big-endian binary equivalence `bin : (Fin h → Bool) ≃ Fin (2 ^ h)` (`main.tex:560`). -/
def binEncode (h : ℕ) : (Fin h → Bool) ≃ Fin (2 ^ h) where
  toFun b := ⟨binEncodeVal b, binEncodeVal_lt b⟩
  invFun := binDecode
  left_inv := binDecode_binEncodeVal
  right_inv m := Fin.ext (binEncodeVal_binDecode m)

/-- Value formula for `(binEncode h b).1`. -/
theorem binEncode_val (h : ℕ) (b : Fin h → Bool) :
    (binEncode h b).1 = binEncodeVal b := by
  rfl

/-- Inverse formula for `(binEncode h).symm m`. -/
theorem binEncode_symm_eq (h : ℕ) (m : Fin (2 ^ h)) :
    (binEncode h).symm m = binDecode m := by
  rfl

end BinaryEncoding

section MeasurementSuperoperators

/-- Split a `k`-bit string into its first `h` measured bits and remaining `k - h` unmeasured bits.
-/
def prefixSuffixEquiv (k h : ℕ) (hle : h ≤ k) :
    (Fin k → Bool) ≃ (Fin h → Bool) × (Fin (k - h) → Bool) where
  toFun x := (prefixBits k h hle x, fun j => x ⟨h + j.1, by have := j.2; omega⟩)
  invFun p i :=
    if hi : i.1 < h then p.1 ⟨i.1, hi⟩ else p.2 ⟨i.1 - h, by have := i.2; omega⟩
  left_inv x := by
    funext i
    by_cases hi : i.1 < h
    · simp only [hi, dite_true, prefixBits_apply]
      rfl
    · simp only [hi, dite_false]
      congr 1
      apply Fin.ext
      dsimp only
      omega
  right_inv p := by
    rcases p with ⟨b, r⟩
    apply Prod.ext
    · funext i
      dsimp only
      rw [prefixBits_apply]
      simp only [Fin.val_castLE, i.2, dite_true]
    · funext j
      have hnot : ¬h + j.1 < h := by omega
      simp only [hnot, dite_false]
      congr 1
      apply Fin.ext
      dsimp only
      omega

/-- Rank-one basis projector `M_m^h` on `h` qubits having `1` at the `m`-th basis state and `0`
elsewhere (`main.tex:542`). -/
noncomputable def measProj (h : ℕ) (m : Fin (2 ^ h)) :
    Matrix (Fin h → Bool) (Fin h → Bool) ℂ :=
  outcomeProjection (binEncode h) m

/-- Measurement operator `M̃_m = M_m^h ⊗ I^{k - h}` on `k` qubits (`main.tex:542`). -/
noncomputable def measOp (k h : ℕ) (hle : h ≤ k) (m : Fin (2 ^ h)) :
    Matrix (Fin k → Bool) (Fin k → Bool) ℂ :=
  Matrix.reindex (prefixSuffixEquiv k h hle).symm (prefixSuffixEquiv k h hle).symm
    (measProj h m ⊗ₖ (1 : Matrix (Fin (k - h) → Bool) (Fin (k - h) → Bool) ℂ))

/-- `M̃_m = M_m^h ⊗ I^{k - h}` coincides with the projective measurement matrix
`outcomeProjection (fun x => binEncode h (prefixBits k h hle x)) m`. -/
theorem measOp_eq_outcomeProjection (k h : ℕ) (hle : h ≤ k) (m : Fin (2 ^ h)) :
    measOp k h hle m = outcomeProjection (fun x => binEncode h (prefixBits k h hle x)) m := by
  ext y x
  rw [measOp, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    Matrix.kroneckerMap_apply, measProj, outcomeProjection_eq_diagonal,
    outcomeProjection_eq_diagonal, Matrix.diagonal_apply, Matrix.diagonal_apply, Matrix.one_apply]
  have hfst : (prefixSuffixEquiv k h hle y).1 = prefixBits k h hle y := rfl
  by_cases hyx : y = x
  · subst hyx
    simp [hfst]
  · have hpair : ¬((prefixSuffixEquiv k h hle y).1 = (prefixSuffixEquiv k h hle x).1 ∧
        (prefixSuffixEquiv k h hle y).2 = (prefixSuffixEquiv k h hle x).2) := by
      intro hboth
      exact hyx ((prefixSuffixEquiv k h hle).injective (Prod.ext hboth.1 hboth.2))
    rw [ite_eq_right hyx]
    by_cases h1 : (prefixSuffixEquiv k h hle y).1 = (prefixSuffixEquiv k h hle x).1
    · have h2 : (prefixSuffixEquiv k h hle y).2 ≠ (prefixSuffixEquiv k h hle x).2 :=
        fun h2 => hpair ⟨h1, h2⟩
      simp [h1, h2]
    · simp [h1]

/-- `measOp k h hle m` is Hermitian. -/
theorem measOp_conjTranspose (k h : ℕ) (hle : h ≤ k) (m : Fin (2 ^ h)) :
    (measOp k h hle m)ᴴ = measOp k h hle m := by
  rw [measOp_eq_outcomeProjection, outcomeProjection_conjTranspose]

/-- `measOp k h hle m` is idempotent. -/
theorem measOp_mul_self (k h : ℕ) (hle : h ≤ k) (m : Fin (2 ^ h)) :
    measOp k h hle m * measOp k h hle m = measOp k h hle m := by
  rw [measOp_eq_outcomeProjection, outcomeProjection_mul_self]

/-- The `2^h` measurement projectors sum to the identity on `k` qubits. -/
theorem sum_measOp (k h : ℕ) (hle : h ≤ k) :
    ∑ m : Fin (2 ^ h), measOp k h hle m = 1 := by
  simp_rw [measOp_eq_outcomeProjection]
  exact sum_outcomeProjection (fun x => binEncode h (prefixBits k h hle x))

/-- The Kraus measurement superoperator `ρ ↦ M̃_m * ρ * M̃_mᴴ` (`main.tex:542`). -/
noncomputable def measSuperop (k h : ℕ) (hle : h ≤ k) (m : Fin (2 ^ h)) :
    Superoperator (Fin k → Bool) :=
  Superoperator.ofKraus (measOp k h hle m)

/-- Evaluation formula for `measSuperop`. -/
theorem measSuperop_apply (k h : ℕ) (hle : h ≤ k) (m : Fin (2 ^ h))
    (ρ : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) :
    measSuperop k h hle m ρ = measOp k h hle m * ρ * (measOp k h hle m)ᴴ := by
  rw [measSuperop, Superoperator.ofKraus_apply]

/-- Every measurement superoperator `measSuperop k h hle m` is trace-nonincreasing. -/
theorem isTraceNonIncreasing_measSuperop (k h : ℕ) (hle : h ≤ k) (m : Fin (2 ^ h)) :
    (measSuperop k h hle m).IsTraceNonIncreasing := by
  apply Superoperator.isTraceNonIncreasing_ofKraus
  rw [measOp_conjTranspose, measOp_mul_self, measOp_eq_outcomeProjection,
    outcomeProjection_eq_diagonal]
  let D : Matrix (Fin k → Bool) (Fin k → Bool) ℂ :=
    Matrix.diagonal (fun x => if binEncode h (prefixBits k h hle x) = m then (0 : ℂ) else 1)
  have hdiag : (1 : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) -
      Matrix.diagonal (fun x => if binEncode h (prefixBits k h hle x) = m then (1 : ℂ) else 0) =
      Dᴴ * D := by
    ext y x
    simp only [D, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    by_cases hyx : y = x
    · subst hyx
      simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq, Pi.star_apply]
      split_ifs <;> simp
    · simp [Matrix.sub_apply, Matrix.one_apply_ne hyx, Matrix.diagonal_apply_ne _ hyx]
  rw [hdiag]
  exact Matrix.posSemidef_conjTranspose_mul_self D

/-- The sum of all `2^h` measurement superoperators is trace-preserving. -/
theorem isTracePreserving_sum_measSuperop (k h : ℕ) (hle : h ≤ k) :
    (∑ m : Fin (2 ^ h), measSuperop k h hle m).IsTracePreserving := by
  apply Superoperator.isTracePreserving_sum_ofKraus Finset.univ (measOp k h hle)
  simp_rw [measOp_conjTranspose, measOp_mul_self]
  exact sum_measOp k h hle

end MeasurementSuperoperators

section AssociatedQMCDef

/-- State space of the QMC `Q_C` associated to an SNF circuit with `n` unitaries and `h`
measurement qubits (`main.tex:538-540`): `n + 1` internal states `s₁, ..., s_{n+1}` (`step 0` to
`step n`) and `2^h` terminal outcome states `t₀, ..., t_{2^h - 1}` (`term 0` to `term (2^h - 1)`).
-/
inductive QMCState (n h : ℕ) where
  /-- Internal state `s_{i + 1}` (`0 ≤ i ≤ n`). -/
  | step (i : Fin (n + 1)) : QMCState n h
  /-- Terminal measurement-outcome state `t_m` (`0 ≤ m < 2^h`). -/
  | term (m : Fin (2 ^ h)) : QMCState n h
  deriving DecidableEq

/-- Equivalence `QMCState n h ≃ Fin (n + 1) ⊕ Fin (2 ^ h)`. -/
def qmcStateEquiv (n h : ℕ) : QMCState n h ≃ Fin (n + 1) ⊕ Fin (2 ^ h) where
  toFun
    | .step i => Sum.inl i
    | .term m => Sum.inr m
  invFun
    | Sum.inl i => .step i
    | Sum.inr m => .term m
  left_inv s := by cases s <;> rfl
  right_inv x := by cases x <;> rfl

instance instFintypeQMCState (n h : ℕ) : Fintype (QMCState n h) :=
  Fintype.ofEquiv _ (qmcStateEquiv n h).symm

/-- Total number of states in `QMCState n h` is `n + 1 + 2^h`. -/
theorem card_qmcState (n h : ℕ) : Fintype.card (QMCState n h) = n + 1 + 2 ^ h := by
  rw [Fintype.card_congr (qmcStateEquiv n h), Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]

/-- Helper sum over `QMCState n h` splitting into `.step` and `.term` states. -/
private theorem sum_qmcState {n h : ℕ} {M : Type*} [AddCommMonoid M]
    (f : QMCState n h → M) :
    ∑ s : QMCState n h, f s =
      (∑ i : Fin (n + 1), f (.step i)) + ∑ m : Fin (2 ^ h), f (.term m) := by
  rw [← Equiv.sum_comp (qmcStateEquiv n h).symm, Fintype.sum_sum_type]
  rfl

/-- Literal transition table of Definition `def:QC` (`main.tex:532`, `535-546`) **without**
absorbing self-loops on terminal states `t_m` (used to exhibit the trace-preservation failure at
`main.tex:532`). -/
noncomputable def rawAssociatedQMCTrans {k h : ℕ} (S : SNFCircuit k h) :
    QMCState S.gates.length h → QMCState S.gates.length h → Superoperator (Fin k → Bool)
  | .step i, .step j =>
    if hi : i.1 < S.gates.length then
      if j.1 = i.1 + 1 then Superoperator.ofUnitary S.gates[i.1] else 0
    else 0
  | .step i, .term m =>
    if i.1 = S.gates.length then measSuperop k h S.hle m else 0
  | .term _, _ => 0

/-- **Case-1 Counterexample (`main.tex:532` vs. `main.tex:340-351`)**: Without outgoing transitions
on terminal states `t_m`, the outgoing superoperator sum at `t_m` is identically `0` and therefore
fails the trace-preservation condition required by the Definition of QMC (`main.tex:346`). -/
theorem not_tracePreserving_without_terminal_selfLoops {k h : ℕ} (S : SNFCircuit k h)
    (m : Fin (2 ^ h)) :
    ¬ (∑ t : QMCState S.gates.length h, rawAssociatedQMCTrans S (.term m) t).IsTracePreserving := by
  intro htp
  let x₀ : Fin k → Bool := fun _ => false
  let ρ : Matrix (Fin k → Bool) (Fin k → Bool) ℂ := pureState (ket x₀)
  have hsum0 : (∑ t : QMCState S.gates.length h, rawAssociatedQMCTrans S (.term m) t) = 0 := by
    apply Finset.sum_eq_zero
    intro t _
    rfl
  have htr := htp.trace_eq ρ
  rw [hsum0, Superoperator.zero_val_apply, Matrix.trace_zero] at htr
  have hρ : ρ.trace = 1 := (isDensityMatrix_pureState (norm_ket x₀)).trace_eq_one
  rw [hρ] at htr
  exact zero_ne_one htr

/-- Repaired transition table for Definition `def:QC` (`main.tex:535-546`): identical to
`rawAssociatedQMCTrans` on all internal states `s_i` (`1 ≤ i ≤ n + 1`), with absorbing identity
self-loops `Q_C(t_m, t_m) = I_H` on terminal states `t_m` so every state satisfies QMC
trace-preservation (`main.tex:346`). -/
noncomputable def associatedQMCTrans {k h : ℕ} (S : SNFCircuit k h) :
    QMCState S.gates.length h → QMCState S.gates.length h → Superoperator (Fin k → Bool)
  | .step i, .step j =>
    if hi : i.1 < S.gates.length then
      if j.1 = i.1 + 1 then Superoperator.ofUnitary S.gates[i.1] else 0
    else 0
  | .step i, .term m =>
    if i.1 = S.gates.length then measSuperop k h S.hle m else 0
  | .term m, .term m' =>
    if m' = m then Superoperator.id else 0
  | .term _, .step _ => 0

/-- **Definition `def:QC` (`main.tex:535-546`)**: The Quantum Markov Chain `Q_C` associated to a
Strong Normal Form circuit `S = ⟨k, [U₁, ..., Uₙ], h⟩`, with absorbing identity self-loops on
terminal states `t_m`. -/
noncomputable def associatedQMC {k h : ℕ} (S : SNFCircuit k h) :
    QuantumMarkovChain (QMCState S.gates.length h) (Fin k → Bool) (QMCState S.gates.length h) where
  trans := associatedQMCTrans S
  trans_noninc s t := by
    cases s with
    | step i =>
      cases t with
      | step j =>
        dsimp only [associatedQMCTrans]
        split_ifs
        · exact (Superoperator.isTracePreserving_ofUnitary _).isTraceNonIncreasing
        · exact Superoperator.isTraceNonIncreasing_zero
        · exact Superoperator.isTraceNonIncreasing_zero
      | term m =>
        dsimp only [associatedQMCTrans]
        split_ifs
        · exact isTraceNonIncreasing_measSuperop k h S.hle m
        · exact Superoperator.isTraceNonIncreasing_zero
    | term m =>
      cases t with
      | step j => exact Superoperator.isTraceNonIncreasing_zero
      | term m' =>
        dsimp only [associatedQMCTrans]
        split_ifs
        · exact Superoperator.isTracePreserving_id.isTraceNonIncreasing
        · exact Superoperator.isTraceNonIncreasing_zero
  sum_trans_tracePreserving s := by
    rw [sum_qmcState]
    cases s with
    | step i =>
      by_cases hi : i.1 < S.gates.length
      · have hne : i.1 ≠ S.gates.length := Nat.ne_of_lt hi
        have hterm0 : ∑ m : Fin (2 ^ h), associatedQMCTrans S (.step i) (.term m) = 0 := by
          apply Finset.sum_eq_zero
          intro m _
          simp [associatedQMCTrans, hne]
        have hstep : ∑ j : Fin (S.gates.length + 1), associatedQMCTrans S (.step i) (.step j) =
            Superoperator.ofUnitary S.gates[i.1] := by
          let j₀ : Fin (S.gates.length + 1) := ⟨i.1 + 1, Nat.succ_lt_succ hi⟩
          rw [Finset.sum_eq_single j₀]
          · simp [associatedQMCTrans, hi, j₀]
          · intro j _ hjne
            have hjval : j.1 ≠ i.1 + 1 := fun hval => hjne (Fin.ext hval)
            simp [associatedQMCTrans, hi, hjval]
          · intro habs; exact absurd (Finset.mem_univ j₀) habs
        rw [hterm0, add_zero, hstep]
        exact Superoperator.isTracePreserving_ofUnitary _
      · have heq : i.1 = S.gates.length := by have := i.2; omega
        have hstep0 : ∑ j : Fin (S.gates.length + 1), associatedQMCTrans S (.step i) (.step j) =
            0 := by
          apply Finset.sum_eq_zero
          intro j _
          simp [associatedQMCTrans, hi]
        have hterm : ∑ m : Fin (2 ^ h), associatedQMCTrans S (.step i) (.term m) =
            ∑ m : Fin (2 ^ h), measSuperop k h S.hle m := by
          refine Finset.sum_congr rfl fun m _ => ?_
          simp [associatedQMCTrans, heq]
        rw [hstep0, zero_add, hterm]
        exact isTracePreserving_sum_measSuperop k h S.hle
    | term m =>
      have hstep0 : ∑ j : Fin (S.gates.length + 1), associatedQMCTrans S (.term m) (.step j) =
          0 := by
        apply Finset.sum_eq_zero
        intro _ _
        rfl
      have hterm : ∑ m' : Fin (2 ^ h), associatedQMCTrans S (.term m) (.term m') =
          Superoperator.id := by
        rw [Finset.sum_eq_single m]
        · simp [associatedQMCTrans]
        · intro m' _ hne
          simp [associatedQMCTrans, hne]
        · intro habs; exact absurd (Finset.mem_univ m) habs
      rw [hstep0, zero_add, hterm]
      exact Superoperator.isTracePreserving_id
  label s := {s}

/-- Unitary transition `Q_C(s_{i+1}, s_{i+2}) = SO(U_{i+1})` for `i < n` (`main.tex:541`). -/
theorem associatedQMC_trans_step_succ {k h : ℕ} (S : SNFCircuit k h) (i : Fin S.gates.length) :
    (associatedQMC S).trans (.step ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
      (.step ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) = Superoperator.ofUnitary S.gates[i.1] := by
  change associatedQMCTrans S (.step ⟨i.1, _⟩) (.step ⟨i.1 + 1, _⟩) = _
  simp [associatedQMCTrans, i.2]

/-- Measurement transition `Q_C(s_{n+1}, t_m) = M̃_m` (`main.tex:542`). -/
theorem associatedQMC_trans_last_term {k h : ℕ} (S : SNFCircuit k h) (m : Fin (2 ^ h)) :
    (associatedQMC S).trans (.step (Fin.last S.gates.length)) (.term m) =
      measSuperop k h S.hle m := by
  change associatedQMCTrans S (.step (Fin.last S.gates.length)) (.term m) = _
  simp [associatedQMCTrans]

/-- Absorbing identity self-loop `Q_C(t_m, t_m) = I_H`. -/
theorem associatedQMC_trans_term_self {k h : ℕ} (S : SNFCircuit k h) (m : Fin (2 ^ h)) :
    (associatedQMC S).trans (.term m) (.term m) = Superoperator.id := by
  change associatedQMCTrans S (.term m) (.term m) = _
  simp [associatedQMCTrans]

end AssociatedQMCDef

section LemmaQMCQC

/-- Helper connecting `unitaryEquiv U` to `(U : Matrix _ _ ℂ).toEuclideanLin`. -/
private theorem unitaryEquiv_eq_toEuclideanLin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (τ : EuclideanSpace ℂ ι) :
    unitaryEquiv U τ = (U : Matrix ι ι ℂ).toEuclideanLin τ := by
  ext y
  rw [unitaryEquiv_apply]
  rfl

/-- **Lemma `QMCQC`, part (1), forward direction (`main.tex:559`)**: if `U_i |τ⟩ = |ψ⟩`, then
`Q_C(s_i, s_{i+1})(|τ⟩⟨τ|) = |ψ⟩⟨ψ|`. -/
theorem lemma_QMCQC_part1_mp {k h : ℕ} (S : SNFCircuit k h) (i : Fin S.gates.length)
    (τ ψ : Qubits k) (heq : unitaryEquiv S.gates[i.1] τ = ψ) :
    (associatedQMC S).trans (.step ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
      (.step ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) (pureState τ) = pureState ψ := by
  rw [associatedQMC_trans_step_succ, Superoperator.ofUnitary_pureState,
    ← unitaryEquiv_eq_toEuclideanLin, heq]

/-- **Lemma `QMCQC`, part (1), sharp repair (`main.tex:559`)**:
`Q_C(s_i, s_{i+1})(|τ⟩⟨τ|) = |ψ⟩⟨ψ|` if and only if `U_i |τ⟩` and `|ψ⟩` agree up to a
unit-modulus global phase `c ∈ ℂ` (`‖c‖ = 1`). -/
theorem lemma_QMCQC_part1_iff {k h : ℕ} (S : SNFCircuit k h) (i : Fin S.gates.length)
    (τ ψ : Qubits k) :
    (associatedQMC S).trans (.step ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
        (.step ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) (pureState τ) = pureState ψ ↔
      ∃ c : ℂ, ‖c‖ = 1 ∧ unitaryEquiv S.gates[i.1] τ = c • ψ := by
  rw [associatedQMC_trans_step_succ, ofUnitary_pureState_eq_iff_exists_phase]
  simp_rw [unitaryEquiv_eq_toEuclideanLin]

/-- **Case-1 Counterexample to the literal reverse implication of Lemma `QMCQC`(1)
(`main.tex:559`)**: instantiated directly on the 1-qubit SNF circuit `S = ⟨1, [I], 1⟩` with
unit states `|τ⟩ = |0⟩` and `|ψ⟩ = -|0⟩`. -/
theorem not_lemma_QMCQC_part1_literal_iff :
    ¬ (∀ (S : SNFCircuit 1 1) (i : Fin S.gates.length) (τ ψ : Qubits 1),
        ‖τ‖ = 1 → ‖ψ‖ = 1 →
        (unitaryEquiv S.gates[i.1] τ = ψ ↔
          (associatedQMC S).trans (.step ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
            (.step ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) (pureState τ) = pureState ψ)) := by
  intro hall
  let S : SNFCircuit 1 1 := ⟨[1], le_rfl⟩
  let x₀ : Fin 1 → Bool := fun _ => false
  let τ : Qubits 1 := ket x₀
  let ψ : Qubits 1 := -ket x₀
  have hτ : ‖τ‖ = 1 := norm_ket x₀
  have hψ : ‖ψ‖ = 1 := by simp [ψ, norm_ket]
  have hSO : (associatedQMC S).trans (.step ⟨0, by decide⟩) (.step ⟨1, by decide⟩) (pureState τ) =
      pureState ψ := by
    rw [associatedQMC_trans_step_succ S ⟨0, by decide⟩]
    simp [S, Superoperator.ofUnitary_one, τ, ψ]
  have heq := (hall S ⟨0, by decide⟩ τ ψ hτ hψ).mpr hSO
  have h1 : unitaryEquiv (1 : Gate 1) τ = τ := unitaryEquiv_one τ
  change unitaryEquiv (1 : Gate 1) τ = ψ at heq
  rw [h1] at heq
  have hval : (1 : ℂ) = -1 := by
    simpa [τ, ψ, ket_apply] using congrFun (congrArg WithLp.ofLp heq) x₀
  norm_num at hval

/-- Helper expressing `measSuperop` on a pure state via `projOutcomes` on the prefix predicate. -/
theorem measSuperop_pureState_eq {k h : ℕ} (hle : h ≤ k) (b : Fin h → Bool) (ψ : Qubits k) :
    measSuperop k h hle (binEncode h b) (pureState ψ) =
      pureState (projOutcomes (fun x => prefixBits k h hle x = b) ψ) := by
  rw [measSuperop, Superoperator.ofKraus_pureState, measOp_eq_outcomeProjection,
    outcomeProjection_toEuclideanLin]
  congr 2
  ext x
  simp only [projOutcomes_apply, (binEncode h).apply_eq_iff_eq]

/-- **Lemma `QMCQC`, part (2), probability identity (`main.tex:563`)**: for `ψ = F(C)(|τ⟩)` and
`m = bin(b₁ ... bₕ)`, the circuit measurement probability `M(C)(|τ⟩, b)` equals
`qprob(Q_C(s_{n+1}, t_m), |ψ⟩⟨ψ|)` (and as a complex trace, `tr(M̃_m |ψ⟩⟨ψ| M̃_mᴴ)`). -/
theorem lemma_QMCQC_part2_prob {k h : ℕ} (S : SNFCircuit k h) (τ : Qubits k)
    (b : Fin h → Bool) :
    S.measProb τ b =
      qprob ((associatedQMC S).trans (.step (Fin.last S.gates.length)) (.term (binEncode h b)))
        (pureState (S.evalState τ)) ∧
    ((S.measProb τ b : ℝ) : ℂ) =
      (measOp k h S.hle (binEncode h b) * pureState (S.evalState τ) *
        (measOp k h S.hle (binEncode h b))ᴴ).trace := by
  have htr :
      (measSuperop k h S.hle (binEncode h b) (pureState (S.evalState τ))).trace =
        ((S.measProb τ b : ℝ) : ℂ) := by
    rw [measSuperop_pureState_eq, trace_pureState, norm_projOutcomes_sq, S.measProb_eq]
  constructor
  · rw [qprob_eq, associatedQMC_trans_last_term, htr, Complex.ofReal_re]
  · rw [← measSuperop_apply, htr]

/-- **Lemma `QMCQC`, part (2), unnormalized post-measurement state (`main.tex:567`)**:
`Q_C(s_{n+1}, t_m)(|ψ⟩⟨ψ|) = |φ_b⟩⟨φ_b|` where `φ_b = projOutcomes (prefix = b) ψ` is supported
exclusively on computational basis strings with prefix `b` and has trace `M(C)(|τ⟩, b)`. -/
theorem lemma_QMCQC_part2_postState_unnormalized {k h : ℕ} (S : SNFCircuit k h) (τ : Qubits k)
    (b : Fin h → Bool) :
    let φ := projOutcomes (fun x => prefixBits k h S.hle x = b) (S.evalState τ)
    (associatedQMC S).trans (.step (Fin.last S.gates.length)) (.term (binEncode h b))
        (pureState (S.evalState τ)) = pureState φ ∧
      (∀ x : Fin k → Bool, prefixBits k h S.hle x ≠ b → φ.ofLp x = 0) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [associatedQMC_trans_last_term, measSuperop_pureState_eq]
  · intro x hx
    simp [projOutcomes_apply, hx]

/-- **Lemma `QMCQC`, part (2), normalized post-measurement state (sharp repair of `main.tex:567`
following `main.tex:247`)**: whenever `0 < M(C)(|τ⟩, b)`, normalizing
`Q_C(s_{n+1}, t_m)(|ψ⟩⟨ψ|)` yields a unit pure state `|φ⟩⟨φ|` (`‖φ‖ = 1`) supported exclusively on
computational basis strings starting with `(b₁, ..., bₕ)`. -/
theorem lemma_QMCQC_part2_postState_normalized {k h : ℕ} (S : SNFCircuit k h) (τ : Qubits k)
    (b : Fin h → Bool) (hpos : 0 < S.measProb τ b) :
    ∃ φ : Qubits k, ‖φ‖ = 1 ∧
      (∀ x : Fin k → Bool, prefixBits k h S.hle x ≠ b → φ.ofLp x = 0) ∧
      normalizeDensity
        ((associatedQMC S).trans (.step (Fin.last S.gates.length)) (.term (binEncode h b))
          (pureState (S.evalState τ))) = pureState φ := by
  have htr_pos :
      0 < (measSuperop k h S.hle (binEncode h b) (pureState (S.evalState τ))).trace.re := by
    have hprob := (lemma_QMCQC_part2_prob S τ b).1
    rw [qprob_eq, associatedQMC_trans_last_term] at hprob
    linarith
  obtain ⟨hnorm_eq, hunit⟩ :=
    normalizeDensity_ofKraus_pureState (measOp k h S.hle (binEncode h b)) (S.evalState τ) htr_pos
  refine ⟨_, hunit, ?_, ?_⟩
  · intro x hx
    have hproj :
        ((measOp k h S.hle (binEncode h b)).toEuclideanLin (S.evalState τ)).ofLp x = 0 := by
      rw [measOp_eq_outcomeProjection, outcomeProjection_toEuclideanLin, projOutcomes_apply]
      have hne : binEncode h (prefixBits k h S.hle x) ≠ binEncode h b :=
        fun heq => hx ((binEncode h).injective heq)
      simp [hne]
    simp [hproj]
  · rw [associatedQMC_trans_last_term]
    exact hnorm_eq

/-- **Case-1 Counterexample to the literal unnormalized unit-state claim at `main.tex:567`**:
for the 1-qubit Hadamard SNF circuit `S = ⟨1, [H], 1⟩` on `|0⟩` and outcome `b = (false)`,
`Q_C(s₂, t₀)(|ψ⟩⟨ψ|)` has trace `1/2 ≠ 1` and hence cannot equal `|φ⟩⟨φ|` for any unit vector `φ`.
-/
theorem not_lemma_QMCQC_part2_literal_unit_state :
    let S : SNFCircuit 1 1 := ⟨[Gate.hadamard], le_rfl⟩
    let τ : Qubits 1 := ket (fun _ => false)
    let b : Fin 1 → Bool := fun _ => false
    ∀ φ : Qubits 1, ‖φ‖ = 1 →
      (associatedQMC S).trans (.step (Fin.last 1)) (.term (binEncode 1 b))
        (pureState (S.evalState τ)) ≠ pureState φ := by
  intro S τ b φ hφ heq
  have htr1 :
      ((associatedQMC S).trans (.step (Fin.last 1)) (.term (binEncode 1 b))
        (pureState (S.evalState τ))).trace = 1 := by
    rw [heq, trace_pureState, hφ, one_pow, Complex.ofReal_one]
  have hprob := (lemma_QMCQC_part2_prob S τ b).1
  dsimp only [S, List.length_cons, List.length_nil] at hprob
  rw [qprob_eq, htr1, Complex.one_re] at hprob
  have hmeas : S.measProb τ b = 1 / 2 := by
    rw [S.measProb_eq, S.evalState_eq, S.unitary_eq]
    have hprod : gateListProd [Gate.hadamard] = Gate.hadamard := by
      rw [gateListProd_cons, gateListProd_nil, one_mul]
    rw [hprod]
    have hfilt : (Finset.univ.filter fun x : Fin 1 → Bool => prefixBits 1 1 le_rfl x = b) =
        {b} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hx; funext i; simpa [prefixBits_apply] using congrFun hx i
      · rintro rfl; funext i; rw [prefixBits_apply]
    rw [hfilt]
    unfold measureProb
    rw [Finset.sum_singleton, unitaryEquiv_apply]
    have hmul : ((Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) *ᵥ τ.ofLp) b =
        ((Real.sqrt 2)⁻¹ : ℝ) := by
      simp only [Matrix.mulVec, dotProduct, τ, ket_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Gate.hadamard_apply, b, Bool.and_self,
        Bool.false_eq_true, one_mul]
    rw [hmul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)),
      inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  linarith

end LemmaQMCQC

section EndToEndReachability

/-- Path of internal states `[s_{r+2}, ..., s_{n+1}]` starting after index `r`. -/
def circuitSuffixPath (n h : ℕ) (r : ℕ) : List (QMCState n h) :=
  (List.finRange (n - r)).map fun j => .step ⟨r + 1 + j.1, by omega⟩

/-- Full path of internal states `[s₂, ..., s_{n+1}]` through an `n`-gate SNF circuit. -/
def circuitStepPath (n h : ℕ) : List (QMCState n h) :=
  circuitSuffixPath n h 0

/-- Full path `[s₂, ..., s_{n+1}, t_m]` from input state `s₁` to terminal outcome state `t_m`. -/
def circuitTermPath (n h : ℕ) (m : Fin (2 ^ h)) : List (QMCState n h) :=
  circuitStepPath n h ++ [.term m]

private theorem circuitSuffixPath_eq_nil (n h : ℕ) : circuitSuffixPath n h n = [] := by
  simp [circuitSuffixPath]

private theorem circuitSuffixPath_cons (n h r : ℕ) (hr : r < n) :
    circuitSuffixPath n h r =
      .step ⟨r + 1, Nat.succ_lt_succ hr⟩ :: circuitSuffixPath n h (r + 1) := by
  simp only [circuitSuffixPath]
  apply List.ext_getElem
  · simp; omega
  · intro idx h1 h2
    cases idx with
    | zero => simp
    | succ idx' =>
      simp only [List.getElem_map, List.getElem_finRange, List.getElem_cons_succ, Fin.cast_mk,
        QMCState.step.injEq]
      apply Fin.ext
      dsimp only
      omega

private theorem associatedQMC_pathSuperoperator_suffix {k h : ℕ} (S : SNFCircuit k h) :
    ∀ (m r : ℕ) (hr : r ≤ S.gates.length), S.gates.length - r = m →
      (associatedQMC S).pathSuperoperator (.step ⟨r, Nat.lt_succ_of_le hr⟩)
          (circuitSuffixPath S.gates.length h r) =
        Superoperator.ofUnitary (gateListProd (S.gates.drop r))
  | 0, r, hr, hm => by
    have hrn : r = S.gates.length := by omega
    subst r
    rw [circuitSuffixPath_eq_nil, QuantumMarkovChain.pathSuperoperator_nil, List.drop_length,
      gateListProd_nil, Superoperator.ofUnitary_one]
  | m + 1, r, hr, hm => by
    have hrlt : r < S.gates.length := by omega
    rw [circuitSuffixPath_cons _ _ _ hrlt, QuantumMarkovChain.pathSuperoperator_cons,
      associatedQMC_pathSuperoperator_suffix S m (r + 1) hrlt (by omega),
      associatedQMC_trans_step_succ S ⟨r, hrlt⟩, ← Superoperator.ofUnitary_mul,
      ← gateListProd_cons, ← List.drop_eq_getElem_cons hrlt]

/-- Along the internal path `s₁ → s₂ → ⋯ → s_{n+1}`, the composed QMC superoperator equals
`SO(Uₙ ⋯ U₁) = SO(S.unitary)`. -/
theorem associatedQMC_pathSuperoperator_steps {k h : ℕ} (S : SNFCircuit k h) :
    (associatedQMC S).pathSuperoperator (.step ⟨0, Nat.zero_lt_succ _⟩)
        (circuitStepPath S.gates.length h) =
      Superoperator.ofUnitary S.unitary := by
  simpa [circuitStepPath, S.unitary_eq] using
    associatedQMC_pathSuperoperator_suffix S S.gates.length 0 (Nat.zero_le _) (Nat.sub_zero _)

private theorem getLastD_circuitStepPath (n h : ℕ) :
    (circuitStepPath n h).getLastD (.step ⟨0, Nat.zero_lt_succ n⟩) = .step (Fin.last n) := by
  cases n with
  | zero =>
    simp [circuitStepPath, circuitSuffixPath, Fin.last]
  | succ m =>
    have hsplit : circuitStepPath (m + 1) h =
        ((List.finRange m).map fun j : Fin m =>
            QMCState.step ⟨1 + j.1, by omega⟩) ++ [.step (Fin.last (m + 1))] := by
      simp only [circuitStepPath, circuitSuffixPath, Nat.sub_zero, List.finRange_succ_last,
        List.map_append, List.map_singleton, List.map_map]
      congr 1
      congr 1
      congr 1
      apply Fin.ext
      simp [Fin.last]
      omega
    rw [hsplit, List.getLastD_concat]

/-- Along the full path `s₁ → ⋯ → s_{n+1} → t_m`, the composed QMC superoperator equals
`measSuperop m ∘ SO(S.unitary)`. -/
theorem associatedQMC_pathSuperoperator_term {k h : ℕ} (S : SNFCircuit k h) (m : Fin (2 ^ h)) :
    (associatedQMC S).pathSuperoperator (.step ⟨0, Nat.zero_lt_succ _⟩)
        (circuitTermPath S.gates.length h m) =
      (measSuperop k h S.hle m).comp (Superoperator.ofUnitary S.unitary) := by
  rw [circuitTermPath, QuantumMarkovChain.pathSuperoperator_append_singleton,
    getLastD_circuitStepPath, associatedQMC_trans_last_term, associatedQMC_pathSuperoperator_steps]

/-- Path satisfaction probability in `associatedQMC S` equals circuit measurement probability
`S.measProb τ b`. -/
theorem qprob_associatedQMC_path_term {k h : ℕ} (S : SNFCircuit k h) (τ : Qubits k)
    (b : Fin h → Bool) :
    qprob ((associatedQMC S).pathSuperoperator (.step ⟨0, Nat.zero_lt_succ _⟩)
        (circuitTermPath S.gates.length h (binEncode h b))) (pureState τ) =
      S.measProb τ b := by
  rw [associatedQMC_pathSuperoperator_term, qprob_eq, Superoperator.comp_apply,
    Superoperator.ofUnitary_pureState, ← unitaryEquiv_eq_toEuclideanLin, ← S.evalState_eq,
    (lemma_QMCQC_part2_prob S τ b).1, qprob_eq, associatedQMC_trans_last_term]

private theorem superop_zero_comp {ι : Type*} [Fintype ι] [DecidableEq ι] (E : Superoperator ι) :
    (0 : Superoperator ι).comp E = 0 :=
  Superoperator.ext fun ρ => by simp

private theorem superop_comp_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (E : Superoperator ι) :
    E.comp 0 = 0 :=
  Superoperator.ext fun ρ => by
    rw [Superoperator.comp_apply, Superoperator.zero_val_apply, map_zero]

private theorem associatedQMC_boundedUntil_suffix {k h : ℕ} (S : SNFCircuit k h) (m : Fin (2 ^ h)) :
    ∀ (d r : ℕ) (hr : r ≤ S.gates.length), S.gates.length - r = d →
      (associatedQMC S).boundedUntilSuperop (fun _ => True) (fun s => s = .term m)
          (d + 1) (.step ⟨r, Nat.lt_succ_of_le hr⟩) =
        (measSuperop k h S.hle m).comp (Superoperator.ofUnitary (gateListProd (S.gates.drop r)))
  | 0, r, hr, hm => by
    have hrn : r = S.gates.length := by omega
    subst r
    rw [QuantumMarkovChain.boundedUntilSuperop_succ,
      ite_eq_right (by intro h; cases h), ite_eq_left trivial, sum_qmcState]
    have hstep0 : ∑ j : Fin (S.gates.length + 1),
        ((associatedQMC S).boundedUntilSuperop (fun _ => True) (fun s => s = .term m) 0
          (.step j)).comp ((associatedQMC S).trans
            (.step ⟨S.gates.length, Nat.lt_succ_self _⟩) (.step j)) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [QuantumMarkovChain.boundedUntilSuperop_zero,
        ite_eq_right (by intro h; cases h), superop_zero_comp]
    have hterm : ∑ m' : Fin (2 ^ h),
        ((associatedQMC S).boundedUntilSuperop (fun _ => True) (fun s => s = .term m) 0
          (.term m')).comp ((associatedQMC S).trans
            (.step ⟨S.gates.length, Nat.lt_succ_self _⟩) (.term m')) =
        measSuperop k h S.hle m := by
      rw [Finset.sum_eq_single m]
      · rw [QuantumMarkovChain.boundedUntilSuperop_zero, ite_eq_left rfl, Superoperator.id_comp]
        exact associatedQMC_trans_last_term S m
      · intro m' _ hne
        have hne' : ¬(QMCState.term (n := S.gates.length) m' = .term m) :=
          fun heq => hne (QMCState.term.inj heq)
        rw [QuantumMarkovChain.boundedUntilSuperop_zero, ite_eq_right hne', superop_zero_comp]
      · intro habs; exact absurd (Finset.mem_univ m) habs
    rw [hstep0, zero_add, hterm, List.drop_length, gateListProd_nil,
      Superoperator.ofUnitary_one, Superoperator.comp_id]
  | d + 1, r, hr, hm => by
    have hrlt : r < S.gates.length := by omega
    rw [QuantumMarkovChain.boundedUntilSuperop_succ,
      ite_eq_right (by intro h; cases h), ite_eq_left trivial, sum_qmcState]
    have hterm0 : ∑ m' : Fin (2 ^ h),
        ((associatedQMC S).boundedUntilSuperop (fun _ => True) (fun s => s = .term m) (d + 1)
          (.term m')).comp ((associatedQMC S).trans
            (.step ⟨r, Nat.lt_succ_of_le hr⟩) (.term m')) = 0 := by
      apply Finset.sum_eq_zero
      intro m' _
      have htrans0 : (associatedQMC S).trans (.step ⟨r, Nat.lt_succ_of_le hr⟩) (.term m') = 0 := by
        change associatedQMCTrans S (.step ⟨r, Nat.lt_succ_of_le hr⟩) (.term m') = 0
        simp [associatedQMCTrans, Nat.ne_of_lt hrlt]
      rw [htrans0, superop_comp_zero]
    let j₀ : Fin (S.gates.length + 1) := ⟨r + 1, Nat.succ_lt_succ hrlt⟩
    have hstep : ∑ j : Fin (S.gates.length + 1),
        ((associatedQMC S).boundedUntilSuperop (fun _ => True) (fun s => s = .term m) (d + 1)
          (.step j)).comp ((associatedQMC S).trans
            (.step ⟨r, Nat.lt_succ_of_le hr⟩) (.step j)) =
        ((associatedQMC S).boundedUntilSuperop (fun _ => True) (fun s => s = .term m) (d + 1)
          (.step j₀)).comp ((associatedQMC S).trans
            (.step ⟨r, Nat.lt_succ_of_le hr⟩) (.step j₀)) := by
      rw [Finset.sum_eq_single j₀]
      · intro j _ hjne
        have htrans0 : (associatedQMC S).trans (.step ⟨r, Nat.lt_succ_of_le hr⟩) (.step j) = 0 := by
          change associatedQMCTrans S (.step ⟨r, Nat.lt_succ_of_le hr⟩) (.step j) = 0
          have hjval : j.1 ≠ r + 1 := fun hval => hjne (Fin.ext hval)
          simp [associatedQMCTrans, hrlt, hjval]
        rw [htrans0, superop_comp_zero]
      · intro habs; exact absurd (Finset.mem_univ j₀) habs
    rw [hterm0, add_zero, hstep,
      associatedQMC_boundedUntil_suffix S m d (r + 1) hrlt (by omega),
      associatedQMC_trans_step_succ S ⟨r, hrlt⟩, Superoperator.comp_assoc,
      ← Superoperator.ofUnitary_mul, ← gateListProd_cons, ← List.drop_eq_getElem_cons hrlt]

/-- **QCTL Bounded-Until Correspondence (`main.tex:575-576`)**: the QPMC bounded-until superoperator
`Q=? [true U^{≤ n+1} (state = t_m)]` from initial state `s₁` of `associatedQMC S` evaluates to
`measSuperop m ∘ SO(S.unitary)`, and its `qprob` on `|τ⟩⟨τ|` equals `S.measProb τ b`. -/
theorem associatedQMC_boundedUntil_term {k h : ℕ} (S : SNFCircuit k h) (τ : Qubits k)
    (b : Fin h → Bool) :
    (associatedQMC S).boundedUntilSuperop (fun _ => True) (fun s => s = .term (binEncode h b))
        (S.gates.length + 1) (.step ⟨0, Nat.zero_lt_succ _⟩) =
      (measSuperop k h S.hle (binEncode h b)).comp (Superoperator.ofUnitary S.unitary) ∧
    qprob ((associatedQMC S).boundedUntilSuperop (fun _ => True)
        (fun s => s = .term (binEncode h b)) (S.gates.length + 1) (.step ⟨0, Nat.zero_lt_succ _⟩))
        (pureState τ) =
      S.measProb τ b := by
  have hop := associatedQMC_boundedUntil_suffix S (binEncode h b) S.gates.length 0
    (Nat.zero_le _) (Nat.sub_zero _)
  simp only [List.drop_zero, ← S.unitary_eq] at hop
  refine ⟨hop, ?_⟩
  rw [hop, ← associatedQMC_pathSuperoperator_term, qprob_associatedQMC_path_term]

end EndToEndReachability

section AlgorithmTranslate

variable {k h : ℕ} {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- **Algorithm `Translate` (`main.tex:592-605`, binary-SWAP variant)**: composes
`toNormalForm` (Lemma `NF`), `toSNFBinarySwapOfNF` (Lemma `SNF`), and `associatedQMC`
(Definition `def:QC`) to map an arbitrary DAG quantum circuit `C` into an equivalent QMC. -/
noncomputable def translateBinarySwap (C : QuantumCircuit k h V E) :
    QuantumMarkovChain (QMCState (toSNFBinarySwap C).gates.length h) (Fin k → Bool)
      (QMCState (toSNFBinarySwap C).gates.length h) :=
  associatedQMC (toSNFBinarySwap C)

/-- **Algorithm `Translate` (`main.tex:606-607`, generalized-SWAP optimization)**: composes
`toNormalForm` (Lemma `NF`), `toSNFGenSwapOfNF`, and `associatedQMC` to map an arbitrary DAG
quantum circuit `C` into an equivalent QMC with `2n + 2` internal states (`O(n)`). -/
noncomputable def translateGenSwap (C : QuantumCircuit k h V E) :
    QuantumMarkovChain (QMCState (toSNFGenSwap C).gates.length h) (Fin k → Bool)
      (QMCState (toSNFGenSwap C).gates.length h) :=
  associatedQMC (toSNFGenSwap C)

/-- End-to-end semantic correctness of `translateBinarySwap` (`main.tex:600`): the QPMC
bounded-until probability of reaching terminal outcome `t_{bin(b)}` equals `C.measProb τ b`. -/
theorem translateBinarySwap_qprob_boundedUntil (C : QuantumCircuit k h V E) (τ : Qubits k)
    (b : Fin h → Bool) :
    qprob ((translateBinarySwap C).boundedUntilSuperop (fun _ => True)
        (fun s => s = .term (binEncode h b)) ((toSNFBinarySwap C).gates.length + 1)
        (.step ⟨0, Nat.zero_lt_succ _⟩)) (pureState τ) =
      C.measProb τ b := by
  rw [translateBinarySwap, (associatedQMC_boundedUntil_term (toSNFBinarySwap C) τ b).2,
    SNFCircuit.measProb_eq, SNFCircuit.evalState_eq, unitary_toSNFBinarySwap,
    QuantumCircuit.measProb_eq, QuantumCircuit.evalState_eq]

/-- End-to-end semantic correctness of `translateGenSwap` (`main.tex:600`, `606-607`): the QPMC
bounded-until probability of reaching terminal outcome `t_{bin(b)}` equals `C.measProb τ b`. -/
theorem translateGenSwap_qprob_boundedUntil (C : QuantumCircuit k h V E) (τ : Qubits k)
    (b : Fin h → Bool) :
    qprob ((translateGenSwap C).boundedUntilSuperop (fun _ => True)
        (fun s => s = .term (binEncode h b)) ((toSNFGenSwap C).gates.length + 1)
        (.step ⟨0, Nat.zero_lt_succ _⟩)) (pureState τ) =
      C.measProb τ b := by
  rw [translateGenSwap, (associatedQMC_boundedUntil_term (toSNFGenSwap C) τ b).2,
    SNFCircuit.measProb_eq, SNFCircuit.evalState_eq, unitary_toSNFGenSwap,
    QuantumCircuit.measProb_eq, QuantumCircuit.evalState_eq]

/-- Internal-state complexity bound for binary-SWAP `Translate` (`main.tex:603-605`): at most
`n + 1 + (n + 1) * (k * (k - 1) / 2)` internal states (`O(n * k^2)`). -/
theorem translateBinarySwap_numInternalStates_le (C : QuantumCircuit k h V E) :
    Fintype.card (Fin ((toSNFBinarySwap C).gates.length + 1)) ≤
      C.numUnitary + 1 + (C.numUnitary + 1) * (k * (k - 1) / 2) := by
  rw [Fintype.card_fin]
  have hlen := toSNFBinarySwap_length_le C
  omega

/-- Internal-state complexity bound for generalized-SWAP `Translate` (`main.tex:606-607`):
exactly `2 * n + 2` internal states (`O(n)`). -/
theorem translateGenSwap_numInternalStates (C : QuantumCircuit k h V E) :
    Fintype.card (Fin ((toSNFGenSwap C).gates.length + 1)) = 2 * C.numUnitary + 2 := by
  rw [Fintype.card_fin, toSNFGenSwap_length]

end AlgorithmTranslate

end Papers.arxiv_1708_06312
