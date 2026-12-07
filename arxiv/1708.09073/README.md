# Model Checking Regular Language Constraints (`arXiv:1708.09073`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Arlen Cox and Jason Leasure, *Model Checking Regular Language
Constraints* (`arXiv:1708.09073`, 2017), proving all main theorems (Theorems 1, 2, and 3), the
Section 4.2 bounded-history anchor semantics, the Section 5 reversed deterministic
transition-system construction, and all worked examples unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Model Checking Regular Language Constraints*
- **Author(s)**: Arlen Cox, Jason Leasure
- **Copyright**: Copyright © 2017 Arlen Cox, Jason Leasure (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1708.09073 (`arXiv:1708.09073v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Results

| Paper Item (`main.tex`) | Lean Declaration (`namespace Papers.arxiv_1708_09073`) |
| --- | --- |
| Transition systems & safety invariants (`main.tex:111–113, 157`) | `Path`, `exists_path_iff_mTr`, `IsInvariantValid`, `IsCounterexample`, `language_eq_zero_iff_isInvariantValid` |
| BFA, substitution semantics & Boolean ops (`main.tex:171–209`) | `BFA`, `BFA.toNFA`, `BFA.acceptsSubst`, `BFA.mem_language_toNFA_iff_acceptsSubst`, `BFA.language_union`, `BFA.language_inter`, `BFA.language_compl` |
| `NFA-to-BFA` (`main.tex:180–184`) | `nfaToBfa`, `language_nfaToBfa` |
| `Re-to-NFA` (Thompson + $O(n^3)$ Warshall ε-elim, `main.tex:226–233, 274`) | `reToFinEpsNFA`, `warshallClosure`, `elimEps`, `reToFinNFA`, `reToFinNFA_stateCount_le`, `language_reToFinNFA` |
| `BFA-to-TS` (`main.tex:242–258`) | `BoolTS`, `bfaToTs`, `bfaToTs_toNA_eq`, `isCounterexample_bfaToTs_iff` |
| **Theorem 1** (Polynomial time encoding, `main.tex:270–272`) | `smtToTs_size_le`, `smtToTsFin_size_le`, `smtToRPN_injective`, `length_smtToRPN`, `encodeTSList_injective`, `encodeTSList_length_le`, `exec_compileSmt`, `polynomial_time_encoding` |
| **Theorem 2** (Decision procedure, `main.tex:278–280`) | `decision_procedure_single_var`, `decision_procedure_single_var_fin` |
| Start/end padding & `MV-Rewrite` (`main.tex:290–330`) | `ExtSym`, `extendFinNFA`, `mem_language_extendFinNFA_iff`, `liftFinNFA`, `mvRewrite`, `mvSmtToTs`, `unconstrained_neg_univ_sat_counterexample` |
| **Theorem 3** (Multi-variable decision procedure, `main.tex:332–334`) | `decision_procedure_multi_var` |
| Bounded-history predicates & anchors (`main.tex:336–345`) | `HistNFA`, `HistNFA.toHistoryTS`, `mem_language_historyTS_iff`, `AnchoredRegex`, `padded_anchor_start_iff`, `padded_anchor_end_iff` |
| Reversed deterministic BFA-to-TS (`main.tex:350`) | `FinNFA.reverse`, `revBfaToTs`, `revBfaToTs_start_eq_singleton`, `revBfaToTs_deterministic`, `decision_procedure_rev_single_var` |
| Worked examples & non-vacuity witnesses (`main.tex:186–267, 314–320, 352–369`) | `example_bfa1_accepts_even`, `example_bfa1_substitution_trace`, `example_bfa3_language`, `example_ts3_counterexamples`, `example_start_end_extension`, `example_anchored_regex_length3`, `example_repaired_anchor_ts`, `witness_theorem1_and_theorem2`, `witness_theorem3_multi_var` |

## Module Structure

* `Papers/arxiv_1708_09073.lean`: root re-export module.
* `Papers/arxiv_1708_09073/Defs.lean`: transition-system safety invariants, `FinNFA`/`FinEpsNFA`
  bridged to `Cslib.Automata`, syntactic `BFA` on `Cslib.Circuits.Formula`, `NFA-to-BFA`, BFA
  Boolean operations, and `BFA-to-TS`.
* `Papers/arxiv_1708_09073/Thompson.lean`: computable Thompson construction bridged to
  `Cslib.Automata.εNA.FinAcc` and `Mathlib`'s `RegularExpression.matches'`, plus $O(n^3)$
  Warshall reflexive-transitive closure and ε-elimination.
* `Papers/arxiv_1708_09073/SingleVar.lean`: `SMT_RL` syntax and semantics, `SMT-to-BFA`,
  Theorem 2 (`decision_procedure_single_var`), and the explicit quadratic symbolic-size bound
  of Theorem 1 (`smtToTs_size_le`, `smtToTsFin_size_le`).
* `Papers/arxiv_1708_09073/RPN.lean`: injective linear-size RPN input encoding (`smtToRPN`),
  injective transition-system output list encoding (`encodeTSList`), and the fixed-stride
  26-register Word-RAM memory layout.
* `Papers/arxiv_1708_09073/WordRAMThompson.lean`: Word-RAM Thompson NFA combinators
  (`thompsonUnionCode`, `thompsonStarCode`, `thompsonConcatCode`).
* `Papers/arxiv_1708_09073/WordRAMElimEps.lean`: Word-RAM $O(n^3)$ Warshall ε-closure and
  ε-elimination (`warshallCode`, `elimEpsInitCode`, `elimEpsTransCode`).
* `Papers/arxiv_1708_09073/WordRAMEmitProp.lean`: Word-RAM property formula and symbol-equality
  RPN emitters (`emitPropCode`, `emitSymEqCode`).
* `Papers/arxiv_1708_09073/WordRAMEmit.lean`: Word-RAM transition-relation RPN emitters
  (`emitTransRhsCode`, `emitTransCode`).
* `Papers/arxiv_1708_09073/WordRAMBridge.lean`: algebraic RPN equivalence bridges, Word-RAM
  memory setup (`setupCode`), and atomic token handlers (`stepZeroCode`–`stepNotCode`).
* `Papers/arxiv_1708_09073/WordRAMCompile.lean`: compound token handlers (`stepPlusCode`,
  `stepCompCode`, `stepStarCode`, `stepMemCode`) and token-dispatch loop body (`stepLoopBody`).
* `Papers/arxiv_1708_09073/WordRAMDriver.lean`: inductive Word-RAM execution drivers (`exec_regex`,
  `exec_smt`) over regexes and single-variable `SMT_RL` formulas.
* `Papers/arxiv_1708_09073/PolyTime.lean`: complete Word-RAM compiler (`compileSmtCode`) and
  uniform polynomial-time computability proof of Theorem 1 (`polynomial_time_encoding`) via
  `Cslib.WordRAM.UniformComputableListInPolyTime .standard`.
* `Papers/arxiv_1708_09073/MultiVar.lean`: start/end symbol padding (`ExtSym`, `extendFinNFA`),
  `MV-Rewrite`, and Theorem 3 (`decision_procedure_multi_var`).
* `Papers/arxiv_1708_09073/AnchorsAndReverse.lean`: Section 5 reversed deterministic
  transition-system encoding (`revBfaToTs`, `revBfaToTs_deterministic`) and Section 4.2
  bounded-history shift-register semantics and anchor characterizations.
* `Papers/arxiv_1708_09073/Examples.lean`: worked examples, source discrepancy counterexample
  theorems, and non-degenerate joint-hypothesis witnesses.

## Upstream Libraries Reused

* `Mathlib`: `RegularExpression`, `RegularExpression.matches'`, `Language`,
  `Relation.ReflTransGen`, `Nat.clog`, `Nat.log`, `Nat.testBit`.
* `Cslib`: `Cslib.LTS`, `Cslib.LTS.MTr`, `Cslib.LTS.Deterministic`, `Cslib.Automata.NA`,
  `Cslib.Automata.NA.FinAcc`, `Cslib.Automata.NA.FinAcc.reverse`, `Cslib.Automata.εNA.FinAcc`,
  `Cslib.Automata.εNA.FinAcc.toNAFinAcc`, `Cslib.Automata.Acceptor.language`,
  `Cslib.Circuits.Boolean`.
* `CslibFrontier`: `Cslib.Circuits.Formula`, `Cslib.WordRAM.UniformComputableListInPolyTime`,
  `Cslib.WordRAM.Code`, `Cslib.WordRAM.ExecWithin`, `Cslib.WordRAM.WP`,
  `Cslib.WordRAM.Block.HoldsList`, `Cslib.WordRAM.outputList`, and the
  `CslibFrontier.Computability.WordRAM.{CountingLoop,ListOutput,Notation,SymbolicExec,Time}`
  verification library.

## Formalization Notes

During formalization of `arXiv:1708.09073`, we identified two minor typographical omissions in
displayed formulas in `main.tex` whose intended definitions are
clear from the surrounding text and figures. Both are preserved with unconditional Lean
counterexamples alongside the repaired definitions used for the main theorems:

1. **Swapped valuation variables in the displayed BFA-to-NFA transition relation
   (`main.tex:175`, `arXiv:1708.09073`)**:
   The displayed equation writes
   `Δ = {(y, σ, z) | ∀ q ∈ Q̃, q(z) = Δ̃(q, σ)(y)}`, with the source valuation `y` and target
   valuation `z` exchanged relative to the immediately following substitution semantics
   (`main.tex:178`), `NFA-to-BFA` (`main.tex:180–183`), `BFA-to-TS` (`main.tex:256`, which writes
   `Q_B^i = ⋁_σ (x = σ ∧ Δ̃(q_i, σ)[q_j ↦ Q_B^j'])`), and the reversal discussion in Section 5
   (`main.tex:350`). Under the literal swapped relation (`BFA.toNFALiteralSource`), a 3-state NFA
   `nfaAB` accepting `{[0, 1]}` translates to `B = nfaToBfa nfaAB` whose `B.toNFALiteralSource`
   rejects `[0, 1]` (while `nfaAB`, `B.acceptsSubst`, and the backward-functional interpretation
   `B.toNFA` with `∀ q, y q = Δ̃(q, σ)(z)` all accept `[0, 1]`). This is verified in
   `Papers.arxiv_1708_09073.counterexample_literal_bfa_to_nfa`, and all main theorems use the
   intended backward-functional relation `BFA.toNFA` consistent with `main.tex:178, 256, 350`.

2. **Omitted incoming disjunct in the displayed transition equation of Example *Practical anchor
   handling* (`main.tex:359–367`, `arXiv:1708.09073`)**:
   In the reversed deterministic transition system for `(a | (^ · b) | (c · $))*`, the initial
   state sets `Q_B^1 = 1` and `Q_B^2 = Q_B^4 = Q_B^5 = 0` (`main.tex:359`), while the displayed
   equation for `Q_B^2'` (`main.tex:361–362`) reads
   `(x = a ∧ Q_B^2) ∨ (x = b ∧ Q_B^{Σ-1} = σ_s ∧ Q_B^2)`, omitting the incoming disjunct
   `(x = σ_s ∧ Q_B^1)` corresponding to edge `1 → 2` labeled `σ_s` in Figure
   `fig:automaton-anchored` (`main.tex:407`). Without that disjunct, `Q_B^2 = Q_B^4 = Q_B^5 = 0`
   is invariant on every execution of `literalAnchorTS`, so the safety property `P = ¬Q_B^5` is
   unconditionally valid and produces no counterexamples (verified in
   `Papers.arxiv_1708_09073.counterexample_literal_anchor_ts`). Restoring `(x = σ_s ∧ Q_B^1)`
   yields the deterministic transition system `repairedAnchorTS`, which produces counterexamples
   for padded `aaa`, `baa`, `aac`, `bac` and rejects padded `cab` (verified in
   `Papers.arxiv_1708_09073.example_repaired_anchor_ts`).
