# Verifying Quantum Programs: From Quipper to QPMC

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the semantic framework, normal-form theorems, circuit-to-QMC translation,
complexity bounds, and quantum-algorithm case studies from *Verifying Quantum Programs: From
Quipper to QPMC* (`arXiv:1708.06312`), built entirely on standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Verifying Quantum Programs: From Quipper to QPMC*
- **Author(s)**: Linda Anticoli, Carla Piazza, Leonardo Taglialegne, Paolo Zuliani
- **Copyright**: Copyright © 2017 Linda Anticoli, Carla Piazza, Leonardo Taglialegne, Paolo Zuliani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1708.06312 (`arXiv:1708.06312v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper bridges the quantum circuit semantics of Quipper and the density-matrix Quantum Markov
Chain (QMC) semantics of the model checker QPMC. Every finite DAG quantum circuit $C$ of size $k$
with $h$ measurement outputs is transformed into an equivalent circuit in Normal Form (Lemma `NF`),
then into Strong Normal Form (Lemma `SNF`, via binary 2-qubit SWAP gates or generalized wire-permutation
SWAP gates), and finally into an associated QMC $Q_C$ (Definition `def:QC`) whose unitary and
measurement superoperators match the circuit semantics $F(C)$ and $M(C)$ (Lemma `QMCQC`) as well
as QPMC bounded-until reachability queries.

## Module Map

| Module | Contents |
| --- | --- |
| `Papers/arxiv_1708_06312.lean` | Umbrella re-export of all eight modules below |
| `Papers/arxiv_1708_06312/Superoperators.lean` | Quantum superoperators, trace preorder `≲` / equivalence `≂`, `S^I(H)`, `SO(U)`, pure-state phase bridge |
| `Papers/arxiv_1708_06312/QMC.lean` | Quantum Markov Chains `(S, Q, AP, L)`, QCTL syntax, `qeval`, `qprob`, path & bounded-until superoperators |
| `Papers/arxiv_1708_06312/WirePerm.lean` | Wire-permutation gates, `place` conjugation/commutation algebra, adjacent binary SWAP decomposition |
| `Papers/arxiv_1708_06312/QuantumCircuit.lean` | DAG quantum circuits, wire conservation `#Q = #M + #T`, topological-order invariance, `F(C)`, `M(C)`, `C₁ ≈ C₂` |
| `Papers/arxiv_1708_06312/LayeredCircuit.lean` | Circuit Normal Form, Strong Normal Form, layered DAG circuits, tuple SNF circuits `⟨k, [U₁, …, Uₙ], h⟩` |
| `Papers/arxiv_1708_06312/NormalForms.lean` | Lemma `NF`, Lemma `SNF` (binary-SWAP and generalized-SWAP), Section 3.3 gate-count bounds |
| `Papers/arxiv_1708_06312/Translation.lean` | Definition `def:QC`, Lemma `QMCQC` (+ counterexamples/repairs), QCTL reachability, Algorithm `Translate` |
| `Papers/arxiv_1708_06312/Examples.lean` | Concrete Deutsch DAG circuit, 3-qubit Grover `N = 4` validation, joint non-vacuity witnesses |

## Paper-to-Lean Coverage

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_1708_06312.*`) | Module |
| --- | --- | --- |
| Superoperators, `≲`, `≂`, `S^I(H)`, `SO(U)` (`main.tex:228-249`, `322-336`) | `Superoperator`, `Superoperator.le`, `Superoperator.equiv`, `Superoperator.IsTraceNonIncreasing`, `Superoperator.IsTracePreserving`, `Superoperator.ofKraus`, `Superoperator.ofUnitary` | `Superoperators.lean` |
| Definition of QMC `(S, Q, AP, L)` (`main.tex:340-351`) | `QuantumMarkovChain`, `QuantumMarkovChain.sum_qprob_trans` | `QMC.lean` |
| QCTL syntax & QPMC `qeval` / `qprob` (`main.tex:360-378`) | `QCTLRel`, `QCTLStateFormula`, `QCTLPathFormula`, `qeval`, `qprob`, `qprob_mem_Icc`, `QuantumMarkovChain.pathSuperoperator`, `QuantumMarkovChain.nextSuperop`, `QuantumMarkovChain.boundedUntilSuperop` | `QMC.lean` |
| Definition of Quantum Circuit (`main.tex:397-411`) | `GateKind`, `QuantumCircuit`, `QuantumCircuit.card_qubit_eq_card_meas_add_card_term` | `QuantumCircuit.lean` |
| Circuit semantics `F(C)`, `M(C)` & Equivalence `C₁ ≈ C₂` (`main.tex:466-492`) | `QuantumCircuit.evalUnitary`, `QuantumCircuit.evalUnitaryAlong_eq`, `QuantumCircuit.evalState`, `QuantumCircuit.measProb`, `QuantumCircuit.Equiv` | `QuantumCircuit.lean` |
| Definition of Circuit Normal Form (`main.tex:439-441`) | `QuantumCircuit.IsNormalForm`, `LayeredCircuit` | `LayeredCircuit.lean` |
| Definition of Strong Normal Form (`main.tex:450-460`, `470`, `487`) | `QuantumCircuit.IsStrongNormalForm`, `SNFCircuit`, `SNFCircuit.toQuantumCircuit`, `SNFCircuit.isStrongNormalForm_toQuantumCircuit`, `SNFCircuit.evalState_toQuantumCircuit` | `LayeredCircuit.lean` |
| Lemma `NF` (`main.tex:495-510`) | `toNormalForm`, `isNormalForm_toNormalForm`, `evalUnitary_toNormalForm`, `lemma_NF` | `NormalForms.lean` |
| Lemma `SNF` (`main.tex:514-527`, `603-607`) | `binarySwapGates`, `length_binarySwapGates_le`, `toSNFBinarySwapOfNF`, `toSNFGenSwapOfNF`, `lemma_SNF`, `lemma_SNF_genSwap` | `WirePerm.lean`, `NormalForms.lean` |
| Definition `def:QC` (`main.tex:535-546`) | `binEncode`, `measProj`, `measOp`, `measSuperop`, `QMCState`, `associatedQMC` | `Translation.lean` |
| Lemma `QMCQC` (`main.tex:556-574`) | `lemma_QMCQC_part1_mp`, `lemma_QMCQC_part1_iff`, `lemma_QMCQC_part2_prob`, `lemma_QMCQC_part2_postState_unnormalized`, `lemma_QMCQC_part2_postState_normalized` | `Translation.lean` |
| Temporal-logic reachability equivalence (`main.tex:575-576`) | `associatedQMC_pathSuperoperator_term`, `qprob_associatedQMC_path_term`, `associatedQMC_boundedUntil_term` | `Translation.lean` |
| Algorithm `Translate` & `O(n*k^2)` / `O(n)` bounds (`main.tex:592-608`) | `translateBinarySwap`, `translateGenSwap`, `translateBinarySwap_qprob_boundedUntil`, `translateGenSwap_qprob_boundedUntil`, `translateBinarySwap_numInternalStates_le`, `translateGenSwap_numInternalStates` | `Translation.lean` |
| Deutsch's algorithm example (`main.tex:414-436`, `694-722`) | `deutschCircuit`, `deutschCircuit_not_isNormalForm`, `deutschCircuit_evalUnitary`, `deutschCircuit_translate_qprob` | `Examples.lean` |
| Grover `N = 4` validation (`main.tex:730-785`) | `grover4SNF`, `grover4SNF_evalState`, `grover4SNF_qmc_validation` | `Examples.lean` |
| Joint non-vacuity witnesses | `joint_nonvacuity_witness` | `Examples.lean` |

## Upstream Libraries Reused

The formalization builds directly on canonical upstream mathematical carriers rather than
redefining them:

- **Mathlib**: `CompletelyPositiveMap`, `Matrix.unitaryGroup`, `Matrix.PosSemidef`,
  `Matrix.kroneckerMap`, `Equiv.Perm`, `Relation.Acyclic`.
- **TauCeti**: `TauCeti.IsNPositive`, `TauCeti.CStarMatrix.nonneg_iff_forall_sum_nonneg`.
- **CslibFrontier**: `Cslib.Quantum.Qubits`, `Gate`, `place`, `unitaryEquiv`, `ket`, `pureState`,
  `IsDensityMatrix`, `densityConj`, `normalizeDensity`, `measureProb`, `projOutcomes`,
  `outcomeProjection`, `Gate.hadamard`, `Gate.not`, `Gate.cnot`, `Gate.toffoli`, `Gate.ofPerm`,
  and `Cslib.Algorithms.Lean.DFS.acyclic_iff_exists_isTopologicalOrder`.

## Formalization Notes

Three minor discrepancies in the compiled source preprint (`arXiv:1708.06312`,
`main.tex`) were identified during formalization; each admits a
direct repair with a compiling counterexample witness and a sharp repaired theorem under standard
Lean axioms:

1. **Terminal states in Definition `def:QC` (`main.tex:532`, `535-546`) vs. QMC trace preservation (`main.tex:340-351`)**:
   The prose before Definition `def:QC` states that terminal output states $t_0, \dots, t_{2^h - 1}$
   have no outgoing edges, which makes $\sum_{t \in S} Q_C(t_m, t) = 0$ and therefore fails the
   trace-preservation condition required of every state in the Definition of QMC (`main.tex:346`).
   - *Counterexample*: `Papers.arxiv_1708_06312.not_tracePreserving_without_terminal_selfLoops`
     (on `rawAssociatedQMCTrans`).
   - *Repair*: `Papers.arxiv_1708_06312.associatedQMC` equips each terminal state $t_m$ with an
     absorbing identity self-loop $Q_C(t_m, t_m) = \mathcal{I}_{\mathcal{H}}$, satisfying QMC trace
     preservation at every state without altering any finite-path or reachability probability.

2. **Global-phase ambiguity in Lemma `QMCQC`, part (1) (`main.tex:559`)**:
   Lemma `QMCQC`(1) writes $SO(U_i)|\tau\rangle\langle\tau|SO(U_i)^\dagger = |\psi\rangle\langle\psi|$
   (a minor notation slip for $SO(U_i)(|\tau\rangle\langle\tau|) = U_i |\tau\rangle\langle\tau| U_i^\dagger$,
   per `main.tex:241`) and states a literal biconditional with $U_i |\tau\rangle = |\psi\rangle$.
   Because rank-one density matrices identify unit vectors up to global phase, the reverse
   implication fails for vectors differing by a nontrivial phase such as $U_1 = I$,
   $|\tau\rangle = |0\rangle$, and $|\psi\rangle = -|0\rangle$.
   - *Counterexamples*: `Papers.arxiv_1708_06312.not_ofUnitary_pureState_literal_iff` and
     `Papers.arxiv_1708_06312.not_lemma_QMCQC_part1_literal_iff`.
   - *Repair*: The forward implication holds unconditionally
     (`Papers.arxiv_1708_06312.lemma_QMCQC_part1_mp`), and the sharp equivalence characterizes
     equality up to a unit-modulus global phase $c \in \mathbb{C}$ with $\|c\| = 1$
     (`Papers.arxiv_1708_06312.lemma_QMCQC_part1_iff`).

3. **Missing renormalization factor in Lemma `QMCQC`, part (2) (`main.tex:567`)**:
   While the probability identity $p = \mathrm{tr}(\widetilde{M}_m |\psi\rangle\langle\psi| \widetilde{M}_m^\dagger)$
   at `main.tex:563` holds verbatim (`Papers.arxiv_1708_06312.lemma_QMCQC_part2_prob`), the
   post-measurement state identity at `main.tex:567` omits division by $p$ (contrast the normalized
   measurement rule at `main.tex:247`). Whenever $p < 1$ (e.g., applying a single Hadamard gate to
   $|0\rangle$ and measuring outcome $0$, where $p = 1/2$), the unnormalized operator
   $\widetilde{M}_m |\psi\rangle\langle\psi| \widetilde{M}_m^\dagger$ has trace $p \neq 1$ and
   cannot equal $|\phi\rangle\langle\phi|$ for any unit state vector $|\phi\rangle$.
   - *Counterexample*: `Papers.arxiv_1708_06312.not_lemma_QMCQC_part2_literal_unit_state`.
   - *Repair*: `Papers.arxiv_1708_06312.lemma_QMCQC_part2_postState_unnormalized` gives the exact
     unnormalized projected pure state $|\widetilde{M}_m \psi\rangle\langle\widetilde{M}_m \psi|$
     (supported exclusively on basis strings with prefix $b_1 \dots b_h$), and whenever $p > 0$,
     `Papers.arxiv_1708_06312.lemma_QMCQC_part2_postState_normalized` proves that
     `normalizeDensity` yields a normalized pure state $|\phi\rangle\langle\phi|$ with $\|\phi\| = 1$
     and the same prefix support.
