# Discrete Probabilistic and Algebraic Dynamics: A Stochastic Commutative Gelfand–Naimark Theorem

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Arthur J. Parzygnat, *"Discrete probabilistic and algebraic dynamics: a
stochastic commutative Gelfand-Naimark Theorem"* (`arXiv:1708.00091v2`).

## Formalization Notes

The notes below record seven statement and proof discrepancies identified while formalizing
Arthur J. Parzygnat, *"Discrete probabilistic and algebraic dynamics: a stochastic commutative
Gelfand-Naimark Theorem"*, `arXiv:1708.00091v2`
(`states_arXiv_v2.tex`). Each entry cites the exact compiled
source location, supplies a verified Lean 4 counterexample or sharp witness on the paper's intended
carriers, and records the amended statement or alternative proof verified under standard Lean
axioms.

---

### 1. Missing Hypothesis $N \ge 3$ in the Circular Random-Walk Example

- **Source location**: `arXiv:1708.00091v2`, Section 2.2, Example 2.21 (`states_arXiv_v2.tex`,
  lines 1059–1079).
- **Note**: The example defines a circular random walk on $N \in \mathbb{N}$ states with
  transition weights $f_{ji} = \frac{1}{2}$ when $j \equiv i \pm 1 \pmod N$ and $0$ otherwise.
  For $N \in \{1, 2\}$, the indices $i + 1$ and $i - 1$ coincide modulo $N$, so each column has
  only one nonzero entry equal to $\frac{1}{2}$ and therefore fails to sum to $1$.
- **Lean counterexamples** ([`FiniteProb.lean`](Papers/arxiv_1708_00091/FiniteProb.lean)):
  `randomWalkWeight_sum_ne_one_one` ($N = 1$) and `randomWalkWeight_sum_ne_one_two` ($N = 2$)
  verify that `∑ j : ZMod N, randomWalkWeight N i j ≠ 1` for every $i \in \mathbb{Z}/N\mathbb{Z}$.
- **Amended formalization**: Adding the hypothesis `3 ≤ N` yields the stochastic map
  `randomWalkStoch` on `ZMod N`, agreeing with `randomWalkWeight` on all entries
  (`randomWalkStoch_apply`).

---

### 2. Missing Positivity Condition in the Density-Matrix Characterization of States

- **Source location**: `arXiv:1708.00091v2`, Section 2.3, Theorem 2.54 (`states_arXiv_v2.tex`,
  lines 1586–1597).
- **Note**: The theorem states a one-to-one correspondence between states on $M_n(\mathbb{C})$
  and matrices $\rho \in M_n(\mathbb{C})$ satisfying $\rho^* = \rho$ and $\mathrm{tr}(\rho) = 1$,
  omitting the positive semidefiniteness condition $\rho \ge 0$. Without $\rho \ge 0$, the linear
  functional $A \mapsto \mathrm{tr}(\rho A)$ need not be positive and hence need not be a state.
- **Lean counterexample** ([`CStarMaps.lean`](Papers/arxiv_1708_00091/CStarMaps.lean)): On $M_2(\mathbb{C})$,
  `erratumDensityMatrix` $= \mathrm{diag}(2, -1)$ is Hermitian
  (`erratumDensityMatrix_isHermitian`) and has trace $1$ (`erratumDensityMatrix_trace`), yet
  evaluates to $-1$ on the positive matrix $E_{11}$
  (`not_nonneg_traceFunctional_erratumDensityMatrix`), so `traceFunctional erratumDensityMatrix`
  is not a state (`traceFunctional_erratumDensityMatrix_notMem_stateSpace`).
- **Amended formalization**: Adding $0 \le \rho$ in `DensityMatrix n` yields the exact bijection
  `densityMatrixEquivState` (with uniqueness `densityMatrixEquivState_symm_unique`).

---

### 3. Endpoint Multiplicativity of the Bit-Flip Channel at $p \in \{0, 1\}$

- **Source location**: `arXiv:1708.00091v2`, Section 2.7, Example 2.102 (`states_arXiv_v2.tex`,
  lines 2266 and 2282).
- **Note**: The example fixes $p \in [0, 1]$ and states that the bit-flip channel
  $f(A) = E^* A E + F^* A F$ ($E = \sqrt{p}\, I_2$, $F = \sqrt{1 - p}\, \sigma_x$) is completely
  positive and is not a $*$-homomorphism. At the boundary values $p = 0$ and $p = 1$, however,
  $f$ reduces to conjugation by $\sigma_x$ and the identity map respectively, both of which are
  $*$-automorphisms (hence $*$-homomorphisms).
- **Lean counterexamples** ([`QuantumExamples.lean`](Papers/arxiv_1708_00091/QuantumExamples.lean)):
  `bitFlipChannel_zero_mul` and `bitFlipChannel_one_mul` verify that `bitFlipChannel` preserves
  matrix multiplication for all $A, B \in M_2(\mathbb{C})$ at $p = 0$ and $p = 1$.
- **Amended formalization**: Restricting to $p \in (0, 1)$ yields the sharp non-multiplicativity
  result `bitFlipChannel_not_mul_preserving`, while complete positivity and the spin-up/spin-down
  evolution equations hold for all $p \in [0, 1]$ (`bitFlipChannel`, `bitFlipDualMatrix_spinUp`,
  `bitFlipDualMatrix_spinDown`, `pullback_spinUp_bitFlipChannel`,
  `pullback_spinDown_bitFlipChannel`).

---

### 4. Total-Variation-Weighted Seminorms vs. the Vague (Weak-*) Topology

- **Source location**: `arXiv:1708.00091v2`, Section 4.1, Propositions 4.29 and 4.37
  (`states_arXiv_v2.tex`, lines 3903–4027).
- **Note**: The text defines the vague topology on complex Borel measures via the seminorms
  $\|\mu\|_\varphi := \int_Y |\varphi| \, d|\mu|$ (`tvWeightedSeminorm`) and asserts (Proposition
  4.37, lines 3979–4027) that a net $\mu_\theta$ converges to $\lim \mu$ in this topology if and
  only if $\int_Y \varphi \, d\mu_\theta \to \int_Y \varphi \, d(\lim \mu)$ for every
  $\varphi \in C(Y)$. Taking $\varphi = 1$ shows $\|\mu\|_1 = |\mu|(Y)$ is the total-variation
  norm, so the topology generated by $\{\|\cdot\|_\varphi\}$ is the total-variation norm topology
  rather than the weak-* (vague) topology, and the backward implication fails.
- **Lean counterexample** ([`MeasuresVague.lean`](Papers/arxiv_1708_00091/MeasuresVague.lean)): On $Y = [0, 1]$ inside
  `ComplexMeasure unitInterval`, the sequence $\mu_n = \delta_{1/(n+1)} - \delta_0$
  (`unitIntervalErratumSeq`, and the probability sequence $\delta_{1/(n+1)} \to \delta_0$,
  `unitIntervalErratumProbSeq`) satisfies $\int_{[0, 1]} \varphi \, d\mu_n \to 0$ for every
  $\varphi \in C([0, 1], \mathbb{C})$ (`tendsto_unitIntervalErratumSeq_weakStar`,
  `tendsto_unitIntervalErratumProbSeq_weakStar`), while $\|0 - \mu_n\|_1 = 2$ for every $n$
  (`tvWeightedSeminorm_unitIntervalErratumSeq_eq_two`,
  `tvWeightedSeminorm_unitIntervalErratumProbSeq_eq_two`), establishing
  `tvWeightedTopology_ne_vagueTopology`.
- **Amended formalization**: Defining the vague seminorms on `ComplexMeasure Y` as
  `vagueSeminorm φ μ = ‖∫ φ dμ‖` generates the weak-* topology pulled back from `WeakDual ℂ C(Y, ℂ)`
  (`vagueTopology_eq_induced_weakDual`, `regularSubmodule_vagueTopology_eq_induced_weakDual`) and
  satisfies the claimed convergence characterization (`vague_tendsto_iff_forall_integral_tendsto`,
  `RegProbMeas.tendsto_iff_forall_integral_tendsto`).

---

### 5. Lebesgue Measure Equality vs. Upper Bound in the Open-Set Evaluation Counterexample

- **Source location**: `arXiv:1708.00091v2`, Section 4.3, Remark 4.72 (`states_arXiv_v2.tex`,
  lines 4445–4484).
- **Note**: To show that open-set evaluation $\mu \mapsto \mu(U)$ need not be continuous in the
  vague topology, the remark enumerates $[0, 1] \cap \mathbb{Q} = \{q_n\}_{n \ge 1}$ and sets
  $U = \bigl(\bigcup_{n=1}^\infty (q_n - \varepsilon / 2^{n+1}, q_n + \varepsilon / 2^{n+1})\bigr) \cap [0, 1]$
  for $\varepsilon \in (0, 1)$, stating that $U$ has Lebesgue measure equal to $\varepsilon$.
  Because the open intervals overlap (and can extend past $0$ or $1$), countable subadditivity
  gives only the upper bound $\mathrm{vol}(U) \le \varepsilon$, not equality.
- **Amended formalization** ([`CompHausStoch.lean`](Papers/arxiv_1708_00091/CompHausStoch.lean)):
  `RegProbMeas.exists_open_eval_not_continuous_unitInterval` constructs the exact open cover $U$
  around $\mathbb{Q} \cap [0, 1]$ and proves `volume U ≤ ENNReal.ofReal ε` (hence `< 1`), which
  already guarantees a point $x_\infty \in [0, 1] \setminus U$ approached by rationals $x_n \in U$
  and establishes discontinuity of $\mu \mapsto \mu(U)$
  (`RegProbMeas.exists_isOpen_not_continuous_eval`).

---

### 6. One-Sided Semicontinuity Step in the Regularity Proof for Composed Stochastic Maps

- **Source location**: `arXiv:1708.00091v2`, Section 4.3, proof of Proposition 4.79, part ii,
  Equations (4.87) and (4.88) (`states_arXiv_v2.tex`, lines 4604–4633).
- **Note**: In showing regularity of the composed measure $(\nu \circ \mu)_x$, lower
  semicontinuity on open sets and upper semicontinuity on closed sets yield only the one-sided
  bounds $\nu_y(U_y) - \nu_{y'}(U_y) \le \varepsilon / 3$ and
  $\nu_{y'}(K_y) - \nu_y(K_y) \le \varepsilon / 3$ for $y' \in V_y$
  (Equation (4.87)). Lines 4629–4633 insert absolute values
  $|\nu_y(U_{y_i}) - \nu_{y_i}(U_{y_i})| + |\nu_{y_i}(K_{y_i}) - \nu_y(K_{y_i})|$ and bound them
  by the one-sided inequalities going in the opposite direction.
- **Lean counterexamples** ([`CompHausStoch.lean`](Papers/arxiv_1708_00091/CompHausStoch.lean)): On $Y = Z = [0, 1]$
  with $\nu = \mathrm{id}$ ($\nu_y = \delta_y$), $y_0 = 0$, and $\varepsilon = 1/2$, both
  `compositionRegularityProofGap_singleton` ($E = K = \{0\}$, $U = [0, 1/2)$) and
  `compositionRegularityProofGap_Ioc` ($E = U = (0, 1]$, $K = \emptyset$) show that every open
  neighborhood $V$ of $0$ contains a point $y' \in V$ satisfying both one-sided bounds in
  Equation (4.87) while $|\nu_0(K) - \nu_{y'}(K)| = 1 > \varepsilon / 3$
  (respectively $|\nu_{y'}(U) - \nu_0(U)| = 1 > \varepsilon / 3$) and
  $\nu_{y'}(U) - \nu_{y'}(K) = 1 > \varepsilon$.
- **Amended proof**: The statement of Proposition 4.79 holds as stated. In
  `CompHausStoch.lean`, regularity of `RegProbMeas.bind` is proved unconditionally via
  Riesz–Markov–Kakutani representation (`LinearMap.exists_isProbabilityMeasure_integral_eq_div`),
  open-set integral approximation (`integral_eq_sSup_continuousMap`), compactness of $Y$, finite
  suprema in $C(Z, \mathbb{R})$, and Dynkin's $\pi$-$\lambda$ theorem.

---

### 7. Strict-Inequality Preimage Equality in the Proof of Iddo's Lemma

- **Source location**: `arXiv:1708.00091v2`, Section 5.3, proof of Lemma 5.8, step iii
  (`states_arXiv_v2.tex`, line 6198).
- **Note**: For a compact $G_\delta$ set $K \subseteq Y$ and a decreasing sequence of
  continuous functions $f_1 \ge f_2 \ge \cdots \ge 0$ converging pointwise to $\chi_K$, the proof
  writes
  $$\{\mu \in \mathrm{Pr}(Y) : \lim_{n \to \infty} \int_Y f_n \, d\mu > a\} = \bigcap_{n = 1}^\infty \{\mu \in \mathrm{Pr}(Y) : \int_Y f_n \, d\mu > a\}$$
  (and cites the Monotone Convergence Theorem for the decreasing sequence). The equality fails
  because $\int_Y f_n \, d\mu > a$ for all $n$ implies only $\inf_n \int_Y f_n \, d\mu \ge a$,
  not strict inequality.
- **Lean counterexample** ([`BaireAndBarycenter.lean`](Papers/arxiv_1708_00091/BaireAndBarycenter.lean)): On $Y = [0, 1]$
  with $K = \{0\}$, $f_n(x) = \max(0, 1 - (n + 1) x)$, $a = 0$, and $\mu = \mathrm{volume}$,
  `iddosLemma_iInter_gt_counterexample` verifies that $\int_{[0, 1]} f_n \, d\mu > 0$ for every
  $n \in \mathbb{N}$ while $\mu(K) = 0$.
- **Amended proof**: The statement of Lemma 5.8 holds as stated. In
  `BaireAndBarycenter.lean`, it is proved via dominated convergence and the dual open-preimage
  identity $\mathrm{ev}_K^{-1}((-\infty, a)) = \bigcup_{n=1}^\infty \{\mu \in \mathrm{Pr}(Y) : \int_Y f_n \, d\mu < a\}$,
  establishing upper semicontinuity
  (`upperSemicontinuous_probabilityMeasure_eval_of_isCompact_isGδ`) and Borel measurability on
  all Baire sets (`measurable_probabilityMeasure_eval_of_baire`).

## Source & Attribution

- **Title**: *Discrete probabilistic and algebraic dynamics: a stochastic commutative Gelfand-Naimark Theorem*
- **Author(s)**: Arthur J. Parzygnat
- **Copyright**: Copyright © 2017 Arthur J. Parzygnat (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1708.00091 (`arXiv:1708.00091v2`); arXiv math.FA (2017)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, lemmas, theorems, corollaries, examples, categorical dualities, and
commuting cube diagrams from Sections 2–5 of `arXiv:1708.00091v2`
(`states_arXiv_v2.tex`) are formalized in Lean 4 inside
`namespace Papers.arxiv_1708_00091` and proved unconditionally **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms.

Seven statement and proof discrepancies encountered during formalization of `arXiv:1708.00091v2`
are documented with verified Lean counterexamples or sharp witnesses and amended statements/proofs
in `## Formalization Notes`.

## Module Structure & Paper Correspondence

The formalization is organized into ten Lean 4 modules under `Papers.arxiv_1708_00091`:

| Module | Paper Section(s) | Main Contents |
|:--- |:--- |:--- |
| [`FiniteProb.lean`](Papers/arxiv_1708_00091/FiniteProb.lean) | Section 2.2 | Finite probability measures (`FinProbMeas`), categories `FinSetFun`, `FinProb`, and `FinSetStoch`, Dirac embedding `deltaFunctor`, die, circular random-walk (with `3 ≤ N` condition and $N \in \{1, 2\}$ counterexamples), and discrete heat-flow examples. |
| [`CStarMaps.lean`](Papers/arxiv_1708_00091/CStarMaps.lean) | Sections 2.3–2.6 | $C^*$-algebras, states, density-matrix correspondence (with $0 \le \rho$ repair), unital positive and completely positive maps (`UnitalPosMap`, `UnitalCPHom`), categories `CAlg`, `cCAlg`, `fdcCAlg`, `fdCAlg`, `CPCAlg`, `cCAlgPos`, `fdcCAlgPos`, `CPfdCAlg`, and full faithfulness of finite functors. |
| [`QuantumExamples.lean`](Papers/arxiv_1708_00091/QuantumExamples.lean) | Section 2.7 | Finite-dimensional quantum examples: unitary evolution (Heisenberg and Liouville ODEs), projective measurement, and the bit-flip quantum channel (with sharp $p \in (0, 1)$ non-multiplicativity and endpoint $p = 0, 1$ multiplicativity witnesses). |
| [`GelfandDeterministic.lean`](Papers/arxiv_1708_00091/GelfandDeterministic.lean) | Sections 3.1–3.5 | Seminorm topologies, weak-* dual and Banach–Alaoglu, character space, Gelfand transform, evaluation homeomorphism, non-Hausdorff counterexample, and the deterministic commutative Gelfand–Naimark adjoint equivalence `CompHaus ≌ cCAlgᵒᵖ`. |
| [`MeasuresVague.lean`](Papers/arxiv_1708_00091/MeasuresVague.lean) | Sections 4.1–4.2 | Dyadic simple-function approximation, total-variation norm, polar decomposition and integral norm bound on arbitrary `ComplexMeasure Y`, vague topology on `ComplexMeasure Y` (and total-variation seminorm discrepancy), `RegProbMeas` homeomorphism with `TauCeti.stateSpace C(Y, ℂ)`, Urysohn's lemma, and semicontinuous integral approximation. |
| [`CompHausStoch.lean`](Papers/arxiv_1708_00091/CompHausStoch.lean) | Section 4.3 | Continuous stochastic maps, Dynkin's $\pi$-$\lambda$ theorem (`dynkin_pi_lambda`), semicontinuity, open-set evaluation discontinuity on $[0, 1]$ (Remark 4.72), Borel measurability of set evaluation, Giry-monad composition preserving regularity, associativity, the category `CompHausStoch`, and the faithful non-full Dirac functor `CompHaus ⥤ CompHausStoch`. |
| [`StochasticGelfand.lean`](Papers/arxiv_1708_00091/StochasticGelfand.lean) | Sections 4.4–4.6 | Continuous-function functor `C : CompHausStochᵒᵖ ⥤ cCAlgPos`, Riesz–Markov–Kakutani open/closed formulas, full faithfulness of `C`, Krein–Milman state representation on the character space, stochastic spectrum functor `σ : cCAlgPosᵒᵖ ⥤ CompHausStoch`, the **stochastic commutative Gelfand–Naimark adjoint equivalence** `stochGelfandNaimarkEquiv : CompHausStoch ≌ cCAlgPosᵒᵖ`, and compatibility with deterministic Gelfand–Naimark duality. |
| [`ExamplesAndFiniteEquiv.lean`](Papers/arxiv_1708_00091/ExamplesAndFiniteEquiv.lean) | Sections 2.4, 4.1–4.2, 4.5, 5.1 | Vague-vs-setwise counterexamples (uniform grid on `[0, 1]` and Gaussian heat-kernel Dirac approximation on `[-1, 1]`), finite categorical dualities `FintypeCatᵒᵖ ≌ fdcCAlg` and `FinSetStochᵒᵖ ≌ fdcCAlgPos`, discrete embeddings into `CompHaus`/`CompHausStoch`, quantum-cube commutativity, slice category `CPCAlg/ℂ` (`StateEvolutionCat`), and textbook completeness bridges (`M_n(A)` $C^*$-norm uniqueness, MCT, `ℂMeas(Y)` norm, `ℂReg(Y)` Banach space). |
| [`ClassicalCube.lean`](Papers/arxiv_1708_00091/ClassicalCube.lean) | Section 5.1 | Commutativity of all six faces of the classical cube of deterministic and stochastic dualities. |
| [`BaireAndBarycenter.lean`](Papers/arxiv_1708_00091/BaireAndBarycenter.lean) | Sections 5.2–5.3 | Functorial pushforward `RegProbMeas.map`, barycenter map and Giry monad `regProbMeasMonad` on `CompHaus`, Kleisli-composition factorization, Iddo's Lemma for Baire sets, and unique regular Borel extension of Baire probability measures. |

## Headline Results

- `Papers.arxiv_1708_00091.gelfandNaimarkEquiv : CompHaus.{u} ≌ cCAlg.{u}ᵒᵖ` — deterministic
  commutative Gelfand–Naimark adjoint equivalence (Section 3.5).
- `Papers.arxiv_1708_00091.stochGelfandNaimarkEquiv : CompHausStoch.{u} ≌ cCAlgPos.{u}ᵒᵖ` and
  `Papers.arxiv_1708_00091.cCAlgPosOpEquivCompHausStoch : cCAlgPos.{u}ᵒᵖ ≌ CompHausStoch.{u}` —
  the stochastic commutative Gelfand–Naimark adjoint equivalence (Section 4.6).
- `Papers.arxiv_1708_00091.compHausToCCAlg_comp_cCAlgToCCAlgPos_eq` and
  `Papers.arxiv_1708_00091.cCAlgToCompHaus_comp_delta_eq` — strict compatibility of the
  stochastic functors `C` and `σ` with the deterministic Gelfand–Naimark functors (Sections 4.4
  and 4.6).
- `Papers.arxiv_1708_00091.regProbMeasMonad` and
  `Papers.arxiv_1708_00091.CompHausStoch.comp_deltaObj_eq_monad_kleisli` — the Giry monad on
  `CompHaus` and Kleisli-composition characterization of `CompHausStoch` (Section 5.2).
- `Papers.arxiv_1708_00091.measurable_probabilityMeasure_eval_of_baire` — Iddo's Lemma on Baire
  sets of compact Hausdorff spaces (Section 5.3).
