# Reasoning About Bounds in Weighted Transition Systems (`arXiv:1703.03346v6`)

> This formalization is of v6 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **"Reasoning About Bounds in Weighted Transition Systems"** by Mikkel Hansen,
Kim Guldstrand Larsen, Radu Mardare, and Mathias Ruggaard Pedersen (`arXiv:1703.03346v6`, *Logical
Methods in Computer Science*, Vol. 14, Issue 4, Nov. 26, 2018). All public declarations live inside
`namespace Papers.arxiv_1703_03346`.

## Formalization Notes

The notes below record statement discrepancies identified while formalizing
`paper.tex` (*Reasoning About Bounds in Weighted Transition
Systems*, Mikkel Hansen, Kim Guldstrand Larsen, Radu Mardare, and Mathias Ruggaard Pedersen,
`arXiv:1703.03346v6`). Each entry cites the exact compiled source location in `arXiv:1703.03346v6`,
explains the mathematical discrepancy, points to a compiling Lean 4 counterexample on genuine
`WeightedTransitionSystem` / `WeightedModalFormula` carriers satisfying all standing assumptions of
the paper, and cites the amended formulation proved in the formalization.

---

### 1. Prose Transition List vs. Figure 4 in the Non-Image-Finite Example (Section 3)

- **Source location (`arXiv:1703.03346v6`)**: `paper.tex`, Section 3, Example 3.5,
  lines 790–793 vs. Figure 4 (TikZ edges on lines 763, 766, 769, 775, 778,
  and 781) and line 803.
- **Note**: Figure 4 depicts transitions $s \xrightarrow{4} n$ and $t \xrightarrow{4} n$ for
  every $n \in \mathbb{N}$ alongside $s \xrightarrow{1} n$ and $t \xrightarrow{1} n$, and the
  argument on line 803 relies on these weight-$4$ transitions ("masked by the bounds $1$ and $4$")
  so that $\theta^+(s)(T) = 4 = \theta^+(t)(T)$ whenever $T \cap \mathbb{N}$ is nonempty. However,
  the inline prose on lines 790–793 states that the transition relation is given by
  $\omega \xrightarrow{0} \omega$, $s \xrightarrow{2} \omega$, $t \xrightarrow{3} \omega$, and
  $n+1 \xrightarrow{0} n$, $s \xrightarrow{1} n$, and $t \xrightarrow{1} n$ for all
  $n \in \mathbb{N}$, omitting $s \xrightarrow{4} n$ and $t \xrightarrow{4} n$. Without those
  weight-$4$ transitions, $\theta^+(s)(S) = \sup \{1, 2\} = 2$ whereas
  $\theta^+(t)(S) = \sup \{1, 3\} = 3$, so $M_2 \top$ is satisfied at $s$ and refuted at $t$,
  breaking modal equivalence between $s$ and $t$.
- **Lean counterexample**:
  `Papers.arxiv_1703_03346.WeightedModalFormula.not_modalEquiv_nonImageFiniteProseOnlyWTS` on
  `Papers.arxiv_1703_03346.WeightedModalFormula.nonImageFiniteProseOnlyWTS` in
  `Papers/arxiv_1703_03346/Logic.lean`.
- **Formalized statement**: `Papers.arxiv_1703_03346.WeightedModalFormula.nonImageFiniteWTS` and
  `Papers.arxiv_1703_03346.WeightedModalFormula.nonImageFinite_modalEquiv_not_bisimilar` in
  `Papers/arxiv_1703_03346/Logic.lean` include the weight-$4$ transitions depicted in Figure 4 and
  establish both modal equivalence and non-bisimilarity of $s$ and $t$.

---

### 2. Weight Condition $R_\varphi \subseteq R_\rho$ vs. $Q_\varphi \subseteq R_\rho$ in $\mathcal{L}[\rho]$ (Section 4.2)

- **Source location (`arXiv:1703.03346v6`)**: `paper.tex`, Section 4.2, lines 1175, 1191, and 1204.
- **Note**: Line 1175 defines the bounded fragment $\mathcal{L}[\rho]$ by
  $$\mathcal{L}[\rho] = \{\varphi \in \mathcal{L} \mid R_\varphi \subseteq R_\rho,\; md(\varphi) \leq md(\rho) \text{ and } \Sigma_\varphi \subseteq \Sigma_\rho\},$$
  and line 1191 equips the quotient $\mathcal{L}_\leftrightarrow[\rho]$ with the Boolean meet
  $\hat{\varphi} \land \hat{\psi} = h(\varphi \land \psi)$. Because $R_\varphi$ interpolates all
  multiples $j / gr(\varphi)$ across the interval $[\min Q_\varphi, \max Q_\varphi]$, the subset
  condition $R_\varphi \subseteq R_\rho$ is not closed under conjunction $\land$ even when
  $Q_\rho, Q_{\varphi_1}, Q_{\varphi_2}$ are all nonempty: for $\rho = L_2 p$, $\varphi_1 = L_0 p$
  ($R_{\varphi_1} = \{0\}$), and $\varphi_2 = L_2 p$ ($R_{\varphi_2} = \{0, 2\}$), both $\varphi_1$
  and $\varphi_2$ satisfy $R_{\varphi_i} \subseteq R_\rho$, $md(\varphi_i) \le md(\rho)$, and
  $\Sigma_{\varphi_i} \subseteq \Sigma_\rho$, yet
  $R_{\varphi_1 \land \varphi_2} = \{0, 1, 2\} \not\subseteq \{0, 2\} = R_\rho$. As indicated by
  the prose on line 1204 ("$R_\rho$ ensures that only finitely many weights on the modalities are
  used"), the intended syntactic condition is $Q_\varphi \subseteq R_\rho$.
- **Lean counterexample**:
  `Papers.arxiv_1703_03346.WeightedModalFormula.exists_rangeSet_subset_not_and_closed` in
  `Papers/arxiv_1703_03346/Lindenbaum.lean`.
- **Formalized statement**: `Papers.arxiv_1703_03346.WeightedModalFormula.inLanguage` uses
  `modalWeights φ ⊆ rangeSet ρ` ($Q_\varphi \subseteq R_\rho$), under which $\mathcal{L}[\rho]$ is
  closed under all Boolean connectives and forms the finite Lindenbaum–Tarski Boolean algebra
  `LindenbaumAlgebra ρ` in `Papers/arxiv_1703_03346/Lindenbaum.lean`.

---

### 3. Modal Depth of Characteristic Formulae $\llparenthesis v \rrparenthesis$ in Filtration Weight Sets (Section 4.2)

- **Source location (`arXiv:1703.03346v6`)**: `paper.tex`, Section 4.2, lines 1259–1262 and
  lines 1270–1275 (`L(u, v)` and `M(u, v)`).
- **Note**: Lines 1259–1262 define the characteristic formula $\llparenthesis \Phi
  \rrparenthesis = \bigwedge_{\hat{\varphi} \in \Phi} \varphi$ of any subset $\Phi \subseteq
  \mathcal{L}_\leftrightarrow[\rho]$, and lines 1270–1275 define
  $$L(u, v) = \{r \mid h(L_r \llparenthesis v \rrparenthesis) \in u\}, \qquad M(u, v) = \{s \mid h(M_s \llparenthesis v \rrparenthesis) \in u\}$$
  for ultrafilters $u, v \in \mathcal{U}[\rho]$. Because $v$ is an ultrafilter on the full
  depth-$md(\rho)$ algebra $\mathcal{L}_\leftrightarrow[\rho]$, $\llparenthesis v \rrparenthesis$
  generally has modal depth $md(\rho)$: for $\rho = L_1 p$ ($md(\rho) = 1$) and any ultrafilter $v$
  containing $h(\rho)$, every formula provably implied by $\llparenthesis v \rrparenthesis$ — and in
  particular $\llparenthesis v \rrparenthesis$ itself — has modal depth at least $1$, so
  $L_1 \llparenthesis v \rrparenthesis$ has modal depth $\ge 2 > md(\rho)$ and lies outside
  $\mathcal{L}[\rho]$ (the domain of $h$).
- **Lean counterexample**:
  `Papers.arxiv_1703_03346.WeightedModalFormula.charFormula_full_depth_witness` in
  `Papers/arxiv_1703_03346/Lindenbaum.lean`.
- **Formalized statement**: `Papers.arxiv_1703_03346.WeightedModalFormula.restrictUltrafilter` and
  `Papers.arxiv_1703_03346.WeightedModalFormula.charFormulaLower` restrict $v$ to the bounded
  Lindenbaum algebra of modal depth $\le md(\rho) - 1$ before forming
  $\llparenthesis v^- \rrparenthesis$, so that $L_r \llparenthesis v^- \rrparenthesis$ and
  $M_s \llparenthesis v^- \rrparenthesis$ belong to $\mathcal{L}[\rho]$ whenever $md(\rho) > 0$
  (with $L(u, v) = M(u, v) = \emptyset$ when $md(\rho) = 0$), establishing the filtration lemmas
  and Truth Lemma (`Papers.arxiv_1703_03346.WeightedModalFormula.truth_lemma`) in
  `Papers/arxiv_1703_03346/Completeness.lean`.

---

### 4. Reflexivity in the Comprehension for $\min(\Gamma)$ (Section 5)

- **Source location (`arXiv:1703.03346v6`)**: `paper.tex`, Section 5, line 1617.
- **Note**: Line 1614 defines the preorder $\varphi \leq \psi \iff \models \varphi \to
  \psi$, and line 1617 defines
  $$\min(\Gamma) = \{\varphi_i \in \Gamma \mid \text{there is no } \varphi_j \text{ such that } \varphi_j \leq \varphi_i\}.$$
  Because semantic entailment $\leq$ is reflexive ($\varphi_i \leq \varphi_i$), taking $\varphi_j =
  \varphi_i$ witnesses $\varphi_j \leq \varphi_i$ for every element of $\Gamma$, making the literal
  set comprehension empty for every $\Gamma$.
- **Lean counterexample**:
  `Papers.arxiv_1703_03346.WeightedModalFormula.literalPaperMin_eq_empty` in
  `Papers/arxiv_1703_03346/TableauExamples.lean`.
- **Formalized statement**: `Papers.arxiv_1703_03346.WeightedModalFormula.strictMinima` and
  `Papers.arxiv_1703_03346.WeightedModalFormula.modMinimalTargets` in
  `Papers/arxiv_1703_03346/Tableau.lean` define minimal elements on the equivalence-deduplicated
  list $\mathcal{L}(\Gamma)$ by requiring that every $\psi \in \Delta$ with $\psi \leq \varphi$
  also satisfies $\varphi \leq \psi$.

---

### 5. Minterm Branching and Negative-Bound Witnessing in the Table 2 `(mod)` Rule (Section 5)

- **Source location (`arXiv:1703.03346v6`)**: `paper.tex`, Section 5, Table 2
  and lines 1688–1695, Lemma 5.5 (lines 1824–1826 and 1917–1922),
  and Lemma 5.7 (lines 2008–2010 and 2151–2153).
- **Note**: In Table 2 and lines 1688–1695, the `(mod)` rule creates one child node
  $\langle \{\psi_i\}, \mathcal{I}^L_i, \mathcal{I}^M_i \rangle$ for each $\psi_i \in
  \min(\mathcal{L}(\{\varphi_1, \dots, \varphi_n\}))$ and includes a negative weight $r$ in
  $\mathbb{L}^-_i$ (or $\mathbb{M}^-_i$) iff $\models \psi_i \to \varphi'_j$. This formulation
  affects both directions of the tableau characterization:
  1. **Soundness (Lemma 5.5 and Lemma 5.7 $(\Leftarrow)$)**: In the proof of Lemma 5.5
     (lines 1917–1920), it is assumed that if $\not\models \psi_j \to \varphi'_i$ for all $\psi_j
     \in \Psi$, then no successor of $s$ in $\mathcal{M}(\mathcal{T})$ satisfies $\varphi'_i$.
     However, $\psi_j$ need not decide $\varphi'_i$: for the unsatisfiable formula
     $$\varphi_{\mathrm{unsat}} = L_3 p_1 \land \neg L_2 (p_1 \land p_2) \land \neg L_2 (p_1 \land \neg p_2),$$
     the positive target set is $\{p_1\}$, and neither $\models p_1 \to p_1 \land p_2$ nor
     $\models p_1 \to p_1 \land \neg p_2$ holds. Consequently, $\mathbb{L}^+_1 = \{3\}$ and
     $\mathbb{L}^-_1 = \emptyset$, yielding the consistent child $\langle \{p_1\}, [3, \infty),
     [0, \infty) \rangle$ and a successful literal tableau whose Algorithm 1 model sets $\ell(s_1)
     = \{p_1\}$ with weight $3$, satisfying $L_2(p_1 \land \neg p_2)$ and refuting
     $\varphi_{\mathrm{unsat}}$. (Moreover, when multiple successors satisfy $\varphi'_j$, $\neg L_r
     \varphi'_j$ and $\neg M_r \varphi'_j$ require only *one* witnessing successor of weight $< r$
     or $> r$, rather than all $\varphi'_j$-successors.)
  2. **Completeness (Lemma 5.7 $(\Rightarrow)$)**: Taking $\min(\mathcal{L}(\Gamma'_+))$ discards
     weaker disjunctive positive targets when a stronger positive target is present. For the
     satisfiable formula
     $$\varphi_{\mathrm{sat}} = L_3 p_1 \land L_1 (p_1 \lor p_2) \land \neg L_2 (p_1 \lor p_2)$$
     (satisfied at $s_0$ with transitions $s_0 \xrightarrow{3} s_1 \in \llbracket p_1 \rrbracket$
     and $s_0 \xrightarrow{1} s_2 \in \llbracket p_2 \rrbracket$), $\min(\mathcal{L}(\{p_1, p_1
     \lor p_2\})) = \{p_1\}$ retains only $\psi_1 = p_1$, giving $\mathbb{L}^+_1 = \{1, 3\}$,
     $\mathbb{L}^-_1 = \{2\}$, and the inconsistent interval $\mathcal{I}^L_1 = [3, 2)$.
- **Lean counterexamples**:
  `Papers.arxiv_1703_03346.WeightedModalFormula.literalModUnsound_counterexample` and
  `Papers.arxiv_1703_03346.WeightedModalFormula.literalModIncomplete_counterexample` in
  `Papers/arxiv_1703_03346/TableauExamples.lean`.
- **Formalized statement**: `Papers.arxiv_1703_03346.WeightedModalFormula.ModalChild`,
  `Papers.arxiv_1703_03346.WeightedModalFormula.IsValidModalCover`, and
  `Papers.arxiv_1703_03346.WeightedModalFormula.Tableau.IsValidTableau`
  (`Papers/arxiv_1703_03346/Tableau.lean`) branch disjunctively (`modChoice`) over valid covers of
  minterm truth-assignments $A \subseteq \Sigma_{\mathrm{mod}}(\Gamma)$ paired with
  negative-modality witness assignments (`witnessL`, `witnessM`). With this `(mod)` rule,
  Algorithm 1 (`Papers.arxiv_1703_03346.WeightedModalFormula.tableauWTS`) is sound
  (`Papers.arxiv_1703_03346.WeightedModalFormula.satisfies_tableauWTS_root` in
  `TableauModel.lean`), any two tableaux for $\varphi$ agree on success
  (`Papers.arxiv_1703_03346.WeightedModalFormula.tableau_isSuccessful_iff_of_isTableauFor` in
  `Satisfiability.lean`), $\varphi$ is satisfiable if and only if a successful tableau for
  $\varphi$ exists
  (`Papers.arxiv_1703_03346.WeightedModalFormula.isSatisfiable_iff_exists_successful_tableau` in
  `Satisfiability.lean`), and `Papers.arxiv_1703_03346.WeightedModalFormula.tableauSatCheck`
  decides satisfiability constructively
  (`Papers.arxiv_1703_03346.WeightedModalFormula.tableauSatCheck_eq_true_iff` in
  `TableauDecider.lean`).

---

### Minor Typographical Notes in Worked Examples

- In Example 5.9 (`paper.tex` lines 2236, 2241, and 2248), line 2236 introduces $\varphi
  = \neg(\neg(L_2 p_1 \land M_5 L_1 p_1) \land \neg M_2 p_2)$, whereas the root of the displayed
  derivation tree on line 2248 omits the $\neg$ before $M_2 p_2$ (while its right child on line
  2247 is $\neg\neg M_2 p_2$, matching line 2236) and line 2241 prints $\mathcal{I}^M = [5,
  \infty)$ in place of $[0, 5]$ (and Example 5.10 on line 2285 prints $[0, \infty]$ in place of
  $[0, \infty)$). `Papers/arxiv_1703_03346/TableauExamples.lean` formalizes the formula from line
  2236 together with its valid tableau, all three witness subtrees, and the Figure 6 model
  (`exSatFigWTS`).

## Source & Attribution

- **Title**: *Reasoning About Bounds in Weighted Transition Systems*
- **Authors**: Mikkel Hansen, Kim Guldstrand Larsen, Radu Mardare, and Mathias Ruggaard Pedersen
  (Department of Computer Science, Aalborg University, Denmark)
- **Copyright**: Copyright © 2017–2018 Mikkel Hansen, Kim Guldstrand Larsen, Radu Mardare, and
  Mathias Ruggaard Pedersen, retained under CC BY 4.0.
- **Source**: https://arxiv.org/abs/1703.03346 (`arXiv:1703.03346v6`), published in *Logical
  Methods in Computer Science*, Volume 14, Issue 4 (November 26, 2018), lmcs:4345, DOI:
  https://doi.org/10.23638/LMCS-14(4:19)2018.
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  canonical URL: https://creativecommons.org/licenses/by/4.0/ ; legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode .
- **Disclaimer of Warranties**: The original work is licensed without warranties of any kind, as
  set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of the CC BY 4.0
  license (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules
  (`Papers/arxiv_1703_03346/*.lean`) and companion documentation (`README.md`) are an
  AI-generated formalization adapted from `arXiv:1703.03346v6` (itself an extended journal version
  of the authors' earlier conference paper). Mathematical definitions, examples, theorems, and
  proofs have been translated and verified in Lean 4, with formalization notes and statement
  repairs documented in `## Formalization Notes`. No endorsement by, or affiliation with, the
  original authors or copyright holders is implied.

## Scope & Verification Summary

Every mathematical definition, lemma, proposition, theorem, algorithm, and worked example in
Sections 2–5 of `arXiv:1703.03346v6` (`paper.tex`) is formalized under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s,
zero additional axioms, and zero unproven conjecture hypotheses.

Statement discrepancies identified during formalization (the prose vs. Figure 4 weight-$4$
transitions in Example 3.5, the conjunction-closure and modal-depth conditions in the Section 4.2
filtration construction, reflexivity in the Section 5 $\min(\Gamma)$ comprehension, and the
minterm/negative-witness formulation of the Section 5 Table 2 `(mod)` rule) are documented
alongside compiling counterexamples and repaired proofs in `## Formalization Notes`.

## Axioms

All declarations in `Papers/arxiv_1703_03346/` depend exclusively on the **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero `admit`s, and zero custom
`axiom` declarations.

## Section-to-Module Mapping

All declarations below reside in `namespace Papers.arxiv_1703_03346`.

| Paper Section | Lean Module | Contents |
|:--- |:--- |:--- |
| Section 2 (Model) | `Papers/arxiv_1703_03346/Model.lean` | Weighted transition systems (`WeightedTransitionSystem`), image-finiteness (`IsImageFinite`), transition weight image sets (`theta`, Definition 2.2), `EReal`-valued lower/upper bounds (`thetaLower`, `thetaUpper`), Lemmas 2.4–2.5 (`theta_mono`, `theta_union`, `theta_inter_subset`), classical (`IsWeightedBisimulation`, `WeightedBisimilar`, Definition 2.6, Lemma 2.11) and generalized (`IsGeneralizedBisimulation`, `GeneralizedBisimilar`, Definition 2.7) weighted bisimulation, Lemma 2.8, Theorem 2.9, strict coarseness (Example 2.10, Figure 2, Theorem 2.12), and the robot vacuum cleaner example (Example 2.3, Figure 1) |
| Section 3 (Logic) | `Papers/arxiv_1703_03346/Logic.lean` | Syntax (`WeightedModalFormula`, Definition 3.1) with rational bound modalities `L_r` and `M_r` (`r : NNRat`), Tarskian semantics (`Satisfies`, `IsSatisfiable`, `IsValid`, Definition 3.2, Figure 3), invariance under generalized weighted bisimulation (`bisimulation_invariance_forward`), characteristic-formula separation (`exists_formula_theta_eq`, Lemma 3.4), Hennessy–Milner characterization on image-finite WTSs (`generalizedBisimilar_iff_modalEquiv`, Theorem 3.6), robot vacuum cleaner logic example (Example 3.3), and the non-image-finite counterexample (Example 3.5, Figure 4) |
| Section 4.1 (Axiomatic System) | `Papers/arxiv_1703_03346/Hilbert.lean` | Hilbert calculus (`Provable`, Table 1 axioms `A1`–`A7`, `A2'`–`A5'`, rules `R1`, `R1'`, `R2`, modus ponens), set derivability and consistency (`SetProvable`, `IsConsistent`, `IsSetConsistent`, `isConsistent_iff_isSetConsistent_singleton`), derived theorems `T1`–`T5` (Lemma 4.1), Soundness (`soundness`, Theorem 4.2), and semantic refutations of naive conjunction schemas without `L_0 (φ ∧ ψ)` |
| Section 4.2 (Finite Model Property and Completeness, part 1) | `Papers/arxiv_1703_03346/Lindenbaum.lean` | Syntactic parameters (`modalWeights`, `atomSet`, `granularity`, `rangeSet`, `inLanguage`), bounded Lindenbaum–Tarski Boolean algebras (`BoundLindenbaum`, `LindenbaumAlgebra`), finiteness (`BoundLindenbaum.instFinite`, Proposition 4.3), Boolean ultrafilters (`BooleanUltrafilter`), ultrafilter dichotomy (`ultrafilter_dichotomy`, Lemma 4.4), characteristic formulae (`charFormula`), and surjective ultrafilter restriction across modal depths (`restrictUltrafilter_surjective`) |
| Section 4.2 (Finite Model Property and Completeness, part 2) | `Papers/arxiv_1703_03346/Completeness.lean` | Canonical ultrafilter filtration WTS (`filtrationWTS`, Figure 5), bound-set lemmas (`filtrationL_nonempty_of_filtrationM_nonempty` for Lemma 4.5, `max_filtrationL_le_min_filtrationM` for Lemma 4.6), filtration disjunction lemma (`mem_sup_truthSet_charFormula_iff` for Lemma 4.7), Truth Lemma (`truth_lemma` for Lemma 4.8), Finite Model Property (`finite_model_property` for Theorem 4.9), Completeness (`completeness`, `provable_iff_isValid` for Theorem 4.10), and Non-Compactness (`non_compact` for Theorem 4.11) |
| Section 5 (Satisfiability, part 1) | `Papers/arxiv_1703_03346/Tableau.lean` | Extended bound intervals (`BoundInterval`, `buildIntervalL`, `buildIntervalM`), node consistency (`TableauNode.IsConsistent`, Definition 5.3), semantic entailment and strict minimal elements (`FormulaEntails`, `strictMinima`, `modMinimalTargets`), minterm modal covers (`ModalChild`, `IsValidModalCover`), tableau trees (`Tableau`, `IsValidTableau`, `IsTableauFor`, Definition 5.2, Table 2), and witness subtrees (`TableauWitness`, `Tableau.IsSuccessful`, Definition 5.4) |
| Section 5 (Satisfiability, part 2) | `Papers/arxiv_1703_03346/TableauModel.lean` | Algorithm 1 finite model construction (`WitnessState`, `tableauWTS`) and model soundness (`satisfies_tableauWTS_root`, repaired Lemma 5.5) |
| Section 5 (Satisfiability, part 3) | `Papers/arxiv_1703_03346/Satisfiability.lean` | Tableau equivalence (`tableau_isSuccessful_iff_of_isTableauFor`, Lemma 5.6), canonical tableau builder (`buildTableau`, `buildTableau_isTableauFor`), and tableau soundness and completeness (`isSatisfiable_iff_exists_successful_tableau`, repaired Lemma 5.7) |
| Section 5 (Satisfiability, part 4) | `Papers/arxiv_1703_03346/TableauDecider.lean` | Executable `List`-based satisfiability checker (`tableauSatCheck`), correctness (`tableauSatCheck_eq_true_iff`), computable `DecidablePred` instance (`decidableIsSatisfiable`, Theorem 5.8), and sharpness of `[DecidableEq AP]` (`decidableEqOfDecidableIsSatisfiable`) |
| Section 5 (Satisfiability, part 5) | `Papers/arxiv_1703_03346/TableauExamples.lean` | Worked Section 5 tableau examples (`modExFormulas` for Example 5.1, `exSatFormula` / `exSatFigWTS` for Example 5.9 and Figure 6, `exUnsatFormula` for Example 5.10) and formal counterexample witnesses for Section 5 statement discrepancies |

## Main Formalized Results

- **Bisimulation hierarchy (`Model.lean`)**: `Papers.arxiv_1703_03346.WeightedTransitionSystem.GeneralizedBisimilar`
  is an equivalence relation (Lemma 2.8) and the largest generalized weighted bisimulation
  (Theorem 2.9); `WeightedBisimilar ⊆ GeneralizedBisimilar` holds universally while the converse
  fails even on finite label-homogeneous WTSs (Theorem 2.12).
- **Hennessy–Milner theorem (`Logic.lean`)**:
  `Papers.arxiv_1703_03346.WeightedModalFormula.generalizedBisimilar_iff_modalEquiv` (Theorem 3.6)
  establishes that on image-finite WTSs, two states are generalized weighted bisimilar if and only
  if they satisfy the same modal formulae, whereas `nonImageFinite_modalEquiv_not_bisimilar`
  (Example 3.5) shows that image-finiteness cannot be dropped.
- **Soundness, Finite Model Property, Completeness, and Non-Compactness (`Hilbert.lean`, `Completeness.lean`)**:
  `Papers.arxiv_1703_03346.WeightedModalFormula.provable_iff_isValid` (Theorems 4.2 and 4.10)
  establishes $\vdash \varphi \iff \models \varphi$,
  `Papers.arxiv_1703_03346.WeightedModalFormula.finite_model_property` (Theorem 4.9) constructs a
  finite satisfying WTS for every consistent formula, and
  `Papers.arxiv_1703_03346.WeightedModalFormula.non_compact` (Theorem 4.11) exhibits an
  unsatisfiable countable set of formulae all of whose finite subsets are satisfiable.
- **Tableau model construction and decidability (`TableauModel.lean`, `Satisfiability.lean`, `TableauDecider.lean`)**:
  `Papers.arxiv_1703_03346.WeightedModalFormula.satisfies_tableauWTS_root` (repaired Lemma 5.5)
  proves that Algorithm 1 extracts a finite satisfying WTS from any witness subtree of a tableau
  for $\varphi$,
  `Papers.arxiv_1703_03346.WeightedModalFormula.isSatisfiable_iff_exists_successful_tableau`
  (repaired Lemma 5.7) proves that $\varphi$ is satisfiable if and only if it admits a successful
  tableau, and `Papers.arxiv_1703_03346.WeightedModalFormula.decidableIsSatisfiable` (Theorem 5.8)
  provides a constructive decision procedure for satisfiability whenever `AP` has decidable
  equality.
