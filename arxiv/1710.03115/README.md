# A Topological Scott Convergence Theorem

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper **A Topological Scott Convergence Theorem** (`arXiv:1710.03115v4`)
by Hadrian Andradi and Weng Kin Ho, published in *Logical Methods in Computer Science*, Volume 15,
Issue 1 (March 22, 2019), DOI: [10.23638/LMCS-15(1:29)2019](https://doi.org/10.23638/LMCS-15(1:29)2019).

## Source & Attribution

- **Title:** A Topological Scott Convergence Theorem
- **Authors:** Hadrian Andradi and Weng Kin Ho
- **Copyright:** Copyright © 2017–2019 Hadrian Andradi and Weng Kin Ho, retained under the Creative
  Commons Attribution 4.0 International license.
- **Source:** [https://arxiv.org/abs/1710.03115](https://arxiv.org/abs/1710.03115)
  (`arXiv:1710.03115v4`); published in *Logical Methods in Computer Science*, Volume 15, Issue 1
  (2019), `lmcs:1526`, DOI: [10.23638/LMCS-15(1:29)2019](https://doi.org/10.23638/LMCS-15(1:29)2019).
- **Source Paper License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties:** Pursuant to Section 5 of CC BY 4.0, the original work is provided
  "as-is" and "as-available" without warranties or representations of any kind.
- **Modifications / Adaptation Notice:** The Lean 4 modules under `Papers/arxiv_1710_03115/`,
  together with this `README.md`, constitute an AI-generated formalization adapted from the source
  paper by translating its mathematical definitions, statements, examples, and proofs into Lean 4.
  No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, lemmas, propositions, theorems, remarks, and concrete
examples across Sections 1–5 and Appendix A (including all nine rows and remarks of Table 1) of
`arXiv:1710.03115v4`. Every statement is proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms. All paper
declarations reside inside `namespace Papers.arxiv_1710_03115`.

### Key Formalized Results

1. **Moore–Smith Nets, Induced Topologies, and Kelley's Characterization (Section 2, `Nets.lean`):**
   Universe-polymorphic nets over nonempty upward-directed preorders (`Net`), subnets
   (`Net.IsSubnet`), the `(Constants)` and `(Subnets)` axioms (`SatisfiesConstants`,
   `SatisfiesSubnets`), topological net convergence (`topConvergence`), convergence-induced
   topologies (`inducedTopology`, `IsTopologicalConvergence`), Kelley's characterization of
   topological containment (`isOpen_subset_iff_topConvergence_le`, `le_iff_topConvergence_le`) and
   uniqueness of the inducing topology (`topConvergence_injective`), and eventual lower bounds
   (`eventualLowerBounds`).
2. **Sup-Sober Spaces, the Scott Derivative, Lower Vietoris Topology, and $C$-Spaces (Sections 2 & 4, `SupSober.lean`):**
   Finite-intersection characterizations of irreducible sets, specialization least upper bounds
   (`SpecLUB`), the $\mathcal{ID}$ replacement principle on Alexandroff spaces
   (`isIrreducible_withUpperSet_iff_directed`), the irreducibly derived topology / Scott derivative
   $\tau_{\mathrm{SI}}$ (`scottDerivative`) with $\mathrm{SI}(\mathrm{A} P) = \Sigma P$
   (`scottDerivative_withUpperSet_eq_scott`), sup-sober $T_0$ spaces (`IsSupSober`) and Zhao–Ho's
   fixed-point theorem $\tau = \tau_{\mathrm{SI}}$ (`isSupSober_iff_eq_scottDerivative`), the lower
   Vietoris topology $\nu_{\mathcal{I}}$ on irreducible subsets (`IrreducibleSet`,
   `isOpen_lowerVietoris_iff`) and sobrification (`sobrificationTopology`), and $C$-spaces
   (`IsCSpace`) with Erné's directed-subset approximation theorem
   (`exists_directed_subset_specLowerClosure_upperBounds_eq`).
3. **Generalized $\mathcal{M}$-Continuity, $\mathcal{M}$-Convergence, and Classical Poset/DCPO Scott Convergence (Sections 1 & 3, `MSystem.lean`):**
   Subset systems $\mathcal{M}$ containing singletons (`ContainsSingletons`), $\ll_{\mathcal{M}}$
   (`mWayBelow`), $\sigma_{\mathcal{M}}$ (`mSigma`) and its union interior (`mSigmaInterior`),
   $\mathcal{M}$-convergence (`mConvergence`) and $\tau_{\mathcal{M}}$ (`mTopology`), preservation
   of constants and subnets, the finite upper-bound neighborhood characterization of
   $\tau_{\mathcal{M}}$-open sets (`isOpen_mTopology_iff`), $\sigma_{\mathcal{M}} \subseteq
   \tau_{\mathcal{M}}$ (`mSigma_subset_isOpen_mTopology`), the three-element antichain witness
   $\sigma_{\mathcal{N}} \subsetneq \tau_{\mathcal{N}}$ (`ThreeHat`,
   `mSigma_antichains_ssubset_isOpen_mTopology`), $\mathcal{M}$-continuous and strongly
   $\mathcal{M}$-continuous posets (`IsMContinuous`, `IsStronglyMContinuous`), and the directed-set
   specialization proving Scott's complete-lattice $\liminf$ formula
   (`scottConvergence_completeLattice_iff_liminf`), the Zhao–Zhao poset Scott convergence theorem
   (`isTopologicalConvergence_scottConvergence_iff_isContinuousPreorder`), and the classical dcpo
   Scott convergence theorem (`dcpoScottConvergence_eq_topConvergence_scott_iff`).
4. **$\mathcal{I}$-Convergence, $\mathcal{I}$-Continuous Spaces, and $\mathcal{I}$-Stable Spaces (Section 4, `IStable.lean`):**
   Space-level $\mathcal{I}$-approximation (`irrWayBelow`), $\sigma_{\mathcal{I}}$ (`irrSigma`), and
   $\mathcal{I}$-convergence (`irrConvergence`, `irrTopology`), the cofinite-topology separation
   $\tau_{\mathrm{SI}} \subsetneq \tau_{\mathcal{I}}$ on $\mathbb{N}$
   (`scottDerivative_ssubset_irrTopology_cofiniteNat`), $\mathcal{I}$-continuous spaces
   (`IsIContinuous`) and their characterization (`isIContinuous_iff`), $\mathcal{I}$-stable spaces
   (`IsIStable`), and the nine-statement implication/equivalence theorem
   (`iContinuous_fundamental_chain`: $(1) \Rightarrow (2) \Leftrightarrow (3) \Leftrightarrow (4)
   \Rightarrow (5) \Rightarrow (6) \Leftrightarrow (7) \Leftrightarrow (8) \Rightarrow (9)$).
5. **$\mathcal{DI}$ Spaces, Johnstone's Space, and the Topological Scott Convergence Theorem (Sections 4 & 5, `DISpaces.lean`, `MainTheorem.lean`):**
   $\mathcal{DI}$ spaces (`IsDISpace`), Johnstone's dcpo $\mathbb{J}$ (`Johnstone`) and space
   $\Sigma \mathbb{J}$ (`WithScott Johnstone`, proving $\mathcal{DI}$, sup-sobriety, failure of the
   $C$-space property, non-continuity, non-$\mathcal{I}$-stability, and non-sobriety), the
   specialization-order equivalences on $\mathcal{DI}$ spaces (`diSpace_specialization_equivalences`),
   the full two-part Topological Scott Convergence Theorem (`topological_scott_convergence_theorem`),
   recovery of the classical Scott convergence theorem via Alexandroff spaces, and impossibility of
   the parity configurations `(- + + +)` and `(- + + -)`
   (`not_exists_not_isIStable_and_isIContinuous_and_isSupSober`).
6. **Appendix A Concrete Spaces and Table 1 Parity Classification (`Examples.lean`, `JohnstoneExamples.lean`):**
   General order-compatible topology containments $\nu(P) \subseteq \sigma(P) \subseteq \alpha(P)$
   and complete parity and topology-containment classifications for $T_1$ spaces, continuous Scott
   spaces $\Sigma P$, Alexandroff spaces $\mathrm{A} P$, $\mathrm{A}\mathbb{R}$,
   $\Sigma \mathbb{R}_2$ (`TwoRealTop`), $\mathrm{A} T$ (`PosetT`), $\Sigma \mathbb{D}$ (`PosetD`),
   $\Sigma \mathbb{J}$ (`Johnstone`), and $\Sigma \mathbb{J}^*$ (`WithTop Johnstone`).

## Section-to-Module Mapping

| Paper Section | Lean Module | Contents |
|:--- |:--- |:--- |
| Section 1 | `Papers/arxiv_1710_03115/MSystem.lean`, `Papers/arxiv_1710_03115/MainTheorem.lean` | Classical Scott Convergence Theorem (Theorem 1.1), complete-lattice $\liminf$ equivalence, and Alexandroff recovery |
| Section 2 | `Papers/arxiv_1710_03115/SupSober.lean`, `Papers/arxiv_1710_03115/Nets.lean` | Irreducible sets, specialization order, $\tau_{\mathrm{SI}}$, sup-sober characterization (Theorem 2.1), Moore–Smith nets, and Kelley's theorem (Proposition 2.2) |
| Section 3 | `Papers/arxiv_1710_03115/MSystem.lean` | $\mathcal{M}$-subset systems, $\mathcal{M}$-convergence (Definition 3.2, Lemma 3.3), $\tau_{\mathcal{M}}$ characterization (Lemma 3.4), $\sigma_{\mathcal{M}} \subseteq \tau_{\mathcal{M}}$ (Lemma 3.5), antichain counterexample (Remark 3.6), $\mathcal{M}$-way-below and $\mathcal{M}$-continuity (Proposition 3.7, Definition 3.8, Lemmas 3.10–3.14) |
| Section 4 (part 1) | `Papers/arxiv_1710_03115/IStable.lean`, `Papers/arxiv_1710_03115/SupSober.lean` | $\mathcal{I}$-convergence, cofinite $\mathbb{N}$ separation (Remark 4.1), $\mathcal{I}$-continuity (Definition 4.2, Lemma 4.3), $\mathcal{I}$-stability (Definition 4.4, Examples 4.5), lower Vietoris topology, and the 9-part fundamental theorem (Theorem 4.6) |
| Section 4 (part 2) & Section 5 | `Papers/arxiv_1710_03115/DISpaces.lean`, `Papers/arxiv_1710_03115/MainTheorem.lean` | $C$-spaces (Proposition 4.7), $\mathcal{DI}$ spaces (Definition 4.8, Examples 4.9), Johnstone's space $\Sigma \mathbb{J}$, $\mathcal{DI}$ specialization equivalences (Remark 4.10), Topological Scott Convergence Theorem (Theorem 4.11), and Section 5 excluded parity configurations |
| Appendix A | `Papers/arxiv_1710_03115/Examples.lean`, `Papers/arxiv_1710_03115/JohnstoneExamples.lean` | Concrete posets $\mathbb{R}_2$, $T$, $\mathbb{D}$, $\mathbb{J}^*$ and complete classification of Table 1 |

## Formalization Notes

None.
