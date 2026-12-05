# A universal tree balancing theorem (`arXiv:1704.08705`)

Complete Lean 4 formalization of Moses Ganardi and Markus Lohrey, *A universal tree balancing theorem* (`arXiv:1704.08705`). Every definition, lemma, proposition, and theorem in Sections 2–6 is proved unconditionally under standard Lean axioms, with zero `sorry`s and zero megatheorem axioms.

All declarations live inside `namespace Papers.arxiv_1704_08705` and are exported through the umbrella module [`Papers/arxiv_1704_08705.lean`](Papers/arxiv_1704_08705/).

## Source & Attribution

- **Title**: *A universal tree balancing theorem*
- **Author(s)**: Moses Ganardi, Markus Lohrey
- **Copyright**: Copyright © 2017 Moses Ganardi, Markus Lohrey (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1704.08705 (`arXiv:1704.08705`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Reuse

The formalization builds directly on canonical upstream libraries rather than duplicating them:

- **Mathlib**: `Language α` and `KleeneAlgebra` (`Mathlib.Computability.Language`) for regular expressions (Theorem 6.2); `AddSemigroup`, `Semigroup`, `LeftDistribClass`, `RightDistribClass` for arbitrary zero-less, unit-less, non-commutative semirings (Theorem 6.3); `Matrix` for the non-commutative witness.
- **Cslib**: `Cslib.Logic.WordMSO.wordLanguage` for word structures over finite alphabets.
- **CslibFrontier**: `CslibFrontier.Logics.FirstOrder.Operator` (`Formula`, `Shape`, `Binder`, `Interpretation`) for first-order logic with tuple majority quantifiers (`FOM`); `CslibFrontier.Logics.FirstOrder.Ordered` (`BitArithmetic`, `BitSum`, `Division`, `Multiplication`, `Query`, `Tuple`, `TupleBit`, `lexEquiv`, `lexRank`) for built-in ordered arithmetic and `BIT` predicates.

## Formalized Results (1:1 Map to `arXiv:1704.08705`)

Every compiled definition, lemma, proposition, and theorem in `main.tex` is mapped below.

| Paper Item | Source Location | Lean Declaration (`Papers.arxiv_1704_08705.*`) | Module |
| --- | --- | --- | --- |
| `FOM ⊆ TC⁰` (Sec. 2.4) | `main.tex:295–320` | `inUniformTC0_of_fomSentence` | `FOMToTC0.lean` |
| `FOM ⊆ NC¹` (Sec. 2.4) | `main.tex:295–320` | `inUniformNC1_of_fomSentence` | `FOMToNC1.lean` |
| Lemma 3.1 (`lem:term-anc`) | `main.tex:332–337` | `term_to_anc_fomComputable`, `anc_to_term_fomComputable` | `TermAncRep.lean` |
| Lemma 3.2 (`lem:anc-to-ec`) | `main.tex:359–363` | `anc_to_ec_fomComputable` | `ECRep.lean` |
| Lemma 3.3 (`lem:unfold`) | `main.tex:385–390` | `unfold_fomComputable` | `ECUnfold.lean` |
| Lemma 3.4 (`lem:circuit-unfold`) | `main.tex:401–406` | `circuit_unfold_fomComputable` | `ECUnfold.lean` |
| Lemma 3.5 (`lem:min-dag`) | `main.tex:413–417` | `minDag_fomComputable`, `minDagPointed_fomComputable` | `MinDag.lean` |
| Lemma 3.6 (`lem:connectors`) | `main.tex:450–461` | `realize_connectorsAtFOM`, `realize_connectorsExistFOM` | `Connectors.lean` |
| Lemma 3.7 (`lem:guarded`) | `main.tex:537–540` | `guardedTransduction_ec_fomComputable` | `GuardedTransduction.lean` |
| Lemma 3.8 (`lem:copy-gates`) | `main.tex:572–577` | `copyGates_elim_fomComputable` | `CopyGates.lean` |
| Lemma 4.2 (`lem:tree-contract-seq`) | `main.tex:1354–1357` | `treeContract_fomComputable` | `TreeContractionFOM.lean` |
| Prop. 4.3 (`prop:hierarchical-def-binary`) | `main.tex:1387–1391` | `cpHierDef_fomComputable`, `cpHierDef_depth_le`, `cpHierDef_width_le` | `TreeContractionFOM.lean`, `CPHierDef.lean` |
| Prop. 4.4 (`prop-n/log n`) | `main.tex:1449–1454` | `smallHierDef_binary_fomComputable` | `SmallTreeDecompFOM.lean` |
| Prop. 4.5 (`prop:hierarchical-def-arb`) | `main.tex:1650–1656` | `smallHierDef_arb_fomComputable`, `KOrderedTree.arbSmallHierDef_bounds` | `ZoneEmbeddingFOM.lean` |
| Theorem 4.6 (`thm:hierarchical-def`) | `main.tex:1975–1980` | `normalFormHierDef_fomComputable` | `NormalFormHierDefFOM.lean` |
| Definition 5.1 (`𝒜(Σ)`) | `main.tex:2026–2045` | `TslpSort`, `TslpOp`, `tslpSignature`, `freeTermContextAlgebra` | `Algebras.lean` |
| Theorem 5.2 (`thm:main-tslp`) | `main.tex:2047–2052` | `universal_tree_balancing_tslp`, `universal_tree_balancing_tslp_tc0` | `UniversalBalancing.lean` |
| Definition 5.3 (`ℱ(𝒜)`) | `main.tex:2072–2087` | `LinearTermFunc`, `linearFuncAlgebra` | `Algebras.lean` |
| Theorem 5.4 (`thm:main-algebra`) | `main.tex:2092–2096` | `universal_tree_balancing_algebra`, `universal_tree_balancing_algebra_tc0` | `UniversalBalancing.lean` |
| Theorem 5.5 (`thm:main-algebra-term`) | `main.tex:2100–2104` | `universal_tree_balancing_term`, `universal_tree_balancing_term_tc0` | `UniversalBalancing.lean` |
| Theorem 6.1 (`thm-kll`) | `main.tex:2123–2126` | `alg_eval_in_uniform_nc1` (witness: `alg_eval_in_uniform_nc1_witness`) | `AlgEvalNC1.lean` |
| Theorem 6.2 (`theorem-reg-exp`) | `main.tex:2171–2174` | `regExp_balance_fom`, `regExp_balance_tc0` (witness: `regExp_balance_witness`) | `RegExpBalance.lean` |
| Theorem 6.3 (`theorem-semiring`) | `main.tex:2278–2282` | `semiring_balance_fom`, `semiring_balance_tc0` (witness: `semiring_balance_witness`) | `SemiringBalance.lean` |

### Proof and Modeling Highlights

- **Direct proof of all cited prerequisites**: Both Lemma 3.1 (word-to-ancestor term conversion, citing Elberfeld–Jakoby–Tantau) and the circuit simulations `FOM ⊆ TC⁰` and `FOM ⊆ NC¹` (via carry-save adders in `NC1CSA.lean`) are proved from first principles under standard Lean axioms.
- **Full generality for semirings (Theorem 6.3)**: `semiring_balance_fom` and `semiring_balance_tc0` work over arbitrary zero-less, unit-less, non-commutative semirings `[AddSemigroup R] [Semigroup R] [LeftDistribClass R] [RightDistribClass R]` using the exact 16-form linear term functions `x ↦ c₁? + (a? · x · b?) + c₂?` (avoiding commutativity of `+`), verified with a concrete witness on `Matrix (Fin 2) (Fin 2) ℕ` (`semiring_balance_witness`).
- **Kleene algebra identity for regular expressions (Theorem 6.2)**: `kleene_dagger` proves `(α * β∗ * γ + δ)∗ = δ∗ * α * (β + γ * δ∗ * α)∗ * γ * δ∗ + δ∗` polymorphically for any `[KleeneAlgebra K]` and instantiates it on Mathlib's `Language α`, verified with a concrete witness on a size-7 regular expression over `Fin 2` (`regExp_balance_witness`).

## Module Structure

- **Foundations & Complexity (Sec. 2)**: `Algebras`, `FOM`, `FOMInterp`, `UniformTC0`, `FOMToTC0`, `AlgCircuits`, `UniformNC1`, `TupleBitFO`, `NC1TreeOps`, `CSALeafFO`, `NC1Quant`, `NC1Adder`, `NC1Compare`, `NC1CSACirc`, `NC1CSA`, `FOMToNC1`, `BinaryWordFOM`.
- **Tree & Dag Representations in FOM (Sec. 3)**: `TermTokens`, `TermAncRep`, `ECRep`, `ECFollow`, `MaskedProj`, `ECUnfold`, `TreeOrder`, `MinDag`, `Connectors`, `CopyElim`, `TupleEnc`, `GuardedTransduction`, `CopyGates`.
- **Hierarchical Tree Definitions (Sec. 4)**: `HierDef`, `TreeContraction`, `CPHierDef`, `TreeContractionFOM`, `CritTree`, `SmallTreeDecomp`, `SmallTreeDecompFOM`, `ZoneEmbedding`, `ZoneHierDef`, `ZoneHierDefIso`, `ZoneEmbeddingFOM`, `NormalFormStep1`, `NormalFormHierDef`, `NormalFormHierDefFOM`.
- **Universal Tree Balancing (Sec. 5)**: `TSLPTree`, `TSLPTranslation`, `UniversalBalancing`.
- **Applications (Sec. 6)**: `PaddedTSLP`, `RegExpKleene`, `SemiringLinFunc`, `CompReachFO`, `SpecTransduction`, `AlgEvalNC1Helpers`, `AlgEvalNC1Build`, `AlgEvalNC1`, `RegExpSpec`, `RegExpBalance`, `SemiringSpec`, `SemiringBalance`.
