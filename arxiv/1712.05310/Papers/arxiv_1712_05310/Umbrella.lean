module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans van Ditmarsch, Tim French,
   "Quantifying over Boolean announcements", arXiv:1712.05310, https://arxiv.org/abs/1712.05310,
   DOI: https://doi.org/10.46298/lmcs-18(1:20)2022. Original paper copyright (c) 2017 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1712_05310.Axiomatization
public import Papers.arxiv_1712_05310.BooleanClosure
public import Papers.arxiv_1712_05310.Closure
public import Papers.arxiv_1712_05310.Completeness
public import Papers.arxiv_1712_05310.Decidability
public import Papers.arxiv_1712_05310.Expressivity
public import Papers.arxiv_1712_05310.NormalForms
public import Papers.arxiv_1712_05310.Semantics
public import Papers.arxiv_1712_05310.Syntax

/-!
# Quantifying over Boolean Announcements (`arXiv:1712.05310`)

Lean 4 formalization of Hans van Ditmarsch and Tim French, *Quantifying over Boolean
announcements* (`arXiv:1712.05310`, DOI `10.46298/lmcs-18(1:20)2022`), verified under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero megatheorems.

## Scope Summary

* **Sections 2–4 (Syntax, Semantics, Boolean Closure, Expressivity, and Axiomatization)**: All
  definitions, lemmas, propositions, corollaries, and theorems across Sections 2–4 are formalized
  and proved on multi-agent S5 epistemic Kripke structures recalled from
  `PaperLib.Logic.Modal.EpistemicKripke`, including two sharp repairs paired with explicit
  counterexamples to the literal printed formulations (`not_nBisimilar_modEquivN` /
  `EpistemicKripke.NBisimilar.satisfies_iff` in `Semantics.lean`, and
  `not_provableLiteral_box_topOf` / `provable1_iff_provable` in `Axiomatization.lean`).
* **Section 5 (Closure Models, `φ`-Projection, and Refuted Key Results)**: All syntactic closure
  definitions, the closure cardinality bound `|cl(φ)| ≤ |φ| · 4^{|φ|}`, the worked closure example,
  maximal `φ`-sets, `x`-`φ`-closure models `Γ_x(φ)`, the `0`-closure Truth Lemma, and Lemma `useful`
  are formalized in `Closure.lean`, and the `φ`-projection `\overline{M}` together with verified
  counterexamples under all standing hypotheses refuting Section 5's `φ`-projection lemmas
  (`not_transitive_phiProjRawRel`, `not_phiProj_mem_canonicalClosureModels`,
  `not_satisfies_iff_phiProj`) and Corollary `everythingtogether`
  (`not_satisfiable_iff_exists_canonicalClosureModel`,
  `not_satisfiable_iff_exists_inclusiveClosureModel`) are formalized in `Decidability.lean`. The
  closing two-line decidability theorem (`3bapal.tex:1337-1339`), which depends strictly on
  Corollary `everythingtogether`, is therefore not formalized; see
  `Papers/arxiv_1712_05310/README.md` (`## Refuted Key Results` and `## Formalization Notes`).

## Modules

* `Papers.arxiv_1712_05310.Syntax`: BAPAL formulas, boolean formulas, fragment predicates,
  syntactic measures, and atom substitutions.
* `Papers.arxiv_1712_05310.NormalForms`: arbitrary announcement normal form (`AanfFormula`),
  necessity forms (`NecForm`), and possibility forms (`PosForm`).
* `Papers.arxiv_1712_05310.Semantics`: BAPAL truth semantics, bisimulation and `n`-bisimulation
  invariance, AANF translation, necessity/possibility duality, and validities `(4)`, `(MK)`, `(CR)`.
* `Papers.arxiv_1712_05310.BooleanClosure`: boolean closure `M̈` of an epistemic model and
  diamond/box reduction lemmas.
* `Papers.arxiv_1712_05310.Expressivity`: expressivity separations between BAPAL, multi-agent
  epistemic logic, APAL, and GAL.
* `Papers.arxiv_1712_05310.Axiomatization`: Hilbert systems `\axiombapal^\omega`, `\axiombapal^1`,
  `\axiombapal`, soundness of `R□^\omega`, `R□^1`, `R□`, and finitary system equivalence.
* `Papers.arxiv_1712_05310.Completeness`: canonical-model adequacy of `\axiombapal^\omega`,
  `\axiombapal^1`, and `\axiombapal`.
* `Papers.arxiv_1712_05310.Closure`: Section 5 closure `cl(φ)`, size bound, worked example,
  maximal `φ`-sets, `x`-`φ`-closure models `Γ_x(φ)` and `C(φ)`, `0`-closure Truth Lemma, and
  Lemma `useful`.
* `Papers.arxiv_1712_05310.Decidability`: Section 5 `φ`-projection `\overline{M}` and verified
  refutations of `lem:phiproj`, `lem:cannonical`, and `everythingtogether`.
-/

public section

namespace Papers.arxiv_1712_05310

end Papers.arxiv_1712_05310
