# Alignment Elimination from Adams' Grammars (`arXiv:1706.06497`)

Lean 4 formalization of Härmel Nestra, *Alignment Elimination from Adams' Grammars*
(`arXiv:1706.06497`), proving every definition and theorem of Sections 2–3 unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with one source composition-order
correction documented with a compiling counterexample and repair in
[Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Alignment Elimination from Adams' Grammars*
- **Author(s)**: Härmel Nestra
- **Copyright**: Copyright © 2017 Härmel Nestra
- **Source**: https://arxiv.org/abs/1706.06497 (`arXiv:1706.06497`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live in `namespace Papers.arxiv_1706_06497` and build directly on Mathlib's
canonical binary relation carrier `SetRel ℕ ℕ` (`Mathlib.Data.Rel` / `SetRel.id`, `SetRel.inv`,
`SetRel.comp`, `SetRel.image`) to represent indentation and token-position relations in
$\Re(\mathbb{N}) = \wp(\mathbb{N} \times \mathbb{N})$. Following `main.tex:584`, the standing
requirement that grammar relations lie in $\Re^+(\mathbb{N})$ (binary relations with surjective
second projection, `IsRelPlus`) is expressed via `Expr.AllIndentRelPlus` and `Expr.AllRelPlus`;
leaving `Expr` parameterized by arbitrary `SetRel ℕ ℕ` also allows verifying sharpness theorems
showing why that standing $\Re^+(\mathbb{N})$ assumption is needed in Theorems 2.1, 2.4(2), and 3.1.

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_1706_06497/Defs.lean` | `IsRelPlus`, `gtRel`, `geRel`, `relaxedRel`, `Expr`, `AdamsGrammar`, `State` with `PartialOrder`, `Parse`, `ParseSized`, `SemEquiv`, `ZeroConsuming`, `PosConsuming`, `IsDisjointChoice`, syntactic predicates |
| `Papers/arxiv_1706_06497/Semantics.lean` | Semilattice $(\alpha, \gamma)$ lemmas, Theorems 2.1–2.5, literal-order counterexample for Theorem 2.3(2), $\Re^+(\mathbb{N})$ sharpness examples, Section 2.1 toy example |
| `Papers/arxiv_1706_06497/WellFormed.lean` | `Appr`, Theorem 3.1, `WF` / `WellFormed`, `StrictParse`, Theorem 3.2, Section 3.5 well-formedness counterexample (`disjointify_breaks_wf_example`) and modified approximation (`ApprMod`) |
| `Papers/arxiv_1706_06497/Splitting.lean` | Stage 1 splitting (`splitZero`, `splitOne`, `splitGrammar`), Theorem 3.3, `SplitConcat` soundness |
| `Papers/arxiv_1706_06497/AlignmentElim.lean` | Relation padding (`SemEquiv.parse_iff_all`), Theorem 3.4, Stage 2 alignment elimination (`elimAlign`, `elimAlignA`, `alignElimGrammar`), Theorem 3.5 |
| `Papers/arxiv_1706_06497/PositionElim.lean` | Stage 3 position elimination Steps 1–3 (`elimPos`, `elimPosP`, `posStep3Grammar`), Theorem 3.6, Step 4 (`posTermToIndent`, `posElimGrammar`) |
| `Papers/arxiv_1706_06497/Pipeline.lean` | End-to-end composition (`posElimGrammarRelPlus`, `full_alignment_and_position_elimination`) and concrete Haskell `do`-block witness (`doBlockGrammar`, `intended_domain_witness`) |
| `Papers/arxiv_1706_06497.lean` | Root module re-exporting all seven submodules |

## Main Results

Every compiled definition and theorem in `main.tex` is formalized
under `Papers.arxiv_1706_06497`:

| Paper item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Theorem 2.1 (`sem:uniq`, L594–602) | `Papers.arxiv_1706_06497.sem_uniq`, `parse_unique`, `parse_le`, `parse_progress_and_nonempty` (sharpness without $\Re^+(\mathbb{N})$: `sem_uniq_counterexample_without_relPlus`) |
| Definition (`sem:equiv`, L654–661) | `Papers.arxiv_1706_06497.SemEquiv` |
| Theorem 2.2 (`sem:maineq`, L677–699) | `Papers.arxiv_1706_06497.sem_maineq` and individual laws `sem_maineq_*` (non-distributivity witness: `indent_seq_not_semEquiv`) |
| Theorem 2.3 (`sem:absorb`, L734–750) | `Papers.arxiv_1706_06497.sem_absorb` and individual laws `sem_absorb_*` (repaired `(2)`: `sem_absorb_indent_comp`; literal-order disproof: `sem_absorb_indent_comp_literal_counterexample`) |
| Theorem 2.4 (`sem:alnhelp`, L823–835) | `Papers.arxiv_1706_06497.sem_alnhelp_zero`, `sem_alnhelp_pos` (remark L841–842: `sem_indent_seq_zero`; sharpness without $\Re^+(\mathbb{N})$: `sem_alnhelp_pos_counterexample_without_relPlus`) |
| Theorem 2.5 (`sem:locind`, L847–853) | `Papers.arxiv_1706_06497.sem_locind` |
| Theorem 3.1 (L1007–1017) | `Papers.arxiv_1706_06497.appr_sound` (sharpness without $\Re^+(\mathbb{N})$: `appr_sound_counterexample_without_relPlus`) |
| Theorem 3.2 (`elim:wf:strict`, L1112–1118) | `Papers.arxiv_1706_06497.elim_wf_strict`, `parse_terminates_of_wf`, `strictParse_of_parse_of_wf` |
| Theorem 3.3 (`trans:split:inv`, L1198–1214) | `Papers.arxiv_1706_06497.trans_split_inv`, `splitGrammar_parse_iff`, `splitGrammar_start_iff`, `splitGrammar_splitConcat` |
| Theorem 3.4 (`trans:align:gen`, L1260–1266) | `Papers.arxiv_1706_06497.trans_align_gen` |
| Theorem 3.5 (`trans:align:thm`, L1294–1297) | `Papers.arxiv_1706_06497.trans_align_thm`, `alignElimGrammar_parse_iff`, `alignElimGrammar_start_iff`, `alignElimGrammar_alignFree` |
| Theorem 3.6 (`elim:loc:thm`, L1345–1349) | `Papers.arxiv_1706_06497.elim_loc_thm`, `posStep3Grammar_parse_iff`, `posStep3Grammar_start_iff`, `posElimStep4Grammar_parse_iff`, `posElimGrammar_start_iff`, `posElimGrammar_posFree`, `posElimGrammar_alignFree` |
| Full pipeline (Sections 3.2–3.4, L1126–1375) | `Papers.arxiv_1706_06497.full_alignment_and_position_elimination`, `doBlockGrammar`, `intended_domain_witness` |
| Section 2.1 example & Section 3.5 discussion (L551–569, L1393–1429) | `Papers.arxiv_1706_06497.toy_example_parse`, `disjointify_breaks_wf_example`, `ApprMod`, `apprMod_choice_disjointify_iff` |

## Formalization Notes

- **Composition order in Theorem 2.3 (2) (`sem:absorb`, `main.tex:738-739`, `arXiv:1706.06497`):**
  In Section 2 (`main.tex:386`), relational composition is defined in left-to-right order as
  $r \circ s = \{(x, z) \mid \exists y.\,(x, y) \in r \wedge (y, z) \in s\}$, with forward image
  $r[Y] = \{x \mid \exists y \in Y.\,(y, x) \in r\}$ (`main.tex:382`). Under these definitions,
  $(r \circ s)^{-1}[I] = r^{-1}[s^{-1}[I]]$ and $(r \circ s)[I'] = s[r[I']]$, so nesting
  $(p^r)^s$ composes the relations as $r \circ s$ rather than $s \circ r$ (which would correspond
  to right-to-left functional composition). Taking the bijections $r = \mathrm{swap}(0, 1)$ and
  $s = \mathrm{swap}(1, 2)$ in $\Re^+(\mathbb{N})$ on state $(a^0, \{2\}, \mathrm{ff})$ under
  mode $\triangle$ shows $(a^r)^s \not\sim_g a^{s \circ r}$:
  `Papers.arxiv_1706_06497.sem_absorb_indent_comp_literal_counterexample`. The corrected law
  $(p^r)^s \sim_g p^{r \circ s}$ is proved unconditionally in
  `Papers.arxiv_1706_06497.sem_absorb_indent_comp` (and included in
  `Papers.arxiv_1706_06497.sem_absorb`). Nothing downstream in Section 3 relies on the reversed
  order.
- **Section 3.5 modified approximation remark (`main.tex:1413-1423`, `arXiv:1706.06497`):**
  In `Papers.arxiv_1706_06497.apprMod_choice_disjointify_iff`, equivalence of $p / q$ and
  $p / !p\,q$ under the modified approximation relation `ApprMod` requires that $q$ have at least
  one `ApprMod` outcome (`∃ m, ApprMod g q m`), which holds automatically for every well-formed
  expression. Without that condition, taking $d(X) = X$, $p = a\,X$, and $q = X$ yields
  `ApprMod g (p / !p q) .fail` (via Clause 0 on `!p`) while `¬ ApprMod g (p / q) .fail`:
  `Papers.arxiv_1706_06497.apprMod_choice_disjointify_counterexample`.
