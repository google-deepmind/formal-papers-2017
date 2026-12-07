# Query-to-Communication Lifting for $\mathrm{P}^{\mathrm{NP}}$

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.CCC.2017.12`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Query-to-Communication Lifting for $\mathrm{P}^{\mathrm{NP}}$* by Mika Göös, Pritish Kamath, Toniann Pitassi, and Thomas Watson (32nd Computational Complexity Conference, CCC 2017, LIPIcs vol. 79, pp. 12:1–12:16, DOI: https://doi.org/10.4230/LIPIcs.CCC.2017.12).

## Overview

This package formalizes all definitions, examples, facts, claims, lemmas, corollaries, and main theorems of the paper in Lean 4 under `namespace Papers.lipics_ccc_2017_12`, reusing canonical shared carriers from `Mathlib`, `CslibFrontier` (`Cslib.Communication.Lifting.ind`, `Cslib.Communication.Lifting.IsDense`, `Cslib.Communication.Lifting.exists_dense_agreeOn`, `Cslib.Communication.Lifting.exists_forall_eq_of_isDense`, `Cslib.Communication.Protocol`, `Cslib.Communication.Nondeterministic.IsCover`), and `PaperLib` (`PaperLib.Communication.IsMonochromaticRectangle`, `PaperLib.CommunicationComplexity.IsGammaDense`).

Every result is proved completely with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including the proofs deferred to the full version in the conference paper (Theorem 8 on $\mathrm{P}^{\mathrm{NPdt}}(\mathrm{OMB}_n) \ge \Omega(\log n)$, Facts 4 and 5, Claim 18 on the Bob side of the full-support lemma, and Yannakakis's unambiguous-to-deterministic communication simulation).

## Source & Attribution

- **Title**: *Query-to-Communication Lifting for P^{NP}*
- **Author(s)**: Mika Göös, Pritish Kamath, Toniann Pitassi, Thomas Watson
- **Copyright**: Copyright © Mika Göös, Pritish Kamath, Toniann Pitassi, Thomas Watson (retained under CC BY 3.0).
- **Source**: `lipics-ccc-2017-12`; DOI: https://doi.org/10.4230/LIPIcs.CCC.2017.12; LIPIcs CCC 2017
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source publication. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `Papers.lipics_ccc_2017_12.Conjecture7` (lossless $\mathrm{P}^{\mathrm{NPdt}}$-to-$\mathrm{P}^{\mathrm{NPcc}}$ lifting) is passed as an explicit `Prop` hypothesis to the second part of Corollary 9 (`Papers.lipics_ccc_2017_12.corollary9_fact5_tight`), matching the conditional statement in Section 1.4 of the paper.

## Module Layout

| Module | Contents |
| :--- | :--- |
| `Papers/lipics-ccc-2017-12/Defs.lean` | Core definitions (`PNPDTree`, `ConjunctionDL`, `PNPProtocol`, `RectangleDL`, `ProductDist`, `IsBlockwiseDense`, `deficiency`, `oddMaxBit`, `uniqueRowOne`, `liftedFun`, `Conjecture7`) and semantic API lemmas. |
| `Papers/lipics-ccc-2017-12/DecisionLists.lean` | Inequality (1), Fact 4, Fact 5, Lemma 10 (product method for `DL^cc` and Impagliazzo–Williams corollary), and Lemma 11 (`DL^dt` characterization, partial and total). |
| `Papers/lipics-ccc-2017-12/OddMaxBit.lean` | Example 1 (`OMB` upper bounds for `DL^dt` and `P^{NPdt}`), Theorem 8 (`P^{NPdt}(OMB_n) ≥ Ω(log n)`), and Corollary 9 (unconditional tightness of Fact 4 and conditional tightness of Fact 5 under `Conjecture7`). |
| `Papers/lipics-ccc-2017-12/BobEntropy.lean` | Binary entropy Pinsker inequality, Shannon entropy subadditivity, sequential coordinate sampling, and Claim 18 (Bob side, `n = 1` and `n ≥ 2`). |
| `Papers/lipics-ccc-2017-12/FullSupport.lean` | Claim 15 (blockwise-density extraction), Claim 17 (Alice side second-moment bound), and Lemma 14 / Lemma 16 (full support lemma via Claims 17–18 and sharp `n ≥ 8` version). |
| `Papers/lipics-ccc-2017-12/Lifting.lean` | Section 3 upper bounds, Section 3.3 round-by-round elimination `(‡)`, Theorem 6 (lossless lifting for `DL`, partial and total), and Theorem 2 (quadratic lifting for `P^NP`, partial and total). |
| `Papers/lipics-ccc-2017-12/ProductUpperBound.lean` | Lemma 19 (`DL^dt(∀·US) ≥ √n`), Yannakakis Lemma 1 (unambiguous-to-deterministic protocol simulation), Section 4.2 product-distribution upper bound, and surjective bitstring decoders. |
| `Papers/lipics-ccc-2017-12/Application.lean` | Theorem 3 (exponential separation between `P^{NPcc}` and the product method on `{0, 1}^N × {0, 1}^N`) and unconditional non-degenerate witnesses. |
| `Papers/lipics-ccc-2017-12.lean` | Top-level umbrella re-exporting all modules above. |

## Paper-to-Lean Result Map

| Paper Item | Lean Declaration (`Papers.lipics_ccc_2017_12.*`) | Module |
| :--- | :--- | :--- |
| Example 1 (`OMB` upper bounds) | `dldt_oddMaxBit_le_one`, `dldt_oddMaxBit_eq_one`, `pnpdt_oddMaxBit_le` | `OddMaxBit.lean` |
| Inequality (1) (bipartition simulation) | `pnpcc_bipartitionFun_le`, `pnpcc_bipartitionFun_asymptotic` | `DecisionLists.lean` |
| Theorem 2 (Lifting for $\mathrm{P}^{\mathrm{NP}}$) | `theorem2_lifting_pnp`, `theorem2_lifting_pnp_partial`, `pnpcc_liftedFun_upper` | `Lifting.lean` |
| Theorem 3 (Product method failure) | `theorem3_product_method_failure`, `theorem3_product_method_failure_polylog` | `Application.lean` |
| Fact 4 ($\mathrm{DL}^{\mathrm{dt}}$ vs. $\mathrm{P}^{\mathrm{NPdt}}$) | `dldtPartial_le_pnpdtPartial`, `pnpdtPartial_le_dldtPartial_sq`, `fact4_pnpdt_dldt` | `DecisionLists.lean` |
| Fact 5 ($\mathrm{DL}^{\mathrm{cc}}$ vs. $\mathrm{P}^{\mathrm{NPcc}}$) | `dlccPartial_le_two_mul_pnpccPartial`, `pnpccPartial_le_dlccPartial_sq` | `DecisionLists.lean` |
| Theorem 6 (Lifting for $\mathrm{DL}$) | `theorem6_lifting_dl`, `theorem6_lifting_dl_partial` | `Lifting.lean` |
| Conjecture 7 | `Conjecture7` | `Defs.lean` |
| Theorem 8 ($\mathrm{P}^{\mathrm{NPdt}}(\mathrm{OMB}) \ge \Omega(\log n)$) | `theorem8_pnpdt_oddMaxBit_lower_pow`, `theorem8_pnpdt_oddMaxBit_lower` | `OddMaxBit.lean` |
| Corollary 9 (Tightness of Facts 4 & 5) | `corollary9_fact4_tight`, `corollary9_fact5_tight` | `OddMaxBit.lean` |
| Lemma 10 (Product method for $\mathrm{DL}^{\mathrm{cc}}$) | `lemma10_product_method`, `lemma10_product_method_logb`, `impagliazzo_williams_product_method` | `DecisionLists.lean` |
| Lemma 11 (Characterization for $\mathrm{DL}^{\mathrm{dt}}$) | `lemma11_dldtPartial_le_iff`, `lemma11_dldt_le_iff` | `DecisionLists.lean` |
| Definitions 12 & 13 | `IsBlockwiseDense`, `deficiency` | `Defs.lean` |
| Lemma 14 / Lemma 16 (Full support) | `lemma14_fullSupport_of_large`, `lemma14_fullSupport`, `fullSupport_on_compl` | `FullSupport.lean` |
| Claim 15 (Density extraction) | `claim15_density_extraction` | `FullSupport.lean` |
| Claim 17 (Alice side) | `claim17_alice_side` | `FullSupport.lean` |
| Claim 18 (Bob side) | `claim18_bob_side_one`, `claim18_bob_side_succ` | `BobEntropy.lean` |
| Lemma 19 ($\mathrm{DL}^{\mathrm{dt}}(\forall\cdot\mathrm{US}) \ge \sqrt{n}$) | `lemma19_dldt_uniqueRowOne` | `ProductUpperBound.lean` |
| Yannakakis [40, Lemma 1] & Sec. 4.2 | `yannakakis_unambiguous_det`, `product_method_upper_uniqueRowOne` | `ProductUpperBound.lean` |
| Non-degenerate witnesses | `witness_productDist_nondeg`, `witness_isBlockwiseDense_nondeg`, `witness_lifting_nondeg` | `Application.lean` |

## Formalization Notes

- **Asymptotic threshold in Lemma 14 / Lemma 16:** As is standard in query-to-communication lifting papers with polynomial gadget size $m = n^4$, the full-support statement (`paper.md`, lines 179 and 226) assumes $n$ is sufficiently large (at $n = 1, m = 1$, $A = \{0\}$ is $0.9$-dense and $B = \{0\}$ has $\mathbf{D}_\infty(B) = 1 = 1^{0.3}$ yet $G(A \times B) = \{0\} \ne \{0, 1\}$; this boundary behavior is recorded in `not_fullSupport_at_one`). We prove both the paper's probabilistic derivation from Claims 17 and 18 (`lemma14_fullSupport_of_large`, for $n \ge 2^{150}$) and a sharp threshold version for all $n \ge 8$ (`lemma14_fullSupport` and `fullSupport_on_compl`). Theorems 2 and 6 hold for all $n \ge 2$ without any asymptotic cutoff.
- **Integrality of $m^{0.36}$ in Claims 17 and 18:** In Claims 17 and 18, the subset size $|\mathbf{U}_i| = m^{0.36}$ is formalized via a natural number $u \le m$ satisfying $m^{0.36} \le u$ (Claim 17) and $1 \le u \le m^{0.36} + 1$ (Claim 18), both satisfied simultaneously by $u = \lceil m^{0.36} \rceil$ in the proof of `lemma14_fullSupport_of_large`.
