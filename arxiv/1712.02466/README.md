# Formalization of `arXiv:1712.02466v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Jingke Xu and Zhifang Zhang, *On Sub-Packetization and Access Number of
Capacity-Achieving PIR Schemes for MDS Coded Non-Colluding Servers* (`arXiv:1712.02466v3`,
`SCIS_coded_Scheme.tex`, DOI `10.1007/s11432-018-9538-4`).

## Source & Attribution

- **Title**: *On Sub-Packetization and Access Number of Capacity-Achieving PIR Schemes for MDS Coded Non-Colluding Servers*
- **Author(s)**: Jingke Xu, Zhifang Zhang
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1712.02466 (`arXiv:1712.02466v3`); DOI: https://doi.org/10.1007/s11432-018-9538-4; SCIENCE CHINA Information Sciences (2018) 61: 100306
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every definition, construction, lemma, proposition, theorem, corollary, and explicit example
  (including the inline TikZ query tables in Figures 1–4, parameter Tables 1–3, and Algorithm 1)
  in the compiled paper `SCIS_coded_Scheme.tex` (`arXiv:1712.02466v3`) is formalized in Lean 4
  inside `namespace Papers.arxiv_1712_02466`.
- All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with
  zero `sorry`s and zero external axioms (`Lemma 6`, which in the paper cites `[Zhang&Xu17]`, is
  proved directly from scratch in `LinearSubQueryRank.lean`).
- Two minor missing edge-case hypotheses in auxiliary statements (`Lemma 5`, Eq. (21), at
  $\Lambda = \emptyset$, and `Proposition 2`, Eq. (26), at $M = 1$) are repaired with sharp
  hypotheses (`hΛne : Λ.Nonempty` and `hM : 2 ≤ M`) and accompanied by compiling counterexamples in
  `ErrataCounterexamples.lean`; see `## Formalization Notes` below.
- Downstream lower bounds (`Theorem 2` and `Theorem 3`) are proved for $M \ge 2$ and $1 \le K < N$
  without requiring the seed-invariance assumption `IsSubQueryRankInvariant`, via expected
  sub-query matrix ranks over the user seed distribution.

## Formalization Notes

The following two auxiliary statements in `SCIS_coded_Scheme.tex` (`arXiv:1712.02466v3`) omit
boundary hypotheses that are implicitly used in their proofs, and admit sharp repairs under which
all downstream results (`Theorem 2`, `Theorem 3`, and `Corollary 1`) hold:

1. **Missing nonemptiness hypothesis in `Lemma 5` (Eq. (21), `SCIS_coded_Scheme.tex:263-268`,
   `arXiv:1712.02466v3`)**
   - *Source statement*: For any capacity-achieving coded PIR scheme, any $\theta \in [M]$, any
     $\Lambda \subseteq [M]$, and any $\Gamma \subseteq [N]$ with $|\Gamma| = K$, if
     $\theta \notin \Lambda$, then
     $$H(\mathcal{A}_\theta^\Gamma \mid \mathcal{W}_\Lambda, \mathcal{Q}) = \frac{K}{N} H(\mathcal{A}_\theta^{[N]} \mid \mathcal{W}_\Lambda, \mathcal{Q}).$$
   - *Discrepancy*: The proof (`SCIS_coded_Scheme.tex:279`) begins "Arbitrarily choose
     $\theta' \in \Lambda$", implicitly assuming $\Lambda \neq \emptyset$. When $\Lambda = \emptyset$,
     the identity fails.
   - *Formalized counterexample*: `Papers.arxiv_1712_02466.lemma5_empty_counterexample` in
     [ErrataCounterexamples.lean](Papers/arxiv_1712_02466/ErrataCounterexamples.lean), verified under standard Lean axioms on
     `example1PIRScheme` ($M = 2, N = 3, K = 2, L = 6$ over $\mathbb{F}_2$, with $\theta = 0$,
     $\Lambda = \emptyset$, and $\Gamma = \{0, 1\}$), where
     $H_q(\mathcal{A}_0^{\{0,1\}} \mid \mathcal{W}_\emptyset, \mathcal{Q}) = 7 \ne \frac{2}{3} H_q(\mathcal{A}_0^{[3]} \mid \mathcal{W}_\emptyset, \mathcal{Q}) \le \frac{20}{3}$.
   - *Sharp repair*: `Papers.arxiv_1712_02466.capacityAchieving_condEntropyBaseQ_A_subset` in
     [SubsetEntropySymmetry.lean](Papers/arxiv_1712_02466/SubsetEntropySymmetry.lean) adds `hΛne : Λ.Nonempty`, which is
     satisfied at every downstream invocation (in particular for $\Lambda = \bar{\theta}$ whenever
     $M \ge 2$).

2. **Missing $M \ge 2$ hypothesis in `Proposition 2`, Eq. (26) (`SCIS_coded_Scheme.tex:321-334`,
   `arXiv:1712.02466v3`)**
   - *Source statement*: For a linear capacity-achieving coded PIR scheme (with standing
     hypotheses $M \ge 1$ and $1 \le K \le N$), any $\theta \in [M]$, and any $\Gamma \subseteq [N]$
     with $|\Gamma| = K$,
     $$\mathrm{rank}(\tilde{Q}_{\theta, \{\theta\}}^\Gamma) = \frac{K L}{N}.$$
   - *Discrepancy*: The proof (`SCIS_coded_Scheme.tex:335`) invokes `Lemma 5` with
     $\Lambda = \bar{\theta} = [M] \setminus \{\theta\}$. When $M = 1$, $\bar{\theta} = \emptyset$,
     and the equality fails even under `IsSubQueryRankInvariant` (note also that
     `K * L / N = 1 / 2` need not be an integer when $M = 1$).
   - *Formalized counterexample*: `Papers.arxiv_1712_02466.proposition2_M1_counterexample` in
     [ErrataCounterexamples.lean](Papers/arxiv_1712_02466/ErrataCounterexamples.lean), verified under standard Lean axioms via
     a single-record $[2, 1]$ repetition coded PIR scheme over $\mathbb{F}_2$ ($M = 1, N = 2,
     K = 1, L = 1$, $\Gamma = \{0\}$) that is capacity-achieving and satisfies
     `IsSubQueryRankInvariant`, where
     $\mathrm{rank}(\tilde{Q}_{0, \{0\}}^{\{0\}}(s)) = 1 \ne \frac{1 \cdot 1}{2}$.
   - *Sharp repair*: `Papers.arxiv_1712_02466.subQueryMatrix_rank_theta_subset` (and its
     expected-rank form `subQueryMatrix_rank_theta_subset_expected`) in
     [LinearSubQueryRank.lean](Papers/arxiv_1712_02466/LinearSubQueryRank.lean) adds `hM : 2 ≤ M`. Downstream `Theorem 2`,
     `Theorem 3`, and `Corollary 1` in [SubpacketizationTheorem.lean](Papers/arxiv_1712_02466/SubpacketizationTheorem.lean)
     already explicitly assume $M \ge 2$ in the source paper and hold completely.

## Module Map

- [Defs.lean](Papers/arxiv_1712_02466/Defs.lean): base-$q$ Shannon entropy calculus over `InformationTheory`,
  `IsMDSGeneratorMatrix` backed by `TauCeti.IsMDS`, `CodedPIRScheme`, `codedPIRCapacity`,
  `vecRow`, `nonzeroRows`, `subQueryMatrix`, `LinearCodedPIRScheme`,
  `LinearCodedPIRScheme.IsSubQueryRankInvariant`, and `LinearCodedPIRScheme.accessNumber`
  (`Section 2.1`, `Definition 1`, `Definition 2`, Eqs. (1)–(8)).
- [CapacityConverse.lean](Papers/arxiv_1712_02466/CapacityConverse.lean): MDS storage entropy identities, privacy and
  determinism lemmas (`Lemmas 1–3`, Eqs. (9)–(13)), and the capacity converse of `Theorem 1`
  (Eqs. (14)–(17); `pirRate_le_codedPIRCapacity`, `downloadSize_ge_subpacketization_div_capacity`,
  `capacityAchieving_iff_downloadSize_eq`).
- [CapacityIdentities.lean](Papers/arxiv_1712_02466/CapacityIdentities.lean): conditional fiber entropy lemma and exact
  joint answer entropies for capacity-achieving schemes (`Lemma 4`, Eqs. (18)–(20)).
- [SubsetEntropySymmetry.lean](Papers/arxiv_1712_02466/SubsetEntropySymmetry.lean): subset conditional entropy formula and
  the sharp repaired `Lemma 5` (`capacityAchieving_condEntropyBaseQ_A_subset`, Eq. (21)).
- [LinearSubQueryRank.lean](Papers/arxiv_1712_02466/LinearSubQueryRank.lean): row-major Kronecker vectorization
  (`Proposition 1`, Eq. (23)), linear rank-entropy correspondence (`Lemma 6`, Eq. (24)), and
  sub-query matrix rank identities (`Proposition 2`, Eqs. (25)–(27)).
- [GeneralSchemeParams.lean](Papers/arxiv_1712_02466/GeneralSchemeParams.lean): reduced parameters $(n, k)$, multiplicity
  parameters $\alpha_j, \beta_j, \gamma_j^{(i)}$, recurrences (Eqs. (30)–(31), (33)–(37)), and
  combinatorial sum identities (Eqs. (38)–(40)) (`Sections 5.2–5.4`, Tables 1–3).
- [GeneralScheme.lean](Papers/arxiv_1712_02466/GeneralScheme.lean): bipartite server-item sets
  (`dist2ServerSet`, `dist2ItemSet`, `dist1ItemSet`, rules `(b1)`–`(b4)`, Figure 4), offset
  bijections (Eq. (32)), and `Algorithm 1` query matrices `generalQueryMat`.
- [SchemeProperties.lean](Papers/arxiv_1712_02466/SchemeProperties.lean): construction of `generalLinearCodedPIRScheme`,
  proofs of correctness, privacy, `IsSubQueryRankInvariant`, $L = K n^{M-1}$, $\omega = M K n^{M-1}$,
  capacity achievement, full achievability (`codedPIR_exists_capacityAchieving`), and the
  supremum capacity characterization (`sSup_pirRate_eq_codedPIRCapacity`, `Theorem 1`).
- [SubpacketizationTheorem.lean](Papers/arxiv_1712_02466/SubpacketizationTheorem.lean): homogeneous GCD lemma (`Lemma 7`),
  sub-packetization lower bound (`Theorem 2`, `subpacketization_ge`), access number lower bound
  (`Theorem 3`, `accessNumber_ge`), and joint optimality (`Corollary 1`,
  `optimal_subpacketization_and_accessNumber`).
- [ExamplesCommon.lean](Papers/arxiv_1712_02466/ExamplesCommon.lean), [Examples.lean](Papers/arxiv_1712_02466/Examples.lean): explicit `[3, 2]`
  and `[5, 2]` MDS codes and full verification of `Example 1` (Figure 1), `Example 2` (Figure 2),
  and `Example 3` (Figure 3) from `Section 5.1`.
- [ErrataCounterexamples.lean](Papers/arxiv_1712_02466/ErrataCounterexamples.lean): compiling counterexamples
  `lemma5_empty_counterexample` and `proposition2_M1_counterexample` documented under
  `## Formalization Notes` above.
