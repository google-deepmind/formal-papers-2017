# Linear Canonical Transform On Boehmian Space (`arXiv:1710.04864v1`)

Lean 4 formalization of S. K. Panchal and Pravinkumar V. Dole, *"Linear Canonical Transform On
Boehmian Space"* (`arXiv:1710.04864v1`), proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s, zero new megatheorems, and zero open-conjecture
axioms.

**Refutation Disclosure**: Two key theorems claimed in `main.tex`
do not hold as stated on the paper's Boehmian spaces (`Theorem 3.2` surjectivity
at `main.tex:163–165` and `Theorem 3.5` $\delta$-continuity at `main.tex:178–181`). Both are formally
disproved under standard Lean axioms in `Papers/arxiv_1710_04864/ErrataRefutations.lean` (see
[Refuted Key Results](#refuted-key-results) and [Formalization Notes](#formalization-notes)). All remaining compiled
definitions, lemmas, and theorems in `main.tex`—including sharp repairs and positive
counterparts to the continuity theorem—are proved in full.

## Source & Attribution

- **Title**: *Linear Canonical Transform On Boehmian Space*
- **Author(s)**: S. K. Panchal, Pravinkumar V. Dole
- **Copyright**: Copyright © 2017 S. K. Panchal, Pravinkumar V. Dole (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1710.04864 (`arXiv:1710.04864v1`); arXiv math.CA (2017)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

Under all standing assumptions (`Papers.arxiv_1710_04864.standing_hypotheses_nonvacuous` proves
joint satisfiability on $A = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix} \in \mathrm{SL}(2, \mathbb{R})$):

1. `Papers.arxiv_1710_04864.lctBoehmian_not_surjective` — refutes surjectivity in `Theorem 3.2`
   (`main.tex:163–165`, `arXiv:1710.04864v1`): for every
   $A \in \mathrm{SL}(2, \mathbb{R})$ with $b \neq 0$, the Boehmian LCT
   `lctBoehmian A hb : BoehmianL12 A hb →+ BoehmianRange A hb` is not surjective
   ($\mathrm{embed}(\mathcal{L}_A(h))$ for $h(t) = e^{-i\frac{a}{2b}t^2}(1+t)^{-1}\mathbf{1}_{[0,\infty)}(t) \in L^2(\mathbb{R})$
   has no preimage because $\delta_0 *^A h \notin L^1(\mathbb{R})$). Injectivity is proved in
   `lctBoehmian_injective` and `lctBoehmianCont_injective`.
2. `Papers.arxiv_1710_04864.lctBoehmianCont_not_continuous_of_isDeltaConvergent` — refutes
   `Theorem 3.5` (`main.tex:178–181`, `arXiv:1710.04864v1`):
   there exists a sequence $F_n \to 0$ under $L^2$-$\delta$-convergence in $\mathcal{B}_{\mathcal{L}^{1,2}}$
   whose continuous LCTs `lctBoehmianCont A hb (F n)` diverge at $u = 0$ and fail to converge
   uniformly on $[-1, 1]$. Sound positive counterparts (`lctBoehmian_isDeltaConvergent`,
   `lctBoehmian_isCapDeltaConvergent`, and `tendstoUniformlyOn_lctBoehmianCont_of_l1DeltaConvergent`)
   are proved in `Papers/arxiv_1710_04864/Theorems.lean`.

Downstream results not formalized (depend on refuted `Theorem 3.2` / `Theorem 3.5`): None (no
compiled downstream statements in `main.tex` depend on surjectivity
or $L^2$-$\delta$-continuity).

See [Formalization Notes](#formalization-notes) for detailed counterexamples and repairs (`main.tex:66, 91–103,
118–125, 127–140, 170, 172, 176`).

## Scope

- Every declaration in `Papers/arxiv_1710_04864/` resides inside `namespace Papers.arxiv_1710_04864`.
- All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); zero
  megatheorems and zero open-conjecture axioms (`RH`/`GRH`) are used.
- General paper-independent carriers are reused from `Mathlib`, `TauCeti`,
  `PaperLib.Analysis.LinearCanonicalTransform.OneDim`, and the newly added abstract Boehmian-space
  library `PaperLib.Analysis.HarmonicAnalysis.BoehmianSpace`.

## Module Map

- `PaperLib/Analysis/HarmonicAnalysis/BoehmianSpace.lean`: abstract Mikusiński Boehmian space
  `HarmonicAnalysis.Boehmian G Δ`, semigroup-action/delta-family typeclasses, canonical embedding,
  $\delta$/$\Delta$-convergence, and functorial lifting `Boehmian.map`.
- `Papers/arxiv_1710_04864.lean`: root umbrella importing all paper modules below.
- `Papers/arxiv_1710_04864/LCT.lean`: $\mathrm{SL}(2, \mathbb{R})$ accessors, pointwise LCT
  `lctFun`, regular distributions, chirped convolution $*^A$, New Convolution Theorem (Theorem 1.1),
  and $L^1 *^A L^2 \subseteq L^2$ (Lemma 2.1).
- `Papers/arxiv_1710_04864/L12Space.lean`: $\mathcal{L}^{1,2}(\mathbb{R})$ (`L12`), commutative
  semigroup and non-unital ring structures (Lemma 2.2), $L^2$ action, and Plancherel-type
  theorem bridged to `MeasureTheory.lct1DLIE` (Theorem 2.1 / Definition 2.1).
- `Papers/arxiv_1710_04864/DeltaSequences.lean`: repaired delta-sequence family `deltaSeqSet`
  ($\bigtriangledown$), closure under $*^A$ (Lemma 2.3), smooth and repaired Example delta sequences,
  repaired Lemma 3.4, and approximate-identity theorem (Lemma 2.4).
- `Papers/arxiv_1710_04864/BoehmianLCT.lean`: `BoehmianL12`, $C_0(\mathbb{R}) \cap L^2(\mathbb{R})$
  with chirped product $\odot_A$, repaired Lemmas 3.2–3.6, `BoehmianRange`, `lctBoehmian`
  (Definition 3.3), and `lctBoehmianCont` (Lemma 3.7 & Definition 3.4).
- `Papers/arxiv_1710_04864/CovariantDeriv.lean`: chirp-covariant derivative `covDeriv`
  ($\mathcal{D}_A$), Boehmian covariant derivative `boehmianCovDeriv`, repaired Lemma 3.1,
  repaired Theorem 3.3(d), and exact ordinary-derivative identities on Schwartz functions.
- `Papers/arxiv_1710_04864/Theorems.lean`: FRFT/FT specializations, consistency (Theorem 3.1),
  injectivity (Theorem 3.2), linearity (Theorem 3.3(a)), repaired modulation and shift
  (Theorem 3.3(b)–(c)), repaired convolution theorem (Theorem 3.4), Boehmian range continuity, and
  $L^1$-$\delta$-continuity.
- `Papers/arxiv_1710_04864/ErrataBasic.lean`, `ErrataDeltaOps.lean`, `ErrataDerivAndMod.lean`,
  `ErrataRefutations.lean`: joint non-vacuity witness, counterexamples, and formal refutations.

## Formalization Notes

This section documents source statement discrepancies, two formal refutations, and the
corresponding Lean 4 counterexamples and sharp repairs for S. K. Panchal and Pravinkumar V. Dole,
*"Linear Canonical Transform On Boehmian Space"* (`arXiv:1710.04864v1`,
`main.tex`). All counterexamples, refutations, and repaired theorems
are formalized with zero `sorry`s strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

### Standing-Hypothesis Non-Vacuity

- **Witness**: `Papers.arxiv_1710_04864.standing_hypotheses_nonvacuous`
  (`Papers/arxiv_1710_04864/ErrataBasic.lean`) exhibits
  $A = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix} \in \mathrm{SL}(2, \mathbb{R})$ with
  $a, b, d \neq 0$, shows that both `smoothDeltaSeq A` and `repairedExampleDeltaSeq A` belong to
  the repaired delta-sequence family `deltaSeqSet A`, and proves that the embedded `smoothDeltaSeq A 0`
  is nonzero in `BoehmianL12 A hb`.

### Refuted Key Results

1. **Non-surjectivity of $\mathcal{L}_A : \mathcal{B}_{\mathcal{L}^{1,2}} \to \mathcal{B}_{\bigtriangledown}$**
   (`Theorem 3.2`, `main.tex:163–165`, `arXiv:1710.04864v1`)
   - **Discrepancy**: The paper asserts that $\mathcal{L}_A : \mathcal{B}_{\mathcal{L}^{1,2}} \to \mathcal{B}_{\bigtriangledown}$ is a bijection. While injectivity holds (`Papers.arxiv_1710_04864.lctBoehmian_injective`), surjectivity fails on the paper's domain and codomain spaces. If $[F_n / \mathcal{L}_A(\delta_n)] \in \mathcal{B}_{\bigtriangledown}$ is the embedded LCT $\mathrm{embed}(\mathcal{L}_A(h))$ of $h(t) = e^{-i\frac{a}{2b}t^2}(1+t)^{-1}\mathbf{1}_{[0,\infty)}(t) \in L^2(\mathbb{R})$, equality with $\mathcal{L}_A([f_n/\delta_n])$ would force $f_0 = \delta_0 *^A h \in \mathcal{L}^{1,2}(\mathbb{R}) \subseteq L^1(\mathbb{R})$. However, the unit chirped integral of $\delta_0$ implies $\int_0^M |(\delta_0 *^A h)(t)|\,dt \ge \frac{1}{2}\ln(1+M) - C \to \infty$ as $M \to \infty$.
   - **Disproof**: `Papers.arxiv_1710_04864.lctBoehmian_not_surjective`
     (`Papers/arxiv_1710_04864/ErrataRefutations.lean`).
   - **Downstream status**: No subsequent compiled statements in `main.tex` depend on surjectivity.

2. **Failure of continuity under $\delta$-convergence to uniform convergence on compact sets**
   (`Theorem 3.5`, `main.tex:178–181`, `arXiv:1710.04864v1`)
   - **Discrepancy**: The paper claims that $\delta\text{-}\lim F_n = F$ in $\mathcal{B}_{\mathcal{L}^{1,2}}$ (defined on `main.tex:115–117` using the $L^2(\mathbb{R})$ norm $\|(F_n - F) *^A \delta_k\|_2 \to 0$) implies $\mathcal{L}_A(F_n) \to \mathcal{L}_A(F)$ uniformly on compact subsets of $\mathbb{R}$. For $f_n(t) = e^{-i\frac{a}{2b}t^2}(n+1)^{-2}\phi(t/(n+1)^3)$ with $\phi \in C_c^\infty(\mathbb{R})$ satisfying $\int \phi = 1$, the embedded Boehmians $F_n = \mathrm{embed}(f_n)$ satisfy $\|f_n\|_{L^2} \lesssim (n+1)^{-1/2} \to 0$ (hence $\delta\text{-}\lim F_n = 0$), whereas $|\mathcal{L}_A^{\mathrm{cont}}[F_n](0)| = |\sqrt{1/(2\pi i b)}|(n+1) \to \infty$. (The proof sketch on `main.tex:181` also treats complex-valued $\mathcal{L}_A(\delta_m)$ as positive real functions and conflates pointwise multiplication with $*^A$ and $L^2$ convergence with uniform convergence.)
   - **Disproof**: `Papers.arxiv_1710_04864.lctBoehmianCont_not_continuous_of_isDeltaConvergent`
     (`Papers/arxiv_1710_04864/ErrataRefutations.lean`).
   - **Sound counterparts**: In the range Boehmian space $\mathcal{B}_{\bigtriangledown}$, `lctBoehmian` preserves both $\delta$-convergence (`lctBoehmian_isDeltaConvergent`) and $\Delta$-convergence (`lctBoehmian_isCapDeltaConvergent`). Furthermore, replacing $L^2$-$\delta$-convergence by $L^1$-$\delta$-convergence (`IsL1DeltaConvergent`) yields uniform convergence of `lctBoehmianCont` on every compact subset of $\mathbb{R}$ (`tendstoUniformlyOn_lctBoehmianCont_of_l1DeltaConvergent`).
   - **Downstream status**: No subsequent compiled statements in `main.tex` depend on this claim.

### Repairable Discrepancies

1. **LCT does not map $\mathcal{L}^{1,2}(\mathbb{R})$ into $\mathcal{L}^{1,2}(\mathbb{R})$**
   (`main.tex:66`, `arXiv:1710.04864v1`)
   - **Discrepancy**: Line 66 asserts that $f \in \mathcal{L}^{1,2}(\mathbb{R})$ implies $\mathcal{L}_A(f), \mathcal{L}_{A^{-1}}(f) \in \mathcal{L}^{1,2}(\mathbb{R})$. While $\mathcal{L}_A(f) \in L^2(\mathbb{R}) \cap C_0(\mathbb{R})$, $L^1$-integrability fails in general (for instance $f(t) = e^{-i\frac{a}{2b}t^2}e^{-t}\mathbf{1}_{[0,\infty)}(t)$ has $\mathcal{L}_A[f](u) \propto (1 + iu/b)^{-1} \notin L^1(\mathbb{R})$).
   - **Counterexample**: `Papers.arxiv_1710_04864.lctFun_not_integrable_of_l12`
     (`Papers/arxiv_1710_04864/ErrataBasic.lean`).
   - **Resolution**: Range objects use the sound carrier $C_0(\mathbb{R}) \cap L^2(\mathbb{R})$ (`C0L2` and `lctC0L2` in `BoehmianLCT.lean`), which suffices for the construction of $\mathcal{B}_{\bigtriangledown}$ and `lctBoehmian`.

2. **Delta-sequence family $\bigtriangledown$: complex values and missing uniform $L^1$ bound**
   (`main.tex:91–95`, `arXiv:1710.04864v1`)
   - **Discrepancies**:
     - Line 91 asks for continuous *real* functions $\{\delta_n\}$, whereas the paper's own Example (`main.tex:96–103`) carries the complex chirp factor $e^{-i\frac{a}{2b}t^2}$.
     - Lines 91–95 omit a uniform $L^1$ bound $\exists M,\, \forall n,\, \int_{\mathbb{R}} |\delta_n(t)|\,dt \le M$. Without this condition, a compactly supported continuous sequence satisfying (i) unit chirped integral and (ii) vanishing $L^1$ tails $\int_{|t|>\epsilon}|\delta_n(t)|\,dt \to 0$ can fail both Lemma 3.4 (uniform convergence of $\chi_A \mathcal{L}_A(\delta_n)$ to $1$) and Lemma 2.4 ($f *^A \delta_n \to f$ in $L^2(\mathbb{R})$).
   - **Counterexamples**: `Papers.arxiv_1710_04864.literal_example_not_real_valued`
     (`ErrataBasic.lean`); `Papers.arxiv_1710_04864.deltaSeq_without_l1_bound_fails_lemma37_and_lemma24`
     (`ErrataDeltaOps.lean`, where `lemma37` in the Lean identifier reflects the source TeX label of Lemma 3.4).
   - **Repair**: `IsDeltaSeq` and `deltaSeqSet` (`DeltaSequences.lean`) work with complex-valued $C_c(\mathbb{R}, \mathbb{C})$ functions in $\mathcal{L}^{1,2}(\mathbb{R})$ and include `l1_bounded : ∃ M : ℝ, ∀ n : ℕ, ∫ t : ℝ, ‖δ n t‖ ≤ M`, restoring `IsDeltaSeq.lctConv` (Lemma 2.3), `tendsto_lctConv_deltaSeq` (Lemma 2.4), `tendstoUniformlyOn_lctChi_mul_lctFun_deltaSeq` (repaired Lemma 3.4), `tendsto_chirpMulLpTwo_deltaRange` (repaired Lemma 3.5), and `tendstoUniformlyOn_lctBoehmianCont` (Lemma 3.7).

3. **Example delta sequence formula**
   (`Example 2.1`, `main.tex:96–103`, `arXiv:1710.04864v1`)
   - **Discrepancy**: The first branch literally omits the $n^2$ factor ($e^{-i\frac{a}{2b}t^2}t$ instead of $e^{-i\frac{a}{2b}t^2}n^2 t$ on $[0, 1/n]$) and starts at $n \in \mathbb{N}$ without avoiding $n = 0$. Consequently, the literal formula is discontinuous at $t = 1/n$ for every $n \ge 2$ and fails $\int e^{i\frac{a}{2b}t^2}\delta_n(t)\,dt = 1$ for every $n \neq 1$.
   - **Counterexamples**: `literalExampleFun_discontinuous`, `literalExampleFun_chirped_integral_eq`,
     `literalExampleFun_chirped_integral_zero`, `literalExampleFun_chirped_integral_ne_one`
     (`ErrataBasic.lean`).
   - **Repair**: `repairedExampleDeltaSeq` (`DeltaSequences.lean`) replaces $n$ by $n+1$ and uses slope $(n+1)^2$ on both $[0, 1/(n+1)]$ and $[1/(n+1), 2/(n+1)]$, verified in `repairedExampleDeltaSeq_mem_deltaSeqSet`.

4. **Boehmian derivatives and $\Delta$-convergence preservation**
   (`main.tex:118–125`, `Lemma 3.1`, `main.tex:124–125`, `arXiv:1710.04864v1`)
   - **Discrepancy**: For $a \neq 0, b \neq 0$, ordinary differentiation does not commute with the chirped convolution $*^A$: $\delta_n' *^A \delta_m \neq \delta_n *^A \delta_m'$ in general, so $[\delta_n^{(k)} / \delta_n]$ does not define a Boehmian pair. Even with the chirp-covariant derivative $\mathcal{D}_A f(t) = f'(t) + i\frac{a}{b}t f(t)$, preserving $\Delta$-convergence requires re-indexing the auxiliary delta sequence alongside the converging sequence.
   - **Counterexample**: `Papers.arxiv_1710_04864.ordinary_deriv_not_boehmianPair`
     (`ErrataDerivAndMod.lean`).
   - **Repair**: `covDeriv`, `boehmianCovDeriv`, `boehmianCovDeriv_isCapDeltaConvergent`, and
     `boehmianCovDeriv_isDeltaConvergent` (`CovariantDeriv.lean`). When $a = 0$, $\mathcal{D}_A$ coincides with ordinary `deriv` (`covDeriv_of_paramA_eq_zero`).

5. **Missing chirp weight $\chi_A(u) = \sqrt{2\pi i b}\,e^{-i\frac{d}{2b}u^2}$ in range operations, Lemmas 3.4–3.6, and Theorem 3.4**
   (`main.tex:127–140, 175–177`, `arXiv:1710.04864v1`)
   - **Discrepancy**: Theorem 1.1 (`main.tex:75`) establishes $\mathcal{L}_A(f *^A g)(u) = \chi_A(u)\,\mathcal{L}_A(f)(u)\,\mathcal{L}_A(g)(u)$ with $\chi_A(u) = \sqrt{2\pi i b}\,e^{-i\frac{d}{2b}u^2}$, and for any delta sequence $\mathcal{L}_A(\delta_n)(0) = \sqrt{1/(2\pi i b)} \neq 1$. Dropping $\chi_A$ invalidates the literal statements of Lemma 3.4 (`main.tex:132–134`: $\mathcal{L}_A(\delta_n) \to 1$), Lemma 3.5 (`main.tex:135–136`: $f_n \cdot \mathcal{L}_A(\varphi_n) \to f$), Lemma 3.6 (`main.tex:137–140`: closure of $\bigtriangledown_0$ under pointwise product, though line 140 itself exhibits the missing $\chi_A^{-1}$ factor), and Theorem 3.4 (`main.tex:176`: $\mathcal{L}_A(F *^A G) = \mathcal{L}_A(F)\mathcal{L}_A(G)$).
   - **Counterexamples**: `lctNormConst_ne_one`, `lctFun_deltaSeq_zero` (`ErrataBasic.lean`);
     `literal_lemma37_fails` (for Lemma 3.4), `literal_lemma36_fails` (for Lemma 3.6), `literal_lemma35_fails` (for Lemma 3.5), `literal_thm4_fails` (for Theorem 3.4)
     (`ErrataDeltaOps.lean`).
   - **Repair**: Range multiplication $(\varphi \odot_A \psi)(u) = \chi_A(u)\,\varphi(u)\,\psi(u)$ (`chirpMulC0L2`, `chirpMulLpTwo`), `tendstoUniformlyOn_lctChi_mul_lctFun_deltaSeq`, `tendsto_chirpMulLpTwo_deltaRange`, `deltaRangeSeqSet_mul_mem` (`BoehmianLCT.lean`), and `lctBoehmianCont_mul` (`Theorems.lean`).

6. **Sign error in modulation formula (`Theorem 3.3(b)`)**
   (`main.tex:170`, `arXiv:1710.04864v1`)
   - **Discrepancy**: Line 170 writes $e^{\frac{-idk(2u-bk)}{2}}\mathcal{L}_A[F](u-bk)$ instead of $e^{\frac{+idk(2u-bk)}{2}}\mathcal{L}_A[F](u-bk)$. Additionally, defining modulation on Boehmians requires multiplying the denominator delta sequence by $e^{ikt}$ with tail re-indexing and scalar normalization so its chirped integral stays $1$.
   - **Counterexamples**: `literal_thm3b_fails`, `literal_thm3b_boehmian_fails` (`ErrataDerivAndMod.lean`).
   - **Repair**: `lctFun_expMulFun`, `lctMod`, `lctBoehmian_mod`, `lctBoehmianCont_mod` (`Theorems.lean`).

7. **Second-derivative LCT identity (`Theorem 3.3(d)`)**
   (`main.tex:172`, `arXiv:1710.04864v1`)
   - **Discrepancy**: Line 172 asserts $\mathcal{L}_A[F^{(2)}](u) = [(iu/b)^2 + ia/b]\mathcal{L}_A[F(t)](u)$. For $a \neq 0, b \neq 0$, ordinary second derivatives of smooth functions satisfy a different formula containing extra $t\varphi(t)$ and $t^2\varphi(t)$ terms (`lctFun_iteratedDeriv_two_schwartz`), so the literal constant $+ia/b$ shift fails even on Gaussian chirp test functions.
   - **Counterexample**: `Papers.arxiv_1710_04864.literal_thm3d_fails` (`ErrataDerivAndMod.lean`).
   - **Repair**: Using the chirp-covariant derivative $\mathcal{D}_A$, the Boehmian operational identity holds cleanly without the $+ia/b$ term: $\mathcal{L}_A^{\mathrm{cont}}[\mathcal{D}_A^2 F](u) = (iu/b)^2 \mathcal{L}_A^{\mathrm{cont}}[F](u)$ (`lctBoehmianCont_covDeriv`, `lctBoehmianCont_covDeriv_two` in `CovariantDeriv.lean`), paired with exact Schwartz ordinary-derivative identities (`lctFun_deriv_schwartz`, `lctFun_iteratedDeriv_two_schwartz`).

### Minor Notation and Typographical Notes

- **Complex vs. real domain (`main.tex:55`)**: Eq. (1.1) introduces $f$ as real-valued before immediately using complex-valued $\mathcal{L}^1(\mathbb{R}), \mathcal{L}^2(\mathbb{R})$ on line 63; the formalization uses complex-valued functions throughout.
- **Laplace-transform parameters (`main.tex:61`)**: The remark $a=0, b=i, c=i, d=0$ uses complex parameters, whereas line 61 specifies $a, b, c, d \in \mathbb{R}$ with $ad - bc = 1$. Formalized on $\mathrm{SL}(2, \mathbb{R})$ (`frftSL`, `fourierSL`).
- **Norm finiteness notation (`main.tex:63`)**: $\|f\|_1 \le M_1$ and $\|g\|_2 \le M_2$ "for some $M_1, M_2 > 0$" are formalized as membership in $L^1(\mathbb{R})$ (`Integrable`) and $L^2(\mathbb{R})$ (`MemLp _ 2 volume`).
- **Range Boehmian space notation (`main.tex:127`)**: Describes $\bigtriangledown_0$ as "the space of complex valued functions" and writes numerators $\mathcal{L}_A(f_n)$ with $\{f_n\} \in \mathcal{L}^{1,2}(\mathbb{R})$; as defined by the ambient quadruple $(\mathcal{L}^2(\mathbb{R}), C_0(\mathbb{R}) \cap \mathcal{L}^2(\mathbb{R}), \odot_A, \bigtriangledown_0)$, numerators of general elements in $\mathcal{B}_{\bigtriangledown}$ lie in $L^2(\mathbb{R})$.
- **Lemma 3.2 typos (`main.tex:128`)**: Part (ii) prints $f\cdot\varphi + f\cdot\varphi$ (intended $f\cdot\varphi + g\cdot\varphi$) and part (iii) prints $\alpha(f\cdot\varphi)$ (intended $\lambda(f\cdot\varphi)$); formalized cleanly in `c0MulLpTwo_add_left`, `c0MulLpTwo_smul_left`, and `chirpMulLpTwo_*`.
- **Shift compatibility (`main.tex:171`, `Theorem 3.3(c)`)**: The target identity holds as printed, while defining the shift operator on $\mathcal{B}_{\mathcal{L}^{1,2}}$ requires shifting the numerator by $\tau$ alongside modulating, tail-shifting, and normalizing the denominator delta sequence (`lctShift`, `lctBoehmian_shift`, `lctBoehmianCont_shift`).
