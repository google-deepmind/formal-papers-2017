# Chaotic Dynamic S-Boxes Based Substitution Approach for Digital Images (`arXiv:1709.07620v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical foundations, cryptographic constructions,
encryption–decryption correctness theorems, and security-metric properties of:

- **Title:** *Chaotic Dynamic S-Boxes Based Substitution Approach for Digital Images*
- **Authors:** Musheer Ahmad and Akshay Chopra
- **Source:** `arXiv:1709.07620v1` (`https://arxiv.org/abs/1709.07620`)

## Source & Attribution

- **Title**: *Chaotic Dynamic S-Boxes Based Substitution Approach for Digital Images*
- **Author(s)**: Musheer Ahmad, Akshay Chopra
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1709.07620 (`arXiv:1709.07620v1`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, algebraic identities, combinatorial
constructions, encryption–decryption algorithms, and security-metric properties in Sections 3–5 of
`paper.md` (`arXiv:1709.07620v1`), proved unconditionally under standard Lean axioms inside
`namespace Papers.arxiv_1709_07620`. Empirical MATLAB image experiments and numerical benchmark
plots/tables (Figures 3–8 and measured image entries in Tables 1–3) are simulation data and are not
re-executed in Lean, while the mathematical formulas and theoretical bounds underlying Section 5
(key space, Pearson auto-correlation, Shannon image entropy, and NPCR) are proved in full.

## Modules & Reused Upstream Infrastructure

The formalization is organized into six standalone modules under [`Papers/arxiv_1709_07620/`](Papers/arxiv_1709_07620/):

- [`ChaoticMaps.lean`](Papers/arxiv_1709_07620/ChaoticMaps.lean)
  — Sections 3.1–3.2: 1D logistic map (Eqn. 1, reusing `Dynamics.logisticMap` from
  `PaperLib.Dynamics.IntervalMap.TentLogistic`) invariance, global convergence for `λ ∈ [0, 3]`,
  period-2 orbit and stability multiplier; 1D piece-wise linear chaotic map (PWLCM, Eqn. 2)
  invariance, 2-to-1 surjectivity, local expansion, and exact Lebesgue measure preservation
  (`MeasureTheory.MeasurePreserving`).
- [`GaloisField256.lean`](Papers/arxiv_1709_07620/GaloisField256.lean)
  — Section 3.3 foundations: quotient fields `GF(2⁸)` built via `AdjoinRoot` over `ZMod 2` (and
  bridged to `GaloisField 2 8` and `Cslib.BitString.equivBitVec`) for both
  `X⁸ + X⁴ + X³ + X + 1` (`0x11b`) and `X⁸ + X⁴ + X³ + X² + 1` (`0x11d`), power map
  `P(x) = x²⁵⁴`, and invertible AES affine matrix `A(x)`.
- [`GaloisAPA.lean`](Papers/arxiv_1709_07620/GaloisAPA.lean)
  — Section 3.3 S-boxes: linearized polynomial representations of `A` and `A⁻¹`, exact 9-term
  Rijndael AES S-box algebraic expression, exact 253-term Cui–Cao APA S-box algebraic expression,
  uniqueness, and Section 3.3 printed-table and modulus witnesses.
- [`LatinFisherYates.lean`](Papers/arxiv_1709_07620/LatinFisherYates.lean)
  — Sections 3.4, 3.5, and 4.1: `LatinSquare` instantiated via `_root_.LatinSquare (Fin n)`
  (`PaperLib.Combinatorics.LatinSquare.Basic`), cyclic/keyed constructions (`add` and
  `isotopicMap`) including the 256-bit external-keyed `keyedLatinSquare256`, verification of
  Figure 1 (`5 × 5`), modern Fisher–Yates shuffle bijectivity and exact `PMF` uniformity over
  `Equiv.Perm (Fin n)`, and bijectivity of every Section 4.1 dynamic S-box and 1000-element S-box
  bank.
- [`ImageCipher.lean`](Papers/arxiv_1709_07620/ImageCipher.lean)
  — Section 4.2: 2D geometric transformations (`geomEncrypt` / `geomDecrypt`), Step A.7 chaotic
  digit extraction, Steps A.8–A.11 CBC chaotic pixel substitution loop, explicit Step A.2/A.4/A.6
  256-bit external key state (`ExternalKeyState`), round-key schedule (`defaultStepA4Update`), and
  `ExternalCipherConfig`, full `β`-round square (`N × N`) and rectangular (`M × N`)
  encryption–decryption invertibility, single-pixel sensitivity, instantiation as
  `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`, and non-degenerate witnesses at the exact
  Section 5 simulation parameters (`x(0) = 0.23456`, `λ = 3.99`,
  `K = 0x12A34F56E78D90C31B72AF4835DC0981237654CD185A3FEB01CAE7259018FD14`, `β = 4`, `256 × 256`).
- [`SecurityMetrics.lean`](Papers/arxiv_1709_07620/SecurityMetrics.lean)
  — Section 5: key space bounds `2⁴⁶⁵ < keySpaceSize < 2⁴⁶⁶` (§5.1), Pearson auto-correlation
  via `ProbabilityTheory.pearsonCorr` (`PaperLib.Statistics.Dependence.Correlation`) with explicit
  Eqn. (3) bridge (`pearsonCorr_eq_eqn3`) and zero-variance characterization (§5.2), image Shannon
  entropy built directly on `Cslib.Probability.PMF.entropy` with ideal uniform entropy `8` and
  uniqueness of the maximizer (Eqn. 4, §5.3), and NPCR metric properties and single-round encryption
  sensitivity (Eqn. 5, §5.4).

## Source-to-Lean Correspondence

| Paper section (`paper.md`) | Main Lean declarations (`Papers.arxiv_1709_07620`) |
| :--- | :--- |
| §3.1 Logistic map (Eqn. 1) | `logisticStep`, `logisticIter_mem_Ioo`, `logisticIter_tendsto_zero`, `logisticIter_tendsto_fixedPoint`, `logisticStep_periodTwoLow`, `hasDerivAt_logisticStep_comp_periodTwoLow` |
| §3.2 PWLCM (Eqn. 2) | `pwlcmStep`, `pwlcmIter_mem_Icc`, `pwlcmStep_two_preimages`, `hasDerivAt_pwlcmStep_left`, `hasDerivAt_pwlcmStep_right`, `pwlcmStep_measurePreserving` |
| §3.3 `GF(2⁸)`, `P`, `A`, AES & APA S-boxes | `GF256AES`, `GF256CuiCao`, `powerMap_eq_pow_254`, `aesAffineMatrix_det`, `aesSBox_eq_algebraicPoly`, `aesAlgebraicPoly_support_card`, `apaSBoxCuiCao_bijective`, `apaSBoxCuiCao_eq_poly`, `cuiCaoAPAPoly_support_card`, `cuiCaoAPAPoly_unique` |
| §3.4 Latin square & Fig. 1 | `LatinSquare`, `cyclicLatinSquare`, `keyedLatinSquare`, `keyedLatinSquare256`, `keyedLatinSquare256_nontrivial`, `figure1LatinSquare` |
| §3.5 Fisher–Yates shuffle | `fisherYatesShuffle`, `fisherYatesPerm_bijective`, `fisherYatesPerm_uniform` |
| §4.1 Dynamic S-box generation (Steps S.1–S.9) | `dynamicSBox`, `dynamicSBoxBank`, `dynamicSBox_bijective`, `dynamicSBoxBank_bijective` |
| §4.2 Image encryption & decryption (Steps A.1–A.13) | `geomDecrypt_geomEncrypt`, `decryptPixelList_encryptPixelList`, `encryptPixelList_ne_at_first_diff`, `ExternalKeyState`, `defaultStepA4Update`, `ExternalCipherConfig`, `decryptImage_encryptImage`, `encryptImage_decryptImage`, `decryptImageRect_encryptImageRect`, `imageEncScheme`, `section5ExternalKey`, `section5Config`, `section5Key_nondegenerate`, `section5Config_nondegenerate` |
| §5.1 Key space | `keySpaceSize`, `keySpaceSize_bounds` |
| §5.2 Auto-correlation (Eqn. 3) | `pearsonCorr`, `pearsonCorr_mem_Icc`, `pearsonCorr_self`, `pearsonVarNum_eq_zero_iff` |
| §5.3 Image entropy (Eqn. 4) | `imageEntropy`, `byteEntropy_eq_neg_sum`, `byteEntropy_uniform`, `byteEntropy_mem_Icc`, `byteEntropy_eq_eight_iff`, `imageEntropy_const`, `imageEntropy_map_bijective` |
| §5.4 NPCR (Eqn. 5) | `npcr`, `npcr_nonneg`, `npcr_le_hundred`, `npcr_eq_zero_iff`, `npcr_eq_hundred_iff`, `npcr_triangle`, `npcr_encryptRound_pos_of_ne` |

## Formalization Notes

1. **APA S-box defining polynomial and two printed table entries (`paper.md`, Section 3.3,
   `arXiv:1709.07620v1`).** Section 3.3 states that `P(x)` is multiplicative inversion modulo the AES
   irreducible polynomial `X⁸ + X⁴ + X³ + X + 1` (`0x11b`), which matches the 9-term AES algebraic
   expression in Section 3.3 (`Papers.arxiv_1709_07620.aesSBox_eq_algebraicPoly`). However, the
   quoted Cui–Cao [3] APA S-box table and 253-term algebraic coefficient table in Section 3.3 are
   constructed over Cui–Cao's primitive polynomial `X⁸ + X⁴ + X³ + X² + 1` (`0x11d`). Over `0x11b`,
   `(A ∘ P ∘ A)(0) = 0xFB ≠ 0x8C` (`Papers.arxiv_1709_07620.apaSBoxAESByte_zero_ne_printed`). Over
   `0x11d`, `(A ∘ P ∘ A)` agrees with all 256 coefficients of the printed algebraic expression with
   exactly 253 nonzero terms (`Papers.arxiv_1709_07620.apaSBoxCuiCao_eq_poly`,
   `Papers.arxiv_1709_07620.cuiCaoAPAPoly_support_card`) and with 254 of the 256 entries in the
   printed S-box table; two typographical entries in the printed table—`0x11 ↦ 0x80` (true value
   `0xA0`, duplicating `0xA5 ↦ 0x80`) and `0x27 ↦ 0xAF` (true value `0xA5`, duplicating
   `0x43 ↦ 0xAF`)—cause the printed table to fail injectivity
   (`Papers.arxiv_1709_07620.printedAPATableByte_not_injective`,
   `Papers.arxiv_1709_07620.printedAPATableByte_eq_cuiCao_of_ne`). Both `0x11b` and `0x11d`
   constructions are proved bijective in `GaloisAPA.lean`.
2. **Logistic map period-doubling interval (`paper.md`, Section 3.1, `arXiv:1709.07620v1`).**
   The prose overview notes that for `λ ∈ (3, 3.57]` the logistic map oscillates between 2 fixed
   values. While the period-2 orbit exists in `(0, 1)` for all `λ > 3`
   (`Papers.arxiv_1709_07620.logisticStep_periodTwoLow`, `logisticPeriodTwo_mem_Ioo`), its
   second-iterate multiplier is `4 + 2λ - λ²`
   (`Papers.arxiv_1709_07620.hasDerivAt_logisticStep_comp_periodTwoLow`), which crosses `-1` at
   `λ = 1 + √6 ≈ 3.4495 < 3.57`, where period doubling to period 4 begins; at
   `λ = 7/2 ∈ (3, 3.57]`, the 2-cycle is already repelling with `|(f ∘ f)'(x_-)| = 5/4 > 1`
   (`Papers.arxiv_1709_07620.logistic_periodTwo_repelling_at_seven_halves`).
3. **PWLCM boundary at `y = p` (`paper.md`, Section 3.2, Eqn. 2, `arXiv:1709.07620v1`).**
   Eqn. (2) defines the left branch on `0 < y(n) ≤ p` while stating `y(n) ∈ (0, 1)`. At the
   breakpoint `y = p ∈ (0, 1)`, `y / p = 1 ∉ (0, 1)`
   (`Papers.arxiv_1709_07620.pwlcmStep_self_eq_one`). The map preserves `[0, 1]` unconditionally
   (`pwlcmIter_mem_Icc`), preserves `(0, 1)` off `y = p` (`pwlcmStep_mem_Ioo`), and preserves
   Lebesgue measure on `(0, 1)` (`pwlcmStep_measurePreserving`).
4. **Minor notation clarifications in Sections 4–5 (`paper.md`, `arXiv:1709.07620v1`).**
   Step S.4 refers to "map (1)" where Step S.2 and Section 4.1 prose specify PWLCM (Eqn. 2);
   `dynamicSBox_bijective` holds for any driving map `step : ℝ → ℝ`. In Step A.12, flipping about
   the left diagonal transposes an `M × N` matrix to `N × M` (preserving dimensions on square
   `N × N` images such as the `256 × 256` images in Section 5, and alternating `(M, N) ↔ (N, M)`
   across rounds for `M ≠ N`, both proved invertible in `ImageCipher.lean`). In Section 5.2
   (Table 1), a constant plain-image ("Black") has zero variance denominator in Eqn. (3)
   (`Papers.arxiv_1709_07620.pearsonVarNum_eq_zero_iff`).
5. **256-bit keyed Latin square generation and Step A.4 round-key schedule (`paper.md`,
   Sections 3.4 and 4.2, `arXiv:1709.07620v1`).** Section 3.4 adopts the 256-bit external-keyed
   Latin square algorithm of Wu et al. [9] by citation without reproducing its internal bit-slicing
   equations, and Section 4.2 Step A.4 specifies updating `(x(0), C(0), K)` with the round count
   `r` without fixing a single algebraic formula. The formalization keeps `keyedLatinSquare`
   parametric over `(σ, τ, π)` and `ExternalCipherConfig` parametric over arbitrary `(updateKey,
   latinGen)`, while providing concrete deterministic 256-bit key expansion
   (`Papers.arxiv_1709_07620.keyedLatinSquare256`) and Step A.4 round-key updates
   (`Papers.arxiv_1709_07620.defaultStepA4Update`) instantiated at the Section 5 parameters
   (`Papers.arxiv_1709_07620.section5Config`, `section5ExternalKey`,
   `section5Config_nondegenerate`).
