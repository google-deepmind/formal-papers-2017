# Early Days Following Grover's Quantum Search Algorithm

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Fang Song, *"Early days following Grover's quantum search algorithm"* (`arXiv:1709.01236v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Early days following Grover's quantum search algorithm*
- **Author(s)**: Fang Song
- **Copyright**: Copyright © 2017 Fang Song (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1709.01236v1 (`arXiv:1709.01236v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all mathematical definitions, algorithmic analyses, lemmas, claims, remarks, and theorems from Fang Song, *"Early days following Grover's quantum search algorithm"* (`arXiv:1709.01236v1`), inside `namespace Papers.arxiv_1709_01236`:

- **`Papers/arxiv_1709_01236/GroverMultiple.lean`** — Section 2 (Algorithm 1 and Remark 3 at `main.tex:540-546`):
  - Multi-item Grover search on `n` qubits (`N = 2^n`), standard bit oracle `O_f`, phase oracle `Z_f`, phase kickback (`bitOracle_phaseKickback`), diffusion operator `R_h = -H^{⊗ n} Z_0 H^{⊗ n} = 2|h⟩⟨h| - I` (`diffusionOp_eq_two_proj_sub_id`), and 2D rotation `G^k |h⟩ = sin((2k+1) θ_a)|A⟩ + cos((2k+1) θ_a)|B⟩` (`groverIter_eq_sin_cos`).
  - Exact success probability `γ_k = sin²((2k+1) θ_a) = |⟨A | G^k | h⟩|²` (`groverSuccessProb_eq_sin_sq`, `groverSuccessProb_eq_norm_inner_sq`), conditional uniformity over all marked items (`groverIter_uniform_on_marked`), and 1:1 bridges to `Cslib.Quantum.sum_regProb_run_grover` and `Cslib.Quantum.grover_success` (`groverSuccessProb_eq_cslib_sum_regProb`, `grover_single_marked_bridge`).
  - Counterexample to the literal floor iteration count `⌊(π/2 - θ_a)/(2 θ_a)⌋` (`literalGroverIters_counterexample`) and sharp repaired analysis with `k_opt = ⌊π / (4 θ_a)⌋` (`groverOptimalIters_angle_error`, `groverOptimalIters_success_ge`, `groverOptimalIters_le_pi_div_four_sqrt`).
- **`Papers/arxiv_1709_01236/UnknownCountSearch.lean`** — Subsection 2.1 (Lemma 1, Algorithm 2, Theorem 2, and Remark 3 at `main.tex:540-546`):
  - Lemma 1 for uniform `k ∈ {0, …, m - 1}` (`avgGroverSuccessProb_eq`, `avgGroverSuccessProb_ge_quarter`, directly reusing `Cslib.Quantum.sum_sin_sq_div` and `Cslib.Quantum.le_sum_sin_sq`), plus the `{1, …, m}` sampling variant (`avgGroverSuccessProbFromOne_eq`, `avgGroverSuccessProbFromOne_ge_quarter`) and bridge `randomGrover_cslib_bridge` to `Cslib.Quantum.randomGrover_search`.
  - Critical point `m^* = 1 / sin(2 θ_a) = N / (2 √((N - a) a)) < √(N / a)` (`criticalPoint_eq`, `criticalPoint_lt_sqrt_div`), almost-sure termination (`haltProb_hasSum_one`), halting-round expectation identity (`expectedTotalIters_hasSum_haltProb`), and Theorem 2 for all `1 < λ < 4 / 3` (`unknownSearch_expectedIters_le`), specialized to `λ = 6 / 5` (`unknownSearch_sixFifths_expectedIters_le`, yielding expected iterations `≤ 9 m^* < 9 √(N / a)` for both uncapped and BBHT-capped schedules).
  - Witnesses documenting the two source discrepancies in Algorithm 2 and its proof (`literalWhileLoop_failureProb_pos`, `literalProbBound_counterexample`).
- **`Papers/arxiv_1709_01236/AmplitudeAmplification.lean`** — Section 3 (Subsection 3.1 and Definition 5, Amplitude Estimation, at `main.tex:643-647`):
  - General quantum amplitude amplification for an arbitrary `n`-qubit unitary `U` and predicate `χ`, with `R_A = -U Z_0 U^* = 2|ψ⟩⟨ψ| - I` (`aaReflection_eq_two_proj_sub_id`), `G^k |ψ⟩ = sin((2k+1) θ)|A_ψ⟩ + cos((2k+1) θ)|B_ψ⟩` (`aaIter_eq_sin_cos`), `aaSuccessProb_eq_sin_sq`, and `amplitudeAmplification_success` (`k_opt ≤ (π / 4) / √p`, success probability `≥ 1 - p`).
  - Amplitude estimation (`IsAmplitudeEstimate`), quantum counting specialization (`groverOp_eq_aaOp`, `quantumCounting_goodProb`, `quantumCounting_of_amplitudeEstimate`), exact orthonormal eigenbasis `|ψ_±⟩` with eigenvalues `e^{± 2 i θ_α}` (`aaEigenvec_orthonormal`, `aaOp_eigenvecPos`, `aaOp_eigenvecNeg`), eigenbasis expansion `U|0^n⟩ = (-i / √2)(e^{i θ_α}|ψ_+⟩ - e^{-i θ_α}|ψ_-⟩)` (`initState_eq_eigenvec_comb`), and phase-to-amplitude error recovery (`amplitudeEstimate_of_phaseEstimate`).
- **`Papers/arxiv_1709_01236/LowerBound.lean`** — Section 4 (Subsections 4.1–4.2, Lemma 6, Theorem 7, Claims 8–9, Equations (1)–(2), and Theorem 10):
  - Pure-state trace distance formula `td(|ψ⟩, |φ⟩) = √(1 - |⟨ψ|φ⟩|²) ≤ ‖ψ - φ‖` (`traceDistance_pureState_eq`, `traceDistance_pureState_le_norm_sub`) on `Cslib.Quantum.traceDistance` and `Cslib.Quantum.pureState`, plus the Holevo–Helstrom distinguishing bound (`povm_abs_prob_sub_le_traceDistance`, `distinguishAdv_le_traceDistance`) directly reusing `Cslib.Quantum.POVM.abs_sum_densityProb_sub_le_traceDistance`.
  - BBBV hybrid argument for any point-oracle family `IsPointOracle` (instantiated by `searchBitOracle`, `searchPhaseOracle`, and `searchCtrlPhaseOracle`): Claim 8 (`hybridDist_succ_le`, `oracleStepError_le_two_norm_proj`), Claim 9 (`sum_hybridDist_le`), Lemma 6 (`exists_oracle_hybridDist_le`), Theorem 10 (`avgDistinguishAdv_le`, `avgDistinguishAdv_bitOracle_le`), and Theorem 7 with both average-case and worst-case `Ω(√N)` search query lower bounds (`avgSearchSuccessProb_le`, `avgSearch_queries_ge`, `worstCaseSearch_queries_ge`, and 1:1 bridge `standardLowerBound_cslib_bridge` to `Cslib.Quantum.card_sub_two_le`).

## Upstream Library Reuse

This formalization builds directly on canonical types and theorems from `Mathlib`, `Cslib`, and `CslibFrontier`:

- `Cslib.BitString`, `Cslib.BooleanFunction`, `Cslib.BitString.equivFin`, `Cslib.BitString.signVal` (`CslibFrontier.Foundations.Data.BitString.*`)
- `Cslib.Quantum.ket`, `Cslib.Quantum.measureProb`, `Cslib.Quantum.prodState`, `Cslib.Quantum.hadamardTransform` (`CslibFrontier.Foundations.Quantum.*`)
- `Cslib.Quantum.searchAngle`, `Cslib.Quantum.grover`, `Cslib.Quantum.grover_success`, `Cslib.Quantum.sum_regProb_run_grover`, `Cslib.Quantum.sum_sin_sq_div`, `Cslib.Quantum.le_sum_sin_sq`, `Cslib.Quantum.randomGrover_search`, `Cslib.Quantum.card_sub_two_le` (`CslibFrontier.Computability.QueryComplexity.Quantum.*`)
- `Cslib.Quantum.pureState`, `Cslib.Quantum.traceDistance`, `Cslib.Quantum.POVM`, `Cslib.Quantum.POVM.abs_sum_densityProb_sub_le_traceDistance` (`CslibFrontier.Foundations.Quantum.DensityMatrix.*`, `POVM.*`)

## Formalization Notes

Three minor statement and proof-step discrepancies in the source preprint (`arXiv:1709.01236v1`) were encountered during formalization and resolved with compiling counterexample witnesses and sharp repairs under standard Lean axioms:

1. **Known-count Grover iteration count (`main.tex:409-416`, Section 2):**
   The source chooses `k^* = ⌊(π/2 - θ_a) / (2 θ_a)⌋` and asserts `|η| = |π/2 - (2 k^* + 1) θ_a| ≤ θ_a` and `γ_{k^*} ≥ cos² θ_a ≥ 1 - a / N`. For the floor formula, `η` ranges over `[0, 2 θ_a)` rather than `[-θ_a, θ_a]`. At `n = 3` (`N = 8`) with `a = 1` marked string, `k^* = 1`, `η = π/2 - 3 θ_1 > θ_1`, and `γ_1 = 25 / 32 < 7 / 8 = 1 - 1 / 8`, witnessed by `Papers.arxiv_1709_01236.literalGroverIters_counterexample`. Replacing the floor with the nearest integer `k_opt = ⌊π / (4 θ_a)⌋` (as in Boyer–Brassard–Høyer–Tapp) restores `|η| ≤ θ_a`, `γ_{k_opt} ≥ 1 - a / 2^n`, and `k_opt ≤ (π / 4) √(2^n / a)` for all `1 ≤ a ≤ 2^n` (`groverOptimalIters_angle_error`, `groverOptimalIters_success_ge`, `groverOptimalIters_le_pi_div_four_sqrt`).

2. **Unknown-count loop termination and intermediate geometric bound (`main.tex:468, 514-533`, Algorithm 2 & Theorem 2):**
   - Step 2 of Algorithm 2 (`main.tex:468`) writes `while m ≤ √N`, whereas the proof of Theorem 2 (`main.tex:516-533`) sums over unbounded rounds `ℓ ≥ 1` (corresponding to the standard BBHT rule `m ← min(λ m, √N)` without premature termination). If the loop exits once `m > √N`, then at `n = 1` (`N = 2`, `a = 1`, `λ = 6/5`) only two rounds execute (`(6/5)^2 = 36/25 > √2`), leaving failure probability `1 / 4 > 0` (`literalWhileLoop_failureProb_pos`).
   - In the proof (`main.tex:514`), the intermediate inequality `Pr[L = ℓ] ≤ (3/4)^{ℓ - 1} · (1/4)` does not hold in general when per-round success probabilities exceed `1 / 4`: at `n = 1`, `a = 1`, `m^* = 1`, the first round halts with probability `1 / 2 > 1 / 4` (`literalProbBound_counterexample`). Likewise, `main.tex:532` evaluates `(λ / (λ - 1)) · (1 / (1 - 3 λ / 4))` at `λ = 6 / 5` as `10` rather than `60`.
   - Using the sharp survival probability bound `Pr[L ≥ r] ≤ (3 / 4)^r` directly yields a clean proof of Theorem 2 and Remark 3 (`main.tex:540`) for every `1 < λ < 4 / 3` and both the uncapped schedule `λ^j` and the BBHT-capped schedule `min(λ^j, √N)` (`unknownSearch_expectedIters_le`), giving explicit constant `9 m^* < 9 √(2^n / a)` for expected iterations (and `18 m^*` for worst-case per-round iterations) at `λ = 6 / 5` (`unknownSearch_sixFifths_expectedIters_le`).

3. **Minor notation conventions in `main.tex`:**
   - In `main.tex:316, 374`, `|h⟩ = H^{⊗ n}|0^n⟩` omits the normalization factor `1 / √N` (which appears explicitly in `main.tex:473, 651`); `main.tex:357` writes `R_f R_B` for `R_h R_B`; `main.tex:668-669` uses unnormalized projections `|ψ_A⟩ = √α |A_ψ⟩` and `|ψ_B⟩ = √(1 - α) |B_ψ⟩` so that `|ψ_±⟩ = 2^{-1/2}(α^{-1/2}|ψ_A⟩ ± i(1 - α)^{-1/2}|ψ_B⟩)` are unit eigenvectors satisfying `main.tex:686-687`; and `main.tex:807-818, 844-847` contain an off-by-one index `φ^{(j-1)}` in the proof of Claim 8 and Claim 9 (while the statements at `main.tex:786-787, 830` have the exact index `j`). All formalized statements follow the mathematically exact definitions.
