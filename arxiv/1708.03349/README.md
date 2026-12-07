# Another super-identity equivalent to the Hom-Malcev super-identity

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Sylvain Attan, Donatien Gaparayi, and A. Nourou Issa, *"Another super-identity equivalent to the Hom-Malcev super-identity"* (`arXiv:1708.03349v2`).

## Source & Attribution

- **Title**: Another super-identity equivalent to the Hom-Malcev super-identity
- **Authors**: Sylvain Attan, Donatien Gaparayi, A. Nourou Issa
- **Version & URL**: `arXiv:1708.03349v2` (https://arxiv.org/abs/1708.03349)
- **Copyright**: Copyright © 2017 Sylvain Attan, Donatien Gaparayi, A. Nourou Issa
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Warranty Disclaimer**: Provided without warranties or representations of any kind (see CC BY 4.0 Section 5 at https://creativecommons.org/licenses/by/4.0/legalcode).
- **Adaptation & Non-Endorsement Notice**: This package contains an AI-generated Lean 4 formalization adapted from `arXiv:1708.03349v2` by translating and formally proving the mathematical definitions, lemmas, and theorems (with the statement adjustments and counterexample documented in `## Formalization Notes`). No endorsement by the original authors or by arXiv is implied.

## Scope

- Every theorem and lemma in `Papers.arxiv_1708_03349` and its prerequisite module `PaperLib.Algebra.LieSuperalgebra.HomLieSuperalgebra` is proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.
- Over any commutative ring `R` with `[NoZeroDivisors R]`, `[CharZero R]`, and a torsion-free `R`-module `M` (`[Module.IsTorsionFree R M]`)—in particular over any field of characteristic zero—the equivalence `Eq. (3) ↔ Eq. (5)` (`Papers.arxiv_1708_03349.theorem1_1_equiv`) and the forward implications `Eq. (5) → Eq. (4)` (`altIdentity_imp_homMalcevIdentity`) and `Eq. (3) → Eq. (4)` (`mainSuperIdentity_imp_homMalcevIdentity`) are proved in full.
- As documented in `## Formalization Notes` and proved in `Papers/arxiv_1708_03349/Counterexample.lean`, Definition 2.3 (`Eq. (4)`) alone is strictly weaker than `Eq. (5)` and `Eq. (3)`: the converse implications `Eq. (4) → Eq. (5)` and `Eq. (4) → Eq. (3)` asserted in the unnumbered "Moreover..." paragraph after Theorem 1.1 (`main.tex` lines 80–91) fail in general, as do Lemmas 2.6–2.8 under `Eq. (4)` alone. Accordingly, Lemmas 2.6–2.8, Theorem 1.1, and the Section 1 specializations are formalized under `Eq. (5)` (`Superalgebra.SatisfiesHomMalcevAltIdentity`), matching the paper's own proofs, and `homMalcevIdentity_and_pairSymmetry_iff_altIdentity` gives the exact characterization `Eq. (5) ↔ Eq. (4) ∧ SatisfiesHomMalcevPairSymmetry`.

## Module Map

- `PaperLib/Algebra/LieSuperalgebra/HomLieSuperalgebra.lean`: Paper-independent definitions and basic API for multiplicative Hom-superalgebras (`HomSuperalgebra`), super anticommutativity (`Superalgebra.IsSuperAnticommutative`), the Hom-super-Jacobian (`Superalgebra.homSuperJacobian`), Hom-Lie superalgebras (`HomLieSuperalgebra`), Hom-Malcev superalgebras (`HomMalcevSuperalgebra`), the alternative Hom-Malcev super-identity (`Superalgebra.SatisfiesHomMalcevAltIdentity`, Eq. (5)), and Yau-type affine twists (`Superalgebra.affineHomSuperalgebra`, `Superalgebra.affineHomLieSuperalgebra`, `Superalgebra.affineHomMalcevSuperalgebra`).
- `Papers/arxiv_1708_03349/Defs.lean`: The quadrilinear super-associator `auxG` (Eq. (8)), its relation to the Hom-super-Jacobian (Eq. (13)), the four-term cyclic sum `cyclicJacobiSumG` (Eq. (9)), the Hom-Malcev super-identity `SatisfiesHomMalcevIdentity` (Eq. (4)), the main super-identity `SatisfiesMainSuperIdentity` (Eq. (3)), and Remark 2.4 (`homLie_is_homMalcev`).
- `Papers/arxiv_1708_03349/Lemmas.lean`: Section 2 instrumental identities: Lemma 2.5 (`lemma2_5_part1`, `lemma2_5_part2`), Lemma 2.6 (`auxG_skew_12`, `auxG_skew_34`, and under Eq. (5): `auxG_skew_23`, `auxG_skew_13`, `auxG_skew_14`), Lemma 2.7 under Eq. (5) (`lemma2_7_eq_s3` for Eq. (9), `lemma2_7_eq_s4` for Eq. (10)), and Lemma 2.8 under Eq. (5) (`lemma2_8_eq_s6` for Eq. (12), `lemma2_8_eq_s5` for Eq. (11)).
- `Papers/arxiv_1708_03349/MainTheorem.lean`: Section 3 proof of `Eq. (3) ↔ Eq. (5)` (`theorem1_1_forward_of_alt`, `converse_step_as1`, `converse_step_as2`, `converse_step_as3`, `theorem1_1_converse_alt`, `theorem1_1_equiv`, corresponding to Eqs. (13)–(16)), derivations `Eq. (5) → Eq. (4)` (`altIdentity_imp_homMalcevIdentity`) and `Eq. (3) → Eq. (4)` (`mainSuperIdentity_imp_homMalcevIdentity`), the sharp characterization `Eq. (5) ↔ Eq. (4) ∧ SatisfiesHomMalcevPairSymmetry` (`homMalcevIdentity_and_pairSymmetry_iff_altIdentity`), Section 1 specializations to Malcev superalgebras (`malcevSuperalgebra_superIdentity_iff`) and purely even Hom-Malcev algebras (`homMalcevAlgebra_even_superIdentity_of_alt`), and a concrete witness (`affineWitness_satisfiesMainSuperIdentity`).
- `Papers/arxiv_1708_03349/Counterexample.lean`: Explicit 13-dimensional 5-step nilpotent anticommutative algebra on `purelyEvenGrading ℚ (Fin 13 → ℚ)` with `twist = LinearMap.id` satisfying `SatisfiesHomMalcevIdentity` (Eq. (4)) while refuting both `SatisfiesHomMalcevAltIdentity` (Eq. (5)) and `SatisfiesMainSuperIdentity` (Eq. (3)).

## Formalization Notes

Sylvain Attan, Donatien Gaparayi, and A. Nourou Issa, *"Another super-identity equivalent to the Hom-Malcev super-identity"*, `arXiv:1708.03349v2`.

### 1. Definition 2.3 (Eq. (4)) versus Eq. (5) and Theorem 1.1 (Eq. (3)) (`main.tex` lines 71–91 and 136–144)

#### Compiled Statement

- **Theorem 1.1** (`main.tex` lines 71–79) states that in any Hom-Malcev superalgebra $(M = M_0 \oplus M_1, \cdot, \alpha)$—defined in **Definition 2.3** (`main.tex` lines 136–144) by the Hom-Malcev super-identity **Eq. (4)**—the super-identity **Eq. (3)** holds for all homogeneous elements $w, x, y, z \in M$.
- The **unnumbered "Moreover..." equivalence paragraph** immediately following Theorem 1.1 (`main.tex` lines 80–91) further states that in any super anticommutative Hom-superalgebra $(M = M_0 \oplus M_1, \cdot, \alpha)$, **Eq. (3)**, **Eq. (4)**, and the alternative Hom-Malcev super-identity **Eq. (5)** are pairwise equivalent, citing Abdaoui, Ammar, and Makhlouf (*Hom-alternative, Hom-Malcev and Hom-Jordan superalgebras*) for the equivalence between Eq. (4) and Eq. (5).

#### Mathematical Status

- The equivalence `Eq. (3) ↔ Eq. (5)` (`Papers.arxiv_1708_03349.theorem1_1_equiv`) and the forward implications `Eq. (5) → Eq. (4)` (`Papers.arxiv_1708_03349.altIdentity_imp_homMalcevIdentity`) and `Eq. (3) → Eq. (4)` (`Papers.arxiv_1708_03349.mainSuperIdentity_imp_homMalcevIdentity`) hold over any characteristic-zero domain with torsion-free underlying module.
- However, the converse implication `Eq. (4) → Eq. (5)` (and consequently `Eq. (4) → Eq. (3)` in Theorem 1.1 as stated under Definition 2.3) is **false** under the standing hypotheses, even when $M = M_0$ is purely even and $\alpha = \mathrm{id}_M$ (the classical ungraded Malcev algebra case).

#### Formal Counterexample (`Papers/arxiv_1708_03349/Counterexample.lean`)

Consider the 13-dimensional $\mathbb{Q}$-vector space $M = \mathbb{Q}^{13}$ (`Fin 13 → ℚ`) with basis $e_0, \dots, e_{12}$, purely even $\mathbb{Z}_2$-grading $M_0 = M, M_1 = 0$ (`purelyEvenGrading ℚ (Fin 13 → ℚ)`), identity twisting map $\alpha = \mathrm{id}_M$, and skew-symmetric bilinear product defined by the non-zero brackets:
- Degree $1 \times 1 \to 2$: $[e_0, e_1] = e_4$, $[e_2, e_1] = e_5$, $[e_2, e_3] = e_6$, $[e_0, e_3] = e_7$;
- Degree $2 \times 1 \to 3$: $[e_4, e_2] = e_8$, $[e_5, e_0] = e_9$, $[e_6, e_0] = e_{10}$, $[e_7, e_2] = e_{11}$;
- Degree $3 \times 1 \to 4$: $[e_8, e_3] = e_{12}$, $[e_9, e_3] = e_{12}$, $[e_{10}, e_1] = e_{12}$, $[e_{11}, e_1] = e_{12}$;
- All other products of basis vectors vanish (in particular, $M$ is 5-step nilpotent).

`Counterexample.lean` instantiates this algebra over $\mathbb{Q}$; because all structure constants lie in $\{-1, 0, 1\} \subset \mathbb{Q}$ and all defining identities are multilinear, base change $M \otimes_{\mathbb{Q}} \mathbb{C}$ (or scalar extension to any field of characteristic $0$, in particular an algebraically closed field $\mathbb{K}$ of characteristic $0$ matching Section 2, `main.tex` line 109) preserves both Eq. (4) and the failure of Eq. (5) and Eq. (3).

For any quadruple $(t, x, y, z)$ of basis elements, if the sum of their degrees is $\ge 5$ then every four-fold product in Eq. (4) lies in degree $\ge 5$ and vanishes; on the $4^4 = 256$ tuples from $\{e_0, e_1, e_2, e_3\}$, Eq. (4) vanishes identically (`Papers.arxiv_1708_03349.counterexample_satisfiesHomMalcevIdentity`, yielding `Papers.arxiv_1708_03349.counterexampleHomMalcevSuperalgebra`). On the tuple $(e_0, e_1, e_2, e_3)$, however:
- for **Eq. (5)**, the $e_{12}$-coordinate of $\mathrm{LHS} - \mathrm{RHS}$ is $+2 \neq 0$ ($\mathrm{LHS} = 2$, $\mathrm{RHS} = 0$; `Papers.arxiv_1708_03349.counterexample_not_altIdentity`);
- for **Eq. (3)**, the $e_{12}$-coordinate of $\mathrm{LHS} - \mathrm{RHS}$ is $+3 \neq 0$ ($\mathrm{LHS} = 1$, $\mathrm{RHS} = -2$; `Papers.arxiv_1708_03349.counterexample_not_mainSuperIdentity`).

#### Adjusted Formulation (`Papers/arxiv_1708_03349/MainTheorem.lean`)

Theorem 1.1 (`theorem1_1_forward_of_alt`, `theorem1_1_converse_alt`, `theorem1_1_equiv`, `homMalcevSuperalgebra_satisfiesMainSuperIdentity_of_alt`) and the Section 1 specializations to Malcev superalgebras and purely even Hom-Malcev algebras (`malcevSuperalgebra_superIdentity_iff`, `homMalcevAlgebra_even_superIdentity_of_alt`, `main.tex` lines 93–102) are formalized under **Eq. (5)** (`Superalgebra.SatisfiesHomMalcevAltIdentity`), which is the identity actually used in the paper's proofs. Moreover, in any super anticommutative multiplicative Hom-superalgebra over a characteristic-zero domain with torsion-free underlying module, Eq. (4) holds together with the four-variable pair-symmetry identity `Papers.arxiv_1708_03349.SatisfiesHomMalcevPairSymmetry` if and only if Eq. (5) holds (`Papers.arxiv_1708_03349.homMalcevIdentity_and_pairSymmetry_iff_altIdentity`), and therefore if and only if Eq. (3) holds.

### 2. Hypothesis Adjustment for Lemmas 2.6, 2.7, and 2.8 (`Papers/arxiv_1708_03349/Lemmas.lean`)

In Section 2 (`main.tex` lines 197–333), Lemmas 2.6, 2.7, and 2.8 are stated for a Hom-Malcev superalgebra (Definition 2.3, Eq. (4)), while the paper's proof of Lemma 2.6 explicitly invokes Eq. (5) (`main.tex` line 226) and Lemmas 2.7 and 2.8 rely on Lemma 2.6. Under Definition 2.3 (Eq. (4)) alone, these lemmas fail in general; on the 13-dimensional counterexample above at $(e_0, e_1, e_2, e_3)$:
- **Lemma 2.6** (`main.tex` lines 197–208): while the first two displayed identities (`auxG_skew_12`, `auxG_skew_34`) hold unconditionally in any super anticommutative Hom-superalgebra, the third identity (`main.tex` line 203) fails with the $e_{12}$-coordinate of $G(e_0, e_1, e_2, e_3) + G(e_0, e_2, e_1, e_3)$ equal to $+1 \neq 0$;
- **Lemma 2.7** (`main.tex` lines 230–241): Eq. (9) (`main.tex` lines 233–235) fails with the $e_{12}$-coordinate of $g(e_0, e_1, e_2, e_3)$ equal to $+4 \neq 0$;
- **Lemma 2.8** (`main.tex` lines 274–333): both Eq. (11) (`main.tex` line 277) and the intermediate identity Eq. (12) (`main.tex` lines 311–315) fail, with the $e_{12}$-coordinate of $\mathrm{LHS} - \mathrm{RHS}$ equal to $-3 \neq 0$ for Eq. (11) and $-6 \neq 0$ for Eq. (12).

Accordingly, `auxG_skew_23`, `auxG_skew_13`, `auxG_skew_14` (Lemma 2.6), `lemma2_7_eq_s3` and `lemma2_7_eq_s4` (Lemma 2.7, Eqs. (9)–(10)), and `lemma2_8_eq_s6` and `lemma2_8_eq_s5` (Lemma 2.8, Eqs. (12) and (11)) are formalized under **Eq. (5)** (`Superalgebra.SatisfiesHomMalcevAltIdentity`), matching the paper's own proofs.

### 3. Typographical Notes in `main.tex`

The following minor typographical omissions appear in `main.tex` and are resolved in the formal definitions and proofs:

1. **Eq. (4) and Definition 2.3 (`main.tex` lines 84 and 141)**: A `+` sign is omitted before $(-1)^{\bar{z}(\bar{x}+\bar{y})}\tilde{J}_M(\alpha(t), \alpha(z), xy)$.
2. **Lemma 2.5(ii) (`main.tex` line 159)**: The sign exponent $(-1)^{(\bar{y}+(\bar{z})(\bar{x}+\bar{w})}$ has an unclosed opening parenthesis; the intended exponent is $(\bar{y}+\bar{z})(\bar{x}+\bar{w})$.
3. **Proof of Lemma 2.6 (`main.tex` line 222)**: A `+` sign is omitted before $(-1)^{\bar{x}\bar{y}}\tilde{J}_M(wy, \alpha(x), \alpha(z))$.
