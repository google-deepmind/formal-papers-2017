# Equivariant Division (`arXiv:1704.04089v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Equivariant division** by Prajeet Bajpai and Peter G. Doyle (`arXiv:1704.04089v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None.

All mathematical statements and proofs in Prajeet Bajpai and Peter G. Doyle,
*Equivariant division* (`arXiv:1704.04089v1`, `equi.tex`) hold as stated under the paper's
standing assumptions (in particular, `C` is a nonempty finite set throughout, and in
Proposition 3, a "semiregular subgroup" refers to a nontrivial subgroup all of
whose non-identity elements are semiregular).

## Source & Attribution

- **Title**: *Equivariant division*
- **Author(s)**: Prajeet Bajpai, Peter G. Doyle
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (supplied notice in `equi.tex`: *"No Copyright: The authors hereby waive all copyright and related or neighboring rights to this work, and dedicate it to the public domain. This applies worldwide."*).
- **Source**: https://arxiv.org/abs/1704.04089 (`arXiv:1704.04089v1`); arXiv `math.CO` (2017)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Let `C` be a nonempty finite set and `Γ ≤ Equiv.Perm C` a permutation subgroup. Given a bijection `f : A × C ≃ B × C`, a bijection `h : A ≃ B` is a *`Γ`-equivariant quotient* of `f` (`IsEquivariantQuotient Γ f h`) if every triple `(α, β, γ) ∈ Equiv.Perm A × Equiv.Perm B × Γ` fixing `f` under `(α⁻¹ × γ⁻¹) ⊳ f ⊳ (β × γ)` also fixes `h` under `α⁻¹ ⊳ h ⊳ β`. The subgroup `Γ` is *finitely cancelling* (`IsFinitelyCancelling Γ`) if every bijection between finite sets `A × C ≃ B × C` has a `Γ`-equivariant quotient, and *fully cancelling* (`IsFullyCancelling Γ`) if every bijection `A × C ≃ B × C` (with arbitrary `A, B`) has a `Γ`-equivariant quotient.

Every proposition, theorem, construction, example, and prose claim in `equi.tex` is formalized under standard Lean axioms (`0` external axioms or megatheorems):

1. **Section 1 — Introduction (`Defs.lean`)**:
   - Action on division problems (`equivAction`) and quotients (`quotientAction`), `IsEquivariantQuotient`, `IsFullyCancelling`, `IsFinitelyCancelling`, row slices (`rowMap`, `rowEquiv`), parallel bijections (`IsParallel`), and equivariant division methods (`DivisionMethod`, `FiniteDivisionMethod`).
2. **Section 2 — Finitely Cancelling (`FinitelyCancelling.lean`)**:
   - Path-chasing bijection subtraction (`subBijection`, `subBijection_equiv`) and recursive Feldman–Propp basepoint division (`fpQuotient`, `fpQuotient_equivAction`).
   - **Proposition 1**: `isFinitelyCancelling_of_forall_eq` and `isFinitelyCancelling_of_mem_fixedPoints`.
   - **Proposition 2**: Feldman–Propp parallelization `fpParallel`, full equivariance `fpParallel_equivAction`, and parallel reduction `isFinitelyCancelling_iff_parallel`, together with `fpFiniteDivisionMethod`.
3. **Sections 3 & 5 — Not Finitely Cancelling & Regular Representation (`Semiregular.lean`, `FiniteJustif.lean`)**:
   - Concrete cyclic (`finAddBijection`, `not_isFinitelyCancelling_top_fin`) and Klein 4-group (`kleinFourBijection`, `kleinTwoBijection`) counterexamples.
   - Regular representation analysis (`regRepBijection`, `isEquivariantQuotient_bot_regRepBijection_iff`, `not_isEquivariantQuotient_of_mulRight_mem`).
   - Semiregular permutations and subgroups (`IsSemiregularPerm`, `IsSemiregularSubgroup`, `isSemiregularSubgroup_iff_isCancelSMul`) and **Proposition 3**: `not_isFinitelyCancelling_of_isSemiregularSubgroup`.
   - Burnside's fixed-point isomorphism criterion (`nonempty_mulActionEquiv_of_card_fixedBy_eq`), rational Burnside ghost-projector construction (`exists_finite_gSet_pair_fixedPoints_eq_lt_top`), and **Theorem 4 (Feldman–Propp)**: `isFinitelyCancelling_iff_nonempty_fixedPoints` (`IsFinitelyCancelling Γ ↔ (MulAction.fixedPoints Γ C).Nonempty`).
4. **Section 4 — Not Fully Cancelling (`FullyCancelling.lean`)**:
   - Full cancellation for the trivial subgroup (`isFullyCancelling_bot`) via stabilizer-conjugacy orbit classification and cardinal cancellation, plus `canonicalDivisionMethod`.
   - Explicit finite non-parallel examples (`swapTwoExample`, `cycleThreeExample`, `doubleSwapFourExample`) and infinite fixed-point examples (`swapFixedExample`, `cycleThreeFixedExample`, `cycleThreeTwoFixedExample`, `doubleSwapFixedExample`).
   - Prime-order reduction and cycle-shift construction proving **Theorem 5**: `isFullyCancelling_iff_eq_bot` (`IsFullyCancelling Γ ↔ Γ = ⊥`).
5. **Section 6 — Unfinished Business (`CheckeredProduct.lean`, `DivisionOrders.lean`, `SpecialCases.lean`)**:
   - **Section 6.1 (`CheckeredProduct.lean`)**: Checkered Cartesian product `checkeredProduct`, involution decomposition `checkeredInvol`, concrete counterexamples for `(a, b, c)(d, e)` on `Fin 5` (`not_isFinitelyCancelling_closure_cycleThreeTwoFin5`) and the Klein-like 4-group on `Fin 6` (`not_isFinitelyCancelling_kleinSixSubgroup`), general fixed-point-free checkered counterexamples (`not_isFinitelyCancelling_of_forall_apply_ne`), and transitive-group non-cancellation via Burnside's lemma (`exists_apply_ne_of_isPretransitive`, `not_isFinitelyCancelling_of_isPretransitive`).
   - **Sections 6.2 & 6.3 (`DivisionOrders.lean`)**: Open problems `EquivariantOrderProblem` (Problem 1), `EquivariantPointProblem` (Problem 2), and `ParallelizingPreservesQuotientProblem` (Problem 3), together with complete positive solutions to Problems 1 and 2 for `Nat.card C = 3` (`distinguishedPoint`, `equivariantPointProblem_of_card_eq_three`, `canonicalLinearOrder`, `equivariantOrderProblem_of_card_eq_three`).
   - **Section 6.4 (`DivisionOrders.lean`, `SpecialCases.lean`)**: Fixed-cardinality `S(C)`-equivariant division for `|A| = |B| = n`, `|C| = k`: necessity of `Nat.Coprime k n.factorial` (`coprime_factorial_of_cancelling_card`), sufficiency for `n = 1` (`exists_equivariantQuotient_one`), `n = 2` (`exists_equivariantQuotient_two`), and `n = 3` (`exists_equivariantQuotient_three`), and John Voight's counterexample at `n = 8, k = 11` (`exists_not_equivariantQuotient_eight_eleven`). (The open remark "and maybe `4`" in `equi.tex:1102` is left open, as in the paper.)
