# A Syntactic Approach to the MacNeille Completion of $\Lambda^{\ast}$

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:1712.08516v2` by Hans-Jürgen Bandelt and Maurice Pouzet.

## Formalization Notes

The notes below record two statement discrepancies encountered while formalizing
`arXiv:1712.08516v2` (Hans-Jürgen Bandelt and Maurice Pouzet, *"A syntactic approach to the
MacNeille completion of $\Lambda^{\ast}$, the free monoid over an ordered alphabet $\Lambda$"*,
compiled source `Ban-Pou-corrections-Monoid-april26-2017.tex`).
Routine tacit standing conventions in order theory (such as nonemptiness of the alphabet $\Lambda$
when characterizing all closed upper sets including $\emptyset$, nonemptiness of finite bounded-below
subsets when taking meets and joins in an unbounded poset, and nonemptiness of finitely generated
lower sets in $\Lambda^{\ast}$) are made explicit quietly in theorem signatures without being listed
here as discrepancies.

---

### 1. Proposition 2.2 (Section 2, lines 474–496 of `arXiv:1712.08516v2`)

#### Source statement and proof step

Proposition 2.2 states that for any ordered alphabet $\Lambda$, any index set $I$, and any MacNeille
closed upper sets $Y, Z_i \subseteq \Lambda^{\ast}$ ($i \in I$),

$$
Y \left(\bigcap_{i \in I} Z_i\right) = \bigcap_{i \in I} Y Z_i
\quad \text{and} \quad
\left(\bigcap_{i \in I} Z_i\right) Y = \bigcap_{i \in I} Z_i Y,
$$

together with the corresponding distributivity laws over closed unions $\bigsqcup_{i \in I} Z_i$.
On line 492 of the proof, the identity $(A B)^{\Delta} = A^{\Delta} B^{\Delta}$ from Lemma 2.1
is applied with $A = Y^{\nabla}$ and $B = \bigcup_{i \in I} Z_i^{\nabla}$.

#### Formalization note

Lemma 2.1 requires $A, B \neq \emptyset$ for $(A B)^{\Delta} = A^{\Delta} B^{\Delta}$. While
$Y^{\nabla}$ is always nonempty ($\Box \in Y^{\nabla}$) and $\bigcup_{i \in I} Z_i^{\nabla}$ is
nonempty whenever $I \neq \emptyset$ ($\Box \in Z_i^{\nabla}$ for each $i \in I$), when $I = \emptyset$
the union $\bigcup_{i \in \emptyset} Z_i^{\nabla}$ is empty. In that case the empty intersection in
$\mathcal{P}(\Lambda^{\ast})$ is $\Lambda^{\ast}$ (the multiplicative identity of the monoid of
closed upper sets), so $Y (\bigcap_{i \in \emptyset} Z_i) = Y \cdot \Lambda^{\ast} = Y$, whereas
$\bigcap_{i \in \emptyset} Y Z_i = \Lambda^{\ast}$, which differs from $Y$ whenever $Y \neq \Lambda^{\ast}$
(for instance $Y = {\uparrow}[+]$ over $\Lambda = \{+, -\}$). By contrast, distributivity over
closed unions $\bigsqcup_{i \in I} Z_i$ holds unconditionally for every index set $I$, including
$I = \emptyset$.

- **Counterexample (`Completion.lean`)**: `Papers.arxiv_1712_08516.FreeOrderedMonoid.mul_iInter_empty_counterexample`
  exhibits the two-letter antichain alphabet `Papers.arxiv_1712_08516.SignAlphabet` ($\{+, -\}$), the
  MacNeille closed upper set $Y = {\uparrow}[+]$, and the empty index type `Empty`, verifying
  $Y (\bigcap_{i \in \emptyset} Z_i) \neq \bigcap_{i \in \emptyset} Y Z_i$.
- **Amended statements (`Completion.lean`)**:
  `Papers.arxiv_1712_08516.FreeOrderedMonoid.mul_iInter_of_isMacNeilleClosedUpper` and
  `Papers.arxiv_1712_08516.FreeOrderedMonoid.iInter_mul_of_isMacNeilleClosedUpper` add `[Nonempty I]`,
  while `Papers.arxiv_1712_08516.FreeOrderedMonoid.mul_closedUnion_of_isMacNeilleClosedUpper` and
  `Papers.arxiv_1712_08516.FreeOrderedMonoid.closedUnion_mul_of_isMacNeilleClosedUpper` prove
  closed-union distributivity for arbitrary `I`.

---

### 2. Lemma 3.2 (Section 3, lines 563–570 of `arXiv:1712.08516v2`)

#### Source statement and proof step

Lemma 3.2 states:

> Let $\Lambda$ be an ordered set. Then all (MacNeille) closed lower sets of $\Lambda^{\ast}$
> different from $\Lambda^{\ast}$ are finitely generated lower sets if and only if $\Lambda$ is
> well-founded and the intersection of any two principal lower sets of $\Lambda$ is a finitely
> generated lower set. Hence, in this case, the MacNeille completion of $\Lambda^{\ast}$ is
> necessarily well-founded.

In the necessity argument (lines 568–569), the proof writes *"Therefore, if $\Lambda^{\ast}$ is
well-founded, so is $\Lambda$"*, assuming well-foundedness rather than deriving it solely from
finite generation of proper closed lower sets. (In Theorem 3.4 on line 701,
well-foundedness of the lattice of closed lower sets is explicitly included on the left-hand side
of the equivalence.)

#### Formalization note

Finite generation of lower sets corresponds to the ascending chain condition rather than the
descending chain condition (`WellFoundedLT`). Consider the linearly ordered alphabet
$\Lambda = \mathbb{N}^{\mathrm{op}}$ (isomorphic to the negative integers
$\dots < -3 < -2 < -1 < 0$ discussed in Section 1, lines 331–332). Every MacNeille closed lower set
$W \subsetneq (\mathbb{N}^{\mathrm{op}})^{\ast}$ has a nonempty upper cone $W^{\Delta}$; picking
$u \in W^{\Delta}$ bounds the length of every word in $W$ by $|u|$, and for each $k \le |u|$ the
length-$k$ slice of $W$ is a lower set in $(\mathbb{N}^{\mathrm{op}})^k$, which is finitely
generated by Dickson's lemma since $\mathbb{N}^k$ is well-quasi-ordered. Thus every MacNeille closed
lower set $W \neq (\mathbb{N}^{\mathrm{op}})^{\ast}$ is finitely generated, yet
$\mathbb{N}^{\mathrm{op}}$ is not well-founded and the MacNeille completion of
$(\mathbb{N}^{\mathrm{op}})^{\ast}$ contains the infinite strictly descending chain of principal
cuts ${\downarrow}[0] \supsetneq {\downarrow}[1] \supsetneq {\downarrow}[2] \supsetneq \cdots$
(in $\mathbb{N}^{\mathrm{op}}$).

- **Counterexample (`ClosedLowerSets.lean`)**:
  `Papers.arxiv_1712_08516.FreeOrderedMonoid.lemma_3_2_necessity_counterexample`
  (combining `closedLower_isFGLowerSet_orderDual_nat`, `not_wellFoundedLT_orderDual_nat`, and
  `not_wellFoundedLT_dedekindCut_orderDual_nat`) proves on $\Lambda = \mathbb{N}^{\mathrm{op}}$
  that every MacNeille closed lower set $W \neq \Lambda^{\ast}$ is finitely generated while neither
  $\mathbb{N}^{\mathrm{op}}$ nor `DedekindCut (FreeOrderedMonoid ℕᵒᵈ)` satisfies `WellFoundedLT`.
- **Unconditional directions and repaired equivalence (`ClosedLowerSets.lean`)**:
  - `Papers.arxiv_1712_08516.FreeOrderedMonoid.closedLower_isFGLowerSet_and_wellFoundedLT_of_inter_principal`
    proves the sufficiency direction and well-foundedness conclusion of Lemma 3.2 unconditionally as stated.
  - `Papers.arxiv_1712_08516.FreeOrderedMonoid.inter_principal_isFGLowerSet_of_closedLower` proves
    necessity of principal lower-set intersections being finitely generated unconditionally.
  - `Papers.arxiv_1712_08516.FreeOrderedMonoid.wellFoundedLT_and_closedLower_isFGLowerSet_iff`
    proves the sharp equivalence with `WellFoundedLT (DedekindCut (FreeOrderedMonoid Λ))` included
    on the left-hand side (matching Theorem 3.4).

## Source & Attribution

- **Title**: *A syntactic approach to the MacNeille completion of $\Lambda^{\ast}$, the free monoid over an ordered alphabet $\Lambda$*
- **Authors**: Hans-Jürgen Bandelt and Maurice Pouzet
- **Copyright**: Copyright © 2017 Hans-Jürgen Bandelt and Maurice Pouzet, retained under CC BY 4.0
- **Source**: https://arxiv.org/abs/1712.08516 (`arXiv:1712.08516v2`, submitted 2017-12-22, updated 2018-05-07)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is licensed without warranties of any kind; see Section 5 (Disclaimer of Warranties and Limitation of Liability) of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_1712_08516/` and `README.md` constitute an AI-generated formalization adapted from `arXiv:1712.08516v2`, translating and formalizing the paper's definitions, statements, and proofs in Lean 4 (with statement adjustments documented in `## Formalization Notes`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every formalizable definition, lemma, proposition, theorem, corollary, and concrete word-calculus
example in `arXiv:1712.08516v2` (`Ban-Pou-corrections-Monoid-april26-2017.tex`, Sections 1–5) is
proved in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero
`sorry`s and zero external axiomatic pillars. All paper declarations are scoped inside
`namespace Papers.arxiv_1712_08516`:

- **Section 1 (Introduction)**: Background discussion of isometric embeddings of graphs and
  multigraphs into strong products of zigzags is motivational prose without formal theorem
  environments; the worked cancellation-rule example on $\{+, -\}^{\ast}$ showing that any MacNeille
  closed upper set containing $+++$ and $---$ equals $\{+, -\}^{\ast}$ is proved in
  `FreeOrderedMonoid.eq_univ_of_isMacNeilleClosedUpper_of_triple_mem`.
- **Section 2 (The free ordered monoid and its completion)**: Formalizes $\Lambda^{\ast}$ as
  `FreeOrderedMonoid Λ` equipped with Higman's scattered dominated-subword partial order, proves
  Cohn's universal property (`FreeOrderedMonoid.liftOrderMonoidEquiv`), relates MacNeille closed
  lower and upper sets to `DedekindCut (FreeOrderedMonoid Λ)`, proves Lemma 2.1 and
  Proposition 2.2, and verifies the concrete five-letter $\{+, -\}^{\ast}$ closure example.
- **Section 3 (Closed lower sets)**: Proves Higman's theorem on $\Lambda^{\ast}$ (Theorem 3.1),
  Birkhoff's well-foundedness theorem for finitely generated lower sets, Lemma 3.2, Lemma 3.3, and
  Theorem 3.4, together with specializations to well-founded dual forests, infinite antichains, and
  disjoint unions of well-founded lattices with minimal elements removed.
- **Section 4 (Closed upper sets)**: Formalizes the cancellation, reduction, permutation, meet,
  permuto-reduction, extended meet, and compound rules; proves Lemma 4.1, Lemma 4.2, Lemma 4.3,
  Theorem 4.4, and all five equivalences `(a)–(e)` of Corollary 4.5. The open conjecture at the end
  of Section 4 (Conjecture 4.6) is stated as `FreeOrderedMonoid.BandeltPouzetConjecture` (`Prop`),
  paired with unconditional proofs of its forward direction and bounded-above case and an analysis
  of the three-letter conditional lattice $\Lambda = \{\lambda, \mu, \nu\}$.
- **Section 5 (Final remark)**: Proves the two-letter syntactic characterization
  `FreeOrderedMonoid.isMacNeilleClosedUpper_signAlphabet_iff` on $\{+, -\}^{\ast}$, together with
  joint intended-domain inhabitation and complete four-rule irredundancy witnesses on
  `(Bool × Bool) ⊕ Bool`.

Two statement discrepancies in `arXiv:1712.08516v2` (empty-index intersection in Proposition 2.2 and
left-hand well-foundedness in Lemma 3.2) are documented with compiling counterexamples and sharp
amended statements in `## Formalization Notes`.

## Section-to-Module Mapping

All declarations below live in `namespace Papers.arxiv_1712_08516`.

| Paper section & results | Module | Key Lean declarations |
|:--- |:--- |:--- |
| §2 Free ordered monoid, cones, poset classes & §4 rules | `Papers/arxiv_1712_08516/Defs.lean` | `FreeOrderedMonoid`, `FreeOrderedMonoid.liftOrderMonoidEquiv`, `FreeOrderedMonoid.macNeilleUpperClosure`, `FreeOrderedMonoid.IsMacNeilleClosedUpper`, `FreeOrderedMonoid.dedekindCutOrderIsoClosedUpper`, `FreeOrderedMonoid.syntacticClosure`, `SignAlphabet`, `ThreeLetterVPoset` |
| §1 example & §2 Lemma 2.1, Proposition 2.2 | `Papers/arxiv_1712_08516/Completion.lean` | `FreeOrderedMonoid.lowerBounds_mul`, `FreeOrderedMonoid.upperBounds_mul`, `FreeOrderedMonoid.macNeilleUpperClosure_mul`, `FreeOrderedMonoid.dmClosure_mul`, `FreeOrderedMonoid.mul_iInter_of_isMacNeilleClosedUpper`, `FreeOrderedMonoid.mul_closedUnion_of_isMacNeilleClosedUpper`, `FreeOrderedMonoid.eq_univ_of_isMacNeilleClosedUpper_of_triple_mem` |
| §3 Theorem 3.1, Lemmas 3.2–3.3, Theorem 3.4 | `Papers/arxiv_1712_08516/ClosedLowerSets.lean` | `FreeOrderedMonoid.instWellQuasiOrderedLE`, `wellFoundedLT_subtype_isFGLowerSet`, `FreeOrderedMonoid.wellFoundedLT_and_closedLower_isFGLowerSet_iff`, `FreeOrderedMonoid.forall_isNonemptyFGLowerSet_isNormalCut_iff`, `FreeOrderedMonoid.closedLower_characterization_iff` |
| §4 Lemmas 4.1–4.3 | `Papers/arxiv_1712_08516/SyntacticRules.lean` | `FreeOrderedMonoid.IsMacNeilleClosedUpper.isSyntacticallyStable`, `FreeOrderedMonoid.forall_areIncomparable_exists_isGLB_iff_isConditionalMeetSemilattice`, `FreeOrderedMonoid.isSyntacticallyStable_iff_isCompoundStable`, `FreeOrderedMonoid.IsSyntacticallyStable.mul` |
| §4 Theorem 4.4 | `Papers/arxiv_1712_08516/MainTheorem.lean` | `FreeOrderedMonoid.macNeilleUpperClosure_eq_syntacticClosure`, `FreeOrderedMonoid.isMacNeilleClosedUpper_iff_isSyntacticallyStable` |
| §4 Corollary 4.5, Conjecture 4.6 & §5 Final remark | `Papers/arxiv_1712_08516/SpecialAlphabets.lean` | `FreeOrderedMonoid.nonempty_lattice_iff_closedUpper_reduction_permutation_meet`, `FreeOrderedMonoid.isDualForestPoset_iff_closedUpper_cancellation_reduction_permutation`, `FreeOrderedMonoid.isDisjointUnionOfChains_iff_closedUpper_cancellation_reduction`, `FreeOrderedMonoid.total_le_iff_closedUpper_reduction`, `FreeOrderedMonoid.isAntichain_univ_iff_closedUpper_cancellation`, `FreeOrderedMonoid.BandeltPouzetConjecture`, `FreeOrderedMonoid.isMacNeilleClosedUpper_signAlphabet_iff`, `FreeOrderedMonoid.diamondSumBool_complete_rule_irredundancy` |
