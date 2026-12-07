# A Mathematical Proof for the Existence of a Possible Source for Dark Energy (`arXiv:1704.04430`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

`sorry`-free Lean 4 (`v4.36.0`) formalization of Issa Mohamadi, *A mathematical proof for the
existence of a possible source for dark energy* (`arXiv:1704.04430`, `math.FA`, `2017-04-08`,
updated `2017-11-10`).

## Formalization Notes

Compiled source audited: `dark_energy_2.tex` (Issa Mohamadi, *A
mathematical proof for the existence of a possible source for dark energy*, `arXiv:1704.04430`,
`2017-04-08`, updated `2017-11-10`).

### Statement Discrepancies and Formalization Repairs

1. **Section 2, Theorem 2.3 (`dark_energy_2.tex`, lines 103–122)**:
   - **Compiled statement and inductive argument**: For a nonempty compact convex set
     $C \subseteq \mathbb{R}^m$ ($m \in \mathbb{N}$) and a sequence of convex, compact-valued,
     upper semicontinuous correspondences $T_{t_n} : C_{t_{n-1}} \to 2^{\mathbb{R}^m}$ satisfying
     $C_{t_{n-1}} \subset T_{t_n}(C_{t_{n-1}})$ ($C_{t_0} = C$, $C_{t_n} = T_{t_n}(C_{t_{n-1}})$),
     Condition (1) ($\delta(y) = f_n(\delta(x), V(T_{t_n}(x)), d(x, T_{t_n}(x)))$ for all
     $x \in C_{t_{n-1}}$ and $y \in T_{t_n}(x)$, with $f_n \ge 0$ decreasing in volume $V$ and
     displacement $d$), and Condition (2) ($T_{t_n}(x) \cap T_{t_n}(y) = \emptyset$ for $x \neq y$),
     the proof sets $F_n = \bigcap_{i=1}^n \mathrm{Fix}(T_{t_i})$ and argues that:
     1. $d(x, T_{t_i}(x)) = 0$ on $F_{n-1}$ implies via Condition (1) that $F_{n-1}$ has strictly
        higher density than $C_{t_{n-1}} \setminus F_{n-1}$;
     2. if $x \in T_{t_n}(y)$ for $x \in F_{n-1}$ and $y \in C_{t_{n-1}} \setminus F_{n-1}$, then
        $\delta(y) > \delta(x)$ contradicts step (1), yielding $F_{n-1} \subseteq T_{t_n}(F_{n-1})$;
     3. Theorem 2.2 then implies $F_n \neq \emptyset$ for all $n$ and hence
        $F = \bigcap_{n=1}^\infty F_n \neq \emptyset$ is a nonempty compact convex higher-density
        subset.
   - **Discrepancy analysis**: Several independent hypotheses are implicitly used in this argument
     beyond Conditions (1)–(2):
     - **Dissipativity ($f_n(u, v, w) \le u$)**: Decreasing dependence of $f_n(u, v, w)$ in $v$ and
       $w$ for fixed $u$ does not imply $f_n(u, v, w) \le u$ (for example, $f_n(u, 0, 0)$ may exceed
       $u$, or $f_n$ may amplify density along displaced trajectories while still decreasing in $v$
       and $w$). Without $f_n(u, v, w) \le u$, neither density dominance of stationary points nor
       outward invariance of maximum-density sets holds.
     - **Shifted expansion centers across stages**: Even under a strictly dissipative law such as
       $g(u, v, w) = \max(u, 0) \exp(-(v + w))$ starting from uniform initial density $\delta_0 = 1$,
       $F_1 = \mathrm{Fix}(T_{t_1})$ maximizes density after stage $1$, yet a second expansion
       $T_{t_2}$ centered away from $F_1$ displaces $F_1$ ($d(x, T_{t_2}(x)) > 0$ on $F_1$) while
       keeping a point of $C_{t_1} \setminus F_1$ stationary at step $2$, yielding
       $F_1 \not\subseteq T_{t_2}(F_1)$ and $F_2 = F_1 \cap \mathrm{Fix}(T_{t_2}) = \emptyset$. For a
       single time-independent density $\delta$ satisfying $\delta(y) = f_n(\delta(x), V, d)$ across
       all stages under a dissipative law, outward invariance holds on the global maximum-density
       locus $\arg\max_{C_{t_n}} \delta$ rather than on arbitrary fixed points of earlier stages.
     - **Existence, positivity, and convexity of the maximum-density locus**: Nonemptiness,
       compactness, and convexity of $\arg\max_{C_{t_n}} \delta$ require upper semicontinuity and
       quasi-concavity (convex superlevel sets) of $\delta$, together with $\sup_C \delta > 0$ so
       that zero-density degeneracy ($\delta \equiv 0$, $f_n \equiv 0$) cannot mask positive
       displacement. Moreover, for points of $\arg\max_C \delta$ to remain fixed across all stages
       rather than dispersing inside multi-point zero-displacement fibers ($x \in T_{t_n}(x)$ with
       $d(x, T_{t_n}(x)) = 0$), stationary fibers must be singletons
       ($x \in T_{t_n}(x) \implies T_{t_n}(x) \subseteq \{x\}$).
   - **Compiling Lean counterexamples** ([`ExpandingEnergySystem.lean`](Papers/arxiv_1704_04430/ExpandingEnergySystem.lean)):
     On the centered unit cube `Papers.«arxiv_1704_04430».euclideanCube m` ($[-1, 1]^m \subseteq \mathbb{R}^m$ for
     every $m > 0$, specialized to $m = 3$ on `Papers.«arxiv_1704_04430».euclideanUnitCube`),
     `Papers.«arxiv_1704_04430».shiftedStretchSeq` defines singleton affine expansions along the first coordinate
     ($x_0 \mapsto 2 x_0$ at steps $0$ and $n + 2$, and $x_0 \mapsto 2 x_0 - 1$ at step $1$). It
     satisfies strict outward expansion $C_n \subsetneq C_{n+1}$
     (`Papers.«arxiv_1704_04430».expandingSystemSet_shiftedStretchSeq_ssubset`), Condition (2)
     (`Papers.«arxiv_1704_04430».disjoint_shiftedStretchSeq`), non-strict monotonicity of $V(T_n(x)) = 0$ with
     respect to $d(x, T_n(x))$ (`Papers.«arxiv_1704_04430».volume_real_shiftedStretchSeq_eq_zero`), and Condition (1)
     under both:
     1. a static smooth positive log-linear density $\delta(x) = \exp(-10 x_0)$
        (`Papers.«arxiv_1704_04430».shiftedStretchDensity`) with strictly positive transfer function
        `Papers.«arxiv_1704_04430».shiftedStretchTransfer` strictly decreasing in both $v$ and $w$
        (`Papers.«arxiv_1704_04430».shiftedStretchDensity_eq_transfer`), and
     2. an evolving positive density sequence (`Papers.«arxiv_1704_04430».shiftedStretchDensitySeq`) from uniform
        initial density $\delta_0 \equiv 1$ under the dissipative law
        $g(u, v, w) = \max(u, 0) \exp(-(v + w))$ (`Papers.«arxiv_1704_04430».dissipativeExpTransfer`,
        `Papers.«arxiv_1704_04430».shiftedStretchDensitySeq_eq_transfer`).

     Nevertheless, $F_1 \not\subseteq T_{t_2}(F_1)$, $F_2 = \emptyset$, and $F = \emptyset$
     (`Papers.«arxiv_1704_04430».not_cumulativeFixedPoints_zero_subset_multivaluedImage_shiftedStretchSeq_one`,
     `Papers.«arxiv_1704_04430».cumulativeFixedPoints_shiftedStretchSeq_one_eq_empty`,
     `Papers.«arxiv_1704_04430».remnantFixedPoints_shiftedStretchSeq_eq_empty`, and 3D specializations
     `Papers.«arxiv_1704_04430».not_cumulativeFixedPoints_zero_subset_euclideanUnitCube`,
     `Papers.«arxiv_1704_04430».cumulativeFixedPoints_one_euclideanUnitCube_eq_empty`,
     `Papers.«arxiv_1704_04430».remnantFixedPoints_euclideanUnitCube_shiftedStretchSeq_eq_empty`), and under the
     static density $0 \in F_1$ has strictly smaller density than $-e_0 \in C_1 \setminus F_1$
     (`Papers.«arxiv_1704_04430».shiftedStretchDensity_zero_lt_neg_single`,
     `Papers.«arxiv_1704_04430».shiftedStretchDensity_dominance_fails_euclideanUnitCube`).
   - **Repaired sharp theorems** ([`ExpandingEnergySystem.lean`](Papers/arxiv_1704_04430/ExpandingEnergySystem.lean)):
     - `Papers.«arxiv_1704_04430».exists_highDensityFixedPoints_of_dissipative`: under dissipative transfer
       ($f_n(u, v, w) \le u$ and $f_n(u, v, w) < f_n(u, v, 0)$ for $u > 0, w > 0$) and upper
       semicontinuous quasi-concave $\delta$ with $\delta \ge 0$ on $C$ and $\sup_C \delta > 0$
       (dropping Condition (2)), at every stage $n$ the maximum-density locus
       $H_n = \mathrm{maxDensityLocus}(C_n, \delta)$ satisfies $H_n \subseteq T_n(H_n)$, is disjoint
       from $T_n(x)$ for every $x \in C_n \setminus \mathrm{Fix}_{C_n}(T_n)$, and meets
       $\mathrm{Fix}_{C_n}(T_n)$ in a nonempty compact convex high-density fixed-point set strictly
       dominating $C_n \setminus H_n$.
     - `Papers.«arxiv_1704_04430».remnantFixedPoints_nonempty_of_dissipative`: adding stationary non-dispersion
       ($x \in T_n(x) \implies T_n(x) \subseteq \{x\}$ on $C_n$), $\mathrm{maxDensityLocus}(C, \delta)$
       is contained in `Papers.«arxiv_1704_04430».remnantFixedPoints C T`, so every cumulative locus $F_n$ and the
       infinite remnant locus $F = \bigcap_n F_n$ are nonempty, compact, and convex, with strict
       density dominance over $(\bigcup_n C_n) \setminus F$.
     - `Papers.«arxiv_1704_04430».exists_highDensityFixedPoints_of_highEnergySubregion`: formalizes the localization
       remark (`line 125`) on a high-energy superlevel subregion $\{x \in C_n \mid \theta \le \delta(x)\}$.
     - Joint three-dimensional non-vacuity on `Papers.«arxiv_1704_04430».euclideanUnitCube` with strict expansion
       $C_n \subsetneq C_{n+1}$ and Condition (2) is verified by `Papers.«arxiv_1704_04430».factorialStretchSeq`,
       `Papers.«arxiv_1704_04430».gaussianEnergyDensity`, and `Papers.«arxiv_1704_04430».dissipativeGaussianLaw`
       (`Papers.«arxiv_1704_04430».highDensityFixedPoints_factorialStretchSeq`,
       `Papers.«arxiv_1704_04430».remnantFixedPoints_factorialStretchSeq_nonempty`,
       `Papers.«arxiv_1704_04430».remnantFixedPoints_factorialStretchSeq_eq_singleton_zero`).

### Minor Typographical Notes in Source Prose

The following minor notation slips in `dark_energy_2.tex` do not
affect the mathematical statements and are resolved directly in the formalization:

- **Section 1 (line 70)**: writes $T(y) \in V$ for $T(y) \subseteq V$ in the definition of upper
  semicontinuity (cf. line 79, $T(p) \subseteq V$).
- **Section 2, Proof of Theorem 2.2 (line 91)**: writes $V = \{y \in U_0 : S(x)\text{ is nonempty}\}$
  for $\{y \in U_0 : S(y)\text{ is nonempty}\}$ (`Papers.«arxiv_1704_04430».effectiveDomainOn`) and
  $\{x_0\} \subseteq T\{x_0\}$ for $\{x_0\} \subseteq T(\{x_0\})$.
- **Section 2, Proof of Theorem 2.3 (lines 115–119)**: writes $C_0$, $C_{n-1}$, $\mathbb{R}^n$, and
  $T(t_n)$ for $C_{t_0}$, $C_{t_{n-1}}$, $\mathbb{R}^m$, and $T_{t_n}$.

## Source & Attribution

- **Title**: A mathematical proof for the existence of a possible source for dark energy
- **Author**: Issa Mohamadi
- **Copyright / Public-Domain Dedication**: Dedicated to the public domain by Issa Mohamadi (2017)
  under Creative Commons CC0 1.0 Universal
- **Source**: <https://arxiv.org/abs/1704.04430> (`arXiv:1704.04430v4`, `math.FA`, `2017-04-08`,
  updated `2017-11-10`; staged at `dark_energy_2.tex`).
- **Source Paper License**: Creative Commons CC0 1.0 Universal (CC0 1.0) Public Domain Dedication,
  <https://creativecommons.org/publicdomain/zero/1.0/> (legal code:
  <https://creativecommons.org/publicdomain/zero/1.0/legalcode>)
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided as-is,
  without warranties or representations of any kind (see Section 4(b) of CC0 1.0,
  <https://creativecommons.org/publicdomain/zero/1.0/legalcode>).
- **Modifications / Adaptation Notice**: This directory (`Papers/arxiv-1704.04430/`, `README.md`,
  `## Formalization Notes`, and `Papers/arxiv-1704.04430.lean`) is an AI-generated Lean 4 formalization adapted
  from the source preprint, translating all mathematical definitions, lemmas, theorems, examples,
  and mathematical remarks into Lean 4, together with positive-dimensional Euclidean counterexamples
  and sharp dissipative repairs for Theorem 2.3 (documented in `## Formalization Notes`). No
  endorsement by or affiliation with the original author is implied.

## Formalization Scope and Module Structure

- **Umbrella module**: [`Papers/arxiv-1704.04430.lean`](Papers/arxiv_1704_04430/)
  (`'Papers.«arxiv-1704.04430»'`, declarations in `namespace Papers.«arxiv_1704_04430»`).
- **Axiom footprint**: Every declaration in `'Papers.«arxiv-1704.04430»'` is proved in Lean with
  standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero extra axioms, zero
  `sorry`s, and no imported `megatheorem`s or open-conjecture hypotheses.
- **Mathematical scope**: Covers every mathematical definition, lemma, theorem, example, and
  mathematical remark in `dark_energy_2.tex` (`lines 1–148` up to
  `\end{document}`):
  1. **Convex multivalued correspondences & outward fixed-point theory** (`Section 1`,
     `Section 2` through `line 98`): set-valued images, subspace open-neighborhood upper
     hemicontinuity, compactness and convexity of multivalued fixed-point sets, downward chain
     intersection commutation (`Lemma 2.1`) and its non-compact counterexample (`lines 81–83`),
     the fixed-point theorem for outward-covering (`C ⊆ T(C)`) convex upper hemicontinuous
     compact-valued correspondences in Hausdorff locally convex real topological vector spaces
     (`Theorem 2.2`, derived via Fan–Glicksberg), partial effective domains (`Remark`, `line 97`),
     an infinite-dimensional Hilbert-cube benchmark in `ℕ → ℝ`, and the three-dimensional symmetric
     diagonal-stretching elastic cube (`Example`, `line 94`).
  2. **Expanding Euclidean energy systems & dissipative high-density remnant fields** (`Section 2`,
     `lines 99–125`): Euclidean fiber infimum distances $d(x, T(x)) = \inf_{y \in T(x)} \|x - y\|$
     and Lebesgue volumes $V(T(x))$, iterated state regions $C_n$, cumulative fixed-point loci $F_n$,
     and infinite remnant loci $F = \bigcap_n \mathrm{Fix}(T_n)$. For `Theorem 2.3` (`lines 103–122`),
     we establish positive-dimensional Euclidean cube counterexamples (`m > 0` and specialized to
     `m = 3`) showing that the literal hypotheses allow $F_2 = \emptyset$ and $F = \emptyset$ under
     both static and evolving dissipative density laws, and prove sharp repaired stagewise,
     cumulative/remnant, and superlevel-localized (`Remark`, `line 125`) high-density fixed-point
     theorems, instantiated jointly on a 3D Gaussian radial-expansion benchmark.
  3. **Informal prose note (`line 124`)**: The first remark after `Theorem 2.3` (`line 124`) offers
     speculative cosmological interpretation regarding the early universe, dark matter, and the
     cosmic microwave background rather than a mathematical statement, and is left unformalized
     accordingly.

| Module | Source section (`dark_energy_2.tex`) | Key Lean declarations |
|:--- |:--- |:--- |
| [`ConvexFixedPoint.lean`](Papers/arxiv_1704_04430/ConvexFixedPoint.lean) | Section 1 (`lines 70–71`); Section 2, Lemma 2.1, Theorem 2.2, Examples & Remark (`lines 76–98`) | `Papers.«arxiv_1704_04430».multivaluedImage`, `Papers.«arxiv_1704_04430».upperHemicontinuousOn_iff_subspace_open_nhds`, `Papers.«arxiv_1704_04430».multivaluedFixedPoints`, `Papers.«arxiv_1704_04430».IsConvexMultivaluedOn`, `Papers.«arxiv_1704_04430».multivaluedImage_iInter_eq_of_directed`, `Papers.«arxiv_1704_04430».multivaluedImage_iInter_eq_of_isChain`, `Papers.«arxiv_1704_04430».tailIntervalMap`, `Papers.«arxiv_1704_04430».halfOpenHarmonicSet`, `Papers.«arxiv_1704_04430».multivaluedImage_iInter_ne_halfOpenHarmonicSet`, `Papers.«arxiv_1704_04430».effectiveDomainOn`, `Papers.«arxiv_1704_04430».exists_fixedPt_of_subset_multivaluedImage`, `Papers.«arxiv_1704_04430».exists_isKakutaniFixedPtOn_of_subset_multivaluedImage`, `Papers.«arxiv_1704_04430».hilbertCube`, `Papers.«arxiv_1704_04430».hilbertCubeOutwardMap`, `Papers.«arxiv_1704_04430».euclideanUnitCube`, `Papers.«arxiv_1704_04430».elasticCubeDiagonalMap`, `Papers.«arxiv_1704_04430».exists_fixedPt_elasticCubeDiagonalMap` |
| [`ExpandingEnergySystem.lean`](Papers/arxiv_1704_04430/ExpandingEnergySystem.lean) | Section 2, Euclidean setup, Theorem 2.3 & localization Remark (`lines 99–122, 125`) | `Papers.«arxiv_1704_04430».infDist_eq_sInf_norm_sub`, `Papers.«arxiv_1704_04430».expandingSystemSet`, `Papers.«arxiv_1704_04430».cumulativeFixedPoints`, `Papers.«arxiv_1704_04430».remnantFixedPoints`, `Papers.«arxiv_1704_04430».euclideanCube`, `Papers.«arxiv_1704_04430».shiftedStretchSeq`, `Papers.«arxiv_1704_04430».not_cumulativeFixedPoints_zero_subset_euclideanUnitCube`, `Papers.«arxiv_1704_04430».remnantFixedPoints_euclideanUnitCube_shiftedStretchSeq_eq_empty`, `Papers.«arxiv_1704_04430».shiftedStretchDensity_dominance_fails_euclideanUnitCube`, `Papers.«arxiv_1704_04430».maxDensityLocus`, `Papers.«arxiv_1704_04430».exists_highDensityFixedPoints_of_dissipative`, `Papers.«arxiv_1704_04430».remnantFixedPoints_nonempty_of_dissipative`, `Papers.«arxiv_1704_04430».exists_highDensityFixedPoints_of_highEnergySubregion`, `Papers.«arxiv_1704_04430».factorialStretchSeq`, `Papers.«arxiv_1704_04430».gaussianEnergyDensity`, `Papers.«arxiv_1704_04430».dissipativeGaussianLaw`, `Papers.«arxiv_1704_04430».highDensityFixedPoints_factorialStretchSeq`, `Papers.«arxiv_1704_04430».remnantFixedPoints_factorialStretchSeq_nonempty` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system PaperLib Papers
lake exe axioms --module 'Papers.«arxiv-1704.04430»'
```
