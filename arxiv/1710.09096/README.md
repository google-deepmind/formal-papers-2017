# Perfect Quantum State Transfer on the Johnson Scheme (`arXiv:1710.09096v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

> Bahman Ahmadi, M. H. Shirdareh Haghighi, and Ahmad Mokhtar,
> *Perfect quantum state transfer on the Johnson scheme*,
> `arXiv:1710.09096v2` (`main.tex`),
> *Linear Algebra and its Applications*, DOI: `10.1016/j.laa.2019.09.021`.

## Formalization Notes

Two minor formalization notes in `main.tex` (`arXiv:1710.09096v2`) are
recorded below together with their exact source locations, counterexamples under the paper's
standing assumptions, compiling Lean counterexamples, and sharp amended theorems.

---

### Note 1: Clarified Positivity Condition $k \ge 1$ in Corollary 3.2 and Theorem 3.3

1. **Source location**: `main.tex` (`arXiv:1710.09096v2`), Section 3,
   Corollary 3.2 (lines 256–261) and Theorem 3.3 (lines 266–268), under the standing assumption
   $n \ge 2k$ (line 204):
   - Corollary 3.2: *"The Kneser graph $K(n,k)$ admits PST if and only if $n = 2k$."*
   - Theorem 3.3: *"There is PST in the class $J(n,k,i)$ of the Johnson scheme $J(n,k)$ if and
     only if $n = 2k$ and $i = 0$."*
2. **Counterexample**: Take $n = 0$, $k = 0$, and $i = 0$ (modeled on $V = \mathrm{Fin}\ 0$). All
   standing and right-hand-side conditions hold ($n \ge 2k$, $0 \le i \le k$, $n = 2k$, and
   $i = 0$). However, the vertex set of $K(0, 0) = J(0, 0, 0)$ consists of all $0$-element subsets
   of $\varnothing$, which has cardinality $\binom{0}{0} = 1$ (a single isolated vertex
   $\varnothing$). Perfect state transfer requires two distinct vertices $u \ne v$ (cf. Theorem
   2.2, line 159, where $\mathcal{H}(\tau) = \lambda T$ for a fixed-point-free involution $T$,
   forcing an even number of vertices; and line 260, where the proof writes
   $K(2k, k) \cong \frac{1}{2}\binom{2k}{k} K_2$, which fails at $k = 0$ since $\binom{0}{0} = 1$
   is odd). Consequently, $K(0, 0) = J(0, 0, 0)$ does not admit PST.
3. **Compiling Lean counterexamples** (`Papers/arxiv_1710_09096/MainTheorem.lean`):
   - `Papers.arxiv_1710_09096.not_exists_hasPerfectStateTransfer_kneserGraph_fin_zero`
   - `Papers.arxiv_1710_09096.not_forall_kneserGraph_pst_iff_card_eq_two_mul`
   - `Papers.arxiv_1710_09096.not_exists_hasPerfectStateTransfer_generalizedJohnsonGraph_fin_zero`
   - `Papers.arxiv_1710_09096.not_forall_generalizedJohnsonGraph_pst_iff_card_eq_two_mul`
4. **Sharp amended theorems** (`Papers/arxiv_1710_09096/MainTheorem.lean`):
   - `Papers.arxiv_1710_09096.exists_hasPerfectStateTransfer_kneserGraph_iff` (assuming `1 ≤ k`,
     PST holds on `kneserGraph V k` iff `Fintype.card V = 2 * k`) and
     `Papers.arxiv_1710_09096.exists_hasPerfectStateTransfer_kneserGraph_iff_unconditional`
     (unconditionally across all `k : ℕ`, PST holds iff `Fintype.card V = 2 * k ∧ 1 ≤ k`).
   - `Papers.arxiv_1710_09096.exists_hasPerfectStateTransfer_generalizedJohnsonGraph_iff`
     (assuming `1 ≤ k`, PST holds on `generalizedJohnsonGraph V k i` iff
     `Fintype.card V = 2 * k ∧ i = 0`),
     `Papers.arxiv_1710_09096.exists_hasPerfectStateTransfer_generalizedJohnsonGraph_iff_unconditional`
     (unconditionally across all `k i : ℕ`, PST holds iff `Fintype.card V = 2 * k ∧ 1 ≤ k ∧ i = 0`),
     and `Papers.arxiv_1710_09096.hasPerfectStateTransfer_generalizedJohnsonGraph_iff`
     (vertex-pair characterization for `1 ≤ k`).

---

### Note 2: Typographical Conclusion $u = w$ Instead of $v = w$ in Proposition 4.2

1. **Source location**: `main.tex` (`arXiv:1710.09096v2`), Section 4,
   Proposition 4.2 (lines 529–531):
   - *"If there is PST in a graph $X$ from $u$ to $v$ and also from $u$ to $w$, then $u = w$."*
2. **Counterexample**: The conclusion contains a typographical slip writing $u = w$ in place of
   Kay's monogamy conclusion $v = w$ (the authors immediately invoke Proposition 4.2 on line 544 to
   deduce a contradiction from PST from $u$ to $v$ and from $u$ to $w$ with $w \ne v$). Whenever a
   graph $X$ admits PST from $u$ to $v$, we have $u \ne v$; setting $w = v$ satisfies both
   hypotheses while $u \ne w$. Concretely, on $X = P_2 \cong K_2$ (`SimpleGraph.pathGraph 2`) with
   $u = 0$ and $v = w = 1$, PST occurs from $0$ to $1$ at time $\tau = \pi/2$, yet $0 \ne 1$.
3. **Compiling Lean counterexamples** (`Papers/arxiv_1710_09096/ClassUnions.lean`):
   - `Papers.arxiv_1710_09096.not_source_eq_target_of_pst_pathGraph_two`
   - `Papers.arxiv_1710_09096.not_forall_source_eq_of_hasPerfectStateTransfer`
4. **Sharp amended theorem** (`Papers/arxiv_1710_09096/ClassUnions.lean`):
   - `Papers.arxiv_1710_09096.target_eq_of_hasPerfectStateTransfer`:
     `X.HasPerfectStateTransfer u v → X.HasPerfectStateTransfer u w → v = w`.

## Shared `PaperLib` Foundations

- `PaperLib.Combinatorics.SimpleGraph.GeneralizedJohnson`: generalized Johnson graphs
  `SimpleGraph.generalizedJohnsonGraph`, boundary identifications with Kneser and Johnson graphs,
  functorial isomorphisms `SimpleGraph.generalizedJohnsonGraphIso`, and complement duality
  `SimpleGraph.generalizedJohnsonGraphComplIso`.
- `PaperLib.Combinatorics.AssociationScheme.JohnsonScheme`: vertex-transitivity of single
  classes and unions, regularity and connectedness ($2k - |V| < i < k$), middle-slice Kneser PST at
  $\tau = \pi/2$, the symmetric Johnson association scheme `AssociationScheme.johnsonSchemeAdj`
  ($2k \le |V|$), Delsarte–Wilson harmonic primitive idempotents
  `AssociationScheme.johnsonSchemeIdempotent`, and closed-form Eberlein eigenvalues
  `AssociationScheme.eberleinEigenvalue`.
- `PaperLib.Combinatorics.SpectralGraph.SchemeStateTransfer`: algebraic integrality of graph
  eigenvalues, Godsil's periodicity criterion, Kay's monogamy theorem, automorphism stabilizer
  rigidity, complete-graph PST characterization, regular complement PST, vertex-transitive
  involution transition matrices, and the Coutinho–Godsil–Guo–Vanhove theorems on PST in symmetric
  association schemes.

## Paper Modules (`namespace Papers.arxiv_1710_09096`)

| Module | Scope (`main.tex`) | Highlights |
|:--- |:--- |:--- |
| `Papers.arxiv_1710_09096.Background` | Sections 1–2 (Section 1 through Corollary 2.8) | Idempotent sign sets $(\mathcal{I}_T^+, \mathcal{I}_T^-)$, $\alpha_X = \gcd_j(\lambda_0 - \lambda_j)$ (Eq. (2)), reciprocity $q_j(i)/m_j = p_i(j)/v_i$ (Proposition 2.1), eigenvalue integrality, CGGV & vertex-transitive obstructions (Theorems 2.2–2.4), $K_2$ PST (Corollary 2.5), connectedness of $J(V, k, i)$ (Lemma 2.7), and periodicity of all generalized Johnson graphs (Theorem 2.6, Corollary 2.8) |
| `Papers.arxiv_1710_09096.LucasBinomial` | Section 3 part 1 (Lemma 3.4 through Eq. (11)) | Guarded `signedChoose`, middle-slice eigenvalue evaluations & scheme/spectrum connections (Lemma 3.4, Eqs. (4)–(10)), base-$p$ Lucas theorem & binary digit dominance `BinaryDigitLe` (Theorems 3.7–3.8, Corollary 3.9, Lemma 3.10), $\lambda_i - \lambda_{i+1} \equiv 2 \pmod{4}$ (Lemma 3.11 core step), triple binomial parity (Lemma 3.13), and Vandermonde convolution (Eq. (11)) |
| `Papers.arxiv_1710_09096.BinomialEigenvalues` | Section 3 part 2 (Lemmas 3.14–3.16) | Restricted even-index binomial square-sum parity (Lemma 3.14) and modulo-$4$ middle eigenvalue differences for even and odd $k$ (Lemmas 3.15–3.16) |
| `Papers.arxiv_1710_09096.ClassUnions` | Section 4 (Proposition 4.1 through Lemma 4.8) | Complement PST (Proposition 4.1), Kay's monogamy counterexample ($u = w$) + adjusted formulation ($v = w$, Proposition 4.2), automorphism & $K_n$ obstructions (Proposition 4.3, Corollary 4.4), complementarity $B = V \setminus A$ and $|V| = 2k$ on unions (Lemma 4.5, Corollary 4.6), PST at $\pi/2$ on $\bigcup_{i=1}^{k-1} J(2k, k, i)$ when $4 \mid \binom{2k}{k}$ (Corollary 4.7), concrete $20$-vertex $J(6, 3, 1) \cup J(6, 3, 2)$ witness, and union permutation transition matrix (Lemma 4.8) |
| `Papers.arxiv_1710_09096.MainTheorem` | Section 3 main classification (Proposition 3.1 through Lemma 3.17) | Valency-$1$ proof of $|V| = 2k$ (Proposition 3.1), harmonic parity of $\mathcal{I}_T^\pm$ (Proposition 3.5), elimination of all $1 \le i < k$ classes (Lemmas 3.6, 3.11–3.12, 3.17), and $k = 0$ counterexamples + sharp `1 ≤ k` / unconditional / vertex-pair characterizations of PST on $K(V, k)$ and $J(V, k, i)$ (Corollary 3.2, Theorem 3.3) |
| `Papers.arxiv_1710_09096.UnionClassification` | Section 4 scheme-union classifications (lines 574–590) | Complete classifications of PST across all class unions in $J(4, 2)$ ($S = \{0\}$) and $J(6, 3)$ ($S = \{0\}$ or $S = \{1, 2\}$), including algebraic $2$-adic elimination of $T \cup R_1$ and $T \cup R_2$ |

## Intended-Domain Witnesses

- **Single-class positive PST ($K(4, 2)$)**: `SimpleGraph.hasPerfectStateTransferAt_kneserGraph_fin_four_two`
  exhibits PST at $\tau = \pi/2$ on the $6$-vertex Kneser graph $K(\mathrm{Fin}\ 4, 2)$.
- **Complete union classification on $J(4, 2)$**:
  `Papers.arxiv_1710_09096.exists_hasPerfectStateTransfer_sup_fin_four_two_iff` proves that
  among all subsets $S \subseteq \{0, 1\}$, $\bigcup_{i \in S} J(\mathrm{Fin}\ 4, 2, i)$ admits PST
  if and only if $S = \{0\}$.
- **Complete union classification on $J(6, 3)$ ($20$ vertices)**:
  `Papers.arxiv_1710_09096.hasPerfectStateTransferAt_sup_fin_six_three` verifies Corollary 4.7 on
  $V = \mathrm{Fin}\ 6$, $k = 3$ ($\binom{6}{3} = 20$, divisible by $4$), establishing PST from
  $\{0, 1, 2\}$ to $\{3, 4, 5\}$ at $\tau = \pi/2$, while
  `Papers.arxiv_1710_09096.exists_hasPerfectStateTransfer_sup_fin_six_three_iff` proves that
  across all $8$ subsets $S \subseteq \{0, 1, 2\}$, PST holds if and only if $S = \{0\}$ or
  $S = \{1, 2\}$.

## Source & Attribution

- **Title**: *Perfect quantum state transfer on the Johnson scheme*
- **Author(s)**: Bahman Ahmadi, M. H. Shirdareh Haghighi, Ahmad Mokhtar
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1710.09096v2 (`arXiv:1710.09096v2`); DOI: https://doi.org/10.1016/j.laa.2019.09.021; *Linear Algebra and its Applications*
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
