# On non-Abelian Lie Bracket of Generalized Covariant Hamilton Systems

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gen Wang's paper *"On non-Abelian Lie Bracket of Generalized Covariant Hamilton Systems"* (`arXiv:1711.04629v4`; initial version `arXiv:1711.04629v1` titled *"On the non-Abelian Lie bracket and the generalized covariant Hamilton system"*), developed inside `namespace Papers.arxiv_1711_04629` and exported through [Papers/arxiv_1711_04629.lean](Papers/arxiv_1711_04629/). All proofs are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record the compiled-source statement discrepancies encountered while formalizing Gen Wang's preprint (`arXiv:1711.04629v4`, with cross-references to the overlapping statements in `arXiv:1711.04629v1`), together with the amended Lean statements and compiling coupled counterexamples.

---

### 1. Symplectic Interior Contraction versus Lie Derivative (v4 Section 1.2)

- **Compiled source**: In `v4` Section 1.2, the manuscript writes $i_{X_f^M}\Omega = df \wedge d\chi$, equating the interior contraction of a symplectic two-form $\Omega$ with the non-symplectic vector field $X_f^M = X_f + f X_\chi$ to the two-form $df \wedge d\chi$.
- **Note**: Contraction of a two-form $\sigma$ with a vector field $X_f^M$ yields a smooth **one-form**, namely $\iota_{X_f^M}\sigma = -(df + f\,d\chi)$ (under the convention $\iota_{X_g}\sigma = -dg$). Taking the exterior derivative via Cartan's magic formula $L_{X_f^M}\sigma = d(\iota_{X_f^M}\sigma)$ then yields the smooth **two-form** $L_{X_f^M}\sigma = -(df \wedge d\chi)$.
- **Amended Lean statements**: `interior_nonSymplecticVectorField_symplectic` and `lieDeriv_nonSymplecticVectorField_symplectic` in [Preliminaries.lean](Papers/arxiv_1711_04629/Preliminaries.lean).
- **Counterexample**: `interior_vs_wedge_counterexample` in [Counterexamples.lean](Papers/arxiv_1711_04629/Counterexamples.lean) exhibits on $T^*\mathbb{R}$ with its canonical cotangent symplectic form that for $f = 1$ and $\chi(q, p) = q$, the interior one-form $\iota_{X_1^M}\sigma = -dq$ is nonzero whereas the two-form $df \wedge d\chi = d(1) \wedge dq$ vanishes identically.

---

### 2. Generalized Jacobi Identity for the Generalized Poisson-W Bracket (v4 Section 1.3, Theorem 4 item 3; v1 Section 2, Theorem 2 item 3)

- **Compiled source**: Item 3 of Theorem 4 in `v4` (Theorem 2 in `v1`) states that the generalized Poisson-W bracket $\{f, g\} = \{f, g\}_{\mathrm{GHS}} + f\{\chi, g\}_{\mathrm{GHS}} - g\{\chi, f\}_{\mathrm{GHS}}$ satisfies the cyclic Jacobi identity $\{f, \{g, h\}\} + \{g, \{h, f\}\} + \{h, \{f, g\}\} = 0$ unconditionally for all smooth functions $f, g, h \in C^\infty(M, \mathbb{R})$.
- **Note**: Expanding the cyclic Jacobiator of $\{f, g\} = B(f, g) + f B(\chi, g) - g B(\chi, f)$ for a Poisson bracket $B$ yields the exact identity
  $$\{f, \{g, h\}\} + \{g, \{h, f\}\} + \{h, \{f, g\}\} = B(f, g)\,B(\chi, h) + B(g, h)\,B(\chi, f) + B(h, f)\,B(\chi, g).$$
  This Plücker-type cyclic product vanishes identically whenever $\dim M \le 3$ (because $\dim T_x^* M \le 3 < 4$ forces any four covectors $df_x, dg_x, dh_x, d\chi_x \in T_x^* M$ to be linearly dependent, so the generalized Poisson-W bracket is an algebraic Jacobi bracket on every smooth Poisson manifold of dimension $\le 3$, including two-dimensional Poisson manifolds and three-dimensional Lie–Poisson manifolds such as $\mathfrak{so}(3)^*$), whereas it does not vanish in general on manifolds of dimension $\ge 4$.
- **Amended Lean statements**: `gpwb_jacobiator_eq`, `gpwb_isJacobiBracket_iff`, `gpwb_jacobi_of_finrank_eq_two`, `gpwb_isJacobiBracket_of_finrank_eq_two`, `gpwb_jacobi_of_finrank_le_three`, and `gpwb_isJacobiBracket_of_finrank_le_three` in [PoissonWBracket.lean](Papers/arxiv_1711_04629/PoissonWBracket.lean) (alongside `so3_gpwb_isJacobiBracket` in [Counterexamples.lean](Papers/arxiv_1711_04629/Counterexamples.lean)).
- **Counterexample**: `gpwb_jacobi_dim4_counterexample` in [Counterexamples.lean](Papers/arxiv_1711_04629/Counterexamples.lean) constructs the standard four-dimensional Darboux Poisson bracket on $\mathbb{R}^4$ with coordinates $(q_1, p_1, q_2, p_2)$ and shows that for $\chi = p_2$, $f = q_1$, $g = p_1$, $h = q_2$, the cyclic Jacobiator equals $-1 \neq 0$ and `gpwb` fails `LinearMap.IsJacobiBracket`.

---

### 3. Sign of the Hamiltonian Commutator Difference (v4 Section 1.3)

- **Compiled source**: In `v4` Section 1.3, the manuscript states $[X_f^M, X_g^M]H = [X_f, X_g]H - 2w\,X_f g - \widehat{f}_X(w, \chi, H)(f, g)$, and then rewrites this as $[X_f^M, X_g^M]H - [X_f, X_g]H = 2w\,X_f g + \widehat{f}_X(w, \chi, H)(f, g)$.
- **Note**: Rearranging the first equation gives $[X_f, X_g]H - [X_f^M, X_g^M]H = 2w\,X_f g + \widehat{f}_X(w, \chi, H)(f, g)$, i.e., $[X_f^M, X_g^M]H - [X_f, X_g]H = -\bigl(2w\,X_f g + \widehat{f}_X(w, \chi, H)(f, g)\bigr)$.
- **Amended Lean statements**: `mlieBracket_nonSymplecticVectorField_apply_hamiltonian` and `hamiltonianBracket_sub_eq` in [PoissonWBracket.lean](Papers/arxiv_1711_04629/PoissonWBracket.lean).
- **Counterexample**: `hamiltonianBracket_sign_counterexample` in [Counterexamples.lean](Papers/arxiv_1711_04629/Counterexamples.lean) evaluates both expressions on $\mathbb{R}^2$ with the Darboux Poisson bracket for $\chi = p$, $H = q$, $f = q$, $g = p$, where $[X_f^M, X_g^M]H - [X_f, X_g]H = -(2 + p)$ whereas the rearranged expression in the source is $+(2 + p)$ (evaluating at the origin $(0, 0) \in \mathbb{R}^2$ to $-2 \neq +2$).

---

### 4. Coordinate Partial Derivatives versus Non-Abelian Derivation Frames (v4 Section 2, Claim 1)

- **Compiled source**: Claim 1 in `v4` Section 2 assumes $X_i = \frac{\partial}{\partial x^i}$ on $\mathbb{R}^n$ as a basis of a non-Abelian Lie algebra to obtain nontrivial curvature $F_{ij} = c_{ij}^k D_k$ and Qsu operators $q_i = w_i^k D_k$.
- **Note**: Standard coordinate partial derivatives $\partial_i = \frac{\partial}{\partial x^i}$ on $\mathbb{R}^n$ commute identically ($[\partial_i, \partial_j] = 0$), forcing $c_{ij}^k = 0$, $F_{ij} = [D_i, D_j] = 0$, and $q_i = 0$ for every structural function $\chi$. The non-Abelian identities $F_{ij} = \sum_k c_{ij}^k D_k$ and $q_i = \sum_k w_i^k D_k$ hold instead for general non-commuting derivation frames $\{X_i\}$ satisfying $[X_i, X_j] = \sum_k c_{ij}^k X_k$.
- **Amended Lean statements**: `curvatureOp_eq_sum`, `qsuOp_eq_sum`, `curvatureOp_lineDerivation_eq_zero`, and `qsuOp_lineDerivation_eq_zero` in [NonAbelianGauge.lean](Papers/arxiv_1711_04629/NonAbelianGauge.lean).
- **Counterexample**: `coord_deriv_abelian_counterexample` in [Counterexamples.lean](Papers/arxiv_1711_04629/Counterexamples.lean) proves that coordinate directional derivations on $\mathbb{R}^3$ have identically vanishing commutator, curvature, and Qsu operators, while the smooth Heisenberg frame $(\partial_0, \partial_1 + x_0\partial_2, \partial_2)$ on $\mathbb{R}^3$ satisfies $[X_0, X_1] = X_2 \neq 0$ and $F_{01} \neq 0$.

---

### 5. Sign and Index Conventions in Corollary 3 and Theorem 6 (v4 Section 2)

- **Compiled source**: With $F_k = -D_k H$ and $u_{kj} = D_j F_k - D_k F_j$, Corollary 3 in `v4` Section 2 writes $u_{kj} = c_{kj}^i F_i$, and Theorem 6 (reciprocal force equations) pairs $(F_{ij} H, q_i H)^T$ with $(u_{ji}, t_i)^T$ and equates both to $-(c_{ij}^k, w_i^k)^T F_k$.
- **Note**: Expanding $u_{kj} = D_j(-D_k H) - D_k(-D_j H) = [D_k, D_j] H = F_{kj} H = \sum_i c_{kj}^i D_i H = -\sum_i c_{kj}^i F_i$ gives a minus sign relative to $c_{kj}^i F_i$. Consequently, $(F_{ij} H, q_i H) = (u_{ij}, t_i) = (-u_{ji}, t_i) = (-\sum_k c_{ij}^k F_k, -\sum_k w_i^k F_k)$.
- **Amended Lean statements**: `qsuForceScalar_eq_sum`, `reciprocalCurlForce_eq_curvatureOp`, `reciprocalCurlForce_eq_neg_structureForce`, `reciprocalForce_theorem`, and `reciprocalForce_theorem_skew` in [NonAbelianGauge.lean](Papers/arxiv_1711_04629/NonAbelianGauge.lean).
- **Counterexamples**: `reciprocalForce_unrepaired_counterexample` in [NonAbelianGauge.lean](Papers/arxiv_1711_04629/NonAbelianGauge.lean) and `reciprocalForce_sign_counterexample` in [Counterexamples.lean](Papers/arxiv_1711_04629/Counterexamples.lean) verify on $C^\infty(\mathbb{R}^2, \mathbb{R})$ with the non-Abelian Lie algebra generated by $\partial_x$ and $e^x \partial_y$ that $u_{01} = -c_{01}^1 F_1 \neq c_{01}^1 F_1$ and $F_{01} H = u_{01} \neq u_{10}$.

---

### 6. Dimension Constant and Connection-Velocity Term in Theorem 7 (v4 Section 2; v1 Section 3, Theorem 3)

- **Compiled source**: Theorem 7 in `v4` Section 2 (Theorem 3 in `v1` Section 3) states $D \cdot \frac{\mathcal{D}x}{dt} = \nabla \cdot v + (x \cdot D + 2)w$.
- **Note**: Summing the componentwise expansion $D_l \frac{\mathcal{D}x_k}{dt} = \partial_l \dot{x}_k + A_l \dot{x}_k + x_k D_l w + w\delta_{lk}$ (Equation (3.3) in `v1`) over $l = k \in \{1, \dots, m\}$ in $m$ dimensions gives
  $$\sum_{k=1}^m D_k \frac{\mathcal{D}x_k}{dt} = \sum_{k=1}^m X_k(\dot{x}_k) + \sum_{k=1}^m A_k \dot{x}_k + \sum_{k=1}^m x_k D_k w + m\,w.$$
  In the source proof, the $m$-dimensional trace $\sum_{k=1}^m \delta_{kk} = m$ is treated as $1$ rather than $m$ (yielding $(x \cdot D + 1)w$), and the connection-velocity pairing $A \cdot v = \nabla s \cdot v = \sum_{k=1}^m A_k \dot{x}_k$ is then substituted as $w$ into that $1 \cdot w$ term to produce $(x \cdot D + 2)w$. Consequently, even in dimension $m = 2$ with $A \cdot v = w$, the corrected right-hand side is $\nabla \cdot v + (x \cdot D + 3)w$ rather than $\nabla \cdot v + (x \cdot D + 2)w$ (more generally, $\nabla \cdot v + (x \cdot D + m + 1)w$ when $A \cdot v = w$). For arbitrary velocity derivations without imposing $A \cdot v = w$, the exact identity explicitly retains both $\sum_{k=1}^m A_k \dot{x}_k$ and the $m$-dimensional trace $m\,w$.
- **Amended Lean statements**: `covariantDerivOp_covariantTimeOp_coord`, `sum_covariantDerivOp_covariantTimeOp_coord`, `sum_covariantDerivOp_covariantTimeOp_coord_two`, and `sum_covariantDerivOp_covariantTimeOp_euclidean` in [NonAbelianGauge.lean](Papers/arxiv_1711_04629/NonAbelianGauge.lean).
- **Counterexample**: `covariantDivergence_dim_and_connection_counterexample` in [Counterexamples.lean](Papers/arxiv_1711_04629/Counterexamples.lean) exhibits both discrepancies on coupled Poisson-W manifolds (`dt = nghsTimeDeriv hB χ H`, `w = wDynamics hB χ H`): first on 2D Darboux $(\mathbb{R}^2, \{\cdot,\cdot\}_{\mathrm{Dar}})$ (where $m = 2$, showing that $\sum_k D_k(\mathcal{D}x_k/dt)$ disagrees with $\nabla \cdot v + (x \cdot D + 2)w$ due to the $A \cdot v$ contribution), and second on 3D Lie–Poisson $(\mathbb{R}^3, \{\cdot,\cdot\}_{\mathfrak{so}(3)^*})$ (isolating both the discrepancy against the printed $+2w$ formula and the $3w \neq 2w$ dimension trace).

---

### 7. Anticommutator Force Operator and Divergence Identity in Corollary 4 (v4 Section 2)

- **Compiled source**: Corollary 4 in `v4` Section 2 states $\partial_{kj} W_{jk} = \nabla \cdot v + (x \cdot \widehat{D} + 3)w$ (reducing to $(x \cdot \widehat{D} + 3)w$ when $\nabla \cdot v = 0$), where $\partial_{kj} = D_k F_j + F_j D_k$ and $F_j = -D_j H$.
- **Note**: Acting on any function $g$, the anticommutator operator $\partial_{kj} = D_k \circ M_{F_j} + M_{F_j} \circ D_k$ expands by the Leibniz rule as $\partial_{kj} g = 2 F_j D_k g + (X_k F_j) g$ (carrying a factor of $2$ on $F_j D_k g$ plus $(X_k F_j) g$). Furthermore, when $\dot{x}_k = \sum_j W_{kj} F_j$, expanding $\sum_k D_k(D_t x_k)$ gives $\sum_{k,j} X_k(W_{kj} F_j) + \sum_{k,j} A_k W_{kj} F_j + \sum_k x_k D_k w + m\,w$, which carries the dimension factor $m$ rather than $3$ and retains $\sum_{k,j} A_k W_{kj} F_j$ when $\nabla \cdot v = 0$.
- **Amended Lean statements**: `anticommutatorForceOp_apply_eq`, `sum_covariantDerivOp_of_velocity_eq_mul_force`, and `sum_covariantDerivOp_of_velocity_eq_mul_force_of_div_zero` in [NonAbelianGauge.lean](Papers/arxiv_1711_04629/NonAbelianGauge.lean).
- **Counterexample**: `anticommutatorForce_divergence_counterexample` in [Counterexamples.lean](Papers/arxiv_1711_04629/Counterexamples.lean) constructs a coupled 4D Darboux Poisson-W system (`dt = nghsTimeDeriv hB χ H`, `w = wDynamics hB χ H = 1`, `dt x_k = ∑_j W_{kj} F_j`) where both $\sum_{k,j} \partial_{kj} W_{jk}$ and $\sum_k D_k(D_t x_k)$ differ from $\nabla \cdot v + x \cdot D w + 3w$.

---

### 8. Non-Abelian Coordinate Derivatives and Operator Composition in Theorem 8 (v4 Section 2)

- **Compiled source**: Theorem 8 in `v4` Section 2 writes $[D_i, D_j]\frac{\mathcal{D}}{dt}x^i = c_{ij}^i(\nabla \cdot v + w) + \vartheta_j^k D_k w + w_j^i A_i$ using $X_k(x^i) = \delta_k^i$ alongside $[X_i, X_j] = \sum_k c_{ij}^k X_k$, rewrites $w_j^i A_i$ as $q_j - w_j^i \partial_i$, and deduces the operator identity $[D_i, D_j]\frac{\mathcal{D}}{dt} = F_{ij}\frac{\mathcal{D}}{dt} + w c_{ij}^k \partial_k$ on all smooth functions.
- **Note**:
  1. Combining $[X_i, X_j] = \sum_k c_{ij}^k X_k$ with $X_l(x_k) = \delta_{lk}$ forces $c_{ij}^r = [X_i, X_j](x_r) = X_i(\delta_{jr}) - X_j(\delta_{ir}) = 0$ identically (`structureConstants_eq_zero_of_dual_coords`). On a genuine non-Abelian derivation frame $\{X_i\}$ without $X_l(x_k) = \delta_{lk}$, one has
     $$[D_i, D_j](D_t x_l) = \sum_k c_{ij}^k X_k(dt\,x_l) + \sum_k c_{ij}^k (dt\,x_l) A_k + \sum_k c_{ij}^k w\,X_k(x_l) + \sum_k x_l c_{ij}^k D_k w,$$
     retaining $\sum_k c_{ij}^k w\,X_k(x_l)$, while $q_j - \sum_k w_j^k X_k$ acts on functions as scalar multiplication by $\sum_k w_j^k A_k$ (`qsuOp_sub_sum_derivation_eq_mulLeft`).
  2. By definition (Claim 1 in `v4`), $F_{ij} = [D_i, D_j]$, so $[D_i, D_j] \circ D_t = F_{ij} \circ D_t = \bigl(\sum_k c_{ij}^k D_k\bigr) \circ D_t$ identically on all smooth functions without the additional operator term $+w c_{ij}^k \partial_k$.
- **Amended Lean statements**: `covariantDerivOp_covariantTimeOp_apply`, `curvatureOp_covariantTimeOp_coord`, `curvatureOp_covariantTimeOp_coord_self`, `sum_curvatureOp_covariantTimeOp_coord`, `qsuOp_sub_sum_derivation_eq_mulLeft`, `structureConstants_eq_zero_of_dual_coords`, and `curvatureOp_comp_covariantTimeOp` in [NonAbelianGauge.lean](Papers/arxiv_1711_04629/NonAbelianGauge.lean) (with non-Abelian witness `heisenbergFrame_covariantTimeOp_witness` in [Counterexamples.lean](Papers/arxiv_1711_04629/Counterexamples.lean)).
- **Counterexample**: `curvatureOp_covariantTimeOp_extra_term_counterexample` in [Counterexamples.lean](Papers/arxiv_1711_04629/Counterexamples.lean) instantiates the non-Abelian Heisenberg frame on $(\mathbb{R}^3, \{\cdot,\cdot\}_{\mathfrak{so}(3)^*})$ with coupled `dt = nghsTimeDeriv hB χ H` and `w = wDynamics hB χ H ≠ 0`, disproving both the extra $+w c_{01}^k X_k(f)$ operator term and the dual-coordinate-collapsed formula in Theorem 8.

---

### 9. Curvature Sign in Theorem 9 (Reciprocal Tensor, v4 Section 2)

- **Compiled source**: Theorem 9 in `v4` Section 2 writes $f_{kj} = D_j \overset{\circ}{F}_k - D_k \overset{\circ}{F}_j = u_{jk} + (c_{jk} + L_{kj} + L_{kj}\chi)w$, simplified at $j \neq k$ to $u_{jk} + (L_{kj} + L_{kj}\chi)w$, where $c_{jk} = \xi_{jk} - \xi_{kj}$ and $L_{kj} = p_k \partial_j - p_j \partial_k$.
- **Note**: Expanding $D_j(-D_k H + p_k w) - D_k(-D_j H + p_j w)$ via the Leibniz rule (where $(c_{jk} + L_{kj} + L_{kj}\chi)w$ denotes operator application $c_{jk} w + L_{kj}(w) + (L_{kj}\chi)w$) gives
  $$f_{kj} = F_{kj} H + (X_j p_k - X_k p_j)w + L_{kj}(w) + (L_{kj}\chi)w = u_{kj} + (X_j p_k - X_k p_j)w + L_{kj}(w) + (L_{kj}\chi)w.$$
  Because $F_{kj} H = u_{kj} = -u_{jk}$ (Note 5), substituting Corollary 3's sign-flipped formula $u_{jk} = c_{jk}^i F_i$ reverses the sign of the curvature term from $+u_{kj}$ to $+u_{jk}$ whenever $F_{kj} H \neq 0$, and $(X_j p_k - X_k p_j)w$ vanishes specifically when $X_j p_k = X_k p_j$.
- **Amended Lean statements**: `reciprocalTensor_eq`, `reciprocalTensor_eq_structure`, `reciprocalTensor_eq_curlForce`, `reciprocalTensor_eq_of_comm`, and `reciprocalTensor_skew` in [NonAbelianGauge.lean](Papers/arxiv_1711_04629/NonAbelianGauge.lean).
- **Counterexample**: `reciprocalTensor_sign_counterexample` in [Counterexamples.lean](Papers/arxiv_1711_04629/Counterexamples.lean) constructs a coupled 4D Darboux Poisson-W system on $T^*\mathbb{R}^2 \cong \mathbb{R}^4$ with non-Abelian configuration frame $(X_0, X_1) = (\partial_{q_0}, e^{q_0}\partial_{q_1})$, coupled `dt = nghsTimeDeriv hB χ H` and `w = wDynamics hB χ H = 1`, and smooth momenta satisfying $dt(p_r) = F_r$, where $f_{01}(0) = +1$ whereas both $u_{10} + (X_1 p_0 - X_0 p_1)w + L_{01}(w) + (L_{01}\chi)w$ and $u_{10} + L_{01}(w) + (L_{01}\chi)w$ evaluate at $0$ to $-1 \neq +1$.

## Source & Attribution

- **Title**: *On the non-Abelian Lie bracket and the generalized covariant Hamilton system* (`v4` manuscript title: *On non-Abelian Lie Bracket of Generalized Covariant Hamilton Systems*)
- **Author(s)**: Gen Wang
- **Copyright**: Copyright © 2017 Gen Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1711.04629 (`arXiv:1711.04629v4`, updated 2022-12-15; initial version `v1`, 2017-11-05); arXiv math.GM (2017)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized Source Version**: `arXiv:1711.04629v4` (matching `formalization.yaml`; all overlapping statements from `arXiv:1711.04629v4`—Section 1.1 Definition 1 and Theorem 1, Section 2 Theorem 2 and Definition 4, and Section 3 Theorem 3 with Equation (3.3)—are cross-referenced in `## Formalization Notes` and the overview table below).
- **Mathematical Scope and Repairs**: Every formalizable compiled definition, theorem, lemma, corollary, claim, and equation in `arXiv:1711.04629v4` is formalized using genuine smooth-manifold, cotangent-bundle symplectic, Poisson/Jacobi-algebra, Lie-algebra, and derivation-ring carriers under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Nine compiled-source statement discrepancies are amended in the main theorems and accompanied by compiling coupled counterexamples documented in `## Formalization Notes`.

## Section-to-Module Overview

| Source Section & Results (`arXiv:1711.04629v4`, with `v1` cross-references) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Core definitions across Sections 1–2 (`v4` Definition 1, Lemma 1, Corollaries 1–2, Definition 2 [`v1` Definition 4], Theorems 3–5 [Theorem 4 = `v1` Theorem 2], Claim 1, Corollary 3, Theorems 6–9 [Theorem 7 = `v1` Theorem 3], Corollary 4) | [Defs.lean](Papers/arxiv_1711_04629/Defs.lean) | `IsLieAlgebraDe1`, `structureConstants`, `canonicalCotangentSymplecticForm`, `nonSymplecticVectorField`, `xChiPairing`, `gpwb`, `wDynamics`, `nghsTimeDeriv`, `covariantTimeDeriv`, `fHatOperator`, `fHatPairing`, `covariantTimeOp`, `secondOrderBeta`, `structuralDeriv`, `covariantDerivOp`, `curvatureOp`, `qsuCoeff`, `qsuOp`, `generalizedForce`, `qsuForceScalar`, `reciprocalCurlForce`, `reciprocalStructureForce`, `anticommutatorForceOp`, `angularMomentumDerivOp`, `reciprocalTensor` |
| Section 1.1: Non-Abelian Lie algebra, structure constants, Lie derivatives, and Poincaré's lemma (`v4` Definition 1, Lemma 1, Theorem 1, Theorem 2; `v1` Section 1.1 Definition 1 and Theorem 1) | [Preliminaries.lean](Papers/arxiv_1711_04629/Preliminaries.lean) | `isLieAlgebraDe1_of_lieAlgebra`, `apply_self_eq_zero_of_isLieAlgebraDe1`, `lieRingOfIsLieAlgebraDe1`, `lieAlgebraOfIsLieAlgebraDe1`, `structureConstants_antisymm`, `structureConstants_jacobi`, `structureConstants_eq_zero_of_commute`, `lie_derivation_apply_structuralDeriv`, `lieDeriv_ofFunction_eq`, `lieAlgebroid_tangent_bracket_eq_mlieBracket`, `poincare_ball_lemma`, `poincare_manifold_lemma` |
| Section 1.2 (`v4`): Canonical cotangent symplectic form, GCHS, symplectic realization, conservative force, second-order time invariance, and geodesic equations (Corollaries 1–2; conservative-force Equation (3.2) and second-order equations also appear in `v1` Section 3) | [Preliminaries.lean](Papers/arxiv_1711_04629/Preliminaries.lean) | `isClosed_canonicalCotangentSymplecticForm`, `isSymplectic_canonicalCotangentSymplecticForm`, `canonicalCotangentSymplecticForm_eval₂_apply`, `covariantTimeDeriv_self`, `covariantTimeDeriv_eq_nghs_add_wDynamics`, `covariantTimeDeriv_eq_covariantTimeOp`, `symplectic_nonSymplecticVectorField_pairing`, `interior_nonSymplecticVectorField_symplectic`, `lieDeriv_nonSymplecticVectorField_symplectic`, `generalizedForce_eq`, `gchs_force_pairing`, `gchs_energy_conservation_sum`, `gchs_force_energy_conservation_sum`, `gchs_velocity_force`, `covariantTimeOp_sq_apply`, `covariantTimeDeriv_twice_eq`, `covariantMomentum_eq`, `covariantMomentum_second_order`, `general_geodesic_equations` |
| Section 1.3 (`v4`): Non-symplectic vector fields, generalized Poisson-W bracket, Jacobiator identity, Lie-derivative form, and vector-field commutators (`v4` Definition 2 [`v1` Section 2 Definition 4], Theorem 3, Theorem 4 [`v1` Section 2 Theorem 2], Theorem 5) | [PoissonWBracket.lean](Papers/arxiv_1711_04629/PoissonWBracket.lean) | `nonSymplecticVectorField_add`, `nonSymplecticVectorField_smul`, `nonSymplecticVectorField_one`, `xChiPairing_skew`, `gpwb_eq_ghs_add_xChiPairing`, `gpwb_skew`, `gpwb_bilinear_left`, `gpwb_bilinear_right`, `gpwb_jacobiator_eq`, `gpwb_mul_right`, `gpwb_mul_left`, `gpwb_isJacobiBracket_iff`, `gpwb_mul_left_eq_add_xChiPairing`, `gpwb_eq_zero_iff`, `gpwb_eq_bivectorAt_add_pointwise`, `gpwb_jacobi_of_finrank_eq_two`, `gpwb_isJacobiBracket_of_finrank_eq_two`, `gpwb_jacobi_of_finrank_le_three`, `gpwb_isJacobiBracket_of_finrank_le_three`, `gpwb_eq_vectorFieldDerivation_sub`, `gpwb_eq_lieDeriv_sub`, `lieDeriv_eq_of_gpwb_eq_zero`, `mlieBracket_nonSymplecticVectorField`, `mlieBracket_nonSymplecticVectorField_self`, `mlieBracket_nonSymplecticVectorField_skew`, `mlieBracket_nonSymplecticVectorField_apply_hamiltonian`, `hamiltonianBracket_sub_eq` |
| Section 2 (`v4`): Curvature and Qsu operators, reciprocal force equations, covariant divergence identities, non-Abelian curvature-time identities, and reciprocal tensor decomposition (`v4` Claim 1, Corollary 3, Theorem 6, Theorem 7 [`v1` Section 3 Theorem 3 and Equation (3.3)], Corollary 4, Theorem 8, Theorem 9) | [NonAbelianGauge.lean](Papers/arxiv_1711_04629/NonAbelianGauge.lean) | `curvatureOp_eq_sum`, `qsuOp_eq_sum`, `curvatureOp_skew`, `curvatureOp_eq_zero_of_commute`, `qsuOp_eq_zero_of_commute`, `curvatureOp_lineDerivation_eq_zero`, `qsuOp_lineDerivation_eq_zero`, `qsuForceScalar_eq_sum`, `reciprocalCurlForce_eq_curvatureOp`, `reciprocalCurlForce_eq_neg_structureForce`, `reciprocalCurlForce_skew`, `wDynamics_eq_force_pairing`, `reciprocalForce_theorem`, `reciprocalForce_theorem_skew`, `reciprocalForce_unrepaired_counterexample`, `covariantDerivOp_covariantTimeOp_apply`, `covariantDerivOp_covariantTimeOp_coord`, `sum_covariantDerivOp_covariantTimeOp_coord`, `sum_covariantDerivOp_covariantTimeOp_coord_two`, `sum_covariantDerivOp_covariantTimeOp_euclidean`, `anticommutatorForceOp_apply_eq`, `sum_covariantDerivOp_of_velocity_eq_mul_force`, `sum_covariantDerivOp_of_velocity_eq_mul_force_of_div_zero`, `curvatureOp_covariantTimeOp_coord`, `curvatureOp_covariantTimeOp_coord_self`, `sum_curvatureOp_covariantTimeOp_coord`, `qsuOp_sub_sum_derivation_eq_mulLeft`, `structureConstants_eq_zero_of_dual_coords`, `curvatureOp_comp_covariantTimeOp`, `reciprocalTensor_eq`, `reciprocalTensor_eq_structure`, `reciprocalTensor_eq_curlForce`, `reciprocalTensor_eq_of_comm`, `reciprocalTensor_skew` |
| Joint intended-domain witnesses and coupled counterexamples to source discrepancies | [Counterexamples.lean](Papers/arxiv_1711_04629/Counterexamples.lean) | `heisenberg_isLieAlgebraDe1_and_structureConstants`, `upperUnitriangularGroup_nonAbelian_witness`, `darboux2D_poissonW_witness`, `so3_gpwb_isJacobiBracket`, `heisenbergFrame_gauge_witness`, `heisenbergFrame_covariantTimeOp_witness`, `interior_vs_wedge_counterexample`, `gpwb_jacobi_dim4_counterexample`, `hamiltonianBracket_sign_counterexample`, `coord_deriv_abelian_counterexample`, `reciprocalForce_sign_counterexample`, `covariantDivergence_dim_and_connection_counterexample`, `anticommutatorForce_divergence_counterexample`, `curvatureOp_covariantTimeOp_extra_term_counterexample`, `reciprocalTensor_sign_counterexample` |
