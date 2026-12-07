# Inequalities Related to Symmetrized Harmonic Convex Functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shanhe Wu, Basharat Rehman Ali, Imran Abbas Baloch, and Absar Ul Haq,
*"Inequalities related to Symmetrized Harmonic Convex Functions"* (`arXiv:1711.08051v1`, submitted
2017-11-04).

All definitions, theorems, remarks, corollaries, counterexamples, and non-degenerate witnesses across
Sections 1–4 of `IABBRAAH.tex` are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero custom axioms.

## Formalization Notes

All citations below refer to the compiled LaTeX source `IABBRAAH.tex` of Shanhe Wu, Basharat Rehman
Ali, Imran Abbas Baloch, and Absar Ul Haq, *"Inequalities related to Symmetrized Harmonic Convex
Functions"*, `arXiv:1711.08051v1` (submitted 2017-11-04).

1. **Section 2, inline example $f(x) = -\ln(x)$ (`IABBRAAH.tex`, lines 100–111)**:
   - **Source text**: After verifying on line 98 that $f(x) = -\ln(x)$ is not harmonically convex on
     $(0, \infty)$, lines 104–111 expand $F(x) := f^{\breve{}}(1/x)$ on $[a, b] \subset (0, \infty)$
     as $\frac{1}{2}\ln\bigl(\frac{a + b - abx}{ab}\bigr)$, differentiate to obtain
     $F''(x) = \frac{1}{2}\bigl(\frac{ab}{a + b - abx}\bigr)^2 > 0$, and conclude that $f^{\breve{}}$
     is harmonically convex.
   - **Note**: For $f(x) = -\ln(x)$ and $u \in [b^{-1}, a^{-1}]$, one has
     $f(1/u) = \ln(u)$ and $f(\phi(1/u)) = \ln\bigl(\frac{a + b - abu}{ab}\bigr)$, so
     $F(u) = \frac{1}{2}\ln\bigl(\frac{u(a + b - abu)}{ab}\bigr)$ with
     $F''(u) = -\frac{1}{2}\bigl(u^{-2} + \bigl(\frac{ab}{a + b - abu}\bigr)^2\bigr) < 0$ (and the
     second derivative of $\frac{1}{2}\ln\bigl(\frac{a + b - abu}{ab}\bigr)$ on line 109 also carries
     a minus sign). Consequently, for every $0 < a < b$, $f(x) = -\ln(x)$ is symmetrized harmonically
     concave rather than symmetrized harmonically convex on $[a, b]$.
   - **Counterexample & amended statement**: `symmHarmonicallyConcaveOn_neg_log_Icc` and
     `not_symmHarmonicallyConvexOn_neg_log_Icc` in `SymmetrizedDefs.lean` prove that $x \mapsto -\ln x$
     is symmetrized harmonically concave and not symmetrized harmonically convex on every $[a, b]$
     with $0 < a < b$. The strict class inclusion $HC([a, b]) \subsetneq SHC([a, b])$ stated in
     Eq. (2.3) (line 121) holds for every $a < b$ with $0 \notin [a, b]$, witnessed by the smooth
     antisymmetric cubic $x \mapsto \bigl(x^{-1} - \frac{a + b}{2ab}\bigr)^3$ in
     `harmonicallyConvexOn_ssubset_symmHarmonicallyConvexOn`.

2. **Section 2, Theorem 3, Eq. (2.7) (line 190) and Remark 3 (line 230)**:
   - **Source text**: The middle expression in Theorem 3 (line 190) and Remark 3 (line 230) is
     printed as
     $$\frac{xy}{2(y - x)}\left[\int_x^y \frac{f(t)}{t^2}\,dt
       + \frac{1}{2}\int_{\frac{aby}{(a+b)y - ab}}^{\frac{abx}{(a+b)x - ab}} \frac{f(t)}{t^2}\,dt\right].$$
   - **Note**: In lines 208–209 of the proof of Theorem 3, $\int_x^y \frac{f^{\breve{}}(t)}{t^2}\,dt$
     equals $\frac{1}{2}\int_x^y \frac{f(t)}{t^2}\,dt + \frac{1}{2}\int_{\phi(y)}^{\phi(x)} \frac{f(t)}{t^2}\,dt$.
     Factoring $\frac{1}{2}$ into the prefactor $\frac{xy}{2(y - x)}$ leaves unit weight $1$ (rather
     than $\frac{1}{2}$) on the second integral, matching the analogous expression in Theorem 5
     (line 349). For the constant harmonically convex function $f \equiv 1$ on $[1, 2]$ at $x = 1, y = 2$,
     the left-hand side is $1$ whereas the printed middle expression evaluates to $\frac{3}{4}$.
   - **Counterexamples & amended statements**: Refuted by
     `exists_symmHarmonicallyConvexOn_not_printed_subinterval_bound` and
     `exists_harmonicallyConvexOn_not_printed_subinterval_bound`; repaired in
     `SymmHarmonicallyConvexOn.subinterval_hermiteHadamard_bounds` and
     `HarmonicallyConvexOn.subinterval_symmetrized_bounds` (`BoundsAndProducts.lean`).

3. **Section 2, Remark 2 (`IABBRAAH.tex`, lines 216–224)**:
   - **Source text**: Setting $y = \frac{abx}{(a+b)x - ab}$ in Theorem 3 gives (line 218)
     $$f\!\left(\frac{2ab}{a+b}\right)
       \le \frac{1}{2}\frac{abx}{2ab - (a+b)x}\int_x^{\frac{abx}{(a+b)x - ab}} \frac{f(t)}{t^2}\,dt
       \le \frac{1}{2}\left[f(x) + f\!\left(\frac{abx}{(a+b)x - ab}\right)\right]$$
     for $x \ne \frac{a + b}{2}$, and integrating over $x \in [a, b]$ gives prefactor
     $\frac{1}{2(b - a)}$ in the middle integral (line 222). (Line 216 also cites Eq. (2.6)
     where Theorem 1's integral double inequality, Eq. (2.4), is recovered at $x = a, y = b$.)
   - **Note**: Because $\phi(y) = x$, the two integrals in amended Theorem 3 coincide and sum
     to $2\int_x^{\phi(x)} \frac{f(t)}{t^2}\,dt$, canceling the factor of $2$ in $\frac{xy}{2(y - x)}$;
     moreover $y \ne x$ (equivalently $2ab - (a + b)x \ne 0$) holds if and only if
     $x \ne \frac{2ab}{a + b}$ (the harmonic midpoint, rather than the arithmetic midpoint
     $\frac{a + b}{2}$). For $f \equiv 1$ on $[1, 2]$, both printed middle expressions in lines 218
     (at $x = 1$) and 222 evaluate to $\frac{1}{2} < 1 = f(4/3)$.
   - **Counterexamples & amended statements**: Documented in
     `exists_symmHarmonicallyConvexOn_not_printed_mirror_bounds` and repaired in
     `SymmHarmonicallyConvexOn.mirror_subinterval_bounds` and
     `SymmHarmonicallyConvexOn.integral_mirror_subinterval_bounds` (`BoundsAndProducts.lean`).

4. **Section 3, Theorem 4, Eq. (3.2) (lines 245 and 332)**:
   - **Source text**: The upper product inequality prints the first right-hand term as
     $f\!\left(\frac{2ab}{a+b}\right)\frac{ab}{b - a}\int_a^b \frac{f(t)}{t^2}\,dt$.
   - **Note**: Integrating $\bigl[(1 - \lambda)g(a) + \lambda g(b)\bigr]
     f^{\breve{}}\!\left(\frac{ab}{\lambda a + (1-\lambda)b}\right)$ over $\lambda \in [0, 1]$ on
     line 328 yields $\frac{g(a) + g(b)}{2}\frac{ab}{b - a}\int_a^b \frac{f(t)}{t^2}\,dt$ as already
     established in lines 301–311 of the proof, rather than
     $f\!\left(\frac{2ab}{a+b}\right)\frac{ab}{b - a}\int_a^b \frac{f(t)}{t^2}\,dt$. For $f \equiv 1$
     and $g \equiv 2$ on $[1, 2]$, the left-hand side of Eq. (3.2) equals $2$ whereas the printed
     right-hand side equals $1$.
   - **Counterexample & amended statement**: Refuted by
     `exists_symmHarmonicallyConvexOn_not_printed_product_upper` and repaired in
     `hermiteHadamard_product_upper_of_symmHarmonicallyConvexOn` (`BoundsAndProducts.lean`).

5. **Section 4, Remark 4 (`IABBRAAH.tex`, lines 360–364)**:
   - **Source text**: Specializing Theorem 5 to $y = \frac{abx}{(a+b)x - ab}$ prints a factor of
     $\frac{1}{2}$ on the middle and right terms in line 360 while keeping $\frac{1}{2h(1/2)}$ on the
     left (with $x \ne \frac{a+b}{2}$ on line 361), and prints $\frac{1}{4(b - a)}$ on the middle
     integral in line 364 alongside $\frac{1}{4h(1/2)}$ on the left and $\frac{1}{b - a}$ on the right.
   - **Note**: As in Remark 2, $y \ne x$ requires $x \ne \frac{2ab}{a + b}$, and the two equal
     integrals cancel the factor of $\frac{1}{2}$ in Theorem 5, leaving unhalved coefficients
     $\bigl(\frac{1}{2h(1/2)}, 1, 1\bigr)$ in line 360 and halved coefficients
     $\bigl(\frac{1}{4h(1/2)}, \frac{1}{2(b - a)}, \frac{1}{b - a}\bigr)$ in line 364. For $h = \mathrm{id}$
     and $f \equiv 1$ on $[1, 2]$ at $x = 1$, line 360 reduces to $1 \le \frac{1}{2}$ and line 364
     reduces to $\frac{1}{2} \le \frac{1}{4}$.
   - **Counterexamples & amended statements**: Refuted by
     `exists_symmHarmonicallyHConvexOn_not_printed_h_mirror_bounds` and repaired in
     `SymmHarmonicallyHConvexOn.mirror_subinterval_bounds`,
     `SymmHarmonicallyHConvexOn.integral_mirror_subinterval_bounds`, and
     `SymmHarmonicallyHConvexOn.integral_mirror_subinterval_bounds_halved` (`HConvexity.lean`).

6. **Section 4, Theorem 6, Eq. (4.3) (lines 369 and 383–384)**:
   - **Source text**: The upper bound in Eq. (4.3) is printed as
     $$f^{\breve{}}(x) \le \left[\left(\frac{b(a - x)}{x(a - b)}\right)
       + h\!\left(\frac{a(x - b)}{x(a - b)}\right)\right]\frac{f(a) + f(b)}{2}.$$
   - **Note**: Line 382 applies harmonic $h$-convexity with $h$ on both weights,
     $h\!\left(\frac{b(a - x)}{x(a - b)}\right) f^{\breve{}}(b)
     + h\!\left(\frac{a(x - b)}{x(a - b)}\right) f^{\breve{}}(a)$, and line 402 in the proof of
     Corollary 1 likewise retains $h$ on both terms, whereas line 383 omits $h$ before the first
     term. On $[1, 2]$ with $h(t) = \sqrt{t}$ and the nonnegative symmetrized harmonically $h$-convex
     function $f(x) = \frac{1}{2}\bigl(\sqrt{\frac{2 - x}{x}} + \sqrt{\frac{2x - 2}{x}}\bigr)$ at
     $x = \frac{25}{17}$, one has $f^{\breve{}}(25/17) = \frac{7}{10} = \frac{35}{50}$, whereas the
     printed upper bound evaluates to $\frac{31}{50}$.
   - **Counterexample & amended statement**: Refuted by
     `exists_symmHarmonicallyHConvexOn_not_printed_h_pointwise_upper` and repaired in
     `SymmHarmonicallyHConvexOn.pointwise_bounds` (`HConvexity.lean`).

7. **Section 4, Corollary 1, Eq. (4.4) (lines 392 and 405)**:
   - **Source text**: Changing variables via $t = \frac{abs}{(a + b)s - ab}$ on line 405 rewrites
     $\int_a^b h\!\left(\frac{a(t - b)}{t(a - b)}\right) w(t)\,dt$ as
     $\int_a^b h\!\left(\frac{b(a - s)}{s(a - b)}\right) w\!\left(\frac{abs}{(a + b)s - ab}\right) ds$
     without the Jacobian factor $\left|\frac{dt}{ds}\right| = \frac{a^2 b^2}{((a + b)s - ab)^2}$.
   - **Note**: For $h = \mathrm{id}$, $f \equiv 1$, and the smooth nonnegative weight
     $w(t) = t(t - 1)^2$ on $[1, 30]$, the middle integral in Eq. (4.4) equals $\frac{2219399}{12}$,
     which strictly exceeds the printed Jacobian-free right-hand side. Including the Jacobian factor
     $\frac{a^2 b^2}{((a + b)t - ab)^2}$ on $w(\phi(t))$ (equivalently keeping the two-weight form
     Eq. (4.5) on line 402) restores the inequality.
   - **Counterexample & amended statements**: Refuted by
     `exists_symmHarmonicallyHConvexOn_not_printed_weighted_upper` and repaired in
     `SymmHarmonicallyHConvexOn.weighted_integral_bounds`,
     `SymmHarmonicallyHConvexOn.weighted_integral_bounds_two_weights`, and
     `SymmHarmonicallyHConvexOn.weighted_integral_bounds_of_bddAbove` (`HConvexity.lean`).

## Source & Attribution

- **Title**: *Inequalities related to Symmetrized Harmonic Convex Functions*
- **Author(s)**: Shanhe Wu, Basharat Rehman Ali, Imran Abbas Baloch, Absar Ul Haq
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1711.08051 (`arXiv:1711.08051v1`, `IABBRAAH.tex`); arXiv math.CA (2017)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview and Module Map

Given a compact real interval $[a, b] \subset \mathbb{R} \setminus \{0\}$, the harmonic mirror
involution
$$\phi_{a,b}(t) = \frac{abt}{(a + b)t - ab}, \qquad \phi_{a,b}(t)^{-1} = a^{-1} + b^{-1} - t^{-1},$$
induces the symmetrical transform $f^{\breve{}}(t) = \frac{1}{2}\bigl(f(t) + f(\phi_{a,b}(t))\bigr)$
and anti-symmetrical transform $f^{\tilde{}}(t) = \frac{1}{2}\bigl(f(t) - f(\phi_{a,b}(t))\bigr)$.
A function $f : \mathbb{R} \to \mathbb{R}$ is *symmetrized harmonically convex* on $[a, b]$ if
$f^{\breve{}}$ is harmonically convex on $[a, b]$ (`HarmonicallyConvexOn` in
`Papers.arxiv_1711_08051.HarmonicConvex`). Because every antisymmetric perturbation cancels in
$f^{\breve{}}$ and $\int_a^b \frac{f^{\breve{}}(t)}{t^2}\,dt = \int_a^b \frac{f(t)}{t^2}\,dt$,
İşcan's harmonic Hermite–Hadamard inequalities extend strictly beyond harmonically convex functions.

| Source section (`IABBRAAH.tex`) | Module | Highlights |
|:--- |:--- |:--- |
| Preliminaries (Section 1) | `Papers/arxiv_1711_08051/HarmonicConvex.lean` | Self-contained classical Hermite–Hadamard double inequality, `HarmonicallyConvexOn` and `HarmonicallyConcaveOn`, reciprocal inversion duality on positive and negative intervals, reciprocal Jacobian integral identity, and İşcan's harmonic Hermite–Hadamard bounds. |
| Section 1 & Section 2 through Theorem 1 (lines 66–142) | `Papers/arxiv_1711_08051/SymmetrizedDefs.lean` | Classical and harmonic Hermite–Hadamard inequalities for $a \ne b$, automatic continuity/boundedness/integrability of harmonically convex functions, `harmonicMirror` Jacobian formulas, `symmHarmonicTransform` and `antiSymmHarmonicTransform` over real modules, strict inclusion $HC([a, b]) \subsetneq SHC([a, b])$, harmonic $p$-convexity (Definition 2), and Theorem 1 (`SymmHarmonicallyConvexOn.hermiteHadamard_bounds`). |
| Section 2 (lines 143–233) & Section 3 (lines 234–335) | `Papers/arxiv_1711_08051/BoundsAndProducts.lean` | Pointwise bounds (Theorem 2), extremal characterizations via `IsLeast`/`IsGreatest` and `sInf`/`sSup` (Remark 1), subinterval and mirror Hermite–Hadamard refinements (Theorem 3, Remarks 2–3), bilinear product inequalities for a harmonically convex/concave function paired with a symmetrized harmonically convex/concave function (Theorem 4), and joint non-degenerate witness `exists_nonHarmonicallyConvex_joint_witness_sections2_3`. |
| Section 4 (lines 336–409) | `Papers/arxiv_1711_08051/HConvexity.lean` | Harmonic and symmetrized harmonic $h$-convexity and $(p, h)$-convexity (Definitions 3–4), subinterval and full-interval Hermite–Hadamard inequalities (Theorem 5), mirror specializations and integrated refinements (Remark 4), pointwise bounds (Theorem 6), Fejér-type weighted integral bounds with Jacobian factor (Corollary 1), and joint non-degenerate witness `exists_nonHarmonicallyConvex_joint_witness_section4`. |
