module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan A. Huang, "A MacDonald formula for
   zeta functions of varieties over finite fields", arXiv:1707.03479v2,
   https://arxiv.org/abs/1707.03479. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1707_03479.Examples

/-!
# Companion Counterexamples for `README.md ## Formalization Notes`

This module commits compiling Lean counterexamples on genuine carriers (`ℤ`, `W(ℂ)`,
$\mathbb{P}^2_{\mathbb{F}_q}$, and products of elliptic curves $E_1 \times_{\mathbb{F}_q} E_2$)
witnessing the four typographical discrepancies documented in `README.md ## Formalization Notes`
for Jonathan A. Huang, *A MacDonald Formula for Zeta Functions of Varieties Over Finite Fields*
(`arXiv:1707.03479v2`, manuscript dated January 11, 2018).
-/

open CategoryTheory Limits AlgebraicGeometry PaperLib

namespace Papers.arxiv_1707_03479

public section

universe u

/-- **Erratum 1 counterexample (`intro.tex:12,22`, `finitefieldcase.tex:35,44,84,96`)**:
For $\mathbb{P}^1_{\mathbb{F}_2}$, the $H^0$ Frobenius eigenvalue is $\alpha_{0,1} = 1$ ($i = 0$
even) and the $H^2$ Frobenius eigenvalue is $\alpha_{2,1} = 2$ ($i = 2$ even). With the sign
$(-1)^{i+1}$ written in `intro.tex` and `finitefieldcase.tex`, one obtains
$-([1] + [2]) = -Z_W(\mathbb{P}^1_{\mathbb{F}_2}) \neq Z_W(\mathbb{P}^1_{\mathbb{F}_2})$ in
$W(\mathbb{C})$. -/
theorem erratum1_sign_counterexample :
    -(BigWittVector.teichmuller (1 : ℂ) + BigWittVector.teichmuller (2 : ℂ)) ≠
      BigWittVector.map (Int.castRingHom ℂ)
        (hasseWeilWittVector (projectiveSpace (ULift.{u} (ZMod 2)) 1 ↘
          Spec (.of (ULift.{u} (ZMod 2))))) := by
  rw [hasseWeilWittVector_projectiveSpace]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    map_add, BigWittVector.map_teichmuller, map_one, map_natCast]
  have hcard : Nat.card (ULift.{u} (ZMod 2)) = 2 := by
    rw [Nat.card_congr Equiv.ulift, Nat.card_zmod 2]
  rw [hcard]
  intro h
  have hgh := congrArg (fun W : BigWittVector ℂ ↦ W.ghostComponent 1) h
  rw [← BigWittVector.ghostAddHom_apply 1, ← BigWittVector.ghostAddHom_apply 1] at hgh
  simp only [map_neg, map_add, BigWittVector.ghostAddHom_apply,
    BigWittVector.ghostComponent_teichmuller _ le_rfl] at hgh
  norm_num at hgh

/-- **Erratum 2 counterexample (`lambdarings.tex:66`)**:
On the binomial $\lambda$-ring $\mathbb{Z}$, at $a = 1, n = 1$, the printed formula
$\binom{n + a + 1}{a} = \binom{3}{1} = 3$ differs from the true value
$\sigma^1(1) = \binom{1 + 1 - 1}{1} = 1$. -/
theorem erratum2_oppositeOp_int_counterexample :
    @PreLambdaRing.oppositeOp ℤ _ LambdaRing.intPreLambdaRing 1 (1 : ℤ) ≠
      ((1 + 1 + 1).choose 1 : ℤ) := by
  have h1 := int_oppositeOp_nat_eq_choose 1 1
  norm_num at h1 ⊢

/-- **Erratum 3 counterexample (`examples.tex:52`)**:
For $\mathbb{P}^2_{\mathbb{F}_2}$, the truncated two-term expression $[1] + [2^2]$ omits the
middle term $[2]$ and differs from $Z_W(\mathbb{P}^2_{\mathbb{F}_2}) = [1] + [2] + [4]$ in
$W(\mathbb{Z})$. -/
theorem erratum3_projectiveSpace_zeta_counterexample :
    BigWittVector.teichmuller (1 : ℤ) + BigWittVector.teichmuller ((2 : ℤ) ^ 2) ≠
      hasseWeilWittVector (projectiveSpace (ULift.{u} (ZMod 2)) 2 ↘
        Spec (.of (ULift.{u} (ZMod 2)))) := by
  rw [hasseWeilWittVector_projectiveSpace]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
  have hcard : Nat.card (ULift.{u} (ZMod 2)) = 2 := by
    rw [Nat.card_congr Equiv.ulift, Nat.card_zmod 2]
  rw [hcard]
  intro h
  have hgh := congrArg (fun W : BigWittVector ℤ ↦ W.ghostComponent 1) h
  rw [← BigWittVector.ghostAddHom_apply 1, ← BigWittVector.ghostAddHom_apply 1] at hgh
  simp only [map_add, BigWittVector.ghostAddHom_apply,
    BigWittVector.ghostComponent_teichmuller _ le_rfl] at hgh
  norm_num at hgh

/-- **Erratum 4 counterexample (`examples.tex:84–94`)**:
In $W(\mathbb{C})$ with $q = 2$ and $\alpha_1 = \beta_1 = \alpha_2 = \beta_2 = 0$, the product
$([1] - [0] - [0] + [2]) *_W ([1] - [0] - [0] + [2]) = ([1] + [2]) *_W ([1] + [2])$ equals
$[1] + 2[2] + [4]$, which differs from the 14-term expression $[1] + [4]$ in `examples.tex:85–86`
(which omits $+ 2[q]$). -/
theorem erratum4_ellipticCurve_prod_counterexample :
    (BigWittVector.teichmuller (1 : ℂ) - BigWittVector.teichmuller 0 -
        BigWittVector.teichmuller 0 + BigWittVector.teichmuller 2) *
      (BigWittVector.teichmuller (1 : ℂ) - BigWittVector.teichmuller 0 -
        BigWittVector.teichmuller 0 + BigWittVector.teichmuller 2) ≠
      BigWittVector.teichmuller (1 : ℂ) - BigWittVector.teichmuller 0 -
        BigWittVector.teichmuller 0 - BigWittVector.teichmuller 0 -
        BigWittVector.teichmuller 0 + BigWittVector.teichmuller (0 * 0) +
        BigWittVector.teichmuller (0 * 0) + BigWittVector.teichmuller (0 * 0) +
        BigWittVector.teichmuller (0 * 0) - BigWittVector.teichmuller (0 * 2) -
        BigWittVector.teichmuller (0 * 2) - BigWittVector.teichmuller (0 * 2) -
        BigWittVector.teichmuller (0 * 2) + BigWittVector.teichmuller (2 ^ 2) := by
  intro h
  have hgh := congrArg (fun W : BigWittVector ℂ ↦ W.ghostComponent 1) h
  rw [← BigWittVector.ghostRingHom_apply 1 le_rfl] at hgh
  simp only [map_mul, map_add, map_sub, BigWittVector.ghostRingHom_apply,
    BigWittVector.ghostComponent_teichmuller _ le_rfl] at hgh
  norm_num at hgh

end

end Papers.arxiv_1707_03479
