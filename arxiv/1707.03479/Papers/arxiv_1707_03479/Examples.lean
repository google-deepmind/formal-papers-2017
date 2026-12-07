module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan A. Huang, "A MacDonald formula for
   zeta functions of varieties over finite fields", arXiv:1707.03479v2,
   https://arxiv.org/abs/1707.03479. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Analytification.ProjectiveSpace
public import Papers.arxiv_1707_03479.SymmetricPowerZeta

import PaperLib.AlgebraicGeometry.PerverseSheaves.WeilConjectures
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Section 4: Explicit Witt-Ring Computations for Symmetric Powers over Finite Fields

This module formalizes all four subsections of Section 4 (`examples.tex`, lines 1–96) of
Jonathan A. Huang, *A MacDonald Formula for Zeta Functions of Varieties Over Finite Fields*
(`arXiv:1707.03479v2`), inside `namespace Papers.arxiv_1707_03479` under standard Lean axioms:

1. **Affine and projective space (`examples.tex`, §4.1)**:
   - `hasseWeilWittVector_affineSpace`:
     $Z_W(\mathbb{A}^m_{\mathbb{F}_q}) = [q^m] \in W(\mathbb{Z})$.
   - `hasseWeilWittVector_projectiveSpace`:
     $Z_W(\mathbb{P}^m_{\mathbb{F}_q}) = \sum_{i = 0}^m [q^i] \in W(\mathbb{Z})$.
   - `isSymmetricPowerFamily_affineLine` and `isSymmetricPowerFamily_projectiveLine`: concrete
     canonical scheme witnesses $\mathrm{Sym}^n \mathbb{A}^1_F = \mathbb{A}^n_F$ and
     $\mathrm{Sym}^n \mathbb{P}^1_F = \mathbb{P}^n_F$ (`examples.tex`, line 18).
   - `symPowerWittSeries_affineLine`, `symPowerWittSeries_affineLine_eq`,
     `symPowerWittSeries_projectiveLine`, and `symPowerWittSeries_projectiveLine_eq`:
     recovering $Z_W(\mathrm{Sym}^n \mathbb{A}^1) = [q^n] = Z_W(\mathbb{A}^n)$ and
     $Z_W(\mathrm{Sym}^n \mathbb{P}^1) = \sum_{i = 0}^n [q^i] = Z_W(\mathbb{P}^n)$ from
     $[[\;[q]\;]]$ and $[[\;[1]\;]] + [[\;[q]\;]] \in W(W(\mathbb{Z}))$.
2. **Elliptic curves and smooth projective curves (`examples.tex`, §4.2)**:
   - `hasseWeilWittVector_curve_eq` and `symPowerWittSeries_curve_eq`: for a curve
     $C / \mathbb{F}_q$ of genus $g$ with Frobenius reciprocal roots $\alpha_i, \beta_i$,
     $Z_W(C) = [1] - \sum_{i = 1}^g ([\alpha_i] + [\beta_i]) + [q] \in W(\mathbb{C})$ and
     $\sum_{n \ge 0} Z_W(\mathrm{Sym}^n C) u^n =
       [[\;[1]\;]] - \sum_{i = 1}^g ([[\;[\alpha_i]\;]] + [[\;[\beta_i]\;]]) + [[\;[q]\;]]$.
   - `hasseWeilWittVector_ellipticCurve_eq` and `symPowerWittSeries_ellipticCurve_eq`: the
     genus-$1$ specialization $Z_W(E) = [1] - [\alpha] - [\beta] + [q]$ and
     $\sum_{n \ge 0} Z_W(\mathrm{Sym}^n E) u^n =
       [[\;[1]\;]] - [[\;[\alpha]\;]] - [[\;[\beta]\;]] + [[\;[q]\;]]$.
3. **Symmetric powers of $\mathbb{A}^m$ and $\mathbb{P}^m$ (`examples.tex`, §4.3)**:
   - `symPowerWittSeries_affineSpace`: $Z_W(\mathrm{Sym}^n \mathbb{A}^m) = [q^{nm}]$.
   - `symPowerWittSeries_projectiveSpace`:
     $\sum_{n \ge 0} Z_W(\mathrm{Sym}^n \mathbb{P}^m) u^n = \sum_{i = 0}^m [[\;[q^i]\;]]$.
   - `hasseWeilWittVector_symTwo_projectiveTwo` and
     `hasseWeilWittVector_symTwo_projectiveTwo_ne_projectiveFour`:
     $Z_W(\mathrm{Sym}^2 \mathbb{P}^2) = [1] + [q] + 2[q^2] + [q^3] + [q^4] \neq Z_W(\mathbb{P}^4)$.
4. **Product of elliptic curves (`examples.tex`, §4.4)**:
   - `hasseWeilWittVector_ellipticCurve_prod` and `symPowerWittSeries_ellipticCurve_prod`:
     the 15-term Witt product $Z_W(E_1 \times E_2)$ and 15-term double-Teichmüller series
     $\sum_{n \ge 0} Z_W(\mathrm{Sym}^n(E_1 \times E_2)) u^n \in W(W(\mathbb{C}))$.
-/

public section

open CategoryTheory Limits AlgebraicGeometry PaperLib
open scoped Polynomial PowerSeries

namespace Papers.arxiv_1707_03479

universe u

variable {F : Type u} [Field F] [Finite F]

private theorem oppositeSeries_sub {R : Type*} [CommRing R] [PreLambdaRing R] (x y : R) :
    PreLambdaRing.oppositeSeries (x - y) =
      PreLambdaRing.oppositeSeries x - PreLambdaRing.oppositeSeries y := by
  rw [sub_eq_add_neg, PreLambdaRing.oppositeSeries_add, PreLambdaRing.oppositeSeries_neg,
    sub_eq_add_neg]

private theorem series_teichmuller_mul_one_sub {A : Type*} [CommRing A] (a : A) :
    (BigWittVector.teichmuller a).series * (1 - PowerSeries.C a * PowerSeries.X) = 1 := by
  ext n
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_one, BigWittVector.series_teichmuller]
  rcases n with _ | m
  · simp [PowerSeries.constantCoeff_mk]
  · have hmul :
        (PowerSeries.mk fun k ↦ a ^ k) * (PowerSeries.C a * PowerSeries.X) =
          PowerSeries.X * ((PowerSeries.mk fun k ↦ a ^ k) * PowerSeries.C a) := by
      ring
    rw [hmul, PowerSeries.coeff_succ_X_mul]
    simp [PowerSeries.coeff_mk, pow_succ]

/-! ### 1. Affine and Projective Space (`examples.tex`, §4.1) -/

section Section4AffineProjective

/-- Extension point count of projective $m$-space over $F$:
$N_r(\mathbb{P}^m_F) = \sum_{i = 0}^m q^{i r}$ for every $r \ge 1$ (`examples.tex`, line 12). -/
theorem extensionPointCount_projectiveSpace
    (m : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    (projectiveSpace F m ↘ Spec (.of F)).extensionPointCount r =
      ∑ i ∈ Finset.range (m + 1), (Nat.card F ^ i) ^ r := by
  let _ : CharP F (ringChar F) := ringChar.charP F
  let _ : NeZero r := ⟨by omega⟩
  let E := ULift.{u} (FiniteField.Extension F (ringChar F) r)
  have hdeg : Module.finrank F E = r := by
    rw [(ULift.algEquiv (R := F)
      (A := FiniteField.Extension F (ringChar F) r)).toLinearEquiv.finrank_eq,
      FiniteField.finrank_extension]
  rw [(projectiveSpace F m ↘ Spec (.of F)).extensionPointCount_of_neZero r,
    numberOfRationalPoints_projectiveSpace F E m]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcardE : Nat.card E = Nat.card F ^ r := by
    rw [Nat.card_congr Equiv.ulift, FiniteField.natCard_extension]
  rw [hcardE, ← pow_mul, mul_comm, pow_mul]

/-- **§4.1 (`examples.tex`, line 16)**: In the Witt ring $W(\mathbb{Z})$, the Hasse–Weil Witt
vector of affine $m$-space over $F$ ($q = \#F$) is $Z_W(\mathbb{A}^m_F) = [q^m]$. -/
theorem hasseWeilWittVector_affineSpace (m : ℕ) :
    hasseWeilWittVector (𝔸(ULift.{u} (Fin m); Spec (.of F)) ↘ Spec (.of F)) =
      BigWittVector.teichmuller ((Nat.card F : ℤ) ^ m) := by
  refine BigWittVector.ext_of_ghostComponent fun r hr ↦ ?_
  rw [ghostComponent_hasseWeilWittVector _ hr,
    Scheme.Hom.extensionPointCount_affineSpace m (by omega),
    BigWittVector.ghostComponent_teichmuller _ hr, Nat.cast_pow, pow_mul]

/-- **§4.1 (`examples.tex`, line 16)**: In the Witt ring $W(\mathbb{Z})$, the Hasse–Weil Witt
vector of projective $m$-space over $F$ ($q = \#F$) is
$Z_W(\mathbb{P}^m_F) = \sum_{i = 0}^m [q^i]$. -/
theorem hasseWeilWittVector_projectiveSpace (m : ℕ) :
    hasseWeilWittVector (projectiveSpace F m ↘ Spec (.of F)) =
      ∑ i ∈ Finset.range (m + 1), BigWittVector.teichmuller ((Nat.card F : ℤ) ^ i) := by
  refine BigWittVector.ext_of_ghostComponent fun r hr ↦ ?_
  rw [ghostComponent_hasseWeilWittVector _ hr, extensionPointCount_projectiveSpace m hr,
    ← BigWittVector.ghostAddHom_apply r, map_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [BigWittVector.ghostAddHom_apply, BigWittVector.ghostComponent_teichmuller _ hr]
  exact Nat.cast_pow _ r

/-- **§4.1 (`examples.tex`, line 18)**: Concrete scheme witness $\mathrm{Sym}^n \mathbb{A}^1_F =
\mathbb{A}^n_F$ for `IsSymmetricPowerFamily` on the affine line over $F$. -/
theorem isSymmetricPowerFamily_affineLine :
    IsSymmetricPowerFamily (𝔸(ULift.{u} (Fin 1); Spec (.of F)) ↘ Spec (.of F))
      (fun n ↦ 𝔸(ULift.{u} (Fin n); Spec (.of F)))
      (fun n ↦ 𝔸(ULift.{u} (Fin n); Spec (.of F)) ↘ Spec (.of F)) where
  locallyOfFiniteType := fun _ ↦ inferInstance
  quasiCompact := fun _ ↦ inferInstance
  numberOfRationalPoints_baseChange := fun E _ _ _ n ↦ by
    let r := Module.finrank F E
    have hr : 1 ≤ r := Module.finrank_pos
    refine Nat.cast_injective (R := ℤ) ?_
    rw [natCard_effectiveZeroCycle_baseChange_eq_coeff_frobenius _ E hr rfl n,
      hasseWeilWittVector_affineSpace 1, pow_one, BigWittVector.frobenius_teichmuller,
      BigWittVector.coeff_teichmuller,
      Scheme.Hom.numberOfRationalPoints_eq_extensionPointCount _ E rfl (by omega),
      Scheme.Hom.extensionPointCount_affineSpace n (by omega),
      Nat.cast_pow, ← pow_mul, mul_comm]

/-- **§4.1 (`examples.tex`, line 18)**: Concrete scheme witness $\mathrm{Sym}^n \mathbb{P}^1_F =
\mathbb{P}^n_F$ for `IsSymmetricPowerFamily` on the projective line over $F$. -/
theorem isSymmetricPowerFamily_projectiveLine :
    IsSymmetricPowerFamily (projectiveSpace F 1 ↘ Spec (.of F))
      (fun n ↦ projectiveSpace F n)
      (fun n ↦ projectiveSpace F n ↘ Spec (.of F)) where
  locallyOfFiniteType := fun _ ↦ inferInstance
  quasiCompact := fun _ ↦ inferInstance
  numberOfRationalPoints_baseChange := fun E _ _ _ n ↦ by
    let r := Module.finrank F E
    have hr : 1 ≤ r := Module.finrank_pos
    refine Nat.cast_injective (R := ℤ) ?_
    rw [natCard_effectiveZeroCycle_baseChange_eq_coeff_frobenius _ E hr rfl n,
      hasseWeilWittVector_projectiveSpace 1, Finset.sum_range_succ, Finset.sum_range_one,
      pow_zero, pow_one, map_add, BigWittVector.frobenius_teichmuller,
      BigWittVector.frobenius_teichmuller, one_pow, BigWittVector.coeff_def,
      BigWittVector.series_add, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Scheme.Hom.numberOfRationalPoints_eq_extensionPointCount _ E rfl (by omega),
      extensionPointCount_projectiveSpace n hr, Nat.cast_sum]
    rw [← Finset.sum_range_reflect (fun i ↦ (((Nat.card F ^ i) ^ r : ℕ) : ℤ)) (n + 1)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    dsimp only
    rw [← BigWittVector.coeff_def, ← BigWittVector.coeff_def, BigWittVector.coeff_teichmuller,
      BigWittVector.coeff_teichmuller, one_pow, one_mul, Nat.add_sub_cancel, Nat.cast_pow,
      Nat.cast_pow, ← pow_mul, ← pow_mul, mul_comm]

/-- **§4.1 (`examples.tex`, lines 22–30)**: For the affine line $\mathbb{A}^1_F$, Theorem 1.1 yields
$\sum_{n \ge 0} Z_W(\mathrm{Sym}^n \mathbb{A}^1_F) u^n = [[\;[q]\;]] \in W(W(\mathbb{Z}))$, whose
$u^n$-coefficient is $Z_W(\mathrm{Sym}^n \mathbb{A}^1_F) = [q^n] = Z_W(\mathbb{A}^n_F)$. -/
theorem symPowerWittSeries_affineLine
    {sym : ℕ → Scheme.{u}} {symHom : ∀ n : ℕ, sym n ⟶ Spec (.of F)}
    (hsym : IsSymmetricPowerFamily (𝔸(ULift.{u} (Fin 1); Spec (.of F)) ↘ Spec (.of F)) sym symHom) :
    symPowerWittSeriesOfFamily
        (𝔸(ULift.{u} (Fin 1); Spec (.of F)) ↘ Spec (.of F)) sym symHom hsym =
      doubleTeichmuller (Nat.card F : ℤ) ∧
    ∀ n : ℕ,
      (symPowerWittSeriesOfFamily
        (𝔸(ULift.{u} (Fin 1); Spec (.of F)) ↘ Spec (.of F)) sym symHom hsym).coeff n =
        hasseWeilWittVector (𝔸(ULift.{u} (Fin n); Spec (.of F)) ↘ Spec (.of F)) := by
  have hser :
      symPowerWittSeriesOfFamily
          (𝔸(ULift.{u} (Fin 1); Spec (.of F)) ↘ Spec (.of F)) sym symHom hsym =
        doubleTeichmuller (Nat.card F : ℤ) := by
    rw [symPowerWittSeriesOfFamily_eq_oppositeSeries _ hsym,
      hasseWeilWittVector_affineSpace 1, pow_one,
      oppositeSeries_teichmuller_eq_doubleTeichmuller]
  refine ⟨hser, fun n ↦ ?_⟩
  rw [hser, coeff_doubleTeichmuller, hasseWeilWittVector_affineSpace n]

/-- **§4.1 (`examples.tex`, lines 18–30, instantiated on $\mathrm{Sym}^n \mathbb{A}^1_F =
\mathbb{A}^n_F$)**: Unconditional specialization of `symPowerWittSeries_affineLine` to the
concrete scheme family `isSymmetricPowerFamily_affineLine`. -/
theorem symPowerWittSeries_affineLine_eq :
    symPowerWittSeriesOfFamily
        (𝔸(ULift.{u} (Fin 1); Spec (.of F)) ↘ Spec (.of F))
        (fun n ↦ 𝔸(ULift.{u} (Fin n); Spec (.of F)))
        (fun n ↦ 𝔸(ULift.{u} (Fin n); Spec (.of F)) ↘ Spec (.of F))
        isSymmetricPowerFamily_affineLine =
      doubleTeichmuller (Nat.card F : ℤ) ∧
    ∀ n : ℕ,
      (symPowerWittSeriesOfFamily
        (𝔸(ULift.{u} (Fin 1); Spec (.of F)) ↘ Spec (.of F))
        (fun n ↦ 𝔸(ULift.{u} (Fin n); Spec (.of F)))
        (fun n ↦ 𝔸(ULift.{u} (Fin n); Spec (.of F)) ↘ Spec (.of F))
        isSymmetricPowerFamily_affineLine).coeff n =
        hasseWeilWittVector (𝔸(ULift.{u} (Fin n); Spec (.of F)) ↘ Spec (.of F)) :=
  symPowerWittSeries_affineLine isSymmetricPowerFamily_affineLine

/-- **§4.1 (`examples.tex`, lines 22–30)**: For the projective line $\mathbb{P}^1_F$, Theorem 1.1
yields $\sum_{n \ge 0} Z_W(\mathrm{Sym}^n \mathbb{P}^1_F) u^n = [[\;[1]\;]] + [[\;[q]\;]] \in
W(W(\mathbb{Z}))$, whose $u^n$-coefficient is
$Z_W(\mathrm{Sym}^n \mathbb{P}^1_F) = \sum_{i = 0}^n [q^i] = Z_W(\mathbb{P}^n_F)$. -/
theorem symPowerWittSeries_projectiveLine
    {sym : ℕ → Scheme.{u}} {symHom : ∀ n : ℕ, sym n ⟶ Spec (.of F)}
    (hsym : IsSymmetricPowerFamily (projectiveSpace F 1 ↘ Spec (.of F)) sym symHom) :
    symPowerWittSeriesOfFamily (projectiveSpace F 1 ↘ Spec (.of F)) sym symHom hsym =
      doubleTeichmuller (1 : ℤ) + doubleTeichmuller (Nat.card F : ℤ) ∧
    ∀ n : ℕ,
      (symPowerWittSeriesOfFamily (projectiveSpace F 1 ↘ Spec (.of F)) sym symHom hsym).coeff n =
        hasseWeilWittVector (projectiveSpace F n ↘ Spec (.of F)) := by
  have hser :
      symPowerWittSeriesOfFamily (projectiveSpace F 1 ↘ Spec (.of F)) sym symHom hsym =
        doubleTeichmuller (1 : ℤ) + doubleTeichmuller (Nat.card F : ℤ) := by
    rw [symPowerWittSeriesOfFamily_eq_oppositeSeries _ hsym,
      hasseWeilWittVector_projectiveSpace 1, Finset.sum_range_succ, Finset.sum_range_one,
      pow_zero, pow_one, PreLambdaRing.oppositeSeries_add,
      oppositeSeries_teichmuller_eq_doubleTeichmuller,
      oppositeSeries_teichmuller_eq_doubleTeichmuller]
  refine ⟨hser, fun n ↦ ?_⟩
  rw [hser, BigWittVector.coeff_def, BigWittVector.series_add, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, hasseWeilWittVector_projectiveSpace n,
    ← Finset.sum_range_reflect (fun i ↦ BigWittVector.teichmuller ((Nat.card F : ℤ) ^ i)) (n + 1)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only
  rw [← BigWittVector.coeff_def, ← BigWittVector.coeff_def, coeff_doubleTeichmuller,
    coeff_doubleTeichmuller, one_pow, ← BigWittVector.one_def, one_mul, Nat.add_sub_cancel]

/-- **§4.1 (`examples.tex`, lines 18–30, instantiated on $\mathrm{Sym}^n \mathbb{P}^1_F =
\mathbb{P}^n_F$)**: Unconditional specialization of `symPowerWittSeries_projectiveLine` to the
concrete scheme family `isSymmetricPowerFamily_projectiveLine`. -/
theorem symPowerWittSeries_projectiveLine_eq :
    symPowerWittSeriesOfFamily (projectiveSpace F 1 ↘ Spec (.of F))
        (fun n ↦ projectiveSpace F n)
        (fun n ↦ projectiveSpace F n ↘ Spec (.of F))
        isSymmetricPowerFamily_projectiveLine =
      doubleTeichmuller (1 : ℤ) + doubleTeichmuller (Nat.card F : ℤ) ∧
    ∀ n : ℕ,
      (symPowerWittSeriesOfFamily (projectiveSpace F 1 ↘ Spec (.of F))
        (fun n ↦ projectiveSpace F n)
        (fun n ↦ projectiveSpace F n ↘ Spec (.of F))
        isSymmetricPowerFamily_projectiveLine).coeff n =
        hasseWeilWittVector (projectiveSpace F n ↘ Spec (.of F)) :=
  symPowerWittSeries_projectiveLine isSymmetricPowerFamily_projectiveLine

end Section4AffineProjective

/-! ### 2. Elliptic Curves and Smooth Projective Curves (`examples.tex`, §4.2) -/

section Section4Curves

/-- Rational-function Weil factorization of the zeta function of a smooth projective curve
$C / F$ of genus $g$ with Frobenius reciprocal roots $\alpha_i, \beta_i \in \mathbb{C}$
($i \in \mathrm{Fin}\,g$):
$Z(C, t) (1 - t)(1 - q t) = \prod_{i = 0}^{g - 1} (1 - \alpha_i t)(1 - \beta_i t)$
(`examples.tex`, lines 36, 46). -/
@[expose] def HasCurveZetaRoots {X : Scheme.{u}} (a : X ⟶ Spec (.of F))
    (g : ℕ) (α β : Fin g → ℂ) : Prop :=
  a.hasseWeilZeta.map (Rat.castHom ℂ) *
      ((1 - PowerSeries.X) * (1 - PowerSeries.C (Nat.card F : ℂ) * PowerSeries.X)) =
    ∏ i : Fin g,
      ((1 - PowerSeries.C (α i) * PowerSeries.X) * (1 - PowerSeries.C (β i) * PowerSeries.X))

/-- Non-vacuity witness for `HasCurveZetaRoots`: at genus $g = 0$, $\mathbb{P}^1_F$ satisfies
`HasCurveZetaRoots` with empty root families. -/
theorem hasCurveZetaRoots_projectiveLine :
    HasCurveZetaRoots (projectiveSpace F 1 ↘ Spec (.of F)) 0 Fin.elim0 Fin.elim0 := by
  unfold HasCurveZetaRoots
  have h1 := congrArg (PowerSeries.map (Rat.castHom ℂ)) (hasseWeilZeta_projectiveSpace F 1)
  rw [Finset.prod_range_succ, Finset.prod_range_one, pow_zero, pow_one, map_mul, map_mul,
    map_sub, map_sub, map_one] at h1
  simp only [map_mul, PowerSeries.map_X, map_natCast, map_one, one_mul] at h1
  simpa [mul_comm, mul_left_comm, mul_assoc] using h1

/-- **§4.2 (General curve case, `examples.tex`, lines 40, 46)**: For a smooth projective curve
$C / F$ of genus $g$ with Frobenius reciprocal roots $\alpha_i, \beta_i$,
$Z_W(C) = [1] - \sum_{i = 0}^{g - 1} ([\alpha_i] + [\beta_i]) + [q] \in W(\mathbb{C})$. -/
theorem hasseWeilWittVector_curve_eq {X : Scheme.{u}} (a : X ⟶ Spec (.of F))
    [LocallyOfFiniteType a] [QuasiCompact a] {g : ℕ} {α β : Fin g → ℂ}
    (hroots : HasCurveZetaRoots a g α β) :
    BigWittVector.map (Int.castRingHom ℂ) (hasseWeilWittVector a) =
      BigWittVector.teichmuller (1 : ℂ) -
        (∑ i : Fin g, (BigWittVector.teichmuller (α i) + BigWittVector.teichmuller (β i))) +
        BigWittVector.teichmuller (Nat.card F : ℂ) := by
  let P : BigWittVector ℂ :=
    BigWittVector.teichmuller (1 : ℂ) -
      (∑ i : Fin g, (BigWittVector.teichmuller (α i) + BigWittVector.teichmuller (β i))) +
      BigWittVector.teichmuller (Nat.card F : ℂ)
  have hseries_lhs :
      (BigWittVector.map (Int.castRingHom ℂ) (hasseWeilWittVector a)).series =
        a.hasseWeilZeta.map (Rat.castHom ℂ) := by
    have hmap : Int.castRingHom ℂ = (Rat.castHom ℂ).comp (Int.castRingHom ℚ) := by
      ext; simp
    rw [hmap, ← BigWittVector.map_map, BigWittVector.series_map,
      series_map_intCast_hasseWeilWittVector]
  have hunit :
      IsUnit ((1 - PowerSeries.X : PowerSeries ℂ) *
        (1 - PowerSeries.C (Nat.card F : ℂ) * PowerSeries.X)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp
  have hP_series :
      P.series * ((1 - PowerSeries.X : PowerSeries ℂ) *
          (1 - PowerSeries.C (Nat.card F : ℂ) * PowerSeries.X)) =
        ∏ i : Fin g,
          ((1 - PowerSeries.C (α i) * PowerSeries.X) *
            (1 - PowerSeries.C (β i) * PowerSeries.X)) := by
    have hP_add :
        P + (∑ i : Fin g, (BigWittVector.teichmuller (α i) + BigWittVector.teichmuller (β i))) =
          BigWittVector.teichmuller (1 : ℂ) + BigWittVector.teichmuller (Nat.card F : ℂ) := by
      dsimp only [P]
      abel
    have h1 :
        P.series *
          (∏ i : Fin g,
            (BigWittVector.teichmuller (α i) + BigWittVector.teichmuller (β i)).series) =
        (BigWittVector.teichmuller (1 : ℂ)).series *
          (BigWittVector.teichmuller (Nat.card F : ℂ)).series := by
      have h1' := congrArg BigWittVector.series hP_add
      rw [BigWittVector.series_add, BigWittVector.series_add, BigWittVector.series_sum] at h1'
      exact h1'
    have h2 :
        (∏ i : Fin g, (BigWittVector.teichmuller (α i) + BigWittVector.teichmuller (β i)).series) *
          (∏ i : Fin g, ((1 - PowerSeries.C (α i) * PowerSeries.X) *
            (1 - PowerSeries.C (β i) * PowerSeries.X))) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      rw [BigWittVector.series_add]
      calc
        ((BigWittVector.teichmuller (α i)).series * (BigWittVector.teichmuller (β i)).series) *
          ((1 - PowerSeries.C (α i) * PowerSeries.X) *
            (1 - PowerSeries.C (β i) * PowerSeries.X))
          = ((BigWittVector.teichmuller (α i)).series * (1 - PowerSeries.C (α i) * PowerSeries.X)) *
            ((BigWittVector.teichmuller (β i)).series *
              (1 - PowerSeries.C (β i) * PowerSeries.X)) := by ring
        _ = 1 * 1 := by
          rw [series_teichmuller_mul_one_sub, series_teichmuller_mul_one_sub]
        _ = 1 := mul_one 1
    have h3 :
        ((BigWittVector.teichmuller (1 : ℂ)).series *
            (BigWittVector.teichmuller (Nat.card F : ℂ)).series) *
          ((1 - PowerSeries.X : PowerSeries ℂ) *
            (1 - PowerSeries.C (Nat.card F : ℂ) * PowerSeries.X)) = 1 := by
      have h1a : (BigWittVector.teichmuller (1 : ℂ)).series * (1 - PowerSeries.X) = 1 := by
        simpa using series_teichmuller_mul_one_sub (1 : ℂ)
      calc
        ((BigWittVector.teichmuller (1 : ℂ)).series *
            (BigWittVector.teichmuller (Nat.card F : ℂ)).series) *
          ((1 - PowerSeries.X) * (1 - PowerSeries.C (Nat.card F : ℂ) * PowerSeries.X))
          = ((BigWittVector.teichmuller (1 : ℂ)).series * (1 - PowerSeries.X)) *
            ((BigWittVector.teichmuller (Nat.card F : ℂ)).series *
              (1 - PowerSeries.C (Nat.card F : ℂ) * PowerSeries.X)) := by ring
        _ = 1 * 1 := by rw [h1a, series_teichmuller_mul_one_sub]
        _ = 1 := mul_one 1
    calc
      P.series * ((1 - PowerSeries.X) * (1 - PowerSeries.C (Nat.card F : ℂ) * PowerSeries.X))
        = (P.series * 1) *
            ((1 - PowerSeries.X) * (1 - PowerSeries.C (Nat.card F : ℂ) * PowerSeries.X)) := by
          rw [mul_one]
      _ = (P.series *
            ((∏ i : Fin g,
                (BigWittVector.teichmuller (α i) + BigWittVector.teichmuller (β i)).series) *
              (∏ i : Fin g, ((1 - PowerSeries.C (α i) * PowerSeries.X) *
                (1 - PowerSeries.C (β i) * PowerSeries.X))))) *
            ((1 - PowerSeries.X) * (1 - PowerSeries.C (Nat.card F : ℂ) * PowerSeries.X)) := by
          rw [h2]
      _ = ((P.series *
            (∏ i : Fin g,
              (BigWittVector.teichmuller (α i) + BigWittVector.teichmuller (β i)).series)) *
            ((1 - PowerSeries.X) * (1 - PowerSeries.C (Nat.card F : ℂ) * PowerSeries.X))) *
            (∏ i : Fin g, ((1 - PowerSeries.C (α i) * PowerSeries.X) *
              (1 - PowerSeries.C (β i) * PowerSeries.X))) := by ring
      _ = 1 * (∏ i : Fin g, ((1 - PowerSeries.C (α i) * PowerSeries.X) *
            (1 - PowerSeries.C (β i) * PowerSeries.X))) := by rw [h1, h3]
      _ = _ := one_mul _
  refine BigWittVector.ext_coeff fun n ↦ ?_
  rw [BigWittVector.coeff_def, BigWittVector.coeff_def, hseries_lhs]
  have hser_eq := hunit.mul_right_cancel (hroots.trans hP_series.symm)
  rw [hser_eq]

/-- **§4.2 (General curve case, `examples.tex`, line 46)**: For a smooth projective curve $C / F$
of genus $g$ with Frobenius reciprocal roots $\alpha_i, \beta_i$,
$\sum_{n \ge 0} Z_W(\mathrm{Sym}^n C) u^n =
  [[\;[1]\;]] - \sum_{i = 0}^{g - 1} ([[\;[\alpha_i]\;]] + [[\;[\beta_i]\;]]) + [[\;[q]\;]]
  \in W(W(\mathbb{C}))$. -/
theorem symPowerWittSeries_curve_eq {X : Scheme.{u}} (a : X ⟶ Spec (.of F))
    [LocallyOfFiniteType a] [QuasiCompact a]
    {sym : ℕ → Scheme.{u}} {symHom : ∀ n : ℕ, sym n ⟶ Spec (.of F)}
    (hsym : IsSymmetricPowerFamily a sym symHom)
    {g : ℕ} {α β : Fin g → ℂ} (hroots : HasCurveZetaRoots a g α β) :
    BigWittVector.map (BigWittVector.map (Int.castRingHom ℂ))
        (symPowerWittSeriesOfFamily a sym symHom hsym) =
      doubleTeichmuller (1 : ℂ) -
        (∑ i : Fin g, (doubleTeichmuller (α i) + doubleTeichmuller (β i))) +
        doubleTeichmuller (Nat.card F : ℂ) := by
  rw [symPowerWittSeriesOfFamily_eq_oppositeSeries a hsym,
    PreLambdaRing.map_oppositeSeries (BigWittVector.map (Int.castRingHom ℂ))
      (fun n P ↦ BigWittVector.map_lambda (Int.castRingHom ℂ) n P),
    hasseWeilWittVector_curve_eq a hroots,
    PreLambdaRing.oppositeSeries_add, oppositeSeries_sub,
    oppositeSeries_teichmuller_eq_doubleTeichmuller,
    oppositeSeries_teichmuller_eq_doubleTeichmuller]
  congr 2
  classical
  induction (Finset.univ : Finset (Fin g)) using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, PreLambdaRing.oppositeSeries_add,
      PreLambdaRing.oppositeSeries_add, oppositeSeries_teichmuller_eq_doubleTeichmuller,
      oppositeSeries_teichmuller_eq_doubleTeichmuller, ih]

/-- **§4.2 (Elliptic curve Witt presentation, `examples.tex`, line 40)**: For an elliptic curve
$E / F$ ($g = 1$) with Frobenius reciprocal roots $\alpha, \beta \in \mathbb{C}$,
$Z_W(E) = [1] - [\alpha] - [\beta] + [q] \in W(\mathbb{C})$. -/
theorem hasseWeilWittVector_ellipticCurve_eq {X : Scheme.{u}} (a : X ⟶ Spec (.of F))
    [LocallyOfFiniteType a] [QuasiCompact a] {α β : ℂ}
    (hroots : HasCurveZetaRoots a 1 (fun _ ↦ α) (fun _ ↦ β)) :
    BigWittVector.map (Int.castRingHom ℂ) (hasseWeilWittVector a) =
      BigWittVector.teichmuller (1 : ℂ) - BigWittVector.teichmuller α -
        BigWittVector.teichmuller β + BigWittVector.teichmuller (Nat.card F : ℂ) := by
  have h := hasseWeilWittVector_curve_eq a hroots
  simpa [Finset.univ_unique, sub_sub] using h

/-- **§4.2 (Elliptic curve symmetric powers, `examples.tex`, line 44)**: For an elliptic curve
$E / F$ with Frobenius reciprocal roots $\alpha, \beta \in \mathbb{C}$,
$\sum_{n \ge 0} Z_W(\mathrm{Sym}^n E) u^n =
  [[\;[1]\;]] - [[\;[\alpha]\;]] - [[\;[\beta]\;]] + [[\;[q]\;]] \in W(W(\mathbb{C}))$. -/
theorem symPowerWittSeries_ellipticCurve_eq {X : Scheme.{u}} (a : X ⟶ Spec (.of F))
    [LocallyOfFiniteType a] [QuasiCompact a]
    {sym : ℕ → Scheme.{u}} {symHom : ∀ n : ℕ, sym n ⟶ Spec (.of F)}
    (hsym : IsSymmetricPowerFamily a sym symHom) {α β : ℂ}
    (hroots : HasCurveZetaRoots a 1 (fun _ ↦ α) (fun _ ↦ β)) :
    BigWittVector.map (BigWittVector.map (Int.castRingHom ℂ))
        (symPowerWittSeriesOfFamily a sym symHom hsym) =
      doubleTeichmuller (1 : ℂ) - doubleTeichmuller α - doubleTeichmuller β +
        doubleTeichmuller (Nat.card F : ℂ) := by
  have h := symPowerWittSeries_curve_eq a hsym hroots
  simpa [Finset.univ_unique, sub_sub] using h

end Section4Curves

/-! ### 3. Symmetric Powers of $\mathbb{A}^m$ and $\mathbb{P}^m$ (`examples.tex`, §4.3) -/

section Section4SymmetricPowersSpace

private theorem oppositeSeries_sum_teichmuller_pow (q : ℤ) (m : ℕ) :
    PreLambdaRing.oppositeSeries
        (∑ i ∈ Finset.range (m + 1), BigWittVector.teichmuller (q ^ i)) =
      ∑ i ∈ Finset.range (m + 1), doubleTeichmuller (q ^ i) := by
  induction m with
  | zero =>
    rw [Finset.sum_range_one, Finset.sum_range_one, pow_zero,
      oppositeSeries_teichmuller_eq_doubleTeichmuller]
  | succ k ih =>
    rw [Finset.sum_range_succ, PreLambdaRing.oppositeSeries_add, ih,
      oppositeSeries_teichmuller_eq_doubleTeichmuller, ← Finset.sum_range_succ]

/-- **§4.3 (`examples.tex`, line 56)**: For any $m \in \mathbb{N}$ and symmetric-power family of
affine $m$-space $\mathbb{A}^m_F$,
$\sum_{n \ge 0} Z_W(\mathrm{Sym}^n \mathbb{A}^m_F) u^n = [[\;[q^m]\;]] \in W(W(\mathbb{Z}))$ and
$Z_W(\mathrm{Sym}^n \mathbb{A}^m_F) = [q^{nm}] = Z_W(\mathbb{A}^{nm}_F)$. -/
theorem symPowerWittSeries_affineSpace (m : ℕ)
    {sym : ℕ → Scheme.{u}} {symHom : ∀ n : ℕ, sym n ⟶ Spec (.of F)}
    (hsym : IsSymmetricPowerFamily (𝔸(ULift.{u} (Fin m); Spec (.of F)) ↘ Spec (.of F)) sym symHom) :
    symPowerWittSeriesOfFamily
        (𝔸(ULift.{u} (Fin m); Spec (.of F)) ↘ Spec (.of F)) sym symHom hsym =
      doubleTeichmuller ((Nat.card F : ℤ) ^ m) ∧
    ∀ n : ℕ,
      (symPowerWittSeriesOfFamily
        (𝔸(ULift.{u} (Fin m); Spec (.of F)) ↘ Spec (.of F)) sym symHom hsym).coeff n =
        hasseWeilWittVector (𝔸(ULift.{u} (Fin (n * m)); Spec (.of F)) ↘ Spec (.of F)) := by
  have hser :
      symPowerWittSeriesOfFamily
          (𝔸(ULift.{u} (Fin m); Spec (.of F)) ↘ Spec (.of F)) sym symHom hsym =
        doubleTeichmuller ((Nat.card F : ℤ) ^ m) := by
    rw [symPowerWittSeriesOfFamily_eq_oppositeSeries _ hsym,
      hasseWeilWittVector_affineSpace m, oppositeSeries_teichmuller_eq_doubleTeichmuller]
  refine ⟨hser, fun n ↦ ?_⟩
  rw [hser, coeff_doubleTeichmuller, ← pow_mul, mul_comm m n,
    hasseWeilWittVector_affineSpace (n * m)]

/-- **§4.3 (`examples.tex`, line 60)**: For any $m \in \mathbb{N}$ and symmetric-power family of
projective $m$-space $\mathbb{P}^m_F$,
$\sum_{n \ge 0} Z_W(\mathrm{Sym}^n \mathbb{P}^m_F) u^n = \sum_{i = 0}^m [[\;[q^i]\;]]
  \in W(W(\mathbb{Z}))$. -/
theorem symPowerWittSeries_projectiveSpace (m : ℕ)
    {sym : ℕ → Scheme.{u}} {symHom : ∀ n : ℕ, sym n ⟶ Spec (.of F)}
    (hsym : IsSymmetricPowerFamily (projectiveSpace F m ↘ Spec (.of F)) sym symHom) :
    symPowerWittSeriesOfFamily (projectiveSpace F m ↘ Spec (.of F)) sym symHom hsym =
      ∑ i ∈ Finset.range (m + 1), doubleTeichmuller ((Nat.card F : ℤ) ^ i) := by
  rw [symPowerWittSeriesOfFamily_eq_oppositeSeries _ hsym, hasseWeilWittVector_projectiveSpace m,
    oppositeSeries_sum_teichmuller_pow]

/-- Explicit $u^2$-coefficient of $[[\;[1]\;]] + [[\;[q]\;]] + [[\;[q^2]\;]]$ in $W(W(\mathbb{Z}))$
(`examples.tex`, line 64): $[1] + [q] + 2[q^2] + [q^3] + [q^4]$. -/
theorem coeff_two_sum_range_three_doubleTeichmuller (q : ℤ) :
    (∑ i ∈ Finset.range 3, doubleTeichmuller (q ^ i)).coeff 2 =
      BigWittVector.teichmuller 1 + BigWittVector.teichmuller q +
        (2 : ℤ) • BigWittVector.teichmuller (q ^ 2) +
        BigWittVector.teichmuller (q ^ 3) + BigWittVector.teichmuller (q ^ 4) := by
  have hsum :
      ∑ i ∈ Finset.range 3, doubleTeichmuller (q ^ i) =
        (doubleTeichmuller (1 : ℤ) + doubleTeichmuller q) + doubleTeichmuller (q ^ 2) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
  rw [hsum, BigWittVector.coeff_def, BigWittVector.series_add, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ _ 2, Finset.sum_range_succ _ 1, Finset.sum_range_succ _ 0,
    Finset.sum_range_zero]
  simp only [← BigWittVector.coeff_def, BigWittVector.series_add, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ _ 2, Finset.sum_range_succ _ 1, Finset.sum_range_succ _ 0,
    Finset.sum_range_zero, coeff_doubleTeichmuller, one_pow, ← BigWittVector.one_def,
    one_mul]
  have h21 : 2 - 1 = 1 := rfl
  simp only [zero_add, Nat.sub_self, Nat.sub_zero, h21, pow_zero, pow_one,
    ← BigWittVector.one_def, one_mul, mul_one, add_mul]
  have h1 : (q ^ 2) ^ 2 = q ^ 4 := by ring
  have h2 : q * q ^ 2 = q ^ 3 := by ring
  rw [h1, BigWittVector.teichmuller_mul q (q ^ 2), h2]
  abel

/-- **§4.3 (`examples.tex`, line 64)**: For projective plane $\mathbb{P}^2_F$ ($q = \#F$),
$Z_W(\mathrm{Sym}^2 \mathbb{P}^2_F) = [1] + [q] + 2[q^2] + [q^3] + [q^4] \in W(\mathbb{Z})$. -/
theorem hasseWeilWittVector_symTwo_projectiveTwo
    {sym : ℕ → Scheme.{u}} {symHom : ∀ n : ℕ, sym n ⟶ Spec (.of F)}
    (hsym : IsSymmetricPowerFamily (projectiveSpace F 2 ↘ Spec (.of F)) sym symHom) :
    let _ := hsym.locallyOfFiniteType 2
    let _ := hsym.quasiCompact 2
    hasseWeilWittVector (symHom 2) =
      BigWittVector.teichmuller 1 + BigWittVector.teichmuller (Nat.card F : ℤ) +
        (2 : ℤ) • BigWittVector.teichmuller ((Nat.card F : ℤ) ^ 2) +
        BigWittVector.teichmuller ((Nat.card F : ℤ) ^ 3) +
        BigWittVector.teichmuller ((Nat.card F : ℤ) ^ 4) := by
  have h1 := congrArg (fun W : BigWittVector (BigWittVector ℤ) ↦ W.coeff 2)
    (symPowerWittSeries_projectiveSpace 2 hsym)
  rw [coeff_symPowerWittSeriesOfFamily _ hsym 2, coeff_two_sum_range_three_doubleTeichmuller] at h1
  exact h1

/-- **§4.3 (`examples.tex`, lines 62–69)**: Over every finite field $F$,
$Z_W(\mathrm{Sym}^2 \mathbb{P}^2_F) \neq Z_W(\mathbb{P}^4_F)$ in $W(\mathbb{Z})$. -/
theorem hasseWeilWittVector_symTwo_projectiveTwo_ne_projectiveFour
    {sym : ℕ → Scheme.{u}} {symHom : ∀ n : ℕ, sym n ⟶ Spec (.of F)}
    (hsym : IsSymmetricPowerFamily (projectiveSpace F 2 ↘ Spec (.of F)) sym symHom) :
    let _ := hsym.locallyOfFiniteType 2
    let _ := hsym.quasiCompact 2
    hasseWeilWittVector (symHom 2) ≠
      hasseWeilWittVector (projectiveSpace F 4 ↘ Spec (.of F)) := by
  intro _ _ heq
  have hgh := congrArg (fun W : BigWittVector ℤ ↦ W.ghostComponent 1) heq
  rw [hasseWeilWittVector_symTwo_projectiveTwo hsym,
    hasseWeilWittVector_projectiveSpace 4] at hgh
  simp only [map_add, map_zsmul, map_zero, ← BigWittVector.ghostAddHom_apply 1,
    Finset.sum_range_succ, Finset.sum_range_zero] at hgh
  simp only [BigWittVector.ghostAddHom_apply,
    BigWittVector.ghostComponent_teichmuller _ le_rfl, pow_one, pow_zero, zsmul_eq_mul] at hgh
  norm_num at hgh
  let _ : Fintype F := Fintype.ofFinite F
  have hq_nat : 2 ≤ Nat.card F := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have hq : (2 : ℤ) ≤ (Nat.card F : ℤ) := by exact_mod_cast hq_nat
  nlinarith

end Section4SymmetricPowersSpace

/-! ### 4. Product of Elliptic Curves (`examples.tex`, §4.4) -/

section Section4ProductEllipticCurves

/-- **§4.4 (`examples.tex`, lines 83–87, repaired with $+ 2[q]$)**: For two elliptic curves
$E_1, E_2$ over $F$ with $Z_W(E_i) = [1] - [\alpha_i] - [\beta_i] + [q] \in W(\mathbb{C})$, the
Witt product $Z_W(E_1 \times_F E_2) = Z_W(E_1) *_W Z_W(E_2)$ expands in $W(\mathbb{C})$ as the
15-term sum including $+ 2[q]$ (see `README.md ## Formalization Notes`). -/
theorem hasseWeilWittVector_ellipticCurve_prod
    {X₁ X₂ : Scheme.{u}} (a₁ : X₁ ⟶ Spec (.of F)) (a₂ : X₂ ⟶ Spec (.of F))
    [LocallyOfFiniteType a₁] [QuasiCompact a₁] [LocallyOfFiniteType a₂] [QuasiCompact a₂]
    {α₁ β₁ α₂ β₂ : ℂ}
    (h₁ : HasCurveZetaRoots a₁ 1 (fun _ ↦ α₁) (fun _ ↦ β₁))
    (h₂ : HasCurveZetaRoots a₂ 1 (fun _ ↦ α₂) (fun _ ↦ β₂)) :
    let q : ℂ := (Nat.card F : ℂ)
    BigWittVector.map (Int.castRingHom ℂ) (hasseWeilWittVector (pullback.fst a₁ a₂ ≫ a₁)) =
      BigWittVector.teichmuller 1 - BigWittVector.teichmuller α₁ -
        BigWittVector.teichmuller α₂ - BigWittVector.teichmuller β₁ -
        BigWittVector.teichmuller β₂ + BigWittVector.teichmuller (α₁ * β₂) +
        BigWittVector.teichmuller (α₂ * β₁) + BigWittVector.teichmuller (α₁ * α₂) +
        BigWittVector.teichmuller (β₁ * β₂) - BigWittVector.teichmuller (α₁ * q) -
        BigWittVector.teichmuller (α₂ * q) - BigWittVector.teichmuller (β₁ * q) -
        BigWittVector.teichmuller (β₂ * q) + (2 : ℤ) • BigWittVector.teichmuller q +
        BigWittVector.teichmuller (q ^ 2) := by
  dsimp only
  rw [hasseWeilWittVector_pullback a₁ a₂, map_mul,
    hasseWeilWittVector_ellipticCurve_eq a₁ h₁, hasseWeilWittVector_ellipticCurve_eq a₂ h₂]
  refine BigWittVector.ext_of_ghostComponent fun r hr ↦ ?_
  rw [← BigWittVector.ghostRingHom_apply r hr, ← BigWittVector.ghostRingHom_apply r hr]
  simp only [map_add, map_sub, map_mul, map_zsmul, BigWittVector.ghostRingHom_apply,
    BigWittVector.ghostComponent_teichmuller _ hr]
  ring

/-- **§4.4 (`examples.tex`, lines 89–94, repaired with $+ 2[[\;[q]\;]]$)**: For a product
$X = E_1 \times_F E_2$ of elliptic curves over $F$, Theorem 1.1 expresses
$\sum_{n \ge 0} Z_W(\mathrm{Sym}^n(E_1 \times_F E_2)) u^n$ in $W(W(\mathbb{C}))$ as the
double-Teichmüller sum including $+ 2[[\;[q]\;]]$ (see `README.md ## Formalization Notes`). -/
theorem symPowerWittSeries_ellipticCurve_prod
    {X₁ X₂ : Scheme.{u}} (a₁ : X₁ ⟶ Spec (.of F)) (a₂ : X₂ ⟶ Spec (.of F))
    [LocallyOfFiniteType a₁] [QuasiCompact a₁] [LocallyOfFiniteType a₂] [QuasiCompact a₂]
    {sym : ℕ → Scheme.{u}} {symHom : ∀ n : ℕ, sym n ⟶ Spec (.of F)}
    (hsym : IsSymmetricPowerFamily (pullback.fst a₁ a₂ ≫ a₁) sym symHom)
    {α₁ β₁ α₂ β₂ : ℂ}
    (h₁ : HasCurveZetaRoots a₁ 1 (fun _ ↦ α₁) (fun _ ↦ β₁))
    (h₂ : HasCurveZetaRoots a₂ 1 (fun _ ↦ α₂) (fun _ ↦ β₂)) :
    let q : ℂ := (Nat.card F : ℂ)
    BigWittVector.map (BigWittVector.map (Int.castRingHom ℂ))
        (symPowerWittSeriesOfFamily (pullback.fst a₁ a₂ ≫ a₁) sym symHom hsym) =
      doubleTeichmuller 1 - doubleTeichmuller α₁ -
        doubleTeichmuller α₂ - doubleTeichmuller β₁ -
        doubleTeichmuller β₂ + doubleTeichmuller (α₁ * β₂) +
        doubleTeichmuller (α₂ * β₁) + doubleTeichmuller (α₁ * α₂) +
        doubleTeichmuller (β₁ * β₂) - doubleTeichmuller (α₁ * q) -
        doubleTeichmuller (α₂ * q) - doubleTeichmuller (β₁ * q) -
        doubleTeichmuller (β₂ * q) + (2 : ℤ) • doubleTeichmuller q +
        doubleTeichmuller (q ^ 2) := by
  dsimp only
  rw [symPowerWittSeriesOfFamily_eq_oppositeSeries _ hsym,
    PreLambdaRing.map_oppositeSeries (BigWittVector.map (Int.castRingHom ℂ))
      (fun n P ↦ BigWittVector.map_lambda (Int.castRingHom ℂ) n P),
    hasseWeilWittVector_ellipticCurve_prod a₁ a₂ h₁ h₂]
  simp only [PreLambdaRing.oppositeSeries_add, oppositeSeries_sub, two_zsmul,
    oppositeSeries_teichmuller_eq_doubleTeichmuller]

end Section4ProductEllipticCurves

end Papers.arxiv_1707_03479
