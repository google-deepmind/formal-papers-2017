module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. J. Nikmehr, S. M. Hosseini, "More on the
   Annihilator-Ideal Graph of a Commutative Ring", arXiv:1707.04697v1,
   https://arxiv.org/abs/1707.04697. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Nilpotent.Lemmas
public import Papers.arxiv_1707_04697.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Papers.arxiv_1707_04697.NonReducedInfiniteGirth
import Papers.arxiv_1707_04697.NonReducedNilpotent

/-!
# Infinite-Star Counterexample and Bivariate Quotient Example for Non-Reduced Rings

This module formalizes the genuine-carrier counterexample to the unqualified $K_{1, \infty}$
condition in the non-reduced infinite-girth characterization and the closing bivariate polynomial
quotient example in Section 3 of Nikmehr and Hosseini, *More on the Annihilator-Ideal Graph of a
Commutative Ring* (`arXiv:1707.04697v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_1707_04697.CharTwoInfField`,
  `Papers.arxiv_1707_04697.InfinityConditionSixCounterexampleRing`, and
  `Papers.arxiv_1707_04697.infinity_condition6_counterexample`:
  iterated dual numbers over $\mathrm{Frac}((\mathbb{Z}/2\mathbb{Z})[T])$, showing that a
  non-reduced commutative ring with $|\mathbb{A}(R)^*| \geq 2$ can satisfy
  $\mathbb{AG}(R) \cong K_{1, \infty}$ while $A_I(R) = K_\infty$ has girth $3$ and is not a star
  graph.
- `Papers.arxiv_1707_04697.example5Ideal`, `Papers.arxiv_1707_04697.Example5Ring`,
  `Papers.arxiv_1707_04697.example5X`, `Papers.arxiv_1707_04697.example5Y`, and
  `Papers.arxiv_1707_04697.example5_properties`:
  the polynomial quotient $(\mathbb{Z}/2\mathbb{Z})[X, Y] / (X^2, XY)$ satisfying
  $Z(R) = (x, y) \neq \mathrm{Nil}(R) = (x) = \{0, x\}$, with $\mathrm{Nil}(R)$ a minimal ideal
  and minimal prime ideal and $\mathbb{AG}(R) = A_I(R) \cong K_{1, \infty}$.

## Source correspondence

- Section 3 (`arXiv:1707.04697v1`, Theorem 32 condition `(6)` and Example 33):
  infinite-star behavior for non-reduced rings and Example 33
  $(\mathbb{Z}/2\mathbb{Z})[X, Y] / (X^2, XY)$. Over
  $F = \mathrm{Frac}((\mathbb{Z}/2\mathbb{Z})[T])$, the iterated dual-number ring
  $R = F[\varepsilon_1, \varepsilon_2] / (\varepsilon_1^2, \varepsilon_2^2)$
  is non-reduced with $|\mathbb{A}(R)^*| = \infty$ and $\mathbb{AG}(R) \cong K_{1, \infty}$, yet
  $A_I(R)$ is complete of girth $3$, showing that the unqualified $K_{1, \infty}$ disjunct in
  Theorem 32(6) requires $Z(R) \neq \mathrm{Nil}(R)$ (`infinity_condition6_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_1707_04697

section InfinityConditionSixCounterexample

/-- Base field `Frac((ℤ/2ℤ)[T])` of characteristic `2` used for the `K_{1, ∞}` counterexample. -/
abbrev CharTwoInfField : Type :=
  FractionRing (Polynomial (ZMod 2))

/-- Iterated dual numbers `F[ε₁][ε₂]` over `F = Frac((ℤ/2ℤ)[T])`, isomorphic to
`F[X, Y] / (X^2, Y^2)`. -/
abbrev InfinityConditionSixCounterexampleRing : Type :=
  DualNumber (DualNumber CharTwoInfField)

private lemma charTwoInfField_add_self (a : CharTwoInfField) : a + a = 0 := by
  have h11 : (1 : CharTwoInfField) + 1 = 0 := by
    have hpoly : (1 : Polynomial (ZMod 2)) + 1 = 0 := by
      rw [← map_one Polynomial.C, ← map_add]
      have h2 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [h2, map_zero]
    simpa using congrArg (algebraMap (Polynomial (ZMod 2)) CharTwoInfField) hpoly
  calc a + a = a * (1 + 1) := by ring
    _ = 0 := by rw [h11, mul_zero]

private lemma charTwoInfField_eq_of_add_eq_zero {a b : CharTwoInfField} (h : a + b = 0) :
    a = b := by
  calc a = a + 0 := (add_zero a).symm
    _ = a + (b + b) := by rw [charTwoInfField_add_self b]
    _ = (a + b) + b := (add_assoc a b b).symm
    _ = b := by rw [h, zero_add]

private instance instInfiniteCharTwoInfField : Infinite CharTwoInfField := by
  refine Infinite.of_injective
    (fun n : ℕ ↦ algebraMap (Polynomial (ZMod 2)) CharTwoInfField (Polynomial.X ^ n)) ?_
  intro m n hmn
  have hpoly : (Polynomial.X : Polynomial (ZMod 2)) ^ m = Polynomial.X ^ n :=
    IsFractionRing.injective (Polynomial (ZMod 2)) CharTwoInfField hmn
  have hcoeff := congrArg (fun p : Polynomial (ZMod 2) ↦ p.coeff m) hpoly
  by_cases h : m = n
  · exact h
  · simp [Polynomial.coeff_X_pow, h] at hcoeff

private noncomputable def dMk (a₀ a₁ a₂ a₃ : CharTwoInfField) :
    InfinityConditionSixCounterexampleRing :=
  ⟨⟨a₀, a₁⟩, ⟨a₂, a₃⟩⟩

private noncomputable def dScale (c : CharTwoInfField) : InfinityConditionSixCounterexampleRing :=
  dMk c 0 0 0

private noncomputable def dEps1 : InfinityConditionSixCounterexampleRing :=
  dMk 0 1 0 0

private noncomputable def dEps2 : InfinityConditionSixCounterexampleRing :=
  dMk 0 0 1 0

private noncomputable def dEps12 : InfinityConditionSixCounterexampleRing :=
  dMk 0 0 0 1

private lemma d_ext {u v : InfinityConditionSixCounterexampleRing}
    (h0 : u.fst.fst = v.fst.fst) (h1 : u.fst.snd = v.fst.snd)
    (h2 : u.snd.fst = v.snd.fst) (h3 : u.snd.snd = v.snd.snd) : u = v :=
  TrivSqZeroExt.ext (TrivSqZeroExt.ext h0 h1) (TrivSqZeroExt.ext h2 h3)

@[simp]
private lemma dMk_coords (a₀ a₁ a₂ a₃ : CharTwoInfField) :
    (dMk a₀ a₁ a₂ a₃).fst.fst = a₀ ∧ (dMk a₀ a₁ a₂ a₃).fst.snd = a₁ ∧
      (dMk a₀ a₁ a₂ a₃).snd.fst = a₂ ∧ (dMk a₀ a₁ a₂ a₃).snd.snd = a₃ :=
  ⟨rfl, rfl, rfl, rfl⟩

private lemma d_mul_coords (u v : InfinityConditionSixCounterexampleRing) :
    (u * v).fst.fst = u.fst.fst * v.fst.fst ∧
      (u * v).fst.snd = u.fst.fst * v.fst.snd + u.fst.snd * v.fst.fst ∧
      (u * v).snd.fst = u.fst.fst * v.snd.fst + u.snd.fst * v.fst.fst ∧
      (u * v).snd.snd =
        u.fst.fst * v.snd.snd + u.fst.snd * v.snd.fst +
          u.snd.fst * v.fst.snd + u.snd.snd * v.fst.fst := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · simp [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, smul_eq_mul, add_comm, mul_comm]
  · simp [TrivSqZeroExt.snd_mul, smul_eq_mul, mul_comm]
  · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_add, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, smul_eq_mul]
    ring

private lemma d_mul_eq_dMk (u v : InfinityConditionSixCounterexampleRing) :
    u * v =
      dMk (u.fst.fst * v.fst.fst)
        (u.fst.fst * v.fst.snd + u.fst.snd * v.fst.fst)
        (u.fst.fst * v.snd.fst + u.snd.fst * v.fst.fst)
        (u.fst.fst * v.snd.snd + u.fst.snd * v.snd.fst +
          u.snd.fst * v.fst.snd + u.snd.snd * v.fst.fst) := by
  obtain ⟨m0, m1, m2, m3⟩ := d_mul_coords u v
  exact d_ext m0 m1 m2 m3

private lemma d_sq_eq_dScale (u : InfinityConditionSixCounterexampleRing) :
    u * u = dScale (u.fst.fst ^ 2) := by
  rw [d_mul_eq_dMk, dScale]
  have h1 : u.fst.fst * u.fst.snd + u.fst.snd * u.fst.fst = 0 := by
    rw [mul_comm (u.fst.snd), charTwoInfField_add_self]
  have h2 : u.fst.fst * u.snd.fst + u.snd.fst * u.fst.fst = 0 := by
    rw [mul_comm (u.snd.fst), charTwoInfField_add_self]
  have h3 : u.fst.fst * u.snd.snd + u.fst.snd * u.snd.fst +
      u.snd.fst * u.fst.snd + u.snd.snd * u.fst.fst = 0 := by
    have hsum : u.fst.fst * u.snd.snd + u.fst.snd * u.snd.fst +
        u.snd.fst * u.fst.snd + u.snd.snd * u.fst.fst =
        (u.fst.fst * u.snd.snd + u.fst.fst * u.snd.snd) +
          (u.fst.snd * u.snd.fst + u.fst.snd * u.snd.fst) := by ring
    rw [hsum, charTwoInfField_add_self, charTwoInfField_add_self, add_zero]
  rw [← sq, h1, h2, h3]

private lemma d_isUnit_of_fst_fst_ne_zero {u : InfinityConditionSixCounterexampleRing}
    (ha : u.fst.fst ≠ 0) : IsUnit u := by
  refine isUnit_iff_exists_inv.mpr ⟨dScale ((u.fst.fst)⁻¹ ^ 2) * u, ?_⟩
  calc u * (dScale ((u.fst.fst)⁻¹ ^ 2) * u) = dScale ((u.fst.fst)⁻¹ ^ 2) * (u * u) := by ring
    _ = dScale ((u.fst.fst)⁻¹ ^ 2) * dScale (u.fst.fst ^ 2) := by rw [d_sq_eq_dScale]
    _ = 1 := by
        rw [d_mul_eq_dMk]
        apply d_ext
        · change (u.fst.fst)⁻¹ ^ 2 * u.fst.fst ^ 2 = 1
          rw [← mul_pow, inv_mul_cancel₀ ha, one_pow]
        · simp [dScale]
        · simp [dScale]
        · simp [dScale]

private lemma dEps12_ne_zero : dEps12 ≠ 0 := fun h ↦
  one_ne_zero (α := CharTwoInfField) (by simpa [dEps12] using congrArg (fun z ↦ z.snd.snd) h)

private lemma dEps12_mul_of_fst_fst_eq_zero {v : InfinityConditionSixCounterexampleRing}
    (hv : v.fst.fst = 0) : dEps12 * v = 0 := by
  rw [d_mul_eq_dMk]
  apply d_ext <;> simp [dEps12, hv]

private lemma d_eq_dEps12_mul_dScale {w : InfinityConditionSixCounterexampleRing}
    (h0 : w.fst.fst = 0) (h1 : w.fst.snd = 0) (h2 : w.snd.fst = 0) :
    w = dEps12 * dScale w.snd.snd := by
  rw [d_mul_eq_dMk]
  apply d_ext <;> simp [dEps12, dScale, h0, h1, h2]

private lemma dEps12_mem_of_nonzero_proper {I : Ideal InfinityConditionSixCounterexampleRing}
    (hI0 : I ≠ ⊥) (hItop : I ≠ ⊤) : dEps12 ∈ I := by
  have hfst0 : ∀ u ∈ I, u.fst.fst = 0 := fun u hu ↦ by
    by_contra hne
    exact hItop (Ideal.eq_top_of_isUnit_mem I hu (d_isUnit_of_fst_fst_ne_zero hne))
  obtain ⟨u, huI, hu0⟩ := (Submodule.ne_bot_iff _).mp hI0
  have ha0 : u.fst.fst = 0 := hfst0 u huI
  have hscale : ∀ c : CharTwoInfField, c ≠ 0 →
      (∃ w ∈ I, w = dEps12 * dScale c) → dEps12 ∈ I := by
    rintro c hc ⟨w, hwI, hw⟩
    have heq : w * dScale c⁻¹ = dEps12 := by
      rw [hw, mul_assoc, d_mul_eq_dMk (dScale c) (dScale c⁻¹), d_mul_eq_dMk]
      apply d_ext <;> simp [dEps12, dScale, mul_inv_cancel₀ hc]
    exact heq ▸ I.mul_mem_right (dScale c⁻¹) hwI
  by_cases ha1 : u.fst.snd ≠ 0
  · refine hscale u.fst.snd ha1 ⟨u * dEps2, I.mul_mem_right dEps2 huI, ?_⟩
    rw [d_mul_eq_dMk u dEps2, d_mul_eq_dMk]
    apply d_ext <;> simp [dEps12, dEps2, dScale, ha0]
  · push Not at ha1
    by_cases ha2 : u.snd.fst ≠ 0
    · refine hscale u.snd.fst ha2 ⟨u * dEps1, I.mul_mem_right dEps1 huI, ?_⟩
      rw [d_mul_eq_dMk u dEps1, d_mul_eq_dMk]
      apply d_ext <;> simp [dEps12, dEps1, dScale, ha0, ha1]
    · push Not at ha2
      have ha3 : u.snd.snd ≠ 0 := fun ha3 ↦ hu0 (d_ext ha0 ha1 ha2 ha3)
      exact hscale u.snd.snd ha3 ⟨u, huI, d_eq_dEps12_mul_dScale ha0 ha1 ha2⟩

/-- Counterexample on `R = DualNumber (DualNumber (Frac((ℤ/2ℤ)[T])))` showing that a non-reduced
commutative ring with `|𝔸(R)*| ≥ 2` and `𝔸𝔾(R) ≃g K_{1, ∞}` can have `A_I(R) = ⊤` of girth `3`
rather than a star graph. -/
theorem infinity_condition6_counterexample :
    ¬ IsReduced InfinityConditionSixCounterexampleRing ∧
      2 ≤ ENat.card (AnnihilatingIdealVertex InfinityConditionSixCounterexampleRing) ∧
      IsStarInfGraph (annihilatingIdealGraph InfinityConditionSixCounterexampleRing) ∧
      annihilatorIdealGraph InfinityConditionSixCounterexampleRing = ⊤ ∧
      (annihilatorIdealGraph InfinityConditionSixCounterexampleRing).egirth = 3 ∧
      ¬ IsStarGraph (annihilatorIdealGraph InfinityConditionSixCounterexampleRing) := by
  let R := InfinityConditionSixCounterexampleRing
  have hnr : ¬ IsReduced R := fun hred ↦
    dEps12_ne_zero (IsReduced.eq_zero dEps12 ⟨2, by
      rw [sq, d_sq_eq_dScale]
      apply d_ext <;> simp [dEps12, dScale]⟩)
  have hfst0_of_ne_top : ∀ {I : Ideal R}, I ≠ ⊤ → ∀ u ∈ I, u.fst.fst = 0 := fun hItop u hu ↦ by
    by_contra hne
    exact hItop (Ideal.eq_top_of_isUnit_mem _ hu (d_isUnit_of_fst_fst_ne_zero hne))
  let M : Ideal R := Ideal.span {dEps12}
  have hM0 : M ≠ ⊥ := by simpa [M] using dEps12_ne_zero
  have hM_mul_proper : ∀ {J : Ideal R}, J ≠ ⊤ → M * J = ⊥ := fun {J} hJtop ↦ by
    rw [eq_bot_iff, Ideal.mul_le]
    intro x hx y hy
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [Ideal.mem_bot]
    calc (dEps12 * r) * y = r * (dEps12 * y) := by ring
      _ = 0 := by rw [dEps12_mul_of_fst_fst_eq_zero (hfst0_of_ne_top hJtop y hy), mul_zero]
  have hMtop : M ≠ ⊤ := fun htop ↦ by
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp ((Ideal.eq_top_iff_one M).mp htop)
    have hfst := congrArg (fun z : R ↦ z.fst.fst) hr.symm
    rw [d_mul_eq_dMk] at hfst
    simp [dEps12] at hfst
  have hM_mem : M ∈ nonzeroAnnihilatingIdeals R := by
    refine ⟨hM0, (Submodule.ne_bot_iff _).mpr ⟨dEps12, ?_, dEps12_ne_zero⟩⟩
    rw [Submodule.mem_annihilator]
    intro y hy
    rw [smul_eq_mul, ← Ideal.mem_bot, ← hM_mul_proper hMtop]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self dEps12) hy
  let Mv : AnnihilatingIdealVertex R := ⟨M, hM_mem⟩
  let lineElem : CharTwoInfField → R := fun t ↦ dMk 0 1 t 0
  have hline_mem :
      ∀ t : CharTwoInfField, Ideal.span {lineElem t} ∈ nonzeroAnnihilatingIdeals R := by
    intro t
    have hne0 : lineElem t ≠ 0 := fun h ↦
      one_ne_zero (α := CharTwoInfField)
        (by simpa [lineElem] using congrArg (fun z : R ↦ z.fst.snd) h)
    have hsq0 : lineElem t * lineElem t = 0 := by
      rw [d_sq_eq_dScale]
      apply d_ext <;> simp [lineElem, dScale]
    exact span_singleton_mem_nonzeroAnnihilatingIdeals_iff.mpr ⟨hne0, lineElem t, hne0, hsq0⟩
  let lineVert : CharTwoInfField → AnnihilatingIdealVertex R :=
    fun t ↦ ⟨Ideal.span {lineElem t}, hline_mem t⟩
  have hline_inj : Function.Injective lineVert := by
    intro s t hst
    have hmem : lineElem s ∈ Ideal.span {lineElem t} := by
      have heq : Ideal.span {lineElem s} = Ideal.span {lineElem t} := congrArg Subtype.val hst
      exact heq ▸ Ideal.mem_span_singleton_self (lineElem s)
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hmem
    rw [d_mul_eq_dMk] at hr
    have hr0 : r.fst.fst = 1 := by
      have h1 := congrArg (fun z : R ↦ z.fst.snd) hr
      simpa [lineElem] using h1.symm
    have h2 := congrArg (fun z : R ↦ z.snd.fst) hr
    simpa [lineElem, hr0] using h2
  have hinfV : Infinite (AnnihilatingIdealVertex R) := Infinite.of_injective lineVert hline_inj
  have hcard2 : 2 ≤ ENat.card (AnnihilatingIdealVertex R) := by
    rw [ENat.card_eq_top_of_infinite]
    exact le_top
  have hag_star : annihilatingIdealGraph R = SimpleGraph.starGraph Mv := by
    ext A B
    rw [SimpleGraph.starGraph_adj, annihilatingIdealGraph_adj]
    refine and_congr_right fun hAB ↦ ⟨fun hmul ↦ ?_, ?_⟩
    · by_contra! hnotM
      obtain ⟨hAM, hBM⟩ := hnotM
      have hsub : ∀ {I J : AnnihilatingIdealVertex R}, I ≠ Mv → I.1 * J.1 = ⊥ → J.1 ≤ I.1 := by
        intro I J hIM hIJ
        have hMleI : M ≤ I.1 :=
          Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
            (dEps12_mem_of_nonzero_proper I.2.1 (ne_top_of_mem_nonzeroAnnihilatingIdeals I.2)))
        have hnot_IleM : ¬ I.1 ≤ M := fun hle ↦ hIM (Subtype.ext (le_antisymm hle hMleI))
        obtain ⟨u, huI, huM⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_IleM
        have hu0 : u.fst.fst = 0 :=
          hfst0_of_ne_top (ne_top_of_mem_nonzeroAnnihilatingIdeals I.2) u huI
        have hu12 : u.fst.snd ≠ 0 ∨ u.snd.fst ≠ 0 := by
          by_contra! hboth
          exact huM (Ideal.mem_span_singleton.mpr
            ⟨dScale u.snd.snd, d_eq_dEps12_mul_dScale hu0 hboth.1 hboth.2⟩)
        intro v hvJ
        have hv0 : v.fst.fst = 0 :=
          hfst0_of_ne_top (ne_top_of_mem_nonzeroAnnihilatingIdeals J.2) v hvJ
        have huv0 : u * v = 0 := Ideal.mem_bot.mp (hIJ ▸ Ideal.mul_mem_mul huI hvJ)
        have hdet : u.fst.snd * v.snd.fst = u.snd.fst * v.fst.snd := by
          have hsnd := congrArg (fun z : R ↦ z.snd.snd) huv0
          rw [d_mul_eq_dMk] at hsnd
          simp only [dMk_coords, hu0, hv0, zero_mul, mul_zero, zero_add, add_zero] at hsnd
          exact charTwoInfField_eq_of_add_eq_zero hsnd
        have hlin : ∀ c : CharTwoInfField,
            v.fst.snd = c * u.fst.snd → v.snd.fst = c * u.snd.fst → v ∈ I.1 := by
          intro c hc1 hc2
          let w : R := v - dScale c * u
          have hw_prod : dScale c * u = dMk 0 (c * u.fst.snd) (c * u.snd.fst)
              (c * u.snd.snd) := by
            rw [d_mul_eq_dMk]
            apply d_ext <;> simp [dScale, hu0]
          have hw0 : w.fst.fst = 0 := by
            change v.fst.fst - (dScale c * u).fst.fst = 0
            rw [hw_prod, (dMk_coords _ _ _ _).1, hv0, sub_zero]
          have hw1 : w.fst.snd = 0 := by
            change v.fst.snd - (dScale c * u).fst.snd = 0
            rw [hw_prod, (dMk_coords _ _ _ _).2.1, hc1, sub_self]
          have hw2 : w.snd.fst = 0 := by
            change v.snd.fst - (dScale c * u).snd.fst = 0
            rw [hw_prod, (dMk_coords _ _ _ _).2.2.1, hc2, sub_self]
          have hwM : w ∈ M :=
            Ideal.mem_span_singleton.mpr ⟨dScale w.snd.snd, d_eq_dEps12_mul_dScale hw0 hw1 hw2⟩
          have hv_eq : v = w + dScale c * u := (sub_add_cancel v (dScale c * u)).symm
          rw [hv_eq]
          exact I.1.add_mem (hMleI hwM) (I.1.mul_mem_left (dScale c) huI)
        rcases hu12 with hu1 | hu2
        · refine hlin (v.fst.snd * (u.fst.snd)⁻¹)
            (by rw [mul_assoc, inv_mul_cancel₀ hu1, mul_one]) ?_
          calc v.snd.fst = (u.fst.snd)⁻¹ * (u.fst.snd * v.snd.fst) := by
                rw [← mul_assoc, inv_mul_cancel₀ hu1, one_mul]
            _ = (u.fst.snd)⁻¹ * (u.snd.fst * v.fst.snd) := by rw [hdet]
            _ = (v.fst.snd * (u.fst.snd)⁻¹) * u.snd.fst := by ring
        · refine hlin (v.snd.fst * (u.snd.fst)⁻¹) ?_
            (by rw [mul_assoc, inv_mul_cancel₀ hu2, mul_one])
          calc v.fst.snd = (u.snd.fst)⁻¹ * (u.snd.fst * v.fst.snd) := by
                rw [← mul_assoc, inv_mul_cancel₀ hu2, one_mul]
            _ = (u.snd.fst)⁻¹ * (u.fst.snd * v.snd.fst) := by rw [← hdet]
            _ = (v.snd.fst * (u.snd.fst)⁻¹) * u.fst.snd := by ring
      exact hAB (Subtype.ext (le_antisymm (hsub hBM (mul_comm A.1 B.1 ▸ hmul)) (hsub hAM hmul)))
    · rintro (rfl | rfl)
      · exact hM_mul_proper (ne_top_of_mem_nonzeroAnnihilatingIdeals B.2)
      · rw [mul_comm]
        exact hM_mul_proper (ne_top_of_mem_nonzeroAnnihilatingIdeals A.2)
  have hisStarInf : IsStarInfGraph (annihilatingIdealGraph R) :=
    (isStarInfGraph_iff (annihilatingIdealGraph R)).mpr ⟨hinfV, ⟨Mv, hag_star⟩⟩
  have hnil_all : ∀ K : AnnihilatingIdealVertex R, IsNilpotent K.1 := by
    intro K
    refine ⟨3, ?_⟩
    rw [Ideal.zero_eq_bot, eq_bot_iff]
    have hKle : K.1 * K.1 ≤ M := by
      rw [Ideal.mul_le]
      intro u hu v hv
      have hu0 : u.fst.fst = 0 :=
        hfst0_of_ne_top (ne_top_of_mem_nonzeroAnnihilatingIdeals K.2) u hu
      have hv0 : v.fst.fst = 0 :=
        hfst0_of_ne_top (ne_top_of_mem_nonzeroAnnihilatingIdeals K.2) v hv
      obtain ⟨m0, m1, m2, _⟩ := d_mul_coords u v
      exact Ideal.mem_span_singleton.mpr ⟨dScale (u * v).snd.snd,
        d_eq_dEps12_mul_dScale (by simp [m0, hu0]) (by simp [m1, hu0, hv0])
          (by simp [m2, hu0, hv0])⟩
    have hpow3 : K.1 ^ 3 = (K.1 * K.1) * K.1 := by ring
    rw [hpow3]
    exact (Ideal.mul_mono_left hKle).trans
      (le_of_eq (hM_mul_proper (ne_top_of_mem_nonzeroAnnihilatingIdeals K.2)))
  have hai_top : annihilatorIdealGraph R = ⊤ := by
    ext A B
    rw [SimpleGraph.top_adj]
    refine ⟨fun h ↦ h.ne, fun hne ↦ ?_⟩
    have hcomp := annihilatorIdealGraph_induce_nilpotent_eq_top R
    let A' : {K : AnnihilatingIdealVertex R | IsNilpotent K.1} := ⟨A, hnil_all A⟩
    let B' : {K : AnnihilatingIdealVertex R | IsNilpotent K.1} := ⟨B, hnil_all B⟩
    have hne' : A' ≠ B' := fun h ↦ hne (congrArg Subtype.val h)
    exact (SimpleGraph.induce_adj).mp (hcomp ▸ (SimpleGraph.top_adj A' B').mpr hne')
  have hegirth3 : (annihilatorIdealGraph R).egirth = 3 := by
    have hneM : ∀ t : CharTwoInfField, lineVert t ≠ Mv := fun t h ↦
      one_ne_zero (α := CharTwoInfField) (by
        have heq : Ideal.span {lineElem t} = M := congrArg Subtype.val h
        have hmem : lineElem t ∈ M := heq ▸ Ideal.mem_span_singleton_self (lineElem t)
        obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hmem
        rw [d_mul_eq_dMk] at hr
        have := congrArg (fun z : R ↦ z.fst.snd) hr
        simpa [lineElem, dEps12] using this.symm)
    let v₀ := lineVert 0
    let v₁ := lineVert 1
    have h01 : v₀ ≠ v₁ := fun h ↦ zero_ne_one (hline_inj h)
    have hadj01 : (annihilatorIdealGraph R).Adj v₀ v₁ :=
      hai_top ▸ (SimpleGraph.top_adj v₀ v₁).mpr h01
    have hadj1M : (annihilatorIdealGraph R).Adj v₁ Mv :=
      hai_top ▸ (SimpleGraph.top_adj v₁ Mv).mpr (hneM 1)
    have hadjM0 : (annihilatorIdealGraph R).Adj Mv v₀ :=
      hai_top ▸ (SimpleGraph.top_adj Mv v₀).mpr (hneM 0).symm
    let w : (annihilatorIdealGraph R).Walk v₀ v₀ :=
      .cons hadj01 (.cons hadj1M (.cons hadjM0 .nil))
    have hw : w.IsCycle := by
      rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
      dsimp [w]
      exact ⟨(SimpleGraph.Walk.IsPath.nil.cons (by simpa using hadjM0.ne)).cons
        (by simpa using ⟨hadj1M.ne, hadj01.symm.ne⟩), by simp⟩
    exact le_antisymm (hw.egirth_le_length.trans_eq (by simp [w])) SimpleGraph.three_le_egirth
  have hnotStar : ¬ IsStarGraph (annihilatorIdealGraph R) := fun hs ↦ by
    have htop := isStarGraph_egirth_eq_top hs
    rw [hegirth3] at htop
    exact absurd htop (by decide)
  exact ⟨hnr, hcard2, hisStarInf, hai_top, hegirth3, hnotStar⟩

end InfinityConditionSixCounterexample

section ExampleFive

/-- Defining ideal `(X^2, X * Y)` of `(ℤ/2ℤ)[X, Y]` for the closing example of Section 3. -/
noncomputable abbrev example5Ideal : Ideal (MvPolynomial (Fin 2) (ZMod 2)) :=
  Ideal.span {MvPolynomial.X 0 ^ 2, MvPolynomial.X 0 * MvPolynomial.X 1}

/-- The bivariate quotient ring `(ℤ/2ℤ)[X, Y] / (X^2, X * Y)`. -/
abbrev Example5Ring : Type :=
  MvPolynomial (Fin 2) (ZMod 2) ⧸ example5Ideal

/-- Image `x` of `X` in `Example5Ring = (ℤ/2ℤ)[X, Y] / (X^2, X * Y)`. -/
noncomputable def example5X : Example5Ring :=
  Ideal.Quotient.mk example5Ideal (MvPolynomial.X 0)

/-- Image `y` of `Y` in `Example5Ring = (ℤ/2ℤ)[X, Y] / (X^2, X * Y)`. -/
noncomputable def example5Y : Example5Ring :=
  Ideal.Quotient.mk example5Ideal (MvPolynomial.X 1)

private noncomputable def example5EvalY : Example5Ring →+* Polynomial (ZMod 2) :=
  Ideal.Quotient.lift example5Ideal
    (MvPolynomial.eval₂Hom Polynomial.C (fun i : Fin 2 ↦ if i.1 = 0 then 0 else Polynomial.X))
    (by
      intro a ha
      refine Submodule.span_induction (p := fun z _ ↦
        MvPolynomial.eval₂Hom Polynomial.C (fun i : Fin 2 ↦ if i.1 = 0 then 0 else Polynomial.X) z =
          0) ?_ (map_zero _) (fun _ _ _ _ h1 h2 ↦ by rw [map_add, h1, h2, add_zero])
        (fun r _ _ h1 ↦ by rw [smul_eq_mul, map_mul, h1, mul_zero]) ha
      rintro z (rfl | rfl) <;> simp)

private noncomputable def example5EvalDual : Example5Ring →+* DualNumber (ZMod 2) :=
  Ideal.Quotient.lift example5Ideal
    (MvPolynomial.eval₂Hom (TrivSqZeroExt.inlHom (ZMod 2) (ZMod 2))
      (fun i : Fin 2 ↦ if i.1 = 0 then TrivSqZeroExt.inr 1 else 0))
    (by
      intro a ha
      refine Submodule.span_induction (p := fun z _ ↦
        MvPolynomial.eval₂Hom (TrivSqZeroExt.inlHom (ZMod 2) (ZMod 2))
          (fun i : Fin 2 ↦ if i.1 = 0 then TrivSqZeroExt.inr 1 else 0) z = 0) ?_ (map_zero _)
        (fun _ _ _ _ h1 h2 ↦ by rw [map_add, h1, h2, add_zero])
        (fun r _ _ h1 ↦ by rw [smul_eq_mul, map_mul, h1, mul_zero]) ha
      rintro z (rfl | rfl)
      · rw [sq, map_mul]
        ext <;> simp
      · simp)

private noncomputable def example5InclY : Polynomial (ZMod 2) →+* Example5Ring :=
  Polynomial.eval₂RingHom (Ideal.Quotient.mk example5Ideal |>.comp MvPolynomial.C) example5Y

private lemma example5EvalY_inclY (q : Polynomial (ZMod 2)) :
    example5EvalY (example5InclY q) = q := by
  refine Polynomial.induction_on' q ?_ ?_
  · intro p₁ p₂ h₁ h₂
    rw [map_add, map_add, h₁, h₂]
  · intro n a
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]
    have hC : example5EvalY (example5InclY (Polynomial.C a)) = Polynomial.C a := by
      simp [example5InclY, example5EvalY]
    have hX : example5EvalY (example5InclY Polynomial.X) = Polynomial.X := by
      simp [example5InclY, example5Y, example5EvalY]
    rw [hC, hX]

private lemma example5_normal_form (r : Example5Ring) :
    ∃ (c : ZMod 2) (q : Polynomial (ZMod 2)),
      r = algebraMap (ZMod 2) Example5Ring c * example5X + example5InclY q := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
  have hx2 : example5X * example5X = 0 := by
    change Ideal.Quotient.mk example5Ideal _ * Ideal.Quotient.mk example5Ideal _ = 0
    rw [← map_mul, ← sq, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_insert _ _)
  have hxy : example5X * example5Y = 0 := by
    change Ideal.Quotient.mk example5Ideal _ * Ideal.Quotient.mk example5Ideal _ = 0
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, Polynomial.C a, ?_⟩
    simp [example5InclY]
  | add p₁ p₂ ih₁ ih₂ =>
    obtain ⟨c₁, q₁, h₁⟩ := ih₁
    obtain ⟨c₂, q₂, h₂⟩ := ih₂
    refine ⟨c₁ + c₂, q₁ + q₂, ?_⟩
    rw [map_add, h₁, h₂, map_add, map_add]
    ring
  | mul_X p i ih =>
    obtain ⟨c, q, hq⟩ := ih
    fin_cases i
    · refine ⟨q.eval 0, 0, ?_⟩
      change Ideal.Quotient.mk example5Ideal (p * MvPolynomial.X 0) = _
      rw [map_mul, hq, show Ideal.Quotient.mk example5Ideal (MvPolynomial.X 0) = example5X from rfl,
        add_mul, mul_assoc, hx2, mul_zero, zero_add, map_zero, add_zero]
      suffices hqx : ∀ f : Polynomial (ZMod 2),
          example5InclY f * example5X =
            algebraMap (ZMod 2) Example5Ring (f.eval 0) * example5X from hqx q
      intro f
      refine Polynomial.induction_on' f ?_ ?_
      · intro f₁ f₂ hf₁ hf₂
        rw [map_add, add_mul, hf₁, hf₂, Polynomial.eval_add, map_add, add_mul]
      · intro n a
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
        have hCa : example5InclY (Polynomial.C a) = algebraMap (ZMod 2) Example5Ring a := by
          simp [example5InclY]; rfl
        have hXy : example5InclY Polynomial.X = example5Y := by
          simp [example5InclY]
        rw [hCa, hXy]
        rcases n with _ | k
        · simp
        · have lhs0 :
              algebraMap (ZMod 2) Example5Ring a * example5Y ^ (k + 1) * example5X = 0 := by
            calc algebraMap (ZMod 2) Example5Ring a * example5Y ^ (k + 1) * example5X
                = algebraMap (ZMod 2) Example5Ring a * example5Y ^ k *
                    (example5X * example5Y) := by ring
              _ = 0 := by rw [hxy, mul_zero]
          rw [lhs0]
          simp [zero_pow (Nat.succ_ne_zero k)]
    · refine ⟨0, q * Polynomial.X, ?_⟩
      change Ideal.Quotient.mk example5Ideal (p * MvPolynomial.X 1) = _
      rw [map_mul, hq, show Ideal.Quotient.mk example5Ideal (MvPolynomial.X 1) = example5Y from rfl,
        add_mul, mul_assoc, hxy, mul_zero, zero_add, map_zero, zero_mul, zero_add, map_mul]
      simp [example5InclY]

/-- Complete verification of the closing example `Example5Ring = (ℤ/2ℤ)[X, Y] / (X^2, X * Y)`:
`R` is non-reduced, `Z(R) = (x, y)`, `Nil(R) = (x) = {0, x}`, `Z(R) ≠ Nil(R)`, `Nil(R)` is a
minimal ideal and a minimal prime ideal of `R`, and `𝔸𝔾(R) = A_I(R) ≃g K_{1, ∞}`. -/
theorem example5_properties :
    ¬ IsReduced Example5Ring ∧
      zeroDivisors Example5Ring = (Ideal.span {example5X, example5Y} : Set Example5Ring) ∧
      nilradical Example5Ring = Ideal.span {example5X} ∧
      (nilradical Example5Ring : Set Example5Ring) = {0, example5X} ∧
      (nilradical Example5Ring : Set Example5Ring) ≠ zeroDivisors Example5Ring ∧
      IsAtom (nilradical Example5Ring) ∧
      (nilradical Example5Ring).IsPrime ∧
      nilradical Example5Ring ∈ minimalPrimes Example5Ring ∧
      annihilatingIdealGraph Example5Ring = annihilatorIdealGraph Example5Ring ∧
      IsStarInfGraph (annihilatorIdealGraph Example5Ring) ∧
      IsStarInfGraph (annihilatingIdealGraph Example5Ring) := by
  have hx2 : example5X * example5X = 0 := by
    change Ideal.Quotient.mk example5Ideal _ * Ideal.Quotient.mk example5Ideal _ = 0
    rw [← map_mul, ← sq, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_insert _ _)
  have hxy : example5X * example5Y = 0 := by
    change Ideal.Quotient.mk example5Ideal _ * Ideal.Quotient.mk example5Ideal _ = 0
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have hevalY_x : example5EvalY example5X = 0 := by simp [example5X, example5EvalY]
  have hevalY_y : example5EvalY example5Y = Polynomial.X := by simp [example5Y, example5EvalY]
  have hevalD_x : example5EvalDual example5X = TrivSqZeroExt.inr 1 := by
    simp [example5X, example5EvalDual]
  have hx0 : example5X ≠ 0 := fun h ↦ one_ne_zero (α := ZMod 2) (by
    have := congrArg TrivSqZeroExt.snd (hevalD_x.symm.trans (h ▸ map_zero example5EvalDual))
    simp at this)
  have hnr : ¬ IsReduced Example5Ring := fun hred ↦
    hx0 (IsReduced.eq_zero example5X ⟨2, by simpa [sq] using hx2⟩)
  have hunique : ∀ c : ZMod 2, ∀ q : Polynomial (ZMod 2),
      algebraMap (ZMod 2) Example5Ring c * example5X + example5InclY q = 0 → c = 0 ∧ q = 0 := by
    intro c q h0
    have hq : q = 0 := by
      have h1 := congrArg example5EvalY h0
      rw [map_add, map_mul, hevalY_x, mul_zero, zero_add, example5EvalY_inclY, map_zero] at h1
      exact h1
    subst hq
    rw [map_zero, add_zero] at h0
    have h2 := congrArg (fun z ↦ (example5EvalDual z).snd) h0
    have halg : example5EvalDual (algebraMap (ZMod 2) Example5Ring c) = TrivSqZeroExt.inl c := by
      have hca : algebraMap (ZMod 2) Example5Ring c =
          Ideal.Quotient.mk example5Ideal (MvPolynomial.C c) := rfl
      rw [hca]
      simp [example5EvalDual]
    rw [map_mul, halg, hevalD_x, map_zero] at h2
    exact ⟨by simpa using h2, rfl⟩
  have hspan_x_set : (Ideal.span {example5X} : Set Example5Ring) = {0, example5X} := by
    ext r
    simp only [SetLike.mem_coe, Ideal.mem_span_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨s, rfl⟩
      obtain ⟨c, q, rfl⟩ := example5_normal_form s
      have hqx : example5X * example5InclY q =
          algebraMap (ZMod 2) Example5Ring (q.eval 0) * example5X := by
        refine Polynomial.induction_on' q ?_ ?_
        · intro q₁ q₂ h₁ h₂
          rw [map_add, mul_add, h₁, h₂, Polynomial.eval_add, map_add, add_mul]
        · intro n a
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
          have hCa : example5InclY (Polynomial.C a) = algebraMap (ZMod 2) Example5Ring a := by
            simp [example5InclY]; rfl
          have hXy : example5InclY Polynomial.X = example5Y := by simp [example5InclY]
          rw [hCa, hXy]
          rcases n with _ | k
          · simp [mul_comm]
          · have lhs0 :
                example5X * (algebraMap (ZMod 2) Example5Ring a * example5Y ^ (k + 1)) = 0 := by
              calc example5X * (algebraMap (ZMod 2) Example5Ring a * example5Y ^ (k + 1))
                  = algebraMap (ZMod 2) Example5Ring a * example5Y ^ k *
                      (example5X * example5Y) := by ring
                _ = 0 := by rw [hxy, mul_zero]
            rw [lhs0]
            simp [zero_pow (Nat.succ_ne_zero k)]
      have hmul : example5X * (algebraMap (ZMod 2) Example5Ring c * example5X +
          example5InclY q) = algebraMap (ZMod 2) Example5Ring (q.eval 0) * example5X := by
        calc example5X * (algebraMap (ZMod 2) Example5Ring c * example5X + example5InclY q)
            = algebraMap (ZMod 2) Example5Ring c * (example5X * example5X) +
                example5X * example5InclY q := by ring
          _ = algebraMap (ZMod 2) Example5Ring (q.eval 0) * example5X := by
                rw [hx2, mul_zero, zero_add, hqx]
      rw [hmul]
      have hz2 : ∀ d : ZMod 2, d = 0 ∨ d = 1 := by decide
      rcases hz2 (q.eval 0) with hd | hd <;> simp [hd]
    · rintro (rfl | rfl)
      · exact ⟨0, (mul_zero example5X).symm⟩
      · exact ⟨1, (mul_one example5X).symm⟩
  have hnil_eq : nilradical Example5Ring = Ideal.span {example5X} := by
    apply le_antisymm
    · intro r ⟨n, hn⟩
      obtain ⟨c, q, rfl⟩ := example5_normal_form r
      have hqn : q ^ n = 0 := by
        have h1 := congrArg example5EvalY (Ideal.mem_bot.mp hn)
        rw [map_pow, map_add, map_mul, hevalY_x, mul_zero, zero_add, example5EvalY_inclY,
          map_zero] at h1
        exact h1
      have hq0 : q = 0 := IsReduced.eq_zero q ⟨n, hqn⟩
      rw [hq0, map_zero, add_zero, Ideal.mem_span_singleton]
      exact ⟨algebraMap (ZMod 2) Example5Ring c, mul_comm _ _⟩
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact ⟨2, Ideal.mem_bot.mpr (by simpa [sq] using hx2)⟩
  have hnil_set : (nilradical Example5Ring : Set Example5Ring) = {0, example5X} :=
    hnil_eq ▸ hspan_x_set
  have hZ_eq : zeroDivisors Example5Ring =
      (Ideal.span {example5X, example5Y} : Set Example5Ring) := by
    ext r
    constructor
    · rintro ⟨s, hs0, hrs⟩
      obtain ⟨c, q, rfl⟩ := example5_normal_form r
      by_cases hq0 : q.eval 0 = 0
      · have hq_div : Polynomial.X ∣ q := by simpa using Polynomial.dvd_iff_isRoot.mpr hq0
        obtain ⟨q₁, rfl⟩ := hq_div
        rw [map_mul, show example5InclY Polynomial.X = example5Y from by simp [example5InclY]]
        refine Ideal.add_mem _ ?_ ?_
        · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
        · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
      · exfalso
        have hq1 : q.eval 0 = 1 := by
          have hz2 : ∀ d : ZMod 2, d = 0 ∨ d = 1 := by decide
          exact (hz2 (q.eval 0)).resolve_left hq0
        have hq_ne0 : q ≠ 0 := fun h ↦ by simp [h] at hq1
        obtain ⟨d, p, rfl⟩ := example5_normal_form s
        have hp0 : p = 0 := by
          have hqp : q * p = 0 := by
            have h1 := congrArg example5EvalY hrs
            rw [map_mul, map_add, map_add, map_mul, map_mul, hevalY_x, mul_zero, mul_zero,
              zero_add, zero_add, example5EvalY_inclY, example5EvalY_inclY, map_zero] at h1
            exact h1
          exact (mul_eq_zero.mp hqp).resolve_left hq_ne0
        subst hp0
        rw [map_zero, add_zero] at hrs hs0
        obtain ⟨t, ht⟩ := Polynomial.dvd_iff_isRoot.mpr (by simp [hq1] : (q - 1).eval 0 = 0)
        simp only [map_zero, sub_zero] at ht
        have hq_eq : q = 1 + Polynomial.X * t := eq_add_of_sub_eq' ht
        have hincl_q : example5InclY q = 1 + example5Y * example5InclY t := by
          rw [hq_eq, map_add, map_one, map_mul]
          simp [example5InclY]
        have hprod : (algebraMap (ZMod 2) Example5Ring c * example5X + example5InclY q) *
            (algebraMap (ZMod 2) Example5Ring d * example5X) =
            algebraMap (ZMod 2) Example5Ring d * example5X := by
          rw [hincl_q]
          calc (algebraMap (ZMod 2) Example5Ring c * example5X +
                (1 + example5Y * example5InclY t)) *
              (algebraMap (ZMod 2) Example5Ring d * example5X)
              = algebraMap (ZMod 2) Example5Ring c * algebraMap (ZMod 2) Example5Ring d *
                  (example5X * example5X) +
                algebraMap (ZMod 2) Example5Ring d * example5X +
                algebraMap (ZMod 2) Example5Ring d * example5InclY t *
                  (example5X * example5Y) := by ring
            _ = algebraMap (ZMod 2) Example5Ring d * example5X := by
                  rw [hx2, hxy, mul_zero, mul_zero, zero_add, add_zero]
        exact hs0 (hprod ▸ hrs)
    · intro hr
      refine ⟨example5X, hx0, ?_⟩
      refine Submodule.span_induction (p := fun z _ ↦ z * example5X = 0) ?_
        (zero_mul _) (fun _ _ _ _ h1 h2 ↦ by rw [add_mul, h1, h2, add_zero])
        (fun a b _ hb ↦ by rw [smul_eq_mul, mul_assoc, hb, mul_zero]) hr
      rintro z (rfl | hzy)
      · exact hx2
      · rw [Set.mem_singleton_iff.mp hzy, mul_comm, hxy]
  have hy_not_nil : example5Y ∉ (nilradical Example5Ring : Set Example5Ring) := by
    rw [hnil_set, Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (hy0 | hyx)
    · have := congrArg example5EvalY hy0
      rw [hevalY_y, map_zero] at this
      exact Polynomial.X_ne_zero this
    · have := congrArg example5EvalY hyx
      rw [hevalY_y, hevalY_x] at this
      exact Polynomial.X_ne_zero this
  have hZ_ne : (nilradical Example5Ring : Set Example5Ring) ≠ zeroDivisors Example5Ring := by
    intro heq
    apply hy_not_nil
    rw [heq, hZ_eq]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have hatom : IsAtom (nilradical Example5Ring) := by
    refine ⟨by rw [hnil_eq]; simpa using hx0, fun K hK ↦ ?_⟩
    by_contra hK0
    obtain ⟨z, hzK, hz0⟩ := (Submodule.ne_bot_iff _).mp hK0
    have hz_in : z ∈ ({0, example5X} : Set Example5Ring) := by
      rw [← hnil_set, SetLike.mem_coe]
      exact hK.le hzK
    rcases hz_in with rfl | rfl
    · exact hz0 rfl
    · exact hK.ne (le_antisymm hK.le
        (hnil_eq ▸ Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hzK)))
  have hprime : (nilradical Example5Ring).IsPrime := by
    have hker : RingHom.ker example5EvalY = nilradical Example5Ring := by
      ext r
      rw [RingHom.mem_ker, hnil_eq]
      obtain ⟨c, q, rfl⟩ := example5_normal_form r
      have hev : example5EvalY (algebraMap (ZMod 2) Example5Ring c * example5X +
          example5InclY q) = q := by
        rw [map_add, map_mul, hevalY_x, mul_zero, zero_add, example5EvalY_inclY]
      rw [hev]
      constructor
      · intro hq0
        rw [hq0, map_zero, add_zero, Ideal.mem_span_singleton]
        exact ⟨algebraMap (ZMod 2) Example5Ring c, mul_comm _ _⟩
      · intro hmem
        have hin : algebraMap (ZMod 2) Example5Ring c * example5X + example5InclY q ∈
            ({0, example5X} : Set Example5Ring) := by
          rw [← hspan_x_set, SetLike.mem_coe]
          exact hmem
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hin
        rcases hin with h0 | hx_eq
        · exact (hunique c q h0).2
        · have hsub : algebraMap (ZMod 2) Example5Ring (c - 1) * example5X + example5InclY q =
              0 := by
            rw [map_sub, map_one, sub_mul, one_mul]
            calc algebraMap (ZMod 2) Example5Ring c * example5X - example5X + example5InclY q
                = (algebraMap (ZMod 2) Example5Ring c * example5X + example5InclY q) -
                    example5X := by ring
              _ = 0 := by rw [hx_eq, sub_self]
          exact (hunique (c - 1) q hsub).2
    rw [← hker]
    exact RingHom.ker_isPrime example5EvalY
  have hminPrime : nilradical Example5Ring ∈ minimalPrimes Example5Ring :=
    ⟨⟨hprime, bot_le⟩, fun P ⟨hP, _⟩ _ ↦ by
      intro r hr
      obtain ⟨n, hn⟩ := hr
      exact Ideal.IsPrime.mem_of_pow_mem hP n ((Ideal.mem_bot.mp hn).symm ▸ P.zero_mem)⟩
  have hcard2 : 2 ≤ ENat.card (AnnihilatingIdealVertex Example5Ring) := by
    let vx : AnnihilatingIdealVertex Example5Ring :=
      ⟨Ideal.span {example5X}, span_singleton_mem_nonzeroAnnihilatingIdeals_iff.mpr
        ⟨hx0, example5X, hx0, hx2⟩⟩
    have hy0 : example5Y ≠ 0 := fun h ↦ by
      have := congrArg example5EvalY h
      simp [hevalY_y] at this
    let vy : AnnihilatingIdealVertex Example5Ring :=
      ⟨Ideal.span {example5Y}, span_singleton_mem_nonzeroAnnihilatingIdeals_iff.mpr
        ⟨hy0, example5X, hx0, mul_comm example5Y example5X ▸ hxy⟩⟩
    have hvxy : vx ≠ vy := fun h ↦ hy_not_nil (by
      rw [SetLike.mem_coe, hnil_eq, show Ideal.span {example5X} = Ideal.span {example5Y} from
        congrArg Subtype.val h]
      exact Ideal.mem_span_singleton_self example5Y)
    let f : Bool → AnnihilatingIdealVertex Example5Ring := fun b ↦ if b then vx else vy
    have hf : Function.Injective f := by
      intro a b hab
      cases a <;> cases b <;> dsimp [f] at hab
      · rfl
      · exact absurd hab hvxy.symm
      · exact absurd hab hvxy
      · rfl
    have hc2 : ENat.card Bool = 2 := by rw [ENat.card_eq_coe_fintype_card]; rfl
    exact hc2.symm.trans_le (ENat.card_le_card_of_injective hf)
  have htfae := annihilatorIdealGraph_egirth_eq_top_tfae_of_not_isReduced hnr hcard2
  have h4 : (nilradical Example5Ring).IsPrime ∧
      (((nilradical Example5Ring : Set Example5Ring) = zeroDivisors Example5Ring ∧
          ENat.card (AnnihilatingIdealVertex Example5Ring) = 2) ∨
        ((nilradical Example5Ring : Set Example5Ring) ≠ zeroDivisors Example5Ring ∧
          IsAtom (nilradical Example5Ring))) := ⟨hprime, Or.inr ⟨hZ_ne, hatom⟩⟩
  have h3 := (htfae.out 4 3).mp h4
  have h5 := (htfae.out 4 5).mp h4
  have h6 := (htfae.out 4 6).mp h4
  have hnotTwo : ∀ G : SimpleGraph (AnnihilatingIdealVertex Example5Ring), ¬ IsStarTwoGraph G := by
    intro G htwo
    obtain ⟨hc2, _⟩ := (isStarTwoGraph_iff G).mp htwo
    let vy2 : Ideal Example5Ring := Ideal.span {example5Y ^ 2}
    have hy2_0 : example5Y ^ 2 ≠ 0 := fun h ↦ by
      have := congrArg example5EvalY h
      rw [map_pow, hevalY_y, map_zero] at this
      exact pow_ne_zero 2 Polynomial.X_ne_zero this
    have hvy2_mem : vy2 ∈ nonzeroAnnihilatingIdeals Example5Ring :=
      span_singleton_mem_nonzeroAnnihilatingIdeals_iff.mpr ⟨hy2_0, example5X, hx0, by
        calc example5Y ^ 2 * example5X = example5Y * (example5X * example5Y) := by ring
          _ = 0 := by rw [hxy, mul_zero]⟩
    let u₀ : AnnihilatingIdealVertex Example5Ring :=
      ⟨Ideal.span {example5X}, span_singleton_mem_nonzeroAnnihilatingIdeals_iff.mpr
        ⟨hx0, example5X, hx0, hx2⟩⟩
    let u₁ : AnnihilatingIdealVertex Example5Ring :=
      ⟨Ideal.span {example5Y}, span_singleton_mem_nonzeroAnnihilatingIdeals_iff.mpr
        ⟨fun h ↦ hy2_0 (by rw [h, zero_pow (by decide)]), example5X, hx0,
          mul_comm example5Y example5X ▸ hxy⟩⟩
    let u₂ : AnnihilatingIdealVertex Example5Ring := ⟨vy2, hvy2_mem⟩
    have h01 : u₀ ≠ u₁ := fun h ↦ hy_not_nil (by
      rw [SetLike.mem_coe, hnil_eq, show Ideal.span {example5X} = Ideal.span {example5Y} from
        congrArg Subtype.val h]
      exact Ideal.mem_span_singleton_self example5Y)
    have h02 : u₀ ≠ u₂ := fun h ↦ by
      have hmem : example5Y ^ 2 ∈ ({0, example5X} : Set Example5Ring) := by
        rw [← hspan_x_set, SetLike.mem_coe, show Ideal.span {example5X} = vy2 from
          congrArg Subtype.val h]
        exact Ideal.mem_span_singleton_self (example5Y ^ 2)
      rcases hmem with h0 | hx_eq
      · exact hy2_0 h0
      · have := congrArg example5EvalY hx_eq
        rw [map_pow, hevalY_y, hevalY_x] at this
        exact pow_ne_zero 2 Polynomial.X_ne_zero this
    have h12 : u₁ ≠ u₂ := fun h ↦ by
      have hmem : example5Y ∈ vy2 := by
        rw [← show Ideal.span {example5Y} = vy2 from congrArg Subtype.val h]
        exact Ideal.mem_span_singleton_self example5Y
      obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp hmem
      have := congrArg (fun p ↦ (example5EvalY p).coeff 1) hs
      rw [hevalY_y, Polynomial.coeff_X_one, map_mul, map_pow, hevalY_y, sq, mul_assoc,
        Polynomial.coeff_X_mul, Polynomial.coeff_X_mul_zero] at this
      exact one_ne_zero this
    let g : Fin 3 → AnnihilatingIdealVertex Example5Ring
      | 0 => u₀
      | 1 => u₁
      | 2 => u₂
    have hg : Function.Injective g := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp [g] at hij
      · rfl
      · exact absurd hij h01
      · exact absurd hij h02
      · exact absurd hij.symm h01
      · rfl
      · exact absurd hij h12
      · exact absurd hij.symm h02
      · exact absurd hij.symm h12
      · rfl
    have h3le : (3 : ℕ∞) ≤ ENat.card (AnnihilatingIdealVertex Example5Ring) := by
      have hc3 : ENat.card (Fin 3) = 3 := by rw [ENat.card_eq_coe_fintype_card]; rfl
      exact hc3.symm.trans_le (ENat.card_le_card_of_injective hg)
    rw [hc2] at h3le
    exact absurd h3le (by decide)
  exact ⟨hnr, hZ_eq, hnil_eq, hnil_set, hZ_ne, hatom, hprime, hminPrime, h3.1,
    h5.resolve_left (hnotTwo _), (h6.resolve_left (hnotTwo _)).1⟩

end ExampleFive

end Papers.arxiv_1707_04697
