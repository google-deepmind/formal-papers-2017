module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Arthur J. Parzygnat, "Discrete probabilistic and algebraic
dynamics: a stochastic commutative Gelfand-Naimark Theorem", arXiv:1708.00091
(v2), https://arxiv.org/abs/1708.00091. Original paper copyright (c) 2017 Arthur
J. Parzygnat, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.CategoryTheory.FintypeCat
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Categories for Finite Probability Theory

Formalization of Section 2.2 ("Some categories for finite probability theory") of
Arthur J. Parzygnat, *"Discrete probabilistic and algebraic dynamics: a stochastic commutative
Gelfand-Naimark Theorem"*, `arXiv:1708.00091v2`
(`states_arXiv_v2.tex`, lines 782–1315).

## Main declarations

* **Finite probability measures (`FinProbMeas`)**: `FinProbMeas`, `FinProbMeas.measureSet`,
  `FinProbMeas.dirac`, `FinProbMeas.le_one`, `FinProbMeas.measureSet_nonneg`,
  `FinProbMeas.measureSet_univ`, `FinProbMeas.measureSet_le_one`, `FinProbMeas.toPMF`,
  `FinProbMeas.toProbabilityMeasure`, `FinProbMeas.ofProbabilityMeasure`,
  `FinProbMeas.equivProbabilityMeasure`, `FinProbMeas.toProbabilityMeasure_dirac`.
* **Categories `FinSetFun` and `FinProb`**: `FinSetFun`, `FinProb`, `FinProb.of`,
  `FinProb.Hom`, `FinProb.instCategory`, `dieMeas`, `dieSpace`, `parityMeas`, `paritySpace`,
  `dieParityHom`.
* **Stochastic maps and `FinSetStoch`**: `FinSetStoch`, `FinSetStoch.of`, `StochHom`,
  `StochHom.entry`, `StochHom.diracStoch`, `StochHom.comp`, `FinSetStoch.instCategory`,
  `iterStoch`, `initialHomEquiv`, `initialHomEquiv_comp`.
* **Deterministic inclusion functor**: `deltaFunctor` (`FintypeCat ⥤ FinSetStoch`) and its
  faithfulness instance.
* **Concrete stochastic processes**: `randomWalkWeight`, `randomWalkStoch`,
  `randomWalkWeight_sum_ne_one_two`, `randomWalkWeight_sum_ne_one_one`, `heatFlowWeight`,
  `heatFlow20`.

## Source correspondence

Anchored to `states_arXiv_v2.tex` (Section 2.2):

* Finite probability space and subset measure (lines 786–807): `FinProbMeas`,
  `FinProbMeas.measureSet`, `FinProbMeas.le_one`, `FinProbMeas.measureSet_nonneg`,
  `FinProbMeas.measureSet_univ`, `FinProbMeas.measureSet_le_one`.
* Definition 2.6, Equation (2.7): `FinProb.Hom`,
  `FinProb.Hom.measure_preserving`.
* Example 2.8: `dieMeas`, `dieSpace`, `parityMeas`, `paritySpace`, `dieParityHom`.
* Notation 2.12: `FinProb`, `FinSetFun`.
* Definition 2.13: `StochHom`, `StochHom.entry`.
* Example 2.17, Equation (2.19): `FinProbMeas.dirac`,
  `deltaFunctor`.
* Example 2.21: `randomWalkWeight`, `randomWalkStoch` (under the standard
  non-degeneracy hypothesis `3 ≤ N` ensuring $i + 1 \not\equiv i - 1 \pmod N$),
  `randomWalkWeight_sum_ne_one_two`, `randomWalkWeight_sum_ne_one_one`.
* Example 2.23: `initialHomEquiv`.
* Composition and Notation 2.27: `StochHom.diracStoch`, `StochHom.comp`,
  `FinSetStoch`, `FinSetStoch.instCategory`, `deltaFunctor`, `iterStoch`,
  `initialHomEquiv_comp`.
* Equation (2.33), Figure 1: `heatFlowWeight`, `heatFlow20`.

-/

@[expose] public section

open CategoryTheory
open scoped BigOperators

namespace Papers.arxiv_1708_00091

universe u

section FinProbMeasSection

/-- A probability measure on a finite set $X$: a function $p : X \to \mathbb{R}$ with
nonnegative entries summing to $1$. -/
structure FinProbMeas (X : Type u) [Fintype X] : Type u where
  /-- The underlying point-mass function $x \mapsto p_x$. -/
  val : X → ℝ
  /-- Nonnegativity $p(x) \ge 0$ for all $x \in X$. -/
  nonneg : ∀ x : X, 0 ≤ val x
  /-- Normalization $\sum_{x \in X} p(x) = 1$. -/
  sum_eq_one : ∑ x : X, val x = 1

namespace FinProbMeas

section Basic

variable {X : Type u} [Fintype X]

/-- Coercion of `FinProbMeas X` to its underlying point-mass function `X → ℝ`. -/
instance instFunLike : FunLike (FinProbMeas X) X ℝ where
  coe p := p.val
  coe_injective p q h := by
    cases p
    cases q
    simp only [mk.injEq]
    exact h

/-- Extensionality for finite probability measures: equality holds iff point masses agree. -/
@[ext]
protected theorem ext {p q : FinProbMeas X} (h : ∀ x : X, p x = q x) : p = q :=
  DFunLike.ext p q h

/-- Unfolding formula for the underlying function of `FinProbMeas`. -/
lemma coe_def (p : FinProbMeas X) : (p : X → ℝ) = p.val := rfl

@[simp]
lemma mk_apply (f : X → ℝ) (h1 : ∀ x, 0 ≤ f x) (h2 : ∑ x, f x = 1) (x : X) :
    (⟨f, h1, h2⟩ : FinProbMeas X) x = f x := rfl

@[simp]
lemma val_eq_apply (p : FinProbMeas X) (x : X) : p.val x = p x := rfl

/-- Every value of a finite probability measure is nonnegative. -/
lemma apply_nonneg (p : FinProbMeas X) (x : X) : 0 ≤ p x := p.nonneg x

@[simp]
lemma sum_apply_eq_one (p : FinProbMeas X) : ∑ x : X, p x = 1 := p.sum_eq_one

/-- Every point probability $p(x)$ is bounded above by $1$. -/
theorem le_one (p : FinProbMeas X) (x : X) : p x ≤ 1 := by
  rw [← p.sum_apply_eq_one]
  exact Finset.single_le_sum (fun y _ ↦ p.apply_nonneg y) (Finset.mem_univ x)

/-- Every point probability $p(x)$ belongs to $[0, 1]$. -/
theorem mem_Icc (p : FinProbMeas X) (x : X) : p x ∈ Set.Icc 0 1 :=
  ⟨p.apply_nonneg x, p.le_one x⟩

/-- Any finite type supporting a probability measure is nonempty. -/
theorem nonempty (p : FinProbMeas X) : Nonempty X := by
  by_contra h
  have hEmpty : IsEmpty X := not_nonempty_iff.mp h
  have hzero : ∑ x : X, p x = 0 := Finset.sum_eq_zero fun x _ ↦ (hEmpty.false x).elim
  linarith [p.sum_apply_eq_one]

/-- Every finite probability measure assigns strictly positive probability to some point. -/
theorem exists_pos (p : FinProbMeas X) : ∃ x : X, 0 < p x := by
  by_contra h
  push Not at h
  have hzero : ∑ x : X, p x = 0 :=
    Finset.sum_eq_zero fun x _ ↦ le_antisymm (h x) (p.apply_nonneg x)
  linarith [p.sum_apply_eq_one]

/-- The probability assigned to a subset $E \subseteq X$ by $p(E) := \sum_{x \in E} p_x$. -/
def measureSet (p : FinProbMeas X) (E : Finset X) : ℝ :=
  ∑ x ∈ E, p x

/-- Unfolding formula for `FinProbMeas.measureSet`. -/
lemma measureSet_def (p : FinProbMeas X) (E : Finset X) :
    p.measureSet E = ∑ x ∈ E, p x := rfl

@[simp]
lemma measureSet_empty (p : FinProbMeas X) : p.measureSet ∅ = 0 := by
  simp [measureSet]

@[simp]
lemma measureSet_singleton (p : FinProbMeas X) (x : X) : p.measureSet {x} = p x := by
  simp [measureSet]

@[simp]
lemma measureSet_univ (p : FinProbMeas X) : p.measureSet Finset.univ = 1 := by
  simp [measureSet]

/-- The measure $p(E)$ of any subset $E \subseteq X$ is nonnegative. -/
theorem measureSet_nonneg (p : FinProbMeas X) (E : Finset X) : 0 ≤ p.measureSet E :=
  Finset.sum_nonneg fun x _ ↦ p.apply_nonneg x

/-- Monotonicity of `FinProbMeas.measureSet` under subset inclusion. -/
theorem measureSet_mono (p : FinProbMeas X) {E F : Finset X} (h : E ⊆ F) :
    p.measureSet E ≤ p.measureSet F :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun x _ _ ↦ p.apply_nonneg x

/-- The measure $p(E)$ of any subset $E \subseteq X$ is at most $1$. -/
theorem measureSet_le_one (p : FinProbMeas X) (E : Finset X) : p.measureSet E ≤ 1 := by
  calc
    p.measureSet E ≤ p.measureSet Finset.univ := p.measureSet_mono (Finset.subset_univ E)
    _ = 1 := p.measureSet_univ

/-- Finite additivity of `FinProbMeas.measureSet` on disjoint subsets. -/
theorem measureSet_union_disjoint (p : FinProbMeas X) [DecidableEq X] {E F : Finset X}
    (h : Disjoint E F) :
    p.measureSet (E ∪ F) = p.measureSet E + p.measureSet F :=
  Finset.sum_union h

/-- The Kronecker delta (Dirac point-mass) probability measure at $x \in X$
(Equation (2.19)). -/
noncomputable def dirac (x : X) : FinProbMeas X where
  val y := @ite ℝ (y = x) (Classical.propDecidable (y = x)) 1 0
  nonneg y := by
    by_cases h : y = x
    · simp [h]
    · simp [h]
  sum_eq_one := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy
      simp [hy]
    · intro hx
      exact (hx (Finset.mem_univ x)).elim

@[simp]
lemma dirac_self (x : X) : dirac x x = 1 := by
  change @ite ℝ (x = x) (Classical.propDecidable (x = x)) 1 0 = 1
  simp

@[simp]
lemma dirac_of_ne {x y : X} (h : y ≠ x) : dirac x y = 0 := by
  change @ite ℝ (y = x) (Classical.propDecidable (y = x)) 1 0 = 0
  simp [h]

@[simp]
lemma dirac_apply [DecidableEq X] (x y : X) :
    dirac x y = if y = x then 1 else 0 := by
  by_cases h : y = x
  · simp [h]
  · simp [h]

/-- Symmetry of the Kronecker delta $\delta_{xy} = \delta_{yx}$. -/
lemma dirac_symm (x y : X) : dirac x y = dirac y x := by
  by_cases h : x = y
  · subst h; rfl
  · rw [dirac_of_ne (Ne.symm h), dirac_of_ne h]

@[simp]
lemma measureSet_dirac_of_mem {x : X} {E : Finset X} (hx : x ∈ E) :
    (dirac x).measureSet E = 1 := by
  rw [measureSet_def, Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    exact dirac_of_ne hy
  · intro hnx
    exact (hnx hx).elim

@[simp]
lemma measureSet_dirac_of_notMem {x : X} {E : Finset X} (hx : x ∉ E) :
    (dirac x).measureSet E = 0 := by
  rw [measureSet_def]
  exact Finset.sum_eq_zero fun y hy ↦ dirac_of_ne fun hxy ↦ hx (hxy ▸ hy)

@[simp]
lemma measureSet_dirac [DecidableEq X] (x : X) (E : Finset X) :
    (dirac x).measureSet E = if x ∈ E then 1 else 0 := by
  by_cases hx : x ∈ E <;> simp [hx]

/-- Summing a function against `dirac x` on the left recovers its value at $x$. -/
lemma sum_dirac_mul (x : X) (f : X → ℝ) :
    ∑ y : X, dirac x y * f y = f x := by
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    simp [dirac_of_ne hy]
  · intro hx
    exact (hx (Finset.mem_univ x)).elim

/-- Summing a function against `dirac x` on the right recovers its value at $x$. -/
lemma sum_mul_dirac (x : X) (f : X → ℝ) :
    ∑ y : X, f y * dirac x y = f x := by
  simp_rw [mul_comm (f _) (dirac x _)]
  exact sum_dirac_mul x f

/-- Summing a function against `dirac · x` on the left recovers its value at $x$. -/
lemma sum_dirac_symm_mul (x : X) (f : X → ℝ) :
    ∑ y : X, dirac y x * f y = f x := by
  simp_rw [dirac_symm _ x]
  exact sum_dirac_mul x f

end Basic

section ProbabilityMeasureBridge

open MeasureTheory
open scoped ENNReal NNReal

variable {X : Type u} [Fintype X]

/-- The `PMF` associated to a `FinProbMeas`. -/
noncomputable def toPMF (p : FinProbMeas X) : PMF X :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal (p x))
    (by rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ p.apply_nonneg x, p.sum_apply_eq_one,
      ENNReal.ofReal_one])

@[simp]
lemma toPMF_apply (p : FinProbMeas X) (x : X) :
    p.toPMF x = ENNReal.ofReal (p x) := rfl

/-- Conversion from `FinProbMeas X` to Mathlib's `MeasureTheory.ProbabilityMeasure X`. -/
noncomputable def toProbabilityMeasure [MeasurableSpace X] (p : FinProbMeas X) :
    ProbabilityMeasure X :=
  p.toPMF.toMeasure.toProbabilityMeasure

@[simp]
lemma toProbabilityMeasure_dirac [MeasurableSpace X] (x : X) :
    (dirac x).toProbabilityMeasure = diracProba x := by
  apply ProbabilityMeasure.toMeasure_injective
  have hp : (dirac x).toPMF = PMF.pure x := by
    ext y
    by_cases h : y = x
    · simp [h]
    · simp [h]
  simp only [toProbabilityMeasure, Measure.coe_toProbabilityMeasure, hp, diracProba,
    ProbabilityMeasure.coe_mk]
  exact PMF.toMeasure_pure x

variable [MeasurableSpace X] [DiscreteMeasurableSpace X]

@[simp]
lemma toProbabilityMeasure_apply_singleton (p : FinProbMeas X) (x : X) :
    (p.toProbabilityMeasure {x} : ℝ) = p x := by
  rw [← ProbabilityMeasure.measureReal_eq_coe_coeFn]
  simp only [toProbabilityMeasure, Measure.coe_toProbabilityMeasure, Measure.real]
  rw [p.toPMF.toMeasure_apply_singleton x (measurableSet_singleton x), toPMF_apply,
    ENNReal.toReal_ofReal (p.apply_nonneg x)]

@[simp]
lemma toProbabilityMeasure_apply_finset (p : FinProbMeas X) (E : Finset X) :
    (p.toProbabilityMeasure (E : Set X) : ℝ) = p.measureSet E := by
  rw [← ProbabilityMeasure.measureReal_eq_coe_coeFn]
  simp only [toProbabilityMeasure, Measure.coe_toProbabilityMeasure, Measure.real]
  rw [p.toPMF.toMeasure_apply_finset E, ENNReal.toReal_sum fun x _ ↦ p.toPMF.apply_ne_top x]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [toPMF_apply, ENNReal.toReal_ofReal (p.apply_nonneg x)]

/-- Conversion from `MeasureTheory.ProbabilityMeasure X` to `FinProbMeas X` on a finite
discrete measurable space. -/
noncomputable def ofProbabilityMeasure (μ : ProbabilityMeasure X) : FinProbMeas X where
  val x := (μ {x} : ℝ)
  nonneg x := NNReal.coe_nonneg _
  sum_eq_one := by
    have hsum := PMF.sum_toReal_eq_one (μ : Measure X).toPMF
    refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans hsum
    rw [← ProbabilityMeasure.measureReal_eq_coe_coeFn, Measure.real, Measure.toPMF_apply]

@[simp]
lemma ofProbabilityMeasure_apply (μ : ProbabilityMeasure X) (x : X) :
    ofProbabilityMeasure μ x = (μ {x} : ℝ) := rfl

@[simp]
lemma ofProbabilityMeasure_toProbabilityMeasure (p : FinProbMeas X) :
    ofProbabilityMeasure p.toProbabilityMeasure = p := by
  ext x
  simp

@[simp]
lemma toProbabilityMeasure_ofProbabilityMeasure (μ : ProbabilityMeasure X) :
    (ofProbabilityMeasure μ).toProbabilityMeasure = μ := by
  apply ProbabilityMeasure.toMeasure_injective
  have hmeas : ((ofProbabilityMeasure μ).toPMF).toMeasure = (μ : Measure X) := by
    rw [← Measure.toPMF_toMeasure (μ := (μ : Measure X))]
    congr 1
    ext x
    rw [toPMF_apply, ofProbabilityMeasure_apply, ← ProbabilityMeasure.measureReal_eq_coe_coeFn,
      Measure.real, Measure.toPMF_apply, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact hmeas

/-- Canonical bijection between `FinProbMeas X` and `MeasureTheory.ProbabilityMeasure X`
when `X` is finite with a discrete measurable space. -/
noncomputable def equivProbabilityMeasure : FinProbMeas X ≃ ProbabilityMeasure X where
  toFun := toProbabilityMeasure
  invFun := ofProbabilityMeasure
  left_inv := ofProbabilityMeasure_toProbabilityMeasure
  right_inv := toProbabilityMeasure_ofProbabilityMeasure

@[simp]
lemma equivProbabilityMeasure_apply (p : FinProbMeas X) :
    equivProbabilityMeasure p = p.toProbabilityMeasure := rfl

@[simp]
lemma equivProbabilityMeasure_symm_apply (μ : ProbabilityMeasure X) :
    equivProbabilityMeasure.symm μ = ofProbabilityMeasure μ := rfl

end ProbabilityMeasureBridge

end FinProbMeas

end FinProbMeasSection

section FinSetFunAndFinProb

/-- The category $\mathbf{FinSetFun}$ of finite sets and functions (Notation 2.12),
identified with Mathlib's `FintypeCat`. -/
abbrev FinSetFun := FintypeCat

/-- Objects of the category $\mathbf{FinProb}$ (Notation 2.12): finite probability spaces
$(X, p)$ consisting of a finite set and a finite probability measure on it. -/
structure FinProb : Type (u + 1) where
  /-- The underlying finite set as an object of `FintypeCat`. -/
  carrier : FintypeCat.{u}
  /-- The `Fintype` instance on `carrier`. -/
  [fintype : Fintype carrier]
  /-- The finite probability measure on `carrier`. -/
  prob : FinProbMeas carrier

namespace FinProb

/-- Coercion from an object of `FinProb` to its underlying sample type. -/
instance : CoeSort FinProb.{u} (Type u) :=
  ⟨fun P ↦ P.carrier⟩

/-- The bundled `Fintype` structure on an object of `FinProb`. -/
instance (P : FinProb.{u}) : Fintype P :=
  P.fintype

/-- Construct a `FinProb` object from a type with a `Fintype` instance and a `FinProbMeas`. -/
abbrev of (X : Type u) [Fintype X] (p : FinProbMeas X) : FinProb.{u} :=
  ⟨FintypeCat.of X, p⟩

/-- Unfolding formula for the measure of `FinProb.of`. -/
lemma of_prob (X : Type u) [Fintype X] (p : FinProbMeas X) :
    (of X p).prob = p := rfl

/-- A probability-preserving function from $(X, p)$ to $(Y, q)$
(Definition 2.6, Equation (2.7)). -/
structure Hom (P Q : FinProb.{u}) : Type u where
  /-- The underlying function between sample spaces. -/
  toFun : P → Q
  /-- Probability preservation $q_y = \sum_{x \in f^{-1}(y)} p_x$ for all $y \in Y$. -/
  measure_preserving :
    ∀ y : Q, Q.prob y =
      ∑ x ∈ @Finset.filter P (fun x ↦ toFun x = y) (Classical.decPred _) Finset.univ,
        P.prob x

namespace Hom

/-- Coercion of a `FinProb.Hom P Q` morphism to its underlying function `P → Q`. -/
instance {P Q : FinProb.{u}} : FunLike (Hom P Q) P Q where
  coe f := f.toFun
  coe_injective f g h := by
    cases f
    cases g
    simp only [mk.injEq]
    exact h

/-- Extensionality for `FinProb.Hom` via pointwise equality. -/
@[ext]
protected theorem ext {P Q : FinProb.{u}} {f g : Hom P Q} (h : ∀ x : P, f x = g x) :
    f = g :=
  DFunLike.ext f g h

@[simp]
lemma toFun_eq_coe {P Q : FinProb.{u}} (f : Hom P Q) : f.toFun = f := rfl

@[simp]
lemma mk_apply {P Q : FinProb.{u}} (f : P → Q)
    (hf : ∀ y : Q, Q.prob y =
      ∑ x ∈ @Finset.filter P (fun x ↦ f x = y) (Classical.decPred _) Finset.univ, P.prob x)
    (x : P) : (⟨f, hf⟩ : Hom P Q) x = f x := rfl

/-- Characterization of `measure_preserving` using an explicit `[DecidableEq Q]` instance. -/
lemma measure_preserving_eq {P Q : FinProb.{u}} (f : Hom P Q) [DecidableEq Q] (y : Q) :
    Q.prob y = ∑ x ∈ Finset.univ.filter (fun x ↦ f x = y), P.prob x := by
  rw [f.measure_preserving y, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases h : f x = y <;> simp [h, Hom.toFun_eq_coe]

/-- The identity probability-preserving map on $(P, p)$. -/
protected def id (P : FinProb.{u}) : Hom P P where
  toFun := id
  measure_preserving y := by
    rw [Finset.sum_filter]
    symm
    refine (Finset.sum_eq_single y ?_ ?_).trans (by simp)
    · intro x _ hx
      simp [hx]
    · intro hy
      exact (hy (Finset.mem_univ y)).elim

/-- Composition of probability-preserving maps. -/
protected def comp {P Q R : FinProb.{u}} (g : Hom Q R) (f : Hom P Q) : Hom P R where
  toFun := g ∘ f
  measure_preserving z := by
    classical
    rw [g.measure_preserving z, Finset.sum_filter]
    simp only [Hom.toFun_eq_coe]
    have hrew : ∀ y : Q,
        (if g y = z then Q.prob y else 0) =
          ∑ x : P, if g y = z ∧ f x = y then P.prob x else 0 := by
      intro y
      by_cases hgy : g y = z
      · simp only [hgy, ↓reduceIte]
        rw [f.measure_preserving y, Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hfx : f x = y
        · simp [hfx]
        · simp [hfx]
      · simp [hgy]
    simp_rw [hrew]
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_eq_single (f x)]
    · by_cases hgfx : g (f x) = z <;> simp [hgfx]
    · intro y _ hy
      simp [Ne.symm hy]
    · intro hfx
      exact (hfx (Finset.mem_univ (f x))).elim

end Hom

/-- Category structure on `FinProb` with ordinary function composition (Notation 2.12). -/
instance instCategory : CategoryTheory.Category FinProb.{u} where
  Hom := Hom
  id := Hom.id
  comp f g := Hom.comp g f
  id_comp f := by exact Hom.ext fun _ ↦ rfl
  comp_id f := by exact Hom.ext fun _ ↦ rfl
  assoc f g h := by exact Hom.ext fun _ ↦ rfl

/-- Coercion from a morphism `P ⟶ Q` in `FinProb` to its underlying function `P → Q`. -/
instance {P Q : FinProb.{u}} : CoeFun (P ⟶ Q) (fun _ ↦ P → Q) :=
  ⟨fun f ↦ DFunLike.coe (F := Hom P Q) f⟩

/-- Extensionality for morphisms in `FinProb`. -/
@[ext]
lemma hom_ext {P Q : FinProb.{u}} {f g : P ⟶ Q} (h : ∀ x : P, f x = g x) : f = g :=
  Hom.ext h

@[simp]
lemma id_apply (P : FinProb.{u}) (x : P) : (𝟙 P : P ⟶ P) x = x := rfl

@[simp]
lemma comp_apply {P Q R : FinProb.{u}} (f : P ⟶ Q) (g : Q ⟶ R) (x : P) :
    (f ≫ g) x = g (f x) := rfl

end FinProb

section DieExample

/-- The uniform probability measure assigning $1/6$ to each face of a six-sided die
(Example 2.8). -/
noncomputable def dieMeas : FinProbMeas (Fin 6) where
  val _ := (1 : ℝ) / 6
  nonneg _ := by norm_num
  sum_eq_one := by norm_num

@[simp]
lemma dieMeas_apply (i : Fin 6) : dieMeas i = (1 : ℝ) / 6 := rfl

/-- The finite probability space of a fair six-sided die (Example 2.8). -/
noncomputable def dieSpace : FinProb.{0} :=
  FinProb.of (Fin 6) dieMeas

@[simp]
lemma dieSpace_prob : dieSpace.prob = dieMeas := rfl

/-- The uniform probability measure assigning $1/2$ to `false` (odd) and `true` (even)
(Example 2.8). -/
noncomputable def parityMeas : FinProbMeas Bool where
  val _ := (1 : ℝ) / 2
  nonneg _ := by norm_num
  sum_eq_one := by norm_num

@[simp]
lemma parityMeas_apply (b : Bool) : parityMeas b = (1 : ℝ) / 2 := rfl

/-- The finite probability space of parity outcomes $\{O, E\}$ modeled on `Bool`
(Example 2.8). -/
noncomputable def paritySpace : FinProb.{0} :=
  FinProb.of Bool parityMeas

@[simp]
lemma paritySpace_prob : paritySpace.prob = parityMeas := rfl

/-- The parity map `fun i : Fin 6 ↦ (i.val % 2 == 0)` as a probability-preserving morphism
`dieSpace ⟶ paritySpace` in `FinProb` (Example 2.8). -/
noncomputable def dieParityHom : dieSpace ⟶ paritySpace where
  toFun i := i.val % 2 == 0
  measure_preserving y := by
    change parityMeas y =
      ∑ x ∈ @Finset.filter (Fin 6) (fun i : Fin 6 ↦ (i.val % 2 == 0) = y)
        (Classical.decPred _) Finset.univ, dieMeas x
    rw [Finset.sum_filter]
    cases y
    · simp only [parityMeas, dieMeas, Fin.sum_univ_six, Fin.val_zero, Fin.val_one, Fin.val_two]
      norm_num
    · simp only [parityMeas, dieMeas, Fin.sum_univ_six, Fin.val_zero, Fin.val_one, Fin.val_two]
      norm_num

@[simp]
lemma dieParityHom_apply (i : Fin 6) : dieParityHom i = (i.val % 2 == 0) := rfl

end DieExample

end FinSetFunAndFinProb

section FinSetStochSection

/-- Objects of the category $\mathbf{FinSetStoch}$ (Notation 2.27):
finite types bundled with their `Fintype` structure. -/
structure FinSetStoch : Type (u + 1) where
  /-- The underlying finite type. -/
  carrier : Type u
  /-- The `Fintype` instance on `carrier`. -/
  [fintype : Fintype carrier]

namespace FinSetStoch

/-- Coercion from an object of `FinSetStoch` to its underlying finite type. -/
instance : CoeSort FinSetStoch.{u} (Type u) :=
  ⟨carrier⟩

/-- The bundled `Fintype` structure on an object of `FinSetStoch`. -/
instance (X : FinSetStoch.{u}) : Fintype X :=
  X.fintype

/-- Default singleton finite set object in `FinSetStoch`. -/
instance : Inhabited FinSetStoch.{u} :=
  ⟨⟨PUnit⟩⟩

/-- Construct an object of `FinSetStoch` from a finite type. -/
abbrev of (X : Type u) [Fintype X] : FinSetStoch.{u} :=
  ⟨X⟩

/-- Unfolding formula for the underlying carrier of `FinSetStoch.of`. -/
lemma of_carrier (X : Type u) [Fintype X] : (of X : Type u) = X := rfl

end FinSetStoch

/-- A stochastic map $f : X \rightsquigarrow Y$ between finite sets
(Definition 2.13), assigning a probability measure $f(x) \in \mathrm{Pr}(Y)$
to each $x \in X$. -/
structure StochHom (X Y : FinSetStoch.{u}) : Type u where
  /-- The underlying assignment $x \mapsto f(x) \in \mathrm{Pr}(Y)$. -/
  toFun : X → FinProbMeas Y

namespace StochHom

/-- Coercion of a stochastic map `StochHom X Y` to its underlying function `X → FinProbMeas Y`. -/
instance {X Y : FinSetStoch.{u}} : FunLike (StochHom X Y) X (FinProbMeas Y) where
  coe f := f.toFun
  coe_injective f g h := by
    cases f
    cases g
    simp only [mk.injEq]
    exact h

/-- Extensionality for stochastic maps `StochHom X Y`. -/
@[ext]
protected theorem ext {X Y : FinSetStoch.{u}} {f g : StochHom X Y}
    (h : ∀ x : X, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Matrix entry $f_{yx} := f(x)(y)$ of a stochastic map $f : X \rightsquigarrow Y$
(Definition 2.13). -/
def entry {X Y : FinSetStoch.{u}} (f : StochHom X Y) (y : Y) (x : X) : ℝ :=
  f x y

/-- Unfolding formula for `StochHom.entry`. -/
lemma entry_def {X Y : FinSetStoch.{u}} (f : StochHom X Y) (y : Y) (x : X) :
    f.entry y x = f x y := rfl

@[simp]
lemma entry_apply {X Y : FinSetStoch.{u}} (f : StochHom X Y) (y : Y) (x : X) :
    f.entry y x = f x y := rfl

@[simp]
lemma toFun_eq_coe {X Y : FinSetStoch.{u}} (f : StochHom X Y) : f.toFun = f := rfl

@[simp]
lemma mk_apply {X Y : FinSetStoch.{u}} (toFun : X → FinProbMeas Y) (x : X) :
    (⟨toFun⟩ : StochHom X Y) x = toFun x := rfl

/-- The identity stochastic map on $X$ sending each $x \in X$ to the Kronecker delta measure
$\delta_x$. -/
noncomputable def diracStoch (X : FinSetStoch.{u}) : StochHom X X where
  toFun := FinProbMeas.dirac

@[simp]
lemma diracStoch_apply (X : FinSetStoch.{u}) (x : X) :
    diracStoch X x = FinProbMeas.dirac x := rfl

/-- Composition of stochastic maps: $(g \circ f)_{zx} := \sum_{y \in Y} g_{zy} f_{yx}$. -/
def comp {X Y Z : FinSetStoch.{u}} (g : StochHom Y Z) (f : StochHom X Y) : StochHom X Z where
  toFun x :=
    { val := fun z ↦ ∑ y : Y, g y z * f x y
      nonneg := fun z ↦ Finset.sum_nonneg fun y _ ↦
        mul_nonneg ((g y).apply_nonneg z) ((f x).apply_nonneg y)
      sum_eq_one := by
        calc
          ∑ z : Z, ∑ y : Y, g y z * f x y
              = ∑ y : Y, ∑ z : Z, g y z * f x y := Finset.sum_comm
          _ = ∑ y : Y, (∑ z : Z, g y z) * f x y := by
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              rw [Finset.sum_mul]
          _ = ∑ y : Y, 1 * f x y := by
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              rw [(g y).sum_apply_eq_one]
          _ = ∑ y : Y, f x y := by simp
          _ = 1 := (f x).sum_apply_eq_one }

/-- Unfolding formula for `StochHom.comp`. -/
lemma comp_def {X Y Z : FinSetStoch.{u}} (g : StochHom Y Z) (f : StochHom X Y)
    (x : X) (z : Z) :
    comp g f x z = ∑ y : Y, g y z * f x y := rfl

end StochHom

namespace FinSetStoch

/-- Category structure on `FinSetStoch` (Notation 2.27). -/
noncomputable instance instCategory : CategoryTheory.Category FinSetStoch.{u} where
  Hom := StochHom
  id := StochHom.diracStoch
  comp f g := StochHom.comp g f
  id_comp f := by
    exact StochHom.ext fun x ↦ FinProbMeas.ext fun z ↦
      FinProbMeas.sum_mul_dirac x (fun y ↦ f y z)
  comp_id f := by
    exact StochHom.ext fun x ↦ FinProbMeas.ext fun z ↦
      FinProbMeas.sum_dirac_symm_mul z (fun y ↦ f x y)
  assoc f g h := by
    refine StochHom.ext fun w ↦ FinProbMeas.ext fun z ↦ ?_
    simp only [StochHom.comp_def, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    ring

/-- Coercion from a morphism `X ⟶ Y` in `FinSetStoch` to `X → FinProbMeas Y`. -/
instance {X Y : FinSetStoch.{u}} : CoeFun (X ⟶ Y) (fun _ ↦ X → FinProbMeas Y) :=
  ⟨fun f ↦ DFunLike.coe (F := StochHom X Y) f⟩

/-- Extensionality for morphisms in `FinSetStoch`. -/
@[ext]
lemma hom_ext {X Y : FinSetStoch.{u}} {f g : X ⟶ Y} (h : ∀ x : X, f x = g x) : f = g :=
  StochHom.ext h

@[simp]
lemma id_apply (X : FinSetStoch.{u}) (x : X) :
    (𝟙 X : X ⟶ X) x = FinProbMeas.dirac x := rfl

@[simp]
lemma comp_apply {X Y Z : FinSetStoch.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) (z : Z) :
    (f ≫ g) x z = ∑ y : Y, g y z * f x y := rfl

/-- The $n$-th composition power $f^n : X \rightsquigarrow X$ of a stochastic endomorphism
(representing $n$ time steps of a discrete-time Markov chain). -/
noncomputable def iterStoch {X : FinSetStoch.{u}} (f : X ⟶ X) : ℕ → (X ⟶ X)
  | 0 => 𝟙 X
  | n + 1 => iterStoch f n ≫ f

@[simp]
lemma iterStoch_zero {X : FinSetStoch.{u}} (f : X ⟶ X) : iterStoch f 0 = 𝟙 X := rfl

@[simp]
lemma iterStoch_succ {X : FinSetStoch.{u}} (f : X ⟶ X) (n : ℕ) :
    iterStoch f (n + 1) = iterStoch f n ≫ f := rfl

/-- The first composition power `iterStoch f 1` equals `f`. -/
lemma iterStoch_one {X : FinSetStoch.{u}} (f : X ⟶ X) : iterStoch f 1 = f := by
  simp

/-- Shifting one step to the left in `iterStoch`. -/
lemma iterStoch_succ_left {X : FinSetStoch.{u}} (f : X ⟶ X) (n : ℕ) :
    iterStoch f (n + 1) = f ≫ iterStoch f n := by
  induction n with
  | zero => simp
  | succ k ih =>
    calc
      iterStoch f (k + 2) = iterStoch f (k + 1) ≫ f := rfl
      _ = (f ≫ iterStoch f k) ≫ f := by rw [ih]
      _ = f ≫ (iterStoch f k ≫ f) := Category.assoc _ _ _
      _ = f ≫ iterStoch f (k + 1) := rfl

/-- Additivity law for composition powers `iterStoch`. -/
lemma iterStoch_add {X : FinSetStoch.{u}} (f : X ⟶ X) (m n : ℕ) :
    iterStoch f (m + n) = iterStoch f m ≫ iterStoch f n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, iterStoch_succ, ih, Category.assoc, ← iterStoch_succ]

/-- Canonical bijection between stochastic maps $\{\bullet\} \rightsquigarrow X$ from a singleton
and probability measures on $X$ (Example 2.23). -/
def initialHomEquiv (X : FinSetStoch.{u}) :
    (FinSetStoch.of PUnit.{u + 1} ⟶ X) ≃ FinProbMeas X where
  toFun f := f PUnit.unit
  invFun p := ⟨fun _ ↦ p⟩
  left_inv f := by
    ext u
    cases u
    rfl
  right_inv _ := rfl

@[simp]
lemma initialHomEquiv_apply (X : FinSetStoch.{u}) (f : FinSetStoch.of PUnit.{u + 1} ⟶ X) :
    initialHomEquiv X f = f PUnit.unit := rfl

@[simp]
lemma initialHomEquiv_symm_apply (X : FinSetStoch.{u}) (p : FinProbMeas X)
    (u : PUnit.{u + 1}) :
    (initialHomEquiv X).symm p u = p := rfl

/-- Evolving an initial distribution $p : \{\bullet\} \rightsquigarrow X$ along a stochastic map
$f : X \rightsquigarrow Y$ by precomposition yields the pushed-forward probability measure. -/
theorem initialHomEquiv_comp {X Y : FinSetStoch.{u}} (p : FinSetStoch.of PUnit.{u + 1} ⟶ X)
    (f : X ⟶ Y) (y : Y) :
    initialHomEquiv Y (p ≫ f) y = ∑ x : X, f x y * initialHomEquiv X p x := by
  rw [initialHomEquiv_apply, comp_apply]
  rfl

end FinSetStoch

section DeltaFunctor

/-- The canonical inclusion functor $\delta : \mathbf{FinSetFun} \to \mathbf{FinSetStoch}$
sending each finite set $X$ to itself and each function $f : X \to Y$ to the deterministic
stochastic map $x \mapsto \delta_{f(x)}$ (Example 2.17,
Notation 2.27). -/
noncomputable def deltaFunctor : FintypeCat.{u} ⥤ FinSetStoch.{u} where
  obj X := @FinSetStoch.of X X.fintype
  map {X Y} f := ⟨fun x ↦ @FinProbMeas.dirac Y Y.fintype (f x)⟩
  map_id X := by
    refine StochHom.ext (X := @FinSetStoch.of X X.fintype) (Y := @FinSetStoch.of X X.fintype)
      fun x ↦ ?_
    exact @FinProbMeas.ext X X.fintype _ _ fun y ↦ rfl
  map_comp {X Y Z} f g := by
    refine StochHom.ext (X := @FinSetStoch.of X X.fintype) (Y := @FinSetStoch.of Z Z.fintype)
      fun x ↦ ?_
    refine @FinProbMeas.ext Z Z.fintype _ _ fun z ↦ ?_
    change @FinProbMeas.dirac Z Z.fintype (g (f x)) z =
      ∑ y ∈ @Finset.univ Y Y.fintype, @FinProbMeas.dirac Z Z.fintype (g y) z *
        @FinProbMeas.dirac Y Y.fintype (f x) y
    symm
    exact @FinProbMeas.sum_mul_dirac Y Y.fintype (f x)
      (fun y ↦ @FinProbMeas.dirac Z Z.fintype (g y) z)

/-- The underlying type of `deltaFunctor.obj X` is `X`. -/
lemma deltaFunctor_obj_carrier (X : FintypeCat.{u}) :
    (deltaFunctor.obj X : Type u) = X := rfl

@[simp]
lemma deltaFunctor_map_apply_self {X Y : FintypeCat.{u}} (f : X ⟶ Y) (x : X) :
    (deltaFunctor.map f) x (f x) = 1 :=
  @FinProbMeas.dirac_self Y Y.fintype (f x)

@[simp]
lemma deltaFunctor_map_apply_of_ne {X Y : FintypeCat.{u}} (f : X ⟶ Y) {x : X} {y : Y}
    (h : y ≠ f x) :
    (deltaFunctor.map f) x y = 0 :=
  @FinProbMeas.dirac_of_ne Y Y.fintype (f x) y h

/-- Pointwise comparison of `deltaFunctor.map f` with `FinProbMeas.dirac` under any `[Fintype Y]`
instance. -/
lemma deltaFunctor_map_apply_entry {X Y : FintypeCat.{u}} (f : X ⟶ Y) (x : X) (y : Y)
    [Fintype Y] :
    (deltaFunctor.map f) x y = FinProbMeas.dirac (f x) y := by
  by_cases h : y = f x
  · subst h
    rw [deltaFunctor_map_apply_self, FinProbMeas.dirac_self]
  · rw [deltaFunctor_map_apply_of_ne f h, FinProbMeas.dirac_of_ne h]

/-- The canonical inclusion functor `deltaFunctor : FintypeCat ⥤ FinSetStoch` is faithful. -/
instance : deltaFunctor.{u}.Faithful where
  map_injective {X Y} f g h := by
    ext x
    by_contra hne
    have hval : (deltaFunctor.map f) x (f x) = (deltaFunctor.map g) x (f x) := by
      rw [h]
    rw [deltaFunctor_map_apply_self f x, deltaFunctor_map_apply_of_ne g hne] at hval
    norm_num at hval

end DeltaFunctor

section Examples

/-- Transition weight formula for the random walk on $\mathbb{Z}/N\mathbb{Z}$
(Example 2.21): $1/2$ if $j \equiv i \pm 1 \pmod N$ and $0$ otherwise. -/
noncomputable def randomWalkWeight (N : ℕ) (i j : ZMod N) : ℝ :=
  if j = i + 1 ∨ j = i - 1 then (1 : ℝ) / 2 else 0

/-- Unfolding formula for `randomWalkWeight`. -/
lemma randomWalkWeight_def (N : ℕ) (i j : ZMod N) :
    randomWalkWeight N i j = if j = i + 1 ∨ j = i - 1 then (1 : ℝ) / 2 else 0 := rfl

private lemma zmod_add_one_ne_sub_one {N : ℕ} (hN : 3 ≤ N) (i : ZMod N) :
    i + 1 ≠ i - 1 := by
  intro h
  have h2 : (2 : ZMod N) = 0 := by
    calc
      (2 : ZMod N) = (i + 1) - (i - 1) := by ring
      _ = 0 := sub_eq_zero.mpr h
  have hdvd : N ∣ 2 := (ZMod.natCast_eq_zero_iff 2 N).mp h2
  have hle : N ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

/-- The random walk on the $N$-point circle $\mathbb{Z}/N\mathbb{Z}$ (Example 2.21)
for $N \ge 3$ as a stochastic endomorphism in `FinSetStoch`. -/
noncomputable def randomWalkStoch (N : ℕ) [NeZero N] (hN : 3 ≤ N) :
    FinSetStoch.of (ZMod N) ⟶ FinSetStoch.of (ZMod N) where
  toFun (i : ZMod N) :=
    { val := randomWalkWeight N i
      nonneg := fun j ↦ by
        dsimp [randomWalkWeight]
        split_ifs <;> norm_num
      sum_eq_one := by
        have hne : i + 1 ≠ i - 1 := zmod_add_one_ne_sub_one hN i
        have hsplit : ∀ j : ZMod N, randomWalkWeight N i j =
            (if j = i + 1 then (1 : ℝ) / 2 else 0) +
              (if j = i - 1 then (1 : ℝ) / 2 else 0) := by
          intro j
          dsimp [randomWalkWeight]
          by_cases h1 : j = i + 1
          · simp [h1, hne]
          · by_cases h2 : j = i - 1
            · simp [h2, hne.symm]
            · simp [h1, h2]
        simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        norm_num }

@[simp]
lemma randomWalkStoch_apply (N : ℕ) [NeZero N] (hN : 3 ≤ N) (i j : ZMod N) :
    randomWalkStoch N hN i j = randomWalkWeight N i j := rfl

/-- Counterexample for $N = 2$ showing that the formula `randomWalkWeight 2` in
Example 2.21 fails to sum to $1$ because $i + 1 \equiv i - 1 \pmod 2$. -/
theorem randomWalkWeight_sum_ne_one_two (i : ZMod 2) :
    (∑ j : ZMod 2, randomWalkWeight 2 i j) ≠ 1 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have hsum : ∑ j : ZMod 2, randomWalkWeight 2 i j = (1 : ℝ) / 2 := by
    rw [huniv, Finset.sum_pair h01]
    fin_cases i
    · have ha : randomWalkWeight 2 0 0 = 0 := by dsimp [randomWalkWeight]
      have hb : randomWalkWeight 2 0 1 = (1 : ℝ) / 2 := by dsimp [randomWalkWeight]
      change randomWalkWeight 2 0 0 + randomWalkWeight 2 0 1 = (1 : ℝ) / 2
      rw [ha, hb]
      norm_num
    · have ha : randomWalkWeight 2 1 0 = (1 : ℝ) / 2 := by dsimp [randomWalkWeight]
      have hb : randomWalkWeight 2 1 1 = 0 := by dsimp [randomWalkWeight]
      change randomWalkWeight 2 1 0 + randomWalkWeight 2 1 1 = (1 : ℝ) / 2
      rw [ha, hb]
      norm_num
  linarith

/-- Counterexample for $N = 1$ showing that `randomWalkWeight 1` also fails to sum to $1$. -/
theorem randomWalkWeight_sum_ne_one_one (i : ZMod 1) :
    (∑ j : ZMod 1, randomWalkWeight 1 i j) ≠ 1 := by
  have huniv : (Finset.univ : Finset (ZMod 1)) = {0} := by decide
  have hsum : ∑ j : ZMod 1, randomWalkWeight 1 i j = (1 : ℝ) / 2 := by
    have hi : i = 0 := Subsingleton.elim i 0
    rw [hi, huniv, Finset.sum_singleton]
    dsimp [randomWalkWeight]
    simp only [show (0 : ZMod 1) = 0 + 1 ∨ (0 : ZMod 1) = 0 - 1 by decide, ↓reduceIte]
  linarith

/-- Transition weights for the 20-point discrete periodic heat flow
(Equation (2.33), Figure 1). -/
noncomputable def heatFlowWeight (i j : ZMod 20) : ℝ :=
  if j = i then 0.56
  else if j = i + 1 ∨ j = i - 1 then 0.21
  else if j = i + 2 ∨ j = i - 2 then 0.01
  else 0

/-- Unfolding formula for `heatFlowWeight`. -/
lemma heatFlowWeight_def (i j : ZMod 20) :
    heatFlowWeight i j =
      if j = i then 0.56
      else if j = i + 1 ∨ j = i - 1 then 0.21
      else if j = i + 2 ∨ j = i - 2 then 0.01
      else 0 := rfl

private lemma zmod20_offsets_pairwise_ne (i : ZMod 20) :
    i ≠ i + 1 ∧ i ≠ i - 1 ∧ i ≠ i + 2 ∧ i ≠ i - 2 ∧
      i + 1 ≠ i - 1 ∧ i + 1 ≠ i + 2 ∧ i + 1 ≠ i - 2 ∧
      i - 1 ≠ i + 2 ∧ i - 1 ≠ i - 2 ∧ i + 2 ≠ i - 2 := by
  have h1 : (1 : ZMod 20) ≠ 0 := by decide
  have h2 : (2 : ZMod 20) ≠ 0 := by decide
  have h3 : (3 : ZMod 20) ≠ 0 := by decide
  have h4 : (4 : ZMod 20) ≠ 0 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h
  · exact h1 (by linear_combination -h)
  · exact h1 (by linear_combination h)
  · exact h2 (by linear_combination -h)
  · exact h2 (by linear_combination h)
  · exact h2 (by linear_combination h)
  · exact h1 (by linear_combination -h)
  · exact h3 (by linear_combination h)
  · exact h3 (by linear_combination -h)
  · exact h1 (by linear_combination h)
  · exact h4 (by linear_combination h)

/-- The 20-point periodic discrete heat flow stochastic map (Equation (2.33),
Figure 1) as a morphism in `FinSetStoch`. -/
noncomputable def heatFlow20 : FinSetStoch.of (ZMod 20) ⟶ FinSetStoch.of (ZMod 20) where
  toFun (i : ZMod 20) :=
    { val := heatFlowWeight i
      nonneg := fun j ↦ by
        dsimp [heatFlowWeight]
        split_ifs <;> norm_num
      sum_eq_one := by
        obtain ⟨h01, h0n1, h02, h0n2, h1n1, h12, h1n2, hn12, hn1n2, h2n2⟩ :=
          zmod20_offsets_pairwise_ne i
        have hsplit : ∀ j : ZMod 20, heatFlowWeight i j =
            (if j = i then (0.56 : ℝ) else 0) +
              (if j = i + 1 then (0.21 : ℝ) else 0) +
              (if j = i - 1 then (0.21 : ℝ) else 0) +
              (if j = i + 2 then (0.01 : ℝ) else 0) +
              (if j = i - 2 then (0.01 : ℝ) else 0) := by
          intro j
          dsimp [heatFlowWeight]
          by_cases hj0 : j = i
          · subst hj0
            simp [h01, h0n1, h02, h0n2]
          · by_cases hj1 : j = i + 1
            · subst hj1
              simp [h01.symm, h1n1, h12, h1n2]
            · by_cases hjn1 : j = i - 1
              · subst hjn1
                simp [h0n1.symm, h1n1.symm, hn12, hn1n2]
              · by_cases hj2 : j = i + 2
                · subst hj2
                  simp [h02.symm, h12.symm, hn12.symm, h2n2]
                · by_cases hjn2 : j = i - 2
                  · subst hjn2
                    simp [h0n2.symm, h1n2.symm, hn1n2.symm, h2n2.symm]
                  · simp [hj0, hj1, hjn1, hj2, hjn2]
        simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        norm_num }

@[simp]
lemma heatFlow20_apply (i j : ZMod 20) :
    heatFlow20 i j = heatFlowWeight i j := rfl

end Examples

end FinSetStochSection

end Papers.arxiv_1708_00091
