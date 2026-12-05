module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Glencora Borradaile, Morgan Shirley,
   "Time-dependent shortest paths in bounded treewidth graphs", arXiv:1706.01508,
   https://arxiv.org/abs/1706.01508. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.Set.Card

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Arrival Functions and Breakpoints

This module formalizes the FIFO arrival functions of Borradaile and Shirley
(`arXiv:1706.01508`, Section 2.2 and Section 3) over $\mathbb{R}_{\ge 0} \cup \{\infty\}$
(`ℝ≥0∞`) together with their min-composition semiring operations and the intrinsic
derivative-based breakpoint definition (`main.tex:168`).

## Main definitions

* `Papers.arxiv_1706_01508.ArrivalFn`: monotone (FIFO) arrival functions
  `ℝ≥0∞ → ℝ≥0∞` satisfying `f ⊤ = ⊤` and `t ≤ f t`.
* `Papers.arxiv_1706_01508.ArrivalFn.id`, `ArrivalFn.infty`, `ArrivalFn.comp`,
  `ArrivalFn.pointMin`, `ArrivalFn.iInf`, `ArrivalFn.finsetInf`: semiring and lattice operations.
* `Papers.arxiv_1706_01508.ArrivalFn.IsFinite`, `ArrivalFn.ofReal`, `ArrivalFn.toRealFun`:
  bridges between finite arrival functions and functions `ℝ → ℝ` on `[0, ∞)`.
* `Papers.arxiv_1706_01508.IsBreakpoint`, `ArrivalFn.breakpointSet`,
  `ArrivalFn.breakpointCount`: intrinsic breakpoint set and count (`main.tex:168`).
* `Papers.arxiv_1706_01508.ArrivalFn.IsLinear`: linear (affine) edge arrival functions.

## Main results

* Semiring laws (`ArrivalFn.comp_assoc`, `ArrivalFn.comp_pointMin_left`,
  `ArrivalFn.comp_pointMin_right`, `ArrivalFn.pointMin_comm`, `ArrivalFn.pointMin_assoc`,
  `ArrivalFn.comp_infty`, `ArrivalFn.infty_comp`).
* `Papers.arxiv_1706_01508.not_isBreakpoint_of_affineOn`: no interior breakpoint on an open
  interval where a function is affine.
* `Papers.arxiv_1706_01508.isBreakpoint_of_left_right_affine_iff`: a transition point between
  two affine pieces is a breakpoint if and only if the left and right slopes differ.
* `Papers.arxiv_1706_01508.ArrivalFn.breakpointCount_eq_zero_of_isLinear`: every linear arrival
  function has zero breakpoints.
-/

public section

namespace Papers.arxiv_1706_01508

open scoped ENNReal NNReal

/-- A FIFO arrival function `A : ℝ≥0∞ → ℝ≥0∞` (`arXiv:1706.01508`, Section 2.2):
an unreachable departure time maps to `⊤`, traversal cannot finish before it starts (`t ≤ A t`),
and the function is monotone nondecreasing (First-In First-Out). -/
@[ext]
structure ArrivalFn where
  /-- The underlying map `ℝ≥0∞ → ℝ≥0∞`. -/
  toFun : ℝ≥0∞ → ℝ≥0∞
  /-- Infinite departure time yields infinite arrival time. -/
  map_top' : toFun ⊤ = ⊤
  /-- FIFO property: a later departure cannot yield an earlier arrival. -/
  mono' : Monotone toFun
  /-- Nonnegative travel time: arrival time is at least departure time. -/
  le_apply' : ∀ t : ℝ≥0∞, t ≤ toFun t

namespace ArrivalFn

instance instFunLike : FunLike ArrivalFn ℝ≥0∞ ℝ≥0∞ where
  coe f := f.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr

/-- Extensionality for `ArrivalFn` in terms of function evaluation. -/
theorem ext_apply {f g : ArrivalFn} (h : ∀ t : ℝ≥0∞, f t = g t) : f = g :=
  DFunLike.ext f g h

/-- Evaluation at `⊤` equals `⊤`. -/
@[simp]
theorem map_top (f : ArrivalFn) : f ⊤ = ⊤ :=
  f.map_top'

/-- Every arrival function is monotone (FIFO). -/
theorem monotone (f : ArrivalFn) : Monotone f :=
  f.mono'

/-- Monotonicity applied to an inequality `t₁ ≤ t₂`. -/
@[gcongr]
theorem mono (f : ArrivalFn) {t₁ t₂ : ℝ≥0∞} (h : t₁ ≤ t₂) : f t₁ ≤ f t₂ :=
  f.mono' h

/-- Every arrival function satisfies `t ≤ f t`. -/
theorem le_apply (f : ArrivalFn) (t : ℝ≥0∞) : t ≤ f t :=
  f.le_apply' t

/-- The identity arrival function `t ↦ t` (arrival function from a vertex to itself). -/
def id : ArrivalFn where
  toFun t := t
  map_top' := rfl
  mono' := monotone_id
  le_apply' _ := le_rfl

/-- Evaluation of the identity arrival function. -/
@[simp]
theorem id_apply (t : ℝ≥0∞) : id t = t := by rfl

/-- The constantly infinite arrival function `t ↦ ⊤` (non-traversable or unreachable pair). -/
def infty : ArrivalFn where
  toFun _ := ⊤
  map_top' := rfl
  mono' := monotone_const
  le_apply' _ := le_top

/-- Evaluation of the infinite arrival function. -/
@[simp]
theorem infty_apply (t : ℝ≥0∞) : infty t = ⊤ := by rfl

instance instInhabited : Inhabited ArrivalFn := ⟨id⟩

/-- Functional composition `g.comp f` representing traversing `f` then `g`. -/
def comp (g f : ArrivalFn) : ArrivalFn where
  toFun t := g (f t)
  map_top' := by simp only [map_top]
  mono' := g.monotone.comp f.monotone
  le_apply' t := (f.le_apply t).trans (g.le_apply (f t))

/-- Evaluation of composed arrival functions. -/
@[simp]
theorem comp_apply (g f : ArrivalFn) (t : ℝ≥0∞) : (g.comp f) t = g (f t) := by rfl

/-- Pointwise minimum `f.pointMin g` of two arrival functions (parallel reduction). -/
def pointMin (f g : ArrivalFn) : ArrivalFn where
  toFun t := min (f t) (g t)
  map_top' := by simp only [map_top, min_self]
  mono' _ _ h := min_le_min (f.mono h) (g.mono h)
  le_apply' t := le_min (f.le_apply t) (g.le_apply t)

/-- Evaluation of the pointwise minimum of two arrival functions. -/
@[simp]
theorem pointMin_apply (f g : ArrivalFn) (t : ℝ≥0∞) :
    (f.pointMin g) t = min (f t) (g t) := by rfl

/-- Pointwise infimum of an arbitrary family of arrival functions. -/
noncomputable def iInf {ι : Sort*} (F : ι → ArrivalFn) : ArrivalFn where
  toFun t := ⨅ i, F i t
  map_top' := by simp only [map_top, iInf_top]
  mono' _ _ h := iInf_mono fun i ↦ (F i).mono h
  le_apply' t := le_iInf fun i ↦ (F i).le_apply t

/-- Evaluation of the pointwise infimum of a family of arrival functions. -/
@[simp]
theorem iInf_apply {ι : Sort*} (F : ι → ArrivalFn) (t : ℝ≥0∞) :
    iInf F t = ⨅ i, F i t := by rfl

/-- Pointwise infimum of a finite set of arrival functions (with `⊤` for the empty set). -/
noncomputable def finsetInf {ι : Type*} (s : Finset ι) (F : ι → ArrivalFn) : ArrivalFn where
  toFun t := s.inf fun i ↦ F i t
  map_top' := by
    simp only [map_top]
    induction s using Finset.cons_induction with
    | empty => simp only [Finset.inf_empty]
    | cons a s ha ih => simp only [Finset.inf_cons, top_inf_eq, ih]
  mono' _ _ h := Finset.inf_mono_fun fun i _ ↦ (F i).mono h
  le_apply' t := Finset.le_inf fun i _ ↦ (F i).le_apply t

/-- Evaluation of a finite infimum of arrival functions. -/
@[simp]
theorem finsetInf_apply {ι : Type*} (s : Finset ι) (F : ι → ArrivalFn) (t : ℝ≥0∞) :
    finsetInf s F t = s.inf fun i ↦ F i t := by rfl

/-- Pointwise partial order on arrival functions. -/
instance instPartialOrder : PartialOrder ArrivalFn where
  le f g := ∀ t : ℝ≥0∞, f t ≤ g t
  le_refl _ _ := le_rfl
  le_trans _ _ _ h1 h2 t := (h1 t).trans (h2 t)
  le_antisymm _ _ h1 h2 := ext_apply fun t ↦ le_antisymm (h1 t) (h2 t)

/-- Characterization of the pointwise order on `ArrivalFn`. -/
theorem le_iff {f g : ArrivalFn} : f ≤ g ↔ ∀ t : ℝ≥0∞, f t ≤ g t := Iff.rfl

/-- Associativity of arrival-function composition. -/
theorem comp_assoc (h g f : ArrivalFn) : (h.comp g).comp f = h.comp (g.comp f) :=
  ext_apply fun t ↦ by simp only [comp_apply]

/-- Right identity law for composition. -/
@[simp]
theorem comp_id (f : ArrivalFn) : f.comp id = f :=
  ext_apply fun t ↦ by simp only [comp_apply, id_apply]

/-- Left identity law for composition. -/
@[simp]
theorem id_comp (f : ArrivalFn) : id.comp f = f :=
  ext_apply fun t ↦ by simp only [comp_apply, id_apply]

/-- Right absorbing law for `infty`. -/
@[simp]
theorem comp_infty (f : ArrivalFn) : f.comp infty = infty :=
  ext_apply fun t ↦ by simp only [comp_apply, infty_apply, map_top]

/-- Left absorbing law for `infty`. -/
@[simp]
theorem infty_comp (f : ArrivalFn) : infty.comp f = infty :=
  ext_apply fun t ↦ by simp only [comp_apply, infty_apply]

/-- Commutativity of pointwise minimum. -/
theorem pointMin_comm (f g : ArrivalFn) : f.pointMin g = g.pointMin f :=
  ext_apply fun t ↦ by simp only [pointMin_apply, min_comm]

/-- Associativity of pointwise minimum. -/
theorem pointMin_assoc (f g h : ArrivalFn) :
    (f.pointMin g).pointMin h = f.pointMin (g.pointMin h) :=
  ext_apply fun t ↦ by simp only [pointMin_apply, min_assoc]

/-- Idempotence of pointwise minimum. -/
@[simp]
theorem pointMin_self (f : ArrivalFn) : f.pointMin f = f :=
  ext_apply fun t ↦ by simp only [pointMin_apply, min_self]

/-- Left identity of `infty` for pointwise minimum. -/
@[simp]
theorem infty_pointMin (f : ArrivalFn) : infty.pointMin f = f :=
  ext_apply fun t ↦ by simp only [pointMin_apply, infty_apply, min_eq_right le_top]

/-- Right identity of `infty` for pointwise minimum. -/
@[simp]
theorem pointMin_infty (f : ArrivalFn) : f.pointMin infty = f :=
  ext_apply fun t ↦ by simp only [pointMin_apply, infty_apply, min_eq_left le_top]

/-- Left distributivity of composition over `pointMin` (FIFO monotonicity, `main.tex:109`). -/
theorem comp_pointMin_left (h f g : ArrivalFn) :
    h.comp (f.pointMin g) = (h.comp f).pointMin (h.comp g) :=
  ext_apply fun t ↦ by
    simp only [comp_apply, pointMin_apply]
    exact h.monotone.map_min

/-- Right distributivity of composition over `pointMin`. -/
theorem comp_pointMin_right (f g h : ArrivalFn) :
    (f.pointMin g).comp h = (f.comp h).pointMin (g.comp h) :=
  ext_apply fun t ↦ by simp only [comp_apply, pointMin_apply]

/-- Monotonicity of composition in both arguments. -/
@[gcongr]
theorem comp_le_comp {g₁ g₂ f₁ f₂ : ArrivalFn} (hg : g₁ ≤ g₂) (hf : f₁ ≤ f₂) :
    g₁.comp f₁ ≤ g₂.comp f₂ :=
  fun t ↦ (g₁.mono (hf t)).trans (hg (f₂ t))

/-- Lower bound on `pointMin`. -/
theorem pointMin_le_left (f g : ArrivalFn) : f.pointMin g ≤ f :=
  fun t ↦ by simp only [pointMin_apply]; exact min_le_left (f t) (g t)

/-- Lower bound on `pointMin`. -/
theorem pointMin_le_right (f g : ArrivalFn) : f.pointMin g ≤ g :=
  fun t ↦ by simp only [pointMin_apply]; exact min_le_right (f t) (g t)

/-- Universal property of `pointMin`. -/
theorem le_pointMin {h f g : ArrivalFn} (hf : h ≤ f) (hg : h ≤ g) : h ≤ f.pointMin g :=
  fun t ↦ by simp only [pointMin_apply]; exact le_min (hf t) (hg t)

/-- Lower bound on `iInf`. -/
theorem iInf_le {ι : Sort*} (F : ι → ArrivalFn) (i : ι) : iInf F ≤ F i :=
  fun t ↦ by simp only [iInf_apply]; exact _root_.iInf_le (fun j ↦ F j t) i

/-- Universal property of `iInf`. -/
theorem le_iInf {ι : Sort*} {f : ArrivalFn} {F : ι → ArrivalFn} (h : ∀ i, f ≤ F i) :
    f ≤ iInf F :=
  fun t ↦ by simp only [iInf_apply]; exact _root_.le_iInf fun i ↦ h i t

/-- Lower bound on `finsetInf`. -/
theorem finsetInf_le {ι : Type*} {s : Finset ι} {F : ι → ArrivalFn} {i : ι} (hi : i ∈ s) :
    finsetInf s F ≤ F i :=
  fun t ↦ by simp only [finsetInf_apply]; exact Finset.inf_le (f := fun j ↦ F j t) hi

/-- Universal property of `finsetInf`. -/
theorem le_finsetInf {ι : Type*} {s : Finset ι} {f : ArrivalFn} {F : ι → ArrivalFn}
    (h : ∀ i ∈ s, f ≤ F i) : f ≤ finsetInf s F :=
  fun t ↦ by simp only [finsetInf_apply]; exact Finset.le_inf fun i hi ↦ h i hi t

/-- If `s` is nonempty, `finsetInf s F t` is attained by some element `i ∈ s`. -/
theorem exists_mem_eq_finsetInf {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (F : ι → ArrivalFn) (t : ℝ≥0∞) : ∃ i ∈ s, F i t = finsetInf s F t := by
  classical
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image s (fun j ↦ F j t) hs
  refine ⟨i, hi, le_antisymm ?_ (finsetInf_le hi t)⟩
  simp only [finsetInf_apply]
  exact Finset.le_inf fun j hj ↦ hmin j hj

/-- An arrival function is *finite* if it takes finite values at all finite departure times. -/
def IsFinite (f : ArrivalFn) : Prop :=
  ∀ t : ℝ, 0 ≤ t → f (ENNReal.ofReal t) ≠ ⊤

/-- Characterization of `IsFinite` on nonnegative reals. -/
theorem isFinite_iff {f : ArrivalFn} :
    f.IsFinite ↔ ∀ t : ℝ, 0 ≤ t → f (ENNReal.ofReal t) ≠ ⊤ := by
  rfl

/-- Applying a finite arrival function at `ENNReal.ofReal t` (`0 ≤ t`) does not yield `⊤`. -/
theorem IsFinite.apply_ofReal_ne_top {f : ArrivalFn} (hf : f.IsFinite) {t : ℝ} (ht : 0 ≤ t) :
    f (ENNReal.ofReal t) ≠ ⊤ := by
  exact hf t ht

/-- Characterization of `IsFinite` in terms of `ℝ≥0`. -/
theorem isFinite_iff_coe {f : ArrivalFn} :
    f.IsFinite ↔ ∀ x : ℝ≥0, f x ≠ ⊤ := by
  constructor
  · intro h x
    simpa [ENNReal.ofReal_coe_nnreal] using h x.1 x.2
  · intro h t ht
    rw [← ENNReal.coe_toNNReal ENNReal.ofReal_ne_top]
    exact h (ENNReal.ofReal t).toNNReal

/-- `id` is finite. -/
theorem isFinite_id : id.IsFinite := fun _ _ ↦ ENNReal.ofReal_ne_top

/-- `infty` is not finite. -/
theorem not_isFinite_infty : ¬ infty.IsFinite := fun h ↦ h 0 le_rfl rfl

/-- Composition of finite arrival functions is finite. -/
theorem IsFinite.comp {g f : ArrivalFn} (hg : g.IsFinite) (hf : f.IsFinite) :
    (g.comp f).IsFinite := by
  intro t ht
  have hft : f (ENNReal.ofReal t) ≠ ⊤ := hf t ht
  have hval : ENNReal.ofReal (f (ENNReal.ofReal t)).toReal = f (ENNReal.ofReal t) :=
    ENNReal.ofReal_toReal hft
  rw [comp_apply, ← hval]
  exact hg _ ENNReal.toReal_nonneg

/-- Minimum with a finite arrival function is finite. -/
theorem IsFinite.pointMin_left {f g : ArrivalFn} (hf : f.IsFinite) : (f.pointMin g).IsFinite := by
  intro t ht htop
  rw [pointMin_apply, min_eq_top] at htop
  exact hf t ht htop.1

/-- Minimum with a finite arrival function on the right is finite. -/
theorem IsFinite.pointMin_right {f g : ArrivalFn} (hg : g.IsFinite) : (f.pointMin g).IsFinite := by
  rw [pointMin_comm]
  exact hg.pointMin_left

/-- Real-valued restriction of an arrival function on `[0, ∞)` (extended constantly by `0` on
negative inputs and guarded by `IsFinite` whenever invoked semantically). -/
noncomputable def toRealFun (f : ArrivalFn) (t : ℝ) : ℝ :=
  (f (ENNReal.ofReal t)).toReal

/-- Evaluation formula for `toRealFun`. -/
theorem toRealFun_apply (f : ArrivalFn) (t : ℝ) :
    f.toRealFun t = (f (ENNReal.ofReal t)).toReal := by
  rfl

/-- On `t ≥ 0`, a finite arrival function is recovered from `toRealFun` via `ENNReal.ofReal`. -/
theorem ofReal_toRealFun {f : ArrivalFn} (hf : f.IsFinite) {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal (f.toRealFun t) = f (ENNReal.ofReal t) :=
  ENNReal.ofReal_toReal (hf t ht)

/-- On `t ≥ 0`, a finite arrival function satisfies `t ≤ f.toRealFun t`. -/
theorem le_toRealFun {f : ArrivalFn} (hf : f.IsFinite) {t : ℝ} (ht : 0 ≤ t) :
    t ≤ f.toRealFun t := by
  have h := f.le_apply (ENNReal.ofReal t)
  rw [← ofReal_toRealFun hf ht] at h
  have hnn : 0 ≤ f.toRealFun t := ENNReal.toReal_nonneg
  rwa [ENNReal.ofReal_le_ofReal_iff hnn] at h

/-- `toRealFun` of a finite arrival function is monotone on `[0, ∞)`. -/
theorem monotoneOn_toRealFun {f : ArrivalFn} (hf : f.IsFinite) :
    MonotoneOn f.toRealFun (Set.Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ hle
  exact ENNReal.toReal_mono (hf t₂ ht₂) (f.mono (ENNReal.ofReal_le_ofReal hle))

/-- `toRealFun` commutes with composition of finite arrival functions on `[0, ∞)`. -/
theorem toRealFun_comp {g f : ArrivalFn} (hf : f.IsFinite) {t : ℝ} (ht : 0 ≤ t) :
    (g.comp f).toRealFun t = g.toRealFun (f.toRealFun t) := by
  rw [toRealFun, comp_apply, toRealFun, ofReal_toRealFun hf ht]

/-- `toRealFun` commutes with pointwise minimum of finite arrival functions on `[0, ∞)`. -/
theorem toRealFun_pointMin {f g : ArrivalFn} (hf : f.IsFinite) (hg : g.IsFinite) {t : ℝ}
    (ht : 0 ≤ t) :
    (f.pointMin g).toRealFun t = min (f.toRealFun t) (g.toRealFun t) := by
  simp only [toRealFun, pointMin_apply]
  rcases le_total (f (ENNReal.ofReal t)) (g (ENNReal.ofReal t)) with h | h
  · rw [min_eq_left h, min_eq_left (ENNReal.toReal_mono (hg t ht) h)]
  · rw [min_eq_right h, min_eq_right (ENNReal.toReal_mono (hf t ht) h)]

/-- Construct a finite `ArrivalFn` from a real function `f : ℝ → ℝ` that is monotone on `[0, ∞)`
and satisfies `t ≤ f t` for all `t ≥ 0`. -/
noncomputable def ofReal (f : ℝ → ℝ) (hmono : MonotoneOn f (Set.Ici 0))
    (hle : ∀ t : ℝ, 0 ≤ t → t ≤ f t) : ArrivalFn where
  toFun
    | ⊤ => ⊤
    | (x : ℝ≥0) => ENNReal.ofReal (f x)
  map_top' := rfl
  mono' := by
    intro a b hab
    cases a with
    | top =>
      rw [top_le_iff.mp hab]
    | coe x =>
      cases b with
      | top => exact le_top
      | coe y =>
        have hxy : (x : ℝ) ≤ (y : ℝ) := ENNReal.coe_le_coe.mp hab
        exact ENNReal.ofReal_le_ofReal (hmono x.2 y.2 hxy)
  le_apply' := by
    intro t
    cases t with
    | top => exact le_rfl
    | coe x =>
      conv_lhs => rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (hle x.1 x.2)

/-- Evaluation of `ofReal` at `ENNReal.ofReal t` for `0 ≤ t`. -/
@[simp]
theorem ofReal_apply_ofReal (f : ℝ → ℝ) (hmono : MonotoneOn f (Set.Ici 0))
    (hle : ∀ t : ℝ, 0 ≤ t → t ≤ f t) {t : ℝ} (ht : 0 ≤ t) :
    ofReal f hmono hle (ENNReal.ofReal t) = ENNReal.ofReal (f t) := by
  rw [ENNReal.ofReal_eq_coe_nnreal ht]
  rfl

/-- `ofReal` always produces a finite arrival function. -/
theorem isFinite_ofReal (f : ℝ → ℝ) (hmono : MonotoneOn f (Set.Ici 0))
    (hle : ∀ t : ℝ, 0 ≤ t → t ≤ f t) : (ofReal f hmono hle).IsFinite := by
  intro t ht
  rw [ofReal_apply_ofReal f hmono hle ht]
  exact ENNReal.ofReal_ne_top

/-- `toRealFun` recovers `f` on `[0, ∞)` for `ofReal f`. -/
theorem toRealFun_ofReal (f : ℝ → ℝ) (hmono : MonotoneOn f (Set.Ici 0))
    (hle : ∀ t : ℝ, 0 ≤ t → t ≤ f t) {t : ℝ} (ht : 0 ≤ t) :
    (ofReal f hmono hle).toRealFun t = f t := by
  simp only [toRealFun, ofReal_apply_ofReal f hmono hle ht]
  exact ENNReal.toReal_ofReal (ht.trans (hle t ht))

/-- Construct an affine FIFO arrival function `t ↦ a * t + b` for `1 ≤ a` and `0 ≤ b`. -/
noncomputable def affine (a b : ℝ) (ha : 1 ≤ a) (hb : 0 ≤ b) : ArrivalFn :=
  ofReal (fun t ↦ a * t + b)
    (fun _ _ _ _ h ↦ by nlinarith)
    (fun t ht ↦ by nlinarith)

/-- Evaluation of `affine a b` at `ENNReal.ofReal t` for `0 ≤ t`. -/
@[simp]
theorem affine_apply_ofReal (a b : ℝ) (ha : 1 ≤ a) (hb : 0 ≤ b) {t : ℝ} (ht : 0 ≤ t) :
    affine a b ha hb (ENNReal.ofReal t) = ENNReal.ofReal (a * t + b) :=
  ofReal_apply_ofReal _ _ _ ht

/-- `affine a b` is finite. -/
theorem isFinite_affine (a b : ℝ) (ha : 1 ≤ a) (hb : 0 ≤ b) : (affine a b ha hb).IsFinite :=
  isFinite_ofReal _ _ _

/-- `toRealFun` of `affine a b` equals `a * t + b` on `[0, ∞)`. -/
theorem toRealFun_affine (a b : ℝ) (ha : 1 ≤ a) (hb : 0 ≤ b) {t : ℝ} (ht : 0 ≤ t) :
    (affine a b ha hb).toRealFun t = a * t + b :=
  toRealFun_ofReal _ _ _ ht

/-- An arrival function is *linear* (affine on `[0, ∞)`, or identically `∞`) if it is either
`infty` or `t ↦ a * t + b` on `[0, ∞)` with `1 ≤ a` and `0 ≤ b`. -/
def IsLinear (f : ArrivalFn) : Prop :=
  f = infty ∨ ∃ a b : ℝ, ∃ ha : 1 ≤ a, ∃ hb : 0 ≤ b, f = affine a b ha hb

/-- Characterization of `IsLinear`. -/
theorem isLinear_iff {f : ArrivalFn} :
    f.IsLinear ↔ f = infty ∨ ∃ a b : ℝ, ∃ ha : 1 ≤ a, ∃ hb : 0 ≤ b, f = affine a b ha hb := by
  rfl

/-- `id` is a linear arrival function (`a = 1, b = 0`). -/
theorem isLinear_id : id.IsLinear := by
  right
  refine ⟨1, 0, le_rfl, le_rfl, ext_apply fun t ↦ ?_⟩
  cases t with
  | top => simp only [map_top]
  | coe x =>
    have hx : ((x : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (x : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
    rw [hx, id_apply, affine_apply_ofReal (ht := x.coe_nonneg), one_mul, add_zero]

/-- `infty` is a linear arrival function. -/
theorem isLinear_infty : infty.IsLinear := Or.inl rfl

/-- `affine a b` is a linear arrival function. -/
theorem isLinear_affine (a b : ℝ) (ha : 1 ≤ a) (hb : 0 ≤ b) : (affine a b ha hb).IsLinear :=
  Or.inr ⟨a, b, ha, hb, rfl⟩

/-- Every finite arrival function equals `ofReal f.toRealFun`. -/
theorem eq_ofReal_toRealFun {f : ArrivalFn} (hf : f.IsFinite) :
    f = ofReal f.toRealFun (monotoneOn_toRealFun hf) (fun _ ht ↦ le_toRealFun hf ht) := by
  apply ext_apply
  intro t
  cases t with
  | top => simp only [map_top]
  | coe x =>
    have hx : ((x : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (x : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
    rw [hx, ofReal_apply_ofReal (ht := x.coe_nonneg), ofReal_toRealFun hf x.coe_nonneg]

end ArrivalFn

/-! ### Intrinsic Breakpoints (`arXiv:1706.01508`, Section 3, `main.tex:168`) -/

/-- A positive real `t > 0` is a *breakpoint* of `f : ℝ → ℝ` (`arXiv:1706.01508`, Section 3,
`main.tex:168`) if there exists `α > 0` such that `f'(t - ε) ≠ f'(t + ε)` for all
`0 < ε < α`. -/
def IsBreakpoint (f : ℝ → ℝ) (t : ℝ) : Prop :=
  0 < t ∧ ∃ α : ℝ, 0 < α ∧ ∀ ε : ℝ, 0 < ε → ε < α → deriv f (t - ε) ≠ deriv f (t + ε)

/-- Characterization of `IsBreakpoint`. -/
theorem isBreakpoint_iff {f : ℝ → ℝ} {t : ℝ} :
    IsBreakpoint f t ↔
      0 < t ∧ ∃ α : ℝ, 0 < α ∧ ∀ ε : ℝ, 0 < ε → ε < α → deriv f (t - ε) ≠ deriv f (t + ε) :=
  Iff.rfl

/-- Every breakpoint is strictly positive. -/
theorem IsBreakpoint.pos {f : ℝ → ℝ} {t : ℝ} (h : IsBreakpoint f t) : 0 < t := by
  exact h.1

/-- `IsBreakpoint` is local: if `f` and `g` agree on `(t - δ, t + δ)` for some `δ > 0`, they have
the same breakpoint status at `t`. -/
theorem isBreakpoint_congr_of_eventuallyEq {f g : ℝ → ℝ} {t δ : ℝ} (hδ : 0 < δ)
    (heq : ∀ x : ℝ, t - δ < x → x < t + δ → f x = g x) :
    IsBreakpoint f t ↔ IsBreakpoint g t := by
  have hderiv : ∀ x : ℝ, t - δ < x → x < t + δ → deriv f x = deriv g x := by
    intro x hx1 hx2
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioo_mem_nhds hx1 hx2] with y hy
    exact heq y hy.1 hy.2
  constructor <;> rintro ⟨ht, α, hα, hne⟩
  · refine ⟨ht, min α δ, lt_min hα hδ, fun ε hε0 hε ↦ ?_⟩
    have hεα : ε < α := lt_of_lt_of_le hε (min_le_left _ _)
    have hεδ : ε < δ := lt_of_lt_of_le hε (min_le_right _ _)
    rw [← hderiv (t - ε) (by linarith) (by linarith),
      ← hderiv (t + ε) (by linarith) (by linarith)]
    exact hne ε hε0 hεα
  · refine ⟨ht, min α δ, lt_min hα hδ, fun ε hε0 hε ↦ ?_⟩
    have hεα : ε < α := lt_of_lt_of_le hε (min_le_left _ _)
    have hεδ : ε < δ := lt_of_lt_of_le hε (min_le_right _ _)
    rw [hderiv (t - ε) (by linarith) (by linarith),
      hderiv (t + ε) (by linarith) (by linarith)]
    exact hne ε hε0 hεα

/-- Derivative of an affine function `x ↦ a * x + b` on an open interval `(u, v)`. -/
theorem deriv_eq_of_eqOn_affine {f : ℝ → ℝ} {u v a b x : ℝ} (hux : u < x) (hxv : x < v)
    (heq : ∀ y : ℝ, u < y → y < v → f y = a * y + b) : deriv f x = a := by
  have h1 : f =ᶠ[nhds x] fun y ↦ a * id y + b := by
    filter_upwards [Ioo_mem_nhds hux hxv] with y hy
    exact heq y hy.1 hy.2
  rw [h1.deriv_eq]
  simpa only [mul_one] using (((hasDerivAt_id x).const_mul a).add_const b).deriv

/-- A point `t` inside an open interval `(u, v)` on which `f` is affine is not a breakpoint. -/
theorem not_isBreakpoint_of_affineOn {f : ℝ → ℝ} {u v a b t : ℝ} (hut : u < t) (htv : t < v)
    (heq : ∀ x : ℝ, u < x → x < v → f x = a * x + b) : ¬ IsBreakpoint f t := by
  rintro ⟨_, α, hα, hne⟩
  set δ := min (t - u) (v - t)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  set ε := min α δ / 2
  have hm : 0 < min α δ := lt_min hα hδ
  have hε0 : 0 < ε := by positivity
  have hεα : ε < α := lt_of_lt_of_le (half_lt_self hm) (min_le_left α δ)
  have hεδ : ε < δ := lt_of_lt_of_le (half_lt_self hm) (min_le_right α δ)
  have h1 : deriv f (t - ε) = a :=
    deriv_eq_of_eqOn_affine (by linarith [min_le_left (t - u) (v - t)])
      (by linarith [min_le_right (t - u) (v - t)]) heq
  have h2 : deriv f (t + ε) = a :=
    deriv_eq_of_eqOn_affine (by linarith [min_le_left (t - u) (v - t)])
      (by linarith [min_le_right (t - u) (v - t)]) heq
  exact hne ε hε0 hεα (h1.trans h2.symm)

/-- A point `t > 0` where `f` is affine with slope `a₁` on `(u, t)` and slope `a₂` on `(t, v)` is
a breakpoint if and only if `a₁ ≠ a₂`. -/
theorem isBreakpoint_of_left_right_affine_iff {f : ℝ → ℝ} {u v t a₁ b₁ a₂ b₂ : ℝ}
    (ht : 0 < t) (hut : u < t) (htv : t < v)
    (hleft : ∀ x : ℝ, u < x → x < t → f x = a₁ * x + b₁)
    (hright : ∀ x : ℝ, t < x → x < v → f x = a₂ * x + b₂) :
    IsBreakpoint f t ↔ a₁ ≠ a₂ := by
  set δ := min (t - u) (v - t)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  constructor
  · rintro ⟨_, α, hα, hne⟩
    set ε := min α δ / 2
    have hm : 0 < min α δ := lt_min hα hδ
    have hε0 : 0 < ε := by positivity
    have hεα : ε < α := lt_of_lt_of_le (half_lt_self hm) (min_le_left α δ)
    have hεδ : ε < δ := lt_of_lt_of_le (half_lt_self hm) (min_le_right α δ)
    have h1 : deriv f (t - ε) = a₁ :=
      deriv_eq_of_eqOn_affine (by linarith [min_le_left (t - u) (v - t)]) (by linarith) hleft
    have h2 : deriv f (t + ε) = a₂ :=
      deriv_eq_of_eqOn_affine (by linarith) (by linarith [min_le_right (t - u) (v - t)]) hright
    have hne' := hne ε hε0 hεα
    rw [h1, h2] at hne'
    exact hne'
  · intro hne
    refine ⟨ht, δ, hδ, fun ε hε0 hεδ ↦ ?_⟩
    have h1 : deriv f (t - ε) = a₁ :=
      deriv_eq_of_eqOn_affine (by linarith [min_le_left (t - u) (v - t)]) (by linarith) hleft
    have h2 : deriv f (t + ε) = a₂ :=
      deriv_eq_of_eqOn_affine (by linarith) (by linarith [min_le_right (t - u) (v - t)]) hright
    rw [h1, h2]
    exact hne

namespace ArrivalFn

/-- The set of intrinsic breakpoints of an arrival function `f` (empty for `infty`). -/
def breakpointSet (f : ArrivalFn) : Set ℝ :=
  {t : ℝ | f ≠ infty ∧ IsBreakpoint f.toRealFun t}

/-- The number of intrinsic breakpoints of an arrival function `f`. -/
noncomputable def breakpointCount (f : ArrivalFn) : ℕ :=
  (f.breakpointSet).ncard

/-- `breakpointCount` equals the cardinality of `breakpointSet`. -/
theorem breakpointCount_eq_ncard (f : ArrivalFn) :
    f.breakpointCount = f.breakpointSet.ncard := by
  rfl

/-- `infty` has no breakpoints. -/
@[simp]
theorem breakpointSet_infty : infty.breakpointSet = ∅ := by
  ext t
  simp only [breakpointSet, Set.mem_ofPred_eq, ne_eq, not_true_eq_false, false_and,
    Set.mem_empty_iff_false]

/-- `infty` has zero breakpoints. -/
@[simp]
theorem breakpointCount_infty : infty.breakpointCount = 0 := by
  simp only [breakpointCount, breakpointSet_infty, Set.ncard_empty]

/-- For a finite arrival function, `breakpointSet` is `{t | IsBreakpoint f.toRealFun t}`. -/
theorem breakpointSet_of_isFinite {f : ArrivalFn} (hf : f.IsFinite) :
    f.breakpointSet = {t : ℝ | IsBreakpoint f.toRealFun t} := by
  have hne : f ≠ infty := fun h ↦ not_isFinite_infty (h ▸ hf)
  ext t
  simp only [breakpointSet, Set.mem_ofPred_eq, hne, ne_eq, not_false_eq_true, true_and]

/-- Every linear arrival function has empty breakpoint set. -/
theorem breakpointSet_eq_empty_of_isLinear {f : ArrivalFn} (hf : f.IsLinear) :
    f.breakpointSet = ∅ := by
  rcases hf with rfl | ⟨a, b, ha, hb, rfl⟩
  · exact breakpointSet_infty
  · rw [breakpointSet_of_isFinite (isFinite_affine a b ha hb)]
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hbp
    have ht : 0 < t := hbp.1
    exact not_isBreakpoint_of_affineOn (u := 0) (v := t + 1) (a := a) (b := b) ht (by linarith)
      (fun x hx _ ↦ toRealFun_affine a b ha hb (le_of_lt hx)) hbp

/-- Every linear arrival function has zero breakpoints. -/
theorem breakpointCount_eq_zero_of_isLinear {f : ArrivalFn} (hf : f.IsLinear) :
    f.breakpointCount = 0 := by
  simp only [breakpointCount, breakpointSet_eq_empty_of_isLinear hf, Set.ncard_empty]

/-- `id` has zero breakpoints. -/
@[simp]
theorem breakpointCount_id : id.breakpointCount = 0 :=
  breakpointCount_eq_zero_of_isLinear isLinear_id

end ArrivalFn

end Papers.arxiv_1706_01508
