module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: You Gao, Tao Qian, Vladimir Temlyakov,
   Long-fei Cao, "Aspects of 2D-Adaptive Fourier Decompositions", arXiv:1710.09277,
   https://arxiv.org/abs/1710.09277. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Fourier.TakenakaMalmquist
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# 2D Torus Hardy Space, Quadrant Decomposition, and Product Takenaka–Malmquist System

This module formalizes Section I (`\label{intro}`, eq. (`\ref{core}`)) and Section II
(`\label{fc0}`, eqs. (2)–(4), Section II-A, Remark 1) of Gao, Qian, Temlyakov, and Cao,
*Aspects of 2D-Adaptive Fourier Decompositions* (`arXiv:1710.09277`).

## Main definitions and results

* `Papers.arxiv_1710_09277.L2Torus2`, `fourierCoeff2D`, `fourierMode2D`: the Hilbert space
  $L^2(\mathbb{T}^2)$ on `UnitAddTorus (Fin 2)` with its orthonormal Fourier basis.
* `quadrantPP`, `quadrantPM`, `quadrantMP`, `quadrantMM`, `hardySubmodule2D`, `HardySpace2D`:
  the four Fourier-quadrant projections on $L^2(\mathbb{T}^2)$ and the Hardy space
  $H^2(\mathbb{T}^2) = \{f \in L^2(\mathbb{T}^2) : f = f^{+,+}\}$.
* `marginalF`, `marginalG`, `constMode00`, `conjReflect2D`, `IsRealValued2D`,
  `quadrant_inclusion_exclusion`, `real_quadrant_decomp`: the marginal projections, the four-way
  inclusion–exclusion identity eq. (3), and the real-signal quadrant reduction eq. (2).
* `tensorHardy2D`, `takenakaMalmquist2D`, `orthonormal_takenakaMalmquist2D`,
  `takenakaMalmquist2D_zero_poles`: the isometric tensor product embedding
  $H^2(\mathbb{T}) \otimes H^2(\mathbb{T}) \hookrightarrow H^2(\mathbb{T}^2)$, the 2D
  Takenaka–Malmquist orthonormal system $\mathcal{B}_N^{\mathbf{a}} \otimes
  \mathcal{B}_M^{\mathbf{b}}$, and its reduction to the 2D Fourier system when all poles
  vanish (Remark 1).

All proofs in this module are verified under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Submodule Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_1710_09277

/-- Normalized Haar probability measure on `UnitAddCircle` matching `UnitAddTorus.mFourierBasis`. -/
local instance (priority := 10000) instMeasureSpaceUnitAddCircle : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

/-- Normalized Haar probability measure on `UnitAddCircle` is a probability measure. -/
local instance (priority := 10000) instIsProbabilityMeasureUnitAddCircle :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-! ### 1. 2D Torus $L^2(\mathbb{T}^2)$ and Fourier Modes -/

/-- The Hilbert space $L^2(\mathbb{T}^2)$ of square-integrable complex-valued signals on the
two-dimensional unit torus `UnitAddTorus (Fin 2)` equipped with normalized Haar measure. -/
abbrev L2Torus2 := Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 2)))

/-- The `(k, l)`-th 2D Fourier coefficient $c_{k,l}$ of $f \in L^2(\mathbb{T}^2)$. -/
def fourierCoeff2D (f : L2Torus2) (k l : ℤ) : ℂ :=
  UnitAddTorus.mFourierCoeff f ![k, l]

/-- Unfolding equation for `fourierCoeff2D`. -/
theorem fourierCoeff2D_def (f : L2Torus2) (k l : ℤ) :
    fourierCoeff2D f k l = UnitAddTorus.mFourierCoeff f ![k, l] := by
  rw [fourierCoeff2D]

/-- The `(k, l)`-th 2D Fourier monomial $e^{2\pi i (k t + l s)}$ viewed in $L^2(\mathbb{T}^2)$. -/
def fourierMode2D (k l : ℤ) : L2Torus2 :=
  UnitAddTorus.mFourierLp 2 ![k, l]

/-- Unfolding equation for `fourierMode2D`. -/
theorem fourierMode2D_def (k l : ℤ) :
    fourierMode2D k l = UnitAddTorus.mFourierLp 2 ![k, l] := by
  rw [fourierMode2D]

private lemma fourierCoeff2D_eq_repr (f : L2Torus2) (k l : ℤ) :
    fourierCoeff2D f k l = UnitAddTorus.mFourierBasis.repr f ![k, l] := by
  rw [fourierCoeff2D_def, UnitAddTorus.mFourierBasis_repr]

/-- The `(k, l)`-th Fourier coefficient of `0` vanishes. -/
@[simp]
theorem fourierCoeff2D_zero (k l : ℤ) : fourierCoeff2D 0 k l = 0 := by
  simp [fourierCoeff2D_eq_repr]

/-- `fourierCoeff2D` is additive in the signal. -/
@[simp]
theorem fourierCoeff2D_add (f g : L2Torus2) (k l : ℤ) :
    fourierCoeff2D (f + g) k l = fourierCoeff2D f k l + fourierCoeff2D g k l := by
  simp [fourierCoeff2D_eq_repr]

/-- `fourierCoeff2D` preserves differences. -/
@[simp]
theorem fourierCoeff2D_sub (f g : L2Torus2) (k l : ℤ) :
    fourierCoeff2D (f - g) k l = fourierCoeff2D f k l - fourierCoeff2D g k l := by
  simp [fourierCoeff2D_eq_repr]

/-- `fourierCoeff2D` preserves negation. -/
@[simp]
theorem fourierCoeff2D_neg (f : L2Torus2) (k l : ℤ) :
    fourierCoeff2D (-f) k l = -fourierCoeff2D f k l := by
  simp [fourierCoeff2D_eq_repr]

/-- `fourierCoeff2D` is `ℂ`-homogeneous in the signal. -/
@[simp]
theorem fourierCoeff2D_smul (c : ℂ) (f : L2Torus2) (k l : ℤ) :
    fourierCoeff2D (c • f) k l = c * fourierCoeff2D f k l := by
  simp [fourierCoeff2D_eq_repr]

/-- The 2D Fourier monomials `{fourierMode2D k l}` form an orthonormal system in
$L^2(\mathbb{T}^2)$. -/
theorem orthonormal_fourierMode2D :
    Orthonormal ℂ (fun p : ℤ × ℤ ↦ fourierMode2D p.1 p.2) := by
  have hinj : Function.Injective (fun p : ℤ × ℤ ↦ (![p.1, p.2] : Fin 2 → ℤ)) := by
    intro p q h
    exact Prod.ext (congr_fun h 0) (congr_fun h 1)
  have hcomp : (fun p : ℤ × ℤ ↦ fourierMode2D p.1 p.2) =
      (UnitAddTorus.mFourierLp (d := Fin 2) 2) ∘
        (fun p : ℤ × ℤ ↦ (![p.1, p.2] : Fin 2 → ℤ)) := by
    ext p
    rw [Function.comp_apply, fourierMode2D_def]
  rw [hcomp]
  exact UnitAddTorus.orthonormal_mFourier.comp _ hinj

/-- Taking the inner product with `fourierMode2D k l` extracts `fourierCoeff2D f k l`. -/
theorem inner_fourierMode2D_left (f : L2Torus2) (k l : ℤ) :
    ⟪fourierMode2D k l, f⟫_ℂ = fourierCoeff2D f k l := by
  rw [fourierMode2D_def, ← UnitAddTorus.coe_mFourierBasis,
    ← UnitAddTorus.mFourierBasis.repr_apply_apply f ![k, l], fourierCoeff2D_eq_repr]

/-- Orthogonality of 2D Fourier modes in Kronecker-delta form. -/
theorem inner_fourierMode2D_eq_ite (k₁ l₁ k₂ l₂ : ℤ) :
    ⟪fourierMode2D k₁ l₁, fourierMode2D k₂ l₂⟫_ℂ = if k₁ = k₂ ∧ l₁ = l₂ then 1 else 0 := by
  rw [orthonormal_iff_ite.mp orthonormal_fourierMode2D (k₁, l₁) (k₂, l₂)]
  simp [Prod.ext_iff]

/-- The `(k₁, l₁)`-th Fourier coefficient of `fourierMode2D k₂ l₂` is `1` when
`(k₁, l₁) = (k₂, l₂)` and `0` otherwise. -/
@[simp]
theorem fourierCoeff2D_fourierMode2D (k₁ l₁ k₂ l₂ : ℤ) :
    fourierCoeff2D (fourierMode2D k₂ l₂) k₁ l₁ = if k₁ = k₂ ∧ l₁ = l₂ then 1 else 0 := by
  rw [← inner_fourierMode2D_left, inner_fourierMode2D_eq_ite]

/-- Two elements of $L^2(\mathbb{T}^2)$ with identical 2D Fourier coefficients are equal. -/
theorem eq_of_fourierCoeff2D_eq {f g : L2Torus2}
    (h : ∀ k l : ℤ, fourierCoeff2D f k l = fourierCoeff2D g k l) : f = g := by
  apply UnitAddTorus.mFourierBasis.repr.injective
  ext n
  have hn : n = ![n 0, n 1] := by
    ext i
    fin_cases i <;> rfl
  rw [hn, UnitAddTorus.mFourierBasis_repr, UnitAddTorus.mFourierBasis_repr]
  exact h (n 0) (n 1)

/-! ### 2. Quadrant Projections and 2D Hardy Space $H^2(\mathbb{T}^2)$ -/

private def filterSeq (P : ℤ → ℤ → Prop) [∀ k l, Decidable (P k l)]
    (x : lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2) : lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2 :=
  ⟨fun n ↦ if P (n 0) (n 1) then x n else 0, x.2.mono' fun n ↦ by split_ifs <;> simp⟩

private def filterCLM (P : ℤ → ℤ → Prop) [∀ k l, Decidable (P k l)] :
    L2Torus2 →L[ℂ] L2Torus2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ UnitAddTorus.mFourierBasis.repr.symm
        (filterSeq P (UnitAddTorus.mFourierBasis.repr f))
      map_add' := fun f g ↦ by
        apply UnitAddTorus.mFourierBasis.repr.injective
        ext n
        simp [filterSeq, ite_add_zero]
        rfl
      map_smul' := fun c f ↦ by
        apply UnitAddTorus.mFourierBasis.repr.injective
        ext n
        simp [filterSeq, lp.coeFn_smul, mul_ite] }
    1 fun f ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul, LinearIsometryEquiv.norm_map]
      refine (lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) fun n ↦ ?_).trans_eq
        (LinearIsometryEquiv.norm_map UnitAddTorus.mFourierBasis.repr f)
      simp only [filterSeq]
      split_ifs <;> simp

private lemma fourierCoeff2D_filterCLM (P : ℤ → ℤ → Prop) [∀ k l, Decidable (P k l)]
    (f : L2Torus2) (k l : ℤ) :
    fourierCoeff2D (filterCLM P f) k l = if P k l then fourierCoeff2D f k l else 0 := by
  rw [fourierCoeff2D_eq_repr, filterCLM, LinearMap.mkContinuous_apply]
  simp [filterSeq, fourierCoeff2D_eq_repr]

/-- First-quadrant Fourier projection $f \mapsto f^{+,+}$ keeping modes $k \ge 0, l \ge 0$. -/
def quadrantPP : L2Torus2 →L[ℂ] L2Torus2 :=
  filterCLM (fun k l ↦ 0 ≤ k ∧ 0 ≤ l)

/-- Fourth-quadrant Fourier projection $f \mapsto f^{+,-}$ keeping modes $k \ge 0, l \le 0$. -/
def quadrantPM : L2Torus2 →L[ℂ] L2Torus2 :=
  filterCLM (fun k l ↦ 0 ≤ k ∧ l ≤ 0)

/-- Second-quadrant Fourier projection $f \mapsto f^{-,+}$ keeping modes $k \le 0, l \ge 0$. -/
def quadrantMP : L2Torus2 →L[ℂ] L2Torus2 :=
  filterCLM (fun k l ↦ k ≤ 0 ∧ 0 ≤ l)

/-- Third-quadrant Fourier projection $f \mapsto f^{-,-}$ keeping modes $k \le 0, l \le 0$. -/
def quadrantMM : L2Torus2 →L[ℂ] L2Torus2 :=
  filterCLM (fun k l ↦ k ≤ 0 ∧ l ≤ 0)

/-- Fourier coefficients of `quadrantPP f` ($f^{+,+}$). -/
@[simp]
theorem fourierCoeff2D_quadrantPP (f : L2Torus2) (k l : ℤ) :
    fourierCoeff2D (quadrantPP f) k l = if 0 ≤ k ∧ 0 ≤ l then fourierCoeff2D f k l else 0 :=
  fourierCoeff2D_filterCLM _ f k l

/-- Fourier coefficients of `quadrantPM f` ($f^{+,-}$). -/
@[simp]
theorem fourierCoeff2D_quadrantPM (f : L2Torus2) (k l : ℤ) :
    fourierCoeff2D (quadrantPM f) k l = if 0 ≤ k ∧ l ≤ 0 then fourierCoeff2D f k l else 0 :=
  fourierCoeff2D_filterCLM _ f k l

/-- Fourier coefficients of `quadrantMP f` ($f^{-,+}$). -/
@[simp]
theorem fourierCoeff2D_quadrantMP (f : L2Torus2) (k l : ℤ) :
    fourierCoeff2D (quadrantMP f) k l = if k ≤ 0 ∧ 0 ≤ l then fourierCoeff2D f k l else 0 :=
  fourierCoeff2D_filterCLM _ f k l

/-- Fourier coefficients of `quadrantMM f` ($f^{-,-}$). -/
@[simp]
theorem fourierCoeff2D_quadrantMM (f : L2Torus2) (k l : ℤ) :
    fourierCoeff2D (quadrantMM f) k l = if k ≤ 0 ∧ l ≤ 0 then fourierCoeff2D f k l else 0 :=
  fourierCoeff2D_filterCLM _ f k l

/-- `quadrantPP` is idempotent. -/
@[simp]
theorem quadrantPP_quadrantPP (f : L2Torus2) : quadrantPP (quadrantPP f) = quadrantPP f := by
  apply eq_of_fourierCoeff2D_eq
  intro k l
  simp only [fourierCoeff2D_quadrantPP]
  split_ifs <;> rfl

/-- The 2D Hardy submodule $H^2(\mathbb{T}^2) = \{f \in L^2(\mathbb{T}^2) : f = f^{+,+}\}$. -/
def hardySubmodule2D : Submodule ℂ L2Torus2 :=
  LinearMap.eqLocus (LinearMap.id : L2Torus2 →ₗ[ℂ] L2Torus2) quadrantPP.toLinearMap

/-- Unfolding equation for `hardySubmodule2D`. -/
theorem hardySubmodule2D_def :
    hardySubmodule2D =
      LinearMap.eqLocus (LinearMap.id : L2Torus2 →ₗ[ℂ] L2Torus2) quadrantPP.toLinearMap := by
  rw [hardySubmodule2D]

/-- Membership in `hardySubmodule2D` is characterized by $f = f^{+,+}$. -/
@[simp]
theorem mem_hardySubmodule2D_iff (f : L2Torus2) :
    f ∈ hardySubmodule2D ↔ f = quadrantPP f := Iff.rfl

/-- Membership in `hardySubmodule2D` is characterized by vanishing of all Fourier coefficients
with $k < 0$ or $l < 0$. -/
theorem mem_hardySubmodule2D_iff_fourierCoeff2D (f : L2Torus2) :
    f ∈ hardySubmodule2D ↔ ∀ k l : ℤ, k < 0 ∨ l < 0 → fourierCoeff2D f k l = 0 := by
  rw [mem_hardySubmodule2D_iff]
  constructor
  · intro hf k l hkl
    have hcoeff : fourierCoeff2D f k l = fourierCoeff2D (quadrantPP f) k l :=
      congrArg (fun g ↦ fourierCoeff2D g k l) hf
    rw [hcoeff, fourierCoeff2D_quadrantPP]
    split_ifs with h
    · omega
    · rfl
  · intro h
    apply eq_of_fourierCoeff2D_eq
    intro k l
    rw [fourierCoeff2D_quadrantPP]
    split_ifs with hnn
    · rfl
    · apply h k l
      omega

/-- The 2D Hardy space $H^2(\mathbb{T}^2)$ as a Hilbert subspace of $L^2(\mathbb{T}^2)$. -/
abbrev HardySpace2D := ↥hardySubmodule2D

/-- `hardySubmodule2D` is norm-closed in $L^2(\mathbb{T}^2)$. -/
theorem isClosed_hardySubmodule2D : IsClosed (hardySubmodule2D : Set L2Torus2) :=
  isClosed_eq continuous_id quadrantPP.continuous

instance : CompleteSpace HardySpace2D :=
  isClosed_hardySubmodule2D.completeSpace_coe

/-- For every $f \in L^2(\mathbb{T}^2)$, $f^{+,+} \in H^2(\mathbb{T}^2)$. -/
theorem quadrantPP_mem_hardySubmodule2D (f : L2Torus2) :
    quadrantPP f ∈ hardySubmodule2D :=
  (quadrantPP_quadrantPP f).symm

/-- Canonical projection $f \mapsto f^{+,+}$ from $L^2(\mathbb{T}^2)$ onto $H^2(\mathbb{T}^2)$. -/
def toHardySpace2D (f : L2Torus2) : HardySpace2D :=
  ⟨quadrantPP f, quadrantPP_mem_hardySubmodule2D f⟩

/-- Unfolding equation for `toHardySpace2D`. -/
theorem toHardySpace2D_def (f : L2Torus2) :
    toHardySpace2D f = ⟨quadrantPP f, quadrantPP_mem_hardySubmodule2D f⟩ := by
  rw [toHardySpace2D]

/-- Coercing `toHardySpace2D f` back to $L^2(\mathbb{T}^2)$ yields `quadrantPP f`. -/
@[simp]
theorem coe_toHardySpace2D (f : L2Torus2) :
    (toHardySpace2D f : L2Torus2) = quadrantPP f := by
  rw [toHardySpace2D_def]

/-- Negative-quadrant Fourier coefficients of an element of $H^2(\mathbb{T}^2)$ vanish. -/
theorem HardySpace2D.fourierCoeff2D_eq_zero (f : HardySpace2D) {k l : ℤ} (h : k < 0 ∨ l < 0) :
    fourierCoeff2D (f : L2Torus2) k l = 0 :=
  (mem_hardySubmodule2D_iff_fourierCoeff2D (f : L2Torus2)).mp f.2 k l h

/-- Extensionality for $H^2(\mathbb{T}^2)$ via non-negative Fourier coefficients. -/
theorem HardySpace2D.ext {f g : HardySpace2D}
    (h : ∀ k l : ℤ, 0 ≤ k → 0 ≤ l →
      fourierCoeff2D (f : L2Torus2) k l = fourierCoeff2D (g : L2Torus2) k l) : f = g := by
  ext1
  apply eq_of_fourierCoeff2D_eq
  intro k l
  by_cases hk : 0 ≤ k
  · by_cases hl : 0 ≤ l
    · exact h k l hk hl
    · rw [f.fourierCoeff2D_eq_zero (Or.inr (by omega)),
        g.fourierCoeff2D_eq_zero (Or.inr (by omega))]
  · rw [f.fourierCoeff2D_eq_zero (Or.inl (by omega)),
      g.fourierCoeff2D_eq_zero (Or.inl (by omega))]

/-- Non-negative 2D Fourier modes lie in $H^2(\mathbb{T}^2)$. -/
theorem fourierMode2D_mem_hardySubmodule2D {k l : ℤ} (hk : 0 ≤ k) (hl : 0 ≤ l) :
    fourierMode2D k l ∈ hardySubmodule2D := by
  rw [mem_hardySubmodule2D_iff_fourierCoeff2D]
  intro k' l' hkl
  rw [fourierCoeff2D_fourierMode2D]
  split_ifs with heq
  · omega
  · rfl

/-! ### 3. Marginal Projections and Continuous Quadrant Decomposition -/

/-- First-variable marginal projection $F(e^{it}) = \frac{1}{2\pi}\int_{-\pi}^{\pi}
f(e^{it}, e^{is})\,ds$, keeping Fourier modes `(k, 0)`. -/
def marginalF : L2Torus2 →L[ℂ] L2Torus2 :=
  filterCLM (fun _ l ↦ l = 0)

/-- Second-variable marginal projection $G(e^{is}) = \frac{1}{2\pi}\int_{-\pi}^{\pi}
f(e^{it}, e^{is})\,dt$, keeping Fourier modes `(0, l)`. -/
def marginalG : L2Torus2 →L[ℂ] L2Torus2 :=
  filterCLM (fun k _ ↦ k = 0)

/-- Fourier coefficients of `marginalF f`. -/
@[simp]
theorem fourierCoeff2D_marginalF (f : L2Torus2) (k l : ℤ) :
    fourierCoeff2D (marginalF f) k l = if l = 0 then fourierCoeff2D f k 0 else 0 := by
  rw [marginalF, fourierCoeff2D_filterCLM]
  split_ifs with hl
  · subst hl; rfl
  · rfl

/-- Fourier coefficients of `marginalG f`. -/
@[simp]
theorem fourierCoeff2D_marginalG (f : L2Torus2) (k l : ℤ) :
    fourierCoeff2D (marginalG f) k l = if k = 0 then fourierCoeff2D f 0 l else 0 := by
  rw [marginalG, fourierCoeff2D_filterCLM]
  split_ifs with hk
  · subst hk; rfl
  · rfl

/-- The `(0, 0)`-mode projection $c_{0,0} \mathbf{1}$. -/
def constMode00 (f : L2Torus2) : L2Torus2 :=
  fourierCoeff2D f 0 0 • fourierMode2D 0 0

/-- Unfolding equation for `constMode00`. -/
theorem constMode00_def (f : L2Torus2) :
    constMode00 f = fourierCoeff2D f 0 0 • fourierMode2D 0 0 := by
  rw [constMode00]

/-- Fourier coefficients of `constMode00 f`. -/
@[simp]
theorem fourierCoeff2D_constMode00 (f : L2Torus2) (k l : ℤ) :
    fourierCoeff2D (constMode00 f) k l = if k = 0 ∧ l = 0 then fourierCoeff2D f 0 0 else 0 := by
  rw [constMode00_def, fourierCoeff2D_smul, fourierCoeff2D_fourierMode2D]
  split_ifs <;> ring

private lemma mFourier_neg_finTwo (k l : ℤ) (t s : UnitAddCircle) :
    UnitAddTorus.mFourier (-![k, l]) ![t, s] =
      fourier (T := 1) (-k) t * fourier (T := 1) (-l) s := by
  rw [UnitAddTorus.mFourier_neg, UnitAddTorus.mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, starRingEnd_apply, star_mul',
    fourier_neg]

private lemma integrable_mFourier_smul (f : L2Torus2) (k l : ℤ) :
    Integrable (fun z : UnitAddTorus (Fin 2) ↦ UnitAddTorus.mFourier (-![k, l]) z • f z) := by
  have hf : Integrable (f : UnitAddTorus (Fin 2) → ℂ) :=
    (L2.integrable_inner (fourierMode2D 0 0) f).congr <| by
      filter_upwards [UnitAddTorus.coeFn_mFourierLp (d := Fin 2) 2 0] with z hz
      have h0 : (0 : Fin 2 → ℤ) = ![0, 0] := by ext i; fin_cases i <;> rfl
      rw [fourierMode2D_def, ← h0, RCLike.inner_apply, hz]
      simp [UnitAddTorus.mFourier_zero]
  refine (hf.norm.const_mul 1).mono' ?_ ?_
  · exact ((UnitAddTorus.mFourier (-![k, l])).continuous.aestronglyMeasurable).smul
      (Lp.aestronglyMeasurable f)
  · filter_upwards with z
    rw [norm_smul, one_mul]
    exact mul_le_of_le_one_left (norm_nonneg _)
      ((ContinuousMap.norm_coe_le_norm (UnitAddTorus.mFourier (-![k, l])) z).trans
        UnitAddTorus.mFourier_norm.le)

/-- Identity connecting `fourierCoeff2D f k 0` to the 1D Fourier coefficient of the second-variable
marginal integral $t \mapsto \int_{\mathbb{T}} f(t, s)\,ds$ (eq. (4)). -/
theorem fourierCoeff2D_zero_right_eq_fourierCoeff_integral (f : L2Torus2) (k : ℤ) :
    fourierCoeff2D f k 0 =
      fourierCoeff (T := 1) (fun t : UnitAddCircle ↦ ∫ s : UnitAddCircle, f ![t, s]) k := by
  rw [fourierCoeff2D_def, UnitAddTorus.mFourierCoeff]
  have hmp : MeasurePreserving (MeasurableEquiv.finTwoArrow (α := UnitAddCircle))
      (Measure.pi fun _ : Fin 2 ↦ AddCircle.haarAddCircle)
      (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) :=
    volume_preserving_finTwoArrow UnitAddCircle
  have hint : Integrable
      (fun p : UnitAddCircle × UnitAddCircle ↦
        UnitAddTorus.mFourier (-![k, 0]) ![p.1, p.2] • f ![p.1, p.2])
      (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) := by
    have hcomp :=
      (hmp.symm.integrable_comp_emb
        (MeasurableEquiv.finTwoArrow (α := UnitAddCircle)).symm.measurableEmbedding).mpr
      (integrable_mFourier_smul f k 0)
    refine hcomp.congr (Eventually.of_forall fun p ↦ ?_)
    simp [Function.comp_apply]
  change (∫ y : UnitAddTorus (Fin 2), UnitAddTorus.mFourier (-![k, 0]) y • f y
    ∂(Measure.pi fun _ : Fin 2 ↦ AddCircle.haarAddCircle)) = _
  rw [← hmp.symm.integral_comp']
  have hcongr :
      (fun p : UnitAddCircle × UnitAddCircle ↦
        UnitAddTorus.mFourier (-![k, 0])
          ((MeasurableEquiv.finTwoArrow (α := UnitAddCircle)).symm p) •
          f ((MeasurableEquiv.finTwoArrow (α := UnitAddCircle)).symm p)) =
      (fun p : UnitAddCircle × UnitAddCircle ↦
        UnitAddTorus.mFourier (-![k, 0]) ![p.1, p.2] • f ![p.1, p.2]) := by
    ext p
    simp
  rw [hcongr, integral_prod _ hint, fourierCoeff]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  simp_rw [mFourier_neg_finTwo, neg_zero, fourier_zero, mul_one, smul_eq_mul, integral_const_mul]
  rfl

/-- Identity connecting `fourierCoeff2D f 0 l` to the 1D Fourier coefficient of the first-variable
marginal integral $s \mapsto \int_{\mathbb{T}} f(t, s)\,dt$ (eq. (4)). -/
theorem fourierCoeff2D_zero_left_eq_fourierCoeff_integral (f : L2Torus2) (l : ℤ) :
    fourierCoeff2D f 0 l =
      fourierCoeff (T := 1) (fun s : UnitAddCircle ↦ ∫ t : UnitAddCircle, f ![t, s]) l := by
  rw [fourierCoeff2D_def, UnitAddTorus.mFourierCoeff]
  have hmp : MeasurePreserving (MeasurableEquiv.finTwoArrow (α := UnitAddCircle))
      (Measure.pi fun _ : Fin 2 ↦ AddCircle.haarAddCircle)
      (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) :=
    volume_preserving_finTwoArrow UnitAddCircle
  have hint : Integrable
      (fun p : UnitAddCircle × UnitAddCircle ↦
        UnitAddTorus.mFourier (-![0, l]) ![p.1, p.2] • f ![p.1, p.2])
      (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) := by
    have hcomp :=
      (hmp.symm.integrable_comp_emb
        (MeasurableEquiv.finTwoArrow (α := UnitAddCircle)).symm.measurableEmbedding).mpr
      (integrable_mFourier_smul f 0 l)
    refine hcomp.congr (Eventually.of_forall fun p ↦ ?_)
    simp [Function.comp_apply]
  change (∫ y : UnitAddTorus (Fin 2), UnitAddTorus.mFourier (-![0, l]) y • f y
    ∂(Measure.pi fun _ : Fin 2 ↦ AddCircle.haarAddCircle)) = _
  rw [← hmp.symm.integral_comp']
  have hcongr :
      (fun p : UnitAddCircle × UnitAddCircle ↦
        UnitAddTorus.mFourier (-![0, l])
          ((MeasurableEquiv.finTwoArrow (α := UnitAddCircle)).symm p) •
          f ((MeasurableEquiv.finTwoArrow (α := UnitAddCircle)).symm p)) =
      (fun p : UnitAddCircle × UnitAddCircle ↦
        UnitAddTorus.mFourier (-![0, l]) ![p.1, p.2] • f ![p.1, p.2]) := by
    ext p
    simp
  rw [hcongr, integral_prod_symm _ hint, fourierCoeff]
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  simp_rw [mFourier_neg_finTwo, neg_zero, fourier_zero, one_mul, smul_eq_mul, integral_const_mul]
  rfl

/-- Four-quadrant inclusion–exclusion identity on $L^2(\mathbb{T}^2)$ (eq. (3)):
$f = f^{+,+} + f^{+,-} + f^{-,+} + f^{-,-} - F - G - c_{0,0}$. -/
theorem quadrant_inclusion_exclusion (f : L2Torus2) :
    f = quadrantPP f + quadrantPM f + quadrantMP f + quadrantMM f -
      marginalF f - marginalG f - constMode00 f := by
  apply eq_of_fourierCoeff2D_eq
  intro k l
  simp only [fourierCoeff2D_add, fourierCoeff2D_sub, fourierCoeff2D_quadrantPP,
    fourierCoeff2D_quadrantPM, fourierCoeff2D_quadrantMP, fourierCoeff2D_quadrantMM,
    fourierCoeff2D_marginalF, fourierCoeff2D_marginalG, fourierCoeff2D_constMode00]
  by_cases hk0 : k = 0 <;> by_cases hl0 : l = 0
  · subst hk0; subst hl0; simp
  · subst hk0
    by_cases hl : 0 ≤ l
    · have hnl : ¬ l ≤ 0 := by omega
      simp [hl, hnl, hl0]
    · have hnl : l ≤ 0 := by omega
      simp [hl, hnl, hl0]
  · subst hl0
    by_cases hk : 0 ≤ k
    · have hnk : ¬ k ≤ 0 := by omega
      simp [hk, hnk, hk0]
    · have hnk : k ≤ 0 := by omega
      simp [hk, hnk, hk0]
  · by_cases hk : 0 ≤ k <;> by_cases hl : 0 ≤ l
    · have hnk : ¬ k ≤ 0 := by omega
      have hnl : ¬ l ≤ 0 := by omega
      simp [hk, hl, hnk, hnl, hk0, hl0]
    · have hnk : ¬ k ≤ 0 := by omega
      have hnl : l ≤ 0 := by omega
      simp [hk, hl, hnk, hnl, hk0, hl0]
    · have hnk : k ≤ 0 := by omega
      have hnl : ¬ l ≤ 0 := by omega
      simp [hk, hl, hnk, hnl, hk0, hl0]
    · have hnk : k ≤ 0 := by omega
      have hnl : l ≤ 0 := by omega
      simp [hk, hl, hnk, hnl, hk0, hl0]

private def conjReflectSeq (x : lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2) :
    lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2 :=
  ⟨fun n ↦ starRingEnd ℂ (x (-n)), by
    change Memℓp _ 2
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    have hsum : Summable (fun n : Fin 2 → ℤ ↦ ‖x n‖ ^ (2 : ℝ)) :=
      x.2.summable (by norm_num)
    simp only [RCLike.norm_conj, ENNReal.toReal_ofNat]
    exact (Equiv.neg (Fin 2 → ℤ)).summable_iff.mpr hsum⟩

/-- Conjugate reflection on $L^2(\mathbb{T}^2)$ mapping $c_{k,l} \mapsto \overline{c_{-k,-l}}$,
corresponding to pointwise complex conjugation $f \mapsto \overline{f}$. -/
def conjReflect2D (f : L2Torus2) : L2Torus2 :=
  UnitAddTorus.mFourierBasis.repr.symm (conjReflectSeq (UnitAddTorus.mFourierBasis.repr f))

/-- Fourier coefficients of `conjReflect2D f`. -/
@[simp]
theorem fourierCoeff2D_conjReflect2D (f : L2Torus2) (k l : ℤ) :
    fourierCoeff2D (conjReflect2D f) k l = starRingEnd ℂ (fourierCoeff2D f (-k) (-l)) := by
  rw [fourierCoeff2D_eq_repr, conjReflect2D, LinearIsometryEquiv.apply_symm_apply]
  have hneg : -(![k, l] : Fin 2 → ℤ) = ![-k, -l] := by
    ext i; fin_cases i <;> rfl
  simp [conjReflectSeq, hneg, fourierCoeff2D_eq_repr]

/-- `conjReflect2D` is an involution on $L^2(\mathbb{T}^2)$. -/
@[simp]
theorem conjReflect2D_conjReflect2D (f : L2Torus2) :
    conjReflect2D (conjReflect2D f) = f := by
  apply eq_of_fourierCoeff2D_eq
  intro k l
  simp

/-- `conjReflect2D` is additive. -/
@[simp]
theorem conjReflect2D_add (f g : L2Torus2) :
    conjReflect2D (f + g) = conjReflect2D f + conjReflect2D g := by
  apply eq_of_fourierCoeff2D_eq
  intro k l
  simp

/-- `conjReflect2D` is conjugate-linear with respect to scalar multiplication. -/
@[simp]
theorem conjReflect2D_smul (c : ℂ) (f : L2Torus2) :
    conjReflect2D (c • f) = starRingEnd ℂ c • conjReflect2D f := by
  apply eq_of_fourierCoeff2D_eq
  intro k l
  simp

/-- `conjReflect2D g` agrees almost everywhere with pointwise complex conjugation
$z \mapsto \overline{g(z)}$. -/
theorem ae_coe_conjReflect2D (g : L2Torus2) :
    (conjReflect2D g : UnitAddTorus (Fin 2) → ℂ) =ᵐ[volume] fun z ↦ starRingEnd ℂ (g z) := by
  have hmem : MemLp (fun z : UnitAddTorus (Fin 2) ↦ starRingEnd ℂ (g z)) 2 volume := by
    rw [memLp_iff, eLpNorm_congr_norm_ae
      (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable g))
      (Lp.aestronglyMeasurable g)
      (Eventually.of_forall fun z ↦ RCLike.norm_conj (g z))]
    exact Lp.eLpNorm_lt_top g
  set gConj : L2Torus2 := hmem.toLp (fun z ↦ starRingEnd ℂ (g z))
  have hae : (gConj : UnitAddTorus (Fin 2) → ℂ) =ᵐ[volume] fun z ↦ starRingEnd ℂ (g z) :=
    hmem.coeFn_toLp
  have heq : conjReflect2D g = gConj := by
    apply eq_of_fourierCoeff2D_eq
    intro k l
    rw [fourierCoeff2D_conjReflect2D, fourierCoeff2D_def, fourierCoeff2D_def,
      UnitAddTorus.mFourierCoeff, UnitAddTorus.mFourierCoeff]
    have h1 : (∫ z, UnitAddTorus.mFourier (-![k, l]) z • gConj z) =
        ∫ z, starRingEnd ℂ (UnitAddTorus.mFourier (-![-k, -l]) z • g z) := by
      refine integral_congr_ae ?_
      filter_upwards [hae] with z hz
      have hneg : -(![-k, -l] : Fin 2 → ℤ) = ![k, l] := by
        ext i; fin_cases i <;> simp
      rw [hz, smul_eq_mul, smul_eq_mul, map_mul, hneg, UnitAddTorus.mFourier_neg]
    rw [h1, integral_conj]
  rwa [heq]

/-- Adding a function and its conjugate reflection gives twice its real part almost everywhere:
$(g + \overline{g})(z) = 2 \mathrm{Re}(g(z))$. -/
theorem ae_coe_add_conjReflect2D (g : L2Torus2) :
    ((g + conjReflect2D g : L2Torus2) : UnitAddTorus (Fin 2) → ℂ) =ᵐ[volume]
      fun z ↦ ((2 * (g z).re : ℝ) : ℂ) := by
  filter_upwards [Lp.coeFn_add g (conjReflect2D g), ae_coe_conjReflect2D g] with z hadd hconj
  rw [hadd, Pi.add_apply, hconj, Complex.add_conj]

/-- Hermitian symmetry of Fourier coefficients characterizing real-valued signals in
$L^2(\mathbb{T}^2)$: $c_{-k,-l} = \overline{c_{k,l}}$ for all $k, l \in \mathbb{Z}$. -/
def IsRealValued2D (f : L2Torus2) : Prop :=
  ∀ k l : ℤ, fourierCoeff2D f (-k) (-l) = starRingEnd ℂ (fourierCoeff2D f k l)

/-- Unfolding equation for `IsRealValued2D`. -/
theorem isRealValued2D_def (f : L2Torus2) :
    IsRealValued2D f ↔
      ∀ k l : ℤ, fourierCoeff2D f (-k) (-l) = starRingEnd ℂ (fourierCoeff2D f k l) := Iff.rfl

/-- A signal in $L^2(\mathbb{T}^2)$ satisfies `IsRealValued2D` iff it is fixed by
`conjReflect2D`. -/
theorem isRealValued2D_iff_conjReflect2D_eq (f : L2Torus2) :
    IsRealValued2D f ↔ conjReflect2D f = f := by
  constructor
  · intro hf
    apply eq_of_fourierCoeff2D_eq
    intro k l
    rw [fourierCoeff2D_conjReflect2D, hf k l, starRingEnd_self_apply]
  · intro hf k l
    have hcoeff : fourierCoeff2D (conjReflect2D f) k l = fourierCoeff2D f k l :=
      congrArg (fun g ↦ fourierCoeff2D g k l) hf
    rw [fourierCoeff2D_conjReflect2D] at hcoeff
    exact (starRingEnd_self_apply _).symm.trans (congrArg (starRingEnd ℂ) hcoeff)

/-- If $f \in L^2(\mathbb{T}^2)$ has zero imaginary part almost everywhere, then
`IsRealValued2D f`. -/
theorem isRealValued2D_of_ae_im_eq_zero {f : L2Torus2}
    (hf : ∀ᵐ z, (f z).im = 0) : IsRealValued2D f := by
  rw [isRealValued2D_iff_conjReflect2D_eq]
  apply Lp.ext
  filter_upwards [ae_coe_conjReflect2D f, hf] with z hconj him
  rw [hconj, Complex.conj_eq_iff_im]
  exact him

/-- For a real-valued signal $f$, $f^{-,-} = \overline{f^{+,+}}$ (line 554). -/
theorem quadrantMM_eq_conjReflect2D_quadrantPP {f : L2Torus2} (hf : IsRealValued2D f) :
    quadrantMM f = conjReflect2D (quadrantPP f) := by
  apply eq_of_fourierCoeff2D_eq
  intro k l
  rw [fourierCoeff2D_quadrantMM, fourierCoeff2D_conjReflect2D, fourierCoeff2D_quadrantPP]
  split_ifs with h1 h2 h2
  · rw [hf k l, starRingEnd_self_apply]
  · omega
  · omega
  · simp

/-- For a real-valued signal $f$, $f^{-,+} = \overline{f^{+,-}}$ (line 554). -/
theorem quadrantMP_eq_conjReflect2D_quadrantPM {f : L2Torus2} (hf : IsRealValued2D f) :
    quadrantMP f = conjReflect2D (quadrantPM f) := by
  apply eq_of_fourierCoeff2D_eq
  intro k l
  rw [fourierCoeff2D_quadrantMP, fourierCoeff2D_conjReflect2D, fourierCoeff2D_quadrantPM]
  split_ifs with h1 h2 h2
  · rw [hf k l, starRingEnd_self_apply]
  · omega
  · omega
  · simp

/-- Continuous quadrant decomposition for real-valued signals (`\label{fc0}`, eq. (2)):
$f = (f^{+,+} + \overline{f^{+,+}}) + (f^{+,-} + \overline{f^{+,-}}) - F - G - c_{0,0}$. -/
theorem real_quadrant_decomp {f : L2Torus2} (hf : IsRealValued2D f) :
    f = (quadrantPP f + conjReflect2D (quadrantPP f)) +
      (quadrantPM f + conjReflect2D (quadrantPM f)) -
      marginalF f - marginalG f - constMode00 f := by
  calc
    f = quadrantPP f + quadrantPM f + quadrantMP f + quadrantMM f -
          marginalF f - marginalG f - constMode00 f :=
      quadrant_inclusion_exclusion f
    _ = quadrantPP f + quadrantPM f + conjReflect2D (quadrantPM f) +
          conjReflect2D (quadrantPP f) - marginalF f - marginalG f - constMode00 f := by
      rw [quadrantMP_eq_conjReflect2D_quadrantPM hf,
        quadrantMM_eq_conjReflect2D_quadrantPP hf]
    _ = (quadrantPP f + conjReflect2D (quadrantPP f)) +
          (quadrantPM f + conjReflect2D (quadrantPM f)) -
          marginalF f - marginalG f - constMode00 f := by
      abel

/-- Almost-everywhere pointwise real-part form of `\label{fc0}` (eq. (2)):
$f = 2\mathrm{Re}\{f^{+,+}\} + 2\mathrm{Re}\{f^{+,-}\} - F - G - c_{0,0}$. -/
theorem ae_real_quadrant_decomp {f : L2Torus2} (hf : IsRealValued2D f) :
    (f : UnitAddTorus (Fin 2) → ℂ) =ᵐ[volume]
      fun z ↦ ((2 * (quadrantPP f z).re + 2 * (quadrantPM f z).re : ℝ) : ℂ) -
        marginalF f z - marginalG f z - constMode00 f z := by
  have h1 : (f : UnitAddTorus (Fin 2) → ℂ) =ᵐ[volume]
      (((quadrantPP f + conjReflect2D (quadrantPP f)) +
        (quadrantPM f + conjReflect2D (quadrantPM f)) -
        marginalF f - marginalG f - constMode00 f : L2Torus2) :
        UnitAddTorus (Fin 2) → ℂ) := by
    rw [← real_quadrant_decomp hf]
  filter_upwards [h1,
    Lp.coeFn_sub
      ((quadrantPP f + conjReflect2D (quadrantPP f)) +
        (quadrantPM f + conjReflect2D (quadrantPM f)) -
        marginalF f - marginalG f) (constMode00 f),
    Lp.coeFn_sub
      ((quadrantPP f + conjReflect2D (quadrantPP f)) +
        (quadrantPM f + conjReflect2D (quadrantPM f)) -
        marginalF f) (marginalG f),
    Lp.coeFn_sub
      ((quadrantPP f + conjReflect2D (quadrantPP f)) +
        (quadrantPM f + conjReflect2D (quadrantPM f))) (marginalF f),
    Lp.coeFn_add (quadrantPP f + conjReflect2D (quadrantPP f))
      (quadrantPM f + conjReflect2D (quadrantPM f)),
    ae_coe_add_conjReflect2D (quadrantPP f),
    ae_coe_add_conjReflect2D (quadrantPM f)] with z hf' hs1 hs2 hs3 hadd hpp hpm
  rw [hf', hs1, Pi.sub_apply, hs2, Pi.sub_apply, hs3, Pi.sub_apply, hadd, Pi.add_apply, hpp, hpm]
  push_cast
  ring

/-! ### 4. Tensor Product $H^2(\mathbb{T}) \otimes H^2(\mathbb{T})
and 2D Takenaka–Malmquist System (Section II-A) -/

private def natPairToFin2 (p : ℕ × ℕ) : Fin 2 → ℤ :=
  ![(p.1 : ℤ), (p.2 : ℤ)]

private lemma natPairToFin2_injective : Function.Injective natPairToFin2 := by
  intro p q h
  exact Prod.ext (Int.ofNat.inj (congr_fun h 0)) (Int.ofNat.inj (congr_fun h 1))

private def tensorSeq (f g : TauCeti.HardySpace) (n : Fin 2 → ℤ) : ℂ :=
  if 0 ≤ n 0 ∧ 0 ≤ n 1 then
    TauCeti.hardyBasis.repr f (n 0).toNat * TauCeti.hardyBasis.repr g (n 1).toNat
  else 0

private lemma memℓp_tensorSeq (f g : TauCeti.HardySpace) :
    Memℓp (tensorSeq f g) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  have hf : Summable (fun m : ℕ ↦ ‖TauCeti.hardyBasis.repr f m‖ ^ (2 : ℝ)) :=
    (TauCeti.hardyBasis.repr f).2.summable (by norm_num)
  have hg : Summable (fun m : ℕ ↦ ‖TauCeti.hardyBasis.repr g m‖ ^ (2 : ℝ)) :=
    (TauCeti.hardyBasis.repr g).2.summable (by norm_num)
  have hprod : Summable (fun p : ℕ × ℕ ↦ ‖tensorSeq f g (natPairToFin2 p)‖ ^ (2 : ℝ)) := by
    have hmul := hf.mul_of_nonneg hg (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    refine hmul.congr fun p ↦ ?_
    simp [tensorSeq, natPairToFin2, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  rw [← natPairToFin2_injective.summable_iff]
  · exact hprod
  · intro n hn
    have hneg : ¬ (0 ≤ n 0 ∧ 0 ≤ n 1) := by
      rintro ⟨h0, h1⟩
      refine hn ⟨((n 0).toNat, (n 1).toNat), ?_⟩
      ext i
      fin_cases i
      · exact Int.toNat_of_nonneg h0
      · exact Int.toNat_of_nonneg h1
    simp [tensorSeq, hneg]

private def tensorL2 (f g : TauCeti.HardySpace) : L2Torus2 :=
  UnitAddTorus.mFourierBasis.repr.symm ⟨tensorSeq f g, memℓp_tensorSeq f g⟩

private lemma fourierCoeff2D_tensorL2 (f g : TauCeti.HardySpace) (k l : ℤ) :
    fourierCoeff2D (tensorL2 f g) k l =
      if 0 ≤ k ∧ 0 ≤ l then
        TauCeti.hardyBasis.repr f k.toNat * TauCeti.hardyBasis.repr g l.toNat
      else 0 := by
  rw [fourierCoeff2D_eq_repr, tensorL2, LinearIsometryEquiv.apply_symm_apply]
  simp [tensorSeq]

/-- The tensor product embedding $(f, g) \mapsto f \otimes g$ mapping
$H^2(\mathbb{T}) \times H^2(\mathbb{T})$ into $H^2(\mathbb{T}^2)$ (Section II-A, line 543). -/
def tensorHardy2D (f g : TauCeti.HardySpace) : HardySpace2D :=
  ⟨tensorL2 f g, by
    rw [mem_hardySubmodule2D_iff_fourierCoeff2D]
    intro k l hkl
    rw [fourierCoeff2D_tensorL2]
    split_ifs with h
    · omega
    · rfl⟩

/-- The `(k, l)`-th 2D Fourier coefficient of `tensorHardy2D f g` is the product of the 1D
Fourier coefficients when $k, l \ge 0$ and `0` otherwise. -/
@[simp]
theorem fourierCoeff2D_tensorHardy2D (f g : TauCeti.HardySpace) (k l : ℤ) :
    fourierCoeff2D (tensorHardy2D f g : L2Torus2) k l =
      if 0 ≤ k ∧ 0 ≤ l then
        TauCeti.hardyBasis.repr f k.toNat * TauCeti.hardyBasis.repr g l.toNat
      else 0 :=
  fourierCoeff2D_tensorL2 f g k l

private lemma summable_norm_inner_hardyBasis (f₁ f₂ : TauCeti.HardySpace) :
    Summable (fun m : ℕ ↦ ‖⟪f₁, TauCeti.hardyBasis m⟫_ℂ * ⟪TauCeti.hardyBasis m, f₂⟫_ℂ‖) := by
  have h1 : Summable (fun m : ℕ ↦ ‖TauCeti.hardyBasis.repr f₁ m‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (TauCeti.hardyBasis.repr f₁).2.summable (by norm_num)
  have h2 : Summable (fun m : ℕ ↦ ‖TauCeti.hardyBasis.repr f₂ m‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (TauCeti.hardyBasis.repr f₂).2.summable (by norm_num)
  refine ((h1.add h2).div_const 2).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
  have hle := two_mul_le_add_sq ‖TauCeti.hardyBasis.repr f₁ m‖ ‖TauCeti.hardyBasis.repr f₂ m‖
  rw [TauCeti.hardyBasis.repr_apply_apply, TauCeti.hardyBasis.repr_apply_apply] at hle
  rw [norm_mul, ← inner_conj_symm, RCLike.norm_conj, TauCeti.hardyBasis.repr_apply_apply,
    TauCeti.hardyBasis.repr_apply_apply]
  linarith

/-- Inner product formula on pure tensors in $H^2(\mathbb{T}^2)$:
$\langle f_1 \otimes g_1, f_2 \otimes g_2 \rangle_{H^2(\mathbb{T}^2)} =
\langle f_1, f_2 \rangle_{H^2(\mathbb{T})} \langle g_1, g_2 \rangle_{H^2(\mathbb{T})}$. -/
theorem inner_tensorHardy2D (f₁ f₂ g₁ g₂ : TauCeti.HardySpace) :
    ⟪tensorHardy2D f₁ g₁, tensorHardy2D f₂ g₂⟫_ℂ = ⟪f₁, f₂⟫_ℂ * ⟪g₁, g₂⟫_ℂ := by
  change ⟪(tensorHardy2D f₁ g₁ : L2Torus2), (tensorHardy2D f₂ g₂ : L2Torus2)⟫_ℂ =
    ⟪f₁, f₂⟫_ℂ * ⟪g₁, g₂⟫_ℂ
  have h2d := UnitAddTorus.mFourierBasis.hasSum_inner_mul_inner
    (tensorHardy2D f₁ g₁ : L2Torus2) (tensorHardy2D f₂ g₂ : L2Torus2)
  have hf := TauCeti.hardyBasis.hasSum_inner_mul_inner f₁ f₂
  have hg := TauCeti.hardyBasis.hasSum_inner_mul_inner g₁ g₂
  have hprod_norm : Summable
      (fun p : ℕ × ℕ ↦
        ‖(⟪f₁, TauCeti.hardyBasis p.1⟫_ℂ * ⟪TauCeti.hardyBasis p.1, f₂⟫_ℂ) *
          (⟪g₁, TauCeti.hardyBasis p.2⟫_ℂ * ⟪TauCeti.hardyBasis p.2, g₂⟫_ℂ)‖) := by
    refine ((summable_norm_inner_hardyBasis f₁ f₂).mul_of_nonneg
      (summable_norm_inner_hardyBasis g₁ g₂)
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).congr fun p ↦ ?_
    exact (norm_mul _ _).symm
  have hprod : HasSum
      (fun p : ℕ × ℕ ↦
        (⟪f₁, TauCeti.hardyBasis p.1⟫_ℂ * ⟪TauCeti.hardyBasis p.1, f₂⟫_ℂ) *
        (⟪g₁, TauCeti.hardyBasis p.2⟫_ℂ * ⟪TauCeti.hardyBasis p.2, g₂⟫_ℂ))
      (⟪f₁, f₂⟫_ℂ * ⟪g₁, g₂⟫_ℂ) :=
    hf.mul hg hprod_norm.of_norm
  have hterm : ∀ p : ℕ × ℕ,
      (⟪f₁, TauCeti.hardyBasis p.1⟫_ℂ * ⟪TauCeti.hardyBasis p.1, f₂⟫_ℂ) *
        (⟪g₁, TauCeti.hardyBasis p.2⟫_ℂ * ⟪TauCeti.hardyBasis p.2, g₂⟫_ℂ) =
      ⟪(tensorHardy2D f₁ g₁ : L2Torus2), UnitAddTorus.mFourierBasis (natPairToFin2 p)⟫_ℂ *
        ⟪UnitAddTorus.mFourierBasis (natPairToFin2 p), (tensorHardy2D f₂ g₂ : L2Torus2)⟫_ℂ := by
    intro p
    have hleft1 :
        ⟪f₁, TauCeti.hardyBasis p.1⟫_ℂ = starRingEnd ℂ (TauCeti.hardyBasis.repr f₁ p.1) := by
      rw [TauCeti.hardyBasis.repr_apply_apply, inner_conj_symm]
    have hleft2 :
        ⟪g₁, TauCeti.hardyBasis p.2⟫_ℂ = starRingEnd ℂ (TauCeti.hardyBasis.repr g₁ p.2) := by
      rw [TauCeti.hardyBasis.repr_apply_apply, inner_conj_symm]
    have hright1 : ⟪TauCeti.hardyBasis p.1, f₂⟫_ℂ = TauCeti.hardyBasis.repr f₂ p.1 :=
      (TauCeti.hardyBasis.repr_apply_apply f₂ p.1).symm
    have hright2 : ⟪TauCeti.hardyBasis p.2, g₂⟫_ℂ = TauCeti.hardyBasis.repr g₂ p.2 :=
      (TauCeti.hardyBasis.repr_apply_apply g₂ p.2).symm
    have h2d1 : ⟪(tensorHardy2D f₁ g₁ : L2Torus2),
        UnitAddTorus.mFourierBasis (natPairToFin2 p)⟫_ℂ =
        starRingEnd ℂ (fourierCoeff2D (tensorHardy2D f₁ g₁ : L2Torus2) (p.1 : ℤ) (p.2 : ℤ)) := by
      rw [← inner_conj_symm, ← UnitAddTorus.mFourierBasis.repr_apply_apply, natPairToFin2,
        fourierCoeff2D_eq_repr]
    have h2d2 : ⟪UnitAddTorus.mFourierBasis (natPairToFin2 p),
        (tensorHardy2D f₂ g₂ : L2Torus2)⟫_ℂ =
        fourierCoeff2D (tensorHardy2D f₂ g₂ : L2Torus2) (p.1 : ℤ) (p.2 : ℤ) := by
      rw [← UnitAddTorus.mFourierBasis.repr_apply_apply, natPairToFin2, fourierCoeff2D_eq_repr]
    rw [hleft1, hleft2, hright1, hright2, h2d1, h2d2, fourierCoeff2D_tensorHardy2D,
      fourierCoeff2D_tensorHardy2D]
    simp only [Nat.cast_nonneg, and_self, ↓reduceIte, Int.toNat_natCast, map_mul]
    ring
  have hprod' : HasSum
      (fun p : ℕ × ℕ ↦
        ⟪(tensorHardy2D f₁ g₁ : L2Torus2), UnitAddTorus.mFourierBasis (natPairToFin2 p)⟫_ℂ *
          ⟪UnitAddTorus.mFourierBasis (natPairToFin2 p), (tensorHardy2D f₂ g₂ : L2Torus2)⟫_ℂ)
      (⟪f₁, f₂⟫_ℂ * ⟪g₁, g₂⟫_ℂ) :=
    hprod.congr_fun fun p ↦ (hterm p).symm
  have h2d_comp : HasSum
      (fun n : Fin 2 → ℤ ↦
        ⟪(tensorHardy2D f₁ g₁ : L2Torus2), UnitAddTorus.mFourierBasis n⟫_ℂ *
          ⟪UnitAddTorus.mFourierBasis n, (tensorHardy2D f₂ g₂ : L2Torus2)⟫_ℂ)
      (⟪f₁, f₂⟫_ℂ * ⟪g₁, g₂⟫_ℂ) := by
    rw [← natPairToFin2_injective.hasSum_iff]
    · exact hprod'
    · intro n hn
      have hneg : ¬ (0 ≤ n 0 ∧ 0 ≤ n 1) := by
        rintro ⟨h0, h1⟩
        refine hn ⟨((n 0).toNat, (n 1).toNat), ?_⟩
        ext i
        fin_cases i
        · exact Int.toNat_of_nonneg h0
        · exact Int.toNat_of_nonneg h1
      have hcoeff : fourierCoeff2D (tensorHardy2D f₂ g₂ : L2Torus2) (n 0) (n 1) = 0 := by
        rw [fourierCoeff2D_tensorHardy2D, ite_eq_right_iff.mpr fun h ↦ absurd h hneg]
      have hn' : n = ![n 0, n 1] := by
        ext i; fin_cases i <;> rfl
      rw [← UnitAddTorus.mFourierBasis.repr_apply_apply, hn', ← fourierCoeff2D_eq_repr, hcoeff,
        mul_zero]
  exact h2d.unique h2d_comp

/-- Norm multiplicativity on pure tensors: $\|f \otimes g\|_{H^2(\mathbb{T}^2)} =
\|f\|_{H^2(\mathbb{T})} \|g\|_{H^2(\mathbb{T})}$. -/
theorem norm_tensorHardy2D (f g : TauCeti.HardySpace) :
    ‖tensorHardy2D f g‖ = ‖f‖ * ‖g‖ := by
  have hsq : ‖tensorHardy2D f g‖ ^ 2 = (‖f‖ * ‖g‖) ^ 2 := by
    have h1 : ((‖tensorHardy2D f g‖ ^ 2 : ℝ) : ℂ) = ⟪tensorHardy2D f g, tensorHardy2D f g⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    have h2 : ((‖f‖ ^ 2 : ℝ) : ℂ) = ⟪f, f⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    have h3 : ((‖g‖ ^ 2 : ℝ) : ℂ) = ⟪g, g⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    have hc : ((‖tensorHardy2D f g‖ ^ 2 : ℝ) : ℂ) = (((‖f‖ * ‖g‖) ^ 2 : ℝ) : ℂ) := by
      rw [h1, inner_tensorHardy2D, ← h2, ← h3]
      push_cast
      ring
    exact Complex.ofReal_injective hc
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

/-- `tensorHardy2D` is additive in the first factor. -/
theorem tensorHardy2D_add_left (f₁ f₂ g : TauCeti.HardySpace) :
    tensorHardy2D (f₁ + f₂) g = tensorHardy2D f₁ g + tensorHardy2D f₂ g := by
  apply HardySpace2D.ext
  intro k l hk hl
  rw [Submodule.coe_add, fourierCoeff2D_add, fourierCoeff2D_tensorHardy2D,
    fourierCoeff2D_tensorHardy2D, fourierCoeff2D_tensorHardy2D]
  simp only [hk, hl, and_self, ↓reduceIte, map_add, lp.coeFn_add, Pi.add_apply, add_mul]

/-- `tensorHardy2D` is additive in the second factor. -/
theorem tensorHardy2D_add_right (f g₁ g₂ : TauCeti.HardySpace) :
    tensorHardy2D f (g₁ + g₂) = tensorHardy2D f g₁ + tensorHardy2D f g₂ := by
  apply HardySpace2D.ext
  intro k l hk hl
  rw [Submodule.coe_add, fourierCoeff2D_add, fourierCoeff2D_tensorHardy2D,
    fourierCoeff2D_tensorHardy2D, fourierCoeff2D_tensorHardy2D]
  simp only [hk, hl, and_self, ↓reduceIte, map_add, lp.coeFn_add, Pi.add_apply, mul_add]

/-- `tensorHardy2D` is `ℂ`-linear in the first factor. -/
theorem tensorHardy2D_smul_left (c : ℂ) (f g : TauCeti.HardySpace) :
    tensorHardy2D (c • f) g = c • tensorHardy2D f g := by
  apply HardySpace2D.ext
  intro k l hk hl
  rw [Submodule.coe_smul, fourierCoeff2D_smul, fourierCoeff2D_tensorHardy2D,
    fourierCoeff2D_tensorHardy2D]
  simp only [hk, hl, and_self, ↓reduceIte, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    mul_assoc]

/-- `tensorHardy2D` is `ℂ`-linear in the second factor. -/
theorem tensorHardy2D_smul_right (c : ℂ) (f g : TauCeti.HardySpace) :
    tensorHardy2D f (c • g) = c • tensorHardy2D f g := by
  apply HardySpace2D.ext
  intro k l hk hl
  rw [Submodule.coe_smul, fourierCoeff2D_smul, fourierCoeff2D_tensorHardy2D,
    fourierCoeff2D_tensorHardy2D]
  simp only [hk, hl, and_self, ↓reduceIte, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- Tensor product of 1D Hardy monomials `TauCeti.hardyBasis k` and `TauCeti.hardyBasis l`
coincides with `fourierMode2D k l` in $L^2(\mathbb{T}^2)$. -/
theorem tensorHardy2D_hardyBasis (k l : ℕ) :
    (tensorHardy2D (TauCeti.hardyBasis k) (TauCeti.hardyBasis l) : L2Torus2) =
      fourierMode2D k l := by
  apply eq_of_fourierCoeff2D_eq
  intro m n
  rw [fourierCoeff2D_tensorHardy2D, fourierCoeff2D_fourierMode2D]
  by_cases hm : 0 ≤ m
  · by_cases hn : 0 ≤ n
    · have hm' : m.toNat = k ↔ m = (k : ℤ) := by omega
      have hn' : n.toNat = l ↔ n = (l : ℤ) := by omega
      simp only [hm, hn, and_self, ↓reduceIte, HilbertBasis.repr_self, lp.single_apply,
        Pi.single_apply, hm', hn']
      split_ifs <;> simp_all
    · have hne : ¬ (m = (k : ℤ) ∧ n = (l : ℤ)) := by omega
      simp [hn, hne]
  · have hne : ¬ (m = (k : ℤ) ∧ n = (l : ℤ)) := by omega
    simp [hm, hne]

/-- The 2D Takenaka–Malmquist system $B_k^{\mathbf{a}} \otimes B_l^{\mathbf{b}}$ in
$H^2(\mathbb{T}^2)$ associated with pole vectors $\mathbf{a} \in \mathbb{D}^N$ and
$\mathbf{b} \in \mathbb{D}^M$ (Section II-A, line 563). -/
def takenakaMalmquist2D {N M : ℕ}
    (a : Fin N → Metric.ball (0 : ℂ) 1) (b : Fin M → Metric.ball (0 : ℂ) 1)
    (k : Fin N) (l : Fin M) : HardySpace2D :=
  tensorHardy2D (TauCeti.takenakaMalmquist a k) (TauCeti.takenakaMalmquist b l)

/-- Unfolding equation for `takenakaMalmquist2D`. -/
theorem takenakaMalmquist2D_def {N M : ℕ}
    (a : Fin N → Metric.ball (0 : ℂ) 1) (b : Fin M → Metric.ball (0 : ℂ) 1)
    (k : Fin N) (l : Fin M) :
    takenakaMalmquist2D a b k l =
      tensorHardy2D (TauCeti.takenakaMalmquist a k) (TauCeti.takenakaMalmquist b l) := by
  rw [takenakaMalmquist2D]

/-- Simp unfolding for `takenakaMalmquist2D`. -/
@[simp]
theorem takenakaMalmquist2D_apply {N M : ℕ}
    (a : Fin N → Metric.ball (0 : ℂ) 1) (b : Fin M → Metric.ball (0 : ℂ) 1)
    (k : Fin N) (l : Fin M) :
    takenakaMalmquist2D a b k l =
      tensorHardy2D (TauCeti.takenakaMalmquist a k) (TauCeti.takenakaMalmquist b l) := by
  rw [takenakaMalmquist2D]

/-- The 2D Takenaka–Malmquist system $\mathcal{B}_N^{\mathbf{a}} \otimes \mathcal{B}_M^{\mathbf{b}}$
is an orthonormal system in $H^2(\mathbb{T}^2)$ for arbitrary pole vectors $\mathbf{a}, \mathbf{b}$
in the open unit disc (Section II-A, line 563). -/
theorem orthonormal_takenakaMalmquist2D {N M : ℕ}
    (a : Fin N → Metric.ball (0 : ℂ) 1) (b : Fin M → Metric.ball (0 : ℂ) 1) :
    Orthonormal ℂ (fun p : Fin N × Fin M ↦ takenakaMalmquist2D a b p.1 p.2) := by
  rw [orthonormal_iff_ite]
  intro p q
  rw [takenakaMalmquist2D_apply, takenakaMalmquist2D_apply, inner_tensorHardy2D,
    orthonormal_iff_ite.mp (TauCeti.orthonormal_takenakaMalmquist a) p.1 q.1,
    orthonormal_iff_ite.mp (TauCeti.orthonormal_takenakaMalmquist b) p.2 q.2]
  simp only [Prod.ext_iff]
  split_ifs <;> simp_all

private lemma reproducingKernel_zero_eq_hardyBasis_zero :
    TauCeti.HardySpace.reproducingKernel (0 : Metric.ball (0 : ℂ) 1) = TauCeti.hardyBasis 0 := by
  apply TauCeti.hardyBasis.repr.injective
  ext n
  rw [TauCeti.HardySpace.hardyBasis_repr_reproducingKernel, HilbertBasis.repr_self,
    lp.single_apply]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [zero_pow hn, hn.symm]

private lemma takenakaMalmquist_zero_poles {N : ℕ} (k : Fin N) :
    TauCeti.takenakaMalmquist (fun _ : Fin N ↦ (0 : Metric.ball (0 : ℂ) 1)) k =
      TauCeti.hardyBasis k.1 := by
  induction N with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    have hcons : (fun _ : Fin (n + 1) ↦ (0 : Metric.ball (0 : ℂ) 1)) =
        Fin.cons (0 : Metric.ball (0 : ℂ) 1) (fun _ : Fin n ↦ 0) := by
      ext i
      cases i using Fin.cases <;> rfl
    rw [hcons]
    cases k using Fin.cases with
    | zero =>
      rw [TauCeti.takenakaMalmquist_cons_zero, TauCeti.HardySpace.normalize_reproducingKernel,
        Metric.unitBall.coe_zero, norm_zero, reproducingKernel_zero_eq_hardyBasis_zero]
      norm_num
    | succ k' =>
      rw [TauCeti.takenakaMalmquist_cons_succ, ih k', TauCeti.blaschkeFactorLp_zero,
        ← TauCeti.hardyShift_def, TauCeti.hardyShift_hardyBasis, Fin.val_succ]

/-- Zero-pole specialization (Section I, line 527 & Section II-A, Remark 1, line 608): when all
poles in $\mathbf{a}$ and $\mathbf{b}$ are zero, the 2D Takenaka–Malmquist element
$B_k^{\mathbf{0}} \otimes B_l^{\mathbf{0}}$ reduces to the 2D Fourier monomial
$e^{2\pi i (k t + l s)}$. -/
theorem takenakaMalmquist2D_zero_poles {N M : ℕ} (k : Fin N) (l : Fin M) :
    (takenakaMalmquist2D
      (fun _ : Fin N ↦ (0 : Metric.ball (0 : ℂ) 1))
      (fun _ : Fin M ↦ (0 : Metric.ball (0 : ℂ) 1)) k l : L2Torus2) =
      fourierMode2D k.1 l.1 := by
  rw [takenakaMalmquist2D_apply, takenakaMalmquist_zero_poles k, takenakaMalmquist_zero_poles l,
    tensorHardy2D_hardyBasis]

end Papers.arxiv_1710_09277
