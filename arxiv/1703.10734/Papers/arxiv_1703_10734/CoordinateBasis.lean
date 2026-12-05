module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Absos Ali Shaikh, Haradhan Kundu, Musavvir
   Ali, Zafar Ahsan, "Curvature properties of a special type of pure radiation metrics",
   arXiv:1703.10734 (v1), https://arxiv.org/abs/1703.10734. Original paper copyright (c) 2017 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.OpenCoordinateMetric
public import PaperLib.Geometry.RobertsonWalker.WarpedProduct
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Papers.arxiv_1703_10734.Structures

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FinCases

/-!
# Half-Space Coordinates, Pure Radiation Type Metric, and Coordinate Calculus

Constructs the open coordinate chart `halfSpace4 = {(u, r, x, y) ∈ ℝ⁴ | 0 < x}` (modeled on
`EuclideanSpace ℝ (Fin 4)`), the smooth symmetric nondegenerate pure radiation type metric
`gprmMetric` (`(x w(u, x, y) + a r² / x²) du² + 2 du dr + (2 b r / x) du dx + f(x, y) (dx² + dy²)`),
its Lorentzian signatures `(1, 3)` for `f < 0` and `(3, 1)` for `0 < f`, its inverse metric,
coordinate frame and coframe fields, higher-order coordinate partial derivatives, and the
Koszul–Christoffel operator `gprmChristoffel`.

## Main declarations

* `Papers.«arxiv-1703.10734».Coord4`, `Papers.«arxiv-1703.10734».halfSpace4`,
  `Papers.«arxiv-1703.10734».coordVec`, `Papers.«arxiv-1703.10734».coordField4`,
  `Papers.«arxiv-1703.10734».coordBasis`, `Papers.«arxiv-1703.10734».coordOneForm4`
* `Papers.«arxiv-1703.10734».partialDeriv`, `Papers.«arxiv-1703.10734».pd`,
  `Papers.«arxiv-1703.10734».PrmBaseFun`
* `Papers.«arxiv-1703.10734».gprmBilin`, `Papers.«arxiv-1703.10734».gprmMetric`,
  `Papers.«arxiv-1703.10734».signature_gprmMetric_of_neg`,
  `Papers.«arxiv-1703.10734».signature_gprmMetric_of_pos`,
  `Papers.«arxiv-1703.10734».isLorentzianMetric_neg_gprmMetric_of_neg`
* `Papers.«arxiv-1703.10734».gprmInv`, `Papers.«arxiv-1703.10734».gprmChristoffel`,
  `Papers.«arxiv-1703.10734».isChristoffelOn_gprmMetric`,
  `Papers.«arxiv-1703.10734».metricSharp_coordOneForm4`,
  `Papers.«arxiv-1703.10734».gprm_dualBasis_coordBasis`,
  `Papers.«arxiv-1703.10734».ricciTensor02_eq_sum_gprm`,
  `Papers.«arxiv-1703.10734».scalarCurv_eq_sum_gprm`,
  `Papers.«arxiv-1703.10734».divTensor04_eq_sum_gprm`

## Source correspondence

`main.tex` (`arXiv:1703.10734v1`):
* Section 1 (`\label{intro}`, lines 86–108): coordinates `(x¹, x², x³, x⁴) = (u, r, x, y)` on
  `x > 0` and pure radiation type metric `\eqref{gprm}` with arbitrary smooth functions `w(u, x, y)`
  and nowhere-vanishing `f(x, y)`.
* Section 4 (`\label{gen}`, lines 411–420): matrix tensor of `\eqref{gprm}` and signature.

## Formalization Notes

In Section 1 (line 101) the parameter names `a₁, a₂` are printed instead of `a, b` (corrected in
Section 4, line 420). For Lorentzian signature `(1, 3)` (`(+, -, -, -)`), `f < 0` is required
(satisfied by the pure radiation specialization `f = -1 / p² < 0` and generalized pp-wave with
`F > 0`). All declarations hold under standard Lean axioms.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold Set TauCeti.Manifold
open TopologicalSpace (Opens)
open TopologicalSpace.Opens
open scoped BigOperators ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_1703_10734

/-! ### 1. Four-Dimensional Half-Space Chart and Coordinate Basis -/

/-- Ambient 4-dimensional coordinate model space `EuclideanSpace ℝ (Fin 4)`. -/
abbrev Coord4 : Type := EuclideanSpace ℝ (Fin 4)

/-- Standard basis vector `coordVec i : Coord4` (`i ∈ {0, 1, 2, 3}` for `u, r, x, y`). -/
def coordVec (i : Fin 4) : Coord4 :=
  EuclideanSpace.single i 1

@[simp, grind =] theorem coordVec_apply (i j : Fin 4) :
    coordVec i j = if j = i then (1 : ℝ) else 0 := by
  simp [coordVec, PiLp.single_apply]

theorem coord4_eq_sum (v : Coord4) : v = ∑ i : Fin 4, v i • coordVec i := by
  ext j
  simp [WithLp.ofLp_sum, Finset.sum_apply, coordVec_apply]

theorem finrank_coord4 : Module.finrank ℝ Coord4 = 4 := by
  simp [Coord4]

/-- Open half-space `{(u, r, x, y) ∈ ℝ⁴ | 0 < x}` (`x = z 2`). -/
def halfSpace4 : Opens Coord4 :=
  ⟨{z : Coord4 | 0 < z 2}, isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 2)⟩

@[simp, grind =] theorem mem_halfSpace4_iff {z : Coord4} : z ∈ halfSpace4 ↔ 0 < z 2 := by rfl

theorem halfSpace4_x_ne_zero (z : halfSpace4) : z.1 2 ≠ 0 := ne_of_gt z.2

instance instNonemptyHalfSpace4 : Nonempty halfSpace4 :=
  ⟨⟨coordVec 2, by simp⟩⟩

instance instPreconnectedSpaceHalfSpace4 : PreconnectedSpace halfSpace4 := by
  have hconv : Convex ℝ (halfSpace4 : Set Coord4) := by
    intro a ha b hb s t hs ht hst
    change 0 < (s • a + t • b) 2
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le hs with rfl | hs'
    · have : t = 1 := by linarith
      subst this; simpa using hb
    · rcases eq_or_lt_of_le ht with rfl | ht'
      · have : s = 1 := by linarith
        subst this; simpa using ha
      · have h1 : 0 < s * a 2 := mul_pos hs' ha
        have h2 : 0 < t * b 2 := mul_pos ht' hb
        linarith
  exact Subtype.preconnectedSpace hconv.isPreconnected

/-- Constant coordinate tangent vector field `∂ / ∂xⁱ` on `halfSpace4`. -/
def coordField4 (i : Fin 4) (z : halfSpace4) : TangentSpace 𝓘(ℝ, Coord4) z :=
  halfSpace4.constantField (coordVec i) z

theorem coordField4_def (i : Fin 4) :
    coordField4 i = halfSpace4.constantField (coordVec i) := by rfl

@[simp, grind =] theorem coordField4_apply (i : Fin 4) (z : halfSpace4) :
    coordField4 i z = halfSpace4.constantField (coordVec i) z := by rfl

theorem contMDiff_coordField4 (i : Fin 4) :
    ContMDiff 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4).tangent ∞ (T% (coordField4 i)) :=
  halfSpace4.contMDiff_constantField (coordVec i)

/-- Coordinate tangent basis `(∂/∂u, ∂/∂r, ∂/∂x, ∂/∂y)` at a point `z : halfSpace4`. -/
def coordBasis (z : halfSpace4) : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Coord4) z) :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map
    (tangentSpaceCastModel 𝓘(ℝ, Coord4) z).symm.toLinearEquiv

@[simp, grind =] theorem coordBasis_apply (z : halfSpace4) (i : Fin 4) :
    coordBasis z i = coordField4 i z := by
  simp [coordBasis, coordField4, constantField_apply, EuclideanSpace.basisFun_apply, coordVec]

@[simp, grind =] theorem coordBasis_repr_apply (z : halfSpace4)
    (v : TangentSpace 𝓘(ℝ, Coord4) z) (i : Fin 4) :
    (coordBasis z).repr v i = tangentSpaceCastModel 𝓘(ℝ, Coord4) z v i := by
  simp [coordBasis, EuclideanSpace.basisFun_repr]

/-- Coordinate dual 1-form `dxⁱ` at `z : halfSpace4`. -/
def coordOneForm4 (i : Fin 4) (z : halfSpace4) : TangentSpace 𝓘(ℝ, Coord4) z →ₗ[ℝ] ℝ :=
  (coordBasis z).coord i

theorem coordOneForm4_def (i : Fin 4) (z : halfSpace4) :
    coordOneForm4 i z = (coordBasis z).coord i := by rfl

@[simp, grind =] theorem coordOneForm4_apply (i : Fin 4) (z : halfSpace4)
    (v : TangentSpace 𝓘(ℝ, Coord4) z) :
    coordOneForm4 i z v = tangentSpaceCastModel 𝓘(ℝ, Coord4) z v i := by
  simp [coordOneForm4]

theorem coordOneForm4_ne_zero (i : Fin 4) (z : halfSpace4) : coordOneForm4 i z ≠ 0 := by
  intro h
  have h1 := congrFun (congrArg DFunLike.coe h) (coordField4 i z)
  simp [coordVec_apply] at h1

theorem coordOneForm4_basis (i j : Fin 4) (z : halfSpace4) :
    coordOneForm4 i z (coordField4 j z) = if j = i then 1 else 0 := by
  simp [coordVec_apply, eq_comm]

/-- Expand a tangent vector at `z : halfSpace4` in the coordinate basis `coordField4`. -/
theorem tangent_eq_sum_coordField4 (z : halfSpace4) (v : TangentSpace 𝓘(ℝ, Coord4) z) :
    v = ∑ i : Fin 4, coordOneForm4 i z v • coordField4 i z := by
  have h := (coordBasis z).sum_repr v
  rw [← h]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [coordOneForm4_def]

/-- Decomposition of any 1-form at `z : halfSpace4` in the coordinate coframe `coordOneForm4`. -/
theorem linFunc_eq_sum_coordOneForm4 (z : halfSpace4)
    (φ : TangentSpace 𝓘(ℝ, Coord4) z →ₗ[ℝ] ℝ) :
    φ = ∑ j : Fin 4, φ (coordField4 j z) • coordOneForm4 j z := by
  ext v
  conv_lhs => rw [tangent_eq_sum_coordField4 z v]
  simp only [map_sum, map_smul, smul_eq_mul, LinearMap.sum_apply, LinearMap.smul_apply]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Two bilinear forms on `T_z halfSpace4` agree iff they agree on `coordField4`. -/
theorem bilinForm_eq_of_coordField4 {z : halfSpace4}
    {A B : LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, Coord4) z)}
    (h : ∀ i j : Fin 4, A (coordField4 i z) (coordField4 j z) =
      B (coordField4 i z) (coordField4 j z)) : A = B := by
  apply (coordBasis z).ext; intro i
  apply (coordBasis z).ext; intro j
  simpa [coordBasis_apply] using h i j

/-- Two `(0, 4)`-tensors on `T_z halfSpace4` agree iff they agree on `coordField4`. -/
theorem tensor04_eq_of_coordField4 {z : halfSpace4}
    {A B : Tensor04 (TangentSpace 𝓘(ℝ, Coord4) z)}
    (h : ∀ i₁ i₂ i₃ i₄ : Fin 4,
      A (coordField4 i₁ z) (coordField4 i₂ z) (coordField4 i₃ z) (coordField4 i₄ z) =
      B (coordField4 i₁ z) (coordField4 i₂ z) (coordField4 i₃ z) (coordField4 i₄ z)) :
    A = B := by
  ext v₁ v₂ v₃ v₄
  rw [tangent_eq_sum_coordField4 z v₁, tangent_eq_sum_coordField4 z v₂,
    tangent_eq_sum_coordField4 z v₃, tangent_eq_sum_coordField4 z v₄]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i₁ _ ↦ congrArg _ (Finset.sum_congr rfl fun i₂ _ ↦ congrArg _
    (Finset.sum_congr rfl fun i₃ _ ↦ congrArg _ (Finset.sum_congr rfl fun i₄ _ ↦ ?_)))
  rw [h i₄ i₃ i₂ i₁]

/-- Two `(0, 6)`-tensors on `T_z halfSpace4` agree iff they agree on `coordField4`. -/
theorem tensor06_eq_of_coordField4 {z : halfSpace4}
    {A B : Tensor06 (TangentSpace 𝓘(ℝ, Coord4) z)}
    (h : ∀ i₁ i₂ i₃ i₄ i₅ i₆ : Fin 4,
      A (coordField4 i₁ z) (coordField4 i₂ z) (coordField4 i₃ z)
        (coordField4 i₄ z) (coordField4 i₅ z) (coordField4 i₆ z) =
      B (coordField4 i₁ z) (coordField4 i₂ z) (coordField4 i₃ z)
        (coordField4 i₄ z) (coordField4 i₅ z) (coordField4 i₆ z)) :
    A = B := by
  ext v₁ v₂ v₃ v₄ v₅ v₆
  rw [tangent_eq_sum_coordField4 z v₁, tangent_eq_sum_coordField4 z v₂,
    tangent_eq_sum_coordField4 z v₃, tangent_eq_sum_coordField4 z v₄,
    tangent_eq_sum_coordField4 z v₅, tangent_eq_sum_coordField4 z v₆]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i₁ _ ↦ congrArg _ (Finset.sum_congr rfl fun i₂ _ ↦ congrArg _
    (Finset.sum_congr rfl fun i₃ _ ↦ congrArg _ (Finset.sum_congr rfl fun i₄ _ ↦ congrArg _
      (Finset.sum_congr rfl fun i₅ _ ↦ congrArg _ (Finset.sum_congr rfl fun i₆ _ ↦ ?_)))))
  rw [h i₆ i₅ i₄ i₃ i₂ i₁]

/-- Linear combination of `4×4` coordinate 2-forms `∑ i j, M i j (dxⁱ ⊗ dxʲ)` as a continuous
bilinear form on `Coord4`. -/
def bilinFromCoords (M : Fin 4 → Fin 4 → ℝ) : Coord4 →L[ℝ] Coord4 →L[ℝ] ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4,
    M i j • ((EuclideanSpace.proj i).smulRight (EuclideanSpace.proj j : Coord4 →L[ℝ] ℝ))

@[simp, grind =] theorem bilinFromCoords_apply (M : Fin 4 → Fin 4 → ℝ) (u v : Coord4) :
    bilinFromCoords M u v = ∑ i : Fin 4, ∑ j : Fin 4, M i j * u i * v j := by
  simp [bilinFromCoords, mul_assoc]

/-- Linear combination of coordinate Christoffel arrays `∑ i j k, Γ k i j vᵢ wⱼ e_k`. -/
def christoffelFromCoords (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ) : Coord4 →L[ℝ] Coord4 →L[ℝ] Coord4 :=
  ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
    ((EuclideanSpace.proj i).smulRight
      ((EuclideanSpace.proj j : Coord4 →L[ℝ] ℝ).smulRight (Γ k i j • coordVec k)))

@[simp, grind =] theorem christoffelFromCoords_apply (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (u v : Coord4) (k : Fin 4) :
    christoffelFromCoords Γ u v k = ∑ i : Fin 4, ∑ j : Fin 4, Γ k i j * u i * v j := by
  simp only [christoffelFromCoords, sum_apply, ContinuousLinearMap.smulRight_apply,
    WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hterm : ∀ c : Fin 4,
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) i u •
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) j : Coord4 →L[ℝ] ℝ).smulRight
            (Γ c i j • coordVec c)) v).ofLp k =
        u i * v j * (Γ c i j * if k = c then (1 : ℝ) else 0) := fun c ↦ by
    change u i * (v j * (Γ c i j * coordVec c k)) = _
    rw [coordVec_apply]; ring
  simp_rw [hterm]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring

/-! ### 2. Partial Derivative Calculus on `Coord4` -/

/-- Directional partial derivative `∂_i φ(z) = fderiv ℝ φ z (coordVec i)`. -/
def partialDeriv (i : Fin 4) (φ : Coord4 → ℝ) (z : Coord4) : ℝ :=
  fderiv ℝ φ z (coordVec i)

theorem partialDeriv_def (i : Fin 4) (φ : Coord4 → ℝ) (z : Coord4) :
    partialDeriv i φ z = fderiv ℝ φ z (coordVec i) := by rfl

/-- Iterated coordinate partial derivative along index list `is : List (Fin 4)`. -/
def pd (is : List (Fin 4)) (φ : Coord4 → ℝ) (z : Coord4) : ℝ :=
  is.foldl (fun ψ i ↦ partialDeriv i ψ) φ z

theorem pd_def (is : List (Fin 4)) (φ : Coord4 → ℝ) (z : Coord4) :
    pd is φ z = is.foldl (fun ψ i ↦ partialDeriv i ψ) φ z := by rfl

@[simp, grind =] theorem pd_nil (φ : Coord4 → ℝ) (z : Coord4) : pd [] φ z = φ z := by
  simp [pd]

@[simp, grind =] theorem pd_cons (i : Fin 4) (is : List (Fin 4)) (φ : Coord4 → ℝ) (z : Coord4) :
    pd (i :: is) φ z = pd is (partialDeriv i φ) z := by
  simp [pd]

theorem partialDeriv_eq_pd (i : Fin 4) (φ : Coord4 → ℝ) (z : Coord4) :
    partialDeriv i φ z = pd [i] φ z := by
  simp [pd]

theorem pd_append (is js : List (Fin 4)) (φ : Coord4 → ℝ) (z : Coord4) :
    pd (is ++ js) φ z = pd js (pd is φ) z := by
  induction is generalizing φ with
  | nil =>
    have hnil : pd [] φ = φ := funext (pd_nil φ)
    rw [List.nil_append, hnil]
  | cons i is ih =>
    simp only [List.cons_append, pd_cons]
    exact ih (partialDeriv i φ)

theorem fderiv_eq_sum_partialDeriv {φ : Coord4 → ℝ} {z : Coord4}
    (hφ : DifferentiableAt ℝ φ z) (u : Coord4) :
    fderiv ℝ φ z u = ∑ i : Fin 4, u i * partialDeriv i φ z := by
  have _ := hφ
  conv_lhs => rw [coord4_eq_sum u]
  simp [map_sum, map_smul, smul_eq_mul, partialDeriv]

/-- Mixed partial derivatives commute for smooth functions on open subsets of `Coord4`. -/
theorem partialDeriv_comm {φ : Coord4 → ℝ} {U : Set Coord4} (hU : IsOpen U)
    (hφ : ContDiffOn ℝ ∞ φ U) (i j : Fin 4) {z : Coord4} (hz : z ∈ U) :
    partialDeriv i (partialDeriv j φ) z = partialDeriv j (partialDeriv i φ) z := by
  have hdiff : ContDiffAt ℝ 2 φ z := (hφ.contDiffAt (hU.mem_nhds hz)).of_le (by simp)
  have hdf : DifferentiableAt ℝ (fderiv ℝ φ) z :=
    (hdiff.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hdi : fderiv ℝ (partialDeriv i φ) z =
      (ContinuousLinearMap.apply ℝ ℝ (coordVec i)) ∘L fderiv ℝ (fderiv ℝ φ) z :=
    ((ContinuousLinearMap.apply ℝ ℝ (coordVec i)).hasFDerivAt.comp z hdf.hasFDerivAt).fderiv
  have hdj : fderiv ℝ (partialDeriv j φ) z =
      (ContinuousLinearMap.apply ℝ ℝ (coordVec j)) ∘L fderiv ℝ (fderiv ℝ φ) z :=
    ((ContinuousLinearMap.apply ℝ ℝ (coordVec j)).hasFDerivAt.comp z hdf.hasFDerivAt).fderiv
  have hsym := hdiff.isSymmSndFDerivAt (by norm_num)
  simp only [partialDeriv, hdi, hdj, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply]
  exact hsym.eq (coordVec i) (coordVec j)

private theorem partialDeriv_eq_zero_of_indep {φ : Coord4 → ℝ} {i : Fin 4}
    (hφ : ∀ z₁ z₂ : Coord4, (∀ j ≠ i, z₁ j = z₂ j) → φ z₁ = φ z₂) (z : Coord4) :
    partialDeriv i φ z = 0 := by
  have hconst : (φ ∘ fun t : ℝ ↦ z + t • coordVec i) = fun _ ↦ φ z := funext fun t ↦ by
    apply hφ
    intro j hj
    simp [coordVec_apply, hj]
  by_cases hdiff : DifferentiableAt ℝ φ z
  · have hline : HasDerivAt (fun t : ℝ ↦ z + t • coordVec i) (coordVec i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (coordVec i)).const_add z
    have hdiff0 : DifferentiableAt ℝ φ (z + (0 : ℝ) • coordVec i) := by simpa using hdiff
    have hcomp := hdiff0.hasFDerivAt.comp_hasDerivAt 0 hline
    simp only [zero_smul, add_zero] at hcomp
    have hd0 : HasDerivAt (φ ∘ fun t : ℝ ↦ z + t • coordVec i) 0 0 := by
      rw [hconst]; exact hasDerivAt_const 0 (φ z)
    exact hcomp.unique hd0
  · simp [partialDeriv, fderiv_zero_of_not_differentiableAt hdiff]

private theorem partialDeriv_preserves_indep {φ : Coord4 → ℝ} {i k : Fin 4}
    (hφ : ∀ z₁ z₂ : Coord4, (∀ j ≠ k, z₁ j = z₂ j) → φ z₁ = φ z₂) :
    ∀ z₁ z₂ : Coord4, (∀ j ≠ k, z₁ j = z₂ j) → partialDeriv i φ z₁ = partialDeriv i φ z₂ := by
  intro z₁ z₂ hagree
  let T : Coord4 → Coord4 := fun z ↦ z + (z₂ - z₁)
  have hTz1 : T z₁ = z₂ := by simp [T]
  have hφT : φ ∘ T = φ := funext fun z ↦ by
    apply hφ
    intro j hj
    simp [T, hagree j hj]
  have hTd : HasFDerivAt T (ContinuousLinearMap.id ℝ Coord4) z₁ := by
    have h := (hasFDerivAt_id (𝕜 := ℝ) z₁).add (hasFDerivAt_const (𝕜 := ℝ) (z₂ - z₁) z₁)
    change HasFDerivAt T (ContinuousLinearMap.id ℝ Coord4 + 0) z₁ at h
    simpa using h
  by_cases hd1 : DifferentiableAt ℝ φ z₁
  · have hd2 : DifferentiableAt ℝ φ z₂ := by
      have hsub : DifferentiableAt ℝ (fun z ↦ z - (z₂ - z₁)) z₂ :=
        differentiableAt_id.sub (differentiableAt_const _)
      have hd1' : DifferentiableAt ℝ φ (z₂ - (z₂ - z₁)) := by simpa using hd1
      have hcomp : DifferentiableAt ℝ (fun z ↦ φ (z - (z₂ - z₁))) z₂ := hd1'.comp z₂ hsub
      refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)
      symm
      apply hφ
      intro j hj
      simp [hagree j hj]
    have hd2' : DifferentiableAt ℝ φ (T z₁) := hTz1 ▸ hd2
    have hcomp := (hd2'.hasFDerivAt.comp z₁ hTd).fderiv
    have hcomp' : fderiv ℝ (φ ∘ T) z₁ = fderiv ℝ φ z₁ := by rw [hφT]
    have hfd : fderiv ℝ φ z₁ = fderiv ℝ φ z₂ := by
      calc fderiv ℝ φ z₁ = fderiv ℝ (φ ∘ T) z₁ := hcomp'.symm
        _ = fderiv ℝ φ (T z₁) ∘L ContinuousLinearMap.id ℝ Coord4 := hcomp
        _ = fderiv ℝ φ z₂ := by rw [hTz1, ContinuousLinearMap.comp_id]
    simp [partialDeriv, hfd]
  · have hnot2 : ¬DifferentiableAt ℝ φ z₂ := by
      intro hd2
      have hadd : DifferentiableAt ℝ T z₁ := differentiableAt_id.add (differentiableAt_const _)
      have hd2' : DifferentiableAt ℝ φ (T z₁) := hTz1 ▸ hd2
      have hcomp : DifferentiableAt ℝ (φ ∘ T) z₁ := hd2'.comp z₁ hadd
      exact hd1 (by rwa [hφT] at hcomp)
    simp [partialDeriv, fderiv_zero_of_not_differentiableAt hd1,
      fderiv_zero_of_not_differentiableAt hnot2]

/-- Smooth scalar base functions `w(u, x, y)` and `f(x, y)` on `halfSpace4`. -/
structure PrmBaseFun where
  /-- Scalar metric coefficient `w(u, x, y)` (independent of `r = z 1`). -/
  w : Coord4 → ℝ
  /-- Scalar metric coefficient `f(x, y)` (independent of `u = z 0` and `r = z 1`). -/
  f : Coord4 → ℝ
  /-- Smoothness of `w` on `halfSpace4`. -/
  hw_smooth : ContDiffOn ℝ ∞ w halfSpace4
  /-- Smoothness of `f` on `halfSpace4`. -/
  hf_smooth : ContDiffOn ℝ ∞ f halfSpace4
  /-- `w` is independent of `r = z 1`. -/
  hw_indep_r : ∀ z₁ z₂ : Coord4, z₁ 0 = z₂ 0 → z₁ 2 = z₂ 2 → z₁ 3 = z₂ 3 → w z₁ = w z₂
  /-- `f` is independent of `u = z 0` and `r = z 1`. -/
  hf_indep_ur : ∀ z₁ z₂ : Coord4, z₁ 2 = z₂ 2 → z₁ 3 = z₂ 3 → f z₁ = f z₂
  /-- `f` is nowhere vanishing on `halfSpace4`. -/
  hf_ne_zero : ∀ z ∈ halfSpace4, f z ≠ 0

section PrmBaseCalculus

variable (P : PrmBaseFun)

private theorem contDiffOn_pd_gen (is : List (Fin 4))
    {φ : Coord4 → ℝ} (hφ : ContDiffOn ℝ ∞ φ halfSpace4) :
    ContDiffOn ℝ ∞ (pd is φ) halfSpace4 := by
  induction is generalizing φ with
  | nil =>
    have hpd0 : pd [] φ = φ := funext (pd_nil φ)
    rw [hpd0]
    exact hφ
  | cons i is ih =>
    have hpd_eq : pd (i :: is) φ = pd is (partialDeriv i φ) := funext fun z ↦ pd_cons i is φ z
    rw [hpd_eq]
    apply ih
    have hsmooth_on : ContDiffOn ℝ ∞ (fun z ↦ fderiv ℝ φ z (coordVec i)) halfSpace4 := by
      have hfd := (hφ.fderivWithin halfSpace4.isOpen.uniqueDiffOn (m := ∞) (by simp)).clm_apply
        (contDiffOn_const (c := coordVec i))
      refine hfd.congr fun z hz ↦ ?_
      simp [fderivWithin_of_isOpen halfSpace4.isOpen hz]
    exact hsmooth_on

theorem PrmBaseFun.contDiffOn_pd_w (is : List (Fin 4)) :
    ContDiffOn ℝ ∞ (pd is P.w) halfSpace4 :=
  contDiffOn_pd_gen is P.hw_smooth

theorem PrmBaseFun.contDiffOn_pd_f (is : List (Fin 4)) :
    ContDiffOn ℝ ∞ (pd is P.f) halfSpace4 :=
  contDiffOn_pd_gen is P.hf_smooth

theorem PrmBaseFun.differentiableAt_pd_w (is : List (Fin 4)) {z : Coord4} (hz : z ∈ halfSpace4) :
    DifferentiableAt ℝ (pd is P.w) z :=
  ((P.contDiffOn_pd_w is).contDiffAt (halfSpace4.isOpen.mem_nhds hz)).differentiableAt (by simp)

theorem PrmBaseFun.differentiableAt_pd_f (is : List (Fin 4)) {z : Coord4} (hz : z ∈ halfSpace4) :
    DifferentiableAt ℝ (pd is P.f) z :=
  ((P.contDiffOn_pd_f is).contDiffAt (halfSpace4.isOpen.mem_nhds hz)).differentiableAt (by simp)

private theorem pd_preserves_indep {φ : Coord4 → ℝ} {k : Fin 4} (is : List (Fin 4))
    (hφ : ∀ z₁ z₂ : Coord4, (∀ j ≠ k, z₁ j = z₂ j) → φ z₁ = φ z₂) :
    ∀ z₁ z₂ : Coord4, (∀ j ≠ k, z₁ j = z₂ j) → pd is φ z₁ = pd is φ z₂ := by
  induction is generalizing φ with
  | nil => simpa using hφ
  | cons i is ih =>
    intro z₁ z₂ hagree
    simp only [pd_cons]
    exact ih (partialDeriv_preserves_indep hφ) z₁ z₂ hagree

theorem PrmBaseFun.pd_w_indep_r (is : List (Fin 4)) (z₁ z₂ : Coord4)
    (h0 : z₁ 0 = z₂ 0) (h2 : z₁ 2 = z₂ 2) (h3 : z₁ 3 = z₂ 3) :
    pd is P.w z₁ = pd is P.w z₂ := by
  refine pd_preserves_indep is (k := 1) ?_ z₁ z₂ ?_
  · intro a b hab
    exact P.hw_indep_r a b (hab 0 (by decide)) (hab 2 (by decide)) (hab 3 (by decide))
  · intro j hj; fin_cases j <;> simp_all

theorem PrmBaseFun.pd_f_indep_ur (is : List (Fin 4)) (z₁ z₂ : Coord4)
    (h2 : z₁ 2 = z₂ 2) (h3 : z₁ 3 = z₂ 3) :
    pd is P.f z₁ = pd is P.f z₂ := by
  have h0 : ∀ a b : Coord4, (∀ j ≠ (0 : Fin 4), a j = b j) → pd is P.f a = pd is P.f b :=
    pd_preserves_indep is fun a b hab ↦ P.hf_indep_ur a b (hab 2 (by decide)) (hab 3 (by decide))
  have h1 : ∀ a b : Coord4, (∀ j ≠ (1 : Fin 4), a j = b j) → pd is P.f a = pd is P.f b :=
    pd_preserves_indep is fun a b hab ↦ P.hf_indep_ur a b (hab 2 (by decide)) (hab 3 (by decide))
  let zmid : Coord4 := !₂[z₁ 0, z₂ 1, z₂ 2, z₂ 3]
  calc pd is P.f z₁ = pd is P.f zmid := by
        refine h1 z₁ zmid fun j hj ↦ ?_
        fin_cases j <;> simp [zmid, h2, h3] at hj ⊢
    _ = pd is P.f z₂ := by
        refine h0 zmid z₂ fun j hj ↦ ?_
        fin_cases j <;> simp [zmid] at hj ⊢

@[simp] theorem PrmBaseFun.pd_w_r (is : List (Fin 4)) (z : Coord4) :
    partialDeriv 1 (pd is P.w) z = 0 := by
  refine partialDeriv_eq_zero_of_indep (i := 1) ?_ z
  intro a b hab
  exact P.pd_w_indep_r is a b (hab 0 (by decide)) (hab 2 (by decide)) (hab 3 (by decide))

@[simp] theorem PrmBaseFun.pd_f_u (is : List (Fin 4)) (z : Coord4) :
    partialDeriv 0 (pd is P.f) z = 0 := by
  refine partialDeriv_eq_zero_of_indep (i := 0) ?_ z
  intro a b hab
  exact P.pd_f_indep_ur is a b (hab 2 (by decide)) (hab 3 (by decide))

@[simp] theorem PrmBaseFun.pd_f_r (is : List (Fin 4)) (z : Coord4) :
    partialDeriv 1 (pd is P.f) z = 0 := by
  refine partialDeriv_eq_zero_of_indep (i := 1) ?_ z
  intro a b hab
  exact P.pd_f_indep_ur is a b (hab 2 (by decide)) (hab 3 (by decide))

theorem PrmBaseFun.pd_w_comm (i j : Fin 4) (is : List (Fin 4)) {z : Coord4}
    (hz : z ∈ halfSpace4) :
    partialDeriv i (partialDeriv j (pd is P.w)) z =
      partialDeriv j (partialDeriv i (pd is P.w)) z :=
  partialDeriv_comm halfSpace4.isOpen (P.contDiffOn_pd_w is) i j hz

theorem PrmBaseFun.pd_f_comm (i j : Fin 4) (is : List (Fin 4)) {z : Coord4}
    (hz : z ∈ halfSpace4) :
    partialDeriv i (partialDeriv j (pd is P.f)) z =
      partialDeriv j (partialDeriv i (pd is P.f)) z :=
  partialDeriv_comm halfSpace4.isOpen (P.contDiffOn_pd_f is) i j hz

theorem PrmBaseFun.fderiv_pd_w (is : List (Fin 4)) {z : Coord4} (hz : z ∈ halfSpace4)
    (v : Coord4) :
    fderiv ℝ (pd is P.w) z v =
      v 0 * partialDeriv 0 (pd is P.w) z +
        v 2 * partialDeriv 2 (pd is P.w) z + v 3 * partialDeriv 3 (pd is P.w) z := by
  rw [fderiv_eq_sum_partialDeriv (P.differentiableAt_pd_w is hz), Fin.sum_univ_four]
  simp [P.pd_w_r is z]

theorem PrmBaseFun.fderiv_pd_f (is : List (Fin 4)) {z : Coord4} (hz : z ∈ halfSpace4)
    (v : Coord4) :
    fderiv ℝ (pd is P.f) z v =
      v 2 * partialDeriv 2 (pd is P.f) z + v 3 * partialDeriv 3 (pd is P.f) z := by
  rw [fderiv_eq_sum_partialDeriv (P.differentiableAt_pd_f is hz), Fin.sum_univ_four]
  simp [P.pd_f_u is z, P.pd_f_r is z]

end PrmBaseCalculus

/-! ### 3. Pure Radiation Type Metric, Signature, Inverse, and Christoffel Symbols -/

section GprmMetric

variable (P : PrmBaseFun) (a b : ℝ)

/-- Coordinate entry `(i, j)` of the pure radiation type metric `\eqref{gprm}` at `z : Coord4`. -/
def gprmEntry (z : Coord4) (i j : Fin 4) : ℝ :=
  match i, j with
  | 0, 0 => z 2 * P.w z + a * z 1 ^ 2 / z 2 ^ 2
  | 0, 1 => 1
  | 1, 0 => 1
  | 0, 2 => b * z 1 / z 2
  | 2, 0 => b * z 1 / z 2
  | 2, 2 => P.f z
  | 3, 3 => P.f z
  | _, _ => 0

theorem gprmEntry_def (z : Coord4) (i j : Fin 4) :
    gprmEntry P a b z i j =
      match i, j with
      | 0, 0 => z 2 * P.w z + a * z 1 ^ 2 / z 2 ^ 2
      | 0, 1 => 1
      | 1, 0 => 1
      | 0, 2 => b * z 1 / z 2
      | 2, 0 => b * z 1 / z 2
      | 2, 2 => P.f z
      | 3, 3 => P.f z
      | _, _ => 0 := by rfl

/-- Ambient `4×4` symmetric bilinear form of the pure radiation type metric `\eqref{gprm}` at
`z ∈ Coord4`. -/
def gprmBilin (z : Coord4) : Coord4 →L[ℝ] Coord4 →L[ℝ] ℝ :=
  bilinFromCoords (gprmEntry P a b z)

@[simp, grind =] theorem gprmBilin_apply (z u v : Coord4) :
    gprmBilin P a b z u v =
      (z 2 * P.w z + a * z 1 ^ 2 / z 2 ^ 2) * u 0 * v 0 +
      (u 0 * v 1 + u 1 * v 0) +
      (b * z 1 / z 2) * (u 0 * v 2 + u 2 * v 0) +
      P.f z * (u 2 * v 2 + u 3 * v 3) := by
  simp only [gprmBilin, bilinFromCoords_apply, Fin.sum_univ_four, gprmEntry]
  ring

theorem gprmBilin_coordVec_eq (z : Coord4) (i j : Fin 4) :
    gprmBilin P a b z (coordVec i) (coordVec j) =
      match i, j with
      | 0, 0 => z 2 * P.w z + a * z 1 ^ 2 / z 2 ^ 2
      | 0, 1 | 1, 0 => 1
      | 0, 2 | 2, 0 => b * z 1 / z 2
      | 2, 2 | 3, 3 => P.f z
      | _, _ => 0 := by
  fin_cases i <;> fin_cases j <;> simp [gprmBilin_apply, coordVec_apply]

theorem gprmBilin_contDiffOn : ContDiffOn ℝ ∞ (gprmBilin P a b) halfSpace4 := by
  have hx : ContDiffOn ℝ ∞ (fun z : Coord4 ↦ z 2) halfSpace4 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 2).contDiff.contDiffOn
  have hr : ContDiffOn ℝ ∞ (fun z : Coord4 ↦ z 1) halfSpace4 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 1).contDiff.contDiffOn
  have hx0 : ∀ z ∈ (halfSpace4 : Set Coord4), z 2 ≠ 0 := fun _ hz ↦ ne_of_gt hz
  have hx2 : ∀ z ∈ (halfSpace4 : Set Coord4), z 2 ^ 2 ≠ 0 := fun z hz ↦ pow_ne_zero 2 (hx0 z hz)
  have hg00 : ContDiffOn ℝ ∞ (fun z : Coord4 ↦ z 2 * P.w z + a * z 1 ^ 2 / z 2 ^ 2) halfSpace4 :=
    (hx.mul P.hw_smooth).add ((contDiffOn_const.mul (hr.pow 2)).div (hx.pow 2) hx2)
  have hg02 : ContDiffOn ℝ ∞ (fun z : Coord4 ↦ b * z 1 / z 2) halfSpace4 :=
    (contDiffOn_const.mul hr).div hx hx0
  let E₀ : Fin 4 → Fin 4 → Coord4 →L[ℝ] Coord4 →L[ℝ] ℝ := fun i j ↦
    (EuclideanSpace.proj i).smulRight (EuclideanSpace.proj j : Coord4 →L[ℝ] ℝ)
  have hfn : gprmBilin P a b = fun z ↦
      (z 2 * P.w z + a * z 1 ^ 2 / z 2 ^ 2) • E₀ 0 0 +
      (E₀ 0 1 + E₀ 1 0) +
      (b * z 1 / z 2) • (E₀ 0 2 + E₀ 2 0) +
      P.f z • (E₀ 2 2 + E₀ 3 3) := by
    funext z; ext u v; simp [E₀]; ring
  rw [hfn]
  exact (((hg00.smul contDiffOn_const).add contDiffOn_const).add
    (hg02.smul contDiffOn_const)).add (P.hf_smooth.smul contDiffOn_const)

theorem gprmBilin_isSymm (z : Coord4) (_hz : z ∈ halfSpace4) :
    (gprmBilin P a b z).toBilinForm.IsSymm :=
  ⟨fun u v ↦ by simp only [ContinuousLinearMap.toBilinForm_apply, gprmBilin_apply]; ring⟩

theorem gprmBilin_nondegenerate (z : Coord4) (hz : z ∈ halfSpace4) :
    (gprmBilin P a b z).toBilinForm.Nondegenerate := by
  have hf0 : P.f z ≠ 0 := P.hf_ne_zero z hz
  have hsep : ∀ u : Coord4, (∀ v : Coord4, gprmBilin P a b z u v = 0) → u = 0 := fun u hu ↦ by
    have h1 := hu (coordVec 1)
    have h3 := hu (coordVec 3)
    have h2 := hu (coordVec 2)
    have h0 := hu (coordVec 0)
    simp only [gprmBilin_apply, coordVec_apply] at h1 h3 h2 h0
    have hu0 : u 0 = 0 := by simpa using h1
    have hu3 : u 3 = 0 := by
      have : P.f z * u 3 = 0 := by simpa using h3
      exact (mul_eq_zero.mp this).resolve_left hf0
    have hu2 : u 2 = 0 := by
      have : P.f z * u 2 = 0 := by simpa [hu0] using h2
      exact (mul_eq_zero.mp this).resolve_left hf0
    have hu1 : u 1 = 0 := by simpa [hu0, hu2] using h0
    ext i; fin_cases i <;> assumption
  refine ⟨fun u hu ↦ hsep u hu, fun v hv ↦ hsep v fun u ↦ ?_⟩
  have hs := (gprmBilin_isSymm P a b z hz).eq u v
  simpa only [ContinuousLinearMap.toBilinForm_apply] using hs.symm.trans (hv u)

/-- Smooth symmetric nondegenerate pure radiation type metric `\eqref{gprm}` on `halfSpace4`. -/
def gprmMetric : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Coord4)) (M := halfSpace4) :=
  halfSpace4.nondegenerateMetric (gprmBilin P a b)
    (gprmBilin_contDiffOn P a b) (gprmBilin_isSymm P a b) (gprmBilin_nondegenerate P a b)

theorem gprmMetric_apply (z : halfSpace4) (u v : TangentSpace 𝓘(ℝ, Coord4) z) :
    gprmMetric P a b z u v =
      gprmBilin P a b z.1 (tangentSpaceCastModel 𝓘(ℝ, Coord4) z u)
        (tangentSpaceCastModel 𝓘(ℝ, Coord4) z v) :=
  halfSpace4.nondegenerateMetric_apply (gprmBilin P a b)
    (gprmBilin_contDiffOn P a b) (gprmBilin_isSymm P a b) (gprmBilin_nondegenerate P a b) z u v

@[simp, grind =] theorem gprmMetric_constantField (z : halfSpace4) (u v : Coord4) :
    gprmMetric P a b z (halfSpace4.constantField u z) (halfSpace4.constantField v z) =
      gprmBilin P a b z.1 u v := by
  simp [gprmMetric]

@[grind =] theorem gprmMetric_coordField4 (z : halfSpace4) (i j : Fin 4) :
    gprmMetric P a b z (coordField4 i z) (coordField4 j z) =
      gprmBilin P a b z.1 (coordVec i) (coordVec j) := by
  simp [coordField4_apply]

/-- Smoothness (`C^∞`) of the Levi-Civita connection of `gprmMetric`. -/
instance instContMDiffCovariantDerivativeGprmMetric :
    ContMDiffCovariantDerivative (gprmMetric P a b).leviCivitaConnection ∞ :=
  (gprmMetric P a b).isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl

private theorem gprmBilin_equiv_weighted (z : halfSpace4) (σ₂ s : ℝ)
    (hs0 : s ≠ 0) (hs2 : s ^ 2 = σ₂ * P.f z.1) (hσ₂ : σ₂ ^ 2 = 1) :
    QuadraticMap.Equivalent
      (gprmBilin P a b z.1).toBilinForm.toQuadraticMap
      (QuadraticMap.weightedSumSquares ℝ ![1, -1, σ₂, σ₂]) := by
  have hfz : P.f z.1 ≠ 0 := P.hf_ne_zero z.1 z.2
  let k := z.1 2 * P.w z.1 + a * z.1 1 ^ 2 / z.1 2 ^ 2
  let m := b * z.1 1 / z.1 2
  let c₀ := (k - m ^ 2 / P.f z.1) / 2
  let φ : Coord4 → (Fin 4 → ℝ) := fun u ↦
    ![(1 / 2 + c₀) * u 0 + u 1, (1 / 2 - c₀) * u 0 - u 1,
      s * (u 2 + (m / P.f z.1) * u 0), s * u 3]
  let ψ : (Fin 4 → ℝ) → Coord4 := fun v ↦
    !₂[v 0 + v 1, (v 0 - v 1) / 2 - c₀ * (v 0 + v 1),
      v 2 / s - (m / P.f z.1) * (v 0 + v 1), v 3 / s]
  refine ⟨{ toLinearEquiv :=
              { toFun := φ
                invFun := ψ
                map_add' := fun u₁ u₂ ↦ by ext i; fin_cases i <;> simp [φ] <;> ring
                map_smul' := fun r u ↦ by ext i; fin_cases i <;> simp [φ] <;> ring
                left_inv := fun u ↦ by
                  ext i; fin_cases i <;> simp [φ, ψ, hs0] <;> ring
                right_inv := fun v ↦ by
                  ext i; fin_cases i <;> simp [φ, ψ] <;> field_simp [hs0] <;> ring }
            map_app' := fun u ↦ ?_ }⟩
  simp only [LinearMap.BilinMap.toQuadraticMap_apply, ContinuousLinearMap.toBilinForm_apply,
    gprmBilin_apply, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, φ, smul_eq_mul]
  have hfx : σ₂ * s ^ 2 = P.f z.1 := by
    calc σ₂ * s ^ 2 = σ₂ * (σ₂ * P.f z.1) := by rw [hs2]
      _ = σ₂ ^ 2 * P.f z.1 := by ring
      _ = P.f z.1 := by rw [hσ₂, one_mul]
  have hmul2 : σ₂ * (s * (u 2 + m / P.f z.1 * u 0) * (s * (u 2 + m / P.f z.1 * u 0))) =
      P.f z.1 * (u 2 + m / P.f z.1 * u 0) ^ 2 := by
    calc σ₂ * (s * (u 2 + m / P.f z.1 * u 0) * (s * (u 2 + m / P.f z.1 * u 0)))
        = (σ₂ * s ^ 2) * (u 2 + m / P.f z.1 * u 0) ^ 2 := by ring
      _ = P.f z.1 * (u 2 + m / P.f z.1 * u 0) ^ 2 := by rw [hfx]
  have hmul3 : σ₂ * (s * u 3 * (s * u 3)) = P.f z.1 * u 3 ^ 2 := by
    calc σ₂ * (s * u 3 * (s * u 3)) = (σ₂ * s ^ 2) * u 3 ^ 2 := by ring
      _ = P.f z.1 * u 3 ^ 2 := by rw [hfx]
  rw [hmul2, hmul3]
  dsimp [c₀, k, m]
  field_simp [hfz]
  ring

/-- Whenever `f < 0` at `z : halfSpace4`, `gprmMetric` has Lorentzian signature `(1, 3)`
(`(+, -, -, -)`). -/
theorem signature_gprmMetric_of_neg {z : halfSpace4} (hf : P.f z.1 < 0) :
    (gprmMetric P a b).signature z = (1, 3) := by
  rw [gprmMetric, signature_nondegenerateMetric]
  have hfneg : 0 < -P.f z.1 := neg_pos.mpr hf
  have hequiv := gprmBilin_equiv_weighted P a b z (-1) (Real.sqrt (-P.f z.1))
    (Real.sqrt_ne_zero'.mpr hfneg)
    (by rw [Real.sq_sqrt (le_of_lt hfneg)]; ring) (by norm_num)
  rw [hequiv.sigPos_eq, hequiv.sigNeg_eq,
    QuadraticForm.sigPos_weightedSumSquares, QuadraticForm.sigNeg_weightedSumSquares]
  have hpos : {i : Fin 4 | 0 < (![1, (-1 : ℝ), -1, -1] : Fin 4 → ℝ) i} = {(0 : Fin 4)} := by
    ext i; fin_cases i <;> simp
  have hneg : {i : Fin 4 | (![1, (-1 : ℝ), -1, -1] : Fin 4 → ℝ) i < 0} =
      {(1 : Fin 4), 2, 3} := by
    ext i; fin_cases i <;> simp
  have hcard_neg : ({(1 : Fin 4), 2, 3} : Set (Fin 4)).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by decide), Set.ncard_insert_of_notMem (by decide),
      Set.ncard_singleton]
  rw [hpos, hneg, Set.ncard_singleton, hcard_neg]

/-- Whenever `0 < f` at `z : halfSpace4`, `gprmMetric` has Lorentzian signature `(3, 1)`
(`(+, -, +, +)`). -/
theorem signature_gprmMetric_of_pos {z : halfSpace4} (hf : 0 < P.f z.1) :
    (gprmMetric P a b).signature z = (3, 1) := by
  rw [gprmMetric, signature_nondegenerateMetric]
  have hequiv := gprmBilin_equiv_weighted P a b z 1 (Real.sqrt (P.f z.1))
    (Real.sqrt_ne_zero'.mpr hf)
    (by rw [Real.sq_sqrt (le_of_lt hf)]; ring) (by norm_num)
  rw [hequiv.sigPos_eq, hequiv.sigNeg_eq,
    QuadraticForm.sigPos_weightedSumSquares, QuadraticForm.sigNeg_weightedSumSquares]
  have hpos : {i : Fin 4 | 0 < (![1, (-1 : ℝ), 1, 1] : Fin 4 → ℝ) i} =
      {(0 : Fin 4), 2, 3} := by
    ext i; fin_cases i <;> simp
  have hneg : {i : Fin 4 | (![1, (-1 : ℝ), 1, 1] : Fin 4 → ℝ) i < 0} = {(1 : Fin 4)} := by
    ext i; fin_cases i <;> simp
  have hcard_pos : ({(0 : Fin 4), 2, 3} : Set (Fin 4)).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by decide), Set.ncard_insert_of_notMem (by decide),
      Set.ncard_singleton]
  rw [hpos, hneg, hcard_pos, Set.ncard_singleton]

/-- The negated metric `-gprmMetric` is a `(3, 1)`-Lorentzian metric (`IsLorentzianMetric 3`)
whenever `f < 0` on `halfSpace4`. -/
theorem isLorentzianMetric_neg_gprmMetric_of_neg (hf : ∀ z : halfSpace4, P.f z.1 < 0) :
    IsLorentzianMetric 3 (negNondegenerateMetric (gprmMetric P a b)) := by
  rw [isLorentzianMetric_iff]
  intro z
  rw [signature_negNondegenerateMetric, signature_gprmMetric_of_neg P a b (hf z)]

/-- `gprmMetric` is a `(3, 1)`-Lorentzian metric (`IsLorentzianMetric 3`) whenever `0 < f` on
`halfSpace4`. -/
theorem isLorentzianMetric_gprmMetric_of_pos (hf : ∀ z : halfSpace4, 0 < P.f z.1) :
    IsLorentzianMetric 3 (gprmMetric P a b) := by
  rw [isLorentzianMetric_iff]
  intro z
  exact signature_gprmMetric_of_pos P a b (hf z)

/-- Explicit inverse metric matrix `g^{ij}` of `gprmBilin` at `z : Coord4`. -/
def gprmInv (z : Coord4) (i j : Fin 4) : ℝ :=
  let g00 := z 2 * P.w z + a * z 1 ^ 2 / z 2 ^ 2
  let g02 := b * z 1 / z 2
  let fx := P.f z
  match i, j with
  | 0, 1 => 1
  | 1, 0 => 1
  | 1, 1 => -g00 + g02 ^ 2 / fx
  | 1, 2 => -g02 / fx
  | 2, 1 => -g02 / fx
  | 2, 2 => 1 / fx
  | 3, 3 => 1 / fx
  | _, _ => 0

theorem gprmInv_mul_gprmBilin {z : Coord4} (hz : z ∈ halfSpace4) (i j : Fin 4) :
    ∑ k : Fin 4, gprmInv P a b z i k * gprmBilin P a b z (coordVec k) (coordVec j) =
      if i = j then 1 else 0 := by
  have hf0 : P.f z ≠ 0 := P.hf_ne_zero z hz
  fin_cases i <;> fin_cases j <;>
    simp [gprmInv, Fin.sum_univ_four, coordVec_apply] <;>
    field_simp [hf0] <;> ring

/-- Sharp of the coordinate 1-form `dxⁱ` with respect to `gprmMetric`. -/
theorem metricSharp_coordOneForm4 (z : halfSpace4) (i : Fin 4) :
    ((gprmMetric P a b z).toBilinForm.metricSharp ((gprmMetric P a b).nondegenerate z)
      (coordOneForm4 i z)) =
      ∑ k : Fin 4, gprmInv P a b z.1 i k • coordField4 k z := by
  symm
  rw [LinearMap.BilinForm.eq_metricSharp_iff ((gprmMetric P a b).nondegenerate z)]
  intro w
  rw [coordOneForm4_apply]
  have hw : w = ∑ j : Fin 4,
      (tangentSpaceCastModel 𝓘(ℝ, Coord4) z w j) • coordField4 j z := by
    apply (tangentSpaceCastModel 𝓘(ℝ, Coord4) z).injective
    simp only [map_sum, map_smul, coordField4_apply, tangentSpaceCastModel_constantField]
    exact coord4_eq_sum _
  conv_lhs => arg 2; rw [hw]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    ContinuousLinearMap.toBilinForm_apply, gprmMetric_coordField4]
  calc ∑ j : Fin 4, tangentSpaceCastModel 𝓘(ℝ, Coord4) z w j *
        ∑ k : Fin 4, gprmInv P a b z.1 i k * gprmBilin P a b z.1 (coordVec k) (coordVec j)
      = ∑ j : Fin 4, tangentSpaceCastModel 𝓘(ℝ, Coord4) z w j * (if i = j then 1 else 0) := by
          refine Finset.sum_congr rfl fun j _ ↦ by rw [gprmInv_mul_gprmBilin P a b z.2 i j]
    _ = tangentSpaceCastModel 𝓘(ℝ, Coord4) z w i := by simp

theorem gprm_du_isNullOneForm (z : halfSpace4) :
    IsNullOneForm (gprmMetric P a b) z (coordOneForm4 0 z) := by
  rw [isNullOneForm_iff]
  refine ⟨?_, coordOneForm4_ne_zero 0 z⟩
  rw [metricSharp_coordOneForm4]
  have hsum : ∑ k : Fin 4, gprmInv P a b z.1 0 k • coordField4 k z = coordField4 1 z := by
    simp [Fin.sum_univ_four, gprmInv]
  rw [hsum, gprmMetric_coordField4]
  simp [coordVec_apply]

/-- Explicit Christoffel symbol array `Γ^k_{ij}` for `gprmMetric` computed directly via the Koszul
formula `Γ^k_{ij} = (1 / 2) ∑_l g^{kl} (∂_i g_{jl} + ∂_j g_{il} - ∂_l g_{ij})`. -/
def gprmChristoffelCoeff (z : Coord4) (k i j : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * ∑ l : Fin 4, gprmInv P a b z k l * (
    partialDeriv i (fun y ↦ gprmBilin P a b y (coordVec j) (coordVec l)) z +
    partialDeriv j (fun y ↦ gprmBilin P a b y (coordVec i) (coordVec l)) z -
    partialDeriv l (fun y ↦ gprmBilin P a b y (coordVec i) (coordVec j)) z)

/-- Smooth Christoffel map `z ↦ Γ(z)` on `Coord4` associated to `gprmMetric`. -/
def gprmChristoffel (z : Coord4) : Coord4 →L[ℝ] Coord4 →L[ℝ] Coord4 :=
  christoffelFromCoords (gprmChristoffelCoeff P a b z)

theorem gprmChristoffelCoeff_symm (z : Coord4) (k i j : Fin 4) :
    gprmChristoffelCoeff P a b z k i j = gprmChristoffelCoeff P a b z k j i := by
  simp only [gprmChristoffelCoeff]
  have hsym : (fun y ↦ gprmBilin P a b y (coordVec i) (coordVec j)) =
      (fun y ↦ gprmBilin P a b y (coordVec j) (coordVec i)) :=
    funext fun y ↦ by simp only [gprmBilin_apply]; ring
  rw [hsym]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ by ring

@[simp, grind =] theorem gprmChristoffel_coordVec (z : Coord4) (i j : Fin 4) :
    gprmChristoffel P a b z (coordVec i) (coordVec j) =
      ∑ k : Fin 4, gprmChristoffelCoeff P a b z k i j • coordVec k := by
  ext m
  simp only [gprmChristoffel, christoffelFromCoords_apply, coordVec_apply, WithLp.ofLp_sum,
    Finset.sum_apply, WithLp.ofLp_smul, mul_ite, mul_one, mul_zero]
  simp [eq_comm]

private theorem gprmBilin_entry_contDiffOn (u v : Coord4) :
    ContDiffOn ℝ ∞ (fun y ↦ gprmBilin P a b y u v) halfSpace4 :=
  ((gprmBilin_contDiffOn P a b).clm_apply contDiffOn_const).clm_apply contDiffOn_const

private theorem gprmBilin_entry_differentiableAt {z : Coord4} (hz : z ∈ halfSpace4)
    (u v : Coord4) : DifferentiableAt ℝ (fun y ↦ gprmBilin P a b y u v) z :=
  ((gprmBilin_entry_contDiffOn P a b u v).contDiffAt (halfSpace4.isOpen.mem_nhds hz))
    |>.differentiableAt (by simp)

private theorem bilin_apply_coord4 (B : Coord4 →L[ℝ] Coord4 →L[ℝ] ℝ) (u v : Coord4) :
    B u v = ∑ i : Fin 4, ∑ j : Fin 4, u i * v j * B (coordVec i) (coordVec j) := by
  conv_lhs => rw [coord4_eq_sum u]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_lhs => rw [coord4_eq_sum v]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private theorem trilin_apply_coord4 (Γ : Coord4 →L[ℝ] Coord4 →L[ℝ] Coord4)
    (B : Coord4 →L[ℝ] Coord4 →L[ℝ] ℝ) (u v w : Coord4) :
    B (Γ u v) w = ∑ i : Fin 4, ∑ j : Fin 4, ∑ m : Fin 4,
      u i * v j * w m * B (Γ (coordVec i) (coordVec j)) (coordVec m) := by
  conv_lhs => rw [coord4_eq_sum u]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_lhs => rw [coord4_eq_sum v]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  conv_lhs => rw [coord4_eq_sum w]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ by ring

/-- `gprmChristoffel` satisfies the coordinate Koszul–Christoffel condition `IsChristoffelOn` for
`gprmBilin` on `halfSpace4`. -/
theorem isChristoffelOn_gprmMetric :
    halfSpace4.IsChristoffelOn (gprmBilin P a b) (gprmChristoffel P a b) := by
  rw [isChristoffelOn_iff]
  refine ⟨fun z _ u v ↦ ?_, fun z hz u v w ↦ ?_⟩
  · ext k
    simp only [gprmChristoffel, christoffelFromCoords_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [gprmChristoffelCoeff_symm]
    ring
  · have hbasis : ∀ i j m : Fin 4,
        2 * gprmBilin P a b z (gprmChristoffel P a b z (coordVec i) (coordVec j)) (coordVec m) =
          partialDeriv i (fun y ↦ gprmBilin P a b y (coordVec j) (coordVec m)) z +
          partialDeriv j (fun y ↦ gprmBilin P a b y (coordVec i) (coordVec m)) z -
          partialDeriv m (fun y ↦ gprmBilin P a b y (coordVec i) (coordVec j)) z := by
      intro i j m
      rw [gprmChristoffel_coordVec]
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, gprmChristoffelCoeff]
      have hcomm : ∑ k : Fin 4,
          ((1 / 2 : ℝ) * ∑ l : Fin 4, gprmInv P a b z k l *
            (partialDeriv i (fun y ↦ gprmBilin P a b y (coordVec j) (coordVec l)) z +
             partialDeriv j (fun y ↦ gprmBilin P a b y (coordVec i) (coordVec l)) z -
             partialDeriv l (fun y ↦ gprmBilin P a b y (coordVec i) (coordVec j)) z)) *
          gprmBilin P a b z (coordVec k) (coordVec m) =
        (1 / 2 : ℝ) * ∑ l : Fin 4,
          (partialDeriv i (fun y ↦ gprmBilin P a b y (coordVec j) (coordVec l)) z +
           partialDeriv j (fun y ↦ gprmBilin P a b y (coordVec i) (coordVec l)) z -
           partialDeriv l (fun y ↦ gprmBilin P a b y (coordVec i) (coordVec j)) z) *
          ∑ k : Fin 4, gprmInv P a b z l k * gprmBilin P a b z (coordVec k) (coordVec m) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        have hsymInv : gprmInv P a b z k l = gprmInv P a b z l k := by
          fin_cases k <;> fin_cases l <;> rfl
        rw [hsymInv]; ring
      rw [mul_comm, hcomm]
      have hid : ∀ l : Fin 4,
          ∑ k : Fin 4, gprmInv P a b z l k * gprmBilin P a b z (coordVec k) (coordVec m) =
            if l = m then 1 else 0 := fun l ↦ gprmInv_mul_gprmBilin P a b hz l m
      simp_rw [hid]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    have hfd : ∀ x₁ x₂ : Coord4,
        (fun y ↦ gprmBilin P a b y x₁ x₂) =
          ∑ i : Fin 4, ∑ j : Fin 4,
            (x₁ i * x₂ j) • fun y ↦ gprmBilin P a b y (coordVec i) (coordVec j) := by
      intro x₁ x₂; funext y
      rw [bilin_apply_coord4 (gprmBilin P a b y) x₁ x₂]
      simp [Finset.sum_apply]
    have hfd_eval : ∀ x₁ x₂ x₃ : Coord4,
        fderiv ℝ (fun y ↦ gprmBilin P a b y x₁ x₂) z x₃ =
          ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
            x₁ i * x₂ j * x₃ k *
              partialDeriv k (fun y ↦ gprmBilin P a b y (coordVec i) (coordVec j)) z := by
      intro x₁ x₂ x₃
      rw [hfd x₁ x₂]
      have hsum_fd : fderiv ℝ
          (∑ i : Fin 4, ∑ j : Fin 4,
            (x₁ i * x₂ j) • fun y ↦ gprmBilin P a b y (coordVec i) (coordVec j)) z =
          ∑ i : Fin 4, ∑ j : Fin 4,
            (x₁ i * x₂ j) • fderiv ℝ (fun y ↦ gprmBilin P a b y (coordVec i) (coordVec j)) z :=
        (HasFDerivAt.sum fun i _ ↦ HasFDerivAt.sum fun j _ ↦
          (gprmBilin_entry_differentiableAt P a b hz (coordVec i) (coordVec j))
            |>.hasFDerivAt.const_smul _).fderiv
      rw [hsum_fd]
      simp only [sum_apply, smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [fderiv_eq_sum_partialDeriv
        (gprmBilin_entry_differentiableAt P a b hz (coordVec i) (coordVec j)) x₃, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hlhs : 2 * gprmBilin P a b z (gprmChristoffel P a b z u v) w =
        ∑ i : Fin 4, ∑ j : Fin 4, ∑ m : Fin 4, u i * v j * w m *
          (2 * gprmBilin P a b z (gprmChristoffel P a b z (coordVec i) (coordVec j))
            (coordVec m)) := by
      rw [trilin_apply_coord4 (gprmChristoffel P a b z) (gprmBilin P a b z) u v w,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hlhs, hfd_eval v w u, hfd_eval u w v, hfd_eval u v w]
    simp_rw [hbasis]
    have hsplit : ∀ f₁ f₂ f₃ : Fin 4 → Fin 4 → Fin 4 → ℝ,
        (∑ i : Fin 4, ∑ j : Fin 4, ∑ m : Fin 4,
          u i * v j * w m * (f₁ i j m + f₂ i j m - f₃ i j m)) =
        (∑ j : Fin 4, ∑ m : Fin 4, ∑ i : Fin 4, v j * w m * u i * f₁ i j m) +
        (∑ i : Fin 4, ∑ m : Fin 4, ∑ j : Fin 4, u i * w m * v j * f₂ i j m) -
        (∑ i : Fin 4, ∑ j : Fin 4, ∑ m : Fin 4, u i * v j * w m * f₃ i j m) := by
      intro f₁ f₂ f₃
      simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      congr 1; congr 1
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    exact hsplit _ _ _

/-- Smoothness (`C^∞`) of the Christoffel operator `gprmChristoffel` on `halfSpace4`. -/
theorem gprmChristoffel_contDiffOn : ContDiffOn ℝ ∞ (gprmChristoffel P a b) halfSpace4 := by
  have hx : ContDiffOn ℝ ∞ (fun z : Coord4 ↦ z 2) halfSpace4 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 2).contDiff.contDiffOn
  have hr : ContDiffOn ℝ ∞ (fun z : Coord4 ↦ z 1) halfSpace4 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 1).contDiff.contDiffOn
  have hx0 : ∀ z ∈ (halfSpace4 : Set Coord4), z 2 ≠ 0 := fun _ hz ↦ ne_of_gt hz
  have hx2 : ∀ z ∈ (halfSpace4 : Set Coord4), z 2 ^ 2 ≠ 0 := fun z hz ↦ pow_ne_zero 2 (hx0 z hz)
  have hg00 : ContDiffOn ℝ ∞ (fun z : Coord4 ↦ z 2 * P.w z + a * z 1 ^ 2 / z 2 ^ 2) halfSpace4 :=
    (hx.mul P.hw_smooth).add ((contDiffOn_const.mul (hr.pow 2)).div (hx.pow 2) hx2)
  have hg02 : ContDiffOn ℝ ∞ (fun z : Coord4 ↦ b * z 1 / z 2) halfSpace4 :=
    (contDiffOn_const.mul hr).div hx hx0
  have hinv : ∀ k l : Fin 4, ContDiffOn ℝ ∞ (fun z ↦ gprmInv P a b z k l) halfSpace4 := by
    intro k l
    fin_cases k <;> fin_cases l <;>
      first
      | exact contDiffOn_const
      | exact (hg00.neg).add ((hg02.pow 2).div P.hf_smooth P.hf_ne_zero)
      | exact (hg02.neg).div P.hf_smooth P.hf_ne_zero
      | exact contDiffOn_const.div P.hf_smooth P.hf_ne_zero
  have hpd : ∀ i j l : Fin 4,
      ContDiffOn ℝ ∞
        (fun z ↦ partialDeriv l (fun y ↦ gprmBilin P a b y (coordVec i) (coordVec j)) z)
        halfSpace4 := by
    intro i j l
    have hsm := (gprmBilin_entry_contDiffOn P a b (coordVec i) (coordVec j)).fderivWithin
      halfSpace4.isOpen.uniqueDiffOn (m := ∞) (by simp)
    have hclm := hsm.clm_apply (contDiffOn_const (c := coordVec l))
    refine hclm.congr fun z hz ↦ ?_
    simp [partialDeriv, fderivWithin_of_isOpen halfSpace4.isOpen hz]
  have hcoeff : ∀ k i j : Fin 4,
      ContDiffOn ℝ ∞ (fun z ↦ gprmChristoffelCoeff P a b z k i j) halfSpace4 := by
    intro k i j
    refine contDiffOn_const.mul (ContDiffOn.sum fun l _ ↦ ?_)
    exact (hinv k l).mul (((hpd j l i).add (hpd i l j)).sub (hpd i j l))
  have hfn : gprmChristoffel P a b = fun z ↦
      ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
        gprmChristoffelCoeff P a b z k i j •
          ((EuclideanSpace.proj i).smulRight
            ((EuclideanSpace.proj j : Coord4 →L[ℝ] ℝ).smulRight (coordVec k))) := by
    funext z; ext u v m
    simp only [gprmChristoffel, christoffelFromCoords_apply, sum_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hsum : ∑ c : Fin 4, gprmChristoffelCoeff P a b z c i j *
        (u i * (v j * coordVec c m)) =
        gprmChristoffelCoeff P a b z m i j * u i * v j := by
      simp [coordVec_apply, mul_ite]; ring
    exact hsum.symm
  rw [hfn]
  exact ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦ ContDiffOn.sum fun k _ ↦
    (hcoeff k i j).smul contDiffOn_const

theorem gprmBilin_dual_coordVec {z : Coord4} (hz : z ∈ halfSpace4) (i j : Fin 4) :
    gprmBilin P a b z (coordVec i) (∑ k : Fin 4, gprmInv P a b z j k • coordVec k) =
      if i = j then 1 else 0 := by
  simp only [map_sum, map_smul, smul_eq_mul]
  have hcomm : ∀ k : Fin 4,
      gprmInv P a b z j k * gprmBilin P a b z (coordVec i) (coordVec k) =
        gprmInv P a b z j k * gprmBilin P a b z (coordVec k) (coordVec i) := fun k ↦ by
    have hs := (gprmBilin_isSymm P a b z hz).eq (coordVec i) (coordVec k)
    simp only [ContinuousLinearMap.toBilinForm_apply] at hs
    rw [hs]
  simp_rw [hcomm, gprmInv_mul_gprmBilin P a b hz j i, eq_comm]

/-- Explicit dual basis `(coordBasis z)^*` for `gprmMetric` expressed in coordinate fields. -/
theorem gprm_dualBasis_coordBasis (z : halfSpace4) (i : Fin 4) :
    ((gprmMetric P a b z).toBilinForm.dualBasis ((gprmMetric P a b).nondegenerate z)
      (coordBasis z) i) =
      ∑ k : Fin 4, gprmInv P a b z.1 i k • coordField4 k z := by
  have heq : (gprmMetric P a b z).toBilinForm.dualBasis ((gprmMetric P a b).nondegenerate z)
      (coordBasis z) = fun j ↦ ∑ k : Fin 4, gprmInv P a b z.1 j k • coordField4 k z := by
    rw [LinearMap.BilinForm.dualBasis_eq_iff]
    intro m n
    simp only [ContinuousLinearMap.toBilinForm_apply, coordBasis_apply, map_sum, map_smul,
      LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, gprmMetric_coordField4]
    rw [gprmInv_mul_gprmBilin P a b z.2 m n]
    simp [eq_comm]
  exact congrFun heq i

/-- Coordinate contraction formula for the Ricci tensor `S_{ij}` of `gprmMetric`. -/
theorem ricciTensor02_eq_sum_gprm (z : halfSpace4) (i j : Fin 4) :
    ricciTensor02 (gprmMetric P a b) z (coordField4 i z) (coordField4 j z) =
      ∑ k : Fin 4, ∑ l : Fin 4,
        gprmInv P a b z.1 k l *
          riemannTensor04 (gprmMetric P a b) z
            (coordField4 l z) (coordField4 i z) (coordField4 j z) (coordField4 k z) := by
  rw [ricciTensor02_apply,
    TauCeti.Manifold.ContMDiffNondegenerateMetric.ricciTensor_eq_metricTrace
      (gprmMetric P a b) (gprmMetric P a b).leviCivitaConnection z
      (coordField4 i z) (coordField4 j z),
    LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ ((gprmMetric P a b).nondegenerate z) _
      (coordBasis z)]
  simp only [gprm_dualBasis_coordBasis, coordBasis_apply, LinearMap.BilinForm.compLeft_apply,
    ContinuousLinearMap.toBilinForm_apply, LinearMap.flip_apply, map_sum, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    riemannTensor04_apply, riemannOp_apply]
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  have hsym : gprmInv P a b z.1 k l = gprmInv P a b z.1 l k := by
    fin_cases k <;> fin_cases l <;> rfl
  rw [hsym]
  simp only [map_neg, neg_apply]
  ring

/-- Coordinate trace formula for the scalar curvature `κ` of `gprmMetric`. -/
theorem scalarCurv_eq_sum_gprm (z : halfSpace4) :
    scalarCurv (gprmMetric P a b) z =
      ∑ i : Fin 4, ∑ j : Fin 4,
        gprmInv P a b z.1 i j *
          ricciTensor02 (gprmMetric P a b) z (coordField4 j z) (coordField4 i z) := by
  rw [scalarCurv_def,
    TauCeti.Manifold.ContMDiffNondegenerateMetric.scalarCurvature_def,
    LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ ((gprmMetric P a b).nondegenerate z) _
      (coordBasis z)]
  simp only [gprm_dualBasis_coordBasis, coordBasis_apply, ricciTensor02_apply, map_sum, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change -(gprmInv P a b z.1 i j *
      (gprmMetric P a b).leviCivitaConnection.ricciTensor z (coordField4 j z) (coordField4 i z)) =
      gprmInv P a b z.1 i j *
      -(gprmMetric P a b).leviCivitaConnection.ricciTensor z (coordField4 j z) (coordField4 i z)
    ring

/-- Coordinate contraction formula for `(div D)(x₁, x₂, x₃)` with respect to `gprmMetric`. -/
theorem divTensor04_eq_sum_gprm
    (D : (x : halfSpace4) → Tensor04 (TangentSpace 𝓘(ℝ, Coord4) x))
    (z : halfSpace4) (x₁ x₂ x₃ : TangentSpace 𝓘(ℝ, Coord4) z) :
    divTensor04 (gprmMetric P a b) D z x₁ x₂ x₃ =
      ∑ i : Fin 4, ∑ k : Fin 4,
        gprmInv P a b z.1 i k *
          covDeriv04 (gprmMetric P a b) D z (coordField4 k z) x₁ x₂ x₃ (coordField4 i z) := by
  rw [divTensor04_eq_sum_dualBasis (gprmMetric P a b) D z (coordBasis z) x₁ x₂ x₃]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [gprm_dualBasis_coordBasis, coordBasis_apply, map_sum]
  simp only [LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]

end GprmMetric

end Papers.arxiv_1703_10734
