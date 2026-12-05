module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shyamal Kumar Hui, Rajendra Prasad, Tanumoy
   Pal, "Ricci Solitons on submanifolds of $(LCS)_n$-Manifolds", arXiv:1707.06815v1,
   https://arxiv.org/abs/1707.06815. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1707_06815.LCSStructure
public import Papers.arxiv_1707_06815.GaussWeingarten

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.AddOneForm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Flat-Sliced de Sitter $(LCS)_{d+1}$ Spacetimes and Totally Geodesic Slice Submanifolds

Constructs the smooth flat-sliced de Sitter family on the canonical model vector space
$\mathbb{R} \times \mathbb{R}^d$ (`ℝ × EuclideanSpace ℝ (Fin d)`) under standard Lean axioms,
providing concrete Lorentzian concircular structure manifolds and isometric submanifolds of every
spatial dimension $d$ and Hubble parameter $c \in \mathbb{R}$:

* **Smooth flat-sliced de Sitter metric**: `deSitterMetric d c` endows
  `ℝ × EuclideanSpace ℝ (Fin d)` with the smooth symmetric nondegenerate bilinear form
  $g_{(t, x)}((u_t, u_x), (v_t, v_x)) = -u_t v_t + e^{2 c t} \langle u_x, v_x \rangle$ of
  Lorentzian signature $(d, 1)$ (`signature_deSitterMetric`, `isLorentzianMetric_deSitterMetric`).
* **Exact Levi-Civita connection, constant curvature, and Einstein Ricci tensor**:
  `deSitterFlatConnection d` differentiates vector fields componentwise on the model space, and
  perturbing by the smooth symmetric Christoffel endomorphism $1$-form `deSitterChristoffel d c`
  yields `deSitterConnection d c`, proved to be a smooth Levi-Civita connection for
  `deSitterMetric d c`. Evaluating the curvature tensor on constant vector fields gives the
  constant-curvature identity $R(u, v)w = c^2 (g(v, w) u - g(u, w) v)$
  (`curvatureTensor_deSitterMetric`) and the Einstein Ricci identity
  $\mathrm{Ric}(v, w) = d c^2 g(v, w)$ (`ricciTensor_deSitterMetric`).
* **Canonical Lorentzian concircular structures**: for every $c \neq 0$, the unit timelike vector
  field $\xi = (1, 0)$ (`deSitterXi d`) and constant scalar $\alpha \equiv c$ define
  `deSitterLCSBase d hc : LCSBaseStructure (deSitterMetric d c)` with $\eta(u) = -u_1$,
  $\phi(u) = (0, u_2)$, $\rho = 0$, $\beta = 0$, LP-Sasakian specialization at $c = 1$
  (`isLPSasakian_deSitterLCSBase`), and ambient $(LCS)_{d+1}$-manifold structure
  `deSitterLCS hd hc` whenever $2 \le d$.
* **Totally geodesic isometric slice immersions**: for $k < d$, the continuous linear inclusion
  `deSitterSliceMap hkd` embeds `deSitterMetric k c` as a totally geodesic, totally umbilical,
  minimal `SemiRiemannianSubmanifold` of `deSitterMetric d c` with explicit spacelike normal
  vectors, commuting with `deSitterXi` and `φ` (so $k = 0$ has $\phi = 0$ on tangent vectors and
  $k = 2 < 3$ yields a 3-dimensional Lorentzian slice in 4-dimensional de Sitter $(LCS)_4$).

## Main declarations

* `Papers.arxiv_1707_06815.deSitterModelEquiv`, `deSitterMetric`, `deSitterMetric_apply`,
  `finrank_deSitterSpace`, `signature_deSitterMetric`, `isLorentzianMetric_deSitterMetric`
* `Papers.arxiv_1707_06815.deSitterFlatConnection`, `deSitterChristoffel`,
  `deSitterConnection`, `isLeviCivitaConnection_deSitterConnection`,
  `leviCivitaConnection_deSitterMetric_eq`, `curvatureTensor_deSitterMetric`,
  `ricciTensor_deSitterMetric`, `scalarCurvature_deSitterMetric`
* `Papers.arxiv_1707_06815.deSitterXi`, `deSitterLCSBase`, `deSitterLCSBase_η_apply`,
  `deSitterLCSBase_φ_apply`, `deSitterLCSBase_ρ`, `deSitterLCSBase_β`,
  `isLPSasakian_deSitterLCSBase`, `deSitterLCS`, `ricciTensor_qsmcConnection_deSitterLCSBase`
* `Papers.arxiv_1707_06815.deSitterSliceMap`, `mfderiv_deSitterSliceMap`,
  `semiRiemannianSubmanifold_deSitterSlice`, `isTotallyGeodesic_deSitterSlice`,
  `isMinimal_deSitterSlice`, `isTotallyUmbilical_deSitterSlice`,
  `mfderiv_deSitterSliceMap_deSitterXi`, `deSitterSliceMap_deSitterXi`,
  `deSitterSliceMap_φ`, `deSitterSliceMap_φ_zero`

## Source correspondence

* Section 2, Eqs. (2.1)–(2.16), (2.27)–(2.29) of `arXiv:1707.06815v1`: concrete curved Lorentzian
  model realizing `LCSBaseStructure`, `LCSStructure`, `IsLPSasakian`, and quarter-symmetric metric
  connection curvature and Ricci identities on flat-sliced de Sitter spacetime.
* Section 2, Eqs. (2.17)–(2.21) & Sections 3–4 of `arXiv:1707.06815v1`: concrete totally geodesic
  invariant and anti-invariant semi-Riemannian submanifolds inside $(LCS)_{d+1}$-manifolds.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Function Manifold Module TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_1707_06815

/-! ### 1. Smooth Flat-Sliced de Sitter Metric and Lorentzian Signature -/

section Metric

/-- Canonical continuous linear equivalence identifying the tangent space of
`ℝ × EuclideanSpace ℝ (Fin d)` at `p` with the model vector space
`ℝ × EuclideanSpace ℝ (Fin d)` via `NormedSpace.fromTangentSpace`. -/
abbrev deSitterModelEquiv (d : ℕ) (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    TangentSpace 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) p ≃L[ℝ]
      (ℝ × EuclideanSpace ℝ (Fin d)) :=
  NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := ℝ × EuclideanSpace ℝ (Fin d)) p

/-- Unfolding lemma for `deSitterModelEquiv`. -/
theorem deSitterModelEquiv_def (d : ℕ) (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    deSitterModelEquiv d p =
      NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := ℝ × EuclideanSpace ℝ (Fin d)) p := rfl

private def fstCLM (d : ℕ) : (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))

private def sndCLM (d : ℕ) :
    (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d))

private def spaceBilinCLM (d : ℕ) :
    (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ (ℝ × EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) ℝ
    |>.flip (sndCLM d)).comp ((innerSL ℝ (E := EuclideanSpace ℝ (Fin d))).comp (sndCLM d))

@[simp]
private lemma spaceBilinCLM_apply (d : ℕ) (u v : ℝ × EuclideanSpace ℝ (Fin d)) :
    spaceBilinCLM d u v = inner ℝ u.2 v.2 := by
  simp [spaceBilinCLM, sndCLM]

private def deSitterBilinCLM (d : ℕ) (c : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ :=
  -(fstCLM d).smulRight (fstCLM d) + Real.exp (2 * c * p.1) • spaceBilinCLM d

private lemma deSitterBilinCLM_apply (d : ℕ) (c : ℝ)
    (p u v : ℝ × EuclideanSpace ℝ (Fin d)) :
    deSitterBilinCLM d c p u v = -u.1 * v.1 + Real.exp (2 * c * p.1) * inner ℝ u.2 v.2 := by
  simp only [deSitterBilinCLM, add_apply, neg_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, fstCLM, ContinuousLinearMap.coe_fst',
    spaceBilinCLM_apply, smul_eq_mul]
  ring

private def deSitterTangentBilin (d : ℕ) (c : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    TangentSpace 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) p →L[ℝ]
      TangentSpace 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) p →L[ℝ] ℝ :=
  let e := deSitterModelEquiv d p
  e.symm.arrowCongr (e.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)) (deSitterBilinCLM d c p)

private lemma deSitterTangentBilin_apply (d : ℕ) (c : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin d))
    (u v : TangentSpace 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) p) :
    deSitterTangentBilin d c p u v =
      deSitterBilinCLM d c p (deSitterModelEquiv d p u) (deSitterModelEquiv d p v) := rfl

private lemma contDiff_deSitterBilinCLM (d : ℕ) (c : ℝ) :
    ContDiff ℝ ∞ (deSitterBilinCLM d c) := by
  unfold deSitterBilinCLM
  have hexp : ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ Real.exp (2 * c * p.1)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)
  exact contDiff_const.add (hexp.smul contDiff_const)

private lemma isSymm_deSitterTangentBilin (d : ℕ) (c : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    (deSitterTangentBilin d c p).toBilinForm.IsSymm :=
  ⟨fun u v ↦ by
    change deSitterTangentBilin d c p u v = deSitterTangentBilin d c p v u
    rw [deSitterTangentBilin_apply, deSitterTangentBilin_apply, deSitterBilinCLM_apply,
      deSitterBilinCLM_apply, real_inner_comm]
    ring⟩

private lemma nondegenerate_deSitterTangentBilin (d : ℕ) (c : ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    (deSitterTangentBilin d c p).toBilinForm.Nondegenerate := by
  have hsep : ∀ u : TangentSpace 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) p,
      (∀ v, deSitterTangentBilin d c p u v = 0) → u = 0 := by
    intro u hu
    apply (deSitterModelEquiv d p).injective
    rw [map_zero]
    let u' := deSitterModelEquiv d p u
    have h1 : u'.1 = 0 := by
      have ht := hu ((deSitterModelEquiv d p).symm (1, 0))
      rw [deSitterTangentBilin_apply, ContinuousLinearEquiv.apply_symm_apply,
        deSitterBilinCLM_apply, inner_zero_right] at ht
      linarith
    have h2 : u'.2 = 0 := by
      have hx := hu ((deSitterModelEquiv d p).symm (0, u'.2))
      rw [deSitterTangentBilin_apply, ContinuousLinearEquiv.apply_symm_apply,
        deSitterBilinCLM_apply] at hx
      have hexp : (0 : ℝ) < Real.exp (2 * c * p.1) := Real.exp_pos _
      have hin : inner ℝ u'.2 u'.2 = 0 := by
        have hmul : Real.exp (2 * c * p.1) * inner ℝ u'.2 u'.2 = 0 := by linarith
        exact (mul_eq_zero.mp hmul).resolve_left hexp.ne'
      exact inner_self_eq_zero.mp hin
    exact Prod.ext h1 h2
  refine ⟨hsep, fun v hv ↦ hsep v fun u ↦ ?_⟩
  have hcomm := (isSymm_deSitterTangentBilin d c p).eq v u
  exact hcomm.trans (hv u)

/-- The smooth flat-sliced **de Sitter metric** on `ℝ × EuclideanSpace ℝ (Fin d)` with Hubble
parameter `c : ℝ`, given at `p = (t, x)` by
$g_p((u_t, u_x), (v_t, v_x)) = -u_t v_t + e^{2 c t} \langle u_x, v_x \rangle$. -/
def deSitterMetric (d : ℕ) (c : ℝ) :
    ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)))
      (M := ℝ × EuclideanSpace ℝ (Fin d)) where
  toContMDiffSection :=
    { toFun := deSitterTangentBilin d c
      contMDiff_toFun := by
        intro x₀
        rw [contMDiffAt_section_iff]
        refine ((contDiff_deSitterBilinCLM d c).contMDiff x₀).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun x ↦ ?_)
        refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
        dsimp only
        rw [hom_trivializationAt_apply]
        simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
          TangentBundle.symmL_model_space]
        let u' : TangentSpace 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) x := u
        let L : TangentSpace 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) x →L[ℝ] ℝ :=
          deSitterTangentBilin d c x u'
        have hx₂ : x ∈ (trivializationAt ((ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ)
            (fun y ↦ TangentSpace 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) y →L[ℝ] ℝ)
            x₀).baseSet := by
          simp [hom_trivializationAt, TangentBundle.trivializationAt_baseSet]
        change ((trivializationAt ((ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ)
            (fun y ↦ TangentSpace 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) y →L[ℝ] ℝ)
            x₀).continuousLinearMapAt ℝ x L) v = _
        rw [Trivialization.continuousLinearMapAt_apply,
          Trivialization.coe_linearMapAt_of_mem _ hx₂]
        dsimp only
        rw [hom_trivializationAt_apply]
        simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
          TangentBundle.symmL_model_space, Trivial.fiberBundle_trivializationAt',
          Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_apply]
        rfl }
  symm p := isSymm_deSitterTangentBilin d c p
  nondegenerate p := nondegenerate_deSitterTangentBilin d c p

/-- Pointwise evaluation of `deSitterMetric`:
`deSitterMetric d c p u v = -u.1 * v.1 + Real.exp (2 * c * p.1) * inner ℝ u.2 v.2`. -/
@[simp, grind =]
theorem deSitterMetric_apply (d : ℕ) (c : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin d))
    (u v : TangentSpace 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) p) :
    deSitterMetric d c p u v =
      -(deSitterModelEquiv d p u).1 * (deSitterModelEquiv d p v).1 +
        Real.exp (2 * c * p.1) *
          inner ℝ (deSitterModelEquiv d p u).2 (deSitterModelEquiv d p v).2 := by
  unfold deSitterMetric
  exact deSitterBilinCLM_apply d c p (deSitterModelEquiv d p u) (deSitterModelEquiv d p v)

/-- Dimension of the model vector space `ℝ × EuclideanSpace ℝ (Fin d)` equals `d + 1`. -/
theorem finrank_deSitterSpace (d : ℕ) :
    Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin d)) = d + 1 := by
  rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace, Fintype.card_fin, add_comm]

/-- Pointwise signature `(d, 1)` of `deSitterMetric d c` for every spatial dimension `d : ℕ` and
Hubble parameter `c : ℝ`. -/
@[simp, grind =]
theorem signature_deSitterMetric (d : ℕ) (c : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    (deSitterMetric d c).signature p = (d, 1) := by
  let Q₁ : QuadraticForm ℝ ℝ := (-ContinuousLinearMap.mul ℝ ℝ).toBilinForm.toQuadraticMap
  let Q₂ : QuadraticForm ℝ (EuclideanSpace ℝ (Fin d)) :=
    (innerSL ℝ (E := EuclideanSpace ℝ (Fin d))).toBilinForm.toQuadraticMap
  let Qprod := Q₁.prod (Real.exp (2 * c * p.1) • Q₂)
  have hequiv : QuadraticMap.Equivalent
      (deSitterMetric d c p).toBilinForm.toQuadraticMap Qprod := by
    refine ⟨{ toLinearEquiv := (deSitterModelEquiv d p).toLinearEquiv
              map_app' := fun u ↦ ?_ }⟩
    let u' := deSitterModelEquiv d p u
    change -(u'.1 * u'.1) + Real.exp (2 * c * p.1) * inner ℝ u'.2 u'.2 =
      deSitterMetric d c p u u
    rw [deSitterMetric_apply]
    ring
  have hQ₁_smul : Q₁ = (-1 : ℝ) • (ContinuousLinearMap.mul ℝ ℝ).toBilinForm.toQuadraticMap := by
    ext t
    simp [Q₁, LinearMap.BilinMap.toQuadraticMap_apply]
  have hpos_mul : (ContinuousLinearMap.mul ℝ ℝ).toBilinForm.toQuadraticMap.PosDef := by
    intro t ht
    change 0 < t * t
    exact mul_self_pos.mpr ht
  have hneg_mul : _root_.sigNeg (ContinuousLinearMap.mul ℝ ℝ).toBilinForm.toQuadraticMap = 0 :=
    (QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot _).mp hpos_mul |>.1
  have hnd_mul : (ContinuousLinearMap.mul ℝ ℝ).toBilinForm.toQuadraticMap.Nondegenerate :=
    (show (ContinuousLinearMap.mul ℝ ℝ).toBilinForm.Nondegenerate from
      ⟨fun u hu ↦ by simpa using hu 1, fun w hw ↦ by simpa using hw 1⟩).toQuadraticMap
      (LinearMap.BilinForm.isSymm_iff_flip.mp ⟨fun u w ↦ mul_comm u w⟩)
  have hsum_mul := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate _ hnd_mul
  have hpos_mul1 : _root_.sigPos (ContinuousLinearMap.mul ℝ ℝ).toBilinForm.toQuadraticMap = 1 := by
    rw [Module.finrank_self] at hsum_mul
    omega
  have hpos_Q₁ : _root_.sigPos Q₁ = 0 := by
    rw [hQ₁_smul, QuadraticForm.sigPos_smul_of_neg _ neg_one_lt_zero, hneg_mul]
  have hneg_Q₁ : _root_.sigNeg Q₁ = 1 := by
    rw [hQ₁_smul, QuadraticForm.sigNeg_smul_of_neg _ neg_one_lt_zero, hpos_mul1]
  have hposdef_Q₂ : Q₂.PosDef := fun x hx ↦ by
    change 0 < inner ℝ x x
    exact real_inner_self_pos.mpr hx
  have hneg_Q₂ : _root_.sigNeg Q₂ = 0 :=
    (QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot _).mp hposdef_Q₂ |>.1
  have hnd_Q₂ : Q₂.Nondegenerate := by
    have hnd_b : (innerSL ℝ (E := EuclideanSpace ℝ (Fin d))).toBilinForm.Nondegenerate :=
      ⟨fun x hx ↦ inner_self_eq_zero.mp (hx x), fun y hy ↦ inner_self_eq_zero.mp (hy y)⟩
    exact hnd_b.toQuadraticMap
      (LinearMap.BilinForm.isSymm_iff_flip.mp ⟨fun x y ↦ real_inner_comm y x⟩)
  have hsum_Q₂ := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate _ hnd_Q₂
  have hpos_Q₂ : _root_.sigPos Q₂ = d := by
    rw [finrank_euclideanSpace, Fintype.card_fin] at hsum_Q₂
    omega
  have hexp : 0 < Real.exp (2 * c * p.1) := Real.exp_pos _
  refine Prod.ext ?_ ?_
  · rw [(deSitterMetric d c).signature_fst, hequiv.sigPos_eq,
      QuadraticForm.sigPos_prod, QuadraticForm.sigPos_smul_of_pos _ hexp, hpos_Q₁, hpos_Q₂,
      zero_add]
  · rw [(deSitterMetric d c).signature_snd, hequiv.sigNeg_eq,
      QuadraticForm.sigNeg_prod, QuadraticForm.sigNeg_smul_of_pos _ hexp, hneg_Q₁, hneg_Q₂,
      add_zero]

/-- `deSitterMetric d c` is a smooth Lorentzian metric of spatial dimension `d` (signature `(d, 1)`)
for every `d : ℕ` and `c : ℝ`. -/
theorem isLorentzianMetric_deSitterMetric (d : ℕ) (c : ℝ) :
    IsLorentzianMetric d (deSitterMetric d c) :=
  (isLorentzianMetric_iff d (deSitterMetric d c)).mpr (signature_deSitterMetric d c)

end Metric

/-! ### 2. Exact Levi-Civita Connection, Constant Curvature, and Einstein Ricci Tensor -/

section ConnectionAndCurvature

/-- The canonical flat covariant derivative on the model vector space
`ℝ × EuclideanSpace ℝ (Fin d)`, acting as the ordinary Fréchet derivative `fderiv ℝ` on tangent
vector fields. -/
def deSitterFlatConnection (d : ℕ) :
    CovariantDerivative 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d))
      (ℝ × EuclideanSpace ℝ (Fin d))
      (TangentSpace 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) :
        (ℝ × EuclideanSpace ℝ (Fin d)) → Type _) where
  toFun Y p :=
    (deSitterModelEquiv d p).symm.toContinuousLinearMap.comp
      ((fderiv ℝ (fun q ↦ deSitterModelEquiv d q (Y q)) p).comp
        (deSitterModelEquiv d p).toContinuousLinearMap)
  isCovariantDerivativeOnUniv :=
    { add := fun {Y Z} p hY hZ _ ↦ by
        have hfY : DifferentiableAt ℝ (fun q ↦ deSitterModelEquiv d q (Y q)) p :=
          TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mp hY
        have hfZ : DifferentiableAt ℝ (fun q ↦ deSitterModelEquiv d q (Z q)) p :=
          TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mp hZ
        have hsum : (fun q ↦ deSitterModelEquiv d q ((Y + Z) q)) =
            (fun q ↦ deSitterModelEquiv d q (Y q)) +
              fun q ↦ deSitterModelEquiv d q (Z q) :=
          funext fun q ↦ map_add (deSitterModelEquiv d q) (Y q) (Z q)
        ext u
        rw [hsum, (hfY.hasFDerivAt.add hfZ.hasFDerivAt).fderiv]
        simp
      leibniz := fun {Y f p} hY hf _ ↦ by
        have hfY : DifferentiableAt ℝ (fun q ↦ deSitterModelEquiv d q (Y q)) p :=
          TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mp hY
        have hff : DifferentiableAt ℝ f p :=
          mdifferentiableAt_iff_differentiableAt.mp hf
        have hsmul : (fun q ↦ deSitterModelEquiv d q ((f • Y) q)) =
            f • fun q ↦ deSitterModelEquiv d q (Y q) :=
          funext fun q ↦ map_smul (deSitterModelEquiv d q) (f q) (Y q)
        ext u
        rw [hsmul, (hff.hasFDerivAt.smul hfY.hasFDerivAt).fderiv]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, add_apply,
          smul_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul,
          ContinuousLinearEquiv.symm_apply_apply]
        rw [mvfderiv_eq_fderiv]
        rfl }

/-- On the model vector space `ℝ × EuclideanSpace ℝ (Fin d)`, `deSitterFlatConnection d` evaluates
to the ordinary Fréchet derivative `fderiv ℝ`. -/
theorem deSitterFlatConnection_apply (d : ℕ)
    (Y : Π p : ℝ × EuclideanSpace ℝ (Fin d),
      TangentSpace 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) p)
    (p : ℝ × EuclideanSpace ℝ (Fin d))
    (u : TangentSpace 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) p) :
    deSitterModelEquiv d p (deSitterFlatConnection d Y p u) =
      fderiv ℝ (fun q ↦ deSitterModelEquiv d q (Y q)) p (deSitterModelEquiv d p u) := by
  unfold deSitterFlatConnection
  simp

private def constTangentSection (d : ℕ) (v : ℝ × EuclideanSpace ℝ (Fin d)) :
    Π q : ℝ × EuclideanSpace ℝ (Fin d),
      TangentSpace 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) q :=
  fun q ↦ (deSitterModelEquiv d q).symm v

private theorem contMDiff_constTangentSection (d : ℕ) (v : ℝ × EuclideanSpace ℝ (Fin d)) :
    ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d))
      𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)).tangent ∞
      (fun q ↦ (⟨q, constTangentSection d v q⟩ :
        TangentBundle 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d))
          (ℝ × EuclideanSpace ℝ (Fin d)))) :=
  (contMDiff_vectorSpace_iff_contDiff (n := ∞)).mpr (contDiff_const (c := v))

/-- Constant vector fields on `ℝ × EuclideanSpace ℝ (Fin d)` are parallel for
`deSitterFlatConnection d`. -/
@[simp]
theorem deSitterFlatConnection_const (d : ℕ) (v p : ℝ × EuclideanSpace ℝ (Fin d)) :
    deSitterFlatConnection d (fun q ↦ (deSitterModelEquiv d q).symm v) p = 0 := by
  ext u
  apply (deSitterModelEquiv d p).injective
  rw [deSitterFlatConnection_apply]
  have hfun : (fun q ↦ deSitterModelEquiv d q ((deSitterModelEquiv d q).symm v)) = fun _ ↦ v :=
    funext fun q ↦ (deSitterModelEquiv d q).apply_symm_apply v
  rw [hfun, fderiv_const_apply]
  simp

/-- `deSitterFlatConnection d` is torsion-free. -/
theorem torsion_deSitterFlatConnection (d : ℕ) :
    (deSitterFlatConnection d).torsion = 0 := by
  rw [CovariantDerivative.torsion_eq_zero_iff]
  intro X Y p _ _
  apply (deSitterModelEquiv d p).injective
  rw [map_sub, deSitterFlatConnection_apply, deSitterFlatConnection_apply,
    congrFun (VectorField.mlieBracket_eq_lieBracket (V := X) (W := Y)) p]
  rfl

/-- Smoothness instance for `deSitterFlatConnection d`. -/
instance instContMDiffCovariantDerivativeDeSitterFlatConnection (d : ℕ) :
    ContMDiffCovariantDerivative (deSitterFlatConnection d) ∞ := by
  refine ⟨⟨fun {σ} hσ ↦ ?_⟩⟩
  have hσ_univ : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d))
      𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)).tangent ∞
      (fun p ↦ (⟨p, σ p⟩ : TangentBundle 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d))
        (ℝ × EuclideanSpace ℝ (Fin d)))) :=
    contMDiffOn_univ.mp (by simpa using hσ)
  have hσ' : ContDiff ℝ ∞ (fun p ↦ deSitterModelEquiv d p (σ p)) :=
    (contMDiff_vectorSpace_iff_contDiff (n := ∞)).mp hσ_univ
  rw [contMDiffOn_univ]
  refine (TauCeti.Manifold.contMDiff_hom_iff (fun p ↦ deSitterFlatConnection d σ p)).2
    fun X hX ↦ ?_
  have hX' : ContDiff ℝ ∞ (fun p ↦ deSitterModelEquiv d p (X p)) :=
    (contMDiff_vectorSpace_iff_contDiff (n := ∞)).mp hX
  have happ : ContDiff ℝ ∞ (fun p ↦
      fderiv ℝ (fun q ↦ deSitterModelEquiv d q (σ q)) p (deSitterModelEquiv d p (X p))) :=
    (hσ'.fderiv_right (m := ∞) (by simp)).clm_apply hX'
  refine ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).mpr happ).congr fun p ↦ ?_
  refine congrArg (TotalSpace.mk' (ℝ × EuclideanSpace ℝ (Fin d)) p) ?_
  apply (deSitterModelEquiv d p).injective
  exact (deSitterFlatConnection_apply d σ p (X p)).symm

private lemma curvatureTensor_apply_constTangentSection {d : ℕ}
    (cov : CovariantDerivative 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d))
      (ℝ × EuclideanSpace ℝ (Fin d))
      (TangentSpace 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) :
        (ℝ × EuclideanSpace ℝ (Fin d)) → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    (p : ℝ × EuclideanSpace ℝ (Fin d))
    (u v w : TangentSpace 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) p) :
    cov.curvatureTensor p u v w =
      cov.curvatureOperator
        (constTangentSection d (deSitterModelEquiv d p u))
        (constTangentSection d (deSitterModelEquiv d p v))
        (constTangentSection d (deSitterModelEquiv d p w)) p := by
  let u' := deSitterModelEquiv d p u
  let v' := deSitterModelEquiv d p v
  let w' := deSitterModelEquiv d p w
  have hu : constTangentSection d u' p = u := (deSitterModelEquiv d p).symm_apply_apply u
  have hv : constTangentSection d v' p = v := (deSitterModelEquiv d p).symm_apply_apply v
  have hw : constTangentSection d w' p = w := (deSitterModelEquiv d p).symm_apply_apply w
  rw [← hu, ← hv, ← hw]
  exact cov.curvatureTensor_apply p
    (contMDiff_constTangentSection d u')
    (contMDiff_constTangentSection d v')
    (contMDiff_constTangentSection d w')

/-- `deSitterFlatConnection d` has vanishing curvature tensor everywhere. -/
@[simp]
theorem curvatureTensor_deSitterFlatConnection (d : ℕ) (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    (deSitterFlatConnection d).curvatureTensor p = 0 := by
  have hpar (a : ℝ × EuclideanSpace ℝ (Fin d)) :
      deSitterFlatConnection d (constTangentSection d a) = 0 :=
    funext fun q ↦ deSitterFlatConnection_const d a q
  have h0 : (0 : Π q : ℝ × EuclideanSpace ℝ (Fin d),
      TangentSpace 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) q) = constTangentSection d 0 :=
    funext fun q ↦ ((deSitterModelEquiv d q).symm.map_zero).symm
  ext u v w
  rw [LinearMap.zero_apply, LinearMap.zero_apply, LinearMap.zero_apply,
    curvatureTensor_apply_constTangentSection, curvatureOperator_apply]
  let u' := deSitterModelEquiv d p u
  let v' := deSitterModelEquiv d p v
  let w' := deSitterModelEquiv d p w
  have hp1 : (fun q ↦ deSitterFlatConnection d (constTangentSection d w') q
      (constTangentSection d v' q)) = 0 := by
    funext q; rw [hpar w']; simp
  have hp2 : (fun q ↦ deSitterFlatConnection d (constTangentSection d w') q
      (constTangentSection d u' q)) = 0 := by
    funext q; rw [hpar w']; simp
  rw [hp1, hp2, hpar w', Pi.zero_apply, zero_apply, h0, hpar 0]
  simp

private def deSitterChristoffelCLM (d : ℕ) (c : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ]
      (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ]
      (ℝ × EuclideanSpace ℝ (Fin d)) :=
  let F := ℝ × EuclideanSpace ℝ (Fin d)
  let inlL := ContinuousLinearMap.inl ℝ ℝ (EuclideanSpace ℝ (Fin d))
  let inrL := ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))
  let termT : F →L[ℝ] F →L[ℝ] F :=
    (ContinuousLinearMap.compL ℝ F ℝ F inlL).comp
      ((c * Real.exp (2 * c * p.1)) • spaceBilinCLM d)
  let termX₂ : F →L[ℝ] F →L[ℝ] F :=
    (fstCLM d).smulRight (inrL.comp (c • sndCLM d))
  termT + (termX₂.flip + termX₂)

private lemma deSitterChristoffelCLM_apply (d : ℕ) (c : ℝ)
    (p y u : ℝ × EuclideanSpace ℝ (Fin d)) :
    deSitterChristoffelCLM d c p y u =
      (c * Real.exp (2 * c * p.1) * inner ℝ u.2 y.2, c • (u.1 • y.2 + y.1 • u.2)) := by
  simp only [deSitterChristoffelCLM, add_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, fstCLM, sndCLM, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', spaceBilinCLM_apply]
  ext : 1
  · simp only [Prod.fst_add, Prod.smul_fst, real_inner_comm y.2 u.2, smul_eq_mul]
    ring
  · simp only [Prod.snd_add, Prod.smul_snd, zero_add]
    module

/-- The smooth **Christoffel endomorphism $1$-form** of `deSitterMetric d c` on
`ℝ × EuclideanSpace ℝ (Fin d)`, mapping section value `y = (y_t, y_x)` and direction
`u = (u_t, u_x)` at `p = (t, x)` to
`(c * Real.exp (2 * c * p.1) * inner ℝ u.2 y.2, c • (u.1 • y.2 + y.1 • u.2))`. -/
def deSitterChristoffel (d : ℕ) (c : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    TangentSpace 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) p →L[ℝ]
      TangentSpace 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) p →L[ℝ]
      TangentSpace 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) p :=
  let e := deSitterModelEquiv d p
  e.symm.arrowCongr (e.symm.arrowCongr e.symm) (deSitterChristoffelCLM d c p)

/-- Pointwise evaluation of `deSitterChristoffel` in the model vector space:
`deSitterChristoffel d c p y u = (c * exp (2 * c * p.1) * ⟪u.2, y.2⟫, c • (u.1 • y.2 + y.1 • u.2))`.
-/
@[simp, grind =]
theorem deSitterChristoffel_apply (d : ℕ) (c : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin d))
    (y u : TangentSpace 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) p) :
    deSitterModelEquiv d p (deSitterChristoffel d c p y u) =
      (c * Real.exp (2 * c * p.1) *
          inner ℝ (deSitterModelEquiv d p u).2 (deSitterModelEquiv d p y).2,
        c • ((deSitterModelEquiv d p u).1 • (deSitterModelEquiv d p y).2 +
          (deSitterModelEquiv d p y).1 • (deSitterModelEquiv d p u).2)) := by
  unfold deSitterChristoffel
  change deSitterModelEquiv d p ((deSitterModelEquiv d p).symm
      (deSitterChristoffelCLM d c p (deSitterModelEquiv d p y) (deSitterModelEquiv d p u))) = _
  rw [ContinuousLinearEquiv.apply_symm_apply, deSitterChristoffelCLM_apply]

/-- Symmetry of `deSitterChristoffel` in its two tangent arguments. -/
theorem deSitterChristoffel_comm (d : ℕ) (c : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin d))
    (y u : TangentSpace 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) p) :
    deSitterChristoffel d c p y u = deSitterChristoffel d c p u y := by
  apply (deSitterModelEquiv d p).injective
  rw [deSitterChristoffel_apply, deSitterChristoffel_apply, real_inner_comm,
    add_comm ((deSitterModelEquiv d p u).1 • (deSitterModelEquiv d p y).2)]

private theorem contMDiff_deSitterChristoffel_apply (d : ℕ) (c : ℝ)
    {Y U : Π p : ℝ × EuclideanSpace ℝ (Fin d),
      TangentSpace 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) p}
    (hY : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d))
      𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)).tangent ∞
      (fun p ↦ (⟨p, Y p⟩ : TangentBundle 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d))
        (ℝ × EuclideanSpace ℝ (Fin d)))))
    (hU : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d))
      𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)).tangent ∞
      (fun p ↦ (⟨p, U p⟩ : TangentBundle 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d))
        (ℝ × EuclideanSpace ℝ (Fin d))))) :
    ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d))
      𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)).tangent ∞
      (fun p ↦ (⟨p, deSitterChristoffel d c p (Y p) (U p)⟩ :
        TangentBundle 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d))
          (ℝ × EuclideanSpace ℝ (Fin d)))) := by
  have hY' : ContDiff ℝ ∞ (fun p ↦ deSitterModelEquiv d p (Y p)) :=
    (contMDiff_vectorSpace_iff_contDiff (n := ∞)).mp hY
  have hU' : ContDiff ℝ ∞ (fun p ↦ deSitterModelEquiv d p (U p)) :=
    (contMDiff_vectorSpace_iff_contDiff (n := ∞)).mp hU
  have hexp : ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ c * Real.exp (2 * c * p.1)) :=
    (contDiff_const (c := c)).mul
      (Real.contDiff_exp.comp ((contDiff_const (c := 2 * c)).mul contDiff_fst))
  have hin : ContDiff ℝ ∞
      (fun p ↦ inner ℝ (deSitterModelEquiv d p (U p)).2 (deSitterModelEquiv d p (Y p)).2) :=
    ContDiff.inner ℝ (contDiff_snd.comp hU') (contDiff_snd.comp hY')
  have hfst := hexp.mul hin
  have hsnd : ContDiff ℝ ∞ (fun p ↦
      c • ((deSitterModelEquiv d p (U p)).1 • (deSitterModelEquiv d p (Y p)).2 +
        (deSitterModelEquiv d p (Y p)).1 • (deSitterModelEquiv d p (U p)).2)) :=
    (contDiff_const (c := c)).smul (((contDiff_fst.comp hU').smul (contDiff_snd.comp hY')).add
      ((contDiff_fst.comp hY').smul (contDiff_snd.comp hU')))
  refine ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).mpr (hfst.prodMk hsnd)).congr fun p ↦ ?_
  refine congrArg (TotalSpace.mk' (ℝ × EuclideanSpace ℝ (Fin d)) p) ?_
  apply (deSitterModelEquiv d p).injective
  exact deSitterChristoffel_apply d c p (Y p) (U p)

/-- The explicit **de Sitter connection** on `ℝ × EuclideanSpace ℝ (Fin d)`, obtained by adding
`deSitterChristoffel d c` to the model-space flat connection `deSitterFlatConnection d`. -/
def deSitterConnection (d : ℕ) (c : ℝ) :
    CovariantDerivative 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d))
      (ℝ × EuclideanSpace ℝ (Fin d))
      (TangentSpace 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) :
        (ℝ × EuclideanSpace ℝ (Fin d)) → Type _) :=
  (deSitterFlatConnection d).addOneForm (deSitterChristoffel d c)

/-- Unfolding lemma for `deSitterConnection`. -/
theorem deSitterConnection_def (d : ℕ) (c : ℝ) :
    deSitterConnection d c = (deSitterFlatConnection d).addOneForm (deSitterChristoffel d c) := by
  unfold deSitterConnection; rfl

/-- Pointwise evaluation of `deSitterConnection`. -/
@[simp, grind =]
theorem deSitterConnection_apply (d : ℕ) (c : ℝ)
    (Y : Π p : ℝ × EuclideanSpace ℝ (Fin d),
      TangentSpace 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) p)
    (p : ℝ × EuclideanSpace ℝ (Fin d))
    (u : TangentSpace 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) p) :
    deSitterConnection d c Y p u =
      deSitterFlatConnection d Y p u + deSitterChristoffel d c p (Y p) u := by
  rw [deSitterConnection_def, addOneForm_apply, add_apply]

/-- Smoothness instance for `deSitterConnection d c`. -/
instance instContMDiffCovariantDerivativeDeSitterConnection (d : ℕ) (c : ℝ) :
    ContMDiffCovariantDerivative (deSitterConnection d c) ∞ := by
  refine ⟨⟨fun {σ} hσ ↦ ?_⟩⟩
  have hσ' := contMDiffOn_univ.mp (by simpa using hσ)
  rw [contMDiffOn_univ]
  refine (TauCeti.Manifold.contMDiff_hom_iff (fun p ↦ deSitterConnection d c σ p)).2
    fun X hX ↦ ?_
  refine (((deSitterFlatConnection d).contMDiff_apply hX hσ').add_section
    (contMDiff_deSitterChristoffel_apply d c hσ' hX)).congr fun p ↦ ?_
  exact congrArg (TotalSpace.mk' (ℝ × EuclideanSpace ℝ (Fin d)) p)
    (deSitterConnection_apply d c σ p (X p)).symm

/-- `deSitterConnection d c` is torsion-free. -/
theorem torsion_deSitterConnection (d : ℕ) (c : ℝ) :
    (deSitterConnection d c).torsion = 0 := by
  rw [CovariantDerivative.torsion_eq_zero_iff]
  intro X Y p hX hY
  have hflat := (CovariantDerivative.torsion_eq_zero_iff (deSitterFlatConnection d)).mp
    (torsion_deSitterFlatConnection d) hX hY
  rw [deSitterConnection_apply, deSitterConnection_apply,
    deSitterChristoffel_comm d c p (Y p) (X p)]
  calc (deSitterFlatConnection d Y p (X p) + deSitterChristoffel d c p (X p) (Y p)) -
        (deSitterFlatConnection d X p (Y p) + deSitterChristoffel d c p (X p) (Y p))
      = deSitterFlatConnection d Y p (X p) - deSitterFlatConnection d X p (Y p) := by abel
    _ = mlieBracket 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) X Y p := hflat

/-- `deSitterConnection d c` is compatible with `deSitterMetric d c`. -/
theorem isMetricCompatible_deSitterConnection (d : ℕ) (c : ℝ) :
    (deSitterMetric d c).IsMetricCompatible (deSitterConnection d c) := by
  rw [ContMDiffNondegenerateMetric.isMetricCompatible_def]
  intro p Y Z hY hZ u
  have hfY : DifferentiableAt ℝ (fun q ↦ deSitterModelEquiv d q (Y q)) p :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mp hY
  have hfZ : DifferentiableAt ℝ (fun q ↦ deSitterModelEquiv d q (Z q)) p :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mp hZ
  let Y₁ : (ℝ × EuclideanSpace ℝ (Fin d)) → ℝ := fun q ↦ (deSitterModelEquiv d q (Y q)).1
  let Z₁ : (ℝ × EuclideanSpace ℝ (Fin d)) → ℝ := fun q ↦ (deSitterModelEquiv d q (Z q)).1
  let Y₂ : (ℝ × EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
    fun q ↦ (deSitterModelEquiv d q (Y q)).2
  let Z₂ : (ℝ × EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
    fun q ↦ (deSitterModelEquiv d q (Z q)).2
  have hdY₁ := (fstCLM d).hasFDerivAt.comp p hfY.hasFDerivAt
  have hdZ₁ := (fstCLM d).hasFDerivAt.comp p hfZ.hasFDerivAt
  have hdY₂ := (sndCLM d).hasFDerivAt.comp p hfY.hasFDerivAt
  have hdZ₂ := (sndCLM d).hasFDerivAt.comp p hfZ.hasFDerivAt
  have hd_lin : HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ 2 * c * q.1)
      ((2 * c) • fstCLM d) p := by
    simpa [fstCLM] using (fstCLM d).hasFDerivAt.const_mul (2 * c)
  have hd_exp : HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ Real.exp (2 * c * q.1))
      (Real.exp (2 * c * p.1) • ((2 * c) • fstCLM d)) p := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (2 * c * p.1)).comp_hasFDerivAt p hd_lin
  have hd_in := hdY₂.inner ℝ hdZ₂
  have hd_tot : HasFDerivAt (fun q ↦ deSitterMetric d c q (Y q) (Z q)) _ p :=
    ((hdY₁.mul hdZ₁).neg.add (hd_exp.mul hd_in)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q ↦ by
        dsimp only
        rw [deSitterMetric_apply]
        simp only [Pi.add_apply, Pi.neg_apply, Pi.mul_apply, Function.comp_apply, fstCLM, sndCLM,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
        ring)
  rw [mvfderiv_eq_fderiv, hd_tot.fderiv]
  let u' := deSitterModelEquiv d p u
  let dYu := fderiv ℝ (fun q ↦ deSitterModelEquiv d q (Y q)) p u'
  let dZu := fderiv ℝ (fun q ↦ deSitterModelEquiv d q (Z q)) p u'
  simp only [add_apply, neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearEquiv.coe_coe, fderivInnerCLM_apply,
    Function.comp_apply, fstCLM, sndCLM, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, ← deSitterModelEquiv_def]
  rw [deSitterConnection_apply, deSitterConnection_apply, deSitterMetric_apply,
    deSitterMetric_apply]
  have hcY : deSitterModelEquiv d p
      (deSitterFlatConnection d Y p u + deSitterChristoffel d c p (Y p) u) =
      dYu + (c * Real.exp (2 * c * p.1) * inner ℝ u'.2 (Y₂ p),
        c • (u'.1 • Y₂ p + Y₁ p • u'.2)) := by
    rw [map_add, deSitterFlatConnection_apply, deSitterChristoffel_apply]
  have hcZ : deSitterModelEquiv d p
      (deSitterFlatConnection d Z p u + deSitterChristoffel d c p (Z p) u) =
      dZu + (c * Real.exp (2 * c * p.1) * inner ℝ u'.2 (Z₂ p),
        c • (u'.1 • Z₂ p + Z₁ p • u'.2)) := by
    rw [map_add, deSitterFlatConnection_apply, deSitterChristoffel_apply]
  rw [hcY, hcZ]
  simp only [Prod.fst_add, Prod.snd_add, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real, real_inner_comm (Y₂ p) u'.2, Y₁, Z₁, Y₂, Z₂, dYu, dZu,
    u']
  ring

/-- `deSitterConnection d c` is a Levi-Civita connection for `deSitterMetric d c`. -/
theorem isLeviCivitaConnection_deSitterConnection (d : ℕ) (c : ℝ) :
    (deSitterMetric d c).IsLeviCivitaConnection (deSitterConnection d c) where
  isMetricCompatible := isMetricCompatible_deSitterConnection d c
  torsion := torsion_deSitterConnection d c

/-- Uniqueness identification of `(deSitterMetric d c).leviCivitaConnection` with
`deSitterConnection d c` on every vector field differentiable at `p`. -/
theorem leviCivitaConnection_deSitterMetric_eq (d : ℕ) (c : ℝ)
    {Y : Π q : ℝ × EuclideanSpace ℝ (Fin d),
      TangentSpace 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) q}
    {p : ℝ × EuclideanSpace ℝ (Fin d)}
    (hY : MDifferentiableAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d))
      𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)).tangent
      (fun q ↦ (⟨q, Y q⟩ : TangentBundle 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d))
        (ℝ × EuclideanSpace ℝ (Fin d)))) p)
    (u : TangentSpace 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) p) :
    (deSitterMetric d c).leviCivitaConnection Y p u = deSitterConnection d c Y p u :=
  (deSitterMetric d c).isLeviCivitaConnection_leviCivitaConnection.uniqueness
    (isLeviCivitaConnection_deSitterConnection d c) hY u

/-- Equality of the `(1, 3)` curvature tensors of `(deSitterMetric d c).leviCivitaConnection` and
`deSitterConnection d c`. -/
theorem curvatureTensor_leviCivitaConnection_deSitterMetric_eq (d : ℕ) (c : ℝ) :
    (deSitterMetric d c).leviCivitaConnection.curvatureTensor =
      (deSitterConnection d c).curvatureTensor := by
  ext p u v w
  rw [curvatureTensor_apply_constTangentSection, curvatureTensor_apply_constTangentSection]
  have hC (a : ℝ × EuclideanSpace ℝ (Fin d)) := contMDiff_constTangentSection d a
  refine CovariantDerivative.curvatureOperator_congr_covariantDerivative
    (deSitterMetric d c).leviCivitaConnection
    (fun {σ q} hσ ↦ ?_) ((hC _).mdifferentiable (by simp))
    (((deSitterConnection d c).contMDiff_apply (hC _) (hC _) p).mdifferentiableAt (by simp))
    (((deSitterConnection d c).contMDiff_apply (hC _) (hC _) p).mdifferentiableAt (by simp))
  ext z
  exact leviCivitaConnection_deSitterMetric_eq d c hσ z

private theorem flatDeriv_deSitterChristoffel_const (d : ℕ) (c : ℝ)
    (p u v w : ℝ × EuclideanSpace ℝ (Fin d)) :
    deSitterModelEquiv d p
        (deSitterFlatConnection d
          (fun q ↦ deSitterChristoffel d c q
            (constTangentSection d w q) (constTangentSection d v q))
          p ((deSitterModelEquiv d p).symm u)) =
      (2 * c ^ 2 * u.1 * Real.exp (2 * c * p.1) * inner ℝ v.2 w.2, 0) := by
  rw [deSitterFlatConnection_apply, ContinuousLinearEquiv.apply_symm_apply]
  have hfun : (fun q ↦ deSitterModelEquiv d q
      (deSitterChristoffel d c q (constTangentSection d w q) (constTangentSection d v q))) =
      fun q ↦ (c * Real.exp (2 * c * q.1) * inner ℝ v.2 w.2, c • (v.1 • w.2 + w.1 • v.2)) := by
    funext q
    rw [deSitterChristoffel_apply]
    simp [constTangentSection]
  rw [hfun]
  have hd_lin : HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ 2 * c * q.1)
      ((2 * c) • fstCLM d) p := by
    simpa [fstCLM] using (fstCLM d).hasFDerivAt.const_mul (2 * c)
  have hd_exp : HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ Real.exp (2 * c * q.1))
      (Real.exp (2 * c * p.1) • ((2 * c) • fstCLM d)) p := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (2 * c * p.1)).comp_hasFDerivAt p hd_lin
  have hd1 : HasFDerivAt
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ c * Real.exp (2 * c * q.1) * inner ℝ v.2 w.2)
      ((c * inner ℝ v.2 w.2) • (Real.exp (2 * c * p.1) • ((2 * c) • fstCLM d))) p := by
    have heq : (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        c * Real.exp (2 * c * q.1) * inner ℝ v.2 w.2) =
        fun q ↦ (c * inner ℝ v.2 w.2) * Real.exp (2 * c * q.1) := by
      funext q; ring
    rw [heq]
    exact hd_exp.const_mul (c * inner ℝ v.2 w.2)
  have hd2 : HasFDerivAt (fun _ : ℝ × EuclideanSpace ℝ (Fin d) ↦ c • (v.1 • w.2 + w.1 • v.2))
      (0 : (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin d)) p :=
    hasFDerivAt_const _ p
  rw [(hd1.prodMk hd2).fderiv]
  ext : 1
  · simp only [ContinuousLinearMap.prod_apply, smul_apply, fstCLM,
      ContinuousLinearMap.coe_fst', smul_eq_mul]
    ring
  · simp

/-- **Constant-curvature formula for `deSitterMetric d c`**: for every spatial dimension `d : ℕ`
and Hubble parameter `c : ℝ`, the Levi-Civita curvature tensor satisfies
$R_p(u, v) w = c^2 (g_p(v, w) u - g_p(u, w) v)$ (constant sectional curvature $+c^2$ in Lee's sign
convention). -/
theorem curvatureTensor_deSitterMetric (d : ℕ) (c : ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin d))
    (u v w : TangentSpace 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) p) :
    (deSitterMetric d c).leviCivitaConnection.curvatureTensor p u v w =
      c ^ 2 • (deSitterMetric d c p v w • u - deSitterMetric d c p u w • v) := by
  let u' := deSitterModelEquiv d p u
  let v' := deSitterModelEquiv d p v
  let w' := deSitterModelEquiv d p w
  have hC (a : ℝ × EuclideanSpace ℝ (Fin d)) := contMDiff_constTangentSection d a
  have hCd (a : ℝ × EuclideanSpace ℝ (Fin d)) := (hC a p).mdifferentiableAt (by simp)
  have hpar_mdiff (a : ℝ × EuclideanSpace ℝ (Fin d)) :
      MDifferentiableAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d))
        𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)).tangent
        (fun q ↦ (⟨q, deSitterFlatConnection d (constTangentSection d w') q
          (constTangentSection d a q)⟩ :
            TangentBundle 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d))
              (ℝ × EuclideanSpace ℝ (Fin d)))) p :=
    (((deSitterFlatConnection d).contMDiff_apply (hC a) (hC w') p).mdifferentiableAt (by simp))
  have hA (a : ℝ × EuclideanSpace ℝ (Fin d)) :=
    (contMDiff_deSitterChristoffel_apply d c (hC w') (hC a) p).mdifferentiableAt (by simp)
  rw [curvatureTensor_leviCivitaConnection_deSitterMetric_eq]
  apply (deSitterModelEquiv d p).injective
  conv_lhs =>
    rw [curvatureTensor_apply_constTangentSection, deSitterConnection_def,
      curvatureOperator_addOneForm_of_torsion_eq_zero (deSitterFlatConnection d)
        (torsion_deSitterFlatConnection d) (deSitterChristoffel d c)
        (hCd u') (hCd v') (hpar_mdiff u') (hpar_mdiff v') (hA u') (hA v')]
  have hcurv0 : curvatureOperator (deSitterFlatConnection d)
      (constTangentSection d u') (constTangentSection d v') (constTangentSection d w') p = 0 := by
    rw [← (deSitterFlatConnection d).curvatureTensor_apply p (hC u') (hC v') (hC w'),
      curvatureTensor_deSitterFlatConnection]
    rfl
  have hflatC (a b : ℝ × EuclideanSpace ℝ (Fin d)) :
      deSitterFlatConnection d (constTangentSection d a) p (constTangentSection d b p) = 0 := by
    change deSitterFlatConnection d (fun q ↦ (deSitterModelEquiv d q).symm a) p _ = 0
    rw [deSitterFlatConnection_const, zero_apply]
  rw [hcurv0, hflatC w' u', hflatC w' v', hflatC v' u', hflatC u' v']
  simp only [map_zero, zero_apply, sub_zero, zero_add, map_add, map_sub, map_smul]
  have hu_symm : constTangentSection d u' p = (deSitterModelEquiv d p).symm u' := rfl
  have hv_symm : constTangentSection d v' p = (deSitterModelEquiv d p).symm v' := rfl
  have hcw : deSitterModelEquiv d p (constTangentSection d w' p) = w' :=
    (deSitterModelEquiv d p).apply_symm_apply w'
  have hiter (a b : ℝ × EuclideanSpace ℝ (Fin d)) :
      deSitterModelEquiv d p
        (deSitterChristoffel d c p
          (deSitterChristoffel d c p (constTangentSection d w' p)
            ((deSitterModelEquiv d p).symm b))
          ((deSitterModelEquiv d p).symm a)) =
      (c * Real.exp (2 * c * p.1) *
          inner ℝ a.2 (c • (b.1 • w'.2 + w'.1 • b.2)),
        c • (a.1 • (c • (b.1 • w'.2 + w'.1 • b.2)) +
          (c * Real.exp (2 * c * p.1) * inner ℝ b.2 w'.2) • a.2)) := by
    rw [deSitterChristoffel_apply, deSitterChristoffel_apply]
    simp [hcw]
  rw [hu_symm, hv_symm, flatDeriv_deSitterChristoffel_const, flatDeriv_deSitterChristoffel_const,
    hiter u' v', hiter v' u', deSitterMetric_apply, deSitterMetric_apply]
  ext : 1
  · simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul, inner_smul_right,
      inner_add_right, real_inner_comm v'.2 u'.2, u', v', w']
    ring
  · simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, sub_self, zero_add, u', v', w']
    module

/-- **Einstein Ricci tensor formula for `deSitterMetric d c`**: for every spatial dimension `d : ℕ`
and Hubble parameter `c : ℝ`,
$\mathrm{Ric}_p(v, w) = d\, c^2\, g_p(v, w)$. -/
theorem ricciTensor_deSitterMetric (d : ℕ) (c : ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin d))
    (v w : TangentSpace 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) p) :
    (deSitterMetric d c).leviCivitaConnection.ricciTensor p v w =
      (d : ℝ) * c ^ 2 * deSitterMetric d c p v w := by
  have hric :=
    (deSitterMetric d c).leviCivitaConnection.ricciTensor_eq_of_curvatureTensor_eq_smul_sub
      p (c ^ 2 • (deSitterMetric d c p).toBilinForm) fun u v' w' ↦ by
        rw [curvatureTensor_deSitterMetric]
        simp only [LinearMap.smul_apply, ContinuousLinearMap.toBilinForm_apply, smul_sub,
          smul_smul, smul_eq_mul]
  have happ := congrArg (fun L : TangentSpace 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) p →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) p →ₗ[ℝ] ℝ ↦ L v w) hric
  simp only [TauCeti.finrank_tangentSpace, finrank_deSitterSpace, Nat.cast_add, Nat.cast_one,
    add_sub_cancel_right, LinearMap.smul_apply, ContinuousLinearMap.toBilinForm_apply,
    smul_eq_mul] at happ
  rw [happ]
  ring

/-- **Constant scalar curvature of `deSitterMetric d c`**:
$R_{\mathrm{scal}}(p) = (d + 1)\, d\, c^2$. -/
theorem scalarCurvature_deSitterMetric (d : ℕ) (c : ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    (deSitterMetric d c).scalarCurvature (deSitterMetric d c).leviCivitaConnection p =
      ((d : ℝ) + 1) * (d : ℝ) * c ^ 2 := by
  rw [ContMDiffNondegenerateMetric.scalarCurvature_def]
  have hric : (deSitterMetric d c).leviCivitaConnection.ricciTensor p =
      ((d : ℝ) * c ^ 2) • (deSitterMetric d c p).toBilinForm := by
    ext v w
    exact ricciTensor_deSitterMetric d c p v w
  rw [hric, LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_self,
    TauCeti.finrank_tangentSpace, finrank_deSitterSpace, Nat.cast_add, Nat.cast_one]
  ring

end ConnectionAndCurvature

/-! ### 3. Canonical `LCSBaseStructure` and `LCSStructure` on Flat-Sliced de Sitter Spacetime -/

section DeSitterLCS

/-- The unit timelike coordinate vector field $\xi = (1, 0)$ on `ℝ × EuclideanSpace ℝ (Fin d)`. -/
def deSitterXi (d : ℕ) :
    Π p : ℝ × EuclideanSpace ℝ (Fin d),
      TangentSpace 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) p :=
  fun p ↦ (deSitterModelEquiv d p).symm ((1 : ℝ), 0)

/-- Unfolding lemma for `deSitterXi`. -/
theorem deSitterXi_def (d : ℕ) :
    deSitterXi d = fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      (deSitterModelEquiv d p).symm ((1 : ℝ), 0) := by
  unfold deSitterXi; rfl

/-- Pointwise evaluation of `deSitterXi` in the model vector space. -/
@[simp, grind =]
theorem deSitterXi_apply (d : ℕ) (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    deSitterModelEquiv d p (deSitterXi d p) = ((1 : ℝ), 0) := by
  rw [deSitterXi_def]
  exact (deSitterModelEquiv d p).apply_symm_apply _

/-- Smoothness of `deSitterXi d` as a tangent-bundle section. -/
theorem contMDiff_deSitterXi (d : ℕ) :
    ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d))
      𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)).tangent ∞
      (fun p ↦ (⟨p, deSitterXi d p⟩ :
        TangentBundle 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d))
          (ℝ × EuclideanSpace ℝ (Fin d)))) := by
  rw [deSitterXi_def]
  exact contMDiff_constTangentSection d ((1 : ℝ), 0)

/-- Levi-Civita covariant derivative of `deSitterXi d`:
$\nabla_u \xi = (0, c \cdot u_2)$. -/
theorem leviCivitaConnection_deSitterXi (d : ℕ) (c : ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin d))
    (u : TangentSpace 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) p) :
    deSitterModelEquiv d p ((deSitterMetric d c).leviCivitaConnection (deSitterXi d) p u) =
      (0, c • (deSitterModelEquiv d p u).2) := by
  have hd := (contMDiff_deSitterXi d p).mdifferentiableAt (by simp)
  rw [leviCivitaConnection_deSitterMetric_eq d c hd u, deSitterConnection_apply, map_add]
  have hflat : deSitterFlatConnection d (deSitterXi d) p u = 0 := by
    rw [deSitterXi_def, deSitterFlatConnection_const, zero_apply]
  rw [hflat, map_zero, zero_add, deSitterChristoffel_apply, deSitterXi_apply]
  simp

/-- Canonical `LCSBaseStructure` on `(ℝ × EuclideanSpace ℝ (Fin d), deSitterMetric d c)` for any
nonzero Hubble parameter `hc : c ≠ 0`, with characteristic vector field $\xi = (1, 0)$ and constant
concircular scalar $\alpha \equiv c$. -/
def deSitterLCSBase (d : ℕ) {c : ℝ} (hc : c ≠ 0) :
    LCSBaseStructure (deSitterMetric d c) where
  ξ := deSitterXi d
  contMDiff_ξ := contMDiff_deSitterXi d
  metric_ξ_self p := by
    rw [deSitterMetric_apply, deSitterXi_apply]
    simp
  α := fun _ ↦ c
  contMDiff_α := contMDiff_const
  α_ne_zero _ := hc
  covDeriv_ξ p u := by
    apply (deSitterModelEquiv d p).injective
    rw [leviCivitaConnection_deSitterXi, map_smul, map_add, map_smul, deSitterXi_apply,
      deSitterMetric_apply, deSitterXi_apply]
    ext : 1 <;> simp
  mvfderiv_α p u := by
    rw [mvfderiv_const, zero_apply, zero_apply, neg_zero, zero_mul]

/-- Characteristic vector field of `deSitterLCSBase d hc`. -/
@[simp, grind =]
theorem deSitterLCSBase_ξ (d : ℕ) {c : ℝ} (hc : c ≠ 0) :
    (deSitterLCSBase d hc).ξ = deSitterXi d := by
  unfold deSitterLCSBase; rfl

/-- Concircular scalar function of `deSitterLCSBase d hc`. -/
@[simp, grind =]
theorem deSitterLCSBase_α (d : ℕ) {c : ℝ} (hc : c ≠ 0)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    (deSitterLCSBase d hc).α p = c := by
  unfold deSitterLCSBase; rfl

/-- Evaluation of the $1$-form $\eta$ of `deSitterLCSBase d hc`: $\eta_p(u) = -u_1$. -/
@[simp, grind =]
theorem deSitterLCSBase_η_apply (d : ℕ) {c : ℝ} (hc : c ≠ 0)
    (p : ℝ × EuclideanSpace ℝ (Fin d))
    (u : TangentSpace 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) p) :
    (deSitterLCSBase d hc).η p u = -(deSitterModelEquiv d p u).1 := by
  rw [LCSBaseStructure.η_apply, deSitterLCSBase_ξ, deSitterMetric_apply, deSitterXi_apply]
  simp

/-- Evaluation of the $(1, 1)$ structure tensor $\phi$ of `deSitterLCSBase d hc`:
$\phi_p(u) = (0, u_2)$ (projection onto the spatial slice). -/
@[simp, grind =]
theorem deSitterLCSBase_φ_apply (d : ℕ) {c : ℝ} (hc : c ≠ 0)
    (p : ℝ × EuclideanSpace ℝ (Fin d))
    (u : TangentSpace 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) p) :
    deSitterModelEquiv d p ((deSitterLCSBase d hc).φ p u) =
      (0, (deSitterModelEquiv d p u).2) := by
  rw [LCSBaseStructure.φ_apply, deSitterLCSBase_η_apply, deSitterLCSBase_ξ, map_add, map_smul,
    deSitterXi_apply]
  ext : 1 <;> simp

/-- Vanishing of $\rho = -(\xi \alpha)$ on `deSitterLCSBase d hc`. -/
@[simp, grind =]
theorem deSitterLCSBase_ρ (d : ℕ) {c : ℝ} (hc : c ≠ 0)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    (deSitterLCSBase d hc).ρ p = 0 := by
  have hα : (deSitterLCSBase d hc).α = fun _ ↦ c := funext (deSitterLCSBase_α d hc)
  rw [LCSBaseStructure.ρ_def, hα, mvfderiv_const, zero_apply, neg_zero]

/-- Vanishing of $\beta = -(\xi \rho)$ on `deSitterLCSBase d hc`. -/
@[simp, grind =]
theorem deSitterLCSBase_β (d : ℕ) {c : ℝ} (hc : c ≠ 0)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    (deSitterLCSBase d hc).β p = 0 := by
  have hρ : (deSitterLCSBase d hc).ρ = fun _ ↦ 0 := funext (deSitterLCSBase_ρ d hc)
  rw [LCSBaseStructure.β_def, hρ, mvfderiv_const, zero_apply, neg_zero]

/-- At Hubble parameter $c = 1$, `deSitterLCSBase d one_ne_zero` is LP-Sasakian
($\alpha \equiv 1$). -/
theorem isLPSasakian_deSitterLCSBase (d : ℕ) :
    (deSitterLCSBase d (one_ne_zero : (1 : ℝ) ≠ 0)).IsLPSasakian := by
  rw [LCSBaseStructure.isLPSasakian_iff]
  intro p
  exact deSitterLCSBase_α d one_ne_zero p

/-- Ricci tensor of the canonical quarter-symmetric metric connection on `deSitterLCSBase d hc`:
$\overline{S}_p(v, w) = (d c^2 + (1 - 2 d) c + d - 1) g_p(v, w) +
(1 - c)(d - 1) \eta_p(v)\eta_p(w)$. -/
theorem ricciTensor_qsmcConnection_deSitterLCSBase (d : ℕ) {c : ℝ} (hc : c ≠ 0)
    (p : ℝ × EuclideanSpace ℝ (Fin d))
    (v w : TangentSpace 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) p) :
    (deSitterLCSBase d hc).qsmcConnection.ricciTensor p v w =
      ((d : ℝ) * c ^ 2 + (1 - 2 * (d : ℝ)) * c + (d : ℝ) - 1) * deSitterMetric d c p v w +
        (1 - c) * ((d : ℝ) - 1) * (deSitterLCSBase d hc).η p v *
          (deSitterLCSBase d hc).η p w := by
  rw [(deSitterLCSBase d hc).ricciTensor_qsmcConnection_eq p v w,
    ricciTensor_deSitterMetric, finrank_deSitterSpace, Nat.cast_add, Nat.cast_one,
    deSitterLCSBase_α]
  ring

/-- Canonical $(LCS)_{d+1}$-manifold structure on
`(ℝ × EuclideanSpace ℝ (Fin d), deSitterMetric d c)` for every spatial dimension $d \ge 2$ (total
dimension $d + 1 > 2$) and $c \neq 0$. -/
def deSitterLCS {d : ℕ} (hd : 2 ≤ d) {c : ℝ} (hc : c ≠ 0) :
    LCSStructure (deSitterMetric d c) where
  toLCSBaseStructure := deSitterLCSBase d hc
  isLorentzian := by
    rw [finrank_deSitterSpace, Nat.add_sub_cancel]
    exact isLorentzianMetric_deSitterMetric d c
  two_lt_dim := by
    rw [finrank_deSitterSpace]
    omega

/-- Underlying `LCSBaseStructure` of `deSitterLCS hd hc`. -/
@[simp, grind =]
theorem deSitterLCS_toLCSBaseStructure {d : ℕ} (hd : 2 ≤ d) {c : ℝ} (hc : c ≠ 0) :
    (deSitterLCS hd hc).toLCSBaseStructure = deSitterLCSBase d hc := by
  unfold deSitterLCS; rfl

end DeSitterLCS

/-! ### 4. Totally Geodesic Isometric Slice Immersions `deSitterSliceMap` -/

section SliceSubmanifolds

private def euclideanSliceCLM {k d : ℕ} (hkd : k ≤ d) :
    EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ∑ i : Fin k, (EuclideanSpace.proj i).smulRight
    (EuclideanSpace.basisFun (Fin d) ℝ (Fin.castLE hkd i))

private lemma euclideanSliceCLM_apply_coord {k d : ℕ} (hkd : k ≤ d)
    (y : EuclideanSpace ℝ (Fin k)) (j : Fin d) :
    euclideanSliceCLM hkd y j =
      if hj : (j : ℕ) < k then y ⟨j, hj⟩ else 0 := by
  let bd := EuclideanSpace.basisFun (Fin d) ℝ
  have hsum : euclideanSliceCLM hkd y = ∑ i : Fin k, y i • bd (Fin.castLE hkd i) := by
    simp [euclideanSliceCLM, bd, sum_apply, EuclideanSpace.proj]
  have hinner : ∀ z : EuclideanSpace ℝ (Fin d), z j = inner ℝ (bd j) z := fun z ↦ by
    rw [← bd.repr_apply_apply, EuclideanSpace.basisFun_repr]
  rw [hinner, hsum, inner_sum]
  simp only [inner_smul_right, orthonormal_iff_ite.mp bd.orthonormal, mul_ite, mul_one, mul_zero]
  split_ifs with hj
  · rw [Finset.sum_eq_single ⟨j, hj⟩]
    · have hcast : Fin.castLE hkd ⟨j, hj⟩ = j := Fin.ext rfl
      rw [hcast]
      simp
    · intro i _ hne
      have hcast : j ≠ Fin.castLE hkd i := fun heq ↦ hne (Fin.ext (congrArg Fin.val heq).symm)
      simp [hcast]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hcast : j ≠ Fin.castLE hkd i := by
      intro heq
      have hlt : (j : ℕ) < k := heq.symm ▸ i.isLt
      exact hj hlt
    simp [hcast]

private lemma inner_euclideanSliceCLM {k d : ℕ} (hkd : k ≤ d)
    (u v : EuclideanSpace ℝ (Fin k)) :
    inner ℝ (euclideanSliceCLM hkd u) (euclideanSliceCLM hkd v) = inner ℝ u v := by
  let bd := EuclideanSpace.basisFun (Fin d) ℝ
  let bk := EuclideanSpace.basisFun (Fin k) ℝ
  have hortho_d (i₁ i₂ : Fin k) :
      inner ℝ (bd (Fin.castLE hkd i₁)) (bd (Fin.castLE hkd i₂)) =
        if i₁ = i₂ then 1 else 0 := by
    rw [orthonormal_iff_ite.mp bd.orthonormal]
    simp [Fin.ext_iff]
  have hu : euclideanSliceCLM hkd u = ∑ i : Fin k, u i • bd (Fin.castLE hkd i) := by
    simp [euclideanSliceCLM, bd, sum_apply, EuclideanSpace.proj]
  have hv : euclideanSliceCLM hkd v = ∑ i : Fin k, v i • bd (Fin.castLE hkd i) := by
    simp [euclideanSliceCLM, bd, sum_apply, EuclideanSpace.proj]
  have huk : u = ∑ i : Fin k, u i • bk i := by
    simpa [bk, EuclideanSpace.basisFun_repr] using (bk.sum_repr u).symm
  have hvk : v = ∑ i : Fin k, v i • bk i := by
    simpa [bk, EuclideanSpace.basisFun_repr] using (bk.sum_repr v).symm
  rw [hu, hv, sum_inner]
  conv_rhs => rw [huk, hvk, sum_inner]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [inner_sum, inner_sum]
  refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
  simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real, hortho_d,
    orthonormal_iff_ite.mp bk.orthonormal]

private lemma inner_euclideanSliceCLM_basisFun_eq_zero {k d : ℕ} (hkd : k < d)
    (u : EuclideanSpace ℝ (Fin k)) :
    inner ℝ (euclideanSliceCLM hkd.le u) (EuclideanSpace.basisFun (Fin d) ℝ ⟨k, hkd⟩) = 0 := by
  let bd := EuclideanSpace.basisFun (Fin d) ℝ
  have hu : euclideanSliceCLM hkd.le u = ∑ i : Fin k, u i • bd (Fin.castLE hkd.le i) := by
    simp [euclideanSliceCLM, bd, sum_apply, EuclideanSpace.proj]
  rw [hu, sum_inner]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [inner_smul_left, orthonormal_iff_ite.mp bd.orthonormal]
  have hne : Fin.castLE hkd.le i ≠ ⟨k, hkd⟩ := by
    intro heq
    have hval : (i : ℕ) = k := congrArg Fin.val heq
    exact i.isLt.ne hval
  simp [hne]

/-- The continuous linear isometric slice inclusion
`(ℝ × EuclideanSpace ℝ (Fin k)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin d))` for `k < d`, preserving the
time coordinate and extending spatial vectors by zero in coordinates `≥ k`. -/
def deSitterSliceMap {k d : ℕ} (hkd : k < d) :
    (ℝ × EuclideanSpace ℝ (Fin k)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin d)) :=
  ContinuousLinearMap.prodMap (ContinuousLinearMap.id ℝ ℝ) (euclideanSliceCLM hkd.le)

/-- First component of `deSitterSliceMap hkd p`. -/
@[simp, grind =]
theorem deSitterSliceMap_fst {k d : ℕ} (hkd : k < d) (p : ℝ × EuclideanSpace ℝ (Fin k)) :
    (deSitterSliceMap hkd p).1 = p.1 := by
  unfold deSitterSliceMap; rfl

/-- Spatial coordinate evaluation of `deSitterSliceMap hkd p`: agrees with `p.2` on indices `< k`
and vanishes on indices `≥ k`. -/
theorem deSitterSliceMap_snd_apply {k d : ℕ} (hkd : k < d)
    (p : ℝ × EuclideanSpace ℝ (Fin k)) (j : Fin d) :
    (deSitterSliceMap hkd p).2 j = if hj : (j : ℕ) < k then p.2 ⟨j, hj⟩ else 0 := by
  unfold deSitterSliceMap
  exact euclideanSliceCLM_apply_coord hkd.le p.2 j

/-- Spatial inner-product preservation under `deSitterSliceMap hkd`. -/
@[simp, grind =]
theorem inner_deSitterSliceMap_snd {k d : ℕ} (hkd : k < d)
    (u v : ℝ × EuclideanSpace ℝ (Fin k)) :
    inner ℝ (deSitterSliceMap hkd u).2 (deSitterSliceMap hkd v).2 = inner ℝ u.2 v.2 := by
  unfold deSitterSliceMap
  exact inner_euclideanSliceCLM hkd.le u.2 v.2

/-- On `k = 0`, `deSitterSliceMap h0d` embeds the 1-dimensional worldline `(t, 0) ↦ (t, 0)`. -/
@[simp, grind =]
theorem deSitterSliceMap_zero_apply {d : ℕ} (h0d : 0 < d)
    (p : ℝ × EuclideanSpace ℝ (Fin 0)) :
    deSitterSliceMap h0d p = (p.1, 0) := by
  ext : 1
  · exact deSitterSliceMap_fst h0d p
  · ext j
    rw [deSitterSliceMap_snd_apply]
    simp

/-- Manifold differential of the continuous linear map `deSitterSliceMap hkd` equals
`deSitterSliceMap hkd` (transported across `deSitterModelEquiv`) at every point `p`. -/
theorem mfderiv_deSitterSliceMap_apply {k d : ℕ} (hkd : k < d)
    (p : ℝ × EuclideanSpace ℝ (Fin k))
    (u : TangentSpace 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin k)) p) :
    deSitterModelEquiv d (deSitterSliceMap hkd p)
        (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d))
          (deSitterSliceMap hkd) p u) =
      deSitterSliceMap hkd (deSitterModelEquiv k p u) := by
  rw [mfderiv_eq_fderiv, (deSitterSliceMap hkd).fderiv]
  rfl

/-- Manifold differential of `deSitterSliceMap hkd` at `p`. -/
@[grind =]
theorem mfderiv_deSitterSliceMap {k d : ℕ} (hkd : k < d)
    (p : ℝ × EuclideanSpace ℝ (Fin k)) :
    mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d))
      (deSitterSliceMap hkd) p =
      (deSitterModelEquiv d (deSitterSliceMap hkd p)).symm.toContinuousLinearMap.comp
        ((deSitterSliceMap hkd).comp (deSitterModelEquiv k p).toContinuousLinearMap) := by
  ext u
  apply (deSitterModelEquiv d (deSitterSliceMap hkd p)).injective
  rw [mfderiv_deSitterSliceMap_apply]
  simp

/-- `deSitterChristoffel` commutes with the differential of `deSitterSliceMap hkd`. -/
theorem deSitterSliceMap_deSitterChristoffel {k d : ℕ} (hkd : k < d) (c : ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin k))
    (y u : TangentSpace 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin k)) p) :
    deSitterChristoffel d c (deSitterSliceMap hkd p)
        (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d))
          (deSitterSliceMap hkd) p y)
        (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d))
          (deSitterSliceMap hkd) p u) =
      mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d))
        (deSitterSliceMap hkd) p (deSitterChristoffel k c p y u) := by
  apply (deSitterModelEquiv d (deSitterSliceMap hkd p)).injective
  rw [deSitterChristoffel_apply,
    mfderiv_deSitterSliceMap_apply hkd p (deSitterChristoffel k c p y u),
    deSitterChristoffel_apply,
    mfderiv_deSitterSliceMap_apply hkd p u,
    mfderiv_deSitterSliceMap_apply hkd p y,
    deSitterSliceMap_fst, inner_deSitterSliceMap_snd]
  unfold deSitterSliceMap
  ext : 1
  · rfl
  · change c • ((deSitterModelEquiv k p u).1 •
          euclideanSliceCLM hkd.le (deSitterModelEquiv k p y).2 +
        (deSitterModelEquiv k p y).1 •
          euclideanSliceCLM hkd.le (deSitterModelEquiv k p u).2) =
      euclideanSliceCLM hkd.le
        (c • ((deSitterModelEquiv k p u).1 • (deSitterModelEquiv k p y).2 +
          (deSitterModelEquiv k p y).1 • (deSitterModelEquiv k p u).2))
    simp only [map_smul, map_add]

/-- For every `k < d` and `c : ℝ`, `deSitterSliceMap hkd` embeds `deSitterMetric k c` as a smooth
`SemiRiemannianSubmanifold` of `deSitterMetric d c`. -/
theorem semiRiemannianSubmanifold_deSitterSlice {k d : ℕ} (hkd : k < d) (c : ℝ) :
    SemiRiemannianSubmanifold (deSitterMetric d c) (deSitterMetric k c) (deSitterSliceMap hkd) where
  contMDiff_ι := (deSitterSliceMap hkd).contDiff.contMDiff
  metric_pullback p u v := by
    rw [deSitterMetric_apply, deSitterMetric_apply, mfderiv_deSitterSliceMap_apply,
      mfderiv_deSitterSliceMap_apply, deSitterSliceMap_fst, deSitterSliceMap_fst,
      deSitterSliceMap_fst, inner_deSitterSliceMap_snd]
  dim_lt := by
    rw [finrank_deSitterSpace, finrank_deSitterSpace]
    omega

/-- Every slice immersion `semiRiemannianSubmanifold_deSitterSlice hkd c` is **totally geodesic**
($h \equiv 0$). -/
theorem isTotallyGeodesic_deSitterSlice {k d : ℕ} (hkd : k < d) (c : ℝ) :
    (semiRiemannianSubmanifold_deSitterSlice hkd c).IsTotallyGeodesic := by
  let S := semiRiemannianSubmanifold_deSitterSlice hkd c
  intro p u v
  let v' := deSitterModelEquiv k p v
  let V := constTangentSection k v'
  have hVp : V p = v := (deSitterModelEquiv k p).symm_apply_apply v
  have hV := (contMDiff_constTangentSection k v' p).mdifferentiableAt (by simp)
  let W := constTangentSection d (deSitterSliceMap hkd v')
  have hW := (contMDiff_constTangentSection d (deSitterSliceMap hkd v')
    (deSitterSliceMap hkd p)).mdifferentiableAt (by simp)
  have hpush : S.pushforward V = fun q ↦ W (S.smoothMap q) := funext fun q ↦ by
    apply (deSitterModelEquiv d (deSitterSliceMap hkd q)).injective
    change deSitterModelEquiv d (deSitterSliceMap hkd q)
        (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d))
          (deSitterSliceMap hkd) q (V q)) =
      deSitterModelEquiv d (deSitterSliceMap hkd q) (W (deSitterSliceMap hkd q))
    rw [mfderiv_deSitterSliceMap_apply]
    simp [V, W, constTangentSection]
  rw [← hVp, S.secondFundForm_def p, ← S.normProj_ambientCovDeriv_eq_secondFundFormOf _ hV u]
  change S.normProj p
      (((deSitterMetric d c).leviCivitaConnection.pullback
        𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin k)) S.smoothMap) (S.pushforward V) p u) = 0
  rw [hpush, CovariantDerivative.pullback_comp_apply _ S.smoothMap (S.mdifferentiableAt p) hW u]
  have hcov : (deSitterMetric d c).leviCivitaConnection W (deSitterSliceMap hkd p)
      (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d))
        S.smoothMap p u) =
      mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d))
        (deSitterSliceMap hkd) p (deSitterChristoffel k c p v u) := by
    have hmfd : mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d))
        S.smoothMap p u =
        mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d))
          (deSitterSliceMap hkd) p u := rfl
    have hWp : constTangentSection d (deSitterSliceMap hkd v') (deSitterSliceMap hkd p) =
        mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d))
          (deSitterSliceMap hkd) p v := by
      apply (deSitterModelEquiv d (deSitterSliceMap hkd p)).injective
      rw [mfderiv_deSitterSliceMap_apply]
      exact (deSitterModelEquiv d (deSitterSliceMap hkd p)).apply_symm_apply _
    rw [hmfd, leviCivitaConnection_deSitterMetric_eq d c hW, deSitterConnection_apply]
    have hflat : deSitterFlatConnection d W (deSitterSliceMap hkd p)
        (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d))
          (deSitterSliceMap hkd) p u) = 0 := by
      change deSitterFlatConnection d
        (fun r ↦ (deSitterModelEquiv d r).symm (deSitterSliceMap hkd v'))
        (deSitterSliceMap hkd p) _ = 0
      rw [deSitterFlatConnection_const, zero_apply]
    rw [hflat, zero_add, hWp]
    exact deSitterSliceMap_deSitterChristoffel hkd c p v u
  change S.normProj p
      ((deSitterMetric d c).leviCivitaConnection W (deSitterSliceMap hkd p)
        (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d))
          S.smoothMap p u)) = 0
  rw [hcov, S.normProj_mfderiv]

/-- Every slice immersion `semiRiemannianSubmanifold_deSitterSlice hkd c` is **minimal**
($H \equiv 0$). -/
theorem isMinimal_deSitterSlice {k d : ℕ} (hkd : k < d) (c : ℝ) :
    (semiRiemannianSubmanifold_deSitterSlice hkd c).IsMinimal :=
  (isTotallyGeodesic_deSitterSlice hkd c).isMinimal

/-- Every slice immersion `semiRiemannianSubmanifold_deSitterSlice hkd c` is **totally umbilical**.
-/
theorem isTotallyUmbilical_deSitterSlice {k d : ℕ} (hkd : k < d) (c : ℝ) :
    (semiRiemannianSubmanifold_deSitterSlice hkd c).IsTotallyUmbilical :=
  (isTotallyGeodesic_deSitterSlice hkd c).isTotallyUmbilical

/-- Explicit non-zero spacelike normal vector `(0, e_k)` to `deSitterSliceMap hkd` at `p`. -/
def deSitterSliceNormalVec {k d : ℕ} (hkd : k < d)
    (p : ℝ × EuclideanSpace ℝ (Fin k)) :
    TangentSpace 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) (deSitterSliceMap hkd p) :=
  (deSitterModelEquiv d (deSitterSliceMap hkd p)).symm
    ((0 : ℝ), EuclideanSpace.basisFun (Fin d) ℝ ⟨k, hkd⟩)

/-- `deSitterSliceNormalVec hkd p` lies in the normal subspace of
`semiRiemannianSubmanifold_deSitterSlice hkd c` at `p`. -/
theorem deSitterSliceNormalVec_mem_normalSubspace {k d : ℕ} (hkd : k < d) (c : ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin k)) :
    deSitterSliceNormalVec hkd p ∈
      (semiRiemannianSubmanifold_deSitterSlice hkd c).normalSubspace p := by
  rw [SemiRiemannianSubmanifold.mem_normalSubspace_iff]
  intro v
  rw [deSitterMetric_apply, mfderiv_deSitterSliceMap_apply]
  have hn : deSitterModelEquiv d (deSitterSliceMap hkd p) (deSitterSliceNormalVec hkd p) =
      ((0 : ℝ), EuclideanSpace.basisFun (Fin d) ℝ ⟨k, hkd⟩) := by
    unfold deSitterSliceNormalVec
    exact (deSitterModelEquiv d (deSitterSliceMap hkd p)).apply_symm_apply _
  have hsnd : (deSitterSliceMap hkd (deSitterModelEquiv k p v)).2 =
      euclideanSliceCLM hkd.le (deSitterModelEquiv k p v).2 := rfl
  rw [hn, hsnd, mul_zero, zero_add, inner_euclideanSliceCLM_basisFun_eq_zero, mul_zero]

/-- `deSitterSliceNormalVec hkd p` is strictly spacelike ($g(N, N) = e^{2 c t} > 0$) and hence
non-zero. -/
theorem deSitterMetric_deSitterSliceNormalVec_self {k d : ℕ} (hkd : k < d) (c : ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin k)) :
    deSitterMetric d c (deSitterSliceMap hkd p)
        (deSitterSliceNormalVec hkd p) (deSitterSliceNormalVec hkd p) =
      Real.exp (2 * c * p.1) := by
  rw [deSitterMetric_apply, deSitterSliceMap_fst]
  have hn : deSitterModelEquiv d (deSitterSliceMap hkd p) (deSitterSliceNormalVec hkd p) =
      ((0 : ℝ), EuclideanSpace.basisFun (Fin d) ℝ ⟨k, hkd⟩) := by
    unfold deSitterSliceNormalVec
    exact (deSitterModelEquiv d (deSitterSliceMap hkd p)).apply_symm_apply _
  rw [hn]
  have h1 : inner ℝ (EuclideanSpace.basisFun (Fin d) ℝ ⟨k, hkd⟩)
      (EuclideanSpace.basisFun (Fin d) ℝ ⟨k, hkd⟩) = 1 := by
    rw [orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal]
    simp
  simp only [neg_zero, zero_mul, zero_add, h1, mul_one]

/-- Differential of `deSitterSliceMap hkd` maps the submanifold characteristic vector field
`deSitterXi k` to the ambient characteristic vector field `deSitterXi d`. -/
@[simp, grind =]
theorem mfderiv_deSitterSliceMap_deSitterXi {k d : ℕ} (hkd : k < d)
    (p : ℝ × EuclideanSpace ℝ (Fin k)) :
    mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d))
        (deSitterSliceMap hkd) p (deSitterXi k p) =
      deSitterXi d (deSitterSliceMap hkd p) := by
  apply (deSitterModelEquiv d (deSitterSliceMap hkd p)).injective
  rw [mfderiv_deSitterSliceMap_apply, deSitterXi_apply, deSitterXi_apply]
  unfold deSitterSliceMap
  simp

/-- Model-space compatibility of `deSitterSliceMap hkd` with `deSitterXi`. -/
theorem deSitterSliceMap_deSitterXi {k d : ℕ} (hkd : k < d)
    (p : ℝ × EuclideanSpace ℝ (Fin k)) :
    deSitterSliceMap hkd (deSitterModelEquiv k p (deSitterXi k p)) =
      deSitterModelEquiv d (deSitterSliceMap hkd p)
        (deSitterXi d (deSitterSliceMap hkd p)) := by
  rw [← mfderiv_deSitterSliceMap_apply, mfderiv_deSitterSliceMap_deSitterXi]

/-- Compatibility of `deSitterSliceMap hkd` with the $1$-forms $\eta$ of `deSitterLCSBase`:
$\eta_d(\iota(p))(d\iota_p(u)) = \eta_k(p)(u)$. -/
@[grind =]
theorem deSitterSliceMap_η {k d : ℕ} (hkd : k < d) {c : ℝ} (hc : c ≠ 0)
    (p : ℝ × EuclideanSpace ℝ (Fin k))
    (u : TangentSpace 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin k)) p) :
    (deSitterLCSBase d hc).η (deSitterSliceMap hkd p)
        (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d))
          (deSitterSliceMap hkd) p u) =
      (deSitterLCSBase k hc).η p u := by
  rw [deSitterLCSBase_η_apply, deSitterLCSBase_η_apply, mfderiv_deSitterSliceMap_apply,
    deSitterSliceMap_fst]

/-- The differential of `deSitterSliceMap hkd` intertwines the $(1, 1)$ structure endomorphisms
$\phi$ of `deSitterLCSBase k hc` and `deSitterLCSBase d hc` (making every slice an invariant
submanifold). -/
@[simp, grind =]
theorem deSitterSliceMap_φ {k d : ℕ} (hkd : k < d) {c : ℝ} (hc : c ≠ 0)
    (p : ℝ × EuclideanSpace ℝ (Fin k))
    (u : TangentSpace 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin k)) p) :
    (deSitterLCSBase d hc).φ (deSitterSliceMap hkd p)
        (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d))
          (deSitterSliceMap hkd) p u) =
      mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d))
        (deSitterSliceMap hkd) p ((deSitterLCSBase k hc).φ p u) := by
  apply (deSitterModelEquiv d (deSitterSliceMap hkd p)).injective
  rw [deSitterLCSBase_φ_apply, mfderiv_deSitterSliceMap_apply, mfderiv_deSitterSliceMap_apply,
    deSitterLCSBase_φ_apply]
  unfold deSitterSliceMap
  rfl

/-- On the 1-dimensional timelike worldline slice (`k = 0 < d`), the ambient structure tensor $\phi$
vanishes identically on all pushed-forward tangent vectors (so the `k = 0` slice is simultaneously
invariant and anti-invariant). -/
@[grind =]
theorem deSitterSliceMap_φ_zero {d : ℕ} (h0d : 0 < d) {c : ℝ} (hc : c ≠ 0)
    (p : ℝ × EuclideanSpace ℝ (Fin 0))
    (u : TangentSpace 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 0)) p) :
    (deSitterLCSBase d hc).φ (deSitterSliceMap h0d p)
        (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 0)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d))
          (deSitterSliceMap h0d) p u) = 0 := by
  rw [deSitterSliceMap_φ h0d hc p u]
  have hφ0 : (deSitterLCSBase 0 hc).φ p u = 0 := by
    apply (deSitterModelEquiv 0 p).injective
    rw [deSitterLCSBase_φ_apply, map_zero]
    ext : 1
    · rfl
    · exact Subsingleton.elim _ _
  rw [hφ0, map_zero]

end SliceSubmanifolds

end Papers.arxiv_1707_06815
