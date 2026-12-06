module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anderson L. A. de Araujo, Abílio Lemos,
   Alexandre Miranda Alves, Kennedy Martins Pedroso, "Some results on Ricatti Equations, Floquet
   Theory and Applications", arXiv:1705.02373v1, https://arxiv.org/abs/1705.02373. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1705_02373.FloquetStability
public import Papers.arxiv_1705_02373.LinearizationStability
public import Papers.arxiv_1705_02373.PeriodicRiccatiSchauder

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo

/-!
# Seasonal Cholera–Phage ODE System, Linearization, and Monodromy Factorization

This module formalizes the mathematical setup of Section 5 of Araujo, Lemos, Alves, and Pedroso
(`arXiv:1705.02373v1`, lines 702–787): the 4D periodic cholera–phage system Eq. (25), the DFE
translation `\overline{S} = H - S` to Eq. (26), the `4 × 4` block-triangular linearization
Eq. (27), the `2 × 2` infected–vibrio subsystem Eq. (29), exact monodromy characteristic
polynomial factorization, block-triangular linear uniform asymptotic stability, and local ball
transfer for the nonlinear DFE system.

## Main declarations

* `Papers.arxiv_1705_02373.choleraDFE`, `Papers.arxiv_1705_02373.choleraField`: disease-free
  equilibrium `E₀ = (H, 0, 0, 0)` and vector field of Eq. (25).
* `Papers.arxiv_1705_02373.choleraTranslate`, `Papers.arxiv_1705_02373.choleraLinearMatrix`,
  `Papers.arxiv_1705_02373.choleraSubsystemMatrix`,
  `Papers.arxiv_1705_02373.choleraNonlinear`, `Papers.arxiv_1705_02373.choleraTranslatedField`:
  DFE shift `\overline{S} = H - S`, translated ODE Eq. (26), `4 × 4` linearization Eq. (27), and
  `2 × 2` subsystem Eq. (29).
* `Papers.arxiv_1705_02373.choleraLinearMatrix_monodromy_charpoly`: monodromy characteristic
  polynomial factorization into `(X - e^{-nT})(X - e^{-νT})` times the `2 × 2` block.

## Source correspondence

- Specification file: `arXiv:1705.02373v1` (`main.tex`, Section 5, lines 702–787).
- Equations (25)–(29): `choleraDFE`, `choleraField`, `choleraTranslate`, `choleraLinearMatrix`,
  `choleraSubsystemMatrix`, `choleraNonlinear`, `choleraTranslatedField`.

## Formalization notes

None.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Polynomial Real Set Topology
open scoped Matrix Matrix.Norms.Operator Topology

namespace Papers.arxiv_1705_02373

/-! ### 1. Cholera–Phage Model, DFE Translation, and Linear–Nonlinear Splitting -/

/-- The disease-free equilibrium `E₀ = (H, 0, 0, 0)` of the cholera–phage model. -/
noncomputable def choleraDFE (H : ℝ) : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![H, 0, 0, 0]

/-- Unfolded definition of `choleraDFE`. -/
theorem choleraDFE_def (H : ℝ) : choleraDFE H = WithLp.toLp 2 ![H, 0, 0, 0] := by rfl

/-- Coordinates of `choleraDFE`. -/
@[simp, grind =] theorem choleraDFE_apply_zero (H : ℝ) : choleraDFE H 0 = H := by rfl
@[simp, grind =] theorem choleraDFE_apply_one (H : ℝ) : choleraDFE H 1 = 0 := by rfl
@[simp, grind =] theorem choleraDFE_apply_two (H : ℝ) : choleraDFE H 2 = 0 := by rfl
@[simp, grind =] theorem choleraDFE_apply_three (H : ℝ) : choleraDFE H 3 = 0 := by rfl

/-- Vector field of the original 4D cholera–phage ODE Eq. (25) on `(S, I, B, P)`. -/
noncomputable def choleraField (H n r ν K Ktilde δ κ ξ : ℝ) (d e m : ℝ → ℝ) (t : ℝ)
    (X : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![
    n * (H - X 0) - d t * (X 2 / (K + X 2)) * X 0,
    d t * (X 2 / (K + X 2)) * X 0 - r * X 1,
    e t * X 1 - m t * X 2 - δ * (X 2 / (Ktilde + X 2)) * X 3,
    ξ * X 1 + κ * (X 2 / (Ktilde + X 2)) * X 3 - ν * X 3
  ]

/-- Unfolded definition of `choleraField`. -/
theorem choleraField_def (H n r ν K Ktilde δ κ ξ : ℝ) (d e m : ℝ → ℝ) (t : ℝ)
    (X : EuclideanSpace ℝ (Fin 4)) :
    choleraField H n r ν K Ktilde δ κ ξ d e m t X = WithLp.toLp 2 ![
      n * (H - X 0) - d t * (X 2 / (K + X 2)) * X 0,
      d t * (X 2 / (K + X 2)) * X 0 - r * X 1,
      e t * X 1 - m t * X 2 - δ * (X 2 / (Ktilde + X 2)) * X 3,
      ξ * X 1 + κ * (X 2 / (Ktilde + X 2)) * X 3 - ν * X 3
    ] := by rfl

/-- `E₀ = (H, 0, 0, 0)` is an equilibrium of Eq. (25) at all times `t`. -/
theorem choleraField_dfe (H n r ν K Ktilde δ κ ξ : ℝ) (d e m : ℝ → ℝ) (t : ℝ) :
    choleraField H n r ν K Ktilde δ κ ξ d e m t (choleraDFE H) = 0 := by
  ext i; fin_cases i <;> simp [choleraField_def]

/-- Involution translating between `(S, I, B, P)` and `(\overline{S}, I, B, P)` via
`\overline{S} = H - S`. -/
noncomputable def choleraTranslate (H : ℝ) (X : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![H - X 0, X 1, X 2, X 3]

/-- Unfolded definition of `choleraTranslate`. -/
theorem choleraTranslate_def (H : ℝ) (X : EuclideanSpace ℝ (Fin 4)) :
    choleraTranslate H X = WithLp.toLp 2 ![H - X 0, X 1, X 2, X 3] := by rfl

/-- `choleraTranslate H` is an involution. -/
@[simp, grind =] theorem choleraTranslate_invol (H : ℝ) (X : EuclideanSpace ℝ (Fin 4)) :
    choleraTranslate H (choleraTranslate H X) = X := by
  ext i; fin_cases i <;> simp [choleraTranslate_def]

/-- Distance from `E₀ = (H, 0, 0, 0)` equals the norm of the translated state. -/
theorem norm_choleraTranslate_eq_norm_sub_dfe (H : ℝ) (X : EuclideanSpace ℝ (Fin 4)) :
    ‖choleraTranslate H X‖ = ‖X - choleraDFE H‖ := by
  have hsq : ‖choleraTranslate H X‖ ^ 2 = ‖X - choleraDFE H‖ ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, choleraTranslate_def, choleraDFE_def]
    ring
  nlinarith [norm_nonneg (choleraTranslate H X), norm_nonneg (X - choleraDFE H)]

/-- The `4 × 4` periodic linearization matrix `A(t)` of Eq. (27) at the DFE. -/
noncomputable def choleraLinearMatrix (H n r ν K ξ : ℝ) (d e m : ℝ → ℝ) (t : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  !![-n, 0, d t * H / K, 0; 0, -r, d t * H / K, 0; 0, e t, -m t, 0; 0, ξ, 0, -ν]

/-- Unfolded definition of `choleraLinearMatrix`. -/
theorem choleraLinearMatrix_def (H n r ν K ξ : ℝ) (d e m : ℝ → ℝ) (t : ℝ) :
    choleraLinearMatrix H n r ν K ξ d e m t =
      !![-n, 0, d t * H / K, 0; 0, -r, d t * H / K, 0; 0, e t, -m t, 0; 0, ξ, 0, -ν] := by rfl

/-- Continuity of `d, e, m` transfers to `choleraLinearMatrix`. -/
theorem continuous_choleraLinearMatrix {H n r ν K ξ : ℝ} {d e m : ℝ → ℝ}
    (hd : Continuous d) (he : Continuous e) (hm : Continuous m) :
    Continuous (choleraLinearMatrix H n r ν K ξ d e m) := by
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp only [choleraLinearMatrix_def] <;> dsimp <;> fun_prop

/-- Periodicity of `d, e, m` transfers to `choleraLinearMatrix`. -/
theorem periodic_choleraLinearMatrix {H n r ν K ξ T : ℝ} {d e m : ℝ → ℝ}
    (hd : Function.Periodic d T) (he : Function.Periodic e T) (hm : Function.Periodic m T) :
    Function.Periodic (choleraLinearMatrix H n r ν K ξ d e m) T := fun t ↦ by
  ext i j; fin_cases i <;> fin_cases j <;> simp [choleraLinearMatrix_def, hd t, he t, hm t]

/-- The `2 × 2` infected–vibrio subsystem matrix Eq. (29) on `(I, B)`. -/
noncomputable def choleraSubsystemMatrix (H r K : ℝ) (d e m : ℝ → ℝ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  planarMatrix (fun _ ↦ -r) (fun s ↦ d s * H / K) e (fun s ↦ -m s) t

/-- Unfolded definition of `choleraSubsystemMatrix`. -/
theorem choleraSubsystemMatrix_def (H r K : ℝ) (d e m : ℝ → ℝ) (t : ℝ) :
    choleraSubsystemMatrix H r K d e m t =
      planarMatrix (fun _ ↦ -r) (fun s ↦ d s * H / K) e (fun s ↦ -m s) t := by rfl

/-- Continuity of `d, e, m` transfers to `choleraSubsystemMatrix`. -/
theorem continuous_choleraSubsystemMatrix {H r K : ℝ} {d e m : ℝ → ℝ}
    (hd : Continuous d) (he : Continuous e) (hm : Continuous m) :
    Continuous (choleraSubsystemMatrix H r K d e m) :=
  continuous_planarMatrix continuous_const ((hd.mul continuous_const).div_const K) he hm.neg

/-- Periodicity of `d, e, m` transfers to `choleraSubsystemMatrix`. -/
theorem periodic_choleraSubsystemMatrix {H r K T : ℝ} {d e m : ℝ → ℝ}
    (hd : Function.Periodic d T) (he : Function.Periodic e T) (hm : Function.Periodic m T) :
    Function.Periodic (choleraSubsystemMatrix H r K d e m) T :=
  periodic_planarMatrix (fun _ ↦ rfl) (fun s ↦ by simp [hd s]) he (fun s ↦ by simp [hm s])

/-- The nonlinear remainder `F(t, X)` in the DFE-centered system Eq. (26). -/
noncomputable def choleraNonlinear (H K Ktilde δ κ : ℝ) (d : ℝ → ℝ) (t : ℝ)
    (X : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![
    d t * X 2 * (H - X 0) / (K + X 2) - (d t * H / K) * X 2,
    d t * X 2 * (H - X 0) / (K + X 2) - (d t * H / K) * X 2,
    -δ * (X 2 / (Ktilde + X 2)) * X 3,
    κ * (X 2 / (Ktilde + X 2)) * X 3
  ]

/-- Unfolded definition of `choleraNonlinear`. -/
theorem choleraNonlinear_def (H K Ktilde δ κ : ℝ) (d : ℝ → ℝ) (t : ℝ)
    (X : EuclideanSpace ℝ (Fin 4)) :
    choleraNonlinear H K Ktilde δ κ d t X = WithLp.toLp 2 ![
      d t * X 2 * (H - X 0) / (K + X 2) - (d t * H / K) * X 2,
      d t * X 2 * (H - X 0) / (K + X 2) - (d t * H / K) * X 2,
      -δ * (X 2 / (Ktilde + X 2)) * X 3,
      κ * (X 2 / (Ktilde + X 2)) * X 3
    ] := by rfl

/-- The DFE-translated cholera vector field `\dot{X} = A(t) X + F(t, X)` of Eq. (26). -/
noncomputable def choleraTranslatedField (H n r ν K Ktilde δ κ : ℝ) (d e m : ℝ → ℝ)
    (ξ : ℝ) (t : ℝ) (X : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  linearField (choleraLinearMatrix H n r ν K ξ d e m) t X +
    choleraNonlinear H K Ktilde δ κ d t X

/-- Unfolded decomposition of `choleraTranslatedField`. -/
theorem choleraTranslatedField_def (H n r ν K Ktilde δ κ : ℝ) (d e m : ℝ → ℝ)
    (ξ : ℝ) (t : ℝ) (X : EuclideanSpace ℝ (Fin 4)) :
    choleraTranslatedField H n r ν K Ktilde δ κ d e m ξ t X =
      linearField (choleraLinearMatrix H n r ν K ξ d e m) t X +
        choleraNonlinear H K Ktilde δ κ d t X := by rfl

private noncomputable def reflZeroCLM :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  let L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun v ↦ ![-v 0, v 1, v 2, v 3]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp }
  ((WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.toLinearMap.comp
    (L.comp (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).toLinearMap)).toContinuousLinearMap

private lemma reflZeroCLM_choleraField (H n r ν K Ktilde δ κ ξ : ℝ) (d e m : ℝ → ℝ)
    (t : ℝ) (X : EuclideanSpace ℝ (Fin 4)) :
    reflZeroCLM (choleraField H n r ν K Ktilde δ κ ξ d e m t X) =
      choleraTranslatedField H n r ν K Ktilde δ κ d e m ξ t (choleraTranslate H X) := by
  ext i; fin_cases i <;>
    simp [reflZeroCLM, choleraField_def, choleraTranslatedField_def, linearField_apply,
      choleraLinearMatrix_def, choleraNonlinear_def, choleraTranslate_def] <;>
    ring

/-- Solutions of Eq. (25) correspond 1-to-1 with solutions of Eq. (26) under
the DFE translation `\overline{S} = H - S`. -/
theorem isNonautSolOn_choleraField_iff_translated {H n r ν K Ktilde δ κ ξ : ℝ}
    {d e m : ℝ → ℝ} {X : ℝ → EuclideanSpace ℝ (Fin 4)} {S : Set ℝ} :
    IsNonautSolOn (choleraField H n r ν K Ktilde δ κ ξ d e m) X S ↔
      IsNonautSolOn (choleraTranslatedField H n r ν K Ktilde δ κ d e m ξ)
        (fun t ↦ choleraTranslate H (X t)) S := by
  have hstep {f g : ℝ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
      {Y : ℝ → EuclideanSpace ℝ (Fin 4)}
      (hfg : ∀ t Y₀, reflZeroCLM (f t Y₀) = g t (choleraTranslate H Y₀))
      (hY : IsNonautSolOn f Y S) :
      IsNonautSolOn g (fun t ↦ choleraTranslate H (Y t)) S := fun t ht ↦ by
    have hd := (reflZeroCLM.hasFDerivAt.comp_hasDerivWithinAt t (hY t ht)).const_add (choleraDFE H)
    have hfun : (fun x ↦ choleraDFE H + (reflZeroCLM ∘ Y) x) =
        fun s ↦ choleraTranslate H (Y s) := by
      ext s i; fin_cases i <;> simp [choleraTranslate_def, choleraDFE_def, reflZeroCLM]; ring
    rw [hfun] at hd; rwa [← hfg]
  refine ⟨hstep (reflZeroCLM_choleraField H n r ν K Ktilde δ κ ξ d e m), fun hY ↦ ?_⟩
  have h1 := hstep (g := choleraField H n r ν K Ktilde δ κ ξ d e m) (fun t Y₀ ↦ by
    have hinvol :
        reflZeroCLM (reflZeroCLM (choleraField H n r ν K Ktilde δ κ ξ d e m t
          (choleraTranslate H Y₀))) =
        choleraField H n r ν K Ktilde δ κ ξ d e m t (choleraTranslate H Y₀) := by
      ext i; fin_cases i <;> simp [reflZeroCLM]
    have h0 := reflZeroCLM_choleraField H n r ν K Ktilde δ κ ξ d e m t (choleraTranslate H Y₀)
    rw [choleraTranslate_invol] at h0
    rw [← h0, hinvol]) hY
  simpa only [choleraTranslate_invol] using h1

/-! ### 2. Monodromy Factorization and Block Linear Uniform Asymptotic Stability -/

private lemma exp_sol_of_linear_decay {c : ℝ} {f : ℝ → ℝ}
    (hf : ∀ t : ℝ, HasDerivAt f (-c * f t) t) (t : ℝ) : f t = f 0 * Real.exp (-c * t) := by
  have hg : ∀ s : ℝ, HasDerivAt (fun u ↦ Real.exp (c * u) * f u) 0 s := fun s ↦ by
    have he : HasDerivAt (fun u ↦ Real.exp (c * u)) (Real.exp (c * s) * c) s :=
      (((hasDerivAt_id s).const_mul c).congr_deriv (by simp)).exp
    exact (he.mul (hf s)).congr_deriv (by ring)
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hg s).differentiableAt)
    (fun s ↦ (hg s).deriv) t 0
  simp only [mul_zero, Real.exp_zero, one_mul] at hconst
  calc f t = Real.exp (-c * t) * (Real.exp (c * t) * f t) := by
        rw [← mul_assoc, ← Real.exp_add, show -c * t + c * t = 0 by ring, Real.exp_zero, one_mul]
    _ = Real.exp (-c * t) * f 0 := by rw [hconst]
    _ = f 0 * Real.exp (-c * t) := by ring

private lemma proj_hasDerivAt {n : ℕ} {x : ℝ → Fin n → ℝ} {y : Fin n → ℝ} {s : ℝ}
    (hx : HasDerivAt x y s) (i : Fin n) : HasDerivAt (fun u ↦ x u i) (y i) s := by
  rw [hasDerivAt_iff_hasFDerivAt] at hx ⊢
  exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt.comp s hx

private lemma proj_hasDerivWithinAt {n : ℕ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin n)} {S : Set ℝ} {s : ℝ}
    (hx : HasDerivWithinAt x y S s) (i : Fin n) :
    HasDerivWithinAt (fun u ↦ x u i) (y i) S s := by
  have h1 := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).hasFDerivAt.comp_hasDerivWithinAt
    s hx
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt] at h1 ⊢
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
    i).hasFDerivAt.comp_hasFDerivWithinAt s h1)

/-- Exact characteristic polynomial factorization for the `4 × 4` cholera monodromy matrix of
Eq. (28), exposing the two explicit Floquet multipliers `exp (-n * T)` and `exp (-ν * T)`
and the `2 × 2` infected–vibrio subsystem block Eq. (29). -/
theorem choleraLinearMatrix_monodromy_charpoly {H n r ν K ξ T : ℝ} {d e m : ℝ → ℝ}
    (hd : Continuous d) (he : Continuous e) (hm : Continuous m) :
    ((TauCeti.monodromyOp (choleraLinearMatrix H n r ν K ξ d e m) T 0).map
        Complex.ofReal).charpoly =
      (Polynomial.X - Polynomial.C (Real.exp (-n * T) : ℂ)) *
        (Polynomial.X - Polynomial.C (Real.exp (-ν * T) : ℂ)) *
        ((TauCeti.monodromyOp (choleraSubsystemMatrix H r K d e m) T 0).map
          Complex.ofReal).charpoly := by
  let A4 := choleraLinearMatrix H n r ν K ξ d e m
  let A2 := choleraSubsystemMatrix H r K d e m
  have hA4 : Continuous A4 := continuous_choleraLinearMatrix hd he hm
  have hA2 : Continuous A2 := continuous_choleraSubsystemMatrix hd he hm
  let M : Matrix (Fin 4) (Fin 4) ℝ := TauCeti.monodromyOp A4 T 0
  let M2 : Matrix (Fin 2) (Fin 2) ℝ := TauCeti.monodromyOp A2 T 0
  have hA_ent (s : ℝ) :
      (A4 s 0 0 = -n ∧ A4 s 0 1 = 0 ∧ A4 s 0 2 = d s * H / K ∧ A4 s 0 3 = 0) ∧
      (A4 s 1 0 = 0 ∧ A4 s 1 1 = -r ∧ A4 s 1 2 = d s * H / K ∧ A4 s 1 3 = 0) ∧
      (A4 s 2 0 = 0 ∧ A4 s 2 1 = e s ∧ A4 s 2 2 = -m s ∧ A4 s 2 3 = 0) ∧
      (A4 s 3 0 = 0 ∧ A4 s 3 1 = ξ ∧ A4 s 3 2 = 0 ∧ A4 s 3 3 = -ν) :=
    ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩
  have hsub (v : Fin 4 → ℝ) (t : ℝ) :
      (fun j : Fin 2 ↦ if j = 0 then (TauCeti.dysonSeriesLeft A4 t *ᵥ v) 1
        else (TauCeti.dysonSeriesLeft A4 t *ᵥ v) 2) =
        TauCeti.dysonSeriesLeft A2 t *ᵥ (fun j : Fin 2 ↦ if j = 0 then v 1 else v 2) := by
    let x : ℝ → Fin 4 → ℝ := fun s ↦ TauCeti.dysonSeriesLeft A4 s *ᵥ v
    let y : ℝ → Fin 2 → ℝ := fun s j ↦ if j = 0 then x s 1 else x s 2
    have hx := TauCeti.hasDerivAt_dysonSeriesLeft_mulVec hA4 v
    have hrow (i : Fin 4) (s : ℝ) :
        HasDerivAt (fun u ↦ x u i) (∑ j : Fin 4, A4 s i j * x s j) s :=
      proj_hasDerivAt (hx s) i
    have hy : ∀ s : ℝ, HasDerivAt y (A2 s *ᵥ y s) s := fun s ↦ by
      rw [hasDerivAt_iff_hasFDerivAt]
      have hclm : ContinuousLinearMap.toSpanSingleton ℝ (A2 s *ᵥ y s) =
          ContinuousLinearMap.pi fun j : Fin 2 ↦
            ContinuousLinearMap.toSpanSingleton ℝ ((A2 s *ᵥ y s) j) :=
        ContinuousLinearMap.ext fun _ ↦ funext fun _ ↦ by simp
      rw [hclm, hasFDerivAt_pi]; intro j; rw [← hasDerivAt_iff_hasFDerivAt]
      obtain ⟨_, hA1, hA2, _⟩ := hA_ent s
      have hB00 : A2 s 0 0 = -r := rfl
      have hB01 : A2 s 0 1 = d s * H / K := rfl
      have hB10 : A2 s 1 0 = e s := rfl
      have hB11 : A2 s 1 1 = -m s := rfl
      fin_cases j
      · have h1 := hrow 1 s
        rw [Fin.sum_univ_four, hA1.1, hA1.2.1, hA1.2.2.1, hA1.2.2.2] at h1
        have hval : (A2 s *ᵥ y s) 0 = 0 * x s 0 + -r * x s 1 + d s * H / K * x s 2 + 0 * x s 3 := by
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hB00, hB01, y]
          dsimp; ring
        change HasDerivAt (fun u ↦ x u 1) ((A2 s *ᵥ y s) 0) s
        rw [hval]; exact h1
      · have h2 := hrow 2 s
        rw [Fin.sum_univ_four, hA2.1, hA2.2.1, hA2.2.2.1, hA2.2.2.2] at h2
        have hval : (A2 s *ᵥ y s) 1 = 0 * x s 0 + e s * x s 1 + -m s * x s 2 + 0 * x s 3 := by
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hB10, hB11, y]
          dsimp; ring
        change HasDerivAt (fun u ↦ x u 2) ((A2 s *ᵥ y s) 1) s
        rw [hval]; exact h2
    simpa [x, y] using TauCeti.eq_dysonSeriesLeft_mulVec hA2 hy t
  have hcol0 : ∀ i : Fin 4, M i 0 = if i = 0 then Real.exp (-n * T) else 0 := by
    let v : Fin 4 → ℝ := Pi.single 0 1
    let x : ℝ → Fin 4 → ℝ := fun s ↦ TauCeti.dysonSeriesLeft A4 s *ᵥ v
    have hx := TauCeti.hasDerivAt_dysonSeriesLeft_mulVec hA4 v
    have hrow (i : Fin 4) (s : ℝ) :
        HasDerivAt (fun u ↦ x u i) (∑ j : Fin 4, A4 s i j * x s j) s :=
      proj_hasDerivAt (hx s) i
    have hx12 (s : ℝ) : x s 1 = 0 ∧ x s 2 = 0 := by
      have hs := hsub v s
      have hv0 : (fun j : Fin 2 ↦ if j = 0 then v 1 else v 2) = 0 := by
        ext j; fin_cases j <;> simp [v]
      rw [hv0, Matrix.mulVec_zero] at hs
      exact ⟨by simpa [x] using congrFun hs 0, by simpa [x] using congrFun hs 1⟩
    have hx0 : ∀ s : ℝ, HasDerivAt (fun u ↦ x u 0) (-n * x s 0) s := fun s ↦ by
      have h0 := hrow 0 s
      obtain ⟨hA0, _, _, _⟩ := hA_ent s
      rw [Fin.sum_univ_four, hA0.1, hA0.2.1, hA0.2.2.1, hA0.2.2.2, (hx12 s).2] at h0
      exact h0.congr_deriv (by ring)
    have hx3 : ∀ s : ℝ, HasDerivAt (fun u ↦ x u 3) (-ν * x s 3) s := fun s ↦ by
      have h3 := hrow 3 s
      obtain ⟨_, _, _, hA3⟩ := hA_ent s
      rw [Fin.sum_univ_four, hA3.1, hA3.2.1, hA3.2.2.1, hA3.2.2.2, (hx12 s).1] at h3
      exact h3.congr_deriv (by ring)
    intro i; have hMi : M i 0 = x T i := by simp [M, x, v, Matrix.mulVec_single]
    rw [hMi]; fin_cases i
    · simpa [x, v] using exp_sol_of_linear_decay hx0 T
    · exact (hx12 T).1
    · exact (hx12 T).2
    · simpa [x, v] using exp_sol_of_linear_decay hx3 T
  have hcol3 : ∀ i : Fin 4, M i 3 = if i = 3 then Real.exp (-ν * T) else 0 := by
    let v : Fin 4 → ℝ := Pi.single 3 1
    let x : ℝ → Fin 4 → ℝ := fun s ↦ TauCeti.dysonSeriesLeft A4 s *ᵥ v
    have hx := TauCeti.hasDerivAt_dysonSeriesLeft_mulVec hA4 v
    have hrow (i : Fin 4) (s : ℝ) :
        HasDerivAt (fun u ↦ x u i) (∑ j : Fin 4, A4 s i j * x s j) s :=
      proj_hasDerivAt (hx s) i
    have hx12 (s : ℝ) : x s 1 = 0 ∧ x s 2 = 0 := by
      have hs := hsub v s
      have hv0 : (fun j : Fin 2 ↦ if j = 0 then v 1 else v 2) = 0 := by
        ext j; fin_cases j <;> simp [v]
      rw [hv0, Matrix.mulVec_zero] at hs
      exact ⟨by simpa [x] using congrFun hs 0, by simpa [x] using congrFun hs 1⟩
    have hx0 : ∀ s : ℝ, HasDerivAt (fun u ↦ x u 0) (-n * x s 0) s := fun s ↦ by
      have h0 := hrow 0 s
      obtain ⟨hA0, _, _, _⟩ := hA_ent s
      rw [Fin.sum_univ_four, hA0.1, hA0.2.1, hA0.2.2.1, hA0.2.2.2, (hx12 s).2] at h0
      exact h0.congr_deriv (by ring)
    have hx3 : ∀ s : ℝ, HasDerivAt (fun u ↦ x u 3) (-ν * x s 3) s := fun s ↦ by
      have h3 := hrow 3 s
      obtain ⟨_, _, _, hA3⟩ := hA_ent s
      rw [Fin.sum_univ_four, hA3.1, hA3.2.1, hA3.2.2.1, hA3.2.2.2, (hx12 s).1] at h3
      exact h3.congr_deriv (by ring)
    intro i; have hMi : M i 3 = x T i := by simp [M, x, v, Matrix.mulVec_single]
    rw [hMi]; fin_cases i
    · simpa [x, v] using exp_sol_of_linear_decay hx0 T
    · exact (hx12 T).1
    · exact (hx12 T).2
    · simpa [x, v] using exp_sol_of_linear_decay hx3 T
  have hmid (k : Fin 4) (q : Fin 2)
      (hq : (fun j : Fin 2 ↦ if j = 0 then (Pi.single k (1 : ℝ) : Fin 4 → ℝ) 1
        else (Pi.single k (1 : ℝ) : Fin 4 → ℝ) 2) = Pi.single q 1) :
      M 1 k = M2 0 q ∧ M 2 k = M2 1 q := by
    have hs := hsub (Pi.single k 1) T; rw [hq] at hs
    exact ⟨by simpa [M, M2, Matrix.mulVec_single] using congrFun hs 0,
      by simpa [M, M2, Matrix.mulVec_single] using congrFun hs 1⟩
  have hmid1 := hmid 1 0 (by ext j; fin_cases j <;> simp)
  have hmid2 := hmid 2 1 (by ext j; fin_cases j <;> simp)
  let B : Matrix (Fin 4) (Fin 4) (Polynomial ℂ) := (M.map Complex.ofReal).charmatrix
  change B.det = _
  rw [Matrix.det_succ_column_zero B, Fin.sum_univ_four]
  have hB0 : B 1 0 = 0 ∧ B 2 0 = 0 ∧ B 3 0 = 0 ∧
      B 0 0 = Polynomial.X - Polynomial.C (Real.exp (-n * T) : ℂ) :=
    ⟨by simp [B, hcol0 1], by simp [B, hcol0 2], by simp [B, hcol0 3], by simp [B, hcol0 0]⟩
  rw [hB0.1, hB0.2.1, hB0.2.2.1, hB0.2.2.2]
  simp only [Fin.val_zero, pow_zero, one_mul, mul_zero, zero_mul, add_zero, Fin.succAbove_zero]
  rw [Matrix.det_fin_three (B.submatrix Fin.succ Fin.succ)]
  have hS0 : B.submatrix Fin.succ Fin.succ 0 2 = 0 ∧ B.submatrix Fin.succ Fin.succ 1 2 = 0 ∧
      B.submatrix Fin.succ Fin.succ 2 2 = Polynomial.X - Polynomial.C (Real.exp (-ν * T) : ℂ) :=
    ⟨by simp [B, hcol3 1], by simp [B, hcol3 2], by simp [B, hcol3 3]⟩
  have hS1 : B.submatrix Fin.succ Fin.succ 0 0 = Polynomial.X - Polynomial.C (M2 0 0 : ℂ) ∧
      B.submatrix Fin.succ Fin.succ 0 1 = -Polynomial.C (M2 0 1 : ℂ) ∧
      B.submatrix Fin.succ Fin.succ 1 0 = -Polynomial.C (M2 1 0 : ℂ) ∧
      B.submatrix Fin.succ Fin.succ 1 1 = Polynomial.X - Polynomial.C (M2 1 1 : ℂ) :=
    ⟨by simp [B, hmid1.1], by simp [B, hmid2.1], by simp [B, hmid1.2], by simp [B, hmid2.2]⟩
  rw [hS0.1, hS0.2.1, hS0.2.2, hS1.1, hS1.2.1, hS1.2.2.1, hS1.2.2.2, Matrix.charpoly_fin_two]
  simp only [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.map_apply, map_add, map_sub, map_mul]
  ring

private lemma scalar_forced_bound {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B) {s a b W : ℝ}
    {x g w : ℝ → ℝ} (hx : ∀ t ≥ s, HasDerivWithinAt x (-c * x t + g t) (Set.Ici s) t)
    (hg_cont : ContinuousOn g (Set.Ici s)) (hg_le : ∀ t ≥ s, |g t| ≤ B * w t)
    (hsa : s ≤ a) (hab : a ≤ b) (hW : ∀ u ∈ Set.Icc a b, w u ≤ W) :
    |x b| ≤ Real.exp (-c * (b - a)) * |x a| + (B * W / c) * (1 - Real.exp (-c * (b - a))) := by
  let h : ℝ → ℝ := fun u ↦ Real.exp (c * u) * x u
  have hx_cont : ContinuousOn x (Set.Icc a b) :=
    fun u hu ↦ (hx u (hsa.trans hu.1)).continuousWithinAt.mono fun _ hv ↦ hsa.trans hv.1
  have hh_deriv : ∀ u ∈ Set.Ioo a b, HasDerivAt h (Real.exp (c * u) * g u) u := fun u hu ↦ by
    have heu : HasDerivAt (fun v ↦ Real.exp (c * v)) (Real.exp (c * u) * c) u :=
      (((hasDerivAt_id u).const_mul c).congr_deriv (by simp)).exp
    exact (heu.mul ((hx u (hsa.trans hu.1.le)).hasDerivAt
      (Ici_mem_nhds (lt_of_le_of_lt hsa hu.1)))).congr_deriv (by ring)
  have hint_g : IntervalIntegrable (fun u ↦ Real.exp (c * u) * g u) volume a b :=
    ((by fun_prop : Continuous fun u ↦ Real.exp (c * u)).continuousOn.mul
      (hg_cont.mono (fun _ hv ↦ hsa.trans hv.1 : Set.Icc a b ⊆ Set.Ici s)))
      |>.intervalIntegrable_of_Icc hab
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    ((by fun_prop : Continuous fun u ↦ Real.exp (c * u)).continuousOn.mul hx_cont) hh_deriv hint_g
  have hx_eq : x b = Real.exp (-c * (b - a)) * x a +
      ∫ u in a..b, Real.exp (-c * (b - u)) * g u := by
    have h1 : h b = h a + ∫ u in a..b, Real.exp (c * u) * g u := by
      have hsub : h b - h a = ∫ u in a..b, Real.exp (c * u) * g u := hftc.symm
      linarith
    have hmul : x b = Real.exp (-c * b) * (h a + ∫ u in a..b, Real.exp (c * u) * g u) := by
      calc x b = Real.exp (-c * b) * h b := by
            dsimp only [h]; rw [← mul_assoc, ← Real.exp_add,
              show -c * b + c * b = 0 by ring, Real.exp_zero, one_mul]
        _ = Real.exp (-c * b) * (h a + ∫ u in a..b, Real.exp (c * u) * g u) := by rw [h1]
    rw [hmul, mul_add, ← intervalIntegral.integral_const_mul]
    congr 1
    · dsimp only [h]; rw [← mul_assoc, ← Real.exp_add, show -c * b + c * a = -c * (b - a) by ring]
    · exact intervalIntegral.integral_congr fun u _ ↦ by
        rw [← mul_assoc, ← Real.exp_add, show -c * b + c * u = -c * (b - u) by ring]
  have hint_exp : ∫ u in a..b, Real.exp (-c * (b - u)) = (1 - Real.exp (-c * (b - a))) / c := by
    have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u ↦ Real.exp (-c * (b - u)) / c) (f' := fun u ↦ Real.exp (-c * (b - u)))
      (fun u _ ↦ by
        have h1 : HasDerivAt (fun v ↦ -c * (b - v)) c u := by
          simpa using ((hasDerivAt_const u b).sub (hasDerivAt_id u)).const_mul (-c)
        exact (h1.exp.div_const c).congr_deriv (by field_simp [hc.ne']))
      ((by fun_prop : Continuous fun u ↦ Real.exp (-c * (b - u))).intervalIntegrable a b)
    simpa [sub_div] using hftc2
  have hint_bd : |∫ u in a..b, Real.exp (-c * (b - u)) * g u| ≤
      (B * W / c) * (1 - Real.exp (-c * (b - a))) := by
    have hm := intervalIntegral.integral_mono_on hab
      ((((by fun_prop : Continuous fun u ↦ Real.exp (-c * (b - u))).continuousOn.mul
        (hg_cont.mono (fun _ hv ↦ hsa.trans hv.1 : Set.Icc a b ⊆ Set.Ici s))).norm)
        |>.intervalIntegrable_of_Icc hab)
      ((by fun_prop : Continuous fun u ↦ Real.exp (-c * (b - u)) * (B * W)).intervalIntegrable
        (μ := volume) a b)
      fun u hu ↦ by
        change ‖Real.exp (-c * (b - u)) * g u‖ ≤ Real.exp (-c * (b - u)) * (B * W)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        calc Real.exp (-c * (b - u)) * |g u|
            ≤ Real.exp (-c * (b - u)) * (B * w u) :=
              mul_le_mul_of_nonneg_left (hg_le u (hsa.trans hu.1)) (Real.exp_pos _).le
          _ ≤ Real.exp (-c * (b - u)) * (B * W) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hW u hu) hB) (Real.exp_pos _).le
    rw [intervalIntegral.integral_mul_const, hint_exp] at hm
    calc |∫ u in a..b, Real.exp (-c * (b - u)) * g u|
        ≤ ∫ u in a..b, |Real.exp (-c * (b - u)) * g u| :=
          intervalIntegral.abs_integral_le_integral_abs hab
      _ ≤ ((1 - Real.exp (-c * (b - a))) / c) * (B * W) := hm
      _ = (B * W / c) * (1 - Real.exp (-c * (b - a))) := by ring
  calc |x b| ≤ |Real.exp (-c * (b - a)) * x a| + |∫ u in a..b, Real.exp (-c * (b - u)) * g u| := by
        rw [hx_eq]; exact abs_add_le _ _
    _ ≤ Real.exp (-c * (b - a)) * |x a| + (B * W / c) * (1 - Real.exp (-c * (b - a))) := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]; exact add_le_add le_rfl hint_bd

/-- Uniform bound for a continuous `T`-periodic function on `ℝ`. -/
private lemma periodic_abs_bound {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hf_cont : Continuous f) (hf_per : Function.Periodic f T) : ∃ C > 0, ∀ t : ℝ, |f t| ≤ C := by
  obtain ⟨Cd, hCd⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hf_cont.continuousOn
  refine ⟨max Cd 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun t ↦ ?_⟩
  obtain ⟨u, hu, htu⟩ := hf_per.exists_mem_Ico hT t 0
  rw [zero_add] at hu
  exact (by simpa [htu, Real.norm_eq_abs] using hCd u (Ico_subset_Icc_self hu) : |f t| ≤ Cd).trans
    (le_max_left _ _)

private lemma abs_apply_le_norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |x i| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i

/-- Block-triangular transfer of uniform asymptotic stability from Eq. (29) to Eq. (28). -/
private lemma cholera_linear_uas_of_subsystem {H n r ν K ξ T : ℝ} {d e m : ℝ → ℝ}
    (hT : 0 < T) (hH : 0 < H) (hK : 0 < K) (hn : 0 < n) (hν : 0 < ν)
    (hd_cont : Continuous d) (he_cont : Continuous e) (hm_cont : Continuous m)
    (hd_per : Function.Periodic d T)
    (hsub_uas : IsUniformlyAsymptoticallyStableNonaut
      (linearField (choleraSubsystemMatrix H r K d e m)) 0) :
    IsUniformlyAsymptoticallyStableNonaut
      (linearField (choleraLinearMatrix H n r ν K ξ d e m)) 0 := by
  let A4 := choleraLinearMatrix H n r ν K ξ d e m
  let A2 := choleraSubsystemMatrix H r K d e m
  have hA4_cont : Continuous A4 := continuous_choleraLinearMatrix hd_cont he_cont hm_cont
  obtain ⟨Ad, hAd_pos, hd_bd⟩ := periodic_abs_bound hT hd_cont hd_per
  let B0 : ℝ := Ad * H / K
  have hB0_nn : 0 ≤ B0 := by positivity
  let B3 : ℝ := |ξ|
  have hB3_nn : 0 ≤ B3 := abs_nonneg ξ
  let Ctot : ℝ := 1 + B0 / n + B3 / ν
  have hCtot_pos : 0 < Ctot := by positivity
  let projY : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 2) :=
    fun Z ↦ WithLp.toLp 2 ![Z 1, Z 2]
  have hsol_parts {s : ℝ} {X : ℝ → EuclideanSpace ℝ (Fin 4)}
      (hX : IsNonautSolOn (linearField A4) X (Set.Ici s)) :
      IsNonautSolOn (linearField A2) (projY ∘ X) (Set.Ici s) ∧
      (∀ t ≥ s, ‖projY (X t)‖ ≤ ‖X t‖) ∧
      (∀ t ≥ s, HasDerivWithinAt (fun u ↦ X u 0) (-n * X t 0 + (d t * H / K) * X t 2)
        (Set.Ici s) t) ∧
      (∀ t ≥ s, HasDerivWithinAt (fun u ↦ X u 3) (-ν * X t 3 + ξ * X t 1) (Set.Ici s) t) ∧
      ContinuousOn (fun u ↦ X u 1) (Set.Ici s) ∧
      ContinuousOn (fun u ↦ X u 2) (Set.Ici s) := by
    have hp (i : Fin 4) {t : ℝ} (ht : t ∈ Set.Ici s) :
        HasDerivWithinAt (fun u ↦ X u i) ((A4 t *ᵥ (X t).ofLp) i) (Set.Ici s) t := by
      simpa [linearField_apply] using proj_hasDerivWithinAt (hX t ht) i
    have hY_sol : IsNonautSolOn (linearField A2) (projY ∘ X) (Set.Ici s) := fun t ht ↦ by
      have hvec : HasDerivWithinAt (fun u (j : Fin 2) ↦ if j = 0 then X u 1 else X u 2)
          (A2 t *ᵥ (projY (X t)).ofLp) (Set.Ici s) t := by
        rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
        have hclm : ContinuousLinearMap.toSpanSingleton ℝ (A2 t *ᵥ (projY (X t)).ofLp) =
            ContinuousLinearMap.pi fun j : Fin 2 ↦
              ContinuousLinearMap.toSpanSingleton ℝ ((A2 t *ᵥ (projY (X t)).ofLp) j) :=
          ContinuousLinearMap.ext fun _ ↦ funext fun _ ↦ by simp
        rw [hclm, hasFDerivWithinAt_pi]; intro j; rw [← hasDerivWithinAt_iff_hasFDerivWithinAt]
        fin_cases j
        · simpa [projY, A2, A4, choleraSubsystemMatrix_def, choleraLinearMatrix_def, Matrix.mulVec,
            dotProduct, Fin.sum_univ_two, Fin.sum_univ_four] using hp 1 ht
        · simpa [projY, A2, A4, choleraSubsystemMatrix_def, choleraLinearMatrix_def, Matrix.mulVec,
            dotProduct, Fin.sum_univ_two, Fin.sum_univ_four] using hp 2 ht
      have hfun : (fun u ↦ WithLp.toLp 2 (fun j : Fin 2 ↦ if j = 0 then X u 1 else X u 2)) =
          projY ∘ X := by ext u j; fin_cases j <;> simp [projY]
      rw [← hfun, linearField_apply]
      exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.hasFDerivAt
        |>.comp_hasDerivWithinAt t hvec
    have hY_le : ∀ t ≥ s, ‖projY (X t)‖ ≤ ‖X t‖ := fun t _ ↦ by
      have hsq : ‖projY (X t)‖ ^ 2 ≤ ‖X t‖ ^ 2 := by
        simp only [projY, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_four,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        nlinarith [sq_nonneg (X t 0), sq_nonneg (X t 3)]
      nlinarith [norm_nonneg (projY (X t)), norm_nonneg (X t)]
    refine ⟨hY_sol, hY_le,
      fun t ht ↦ by simpa [A4, choleraLinearMatrix_def, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four] using hp 0 ht,
      fun t ht ↦ (by simpa [A4, choleraLinearMatrix_def, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four] using hp 3 ht : HasDerivWithinAt (fun u ↦ X u 3)
        (ξ * X t 1 + -ν * X t 3) (Set.Ici s) t).congr_deriv (by ring),
      fun t ht ↦ (hp 1 ht).continuousWithinAt, fun t ht ↦ (hp 2 ht).continuousWithinAt⟩
  have hnorm_sum (Z : EuclideanSpace ℝ (Fin 4)) : ‖Z‖ ≤ |Z 0| + |Z 3| + ‖projY Z‖ := by
    have hsq : ‖Z‖ ^ 2 ≤ (|Z 0| + |Z 3| + ‖projY Z‖) ^ 2 := by
      have h2 : ‖projY Z‖ ^ 2 = Z 1 ^ 2 + Z 2 ^ 2 := by
        simp [projY, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
      nlinarith [abs_nonneg (Z 0), abs_nonneg (Z 3), norm_nonneg (projY Z),
        sq_abs (Z 0), sq_abs (Z 3), h2]
    nlinarith [norm_nonneg Z, abs_nonneg (Z 0), abs_nonneg (Z 3), norm_nonneg (projY Z)]
  have hg0_le (Z : EuclideanSpace ℝ (Fin 4)) (u : ℝ) : |(d u * H / K) * Z 2| ≤ B0 * ‖projY Z‖ := by
    have h2 : |Z 2| ≤ ‖projY Z‖ := by simpa [projY] using abs_apply_le_norm (projY Z) 1
    rw [abs_mul, abs_div, abs_mul, abs_of_pos hH, abs_of_pos hK]
    exact mul_le_mul (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hd_bd u) hH.le) hK.le) h2 (abs_nonneg _) hB0_nn
  have hg3_le (Z : EuclideanSpace ℝ (Fin 4)) : |ξ * Z 1| ≤ B3 * ‖projY Z‖ := by
    have h1 : |Z 1| ≤ ‖projY Z‖ := by simpa [projY] using abs_apply_le_norm (projY Z) 0
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 hB3_nn
  refine ⟨fun ε hε ↦ ?_, ?_⟩
  · obtain ⟨δy, hδy, hstab_y⟩ := hsub_uas.1 (ε / (4 * Ctot)) (by positivity)
    have hstab_glob {s : ℝ} (hs : 0 ≤ s) {X : ℝ → EuclideanSpace ℝ (Fin 4)}
        (hX : IsNonautSolOn (linearField A4) X (Set.Ici s)) (hXs : ‖X s‖ < min δy (ε / 4)) :
        ∀ t ≥ s, ‖X t‖ < ε := by
      intro t ht
      obtain ⟨hY_sol, hY_le, hx0, hx3, hx1_cont, hx2_cont⟩ := hsol_parts hX
      have hY_bd : ∀ u ≥ s, ‖projY (X u)‖ < ε / (4 * Ctot) := fun u hu ↦
        (hstab_y s hs).2 u hu (projY ∘ X) (hY_sol.mono fun _ hv ↦ hv.1)
          ((hY_le s le_rfl).trans_lt (hXs.trans_le (min_le_left _ _))) u ⟨hu, le_rfl⟩
      have hstep_stab {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B) {x g : ℝ → ℝ}
          (hx : ∀ u ≥ s, HasDerivWithinAt x (-c * x u + g u) (Set.Ici s) u)
          (hg_c : ContinuousOn g (Set.Ici s)) (hg_b : ∀ u ≥ s, |g u| ≤ B * ‖projY (X u)‖) :
          |x t| ≤ |x s| + (B / c) * (ε / (4 * Ctot)) := by
        have hsc := scalar_forced_bound hc hB hx hg_c hg_b le_rfl ht
          fun (u : ℝ) (hu : u ∈ Set.Icc s t) ↦ (hY_bd u hu.1).le
        have he1 : Real.exp (-c * (t - s)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
        have he2 : 1 - Real.exp (-c * (t - s)) ≤ 1 := by linarith [Real.exp_pos (-c * (t - s))]
        calc |x t| ≤ Real.exp (-c * (t - s)) * |x s| +
              (B * (ε / (4 * Ctot)) / c) * (1 - Real.exp (-c * (t - s))) := hsc
          _ ≤ 1 * |x s| + (B * (ε / (4 * Ctot)) / c) * 1 := by gcongr
          _ = |x s| + (B / c) * (ε / (4 * Ctot)) := by ring
      have hX0_bd := hstep_stab hn hB0_nn hx0
        (((hd_cont.mul continuous_const).div_const K).continuousOn.mul hx2_cont)
        fun u _ ↦ hg0_le (X u) u
      have hX3_bd := hstep_stab hν hB3_nn hx3 (continuousOn_const.mul hx1_cont)
        fun u _ ↦ hg3_le (X u)
      have hXs0 : |X s 0| < ε / 4 :=
        (abs_apply_le_norm (X s) 0).trans_lt (hXs.trans_le (min_le_right _ _))
      have hXs3 : |X s 3| < ε / 4 :=
        (abs_apply_le_norm (X s) 3).trans_lt (hXs.trans_le (min_le_right _ _))
      have hsum_y : (1 + B0 / n + B3 / ν) * (ε / (4 * Ctot)) = ε / 4 := by
        change Ctot * (ε / (4 * Ctot)) = ε / 4; field_simp [hCtot_pos.ne']
      have hYt := hY_bd t ht
      linarith [hnorm_sum (X t)]
    refine ⟨min δy (ε / 4), lt_min hδy (by positivity),
      fun s hs ↦ ⟨fun x₀ hx₀ ↦ ?_, fun b _ X hX hXs t ht ↦ ?_⟩⟩
    · exact ⟨fun τ ↦ propCLM A4 τ s x₀, isNonautSolOn_propCLM hA4_cont s x₀ _,
        propCLM_self hA4_cont s x₀,
        fun t ht ↦ hstab_glob hs (isNonautSolOn_propCLM hA4_cont s x₀ _)
          (by rwa [propCLM_self hA4_cont s]) t ht⟩
    · rw [eq_propCLM_of_isNonautSolOn_Icc hA4_cont ht hX]
      exact hstab_glob hs (isNonautSolOn_propCLM hA4_cont s (X s) _)
        (by rwa [propCLM_self hA4_cont s]) t ht.1
  · obtain ⟨δ1, hδ1, hstab_1⟩ := hsub_uas.1 1 zero_lt_one
    obtain ⟨δ0, hδ0, _, hattr_0⟩ := hsub_uas.2
    let δb := min δ1 δ0
    refine ⟨δb, lt_min hδ1 hδ0,
      fun s _ x₀ _ ↦ ⟨fun τ ↦ propCLM A4 τ s x₀, isNonautSolOn_propCLM hA4_cont s x₀ _,
        propCLM_self hA4_cont s x₀⟩,
      fun ε hε ↦ ?_⟩
    obtain ⟨τy, hτy, hlag_y⟩ := hattr_0 (ε / (6 * Ctot)) (by positivity)
    let M0 : ℝ := δb + B0 / n + B3 / ν + 1
    have hM0_pos : 0 < M0 := by positivity
    let cmin : ℝ := min n ν
    have hcmin_pos : 0 < cmin := lt_min hn hν
    let τ0 : ℝ := max 0 (Real.log (6 * M0 / ε) / cmin)
    refine ⟨τy + τ0, add_nonneg hτy (le_max_left _ _), fun s hs b hb X hX hXs t ht ↦ ?_⟩
    have hst_late : s + τy ≤ t := by
      linarith [ht.1, le_max_left (0 : ℝ) (Real.log (6 * M0 / ε) / cmin)]
    have hts_ge : s ≤ t := by linarith [hτy, hst_late]
    rw [eq_propCLM_of_isNonautSolOn_Icc hA4_cont ⟨hts_ge, ht.2⟩ hX]
    let Xg : ℝ → EuclideanSpace ℝ (Fin 4) := fun τ ↦ propCLM A4 τ s (X s)
    have hXg_sol : IsNonautSolOn (linearField A4) Xg (Set.Ici s) :=
      isNonautSolOn_propCLM hA4_cont s (X s) _
    have hXgs : Xg s = X s := propCLM_self hA4_cont s (X s)
    obtain ⟨hY_sol, hY_le, hx0, hx3, hx1_cont, hx2_cont⟩ := hsol_parts hXg_sol
    have hY_all : ∀ u ≥ s, ‖projY (Xg u)‖ ≤ 1 := fun u hu ↦
      ((hstab_1 s hs).2 u hu (projY ∘ Xg) (hY_sol.mono fun _ hv ↦ hv.1)
        ((hY_le s le_rfl).trans_lt (by rw [hXgs]; exact hXs.trans_le (min_le_left _ _)))
        u ⟨hu, le_rfl⟩).le
    have hY_late : ∀ u ≥ s + τy, ‖projY (Xg u)‖ ≤ ε / (6 * Ctot) := fun u hu ↦
      (hlag_y s hs u hu (projY ∘ Xg) (hY_sol.mono fun _ hv ↦ hv.1)
        ((hY_le s le_rfl).trans_lt (by rw [hXgs]; exact hXs.trans_le (min_le_right _ _)))
        u ⟨hu, le_rfl⟩).le
    have hdiff : τ0 ≤ t - (s + τy) := by linarith [ht.1]
    have hexp_cmin : Real.exp (-cmin * (t - (s + τy))) ≤ ε / (6 * M0) := by
      have harg : Real.log (6 * M0 / ε) ≤ cmin * (t - (s + τy)) := by
        calc Real.log (6 * M0 / ε) = cmin * (Real.log (6 * M0 / ε) / cmin) := by
              field_simp [hcmin_pos.ne']
          _ ≤ cmin * τ0 := mul_le_mul_of_nonneg_left (le_max_right _ _) hcmin_pos.le
          _ ≤ cmin * (t - (s + τy)) := mul_le_mul_of_nonneg_left hdiff hcmin_pos.le
      rw [show -cmin * (t - (s + τy)) = -(cmin * (t - (s + τy))) by ring, Real.exp_neg,
        show ε / (6 * M0) = (6 * M0 / ε)⁻¹ by field_simp [hε.ne', hM0_pos.ne'],
        inv_le_inv₀ (Real.exp_pos _) (by positivity),
        ← Real.exp_log (show 0 < 6 * M0 / ε by positivity), Real.exp_le_exp]
      exact harg
    have hstep_attr {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B) (hc_ge : cmin ≤ c) {x g : ℝ → ℝ}
        (hx : ∀ u ≥ s, HasDerivWithinAt x (-c * x u + g u) (Set.Ici s) u)
        (hg_c : ContinuousOn g (Set.Ici s)) (hg_b : ∀ u ≥ s, |g u| ≤ B * ‖projY (Xg u)‖)
        (hxs : |x s| ≤ δb) :
        |x t| ≤ (δb + B / c) * (ε / (6 * M0)) + (B / c) * (ε / (6 * Ctot)) := by
      have he1 : Real.exp (-c * (t - (s + τy))) ≤ ε / (6 * M0) :=
        (Real.exp_le_exp.2 (by nlinarith [show 0 ≤ t - (s + τy) by linarith])).trans hexp_cmin
      have h1 := scalar_forced_bound hc hB hx hg_c hg_b le_rfl (by linarith)
        fun (u : ℝ) (hu : u ∈ Set.Icc s (s + τy)) ↦ hY_all u hu.1
      have h2 := scalar_forced_bound hc hB hx hg_c hg_b (by linarith) hst_late
        fun (u : ℝ) (hu : u ∈ Set.Icc (s + τy) t) ↦ hY_late u (le_trans (by linarith) hu.1)
      have h1' : |x (s + τy)| ≤ |x s| + B / c := by
        have he_le : Real.exp (-c * (s + τy - s)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
        have hs_le : 1 - Real.exp (-c * (s + τy - s)) ≤ 1 := by
          linarith [Real.exp_pos (-c * (s + τy - s))]
        calc |x (s + τy)| ≤ Real.exp (-c * (s + τy - s)) * |x s| +
              (B * 1 / c) * (1 - Real.exp (-c * (s + τy - s))) := h1
          _ ≤ 1 * |x s| + (B * 1 / c) * 1 := by gcongr
          _ = |x s| + B / c := by ring
      have hs2_le : 1 - Real.exp (-c * (t - (s + τy))) ≤ 1 := by
        linarith [Real.exp_pos (-c * (t - (s + τy)))]
      calc |x t| ≤ Real.exp (-c * (t - (s + τy))) * |x (s + τy)| +
            (B * (ε / (6 * Ctot)) / c) * (1 - Real.exp (-c * (t - (s + τy)))) := h2
        _ ≤ (ε / (6 * M0)) * (δb + B / c) + (B * (ε / (6 * Ctot)) / c) * 1 := by
            gcongr; linarith
        _ = (δb + B / c) * (ε / (6 * M0)) + (B / c) * (ε / (6 * Ctot)) := by ring
    have h0 := hstep_attr hn hB0_nn (min_le_left _ _) hx0
      (((hd_cont.mul continuous_const).div_const K).continuousOn.mul hx2_cont)
      (fun u _ ↦ hg0_le (Xg u) u) (by rw [hXgs]; exact (abs_apply_le_norm (X s) 0).trans hXs.le)
    have h3 := hstep_attr hν hB3_nn (min_le_right _ _) hx3 (continuousOn_const.mul hx1_cont)
      (fun u _ ↦ hg3_le (Xg u)) (by rw [hXgs]; exact (abs_apply_le_norm (X s) 3).trans hXs.le)
    have hYt := hY_late t hst_late
    have hsum_y : (1 + B0 / n + B3 / ν) * (ε / (6 * Ctot)) = ε / 6 := by
      change Ctot * (ε / (6 * Ctot)) = ε / 6; field_simp [hCtot_pos.ne']
    have hdec_bd : (δb + B0 / n) * (ε / (6 * M0)) + (δb + B3 / ν) * (ε / (6 * M0)) ≤ ε / 3 := by
      have hM0_sum : (δb + B0 / n) + (δb + B3 / ν) ≤ 2 * M0 := by
        dsimp only [M0]; linarith [show 0 ≤ δb by positivity, hB0_nn, hB3_nn]
      calc (δb + B0 / n) * (ε / (6 * M0)) + (δb + B3 / ν) * (ε / (6 * M0))
          = ((δb + B0 / n) + (δb + B3 / ν)) * (ε / (6 * M0)) := by ring
        _ ≤ (2 * M0) * (ε / (6 * M0)) := by gcongr
        _ = ε / 3 := by field_simp [hM0_pos.ne']; ring
    exact lt_of_le_of_lt (hnorm_sum (Xg t)) (by linarith)

/-! ### 3. Clamped Perturbation, Global Regularity, and Local Transfer -/

private def clampR (r₀ y : ℝ) : ℝ := max (-r₀) (min r₀ y)

private lemma abs_clampR_le {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (y : ℝ) : |clampR r₀ y| ≤ r₀ :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma abs_clampR_le_abs {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (y : ℝ) : |clampR r₀ y| ≤ |y| := by
  dsimp only [clampR]
  rcases le_total y 0 with hy | hy
  · rw [abs_of_nonpos hy, min_eq_right (by linarith), abs_le]
    exact ⟨(by linarith : - -y ≤ y).trans (le_max_right (-r₀) y),
      max_le (by linarith) (by linarith)⟩
  · rw [abs_of_nonneg hy, abs_le]
    exact ⟨(by linarith : -y ≤ 0).trans ((le_min hr₀ hy).trans (le_max_right _ _)),
      max_le (by linarith) (min_le_right _ _)⟩

private lemma clampR_eq_self {r₀ y : ℝ} (hy : |y| ≤ r₀) : clampR r₀ y = y := by
  dsimp only [clampR]; rw [min_eq_right (abs_le.1 hy).2, max_eq_right (abs_le.1 hy).1]

private lemma abs_min_sub_min_le (c y₁ y₂ : ℝ) : |min c y₁ - min c y₂| ≤ |y₁ - y₂| := by
  rcases le_total c y₁ with h1 | h1 <;> rcases le_total c y₂ with h2 | h2
  · simp [min_eq_left h1, min_eq_left h2]
  · rw [min_eq_left h1, min_eq_right h2, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · rw [min_eq_right h1, min_eq_left h2, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · simp [min_eq_right h1, min_eq_right h2]

private lemma abs_max_sub_max_le (c y₁ y₂ : ℝ) : |max c y₁ - max c y₂| ≤ |y₁ - y₂| := by
  rcases le_total c y₁ with h1 | h1 <;> rcases le_total c y₂ with h2 | h2
  · simp [max_eq_right h1, max_eq_right h2]
  · rw [max_eq_right h1, max_eq_left h2, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left h1, max_eq_right h2, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · simp [max_eq_left h1, max_eq_left h2]

private lemma abs_clampR_sub_le (r₀ y₁ y₂ : ℝ) : |clampR r₀ y₁ - clampR r₀ y₂| ≤ |y₁ - y₂| :=
  (abs_max_sub_max_le _ _ _).trans (abs_min_sub_min_le r₀ y₁ y₂)

private lemma continuous_clampR (r₀ : ℝ) : Continuous (clampR r₀) :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma ratio_prod_sub_le {K' r₀ Bz b₁ b₂ z₁ z₂ d_z d_b : ℝ}
    (hK' : 0 < K') (hr₀ : 0 ≤ r₀) (hBz : 0 ≤ Bz)
    (hb₁ : |b₁| ≤ r₀) (hKb₁ : K' / 2 ≤ K' + b₁) (hKb₂ : K' / 2 ≤ K' + b₂)
    (hz₂ : |z₂| ≤ Bz) (hdz : |z₁ - z₂| ≤ d_z) (hdb : |b₁ - b₂| ≤ d_b) :
    |b₁ / (K' + b₁) * z₁ - b₂ / (K' + b₂) * z₂| ≤
      (2 * r₀ / K') * d_z + (4 * Bz / K') * d_b := by
  have h1_pos : 0 < K' + b₁ := by linarith
  have h2_pos : 0 < K' + b₂ := by linarith
  have hid : b₁ / (K' + b₁) * z₁ - b₂ / (K' + b₂) * z₂ =
      (b₁ / (K' + b₁)) * (z₁ - z₂) + (K' * z₂ / ((K' + b₁) * (K' + b₂))) * (b₁ - b₂) := by
    field_simp [h1_pos.ne', h2_pos.ne']; ring
  have h1 : |b₁ / (K' + b₁)| ≤ 2 * r₀ / K' := by
    rw [abs_div, abs_of_pos h1_pos]
    calc |b₁| / (K' + b₁) ≤ r₀ / (K' / 2) := div_le_div₀ hr₀ hb₁ (by positivity) hKb₁
      _ = 2 * r₀ / K' := by ring
  have h2 : |K' * z₂ / ((K' + b₁) * (K' + b₂))| ≤ 4 * Bz / K' := by
    rw [abs_div, abs_mul, abs_of_pos hK', abs_of_pos (mul_pos h1_pos h2_pos)]
    calc K' * |z₂| / ((K' + b₁) * (K' + b₂))
        ≤ K' * Bz / ((K' / 2) * (K' / 2)) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hz₂ hK'.le) (by positivity)
            (mul_le_mul hKb₁ hKb₂ (by positivity) h1_pos.le)
      _ = 4 * Bz / K' := by field_simp [hK'.ne']; ring
  rw [hid]
  calc |(b₁ / (K' + b₁)) * (z₁ - z₂) + (K' * z₂ / ((K' + b₁) * (K' + b₂))) * (b₁ - b₂)|
      ≤ (2 * r₀ / K') * d_z + (4 * Bz / K') * d_b := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]; exact mul_le_mul h1 hdz (abs_nonneg _) (by positivity)
        · rw [abs_mul]; exact mul_le_mul h2 hdb (abs_nonneg _) (by positivity)

private noncomputable def choleraClampedNonlinear (H K Ktilde δ κ : ℝ) (d : ℝ → ℝ) (t : ℝ)
    (X : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  let r₀ : ℝ := min K Ktilde / 2
  let s_c : ℝ := clampR r₀ (X 0)
  let b_c : ℝ := clampR r₀ (X 2)
  let p_c : ℝ := clampR r₀ (X 3)
  WithLp.toLp 2 ![
    d t * b_c * (H - s_c) / (K + b_c) - (d t * H / K) * b_c,
    d t * b_c * (H - s_c) / (K + b_c) - (d t * H / K) * b_c,
    -δ * (b_c / (Ktilde + b_c)) * p_c,
    κ * (b_c / (Ktilde + b_c)) * p_c
  ]

private lemma choleraClampedNonlinear_eq_of_norm_le {H K Ktilde δ κ : ℝ} (hK : 0 < K)
    (hKtilde : 0 < Ktilde) (d : ℝ → ℝ) (t : ℝ) {X : EuclideanSpace ℝ (Fin 4)}
    (hX : ‖X‖ ≤ min K Ktilde / 2) :
    choleraClampedNonlinear H K Ktilde δ κ d t X = choleraNonlinear H K Ktilde δ κ d t X := by
  have hr₀ : 0 ≤ min K Ktilde / 2 := by positivity
  simp [choleraClampedNonlinear, choleraNonlinear_def,
    clampR_eq_self ((abs_apply_le_norm X 0).trans hX),
    clampR_eq_self ((abs_apply_le_norm X 2).trans hX),
    clampR_eq_self ((abs_apply_le_norm X 3).trans hX)]

private lemma choleraClampedNonlinear_props {H K Ktilde δ κ T : ℝ} (hT : 0 < T) (hH : 0 < H)
    (hK : 0 < K) (hKtilde : 0 < Ktilde) {d : ℝ → ℝ} (hd_cont : Continuous d)
    (hd_per : Function.Periodic d T) :
    Continuous (Function.uncurry (choleraClampedNonlinear H K Ktilde δ κ d)) ∧
    (∃ L : ℝ, ∀ t : ℝ, ∀ x y : EuclideanSpace ℝ (Fin 4),
      ‖choleraClampedNonlinear H K Ktilde δ κ d t x -
        choleraClampedNonlinear H K Ktilde δ κ d t y‖ ≤ L * ‖x - y‖) ∧
    (∀ ε > 0, ∃ δ₀ > 0, ∀ t : ℝ, ∀ x : EuclideanSpace ℝ (Fin 4),
      ‖x‖ < δ₀ → ‖choleraClampedNonlinear H K Ktilde δ κ d t x‖ ≤ ε * ‖x‖) := by
  let r₀ : ℝ := min K Ktilde / 2
  have hr₀_pos : 0 < r₀ := by positivity
  have hr₀_K : r₀ ≤ K / 2 := by dsimp [r₀]; linarith [min_le_left K Ktilde]
  have hr₀_Kt : r₀ ≤ Ktilde / 2 := by dsimp [r₀]; linarith [min_le_right K Ktilde]
  have hdenK (b : ℝ) : K / 2 ≤ K + clampR r₀ b := by
    linarith [(abs_le.1 (abs_clampR_le hr₀_pos.le b)).1]
  have hdenKt (b : ℝ) : Ktilde / 2 ≤ Ktilde + clampR r₀ b := by
    linarith [(abs_le.1 (abs_clampR_le hr₀_pos.le b)).1]
  obtain ⟨Ad, hAd_pos, hd_bd⟩ := periodic_abs_bound hT hd_cont hd_per
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 ↦ ℝ)
  have hcoord (i : Fin 4) : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 4) ↦ p.2 i :=
    (continuous_apply i).comp (e.continuous.comp continuous_snd)
  have hcont : Continuous (Function.uncurry (choleraClampedNonlinear H K Ktilde δ κ d)) := by
    refine e.symm.continuous.comp (continuous_pi fun i ↦ ?_)
    have hc0 := (continuous_clampR r₀).comp (hcoord 0)
    have hc2 := (continuous_clampR r₀).comp (hcoord 2)
    have hc3 := (continuous_clampR r₀).comp (hcoord 3)
    have hdt : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 4) ↦ d p.1 :=
      hd_cont.comp continuous_fst
    have hden1 : ∀ p : ℝ × EuclideanSpace ℝ (Fin 4), K + clampR r₀ (p.2 2) ≠ 0 :=
      fun p ↦ (by linarith [hdenK (p.2 2)] : 0 < K + clampR r₀ (p.2 2)).ne'
    have hden2 : ∀ p : ℝ × EuclideanSpace ℝ (Fin 4), Ktilde + clampR r₀ (p.2 2) ≠ 0 :=
      fun p ↦ (by linarith [hdenKt (p.2 2)] : 0 < Ktilde + clampR r₀ (p.2 2)).ne'
    fin_cases i <;> dsimp only [Function.uncurry, choleraClampedNonlinear]
    · exact (((hdt.mul hc2).mul (continuous_const.sub hc0)).div
        (continuous_const.add hc2) hden1).sub (((hdt.mul continuous_const).div_const K).mul hc2)
    · exact (((hdt.mul hc2).mul (continuous_const.sub hc0)).div
        (continuous_const.add hc2) hden1).sub (((hdt.mul continuous_const).div_const K).mul hc2)
    · exact (continuous_const.mul (hc2.div (continuous_const.add hc2) hden2)).mul hc3
    · exact (continuous_const.mul (hc2.div (continuous_const.add hc2) hden2)).mul hc3
  let L1 : ℝ := Ad * (2 * r₀ / K + 4 * (H + r₀) / K + H / K)
  let L2 : ℝ := 2 * r₀ / Ktilde + 4 * r₀ / Ktilde
  let Ltot : ℝ := Real.sqrt 4 * (max L1 (max (|δ| * L2) (|κ| * L2)))
  have hL_lip : ∀ t : ℝ, ∀ x y : EuclideanSpace ℝ (Fin 4),
      ‖choleraClampedNonlinear H K Ktilde δ κ d t x -
        choleraClampedNonlinear H K Ktilde δ κ d t y‖ ≤ Ltot * ‖x - y‖ := by
    intro t x y
    let sx := clampR r₀ (x 0); let sy := clampR r₀ (y 0)
    let bx := clampR r₀ (x 2); let by_ := clampR r₀ (y 2)
    let px := clampR r₀ (x 3); let py := clampR r₀ (y 3)
    have hs_lip : |sx - sy| ≤ ‖x - y‖ :=
      (abs_clampR_sub_le r₀ (x 0) (y 0)).trans (abs_apply_le_norm (x - y) 0)
    have hb_lip : |bx - by_| ≤ ‖x - y‖ :=
      (abs_clampR_sub_le r₀ (x 2) (y 2)).trans (abs_apply_le_norm (x - y) 2)
    have hp_lip : |px - py| ≤ ‖x - y‖ :=
      (abs_clampR_sub_le r₀ (x 3) (y 3)).trans (abs_apply_le_norm (x - y) 3)
    have hdiff0 : |(d t * bx * (H - sx) / (K + bx) - (d t * H / K) * bx) -
        (d t * by_ * (H - sy) / (K + by_) - (d t * H / K) * by_)| ≤ L1 * ‖x - y‖ := by
      have hid : (d t * bx * (H - sx) / (K + bx) - (d t * H / K) * bx) -
          (d t * by_ * (H - sy) / (K + by_) - (d t * H / K) * by_) =
          d t * ((bx / (K + bx) * (H - sx) - by_ / (K + by_) * (H - sy)) -
            (H / K) * (bx - by_)) := by ring
      have hHs : |H - sy| ≤ H + r₀ :=
        (abs_sub H sy).trans (by rw [abs_of_pos hH]; linarith [abs_clampR_le hr₀_pos.le (y 0)])
      have hHsub : |(H - sx) - (H - sy)| ≤ ‖x - y‖ := by
        rw [show (H - sx) - (H - sy) = -(sx - sy) by ring, abs_neg]; exact hs_lip
      have hr1 := ratio_prod_sub_le hK hr₀_pos.le (by positivity)
        (abs_clampR_le hr₀_pos.le (x 2)) (hdenK (x 2)) (hdenK (y 2)) hHs hHsub hb_lip
      rw [hid, abs_mul]
      calc |d t| * |(bx / (K + bx) * (H - sx) - by_ / (K + by_) * (H - sy)) - (H / K) * (bx - by_)|
          ≤ Ad * (((2 * r₀ / K) * ‖x - y‖ + (4 * (H + r₀) / K) * ‖x - y‖) +
              (H / K) * ‖x - y‖) := by
            refine mul_le_mul (hd_bd t) ((abs_sub _ _).trans (add_le_add hr1 ?_))
              (abs_nonneg _) hAd_pos.le
            rw [abs_mul, abs_div, abs_of_pos hH, abs_of_pos hK]
            exact mul_le_mul_of_nonneg_left hb_lip (by positivity)
        _ = L1 * ‖x - y‖ := by dsimp only [L1]; ring
    have hdiff_ratio : |bx / (Ktilde + bx) * px - by_ / (Ktilde + by_) * py| ≤ L2 * ‖x - y‖ :=
      (ratio_prod_sub_le hKtilde hr₀_pos.le hr₀_pos.le
        (abs_clampR_le hr₀_pos.le (x 2)) (hdenKt (x 2)) (hdenKt (y 2))
        (abs_clampR_le hr₀_pos.le (y 3)) hp_lip hb_lip).trans_eq (by dsimp only [L2]; ring)
    have hcomp_bd : ‖(choleraClampedNonlinear H K Ktilde δ κ d t x -
        choleraClampedNonlinear H K Ktilde δ κ d t y).ofLp‖ ≤
        max L1 (max (|δ| * L2) (|κ| * L2)) * ‖x - y‖ := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i; rw [PiLp.sub_apply, Real.norm_eq_abs]
      fin_cases i
      · exact hdiff0.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      · exact hdiff0.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      · change |-δ * (bx / (Ktilde + bx)) * px - -δ * (by_ / (Ktilde + by_)) * py| ≤ _
        rw [show -δ * (bx / (Ktilde + bx)) * px - -δ * (by_ / (Ktilde + by_)) * py =
          (-δ) * (bx / (Ktilde + bx) * px - by_ / (Ktilde + by_) * py) by ring, abs_mul, abs_neg]
        calc |δ| * |bx / (Ktilde + bx) * px - by_ / (Ktilde + by_) * py|
            ≤ (|δ| * L2) * ‖x - y‖ := by
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hdiff_ratio (abs_nonneg δ)
          _ ≤ max L1 (max (|δ| * L2) (|κ| * L2)) * ‖x - y‖ :=
              mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
                (norm_nonneg _)
      · change |κ * (bx / (Ktilde + bx)) * px - κ * (by_ / (Ktilde + by_)) * py| ≤ _
        rw [show κ * (bx / (Ktilde + bx)) * px - κ * (by_ / (Ktilde + by_)) * py =
          κ * (bx / (Ktilde + bx) * px - by_ / (Ktilde + by_) * py) by ring, abs_mul]
        calc |κ| * |bx / (Ktilde + bx) * px - by_ / (Ktilde + by_) * py|
            ≤ (|κ| * L2) * ‖x - y‖ := by
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hdiff_ratio (abs_nonneg κ)
          _ ≤ max L1 (max (|δ| * L2) (|κ| * L2)) * ‖x - y‖ :=
              mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
                (norm_nonneg _)
    exact (norm_toLp_le _).trans ((mul_le_mul_of_nonneg_left hcomp_bd (Real.sqrt_nonneg _)).trans_eq
      (by simp only [Ltot, Nat.cast_ofNat]; ring))
  let Cquad : ℝ := Real.sqrt 4 * max (2 * Ad * (K + H) / K ^ 2)
    (max (2 * |δ| / Ktilde) (2 * |κ| / Ktilde))
  have hCquad_nn : 0 ≤ Cquad := by positivity
  have hquad : ∀ t : ℝ, ∀ x : EuclideanSpace ℝ (Fin 4),
      ‖choleraClampedNonlinear H K Ktilde δ κ d t x‖ ≤ Cquad * ‖x‖ ^ 2 := by
    intro t x
    let sc := clampR r₀ (x 0); let bc := clampR r₀ (x 2); let pc := clampR r₀ (x 3)
    have hsc : |sc| ≤ ‖x‖ := (abs_clampR_le_abs hr₀_pos.le (x 0)).trans (abs_apply_le_norm x 0)
    have hbc : |bc| ≤ ‖x‖ := (abs_clampR_le_abs hr₀_pos.le (x 2)).trans (abs_apply_le_norm x 2)
    have hpc : |pc| ≤ ‖x‖ := (abs_clampR_le_abs hr₀_pos.le (x 3)).trans (abs_apply_le_norm x 3)
    have hKb : K / 2 ≤ K + bc := hdenK (x 2)
    have hKtb : Ktilde / 2 ≤ Ktilde + bc := hdenKt (x 2)
    have hq0 : |d t * bc * (H - sc) / (K + bc) - (d t * H / K) * bc| ≤
        (2 * Ad * (K + H) / K ^ 2) * ‖x‖ ^ 2 := by
      have hid : d t * bc * (H - sc) / (K + bc) - (d t * H / K) * bc =
          -(d t * bc * (K * sc + H * bc)) / (K * (K + bc)) := by
        field_simp [(by linarith : K + bc ≠ 0), hK.ne']; ring
      rw [hid, abs_div, abs_neg, abs_mul, abs_mul,
        abs_of_pos (mul_pos hK (show 0 < K + bc by linarith))]
      have hnum : |d t| * |bc| * |K * sc + H * bc| ≤ Ad * ‖x‖ * ((K + H) * ‖x‖) := by
        refine mul_le_mul (mul_le_mul (hd_bd t) hbc (abs_nonneg _) hAd_pos.le) ?_
          (abs_nonneg _) (by positivity)
        calc |K * sc + H * bc| ≤ K * |sc| + H * |bc| :=
              (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_pos hK, abs_of_pos hH])
          _ ≤ (K + H) * ‖x‖ := by nlinarith [hK.le, hH.le]
      calc |d t| * |bc| * |K * sc + H * bc| / (K * (K + bc))
          ≤ Ad * ‖x‖ * ((K + H) * ‖x‖) / (K * (K / 2)) :=
            div_le_div₀ (by positivity) hnum (by positivity) (mul_le_mul_of_nonneg_left hKb hK.le)
        _ = (2 * Ad * (K + H) / K ^ 2) * ‖x‖ ^ 2 := by field_simp [hK.ne']
    have hq_ratio : |bc / (Ktilde + bc) * pc| ≤ (2 / Ktilde) * ‖x‖ ^ 2 := by
      rw [abs_mul, abs_div, abs_of_pos (show 0 < Ktilde + bc by linarith)]
      calc |bc| / (Ktilde + bc) * |pc|
          ≤ (‖x‖ / (Ktilde / 2)) * ‖x‖ :=
            mul_le_mul (div_le_div₀ (norm_nonneg _) hbc (by positivity) hKtb) hpc
              (abs_nonneg _) (by positivity)
        _ = (2 / Ktilde) * ‖x‖ ^ 2 := by ring
    have hcomp : ‖(choleraClampedNonlinear H K Ktilde δ κ d t x).ofLp‖ ≤
        max (2 * Ad * (K + H) / K ^ 2) (max (2 * |δ| / Ktilde) (2 * |κ| / Ktilde)) * ‖x‖ ^ 2 := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i; rw [Real.norm_eq_abs]
      fin_cases i
      · exact hq0.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
      · exact hq0.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
      · change |-δ * (bc / (Ktilde + bc)) * pc| ≤ _
        rw [show -δ * (bc / (Ktilde + bc)) * pc = (-δ) * (bc / (Ktilde + bc) * pc) by ring,
          abs_mul, abs_neg]
        calc |δ| * |bc / (Ktilde + bc) * pc|
            ≤ (2 * |δ| / Ktilde) * ‖x‖ ^ 2 :=
              (mul_le_mul_of_nonneg_left hq_ratio (abs_nonneg δ)).trans_eq (by ring)
          _ ≤ max (2 * Ad * (K + H) / K ^ 2) (max (2 * |δ| / Ktilde) (2 * |κ| / Ktilde)) *
              ‖x‖ ^ 2 :=
              mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (sq_nonneg _)
      · change |κ * (bc / (Ktilde + bc)) * pc| ≤ _
        rw [show κ * (bc / (Ktilde + bc)) * pc = κ * (bc / (Ktilde + bc) * pc) by ring, abs_mul]
        calc |κ| * |bc / (Ktilde + bc) * pc|
            ≤ (2 * |κ| / Ktilde) * ‖x‖ ^ 2 :=
              (mul_le_mul_of_nonneg_left hq_ratio (abs_nonneg κ)).trans_eq (by ring)
          _ ≤ max (2 * Ad * (K + H) / K ^ 2) (max (2 * |δ| / Ktilde) (2 * |κ| / Ktilde)) *
              ‖x‖ ^ 2 :=
              mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (sq_nonneg _)
    exact (norm_toLp_le _).trans ((mul_le_mul_of_nonneg_left hcomp (Real.sqrt_nonneg _)).trans_eq
      (by dsimp only [Cquad]; norm_num; ring))
  refine ⟨hcont, ⟨Ltot, hL_lip⟩, fun ε hε ↦ ⟨ε / (Cquad + 1), by positivity, fun t x hx ↦ ?_⟩⟩
  have h1 : Cquad * ‖x‖ ≤ ε := by
    calc Cquad * ‖x‖ ≤ (Cquad + 1) * ‖x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ ≤ (Cquad + 1) * (ε / (Cquad + 1)) := by gcongr
      _ = ε := mul_div_cancel₀ ε (by positivity)
  calc ‖choleraClampedNonlinear H K Ktilde δ κ d t x‖
      ≤ Cquad * ‖x‖ ^ 2 := hquad t x
    _ = (Cquad * ‖x‖) * ‖x‖ := by ring
    _ ≤ ε * ‖x‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

/-- Transfer of uniform asymptotic stability between two vector fields coinciding on `‖x‖ ≤ r₀`. -/
private lemma uas_of_eqOn_ball {n : ℕ}
    {f₁ f₂ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (heq : ∀ t : ℝ, ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ ≤ r₀ → f₁ t x = f₂ t x)
    (hf₁_cont : Continuous (Function.uncurry f₁))
    {L : ℝ} (hf₁_lip : ∀ t : ℝ, ∀ x y : EuclideanSpace ℝ (Fin n), ‖f₁ t x - f₁ t y‖ ≤ L * ‖x - y‖)
    (huas : IsUniformlyAsymptoticallyStableNonaut f₁ 0) :
    IsUniformlyAsymptoticallyStableNonaut f₂ 0 := by
  obtain ⟨δ_r, hδ_r, hstab_r⟩ := huas.1 (r₀ / 2) (by positivity)
  let δ_stay : ℝ := min δ_r (r₀ / 4)
  have hδ_stay : 0 < δ_stay := lt_min hδ_r (by positivity)
  have hglob_f2 {s : ℝ} (hs : 0 ≤ s) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : ‖x₀‖ < δ_stay) :
      IsNonautSolOn f₂ (ODE.nonautFlowGlobal f₁ s x₀) (Set.Ici s) ∧
        IsNonautSolOn f₁ (ODE.nonautFlowGlobal f₁ s x₀) (Set.Ici s) ∧
        ODE.nonautFlowGlobal f₁ s x₀ s = x₀ := by
    let X : ℝ → EuclideanSpace ℝ (Fin n) := ODE.nonautFlowGlobal f₁ s x₀
    have hX_f1 : IsNonautSolOn f₁ X (Set.Ici s) := fun t _ ↦
      (ODE.hasDerivAt_nonautFlowGlobal hf₁_cont hf₁_lip s x₀ t).hasDerivWithinAt
    have hX_init : X s = x₀ := ODE.nonautFlowGlobal_init f₁ s x₀
    have hX_f2 : IsNonautSolOn f₂ X (Set.Ici s) := fun t ht ↦ by
      have hlt := (hstab_r s hs).2 t ht X (hX_f1.mono fun _ hu ↦ hu.1)
        (by rw [hX_init]; exact hx₀.trans_le (min_le_left _ _)) t ⟨ht, le_rfl⟩
      have hd := hX_f1 t ht
      rwa [heq t (X t) (hlt.le.trans (by linarith))] at hd
    exact ⟨hX_f2, hX_f1, hX_init⟩
  have hstay_sol_Icc {s b : ℝ} (hs : 0 ≤ s) (hsb : s ≤ b) {X : ℝ → EuclideanSpace ℝ (Fin n)}
      (hX : IsNonautSolOn f₂ X (Set.Icc s b)) (hXs : ‖X s‖ < δ_stay) :
      IsNonautSolOn f₁ X (Set.Icc s b) := by
    have hball : ∀ t ∈ Set.Icc s b, ‖X t‖ ≤ r₀ / 2 := by
      intro t₁ ht₁
      by_contra hgt; push Not at hgt
      let S_exit : Set ℝ := {t ∈ Set.Icc s t₁ | r₀ / 2 ≤ ‖X t‖}
      have hX_cont : ContinuousOn X (Set.Icc s t₁) :=
        fun u hu ↦ (hX u ⟨hu.1, hu.2.trans ht₁.2⟩).continuousWithinAt.mono
          (Set.Icc_subset_Icc_right ht₁.2)
      have hS_closed : IsClosed S_exit :=
        hX_cont.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      have hS_bdd : BddBelow S_exit := ⟨s, fun _ hu ↦ hu.1.1⟩
      let tstar := sInf S_exit
      have htstar_mem : tstar ∈ S_exit :=
        hS_closed.csInf_mem ⟨t₁, ⟨ht₁.1, le_rfl⟩, hgt.le⟩ hS_bdd
      have htstar_gt : s < tstar := by
        refine lt_of_le_of_ne htstar_mem.1.1 fun heqs ↦ ?_
        have hXs_r : ‖X s‖ < r₀ / 2 := hXs.trans_le ((min_le_right _ _).trans (by linarith))
        linarith [heqs ▸ htstar_mem.2]
      have hX_le_on : ∀ u ∈ Set.Icc s tstar, ‖X u‖ ≤ r₀ / 2 := by
        intro u hu
        rcases eq_or_lt_of_le hu.2 with rfl | hlt
        · refine ContinuousWithinAt.closure_le (by rwa [closure_Ioo htstar_gt.ne])
            ((hX_cont.norm tstar htstar_mem.1).mono
              (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc_right htstar_mem.1.2)))
            continuousWithinAt_const fun v hv ↦ ?_
          by_contra hv_ge; push Not at hv_ge
          exact notMem_of_lt_csInf hv.2 hS_bdd
            ⟨⟨hv.1.le, hv.2.le.trans htstar_mem.1.2⟩, hv_ge.le⟩
        · by_contra hu_ge; push Not at hu_ge
          exact notMem_of_lt_csInf hlt hS_bdd ⟨⟨hu.1, hu.2.trans htstar_mem.1.2⟩, hu_ge.le⟩
      have hX_f1 : IsNonautSolOn f₁ X (Set.Icc s tstar) := fun u hu ↦ by
        have hd := (hX u ⟨hu.1, hu.2.trans (htstar_mem.1.2.trans ht₁.2)⟩).mono
          (Set.Icc_subset_Icc_right (htstar_mem.1.2.trans ht₁.2))
        rwa [← heq u (X u) ((hX_le_on u hu).trans (by linarith))] at hd
      have hX_lt := (hstab_r s hs).2 tstar htstar_gt.le X hX_f1
        (hXs.trans_le (min_le_left _ _)) tstar ⟨htstar_gt.le, le_rfl⟩
      linarith [htstar_mem.2]
    intro t ht; have hd := hX t ht; rwa [← heq t (X t) ((hball t ht).trans (by linarith))] at hd
  refine ⟨fun ε hε ↦ ?_, ?_⟩
  · obtain ⟨δ₁, hδ₁, hstab₁⟩ := huas.1 ε hε
    refine ⟨min δ₁ δ_stay, lt_min hδ₁ hδ_stay,
      fun s hs ↦ ⟨fun x₀ hx₀ ↦ ?_, fun b hsb X hX hXs t ht ↦ ?_⟩⟩
    · obtain ⟨hX_f2, hX_f1, hX_init⟩ := hglob_f2 hs (hx₀.trans_le (min_le_right _ _))
      exact ⟨ODE.nonautFlowGlobal f₁ s x₀, hX_f2, hX_init, fun t ht ↦
        (hstab₁ s hs).2 t ht _ (hX_f1.mono fun _ hu ↦ hu.1)
          (by rw [hX_init]; exact hx₀.trans_le (min_le_left _ _)) t ⟨ht, le_rfl⟩⟩
    · exact (hstab₁ s hs).2 b hsb X (hstay_sol_Icc hs hsb hX (hXs.trans_le (min_le_right _ _)))
        (hXs.trans_le (min_le_left _ _)) t ht
  · obtain ⟨δ₀, hδ₀, _, hattr₀⟩ := huas.2
    refine ⟨min δ₀ δ_stay, lt_min hδ₀ hδ_stay, fun s hs x₀ hx₀ ↦ ?_, fun ε hε ↦ ?_⟩
    · obtain ⟨hX_f2, _, hX_init⟩ := hglob_f2 hs (hx₀.trans_le (min_le_right _ _))
      exact ⟨ODE.nonautFlowGlobal f₁ s x₀, hX_f2, hX_init⟩
    · obtain ⟨τ, hτ, hlag⟩ := hattr₀ ε hε
      exact ⟨τ, hτ, fun s hs b hb X hX hXs t ht ↦
        hlag s hs b hb X (hstay_sol_Icc hs (by linarith) hX (hXs.trans_le (min_le_right _ _)))
          (hXs.trans_le (min_le_left _ _)) t ht⟩

/-- Uniform asymptotic stability of `\dot{X} = A(t) X + F(t, X)` for the cholera model follows
from uniform asymptotic stability of the `2 × 2` infected–vibrio subsystem Eq. (29). -/
theorem cholera_uas_of_subsystem_uas {H n r ν K Ktilde δ κ ξ T : ℝ} {d e m : ℝ → ℝ}
    (hT : 0 < T) (hH : 0 < H) (hn : 0 < n) (hν : 0 < ν) (hK : 0 < K) (hKtilde : 0 < Ktilde)
    (hd_cont : Continuous d) (he_cont : Continuous e) (hm_cont : Continuous m)
    (hd_per : Function.Periodic d T) (he_per : Function.Periodic e T)
    (hm_per : Function.Periodic m T)
    (hsub_uas : IsUniformlyAsymptoticallyStableNonaut
      (linearField (choleraSubsystemMatrix H r K d e m)) 0) :
    IsUniformlyAsymptoticallyStableNonaut
      (choleraTranslatedField H n r ν K Ktilde δ κ d e m ξ) 0 := by
  have hlin4_uas := cholera_linear_uas_of_subsystem (ξ := ξ) hT hH hK hn hν hd_cont he_cont hm_cont
    hd_per hsub_uas
  let A4 := choleraLinearMatrix H n r ν K ξ d e m
  have hA4_cont : Continuous A4 := continuous_choleraLinearMatrix hd_cont he_cont hm_cont
  have hA4_per : Function.Periodic A4 T := periodic_choleraLinearMatrix hd_per he_per hm_per
  let F_c := choleraClampedNonlinear H K Ktilde δ κ d
  obtain ⟨hFc_cont, ⟨LF, hFc_lip⟩, hFc_small⟩ :=
    choleraClampedNonlinear_props hT hH hK hKtilde hd_cont hd_per
  let r₀ : ℝ := min K Ktilde / 2
  have hr₀_pos : 0 < r₀ := by positivity
  have huas_clamped : IsUniformlyAsymptoticallyStableNonaut
      (fun t x ↦ linearField A4 t x + F_c t x) 0 :=
    thm4_2_uniform_asymptotic_stability hA4_cont hFc_cont hr₀_pos
      (fun t x _ y _ ↦ hFc_lip t x y) hFc_small hlin4_uas
  have hf_cont : Continuous (Function.uncurry fun t x ↦ linearField A4 t x + F_c t x) := by
    let e4 := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 ↦ ℝ)
    have hlin_c : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 4) ↦ linearField A4 p.1 p.2 := by
      refine e4.symm.continuous.comp (continuous_pi fun i ↦ ?_)
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      have hA_c (j : Fin 4) : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 4) ↦ A4 p.1 i j :=
        (continuous_apply j).comp ((continuous_apply i).comp (hA4_cont.comp continuous_fst))
      have hx_c (j : Fin 4) : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 4) ↦ p.2 j :=
        (continuous_apply j).comp (e4.continuous.comp continuous_snd)
      have h01 : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 4) ↦
          A4 p.1 i 0 * p.2 0 + A4 p.1 i 1 * p.2 1 :=
        Continuous.add (Continuous.mul (hA_c 0) (hx_c 0)) (Continuous.mul (hA_c 1) (hx_c 1))
      exact (h01.add (Continuous.mul (hA_c 2) (hx_c 2))).add (Continuous.mul (hA_c 3) (hx_c 3))
    exact hlin_c.add hFc_cont
  obtain ⟨CA, hCA⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hA4_cont.continuousOn
  have hA4_bd : ∀ t : ℝ, ‖A4 t‖ ≤ max CA 0 := fun t ↦ by
    obtain ⟨u, hu, htu⟩ := hA4_per.exists_mem_Ico hT t 0
    rw [zero_add] at hu
    exact (by simpa [htu] using hCA u (Ico_subset_Icc_self hu) : ‖A4 t‖ ≤ CA).trans
      (le_max_left _ _)
  have hf_lip : ∀ t : ℝ, ∀ x y : EuclideanSpace ℝ (Fin 4),
      ‖(linearField A4 t x + F_c t x) - (linearField A4 t y + F_c t y)‖ ≤
        (Real.sqrt 4 * max CA 0 + LF) * ‖x - y‖ := fun t x y ↦ by
    rw [show (linearField A4 t x + F_c t x) - (linearField A4 t y + F_c t y) =
      linearField A4 t (x - y) + (F_c t x - F_c t y) by
        ext i; simp [linearField_apply, Matrix.mulVec_sub]; ring]
    calc ‖linearField A4 t (x - y) + (F_c t x - F_c t y)‖
        ≤ Real.sqrt 4 * ‖A4 t‖ * ‖x - y‖ + LF * ‖x - y‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_toLp_mulVec_le (A4 t) (x - y)) (hFc_lip t x y))
      _ ≤ Real.sqrt 4 * max CA 0 * ‖x - y‖ + LF * ‖x - y‖ := by gcongr; exact hA4_bd t
      _ = (Real.sqrt 4 * max CA 0 + LF) * ‖x - y‖ := by ring
  exact uas_of_eqOn_ball hr₀_pos
    (fun t x hx ↦ by
      rw [choleraTranslatedField_def]; congr 1
      exact choleraClampedNonlinear_eq_of_norm_le hK hKtilde d t hx)
    hf_cont hf_lip huas_clamped

end Papers.arxiv_1705_02373
