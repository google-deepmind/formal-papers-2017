module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J J H Bashingwa, A H Kara, "A basis of
   hierarchy of generalized symmetries and their conservation laws for the (3+1)-dimensional
   diffusion equation", arXiv:1712.02117v1, https://arxiv.org/abs/1712.02117. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1712_02117.HierarchyRelations

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Explicit Jet Characteristics and Third-Order Symmetries (Part 1: 1–60)

This module constructs explicit polynomial generators and normal-form evaluators on the spatial
jet ring `JetPoly`, proves the exact bridge from `evalWTerm`, `evalWForm`, and `evalWFormDiv`
through `opToJetChar` together with heat-invariance, heat-solution preservation, non-invariance
witnesses, and triangular linear independence for rationally scaled normal forms, and formalizes
the first sixty third-order generalized symmetry operators and characteristics (`thirdSymm1Op`,
`thirdSymm1Char`), under standard Lean axioms.

## Main declarations

- `jetCoord`, `jetT`, `jetX`, `jetY`, `jetZ`, `jetDeriv`, `jetTerm`, `evalJetForm`,
  `evalJetFormDiv`: explicit coordinate and spatial-derivative generators on `JetPoly` and
  linear evaluation of `WForm` normal forms.
- `opToJetChar_evalWTerm`, `opToJetChar_evalWForm`, `opToJetChar_evalWFormDiv`,
  `evalJetFormDiv_eq_of_smul`: exact bridge between `spatialOp` normal forms and `JetPoly`
  polynomials.
- `heatCommutator_evalWFormDiv_eq_zero`, `isInvariantJetPoly_evalJetFormDiv_of_heatComm`,
  `isInvariantJetPoly_evalJetForm_of_heatComm`, `preserves_heatSolution_evalWFormDiv`,
  `not_isInvariantJetPoly_evalJetFormDiv_of_wformCoeff_ne_zero`: computable invariance,
  solution-preservation, and non-invariance criteria for rationally scaled `WForm` operators.
- `linearIndependent_evalWFormDiv_of_pivots`, `linearIndependent_evalJetFormDiv_of_pivots`,
  `linearIndependent_evalJetForm_of_pivots`: triangular pivot linear-independence criteria on
  `spatialOp` and `JetPoly`.
- `thirdSymm1Denom`, `wformThirdSymm1`, `thirdSymm1Op`, `thirdSymm1Char`,
  `thirdSymm1Char_zero`, `thirdSymm1Char_eight`, `thirdSymm1Char_ten`,
  `thirdSymm1Char_twentyFour`, `thirdSymm1Char_twentyEight`: the first sixty third-order
  generalized symmetry operators and jet characteristics with explicit polynomial unfoldings.
- `wformHeatComm_wformThirdSymm1`, `heatCommutator_thirdSymm1Op`,
  `isInvariantJetPoly_thirdSymm1Char`, `preserves_heatSolution_thirdSymm1Op`,
  `linearIndependent_thirdSymm1Op`, `linearIndependent_thirdSymm1Char`: vanishing heat
  commutators, jet invariance, preservation of smooth heat solutions, and `ℝ`-linear
  independence of all sixty operators and characteristics.

## Source correspondence

- `main.tex` (`arXiv:1712.02117v1`), Section 1 (Proposition 1.1),
  Section 3 (invariance condition), and Section 3.3 (`Q^3_1` through `Q^3_{60}`, lines 856–1193).

## Formalization notes

- Line 877 (`Q^3_9`, index `8` in `arXiv:1712.02117v1`): `main.tex` prints
  `-4t^2(x U_{xy} + y U_{xx})`; `wformThirdSymm1 8` and `thirdSymm1Char_eight` formalize the
  invariant characteristic with `-4t^2 x U_{xy} - 2t^2 y U_{xx}`.
- Line 882 (`Q^3_{11}`, index `10` in `arXiv:1712.02117v1`): `main.tex` prints
  `4t^2 y U_{xxy} - 4t^2 z U_{xxy}`; `wformThirdSymm1 10` and `thirdSymm1Char_ten` formalize the
  invariant characteristic with `4t^2 y U_{xxz} - 4t^2 z U_{xxy}`.
- Line 953 (`Q^3_{25}`, index `24` in `arXiv:1712.02117v1`): `main.tex` prints
  `+(3/4) xyz U_z - (3/4) xz^2 U_y`; `wformThirdSymm1 24` and
  `thirdSymm1Char_twentyFour` formalize the invariant characteristic with
  `+(4/3) xyz U_z - (4/3) xz^2 U_y`.
- Line 985 (`Q^3_{29}`, index `28` in `arXiv:1712.02117v1`): `main.tex` prints
  `+(3/2) yz^2 U_x`; `wformThirdSymm1 28` and `thirdSymm1Char_twentyEight` formalize the
  invariant characteristic with `+(1/2) yz^2 U_x`.
-/

public section

namespace Papers.arxiv_1712_02117

/-! ### 1. Explicit `JetPoly` Characteristic Infrastructure -/

/-- Spacetime coordinate generator $x_i$ (`0 = t, 1 = x, 2 = y, 3 = z`) in `JetPoly`. -/
@[expose]
noncomputable def jetCoord (i : Fin 4) : JetPoly := MvPolynomial.X (Sum.inl i)
theorem jetCoord_def (i : Fin 4) : jetCoord i = MvPolynomial.X (Sum.inl i) := by rfl
/-- Time coordinate $t$ in `JetPoly`. -/
noncomputable abbrev jetT : JetPoly := jetCoord 0
/-- Spatial coordinate $x$ in `JetPoly`. -/
noncomputable abbrev jetX : JetPoly := jetCoord 1
/-- Spatial coordinate $y$ in `JetPoly`. -/
noncomputable abbrev jetY : JetPoly := jetCoord 2
/-- Spatial coordinate $z$ in `JetPoly`. -/
noncomputable abbrev jetZ : JetPoly := jetCoord 3

/-- Spatial jet derivative variable $U_{x^{b_0} y^{b_1} z^{b_2}}$ in `JetPoly`. -/
@[expose]
noncomputable def jetDeriv (b0 b1 b2 : ℕ) : JetPoly :=
  MvPolynomial.X (Sum.inr (Finsupp.single 0 b0 + Finsupp.single 1 b1 + Finsupp.single 2 b2))
theorem jetDeriv_def (b0 b1 b2 : ℕ) : jetDeriv b0 b1 b2 =
    MvPolynomial.X (Sum.inr (Finsupp.single 0 b0 + Finsupp.single 1 b1 + Finsupp.single 2 b2)) := by
  rfl

/-- Explicit `JetPoly` monomial $t^{a_0} x^{a_1} y^{a_2} z^{a_3} U_{x^{b_0} y^{b_1} z^{b_2}}$
associated to a normal-form Weyl monomial `t : WTerm`. -/
@[expose]
noncomputable def jetTerm (t : WTerm) : JetPoly :=
  jetCoord 0 ^ t.a0 * jetCoord 1 ^ t.a1 * jetCoord 2 ^ t.a2 * jetCoord 3 ^ t.a3 *
    jetDeriv t.b0 t.b1 t.b2
theorem jetTerm_def (t : WTerm) : jetTerm t = jetCoord 0 ^ t.a0 * jetCoord 1 ^ t.a1 *
    jetCoord 2 ^ t.a2 * jetCoord 3 ^ t.a3 * jetDeriv t.b0 t.b1 t.b2 := by rfl

/-- Evaluate an integer-coefficient `WForm` normal form directly as a polynomial in `JetPoly`. -/
@[expose]
noncomputable def evalJetForm (f : WForm) : JetPoly :=
  f.foldr (fun tc acc ↦ (tc.2 : ℝ) • jetTerm tc.1 + acc) 0
@[simp] theorem evalJetForm_nil : evalJetForm [] = 0 := by rfl
@[simp] theorem evalJetForm_cons (tc : WTerm × ℤ) (tl : WForm) :
    evalJetForm (tc :: tl) = (tc.2 : ℝ) • jetTerm tc.1 + evalJetForm tl := by rfl

/-- Evaluate a `WForm` normal form scaled by `(d : ℝ)⁻¹` directly in `JetPoly`. -/
@[expose]
noncomputable def evalJetFormDiv (d : ℕ) (f : WForm) : JetPoly := (d : ℝ)⁻¹ • evalJetForm f
theorem evalJetFormDiv_def (d : ℕ) (f : WForm) :
    evalJetFormDiv d f = (d : ℝ)⁻¹ • evalJetForm f := by rfl

private theorem xOp_pow_apply_jet (i : Fin 4) (k : ℕ) (q : MvPolynomial (Fin 4) ℝ) :
    ((xOp i ^ k : WeylOp) : Module.End ℝ (MvPolynomial (Fin 4) ℝ)) q =
      MvPolynomial.X i ^ k * q := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Subalgebra.coe_mul, mul_apply_eq_comp, ih, coe_xOp,
      MvPolynomial.weylMulX_apply, pow_succ', mul_assoc]

/-- The operator-to-jet map `opToJetChar` sends `evalWTerm t` to `jetTerm t`. -/
@[simp] theorem opToJetChar_evalWTerm (t : WTerm) : opToJetChar (evalWTerm t) = jetTerm t := by
  let p : MvPolynomial (Fin 4) ℝ :=
    MvPolynomial.X 0 ^ t.a0 * MvPolynomial.X 1 ^ t.a1 *
      MvPolynomial.X 2 ^ t.a2 * MvPolynomial.X 3 ^ t.a3
  let β : Fin 3 →₀ ℕ := Finsupp.single 0 t.b0 + Finsupp.single 1 t.b1 + Finsupp.single 2 t.b2
  have hx : xOp 0 ^ t.a0 * xOp 1 ^ t.a1 * xOp 2 ^ t.a2 * xOp 3 ^ t.a3 = mulLeftOp p := by
    apply Subtype.ext; apply LinearMap.ext; intro q
    simp only [Subalgebra.coe_mul, mul_apply_eq_comp, xOp_pow_apply_jet, coe_mulLeftOp,
      LinearMap.mulLeft_apply, p, mul_assoc]
  have hd : dOp (0 : Fin 3).succ ^ t.b0 * dOp (1 : Fin 3).succ ^ t.b1 *
      dOp (2 : Fin 3).succ ^ t.b2 = dMonomialOp (embedSpatial β) :=
    Subtype.ext (by simp [β, embedSpatial_add, embedSpatial_single,
      MvPolynomial.weylPderivMonomial_add])
  have heq : evalWTerm t =
      ⟨(mulLeftOp p * dMonomialOp (embedSpatial β) : WeylOp).1,
        spatialOp.mul_mem (mulLeftOp_mem_spatialOp p) (dMonomialOp_embedSpatial_mem_spatialOp β)⟩ :=
    spatialToWeyl_injective (by
      change spatialToWeyl
          (spatialXOp 0 ^ t.a0 * spatialXOp 1 ^ t.a1 * spatialXOp 2 ^ t.a2 * spatialXOp 3 ^ t.a3 *
            spatialDOp 0 ^ t.b0 * spatialDOp 1 ^ t.b1 * spatialDOp 2 ^ t.b2) =
        mulLeftOp p * dMonomialOp (embedSpatial β)
      simp only [map_mul, map_pow, spatialToWeyl_spatialXOp, spatialToWeyl_spatialDOp]
      rw [mul_assoc (xOp 0 ^ t.a0 * xOp 1 ^ t.a1 * xOp 2 ^ t.a2 * xOp 3 ^ t.a3),
        mul_assoc (xOp 0 ^ t.a0 * xOp 1 ^ t.a1 * xOp 2 ^ t.a2 * xOp 3 ^ t.a3), hx, hd])
  rw [heq, opToJetChar_mulLeft_dMonomial]
  simp [p, β, jetTerm, jetCoord, jetDeriv, mul_assoc]

/-- The operator-to-jet map `opToJetChar` intertwines `evalWForm` with `evalJetForm`. -/
@[simp] theorem opToJetChar_evalWForm (f : WForm) : opToJetChar (evalWForm f) = evalJetForm f := by
  induction f with
  | nil => rw [evalWForm_nil, map_zero, evalJetForm_nil]
  | cons tc tl ih =>
    have hcons : evalWForm (tc :: tl) = (tc.2 : ℝ) • evalWTerm tc.1 + evalWForm tl := rfl
    rw [hcons, map_add, map_smul, opToJetChar_evalWTerm, ih, evalJetForm_cons]

/-- The operator-to-jet map `opToJetChar` intertwines `evalWFormDiv` with `evalJetFormDiv`. -/
@[simp] theorem opToJetChar_evalWFormDiv (d : ℕ) (f : WForm) :
    opToJetChar (evalWFormDiv d f) = evalJetFormDiv d f := by
  have hdiv : evalWFormDiv d f = (d : ℝ)⁻¹ • evalWForm f := rfl
  rw [hdiv, map_smul, opToJetChar_evalWForm, evalJetFormDiv_def]

/-- Denominator-clearing identity reducing `evalJetFormDiv d f = Q` to `evalJetForm f = d • Q`. -/
theorem evalJetFormDiv_eq_of_smul {d : ℕ} (hd : d ≠ 0) {f : WForm} {Q : JetPoly}
    (h : evalJetForm f = (d : ℝ) • Q) : evalJetFormDiv d f = Q := by
  have hdr : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  rw [evalJetFormDiv_def, h, inv_smul_smul₀ hdr]

/-- If `wformHeatComm f = []`, then the rationally scaled operator `evalWFormDiv d f` has
vanishing heat commutator in `spatialOp`. -/
theorem heatCommutator_evalWFormDiv_eq_zero {d : ℕ} {f : WForm} (h : wformHeatComm f = []) :
    heatCommutator (evalWFormDiv d f) = 0 := by
  have hdiv : evalWFormDiv d f = (d : ℝ)⁻¹ • evalWForm f := rfl
  rw [hdiv, heatCommutator_smul, ← evalWForm_heatComm, h, evalWForm_nil, smul_zero]

/-- If `wformHeatComm f = []`, then `evalJetFormDiv d f` satisfies the heat-invariance condition
`IsInvariantJetPoly`. -/
theorem isInvariantJetPoly_evalJetFormDiv_of_heatComm {d : ℕ} {f : WForm}
    (h : wformHeatComm f = []) : IsInvariantJetPoly (evalJetFormDiv d f) := by
  rw [← opToJetChar_evalWFormDiv, isInvariantJetPoly_def, ← opToJetChar_commutator_heatOp,
    heatCommutator_evalWFormDiv_eq_zero h, map_zero]

/-- If `wformHeatComm f = []`, then `evalJetForm f` satisfies `IsInvariantJetPoly`. -/
theorem isInvariantJetPoly_evalJetForm_of_heatComm {f : WForm} (h : wformHeatComm f = []) :
    IsInvariantJetPoly (evalJetForm f) := by
  simpa [evalJetFormDiv_def] using isInvariantJetPoly_evalJetFormDiv_of_heatComm (d := 1) h

/-- If `wformHeatComm f = []`, then `evalWFormDiv d f` maps every smooth heat solution to a smooth
heat solution. -/
theorem preserves_heatSolution_evalWFormDiv {d : ℕ} {f : WForm} (h : wformHeatComm f = [])
    {u : (Fin 4 → ℝ) → ℝ} (hu : IsHeatSolution u) :
    IsHeatSolution (evalWeylOp (spatialToWeyl (evalWFormDiv d f)) u) := by
  have hcomm : heatOp * spatialToWeyl (evalWFormDiv d f) =
      spatialToWeyl (evalWFormDiv d f) * heatOp := by
    rw [← sub_eq_zero, ← spatialToWeyl_heatCommutator, heatCommutator_evalWFormDiv_eq_zero h,
      spatialToWeyl_zero]
  exact evalWeylOp_mem_heatSolutions_of_commute hcomm hu

/-- Computable non-invariance witness: if `d ≠ 0` and `wformHeatComm f` has a nonzero normal-form
coefficient at some `t : WTerm`, then `evalJetFormDiv d f` is not heat-invariant. -/
theorem not_isInvariantJetPoly_evalJetFormDiv_of_wformCoeff_ne_zero {d : ℕ} (hd : d ≠ 0)
    {f : WForm} {t : WTerm} (ht : wformCoeff t (wformHeatComm f) ≠ 0) :
    ¬ IsInvariantJetPoly (evalJetFormDiv d f) := by
  rw [← opToJetChar_evalWFormDiv, isInvariantJetPoly_def, ← opToJetChar_commutator_heatOp]
  intro h0
  have hcomm0 : heatCommutator (evalWFormDiv d f) = 0 :=
    opToJetChar_injective (h0.trans (LinearMap.map_zero opToJetChar).symm)
  have hdiv : evalWFormDiv d f = (d : ℝ)⁻¹ • evalWForm f := rfl
  rw [hdiv, heatCommutator_smul, ← evalWForm_heatComm, smul_eq_zero] at hcomm0
  have heval0 : evalWForm (wformHeatComm f) = 0 :=
    hcomm0.resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr hd))
  have hc := congrArg (wtermCoeffLinear t) heval0
  rw [wtermCoeffLinear_evalWForm, map_zero] at hc
  exact ht (Int.cast_eq_zero.mp hc)

private theorem linearIndependent_smul_of_ne_zero {ι M : Type*} [AddCommGroup M] [Module ℝ M]
    {v : ι → M} (hv : LinearIndependent ℝ v) {c : ι → ℝ} (hc : ∀ i, c i ≠ 0) :
    LinearIndependent ℝ (fun i ↦ c i • v i) := by
  rw [linearIndependent_iff'] at hv ⊢
  intro s g hsum i hi
  have hsum' : ∑ j ∈ s, (g j * c j) • v j = 0 := by simpa only [mul_smul] using hsum
  exact (mul_eq_zero.mp (hv s (fun j ↦ g j * c j) hsum' i hi)).resolve_right (hc i)

/-- Computable pivot-list linear-independence criterion for rationally scaled `WForm` operators
`evalWFormDiv (d k) (f k)` in `spatialOp`. -/
theorem linearIndependent_evalWFormDiv_of_pivots {m : ℕ} (d : Fin m → ℕ) (f : Fin m → WForm)
    (pivs : List (Fin m × WTerm)) (hd : ∀ k, d k ≠ 0)
    (hpiv : isValidTriangularPivots m f pivs = true) :
    LinearIndependent ℝ (fun k ↦ evalWFormDiv (d k) (f k)) := by
  have hdiv : (fun k ↦ evalWFormDiv (d k) (f k)) = fun k ↦ (d k : ℝ)⁻¹ • evalWForm (f k) := rfl
  rw [hdiv]
  exact linearIndependent_smul_of_ne_zero (linearIndependent_evalWForm_of_pivots f pivs hpiv)
    fun k ↦ inv_ne_zero (Nat.cast_ne_zero.mpr (hd k))

/-- Computable pivot-list linear-independence criterion for rationally scaled jet characteristics
`evalJetFormDiv (d k) (f k)` in `JetPoly`. -/
theorem linearIndependent_evalJetFormDiv_of_pivots {m : ℕ} (d : Fin m → ℕ) (f : Fin m → WForm)
    (pivs : List (Fin m × WTerm)) (hd : ∀ k, d k ≠ 0)
    (hpiv : isValidTriangularPivots m f pivs = true) :
    LinearIndependent ℝ (fun k ↦ evalJetFormDiv (d k) (f k)) := by
  have heq : (fun k ↦ evalJetFormDiv (d k) (f k)) =
      opToJetChar ∘ fun k ↦ evalWFormDiv (d k) (f k) :=
    funext fun k ↦ (opToJetChar_evalWFormDiv (d k) (f k)).symm
  rw [heq]
  exact (linearIndependent_evalWFormDiv_of_pivots d f pivs hd hpiv).map' opToJetChar
    (LinearMap.ker_eq_bot.mpr opToJetChar_injective)

/-- Computable pivot-list linear-independence criterion for unscaled jet characteristics
`evalJetForm (f k)` in `JetPoly`. -/
theorem linearIndependent_evalJetForm_of_pivots {m : ℕ} (f : Fin m → WForm)
    (pivs : List (Fin m × WTerm)) (hpiv : isValidTriangularPivots m f pivs = true) :
    LinearIndependent ℝ (fun k ↦ evalJetForm (f k)) := by
  have heq : (fun k ↦ evalJetForm (f k)) = opToJetChar ∘ fun k ↦ evalWForm (f k) :=
    funext fun k ↦ (opToJetChar_evalWForm (f k)).symm
  rw [heq]
  exact (linearIndependent_evalWForm_of_pivots f pivs hpiv).map' opToJetChar
    (LinearMap.ker_eq_bot.mpr opToJetChar_injective)

/-! ### 2. First Batch of Third-Order Generalized Symmetries (`k : Fin 60`) -/

/-- Positive integer denominators (`1`, `2`, or `6`) clearing rational coefficients for the first
sixty third-order generalized symmetries. -/
@[expose]
def thirdSymm1Denom (k : Fin 60) : ℕ :=
  match k.val with
  | 1 | 2 | 3 | 6 | 7 | 8 | 15 | 20 | 21 | 22 | 23 | 25 | 26 | 27 | 28 | 59 => 2
  | 24 => 6
  | _ => 1

/-- Every denominator `thirdSymm1Denom k` is nonzero. -/
theorem thirdSymm1Denom_ne_zero : ∀ k : Fin 60, thirdSymm1Denom k ≠ 0 := by decide

/-- Integer-cleared canonical `WForm` numerators for the first sixty third-order generalized
symmetry operators. -/
@[expose]
def wformThirdSymm1 (k : Fin 60) : WForm :=
  match k.val with
  | 0 => [(⟨0,3,0,0,0,0,0⟩, 1), (⟨1,1,0,0,0,0,0⟩, 6), (⟨1,2,0,0,1,0,0⟩, 6), (⟨2,0,0,0,1,0,0⟩, 12),
      (⟨2,1,0,0,2,0,0⟩, 12), (⟨3,0,0,0,3,0,0⟩, 8)]
  | 1 => [(⟨0,2,1,0,0,0,0⟩, 1), (⟨1,0,1,0,0,0,0⟩, 2), (⟨1,1,1,0,1,0,0⟩, 4), (⟨1,2,0,0,0,1,0⟩, 2),
      (⟨2,0,0,0,0,1,0⟩, 4), (⟨2,0,1,0,2,0,0⟩, 4), (⟨2,1,0,0,1,1,0⟩, 8), (⟨3,0,0,0,2,1,0⟩, 8)]
  | 2 => [(⟨0,2,0,1,0,0,0⟩, 1), (⟨1,0,0,1,0,0,0⟩, 2), (⟨1,1,0,1,1,0,0⟩, 4), (⟨1,2,0,0,0,0,1⟩, 2),
      (⟨2,0,0,0,0,0,1⟩, 4), (⟨2,0,0,1,2,0,0⟩, 4), (⟨2,1,0,0,1,0,1⟩, 8), (⟨3,0,0,0,2,0,1⟩, 8)]
  | 3 => [(⟨0,1,0,2,1,0,0⟩, -2), (⟨0,2,0,0,0,0,0⟩, 1), (⟨0,2,0,1,0,0,1⟩, 2), (⟨1,0,0,0,0,0,0⟩, 2),
      (⟨1,0,0,1,0,0,1⟩, 4), (⟨1,0,0,2,2,0,0⟩, -4), (⟨1,2,0,0,0,0,2⟩, 4), (⟨2,0,0,0,0,0,2⟩, 8),
      (⟨2,0,0,0,2,0,0⟩, -4), (⟨2,0,0,1,2,0,1⟩, -8), (⟨2,1,0,0,1,0,2⟩, 8)]
  | 4 => [(⟨0,0,3,0,0,0,0⟩, 1), (⟨0,2,1,0,0,0,0⟩, -3), (⟨1,0,2,0,0,1,0⟩, 6),
      (⟨1,1,1,0,1,0,0⟩, -12), (⟨1,2,0,0,0,1,0⟩, -6), (⟨2,0,1,0,0,2,0⟩, 12),
      (⟨2,0,1,0,2,0,0⟩, -12), (⟨2,1,0,0,1,1,0⟩, -24), (⟨3,0,0,0,0,3,0⟩, 8),
      (⟨3,0,0,0,2,1,0⟩, -24)]
  | 5 => [(⟨0,1,2,0,0,0,0⟩, 3), (⟨0,3,0,0,0,0,0⟩, -1), (⟨1,0,2,0,1,0,0⟩, 6),
      (⟨1,1,1,0,0,1,0⟩, 12), (⟨1,2,0,0,1,0,0⟩, -6), (⟨2,0,1,0,1,1,0⟩, 24), (⟨2,1,0,0,0,2,0⟩, 12),
      (⟨2,1,0,0,2,0,0⟩, -12), (⟨3,0,0,0,1,2,0⟩, 24), (⟨3,0,0,0,3,0,0⟩, -8)]
  | 6 => [(⟨0,0,2,1,0,0,0⟩, 1), (⟨0,2,0,1,0,0,0⟩, -1), (⟨1,0,1,1,0,1,0⟩, 4), (⟨1,0,2,0,0,0,1⟩, 2),
      (⟨1,1,0,1,1,0,0⟩, -4), (⟨1,2,0,0,0,0,1⟩, -2), (⟨2,0,0,1,0,2,0⟩, 4), (⟨2,0,0,1,2,0,0⟩, -4),
      (⟨2,0,1,0,0,1,1⟩, 8), (⟨2,1,0,0,1,0,1⟩, -8), (⟨3,0,0,0,0,2,1⟩, 8), (⟨3,0,0,0,2,0,1⟩, -8)]
  | 7 => [(⟨0,0,1,2,0,1,0⟩, -2), (⟨0,0,2,0,0,0,0⟩, 1), (⟨0,0,2,1,0,0,1⟩, 2), (⟨0,1,0,2,1,0,0⟩, 2),
      (⟨0,2,0,0,0,0,0⟩, -1), (⟨0,2,0,1,0,0,1⟩, -2), (⟨1,0,0,2,0,2,0⟩, -4), (⟨1,0,0,2,2,0,0⟩, 4),
      (⟨1,0,2,0,0,0,2⟩, 4), (⟨1,2,0,0,0,0,2⟩, -4), (⟨2,0,0,0,0,2,0⟩, -4), (⟨2,0,0,0,2,0,0⟩, 4),
      (⟨2,0,0,1,0,2,1⟩, -8), (⟨2,0,0,1,2,0,1⟩, 8), (⟨2,0,1,0,0,1,2⟩, 8), (⟨2,1,0,0,1,0,2⟩, -8)]
  | 8 => [(⟨0,0,1,2,0,0,0⟩, 1), (⟨0,2,1,0,0,0,0⟩, -1), (⟨1,0,0,2,0,1,0⟩, 2), (⟨1,0,1,1,0,0,1⟩, 4),
      (⟨1,1,1,0,1,0,0⟩, -4), (⟨1,2,0,0,0,1,0⟩, -2), (⟨2,0,0,1,0,1,1⟩, 8), (⟨2,0,1,0,0,0,2⟩, 4),
      (⟨2,0,1,0,2,0,0⟩, -4), (⟨2,1,0,0,1,1,0⟩, -8), (⟨3,0,0,0,0,1,2⟩, 8), (⟨3,0,0,0,2,1,0⟩, -8)]
  | 9 => [(⟨0,1,1,1,0,0,0⟩, 1), (⟨1,0,1,1,1,0,0⟩, 2), (⟨1,1,0,1,0,1,0⟩, 2), (⟨1,1,1,0,0,0,1⟩, 2),
      (⟨2,0,0,1,1,1,0⟩, 4), (⟨2,0,1,0,1,0,1⟩, 4), (⟨2,1,0,0,0,1,1⟩, 4), (⟨3,0,0,0,1,1,1⟩, 8)]
  | 10 => [(⟨0,0,1,1,0,0,0⟩, 1), (⟨0,2,0,1,0,1,0⟩, -1), (⟨0,2,1,0,0,0,1⟩, 1),
      (⟨1,0,1,0,0,0,1⟩, 4), (⟨1,1,0,1,1,1,0⟩, -4), (⟨1,1,1,0,1,0,1⟩, 4), (⟨2,0,0,0,0,1,1⟩, 4),
      (⟨2,0,0,1,2,1,0⟩, -4), (⟨2,0,1,0,2,0,1⟩, 4)]
  | 11 => [(⟨0,1,0,2,0,1,0⟩, -4), (⟨0,1,1,0,0,0,0⟩, 1), (⟨0,1,1,1,0,0,1⟩, 4),
      (⟨0,2,1,0,1,0,0⟩, -1), (⟨0,3,0,0,0,1,0⟩, 1), (⟨1,0,0,2,1,1,0⟩, -8), (⟨1,0,1,1,1,0,1⟩, 8),
      (⟨1,1,0,1,0,1,1⟩, -8), (⟨1,1,1,0,0,0,2⟩, 8), (⟨1,1,1,0,2,0,0⟩, -4), (⟨1,2,0,0,1,1,0⟩, 4),
      (⟨2,0,0,0,1,1,0⟩, -4), (⟨2,0,0,1,1,1,1⟩, -16), (⟨2,0,1,0,1,0,2⟩, 16), (⟨2,0,1,0,3,0,0⟩, -4),
      (⟨2,1,0,0,2,1,0⟩, 4)]
  | 12 => [(⟨0,0,1,0,0,0,0⟩, 1), (⟨0,1,0,2,1,1,0⟩, 2), (⟨0,1,1,1,1,0,1⟩, -2),
      (⟨0,2,0,0,0,1,0⟩, -1), (⟨0,2,0,1,0,1,1⟩, -2), (⟨0,2,1,0,0,0,2⟩, 2), (⟨1,0,0,1,0,1,1⟩, -4),
      (⟨1,0,0,2,2,1,0⟩, 4), (⟨1,0,1,0,0,0,2⟩, 4), (⟨1,0,1,1,2,0,1⟩, -4), (⟨1,1,0,1,1,1,1⟩, -4),
      (⟨1,1,1,0,1,0,2⟩, 4), (⟨2,0,0,0,2,1,0⟩, 4)]
  | 13 => [(⟨0,0,0,3,0,0,0⟩, 1), (⟨0,2,0,1,0,0,0⟩, -3), (⟨1,0,0,2,0,0,1⟩, 6),
      (⟨1,1,0,1,1,0,0⟩, -12), (⟨1,2,0,0,0,0,1⟩, -6), (⟨2,0,0,1,0,0,2⟩, 12),
      (⟨2,0,0,1,2,0,0⟩, -12), (⟨2,1,0,0,1,0,1⟩, -24), (⟨3,0,0,0,0,0,3⟩, 8),
      (⟨3,0,0,0,2,0,1⟩, -24)]
  | 14 => [(⟨0,1,0,2,0,0,0⟩, 3), (⟨0,3,0,0,0,0,0⟩, -1), (⟨1,0,0,2,1,0,0⟩, 6),
      (⟨1,1,0,1,0,0,1⟩, 12), (⟨1,2,0,0,1,0,0⟩, -6), (⟨2,0,0,1,1,0,1⟩, 24), (⟨2,1,0,0,0,0,2⟩, 12),
      (⟨2,1,0,0,2,0,0⟩, -12), (⟨3,0,0,0,1,0,2⟩, 24), (⟨3,0,0,0,3,0,0⟩, -8)]
  | 15 => [(⟨0,0,0,2,0,0,0⟩, 1), (⟨0,1,0,2,1,0,0⟩, 2), (⟨0,2,0,0,0,0,0⟩, -1),
      (⟨0,2,0,1,0,0,1⟩, -2), (⟨1,0,0,2,2,0,0⟩, 4), (⟨1,2,0,0,0,0,2⟩, -4), (⟨2,0,0,0,0,0,2⟩, -4),
      (⟨2,0,0,0,2,0,0⟩, 4), (⟨2,0,0,1,2,0,1⟩, 8), (⟨2,1,0,0,1,0,2⟩, -8)]
  | 16 => [(⟨0,1,0,1,0,0,0⟩, 1), (⟨0,2,0,1,1,0,0⟩, -1), (⟨0,3,0,0,0,0,1⟩, 1),
      (⟨1,1,0,0,0,0,1⟩, 8), (⟨1,1,0,1,2,0,0⟩, -4), (⟨1,2,0,0,1,0,1⟩, 4), (⟨2,0,0,0,1,0,1⟩, 12),
      (⟨2,0,0,1,3,0,0⟩, -4), (⟨2,1,0,0,2,0,1⟩, 4)]
  | 17 => [(⟨0,0,0,1,0,0,0⟩, 1), (⟨0,2,0,0,0,0,1⟩, -1), (⟨1,1,0,0,1,0,1⟩, -4),
      (⟨2,0,0,0,2,0,1⟩, -4)]
  | 18 => [(⟨0,0,1,2,1,1,0⟩, 4), (⟨0,0,2,1,1,0,1⟩, -4), (⟨0,1,0,0,0,0,0⟩, 1),
      (⟨0,1,0,2,0,2,0⟩, -6), (⟨0,1,1,1,0,1,1⟩, 8), (⟨0,1,2,0,0,0,2⟩, -2), (⟨0,1,2,0,2,0,0⟩, 2),
      (⟨0,2,0,0,1,0,0⟩, -1), (⟨0,2,1,0,1,1,0⟩, -4), (⟨0,3,0,0,0,2,0⟩, 2), (⟨1,0,0,1,1,0,1⟩, -8),
      (⟨1,0,0,2,1,2,0⟩, -4), (⟨1,0,1,1,1,1,1⟩, 16), (⟨1,0,2,0,1,0,2⟩, -12), (⟨1,0,2,0,3,0,0⟩, 4),
      (⟨1,1,0,0,0,0,2⟩, -4), (⟨1,1,0,1,0,2,1⟩, -8), (⟨1,1,1,0,0,1,2⟩, 8), (⟨1,1,1,0,2,1,0⟩, -8),
      (⟨1,2,0,0,1,2,0⟩, 4), (⟨2,0,0,0,1,0,2⟩, -24), (⟨2,0,0,0,3,0,0⟩, 4)]
  | 19 => [(⟨0,0,0,0,0,0,0⟩, 1)]
  | 20 => [(⟨0,1,0,2,0,1,0⟩, 3), (⟨0,1,1,1,0,0,1⟩, -3), (⟨0,2,1,0,1,0,0⟩, 1),
      (⟨0,3,0,0,0,1,0⟩, -1), (⟨1,0,0,2,1,1,0⟩, 6), (⟨1,0,1,0,1,0,0⟩, 2), (⟨1,0,1,1,1,0,1⟩, -6),
      (⟨1,1,0,1,0,1,1⟩, 6), (⟨1,1,1,0,0,0,2⟩, -6), (⟨1,1,1,0,2,0,0⟩, 4), (⟨1,2,0,0,1,1,0⟩, -4),
      (⟨2,0,0,0,1,1,0⟩, 4), (⟨2,0,0,1,1,1,1⟩, 12), (⟨2,0,1,0,1,0,2⟩, -12), (⟨2,0,1,0,3,0,0⟩, 4),
      (⟨2,1,0,0,2,1,0⟩, -4)]
  | 21 => [(⟨0,2,0,1,1,0,0⟩, 1), (⟨0,3,0,0,0,0,1⟩, -1), (⟨1,0,0,1,1,0,0⟩, 2),
      (⟨1,1,0,0,0,0,1⟩, -6), (⟨1,1,0,1,2,0,0⟩, 4), (⟨1,2,0,0,1,0,1⟩, -4), (⟨2,0,0,0,1,0,1⟩, -8),
      (⟨2,0,0,1,3,0,0⟩, 4), (⟨2,1,0,0,2,0,1⟩, -4)]
  | 22 => [(⟨0,1,0,2,1,0,0⟩, 1), (⟨0,2,0,1,0,0,1⟩, -1), (⟨1,0,0,1,0,0,1⟩, -2),
      (⟨1,0,0,2,2,0,0⟩, 2), (⟨1,1,0,0,1,0,0⟩, 2), (⟨1,2,0,0,0,0,2⟩, -2), (⟨2,0,0,0,0,0,2⟩, -4),
      (⟨2,0,0,0,2,0,0⟩, 4), (⟨2,0,0,1,2,0,1⟩, 4), (⟨2,1,0,0,1,0,2⟩, -4)]
  | 23 => [(⟨0,0,1,2,1,1,0⟩, -4), (⟨0,0,2,1,1,0,1⟩, 4), (⟨0,1,0,2,0,2,0⟩, 6),
      (⟨0,1,1,1,0,1,1⟩, -8), (⟨0,1,2,0,0,0,2⟩, 2), (⟨0,1,2,0,2,0,0⟩, -2), (⟨0,2,0,0,1,0,0⟩, 1),
      (⟨0,2,1,0,1,1,0⟩, 4), (⟨0,3,0,0,0,2,0⟩, -2), (⟨1,0,0,0,1,0,0⟩, 2), (⟨1,0,0,1,1,0,1⟩, 8),
      (⟨1,0,0,2,1,2,0⟩, 4), (⟨1,0,1,1,1,1,1⟩, -16), (⟨1,0,2,0,1,0,2⟩, 12), (⟨1,0,2,0,3,0,0⟩, -4),
      (⟨1,1,0,0,0,0,2⟩, 4), (⟨1,1,0,1,0,2,1⟩, 8), (⟨1,1,1,0,0,1,2⟩, -8), (⟨1,1,1,0,2,1,0⟩, 8),
      (⟨1,2,0,0,1,2,0⟩, -4), (⟨2,0,0,0,1,0,2⟩, 24), (⟨2,0,0,0,3,0,0⟩, -4)]
  | 24 => [(⟨0,0,3,0,1,0,0⟩, 1), (⟨0,1,0,2,0,1,0⟩, -8), (⟨0,1,1,1,0,0,1⟩, 8),
      (⟨0,1,2,0,0,1,0⟩, -1), (⟨0,2,1,0,1,0,0⟩, -3), (⟨0,3,0,0,0,1,0⟩, 3), (⟨1,0,0,2,1,1,0⟩, -16),
      (⟨1,0,1,1,1,0,1⟩, 16), (⟨1,0,2,0,1,1,0⟩, 4), (⟨1,1,0,1,0,1,1⟩, -16), (⟨1,1,1,0,0,0,2⟩, 16),
      (⟨1,1,1,0,0,2,0⟩, -4), (⟨1,1,1,0,2,0,0⟩, -12), (⟨1,2,0,0,1,1,0⟩, 12),
      (⟨2,0,0,1,1,1,1⟩, -32), (⟨2,0,1,0,1,0,2⟩, 32), (⟨2,0,1,0,1,2,0⟩, 4), (⟨2,0,1,0,3,0,0⟩, -12),
      (⟨2,1,0,0,0,3,0⟩, -4), (⟨2,1,0,0,2,1,0⟩, 12)]
  | 25 => [(⟨0,0,1,2,0,1,0⟩, 1), (⟨0,0,2,1,0,0,1⟩, -1), (⟨0,1,0,2,1,0,0⟩, -1),
      (⟨0,1,2,0,1,0,0⟩, 1), (⟨0,2,0,1,0,0,1⟩, 1), (⟨0,2,1,0,0,1,0⟩, -1), (⟨1,0,0,2,0,2,0⟩, 2),
      (⟨1,0,0,2,2,0,0⟩, -2), (⟨1,0,2,0,0,0,2⟩, -2), (⟨1,0,2,0,2,0,0⟩, 2), (⟨1,2,0,0,0,0,2⟩, 2),
      (⟨1,2,0,0,0,2,0⟩, -2), (⟨2,0,0,1,0,2,1⟩, 4), (⟨2,0,0,1,2,0,1⟩, -4), (⟨2,0,1,0,0,1,2⟩, -4),
      (⟨2,0,1,0,2,1,0⟩, 4), (⟨2,1,0,0,1,0,2⟩, 4), (⟨2,1,0,0,1,2,0⟩, -4)]
  | 26 => [(⟨0,0,2,1,1,0,0⟩, 1), (⟨0,1,2,0,0,0,1⟩, -1), (⟨0,2,0,1,1,0,0⟩, -1),
      (⟨0,3,0,0,0,0,1⟩, 1), (⟨1,0,1,1,1,1,0⟩, 4), (⟨1,1,0,0,0,0,1⟩, 4), (⟨1,1,0,1,2,0,0⟩, -4),
      (⟨1,1,1,0,0,1,1⟩, -4), (⟨1,2,0,0,1,0,1⟩, 4), (⟨2,0,0,0,1,0,1⟩, 8), (⟨2,0,0,1,1,2,0⟩, 4),
      (⟨2,0,0,1,3,0,0⟩, -4), (⟨2,1,0,0,0,2,1⟩, -4), (⟨2,1,0,0,2,0,1⟩, 4)]
  | 27 => [(⟨0,0,1,2,1,1,0⟩, 2), (⟨0,0,2,0,1,0,0⟩, 1), (⟨0,0,2,1,1,0,1⟩, -2),
      (⟨0,1,0,2,0,2,0⟩, -6), (⟨0,1,1,1,0,1,1⟩, 10), (⟨0,1,2,0,0,0,2⟩, -4), (⟨0,1,2,0,2,0,0⟩, 2),
      (⟨0,2,0,0,1,0,0⟩, -1), (⟨0,2,1,0,1,1,0⟩, -4), (⟨0,3,0,0,0,2,0⟩, 2), (⟨1,0,0,1,1,0,1⟩, -4),
      (⟨1,0,0,2,1,2,0⟩, -8), (⟨1,0,1,1,1,1,1⟩, 20), (⟨1,0,2,0,1,0,2⟩, -12), (⟨1,0,2,0,3,0,0⟩, 4),
      (⟨1,1,0,0,0,0,2⟩, -8), (⟨1,1,0,1,0,2,1⟩, -4), (⟨1,1,1,0,0,1,2⟩, 4), (⟨1,1,1,0,2,1,0⟩, -8),
      (⟨1,2,0,0,1,2,0⟩, 4), (⟨2,0,0,0,1,0,2⟩, -24), (⟨2,0,0,0,1,2,0⟩, -4), (⟨2,0,0,0,3,0,0⟩, 4)]
  | 28 => [(⟨0,0,1,2,1,0,0⟩, 1), (⟨0,1,0,2,0,1,0⟩, -3), (⟨0,1,1,1,0,0,1⟩, 2),
      (⟨0,2,1,0,1,0,0⟩, -1), (⟨0,3,0,0,0,1,0⟩, 1), (⟨1,0,0,2,1,1,0⟩, -4), (⟨1,0,1,1,1,0,1⟩, 8),
      (⟨1,1,0,1,0,1,1⟩, -8), (⟨1,1,1,0,0,0,2⟩, 4), (⟨1,1,1,0,2,0,0⟩, -4), (⟨1,2,0,0,1,1,0⟩, 4),
      (⟨2,0,0,1,1,1,1⟩, -8), (⟨2,0,1,0,1,0,2⟩, 12), (⟨2,0,1,0,3,0,0⟩, -4), (⟨2,1,0,0,0,1,2⟩, -4),
      (⟨2,1,0,0,2,1,0⟩, 4)]
  | 29 => [(⟨0,1,1,1,1,0,0⟩, 1), (⟨0,2,1,0,0,0,1⟩, -1), (⟨1,0,1,0,0,0,1⟩, -2),
      (⟨1,0,1,1,2,0,0⟩, 2), (⟨1,1,0,1,1,1,0⟩, 2), (⟨1,1,1,0,1,0,1⟩, -2), (⟨1,2,0,0,0,1,1⟩, -2),
      (⟨2,0,0,0,0,1,1⟩, -4), (⟨2,0,0,1,2,1,0⟩, 4), (⟨2,1,0,0,1,1,1⟩, -4)]
  | 30 => [(⟨0,0,1,1,1,0,0⟩, 1), (⟨0,0,2,1,1,1,0⟩, -1), (⟨0,0,3,0,1,0,1⟩, 1),
      (⟨0,1,1,1,0,2,0⟩, 1), (⟨0,1,2,0,0,1,1⟩, -1), (⟨1,0,1,0,1,0,1⟩, 8), (⟨1,0,1,1,1,2,0⟩, -2),
      (⟨1,0,2,0,1,1,1⟩, 2), (⟨1,1,0,0,0,1,1⟩, -2), (⟨1,1,0,1,0,3,0⟩, 2), (⟨1,1,1,0,0,2,1⟩, -2),
      (⟨2,0,0,0,1,1,1⟩, 8)]
  | 31 => [(⟨0,0,1,2,0,2,0⟩, 1), (⟨0,0,2,1,0,1,1⟩, -2), (⟨0,0,3,0,0,0,2⟩, 1),
      (⟨0,0,3,0,2,0,0⟩, -1), (⟨0,1,0,2,1,1,0⟩, -5), (⟨0,1,1,0,1,0,0⟩, 3), (⟨0,1,1,1,1,0,1⟩, 5),
      (⟨0,1,2,0,1,1,0⟩, 2), (⟨0,2,0,1,0,1,1⟩, 5), (⟨0,2,1,0,0,0,2⟩, -5), (⟨0,2,1,0,0,2,0⟩, -1),
      (⟨1,0,0,1,0,1,1⟩, 6), (⟨1,0,0,2,0,3,0⟩, 2), (⟨1,0,0,2,2,1,0⟩, -10), (⟨1,0,1,0,0,0,2⟩, -4),
      (⟨1,0,1,1,0,2,1⟩, -4), (⟨1,0,1,1,2,0,1⟩, 10), (⟨1,0,2,0,0,1,2⟩, 2), (⟨1,0,2,0,2,1,0⟩, -2),
      (⟨1,1,0,1,1,1,1⟩, 10), (⟨1,1,1,0,1,0,2⟩, -10), (⟨1,1,1,0,1,2,0⟩, 4), (⟨1,2,0,0,0,3,0⟩, -2),
      (⟨2,0,0,0,0,1,2⟩, 4), (⟨2,0,0,0,2,1,0⟩, -12)]
  | 32 => [(⟨0,0,1,0,1,0,0⟩, 1), (⟨0,0,1,2,1,2,0⟩, 1), (⟨0,0,2,0,1,1,0⟩, -1),
      (⟨0,0,2,1,1,1,1⟩, -2), (⟨0,0,3,0,1,0,2⟩, 1), (⟨0,1,0,2,0,3,0⟩, -1), (⟨0,1,1,0,0,2,0⟩, 1),
      (⟨0,1,1,1,0,2,1⟩, 2), (⟨0,1,2,0,0,1,2⟩, -1), (⟨1,0,0,1,1,1,1⟩, -4), (⟨1,0,1,0,1,0,2⟩, 6),
      (⟨1,1,0,0,0,1,2⟩, -2)]
  | 33 => [(⟨0,0,0,3,1,0,0⟩, 1), (⟨0,1,0,2,0,0,1⟩, -1), (⟨0,2,0,1,1,0,0⟩, -3),
      (⟨0,3,0,0,0,0,1⟩, 3), (⟨1,0,0,2,1,0,1⟩, 4), (⟨1,1,0,0,0,0,1⟩, 16), (⟨1,1,0,1,0,0,2⟩, -4),
      (⟨1,1,0,1,2,0,0⟩, -12), (⟨1,2,0,0,1,0,1⟩, 12), (⟨2,0,0,0,1,0,1⟩, 32), (⟨2,0,0,1,1,0,2⟩, 4),
      (⟨2,0,0,1,3,0,0⟩, -12), (⟨2,1,0,0,0,0,3⟩, -4), (⟨2,1,0,0,2,0,1⟩, 12)]
  | 34 => [(⟨0,0,0,2,1,0,0⟩, 1), (⟨0,0,1,2,1,1,0⟩, 4), (⟨0,0,2,1,1,0,1⟩, -4),
      (⟨0,1,0,2,0,2,0⟩, -6), (⟨0,1,1,1,0,1,1⟩, 8), (⟨0,1,2,0,0,0,2⟩, -2), (⟨0,1,2,0,2,0,0⟩, 2),
      (⟨0,2,0,0,1,0,0⟩, -1), (⟨0,2,1,0,1,1,0⟩, -4), (⟨0,3,0,0,0,2,0⟩, 2), (⟨1,0,0,1,1,0,1⟩, -4),
      (⟨1,0,0,2,1,2,0⟩, -4), (⟨1,0,1,1,1,1,1⟩, 16), (⟨1,0,2,0,1,0,2⟩, -12), (⟨1,0,2,0,3,0,0⟩, 4),
      (⟨1,1,0,0,0,0,2⟩, -4), (⟨1,1,0,1,0,2,1⟩, -8), (⟨1,1,1,0,0,1,2⟩, 8), (⟨1,1,1,0,2,1,0⟩, -8),
      (⟨1,2,0,0,1,2,0⟩, 4), (⟨2,0,0,0,1,0,2⟩, -20), (⟨2,0,0,0,3,0,0⟩, 4)]
  | 35 => [(⟨0,0,0,3,0,2,0⟩, -1), (⟨0,0,1,2,0,1,1⟩, 2), (⟨0,0,2,1,0,0,2⟩, -1),
      (⟨0,0,2,1,2,0,0⟩, -3), (⟨0,1,0,1,1,0,0⟩, 3), (⟨0,1,2,0,1,0,1⟩, 6), (⟨0,2,0,1,0,2,0⟩, 3),
      (⟨0,2,1,0,0,1,1⟩, -6), (⟨1,0,0,1,0,0,2⟩, -2), (⟨1,0,0,2,0,2,1⟩, -2), (⟨1,0,1,0,0,1,1⟩, -8),
      (⟨1,0,1,1,0,1,2⟩, 4), (⟨1,0,1,1,2,1,0⟩, -12), (⟨1,0,2,0,0,0,3⟩, -2), (⟨1,0,2,0,2,0,1⟩, 6),
      (⟨1,1,0,0,1,0,1⟩, 18), (⟨1,1,0,1,1,2,0⟩, 12), (⟨1,2,0,0,0,2,1⟩, -6), (⟨2,0,0,0,0,0,3⟩, -4),
      (⟨2,0,0,0,0,2,1⟩, -16), (⟨2,0,0,0,2,0,1⟩, 24)]
  | 36 => [(⟨0,0,0,1,1,0,0⟩, 1), (⟨0,0,2,0,1,0,1⟩, -1), (⟨0,1,1,0,0,1,1⟩, 1),
      (⟨1,0,1,0,1,1,1⟩, -2), (⟨1,1,0,0,0,2,1⟩, 2)]
  | 37 => [(⟨0,0,0,2,0,2,0⟩, -1), (⟨0,0,1,2,2,1,0⟩, 2), (⟨0,0,2,0,0,0,2⟩, 1),
      (⟨0,0,2,0,2,0,0⟩, -1), (⟨0,0,2,1,2,0,1⟩, -2), (⟨0,1,0,0,1,0,0⟩, 1), (⟨0,1,0,2,1,2,0⟩, -2),
      (⟨0,1,2,0,1,0,2⟩, 2), (⟨0,2,0,0,0,2,0⟩, 1), (⟨0,2,0,1,0,2,1⟩, 2), (⟨0,2,1,0,0,1,2⟩, -2),
      (⟨1,0,0,0,0,0,2⟩, 2), (⟨1,0,0,1,2,0,1⟩, -4), (⟨1,1,0,0,1,0,2⟩, 4)]
  | 38 => [(⟨0,0,0,0,1,0,0⟩, 1)]
  | 39 => [(⟨0,0,1,2,0,1,0⟩, 1), (⟨0,0,2,1,0,0,1⟩, -1), (⟨1,0,0,1,0,0,1⟩, -2),
      (⟨1,0,0,2,0,2,0⟩, 2), (⟨1,0,1,0,0,1,0⟩, 2), (⟨1,0,2,0,0,0,2⟩, -2), (⟨2,0,0,0,0,0,2⟩, -4),
      (⟨2,0,0,0,0,2,0⟩, 4), (⟨2,0,0,1,0,2,1⟩, 4), (⟨2,0,1,0,0,1,2⟩, -4)]
  | 40 => [(⟨0,2,0,1,0,1,0⟩, 1), (⟨0,2,1,0,0,0,1⟩, -1), (⟨1,0,0,1,0,1,0⟩, 2),
      (⟨1,0,1,0,0,0,1⟩, -2), (⟨1,1,0,1,1,1,0⟩, 4), (⟨1,1,1,0,1,0,1⟩, -4), (⟨2,0,0,1,2,1,0⟩, 4),
      (⟨2,0,1,0,2,0,1⟩, -4)]
  | 41 => [(⟨0,1,0,2,0,1,0⟩, 1), (⟨0,1,1,1,0,0,1⟩, -1), (⟨1,0,0,2,1,1,0⟩, 2),
      (⟨1,0,1,1,1,0,1⟩, -2), (⟨1,1,0,0,0,1,0⟩, 2), (⟨1,1,0,1,0,1,1⟩, 2), (⟨1,1,1,0,0,0,2⟩, -2),
      (⟨2,0,0,0,1,1,0⟩, 4), (⟨2,0,0,1,1,1,1⟩, 4), (⟨2,0,1,0,1,0,2⟩, -4)]
  | 42 => [(⟨0,1,0,2,1,1,0⟩, -2), (⟨0,1,1,1,1,0,1⟩, 2), (⟨0,2,0,0,0,1,0⟩, 1),
      (⟨0,2,0,1,0,1,1⟩, 2), (⟨0,2,1,0,0,0,2⟩, -2), (⟨1,0,0,0,0,1,0⟩, 2), (⟨1,0,0,1,0,1,1⟩, 4),
      (⟨1,0,0,2,2,1,0⟩, -4), (⟨1,0,1,0,0,0,2⟩, -4), (⟨1,0,1,1,2,0,1⟩, 4), (⟨1,1,0,1,1,1,1⟩, 4),
      (⟨1,1,1,0,1,0,2⟩, -4), (⟨2,0,0,0,2,1,0⟩, -4)]
  | 43 => [(⟨0,0,2,1,0,1,0⟩, 1), (⟨0,0,3,0,0,0,1⟩, -1), (⟨0,2,0,1,0,1,0⟩, -1),
      (⟨0,2,1,0,0,0,1⟩, 1), (⟨1,0,1,0,0,0,1⟩, -4), (⟨1,0,1,1,0,2,0⟩, 4), (⟨1,0,2,0,0,1,1⟩, -4),
      (⟨1,1,0,1,1,1,0⟩, -4), (⟨1,1,1,0,1,0,1⟩, 4), (⟨2,0,0,0,0,1,1⟩, -8), (⟨2,0,0,1,0,3,0⟩, 4),
      (⟨2,0,0,1,2,1,0⟩, -4), (⟨2,0,1,0,0,2,1⟩, -4), (⟨2,0,1,0,2,0,1⟩, 4)]
  | 44 => [(⟨0,0,1,2,0,2,0⟩, -2), (⟨0,0,2,0,0,1,0⟩, 1), (⟨0,0,2,1,0,1,1⟩, 4),
      (⟨0,0,3,0,0,0,2⟩, -2), (⟨0,1,0,2,1,1,0⟩, 2), (⟨0,1,1,1,1,0,1⟩, -2), (⟨0,2,0,0,0,1,0⟩, -1),
      (⟨0,2,0,1,0,1,1⟩, -2), (⟨0,2,1,0,0,0,2⟩, 2), (⟨1,0,0,1,0,1,1⟩, 4), (⟨1,0,0,2,0,3,0⟩, -4),
      (⟨1,0,0,2,2,1,0⟩, 4), (⟨1,0,1,0,0,0,2⟩, -8), (⟨1,0,1,1,0,2,1⟩, 8), (⟨1,0,1,1,2,0,1⟩, -4),
      (⟨1,0,2,0,0,1,2⟩, -4), (⟨1,1,0,1,1,1,1⟩, -4), (⟨1,1,1,0,1,0,2⟩, 4), (⟨2,0,0,0,0,1,2⟩, -8),
      (⟨2,0,0,0,0,3,0⟩, -4), (⟨2,0,0,0,2,1,0⟩, 4)]
  | 45 => [(⟨0,1,1,1,0,1,0⟩, 1), (⟨0,1,2,0,0,0,1⟩, -1), (⟨1,0,1,1,1,1,0⟩, 2),
      (⟨1,0,2,0,1,0,1⟩, -2), (⟨1,1,0,0,0,0,1⟩, -2), (⟨1,1,0,1,0,2,0⟩, 2), (⟨1,1,1,0,0,1,1⟩, -2),
      (⟨2,0,0,0,1,0,1⟩, -4), (⟨2,0,0,1,1,2,0⟩, 4), (⟨2,0,1,0,1,1,1⟩, -4)]
  | 46 => [(⟨0,0,1,2,1,1,0⟩, -1), (⟨0,0,2,1,1,0,1⟩, 1), (⟨0,1,0,2,0,2,0⟩, -1),
      (⟨0,1,1,0,0,1,0⟩, 1), (⟨0,1,1,1,0,1,1⟩, 3), (⟨0,1,2,0,0,0,2⟩, -2), (⟨1,0,0,1,1,0,1⟩, 2),
      (⟨1,0,0,2,1,2,0⟩, -4), (⟨1,0,1,1,1,1,1⟩, 6), (⟨1,0,2,0,1,0,2⟩, -2), (⟨1,1,0,0,0,0,2⟩, -4),
      (⟨1,1,0,1,0,2,1⟩, 2), (⟨1,1,1,0,0,1,2⟩, -2), (⟨2,0,0,0,1,0,2⟩, -4), (⟨2,0,0,0,1,2,0⟩, -4)]
  | 47 => [(⟨0,0,0,3,0,2,0⟩, -1), (⟨0,0,1,1,0,1,0⟩, 3), (⟨0,0,1,2,0,1,1⟩, 2),
      (⟨0,0,2,1,0,0,2⟩, -1), (⟨1,0,0,1,0,0,2⟩, -2), (⟨1,0,0,2,0,2,1⟩, -2), (⟨1,0,1,0,0,1,1⟩, 10),
      (⟨1,0,1,1,0,1,2⟩, 4), (⟨1,0,2,0,0,0,3⟩, -2), (⟨2,0,0,0,0,0,3⟩, -4), (⟨2,0,0,0,0,2,1⟩, 8)]
  | 48 => [(⟨0,0,0,2,0,2,0⟩, -1), (⟨0,0,1,0,0,1,0⟩, 1), (⟨0,0,2,0,0,0,2⟩, 1),
      (⟨1,0,0,0,0,0,2⟩, 2), (⟨1,0,0,1,0,2,1⟩, -4), (⟨1,0,1,0,0,1,2⟩, 4)]
  | 49 => [(⟨0,0,0,3,0,1,0⟩, 1), (⟨0,0,1,2,0,0,1⟩, -1), (⟨0,2,0,1,0,1,0⟩, -3),
      (⟨0,2,1,0,0,0,1⟩, 3), (⟨1,0,0,2,0,1,1⟩, 4), (⟨1,0,1,0,0,0,1⟩, 4), (⟨1,0,1,1,0,0,2⟩, -4),
      (⟨1,1,0,1,1,1,0⟩, -12), (⟨1,1,1,0,1,0,1⟩, 12), (⟨2,0,0,0,0,1,1⟩, 8), (⟨2,0,0,1,0,1,2⟩, 4),
      (⟨2,0,0,1,2,1,0⟩, -12), (⟨2,0,1,0,0,0,3⟩, -4), (⟨2,0,1,0,2,0,1⟩, 12)]
  | 50 => [(⟨0,0,0,2,0,1,0⟩, 1), (⟨0,1,0,2,1,1,0⟩, 2), (⟨0,1,1,1,1,0,1⟩, -2),
      (⟨0,2,0,0,0,1,0⟩, -1), (⟨0,2,0,1,0,1,1⟩, -2), (⟨0,2,1,0,0,0,2⟩, 2), (⟨1,0,0,2,2,1,0⟩, 4),
      (⟨1,0,1,0,0,0,2⟩, 4), (⟨1,0,1,1,2,0,1⟩, -4), (⟨1,1,0,1,1,1,1⟩, -4), (⟨1,1,1,0,1,0,2⟩, 4),
      (⟨2,0,0,0,0,1,2⟩, 4), (⟨2,0,0,0,2,1,0⟩, 4)]
  | 51 => [(⟨0,0,2,1,1,1,0⟩, -1), (⟨0,0,3,0,1,0,1⟩, 1), (⟨0,1,0,1,0,1,0⟩, 1),
      (⟨0,1,1,1,0,2,0⟩, 1), (⟨0,1,2,0,0,1,1⟩, -1), (⟨1,0,1,0,1,0,1⟩, 6), (⟨1,0,1,1,1,2,0⟩, -2),
      (⟨1,0,2,0,1,1,1⟩, 2), (⟨1,1,0,1,0,3,0⟩, 2), (⟨1,1,1,0,0,2,1⟩, -2), (⟨2,0,0,0,1,1,1⟩, 8)]
  | 52 => [(⟨0,0,0,1,0,1,0⟩, 1), (⟨0,0,0,2,0,1,1⟩, -1), (⟨0,0,1,1,0,0,2⟩, 1),
      (⟨1,0,0,1,0,1,2⟩, -2), (⟨1,0,1,0,0,0,3⟩, 2)]
  | 53 => [(⟨0,0,1,2,1,2,0⟩, 1), (⟨0,0,2,0,1,1,0⟩, -1), (⟨0,0,2,1,1,1,1⟩, -2),
      (⟨0,0,3,0,1,0,2⟩, 1), (⟨0,1,0,0,0,1,0⟩, 1), (⟨0,1,0,2,0,3,0⟩, -1), (⟨0,1,1,0,0,2,0⟩, 1),
      (⟨0,1,1,1,0,2,1⟩, 2), (⟨0,1,2,0,0,1,2⟩, -1), (⟨1,0,0,1,1,1,1⟩, -4), (⟨1,0,1,0,1,0,2⟩, 6),
      (⟨1,1,0,0,0,1,2⟩, -2)]
  | 54 => [(⟨0,0,0,0,0,1,0⟩, 1)]
  | 55 => [(⟨0,2,0,0,0,0,1⟩, 1), (⟨1,0,0,0,0,0,1⟩, 2), (⟨1,1,0,0,1,0,1⟩, 4), (⟨2,0,0,0,2,0,1⟩, 4)]
  | 56 => [(⟨0,0,0,2,0,0,1⟩, 1), (⟨0,2,0,0,0,0,1⟩, -1), (⟨1,0,0,1,0,0,2⟩, 4),
      (⟨1,1,0,0,1,0,1⟩, -4), (⟨2,0,0,0,0,0,3⟩, 4), (⟨2,0,0,0,2,0,1⟩, -4)]
  | 57 => [(⟨0,0,1,1,0,0,1⟩, 1), (⟨1,0,0,1,0,1,1⟩, 2), (⟨1,0,1,0,0,0,2⟩, 2), (⟨2,0,0,0,0,1,2⟩, 4)]
  | 58 => [(⟨0,1,0,1,0,0,1⟩, 1), (⟨1,0,0,1,1,0,1⟩, 2), (⟨1,1,0,0,0,0,2⟩, 2), (⟨2,0,0,0,1,0,2⟩, 4)]
  | 59 => [(⟨0,0,0,1,0,0,1⟩, 4), (⟨0,0,2,0,0,0,1⟩, 1), (⟨0,2,0,0,0,0,1⟩, -1),
      (⟨1,0,0,0,0,0,2⟩, 8), (⟨1,0,1,0,0,1,1⟩, 4), (⟨1,1,0,0,1,0,1⟩, -4), (⟨2,0,0,0,0,2,1⟩, 4),
      (⟨2,0,0,0,2,0,1⟩, -4)]
  | _ => []

/-- Spatial differential operators in `spatialOp` for the first sixty third-order generalized
symmetries. -/
@[expose]
noncomputable def thirdSymm1Op (k : Fin 60) : spatialOp :=
  evalWFormDiv (thirdSymm1Denom k) (wformThirdSymm1 k)
theorem thirdSymm1Op_def (k : Fin 60) :
    thirdSymm1Op k = evalWFormDiv (thirdSymm1Denom k) (wformThirdSymm1 k) := by rfl

/-- Spatial jet characteristics in `JetPoly` for the first sixty third-order generalized
symmetries. -/
@[expose]
noncomputable def thirdSymm1Char (k : Fin 60) : JetPoly := opToJetChar (thirdSymm1Op k)
@[simp] theorem thirdSymm1Char_eq_evalJetFormDiv (k : Fin 60) :
    thirdSymm1Char k = evalJetFormDiv (thirdSymm1Denom k) (wformThirdSymm1 k) :=
  opToJetChar_evalWFormDiv (thirdSymm1Denom k) (wformThirdSymm1 k)

private theorem thirdSymm1Char_eq_of_smul (k : Fin 60) {Q : JetPoly}
    (h : evalJetForm (wformThirdSymm1 k) = (thirdSymm1Denom k : ℝ) • Q) :
    thirdSymm1Char k = Q := by
  rw [thirdSymm1Char_eq_evalJetFormDiv]
  exact evalJetFormDiv_eq_of_smul (thirdSymm1Denom_ne_zero k) h

/-! ### 3. Explicit `JetPoly` Unfoldings and Symmetry Theorems -/

/-- Explicit `JetPoly` expansion of the initial third-order characteristic `thirdSymm1Char 0`. -/
theorem thirdSymm1Char_zero : thirdSymm1Char 0 =
    8 * jetT ^ 3 * jetDeriv 3 0 0 + 12 * jetT ^ 2 * jetX * jetDeriv 2 0 0 +
      6 * jetT * jetX ^ 2 * jetDeriv 1 0 0 + jetX ^ 3 * jetDeriv 0 0 0 +
      12 * jetT ^ 2 * jetDeriv 1 0 0 + 6 * jetT * jetX * jetDeriv 0 0 0 := by
  refine thirdSymm1Char_eq_of_smul 0 ?_
  norm_num [wformThirdSymm1, thirdSymm1Denom, evalJetForm, jetTerm_def, Algebra.smul_def, map_ofNat]
  ring

/-- Explicit `JetPoly` expansion of the invariant characteristic `thirdSymm1Char 8`. -/
theorem thirdSymm1Char_eight : thirdSymm1Char 8 =
    4 * jetT ^ 3 * (jetDeriv 0 1 2 - jetDeriv 2 1 0) -
      4 * jetT ^ 2 * jetX * jetDeriv 1 1 0 - 2 * jetT ^ 2 * jetY * jetDeriv 2 0 0 +
      2 * jetT ^ 2 * jetY * jetDeriv 0 0 2 + 4 * jetT ^ 2 * jetZ * jetDeriv 0 1 1 -
      jetT * jetX ^ 2 * jetDeriv 0 1 0 - 2 * jetT * jetX * jetY * jetDeriv 1 0 0 +
      2 * jetT * jetY * jetZ * jetDeriv 0 0 1 + jetT * jetZ ^ 2 * jetDeriv 0 1 0 +
      (1 / 2 : ℝ) • ((jetY * jetZ ^ 2 - jetX ^ 2 * jetY) * jetDeriv 0 0 0) := by
  refine thirdSymm1Char_eq_of_smul 8 ?_
  simp only [smul_add, smul_sub, smul_smul]
  norm_num [wformThirdSymm1, thirdSymm1Denom, evalJetForm, jetTerm_def, Algebra.smul_def, map_ofNat]
  ring

/-- Explicit `JetPoly` expansion of the invariant characteristic `thirdSymm1Char 10`. -/
theorem thirdSymm1Char_ten : thirdSymm1Char 10 =
    4 * jetT ^ 2 * jetY * jetDeriv 2 0 1 - 4 * jetT ^ 2 * jetZ * jetDeriv 2 1 0 +
      4 * jetT * jetX * jetY * jetDeriv 1 0 1 - 4 * jetT * jetX * jetZ * jetDeriv 1 1 0 +
      jetX ^ 2 * jetY * jetDeriv 0 0 1 - jetX ^ 2 * jetZ * jetDeriv 0 1 0 +
      jetY * jetZ * jetDeriv 0 0 0 + 4 * jetT ^ 2 * jetDeriv 0 1 1 +
      4 * jetT * jetY * jetDeriv 0 0 1 := by
  refine thirdSymm1Char_eq_of_smul 10 ?_
  norm_num [wformThirdSymm1, thirdSymm1Denom, evalJetForm, jetTerm_def, Algebra.smul_def, map_ofNat]
  ring

/-- Explicit `JetPoly` expansion of the invariant characteristic `thirdSymm1Char 24`. -/
theorem thirdSymm1Char_twentyFour : thirdSymm1Char 24 =
    2 * jetT ^ 2 * jetX * jetDeriv 2 1 0 - (2 / 3 : ℝ) • (jetT ^ 2 * jetX * jetDeriv 0 3 0) -
      2 * jetT ^ 2 * jetY * jetDeriv 3 0 0 + (2 / 3 : ℝ) • (jetT ^ 2 * jetY * jetDeriv 1 2 0) +
      (16 / 3 : ℝ) • (jetT ^ 2 * jetY * jetDeriv 1 0 2) -
      (16 / 3 : ℝ) • (jetT ^ 2 * jetZ * jetDeriv 1 1 1) +
      2 * jetT * jetX ^ 2 * jetDeriv 1 1 0 - 2 * jetT * jetX * jetY * jetDeriv 2 0 0 -
      (2 / 3 : ℝ) • (jetT * jetX * jetY * jetDeriv 0 2 0) +
      (8 / 3 : ℝ) • (jetT * jetX * jetY * jetDeriv 0 0 2) -
      (8 / 3 : ℝ) • (jetT * jetX * jetZ * jetDeriv 0 1 1) +
      (2 / 3 : ℝ) • (jetT * jetY ^ 2 * jetDeriv 1 1 0) +
      (8 / 3 : ℝ) • (jetT * jetY * jetZ * jetDeriv 1 0 1) -
      (8 / 3 : ℝ) • (jetT * jetZ ^ 2 * jetDeriv 1 1 0) +
      (1 / 2 : ℝ) • (jetX ^ 3 * jetDeriv 0 1 0) - (1 / 2 : ℝ) • (jetX ^ 2 * jetY * jetDeriv 1 0 0) -
      (1 / 6 : ℝ) • (jetX * jetY ^ 2 * jetDeriv 0 1 0) +
      (4 / 3 : ℝ) • (jetX * jetY * jetZ * jetDeriv 0 0 1) -
      (4 / 3 : ℝ) • (jetX * jetZ ^ 2 * jetDeriv 0 1 0) +
      (1 / 6 : ℝ) • (jetY ^ 3 * jetDeriv 1 0 0) := by
  refine thirdSymm1Char_eq_of_smul 24 ?_
  simp only [smul_add, smul_sub, smul_smul]
  norm_num [wformThirdSymm1, thirdSymm1Denom, evalJetForm, jetTerm_def, Algebra.smul_def, map_ofNat]
  ring

/-- Explicit `JetPoly` expansion of the invariant characteristic `thirdSymm1Char 28`. -/
theorem thirdSymm1Char_twentyEight : thirdSymm1Char 28 =
    2 * jetT ^ 2 * jetX * jetDeriv 2 1 0 - 2 * jetT ^ 2 * jetX * jetDeriv 0 1 2 -
      2 * jetT ^ 2 * jetY * jetDeriv 3 0 0 + 6 * jetT ^ 2 * jetY * jetDeriv 1 0 2 -
      4 * jetT ^ 2 * jetZ * jetDeriv 1 1 1 + 2 * jetT * jetX ^ 2 * jetDeriv 1 1 0 -
      2 * jetT * jetX * jetY * jetDeriv 2 0 0 + 2 * jetT * jetX * jetY * jetDeriv 0 0 2 -
      4 * jetT * jetX * jetZ * jetDeriv 0 1 1 + 4 * jetT * jetY * jetZ * jetDeriv 1 0 1 -
      2 * jetT * jetZ ^ 2 * jetDeriv 1 1 0 + (1 / 2 : ℝ) • (jetX ^ 3 * jetDeriv 0 1 0) -
      (1 / 2 : ℝ) • (jetX ^ 2 * jetY * jetDeriv 1 0 0) + jetX * jetY * jetZ * jetDeriv 0 0 1 -
      (3 / 2 : ℝ) • (jetX * jetZ ^ 2 * jetDeriv 0 1 0) +
      (1 / 2 : ℝ) • (jetY * jetZ ^ 2 * jetDeriv 1 0 0) := by
  refine thirdSymm1Char_eq_of_smul 28 ?_
  simp only [smul_add, smul_sub, smul_smul]
  norm_num [wformThirdSymm1, thirdSymm1Denom, evalJetForm, jetTerm_def, Algebra.smul_def, map_ofNat]
  ring

private def checkHeatCommPred (p : Fin 60 → Bool) : Bool :=
  ((List.finRange 60).filter p).all fun k ↦ wformHeatComm (wformThirdSymm1 k) == []
private theorem checkHeatComm_0 : checkHeatCommPred (fun k ↦ k.val < 15) = true := by decide
private theorem checkHeatComm_15 :
    checkHeatCommPred (fun k ↦ 15 ≤ k.val && k.val < 30) = true := by decide
private theorem checkHeatComm_30 :
    checkHeatCommPred (fun k ↦ 30 ≤ k.val && k.val < 45) = true := by decide
private theorem checkHeatComm_45 : checkHeatCommPred (fun k ↦ 45 ≤ k.val) = true := by decide
private theorem wformHeatComm_of_pred {p : Fin 60 → Bool} (hp : checkHeatCommPred p = true)
    {k : Fin 60} (hk : p k = true) : wformHeatComm (wformThirdSymm1 k) = [] :=
  beq_iff_eq.mp ((List.all_eq_true.mp hp) k (List.mem_filter.mpr ⟨List.mem_finRange k, hk⟩))

/-- Computable verification that all sixty `wformThirdSymm1 k` normal forms commute with the
heat operator. -/
theorem wformHeatComm_wformThirdSymm1 (k : Fin 60) : wformHeatComm (wformThirdSymm1 k) = [] := by
  rcases (by omega : k.val < 15 ∨ (15 ≤ k.val ∧ k.val < 30) ∨
      (30 ≤ k.val ∧ k.val < 45) ∨ 45 ≤ k.val) with h | h | h | h
  · exact wformHeatComm_of_pred checkHeatComm_0 (by simpa using h)
  · exact wformHeatComm_of_pred checkHeatComm_15 (by simpa using h)
  · exact wformHeatComm_of_pred checkHeatComm_30 (by simpa using h)
  · exact wformHeatComm_of_pred checkHeatComm_45 (by simpa using h)

/-- Every operator `thirdSymm1Op k` (`k : Fin 60`) has vanishing heat commutator in `spatialOp`. -/
theorem heatCommutator_thirdSymm1Op (k : Fin 60) : heatCommutator (thirdSymm1Op k) = 0 :=
  heatCommutator_evalWFormDiv_eq_zero (wformHeatComm_wformThirdSymm1 k)

/-- Every characteristic `thirdSymm1Char k` (`k : Fin 60`) satisfies the heat-invariance condition
`IsInvariantJetPoly`. -/
theorem isInvariantJetPoly_thirdSymm1Char (k : Fin 60) : IsInvariantJetPoly (thirdSymm1Char k) := by
  rw [thirdSymm1Char_eq_evalJetFormDiv]
  exact isInvariantJetPoly_evalJetFormDiv_of_heatComm (wformHeatComm_wformThirdSymm1 k)

/-- Every operator `thirdSymm1Op k` (`k : Fin 60`) maps smooth heat solutions to smooth heat
solutions. -/
theorem preserves_heatSolution_thirdSymm1Op (k : Fin 60) {u : (Fin 4 → ℝ) → ℝ}
    (hu : IsHeatSolution u) :
    IsHeatSolution (evalWeylOp (spatialToWeyl (thirdSymm1Op k)) u) :=
  preserves_heatSolution_evalWFormDiv (wformHeatComm_wformThirdSymm1 k) hu

private def thirdSymm1Pivots : List (Fin 60 × WTerm) := [
  (19, ⟨0,0,0,0,0,0,0⟩), (54, ⟨0,0,0,0,0,1,0⟩), (38, ⟨0,0,0,0,1,0,0⟩), (17, ⟨0,0,0,1,0,0,0⟩),
  (59, ⟨0,0,0,1,0,0,1⟩), (52, ⟨0,0,0,1,0,1,0⟩), (36, ⟨0,0,0,1,1,0,0⟩), (15, ⟨0,0,0,2,0,0,0⟩),
  (56, ⟨0,0,0,2,0,0,1⟩), (50, ⟨0,0,0,2,0,1,0⟩), (34, ⟨0,0,0,2,1,0,0⟩), (13, ⟨0,0,0,3,0,0,0⟩),
  (49, ⟨0,0,0,3,0,1,0⟩), (33, ⟨0,0,0,3,1,0,0⟩), (12, ⟨0,0,1,0,0,0,0⟩), (48, ⟨0,0,1,0,0,1,0⟩),
  (37, ⟨0,0,0,2,0,2,0⟩), (32, ⟨0,0,1,0,1,0,0⟩), (10, ⟨0,0,1,1,0,0,0⟩), (57, ⟨0,0,1,1,0,0,1⟩),
  (47, ⟨0,0,1,1,0,1,0⟩), (35, ⟨0,0,0,3,0,2,0⟩), (30, ⟨0,0,1,1,1,0,0⟩), (8, ⟨0,0,1,2,0,0,0⟩),
  (28, ⟨0,0,1,2,1,0,0⟩), (53, ⟨0,0,1,2,1,2,0⟩), (7, ⟨0,0,2,0,0,0,0⟩), (44, ⟨0,0,2,0,0,1,0⟩),
  (31, ⟨0,0,1,2,0,2,0⟩), (27, ⟨0,0,2,0,1,0,0⟩), (6, ⟨0,0,2,1,0,0,0⟩), (43, ⟨0,0,2,1,0,1,0⟩),
  (26, ⟨0,0,2,1,1,0,0⟩), (51, ⟨0,0,2,1,1,1,0⟩), (4, ⟨0,0,3,0,0,0,0⟩), (24, ⟨0,0,3,0,1,0,0⟩),
  (18, ⟨0,1,0,0,0,0,0⟩), (16, ⟨0,1,0,1,0,0,0⟩), (58, ⟨0,1,0,1,0,0,1⟩), (14, ⟨0,1,0,2,0,0,0⟩),
  (42, ⟨0,1,0,2,1,1,0⟩), (11, ⟨0,1,1,0,0,0,0⟩), (46, ⟨0,1,1,0,0,1,0⟩), (23, ⟨0,0,1,2,1,1,0⟩),
  (9, ⟨0,1,1,1,0,0,0⟩), (45, ⟨0,1,1,1,0,1,0⟩), (29, ⟨0,1,1,1,1,0,0⟩), (5, ⟨0,1,2,0,0,0,0⟩),
  (25, ⟨0,1,2,0,1,0,0⟩), (39, ⟨0,0,1,2,0,1,0⟩), (3, ⟨0,2,0,0,0,0,0⟩), (22, ⟨0,1,0,2,1,0,0⟩),
  (55, ⟨0,2,0,0,0,0,1⟩), (2, ⟨0,2,0,1,0,0,0⟩), (40, ⟨0,2,0,1,0,1,0⟩), (21, ⟨0,2,0,1,1,0,0⟩),
  (1, ⟨0,2,1,0,0,0,0⟩), (20, ⟨0,2,1,0,1,0,0⟩), (41, ⟨0,1,0,2,0,1,0⟩), (0, ⟨0,3,0,0,0,0,0⟩)]

private theorem isValidTriangularPivots_thirdSymm1 :
    isValidTriangularPivots 60 wformThirdSymm1 thirdSymm1Pivots = true := by decide

/-- The sixty third-order symmetry operators `thirdSymm1Op` are `ℝ`-linearly independent in
`spatialOp`. -/
theorem linearIndependent_thirdSymm1Op : LinearIndependent ℝ thirdSymm1Op :=
  linearIndependent_evalWFormDiv_of_pivots thirdSymm1Denom wformThirdSymm1 thirdSymm1Pivots
    thirdSymm1Denom_ne_zero isValidTriangularPivots_thirdSymm1

/-- The sixty third-order symmetry characteristics `thirdSymm1Char` are `ℝ`-linearly independent in
`JetPoly`. -/
theorem linearIndependent_thirdSymm1Char : LinearIndependent ℝ thirdSymm1Char := by
  have heq : thirdSymm1Char =
      fun k ↦ evalJetFormDiv (thirdSymm1Denom k) (wformThirdSymm1 k) :=
    funext thirdSymm1Char_eq_evalJetFormDiv
  rw [heq]
  exact linearIndependent_evalJetFormDiv_of_pivots thirdSymm1Denom wformThirdSymm1 thirdSymm1Pivots
    thirdSymm1Denom_ne_zero isValidTriangularPivots_thirdSymm1

end Papers.arxiv_1712_02117
