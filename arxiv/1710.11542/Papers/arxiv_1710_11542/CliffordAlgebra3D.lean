module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alastair L Gregory, Anurag Agarwal, Joan
   Lasenby, "Using geometric algebra to represent curvature in shell theory with applications to
   Starling resistors", arXiv:1710.11542 (v1), https://arxiv.org/abs/1710.11542v1. Original paper
   copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1710_11542.Defs

/-!
# Three-Dimensional Euclidean Clifford Algebra `Cl(3, 0)` Identities

Basic algebraic, geometric, spin-group, and exponential identities in `Cl3` and `E3` for the
formalization of Gregory–Agarwal–Lasenby (*Using geometric algebra to represent curvature in shell
theory with applications to Starling resistors*, arXiv:1710.11542v1), recalling canonical
declarations from `PaperLib.LinearAlgebra.CliffordAlgebra.EuclideanThreeDuality`:

1. **Vector Embedding & Cross Product**: Injectivity and quadratic identities for `ιE3`, standard
   orthonormal basis `basisVec3`, and unit-norm preservation for `EuclideanSpace.cross3`.
2. **Bivectors, Commutator Product & Contraction**: Algebraic identities for `bivectorE3`, basis
   bivectors `b12`, `b20`, `b01`, quaternion linear independence `even_basis_eq_iff`, `commProd`,
   `IsPureBivector`, and `vecDotBivector`, including `x · (x · B) = 0`.
3. **Pseudoscalar, Spin Action & Exponential**: Centrality and `I₃² = -1` for `pseudoscalar3`,
   duality `ιE3 (EuclideanSpace.cross3 a b) = -I₃ (a ∧ b)`, `spinAct` conjugation and
   `det_spinAct`, Euler's formula `exp(t J)` for `J² = -1`, and pure-bivector squaring
   `B² = -(c₀² + c₁² + c₂²) · 1`.
-/

public section

noncomputable section

open CliffordAlgebra LinearMap
open scoped RealInnerProductSpace

namespace Papers.arxiv_1710_11542

section CliffordBasics

theorem ιE3_injective : Function.Injective ιE3 :=
  CliffordAlgebra.euclideanThreeVec_injective

theorem ιE3_inj {u v : E3} : ιE3 u = ιE3 v ↔ u = v :=
  CliffordAlgebra.euclideanThreeVec_inj

theorem ιE3_sq (v : E3) : ιE3 v * ιE3 v = algebraMap ℝ Cl3 (‖v‖ ^ 2) :=
  CliffordAlgebra.euclideanThreeVec_sq v

theorem ιE3_mul_add (u v : E3) :
    ιE3 u * ιE3 v + ιE3 v * ιE3 u = algebraMap ℝ Cl3 (2 * ⟪u, v⟫) :=
  CliffordAlgebra.euclideanThreeVec_mul_add u v

theorem norm_cross3_of_orthonormal {a b : E3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : ⟪a, b⟫ = 0) : ‖EuclideanSpace.cross3 a b‖ = 1 :=
  CliffordAlgebra.norm_cross3_of_orthonormal ha hb hab

theorem bivectorE3_def (a b : E3) :
    bivectorE3 a b = (1 / 2 : ℝ) • (ιE3 a * ιE3 b - ιE3 b * ιE3 a) :=
  CliffordAlgebra.euclideanThreeBivector_def a b

theorem bivectorE3_eq_mul_of_ortho {a b : E3} (hab : ⟪a, b⟫ = 0) :
    bivectorE3 a b = ιE3 a * ιE3 b :=
  CliffordAlgebra.euclideanThreeBivector_eq_mul_of_ortho hab

theorem bivectorE3_swap (a b : E3) : bivectorE3 b a = -bivectorE3 a b :=
  CliffordAlgebra.euclideanThreeBivector_swap a b

theorem bivectorE3_self (a : E3) : bivectorE3 a a = 0 :=
  CliffordAlgebra.euclideanThreeBivector_self a

theorem reverse_bivectorE3 (a b : E3) :
    CliffordAlgebra.reverse (bivectorE3 a b) = -bivectorE3 a b :=
  CliffordAlgebra.reverse_euclideanThreeBivector a b

theorem bivectorE3_mem_even (a b : E3) :
    bivectorE3 a b ∈ CliffordAlgebra.even (TauCeti.realCliffordForm 3 0) :=
  CliffordAlgebra.euclideanThreeBivector_mem_even a b

theorem commProd_self (A : Cl3) : commProd A A = 0 :=
  CliffordAlgebra.commutatorProd_self (R := ℝ) A

theorem commProd_anticomm (A B : Cl3) : commProd A B = -commProd B A :=
  CliffordAlgebra.commutatorProd_anticomm (R := ℝ) A B

theorem commProd_add_left (A B C : Cl3) :
    commProd (A + B) C = commProd A C + commProd B C :=
  CliffordAlgebra.commutatorProd_add_left (R := ℝ) A B C

theorem commProd_add_right (A B C : Cl3) :
    commProd A (B + C) = commProd A B + commProd A C :=
  CliffordAlgebra.commutatorProd_add_right (R := ℝ) A B C

theorem commProd_smul_left (r : ℝ) (A B : Cl3) :
    commProd (r • A) B = r • commProd A B :=
  CliffordAlgebra.commutatorProd_smul_left (R := ℝ) r A B

theorem commProd_smul_right (r : ℝ) (A B : Cl3) :
    commProd A (r • B) = r • commProd A B :=
  CliffordAlgebra.commutatorProd_smul_right (R := ℝ) r A B

theorem commProd_zero_left (B : Cl3) : commProd 0 B = 0 :=
  CliffordAlgebra.commutatorProd_zero_left (R := ℝ) B

theorem commProd_zero_right (A : Cl3) : commProd A 0 = 0 :=
  CliffordAlgebra.commutatorProd_zero_right (R := ℝ) A

theorem commProd_bivectorE3_ιE3 (a b x : E3) :
    commProd (bivectorE3 a b) (ιE3 x) = ιE3 (⟪b, x⟫ • a - ⟪a, x⟫ • b) :=
  CliffordAlgebra.commutatorProd_euclideanThreeBivector_vec a b x

theorem commProd_ιE3_bivectorE3 (a b x : E3) :
    commProd (ιE3 x) (bivectorE3 a b) = ιE3 (⟪a, x⟫ • b - ⟪b, x⟫ • a) :=
  CliffordAlgebra.commutatorProd_vec_euclideanThreeBivector a b x

theorem isPureBivector_bivectorE3 (a b : E3) : IsPureBivector (bivectorE3 a b) :=
  CliffordAlgebra.isPureBivector_euclideanThreeBivector a b

theorem isPureBivector_zero : IsPureBivector 0 :=
  CliffordAlgebra.isPureBivector_zero (TauCeti.realCliffordForm 3 0)

theorem IsPureBivector.add {A B : Cl3} (hA : IsPureBivector A) (hB : IsPureBivector B) :
    IsPureBivector (A + B) :=
  CliffordAlgebra.IsPureBivector.add hA hB

theorem IsPureBivector.sub {A B : Cl3} (hA : IsPureBivector A) (hB : IsPureBivector B) :
    IsPureBivector (A - B) :=
  CliffordAlgebra.IsPureBivector.sub hA hB

theorem IsPureBivector.smul {A : Cl3} (r : ℝ) (hA : IsPureBivector A) :
    IsPureBivector (r • A) :=
  CliffordAlgebra.IsPureBivector.smul r hA

theorem IsPureBivector.neg {A : Cl3} (hA : IsPureBivector A) : IsPureBivector (-A) :=
  CliffordAlgebra.IsPureBivector.neg hA

/-- Standard basis vector `e_i` of `E3`. -/
abbrev basisVec3 (i : Fin 3) : E3 := CliffordAlgebra.euclideanThreeBasisVec i

theorem basisVec3_def (i : Fin 3) : basisVec3 i = WithLp.toLp 2 (Pi.single i 1) :=
  CliffordAlgebra.euclideanThreeBasisVec_def i

theorem basisVec3_apply (i j : Fin 3) : basisVec3 i j = if j = i then 1 else 0 :=
  CliffordAlgebra.euclideanThreeBasisVec_apply i j

theorem basisVec3_inner (i j : Fin 3) :
    ⟪basisVec3 i, basisVec3 j⟫ = if i = j then 1 else 0 :=
  CliffordAlgebra.euclideanThreeBasisVec_inner i j

theorem basisVec3_inner_ne {i j : Fin 3} (hij : i ≠ j) :
    ⟪basisVec3 i, basisVec3 j⟫ = 0 :=
  CliffordAlgebra.euclideanThreeBasisVec_inner_ne hij

theorem basisVec3_norm (i : Fin 3) : ‖basisVec3 i‖ = 1 :=
  CliffordAlgebra.euclideanThreeBasisVec_norm i

theorem ι_basisVec3_sq (i : Fin 3) : ιE3 (basisVec3 i) * ιE3 (basisVec3 i) = 1 := by
  rw [ιE3_sq, basisVec3_norm, one_pow, map_one]

theorem ι_basisVec3_anticomm {i j : Fin 3} (hij : i ≠ j) :
    ιE3 (basisVec3 j) * ιE3 (basisVec3 i) = -(ιE3 (basisVec3 i) * ιE3 (basisVec3 j)) := by
  have h := ιE3_mul_add (basisVec3 i) (basisVec3 j)
  rw [basisVec3_inner_ne hij, mul_zero, map_zero] at h
  exact eq_neg_of_add_eq_zero_right h

theorem commProd_ιE3_mem_range_of_isPureBivector (x : E3) {B : Cl3} (hB : IsPureBivector B) :
    commProd (ιE3 x) B ∈ LinearMap.range (ι (TauCeti.realCliffordForm 3 0)) :=
  CliffordAlgebra.commutatorProd_euclideanThreeVec_mem_range_of_isPureBivector x hB

theorem ιE3_vecDotBivector (x : E3) {B : Cl3} (hB : IsPureBivector B) :
    ιE3 (vecDotBivector x B) = commProd (ιE3 x) B :=
  CliffordAlgebra.euclideanThreeVec_dotBivector x hB

theorem vecDotBivector_bivectorE3 (x a b : E3) :
    vecDotBivector x (bivectorE3 a b) = ⟪a, x⟫ • b - ⟪b, x⟫ • a :=
  CliffordAlgebra.euclideanThreeVecDotBivector_bivector x a b

theorem vecDotBivector_zero (x : E3) : vecDotBivector x 0 = 0 :=
  CliffordAlgebra.euclideanThreeVecDotBivector_zero x

theorem vecDotBivector_add (x : E3) (A B : Cl3) :
    vecDotBivector x (A + B) = vecDotBivector x A + vecDotBivector x B :=
  CliffordAlgebra.euclideanThreeVecDotBivector_add x A B

theorem vecDotBivector_smul (x : E3) (r : ℝ) (B : Cl3) :
    vecDotBivector x (r • B) = r • vecDotBivector x B :=
  CliffordAlgebra.euclideanThreeVecDotBivector_smul x r B

theorem inner_vecDotBivector_self (x : E3) {B : Cl3} (hB : IsPureBivector B) :
    ⟪x, vecDotBivector x B⟫ = 0 :=
  CliffordAlgebra.inner_euclideanThreeVecDotBivector_self x hB

theorem pseudoscalar3_sq : pseudoscalar3 * pseudoscalar3 = -1 :=
  CliffordAlgebra.euclideanThreePseudoscalar_sq

theorem pseudoscalar3_mem_center : pseudoscalar3 ∈ Subalgebra.center ℝ Cl3 :=
  CliffordAlgebra.euclideanThreePseudoscalar_mem_center

theorem commute_pseudoscalar3 (x : Cl3) : Commute x pseudoscalar3 :=
  CliffordAlgebra.commute_euclideanThreePseudoscalar x

theorem ιE3_cross3 (a b : E3) :
    ιE3 (EuclideanSpace.cross3 a b) = -pseudoscalar3 * bivectorE3 a b :=
  CliffordAlgebra.euclideanThreeVec_cross3 a b

theorem ιE3_spinAct (R : spinGroup (TauCeti.realCliffordForm 3 0)) (v : E3) :
    ιE3 (spinAct R v) = (R : Cl3) * ιE3 v * CliffordAlgebra.reverse (R : Cl3) :=
  CliffordAlgebra.euclideanThreeVec_spinThreeAct R v

theorem spinGroup_reverse_mul_self (R : spinGroup (TauCeti.realCliffordForm 3 0)) :
    CliffordAlgebra.reverse (R : Cl3) * (R : Cl3) = 1 :=
  CliffordAlgebra.spinGroup_reverse_mul_self R

theorem spinGroup_self_mul_reverse (R : spinGroup (TauCeti.realCliffordForm 3 0)) :
    (R : Cl3) * CliffordAlgebra.reverse (R : Cl3) = 1 :=
  CliffordAlgebra.spinGroup_self_mul_reverse R

/-- Determinant of the `Spin(3)` vector rotation `spinAct R` on `E3` equals `1`. -/
theorem det_spinAct (R : spinGroup (TauCeti.realCliffordForm 3 0)) :
    LinearMap.det (spinAct R : E3 →ₗ[ℝ] E3) = 1 :=
  CliffordAlgebra.det_spinThreeAct R

end CliffordBasics

section CliffordExponential

/-- Euler exponential formula `exp(t • J) = cos t • 1 + sin t • J` in `Cl3` whenever
`J * J = -1`. -/
theorem exp_smul_of_sq_eq_neg_one (J : Cl3) (hJ : J * J = -1) (t : ℝ) :
    NormedSpace.exp (t • J) = (Real.cos t) • (1 : Cl3) + (Real.sin t) • J :=
  CliffordAlgebra.exp_smul_of_sq_eq_neg_one J hJ t

/-- Basis bivector `e₁ ∧ e₂` in `Cl3`. -/
abbrev b12 : Cl3 := CliffordAlgebra.euclideanThreeB12

/-- Basis bivector `e₂ ∧ e₀` in `Cl3`. -/
abbrev b20 : Cl3 := CliffordAlgebra.euclideanThreeB20

/-- Basis bivector `e₀ ∧ e₁` in `Cl3`. -/
abbrev b01 : Cl3 := CliffordAlgebra.euclideanThreeB01

theorem b12_def : b12 = bivectorE3 (basisVec3 1) (basisVec3 2) :=
  CliffordAlgebra.euclideanThreeB12_def

theorem b20_def : b20 = bivectorE3 (basisVec3 2) (basisVec3 0) :=
  CliffordAlgebra.euclideanThreeB20_def

theorem b01_def : b01 = bivectorE3 (basisVec3 0) (basisVec3 1) :=
  CliffordAlgebra.euclideanThreeB01_def

theorem b12_eq : b12 = ιE3 (basisVec3 1) * ιE3 (basisVec3 2) :=
  CliffordAlgebra.euclideanThreeB12_eq

theorem b20_eq : b20 = ιE3 (basisVec3 2) * ιE3 (basisVec3 0) :=
  CliffordAlgebra.euclideanThreeB20_eq

theorem b01_eq : b01 = ιE3 (basisVec3 0) * ιE3 (basisVec3 1) :=
  CliffordAlgebra.euclideanThreeB01_eq

theorem b20_mul_b01 : b20 * b01 = -b12 :=
  CliffordAlgebra.euclideanThreeB20_mul_euclideanThreeB01

theorem b12_mul_b01 : b12 * b01 = b20 :=
  CliffordAlgebra.euclideanThreeB12_mul_euclideanThreeB01

/-- Linear independence of `{1, b20, b12, b01}` in the even subalgebra of `Cl3`. -/
theorem even_basis_eq_iff (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ) :
    a₀ • (1 : Cl3) + a₁ • b20 + a₂ • b12 + a₃ • b01 =
      b₀ • (1 : Cl3) + b₁ • b20 + b₂ • b12 + b₃ • b01 →
    a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ :=
  CliffordAlgebra.euclideanThreeEven_basis_eq_iff a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃

/-- Any bivector `B = c₀ e₁∧e₂ + c₁ e₂∧e₀ + c₂ e₀∧e₁` in `Cl3` is a pure bivector and satisfies
`B * B = -(c₀² + c₁² + c₂²) • 1`. -/
theorem isPureBivector_div_sq (c₀ c₁ c₂ : ℝ) :
    let B := c₀ • bivectorE3 (WithLp.toLp 2 (Pi.single 1 1)) (WithLp.toLp 2 (Pi.single 2 1)) +
      c₁ • bivectorE3 (WithLp.toLp 2 (Pi.single 2 1)) (WithLp.toLp 2 (Pi.single 0 1)) +
      c₂ • bivectorE3 (WithLp.toLp 2 (Pi.single 0 1)) (WithLp.toLp 2 (Pi.single 1 1))
    IsPureBivector B ∧ B * B = -(c₀ ^ 2 + c₁ ^ 2 + c₂ ^ 2) • (1 : Cl3) := by
  have h := CliffordAlgebra.isPureBivector_euclideanThree_sq c₀ c₁ c₂
  simpa only [CliffordAlgebra.euclideanThreeB12_def, CliffordAlgebra.euclideanThreeB20_def,
    CliffordAlgebra.euclideanThreeB01_def, CliffordAlgebra.euclideanThreeBasisVec_def] using h

end CliffordExponential

end Papers.arxiv_1710_11542

end
