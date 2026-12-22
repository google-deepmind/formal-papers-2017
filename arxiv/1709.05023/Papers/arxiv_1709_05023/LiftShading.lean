/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhengwei Liu, Kim Morrison, David
   Penneys, "Lifting shadings on symmetrically self-dual subfactor planar algebras",
   arXiv:1709.05023 (v1), https://arxiv.org/abs/1709.05023. Original paper copyright (c) 2017
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
module

public import Papers.arxiv_1709_05023.PlanarAlgebra

/-!
# Lifting shadings: Theorem A

Let `(P, Φ)` be a symmetrically self-dual shaded planar algebra. This module constructs the
unshaded planar algebra `Φ.lift` of Definition 1.7 of Liu, Morrison and Penneys, *Lifting shadings
on symmetrically self-dual subfactor planar algebras* (`arXiv:1709.05023v1`), and proves Theorem A:
`Φ.lift` is a `ℤ/2`-graded unshaded planar algebra whose re-shading is `P`.

## The construction

* The box spaces are `Φ.lift.Space (2 * k) = P_{k,+}` and `Φ.lift.Space (2 * k + 1) = 0`
  (`liftSpace`, with the identification `evenEquiv`).
* A tangle `U` with an even number of boundary points on every disk acts by
  `Z_un(U) = Z_sh(sh U) ∘ ⨂ᵢ ψᵢ`, where `sh U` is the checkerboard shading of `U` whose output
  disk has sign `+` (Definition 1.6), and `ψᵢ = id` if the `i`-th input disk of `sh U` has sign
  `+` and `ψᵢ = Φ_+` if it has sign `-` (`psi`, `liftZEven`).
* Every other tangle acts by zero (`liftZ`).

## Main results

* `SymmetricSelfDuality.liftZ_partialComp`: `Z_un(U ∘ᵢ V) = Z_un(U) ∘ᵢ Z_un(V)`. This is the
  two-case argument in the proof of Theorem A, according to the sign of the `i`-th input disk of
  `sh U`.
* `SymmetricSelfDuality.lift`: the unshaded planar algebra `Φ.lift` (Definition 1.7), which is
  `ℤ/2`-graded by `SymmetricSelfDuality.lift_isEvenSupported`.
* `SymmetricSelfDuality.reShadeLiftIso`: the isomorphism of shaded planar algebras between the
  re-shading of `Φ.lift` and `P`. By `SymmetricSelfDuality.reShadeLiftIso_intertwines` it carries
  the symmetric self-duality of Definition 1.4 to `Φ`.
* `theorem_A`: Theorem A.
* `example_1_8`: Example 1.8, the action of a one-click rotation on `Φ.lift`.
* `liftReShadeIso`: the other direction of the bijective correspondence of Remark 1.9: lifting
  the re-shading of a `ℤ/2`-graded unshaded planar algebra `Q` recovers `Q`.
-/

namespace Papers.arxiv_1709_05023

public section

open CategoryTheory.Operad

universe u v w

namespace SymmetricSelfDuality

variable {R : Type u} [CommRing R] {T : PlanarTangleSystem.{v}}
variable {P : ShadedPlanarAlgebra.{u, v, w} R T}

/-! ### The box spaces of the lift -/

/-- Auxiliary family for `liftSpace`: `P_{k,+}` over `true` and the zero module over `false`. -/
@[expose] def liftSpaceBranch (P : ShadedPlanarAlgebra.{u, v, w} R T) (k : ℕ) : Bool → Type w
  | true => P.Space (k, Shading.unshaded)
  | false => PUnit

instance instAddCommGroupLiftSpaceBranch (P : ShadedPlanarAlgebra.{u, v, w} R T) (k : ℕ) :
    ∀ b : Bool, AddCommGroup (liftSpaceBranch P k b)
  | true => P.instAddCommGroup (k, Shading.unshaded)
  | false => (inferInstance : AddCommGroup PUnit)

instance instModuleLiftSpaceBranch (P : ShadedPlanarAlgebra.{u, v, w} R T) (k : ℕ) :
    ∀ b : Bool, Module R (liftSpaceBranch P k b)
  | true => P.instModule (k, Shading.unshaded)
  | false => (inferInstance : Module R PUnit)

/-- **Definition 1.7.** The box spaces of the lift: `liftSpace P n` is `P_{n/2,+}` when `n` is
even, and zero when `n` is odd. -/
abbrev liftSpace (P : ShadedPlanarAlgebra.{u, v, w} R T) (n : ℕ) : Type w :=
  liftSpaceBranch P (n / 2) (decide (n % 2 = 0))

/-- The identification of `liftSpace P n` with `P_{k,+}` when `n = 2 * k`. -/
@[expose] def evenEquiv (P : ShadedPlanarAlgebra.{u, v, w} R T) {n k : ℕ} (h : n = 2 * k) :
    liftSpace P n ≃ₗ[R] P.Space (k, Shading.unshaded) :=
  (LinearEquiv.castIndex R (liftSpaceBranch P (n / 2))
      (show decide (n % 2 = 0) = true by simp [h])).trans
    (P.cast (show (n / 2, Shading.unshaded) = (k, Shading.unshaded) by simp [h]))

/-- The identification of `liftSpace P (2 * k)` with `P_{k,+}`. -/
abbrev liftSpaceTwoMulEquiv (P : ShadedPlanarAlgebra.{u, v, w} R T) (k : ℕ) :
    liftSpace P (2 * k) ≃ₗ[R] P.Space (k, Shading.unshaded) :=
  evenEquiv P rfl

/-- `liftSpace P n` is zero when `n` is odd. -/
lemma liftSpace_subsingleton_of_odd (P : ShadedPlanarAlgebra.{u, v, w} R T) {n : ℕ}
    (hn : ¬ Even n) : Subsingleton (liftSpace P n) := by
  have hmod : decide (n % 2 = 0) = false := decide_eq_false (by rwa [← Nat.even_iff])
  rw [liftSpace, hmod]
  exact (inferInstance : Subsingleton PUnit)

/-- `evenEquiv` absorbs a transport of its argument. -/
lemma evenEquiv_cast (P : ShadedPlanarAlgebra.{u, v, w} R T) {m n k : ℕ} (e : m = n)
    (h : n = 2 * k) (x : liftSpace P m) :
    evenEquiv P h (LinearEquiv.castIndex R (liftSpace P) e x) = evenEquiv P (e.trans h) x := by
  subst e
  rfl

/-- Two identifications of the same `liftSpace P n` differ by a transport. -/
lemma evenEquiv_apply_symm (P : ShadedPlanarAlgebra.{u, v, w} R T) {n k k' : ℕ} (h : n = 2 * k)
    (h' : n = 2 * k') (y : P.Space (k', Shading.unshaded)) :
    evenEquiv P h ((evenEquiv P h').symm y) =
      P.cast (congrArg (·, Shading.unshaded) (by omega : k' = k)) y := by
  obtain rfl : k' = k := by omega
  exact (evenEquiv P h).apply_symm_apply y

/-! ### The maps `ψᵢ` -/

/-- **Definition 1.7.** The map `ψ` attached to an input disk of colour `c = (n, ±)`: the
identity of `P_{n,+}` if the sign is `+`, and `Φ_+ : P_{n,+} → P_{n,-}` if the sign is `-`. -/
@[expose] def psi (Φ : SymmetricSelfDuality P) :
    ∀ c : ℕ × Shading, P.Space (c.fst, Shading.unshaded) →ₗ[R] P.Space c
  | (_, Shading.unshaded) => LinearMap.id
  | (n, Shading.shaded) => (Φ (n, Shading.unshaded)).toLinearMap

@[simp]
lemma psi_unshaded (Φ : SymmetricSelfDuality P) (n : ℕ) (x : P.Space (n, Shading.unshaded)) :
    psi Φ (n, Shading.unshaded) x = x := rfl

@[simp]
lemma psi_shaded (Φ : SymmetricSelfDuality P) (n : ℕ) (x : P.Space (n, Shading.unshaded)) :
    psi Φ (n, Shading.shaded) x = Φ (n, Shading.unshaded) x := rfl

/-- The identity `Φ_{±} ∘ ψ = ψ^op` used in Case 2 of the proof of Theorem A: applying `Φ` after
the map `ψ` of a disk gives the map `ψ` of the disk with the opposite sign. This is where
`Φ² = id` is used. -/
lemma phi_psi (Φ : SymmetricSelfDuality P) (c : ℕ × Shading)
    (x : P.Space (c.fst, Shading.unshaded)) :
    Φ c (psi Φ c x) = psi Φ (Shading.flipColor c) x := by
  obtain ⟨n, s⟩ := c
  cases s
  · rfl
  · exact Φ.involutive n Shading.unshaded x

/-- The map `ψ` of an input disk of colour `c`, as a map out of `liftSpace P n` for
`n = 2 * c.fst`. -/
def psiIn (Φ : SymmetricSelfDuality P) (c : ℕ × Shading) {n : ℕ} (h : n = 2 * c.fst) :
    liftSpace P n →ₗ[R] P.Space c :=
  psi Φ c ∘ₗ (evenEquiv P h).toLinearMap

/-- `psiIn` absorbs a transport of its argument. -/
lemma psiIn_cast (Φ : SymmetricSelfDuality P) (c : ℕ × Shading) {m n : ℕ} (e : m = n)
    (h : n = 2 * c.fst) (x : liftSpace P m) :
    psiIn Φ c h (LinearEquiv.castIndex R (liftSpace P) e x) = psiIn Φ c (e.trans h) x := by
  subst e
  rfl

/-- `psiIn` absorbs a transport of its value. -/
lemma cast_psiIn (Φ : SymmetricSelfDuality P) {c c' : ℕ × Shading} (e : c = c') {n : ℕ}
    (h : n = 2 * c.fst) (x : liftSpace P n) :
    P.cast e (psiIn Φ c h x) = psiIn Φ c' (e ▸ h) x := by
  subst e
  rfl

/-- `Φ ∘ ψ = ψ^op`, in terms of `psiIn`. -/
lemma phi_psiIn (Φ : SymmetricSelfDuality P) (c : ℕ × Shading) {n : ℕ} (h : n = 2 * c.fst)
    (x : liftSpace P n) :
    Φ c (psiIn Φ c h x) =
      psiIn Φ (Shading.flipColor c) (h.trans (by rw [Shading.flipColor_fst])) x :=
  phi_psi Φ c _

/-- On a disk of sign `+`, `ψ` is the identity. -/
lemma psiIn_of_unshaded (Φ : SymmetricSelfDuality P) {c : ℕ × Shading}
    (hc : c.snd = Shading.unshaded) {n : ℕ} (h : n = 2 * c.fst) (x : liftSpace P n) :
    psiIn Φ c h x =
      P.cast (Prod.ext rfl hc.symm : (c.fst, Shading.unshaded) = c) (evenEquiv P h x) := by
  obtain ⟨k, s⟩ := c
  obtain rfl : s = Shading.unshaded := hc
  rfl

/-- On a disk of sign `-`, `ψ` is `Φ_+`. -/
lemma psiIn_of_shaded (Φ : SymmetricSelfDuality P) {c : ℕ × Shading}
    (hc : c.snd = Shading.shaded) {n : ℕ} (h : n = 2 * c.fst) (x : liftSpace P n) :
    psiIn Φ c h x =
      P.cast (Prod.ext rfl hc.symm : Shading.flipColor (c.fst, Shading.unshaded) = c)
        (Φ (c.fst, Shading.unshaded) (evenEquiv P h x)) := by
  obtain ⟨k, s⟩ := c
  obtain rfl : s = Shading.shaded := hc
  rfl

/-! ### The action of tangles -/

/-- **Definition 1.7.** The action of an unshaded tangle `U` with an even number of boundary
points on every disk: `Z_un(U) = Z_sh(sh U) ∘ ⨂ᵢ ψᵢ`. -/
def liftZEven (Φ : SymmetricSelfDuality P) {I : Type} [Finite I]
    (U : T.unshaded.Op I) (hU : IsEvenTangle U) :
    MultilinearMap (RingHom.id R) (fun i : I => liftSpace P (T.unshaded.inColor U i))
      (liftSpace P (T.unshaded.outColor U)) :=
  ((evenEquiv P hU.outColor_eq).symm.toLinearMap ∘ₗ
      (P.cast (T.outColor_sh U hU)).toLinearMap).compMultilinearMap
    ((P.Z (T.sh U hU)).compLinearMap fun i =>
      psiIn Φ (T.shaded.inColor (T.sh U hU) i) (T.inColor_eq_two_mul_sh U hU i))

/-- **Definition 1.7.** The action of an arbitrary unshaded tangle `U`: `liftZEven` if every disk
of `U` has an even number of boundary points, and zero otherwise (in which case the source or the
target is zero). -/
noncomputable def liftZ (Φ : SymmetricSelfDuality P) {I : Type} [Finite I]
    (U : T.unshaded.Op I) :
    MultilinearMap (RingHom.id R) (fun i : I => liftSpace P (T.unshaded.inColor U i))
      (liftSpace P (T.unshaded.outColor U)) := by
  classical
  exact if hU : IsEvenTangle U then liftZEven Φ U hU else 0

lemma liftZ_of_isEven (Φ : SymmetricSelfDuality P) {I : Type} [Finite I]
    (U : T.unshaded.Op I) (hU : IsEvenTangle U) :
    liftZ Φ U = liftZEven Φ U hU := by
  classical
  simp [liftZ, hU]

lemma liftZ_of_not_isEven (Φ : SymmetricSelfDuality P) {I : Type} [Finite I]
    (U : T.unshaded.Op I) (hU : ¬ IsEvenTangle U) :
    liftZ Φ U = 0 := by
  classical
  simp [liftZ, hU]

/-- The defining formula `Z_un(U) = Z_sh(sh U) ∘ ⨂ᵢ ψᵢ`, read in `P_{k,+}` for any `k` with
`2 * k` the number of boundary points of the output disk of `U`. -/
lemma evenEquiv_liftZEven (Φ : SymmetricSelfDuality P) {I : Type} [Finite I]
    (U : T.unshaded.Op I) (hU : IsEvenTangle U) {k : ℕ} (hk : T.unshaded.outColor U = 2 * k)
    (x : ∀ i : I, liftSpace P (T.unshaded.inColor U i)) :
    evenEquiv P hk (liftZEven Φ U hU x) =
      P.cast ((T.outColor_sh U hU).trans (congrArg (·, Shading.unshaded) (by omega)))
        (P.Z (T.sh U hU) fun i =>
          psiIn Φ (T.shaded.inColor (T.sh U hU) i) (T.inColor_eq_two_mul_sh U hU i) (x i)) := by
  simp only [liftZEven, LinearMap.compMultilinearMap_apply, MultilinearMap.compLinearMap_apply,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, evenEquiv_apply_symm,
    castIndex_trans_apply]

/-- **Theorem A, compatibility with composition.** `Z_un(U ∘ᵢ V) = Z_un(U) ∘ᵢ Z_un(V)` for all
unshaded tangles `U` and `V`. For tangles with an even number of boundary points on every disk
this is the two-case argument of the paper, according to the sign `±ᵢ(sh U)`. -/
theorem liftZ_partialComp (Φ : SymmetricSelfDuality P) {I J : Type} [Finite I] [Finite J]
    (i₀ : I) (U : T.unshaded.Op I) (V : T.unshaded.Op J)
    (h : T.unshaded.outColor V = T.unshaded.inColor U i₀)
    (x : ∀ p : GraftIndex I i₀ J,
      liftSpace P (T.unshaded.inColor (T.unshaded.partialComp i₀ U V h) p)) :
    LinearEquiv.castIndex R (liftSpace P) (T.unshaded.outColor_partialComp i₀ U V h)
      (liftZ Φ (T.unshaded.partialComp i₀ U V h) x) =
      liftZ Φ U (fun i => by
        classical
        exact if hi : i = i₀ then
          LinearEquiv.castIndex R (liftSpace P) (by rw [hi, h])
            (liftZ Φ V (fun j => LinearEquiv.castIndex R (liftSpace P)
              (T.unshaded.inColor_partialComp_inr i₀ U V h j) (x (Sum.inr j))))
        else
          LinearEquiv.castIndex R (liftSpace P)
            (T.unshaded.inColor_partialComp_inl i₀ U V h ⟨i, hi⟩) (x (Sum.inl ⟨i, hi⟩))) := by
  classical
  by_cases hUV : IsEvenTangle (T.unshaded.partialComp i₀ U V h)
  · have hU : IsEvenTangle U := T.isEven_left_of_partialComp i₀ U V h hUV
    have hV : IsEvenTangle V := T.isEven_right_of_partialComp i₀ U V h hUV
    apply (evenEquiv P hU.outColor_eq).injective
    rw [liftZ_of_isEven Φ _ hUV, liftZ_of_isEven Φ U hU, liftZ_of_isEven Φ V hV, evenEquiv_cast,
      evenEquiv_liftZEven, evenEquiv_liftZEven]
    cases hSign : T.inSign (T.sh U hU) i₀
    · -- Case 1: `±ᵢ(sh U) = +`, so that `sh(U ∘ᵢ V) = sh(U) ∘ᵢ sh(V)`.
      rw [P.cast_Z_congr (T.sh_partialComp_unshaded i₀ U V h hUV hU hV hSign),
        P.cast_Z_partialComp]
      refine P.cast_Z_ext (fun i => ?_) _ _
      by_cases hi : i = i₀
      · subst hi
        simp only [↓reduceDIte, cast_psiIn, psiIn_cast]
        -- `ψᵢ(sh U) = id`
        rw [psiIn_of_unshaded Φ hSign, evenEquiv_liftZEven, castIndex_trans_apply]
        refine P.cast_Z_ext (fun j => ?_) _ _
        rw [psiIn_cast]
      · simp only [hi, ↓reduceDIte, cast_psiIn, psiIn_cast]
    · -- Case 2: `±ᵢ(sh U) = -`, so that `sh(U ∘ᵢ V) = sh(U) ∘ᵢ sh(V)^op`.
      rw [P.cast_Z_congr (T.sh_partialComp_shaded i₀ U V h hUV hU hV hSign),
        P.cast_Z_partialComp]
      refine P.cast_Z_ext (fun i => ?_) _ _
      by_cases hi : i = i₀
      · subst hi
        simp only [↓reduceDIte, cast_psiIn, psiIn_cast]
        -- `ψᵢ(sh U) = Φ_+`, and `Φ ∘ Z(sh V) = Z(sh(V)^op) ∘ ⨂ⱼ Φ`
        rw [psiIn_of_shaded Φ hSign, evenEquiv_liftZEven, Φ.map_cast, Φ.map_Z_op,
          castIndex_trans_apply, castIndex_trans_apply]
        refine P.cast_Z_ext (fun j => ?_) _ _
        -- `Φ ∘ ψⱼ(sh V) = ψⱼ(sh(V)^op)`
        rw [psiIn_cast, phi_psiIn, cast_psiIn]
      · simp only [hi, ↓reduceDIte, cast_psiIn, psiIn_cast]
  · -- Some disk of `U ∘ᵢ V` has an odd number of boundary points: both sides vanish.
    rw [liftZ_of_not_isEven Φ _ hUV, zero_apply, map_zero]
    by_cases hU : IsEvenTangle U
    · have hV : ¬ IsEvenTangle V := fun hV => hUV (hU.partialComp hV i₀ h)
      refine ((liftZ Φ U).map_coord_zero i₀ ?_).symm
      simp only [↓reduceDIte, liftZ_of_not_isEven Φ V hV, zero_apply, map_zero]
    · rw [liftZ_of_not_isEven Φ U hU, zero_apply]

/-! ### The lifted planar algebra -/

/-- **Definition 1.7 and Theorem A.** The unshaded planar algebra `Φ.lift` obtained by lifting
the shading of a symmetrically self-dual shaded planar algebra `(P, Φ)`: its box spaces are
`liftSpace P` and its partition function is `liftZ Φ`. -/
@[expose, reducible] noncomputable def lift (Φ : SymmetricSelfDuality P) :
    UnshadedPlanarAlgebra.{u, v, w} R T where
  Space := liftSpace P
  instAddCommGroup n := instAddCommGroupLiftSpaceBranch P (n / 2) (decide (n % 2 = 0))
  instModule n := instModuleLiftSpaceBranch P (n / 2) (decide (n % 2 = 0))
  Z := liftZ Φ
  Z_unit n x := by
    by_cases hn : Even n
    · obtain ⟨k, rfl⟩ := even_iff_two_dvd.mp hn
      have hunit : IsEvenTangle (T.unshaded.unit (2 * k)) := IsEvenTangle.unit_iff.mpr hn
      apply (evenEquiv P (rfl : 2 * k = 2 * k)).injective
      rw [liftZ_of_isEven Φ _ hunit, evenEquiv_cast, evenEquiv_cast, evenEquiv_liftZEven,
        P.cast_Z_congr (T.sh_unit k hunit), P.cast_Z_unit, cast_psiIn, cast_psiIn]
      rfl
    · have := liftSpace_subsingleton_of_odd P hn
      exact Subsingleton.elim _ _
  Z_reindex e U x := by
    by_cases hU : IsEvenTangle U
    · have hUe : IsEvenTangle (T.unshaded.reindex e U) := (IsEvenTangle.reindex_iff e U).mpr hU
      apply (evenEquiv P hU.outColor_eq).injective
      rw [liftZ_of_isEven Φ _ hUe, liftZ_of_isEven Φ U hU, evenEquiv_cast, evenEquiv_liftZEven,
        evenEquiv_liftZEven, P.cast_Z_congr (T.sh_reindex e U hU hUe), P.cast_Z_reindex]
      refine P.cast_Z_ext (fun i => ?_) _ _
      simp only [cast_psiIn, psiIn_cast]
    · rw [liftZ_of_not_isEven Φ _ (mt (IsEvenTangle.reindex_iff e U).mp hU),
        liftZ_of_not_isEven Φ U hU, zero_apply, zero_apply,
        map_zero]
  Z_partialComp := Φ.liftZ_partialComp

@[simp]
lemma lift_Z (Φ : SymmetricSelfDuality P) {I : Type} [Finite I] (U : T.unshaded.Op I) :
    Φ.lift.Z U = liftZ Φ U := rfl

/-- **Theorem A.** The lift `Φ.lift` is `ℤ/2`-graded: `Φ.lift.Space (2 * n + 1) = 0`. -/
theorem lift_isEvenSupported (Φ : SymmetricSelfDuality P) : Φ.lift.IsEvenSupported := fun n =>
  liftSpace_subsingleton_of_odd P (Nat.not_even_iff_odd.mpr ⟨n, rfl⟩)

/-! ### Theorem A: the re-shading of the lift is `P` -/

/-- The components of `reShadeLiftIso`: on `Φ.lift.reShade.Space (n, +) = P_{n,+}` the identity,
and on `Φ.lift.reShade.Space (n, -) = P_{n,+}` the map `Φ_+ : P_{n,+} → P_{n,-}`. -/
@[expose] def reShadeLiftEquiv (Φ : SymmetricSelfDuality P) :
    ∀ c : ℕ × Shading, liftSpace P (2 * c.fst) ≃ₗ[R] P.Space c
  | (n, Shading.unshaded) => liftSpaceTwoMulEquiv P n
  | (n, Shading.shaded) => (liftSpaceTwoMulEquiv P n).trans (Φ (n, Shading.unshaded))

lemma reShadeLiftEquiv_apply (Φ : SymmetricSelfDuality P) (c : ℕ × Shading)
    (y : liftSpace P (2 * c.fst)) :
    reShadeLiftEquiv Φ c y = psiIn Φ c rfl y := by
  obtain ⟨n, s⟩ := c
  cases s <;> rfl

/-- **Theorem A.** The re-shading of `Φ.lift` (Definition 1.4) is isomorphic to `P` as a shaded
planar algebra. -/
@[expose] noncomputable def reShadeLiftIso (Φ : SymmetricSelfDuality P) :
    ShadedPlanarAlgebra.Iso Φ.lift.reShade P where
  toLinearEquiv := reShadeLiftEquiv Φ
  map_Z S x := by
    have hF : IsEvenTangle (T.forget S) := T.forget_isEven S
    rw [UnshadedPlanarAlgebra.reShade_Z_apply, reShadeLiftEquiv_apply, lift_Z,
      liftZ_of_isEven Φ _ hF, psiIn_cast]
    cases hOut : T.outSign S
    · -- `±₀(S) = +`, so that `sh(S^un) = S`
      rw [psiIn_of_unshaded Φ hOut, evenEquiv_liftZEven, castIndex_trans_apply,
        P.cast_Z_congr (T.sh_forget_of_unshaded S hOut)]
      refine (P.cast_Z_ext (fun i => ?_) _ rfl).trans (castIndex_rfl_apply _ _ _)
      rw [cast_psiIn, psiIn_cast, reShadeLiftEquiv_apply]
    · -- `±₀(S) = -`, so that `sh(S^un) = S^op`, and `Φ ∘ Z(S^op) = Z(S) ∘ ⨂ᵢ Φ`
      rw [psiIn_of_shaded Φ hOut, evenEquiv_liftZEven,
        P.cast_Z_congr (T.sh_forget_of_shaded S hOut), Φ.map_cast, Φ.map_Z_op,
        castIndex_trans_apply, castIndex_trans_apply, P.cast_Z_congr (T.op_op S)]
      refine (P.cast_Z_ext (fun i => ?_) _ rfl).trans (castIndex_rfl_apply _ _ _)
      rw [cast_psiIn, psiIn_cast, phi_psiIn, castIndex_trans_apply, cast_psiIn,
        reShadeLiftEquiv_apply]

/-- **Theorem A.** The isomorphism `reShadeLiftIso` carries the symmetric self-duality of
`Φ.lift.reShade` which switches the shading (Definition 1.4) to the symmetric self-duality `Φ`
of `P`. -/
theorem reShadeLiftIso_intertwines (Φ : SymmetricSelfDuality P) (n : ℕ) (s : Shading)
    (x : Φ.lift.reShade.Space (n, s)) :
    Φ (n, s) (Φ.reShadeLiftIso (n, s) x) =
      Φ.reShadeLiftIso (n, s.flip) (Φ.lift.reShadeSymmetricSelfDuality (n, s) x) := by
  cases s
  · rfl
  · exact Φ.involutive n Shading.unshaded (liftSpaceTwoMulEquiv P n x)

end SymmetricSelfDuality

/-- **Theorem A.** Let `P` be a symmetrically self-dual shaded planar algebra, with symmetric
self-duality `Φ`. Then there is a `ℤ/2`-graded unshaded planar algebra `Q` whose re-shading is
`P`: there is an isomorphism of shaded planar algebras `Q.reShade ≅ P` which carries the
symmetric self-duality of `Q.reShade` switching the shading (Definition 1.4) to `Φ`. -/
theorem theorem_A {R : Type u} [CommRing R] {T : PlanarTangleSystem.{v}}
    (P : ShadedPlanarAlgebra.{u, v, w} R T) (Φ : SymmetricSelfDuality P) :
    ∃ (Q : UnshadedPlanarAlgebra.{u, v, w} R T) (iso : ShadedPlanarAlgebra.Iso Q.reShade P),
      Q.IsEvenSupported ∧
      ∀ (n : ℕ) (s : Shading) (x : Q.reShade.Space (n, s)),
        Φ (n, s) (iso (n, s) x) = iso (n, s.flip) (Q.reShadeSymmetricSelfDuality (n, s) x) :=
  ⟨Φ.lift, Φ.reShadeLiftIso, Φ.lift_isEvenSupported, Φ.reShadeLiftIso_intertwines⟩

/-! ### Example 1.8: the one-click rotation -/

/-- **Example 1.8.** Let `F` be the one-click rotation tangle on `2 * k` strands: a unary unshaded
tangle whose input and output disks have `2 * k` boundary points, and such that the input disk of
its checkerboard shading `sh(F)` has sign `-`. Write `Z_un(F)` for its action on
`Φ.lift.Space (2 * k) = P_{k,+}`. Then

1. `Z_un(F) = Z_sh(sh F) ∘ Φ_+` on `P_{k,+}`, and
2. `Z_un(F) ∘ Z_un(F) = Z_un(F ∘ F)`. -/
theorem example_1_8 {R : Type u} [CommRing R] {T : PlanarTangleSystem.{v}}
    (P : ShadedPlanarAlgebra.{u, v, w} R T) (Φ : SymmetricSelfDuality P)
    (k : ℕ) (F : T.unshaded.Op PUnit)
    (hin : T.unshaded.inColor F PUnit.unit = 2 * k)
    (hout : T.unshaded.outColor F = 2 * k)
    (hFsign : T.inSign (T.sh F (.of_unary hin hout)) PUnit.unit = Shading.shaded) :
    let hF : IsEvenTangle F := .of_unary hin hout
    let ZF : Φ.lift.Space (2 * k) →ₗ[R] Φ.lift.Space (2 * k) := Φ.lift.unaryMap F hin hout
    (∀ x : P.Space (k, Shading.unshaded),
      SymmetricSelfDuality.liftSpaceTwoMulEquiv P k
          (ZF ((SymmetricSelfDuality.liftSpaceTwoMulEquiv P k).symm x)) =
        P.unaryMap (T.sh F hF)
          (Prod.ext (by rw [T.inHalfCount_sh, hin, Nat.mul_div_right k two_pos]) hFsign)
          (by rw [T.outColor_sh, hout, Nat.mul_div_right k two_pos]) (Φ.phiPlus k x)) ∧
    (∀ x : Φ.lift.Space (2 * k),
      ZF (ZF x) =
        Φ.lift.cast (by rw [T.unshaded.outColor_partialComp, hout])
          (Φ.lift.Z (T.unshaded.partialComp PUnit.unit F F (hout.trans hin.symm)) fun p =>
            Φ.lift.cast
              (by
                rcases p with ⟨u, hu⟩ | u
                · exact False.elim (hu (Subsingleton.elim u PUnit.unit))
                · cases u; rw [T.unshaded.inColor_partialComp_inr, hin]) x)) := by
  intro hF ZF
  open SymmetricSelfDuality in
  refine ⟨fun x => ?_, fun x => ?_⟩
  · rw [ColoredOperad.Algebra.unaryMap_apply, ColoredOperad.Algebra.unaryMap_apply, lift_Z,
      liftZ_of_isEven Φ F hF, evenEquiv_cast, evenEquiv_liftZEven]
    refine P.cast_Z_ext (fun u => ?_) _ _
    rw [psiIn_cast, psiIn_of_shaded Φ hFsign, evenEquiv_apply_symm, Φ.map_cast,
      castIndex_trans_apply]
    rfl
  · classical
    rw [ColoredOperad.Algebra.unaryMap_apply, ColoredOperad.Algebra.unaryMap_apply,
      Φ.lift.cast_Z_partialComp]
    refine Φ.lift.cast_Z_ext (fun u => ?_) _ _
    simp only [↓reduceDIte, castIndex_trans_apply]

/-! ### Remark 1.9: lifting a re-shading -/

/-- The components of `liftReShadeIso`. -/
noncomputable def liftReShadeEquiv {R : Type u} [CommRing R] {T : PlanarTangleSystem.{v}}
    (Q : UnshadedPlanarAlgebra.{u, v, w} R T) (hQ : Q.IsEvenSupported) (n : ℕ) :
    SymmetricSelfDuality.liftSpace Q.reShade n ≃ₗ[R] Q.Space n :=
  if hn : Even n then
    (SymmetricSelfDuality.evenEquiv Q.reShade (Nat.two_mul_div_two_of_even hn).symm).trans
      (Q.cast (Nat.two_mul_div_two_of_even hn))
  else
    have := SymmetricSelfDuality.liftSpace_subsingleton_of_odd Q.reShade hn
    have := Q.subsingleton_of_odd hQ (Nat.not_even_iff_odd.mp hn)
    LinearEquiv.ofSubsingleton _ _

lemma liftReShadeEquiv_of_even {R : Type u} [CommRing R] {T : PlanarTangleSystem.{v}}
    (Q : UnshadedPlanarAlgebra.{u, v, w} R T) (hQ : Q.IsEvenSupported) {n k : ℕ} (h : n = 2 * k)
    (x : SymmetricSelfDuality.liftSpace Q.reShade n) :
    liftReShadeEquiv Q hQ n x = Q.cast h.symm (SymmetricSelfDuality.evenEquiv Q.reShade h x) := by
  have hn : Even n := h ▸ even_two_mul k
  obtain ⟨y, rfl⟩ := (SymmetricSelfDuality.evenEquiv Q.reShade h).symm.surjective x
  rw [liftReShadeEquiv, dite_eq_left hn, LinearEquiv.trans_apply,
    SymmetricSelfDuality.evenEquiv_apply_symm, LinearEquiv.apply_symm_apply,
    UnshadedPlanarAlgebra.reShade_cast, castIndex_trans_apply]

/-- For the symmetric self-duality of a re-shading, every `ψ` is the identity. -/
private lemma psiIn_reShade {R : Type u} [CommRing R] {T : PlanarTangleSystem.{v}}
    (Q : UnshadedPlanarAlgebra.{u, v, w} R T) (c : ℕ × Shading) {n : ℕ} (h : n = 2 * c.fst)
    (x : SymmetricSelfDuality.liftSpace Q.reShade n) :
    SymmetricSelfDuality.psiIn Q.reShadeSymmetricSelfDuality c h x =
      SymmetricSelfDuality.evenEquiv Q.reShade h x := by
  obtain ⟨k, s⟩ := c
  cases s <;> rfl

/-- **Remark 1.9.** The correspondence of Theorem A is bijective: if `Q` is a `ℤ/2`-graded
unshaded planar algebra, then lifting the shading of `Q.reShade`, with the symmetric self-duality
which switches the shading, recovers `Q` up to isomorphism of unshaded planar algebras. -/
noncomputable def liftReShadeIso {R : Type u} [CommRing R] {T : PlanarTangleSystem.{v}}
    (Q : UnshadedPlanarAlgebra.{u, v, w} R T) (hQ : Q.IsEvenSupported) :
    UnshadedPlanarAlgebra.Iso (Q.reShadeSymmetricSelfDuality).lift Q where
  toLinearEquiv := liftReShadeEquiv Q hQ
  map_Z U x := by
    open SymmetricSelfDuality in
    by_cases hU : IsEvenTangle U
    · -- `Z_un(U)` is the action of `sh(U)` on `Q.reShade`, which is the action of `U` on `Q`
      rw [lift_Z, liftZ_of_isEven _ U hU, liftReShadeEquiv_of_even Q hQ hU.outColor_eq,
        evenEquiv_liftZEven, UnshadedPlanarAlgebra.reShade_Z_apply,
        UnshadedPlanarAlgebra.reShade_cast, castIndex_trans_apply, castIndex_trans_apply,
        Q.cast_Z_congr (T.forget_sh U hU)]
      refine (Q.cast_Z_ext (fun i => ?_) _ rfl).trans (castIndex_rfl_apply _ _ _)
      rw [psiIn_reShade, liftReShadeEquiv_of_even Q hQ (T.inColor_eq_two_mul_sh U hU i),
        castIndex_trans_apply]
    · -- Some disk of `U` has an odd number of boundary points: both sides vanish.
      rw [hQ.eq_zero_of_not_isEven hU (Q.Z U), lift_Z, liftZ_of_not_isEven _ U hU,
        zero_apply, map_zero]

end

end Papers.arxiv_1709_05023
