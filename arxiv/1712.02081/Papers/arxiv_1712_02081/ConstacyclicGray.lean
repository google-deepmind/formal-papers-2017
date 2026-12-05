module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongsheng Tang, Ting Yao, Shixin Zhu,
   Xiaoshan Kai, "A family of constacyclic codes over $\mathbb{F}_{2^{m}}+u\mathbb{F}_{2^{m}}$
   and its application to quantum codes", arXiv:1712.02081 (v2),
   https://arxiv.org/abs/1712.02081. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ConstacyclicCode
public import PaperLib.InformationTheory.Coding.CyclicCode
public import Papers.arxiv_1712_02081.Basic

/-!
# Gray Images of $(1+u)$-Constacyclic Codes over $\mathbb{F}_{2^m} + u\mathbb{F}_{2^m}$

Formalization of Section 4 (and the polynomial-ideal shift correspondence of Section 2) of
Tang, Yao, Zhu, and Kai (`arXiv:1712.02081v2`) under standard Lean axioms:

1. **Shift commutation (`Proposition 4.1`)**: the `(ZMod 2)`-linear Gray map
   `grayMap B n : (Fin n → DualNumber F) ≃ₗ[ZMod 2] (Fin (2 * m * n) → ZMod 2)` intertwines the
   `(1 + u)`-constacyclic shift on `(DualNumber F)^n` with the `m`-fold binary cyclic shift on
   `(ZMod 2)^{2 m n}` (`grayMap_constacyclicShift`, `grayMap_comp_constacyclicShift`).
2. **Quasi-cyclic characterization (`Theorem 4.2` and `Corollary 4.3`)**: a linear code `C` of
   length `n` over `DualNumber F` is `(1 + u)`-constacyclic if and only if its Gray image
   `grayImage B C` is an index-`m` quasi-cyclic binary linear code of length `2 * m * n`
   (`isConstacyclicCode_iff_isQuasiCyclicCode_grayImage`), which is moreover Lee-to-Hamming
   distance-invariant (`grayImage_constacyclicCode_properties`).
3. **Polynomial representation and shift correspondence (`Section 2`)**: via
   `TauCeti.codewordToPoly` and `TauCeti.codewordToPoly_constacyclicShift`, `c`-constacyclic
   shifting corresponds to multiplication by `X` modulo `X ^ n - C (c : R)`
   (`mem_constacyclic_iff_poly_shift_mem`, `isConstacyclicCode_unit_iff_quotient_ideal`,
   `isCyclicCode_iff_quotient_ideal`, `isConstacyclicCode_iff_quotient_ideal`).

## Main declarations

* `Papers.arxiv_1712_02081.grayMap_constacyclicShift`,
  `Papers.arxiv_1712_02081.grayMap_comp_constacyclicShift`,
  `Papers.arxiv_1712_02081.grayMap_constacyclicShift_pow`.
* `Papers.arxiv_1712_02081.isConstacyclicCode_iff_isQuasiCyclicCode_grayImage`,
  `Papers.arxiv_1712_02081.grayImage_constacyclicCode_properties`,
  `Papers.arxiv_1712_02081.isConstacyclicCode_cyclicCodeOfGenPoly_onePlusU`.
* `Papers.arxiv_1712_02081.codewordToPoly_onePlusU_constacyclicShift`,
  `Papers.arxiv_1712_02081.mem_constacyclicShift_iff_poly_shift_mem`,
  `Papers.arxiv_1712_02081.mem_constacyclic_iff_poly_shift_mem`,
  `Papers.arxiv_1712_02081.isConstacyclicCode_unit_iff_quotient_ideal`,
  `Papers.arxiv_1712_02081.isCyclicCode_iff_quotient_ideal`,
  `Papers.arxiv_1712_02081.isConstacyclicCode_iff_quotient_ideal`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1712.02081v2`), Section 2
(polynomial representation of cyclic and $(1+u)$-constacyclic codes) and Section 4:
* Proposition 4.1 ($\Phi \nu = \sigma^m \Phi$): `grayMap_constacyclicShift`,
  `grayMap_comp_constacyclicShift`.
* Theorem 4.2 ($C$ is $(1+u)$-constacyclic iff $\Phi(C)$ is index-$m$ quasi-cyclic):
  `isConstacyclicCode_iff_isQuasiCyclicCode_grayImage`.
* Corollary 4.3 (distance-invariant linear index-$m$ quasi-cyclic Gray image):
  `grayImage_constacyclicCode_properties`.
* Section 2 polynomial shift characterization: `mem_constacyclicShift_iff_poly_shift_mem`,
  `mem_constacyclic_iff_poly_shift_mem`, `isConstacyclicCode_unit_iff_quotient_ideal`,
  `isCyclicCode_iff_quotient_ideal`, `isConstacyclicCode_iff_quotient_ideal`.
-/

public section

namespace Papers.arxiv_1712_02081

open Finset Module Polynomial

/-! ### 1. Commutation of the Gray Map with the `(1 + u)`-Constacyclic Shift (`Proposition 4.1`) -/

section ShiftCommutation

private lemma cyclicShiftPerm_pow_val_local {N : ℕ} [NeZero N] (k : ℕ) (x : Fin N) :
    (((TauCeti.cyclicShiftPerm N) ^ k) x : ℕ) = ((x : ℕ) + k) % N := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt x.2]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, TauCeti.cyclicShiftPerm_apply_val, ih, Nat.mod_add_mod,
      Nat.add_assoc]

private lemma cyclicShiftPerm_pow_symm_eq_of_add_mod {N : ℕ} [NeZero N] (k : ℕ) (x y : Fin N)
    (h : ((y : ℕ) + k) % N = (x : ℕ)) :
    ((TauCeti.cyclicShiftPerm N) ^ k).symm x = y := by
  apply ((TauCeti.cyclicShiftPerm N) ^ k).injective
  rw [Equiv.apply_symm_apply]
  exact Fin.ext (by rw [cyclicShiftPerm_pow_val_local, h])

private lemma cyclicShiftEquiv_pow_apply_local {R : Type*} [Semiring R] (N k : ℕ) (v : Fin N → R)
    (x : Fin N) :
    ((TauCeti.cyclicShiftEquiv R N) ^ k) v x = v (((TauCeti.cyclicShiftPerm N) ^ k).symm x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, TauCeti.cyclicShiftEquiv_apply, ih]
    rfl

private lemma mul_onePlusU_fst_snd {F : Type*} [Ring F] (x : DualNumber F) :
    (x * onePlusU F).fst = x.fst ∧ (x * onePlusU F).snd = x.fst + x.snd := by
  constructor <;> simp [onePlusU_def]

private lemma mul_onePlusU_fst_add_snd {F : Type*} [Ring F] [CharP F 2] (x : DualNumber F) :
    (x * onePlusU F).fst + (x * onePlusU F).snd = x.snd := by
  obtain ⟨hfst, hsnd⟩ := mul_onePlusU_fst_snd x
  rw [hfst, hsnd, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-- **Proposition 4.1**: on `Fin n → DualNumber F` in characteristic `2`, applying the Gray map
`grayMap B n` after the `(1 + u)`-constacyclic shift equals applying the `m`-th power of the
binary cyclic shift `TauCeti.cyclicShiftEquiv (ZMod 2) (2 * m * n)` after `grayMap B n`. -/
theorem grayMap_constacyclicShift {F : Type*} [Field F] [CharP F 2] [Algebra (ZMod 2) F]
    {m : ℕ} (B : Module.Basis (Fin m) (ZMod 2) F) (n : ℕ) (c : Fin n → DualNumber F) :
    grayMap B n (TauCeti.constacyclicShift (DualNumber F) n (onePlusUUnit F) c) =
      ((TauCeti.cyclicShiftEquiv (ZMod 2) (2 * m * n)) ^ m) (grayMap B n c) := by
  rcases n with _ | n'
  · exact funext fun idx ↦ Fin.elim0 (by simpa only [mul_zero] using idx)
  · set N : ℕ := 2 * m * (n' + 1)
    funext idx
    have hm_pos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · exact Fin.elim0 (by simpa only [N, mul_zero, zero_mul] using idx)
      · exact hpos
    have hN_pos : 0 < N := Nat.mul_pos (Nat.mul_pos (by omega) hm_pos) (Nat.succ_pos n')
    have : NeZero N := ⟨Nat.ne_of_gt hN_pos⟩
    obtain ⟨⟨⟨b, i⟩, j⟩, rfl⟩ := (blockIndexEquiv m (n' + 1)).surjective idx
    rw [cyclicShiftEquiv_pow_apply_local]
    rcases b with ⟨_ | _ | _, hb⟩
    · have hb0 : (⟨0, hb⟩ : Fin 2) = 0 := rfl
      rw [hb0]
      refine Fin.cases ?_ (fun i' ↦ ?_) i
      · have hsymm :
            ((TauCeti.cyclicShiftPerm N) ^ m).symm
              (blockIndexEquiv m (n' + 1) ((0, 0), j)) =
            blockIndexEquiv m (n' + 1) ((1, Fin.last n'), j) := by
          apply cyclicShiftPerm_pow_symm_eq_of_add_mod
          simp only [blockIndexEquiv_apply_val, Fin.val_zero, zero_mul, zero_add, Fin.val_one,
            one_mul, Fin.val_last]
          have hadd : (n' + 1 + n') * m + j.1 + m = j.1 + N := by
            dsimp only [N]
            ring
          rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.lt_trans j.2 (by
            dsimp only [N]
            nlinarith [Nat.succ_pos n']))]
        rw [hsymm, grayMap_apply_fst_block, grayMap_apply_snd_block,
          TauCeti.constacyclicShift_apply_zero, onePlusUUnit_val, (mul_onePlusU_fst_snd _).2]
      · have hsymm :
            ((TauCeti.cyclicShiftPerm N) ^ m).symm
              (blockIndexEquiv m (n' + 1) ((0, i'.succ), j)) =
            blockIndexEquiv m (n' + 1) ((0, i'.castSucc), j) := by
          apply cyclicShiftPerm_pow_symm_eq_of_add_mod
          simp only [blockIndexEquiv_apply_val, Fin.val_zero, zero_mul, zero_add, Fin.val_castSucc,
            Fin.val_succ]
          have hadd : i'.1 * m + j.1 + m = (i'.1 + 1) * m + j.1 := by ring
          have hlt : (i'.1 + 1) * m + j.1 < N := by
            simpa only [N, blockIndexEquiv_apply_val, Fin.val_zero, zero_mul, zero_add,
              Fin.val_succ] using (blockIndexEquiv m (n' + 1) ((0, i'.succ), j)).2
          rw [hadd, Nat.mod_eq_of_lt hlt]
        rw [hsymm, grayMap_apply_fst_block, grayMap_apply_fst_block,
          TauCeti.constacyclicShift_apply_succ]
    · have hb1 : (⟨1, hb⟩ : Fin 2) = 1 := Fin.ext rfl
      rw [hb1]
      refine Fin.cases ?_ (fun i' ↦ ?_) i
      · have hsymm :
            ((TauCeti.cyclicShiftPerm N) ^ m).symm
              (blockIndexEquiv m (n' + 1) ((1, 0), j)) =
            blockIndexEquiv m (n' + 1) ((0, Fin.last n'), j) := by
          apply cyclicShiftPerm_pow_symm_eq_of_add_mod
          simp only [blockIndexEquiv_apply_val, Fin.val_zero, zero_mul, zero_add, Fin.val_last,
            Fin.val_one, one_mul, add_zero]
          have hadd : n' * m + j.1 + m = (n' + 1) * m + j.1 := by ring
          have hlt : (n' + 1) * m + j.1 < N := by
            simpa only [N, blockIndexEquiv_apply_val, Fin.val_one, one_mul, Fin.val_zero,
              add_zero] using (blockIndexEquiv m (n' + 1) ((1, 0), j)).2
          rw [hadd, Nat.mod_eq_of_lt hlt]
        rw [hsymm, grayMap_apply_snd_block, grayMap_apply_fst_block,
          TauCeti.constacyclicShift_apply_zero, onePlusUUnit_val, mul_onePlusU_fst_add_snd]
      · have hsymm :
            ((TauCeti.cyclicShiftPerm N) ^ m).symm
              (blockIndexEquiv m (n' + 1) ((1, i'.succ), j)) =
            blockIndexEquiv m (n' + 1) ((1, i'.castSucc), j) := by
          apply cyclicShiftPerm_pow_symm_eq_of_add_mod
          simp only [blockIndexEquiv_apply_val, Fin.val_one, one_mul, Fin.val_castSucc,
            Fin.val_succ]
          have hadd : (n' + 1 + i'.1) * m + j.1 + m = (n' + 1 + (i'.1 + 1)) * m + j.1 := by ring
          have hlt : (n' + 1 + (i'.1 + 1)) * m + j.1 < N := by
            simpa only [N, blockIndexEquiv_apply_val, Fin.val_one, one_mul, Fin.val_succ] using
              (blockIndexEquiv m (n' + 1) ((1, i'.succ), j)).2
          rw [hadd, Nat.mod_eq_of_lt hlt]
        rw [hsymm, grayMap_apply_snd_block, grayMap_apply_snd_block,
          TauCeti.constacyclicShift_apply_succ]
    · omega

/-- Operator form of **Proposition 4.1** (`Φ ∘ ν = σ^m ∘ Φ`) as `(ZMod 2)`-linear maps. -/
theorem grayMap_comp_constacyclicShift {F : Type*} [Field F] [CharP F 2] [Algebra (ZMod 2) F]
    {m : ℕ} (B : Module.Basis (Fin m) (ZMod 2) F) (n : ℕ) :
    (grayMap B n).toLinearMap.comp
        ((TauCeti.constacyclicShift (DualNumber F) n (onePlusUUnit F)).restrictScalars (ZMod 2)) =
      (((TauCeti.cyclicShiftEquiv (ZMod 2) (2 * m * n)) ^ m).toLinearMap).comp
        (grayMap B n).toLinearMap :=
  LinearMap.ext fun c ↦ grayMap_constacyclicShift B n c

/-- Iterated form of **Proposition 4.1**: `k` steps of the `(1 + u)`-constacyclic shift correspond
under `grayMap B n` to `k * m` steps of the binary cyclic shift. -/
theorem grayMap_constacyclicShift_pow {F : Type*} [Field F] [CharP F 2] [Algebra (ZMod 2) F]
    {m : ℕ} (B : Module.Basis (Fin m) (ZMod 2) F) (n k : ℕ) (c : Fin n → DualNumber F) :
    grayMap B n (((TauCeti.constacyclicShiftEquiv (DualNumber F) n (onePlusUUnit F)) ^ k) c) =
      ((TauCeti.cyclicShiftEquiv (ZMod 2) (2 * m * n)) ^ (k * m)) (grayMap B n c) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change grayMap B n
      (TauCeti.constacyclicShift (DualNumber F) n (onePlusUUnit F)
        (((TauCeti.constacyclicShiftEquiv (DualNumber F) n (onePlusUUnit F)) ^ k) c)) = _
    rw [grayMap_constacyclicShift, ih, ← mul_apply_eq_comp, ← pow_add]
    congr 2
    ring

end ShiftCommutation

/-! ### 2. Quasi-Cyclic Characterization (`Theorem 4.2` and `Corollary 4.3`) -/

section QuasiCyclicGrayImage

/-- **Theorem 4.2**: a linear code `C` of length `n` over `DualNumber F` (`CharP F 2`) is
`(1 + u)`-constacyclic if and only if its Gray image `grayImage B C` is an index-`m` quasi-cyclic
binary linear code of length `2 * m * n`. -/
theorem isConstacyclicCode_iff_isQuasiCyclicCode_grayImage {F : Type*} [Field F] [CharP F 2]
    [Algebra (ZMod 2) F] {m n : ℕ} (B : Module.Basis (Fin m) (ZMod 2) F)
    (C : TauCeti.LinearCode (DualNumber F) (Fin n)) :
    TauCeti.IsConstacyclicCode (onePlusUUnit F) C ↔
      TauCeti.IsQuasiCyclicCode m (grayImage B C) := by
  rw [TauCeti.isConstacyclicCode_iff, TauCeti.isQuasiCyclicCode_iff]
  constructor
  · intro hC v hv
    rw [mem_grayImage_iff] at hv ⊢
    have hv_eq : v = grayMap B n ((grayMap B n).symm v) :=
      (LinearEquiv.apply_symm_apply (grayMap B n) v).symm
    rw [hv_eq, ← grayMap_constacyclicShift, LinearEquiv.symm_apply_apply]
    exact hC _ hv
  · intro hΦ c hc
    have hmem : grayMap B n c ∈ grayImage B C := by
      rw [mem_grayImage_iff, LinearEquiv.symm_apply_apply]
      exact hc
    have hshift := hΦ _ hmem
    rw [← grayMap_constacyclicShift, mem_grayImage_iff, LinearEquiv.symm_apply_apply] at hshift
    exact hshift

/-- **Corollary 4.3**: the Gray image `grayImage B C` of a `(1 + u)`-constacyclic linear code `C`
of length `n` over `DualNumber F` is a `(ZMod 2)`-linear code of length `2 * m * n` that is
Lee-to-Hamming distance-invariant (`hammingDist` on `grayMap B n` equals `leeDist B`, and
`Set.hammingMinDist` on `grayImage B C` equals `leeMinDist B` on `C`) and index-`m` quasi-cyclic;
conversely, if `grayImage B C` is index-`m` quasi-cyclic, then `C` is `(1 + u)`-constacyclic. -/
theorem grayImage_constacyclicCode_properties {F : Type*} [Field F] [CharP F 2]
    [Algebra (ZMod 2) F] {m n : ℕ} (B : Module.Basis (Fin m) (ZMod 2) F)
    (C : TauCeti.LinearCode (DualNumber F) (Fin n)) :
    (TauCeti.IsConstacyclicCode (onePlusUUnit F) C →
      (∀ c₁ c₂ : Fin n → DualNumber F,
        hammingDist (grayMap B n c₁) (grayMap B n c₂) = leeDist B c₁ c₂) ∧
      Set.hammingMinDist (grayImage B C : Set (Fin (2 * m * n) → ZMod 2)) =
        leeMinDist B (C : Set (Fin n → DualNumber F)) ∧
      TauCeti.IsQuasiCyclicCode m (grayImage B C)) ∧
    (TauCeti.IsQuasiCyclicCode m (grayImage B C) →
      TauCeti.IsConstacyclicCode (onePlusUUnit F) C) :=
  ⟨fun hC ↦ ⟨hammingDist_grayMap B, hammingMinDist_grayImage B C,
      (isConstacyclicCode_iff_isQuasiCyclicCode_grayImage B C).mp hC⟩,
   (isConstacyclicCode_iff_isQuasiCyclicCode_grayImage B C).mpr⟩

/-- Any generator-polynomial code `TauCeti.cyclicCodeOfGenPoly n g` with
`g ∣ X ^ n - C (onePlusU F)` (`n ≠ 0`) is `(1 + u)`-constacyclic. -/
theorem isConstacyclicCode_cyclicCodeOfGenPoly_onePlusU {F : Type*} [Field F] [CharP F 2]
    {n : ℕ} [NeZero n] {g : (DualNumber F)[X]}
    (hg : g ∣ Polynomial.X ^ n - Polynomial.C (onePlusU F)) :
    TauCeti.IsConstacyclicCode (onePlusUUnit F) (TauCeti.cyclicCodeOfGenPoly n g) :=
  TauCeti.isConstacyclicCode_cyclicCodeOfGenPoly (c := onePlusUUnit F) hg

end QuasiCyclicGrayImage

/-! ### 3. Polynomial Shift Correspondence (`Section 2`) -/

section PolynomialShiftCorrespondence

/-- Polynomial image of the `(1 + u)`-constacyclic shift (`n ≠ 0`): `codewordToPoly` sends the
`(1 + u)`-constacyclic shift of `v` to `X * codewordToPoly v` reduced modulo `X ^ n - C (1 + u)`. -/
theorem codewordToPoly_onePlusU_constacyclicShift {F : Type*} [CommRing F] [CharP F 2]
    {n : ℕ} [NeZero n] (v : Fin n → DualNumber F) :
    TauCeti.codewordToPoly
        (TauCeti.constacyclicShift (DualNumber F) n (onePlusUUnit F) v) =
      Polynomial.X * TauCeti.codewordToPoly v -
        Polynomial.C (v ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) *
          (Polynomial.X ^ n - Polynomial.C (onePlusU F)) :=
  TauCeti.codewordToPoly_constacyclicShift (onePlusUUnit F) v

/-- A word `v : Fin n → DualNumber F` (`n ≠ 0`) shifts into a linear code `C` under
`constacyclicShift (DualNumber F) n (onePlusUUnit F)` if and only if
`X * codewordToPoly v - C (v_{n-1}) * (X ^ n - C (1 + u))` lies in the polynomial image
`C.map TauCeti.codewordToPoly`. -/
theorem mem_constacyclicShift_iff_poly_shift_mem {F : Type*} [CommRing F] [CharP F 2]
    {n : ℕ} [NeZero n] (C : TauCeti.LinearCode (DualNumber F) (Fin n))
    (v : Fin n → DualNumber F) :
    TauCeti.constacyclicShift (DualNumber F) n (onePlusUUnit F) v ∈ C ↔
      Polynomial.X * TauCeti.codewordToPoly v -
          Polynomial.C (v ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) *
            (Polynomial.X ^ n - Polynomial.C (onePlusU F)) ∈
        C.map (TauCeti.codewordToPoly (R := DualNumber F) (n := n)) := by
  rw [← codewordToPoly_onePlusU_constacyclicShift, Submodule.mem_map]
  constructor
  · intro hv
    exact ⟨_, hv, rfl⟩
  · rintro ⟨w, hw, heq⟩
    rwa [← TauCeti.codewordToPoly_injective heq]

/-- **Polynomial shift correspondence (`Section 2`)**: a linear code `C` of length `n ≠ 0` over
`DualNumber F` is `(1 + u)`-constacyclic if and only if for every `v ∈ C`, the shifted polynomial
`X * codewordToPoly v` reduced modulo `X ^ n - C (onePlusU F)` belongs to `C.map codewordToPoly`.
-/
theorem mem_constacyclic_iff_poly_shift_mem {F : Type*} [CommRing F] [CharP F 2]
    {n : ℕ} [NeZero n] (C : TauCeti.LinearCode (DualNumber F) (Fin n)) :
    TauCeti.IsConstacyclicCode (onePlusUUnit F) C ↔
      ∀ v ∈ C,
        Polynomial.X * TauCeti.codewordToPoly v -
            Polynomial.C (v ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) *
              (Polynomial.X ^ n - Polynomial.C (onePlusU F)) ∈
          C.map (TauCeti.codewordToPoly (R := DualNumber F) (n := n)) := by
  rw [TauCeti.isConstacyclicCode_iff]
  refine forall₂_congr fun v _ ↦ mem_constacyclicShift_iff_poly_shift_mem C v

/-- **General unit quotient-ideal characterization (`Section 2`)**: for `n ≠ 0` and any unit
`c : Rˣ` in a nontrivial commutative ring `R`, a linear code `C` is `c`-constacyclic if and
only if the image of `C` in the quotient ring `R[X] ⧸ Ideal.span {X ^ n - C (c : R)}` is
closed under multiplication by arbitrary polynomials (hence forms an ideal). -/
theorem isConstacyclicCode_unit_iff_quotient_ideal {R : Type*} [CommRing R] [Nontrivial R]
    {n : ℕ} [NeZero n] (c : Rˣ) (C : TauCeti.LinearCode R (Fin n)) :
    TauCeti.IsConstacyclicCode c C ↔
      ∀ f ∈ C.map (TauCeti.codewordToPoly (R := R) (n := n)),
        ∀ p : R[X],
          Ideal.Quotient.mk
              (Ideal.span ({Polynomial.X ^ n - Polynomial.C (c : R)} : Set R[X])) (p * f) ∈
            (C.map (TauCeti.codewordToPoly (R := R) (n := n))).map
              ((Submodule.mkQ
                (Ideal.span ({Polynomial.X ^ n - Polynomial.C (c : R)} :
                  Set R[X]))).restrictScalars R) := by
  set I : Ideal R[X] := Ideal.span ({Polynomial.X ^ n - Polynomial.C (c : R)} : Set R[X])
  set P : Submodule R R[X] := C.map (TauCeti.codewordToPoly (R := R) (n := n))
  set Q : Submodule R (R[X] ⧸ I) := P.map ((Submodule.mkQ I).restrictScalars R)
  have hgen_mem : Polynomial.X ^ n - Polynomial.C (c : R) ∈ I :=
    Ideal.subset_span (Set.mem_singleton _)
  have hshift_mk : ∀ v : Fin n → R,
      Ideal.Quotient.mk I (TauCeti.codewordToPoly (TauCeti.constacyclicShift R n c v)) =
        Ideal.Quotient.mk I (Polynomial.X * TauCeti.codewordToPoly v) := by
    intro v
    rw [TauCeti.codewordToPoly_constacyclicShift c v, Ideal.Quotient.eq]
    have hdiff :
        Polynomial.X * TauCeti.codewordToPoly v -
            Polynomial.C (v ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) *
              (Polynomial.X ^ n - Polynomial.C (c : R)) -
          Polynomial.X * TauCeti.codewordToPoly v =
        -(Polynomial.C (v ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) *
            (Polynomial.X ^ n - Polynomial.C (c : R))) := by ring
    rw [hdiff]
    exact I.neg_mem (I.mul_mem_left _ hgen_mem)
  constructor
  · intro hC f hf p
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hf
    have hX_mem : ∀ w ∈ C, Ideal.Quotient.mk I (Polynomial.X * TauCeti.codewordToPoly w) ∈ Q := by
      intro w hw
      rw [← hshift_mk w]
      exact Submodule.mem_map.mpr ⟨_, Submodule.mem_map.mpr ⟨_, hC w hw, rfl⟩, rfl⟩
    refine Polynomial.induction_on' p (fun p₁ p₂ hp₁ hp₂ ↦ ?_) (fun m a ↦ ?_)
    · rw [add_mul, map_add]
      exact Q.add_mem hp₁ hp₂
    · have hpow : ∀ k : ℕ,
          Ideal.Quotient.mk I (Polynomial.X ^ k * TauCeti.codewordToPoly v) ∈ Q := by
        intro k
        induction k with
        | zero =>
          rw [pow_zero, one_mul]
          exact Submodule.mem_map.mpr ⟨_, Submodule.mem_map.mpr ⟨v, hv, rfl⟩, rfl⟩
        | succ k ih =>
          obtain ⟨g, hg, hgk⟩ := Submodule.mem_map.mp ih
          obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hg
          have hsub_mem :
              Polynomial.X ^ k * TauCeti.codewordToPoly v - TauCeti.codewordToPoly w ∈ I :=
            Ideal.Quotient.eq.mp hgk.symm
          have hmul_sub :
              Polynomial.X ^ (k + 1) * TauCeti.codewordToPoly v -
                Polynomial.X * TauCeti.codewordToPoly w ∈ I := by
            have heq :
                Polynomial.X ^ (k + 1) * TauCeti.codewordToPoly v -
                  Polynomial.X * TauCeti.codewordToPoly w =
                Polynomial.X * (Polynomial.X ^ k * TauCeti.codewordToPoly v -
                  TauCeti.codewordToPoly w) := by ring
            rw [heq]
            exact I.mul_mem_left Polynomial.X hsub_mem
          have hmk_eq :
              Ideal.Quotient.mk I (Polynomial.X ^ (k + 1) * TauCeti.codewordToPoly v) =
                Ideal.Quotient.mk I (Polynomial.X * TauCeti.codewordToPoly w) :=
            Ideal.Quotient.eq.mpr hmul_sub
          rw [hmk_eq]
          exact hX_mem w hw
      have hmon :
          Polynomial.monomial m a * TauCeti.codewordToPoly v =
            a • (Polynomial.X ^ m * TauCeti.codewordToPoly v) := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc, Polynomial.smul_eq_C_mul]
      rw [hmon]
      change ((Submodule.mkQ I).restrictScalars R)
        (a • (Polynomial.X ^ m * TauCeti.codewordToPoly v)) ∈ Q
      rw [map_smul]
      exact Q.smul_mem a (hpow m)
  · intro hQ v hv
    have hf : TauCeti.codewordToPoly v ∈ P := Submodule.mem_map.mpr ⟨v, hv, rfl⟩
    have hXv := hQ _ hf Polynomial.X
    rw [← hshift_mk v] at hXv
    obtain ⟨g, hg, hgv⟩ := Submodule.mem_map.mp hXv
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hg
    have hdiff_mem :
        TauCeti.codewordToPoly (TauCeti.constacyclicShift R n c v - w) ∈ I := by
      rw [map_sub]
      exact Ideal.Quotient.eq.mp hgv.symm
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hdiff_mem
    have hq0 : q = 0 := by
      by_contra hq_ne
      set g₀ : R[X] := Polynomial.X ^ n - Polynomial.C (c : R)
      have hmon : g₀.Monic := Polynomial.monic_X_pow_sub_C (c : R) (NeZero.ne n)
      have hdeg_g₀ : g₀.degree = (n : WithBot ℕ) :=
        Polynomial.degree_X_pow_sub_C (NeZero.pos n) (c : R)
      have hq_nonneg : (0 : WithBot ℕ) ≤ q.degree := by
        rw [Polynomial.degree_eq_natDegree hq_ne]
        exact WithBot.coe_le_coe.mpr (Nat.zero_le _)
      have hle :
          (n : WithBot ℕ) ≤
            (TauCeti.codewordToPoly (TauCeti.constacyclicShift R n c v - w)).degree := by
        rw [hq, mul_comm, hmon.degree_mul, hdeg_g₀]
        simpa only [zero_add] using add_le_add_left hq_nonneg (n : WithBot ℕ)
      exact not_lt_of_ge hle
        (TauCeti.degree_codewordToPoly_lt (TauCeti.constacyclicShift R n c v - w))
    have hsub0 : TauCeti.constacyclicShift R n c v - w = 0 := by
      apply TauCeti.codewordToPoly_injective
      rw [hq, hq0, mul_zero, map_zero]
    rwa [sub_eq_zero.mp hsub0]

/-- **Quotient-ideal characterization (`Section 2`)**: for `n ≠ 0`, a linear code `C` over
`DualNumber F` (`[Field F]`) is `(1 + u)`-constacyclic if and only if the image of `C` in the
quotient ring `(DualNumber F)[X] ⧸ Ideal.span {X ^ n - C (onePlusU F)}` is closed under
multiplication by arbitrary polynomials (hence forms an ideal). -/
theorem isConstacyclicCode_iff_quotient_ideal {F : Type*} [Field F] [CharP F 2]
    {n : ℕ} [NeZero n] (C : TauCeti.LinearCode (DualNumber F) (Fin n)) :
    TauCeti.IsConstacyclicCode (onePlusUUnit F) C ↔
      ∀ f ∈ C.map (TauCeti.codewordToPoly (R := DualNumber F) (n := n)),
        ∀ p : (DualNumber F)[X],
          Ideal.Quotient.mk
              (Ideal.span ({Polynomial.X ^ n - Polynomial.C (onePlusU F)} :
                Set (DualNumber F)[X])) (p * f) ∈
            (C.map (TauCeti.codewordToPoly (R := DualNumber F) (n := n))).map
              ((Submodule.mkQ
                (Ideal.span ({Polynomial.X ^ n - Polynomial.C (onePlusU F)} :
                  Set (DualNumber F)[X]))).restrictScalars (DualNumber F)) := by
  have : Nontrivial (DualNumber F) :=
    ⟨⟨0, 1, fun h01 ↦ zero_ne_one (congrArg TrivSqZeroExt.fst h01)⟩⟩
  exact isConstacyclicCode_unit_iff_quotient_ideal (onePlusUUnit F) C

/-- **Quotient-ideal characterization for cyclic codes (`Section 2`)**: for `n ≠ 0`, a linear
code `C` over `DualNumber F` (`[Field F]`) is cyclic if and only if the image of `C` in the
quotient ring `(DualNumber F)[X] ⧸ Ideal.span {X ^ n - 1}` is closed under multiplication by
arbitrary polynomials (hence forms an ideal). -/
theorem isCyclicCode_iff_quotient_ideal {F : Type*} [Field F]
    {n : ℕ} [NeZero n] (C : TauCeti.LinearCode (DualNumber F) (Fin n)) :
    TauCeti.IsCyclicCode C ↔
      ∀ f ∈ C.map (TauCeti.codewordToPoly (R := DualNumber F) (n := n)),
        ∀ p : (DualNumber F)[X],
          Ideal.Quotient.mk
              (Ideal.span ({Polynomial.X ^ n - 1} : Set (DualNumber F)[X])) (p * f) ∈
            (C.map (TauCeti.codewordToPoly (R := DualNumber F) (n := n))).map
              ((Submodule.mkQ
                (Ideal.span ({Polynomial.X ^ n - 1} :
                  Set (DualNumber F)[X]))).restrictScalars (DualNumber F)) := by
  have : Nontrivial (DualNumber F) :=
    ⟨⟨0, 1, fun h01 ↦ zero_ne_one (congrArg TrivSqZeroExt.fst h01)⟩⟩
  rw [← TauCeti.isConstacyclicCode_one_iff_isCyclicCode]
  have h := isConstacyclicCode_unit_iff_quotient_ideal (1 : (DualNumber F)ˣ) C
  have heq :
      (Polynomial.X ^ n - Polynomial.C ((1 : (DualNumber F)ˣ) : DualNumber F) :
        (DualNumber F)[X]) = Polynomial.X ^ n - 1 := by
    simp
  rw [heq] at h
  exact h

end PolynomialShiftCorrespondence

end Papers.arxiv_1712_02081
