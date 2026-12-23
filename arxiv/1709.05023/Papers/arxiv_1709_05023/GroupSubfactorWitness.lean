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

public import Papers.arxiv_1709_05023.TwoBoxModel

/-!
# Theorems 3.1 and 3.2 are not vacuous

This module instantiates Theorems 3.1 and 3.2 of Liu, Morrison and Penneys, *Lifting shadings on
symmetrically self-dual subfactor planar algebras* (`arXiv:1709.05023v1`), for the group
`A = ℤ/2 × ℤ/2`, and checks that both sides of the equivalence in Thm. 3.2 occur.

The group `ℤ/2 × ℤ/2` carries the symmetric non-degenerate bicharacter `zmod2ProdDiag` of
Example 2.4 and the non-degenerate bicharacter `zmod2ProdAsym`, which is not symmetric.

## Main results

* `theorem_3_1_and_3_2_nonvacuous`: on 2-boxes, the two bicharacters give distinct
  `∗`-isomorphisms, the first with `Φ² = id` and the second with `Φ² ≠ id`.
* `exchangeRelationGroupSubfactor_nonvacuous`: the same for the planar algebra
  `twoBoxGroupSubfactor A` of `TwoBoxModel.lean`, which satisfies all the hypotheses of
  `ExchangeRelationGroupSubfactor`. Moreover Theorem A applies to the first isomorphism and
  produces an unshaded planar algebra supported in even degrees.
-/

namespace Papers.arxiv_1709_05023

public section

/-- A non-degenerate bicharacter on `ℤ/2 × ℤ/2` which is not symmetric:
`χ((a₁, a₂), (b₁, b₂)) = (-1)^(a₁ b₁ + a₁ b₂ + a₂ b₂)`. -/
def zmod2ProdAsym : Bicharacter (Multiplicative (ZMod 2 × ZMod 2)) :=
  .ofZMod2Form (fun a b => a.fst * b.fst + a.fst * b.snd + a.snd * b.snd)
    (fun a b c => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun a b c => by simp only [Prod.fst_add, Prod.snd_add]; ring)

/-- `zmod2ProdAsym` is non-degenerate. -/
theorem zmod2ProdAsym_isNonDegenerate : zmod2ProdAsym.IsNonDegenerate :=
  Bicharacter.ofZMod2Form_isNonDegenerate_iff.mpr ⟨by decide, by decide⟩

/-- `zmod2ProdAsym` is not symmetric: it takes the values `-1` at `((1, 0), (0, 1))` and `1` at
`((0, 1), (1, 0))`. -/
theorem zmod2ProdAsym_not_isSymmetric : ¬ zmod2ProdAsym.IsSymmetric := by
  intro hsym
  have h := hsym (.ofAdd (1, 0)) (.ofAdd (0, 1))
  have h₁ : zmod2ProdAsym (.ofAdd (1, 0)) (.ofAdd (0, 1)) = -1 :=
    (congrArg zmod2SignC (by decide : (1 : ZMod 2) * 0 + 1 * 1 + 0 * 1 = 1)).trans zmod2SignC_one
  have h₂ : zmod2ProdAsym (.ofAdd (0, 1)) (.ofAdd (1, 0)) = 1 :=
    (congrArg zmod2SignC (by decide : (0 : ZMod 2) * 1 + 0 * 0 + 1 * 0 = 0)).trans zmod2SignC_zero
  rw [h₁, h₂] at h
  norm_num at h

private lemma zmod2ProdDiag_ne_zmod2ProdAsym : zmod2ProdDiag ≠ zmod2ProdAsym :=
  fun h => zmod2ProdAsym_not_isSymmetric (h ▸ zmod2ProdDiag_isSymmetric)

/-- **Theorems 3.1 and 3.2 on 2-boxes are not vacuous.** For `A = ℤ/2 × ℤ/2` there are two
distinct 2-box `∗`-isomorphisms, one with `Φ² = id` (from the symmetric bicharacter
`zmod2ProdDiag`) and one with `Φ² ≠ id` (from `zmod2ProdAsym`). -/
theorem theorem_3_1_and_3_2_nonvacuous :
    ∃ (Φ₁ Φ₂ : GroupSubfactorTwoBoxIso (Multiplicative (ZMod 2 × ZMod 2))),
      Φ₁ ≠ Φ₂ ∧
      (∀ u, Φ₁.phiPlus (Φ₁.phiMinus u) = u) ∧
      ¬ (∀ u, Φ₂.phiPlus (Φ₂.phiMinus u) = u) := by
  refine ⟨twoBoxIsoOfBicharacter zmod2ProdDiag zmod2ProdDiag_isNonDegenerate,
    twoBoxIsoOfBicharacter zmod2ProdAsym zmod2ProdAsym_isNonDegenerate, ?_, ?_, ?_⟩
  · intro heq
    rw [← twoBoxBicharacterEquiv_apply, ← twoBoxBicharacterEquiv_apply] at heq
    exact zmod2ProdDiag_ne_zmod2ProdAsym
      (congrArg Subtype.val (twoBoxBicharacterEquiv.injective heq))
  · exact ((theorem_3_2_twoBox zmod2ProdDiag zmod2ProdDiag_isNonDegenerate).mp
      zmod2ProdDiag_isSymmetric).left
  · intro hinv
    apply zmod2ProdAsym_not_isSymmetric
    exact (theorem_3_2_twoBox zmod2ProdAsym zmod2ProdAsym_isNonDegenerate).mpr
      ⟨hinv, (twoBoxIsoOfBicharacter zmod2ProdAsym
        zmod2ProdAsym_isNonDegenerate).phiPlus_phiMinus_iff_phiMinus_phiPlus.mp hinv⟩

/-- **Theorems 3.1 and 3.2 are not vacuous.** For `A = ℤ/2 × ℤ/2`, the planar algebra
`twoBoxGroupSubfactor A` satisfies the hypotheses of `ExchangeRelationGroupSubfactor`, and has
two distinct `∗`-isomorphisms to its dual: `Ψ₁`, from the symmetric bicharacter `zmod2ProdDiag`,
with `Ψ₁² = id`, and `Ψ₂`, from `zmod2ProdAsym`, with `Ψ₂² ≠ id`. Theorem A applied to `Ψ₁` gives
an unshaded planar algebra `Q`, supported in even degrees, whose re-shading is isomorphic to the
original planar algebra. -/
theorem exchangeRelationGroupSubfactor_nonvacuous :
    let A := Multiplicative (ZMod 2 × ZMod 2)
    let G := twoBoxGroupSubfactor A
    ∃ (Ψ₁ Ψ₂ : StarSelfDuality G.toStarPlanarAlgebra)
      (Q : UnshadedPlanarAlgebra ℂ (twoBoxTangleSystem A))
      (_ : ShadedPlanarAlgebra.Iso Q.reShade G.toShadedPlanarAlgebra),
      Ψ₁ ≠ Ψ₂ ∧
      Ψ₁.square = ShadedPlanarStarAlgebra.Iso.refl G.toStarPlanarAlgebra ∧
      Ψ₂.square ≠ ShadedPlanarStarAlgebra.Iso.refl G.toStarPlanarAlgebra ∧
      Q.IsEvenSupported := by
  intro A G
  let Ψ₁ := G.theorem_3_1 ⟨zmod2ProdDiag, zmod2ProdDiag_isNonDegenerate⟩
  let Ψ₂ := G.theorem_3_1 ⟨zmod2ProdAsym, zmod2ProdAsym_isNonDegenerate⟩
  obtain ⟨Q, iso, heven, _⟩ :=
    G.liftOfSymmetricBicharacter zmod2ProdDiag zmod2ProdDiag_isNonDegenerate
      zmod2ProdDiag_isSymmetric
  refine ⟨Ψ₁, Ψ₂, Q, iso, ?_, ?_, ?_, heven⟩
  · intro heq
    exact zmod2ProdDiag_ne_zmod2ProdAsym (congrArg Subtype.val (G.theorem_3_1.injective heq))
  · exact (StarSelfDuality.square_eq_refl_iff Ψ₁).mpr
      ((G.theorem_3_2 zmod2ProdDiag zmod2ProdDiag_isNonDegenerate).mp zmod2ProdDiag_isSymmetric)
  · intro hsq
    exact zmod2ProdAsym_not_isSymmetric
      ((G.theorem_3_2 zmod2ProdAsym zmod2ProdAsym_isNonDegenerate).mpr
        ((StarSelfDuality.square_eq_refl_iff Ψ₂).mp hsq))

end

end Papers.arxiv_1709_05023
