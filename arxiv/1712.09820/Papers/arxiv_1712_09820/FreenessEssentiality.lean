module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sagarmoy Bag, Sudip Kumar Acharyya, Pritam
   Rooj, Goutam Bhunia, "Some new results on functions in $C(X)$ having their support on ideals
   of closed sets", arXiv:1712.09820v1, https://arxiv.org/abs/1712.09820. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1712_09820.Defs
public import Papers.arxiv_1712_09820.ProductLocalP

/-!
# Freeness and Essentiality of Support Ideals $C_{\mathcal{P}}(X)$ and
  Vanishing Subrings $C^{\mathcal{P}}_\infty(X)$

This module formalizes Section 4a of Sagarmoy Bag, Sudip Kumar Acharyya, Pritam Rooj, and Goutam
Bhunia, *Some new results on functions in $C(X)$ having their support on ideals of closed sets*
(`arXiv:1712.09820v1`), characterizing when $C_{\mathcal{P}}(X)$ and $C^{\mathcal{P}}_\infty(X)$
are free ideals (via local-$\mathcal{P}$ spaces) or essential ideals (via nowhere-dense common
zero sets and almost locally-$\mathcal{P}$ spaces), together with their compact and pseudocompact
specializations and separating witnesses on $\mathbb{R}$ and the one-point Lindelöfication of
uncountable discrete $\mathbb{R}$. All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1712_09820.isLocallyIn_tfae_isFreeIdeal`: equivalence of $X$ being
  locally-$\mathcal{P}$, $C_{\mathcal{P}}(X)$ being a free ideal of $C(X, \mathbb{R})$, and
  $C^{\mathcal{P}}_\infty(X)$ being a free ideal of $C^*(X) + C^{\mathcal{P}}_\infty(X)$.
- `Papers.arxiv_1712_09820.vanishingCompactIdeal`,
  `Papers.arxiv_1712_09820.locallyCompactSpace_tfae_isFreeIdeal`: specialization to the ideal
  of compact sets, characterizing local compactness via freeness of $C_K(X)$ in
  $C(X, \mathbb{R})$ and $C_\infty(X)$ in $C^*(X)$.
- `Papers.arxiv_1712_09820.isLocallyPseudocompact_tfae_isFreeIdeal`: specialization to the
  ideal of closed bounded sets, characterizing local pseudocompactness via freeness of
  $C_\psi(X)$ in $C(X, \mathbb{R})$ and $C^\psi_\infty(X)$ in $C^*(X)$.
- `Papers.arxiv_1712_09820.isEssential_iff_isNowhereDense_iInter_zeroSet`,
  `Papers.arxiv_1712_09820.isEssential_of_isFreeIdeal`: topological criterion characterizing
  essential ideals $I$ of an intermediate ring $A \in \Sigma(X)$ by nowhere-denseness of
  $\bigcap_{f \in I} Z(f)$, and the deduction that every nonzero free ideal is essential.
- `Papers.arxiv_1712_09820.isAlmostLocallyIn_tfae_isEssential`: equivalence of $X$ being
  almost locally-$\mathcal{P}$, $C_{\mathcal{P}}(X)$ being an essential ideal of
  $C(X, \mathbb{R})$, and $C^{\mathcal{P}}_\infty(X)$ being an essential ideal of
  $C^*(X) + C^{\mathcal{P}}_\infty(X)$.
- `Papers.arxiv_1712_09820.isAlmostLocallyPseudocompact_tfae_isEssential`: specialization to
  almost locally pseudocompact spaces and essentiality of $C_\psi(X)$ and $C^\psi_\infty(X)$.
- `Papers.arxiv_1712_09820.isFreeIdeal_supportIdeal_compact_real`,
  `Papers.arxiv_1712_09820.isEssential_supportIdeal_compact_real`,
  `Papers.arxiv_1712_09820.isFreeIdeal_supportPseudocompactIdeal_real`,
  `Papers.arxiv_1712_09820.isEssential_supportPseudocompactIdeal_real`,
  `Papers.arxiv_1712_09820.isEssential_supportIdeal_compact_onePointLindelof_real`,
  `Papers.arxiv_1712_09820.not_isFreeIdeal_supportIdeal_compact_onePointLindelof_real`:
  intended-domain witnesses on $\mathbb{R}$ and on the one-point Lindelöfication of discrete
  $\mathbb{R}$.

## Source correspondence

- `main.tex` (`arXiv:1712.09820v1`), Section 4 (lines 194–258):
  - Theorem 4.1: `isLocallyIn_tfae_isFreeIdeal`.
  - Remark 4.2: `vanishingCompactIdeal`, `locallyCompactSpace_tfae_isFreeIdeal`.
  - Remark 4.3: `isLocallyPseudocompact_tfae_isFreeIdeal`.
  - Theorem 4.4 and immediate corollary:
    `isEssential_iff_isNowhereDense_iInter_zeroSet`, `isEssential_of_isFreeIdeal`.
  - Theorem 4.5: `isAlmostLocallyIn_tfae_isEssential`.
  - Unlabelled Theorem 4.6: `isAlmostLocallyPseudocompact_tfae_isEssential`.
-/

public section

namespace Papers.arxiv_1712_09820

open Filter Set Topology
open scoped BoundedContinuousFunction

section Freeness

variable {X : Type*} [TopologicalSpace X]

/-- Equivalence of $X$ being locally-$\mathcal{P}$, $C_{\mathcal{P}}(X)$ being a free ideal of
$C(X, \mathbb{R})$, and $C^{\mathcal{P}}_\infty(X)$ being a free ideal of
$C^*(X) + C^{\mathcal{P}}_\infty(X)$ on a completely regular space $X$. -/
theorem isLocallyIn_tfae_isFreeIdeal [CompletelyRegularSpace X]
    (P : TopologicalSpace.ClosedSetIdeal X) :
    List.TFAE [
      TopologicalSpace.IsLocallyIn P,
      IsFreeIdeal ((ContinuousMap.supportIdeal P).comap (⊤ : Subring C(X, ℝ)).subtype),
      IsFreeIdeal (vanishingIdealInBoundedAdd P)
    ] := by
  tfae_have 1 → 2 := fun hloc ↦ by
    rw [isFreeIdeal_iff_forall_exists_ne_zero]
    intro x
    obtain ⟨U, hUo, hxU, hUcl⟩ := hloc x
    obtain ⟨f, _, hfx, _, hf_out⟩ := ContinuousMap.exists_mem_eq_one_cozeroSet_subset hUo hxU
    have hsub : f.zeroSetᶜ ⊆ U := fun y hy ↦ by
      by_contra hyU
      exact hy (hf_out y hyU)
    have hfP : f ∈ ContinuousMap.supportIdeal P :=
      P.subset_mem hUcl isClosed_closure (closure_mono hsub)
    refine ⟨⟨f, trivial⟩, hfP, ?_⟩
    change f x ≠ 0
    simp [hfx]
  tfae_have 2 → 3 := fun hfree ↦ by
    rw [isFreeIdeal_iff_forall_exists_ne_zero] at hfree ⊢
    intro x
    obtain ⟨f, hfP, hfx⟩ := hfree x
    have hf_van : (f : C(X, ℝ)) ∈ ContinuousMap.vanishingSubring P :=
      ContinuousMap.mem_vanishingSubring_of_mem_supportIdeal hfP
    exact ⟨⟨(f : C(X, ℝ)), mem_boundedAddVanishingSubring_of_mem_vanishingSubring hf_van⟩,
      hf_van, hfx⟩
  tfae_have 3 → 1 := fun hfree ↦ by
    rw [isFreeIdeal_iff_forall_exists_ne_zero] at hfree
    intro x
    obtain ⟨g, hg_van, hgx⟩ := hfree x
    let f : C(X, ℝ) := (g : C(X, ℝ))
    let r : ℝ := |f x| / 2
    have hr_pos : 0 < r := half_pos (abs_pos.mpr hgx)
    refine ⟨{y : X | r < |f y|}, isOpen_lt continuous_const f.continuous.abs, ?_, ?_⟩
    · change r < |f x|
      dsimp only [r]
      linarith [abs_pos.mpr hgx]
    · have hcl : closure {y : X | r < |f y|} ⊆ {y : X | r ≤ |f y|} :=
        (isClosed_le continuous_const f.continuous.abs).closure_subset_iff.mpr
          fun _ hy ↦ le_of_lt hy
      exact P.subset_mem (hg_van r hr_pos) isClosed_closure hcl
  tfae_finish

variable (X) in
/-- The subring $C_\infty(X) = C^{\mathcal{K}}_\infty(X)$ of continuous functions vanishing at
infinity, viewed as an ideal of $C^*(X)$. -/
@[expose] def vanishingCompactIdeal : Ideal (ContinuousMap.boundedSubring X) where
  carrier := {g : ContinuousMap.boundedSubring X |
    (g : C(X, ℝ)) ∈ ContinuousMap.vanishingSubring (TopologicalSpace.ClosedSetIdeal.compact X)}
  zero_mem' := (ContinuousMap.vanishingSubring _).zero_mem
  add_mem' {_ _} hg₁ hg₂ := (ContinuousMap.vanishingSubring _).add_mem hg₁ hg₂
  smul_mem' c {_} hg := mul_mem_vanishingSubring_of_mem_boundedSubring c.2 hg

/-- Definitional unfolding of `vanishingCompactIdeal`. -/
lemma vanishingCompactIdeal_def :
    (vanishingCompactIdeal X : Set (ContinuousMap.boundedSubring X)) =
      {g : ContinuousMap.boundedSubring X |
        (g : C(X, ℝ)) ∈
          ContinuousMap.vanishingSubring (TopologicalSpace.ClosedSetIdeal.compact X)} :=
  rfl

/-- Membership characterization for `vanishingCompactIdeal`. -/
@[simp]
theorem mem_vanishingCompactIdeal_iff {g : ContinuousMap.boundedSubring X} :
    g ∈ vanishingCompactIdeal X ↔
      (g : C(X, ℝ)) ∈
        ContinuousMap.vanishingSubring (TopologicalSpace.ClosedSetIdeal.compact X) :=
  Iff.rfl

/-- Since $C_\infty(X) \subseteq C^*(X)$, the sum $C^*(X) + C^{\mathcal{K}}_\infty(X)$ equals
$C^*(X)$. -/
theorem boundedAddVanishingSubring_compact_eq_boundedSubring :
    boundedAddVanishingSubring (TopologicalSpace.ClosedSetIdeal.compact X) =
      ContinuousMap.boundedSubring X := by
  refine le_antisymm ?_
    (instIsIntermediateRingBoundedAddVanishingSubring _).boundedSubring_le
  rintro _ ⟨b, hb, f, hf, rfl⟩
  have hf_bdd : f ∈ ContinuousMap.boundedSubring X :=
    vanishingSubring_bounded_le_boundedSubring
      (ContinuousMap.vanishingSubring_mono TopologicalSpace.ClosedSetIdeal.compact_le_bounded hf)
  exact (ContinuousMap.boundedSubring X).add_mem hb hf_bdd

/-- Since $C^{\mathcal{B}}_\infty(X) \subseteq C^*(X)$, the sum
$C^*(X) + C^{\mathcal{B}}_\infty(X)$ equals $C^*(X)$. -/
theorem boundedAddVanishingSubring_bounded_eq_boundedSubring :
    boundedAddVanishingSubring (TopologicalSpace.ClosedSetIdeal.bounded X) =
      ContinuousMap.boundedSubring X := by
  refine le_antisymm ?_
    (instIsIntermediateRingBoundedAddVanishingSubring _).boundedSubring_le
  rintro _ ⟨b, hb, f, hf, rfl⟩
  exact (ContinuousMap.boundedSubring X).add_mem hb
    (vanishingSubring_bounded_le_boundedSubring hf)

/-- Specialization to the ideal of compact sets: on a completely regular space $X$, local
compactness is equivalent to $C_K(X)$ being a free ideal of $C(X, \mathbb{R})$ and to
$C_\infty(X)$ being a free ideal of $C^*(X)$. -/
theorem locallyCompactSpace_tfae_isFreeIdeal [CompletelyRegularSpace X] :
    List.TFAE [
      LocallyCompactSpace X,
      IsFreeIdeal
        ((ContinuousMap.supportIdeal (TopologicalSpace.ClosedSetIdeal.compact X)).comap
          (⊤ : Subring C(X, ℝ)).subtype),
      IsFreeIdeal (vanishingCompactIdeal X)
    ] := by
  have h123 := isLocallyIn_tfae_isFreeIdeal (TopologicalSpace.ClosedSetIdeal.compact X)
  have h12 := h123.out 1 2
  have h23 := h123.out 2 3
  have hiff1 : LocallyCompactSpace X ↔
      TopologicalSpace.IsLocallyIn (TopologicalSpace.ClosedSetIdeal.compact X) :=
    TopologicalSpace.isLocallyIn_compact_iff_locallyCompactSpace.symm
  have hiff3 :
      IsFreeIdeal (vanishingIdealInBoundedAdd (TopologicalSpace.ClosedSetIdeal.compact X)) ↔
        IsFreeIdeal (vanishingCompactIdeal X) := by
    simp only [isFreeIdeal_iff_forall_exists_ne_zero, mem_vanishingIdealInBoundedAdd_iff,
      mem_vanishingCompactIdeal_iff]
    refine forall_congr' fun x ↦ ⟨fun ⟨g, hg_van, hgx⟩ ↦ ?_, fun ⟨g, hg_van, hgx⟩ ↦ ?_⟩
    · have hg_bdd : (g : C(X, ℝ)) ∈ ContinuousMap.boundedSubring X := by
        rw [← boundedAddVanishingSubring_compact_eq_boundedSubring]
        exact g.2
      exact ⟨⟨(g : C(X, ℝ)), hg_bdd⟩, hg_van, hgx⟩
    · exact ⟨⟨(g : C(X, ℝ)),
        mem_boundedAddVanishingSubring_of_mem_vanishingSubring hg_van⟩, hg_van, hgx⟩
  tfae_have 1 ↔ 2 := hiff1.trans h12
  tfae_have 2 ↔ 3 := h23.trans hiff3
  tfae_finish

/-- Specialization to the ideal of closed bounded sets: on a completely regular space $X$, local
pseudocompactness is equivalent to $C_\psi(X)$ being a free ideal of $C(X, \mathbb{R})$ and to
$C^\psi_\infty(X)$ being a free ideal of $C^*(X)$. -/
theorem isLocallyPseudocompact_tfae_isFreeIdeal [CompletelyRegularSpace X] :
    List.TFAE [
      TopologicalSpace.IsLocallyPseudocompact X,
      IsFreeIdeal ((supportPseudocompactIdeal X).comap (⊤ : Subring C(X, ℝ)).subtype),
      IsFreeIdeal (vanishingPseudocompactIdeal X)
    ] := by
  have h123 := isLocallyIn_tfae_isFreeIdeal (TopologicalSpace.ClosedSetIdeal.bounded X)
  have h12 := h123.out 1 2
  have h23 := h123.out 2 3
  have hiff1 : TopologicalSpace.IsLocallyPseudocompact X ↔
      TopologicalSpace.IsLocallyIn (TopologicalSpace.ClosedSetIdeal.bounded X) :=
    TopologicalSpace.isLocallyPseudocompact_iff_isLocallyIn_bounded
  have hiff3 :
      IsFreeIdeal (vanishingIdealInBoundedAdd (TopologicalSpace.ClosedSetIdeal.bounded X)) ↔
        IsFreeIdeal (vanishingPseudocompactIdeal X) := by
    simp only [isFreeIdeal_iff_forall_exists_ne_zero, mem_vanishingIdealInBoundedAdd_iff,
      mem_vanishingPseudocompactIdeal_iff,
      vanishingPseudocompactSubring_eq_vanishingSubring_bounded]
    refine forall_congr' fun x ↦ ⟨fun ⟨g, hg_van, hgx⟩ ↦ ?_, fun ⟨g, hg_van, hgx⟩ ↦ ?_⟩
    · exact ⟨⟨(g : C(X, ℝ)), vanishingSubring_bounded_le_boundedSubring hg_van⟩, hg_van, hgx⟩
    · exact ⟨⟨(g : C(X, ℝ)),
        mem_boundedAddVanishingSubring_of_mem_vanishingSubring hg_van⟩, hg_van, hgx⟩
  rw [supportPseudocompactIdeal_eq_supportIdeal_bounded]
  tfae_have 1 ↔ 2 := hiff1.trans h12
  tfae_have 2 ↔ 3 := h23.trans hiff3
  tfae_finish

end Freeness

section Essentiality

variable {X : Type*} [TopologicalSpace X]

/-- Topological characterization of essential ideals: a nonzero ideal $I$ in an intermediate ring
$A \in \Sigma(X)$ is an essential $A$-submodule of $A$ if and only if $\bigcap_{f \in I} Z(f)$ is
nowhere dense in $X$. -/
theorem isEssential_iff_isNowhereDense_iInter_zeroSet [CompletelyRegularSpace X]
    (A : Subring C(X, ℝ)) [ContinuousMap.IsIntermediateRing A]
    {I : Ideal A} (hI : I ≠ ⊥) :
    TauCeti.IsEssential (I.restrictScalars A) ↔
      IsNowhereDense (⋂ f ∈ I, (f : C(X, ℝ)).zeroSet) := by
  let Z : Set X := ⋂ f ∈ I, (f : C(X, ℝ)).zeroSet
  have hZc : IsClosed Z := isClosed_biInter fun f _ ↦ (f : C(X, ℝ)).isClosed_zeroSet
  have hnd_iff : IsNowhereDense Z ↔ interior Z = ∅ := by
    rw [IsNowhereDense, hZc.closure_eq]
  rw [hnd_iff]
  refine ⟨fun hess ↦ ?_, fun hint ↦ ?_⟩
  · rw [Set.eq_empty_iff_forall_notMem]
    intro x₀ hx₀
    obtain ⟨g, hg_bdd, hgx₀, _, hg_out⟩ :=
      ContinuousMap.exists_mem_eq_one_cozeroSet_subset isOpen_interior hx₀
    let gA : A := ⟨g, ContinuousMap.IsIntermediateRing.boundedSubring_le hg_bdd⟩
    have hgA_ne : gA ≠ 0 := fun h0 ↦ by
      have hval := congrArg (fun u : A ↦ (u : C(X, ℝ)) x₀) h0
      simp [gA, hgx₀] at hval
    obtain ⟨r, hrI, hrg_ne⟩ := TauCeti.isEssential_iff_forall_exists_smul.mp hess gA hgA_ne
    have hrg_ne' : ((r * gA : A) : C(X, ℝ)) ≠ 0 := by
      intro h0
      apply hrg_ne
      exact Subtype.ext h0
    obtain ⟨y, hy⟩ := DFunLike.ne_iff.mp hrg_ne'
    have hgy_ne : g y ≠ 0 := by
      intro hgy0
      apply hy
      simp [gA, hgy0]
    have hy_int : y ∈ interior Z := by
      by_contra hy_nint
      exact hgy_ne (hg_out y hy_nint)
    have hyZ : y ∈ Z := interior_subset hy_int
    have hy_zero : ((r * gA : A) : C(X, ℝ)) y = 0 :=
      Set.mem_iInter₂.mp hyZ (r * gA) hrI
    exact hy hy_zero
  · have hneX : Nonempty X := not_isEmpty_iff.mp fun hemp ↦ hI (Subsingleton.elim I ⊥)
    rw [TauCeti.isEssential_iff_forall_exists_smul]
    intro g hg
    have hg' : (g : C(X, ℝ)) ≠ 0 := fun h0 ↦ hg (Subtype.ext h0)
    obtain ⟨x₀, hx₀⟩ := DFunLike.ne_iff.mp hg'
    let U : Set X := (g : C(X, ℝ)).zeroSetᶜ
    have hUo : IsOpen U := (g : C(X, ℝ)).isClosed_zeroSet.isOpen_compl
    have hU_not_sub : ¬ (U ⊆ Z) := fun hsub ↦ by
      have hx₀_int : x₀ ∈ interior Z := (interior_maximal hsub hUo) hx₀
      rw [hint] at hx₀_int
      exact Set.notMem_empty x₀ hx₀_int
    obtain ⟨x₁, hx₁U, hx₁Z⟩ := Set.not_subset.mp hU_not_sub
    simp only [Z, Set.mem_iInter, ContinuousMap.mem_zeroSet_iff, not_forall] at hx₁Z
    obtain ⟨f, hfI, hfx₁⟩ := hx₁Z
    refine ⟨f, I.mul_mem_right g hfI, ?_⟩
    intro hfg0
    have hval := congrArg (fun u : A ↦ (u : C(X, ℝ)) x₁) hfg0
    simp only [smul_eq_mul, Subring.coe_mul, ContinuousMap.mul_apply, ZeroMemClass.coe_zero,
      ContinuousMap.zero_apply, mul_eq_zero] at hval
    exact hval.elim hfx₁ hx₁U

/-- Every nonzero free ideal in an intermediate ring $A \in \Sigma(X)$ is an essential
$A$-submodule of $A$. -/
theorem isEssential_of_isFreeIdeal [CompletelyRegularSpace X]
    (A : Subring C(X, ℝ)) [ContinuousMap.IsIntermediateRing A]
    {I : Ideal A} (hI : I ≠ ⊥) (hfree : IsFreeIdeal I) :
    TauCeti.IsEssential (I.restrictScalars A) :=
  (isEssential_iff_isNowhereDense_iInter_zeroSet A hI).mpr (by
    rw [hfree]
    exact isNowhereDense_empty)

private lemma mul_inv_one_add_sq_mem_boundedSubring (r : C(X, ℝ)) :
    (⟨fun x ↦ r x * (1 + (r x) ^ 2)⁻¹,
      r.continuous.mul ((continuous_const.add (r.continuous.pow 2)).inv₀
        fun x ↦ (by positivity : (0 : ℝ) < 1 + (r x) ^ 2).ne')⟩ : C(X, ℝ)) ∈
      ContinuousMap.boundedSubring X := by
  refine ContinuousMap.mem_boundedSubring_iff.mpr ⟨1, fun x ↦ ?_⟩
  have hden_pos : 0 < 1 + (r x) ^ 2 := by positivity
  simp only [ContinuousMap.coe_mk]
  rw [abs_mul, abs_inv, abs_of_pos hden_pos, ← div_eq_mul_inv, div_le_one hden_pos]
  nlinarith [sq_nonneg (|r x| - 1), sq_abs (r x)]

/-- Equivalence of $X$ being almost locally-$\mathcal{P}$, $C_{\mathcal{P}}(X)$ being an
essential ideal of $C(X, \mathbb{R})$, and $C^{\mathcal{P}}_\infty(X)$ being an essential ideal of
$C^*(X) + C^{\mathcal{P}}_\infty(X)$ on a completely regular space $X$. -/
theorem isAlmostLocallyIn_tfae_isEssential [CompletelyRegularSpace X]
    (P : TopologicalSpace.ClosedSetIdeal X) :
    List.TFAE [
      IsAlmostLocallyIn P,
      TauCeti.IsEssential ((ContinuousMap.supportIdeal P).restrictScalars C(X, ℝ)),
      TauCeti.IsEssential
        ((vanishingIdealInBoundedAdd P).restrictScalars (boundedAddVanishingSubring P))
    ] := by
  tfae_have 1 → 2 := fun halm ↦ by
    rw [TauCeti.isEssential_iff_forall_exists_smul]
    intro f hf
    obtain ⟨x₀, hx₀⟩ := DFunLike.ne_iff.mp hf
    obtain ⟨V, hVo, ⟨b, hbV⟩, hVU, hVcl⟩ :=
      halm f.zeroSetᶜ f.isClosed_zeroSet.isOpen_compl ⟨x₀, hx₀⟩
    obtain ⟨g, _, hgb, _, hg_out⟩ := ContinuousMap.exists_mem_eq_one_cozeroSet_subset hVo hbV
    have hsub : g.zeroSetᶜ ⊆ V := fun y hy ↦ by
      by_contra hyV
      exact hy (hg_out y hyV)
    have hgP : g ∈ ContinuousMap.supportIdeal P :=
      P.subset_mem hVcl isClosed_closure (closure_mono hsub)
    refine ⟨g, (ContinuousMap.supportIdeal P).mul_mem_right f hgP, ?_⟩
    intro hgf0
    have hval := DFunLike.congr_fun hgf0 b
    simp only [smul_eq_mul, ContinuousMap.mul_apply, hgb, one_mul, ContinuousMap.zero_apply] at hval
    exact hVU hbV hval
  tfae_have 2 → 3 := fun hess ↦ by
    rw [TauCeti.isEssential_iff_forall_exists_smul] at hess ⊢
    intro f hf
    have hf' : (f : C(X, ℝ)) ≠ 0 := fun h0 ↦ hf (Subtype.ext h0)
    obtain ⟨r, hrP, hrf_ne⟩ := hess (f : C(X, ℝ)) hf'
    obtain ⟨x₀, hx₀⟩ := DFunLike.ne_iff.mp hrf_ne
    let u : C(X, ℝ) := ⟨fun x ↦ (1 + (r x) ^ 2)⁻¹,
      (continuous_const.add (r.continuous.pow 2)).inv₀
        fun x ↦ (by positivity : (0 : ℝ) < 1 + (r x) ^ 2).ne'⟩
    let s : C(X, ℝ) := ⟨fun x ↦ r x * (1 + (r x) ^ 2)⁻¹,
      r.continuous.mul u.continuous⟩
    have hs_mem : s ∈ boundedAddVanishingSubring P :=
      ContinuousMap.IsIntermediateRing.boundedSubring_le (mul_inv_one_add_sq_mem_boundedSubring r)
    have hsf_eq : s * (f : C(X, ℝ)) = u * (r • (f : C(X, ℝ))) := by
      ext x
      simp only [s, u, smul_eq_mul, ContinuousMap.mul_apply, ContinuousMap.coe_mk]
      ring
    have hsf_supp : s * (f : C(X, ℝ)) ∈ ContinuousMap.supportIdeal P := by
      rw [hsf_eq]
      exact (ContinuousMap.supportIdeal P).mul_mem_left u hrP
    refine ⟨⟨s, hs_mem⟩, ContinuousMap.mem_vanishingSubring_of_mem_supportIdeal hsf_supp, ?_⟩
    intro hsf0
    have hval := congrArg (fun g : boundedAddVanishingSubring P ↦ (g : C(X, ℝ)) x₀) hsf0
    simp only [smul_eq_mul, Subring.coe_mul, ContinuousMap.mul_apply, s, ContinuousMap.coe_mk,
      ZeroMemClass.coe_zero, ContinuousMap.zero_apply] at hval
    have hden_ne : ((1 + (r x₀) ^ 2)⁻¹ : ℝ) ≠ 0 :=
      inv_ne_zero (by positivity : (0 : ℝ) < 1 + (r x₀) ^ 2).ne'
    have hrf_x₀ : r x₀ * (f : C(X, ℝ)) x₀ ≠ 0 := by
      simpa [smul_eq_mul, ContinuousMap.mul_apply] using hx₀
    have hprod : r x₀ * (1 + (r x₀) ^ 2)⁻¹ * (f : C(X, ℝ)) x₀ ≠ 0 := by
      have : r x₀ * (1 + (r x₀) ^ 2)⁻¹ * (f : C(X, ℝ)) x₀ =
          (r x₀ * (f : C(X, ℝ)) x₀) * (1 + (r x₀) ^ 2)⁻¹ := by ring
      rw [this]
      exact mul_ne_zero hrf_x₀ hden_ne
    exact hprod hval
  tfae_have 3 → 1 := fun hess ↦ by
    intro U hUo ⟨x_init, hx_initU⟩
    have : Nonempty X := ⟨x_init⟩
    have hI_ne : vanishingIdealInBoundedAdd P ≠ ⊥ := TauCeti.IsEssential.ne_bot hess
    have hnd := (isEssential_iff_isNowhereDense_iInter_zeroSet
      (boundedAddVanishingSubring P) hI_ne).mp hess
    let Z : Set X := ⋂ g ∈ vanishingIdealInBoundedAdd P, (g : C(X, ℝ)).zeroSet
    have hZc : IsClosed Z :=
      isClosed_biInter fun g _ ↦ (g : C(X, ℝ)).isClosed_zeroSet
    have hint : interior Z = ∅ := by
      rw [IsNowhereDense, hZc.closure_eq] at hnd
      exact hnd
    have hU_not_sub : ¬ (U ⊆ Z) := fun hsub ↦ by
      have hx_int : x_init ∈ interior Z := (interior_maximal hsub hUo) hx_initU
      rw [hint] at hx_int
      exact Set.notMem_empty x_init hx_int
    obtain ⟨x₀, hx₀U, hx₀Z⟩ := Set.not_subset.mp hU_not_sub
    simp only [Z, Set.mem_iInter, ContinuousMap.mem_zeroSet_iff, not_forall] at hx₀Z
    obtain ⟨g, hg_van, hgx₀⟩ := hx₀Z
    let f : C(X, ℝ) := (g : C(X, ℝ))
    let r : ℝ := |f x₀| / 2
    have hr_pos : 0 < r := half_pos (abs_pos.mpr hgx₀)
    refine ⟨U ∩ {y : X | r < |f y|}, hUo.inter (isOpen_lt continuous_const f.continuous.abs),
      ⟨x₀, hx₀U, ?_⟩, Set.inter_subset_left, ?_⟩
    · change r < |f x₀|
      dsimp only [r]
      linarith [abs_pos.mpr hgx₀]
    · have hsub : U ∩ {y : X | r < |f y|} ⊆ {y : X | r ≤ |f y|} :=
        fun _ hy ↦ show r ≤ |f _| from le_of_lt hy.2
      have hcl : closure (U ∩ {y : X | r < |f y|}) ⊆ {y : X | r ≤ |f y|} :=
        (isClosed_le continuous_const f.continuous.abs).closure_subset_iff.mpr hsub
      exact P.subset_mem (hg_van r hr_pos) isClosed_closure hcl
  tfae_finish

/-- Specialization to almost locally pseudocompact spaces: on a completely regular space $X$,
being almost locally pseudocompact is equivalent to $C_\psi(X)$ being an essential ideal of
$C(X, \mathbb{R})$ and to $C^\psi_\infty(X)$ being an essential ideal of $C^*(X)$. -/
theorem isAlmostLocallyPseudocompact_tfae_isEssential [CompletelyRegularSpace X] :
    List.TFAE [
      IsAlmostLocallyPseudocompact X,
      TauCeti.IsEssential ((supportPseudocompactIdeal X).restrictScalars C(X, ℝ)),
      TauCeti.IsEssential
        ((vanishingPseudocompactIdeal X).restrictScalars (ContinuousMap.boundedSubring X))
    ] := by
  have h123 := isAlmostLocallyIn_tfae_isEssential (TopologicalSpace.ClosedSetIdeal.bounded X)
  have hiff3 : TauCeti.IsEssential
        ((vanishingIdealInBoundedAdd (TopologicalSpace.ClosedSetIdeal.bounded X)).restrictScalars
          (boundedAddVanishingSubring (TopologicalSpace.ClosedSetIdeal.bounded X))) ↔
      TauCeti.IsEssential
        ((vanishingPseudocompactIdeal X).restrictScalars (ContinuousMap.boundedSubring X)) := by
    rw [TauCeti.isEssential_iff_forall_exists_smul, TauCeti.isEssential_iff_forall_exists_smul]
    refine ⟨fun h g hg ↦ ?_, fun h g hg ↦ ?_⟩
    · obtain ⟨r, hr_van, hrg⟩ := h
        ⟨(g : C(X, ℝ)), ContinuousMap.IsIntermediateRing.boundedSubring_le g.2⟩
        (by
          intro h0
          exact hg (Subtype.ext (congrArg
            (Subtype.val : boundedAddVanishingSubring (TopologicalSpace.ClosedSetIdeal.bounded X) →
              C(X, ℝ)) h0)))
      have hr_bdd : (r : C(X, ℝ)) ∈ ContinuousMap.boundedSubring X := by
        rw [← boundedAddVanishingSubring_bounded_eq_boundedSubring]
        exact r.2
      have hr_van' : ((⟨(r : C(X, ℝ)), hr_bdd⟩ : ContinuousMap.boundedSubring X) • g) ∈
          (vanishingPseudocompactIdeal X).restrictScalars (ContinuousMap.boundedSubring X) := by
        change (r : C(X, ℝ)) * (g : C(X, ℝ)) ∈ vanishingPseudocompactSubring X
        rw [vanishingPseudocompactSubring_eq_vanishingSubring_bounded]
        exact hr_van
      refine ⟨⟨(r : C(X, ℝ)), hr_bdd⟩, hr_van', ?_⟩
      intro h0
      exact hrg (Subtype.ext (congrArg
        (Subtype.val : ContinuousMap.boundedSubring X → C(X, ℝ)) h0))
    · have hg_bdd : (g : C(X, ℝ)) ∈ ContinuousMap.boundedSubring X := by
        rw [← boundedAddVanishingSubring_bounded_eq_boundedSubring]
        exact g.2
      obtain ⟨r, hr_van, hrg⟩ := h ⟨(g : C(X, ℝ)), hg_bdd⟩
        (by
          intro h0
          exact hg (Subtype.ext (congrArg
            (Subtype.val : ContinuousMap.boundedSubring X → C(X, ℝ)) h0)))
      have hr_van' : ((⟨(r : C(X, ℝ)),
            ContinuousMap.IsIntermediateRing.boundedSubring_le r.2⟩ :
          boundedAddVanishingSubring (TopologicalSpace.ClosedSetIdeal.bounded X)) • g) ∈
          (vanishingIdealInBoundedAdd (TopologicalSpace.ClosedSetIdeal.bounded X)).restrictScalars
            (boundedAddVanishingSubring (TopologicalSpace.ClosedSetIdeal.bounded X)) := by
        change (r : C(X, ℝ)) * (g : C(X, ℝ)) ∈
          ContinuousMap.vanishingSubring (TopologicalSpace.ClosedSetIdeal.bounded X)
        rw [← vanishingPseudocompactSubring_eq_vanishingSubring_bounded]
        exact hr_van
      refine ⟨⟨(r : C(X, ℝ)), ContinuousMap.IsIntermediateRing.boundedSubring_le r.2⟩,
        hr_van', ?_⟩
      intro h0
      exact hrg (Subtype.ext (congrArg
        (Subtype.val : boundedAddVanishingSubring (TopologicalSpace.ClosedSetIdeal.bounded X) →
          C(X, ℝ)) h0))
  rw [supportPseudocompactIdeal_eq_supportIdeal_bounded]
  tfae_have 1 ↔ 2 :=
    isAlmostLocallyPseudocompact_iff_isAlmostLocallyIn_bounded.trans (h123.out 1 2)
  tfae_have 2 ↔ 3 := (h123.out 2 3).trans hiff3
  tfae_finish

end Essentiality

section Witnesses

/-- Positive witness on $\mathbb{R}$: $C_K(\mathbb{R})$ is a free ideal of
$C(\mathbb{R}, \mathbb{R})$. -/
theorem isFreeIdeal_supportIdeal_compact_real :
    IsFreeIdeal
      ((ContinuousMap.supportIdeal (TopologicalSpace.ClosedSetIdeal.compact ℝ)).comap
        (⊤ : Subring C(ℝ, ℝ)).subtype) :=
  ((locallyCompactSpace_tfae_isFreeIdeal (X := ℝ)).out 1 2).mp
    (inferInstance : LocallyCompactSpace ℝ)

/-- Positive witness on $\mathbb{R}$: $C_K(\mathbb{R})$ is an essential ideal of
$C(\mathbb{R}, \mathbb{R})$. -/
theorem isEssential_supportIdeal_compact_real :
    TauCeti.IsEssential
      ((ContinuousMap.supportIdeal (TopologicalSpace.ClosedSetIdeal.compact ℝ)).restrictScalars
        C(ℝ, ℝ)) :=
  ((isAlmostLocallyIn_tfae_isEssential (TopologicalSpace.ClosedSetIdeal.compact ℝ)).out 1 2).mp
    (isAlmostLocallyIn_of_isLocallyIn Real.isLocallyIn_compact)

/-- Positive witness on $\mathbb{R}$: $C_\psi(\mathbb{R})$ is a free ideal of
$C(\mathbb{R}, \mathbb{R})$. -/
theorem isFreeIdeal_supportPseudocompactIdeal_real :
    IsFreeIdeal ((supportPseudocompactIdeal ℝ).comap (⊤ : Subring C(ℝ, ℝ)).subtype) :=
  ((isLocallyPseudocompact_tfae_isFreeIdeal (X := ℝ)).out 1 2).mp Real.isLocallyPseudocompact

/-- Positive witness on $\mathbb{R}$: $C_\psi(\mathbb{R})$ is an essential ideal of
$C(\mathbb{R}, \mathbb{R})$. -/
theorem isEssential_supportPseudocompactIdeal_real :
    TauCeti.IsEssential ((supportPseudocompactIdeal ℝ).restrictScalars C(ℝ, ℝ)) :=
  ((isAlmostLocallyPseudocompact_tfae_isEssential (X := ℝ)).out 1 2).mp
    (isAlmostLocallyPseudocompact_iff_isAlmostLocallyIn_bounded.mpr
      (isAlmostLocallyIn_of_isLocallyIn
        (TopologicalSpace.isLocallyPseudocompact_iff_isLocallyIn_bounded.mp
          Real.isLocallyPseudocompact)))

/-- The one-point Lindelöfication of uncountable discrete $\mathbb{R}$ is not locally compact. -/
theorem not_locallyCompactSpace_onePointLindelof_real :
    ¬ LocallyCompactSpace (TopologicalSpace.OnePointLindelof ℝ) := by
  intro hlc
  obtain ⟨W, hWo, hinfW, _, hWcomp⟩ :=
    TopologicalSpace.isLocallyIn_compact_iff_locallyCompactSpace.mpr hlc
      TopologicalSpace.OnePointLindelof.infty
  have hWclopen := TopologicalSpace.OnePointLindelof.isClopen_of_isOpen_of_infty_mem hWo hinfW
  rw [hWclopen.isClosed.closure_eq] at hWcomp
  have hcnt : {d : ℝ | TopologicalSpace.OnePointLindelof.some d ∉ W}.Countable :=
    TopologicalSpace.OnePointLindelof.isOpen_iff.mp hWo hinfW
  have huncnt : ¬ {d : ℝ | TopologicalSpace.OnePointLindelof.some d ∈ W}.Countable := by
    intro hcnt_in
    have huniv : (Set.univ : Set ℝ) =
        {d : ℝ | TopologicalSpace.OnePointLindelof.some d ∈ W} ∪
          {d : ℝ | TopologicalSpace.OnePointLindelof.some d ∉ W} := by
      ext d
      simp [em]
    exact not_countable_univ_iff.mpr (inferInstance : Uncountable ℝ)
      (huniv ▸ hcnt_in.union hcnt)
  have hinf_set : {d : ℝ | TopologicalSpace.OnePointLindelof.some d ∈ W}.Infinite :=
    fun hfin ↦ huncnt hfin.countable
  let emb : ℕ ↪ {d : ℝ | TopologicalSpace.OnePointLindelof.some d ∈ W} := hinf_set.natEmbedding
  let F : Set (TopologicalSpace.OnePointLindelof ℝ) :=
    Set.range (fun n : ℕ ↦ TopologicalSpace.OnePointLindelof.some (emb n).1)
  have hF_open_compl : IsOpen Fᶜ := by
    rw [TopologicalSpace.OnePointLindelof.isOpen_iff]
    intro _
    have hsub : {d : ℝ | TopologicalSpace.OnePointLindelof.some d ∉ Fᶜ} ⊆
        Set.range (fun n : ℕ ↦ (emb n).1) := by
      rintro d hd
      simp only [Set.mem_compl_iff, not_not, F, Set.mem_range] at hd
      obtain ⟨n, hn⟩ := hd
      exact ⟨n, TopologicalSpace.OnePointLindelof.some_inj.mp hn⟩
    exact (Set.countable_range _).mono hsub
  have hF_closed : IsClosed F := isOpen_compl_iff.mp hF_open_compl
  have hF_sub_W : F ⊆ W := by
    rintro _ ⟨n, rfl⟩
    exact (emb n).2
  have hF_comp : IsCompact F := hWcomp.of_isClosed_subset hF_closed hF_sub_W
  let U : ℕ → Set (TopologicalSpace.OnePointLindelof ℝ) :=
    fun n ↦ {TopologicalSpace.OnePointLindelof.some (emb n).1}
  have hUo : ∀ n, IsOpen (U n) :=
    fun n ↦ (TopologicalSpace.OnePointLindelof.isClopen_singleton_some (emb n).1).isOpen
  have hF_cov : F ⊆ ⋃ n, U n := by
    rintro _ ⟨n, rfl⟩
    exact Set.mem_iUnion.mpr ⟨n, rfl⟩
  obtain ⟨s, hs_cov⟩ := hF_comp.elim_finite_subcover U hUo hF_cov
  obtain ⟨m, hm_not_s⟩ := Infinite.exists_notMem_finset s
  have hm_mem : TopologicalSpace.OnePointLindelof.some (emb m).1 ∈ ⋃ n ∈ s, U n :=
    hs_cov ⟨m, rfl⟩
  simp only [Set.mem_iUnion, U, Set.mem_singleton_iff] at hm_mem
  obtain ⟨n, hn_s, hmn⟩ := hm_mem
  have heq_n : m = n :=
    emb.injective (Subtype.ext (TopologicalSpace.OnePointLindelof.some_inj.mp hmn))
  exact hm_not_s (heq_n ▸ hn_s)

/-- Separating witness: $C_K(\mathrm{OnePointLindelof}\;\mathbb{R})$ is an essential ideal of
$C(\mathrm{OnePointLindelof}\;\mathbb{R}, \mathbb{R})$. -/
theorem isEssential_supportIdeal_compact_onePointLindelof_real :
    TauCeti.IsEssential
      ((ContinuousMap.supportIdeal
        (TopologicalSpace.ClosedSetIdeal.compact
          (TopologicalSpace.OnePointLindelof ℝ))).restrictScalars
        C(TopologicalSpace.OnePointLindelof ℝ, ℝ)) :=
  ((isAlmostLocallyIn_tfae_isEssential
    (TopologicalSpace.ClosedSetIdeal.compact (TopologicalSpace.OnePointLindelof ℝ))).out 1 2).mp
      isAlmostLocallyIn_compact_onePointLindelof_real

/-- Separating witness: $C_K(\mathrm{OnePointLindelof}\;\mathbb{R})$ is not a free ideal of
$C(\mathrm{OnePointLindelof}\;\mathbb{R}, \mathbb{R})$. -/
theorem not_isFreeIdeal_supportIdeal_compact_onePointLindelof_real :
    ¬ IsFreeIdeal
      ((ContinuousMap.supportIdeal
        (TopologicalSpace.ClosedSetIdeal.compact (TopologicalSpace.OnePointLindelof ℝ))).comap
          (⊤ : Subring C(TopologicalSpace.OnePointLindelof ℝ, ℝ)).subtype) :=
  fun hfree ↦ not_locallyCompactSpace_onePointLindelof_real
    (((locallyCompactSpace_tfae_isFreeIdeal
      (X := TopologicalSpace.OnePointLindelof ℝ)).out 1 2).mpr hfree)

end Witnesses

end Papers.arxiv_1712_09820
