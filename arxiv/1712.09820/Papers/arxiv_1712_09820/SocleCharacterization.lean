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

/-!
# Socle Characterizations for $C_{\mathcal{P}}(X)$ and $C^{\mathcal{P}}_\infty(X)$

This module formalizes the second half of Section 4 of Sagarmoy Bag, Sudip Kumar Acharyya, Pritam
Rooj, and Goutam Bhunia, *Some new results on functions in $C(X)$ having their support on ideals
of closed sets* (`arXiv:1712.09820v1`), characterizing when the support ideal $C_{\mathcal{P}}(X)$
and the vanishing subring $C^{\mathcal{P}}_\infty(X)$ coincide with the socle $S$ of
$C(X, \mathbb{R})$ under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1712_09820.socle_eq_sInf_isEssential`,
  `Papers.arxiv_1712_09820.socle_continuousMap_eq_sInf_isEssential`: characterization of the
  socle of a module (and of $C(X, \mathbb{R})$) as the intersection of all essential submodules
  (resp. essential ideals).
- `Papers.arxiv_1712_09820.mem_socle_continuousMap_iff_finite_cozero`: Karamzadeh--Rostami
  characterization of the socle of $C(X, \mathbb{R})$ as the ideal of continuous functions with
  finite cozero set.
- `Papers.arxiv_1712_09820.supportIdeal_compact_eq_socle_iff`,
  `Papers.arxiv_1712_09820.vanishingSubring_compact_eq_socle_iff`: Theorem 4.7
  (Azarpanah 1997, Theorem 4.5), characterizing $C_K(X) = S$ and $C_\infty(X) = S$.
- `Papers.arxiv_1712_09820.supportIdeal_eq_socle_iff_isPseudoDiscrete`,
  `Papers.arxiv_1712_09820.vanishingSubring_eq_socle_iff_isPseudoDiscrete`: Theorem 4.8,
  characterizing $C_{\mathcal{P}}(X) = S$ and $C^{\mathcal{P}}_\infty(X) = S$ via
  $\mathcal{P}$-pseudodiscreteness and finiteness of isolated points.
- `Papers.arxiv_1712_09820.forall_isPseudocompact_finite_interior_iff_isBoundedSubset`:
  Theorem 4.9, showing that every closed pseudocompact subset of $X$ has finite interior if and
  only if every closed bounded subset of $X$ has finite interior.
- `Papers.arxiv_1712_09820.supportPseudocompactIdeal_eq_socle_iff`,
  `Papers.arxiv_1712_09820.vanishingPseudocompactSubring_eq_socle_iff`: unlabelled Theorem 4.10,
  characterizing $C_\psi(X) = S$ and $C^\psi_\infty(X) = S$.
- `Papers.arxiv_1712_09820.exists_ne_socle_of_missing_isolated_singleton`: Example 4.11, showing
  that the isolated-singleton hypothesis in Theorem 4.8 cannot be omitted.

## Source correspondence

- `main.tex` (`arXiv:1712.09820v1`), Section 4 (lines 260--324):
  - Intersection of essential submodules: `socle_eq_sInf_isEssential`,
    `socle_continuousMap_eq_sInf_isEssential`.
  - Karamzadeh--Rostami characterization (1985, Prop. 3.3):
    `mem_socle_continuousMap_iff_finite_cozero`.
  - Theorem 4.7: `supportIdeal_compact_eq_socle_iff`,
    `vanishingSubring_compact_eq_socle_iff`.
  - Theorem 4.8: `supportIdeal_eq_socle_iff_isPseudoDiscrete`,
    `vanishingSubring_eq_socle_iff_isPseudoDiscrete`.
  - Theorem 4.9: `forall_isPseudocompact_finite_interior_iff_isBoundedSubset`.
  - Unlabelled Theorem 4.10: `supportPseudocompactIdeal_eq_socle_iff`,
    `vanishingPseudocompactSubring_eq_socle_iff`.
  - Example 4.11: `sumRealUnitMissingPointIdeal`,
    `isPseudoDiscrete_sumRealUnitMissingPointIdeal`,
    `supportIdeal_sumRealUnitMissingPointIdeal_ne_socle`,
    `vanishingSubring_sumRealUnitMissingPointIdeal_ne_socle`,
    `exists_ne_socle_of_missing_isolated_singleton`.
-/

@[expose] public section

namespace Papers.arxiv_1712_09820

open Filter Set Topology
open scoped BoundedContinuousFunction

section ModuleSocle

private lemma isEssential_sup_of_maximal_disjoint {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] {L K : Submodule R M} (hK : Maximal (Disjoint L) K) :
    TauCeti.IsEssential (L ⊔ K) := by
  rw [TauCeti.isEssential_iff]
  intro J hJ
  have hdisj : Disjoint L (K ⊔ J) := by
    rw [disjoint_iff, eq_bot_iff]
    intro x hx
    rw [Submodule.mem_inf] at hx
    rcases hx with ⟨hxL, hxKJ⟩
    rw [Submodule.mem_sup] at hxKJ
    rcases hxKJ with ⟨k, hk, j, hj, rfl⟩
    have hj_mem : j ∈ (L ⊔ K) ⊓ J := by
      refine Submodule.mem_inf.mpr ⟨?_, hj⟩
      have hxk : (k + j) - k ∈ L ⊔ K :=
        (L ⊔ K).sub_mem (Submodule.mem_sup_left hxL) (Submodule.mem_sup_right hk)
      simpa using hxk
    rw [hJ, Submodule.mem_bot] at hj_mem
    subst hj_mem
    rw [add_zero] at hxL ⊢
    have hk_inf : k ∈ L ⊓ K := Submodule.mem_inf.mpr ⟨hxL, hk⟩
    rwa [disjoint_iff.mp hK.1, Submodule.mem_bot] at hk_inf
  have hle : K ⊔ J ≤ K := hK.2 hdisj le_sup_left
  have hJ_le : J ≤ (L ⊔ K) ⊓ J := le_inf (le_sup_right.trans' (le_sup_right.trans hle)) le_rfl
  rwa [hJ, le_bot_iff] at hJ_le

/-- The socle of a left $R$-module $M$ equals the intersection (infimum) of all essential
submodules of $M$. -/
theorem socle_eq_sInf_isEssential (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] :
    TauCeti.socle R M = sInf {N : Submodule R M | TauCeti.IsEssential N} := by
  apply le_antisymm
  · refine TauCeti.socle_le fun m hm ↦ le_sInf fun N hN ↦ ?_
    exact TauCeti.IsEssential.atom_le hN (isSimpleModule_iff_isAtom.mp hm)
  · set E : Submodule R M := sInf {N : Submodule R M | TauCeti.IsEssential N}
    have hcomp : ComplementedLattice (Submodule R E) := ⟨fun L' ↦ by
      let L : Submodule R M := L'.map E.subtype
      obtain ⟨K, hK⟩ := zorn_le₀ {K : Submodule R M | Disjoint L K} fun c hc hchain ↦ by
        rcases c.eq_empty_or_nonempty with rfl | ⟨K₀, hK₀⟩
        · exact ⟨⊥, disjoint_bot_right, by simp⟩
        · refine ⟨sSup c, ?_, fun _ hKc ↦ le_sSup hKc⟩
          change Disjoint L (sSup c)
          rw [disjoint_iff, eq_bot_iff]
          intro x hx
          rw [Submodule.mem_inf] at hx
          obtain ⟨hxL, hxSup⟩ := hx
          rw [Submodule.mem_sSup_of_directed ⟨K₀, hK₀⟩ hchain.directedOn] at hxSup
          obtain ⟨K, hKc, hxK⟩ := hxSup
          have hxLK : x ∈ L ⊓ K := Submodule.mem_inf.mpr ⟨hxL, hxK⟩
          rwa [disjoint_iff.mp (hc hKc), Submodule.mem_bot] at hxLK
      have hess : TauCeti.IsEssential (L ⊔ K) := isEssential_sup_of_maximal_disjoint hK
      have hE_le : E ≤ L ⊔ K := sInf_le hess
      refine ⟨(E ⊓ K).comap E.subtype, ?_⟩
      rw [isCompl_iff, disjoint_iff, codisjoint_iff, eq_bot_iff, eq_top_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨x, hxE⟩ ⟨hxL', hxEK⟩
        rw [Submodule.mem_bot]
        apply Subtype.ext
        have hxL : x ∈ L := ⟨⟨x, hxE⟩, hxL', rfl⟩
        have hxK : x ∈ K := hxEK.2
        have hxLK : x ∈ L ⊓ K := Submodule.mem_inf.mpr ⟨hxL, hxK⟩
        rwa [disjoint_iff.mp hK.1, Submodule.mem_bot] at hxLK
      · rintro ⟨x, hxE⟩ _
        obtain ⟨l, hl, k, hk, hlk⟩ := Submodule.mem_sup.mp (hE_le hxE)
        obtain ⟨y, hyL', rfl⟩ := hl
        have hkE : k ∈ E := by
          have heq : k = x - (y : M) := eq_sub_of_add_eq' hlk
          rw [heq]
          exact E.sub_mem hxE y.2
        have hsum : (⟨x, hxE⟩ : E) = y + ⟨k, hkE⟩ := Subtype.ext hlk.symm
        rw [hsum]
        exact Submodule.add_mem_sup hyL' ⟨hkE, hk⟩⟩
    exact TauCeti.le_socle_iff_isSemisimpleModule.mpr ⟨⟩

/-- The socle of a ring $R$ (viewed as a left $R$-module) equals the intersection of all
essential left ideals of $R$. -/
theorem socle_ring_eq_sInf_isEssential (R : Type*) [Ring R] :
    TauCeti.socle R R = sInf {I : Ideal R | TauCeti.IsEssential I} :=
  socle_eq_sInf_isEssential R R

/-- The socle of $C(X, \mathbb{R})$ equals the intersection of all essential ideals of
$C(X, \mathbb{R})$. -/
theorem socle_continuousMap_eq_sInf_isEssential (X : Type*) [TopologicalSpace X] :
    TauCeti.socle C(X, ℝ) C(X, ℝ) = sInf {I : Ideal C(X, ℝ) | TauCeti.IsEssential I} :=
  socle_eq_sInf_isEssential C(X, ℝ) C(X, ℝ)

end ModuleSocle

section KaramzadehRostami

variable {X : Type*} [TopologicalSpace X]

private noncomputable def isolatedIndicator [T1Space X] {x : X} (hx : IsOpen ({x} : Set X)) :
    C(X, ℝ) where
  toFun := Set.indicator {x} (fun _ ↦ 1)
  continuous_toFun := by
    have hclopen : IsClopen ({x} : Set X) := ⟨isClosed_singleton, hx⟩
    have hfront : frontier ({x} : Set X) = ∅ := hclopen.frontier_eq
    classical
    exact continuous_const.if (fun a ha ↦ by simp [hfront] at ha) continuous_const

private lemma isolatedIndicator_self [T1Space X] {x : X} (hx : IsOpen ({x} : Set X)) :
    isolatedIndicator hx x = 1 := by
  change Set.indicator {x} (fun _ : X ↦ (1 : ℝ)) x = 1
  exact Set.indicator_of_mem (Set.mem_singleton x) _

private lemma isolatedIndicator_of_ne [T1Space X] {x y : X} (hx : IsOpen ({x} : Set X))
    (hyx : y ≠ x) : isolatedIndicator hx y = 0 := by
  change Set.indicator {x} (fun _ : X ↦ (1 : ℝ)) y = 0
  exact Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hyx) _

private lemma isolatedIndicator_mem_socle [T1Space X] {x : X} (hx : IsOpen ({x} : Set X)) :
    isolatedIndicator hx ∈ TauCeti.socle C(X, ℝ) C(X, ℝ) := by
  let m : Ideal C(X, ℝ) := Ideal.span ({isolatedIndicator hx} : Set C(X, ℝ))
  have hm_simple : IsSimpleModule C(X, ℝ) m := by
    rw [isSimpleModule_iff_isAtom]
    refine ⟨?_, ?_⟩
    · intro hbot
      have hmem : isolatedIndicator hx ∈ (⊥ : Ideal C(X, ℝ)) :=
        hbot ▸ Ideal.subset_span (Set.mem_singleton _)
      rw [Submodule.mem_bot] at hmem
      have h1 := DFunLike.congr_fun hmem x
      rw [isolatedIndicator_self hx, ContinuousMap.zero_apply] at h1
      exact one_ne_zero h1
    · intro N hN_lt
      rw [eq_bot_iff]
      intro g hgN
      by_contra hg_ne
      have hgm : g ∈ m := hN_lt.le hgN
      rw [Ideal.mem_span_singleton] at hgm
      rcases hgm with ⟨c, rfl⟩
      have hcx : c x ≠ 0 := by
        intro hcx0
        apply hg_ne
        ext y
        simp only [ContinuousMap.mul_apply, ContinuousMap.zero_apply]
        by_cases hyx : y = x
        · subst hyx
          rw [hcx0, mul_zero]
        · rw [isolatedIndicator_of_ne hx hyx, zero_mul]
      have hind_eq : ContinuousMap.const X (c x)⁻¹ • (isolatedIndicator hx * c) =
          isolatedIndicator hx := by
        ext y
        simp only [smul_eq_mul, ContinuousMap.mul_apply, ContinuousMap.const_apply]
        by_cases hyx : y = x
        · subst hyx
          rw [isolatedIndicator_self hx, one_mul, inv_mul_cancel₀ hcx]
        · rw [isolatedIndicator_of_ne hx hyx, zero_mul, mul_zero]
      have hind_mem : isolatedIndicator hx ∈ N := by
        rw [← hind_eq]
        exact N.smul_mem _ hgN
      have hm_le : m ≤ N := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hind_mem)
      exact not_le_of_gt hN_lt hm_le
  exact TauCeti.le_socle hm_simple (Ideal.subset_span (Set.mem_singleton _))

private lemma finite_cozero_of_isSimpleModule [T35Space X] {m : Ideal C(X, ℝ)}
    (hm : IsSimpleModule C(X, ℝ) m) {g : C(X, ℝ)} (hg : g ∈ m) :
    g.zeroSetᶜ.Finite := by
  by_cases hg0 : g = 0
  · subst hg0
    have hemp : (0 : C(X, ℝ)).zeroSetᶜ = ∅ := by
      ext x
      simp
    rw [hemp]
    exact Set.finite_empty
  · have hcoz_ne : g.zeroSetᶜ.Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro hemp
      apply hg0
      ext x
      have hx : x ∉ g.zeroSetᶜ := by
        rw [hemp]
        exact Set.notMem_empty x
      simp only [Set.mem_compl_iff, ContinuousMap.mem_zeroSet_iff, not_not] at hx
      exact hx
    obtain ⟨x₀, hx₀⟩ := hcoz_ne
    refine (Set.finite_singleton x₀).subset fun x₁ hx₁ ↦ ?_
    rw [Set.mem_singleton_iff]
    by_contra hx₁₀
    obtain ⟨h, _, hhx₀, _, hh_out⟩ := ContinuousMap.exists_mem_eq_one_cozeroSet_subset
      (isOpen_compl_singleton (x := x₁)) (Set.mem_compl_singleton_iff.mpr (Ne.symm hx₁₀))
    have hhg_mem : h * g ∈ m := m.mul_mem_left h hg
    have hhg_ne : h * g ≠ 0 := by
      intro h0
      have h0x := DFunLike.congr_fun h0 x₀
      simp only [ContinuousMap.mul_apply, ContinuousMap.zero_apply, hhx₀, one_mul] at h0x
      exact hx₀ h0x
    have hspan_le : Ideal.span ({h * g} : Set C(X, ℝ)) ≤ m :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hhg_mem)
    have hspan_ne : Ideal.span ({h * g} : Set C(X, ℝ)) ≠ ⊥ := by
      intro hbot
      have hmem : h * g ∈ (⊥ : Ideal C(X, ℝ)) := hbot ▸ Ideal.subset_span (Set.mem_singleton _)
      rw [Submodule.mem_bot] at hmem
      exact hhg_ne hmem
    have hspan_eq : Ideal.span ({h * g} : Set C(X, ℝ)) = m :=
      hspan_le.eq_of_not_lt fun hlt ↦ hspan_ne ((isSimpleModule_iff_isAtom.mp hm).2 _ hlt)
    have hg_span : g ∈ Ideal.span ({h * g} : Set C(X, ℝ)) := hspan_eq ▸ hg
    rw [Ideal.mem_span_singleton] at hg_span
    rcases hg_span with ⟨c, hc⟩
    rw [hc] at hx₁
    apply hx₁
    simp only [ContinuousMap.mem_zeroSet_iff, ContinuousMap.mul_apply]
    have hhx₁ : h x₁ = 0 := hh_out x₁ (by simp)
    rw [hhx₁, zero_mul, zero_mul]

/-- **Karamzadeh--Rostami characterization (Proposition 3.3 of Karamzadeh--Rostami 1985)**: for
a Tychonoff space $X$ and $f \in C(X, \mathbb{R})$, $f$ belongs to the socle of $C(X, \mathbb{R})$
if and only if its cozero set $X \setminus Z(f)$ is finite. -/
theorem mem_socle_continuousMap_iff_finite_cozero [T35Space X] {f : C(X, ℝ)} :
    f ∈ TauCeti.socle C(X, ℝ) C(X, ℝ) ↔ f.zeroSetᶜ.Finite := by
  refine ⟨fun hf ↦ ?_, fun hfin ↦ ?_⟩
  · let N : Ideal C(X, ℝ) :=
      { carrier := {g : C(X, ℝ) | g.zeroSetᶜ.Finite}
        zero_mem' := by
          change (0 : C(X, ℝ)).zeroSetᶜ.Finite
          have hemp : (0 : C(X, ℝ)).zeroSetᶜ = ∅ := by
            ext x
            simp
          rw [hemp]
          exact Set.finite_empty
        add_mem' := fun {a b} ha hb ↦ (ha.union hb).subset fun x hx ↦ by
          simp only [Set.mem_compl_iff, ContinuousMap.mem_zeroSet_iff,
            ContinuousMap.add_apply] at hx
          simp only [Set.mem_union, Set.mem_compl_iff, ContinuousMap.mem_zeroSet_iff]
          by_contra! hboth
          exact hx (by rw [hboth.1, hboth.2, add_zero])
        smul_mem' := fun c {g} hg ↦ hg.subset fun x hx ↦ by
          simp only [Set.mem_compl_iff, ContinuousMap.mem_zeroSet_iff,
            smul_eq_mul, ContinuousMap.mul_apply] at hx ⊢
          exact right_ne_zero_of_mul hx }
    have hle : TauCeti.socle C(X, ℝ) C(X, ℝ) ≤ N :=
      TauCeti.socle_le fun m hm g hg ↦ finite_cozero_of_isSimpleModule hm hg
    exact hle hf
  · have hiso : ∀ x ∈ hfin.toFinset, IsOpen ({x} : Set X) := by
      intro x hx
      rw [Set.Finite.mem_toFinset] at hx
      exact isOpen_singleton_of_finite_mem_nhds x
        (f.isClosed_zeroSet.isOpen_compl.mem_nhds hx) hfin
    have hsum : f = ∑ x ∈ hfin.toFinset.attach,
        ContinuousMap.const X (f x.1) • isolatedIndicator (hiso x.1 x.2) := by
      ext y
      simp only [ContinuousMap.sum_apply, smul_eq_mul, ContinuousMap.mul_apply,
        ContinuousMap.const_apply]
      by_cases hy : y ∈ hfin.toFinset
      · rw [Finset.sum_eq_single ⟨y, hy⟩]
        · rw [isolatedIndicator_self (hiso y hy), mul_one]
        · intro z _ hzy
          have hne : y ≠ z.1 := fun h ↦ hzy (Subtype.ext h.symm)
          rw [isolatedIndicator_of_ne (hiso z.1 z.2) hne, mul_zero]
        · intro hnot
          exact False.elim (hnot (Finset.mem_attach _ _))
      · rw [Finset.sum_eq_zero]
        · rw [Set.Finite.mem_toFinset, Set.mem_compl_iff, ContinuousMap.mem_zeroSet_iff,
            not_not] at hy
          exact hy
        · intro z _
          have hne : y ≠ z.1 := fun h ↦ hy (h ▸ z.2)
          rw [isolatedIndicator_of_ne (hiso z.1 z.2) hne, mul_zero]
    rw [hsum]
    refine (TauCeti.socle C(X, ℝ) C(X, ℝ)).sum_mem fun z _ ↦ ?_
    exact (TauCeti.socle C(X, ℝ) C(X, ℝ)).smul_mem _ (isolatedIndicator_mem_socle (hiso z.1 z.2))

/-- Set-level Karamzadeh--Rostami characterization of the socle of $C(X, \mathbb{R})$. -/
theorem socle_continuousMap_eq_finite_cozero [T35Space X] :
    (TauCeti.socle C(X, ℝ) C(X, ℝ) : Set C(X, ℝ)) = {f : C(X, ℝ) | f.zeroSetᶜ.Finite} := by
  ext f
  exact mem_socle_continuousMap_iff_finite_cozero

end KaramzadehRostami

section SocleSupportAndVanishing

variable {X : Type*} [TopologicalSpace X]

private lemma exists_mem_supportIdeal_infinite_cozero_of_infinite_interior
    [CompletelyRegularSpace X] {P : TopologicalSpace.ClosedSetIdeal X} {A : Set X}
    (hA : A ∈ P) (hinf : (interior A).Infinite) :
    ∃ f ∈ ContinuousMap.supportIdeal P, f.zeroSetᶜ.Infinite ∧ f.zeroSetᶜ ⊆ interior A := by
  let b : ℕ ↪ interior A := hinf.natEmbedding
  have hex : ∀ i : ℕ, ∃ g : X →ᵇ ℝ,
      g (b i : X) = 1 ∧ (∀ y : X, 0 ≤ g y ∧ g y ≤ 1) ∧ ∀ y ∉ interior A, g y = 0 := by
    intro i
    obtain ⟨f₀, hf₀_bdd, hf₀_one, hf₀_bound, hf₀_out⟩ :=
      ContinuousMap.exists_mem_eq_one_cozeroSet_subset isOpen_interior (b i).2
    refine ⟨ContinuousMap.boundedSubringRingEquiv X ⟨f₀, hf₀_bdd⟩, ?_, ?_, ?_⟩
    · simpa using hf₀_one
    · intro y
      simpa using hf₀_bound y
    · intro y hy
      simpa using hf₀_out y hy
  choose g hg_one hg_bound hg_out using hex
  have hnorm_le : ∀ i : ℕ, ‖(1 / 2 : ℝ) ^ (i + 1) • g i‖ ≤ (1 / 2 : ℝ) ^ (i + 1) := by
    intro i
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hgi : ‖g i‖ ≤ 1 := by
      rw [BoundedContinuousFunction.norm_le zero_le_one]
      intro y
      rw [Real.norm_of_nonneg (hg_bound i y).1]
      exact (hg_bound i y).2
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (i + 1)]
  have hsum : Summable (fun i : ℕ ↦ (1 / 2 : ℝ) ^ (i + 1) • g i) :=
    Summable.of_norm_bounded (summable_geometric_two.comp_injective (add_left_injective 1))
      hnorm_le
  let G : X →ᵇ ℝ := ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1) • g i
  let f : C(X, ℝ) := G.toContinuousMap
  have hf_apply : ∀ y : X, f y = ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1) * g i y := by
    intro y
    change (BoundedContinuousFunction.evalCLM ℝ y) G = _
    rw [(BoundedContinuousFunction.evalCLM ℝ y).map_tsum hsum]
    simp
  have hsub_int : f.zeroSetᶜ ⊆ interior A := by
    intro y hy
    by_contra hy_not
    apply hy
    simp only [ContinuousMap.mem_zeroSet_iff]
    rw [hf_apply y]
    have hzero : ∀ i : ℕ, (1 / 2 : ℝ) ^ (i + 1) * g i y = 0 := fun i ↦ by
      rw [hg_out i y hy_not, mul_zero]
    simp only [hzero, tsum_zero]
  have hf_mem : f ∈ ContinuousMap.supportIdeal P := by
    rw [ContinuousMap.mem_supportIdeal_iff]
    have hcl : closure f.zeroSetᶜ ⊆ A :=
      (P.isClosed_of_mem hA).closure_subset_iff.mpr (hsub_int.trans interior_subset)
    exact P.subset_mem hA isClosed_closure hcl
  have hrange_sub : Set.range (fun i : ℕ ↦ (b i : X)) ⊆ f.zeroSetᶜ := by
    rintro _ ⟨i, rfl⟩
    simp only [Set.mem_compl_iff, ContinuousMap.mem_zeroSet_iff]
    rw [hf_apply (b i : X)]
    have hterm_summable : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + 1) * g j (b i : X)) := by
      have hcomp := (BoundedContinuousFunction.evalCLM ℝ (b i : X)).summable hsum
      simpa using hcomp
    have hpos : 0 < ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1) * g j (b i : X) := by
      refine Summable.tsum_pos hterm_summable (fun j ↦ ?_) i ?_
      · exact mul_nonneg (by positivity) (hg_bound j (b i : X)).1
      · rw [hg_one i, mul_one]
        positivity
    exact ne_of_gt hpos
  have hb_inj : Function.Injective (fun i : ℕ ↦ (b i : X)) :=
    Subtype.val_injective.comp b.injective
  exact ⟨f, hf_mem, (Set.infinite_range_of_injective hb_inj).mono hrange_sub, hsub_int⟩

private lemma exists_mem_vanishingSubring_infinite_cozero_of_infinite_isolated [T35Space X]
    {P : TopologicalSpace.ClosedSetIdeal X} (hsingle : ∀ x : X, ({x} : Set X) ∈ P)
    (hinf : {x : X | IsOpen ({x} : Set X)}.Infinite) :
    ∃ f ∈ ContinuousMap.vanishingSubring P, f.zeroSetᶜ.Infinite := by
  let u : ℕ ↪ {x : X | IsOpen ({x} : Set X)} := hinf.natEmbedding
  have hu_inj : Function.Injective (fun n : ℕ ↦ (u n : X)) :=
    Subtype.val_injective.comp u.injective
  classical
  let raw : X → ℝ := fun x ↦
    if h : ∃ n : ℕ, (u n : X) = x then (1 : ℝ) / (((Classical.choose h : ℕ) : ℝ) + 1) else 0
  have hraw_u : ∀ n : ℕ, raw (u n : X) = (1 : ℝ) / ((n : ℝ) + 1) := by
    intro n
    dsimp only [raw]
    split_ifs with hex
    · have hch : Classical.choose hex = n := hu_inj (Classical.choose_spec hex)
      rw [hch]
    · exact absurd ⟨n, rfl⟩ hex
  have hraw_not : ∀ x : X, x ∉ Set.range (fun n : ℕ ↦ (u n : X)) → raw x = 0 := by
    intro x hx
    dsimp only [raw]
    exact dite_eq_right_iff.mpr fun h ↦ absurd h hx
  have hsuper_fin : ∀ ε : ℝ, 0 < ε → {x : X | ε ≤ |raw x|}.Finite := by
    intro ε hε
    refine ((Finset.range (⌊ε⁻¹⌋₊ + 1)).image (fun n : ℕ ↦ (u n : X))).finite_toSet.subset ?_
    intro x hx
    rw [Set.mem_ofPred_eq] at hx
    by_cases hxu : x ∈ Set.range (fun n : ℕ ↦ (u n : X))
    · obtain ⟨n, rfl⟩ := hxu
      rw [hraw_u n, abs_of_pos (by positivity)] at hx
      rw [Finset.coe_image, Set.mem_image]
      refine ⟨n, ?_, rfl⟩
      rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff, Nat.le_floor_iff (by positivity)]
      have h1 : (n : ℝ) + 1 ≤ ε⁻¹ := by
        rw [one_div] at hx
        exact (le_inv_comm₀ (by positivity) hε).mpr hx
      linarith
    · rw [hraw_not x hxu, abs_zero] at hx
      linarith
  have hcont : Continuous raw := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hxu : x ∈ Set.range (fun n : ℕ ↦ (u n : X))
    · obtain ⟨n, rfl⟩ := hxu
      have hopen : IsOpen ({(u n : X)} : Set X) := (u n).2
      have hev : raw =ᶠ[𝓝 (u n : X)] fun _ ↦ raw (u n : X) := by
        filter_upwards [hopen.mem_nhds (Set.mem_singleton _)] with y hy
        rw [Set.mem_singleton_iff] at hy
        subst hy
        rfl
      exact ContinuousAt.congr continuousAt_const hev.symm
    · rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      let S : Set X := {y : X | ε / 2 ≤ |raw y|}
      have hS_fin : S.Finite := hsuper_fin (ε / 2) (half_pos hε)
      have hx_notS : x ∉ S := by
        simp only [S, Set.mem_ofPred_eq, hraw_not x hxu, abs_zero]
        linarith
      filter_upwards [hS_fin.isClosed.isOpen_compl.mem_nhds hx_notS] with y hy
      simp only [S, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hy
      rw [hraw_not x hxu, Real.dist_eq, sub_zero]
      linarith
  let f : C(X, ℝ) := ⟨raw, hcont⟩
  refine ⟨f, ?_, ?_⟩
  · rw [ContinuousMap.mem_vanishingSubring_iff]
    intro ε hε
    have hfin : {x : X | ε ≤ |f x|}.Finite := hsuper_fin ε hε
    have heq : {x : X | ε ≤ |f x|} = ⋃ x ∈ hfin.toFinset, ({x} : Set X) := by
      ext y
      simp
    rw [heq]
    exact P.biUnion_finset_mem hfin.toFinset fun x _ ↦ hsingle x
  · have hrange_sub : Set.range (fun n : ℕ ↦ (u n : X)) ⊆ f.zeroSetᶜ := by
      rintro _ ⟨n, rfl⟩
      simp only [Set.mem_compl_iff, ContinuousMap.mem_zeroSet_iff]
      change raw (u n : X) ≠ 0
      rw [hraw_u n]
      positivity
    exact (Set.infinite_range_of_injective hu_inj).mono hrange_sub

/-- **Theorem 4.8 (part 1)**: for a Tychonoff space $X$ and an ideal of closed
sets $\mathcal{P} \in \Omega(X)$ such that either $X$ has no isolated points or every singleton
belongs to $\mathcal{P}$, $C_{\mathcal{P}}(X) = S$ if and only if $X$ is
$\mathcal{P}$-pseudodiscrete. -/
theorem supportIdeal_eq_socle_iff_isPseudoDiscrete [T35Space X]
    {P : TopologicalSpace.ClosedSetIdeal X}
    (hP : (∀ x : X, ¬ IsOpen ({x} : Set X)) ∨ (∀ x : X, ({x} : Set X) ∈ P)) :
    (ContinuousMap.supportIdeal P : Set C(X, ℝ)) = TauCeti.socle C(X, ℝ) C(X, ℝ) ↔
      IsPseudoDiscrete P := by
  refine ⟨fun heq A hA ↦ ?_, fun hpd ↦ ?_⟩
  · by_contra hinf
    obtain ⟨f, hf_mem, hf_inf, _⟩ :=
      exists_mem_supportIdeal_infinite_cozero_of_infinite_interior hA hinf
    have hf_socle : f ∈ TauCeti.socle C(X, ℝ) C(X, ℝ) := by
      change f ∈ (TauCeti.socle C(X, ℝ) C(X, ℝ) : Set C(X, ℝ))
      rw [← heq]
      exact hf_mem
    exact hf_inf (mem_socle_continuousMap_iff_finite_cozero.mp hf_socle)
  · ext f
    rw [SetLike.mem_coe, SetLike.mem_coe, ContinuousMap.mem_supportIdeal_iff,
      mem_socle_continuousMap_iff_finite_cozero]
    refine ⟨fun hclP ↦ ?_, fun hfin ↦ ?_⟩
    · have hsub : f.zeroSetᶜ ⊆ interior (closure f.zeroSetᶜ) :=
        interior_maximal subset_closure f.isClosed_zeroSet.isOpen_compl
      exact (hpd (closure f.zeroSetᶜ) hclP).subset hsub
    · rcases hP with hno_iso | hsingle
      · have hemp : f.zeroSetᶜ = ∅ := by
          rw [Set.eq_empty_iff_forall_notMem]
          intro x hx
          exact hno_iso x (isOpen_singleton_of_finite_mem_nhds x
            (f.isClosed_zeroSet.isOpen_compl.mem_nhds hx) hfin)
        rw [hemp, closure_empty]
        exact P.empty_mem
      · have hcoz_mem : f.zeroSetᶜ ∈ P := by
          have heq : f.zeroSetᶜ = ⋃ x ∈ hfin.toFinset, ({x} : Set X) := by
            ext y
            simp
          rw [heq]
          exact P.biUnion_finset_mem hfin.toFinset fun x _ ↦ hsingle x
        rw [(P.isClosed_of_mem hcoz_mem).closure_eq]
        exact hcoz_mem

/-- **Theorem 4.8 (part 2)**: for a Tychonoff space $X$ and an ideal of closed
sets $\mathcal{P} \in \Omega(X)$ such that either $X$ has no isolated points or every singleton
belongs to $\mathcal{P}$, $C^{\mathcal{P}}_\infty(X) = S$ if and only if $X$ is
$\mathcal{P}$-pseudodiscrete and contains at most finitely many isolated points. -/
theorem vanishingSubring_eq_socle_iff_isPseudoDiscrete [T35Space X]
    {P : TopologicalSpace.ClosedSetIdeal X}
    (hP : (∀ x : X, ¬ IsOpen ({x} : Set X)) ∨ (∀ x : X, ({x} : Set X) ∈ P)) :
    (ContinuousMap.vanishingSubring P : Set C(X, ℝ)) = TauCeti.socle C(X, ℝ) C(X, ℝ) ↔
      IsPseudoDiscrete P ∧ {x : X | IsOpen ({x} : Set X)}.Finite := by
  refine ⟨fun heq ↦ ⟨fun A hA ↦ ?_, ?_⟩, fun ⟨hpd, hiso_fin⟩ ↦ ?_⟩
  · by_contra hinf
    obtain ⟨f, hf_mem, hf_inf, _⟩ :=
      exists_mem_supportIdeal_infinite_cozero_of_infinite_interior hA hinf
    have hf_van : f ∈ ContinuousMap.vanishingSubring P :=
      ContinuousMap.mem_vanishingSubring_of_mem_supportIdeal hf_mem
    have hf_socle : f ∈ TauCeti.socle C(X, ℝ) C(X, ℝ) := by
      change f ∈ (TauCeti.socle C(X, ℝ) C(X, ℝ) : Set C(X, ℝ))
      rw [← heq]
      exact hf_van
    exact hf_inf (mem_socle_continuousMap_iff_finite_cozero.mp hf_socle)
  · by_contra hiso_inf
    rcases hP with hno_iso | hsingle
    · obtain ⟨x, hx⟩ := Set.Infinite.nonempty hiso_inf
      exact hno_iso x hx
    · obtain ⟨f, hf_van, hf_inf⟩ :=
        exists_mem_vanishingSubring_infinite_cozero_of_infinite_isolated hsingle hiso_inf
      have hf_socle : f ∈ TauCeti.socle C(X, ℝ) C(X, ℝ) := by
        change f ∈ (TauCeti.socle C(X, ℝ) C(X, ℝ) : Set C(X, ℝ))
        rw [← heq]
        exact hf_van
      exact hf_inf (mem_socle_continuousMap_iff_finite_cozero.mp hf_socle)
  · apply Set.Subset.antisymm
    · intro f hf
      rw [SetLike.mem_coe, mem_socle_continuousMap_iff_finite_cozero]
      refine hiso_fin.subset fun x hx ↦ ?_
      rw [Set.mem_compl_iff, ContinuousMap.mem_zeroSet_iff, ← ne_eq, ← abs_pos] at hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx
      let U : Set X := {y : X | (1 : ℝ) / ((n : ℝ) + 1) < |f y|}
      let F : Set X := {y : X | (1 : ℝ) / ((n : ℝ) + 1) ≤ |f y|}
      have hF_mem : F ∈ P :=
        ContinuousMap.mem_vanishingSubring_iff.mp hf ((1 : ℝ) / ((n : ℝ) + 1)) (by positivity)
      have hU_open : IsOpen U := isOpen_lt continuous_const f.continuous.abs
      have hUF : U ⊆ F := fun _ hy ↦ by
        dsimp only [F, Set.mem_ofPred_eq]
        exact le_of_lt hy
      have hU_sub : U ⊆ interior F := interior_maximal hUF hU_open
      have hU_fin : U.Finite := (hpd F hF_mem).subset hU_sub
      exact isOpen_singleton_of_finite_mem_nhds x (hU_open.mem_nhds hn) hU_fin
    · have hsupp := (supportIdeal_eq_socle_iff_isPseudoDiscrete hP).mpr hpd
      rw [← hsupp]
      exact ContinuousMap.supportIdeal_le_vanishingSubring P

/-- **Theorem 4.7 (Azarpanah 1997 Theorem 4.5, part 1)**: for a Tychonoff space
$X$, $C_K(X) = S$ if and only if $X$ is pseudodiscrete (every compact subset of $X$ has finite
interior). -/
theorem supportIdeal_compact_eq_socle_iff [T35Space X] :
    (ContinuousMap.supportIdeal (TopologicalSpace.ClosedSetIdeal.compact X) : Set C(X, ℝ)) =
      TauCeti.socle C(X, ℝ) C(X, ℝ) ↔
      IsPseudoDiscrete (TopologicalSpace.ClosedSetIdeal.compact X) :=
  supportIdeal_eq_socle_iff_isPseudoDiscrete
    (Or.inr fun _ ↦ ⟨isClosed_singleton, isCompact_singleton⟩)

/-- **Theorem 4.7 (Azarpanah 1997 Theorem 4.5, part 2)**: for a Tychonoff space
$X$, $C_\infty(X) = S$ if and only if $X$ is pseudodiscrete and contains at most finitely many
isolated points. -/
theorem vanishingSubring_compact_eq_socle_iff [T35Space X] :
    (ContinuousMap.vanishingSubring (TopologicalSpace.ClosedSetIdeal.compact X) : Set C(X, ℝ)) =
      TauCeti.socle C(X, ℝ) C(X, ℝ) ↔
      IsPseudoDiscrete (TopologicalSpace.ClosedSetIdeal.compact X) ∧
        {x : X | IsOpen ({x} : Set X)}.Finite :=
  vanishingSubring_eq_socle_iff_isPseudoDiscrete
    (Or.inr fun _ ↦ ⟨isClosed_singleton, isCompact_singleton⟩)

end SocleSupportAndVanishing

section PseudocompactSocle

variable {X : Type*} [TopologicalSpace X]

/-- **Theorem 4.9**: for a completely regular space $X$, every closed
pseudocompact subset of $X$ has finite interior if and only if every closed bounded subset of
$X$ has finite interior. -/
theorem forall_isPseudocompact_finite_interior_iff_isBoundedSubset [CompletelyRegularSpace X] :
    (∀ A : Set X, IsClosed A → TopologicalSpace.IsPseudocompact A → (interior A).Finite) ↔
      (∀ A : Set X, IsClosed A → TopologicalSpace.IsBoundedSubset A → (interior A).Finite) := by
  refine ⟨fun hpseudo A hA_closed hA_bdd ↦ ?_, fun hbdd A hA_closed hA_pseudo ↦ ?_⟩
  · by_contra hinf
    have hA_mem : A ∈ TopologicalSpace.ClosedSetIdeal.bounded X :=
      TopologicalSpace.ClosedSetIdeal.mem_bounded_iff.mpr ⟨hA_closed, hA_bdd⟩
    obtain ⟨f, hf_mem, hf_inf, hsub_int⟩ :=
      exists_mem_supportIdeal_infinite_cozero_of_infinite_interior hA_mem hinf
    let K : Set X := closure f.zeroSetᶜ
    have hK_bdd : TopologicalSpace.IsBoundedSubset K :=
      hA_bdd.mono (hA_closed.closure_subset_iff.mpr (hsub_int.trans interior_subset))
    have hK_tsupp : K = tsupport f := (ContinuousMap.tsupport_eq_closure_compl_zeroSet f).symm
    have hK_pseudo : TopologicalSpace.IsPseudocompact K := by
      rw [hK_tsupp] at hK_bdd ⊢
      exact (ContinuousMap.isBoundedSubset_tsupport_iff_isPseudocompact f).mp hK_bdd
    have hK_int_fin : (interior K).Finite := hpseudo K isClosed_closure hK_pseudo
    have hcoz_sub : f.zeroSetᶜ ⊆ interior K :=
      interior_maximal subset_closure f.isClosed_zeroSet.isOpen_compl
    exact hf_inf (hK_int_fin.subset hcoz_sub)
  · exact hbdd A hA_closed (TopologicalSpace.IsBoundedSubset.of_isPseudocompact hA_pseudo)

/-- **Unlabelled Theorem 4.10 (part 1)**: for a Tychonoff space $X$, $C_\psi(X) = S$ if and
only if every closed pseudocompact subset of $X$ has finite interior. -/
theorem supportPseudocompactIdeal_eq_socle_iff [T35Space X] :
    (supportPseudocompactIdeal X : Set C(X, ℝ)) = TauCeti.socle C(X, ℝ) C(X, ℝ) ↔
      ∀ A : Set X, IsClosed A → TopologicalSpace.IsPseudocompact A → (interior A).Finite := by
  rw [supportPseudocompactIdeal_eq_supportIdeal_bounded,
    supportIdeal_eq_socle_iff_isPseudoDiscrete (Or.inr fun _ ↦
      TopologicalSpace.ClosedSetIdeal.mem_bounded_iff.mpr ⟨isClosed_singleton,
        TopologicalSpace.IsBoundedSubset.of_isCompact isCompact_singleton⟩),
    forall_isPseudocompact_finite_interior_iff_isBoundedSubset]
  simp only [isPseudoDiscrete_iff, TopologicalSpace.ClosedSetIdeal.mem_bounded_iff, and_imp]

/-- **Unlabelled Theorem 4.10 (part 2)**: for a Tychonoff space $X$, $C^\psi_\infty(X) = S$ if
and only if every closed pseudocompact subset of $X$ has finite interior and $X$ contains at
most finitely many isolated points. -/
theorem vanishingPseudocompactSubring_eq_socle_iff [T35Space X] :
    (vanishingPseudocompactSubring X : Set C(X, ℝ)) = TauCeti.socle C(X, ℝ) C(X, ℝ) ↔
      (∀ A : Set X, IsClosed A → TopologicalSpace.IsPseudocompact A → (interior A).Finite) ∧
        {x : X | IsOpen ({x} : Set X)}.Finite := by
  rw [vanishingPseudocompactSubring_eq_vanishingSubring_bounded,
    vanishingSubring_eq_socle_iff_isPseudoDiscrete (Or.inr fun _ ↦
      TopologicalSpace.ClosedSetIdeal.mem_bounded_iff.mpr ⟨isClosed_singleton,
        TopologicalSpace.IsBoundedSubset.of_isCompact isCompact_singleton⟩),
    forall_isPseudocompact_finite_interior_iff_isBoundedSubset]
  simp only [isPseudoDiscrete_iff, TopologicalSpace.ClosedSetIdeal.mem_bounded_iff, and_imp]

end PseudocompactSocle

section ExampleMissingIsolatedSingleton

/-- The ideal of closed finite subsets of $\mathbb{R} \oplus \{*\}$ not containing the unique
isolated point $\mathrm{inr}(*)$, used in Example 4.11. -/
def sumRealUnitMissingPointIdeal : TopologicalSpace.ClosedSetIdeal (ℝ ⊕ Unit) where
  carrier := {A : Set (ℝ ⊕ Unit) | IsClosed A ∧ A.Finite ∧ Sum.inr () ∉ A}
  isClosed_of_mem' _ h := h.1
  empty_mem' := ⟨isClosed_empty, Set.finite_empty, Set.notMem_empty _⟩
  union_mem' {_ _} hA hB := ⟨hA.1.union hB.1, hA.2.1.union hB.2.1, not_or.mpr ⟨hA.2.2, hB.2.2⟩⟩
  subset_mem' {_ _} hA hB_closed hBA := ⟨hB_closed, hA.2.1.subset hBA, fun hp ↦ hA.2.2 (hBA hp)⟩

/-- Definitional unfolding of `sumRealUnitMissingPointIdeal`. -/
lemma sumRealUnitMissingPointIdeal_def :
    (sumRealUnitMissingPointIdeal : Set (Set (ℝ ⊕ Unit))) =
      {A : Set (ℝ ⊕ Unit) | IsClosed A ∧ A.Finite ∧ Sum.inr () ∉ A} :=
  rfl

/-- Membership characterization for `sumRealUnitMissingPointIdeal`. -/
@[simp]
theorem mem_sumRealUnitMissingPointIdeal_iff {A : Set (ℝ ⊕ Unit)} :
    A ∈ sumRealUnitMissingPointIdeal ↔ IsClosed A ∧ A.Finite ∧ Sum.inr () ∉ A :=
  Iff.rfl

private lemma isolated_set_sumRealUnit :
    {x : ℝ ⊕ Unit | IsOpen ({x} : Set (ℝ ⊕ Unit))} = {Sum.inr ()} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  rcases x with r | u
  · refine ⟨fun hopen ↦ ?_, fun h ↦ by cases h⟩
    have hpre : IsOpen (Sum.inl ⁻¹' ({Sum.inl r} : Set (ℝ ⊕ Unit))) :=
      hopen.preimage continuous_inl
    have heq : Sum.inl ⁻¹' ({Sum.inl r} : Set (ℝ ⊕ Unit)) = ({r} : Set ℝ) := by
      ext y
      simp
    rw [heq] at hpre
    exact absurd hpre (not_isOpen_singleton r)
  · cases u
    refine ⟨fun _ ↦ rfl, fun _ ↦ ?_⟩
    have himg : Sum.inr '' (Set.univ : Set Unit) = ({Sum.inr ()} : Set (ℝ ⊕ Unit)) := by
      ext y
      rcases y with r | u
      · simp
      · cases u
        simp
    rw [← himg]
    exact isOpenMap_inr _ isOpen_univ

/-- $\mathbb{R} \oplus \{*\}$ is `sumRealUnitMissingPointIdeal`-pseudodiscrete. -/
theorem isPseudoDiscrete_sumRealUnitMissingPointIdeal :
    IsPseudoDiscrete sumRealUnitMissingPointIdeal := by
  intro A hA
  exact hA.2.1.subset interior_subset

/-- In Example 4.11, $C_{\mathcal{P}}(\mathbb{R} \oplus \{*\}) \ne S$ even though
$\mathbb{R} \oplus \{*\}$ is $\mathcal{P}$-pseudodiscrete. -/
theorem supportIdeal_sumRealUnitMissingPointIdeal_ne_socle :
    (ContinuousMap.supportIdeal sumRealUnitMissingPointIdeal : Set C(ℝ ⊕ Unit, ℝ)) ≠
      TauCeti.socle C(ℝ ⊕ Unit, ℝ) C(ℝ ⊕ Unit, ℝ) := by
  have hiso : IsOpen ({(Sum.inr () : ℝ ⊕ Unit)} : Set (ℝ ⊕ Unit)) := by
    have hmem : (Sum.inr () : ℝ ⊕ Unit) ∈ {x : ℝ ⊕ Unit | IsOpen ({x} : Set (ℝ ⊕ Unit))} := by
      rw [isolated_set_sumRealUnit]
      exact Set.mem_singleton _
    exact hmem
  let f : C(ℝ ⊕ Unit, ℝ) := isolatedIndicator hiso
  have hcoz : f.zeroSetᶜ = {Sum.inr ()} := by
    ext y
    rcases y with r | u
    · simp [f, isolatedIndicator_of_ne hiso Sum.inl_ne_inr]
    · cases u
      simp [f, isolatedIndicator_self hiso]
  have hf_socle : f ∈ TauCeti.socle C(ℝ ⊕ Unit, ℝ) C(ℝ ⊕ Unit, ℝ) := by
    rw [mem_socle_continuousMap_iff_finite_cozero, hcoz]
    exact Set.finite_singleton _
  intro heq
  have hf_supp : f ∈ ContinuousMap.supportIdeal sumRealUnitMissingPointIdeal := by
    change f ∈ (ContinuousMap.supportIdeal sumRealUnitMissingPointIdeal : Set C(ℝ ⊕ Unit, ℝ))
    rw [heq]
    exact hf_socle
  rw [ContinuousMap.mem_supportIdeal_iff, hcoz, isClosed_singleton.closure_eq,
    mem_sumRealUnitMissingPointIdeal_iff] at hf_supp
  exact hf_supp.2.2 (Set.mem_singleton _)

/-- In Example 4.11, $C^{\mathcal{P}}_\infty(\mathbb{R} \oplus \{*\}) \ne S$ even though
$\mathbb{R} \oplus \{*\}$ is $\mathcal{P}$-pseudodiscrete and has only one isolated point. -/
theorem vanishingSubring_sumRealUnitMissingPointIdeal_ne_socle :
    (ContinuousMap.vanishingSubring sumRealUnitMissingPointIdeal : Set C(ℝ ⊕ Unit, ℝ)) ≠
      TauCeti.socle C(ℝ ⊕ Unit, ℝ) C(ℝ ⊕ Unit, ℝ) := by
  have hiso : IsOpen ({(Sum.inr () : ℝ ⊕ Unit)} : Set (ℝ ⊕ Unit)) := by
    have hmem : (Sum.inr () : ℝ ⊕ Unit) ∈ {x : ℝ ⊕ Unit | IsOpen ({x} : Set (ℝ ⊕ Unit))} := by
      rw [isolated_set_sumRealUnit]
      exact Set.mem_singleton _
    exact hmem
  let f : C(ℝ ⊕ Unit, ℝ) := isolatedIndicator hiso
  have hcoz : f.zeroSetᶜ = {Sum.inr ()} := by
    ext y
    rcases y with r | u
    · simp [f, isolatedIndicator_of_ne hiso Sum.inl_ne_inr]
    · cases u
      simp [f, isolatedIndicator_self hiso]
  have hf_socle : f ∈ TauCeti.socle C(ℝ ⊕ Unit, ℝ) C(ℝ ⊕ Unit, ℝ) := by
    rw [mem_socle_continuousMap_iff_finite_cozero, hcoz]
    exact Set.finite_singleton _
  intro heq
  have hf_van : f ∈ ContinuousMap.vanishingSubring sumRealUnitMissingPointIdeal := by
    change f ∈ (ContinuousMap.vanishingSubring sumRealUnitMissingPointIdeal : Set C(ℝ ⊕ Unit, ℝ))
    rw [heq]
    exact hf_socle
  have hmem := ContinuousMap.mem_vanishingSubring_iff.mp hf_van (1 / 2 : ℝ) (by norm_num)
  have hsuper : {x : ℝ ⊕ Unit | (1 / 2 : ℝ) ≤ |f x|} = {Sum.inr ()} := by
    ext y
    rcases y with r | u
    · simp [f, isolatedIndicator_of_ne hiso Sum.inl_ne_inr]
    · cases u
      simp [f, isolatedIndicator_self hiso]
      norm_num
  rw [hsuper, mem_sumRealUnitMissingPointIdeal_iff] at hmem
  exact hmem.2.2 (Set.mem_singleton _)

/-- **Example 4.11**: there exists an infinite Tychonoff space $X$ with a unique isolated point
$p$ and an ideal of closed sets $\mathcal{P} \in \Omega(X)$ missing $\{p\}$ such that $X$ is
$\mathcal{P}$-pseudodiscrete, yet $C_{\mathcal{P}}(X) \ne S$ and
$C^{\mathcal{P}}_\infty(X) \ne S$. -/
theorem exists_ne_socle_of_missing_isolated_singleton :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T35Space X) (_ : Infinite X)
      (p : X) (P : TopologicalSpace.ClosedSetIdeal X),
      {x : X | IsOpen ({x} : Set X)} = {p} ∧
      ({p} : Set X) ∉ P ∧
      IsPseudoDiscrete P ∧
      (ContinuousMap.supportIdeal P : Set C(X, ℝ)) ≠ TauCeti.socle C(X, ℝ) C(X, ℝ) ∧
      (ContinuousMap.vanishingSubring P : Set C(X, ℝ)) ≠ TauCeti.socle C(X, ℝ) C(X, ℝ) := by
  have hinf : Infinite (ℝ ⊕ Unit) := Infinite.of_injective Sum.inl Sum.inl_injective
  refine ⟨ℝ ⊕ Unit, inferInstance, inferInstance, hinf, Sum.inr (),
    sumRealUnitMissingPointIdeal, isolated_set_sumRealUnit, ?_,
    isPseudoDiscrete_sumRealUnitMissingPointIdeal,
    supportIdeal_sumRealUnitMissingPointIdeal_ne_socle,
    vanishingSubring_sumRealUnitMissingPointIdeal_ne_socle⟩
  rw [mem_sumRealUnitMissingPointIdeal_iff]
  intro h
  exact h.2.2 (Set.mem_singleton _)

end ExampleMissingIsolatedSingleton

end Papers.arxiv_1712_09820
