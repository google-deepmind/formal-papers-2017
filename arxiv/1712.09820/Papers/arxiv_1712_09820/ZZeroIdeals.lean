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
# Coincidence of Support Ideals $C_{\mathcal{P}}(X)$ and $z^\circ$-Ideals of $C(X)$

This module formalizes Section 5 of Sagarmoy Bag, Sudip Kumar Acharyya, Pritam Rooj, and Goutam
Bhunia, *Some new results on functions in $C(X)$ having their support on ideals of closed sets*
(`arXiv:1712.09820v1`), proving that the $z^\circ$-ideals of $C(X, \mathbb{R})$ are precisely
the support ideals $C_{\mathcal{P}}(X)$ for ideals of closed sets $\mathcal{P} \in \Omega(X)$, and
deducing that every ideal of $C(X, \mathbb{R})$ consisting entirely of zero divisors extends to a
proper $z^\circ$-ideal.

## Main declarations

- `Papers.arxiv_1712_09820.mem_minimalPrimeInter_continuousMap_iff`: Theorem 5.1, characterizing
  the intersection $P_f$ of minimal primes containing $f \in C(X, \mathbb{R})$ via interior
  inclusion $\mathrm{int}_X Z(f) \subseteq \mathrm{int}_X Z(g)$.
- `Papers.arxiv_1712_09820.isZZeroIdeal_iff_exists_supportIdeal`,
  `Papers.arxiv_1712_09820.isZZeroIdeal_iff_exists_supportIdeal_of_ne_top`: Theorem 5.2, showing
  that an ideal (and in particular a proper ideal) $I$ of $C(X, \mathbb{R})$ is a $z^\circ$-ideal
  if and only if $I = C_{\mathcal{P}}(X)$ for some $\mathcal{P} \in \Omega(X)$.
- `Papers.arxiv_1712_09820.exists_isZZeroIdeal_ne_top_le_of_subset_zeroDivisors`: Corollary 5.3,
  showing that on a nonempty Tychonoff space, every ideal of $C(X, \mathbb{R})$ consisting solely
  of zero divisors is contained in a proper $z^\circ$-ideal of $C(X, \mathbb{R})$.

## Source correspondence

- `main.tex` (`arXiv:1712.09820v1`), Section 5:
  - Theorem 5.1: `mem_minimalPrimeInter_continuousMap_iff`.
  - Theorem 5.2: `isZZeroIdeal_iff_exists_supportIdeal`,
    `isZZeroIdeal_iff_exists_supportIdeal_of_ne_top`.
  - Corollary 5.3: `exists_isZZeroIdeal_ne_top_le_of_subset_zeroDivisors`.
-/

@[expose] public section

namespace Papers.arxiv_1712_09820

open Filter Set Topology

section ZZeroIdeals

variable {X : Type*} [TopologicalSpace X] [CompletelyRegularSpace X]

/-- **Theorem 5.1 (Azarpanah--Karamzadeh--Rezai Aliabad)**: for
$f, g \in C(X, \mathbb{R})$, $g \in P_f$ (the intersection of all minimal prime ideals of
$C(X, \mathbb{R})$ containing $f$) if and only if $\mathrm{int}_X Z(f) \subseteq
\mathrm{int}_X Z(g)$. -/
theorem mem_minimalPrimeInter_continuousMap_iff {f g : C(X, ℝ)} :
    g ∈ Ideal.minimalPrimeInter f ↔ interior f.zeroSet ⊆ interior g.zeroSet := by
  rw [Ideal.mem_minimalPrimeInter_iff_annihilator_le]
  refine ⟨fun hann ↦ ?_, fun hsub h hhf ↦ ?_⟩
  · refine interior_maximal (fun x hx ↦ ?_) isOpen_interior
    obtain ⟨h, _, hhx, _, hh_out⟩ := ContinuousMap.exists_mem_eq_one_cozeroSet_subset
      isOpen_interior hx
    have hhf : h * f = 0 := by
      ext y
      simp only [ContinuousMap.mul_apply, ContinuousMap.zero_apply]
      by_cases hy : y ∈ interior f.zeroSet
      · rw [ContinuousMap.mem_zeroSet_iff.mp (interior_subset hy), mul_zero]
      · rw [hh_out y hy, zero_mul]
    have hhg : h * g = 0 := hann h hhf
    have hx0 := DFunLike.congr_fun hhg x
    simp only [ContinuousMap.mul_apply, ContinuousMap.zero_apply] at hx0
    rw [hhx, one_mul] at hx0
    exact hx0
  · ext x
    simp only [ContinuousMap.mul_apply, ContinuousMap.zero_apply]
    by_cases hhx : h x = 0
    · rw [hhx, zero_mul]
    · have hx_coz : x ∈ h.zeroSetᶜ := hhx
      have hsub_f : h.zeroSetᶜ ⊆ f.zeroSet := fun y hy ↦ by
        have hy0 := DFunLike.congr_fun hhf y
        simp only [ContinuousMap.mul_apply, ContinuousMap.zero_apply] at hy0
        exact (mul_eq_zero.mp hy0).resolve_left hy
      have hx_int : x ∈ interior g.zeroSet :=
        hsub ((interior_maximal hsub_f h.isClosed_zeroSet.isOpen_compl) hx_coz)
      rw [ContinuousMap.mem_zeroSet_iff.mp (interior_subset hx_int), mul_zero]

/-- **Theorem 5.2 (general form)**: an ideal $I$ of $C(X, \mathbb{R})$ is a
$z^\circ$-ideal if and only if there exists an ideal of closed sets $\mathcal{P} \in \Omega(X)$
such that $I = C_{\mathcal{P}}(X)$. -/
theorem isZZeroIdeal_iff_exists_supportIdeal {I : Ideal C(X, ℝ)} :
    I.IsZZeroIdeal ↔ ∃ P : TopologicalSpace.ClosedSetIdeal X, I = ContinuousMap.supportIdeal P := by
  refine ⟨fun hI ↦ ⟨closedSetIdealOfIdeal I, le_antisymm ?_ ?_⟩, ?_⟩
  · intro f hfI
    rw [ContinuousMap.mem_supportIdeal_iff, mem_closedSetIdealOfIdeal_iff]
    exact ⟨isClosed_closure, f, hfI, Subset.rfl⟩
  · intro f hfP
    rw [ContinuousMap.mem_supportIdeal_iff, mem_closedSetIdealOfIdeal_iff] at hfP
    obtain ⟨_, g, hgI, hsub⟩ := hfP
    have hint : interior g.zeroSet ⊆ interior f.zeroSet := by
      have hcompl : (closure g.zeroSetᶜ)ᶜ ⊆ (closure f.zeroSetᶜ)ᶜ :=
        Set.compl_subset_compl.mpr hsub
      rwa [← interior_compl, ← interior_compl, compl_compl, compl_compl] at hcompl
    exact Ideal.isZZeroIdeal_iff_minimalPrimeInter_le.mp hI g hgI
      (mem_minimalPrimeInter_continuousMap_iff.mpr hint)
  · rintro ⟨P, rfl⟩
    rw [Ideal.isZZeroIdeal_iff_minimalPrimeInter_le]
    intro f hfP g hgPf
    have hint : interior f.zeroSet ⊆ interior g.zeroSet :=
      mem_minimalPrimeInter_continuousMap_iff.mp hgPf
    have hcl : closure g.zeroSetᶜ ⊆ closure f.zeroSetᶜ := by
      have hcompl : (interior g.zeroSet)ᶜ ⊆ (interior f.zeroSet)ᶜ :=
        Set.compl_subset_compl.mpr hint
      rwa [← closure_compl, ← closure_compl] at hcompl
    exact P.subset_mem hfP isClosed_closure hcl

/-- **Theorem 5.2**: a proper ideal $I$ of $C(X, \mathbb{R})$ is a $z^\circ$-ideal
if and only if there exists $\mathcal{P} \in \Omega(X)$ such that $I = C_{\mathcal{P}}(X)$. -/
theorem isZZeroIdeal_iff_exists_supportIdeal_of_ne_top {I : Ideal C(X, ℝ)} (_hI : I ≠ ⊤) :
    I.IsZZeroIdeal ↔ ∃ P : TopologicalSpace.ClosedSetIdeal X, I = ContinuousMap.supportIdeal P :=
  isZZeroIdeal_iff_exists_supportIdeal

/-- **Corollary 5.3**: on a completely regular space $X$, if an ideal $I$ of $C(X, \mathbb{R})$
consists solely of zero divisors, then $I$ is contained in a proper $z^\circ$-ideal of
$C(X, \mathbb{R})$. -/
theorem exists_isZZeroIdeal_ne_top_le_of_subset_zeroDivisors {I : Ideal C(X, ℝ)}
    (hzd : ∀ f ∈ I, f ∈ Ring.zeroDivisors C(X, ℝ)) :
    ∃ J : Ideal C(X, ℝ), J ≠ ⊤ ∧ J.IsZZeroIdeal ∧ I ≤ J := by
  refine ⟨ContinuousMap.supportIdeal (closedSetIdealOfIdeal I), ?_, ?_, ?_⟩
  · intro htop
    have h1 : (1 : C(X, ℝ)) ∈ ContinuousMap.supportIdeal (closedSetIdealOfIdeal I) :=
      htop ▸ Submodule.mem_top
    rw [ContinuousMap.mem_supportIdeal_iff, mem_closedSetIdealOfIdeal_iff] at h1
    obtain ⟨_, f, hfI, huniv⟩ := h1
    have h1coz : (1 : C(X, ℝ)).zeroSetᶜ = Set.univ := by ext x; simp
    rw [h1coz, closure_univ] at huniv
    have hf_int_empty : interior f.zeroSet = ∅ := by
      have hcompl : (closure f.zeroSetᶜ)ᶜ = ∅ :=
        Set.compl_empty_iff.mpr (Set.eq_univ_of_univ_subset huniv)
      rwa [← interior_compl, compl_compl] at hcompl
    obtain ⟨g, hg_ne, hgf⟩ := hzd f hfI
    have hg_coz_ne : g.zeroSetᶜ.Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro hempty
      apply hg_ne
      ext x
      have hx : x ∉ g.zeroSetᶜ := by rw [hempty]; exact Set.notMem_empty x
      simp only [Set.mem_compl_iff, ContinuousMap.mem_zeroSet_iff, not_not] at hx
      exact hx
    have hsub_f : g.zeroSetᶜ ⊆ f.zeroSet := fun x hx ↦ by
      have hx0 := DFunLike.congr_fun hgf x
      simp only [ContinuousMap.mul_apply, ContinuousMap.zero_apply] at hx0
      exact (mul_eq_zero.mp hx0).resolve_right hx
    obtain ⟨x₀, hx₀⟩ := hg_coz_ne
    have hx₀_int : x₀ ∈ interior f.zeroSet :=
      (interior_maximal hsub_f g.isClosed_zeroSet.isOpen_compl) hx₀
    rw [hf_int_empty] at hx₀_int
    exact Set.notMem_empty x₀ hx₀_int
  · exact isZZeroIdeal_iff_exists_supportIdeal.mpr ⟨closedSetIdealOfIdeal I, rfl⟩
  · intro f hfI
    rw [ContinuousMap.mem_supportIdeal_iff, mem_closedSetIdealOfIdeal_iff]
    exact ⟨isClosed_closure, f, hfI, Subset.rfl⟩

end ZZeroIdeals

end Papers.arxiv_1712_09820
