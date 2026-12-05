module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sagarmoy Bag, Sudip Kumar Acharyya, Pritam
   Rooj, Goutam Bhunia, "Some new results on functions in $C(X)$ having their support on ideals
   of closed sets", arXiv:1712.09820v1, https://arxiv.org/abs/1712.09820. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.Compactness.Pseudocompact
public import Mathlib.SetTheory.Cardinal.Aleph
public import Papers.arxiv_1712_09820.Defs
public import Papers.arxiv_1712_09820.NovakTerasaka

/-!
# Products of Locally-$\mathcal{P}$ and Almost Locally-$\mathcal{P}$ Spaces

This module formalizes Section 3 of Sagarmoy Bag, Sudip Kumar Acharyya, Pritam Rooj, and Goutam
Bhunia, *Some new results on functions in $C(X)$ having their support on ideals of closed sets*
(`arXiv:1712.09820v1`), characterizing membership in product closed-set ideals
$\prod_{\alpha \in \Lambda} \mathcal{P}_\alpha$, local-$\mathcal{P}$ and almost
locally-$\mathcal{P}$ product spaces, Mandelker's theorem on pseudocompactness of cozero closures,
locally and almost locally pseudocompact spaces, Novák–Terasaka counterexamples under standard
Lean axioms to the converses of the product pseudocompactness theorems together with sharp repairs,
and separating examples on the one-point Lindelöfication and $\aleph_1$-neighborhood spaces. All
results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1712_09820.mem_closedSetIdealPi_iff`: membership criterion for the product
  closed-set ideal $\prod_{\alpha \in \Lambda} \mathcal{P}_\alpha$.
- `Papers.arxiv_1712_09820.isLocallyIn_closedSetIdealPi_iff`,
  `Papers.arxiv_1712_09820.isAlmostLocallyIn_closedSetIdealPi_iff`: characterizations of when
  $\prod_{\alpha \in \Lambda} X_\alpha$ is locally-$\prod \mathcal{P}_\alpha$ or almost
  locally-$\prod \mathcal{P}_\alpha$.
- `Papers.arxiv_1712_09820.isBoundedSubset_closure_compl_zeroSet_iff_isPseudocompact`:
  Mandelker's equivalence between boundedness and pseudocompactness of $\overline{X \setminus
  Z(f)}$ on completely regular spaces.
- `Papers.arxiv_1712_09820.isLocallyPseudocompact_iff_isLocallyIn_bounded`,
  `Papers.arxiv_1712_09820.isAlmostLocallyPseudocompact_iff_isAlmostLocallyIn_bounded`:
  equivalence of local (resp. almost local) pseudocompactness with local (resp. almost local)
  boundedness on completely regular spaces.
- `Papers.arxiv_1712_09820.isLocallyPseudocompact_and_cofinite_isPseudocompact_of_pi`,
  `Papers.arxiv_1712_09820.isAlmostLocallyPseudocompact_and_cofinite_isPseudocompact_of_pi`:
  forward implications for products of locally (resp. almost locally) pseudocompact spaces.
- `Papers.arxiv_1712_09820.exists_t35_countablyCompact_not_isLocallyPseudocompact_pi`,
  `Papers.arxiv_1712_09820.exists_t35_countablyCompact_not_isAlmostLocallyPseudocompact_pi`:
  Novák–Terasaka counterexamples under standard Lean axioms refuting the converses of the product
  pseudocompactness theorems.
- `Papers.arxiv_1712_09820.isLocallyPseudocompact_pi_iff_of_closedSetIdealPi_bounded_eq`,
  `Papers.arxiv_1712_09820.isAlmostLocallyPseudocompact_pi_iff_of_closedSetIdealPi_bounded_eq`,
  `Papers.arxiv_1712_09820.isLocallyPseudocompact_pi_iff_of_subsingleton_not_compactSpace`,
  `Papers.arxiv_1712_09820.isAlmostLocallyPseudocompact_pi_iff_of_subsingleton_not_compactSpace`:
  sharp repairs of the product pseudocompactness characterizations.
- `Papers.arxiv_1712_09820.isAlmostLocallyIn_compact_onePointLindelof`,
  `Papers.arxiv_1712_09820.not_isLocallyIn_compact_onePointLindelof`,
  `Papers.arxiv_1712_09820.isAlmostLocallyIn_compact_onePointLindelof_real`,
  `Papers.arxiv_1712_09820.not_isLocallyIn_compact_onePointLindelof_real`: almost locally compact
  non-locally compact spaces via one-point Lindelöfications of uncountable discrete spaces.
- `Papers.arxiv_1712_09820.OnePointAlephOne`,
  `Papers.arxiv_1712_09820.closedSetIdealFinite`,
  `Papers.arxiv_1712_09820.closedSetIdealLindelof`,
  `Papers.arxiv_1712_09820.isAlmostLocallyIn_onePointAlephOne`,
  `Papers.arxiv_1712_09820.not_isLocallyIn_onePointAlephOne`: Tychonoff spaces of cardinality
  $> \aleph_1$ with $\le \aleph_1$-co-cardinality neighborhoods that are almost
  locally-$\mathcal{P}$ without being locally-$\mathcal{P}$ for $\mathfrak{F}$, $\mathfrak{B}$,
  and $\mathfrak{L}$.

## Source correspondence

- `main.tex` (`arXiv:1712.09820v1`), Section 3 (lines 123–192):
  - Theorem 3.1: `mem_closedSetIdealPi_iff`.
  - Theorem 3.2: `isLocallyIn_closedSetIdealPi_iff`.
  - Theorem 3.3: `isAlmostLocallyIn_closedSetIdealPi_iff`.
  - Theorem 3.4: `isBoundedSubset_closure_compl_zeroSet_iff_isPseudocompact`.
  - Theorem 3.5: `isLocallyPseudocompact_iff_isLocallyIn_bounded`,
    `isAlmostLocallyPseudocompact_iff_isAlmostLocallyIn_bounded`.
  - Theorem 3.6: `isLocallyPseudocompact_and_cofinite_isPseudocompact_of_pi` (forward implication),
    `exists_t35_countablyCompact_not_isLocallyPseudocompact_pi` (counterexample to converse under
    standard Lean axioms), `isLocallyPseudocompact_pi_iff_of_closedSetIdealPi_bounded_eq` and
    `isLocallyPseudocompact_pi_iff_of_subsingleton_not_compactSpace` (sharp repairs).
  - Unlabelled Theorem 3.7: `isAlmostLocallyPseudocompact_and_cofinite_isPseudocompact_of_pi`
    (forward implication), `exists_t35_countablyCompact_not_isAlmostLocallyPseudocompact_pi`
    (counterexample to converse under standard Lean axioms),
    `isAlmostLocallyPseudocompact_pi_iff_of_closedSetIdealPi_bounded_eq` and
    `isAlmostLocallyPseudocompact_pi_iff_of_subsingleton_not_compactSpace` (sharp repairs).
  - Example 3.8: `isAlmostLocallyIn_compact_onePointLindelof`,
    `not_isLocallyIn_compact_onePointLindelof`, `isAlmostLocallyIn_compact_onePointLindelof_real`,
    `not_isLocallyIn_compact_onePointLindelof_real`.
  - Example 3.9: `OnePointAlephOne`, `closedSetIdealFinite`, `closedSetIdealLindelof`,
    `isAlmostLocallyIn_onePointAlephOne`, `not_isLocallyIn_onePointAlephOne`,
    `isAlmostLocallyIn_onePointAlephOne_alephTwo`, `not_isLocallyIn_onePointAlephOne_alephTwo`.

## Formalization notes

In Theorems 3.6 and 3.7 (`main.tex`, lines 174–180), the ideal $\mathcal{B}(\prod_{\alpha \in
\Lambda} X_\alpha)$ of closed bounded subsets of the product satisfies $\mathcal{B}(\prod_{\alpha
\in \Lambda} X_\alpha) \le \prod_{\alpha \in \Lambda} \mathcal{B}(X_\alpha)$ and can be strictly
smaller in general; accordingly, the forward implications hold while the converses fail under
standard Lean axioms via alternating Novák–Terasaka products, with sharp repaired equivalences
proved here and documented in `README.md`.
-/

public section

namespace Papers.arxiv_1712_09820

open Filter Set Topology
open scoped Cardinal

section ProductClosedSetIdeals

/-- Explicit characterization of the product closed-set ideal
$\prod_{\alpha \in \Lambda} \mathcal{P}_\alpha$: a subset $A \subseteq \prod_{\alpha} X_\alpha$
belongs to `closedSetIdealPi P` if and only if $A$ is closed and contained in a Cartesian product
$\prod_{\alpha} B_\alpha$ with $B_\alpha \in \mathcal{P}_\alpha$ for every $\alpha$. -/
theorem mem_closedSetIdealPi_iff {Λ : Type*} {X : Λ → Type*} [∀ α, TopologicalSpace (X α)]
    {P : ∀ α, TopologicalSpace.ClosedSetIdeal (X α)} {A : Set (∀ α, X α)} :
    A ∈ closedSetIdealPi P ↔
      IsClosed A ∧ ∃ B : ∀ α, Set (X α), (∀ α, B α ∈ P α) ∧ A ⊆ Set.univ.pi B := by
  refine ⟨fun hA ↦ ?_, fun ⟨hAc, B, hB, hsub⟩ ↦
    (closedSetIdealPi P).subset_mem (pi_mem_closedSetIdealPi hB) hAc hsub⟩
  let Q : TopologicalSpace.ClosedSetIdeal (∀ α, X α) :=
    { carrier := {S : Set (∀ α, X α) |
        IsClosed S ∧ ∃ B : ∀ α, Set (X α), (∀ α, B α ∈ P α) ∧ S ⊆ Set.univ.pi B}
      isClosed_of_mem' := fun _ h ↦ h.1
      empty_mem' := ⟨isClosed_empty, fun _ ↦ ∅, fun α ↦ (P α).empty_mem, Set.empty_subset _⟩
      union_mem' := fun {S₁ S₂} h₁ h₂ ↦ by
        obtain ⟨hS₁c, B₁, hB₁, hsub₁⟩ := h₁
        obtain ⟨hS₂c, B₂, hB₂, hsub₂⟩ := h₂
        refine ⟨hS₁c.union hS₂c, fun α ↦ B₁ α ∪ B₂ α,
          fun α ↦ (P α).union_mem (hB₁ α) (hB₂ α), ?_⟩
        rintro x (hx₁ | hx₂) α _
        · exact Or.inl (hsub₁ hx₁ α trivial)
        · exact Or.inr (hsub₂ hx₂ α trivial)
      subset_mem' := fun {S₁ S₂} h₁ hS₂c hsub ↦ by
        obtain ⟨_, B, hB, hsub₁⟩ := h₁
        exact ⟨hS₂c, B, hB, hsub.trans hsub₁⟩ }
  have hle : closedSetIdealPi P ≤ Q := closedSetIdealPi_le_iff.mpr fun B hB ↦
    ⟨isClosed_set_pi fun α _ ↦ (P α).isClosed_of_mem (hB α), B, hB, Subset.rfl⟩
  exact hle hA

private lemma subset_of_univ_pi_subset_univ_pi {Λ : Type*} {X : Λ → Type*}
    {A B : ∀ α, Set (X α)} (hne : ∀ α, (A α).Nonempty)
    (hsub : Set.univ.pi A ⊆ Set.univ.pi B) (α : Λ) : A α ⊆ B α := by
  classical
  choose base hbase using hne
  intro y hy
  have hmem : Function.update base α y ∈ Set.univ.pi A := by
    intro γ _
    by_cases hγα : γ = α
    · subst hγα; simpa using hy
    · simpa [hγα] using hbase γ
  simpa using hsub hmem α trivial

/-- A product space $\prod_{\alpha \in \Lambda} X_\alpha$ of nonempty spaces is locally-$\prod
\mathcal{P}_\alpha$ if and only if each $X_\alpha$ is locally-$\mathcal{P}_\alpha$ and
$X_\alpha \in \mathcal{P}_\alpha$ for all but finitely many $\alpha \in \Lambda$. -/
theorem isLocallyIn_closedSetIdealPi_iff {Λ : Type*} {X : Λ → Type*}
    [∀ α, TopologicalSpace (X α)] [∀ α, Nonempty (X α)]
    {P : ∀ α, TopologicalSpace.ClosedSetIdeal (X α)} :
    TopologicalSpace.IsLocallyIn (closedSetIdealPi P) ↔
      (∀ α, TopologicalSpace.IsLocallyIn (P α)) ∧
        {α : Λ | (Set.univ : Set (X α)) ∉ P α}.Finite := by
  classical
  refine ⟨fun hloc ↦ ?_, fun ⟨hloc, hfin⟩ x ↦ ?_⟩
  · let base : ∀ α, X α := fun α ↦ Classical.arbitrary (X α)
    have hstep : ∀ x : ∀ α, X α, ∃ (I : Finset Λ) (V B : ∀ α, Set (X α)),
        (∀ α, IsOpen (V α)) ∧ (∀ α ∉ I, V α = Set.univ) ∧
        (∀ α, x α ∈ V α) ∧ (∀ α, B α ∈ P α) ∧ ∀ α, closure (V α) ⊆ B α := by
      intro x
      obtain ⟨W, hWo, hxW, hWcl⟩ := hloc x
      obtain ⟨I, U, hU, hUW⟩ := isOpen_pi_iff.mp hWo x hxW
      obtain ⟨_, B, hB, hWB⟩ := mem_closedSetIdealPi_iff.mp hWcl
      let V : ∀ α, Set (X α) := fun α ↦ if α ∈ I then U α else Set.univ
      have hVo : ∀ α, IsOpen (V α) := fun α ↦ by
        by_cases hα : α ∈ I
        · simp only [V, hα, ↓reduceIte]; exact (hU α hα).1
        · simp only [V, hα, ↓reduceIte]; exact isOpen_univ
      have hxV : ∀ α, x α ∈ V α := fun α ↦ by
        by_cases hα : α ∈ I
        · simp only [V, hα, ↓reduceIte]; exact (hU α hα).2
        · simp only [V, hα, ↓reduceIte]; trivial
      have hVW : Set.univ.pi V ⊆ W := fun z hz ↦ hUW fun α hα ↦ by
        simpa [V, Finset.mem_coe.mp hα] using (hz α trivial)
      have hcl_sub : Set.univ.pi (fun α ↦ closure (V α)) ⊆ Set.univ.pi B := by
        rw [← closure_pi_set]
        exact (closure_mono hVW).trans hWB
      exact ⟨I, V, B, hVo, fun α hα ↦ by simp [V, hα], hxV, hB,
        subset_of_univ_pi_subset_univ_pi (fun α ↦ ⟨x α, subset_closure (hxV α)⟩) hcl_sub⟩
    refine ⟨fun β y ↦ ?_, ?_⟩
    · obtain ⟨_, V, B, hVo, _, hxV, hB, hcl⟩ := hstep (Function.update base β y)
      refine ⟨V β, hVo β, by simpa using hxV β, ?_⟩
      exact (P β).subset_mem (hB β) isClosed_closure (hcl β)
    · obtain ⟨I, V, B, _, hVuniv, _, hB, hcl⟩ := hstep base
      refine I.finite_toSet.subset fun α hα ↦ ?_
      by_contra hαI
      have huniv_sub : (Set.univ : Set (X α)) ⊆ B α := by
        calc (Set.univ : Set (X α)) = closure (V α) := by rw [hVuniv α hαI, closure_univ]
          _ ⊆ B α := hcl α
      have hBeq : B α = Set.univ := Set.Subset.antisymm (Set.subset_univ _) huniv_sub
      exact hα (hBeq ▸ hB α)
  · let I : Finset Λ := hfin.toFinset
    choose W hWo hxW hWcl using fun α ↦ hloc α (x α)
    let V : ∀ α, Set (X α) := fun α ↦ if α ∈ I then W α else Set.univ
    have hVo : IsOpen (Set.univ.pi V) := by
      have heq : Set.univ.pi V = Set.pi (I : Set Λ) W := by
        ext z; simp [V]
      rw [heq]
      exact isOpen_set_pi I.finite_toSet fun α _ ↦ hWo α
    refine ⟨Set.univ.pi V, hVo, fun α _ ↦ by by_cases hα : α ∈ I <;> simp [V, hα, hxW α], ?_⟩
    rw [closure_pi_set]
    refine pi_mem_closedSetIdealPi fun α ↦ ?_
    by_cases hα : α ∈ I
    · simpa [V, hα] using hWcl α
    · have huniv : (Set.univ : Set (X α)) ∈ P α := by
        by_contra hnot
        exact hα (hfin.mem_toFinset.mpr hnot)
      simpa [V, hα, closure_univ] using huniv

/-- A product space $\prod_{\alpha \in \Lambda} X_\alpha$ of nonempty spaces is almost
locally-$\prod \mathcal{P}_\alpha$ if and only if each $X_\alpha$ is almost
locally-$\mathcal{P}_\alpha$ and $X_\alpha \in \mathcal{P}_\alpha$ for all but finitely many
$\alpha \in \Lambda$. -/
theorem isAlmostLocallyIn_closedSetIdealPi_iff {Λ : Type*} {X : Λ → Type*}
    [∀ α, TopologicalSpace (X α)] [∀ α, Nonempty (X α)]
    {P : ∀ α, TopologicalSpace.ClosedSetIdeal (X α)} :
    IsAlmostLocallyIn (closedSetIdealPi P) ↔
      (∀ α, IsAlmostLocallyIn (P α)) ∧
        {α : Λ | (Set.univ : Set (X α)) ∉ P α}.Finite := by
  classical
  refine ⟨fun hal ↦ ?_, fun ⟨hal, hfin⟩ U hUo ⟨x, hxU⟩ ↦ ?_⟩
  · let base : ∀ α, X α := fun α ↦ Classical.arbitrary (X α)
    have hstep : ∀ U : Set (∀ α, X α), IsOpen U → U.Nonempty →
        ∃ (I : Finset Λ) (V B : ∀ α, Set (X α)),
          (∀ α, IsOpen (V α)) ∧ (∀ α, (V α).Nonempty) ∧ (∀ α ∉ I, V α = Set.univ) ∧
          Set.univ.pi V ⊆ U ∧ (∀ α, B α ∈ P α) ∧ ∀ α, closure (V α) ⊆ B α := by
      intro U hUo hUne
      obtain ⟨W, hWo, ⟨x, hxW⟩, hWU, hWcl⟩ := hal U hUo hUne
      obtain ⟨I, U', hU', hU'W⟩ := isOpen_pi_iff.mp hWo x hxW
      obtain ⟨_, B, hB, hWB⟩ := mem_closedSetIdealPi_iff.mp hWcl
      let V : ∀ α, Set (X α) := fun α ↦ if α ∈ I then U' α else Set.univ
      have hVo : ∀ α, IsOpen (V α) := fun α ↦ by
        by_cases hα : α ∈ I
        · simp only [V, hα, ↓reduceIte]; exact (hU' α hα).1
        · simp only [V, hα, ↓reduceIte]; exact isOpen_univ
      have hxV : ∀ α, x α ∈ V α := fun α ↦ by
        by_cases hα : α ∈ I
        · simp only [V, hα, ↓reduceIte]; exact (hU' α hα).2
        · simp only [V, hα, ↓reduceIte]; trivial
      have hVW : Set.univ.pi V ⊆ W := fun z hz ↦ hU'W fun α hα ↦ by
        simpa [V, Finset.mem_coe.mp hα] using (hz α trivial)
      have hcl_sub : Set.univ.pi (fun α ↦ closure (V α)) ⊆ Set.univ.pi B := by
        rw [← closure_pi_set]
        exact (closure_mono hVW).trans hWB
      exact ⟨I, V, B, hVo, fun α ↦ ⟨x α, hxV α⟩, fun α hα ↦ by simp [V, hα],
        hVW.trans hWU, hB,
        subset_of_univ_pi_subset_univ_pi (fun α ↦ ⟨x α, subset_closure (hxV α)⟩) hcl_sub⟩
    refine ⟨fun β Uβ hUβo ⟨y₀, hy₀⟩ ↦ ?_, ?_⟩
    · let U : Set (∀ α, X α) := Function.eval β ⁻¹' Uβ
      have hUo : IsOpen U := hUβo.preimage (continuous_apply β)
      have hUne : U.Nonempty := ⟨Function.update base β y₀, by simp [U, hy₀]⟩
      obtain ⟨_, V, B, hVo, hVne, _, hVU, hB, hcl⟩ := hstep U hUo hUne
      refine ⟨V β, hVo β, hVne β, fun y hy ↦ ?_,
        (P β).subset_mem (hB β) isClosed_closure (hcl β)⟩
      choose z hz using hVne
      have hmem : Function.update z β y ∈ Set.univ.pi V := by
        intro γ _
        by_cases hγβ : γ = β
        · subst hγβ; simpa using hy
        · simpa [hγβ] using hz γ
      simpa [U] using hVU hmem
    · obtain ⟨I, V, B, _, _, hVuniv, _, hB, hcl⟩ := hstep Set.univ isOpen_univ Set.univ_nonempty
      refine I.finite_toSet.subset fun α hα ↦ ?_
      by_contra hαI
      have huniv_sub : (Set.univ : Set (X α)) ⊆ B α := by
        calc (Set.univ : Set (X α)) = closure (V α) := by rw [hVuniv α hαI, closure_univ]
          _ ⊆ B α := hcl α
      have hBeq : B α = Set.univ := Set.Subset.antisymm (Set.subset_univ _) huniv_sub
      exact hα (hBeq ▸ hB α)
  · obtain ⟨I₀, U', hU', hU'U⟩ := isOpen_pi_iff.mp hUo x hxU
    let I : Finset Λ := I₀ ∪ hfin.toFinset
    have hex : ∀ α : Λ, ∃ Vα : Set (X α),
        IsOpen Vα ∧ Vα.Nonempty ∧ (∀ hα : α ∈ I₀, Vα ⊆ U' α) ∧
        (α ∉ I → Vα = Set.univ) ∧ closure Vα ∈ P α := by
      intro α
      by_cases hαI : α ∈ I
      · by_cases hα₀ : α ∈ I₀
        · obtain ⟨Vα, hVαo, hVαne, hVαsub, hVαcl⟩ :=
            hal α (U' α) (hU' α hα₀).1 ⟨x α, (hU' α hα₀).2⟩
          exact ⟨Vα, hVαo, hVαne, fun _ ↦ hVαsub, fun hnot ↦ False.elim (hnot hαI), hVαcl⟩
        · obtain ⟨Vα, hVαo, hVαne, _, hVαcl⟩ :=
            hal α Set.univ isOpen_univ Set.univ_nonempty
          exact ⟨Vα, hVαo, hVαne, fun h ↦ False.elim (hα₀ h),
            fun hnot ↦ False.elim (hnot hαI), hVαcl⟩
      · have huniv : (Set.univ : Set (X α)) ∈ P α := by
          by_contra hnot
          exact hαI (Finset.mem_union_right _ (hfin.mem_toFinset.mpr hnot))
        exact ⟨Set.univ, isOpen_univ, Set.univ_nonempty,
          fun h ↦ False.elim (hαI (Finset.mem_union_left _ h)),
          fun _ ↦ rfl, by simpa [closure_univ] using huniv⟩
    choose V hVo hVne hVU' hVuniv hVcl using hex
    have hpi_open : IsOpen (Set.univ.pi V) := by
      have heq : Set.univ.pi V = Set.pi (I : Set Λ) V := by
        ext z
        simp only [Set.mem_pi, Finset.mem_coe]
        refine ⟨fun h α _ ↦ h α trivial, fun h α _ ↦ ?_⟩
        by_cases hα : α ∈ I
        · exact h α hα
        · rw [hVuniv α hα]; trivial
      rw [heq]
      exact isOpen_set_pi I.finite_toSet fun α _ ↦ hVo α
    choose y hy using hVne
    refine ⟨Set.univ.pi V, hpi_open, ⟨y, fun α _ ↦ hy α⟩, ?_, ?_⟩
    · intro z hz
      exact hU'U fun α hα₀ ↦ hVU' α hα₀ (hz α trivial)
    · rw [closure_pi_set]
      exact pi_mem_closedSetIdealPi hVcl

end ProductClosedSetIdeals

section MandelkerAndPseudocompactProducts

/-- **Mandelker's theorem**: on a completely regular space $X$, the closure
$\overline{X \setminus Z(f)}$ of the cozero set of $f \in C(X, \mathbb{R})$ is a bounded subset
of $X$ if and only if it is pseudocompact. -/
theorem isBoundedSubset_closure_compl_zeroSet_iff_isPseudocompact
    {X : Type*} [TopologicalSpace X] [CompletelyRegularSpace X] (f : C(X, ℝ)) :
    TopologicalSpace.IsBoundedSubset (closure f.zeroSetᶜ) ↔
      TopologicalSpace.IsPseudocompact (closure f.zeroSetᶜ) := by
  rw [← ContinuousMap.tsupport_eq_closure_compl_zeroSet]
  exact ContinuousMap.isBoundedSubset_tsupport_iff_isPseudocompact f

/-- A completely regular space is locally pseudocompact if and only if it is locally bounded. -/
theorem isLocallyPseudocompact_iff_isLocallyIn_bounded
    {X : Type*} [TopologicalSpace X] [CompletelyRegularSpace X] :
    TopologicalSpace.IsLocallyPseudocompact X ↔
      TopologicalSpace.IsLocallyIn (TopologicalSpace.ClosedSetIdeal.bounded X) :=
  TopologicalSpace.isLocallyPseudocompact_iff_isLocallyIn_bounded

/-- A completely regular space is almost locally pseudocompact if and only if it is almost locally
bounded. -/
theorem isAlmostLocallyPseudocompact_iff_isAlmostLocallyIn_bounded
    {X : Type*} [TopologicalSpace X] [CompletelyRegularSpace X] :
    IsAlmostLocallyPseudocompact X ↔
      IsAlmostLocallyIn (TopologicalSpace.ClosedSetIdeal.bounded X) := by
  refine ⟨fun h U hUo hUne ↦ ?_, fun h U hUo hUne ↦ ?_⟩
  · obtain ⟨V, hVo, hVne, hVU, hVpc⟩ := h U hUo hUne
    exact ⟨V, hVo, hVne, hVU, isClosed_closure,
      TopologicalSpace.IsBoundedSubset.of_isPseudocompact hVpc⟩
  · obtain ⟨W, hWo, ⟨x, hxW⟩, hWU, _, hWbdd⟩ := h U hUo hUne
    obtain ⟨f₀, hf₀_cont, hfx₀, hf₀_out⟩ :=
      CompletelyRegularSpace.completely_regular x Wᶜ hWo.isClosed_compl (not_not.mpr hxW)
    let f : C(X, ℝ) :=
      ⟨fun y ↦ 1 - (f₀ y : ℝ), continuous_const.sub (continuous_subtype_val.comp hf₀_cont)⟩
    have hVW : f.zeroSetᶜ ⊆ W := fun y hy ↦ by
      by_contra hyW
      have hf1 : f₀ y = 1 := hf₀_out hyW
      exact hy (by change 1 - (f₀ y : ℝ) = 0; simp [hf1])
    refine ⟨f.zeroSetᶜ, f.isClosed_zeroSet.isOpen_compl,
      ⟨x, by change 1 - (f₀ x : ℝ) ≠ 0; rw [hfx₀]; norm_num⟩, hVW.trans hWU, ?_⟩
    exact (isBoundedSubset_closure_compl_zeroSet_iff_isPseudocompact f).mp
      (hWbdd.mono (closure_mono hVW))

private lemma closedSetIdeal_bounded_pi_le_closedSetIdealPi_bounded {Λ : Type*} {X : Λ → Type*}
    [∀ α, TopologicalSpace (X α)] :
    TopologicalSpace.ClosedSetIdeal.bounded (∀ α, X α) ≤
      closedSetIdealPi (fun α ↦ TopologicalSpace.ClosedSetIdeal.bounded (X α)) := by
  intro A hA
  rw [mem_closedSetIdealPi_iff]
  refine ⟨hA.1, fun α ↦ closure (Function.eval α '' A), fun α ↦ ⟨isClosed_closure, fun g ↦ ?_⟩,
    fun x hx α _ ↦ subset_closure ⟨x, hx, rfl⟩⟩
  let g' : C(∀ β, X β, ℝ) := ⟨fun y ↦ g (y α), g.continuous.comp (continuous_apply α)⟩
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ))).mp (hA.2 g')
  refine (Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ))).mpr ⟨R, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have himg : g '' (Function.eval α '' A) ⊆ Metric.closedBall (0 : ℝ) R := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact hR ⟨z, hz, rfl⟩
  exact Metric.isClosed_closedBall.closure_subset_iff.mpr himg
    (image_closure_subset_closure_image g.continuous ⟨y, hy, rfl⟩)

private lemma isLocallyIn_mono {X : Type*} [TopologicalSpace X]
    {P Q : TopologicalSpace.ClosedSetIdeal X} (hPQ : P ≤ Q)
    (h : TopologicalSpace.IsLocallyIn P) : TopologicalSpace.IsLocallyIn Q := fun x ↦ by
  obtain ⟨W, hWo, hxW, hWcl⟩ := h x
  exact ⟨W, hWo, hxW, hPQ hWcl⟩

private lemma isAlmostLocallyIn_mono {X : Type*} [TopologicalSpace X]
    {P Q : TopologicalSpace.ClosedSetIdeal X} (hPQ : P ≤ Q)
    (h : IsAlmostLocallyIn P) : IsAlmostLocallyIn Q := fun U hUo hUne ↦ by
  obtain ⟨V, hVo, hVne, hVU, hVcl⟩ := h U hUo hUne
  exact ⟨V, hVo, hVne, hVU, hPQ hVcl⟩

/-- Forward implication for products of locally pseudocompact spaces: if
$\prod_{\alpha \in \Lambda} X_\alpha$ is locally pseudocompact, then each $X_\alpha$ is locally
pseudocompact and all but finitely many $X_\alpha$ are pseudocompact. -/
theorem isLocallyPseudocompact_and_cofinite_isPseudocompact_of_pi
    {Λ : Type*} {X : Λ → Type*} [∀ α, TopologicalSpace (X α)]
    [∀ α, CompletelyRegularSpace (X α)] [∀ α, Nonempty (X α)]
    (h : TopologicalSpace.IsLocallyPseudocompact (∀ α, X α)) :
    (∀ α, TopologicalSpace.IsLocallyPseudocompact (X α)) ∧
      {α : Λ | ¬ TopologicalSpace.IsPseudocompact (X α)}.Finite := by
  have hloc_pi : TopologicalSpace.IsLocallyIn
      (closedSetIdealPi (fun α ↦ TopologicalSpace.ClosedSetIdeal.bounded (X α))) :=
    isLocallyIn_mono closedSetIdeal_bounded_pi_le_closedSetIdealPi_bounded
      (isLocallyPseudocompact_iff_isLocallyIn_bounded.mp h)
  obtain ⟨hloc, hfin⟩ := isLocallyIn_closedSetIdealPi_iff.mp hloc_pi
  refine ⟨fun α ↦ isLocallyPseudocompact_iff_isLocallyIn_bounded.mpr (hloc α), ?_⟩
  convert hfin using 1
  ext α
  simp [TopologicalSpace.ClosedSetIdeal.mem_bounded_iff, isClosed_univ,
    TopologicalSpace.isBoundedSubset_univ_iff_isPseudocompact]

/-- Forward implication for products of almost locally pseudocompact spaces: if
$\prod_{\alpha \in \Lambda} X_\alpha$ is almost locally pseudocompact, then each $X_\alpha$ is
almost locally pseudocompact and all but finitely many $X_\alpha$ are pseudocompact. -/
theorem isAlmostLocallyPseudocompact_and_cofinite_isPseudocompact_of_pi
    {Λ : Type*} {X : Λ → Type*} [∀ α, TopologicalSpace (X α)]
    [∀ α, CompletelyRegularSpace (X α)] [∀ α, Nonempty (X α)]
    (h : IsAlmostLocallyPseudocompact (∀ α, X α)) :
    (∀ α, IsAlmostLocallyPseudocompact (X α)) ∧
      {α : Λ | ¬ TopologicalSpace.IsPseudocompact (X α)}.Finite := by
  have hal_pi : IsAlmostLocallyIn
      (closedSetIdealPi (fun α ↦ TopologicalSpace.ClosedSetIdeal.bounded (X α))) :=
    isAlmostLocallyIn_mono closedSetIdeal_bounded_pi_le_closedSetIdealPi_bounded
      (isAlmostLocallyPseudocompact_iff_isAlmostLocallyIn_bounded.mp h)
  obtain ⟨hal, hfin⟩ := isAlmostLocallyIn_closedSetIdealPi_iff.mp hal_pi
  refine ⟨fun α ↦ isAlmostLocallyPseudocompact_iff_isAlmostLocallyIn_bounded.mpr (hal α), ?_⟩
  convert hfin using 1
  ext α
  simp [TopologicalSpace.ClosedSetIdeal.mem_bounded_iff, isClosed_univ,
    TopologicalSpace.isBoundedSubset_univ_iff_isPseudocompact]

private lemma isLocallyPseudocompact_of_countablyCompactSpace {X : Type*} [TopologicalSpace X]
    [CountablyCompactSpace X] : TopologicalSpace.IsLocallyPseudocompact X :=
  fun _ ↦ ⟨Set.univ, isOpen_univ, trivial, by
    have _ : CountablyCompactSpace (closure (Set.univ : Set X)) :=
      isCountablyCompact_iff_countablyCompactSpace.mp isClosed_closure.isCountablyCompact
    exact TopologicalSpace.IsPseudocompact.of_countablyCompactSpace⟩

private lemma isAlmostLocallyPseudocompact_of_countablyCompactSpace {X : Type*} [TopologicalSpace X]
    [CountablyCompactSpace X] : IsAlmostLocallyPseudocompact X :=
  fun U hUo hUne ↦ ⟨U, hUo, hUne, Set.Subset.rfl, by
    have _ : CountablyCompactSpace (closure U) :=
      isCountablyCompact_iff_countablyCompactSpace.mp isClosed_closure.isCountablyCompact
    exact TopologicalSpace.IsPseudocompact.of_countablyCompactSpace⟩

private lemma continuous_cast {A B : Type _} {tA : TopologicalSpace A} {tB : TopologicalSpace B}
    (hT : A = B) (ht : HEq tA tB) : @Continuous A B tA tB (cast hT) := by
  subst hT
  cases ht
  exact continuous_id

/-- Novák–Terasaka counterexample under standard Lean axioms refuting the converse of the product
theorem for almost locally pseudocompact spaces: there exists a sequence $(X_k)_{k \in \mathbb{N}}$
of nonempty Tychonoff countably compact (hence pseudocompact, locally pseudocompact, and almost
locally pseudocompact) spaces whose countable product $\prod_{k \in \mathbb{N}} X_k$ is not almost
locally pseudocompact. -/
theorem exists_t35_countablyCompact_not_isAlmostLocallyPseudocompact_pi :
    ∃ (X : ℕ → Type) (_ : ∀ k, TopologicalSpace (X k)),
      (∀ k, Nonempty (X k)) ∧ (∀ k, T35Space (X k)) ∧
      (∀ k, CountablyCompactSpace (X k)) ∧
      (∀ k, TopologicalSpace.IsPseudocompact (X k)) ∧
      (∀ k, TopologicalSpace.IsLocallyPseudocompact (X k)) ∧
      (∀ k, IsAlmostLocallyPseudocompact (X k)) ∧
      ¬ IsAlmostLocallyPseudocompact (∀ k, X k) := by
  obtain ⟨M, N, tM, tN, hT35M, hT35N, hCCM, hCCN, hnotProd⟩ := exists_novakTerasaka_pair
  have hneM : Nonempty M := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hnotProd TopologicalSpace.isPseudocompact_of_isEmpty
  have hneN : Nonempty N := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hnotProd TopologicalSpace.isPseudocompact_of_isEmpty
  let pairSpace : Bool → Σ T : Type, TopologicalSpace T :=
    Bool.rec ⟨N, tN⟩ ⟨M, tM⟩
  let X : ℕ → Type := fun k ↦ (pairSpace (decide (k % 2 = 0))).1
  let instTop : ∀ k, TopologicalSpace (X k) := fun k ↦ (pairSpace (decide (k % 2 = 0))).2
  have hne_b : ∀ b : Bool, Nonempty (pairSpace b).1
    | false => hneN
    | true => hneM
  have hT35_b : ∀ b : Bool, @T35Space (pairSpace b).1 (pairSpace b).2
    | false => hT35N
    | true => hT35M
  have hCC_b : ∀ b : Bool, @CountablyCompactSpace (pairSpace b).1 (pairSpace b).2
    | false => hCCN
    | true => hCCM
  have hne : ∀ k, Nonempty (X k) := fun k ↦ hne_b (decide (k % 2 = 0))
  have hT35 : ∀ k, @T35Space (X k) (instTop k) := fun k ↦ hT35_b (decide (k % 2 = 0))
  have hCC : ∀ k, @CountablyCompactSpace (X k) (instTop k) := fun k ↦ hCC_b (decide (k % 2 = 0))
  have hPC : ∀ k, @TopologicalSpace.IsPseudocompact (X k) (instTop k) := fun k ↦ by
    let _ : TopologicalSpace (X k) := instTop k
    have _ : CountablyCompactSpace (X k) := hCC k
    exact TopologicalSpace.IsPseudocompact.of_countablyCompactSpace
  refine ⟨X, instTop, hne, hT35, hCC, hPC,
    fun k ↦ by
      let _ : TopologicalSpace (X k) := instTop k
      have _ : CountablyCompactSpace (X k) := hCC k
      exact isLocallyPseudocompact_of_countablyCompactSpace,
    fun k ↦ by
      let _ : TopologicalSpace (X k) := instTop k
      have _ : CountablyCompactSpace (X k) := hCC k
      exact isAlmostLocallyPseudocompact_of_countablyCompactSpace, ?_⟩
  let _ : ∀ k, TopologicalSpace (X k) := instTop
  intro hal
  obtain ⟨V, hVo, ⟨x₀, hx₀V⟩, _, hVpc⟩ := hal Set.univ isOpen_univ Set.univ_nonempty
  obtain ⟨I, U, hU, hUV⟩ := isOpen_pi_iff.mp hVo x₀ hx₀V
  let N₀ : ℕ := I.sup id + 1
  let m₀ : ℕ := N₀
  have hM_eq : X (2 * m₀) = M := by simp [X, pairSpace]
  have hN_eq : X (2 * m₀ + 1) = N := by simp [X, pairSpace]
  have htM_eq : HEq (instTop (2 * m₀)) tM := by
    have h2m : decide ((2 * m₀) % 2 = 0) = true := by simp
    change HEq (pairSpace (decide ((2 * m₀) % 2 = 0))).2 tM
    rw [h2m]
  have htN_eq : HEq (instTop (2 * m₀ + 1)) tN := by
    have h2m1 : decide ((2 * m₀ + 1) % 2 = 0) = false := by simp
    change HEq (pairSpace (decide ((2 * m₀ + 1) % 2 = 0))).2 tN
    rw [h2m1]
  let ι : M × N → ∀ k, X k := fun p k ↦
    if h0 : k = 2 * m₀ then h0 ▸ cast hM_eq.symm p.1
    else if h1 : k = 2 * m₀ + 1 then h1 ▸ cast hN_eq.symm p.2
    else x₀ k
  have hι_cont : Continuous ι := by
    refine continuous_pi fun k ↦ ?_
    by_cases h0 : k = 2 * m₀
    · subst h0
      have heq : (fun p : M × N ↦ ι p (2 * m₀)) = fun p ↦ cast hM_eq.symm p.1 := by
        ext p; simp [ι]
      rw [heq]
      exact (continuous_cast hM_eq.symm htM_eq.symm).comp continuous_fst
    · by_cases h1 : k = 2 * m₀ + 1
      · subst h1
        have heq : (fun p : M × N ↦ ι p (2 * m₀ + 1)) = fun p ↦ cast hN_eq.symm p.2 := by
          ext p; simp [ι]
        rw [heq]
        exact (continuous_cast hN_eq.symm htN_eq.symm).comp continuous_snd
      · have heq : (fun p : M × N ↦ ι p k) = fun _ ↦ x₀ k := by
          ext p; simp [ι, h0, h1]
        rw [heq]
        exact continuous_const
  have hι_mem : ∀ p : M × N, ι p ∈ closure V := fun p ↦ subset_closure (hUV fun k hkI ↦ by
    have hk_lt : k < N₀ := Nat.lt_succ_of_le (Finset.le_sup (f := id) hkI)
    have h0 : k ≠ 2 * m₀ := by omega
    have h1 : k ≠ 2 * m₀ + 1 := by omega
    simpa [ι, h0, h1] using (hU k hkI).2)
  have hprod_pc : TopologicalSpace.IsPseudocompact (M × N) := by
    rw [TopologicalSpace.isPseudocompact_iff]
    intro g
    let g' : C(∀ k, X k, ℝ) := ⟨fun f ↦
      g (cast hM_eq (f (2 * m₀)), cast hN_eq (f (2 * m₀ + 1))),
      g.continuous.comp
        (((continuous_cast hM_eq htM_eq).comp (continuous_apply (2 * m₀))).prodMk
          ((continuous_cast hN_eq htN_eq).comp (continuous_apply (2 * m₀ + 1))))⟩
    have hsub : Set.range g ⊆ g' '' closure V := by
      rintro _ ⟨p, rfl⟩
      refine ⟨ι p, hι_mem p, ?_⟩
      simp [g', ι]
    exact (TopologicalSpace.IsBoundedSubset.of_isPseudocompact hVpc g').subset hsub
  exact hnotProd hprod_pc

/-- Novák–Terasaka counterexample under standard Lean axioms refuting the converse of the product
theorem for locally pseudocompact spaces: there exists a sequence $(X_k)_{k \in \mathbb{N}}$ of
nonempty Tychonoff countably compact (hence pseudocompact, locally pseudocompact, and almost
locally pseudocompact) spaces whose countable product $\prod_{k \in \mathbb{N}} X_k$ is not locally
pseudocompact. -/
theorem exists_t35_countablyCompact_not_isLocallyPseudocompact_pi :
    ∃ (X : ℕ → Type) (_ : ∀ k, TopologicalSpace (X k)),
      (∀ k, Nonempty (X k)) ∧ (∀ k, T35Space (X k)) ∧
      (∀ k, CountablyCompactSpace (X k)) ∧
      (∀ k, TopologicalSpace.IsPseudocompact (X k)) ∧
      (∀ k, TopologicalSpace.IsLocallyPseudocompact (X k)) ∧
      (∀ k, IsAlmostLocallyPseudocompact (X k)) ∧
      ¬ TopologicalSpace.IsLocallyPseudocompact (∀ k, X k) := by
  obtain ⟨X, instTop, hne, hT35, hCC, hPC, hloc, hal, hnot_al⟩ :=
    exists_t35_countablyCompact_not_isAlmostLocallyPseudocompact_pi
  refine ⟨X, instTop, hne, hT35, hCC, hPC, hloc, hal, fun hloc_pi ↦ hnot_al ?_⟩
  let _ : ∀ k, TopologicalSpace (X k) := instTop
  have _ : ∀ k, CompletelyRegularSpace (X k) := fun k ↦ (hT35 k).toCompletelyRegularSpace
  exact isAlmostLocallyPseudocompact_iff_isAlmostLocallyIn_bounded.mpr
    (isAlmostLocallyIn_of_isLocallyIn
      (isLocallyPseudocompact_iff_isLocallyIn_bounded.mp hloc_pi))

/-- Sharp repair for locally pseudocompact products when the product of the bounded closed-set
ideals coincides with the bounded closed-set ideal of the product space. -/
theorem isLocallyPseudocompact_pi_iff_of_closedSetIdealPi_bounded_eq
    {Λ : Type*} {X : Λ → Type*} [∀ α, TopologicalSpace (X α)]
    [∀ α, CompletelyRegularSpace (X α)] [∀ α, Nonempty (X α)]
    (h_eq : closedSetIdealPi (fun α ↦ TopologicalSpace.ClosedSetIdeal.bounded (X α)) =
      TopologicalSpace.ClosedSetIdeal.bounded (∀ α, X α)) :
    TopologicalSpace.IsLocallyPseudocompact (∀ α, X α) ↔
      (∀ α, TopologicalSpace.IsLocallyPseudocompact (X α)) ∧
        {α : Λ | ¬ TopologicalSpace.IsPseudocompact (X α)}.Finite := by
  rw [isLocallyPseudocompact_iff_isLocallyIn_bounded, ← h_eq, isLocallyIn_closedSetIdealPi_iff]
  refine and_congr (forall_congr' fun α ↦ isLocallyPseudocompact_iff_isLocallyIn_bounded.symm) ?_
  refine iff_of_eq (congrArg Set.Finite (Set.ext fun α ↦ ?_))
  simp [TopologicalSpace.ClosedSetIdeal.mem_bounded_iff, isClosed_univ,
    TopologicalSpace.isBoundedSubset_univ_iff_isPseudocompact]

/-- Sharp repair for almost locally pseudocompact products when the product of the bounded
closed-set ideals coincides with the bounded closed-set ideal of the product space. -/
theorem isAlmostLocallyPseudocompact_pi_iff_of_closedSetIdealPi_bounded_eq
    {Λ : Type*} {X : Λ → Type*} [∀ α, TopologicalSpace (X α)]
    [∀ α, CompletelyRegularSpace (X α)] [∀ α, Nonempty (X α)]
    (h_eq : closedSetIdealPi (fun α ↦ TopologicalSpace.ClosedSetIdeal.bounded (X α)) =
      TopologicalSpace.ClosedSetIdeal.bounded (∀ α, X α)) :
    IsAlmostLocallyPseudocompact (∀ α, X α) ↔
      (∀ α, IsAlmostLocallyPseudocompact (X α)) ∧
        {α : Λ | ¬ TopologicalSpace.IsPseudocompact (X α)}.Finite := by
  rw [isAlmostLocallyPseudocompact_iff_isAlmostLocallyIn_bounded, ← h_eq,
    isAlmostLocallyIn_closedSetIdealPi_iff]
  refine and_congr
    (forall_congr' fun α ↦ isAlmostLocallyPseudocompact_iff_isAlmostLocallyIn_bounded.symm) ?_
  refine iff_of_eq (congrArg Set.Finite (Set.ext fun α ↦ ?_))
  simp [TopologicalSpace.ClosedSetIdeal.mem_bounded_iff, isClosed_univ,
    TopologicalSpace.isBoundedSubset_univ_iff_isPseudocompact]

private lemma isPseudocompact_prod_of_compactSpace {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [hX : TopologicalSpace.IsPseudocompact X] [CompactSpace Y] :
    TopologicalSpace.IsPseudocompact (X × Y) := by
  by_cases hY : Nonempty Y
  · rw [TopologicalSpace.isPseudocompact_iff]
    intro f
    have hex_max : ∀ x : X, ∃ y₀ : Y, ∀ y : Y, |f (x, y)| ≤ |f (x, y₀)| := fun x ↦ by
      obtain ⟨y₀, _, hy₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
        (f.continuous.comp (continuous_const.prodMk continuous_id)).abs.continuousOn
      exact ⟨y₀, fun y ↦ hy₀ trivial⟩
    choose yMax hyMax using hex_max
    let gFun : X → ℝ := fun x ↦ |f (x, yMax x)|
    have hg_cont : Continuous gFun := by
      rw [continuous_iff_continuousAt]
      intro x₀
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      have hcov : ∀ y : Y, ∃ U ∈ 𝓝 x₀, ∃ V ∈ 𝓝 y,
          ∀ p ∈ U ×ˢ V, dist |f p| |f (x₀, y)| < ε / 2 := fun y ↦ by
        have hcont_at : ContinuousAt (fun p : X × Y ↦ |f p|) (x₀, y) :=
          f.continuous.abs.continuousAt
        have hmem : {p : X × Y | dist |f p| |f (x₀, y)| < ε / 2} ∈ 𝓝 (x₀, y) :=
          Metric.tendsto_nhds.mp hcont_at (ε / 2) (half_pos hε)
        rw [nhds_prod_eq] at hmem
        obtain ⟨U, hU, V, hV, hsub⟩ := Filter.mem_prod_iff.mp hmem
        exact ⟨U, hU, V, hV, fun p hp ↦ hsub hp⟩
      choose U hU V hV hdist using hcov
      obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover V fun y _ ↦ hV y
      refine Filter.mem_of_superset
        (Filter.biInter_mem t.finite_toSet |>.mpr fun y _ ↦ hU y) fun x hxU ↦ ?_
      obtain ⟨y₁, hy₁t, hy₁V⟩ := Set.mem_iUnion₂.mp (ht.2 (Set.mem_univ (yMax x)))
      obtain ⟨y₂, hy₂t, hy₂V⟩ := Set.mem_iUnion₂.mp (ht.2 (Set.mem_univ (yMax x₀)))
      have hd₁ := hdist y₁ (x, yMax x) ⟨Set.mem_iInter₂.mp hxU y₁ hy₁t, hy₁V⟩
      have hd₂ := hdist y₂ (x, yMax x₀) ⟨Set.mem_iInter₂.mp hxU y₂ hy₂t, hy₂V⟩
      have hd₂' := hdist y₂ (x₀, yMax x₀) ⟨mem_of_mem_nhds (hU y₂), hy₂V⟩
      dsimp only
      rw [Set.mem_ofPred_eq]
      rw [Real.dist_eq] at hd₁ hd₂ hd₂' ⊢
      have h1 : gFun x < gFun x₀ + ε := by
        dsimp only [gFun]
        linarith [(abs_sub_lt_iff.mp hd₁).1, hyMax x₀ y₁]
      have h2 : gFun x₀ < gFun x + ε := by
        dsimp only [gFun]
        linarith [(abs_sub_lt_iff.mp hd₂).2, (abs_sub_lt_iff.mp hd₂').1, hyMax x (yMax x₀)]
      rw [abs_sub_lt_iff]
      constructor <;> linarith
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ))).mp
      (hX.isBounded_range ⟨gFun, hg_cont⟩)
    refine (Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ))).mpr ⟨max R 0, ?_⟩
    rintro _ ⟨⟨x, y⟩, rfl⟩
    have hgx : dist (gFun x) 0 ≤ R := Metric.mem_closedBall.mp (hR ⟨x, rfl⟩)
    dsimp only [gFun] at hgx
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (abs_nonneg _)] at hgx
    exact (hyMax x y).trans (hgx.trans (le_max_left R 0))
  · rw [not_nonempty_iff] at hY
    exact TopologicalSpace.isPseudocompact_of_isEmpty

private noncomputable def piSplitHomeomorph {Λ : Type*} {X : Λ → Type*}
    [∀ α, TopologicalSpace (X α)] (α₀ : Λ) :
    (∀ α, X α) ≃ₜ X α₀ × (∀ α : {α : Λ // α ≠ α₀}, X α.1) where
  toFun f := (f α₀, fun α ↦ f α.1)
  invFun p α :=
    let _ := Classical.decEq Λ
    if h : α = α₀ then h ▸ p.1 else p.2 ⟨α, h⟩
  left_inv f := by
    classical
    ext α
    by_cases h : α = α₀
    · subst h; simp
    · simp [h]
  right_inv p := by
    classical
    refine Prod.ext (by simp) (funext fun α ↦ ?_)
    dsimp only
    split_ifs with h
    · exact False.elim (α.2 h)
    · rfl
  continuous_toFun := (continuous_apply α₀).prodMk (continuous_pi fun α ↦ continuous_apply α.1)
  continuous_invFun := by
    classical
    refine continuous_pi fun α ↦ ?_
    by_cases h : α = α₀
    · subst h; simpa using continuous_fst
    · convert (continuous_apply (⟨α, h⟩ : {β : Λ // β ≠ α₀})).comp continuous_snd using 1
      ext p
      split_ifs
      rfl

/-- Sharp repair for locally pseudocompact products when at most one factor fails to be compact. -/
theorem isLocallyPseudocompact_pi_iff_of_subsingleton_not_compactSpace
    {Λ : Type*} {X : Λ → Type*} [∀ α, TopologicalSpace (X α)]
    [∀ α, CompletelyRegularSpace (X α)] [∀ α, Nonempty (X α)]
    (hsub : Subsingleton {α : Λ // ¬ CompactSpace (X α)}) :
    TopologicalSpace.IsLocallyPseudocompact (∀ α, X α) ↔
      (∀ α, TopologicalSpace.IsLocallyPseudocompact (X α)) ∧
        {α : Λ | ¬ TopologicalSpace.IsPseudocompact (X α)}.Finite := by
  refine ⟨isLocallyPseudocompact_and_cofinite_isPseudocompact_of_pi, fun ⟨hloc, _⟩ ↦ ?_⟩
  by_cases hex : ∃ α₀ : Λ, ¬ CompactSpace (X α₀)
  · obtain ⟨α₀, hnc₀⟩ := hex
    have hcomp_other : ∀ α : {α : Λ // α ≠ α₀}, CompactSpace (X α.1) := fun α ↦ by
      by_contra hnc
      exact α.2 (congrArg Subtype.val (hsub.elim ⟨α.1, hnc⟩ ⟨α₀, hnc₀⟩))
    let e := piSplitHomeomorph (X := X) α₀
    intro x
    obtain ⟨W₀, hW₀o, hxW₀, hW₀pc⟩ := hloc α₀ (x α₀)
    let W : Set (∀ α, X α) := e ⁻¹' (W₀ ×ˢ Set.univ)
    refine ⟨W, (hW₀o.prod isOpen_univ).preimage e.continuous,
      by simp [W, e, piSplitHomeomorph, hxW₀], ?_⟩
    have hcl : closure W = e ⁻¹' (closure W₀ ×ˢ Set.univ) := by
      rw [← closure_univ, ← closure_prod_eq]
      exact (e.preimage_closure (W₀ ×ˢ Set.univ)).symm
    have hecl : closure W ≃ₜ closure W₀ × (∀ α : {α : Λ // α ≠ α₀}, X α.1) :=
      (e.subtype (p := fun z ↦ z ∈ closure W)
        (q := fun p ↦ p ∈ closure W₀ ×ˢ (Set.univ : Set _)) fun z ↦ by
          rw [hcl]; rfl).trans
        ((Homeomorph.Set.prod (closure W₀) (Set.univ : Set _)).trans
          ((Homeomorph.refl _).prodCongr (Homeomorph.Set.univ _)))
    have _ : TopologicalSpace.IsPseudocompact (closure W₀) := hW₀pc
    exact (hecl.isPseudocompact_iff).mpr isPseudocompact_prod_of_compactSpace
  · push Not at hex
    have _ : ∀ α, CompactSpace (X α) := hex
    exact isLocallyPseudocompact_of_countablyCompactSpace

/-- Sharp repair for almost locally pseudocompact products when at most one factor fails to be
compact. -/
theorem isAlmostLocallyPseudocompact_pi_iff_of_subsingleton_not_compactSpace
    {Λ : Type*} {X : Λ → Type*} [∀ α, TopologicalSpace (X α)]
    [∀ α, CompletelyRegularSpace (X α)] [∀ α, Nonempty (X α)]
    (hsub : Subsingleton {α : Λ // ¬ CompactSpace (X α)}) :
    IsAlmostLocallyPseudocompact (∀ α, X α) ↔
      (∀ α, IsAlmostLocallyPseudocompact (X α)) ∧
        {α : Λ | ¬ TopologicalSpace.IsPseudocompact (X α)}.Finite := by
  refine ⟨isAlmostLocallyPseudocompact_and_cofinite_isPseudocompact_of_pi, fun ⟨hal, _⟩ ↦ ?_⟩
  by_cases hex : ∃ α₀ : Λ, ¬ CompactSpace (X α₀)
  · obtain ⟨α₀, hnc₀⟩ := hex
    have hcomp_other : ∀ α : {α : Λ // α ≠ α₀}, CompactSpace (X α.1) := fun α ↦ by
      by_contra hnc
      exact α.2 (congrArg Subtype.val (hsub.elim ⟨α.1, hnc⟩ ⟨α₀, hnc₀⟩))
    let e := piSplitHomeomorph (X := X) α₀
    intro U hUo ⟨x, hxU⟩
    have heUo : IsOpen (e '' U) := e.isOpenMap U hUo
    obtain ⟨U₀, U₁, hU₀o, hU₁o, hxU₀, hxU₁, hU₀₁⟩ :=
      isOpen_prod_iff.mp heUo (e x).1 (e x).2 ⟨x, hxU, rfl⟩
    obtain ⟨V₀, hV₀o, hV₀ne, hV₀U₀, hV₀pc⟩ := hal α₀ U₀ hU₀o ⟨(e x).1, hxU₀⟩
    let V : Set (∀ α, X α) := e ⁻¹' (V₀ ×ˢ U₁)
    refine ⟨V, (hV₀o.prod hU₁o).preimage e.continuous, ?_, ?_, ?_⟩
    · obtain ⟨v₀, hv₀⟩ := hV₀ne
      exact ⟨e.symm (v₀, (e x).2), by simp [V, hv₀, hxU₁]⟩
    · intro z hzV
      obtain ⟨w, hwU, hwe⟩ := hU₀₁ ⟨hV₀U₀ hzV.1, hzV.2⟩
      exact e.injective hwe ▸ hwU
    · have hcl : closure V = e ⁻¹' (closure V₀ ×ˢ closure U₁) := by
        rw [← closure_prod_eq]
        exact (e.preimage_closure (V₀ ×ˢ U₁)).symm
      have hecl : closure V ≃ₜ closure V₀ × closure U₁ :=
        (e.subtype (p := fun z ↦ z ∈ closure V)
          (q := fun p ↦ p ∈ closure V₀ ×ˢ closure U₁) fun z ↦ by
            rw [hcl]; rfl).trans
          (Homeomorph.Set.prod (closure V₀) (closure U₁))
      have _ : TopologicalSpace.IsPseudocompact (closure V₀) := hV₀pc
      have _ : CompactSpace (closure U₁) := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
      exact (hecl.isPseudocompact_iff).mpr isPseudocompact_prod_of_compactSpace
  · push Not at hex
    have _ : ∀ α, CompactSpace (X α) := hex
    exact isAlmostLocallyPseudocompact_of_countablyCompactSpace

end MandelkerAndPseudocompactProducts

section Examples

/-- For any uncountable type $D$, the one-point Lindelöfication `OnePointLindelof D` is almost
locally compact. -/
theorem isAlmostLocallyIn_compact_onePointLindelof {D : Type*}
    (hD : ¬ (Set.univ : Set D).Countable) :
    IsAlmostLocallyIn
      (TopologicalSpace.ClosedSetIdeal.compact (TopologicalSpace.OnePointLindelof D)) := by
  intro U hUo ⟨x, hxU⟩
  by_cases hex : ∃ d : D, TopologicalSpace.OnePointLindelof.some d ∈ U
  · obtain ⟨d, hdU⟩ := hex
    have hclopen := TopologicalSpace.OnePointLindelof.isClopen_singleton_some d
    refine ⟨{TopologicalSpace.OnePointLindelof.some d}, hclopen.isOpen,
      Set.singleton_nonempty _, Set.singleton_subset_iff.mpr hdU, ?_⟩
    rw [hclopen.isClosed.closure_eq]
    exact ⟨hclopen.isClosed, isCompact_singleton⟩
  · push Not at hex
    have hxeq : x = TopologicalSpace.OnePointLindelof.infty := by
      cases x with
      | none => rfl
      | some d => exact False.elim (hex d hxU)
    have hUeq : U = {TopologicalSpace.OnePointLindelof.infty} := by
      ext y
      cases y with
      | none =>
        refine ⟨fun _ ↦ rfl, fun _ ↦ ?_⟩
        change TopologicalSpace.OnePointLindelof.infty ∈ U
        rw [← hxeq]
        exact hxU
      | some d =>
        exact ⟨fun hd ↦ False.elim (hex d hd),
          fun hd ↦ False.elim (TopologicalSpace.OnePointLindelof.some_ne_infty d hd)⟩
    exact False.elim
      (TopologicalSpace.OnePointLindelof.not_isOpen_singleton_infty_of_not_countable hD
        (hUeq ▸ hUo))

/-- For any uncountable type $D$, the one-point Lindelöfication `OnePointLindelof D` is not
locally compact. -/
theorem not_isLocallyIn_compact_onePointLindelof {D : Type*}
    (hD : ¬ (Set.univ : Set D).Countable) :
    ¬ TopologicalSpace.IsLocallyIn
      (TopologicalSpace.ClosedSetIdeal.compact (TopologicalSpace.OnePointLindelof D)) := by
  intro hloc
  obtain ⟨W, hWo, hinfW, _, hWc⟩ := hloc TopologicalSpace.OnePointLindelof.infty
  have hcount_out : {d : D | TopologicalSpace.OnePointLindelof.some d ∉ W}.Countable :=
    (TopologicalSpace.OnePointLindelof.isOpen_iff.mp hWo) hinfW
  let S : Set D := {d : D | TopologicalSpace.OnePointLindelof.some d ∈ W}
  have hS_inf : S.Infinite := by
    intro hS_fin
    have huniv_eq : (Set.univ : Set D) =
        S ∪ {d : D | TopologicalSpace.OnePointLindelof.some d ∉ W} := by
      ext d; simp [S, em]
    exact hD (huniv_eq ▸ hS_fin.countable.union hcount_out)
  let g : ℕ → D := fun n ↦ (Set.Infinite.natEmbedding S hS_inf n).1
  have hg_mem : ∀ n, g n ∈ S := fun n ↦ (Set.Infinite.natEmbedding S hS_inf n).2
  have hg_inj : Function.Injective g := fun m n hmn ↦
    (Set.Infinite.natEmbedding S hS_inf).injective (Subtype.ext hmn)
  let R : Set (TopologicalSpace.OnePointLindelof D) :=
    Set.range fun n : ℕ ↦ TopologicalSpace.OnePointLindelof.some (g n)
  have hR_closed : IsClosed R := by
    rw [← isOpen_compl_iff, TopologicalSpace.OnePointLindelof.isOpen_iff]
    intro _
    refine (Set.countable_range g).mono fun d hd ↦ ?_
    simp only [Set.mem_compl_iff, not_not, R, Set.mem_range,
      TopologicalSpace.OnePointLindelof.some_inj] at hd
    exact hd
  let U : Option ℕ → Set (TopologicalSpace.OnePointLindelof D) := fun i ↦
    match i with
    | none => Rᶜ
    | Option.some n => {TopologicalSpace.OnePointLindelof.some (g n)}
  have hUo : ∀ i, IsOpen (U i) := fun i ↦ by
    cases i with
    | none => exact hR_closed.isOpen_compl
    | some n => exact (TopologicalSpace.OnePointLindelof.isClopen_singleton_some (g n)).isOpen
  have hcov : closure W ⊆ ⋃ i, U i := fun y _ ↦ by
    by_cases hyR : y ∈ R
    · obtain ⟨n, rfl⟩ := hyR
      exact Set.mem_iUnion.mpr ⟨Option.some n, rfl⟩
    · exact Set.mem_iUnion.mpr ⟨none, hyR⟩
  obtain ⟨F, hF⟩ := hWc.elim_finite_subcover U hUo hcov
  let N : ℕ := (F.biUnion fun i ↦ match i with | none => ∅ | Option.some n => {n}).sup id + 1
  have hgN_mem : TopologicalSpace.OnePointLindelof.some (g N) ∈ closure W :=
    subset_closure (hg_mem N)
  obtain ⟨i, hiF, hi_mem⟩ := Set.mem_iUnion₂.mp (hF hgN_mem)
  cases i with
  | none => exact hi_mem ⟨N, rfl⟩
  | some n =>
    have hNn : N = n := hg_inj (TopologicalSpace.OnePointLindelof.some_inj.mp hi_mem)
    have hle : n ≤ (F.biUnion fun j ↦ match j with | none => ∅ | Option.some m => {m}).sup id :=
      Finset.le_sup (f := id)
        (Finset.mem_biUnion.mpr ⟨Option.some n, hiF, Finset.mem_singleton_self n⟩)
    omega

/-- Specialization of the one-point Lindelöfication example to $D = \mathbb{R}$: `OnePointLindelof
ℝ` is almost locally compact. -/
theorem isAlmostLocallyIn_compact_onePointLindelof_real :
    IsAlmostLocallyIn
      (TopologicalSpace.ClosedSetIdeal.compact (TopologicalSpace.OnePointLindelof ℝ)) :=
  isAlmostLocallyIn_compact_onePointLindelof Cardinal.not_countable_real

/-- Specialization of the one-point Lindelöfication example to $D = \mathbb{R}$: `OnePointLindelof
ℝ` is not locally compact. -/
theorem not_isLocallyIn_compact_onePointLindelof_real :
    ¬ TopologicalSpace.IsLocallyIn
      (TopologicalSpace.ClosedSetIdeal.compact (TopologicalSpace.OnePointLindelof ℝ)) :=
  not_isLocallyIn_compact_onePointLindelof Cardinal.not_countable_real

/-- The one-point $\aleph_1$-neighborhood extension of a type $D$, underlyingly `Option D`, in
which every point `some d` is isolated and open neighborhoods of `infty` have complement of
cardinality at most $\aleph_1$ in $D$. -/
@[expose] def OnePointAlephOne (D : Type*) : Type _ := Option D

namespace OnePointAlephOne

variable {D : Type*}

/-- The distinguished non-isolated point $\infty$ in `OnePointAlephOne D`. -/
@[expose] def infty : OnePointAlephOne D := Option.none

/-- Definitional unfolding of `OnePointAlephOne.infty`. -/
lemma infty_def : (infty : OnePointAlephOne D) = Option.none := rfl

/-- Inclusion of an isolated point $d \in D$ into `OnePointAlephOne D`. -/
@[expose] def some (d : D) : OnePointAlephOne D := Option.some d

/-- Definitional unfolding of `OnePointAlephOne.some`. -/
lemma some_def (d : D) : (some d : OnePointAlephOne D) = Option.some d := rfl

/-- Every point of `OnePointAlephOne D` is either `infty` or `some d` for some $d \in D$. -/
theorem eq_infty_or_exists_some (x : OnePointAlephOne D) :
    x = infty ∨ ∃ d : D, x = some d := by
  cases x with
  | none => exact Or.inl rfl
  | some d => exact Or.inr ⟨d, rfl⟩

/-- Injectivity of `OnePointAlephOne.some`. -/
@[simp, grind =] lemma some_inj {d₁ d₂ : D} : some d₁ = some d₂ ↔ d₁ = d₂ := Option.some_inj

/-- Every included point `some d` is distinct from `infty`. -/
@[simp] lemma some_ne_infty (d : D) : some d ≠ infty := nofun

/-- `infty` is distinct from every included point `some d`. -/
@[simp] lemma infty_ne_some (d : D) : infty ≠ some d := nofun

/-- Topology on `OnePointAlephOne D`: $U$ is open iff $\infty \in U$ implies
$\#\{d \in D \mid \mathrm{some}\, d \notin U\} \le \aleph_1$. -/
instance instTopologicalSpace : TopologicalSpace (OnePointAlephOne D) where
  IsOpen U := infty ∈ U → #{d : D | some d ∉ U} ≤ Cardinal.aleph 1
  isOpen_univ _ := by simp
  isOpen_inter U V hU hV hUV := by
    have hsub : {d : D | some d ∉ U ∩ V} ⊆ {d : D | some d ∉ U} ∪ {d : D | some d ∉ V} := by
      intro d hd
      by_cases hdU : some d ∈ U
      · exact Or.inr fun hdV ↦ hd ⟨hdU, hdV⟩
      · exact Or.inl hdU
    calc #{d : D | some d ∉ U ∩ V}
        ≤ #({d : D | some d ∉ U} ∪ {d : D | some d ∉ V} : Set D) :=
          Cardinal.mk_le_mk_of_subset hsub
      _ ≤ #{d : D | some d ∉ U} + #{d : D | some d ∉ V} := Cardinal.mk_union_le _ _
      _ ≤ Cardinal.aleph 1 + Cardinal.aleph 1 := add_le_add (hU hUV.1) (hV hUV.2)
      _ = Cardinal.aleph 1 := by rw [Cardinal.aleph_add_aleph, max_self]
  isOpen_sUnion S hS := by
    rintro ⟨U, hUS, hinfU⟩
    have hsub : {d : D | some d ∉ ⋃₀ S} ⊆ {d : D | some d ∉ U} :=
      fun d hd hdU ↦ hd (Set.mem_sUnion.mpr ⟨U, hUS, hdU⟩)
    exact (Cardinal.mk_le_mk_of_subset hsub).trans (hS U hUS hinfU)

/-- Openness characterization for subsets of `OnePointAlephOne D`. -/
@[grind =]
theorem isOpen_iff {U : Set (OnePointAlephOne D)} :
    IsOpen U ↔ (infty ∈ U → #{d : D | some d ∉ U} ≤ Cardinal.aleph 1) := Iff.rfl

/-- Every singleton `{some d}` ($d \in D$) is clopen in `OnePointAlephOne D`. -/
theorem isClopen_singleton_some (d : D) :
    IsClopen ({some d} : Set (OnePointAlephOne D)) := by
  refine ⟨?_, by rw [isOpen_iff]; intro h; cases h⟩
  rw [← isOpen_compl_iff, isOpen_iff]
  intro _
  have heq : {d' : D | some d' ∉ ({some d} : Set (OnePointAlephOne D))ᶜ} = {d} := by
    ext d'; simp
  rw [heq, Cardinal.mk_singleton]
  exact Cardinal.one_le_aleph0.trans (Cardinal.aleph0_le_aleph 1)

/-- Every open neighborhood of `infty` in `OnePointAlephOne D` is clopen. -/
theorem isClopen_of_isOpen_of_infty_mem {U : Set (OnePointAlephOne D)} (hUo : IsOpen U)
    (hinf : infty ∈ U) : IsClopen U :=
  ⟨by rw [← isOpen_compl_iff, isOpen_iff]; intro h; exact False.elim (h hinf), hUo⟩

/-- `OnePointAlephOne D` is a $T_1$ space for every type $D$. -/
instance instT1Space : T1Space (OnePointAlephOne D) where
  t1 x := by
    rcases eq_infty_or_exists_some x with rfl | ⟨d, rfl⟩
    · rw [← isOpen_compl_iff, isOpen_iff]; intro h; exact False.elim (h rfl)
    · exact (isClopen_singleton_some d).isClosed

/-- `OnePointAlephOne D` is completely regular for every type $D$. -/
instance instCompletelyRegularSpace : CompletelyRegularSpace (OnePointAlephOne D) where
  completely_regular x K hK hxK := by
    classical
    obtain ⟨W, hWc, hxW, hWK⟩ :
        ∃ W : Set (OnePointAlephOne D), IsClopen W ∧ x ∈ W ∧ Disjoint W K := by
      rcases eq_infty_or_exists_some x with rfl | ⟨d, rfl⟩
      · exact ⟨Kᶜ, isClopen_of_isOpen_of_infty_mem hK.isOpen_compl hxK, hxK, disjoint_compl_left⟩
      · exact ⟨{some d}, isClopen_singleton_some d, rfl, Set.disjoint_singleton_left.mpr hxK⟩
    let f : OnePointAlephOne D → unitInterval := fun y ↦ if y ∈ W then 0 else 1
    have hf_cont : Continuous f := by
      rw [continuous_def]
      intro U _
      by_cases h0 : (0 : unitInterval) ∈ U <;> by_cases h1 : (1 : unitInterval) ∈ U
      · convert isOpen_univ
        ext y
        simp only [Set.mem_preimage, Set.mem_univ, iff_true, f]
        split_ifs <;> assumption
      · convert hWc.isOpen
        ext y
        simp only [Set.mem_preimage, f]
        split_ifs with hy <;> simp [hy, h0, h1]
      · convert hWc.isClosed.isOpen_compl
        ext y
        simp only [Set.mem_preimage, Set.mem_compl_iff, f]
        split_ifs with hy <;> simp [hy, h0, h1]
      · convert isOpen_empty
        ext y
        simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false, f]
        split_ifs <;> assumption
    exact ⟨f, hf_cont, by simp [f, hxW], fun y hyK ↦ by simp [f, Set.disjoint_right.mp hWK hyK]⟩

/-- `OnePointAlephOne D` is a Tychonoff ($T_{3\frac{1}{2}}$) space for every type $D$. -/
instance instT35Space : T35Space (OnePointAlephOne D) where

end OnePointAlephOne

/-- The ideal $\mathfrak{F}$ of all finite closed subsets of a topological space $X$. -/
@[expose] def closedSetIdealFinite (X : Type*) [TopologicalSpace X] :
    TopologicalSpace.ClosedSetIdeal X where
  carrier := {A : Set X | IsClosed A ∧ A.Finite}
  isClosed_of_mem' _ h := h.1
  empty_mem' := ⟨isClosed_empty, Set.finite_empty⟩
  union_mem' _ _ hA hB := ⟨hA.1.union hB.1, hA.2.union hB.2⟩
  subset_mem' _ _ hA hB hBA := ⟨hB, hA.2.subset hBA⟩

/-- Definitional unfolding of `closedSetIdealFinite`. -/
lemma closedSetIdealFinite_def (X : Type*) [TopologicalSpace X] :
    (closedSetIdealFinite X : Set (Set X)) = {A : Set X | IsClosed A ∧ A.Finite} := rfl

/-- Membership characterization for `closedSetIdealFinite`. -/
@[simp]
theorem mem_closedSetIdealFinite_iff {X : Type*} [TopologicalSpace X] {A : Set X} :
    A ∈ closedSetIdealFinite X ↔ IsClosed A ∧ A.Finite := Iff.rfl

/-- The ideal $\mathfrak{L}$ of all closed Lindelöf subsets of a topological space $X$. -/
@[expose] def closedSetIdealLindelof (X : Type*) [TopologicalSpace X] :
    TopologicalSpace.ClosedSetIdeal X where
  carrier := {A : Set X | IsClosed A ∧ IsLindelof A}
  isClosed_of_mem' _ h := h.1
  empty_mem' := ⟨isClosed_empty, isLindelof_empty⟩
  union_mem' _ _ hA hB := ⟨hA.1.union hB.1, hA.2.union hB.2⟩
  subset_mem' _ _ hA hB hBA := ⟨hB, hA.2.of_isClosed_subset hB hBA⟩

/-- Definitional unfolding of `closedSetIdealLindelof`. -/
lemma closedSetIdealLindelof_def (X : Type*) [TopologicalSpace X] :
    (closedSetIdealLindelof X : Set (Set X)) = {A : Set X | IsClosed A ∧ IsLindelof A} := rfl

/-- Membership characterization for `closedSetIdealLindelof`. -/
@[simp]
theorem mem_closedSetIdealLindelof_iff {X : Type*} [TopologicalSpace X] {A : Set X} :
    A ∈ closedSetIdealLindelof X ↔ IsClosed A ∧ IsLindelof A := Iff.rfl

private lemma closedSetIdealFinite_le_bounded (X : Type*) [TopologicalSpace X] :
    closedSetIdealFinite X ≤ TopologicalSpace.ClosedSetIdeal.bounded X :=
  fun _ hA ↦ ⟨hA.1, TopologicalSpace.IsBoundedSubset.of_isCompact hA.2.isCompact⟩

private lemma closedSetIdealFinite_le_lindelof (X : Type*) [TopologicalSpace X] :
    closedSetIdealFinite X ≤ closedSetIdealLindelof X :=
  fun _ hA ↦ ⟨hA.1, hA.2.countable.isLindelof⟩

/-- For any type $D$ with $\#D > \aleph_1$, `OnePointAlephOne D` is almost locally-$\mathcal{P}$
for each of the ideals of finite closed sets $\mathfrak{F}$, bounded closed sets $\mathfrak{B}$,
and Lindelöf closed sets $\mathfrak{L}$. -/
theorem isAlmostLocallyIn_onePointAlephOne {D : Type*} (hD : Cardinal.aleph 1 < #D) :
    IsAlmostLocallyIn (closedSetIdealFinite (OnePointAlephOne D)) ∧
      IsAlmostLocallyIn (TopologicalSpace.ClosedSetIdeal.bounded (OnePointAlephOne D)) ∧
      IsAlmostLocallyIn (closedSetIdealLindelof (OnePointAlephOne D)) := by
  have hal_fin : IsAlmostLocallyIn (closedSetIdealFinite (OnePointAlephOne D)) := by
    intro U hUo ⟨x, hxU⟩
    by_cases hex : ∃ d : D, OnePointAlephOne.some d ∈ U
    · obtain ⟨d, hdU⟩ := hex
      have hclopen := OnePointAlephOne.isClopen_singleton_some d
      refine ⟨{OnePointAlephOne.some d}, hclopen.isOpen,
        Set.singleton_nonempty _, Set.singleton_subset_iff.mpr hdU, ?_⟩
      rw [hclopen.isClosed.closure_eq]
      exact ⟨hclopen.isClosed, Set.finite_singleton _⟩
    · push Not at hex
      have hUeq : U = {OnePointAlephOne.infty} := by
        ext y
        rcases OnePointAlephOne.eq_infty_or_exists_some y with rfl | ⟨d, rfl⟩
        · rcases OnePointAlephOne.eq_infty_or_exists_some x with rfl | ⟨d, rfl⟩
          · simpa using hxU
          · exact False.elim (hex d hxU)
        · simp [hex d]
      have hle := (OnePointAlephOne.isOpen_iff.mp (hUeq ▸ hUo)) (Set.mem_singleton _)
      have heq_univ : {d : D | OnePointAlephOne.some d ∉ ({OnePointAlephOne.infty} :
          Set (OnePointAlephOne D))} = Set.univ := by ext d; simp
      rw [heq_univ, Cardinal.mk_univ] at hle
      exact False.elim ((not_le.mpr hD) hle)
  exact ⟨hal_fin,
    isAlmostLocallyIn_mono (closedSetIdealFinite_le_bounded _) hal_fin,
    isAlmostLocallyIn_mono (closedSetIdealFinite_le_lindelof _) hal_fin⟩

/-- For any type $D$ with $\#D > \aleph_1$, `OnePointAlephOne D` fails to be locally-$\mathcal{P}$
for each of the ideals of finite closed sets $\mathfrak{F}$, bounded closed sets $\mathfrak{B}$,
and Lindelöf closed sets $\mathfrak{L}$. -/
theorem not_isLocallyIn_onePointAlephOne {D : Type*} (hD : Cardinal.aleph 1 < #D) :
    ¬ TopologicalSpace.IsLocallyIn (closedSetIdealFinite (OnePointAlephOne D)) ∧
      ¬ TopologicalSpace.IsLocallyIn
        (TopologicalSpace.ClosedSetIdeal.bounded (OnePointAlephOne D)) ∧
      ¬ TopologicalSpace.IsLocallyIn (closedSetIdealLindelof (OnePointAlephOne D)) := by
  have hS_uncountable : ∀ W : Set (OnePointAlephOne D),
      IsOpen W → OnePointAlephOne.infty ∈ W →
      ¬ {d : D | OnePointAlephOne.some d ∈ W}.Countable := by
    intro W hWo hinfW hSc
    have hout : #{d : D | OnePointAlephOne.some d ∉ W} ≤ Cardinal.aleph 1 :=
      (OnePointAlephOne.isOpen_iff.mp hWo) hinfW
    have huniv : (Set.univ : Set D) =
        {d : D | OnePointAlephOne.some d ∈ W} ∪ {d : D | OnePointAlephOne.some d ∉ W} := by
      ext d; simp [em]
    have hle : #D ≤ Cardinal.aleph 1 := by
      calc #D = #(Set.univ : Set D) := (Cardinal.mk_univ).symm
        _ ≤ #{d : D | OnePointAlephOne.some d ∈ W} + #{d : D | OnePointAlephOne.some d ∉ W} := by
          rw [huniv]; exact Cardinal.mk_union_le _ _
        _ ≤ Cardinal.aleph 1 + Cardinal.aleph 1 :=
          add_le_add ((Cardinal.le_aleph0_iff_set_countable.mpr hSc).trans
            (Cardinal.aleph0_le_aleph 1)) hout
        _ = Cardinal.aleph 1 := by rw [Cardinal.aleph_add_aleph, max_self]
    exact (not_le.mpr hD) hle
  refine ⟨?_, ?_, ?_⟩
  · intro hloc
    obtain ⟨W, hWo, hinfW, _, hWfin⟩ := hloc OnePointAlephOne.infty
    have hcl := (OnePointAlephOne.isClopen_of_isOpen_of_infty_mem hWo hinfW).isClosed.closure_eq
    rw [hcl] at hWfin
    have hSfin : {d : D | OnePointAlephOne.some d ∈ W}.Finite :=
      hWfin.preimage fun _ _ _ _ h ↦ OnePointAlephOne.some_inj.mp h
    exact hS_uncountable W hWo hinfW hSfin.countable
  · intro hloc
    obtain ⟨W, hWo, hinfW, _, hWbdd⟩ := hloc OnePointAlephOne.infty
    have hcl := (OnePointAlephOne.isClopen_of_isOpen_of_infty_mem hWo hinfW).isClosed.closure_eq
    rw [hcl] at hWbdd
    have hSinf : {d : D | OnePointAlephOne.some d ∈ W}.Infinite :=
      fun hfin ↦ hS_uncountable W hWo hinfW hfin.countable
    let a : ℕ → D := fun n ↦ (Set.Infinite.natEmbedding _ hSinf n).1
    have ha_mem : ∀ n, a n ∈ {d : D | OnePointAlephOne.some d ∈ W} :=
      fun n ↦ (Set.Infinite.natEmbedding _ hSinf n).2
    have ha_inj : Function.Injective a := fun m n hmn ↦
      (Set.Infinite.natEmbedding _ hSinf).injective (Subtype.ext hmn)
    classical
    let gFun : OnePointAlephOne D → ℝ := fun x ↦
      match x with
      | Option.none => 0
      | Option.some d => if h : ∃ n : ℕ, a n = d then (Nat.find h : ℝ) else 0
    have hg_cont : Continuous gFun := by
      rw [continuous_iff_continuousAt]
      intro x
      rcases OnePointAlephOne.eq_infty_or_exists_some x with rfl | ⟨d, rfl⟩
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        let U₀ : Set (OnePointAlephOne D) :=
          (OnePointAlephOne.some '' Set.range a)ᶜ
        have hU₀o : IsOpen U₀ := by
          rw [OnePointAlephOne.isOpen_iff]
          intro _
          have hsub : {d : D | OnePointAlephOne.some d ∉ U₀} ⊆ Set.range a := by
            intro d hd
            simp only [U₀, Set.mem_compl_iff, not_not, Set.mem_image,
              OnePointAlephOne.some_inj, exists_eq_right] at hd
            exact hd
          exact (Cardinal.mk_le_mk_of_subset hsub).trans
            ((Cardinal.le_aleph0_iff_set_countable.mpr (Set.countable_range a)).trans
              (Cardinal.aleph0_le_aleph 1))
        filter_upwards [hU₀o.mem_nhds
          (show OnePointAlephOne.infty ∈ U₀ by simp [U₀])] with y hy
        rcases OnePointAlephOne.eq_infty_or_exists_some y with rfl | ⟨d, rfl⟩
        · rfl
        · have hd_not : ¬ ∃ n : ℕ, a n = d := fun ⟨n, hn⟩ ↦ hy ⟨d, ⟨n, hn⟩, rfl⟩
          simp [gFun, OnePointAlephOne.some_def, hd_not]
      · refine (continuousAt_const (y := gFun (OnePointAlephOne.some d))).congr ?_
        filter_upwards [(OnePointAlephOne.isClopen_singleton_some d).isOpen.mem_nhds rfl] with y hy
        rw [Set.mem_singleton_iff.mp hy]
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ))).mp
      (hWbdd ⟨gFun, hg_cont⟩)
    obtain ⟨N, hN⟩ := exists_nat_gt (max R 0)
    have hgN : gFun (OnePointAlephOne.some (a N)) = (N : ℝ) := by
      have hex : ∃ n : ℕ, a n = a N := ⟨N, rfl⟩
      have hval : gFun (OnePointAlephOne.some (a N)) = (Nat.find hex : ℝ) := by
        dsimp only [gFun, OnePointAlephOne.some_def]
        split_ifs
        rfl
      rw [hval, Nat.cast_inj]
      exact ha_inj (Nat.find_spec hex)
    have hle : dist (N : ℝ) 0 ≤ R :=
      Metric.mem_closedBall.mp (hR ⟨OnePointAlephOne.some (a N), ha_mem N, hgN⟩)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Nat.cast_nonneg N)] at hle
    linarith [le_max_left R 0]
  · intro hloc
    obtain ⟨W, hWo, hinfW, _, hWlind⟩ := hloc OnePointAlephOne.infty
    have hcl := (OnePointAlephOne.isClopen_of_isOpen_of_infty_mem hWo hinfW).isClosed.closure_eq
    rw [hcl] at hWlind
    let S : Set D := {d : D | OnePointAlephOne.some d ∈ W}
    have hS_lt : ℵ₀ < #S := not_le.mp (mt Cardinal.le_aleph0_iff_set_countable.mp
      (hS_uncountable W hWo hinfW))
    have hS_ge : Cardinal.aleph 1 ≤ #S := Cardinal.aleph_one_le_iff.mpr hS_lt
    obtain ⟨T, hTS, hTcard⟩ := Cardinal.le_mk_iff_exists_subset.mp hS_ge
    let U₀ : Set (OnePointAlephOne D) := (OnePointAlephOne.some '' T)ᶜ
    have hU₀o : IsOpen U₀ := by
      rw [OnePointAlephOne.isOpen_iff]
      intro _
      have heq : {d : D | OnePointAlephOne.some d ∉ U₀} = T := by
        ext d
        simp [U₀]
      rw [heq, hTcard]
    let V : OnePointAlephOne D → Set (OnePointAlephOne D) := fun y ↦
      match y with
      | Option.none => U₀
      | Option.some d => {OnePointAlephOne.some d}
    have hVnhds : ∀ y ∈ W, V y ∈ 𝓝 y := fun y _ ↦ by
      rcases OnePointAlephOne.eq_infty_or_exists_some y with rfl | ⟨d, rfl⟩
      · exact hU₀o.mem_nhds (show OnePointAlephOne.infty ∈ U₀ by simp [U₀])
      · exact (OnePointAlephOne.isClopen_singleton_some d).isOpen.mem_nhds rfl
    obtain ⟨t, ht_count, _, htcov⟩ := hWlind.elim_nhds_subcover V hVnhds
    have hT_sub : T ⊆ OnePointAlephOne.some ⁻¹' t := fun d hdT ↦ by
      have hdW : OnePointAlephOne.some d ∈ W := hTS hdT
      obtain ⟨y, hyt, hyV⟩ := Set.mem_iUnion₂.mp (htcov hdW)
      rcases OnePointAlephOne.eq_infty_or_exists_some y with rfl | ⟨d', rfl⟩
      · exact False.elim (hyV ⟨d, hdT, rfl⟩)
      · have hdd' : d = d' := OnePointAlephOne.some_inj.mp hyV
        subst hdd'
        exact hyt
    have hT_count : T.Countable :=
      (ht_count.preimage fun _ _ h ↦ OnePointAlephOne.some_inj.mp h).mono hT_sub
    have hT_le : #T ≤ ℵ₀ := Cardinal.le_aleph0_iff_set_countable.mpr hT_count
    rw [hTcard] at hT_le
    exact (not_le.mpr Cardinal.aleph0_lt_aleph_one) hT_le

/-- Concrete specialization of Example 3.9 to $D = \aleph_2$: `OnePointAlephOne (Cardinal.aleph.{0}
2).ord.ToType` is almost locally-$\mathcal{P}$ for $\mathfrak{F}$, $\mathfrak{B}$, and
$\mathfrak{L}$. -/
theorem isAlmostLocallyIn_onePointAlephOne_alephTwo :
    IsAlmostLocallyIn
      (closedSetIdealFinite (OnePointAlephOne (Cardinal.aleph.{0} 2).ord.ToType)) ∧
      IsAlmostLocallyIn
        (TopologicalSpace.ClosedSetIdeal.bounded
          (OnePointAlephOne (Cardinal.aleph.{0} 2).ord.ToType)) ∧
      IsAlmostLocallyIn
        (closedSetIdealLindelof (OnePointAlephOne (Cardinal.aleph.{0} 2).ord.ToType)) := by
  apply isAlmostLocallyIn_onePointAlephOne.{0}
  rw [Cardinal.mk_toType, Cardinal.card_ord]
  exact Cardinal.aleph_lt_aleph.mpr (by norm_num)

/-- Concrete specialization of Example 3.9 to $D = \aleph_2$: `OnePointAlephOne (Cardinal.aleph.{0}
2).ord.ToType` is not locally-$\mathcal{P}$ for $\mathfrak{F}$, $\mathfrak{B}$, and
$\mathfrak{L}$. -/
theorem not_isLocallyIn_onePointAlephOne_alephTwo :
    ¬ TopologicalSpace.IsLocallyIn
      (closedSetIdealFinite (OnePointAlephOne (Cardinal.aleph.{0} 2).ord.ToType)) ∧
      ¬ TopologicalSpace.IsLocallyIn
        (TopologicalSpace.ClosedSetIdeal.bounded
          (OnePointAlephOne (Cardinal.aleph.{0} 2).ord.ToType)) ∧
      ¬ TopologicalSpace.IsLocallyIn
        (closedSetIdealLindelof (OnePointAlephOne (Cardinal.aleph.{0} 2).ord.ToType)) := by
  apply not_isLocallyIn_onePointAlephOne.{0}
  rw [Cardinal.mk_toType, Cardinal.card_ord]
  exact Cardinal.aleph_lt_aleph.mpr (by norm_num)

end Examples

end Papers.arxiv_1712_09820
