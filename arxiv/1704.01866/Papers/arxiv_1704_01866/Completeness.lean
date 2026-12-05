module

public import Papers.arxiv_1704_01866.Logic
public import PaperLib.Logic.Intuitionistic.Kripke
public import Mathlib.Order.Zorn

import Mathlib.Data.Finset.Basic

/-!
# Natural Deduction, Strong Completeness, and the $\lor$-Free Fragment $\mathsf{InqI}^-$
(Sections 4.4–4.5)

Complete formalization of Sections 4.4 and 4.5 of Ciardelli, Iemhoff, and Yang
(*Questions and dependency in intuitionistic logic*, `arXiv:1704.01866v1`):

- Natural deduction proof system $\vdash_{\mathsf{InqI}}$ (`Papers.arxiv_1704_01866.Provable`) with
  all inference rules of Figure 2 except $\mathsf{DNE}$: conjunction $(\land\mathsf{i},
  \land\mathsf{e}_1, \land\mathsf{e}_2)$, implication $(\to\mathsf{i}, \to\mathsf{e})$, inquisitive
  disjunction $(\lori\mathsf{i}_1, \lori\mathsf{i}_2, \lori\mathsf{e})$, standard disjunction
  $(\lor\mathsf{i}_1, \lor\mathsf{i}_2, \lor\mathsf{e}$ restricted to standard conclusions,
  $\lor\mathsf{a}, \lor\mathsf{c}, \lor\mathsf{d}, \lor\mathsf{r})$, falsum $(\bot\mathsf{e})$,
  and split $(\mathsf{S})$ for standard antecedents.
- Soundness (`Provable.entails`), compactness (`Provable.exists_finset_subset`), embedding of
  intuitionistic propositional logic (`Provable.of_intProvable`), provable inquisitive normal form
  (`Provable.provable_equiv_bigLori_resolutions`), single-formula specification lemma
  (`Provable.exists_mem_resolutions_not_provable`), traceable deduction failure
  (`Provable.traceable_deduction_failure`, proved for arbitrary atom types via Zorn's lemma), and
  strong completeness (`Provable.strong_completeness`, `Provable.entails_iff_provable`).
- Natural deduction proof system $\vdash_{\mathsf{InqI}^-}$
  (`Papers.arxiv_1704_01866.LorFreeProvable`) for the $\lor$-free fragment $\mathsf{InqI}^-$,
  dropping all $\lor$-rules from $\vdash_{\mathsf{InqI}}$, with soundness and strong completeness
  (`LorFreeProvable.lorFree_soundness_and_completeness`) plus the failure of uniform substitution
  witness (`not_closed_uniform_subst_lorFree`).

## Main declarations

- `Papers.arxiv_1704_01866.Provable`, `Papers.arxiv_1704_01866.ProvEquiv`,
  `Papers.arxiv_1704_01866.Provable.mono`, `Papers.arxiv_1704_01866.Provable.cut`,
  `Papers.arxiv_1704_01866.Provable.exists_finset_subset`,
  `Papers.arxiv_1704_01866.Provable.entails`, `Papers.arxiv_1704_01866.Provable.of_intProvable`:
  natural deduction system for $\mathsf{InqI}$ and soundness.
- `Papers.arxiv_1704_01866.Provable.provable_equiv_bigLori_resolutions`,
  `Papers.arxiv_1704_01866.Provable.exists_mem_resolutions_not_provable`,
  `Papers.arxiv_1704_01866.Provable.traceable_deduction_failure`,
  `Papers.arxiv_1704_01866.Provable.strong_completeness`,
  `Papers.arxiv_1704_01866.Provable.entails_iff_provable`: Section 4.4 normal form and strong
  completeness.
- `Papers.arxiv_1704_01866.LorFreeProvable`, `Papers.arxiv_1704_01866.LorFreeProvable.entails`,
  `Papers.arxiv_1704_01866.LorFreeProvable.provable_equiv_bigLori_resolutions`,
  `Papers.arxiv_1704_01866.LorFreeProvable.lorFree_soundness_and_completeness`,
  `Papers.arxiv_1704_01866.not_closed_uniform_subst_lorFree`: Section 4.5 $\lor$-free fragment
  $\mathsf{InqI}^-$.

## Source correspondence

Corresponds to `QDilL_arXiv.tex` (`arXiv:1704.01866v1`), Sections 4.4–4.5 (lines 1860–1952):
- Section 4.4 (lines 1866–1925): `Provable`, `ProvEquiv` (Definition 4.16), `Provable.entails`
  (Proposition 4.17), `Provable.provable_equiv_bigLori_resolutions` (Lemma 4.18),
  `Provable.exists_mem_resolutions_not_provable` (Lemma 4.19),
  `Provable.traceable_deduction_failure` (Lemma 4.20), `Provable.strong_completeness`
  (Theorem 4.21).
- Section 4.5 (lines 1934–1951): `LorFreeProvable`,
  `LorFreeProvable.lorFree_soundness_and_completeness` (Theorem 4.22),
  `not_closed_uniform_subst_lorFree` (line 1936).
-/

@[expose] public section

universe u v

namespace Papers.arxiv_1704_01866
section NaturalDeduction
variable {P : Type u}

/-! ### Shared Zorn Traceable-Deduction-Failure Helper -/

/-- Abstract traceable-deduction-failure lemma via Zorn's lemma for any monotonic, compact
derivability relation `D` satisfying the single-formula resolution specification property. -/
private theorem zorn_traceable_failure
    {D : Set (Formula P) → Formula P → Prop}
    (hmono : ∀ {Φ Ψ : Set (Formula P)} {φ}, D Φ φ → Φ ⊆ Ψ → D Ψ φ)
    (hcomp : ∀ {Φ : Set (Formula P)} {φ},
      D Φ φ → ∃ s : Finset (Formula P), (s : Set (Formula P)) ⊆ Φ ∧ D (s : Set (Formula P)) φ)
    {Φ : Set (Formula P)} {ψ : Formula P}
    (hspec : ∀ {Δ : Set (Formula P)} {θ : Formula P}, θ ∈ Φ →
      ¬ D (insert θ Δ) ψ → ∃ α ∈ θ.resolutions, ¬ D (insert α Δ) ψ)
    (hnot : ¬ D Φ ψ) :
    ∃ Γ : Set (Formula P),
      (∀ γ ∈ Γ, γ.IsStandard) ∧
      (∀ γ ∈ Γ, ∃ φ ∈ Φ, γ ∈ φ.resolutions) ∧
      (∀ φ ∈ Φ, ∃ α ∈ φ.resolutions, α ∈ Γ) ∧
      ¬ D Γ ψ := by
  classical
  let Cond (G : Set (Formula P × Formula P)) : Prop :=
    (∀ p ∈ G, p.1 ∈ Φ ∧ p.2 ∈ p.1.resolutions) ∧
    (∀ p₁ ∈ G, ∀ p₂ ∈ G, p₁.1 = p₂.1 → p₁.2 = p₂.2) ∧
    ¬ D ((Prod.snd '' G) ∪ (Φ \ (Prod.fst '' G))) ψ
  have hchain : ∀ C ⊆ {G | Cond G}, IsChain (· ⊆ ·) C →
      ∃ ub ∈ {G | Cond G}, ∀ G ∈ C, G ⊆ ub := by
    intro C hC hch
    refine ⟨⋃₀ C, ⟨?_, ?_, ?_⟩, fun G hG ↦ Set.subset_sUnion_of_mem hG⟩
    · rintro p ⟨G, hGC, hpG⟩; exact (hC hGC).1 p hpG
    · rintro p₁ ⟨G₁, hG₁, hp₁⟩ p₂ ⟨G₂, hG₂, hp₂⟩ heq
      rcases hch.total hG₁ hG₂ with h12 | h21
      · exact (hC hG₂).2.1 p₁ (h12 hp₁) p₂ hp₂ heq
      · exact (hC hG₁).2.1 p₁ hp₁ p₂ (h21 hp₂) heq
    · intro hprov
      obtain ⟨s, hs, hps⟩ := hcomp hprov
      have hfin : ∃ G₀ : Set (Formula P × Formula P), (G₀ ∈ C ∨ G₀ = ∅) ∧
          ∀ x ∈ (s : Set (Formula P)), x ∈ (Prod.snd '' G₀) ∪ (Φ \ (Prod.fst '' ⋃₀ C)) := by
        clear hps
        induction s using Finset.induction_on with
        | empty =>
          exact ⟨∅, Or.inr rfl, fun _ h ↦ (Finset.notMem_empty _ (Finset.mem_coe.mp h)).elim⟩
        | @insert a t _ iht =>
          have htsub : (t : Set (Formula P)) ⊆
              (Prod.snd '' ⋃₀ C) ∪ (Φ \ (Prod.fst '' ⋃₀ C)) :=
            (Finset.coe_subset.mpr (Finset.subset_insert a t)).trans hs
          obtain ⟨G₁, hG₁, htG₁⟩ := iht htsub
          rcases hs (Finset.mem_coe.mpr (Finset.mem_insert_self a t)) with
            ⟨p, ⟨G₂, hG₂, hpG₂⟩, rfl⟩ | ha₂
          · rcases hG₁ with hG₁C | rfl
            · rcases hch.total hG₁C hG₂ with h12 | h21
              · refine ⟨G₂, Or.inl hG₂, fun x hx ↦ ?_⟩
                rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxt
                · exact Or.inl ⟨p, hpG₂, rfl⟩
                · exact (htG₁ x (Finset.mem_coe.mpr hxt)).elim
                    (fun h ↦ Or.inl (Set.image_mono h12 h)) Or.inr
              · refine ⟨G₁, Or.inl hG₁C, fun x hx ↦ ?_⟩
                rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxt
                · exact Or.inl ⟨p, h21 hpG₂, rfl⟩
                · exact htG₁ x (Finset.mem_coe.mpr hxt)
            · refine ⟨G₂, Or.inl hG₂, fun x hx ↦ ?_⟩
              rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxt
              · exact Or.inl ⟨p, hpG₂, rfl⟩
              · exact (htG₁ x (Finset.mem_coe.mpr hxt)).elim (fun h ↦ by simp at h) Or.inr
          · refine ⟨G₁, hG₁, fun x hx ↦ ?_⟩
            rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxt
            · exact Or.inr ha₂
            · exact htG₁ x (Finset.mem_coe.mpr hxt)
      obtain ⟨G₀, hG₀, hsG₀⟩ := hfin
      rcases hG₀ with hG₀C | rfl
      · refine (hC hG₀C).2.2 (hmono hps fun x hx ↦ ?_)
        exact (hsG₀ x hx).elim Or.inl fun ⟨hxΦ, hxNot⟩ ↦
          Or.inr ⟨hxΦ, fun hm ↦ hxNot (Set.image_mono (Set.subset_sUnion_of_mem hG₀C) hm)⟩
      · refine hnot (hmono hps fun x hx ↦ ?_)
        rcases hsG₀ x hx with h | ⟨hxΦ, _⟩
        · simp at h
        · exact hxΦ
  obtain ⟨M, hMCond, hMmax⟩ := zorn_subset {G | Cond G} hchain
  have hdom_all : ∀ φ ∈ Φ, φ ∈ Prod.fst '' M := by
    intro φ hφ
    by_contra hdom
    have heq_set : insert φ ((Prod.snd '' M) ∪ (Φ \ (Prod.fst '' (insert (φ, φ) M)))) =
        (Prod.snd '' M) ∪ (Φ \ (Prod.fst '' M)) := by
      ext x
      simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_sdiff, Set.image_insert_eq]
      constructor
      · rintro (rfl | hx | ⟨hxΦ, hxnot⟩)
        · exact Or.inr ⟨hφ, hdom⟩
        · exact Or.inl hx
        · exact Or.inr ⟨hxΦ, fun h ↦ hxnot (Or.inr h)⟩
      · rintro (hx | ⟨hxΦ, hxnot⟩)
        · exact Or.inr (Or.inl hx)
        · by_cases hxf : x = φ
          · exact Or.inl hxf
          · exact Or.inr (Or.inr ⟨hxΦ, fun h ↦ h.elim hxf hxnot⟩)
    have hnot' : ¬ D (insert φ ((Prod.snd '' M) ∪ (Φ \ (Prod.fst '' (insert (φ, φ) M))))) ψ := by
      rw [heq_set]; exact hMCond.2.2
    obtain ⟨α, hα, hnotα⟩ := hspec hφ hnot'
    let M' := insert (φ, α) M
    have hM'Cond : Cond M' := by
      refine ⟨?_, ?_, ?_⟩
      · rintro p hp
        rcases Set.mem_insert_iff.mp hp with rfl | hpM
        · exact ⟨hφ, hα⟩
        · exact hMCond.1 p hpM
      · rintro p₁ hp₁ p₂ hp₂ heq
        rcases Set.mem_insert_iff.mp hp₁ with rfl | hp₁M <;>
        rcases Set.mem_insert_iff.mp hp₂ with rfl | hp₂M
        · rfl
        · exact (hdom ⟨p₂, hp₂M, heq.symm⟩).elim
        · exact (hdom ⟨p₁, hp₁M, heq⟩).elim
        · exact hMCond.2.1 p₁ hp₁M p₂ hp₂M heq
      · have heqM' : (Prod.snd '' M') ∪ (Φ \ (Prod.fst '' M')) =
            insert α ((Prod.snd '' M) ∪ (Φ \ (Prod.fst '' (insert (φ, φ) M)))) := by
          ext x
          simp only [M', Set.image_insert_eq, Set.mem_union, Set.mem_insert_iff, Set.mem_sdiff]
          tauto
        rw [heqM']; exact hnotα
    have hsub' : M' ⊆ M := hMmax hM'Cond (Set.subset_insert _ _)
    exact hdom ⟨(φ, α), hsub' (Set.mem_insert (φ, α) M), rfl⟩
  refine ⟨Prod.snd '' M, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨p, hpM, rfl⟩
    exact Formula.isStandard_of_mem_resolutions (hMCond.1 p hpM).2
  · rintro _ ⟨p, hpM, rfl⟩
    exact ⟨p.1, (hMCond.1 p hpM).1, (hMCond.1 p hpM).2⟩
  · intro φ hφ
    obtain ⟨p, hpM, rfl⟩ := hdom_all φ hφ
    exact ⟨p.2, (hMCond.1 p hpM).2, ⟨p, hpM, rfl⟩⟩
  · have hcov : Φ \ (Prod.fst '' M) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun φ ⟨hφ, hdom⟩ ↦ hdom (hdom_all φ hφ)
    have hnotM := hMCond.2.2
    rwa [hcov, Set.union_empty] at hnotM

/-! ### Natural Deduction System for $\mathsf{InqI}$ (Section 4.4, Figure 2 minus $\mathsf{DNE}$) -/

/-- Natural deduction derivability $\Phi \vdash_{\mathsf{InqI}} \psi$ for intuitionistic
inquisitive logic (without double-negation elimination). -/
inductive Provable : Set (Formula P) → Formula P → Prop where
  /-- Assumption rule: $\varphi \in \Phi \implies \Phi \vdash \varphi$. -/
  | hyp {Φ : Set (Formula P)} {φ : Formula P} (h : φ ∈ Φ) : Provable Φ φ
  /-- Conjunction introduction $(\land\mathsf{i})$. -/
  | andIntro {Φ : Set (Formula P)} {φ ψ : Formula P} :
      Provable Φ φ → Provable Φ ψ → Provable Φ (.and φ ψ)
  /-- Conjunction left elimination $(\land\mathsf{e}_1)$. -/
  | andElimLeft {Φ : Set (Formula P)} {φ ψ : Formula P} :
      Provable Φ (.and φ ψ) → Provable Φ φ
  /-- Conjunction right elimination $(\land\mathsf{e}_2)$. -/
  | andElimRight {Φ : Set (Formula P)} {φ ψ : Formula P} :
      Provable Φ (.and φ ψ) → Provable Φ ψ
  /-- Implication introduction $(\to\mathsf{i})$. -/
  | impIntro {Φ : Set (Formula P)} {φ ψ : Formula P} :
      Provable (insert φ Φ) ψ → Provable Φ (.imp φ ψ)
  /-- Implication elimination $(\to\mathsf{e})$. -/
  | impElim {Φ : Set (Formula P)} {φ ψ : Formula P} :
      Provable Φ φ → Provable Φ (.imp φ ψ) → Provable Φ ψ
  /-- Inquisitive disjunction left introduction $(\lori\mathsf{i}_1)$. -/
  | loriIntroLeft {Φ : Set (Formula P)} {φ ψ : Formula P} :
      Provable Φ φ → Provable Φ (.lori φ ψ)
  /-- Inquisitive disjunction right introduction $(\lori\mathsf{i}_2)$. -/
  | loriIntroRight {Φ : Set (Formula P)} {φ ψ : Formula P} :
      Provable Φ ψ → Provable Φ (.lori φ ψ)
  /-- Inquisitive disjunction elimination $(\lori\mathsf{e})$. -/
  | loriElim {Φ : Set (Formula P)} {φ ψ χ : Formula P} :
      Provable (insert φ Φ) χ → Provable (insert ψ Φ) χ →
      Provable Φ (.lori φ ψ) → Provable Φ χ
  /-- Standard disjunction left introduction $(\lor\mathsf{i}_1)$. -/
  | lorIntroLeft {Φ : Set (Formula P)} {φ ψ : Formula P} :
      Provable Φ φ → Provable Φ (.lor φ ψ)
  /-- Standard disjunction right introduction $(\lor\mathsf{i}_2)$. -/
  | lorIntroRight {Φ : Set (Formula P)} {φ ψ : Formula P} :
      Provable Φ ψ → Provable Φ (.lor φ ψ)
  /-- Standard disjunction elimination $(\lor\mathsf{e})$, restricted to standard conclusions
  $\alpha \in \mathcal{L}_!$. -/
  | lorElim {Φ : Set (Formula P)} {φ ψ α : Formula P} (hα : α.IsStandard) :
      Provable (insert φ Φ) α → Provable (insert ψ Φ) α →
      Provable Φ (.lor φ ψ) → Provable Φ α
  /-- Standard disjunction associativity $(\lor\mathsf{a})$:
  $\varphi \lor (\psi \lor \chi) \vdash (\varphi \lor \psi) \lor \chi$. -/
  | lorAssoc {Φ : Set (Formula P)} {φ ψ χ : Formula P} :
      Provable Φ (.lor φ (.lor ψ χ)) → Provable Φ (.lor (.lor φ ψ) χ)
  /-- Standard disjunction commutativity $(\lor\mathsf{c})$:
  $\varphi \lor \psi \vdash \psi \lor \varphi$. -/
  | lorComm {Φ : Set (Formula P)} {φ ψ : Formula P} :
      Provable Φ (.lor φ ψ) → Provable Φ (.lor ψ φ)
  /-- Standard disjunction replacement $(\lor\mathsf{r})$:
  from $\varphi \vdash \varphi'$, $\psi \vdash \psi'$, and $\varphi \lor \psi$, infer
  $\varphi' \lor \psi'$. -/
  | lorReplace {Φ : Set (Formula P)} {φ ψ φ' ψ' : Formula P} :
      Provable (insert φ Φ) φ' → Provable (insert ψ Φ) ψ' →
      Provable Φ (.lor φ ψ) → Provable Φ (.lor φ' ψ')
  /-- Standard disjunction distributivity over inquisitive disjunction $(\lor\mathsf{d})$:
  $\varphi \lor (\psi \lori \chi) \vdash (\varphi \lor \psi) \lori (\varphi \lor \chi)$. -/
  | lorDistrib {Φ : Set (Formula P)} {φ ψ χ : Formula P} :
      Provable Φ (.lor φ (.lori ψ χ)) → Provable Φ (.lori (.lor φ ψ) (.lor φ χ))
  /-- Falsum elimination $(\bot\mathsf{e})$. -/
  | botElim {Φ : Set (Formula P)} {φ : Formula P} :
      Provable Φ .bot → Provable Φ φ
  /-- Split rule $(\mathsf{S})$ for standard antecedents $\alpha \in \mathcal{L}_!$:
  $\alpha \to (\varphi \lori \psi) \vdash (\alpha \to \varphi) \lori (\alpha \to \psi)$. -/
  | splitRule {Φ : Set (Formula P)} {α φ ψ : Formula P} (hα : α.IsStandard) :
      Provable Φ (.imp α (.lori φ ψ)) → Provable Φ (.lori (.imp α φ) (.imp α ψ))

/-- Provable equivalence $\varphi \dashv\vdash_{\mathsf{InqI}} \psi$. -/
def ProvEquiv (φ ψ : Formula P) : Prop :=
  Provable {φ} ψ ∧ Provable {ψ} φ

lemma provEquiv_def (φ ψ : Formula P) :
    ProvEquiv φ ψ = (Provable {φ} ψ ∧ Provable {ψ} φ) := rfl

namespace Provable

/-- Weakening (monotonicity) of `Provable` in the premise set $\Phi$. -/
theorem mono {Φ Ψ : Set (Formula P)} {φ : Formula P}
    (h : Provable Φ φ) (hsub : Φ ⊆ Ψ) : Provable Ψ φ := by
  induction h generalizing Ψ with
  | hyp hm => exact .hyp (hsub hm)
  | andIntro _ _ ih₁ ih₂ => exact .andIntro (ih₁ hsub) (ih₂ hsub)
  | andElimLeft _ ih => exact .andElimLeft (ih hsub)
  | andElimRight _ ih => exact .andElimRight (ih hsub)
  | impIntro _ ih => exact .impIntro (ih (Set.insert_subset_insert hsub))
  | impElim _ _ ih₁ ih₂ => exact .impElim (ih₁ hsub) (ih₂ hsub)
  | loriIntroLeft _ ih => exact .loriIntroLeft (ih hsub)
  | loriIntroRight _ ih => exact .loriIntroRight (ih hsub)
  | loriElim _ _ _ ih₁ ih₂ ih₃ =>
    exact .loriElim (ih₁ (Set.insert_subset_insert hsub))
      (ih₂ (Set.insert_subset_insert hsub)) (ih₃ hsub)
  | lorIntroLeft _ ih => exact .lorIntroLeft (ih hsub)
  | lorIntroRight _ ih => exact .lorIntroRight (ih hsub)
  | lorElim hα _ _ _ ih₁ ih₂ ih₃ =>
    exact .lorElim hα (ih₁ (Set.insert_subset_insert hsub))
      (ih₂ (Set.insert_subset_insert hsub)) (ih₃ hsub)
  | lorAssoc _ ih => exact .lorAssoc (ih hsub)
  | lorComm _ ih => exact .lorComm (ih hsub)
  | lorReplace _ _ _ ih₁ ih₂ ih₃ =>
    exact .lorReplace (ih₁ (Set.insert_subset_insert hsub))
      (ih₂ (Set.insert_subset_insert hsub)) (ih₃ hsub)
  | lorDistrib _ ih => exact .lorDistrib (ih hsub)
  | botElim _ ih => exact .botElim (ih hsub)
  | splitRule hα _ ih => exact .splitRule hα (ih hsub)

/-- Admissible cut rule: if $\Delta \vdash \varphi$ and $\Phi \vdash \delta$ for all
$\delta \in \Delta$, then $\Phi \vdash \varphi$. -/
theorem cut {Φ Δ : Set (Formula P)} {φ : Formula P}
    (h : Provable Δ φ) (hΔ : ∀ δ ∈ Δ, Provable Φ δ) : Provable Φ φ := by
  induction h generalizing Φ with
  | hyp hm => exact hΔ _ hm
  | andIntro _ _ ih₁ ih₂ => exact .andIntro (ih₁ hΔ) (ih₂ hΔ)
  | andElimLeft _ ih => exact .andElimLeft (ih hΔ)
  | andElimRight _ ih => exact .andElimRight (ih hΔ)
  | impIntro _ ih =>
    refine .impIntro (ih fun δ hδ ↦ ?_)
    rcases Set.mem_insert_iff.mp hδ with rfl | hδ'
    · exact .hyp (Set.mem_insert _ _)
    · exact (hΔ δ hδ').mono (Set.subset_insert _ _)
  | impElim _ _ ih₁ ih₂ => exact .impElim (ih₁ hΔ) (ih₂ hΔ)
  | loriIntroLeft _ ih => exact .loriIntroLeft (ih hΔ)
  | loriIntroRight _ ih => exact .loriIntroRight (ih hΔ)
  | loriElim _ _ _ ih₁ ih₂ ih₃ =>
    refine .loriElim ?_ ?_ (ih₃ hΔ)
    · exact ih₁ fun δ hδ ↦ (Set.mem_insert_iff.mp hδ).elim
        (fun h ↦ h ▸ .hyp (Set.mem_insert _ _))
        (fun h ↦ (hΔ δ h).mono (Set.subset_insert _ _))
    · exact ih₂ fun δ hδ ↦ (Set.mem_insert_iff.mp hδ).elim
        (fun h ↦ h ▸ .hyp (Set.mem_insert _ _))
        (fun h ↦ (hΔ δ h).mono (Set.subset_insert _ _))
  | lorIntroLeft _ ih => exact .lorIntroLeft (ih hΔ)
  | lorIntroRight _ ih => exact .lorIntroRight (ih hΔ)
  | lorElim hα _ _ _ ih₁ ih₂ ih₃ =>
    refine .lorElim hα ?_ ?_ (ih₃ hΔ)
    · exact ih₁ fun δ hδ ↦ (Set.mem_insert_iff.mp hδ).elim
        (fun h ↦ h ▸ .hyp (Set.mem_insert _ _))
        (fun h ↦ (hΔ δ h).mono (Set.subset_insert _ _))
    · exact ih₂ fun δ hδ ↦ (Set.mem_insert_iff.mp hδ).elim
        (fun h ↦ h ▸ .hyp (Set.mem_insert _ _))
        (fun h ↦ (hΔ δ h).mono (Set.subset_insert _ _))
  | lorAssoc _ ih => exact .lorAssoc (ih hΔ)
  | lorComm _ ih => exact .lorComm (ih hΔ)
  | lorReplace _ _ _ ih₁ ih₂ ih₃ =>
    refine .lorReplace ?_ ?_ (ih₃ hΔ)
    · exact ih₁ fun δ hδ ↦ (Set.mem_insert_iff.mp hδ).elim
        (fun h ↦ h ▸ .hyp (Set.mem_insert _ _))
        (fun h ↦ (hΔ δ h).mono (Set.subset_insert _ _))
    · exact ih₂ fun δ hδ ↦ (Set.mem_insert_iff.mp hδ).elim
        (fun h ↦ h ▸ .hyp (Set.mem_insert _ _))
        (fun h ↦ (hΔ δ h).mono (Set.subset_insert _ _))
  | lorDistrib _ ih => exact .lorDistrib (ih hΔ)
  | botElim _ ih => exact .botElim (ih hΔ)
  | splitRule hα _ ih => exact .splitRule hα (ih hΔ)

/-- Single-premise transitivity helper. -/
theorem trans {Φ : Set (Formula P)} {φ ψ : Formula P}
    (h1 : Provable Φ φ) (h2 : Provable {φ} ψ) : Provable Φ ψ :=
  h2.cut fun _ h ↦ (Set.mem_singleton_iff.mp h) ▸ h1

private lemma finset_elim_pack {Φ : Set (Formula P)} {φ ψ : Formula P}
    {s₁ s₂ s₃ : Finset (Formula P)} [DecidableEq (Formula P)]
    (hs₁ : (s₁ : Set (Formula P)) ⊆ insert φ Φ)
    (hs₂ : (s₂ : Set (Formula P)) ⊆ insert ψ Φ)
    (hs₃ : (s₃ : Set (Formula P)) ⊆ Φ) :
    ((s₁.erase φ ∪ s₂.erase ψ ∪ s₃ : Finset (Formula P)) : Set (Formula P)) ⊆ Φ ∧
    (s₁ : Set (Formula P)) ⊆ insert φ (s₁.erase φ ∪ s₂.erase ψ ∪ s₃ : Finset (Formula P)) ∧
    (s₂ : Set (Formula P)) ⊆ insert ψ (s₁.erase φ ∪ s₂.erase ψ ∪ s₃ : Finset (Formula P)) ∧
    (s₃ : Set (Formula P)) ⊆ (s₁.erase φ ∪ s₂.erase ψ ∪ s₃ : Finset (Formula P)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [Finset.coe_union, Finset.coe_erase, Set.mem_union, Set.mem_sdiff,
      Set.mem_singleton_iff] at hx
    rcases hx with (⟨hx1, hne1⟩ | ⟨hx2, hne2⟩) | hx3
    · exact (Set.mem_insert_iff.mp (hs₁ hx1)).resolve_left hne1
    · exact (Set.mem_insert_iff.mp (hs₂ hx2)).resolve_left hne2
    · exact hs₃ hx3
  · intro x hx
    by_cases hxf : x = φ
    · subst hxf; exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Finset.mem_coe.mpr
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hxf, hx⟩))))
  · intro x hx
    by_cases hxf : x = ψ
    · subst hxf; exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Finset.mem_coe.mpr
        (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hxf, hx⟩))))
  · intro x hx; exact Finset.mem_coe.mpr (Finset.mem_union_right _ hx)

/-- Syntactic compactness: every derivation uses only finitely many premises from $\Phi$. -/
theorem exists_finset_subset {Φ : Set (Formula P)} {φ : Formula P} (h : Provable Φ φ) :
    ∃ s : Finset (Formula P), (s : Set (Formula P)) ⊆ Φ ∧ Provable (s : Set (Formula P)) φ := by
  classical
  induction h with
  | @hyp Φ φ hm => exact ⟨{φ}, by simp [hm], .hyp (by simp)⟩
  | andIntro _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨s₁, hs₁, hp₁⟩; rcases ih₂ with ⟨s₂, hs₂, hp₂⟩
    exact ⟨s₁ ∪ s₂, by simp [Set.union_subset, hs₁, hs₂],
      .andIntro (hp₁.mono (by simp)) (hp₂.mono (by simp))⟩
  | andElimLeft _ ih => rcases ih with ⟨s, hs, hp⟩; exact ⟨s, hs, .andElimLeft hp⟩
  | andElimRight _ ih => rcases ih with ⟨s, hs, hp⟩; exact ⟨s, hs, .andElimRight hp⟩
  | @impIntro Φ φ ψ _ ih =>
    rcases ih with ⟨s, hs, hp⟩
    refine ⟨s.erase φ, fun x hx ↦ ?_, .impIntro (hp.mono ?_)⟩
    · have hx' := Finset.mem_coe.mp hx
      have hne : x ≠ φ := (Finset.mem_erase.mp hx').1
      exact (Set.mem_insert_iff.mp
        (hs (Finset.mem_coe.mpr (Finset.mem_erase.mp hx').2))).resolve_left hne
    · intro x hx
      by_cases hxf : x = φ
      · subst hxf; exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hxf, hx⟩))
  | impElim _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨s₁, hs₁, hp₁⟩; rcases ih₂ with ⟨s₂, hs₂, hp₂⟩
    exact ⟨s₁ ∪ s₂, by simp [Set.union_subset, hs₁, hs₂],
      .impElim (hp₁.mono (by simp)) (hp₂.mono (by simp))⟩
  | loriIntroLeft _ ih => rcases ih with ⟨s, hs, hp⟩; exact ⟨s, hs, .loriIntroLeft hp⟩
  | loriIntroRight _ ih => rcases ih with ⟨s, hs, hp⟩; exact ⟨s, hs, .loriIntroRight hp⟩
  | @loriElim Φ φ ψ χ _ _ _ ih₁ ih₂ ih₃ =>
    rcases ih₁ with ⟨s₁, hs₁, hp₁⟩
    rcases ih₂ with ⟨s₂, hs₂, hp₂⟩
    rcases ih₃ with ⟨s₃, hs₃, hp₃⟩
    obtain ⟨hsub, h1, h2, h3⟩ := finset_elim_pack hs₁ hs₂ hs₃
    exact ⟨s₁.erase φ ∪ s₂.erase ψ ∪ s₃, hsub, .loriElim (hp₁.mono h1) (hp₂.mono h2) (hp₃.mono h3)⟩
  | lorIntroLeft _ ih => rcases ih with ⟨s, hs, hp⟩; exact ⟨s, hs, .lorIntroLeft hp⟩
  | lorIntroRight _ ih => rcases ih with ⟨s, hs, hp⟩; exact ⟨s, hs, .lorIntroRight hp⟩
  | @lorElim Φ φ ψ α hα _ _ _ ih₁ ih₂ ih₃ =>
    rcases ih₁ with ⟨s₁, hs₁, hp₁⟩
    rcases ih₂ with ⟨s₂, hs₂, hp₂⟩
    rcases ih₃ with ⟨s₃, hs₃, hp₃⟩
    obtain ⟨hsub, h1, h2, h3⟩ := finset_elim_pack hs₁ hs₂ hs₃
    exact ⟨s₁.erase φ ∪ s₂.erase ψ ∪ s₃, hsub,
      .lorElim hα (hp₁.mono h1) (hp₂.mono h2) (hp₃.mono h3)⟩
  | lorAssoc _ ih => rcases ih with ⟨s, hs, hp⟩; exact ⟨s, hs, .lorAssoc hp⟩
  | lorComm _ ih => rcases ih with ⟨s, hs, hp⟩; exact ⟨s, hs, .lorComm hp⟩
  | @lorReplace Φ φ ψ φ' ψ' _ _ _ ih₁ ih₂ ih₃ =>
    rcases ih₁ with ⟨s₁, hs₁, hp₁⟩
    rcases ih₂ with ⟨s₂, hs₂, hp₂⟩
    rcases ih₃ with ⟨s₃, hs₃, hp₃⟩
    obtain ⟨hsub, h1, h2, h3⟩ := finset_elim_pack hs₁ hs₂ hs₃
    exact ⟨s₁.erase φ ∪ s₂.erase ψ ∪ s₃, hsub,
      .lorReplace (hp₁.mono h1) (hp₂.mono h2) (hp₃.mono h3)⟩
  | lorDistrib _ ih => rcases ih with ⟨s, hs, hp⟩; exact ⟨s, hs, .lorDistrib hp⟩
  | botElim _ ih => rcases ih with ⟨s, hs, hp⟩; exact ⟨s, hs, .botElim hp⟩
  | splitRule hα _ ih => rcases ih with ⟨s, hs, hp⟩; exact ⟨s, hs, .splitRule hα hp⟩

/-- Soundness:
$\Phi \vdash_{\mathsf{InqI}} \psi \implies \Phi \models_{\mathsf{InqI}} \psi$. -/
theorem entails {Φ : Set (Formula P)} {ψ : Formula P} (h : Provable Φ ψ) :
    Entails.{u, v} Φ ψ := by
  induction h with
  | hyp hm => intro M t ht; exact ht _ hm
  | andIntro _ _ ih₁ ih₂ => intro M t ht; exact ⟨ih₁ M t ht, ih₂ M t ht⟩
  | andElimLeft _ ih => intro M t ht; exact (ih M t ht).1
  | andElimRight _ ih => intro M t ht; exact (ih M t ht).2
  | impIntro _ ih => exact (entails_insert_iff_imp _ _ _).mp ih
  | impElim _ _ ih₁ ih₂ =>
    intro M t ht
    exact ih₂ M t ht t (subset_upwardClosure M t) (ih₁ M t ht)
  | loriIntroLeft _ ih => intro M t ht; exact Or.inl (ih M t ht)
  | loriIntroRight _ ih => intro M t ht; exact Or.inr (ih M t ht)
  | loriElim _ _ _ ih₁ ih₂ ih₃ =>
    intro M t ht
    rcases ih₃ M t ht with h₁ | h₂
    · exact ih₁ M t fun x hx ↦ (Set.mem_insert_iff.mp hx).elim (fun h ↦ h ▸ h₁) (ht x)
    · exact ih₂ M t fun x hx ↦ (Set.mem_insert_iff.mp hx).elim (fun h ↦ h ▸ h₂) (ht x)
  | lorIntroLeft _ ih =>
    intro M t ht; exact ⟨t, ∅, (Set.union_empty t).symm, ih M t ht, supports_empty M _⟩
  | lorIntroRight _ ih =>
    intro M t ht; exact ⟨∅, t, (Set.empty_union t).symm, supports_empty M _, ih M t ht⟩
  | lorElim hα _ _ _ ih₁ ih₂ ih₃ =>
    intro M t ht
    rcases ih₃ M t ht with ⟨t₁, t₂, rfl, h₁, h₂⟩
    rw [hα.isTruthConditional M (t₁ ∪ t₂)]
    intro w hw
    rcases hw with hw₁ | hw₂
    · have hαt₁ := ih₁ M t₁ fun x hx ↦ (Set.mem_insert_iff.mp hx).elim
        (fun h ↦ h ▸ h₁) (fun h ↦ (ht x h).anti Set.subset_union_left)
      exact hαt₁.anti (Set.singleton_subset_iff.mpr hw₁)
    · have hαt₂ := ih₂ M t₂ fun x hx ↦ (Set.mem_insert_iff.mp hx).elim
        (fun h ↦ h ▸ h₂) (fun h ↦ (ht x h).anti Set.subset_union_right)
      exact hαt₂.anti (Set.singleton_subset_iff.mpr hw₂)
  | lorAssoc _ ih =>
    intro M t ht
    rcases ih M t ht with ⟨t₁, t₂₃, rfl, h₁, ⟨t₂, t₃, rfl, h₂, h₃⟩⟩
    exact ⟨t₁ ∪ t₂, t₃, (Set.union_assoc t₁ t₂ t₃).symm, ⟨t₁, t₂, rfl, h₁, h₂⟩, h₃⟩
  | lorComm _ ih =>
    intro M t ht
    rcases ih M t ht with ⟨t₁, t₂, rfl, h₁, h₂⟩
    exact ⟨t₂, t₁, Set.union_comm t₁ t₂, h₂, h₁⟩
  | lorReplace _ _ _ ih₁ ih₂ ih₃ =>
    intro M t ht
    rcases ih₃ M t ht with ⟨t₁, t₂, rfl, h₁, h₂⟩
    refine ⟨t₁, t₂, rfl, ?_, ?_⟩
    · exact ih₁ M t₁ fun x hx ↦ (Set.mem_insert_iff.mp hx).elim
        (fun h ↦ h ▸ h₁) (fun h ↦ (ht x h).anti Set.subset_union_left)
    · exact ih₂ M t₂ fun x hx ↦ (Set.mem_insert_iff.mp hx).elim
        (fun h ↦ h ▸ h₂) (fun h ↦ (ht x h).anti Set.subset_union_right)
  | lorDistrib _ ih =>
    intro M t ht
    rcases ih M t ht with ⟨t₁, t₂, rfl, h₁, h₂ | h₃⟩
    · exact Or.inl ⟨t₁, t₂, rfl, h₁, h₂⟩
    · exact Or.inr ⟨t₁, t₂, rfl, h₁, h₃⟩
  | botElim _ ih =>
    intro M t ht
    have hbot : t = ∅ := ih M t ht
    exact hbot ▸ supports_empty M _
  | splitRule hα _ ih =>
    intro M t ht
    exact internal_split_property_lori hα.isTruthConditional M t (fun _ hx ↦ hx ▸ ih M t ht)

/-- Every intuitionistic Hilbert derivation `IntProvable Γ α` translates directly into a natural
deduction derivation `Provable (Formula.ofIntFormula '' Γ) (Formula.ofIntFormula α)`. -/
theorem of_intProvable {Γ : Set (IntFormula P)} {α : IntFormula P} (h : IntProvable Γ α) :
    Provable (Formula.ofIntFormula '' Γ) (Formula.ofIntFormula α) := by
  induction h with
  | hyp hm => exact .hyp ⟨_, hm, rfl⟩
  | mp _ _ ih₁ ih₂ => exact .impElim ih₂ ih₁
  | axI1 _ _ => exact .impIntro (.impIntro (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
  | axI2 _ _ _ =>
    refine .impIntro (.impIntro (.impIntro ?_))
    exact .impElim
      (.impElim (.hyp (Set.mem_insert _ _))
        (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
      (.impElim (.hyp (Set.mem_insert _ _))
        (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))))
  | axC1 _ _ => exact .impIntro (.andElimLeft (.hyp (Set.mem_insert _ _)))
  | axC2 _ _ => exact .impIntro (.andElimRight (.hyp (Set.mem_insert _ _)))
  | axC3 _ _ =>
    exact .impIntro (.impIntro (.andIntro
      (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) (.hyp (Set.mem_insert _ _))))
  | axD1 _ _ => exact .impIntro (.lorIntroLeft (.hyp (Set.mem_insert _ _)))
  | axD2 _ _ => exact .impIntro (.lorIntroRight (.hyp (Set.mem_insert _ _)))
  | axD3 _ _ χ =>
    refine .impIntro (.impIntro (.impIntro ?_))
    exact .lorElim (Formula.isStandard_ofIntFormula χ)
      (.impElim (.hyp (Set.mem_insert _ _))
        (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
          (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))))
      (.impElim (.hyp (Set.mem_insert _ _))
        (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))))
      (.hyp (Set.mem_insert _ _))
  | axEFQ _ => exact .impIntro (.botElim (.hyp (Set.mem_insert _ _)))

/-! ### Provable Inquisitive Normal Form (Lemma `lemma:provable normal form`) -/

/-- Introduction of `bigLori l` from any member `α ∈ l`. -/
theorem bigLoriIntro {Φ : Set (Formula P)} {l : List (Formula P)} {α : Formula P}
    (hmem : α ∈ l) (hα : Provable Φ α) : Provable Φ (Formula.bigLori l) := by
  induction l with
  | nil => cases hmem
  | cons a r ih =>
    cases r with
    | nil =>
      simp only [List.mem_singleton] at hmem; subst hmem; exact hα
    | cons b r' =>
      rw [Formula.bigLori_cons_cons]
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact .loriIntroLeft hα
      · exact .loriIntroRight (ih hmem')

/-- Elimination of `bigLori l` for nonempty lists: if `Φ, α ⊢ χ` for all `α ∈ l`, then
`Φ, bigLori l ⊢ χ`. -/
theorem bigLoriElim {Φ : Set (Formula P)} {l : List (Formula P)} {χ : Formula P}
    (hl : l ≠ []) (h : ∀ α ∈ l, Provable (insert α Φ) χ) (hbig : Provable Φ (Formula.bigLori l)) :
    Provable Φ χ := by
  induction l generalizing Φ with
  | nil => exact absurd rfl hl
  | cons a r ih =>
    cases r with
    | nil =>
      exact (h a (List.mem_cons_self ..)).cut fun x hx ↦
        (Set.mem_insert_iff.mp hx).elim (fun hx' ↦ hx' ▸ hbig) .hyp
    | cons b r' =>
      rw [Formula.bigLori_cons_cons] at hbig
      refine .loriElim (h a (List.mem_cons_self ..)) ?_ hbig
      refine ih (List.cons_ne_nil b r') ?_ (.hyp (Set.mem_insert _ _))
      intro α hα
      exact (h α (List.mem_cons_of_mem _ hα)).mono
        (Set.insert_subset_insert (Set.subset_insert _ _))

/-- Helper: provable equivalence is reflexive. -/
theorem provEquiv_refl (φ : Formula P) : ProvEquiv φ φ :=
  ⟨.hyp rfl, .hyp rfl⟩

/-- Helper: provable equivalence is symmetric. -/
theorem provEquiv_symm {φ ψ : Formula P} (h : ProvEquiv φ ψ) : ProvEquiv ψ φ :=
  ⟨h.2, h.1⟩

/-- Helper: provable equivalence is transitive. -/
theorem provEquiv_trans {φ ψ χ : Formula P} (h₁ : ProvEquiv φ ψ) (h₂ : ProvEquiv ψ χ) :
    ProvEquiv φ χ :=
  ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

private lemma provable_lori_of_pair {φ ψ χ : Formula P}
    (h1 : Provable {φ} χ) (h2 : Provable {ψ} χ) : Provable {Formula.lori φ ψ} χ :=
  .loriElim (h1.mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))
    (h2.mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))) (.hyp rfl)

private lemma provEquiv_bigLori_listUnion {l₁ l₂ : List (Formula P)} (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) :
    ProvEquiv (Formula.lori (Formula.bigLori l₁) (Formula.bigLori l₂))
      (Formula.bigLori (Formula.listUnion l₁ l₂)) := by
  constructor
  · refine provable_lori_of_pair ?_ ?_
    · refine bigLoriElim h₁ (fun α hα ↦ ?_) (.hyp rfl)
      exact bigLoriIntro (Formula.mem_listUnion_iff.mpr (Or.inl hα)) (.hyp (Set.mem_insert _ _))
    · refine bigLoriElim h₂ (fun β hβ ↦ ?_) (.hyp rfl)
      exact bigLoriIntro (Formula.mem_listUnion_iff.mpr (Or.inr hβ)) (.hyp (Set.mem_insert _ _))
  · refine bigLoriElim (Formula.listUnion_ne_nil l₂ h₁) (fun γ hγ ↦ ?_) (.hyp rfl)
    rcases Formula.mem_listUnion_iff.mp hγ with hγ₁ | hγ₂
    · exact .loriIntroLeft (bigLoriIntro hγ₁ (.hyp (Set.mem_insert _ _)))
    · exact .loriIntroRight (bigLoriIntro hγ₂ (.hyp (Set.mem_insert _ _)))

private lemma provEquiv_and_bigLori {l₁ l₂ : List (Formula P)} (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) :
    ProvEquiv (.and (Formula.bigLori l₁) (Formula.bigLori l₂))
      (Formula.bigLori (l₁.flatMap fun α ↦ l₂.map (Formula.and α))) := by
  have hne : (l₁.flatMap fun α ↦ l₂.map (Formula.and α)) ≠ [] := by
    obtain ⟨α, hα⟩ := List.exists_mem_of_ne_nil l₁ h₁
    obtain ⟨β, hβ⟩ := List.exists_mem_of_ne_nil l₂ h₂
    exact List.ne_nil_of_mem (List.mem_flatMap.mpr ⟨α, hα, List.mem_map.mpr ⟨β, hβ, rfl⟩⟩)
  constructor
  · refine bigLoriElim h₁ (fun α hα ↦ ?_) (.andElimLeft (.hyp rfl))
    refine bigLoriElim h₂ (fun β hβ ↦ ?_)
      (.andElimRight (.hyp (Set.mem_insert_of_mem _ rfl)))
    exact bigLoriIntro (List.mem_flatMap.mpr ⟨α, hα, List.mem_map.mpr ⟨β, hβ, rfl⟩⟩)
      (.andIntro (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) (.hyp (Set.mem_insert _ _)))
  · refine bigLoriElim hne (fun γ hγ ↦ ?_) (.hyp rfl)
    rcases List.mem_flatMap.mp hγ with ⟨α, hα, hγ'⟩
    rcases List.mem_map.mp hγ' with ⟨β, hβ, rfl⟩
    exact .andIntro (bigLoriIntro hα (.andElimLeft (.hyp (Set.mem_insert _ _))))
      (bigLoriIntro hβ (.andElimRight (.hyp (Set.mem_insert _ _))))

private lemma provEquiv_lor_bigLori {l₁ l₂ : List (Formula P)} (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) :
    ProvEquiv (.lor (Formula.bigLori l₁) (Formula.bigLori l₂))
      (Formula.bigLori (l₁.flatMap fun α ↦ l₂.map (Formula.lor α))) := by
  have hne : (l₁.flatMap fun α ↦ l₂.map (Formula.lor α)) ≠ [] := by
    obtain ⟨α, hα⟩ := List.exists_mem_of_ne_nil l₁ h₁
    obtain ⟨β, hβ⟩ := List.exists_mem_of_ne_nil l₂ h₂
    exact List.ne_nil_of_mem (List.mem_flatMap.mpr ⟨α, hα, List.mem_map.mpr ⟨β, hβ, rfl⟩⟩)
  have hright : ∀ (φ : Formula P) (ys : List (Formula P)), ys ≠ [] →
      Provable {Formula.lor φ (Formula.bigLori ys)} (Formula.bigLori (ys.map (Formula.lor φ))) := by
    intro φ ys
    induction ys with
    | nil => intro h; exact absurd rfl h
    | cons b r ih =>
      intro _
      cases r with
      | nil => exact .hyp rfl
      | cons c r' =>
        rw [Formula.bigLori_cons_cons, List.map_cons, List.map_cons, Formula.bigLori_cons_cons]
        have hd : Provable {Formula.lor φ (.lori b (Formula.bigLori (c :: r')))}
            (.lori (.lor φ b) (.lor φ (Formula.bigLori (c :: r')))) := .lorDistrib (.hyp rfl)
        refine .loriElim (.loriIntroLeft (.hyp (Set.mem_insert _ _))) ?_ hd
        exact .loriIntroRight ((ih (List.cons_ne_nil c r')).cut fun x hx ↦
          (Set.mem_singleton_iff.mp hx) ▸ .hyp (Set.mem_insert _ _))
  have hleft : ∀ (xs : List (Formula P)) (ψ : Formula P), xs ≠ [] →
      Provable {Formula.lor (Formula.bigLori xs) ψ}
        (Formula.bigLori (xs.map (fun α ↦ Formula.lor α ψ))) := by
    intro xs ψ hxs
    have h1 : Provable {Formula.lor (Formula.bigLori xs) ψ}
        (Formula.bigLori (xs.map (Formula.lor ψ))) :=
      (Provable.lorComm (.hyp rfl)).trans (hright ψ xs hxs)
    refine bigLoriElim (by simp [hxs]) (fun γ hγ ↦ ?_) h1
    rcases List.mem_map.mp hγ with ⟨α, hα, rfl⟩
    exact bigLoriIntro (List.mem_map.mpr ⟨α, hα, rfl⟩) (.lorComm (.hyp (Set.mem_insert _ _)))
  constructor
  · have hstep1 : Provable {Formula.lor (Formula.bigLori l₁) (Formula.bigLori l₂)}
        (Formula.bigLori (l₁.map fun α ↦ Formula.lor α (Formula.bigLori l₂))) :=
      hleft l₁ (Formula.bigLori l₂) h₁
    refine bigLoriElim (by simp [h₁]) (fun γ hγ ↦ ?_) hstep1
    rcases List.mem_map.mp hγ with ⟨α, hα, rfl⟩
    have hstep2 : Provable (insert (Formula.lor α (Formula.bigLori l₂))
        {Formula.lor (Formula.bigLori l₁) (Formula.bigLori l₂)})
        (Formula.bigLori (l₂.map (Formula.lor α))) :=
      (hright α l₂ h₂).mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
    refine bigLoriElim (by simp [h₂]) (fun δ hδ ↦ ?_) hstep2
    rcases List.mem_map.mp hδ with ⟨β, hβ, rfl⟩
    exact bigLoriIntro (List.mem_flatMap.mpr ⟨α, hα, List.mem_map.mpr ⟨β, hβ, rfl⟩⟩)
      (.hyp (Set.mem_insert _ _))
  · refine bigLoriElim hne (fun γ hγ ↦ ?_) (.hyp rfl)
    rcases List.mem_flatMap.mp hγ with ⟨α, hα, hγ'⟩
    rcases List.mem_map.mp hγ' with ⟨β, hβ, rfl⟩
    exact .lorReplace (bigLoriIntro hα (.hyp (Set.mem_insert _ _)))
      (bigLoriIntro hβ (.hyp (Set.mem_insert _ _))) (.hyp (Set.mem_insert _ _))

private lemma provEquiv_imp_bigLori {xs ys : List (Formula P)} (hxs : xs ≠ []) (hys : ys ≠ [])
    (hstd : ∀ α ∈ xs, α.IsStandard) :
    ProvEquiv (.imp (Formula.bigLori xs) (Formula.bigLori ys))
      (Formula.bigLori (Formula.impResLists xs ys)) := by
  have hsplitList : ∀ (α : Formula P) (zs : List (Formula P)), α.IsStandard → zs ≠ [] →
      ProvEquiv (.imp α (Formula.bigLori zs)) (Formula.bigLori (zs.map (Formula.imp α))) := by
    intro α zs hα
    induction zs with
    | nil => intro h; exact absurd rfl h
    | cons b r ih =>
      intro _
      cases r with
      | nil => exact provEquiv_refl (.imp α b)
      | cons c r' =>
        rw [Formula.bigLori_cons_cons, List.map_cons, List.map_cons, Formula.bigLori_cons_cons]
        have hih := ih (List.cons_ne_nil c r')
        constructor
        · refine .loriElim (.loriIntroLeft (.hyp (Set.mem_insert _ _))) ?_
            (.splitRule hα (.hyp rfl))
          exact .loriIntroRight (hih.1.mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))
        · refine provable_lori_of_pair
            (.impIntro (.loriIntroLeft (.impElim (.hyp (Set.mem_insert _ _))
              (.hyp (Set.mem_insert_of_mem _ rfl))))) ?_
          exact .impIntro (.loriIntroRight (.impElim (.hyp (Set.mem_insert _ _))
            (hih.2.mono (Set.subset_insert _ _))))
  induction xs with
  | nil => exact absurd rfl hxs
  | cons α r ih =>
    cases r with
    | nil =>
      exact hsplitList α ys (hstd α (List.mem_cons_self ..)) hys
    | cons α' r' =>
      have hrne : α' :: r' ≠ [] := List.cons_ne_nil α' r'
      have hα : α.IsStandard := hstd α (List.mem_cons_self ..)
      have hih := ih hrne (fun x hx ↦ hstd x (List.mem_cons_of_mem _ hx))
      have h1 := hsplitList α ys hα hys
      have hstep : ProvEquiv (.imp (.lori α (Formula.bigLori (α' :: r'))) (Formula.bigLori ys))
          (.and (.imp α (Formula.bigLori ys))
            (.imp (Formula.bigLori (α' :: r')) (Formula.bigLori ys))) := by
        constructor
        · exact .andIntro
            (.impIntro (.impElim (.loriIntroLeft (.hyp (Set.mem_insert _ _)))
              (.hyp (Set.mem_insert_of_mem _ rfl))))
            (.impIntro (.impElim (.loriIntroRight (.hyp (Set.mem_insert _ _)))
              (.hyp (Set.mem_insert_of_mem _ rfl))))
        · refine .impIntro (.loriElim ?_ ?_ (.hyp (Set.mem_insert _ _)))
          · exact .impElim (.hyp (Set.mem_insert _ _))
              (.andElimLeft (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))))
          · exact .impElim (.hyp (Set.mem_insert _ _))
              (.andElimRight (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))))
      have hcong : ProvEquiv
          (.and (.imp α (Formula.bigLori ys))
            (.imp (Formula.bigLori (α' :: r')) (Formula.bigLori ys)))
          (.and (Formula.bigLori (ys.map (Formula.imp α)))
            (Formula.bigLori (Formula.impResLists (α' :: r') ys))) :=
        ⟨.andIntro ((Provable.andElimLeft (.hyp rfl)).trans h1.1)
            ((Provable.andElimRight (.hyp rfl)).trans hih.1),
         .andIntro ((Provable.andElimLeft (.hyp rfl)).trans h1.2)
            ((Provable.andElimRight (.hyp rfl)).trans hih.2)⟩
      have hdist := provEquiv_and_bigLori (l₁ := ys.map (Formula.imp α))
        (l₂ := Formula.impResLists (α' :: r') ys) (by simp [hys])
        (Formula.impResLists_ne_nil (α' :: r') hys)
      have hlisteq : ((ys.map (Formula.imp α)).flatMap
          fun x ↦ (Formula.impResLists (α' :: r') ys).map (Formula.and x)) =
          Formula.impResLists (α :: α' :: r') ys := by
        simp [Formula.impResLists_cons_cons, List.flatMap_map]
      rw [hlisteq] at hdist
      rw [Formula.bigLori_cons_cons]
      exact provEquiv_trans hstep (provEquiv_trans hcong hdist)

/-- Every formula $\varphi \in \mathcal{L}$ is provably equivalent in $\mathsf{InqI}$ to the
inquisitive disjunction of its resolutions. -/
theorem provable_equiv_bigLori_resolutions (φ : Formula P) :
    ProvEquiv φ (Formula.bigLori φ.resolutions) := by
  induction φ with
  | var _ | bot => exact provEquiv_refl _
  | and ψ χ ih₁ ih₂ =>
    have hcong : ProvEquiv (.and ψ χ)
        (.and (Formula.bigLori ψ.resolutions) (Formula.bigLori χ.resolutions)) :=
      ⟨.andIntro ((Provable.andElimLeft (.hyp rfl)).trans ih₁.1)
          ((Provable.andElimRight (.hyp rfl)).trans ih₂.1),
       .andIntro ((Provable.andElimLeft (.hyp rfl)).trans ih₁.2)
          ((Provable.andElimRight (.hyp rfl)).trans ih₂.2)⟩
    exact provEquiv_trans hcong (provEquiv_and_bigLori ψ.resolutions_ne_nil χ.resolutions_ne_nil)
  | lor ψ χ ih₁ ih₂ =>
    have hcong : ProvEquiv (.lor ψ χ)
        (.lor (Formula.bigLori ψ.resolutions) (Formula.bigLori χ.resolutions)) :=
      ⟨.lorReplace (ih₁.1.mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))
          (ih₂.1.mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))) (.hyp rfl),
       .lorReplace (ih₁.2.mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))
          (ih₂.2.mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))) (.hyp rfl)⟩
    exact provEquiv_trans hcong (provEquiv_lor_bigLori ψ.resolutions_ne_nil χ.resolutions_ne_nil)
  | imp ψ χ ih₁ ih₂ =>
    have hcong : ProvEquiv (.imp ψ χ)
        (.imp (Formula.bigLori ψ.resolutions) (Formula.bigLori χ.resolutions)) := by
      constructor
      · refine .impIntro ?_
        have hψ : Provable (insert (Formula.bigLori ψ.resolutions) {Formula.imp ψ χ}) ψ :=
          ih₁.2.mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
        have hχ : Provable (insert (Formula.bigLori ψ.resolutions) {Formula.imp ψ χ}) χ :=
          .impElim hψ (.hyp (Set.mem_insert_of_mem _ rfl))
        exact hχ.trans ih₂.1
      · refine .impIntro ?_
        have hψ : Provable (insert ψ {(Formula.imp (Formula.bigLori ψ.resolutions)
            (Formula.bigLori χ.resolutions))}) (Formula.bigLori ψ.resolutions) :=
          ih₁.1.mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
        have hχ : Provable (insert ψ {(Formula.imp (Formula.bigLori ψ.resolutions)
            (Formula.bigLori χ.resolutions))}) (Formula.bigLori χ.resolutions) :=
          .impElim hψ (.hyp (Set.mem_insert_of_mem _ rfl))
        exact hχ.trans ih₂.2
    exact provEquiv_trans hcong (provEquiv_imp_bigLori ψ.resolutions_ne_nil χ.resolutions_ne_nil
      fun _ h ↦ Formula.isStandard_of_mem_resolutions h)
  | lori ψ χ ih₁ ih₂ =>
    have hcong : ProvEquiv (.lori ψ χ)
        (.lori (Formula.bigLori ψ.resolutions) (Formula.bigLori χ.resolutions)) :=
      ⟨provable_lori_of_pair (.loriIntroLeft ih₁.1) (.loriIntroRight ih₂.1),
       provable_lori_of_pair (.loriIntroLeft ih₁.2) (.loriIntroRight ih₂.2)⟩
    exact provEquiv_trans hcong
      (provEquiv_bigLori_listUnion ψ.resolutions_ne_nil χ.resolutions_ne_nil)

/-! ### Specification Lemmas and Strong Completeness (Section 4.4) -/

/-- If $\Phi, \psi \not\vdash_{\mathsf{InqI}} \chi$, then $\Phi, \alpha \not\vdash_{\mathsf{InqI}}
\chi$ for some resolution $\alpha \in \mathcal{R}(\psi)$. -/
theorem exists_mem_resolutions_not_provable {Φ : Set (Formula P)} {ψ χ : Formula P}
    (hnot : ¬ Provable (insert ψ Φ) χ) :
    ∃ α ∈ ψ.resolutions, ¬ Provable (insert α Φ) χ := by
  by_contra hall
  push Not at hall
  apply hnot
  have hnf : Provable (insert ψ Φ) (Formula.bigLori ψ.resolutions) :=
    (provable_equiv_bigLori_resolutions ψ).1.mono
      (Set.singleton_subset_iff.mpr (Set.mem_insert ψ Φ))
  refine bigLoriElim ψ.resolutions_ne_nil (fun α hα ↦ ?_) hnf
  exact (hall α hα).mono (Set.insert_subset_insert (Set.subset_insert ψ Φ))

/-- If $\Phi \not\vdash_{\mathsf{InqI}} \psi$, then there exists a set $\Gamma$ of standard formulas
containing a resolution $\alpha \in \mathcal{R}(\varphi)$ for each $\varphi \in \Phi$ such that
$\Gamma \not\vdash_{\mathsf{InqI}} \psi$. -/
theorem traceable_deduction_failure {Φ : Set (Formula P)} {ψ : Formula P}
    (hnot : ¬ Provable Φ ψ) :
    ∃ Γ : Set (Formula P),
      (∀ γ ∈ Γ, γ.IsStandard) ∧
      (∀ φ ∈ Φ, ∃ α ∈ φ.resolutions, α ∈ Γ) ∧
      ¬ Provable Γ ψ := by
  obtain ⟨Γ, hstd, _, hres, hΓnot⟩ :=
    zorn_traceable_failure (D := Provable) Provable.mono Provable.exists_finset_subset
      (fun _ h ↦ exists_mem_resolutions_not_provable h) hnot
  exact ⟨Γ, hstd, hres, hΓnot⟩

/-- $\Phi \models_{\mathsf{InqI}} \psi \implies \Phi \vdash_{\mathsf{InqI}} \psi$. -/
theorem strong_completeness {Φ : Set (Formula P)} {ψ : Formula P}
    (hent : Entails.{u, u} Φ ψ) : Provable Φ ψ := by
  by_contra hnot
  obtain ⟨Γ, hΓstd, hΓres, hΓnot⟩ := traceable_deduction_failure hnot
  let Γ' : Set (IntFormula P) := Formula.toIntFormula '' Γ
  have hΓ_eq : Formula.ofIntFormula '' Γ' = Γ := by
    ext x
    constructor
    · rintro ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩
      rwa [Formula.ofIntFormula_toIntFormula (hΓstd γ hγ)]
    · intro hx
      exact ⟨x.toIntFormula, ⟨x, hx, rfl⟩, Formula.ofIntFormula_toIntFormula (hΓstd x hx)⟩
  have hnot_res : ∀ α ∈ ψ.resolutions, ¬ IntProvable Γ' α.toIntFormula := by
    intro α hα hprov
    apply hΓnot
    have h1 : Provable Γ α := by
      have h2 := Provable.of_intProvable hprov
      rwa [hΓ_eq, Formula.ofIntFormula_toIntFormula
        (Formula.isStandard_of_mem_resolutions hα)] at h2
    exact (bigLoriIntro hα h1).trans (provable_equiv_bigLori_resolutions ψ).2
  let Mc : KripkeModel.{u, u} P := {
    World := HeytingSpectrum (IntLindenbaum Γ')
    instPartialOrder := inferInstance
    val := IntLindenbaum.spectrumValuation Γ'
  }
  have hw_exists : ∀ α ∈ ψ.resolutions, ∃ w : Mc.World,
      (∀ γ ∈ Γ, Truth Mc w γ) ∧ ¬ Truth Mc w α := by
    intro α hα
    have hnot' := hnot_res α hα
    obtain ⟨F₀, hP, _, hnotMem⟩ := Order.PFilter.exists_isPrime_mem_notMem_of_not_le (a := ⊤)
      (fun hle ↦ hnot' (IntLindenbaum.mk_eq_top_iff.mp (top_unique hle)))
    let w : Mc.World := ⟨F₀, hP⟩
    refine ⟨w, fun γ hγ ↦ ?_, fun htr ↦ ?_⟩
    · rw [← Formula.ofIntFormula_toIntFormula (hΓstd γ hγ), truth_ofIntFormula_iff_forces]
      have hmem : γ.toIntFormula ∈ Γ' := ⟨γ, hγ, rfl⟩
      exact IntLindenbaum.validInKripke_spectrumValuation_of_mem hmem w
    · rw [← Formula.ofIntFormula_toIntFormula (Formula.isStandard_of_mem_resolutions hα),
        truth_ofIntFormula_iff_forces, IntLindenbaum.forces_spectrumValuation_iff] at htr
      exact hnotMem htr
  let t : Team Mc := {w | ∃ α ∈ ψ.resolutions, (∀ γ ∈ Γ, Truth Mc w γ) ∧ ¬ Truth Mc w α}
  have htΦ : ∀ φ ∈ Φ, Supports Mc t φ := by
    intro φ hφ
    obtain ⟨α, hαres, hαΓ⟩ := hΓres φ hφ
    have hαt : Supports Mc t α := by
      rw [(hΓstd α hαΓ).isTruthConditional Mc t]
      rintro w ⟨_, _, hwΓ, _⟩
      exact hwΓ α hαΓ
    exact (supports_iff_exists_mem_resolutions Mc t φ).mpr ⟨α, hαres, hαt⟩
  have htψ : Supports Mc t ψ := hent Mc t htΦ
  obtain ⟨α, hα, htα⟩ := (supports_iff_exists_mem_resolutions Mc t ψ).mp htψ
  obtain ⟨w, hwΓ, hwnα⟩ := hw_exists α hα
  have hwt : w ∈ t := ⟨α, hα, hwΓ, hwnα⟩
  exact hwnα (htα.anti (Set.singleton_subset_iff.mpr hwt))

/-- Full soundness and strong completeness equivalence for $\mathsf{InqI}$:
$\Phi \models_{\mathsf{InqI}} \psi \iff \Phi \vdash_{\mathsf{InqI}} \psi$. -/
theorem entails_iff_provable (Φ : Set (Formula P)) (ψ : Formula P) :
    Entails.{u, u} Φ ψ ↔ Provable Φ ψ :=
  ⟨strong_completeness, Provable.entails⟩

end Provable

/-! ### Section 4.5: The $\lor$-Free Fragment $\mathsf{InqI}^-$ -/

/-- Natural deduction system $\Phi \vdash_{\mathsf{InqI}^-} \psi$ for the $\lor$-free fragment
$\mathsf{InqI}^-$, obtained from `Provable` by dropping all rules mentioning $\lor$. -/
inductive LorFreeProvable : Set (Formula P) → Formula P → Prop where
  /-- Assumption rule. -/
  | hyp {Φ : Set (Formula P)} {φ : Formula P} (h : φ ∈ Φ) : LorFreeProvable Φ φ
  /-- Conjunction introduction $(\land\mathsf{i})$. -/
  | andIntro {Φ : Set (Formula P)} {φ ψ : Formula P} :
      LorFreeProvable Φ φ → LorFreeProvable Φ ψ → LorFreeProvable Φ (.and φ ψ)
  /-- Conjunction left elimination $(\land\mathsf{e}_1)$. -/
  | andElimLeft {Φ : Set (Formula P)} {φ ψ : Formula P} :
      LorFreeProvable Φ (.and φ ψ) → LorFreeProvable Φ φ
  /-- Conjunction right elimination $(\land\mathsf{e}_2)$. -/
  | andElimRight {Φ : Set (Formula P)} {φ ψ : Formula P} :
      LorFreeProvable Φ (.and φ ψ) → LorFreeProvable Φ ψ
  /-- Implication introduction $(\to\mathsf{i})$. -/
  | impIntro {Φ : Set (Formula P)} {φ ψ : Formula P} :
      LorFreeProvable (insert φ Φ) ψ → LorFreeProvable Φ (.imp φ ψ)
  /-- Implication elimination $(\to\mathsf{e})$. -/
  | impElim {Φ : Set (Formula P)} {φ ψ : Formula P} :
      LorFreeProvable Φ φ → LorFreeProvable Φ (.imp φ ψ) → LorFreeProvable Φ ψ
  /-- Inquisitive disjunction left introduction $(\lori\mathsf{i}_1)$. -/
  | loriIntroLeft {Φ : Set (Formula P)} {φ ψ : Formula P} :
      LorFreeProvable Φ φ → LorFreeProvable Φ (.lori φ ψ)
  /-- Inquisitive disjunction right introduction $(\lori\mathsf{i}_2)$. -/
  | loriIntroRight {Φ : Set (Formula P)} {φ ψ : Formula P} :
      LorFreeProvable Φ ψ → LorFreeProvable Φ (.lori φ ψ)
  /-- Inquisitive disjunction elimination $(\lori\mathsf{e})$. -/
  | loriElim {Φ : Set (Formula P)} {φ ψ χ : Formula P} :
      LorFreeProvable (insert φ Φ) χ → LorFreeProvable (insert ψ Φ) χ →
      LorFreeProvable Φ (.lori φ ψ) → LorFreeProvable Φ χ
  /-- Falsum elimination $(\bot\mathsf{e})$. -/
  | botElim {Φ : Set (Formula P)} {φ : Formula P} :
      LorFreeProvable Φ .bot → LorFreeProvable Φ φ
  /-- Split rule $(\mathsf{S})$ for $\lor$-free standard antecedents $\alpha$. -/
  | splitRule {Φ : Set (Formula P)} {α φ ψ : Formula P} (hα : α.IsStandard)
      (hα_lf : α.IsLorFree) :
      LorFreeProvable Φ (.imp α (.lori φ ψ)) →
      LorFreeProvable Φ (.lori (.imp α φ) (.imp α ψ))

namespace LorFreeProvable

/-- Every `LorFreeProvable` derivation is in particular a `Provable` derivation. -/
theorem toProvable {Φ : Set (Formula P)} {ψ : Formula P} (h : LorFreeProvable Φ ψ) :
    Provable Φ ψ := by
  induction h with
  | hyp hm => exact .hyp hm
  | andIntro _ _ ih₁ ih₂ => exact .andIntro ih₁ ih₂
  | andElimLeft _ ih => exact .andElimLeft ih
  | andElimRight _ ih => exact .andElimRight ih
  | impIntro _ ih => exact .impIntro ih
  | impElim _ _ ih₁ ih₂ => exact .impElim ih₁ ih₂
  | loriIntroLeft _ ih => exact .loriIntroLeft ih
  | loriIntroRight _ ih => exact .loriIntroRight ih
  | loriElim _ _ _ ih₁ ih₂ ih₃ => exact .loriElim ih₁ ih₂ ih₃
  | botElim _ ih => exact .botElim ih
  | splitRule hα _ _ ih => exact .splitRule hα ih

/-- Soundness of $\vdash_{\mathsf{InqI}^-}$. -/
theorem entails {Φ : Set (Formula P)} {ψ : Formula P} (h : LorFreeProvable Φ ψ) :
    Entails.{u, v} Φ ψ :=
  h.toProvable.entails

/-- Weakening for `LorFreeProvable`. -/
theorem mono {Φ Ψ : Set (Formula P)} {φ : Formula P}
    (h : LorFreeProvable Φ φ) (hsub : Φ ⊆ Ψ) : LorFreeProvable Ψ φ := by
  induction h generalizing Ψ with
  | hyp hm => exact .hyp (hsub hm)
  | andIntro _ _ ih₁ ih₂ => exact .andIntro (ih₁ hsub) (ih₂ hsub)
  | andElimLeft _ ih => exact .andElimLeft (ih hsub)
  | andElimRight _ ih => exact .andElimRight (ih hsub)
  | impIntro _ ih => exact .impIntro (ih (Set.insert_subset_insert hsub))
  | impElim _ _ ih₁ ih₂ => exact .impElim (ih₁ hsub) (ih₂ hsub)
  | loriIntroLeft _ ih => exact .loriIntroLeft (ih hsub)
  | loriIntroRight _ ih => exact .loriIntroRight (ih hsub)
  | loriElim _ _ _ ih₁ ih₂ ih₃ =>
    exact .loriElim (ih₁ (Set.insert_subset_insert hsub))
      (ih₂ (Set.insert_subset_insert hsub)) (ih₃ hsub)
  | botElim _ ih => exact .botElim (ih hsub)
  | splitRule hα hlf _ ih => exact .splitRule hα hlf (ih hsub)

/-- Cut rule for `LorFreeProvable`. -/
theorem cut {Φ Δ : Set (Formula P)} {φ : Formula P}
    (h : LorFreeProvable Δ φ) (hΔ : ∀ δ ∈ Δ, LorFreeProvable Φ δ) : LorFreeProvable Φ φ := by
  induction h generalizing Φ with
  | hyp hm => exact hΔ _ hm
  | andIntro _ _ ih₁ ih₂ => exact .andIntro (ih₁ hΔ) (ih₂ hΔ)
  | andElimLeft _ ih => exact .andElimLeft (ih hΔ)
  | andElimRight _ ih => exact .andElimRight (ih hΔ)
  | impIntro _ ih =>
    exact .impIntro (ih fun δ hδ ↦ (Set.mem_insert_iff.mp hδ).elim
      (fun h ↦ h ▸ .hyp (Set.mem_insert _ _)) (fun h ↦ (hΔ δ h).mono (Set.subset_insert _ _)))
  | impElim _ _ ih₁ ih₂ => exact .impElim (ih₁ hΔ) (ih₂ hΔ)
  | loriIntroLeft _ ih => exact .loriIntroLeft (ih hΔ)
  | loriIntroRight _ ih => exact .loriIntroRight (ih hΔ)
  | loriElim _ _ _ ih₁ ih₂ ih₃ =>
    refine .loriElim ?_ ?_ (ih₃ hΔ)
    · exact ih₁ fun δ hδ ↦ (Set.mem_insert_iff.mp hδ).elim
        (fun h ↦ h ▸ .hyp (Set.mem_insert _ _)) (fun h ↦ (hΔ δ h).mono (Set.subset_insert _ _))
    · exact ih₂ fun δ hδ ↦ (Set.mem_insert_iff.mp hδ).elim
        (fun h ↦ h ▸ .hyp (Set.mem_insert _ _)) (fun h ↦ (hΔ δ h).mono (Set.subset_insert _ _))
  | botElim _ ih => exact .botElim (ih hΔ)
  | splitRule hα hlf _ ih => exact .splitRule hα hlf (ih hΔ)

/-- Single-premise transitivity for `LorFreeProvable`. -/
theorem trans {Φ : Set (Formula P)} {φ ψ : Formula P}
    (h1 : LorFreeProvable Φ φ) (h2 : LorFreeProvable {φ} ψ) : LorFreeProvable Φ ψ :=
  h2.cut fun _ h ↦ (Set.mem_singleton_iff.mp h) ▸ h1

/-- Compactness for `LorFreeProvable`. -/
theorem exists_finset_subset {Φ : Set (Formula P)} {φ : Formula P} (h : LorFreeProvable Φ φ) :
    ∃ s : Finset (Formula P),
      (s : Set (Formula P)) ⊆ Φ ∧ LorFreeProvable (s : Set (Formula P)) φ := by
  classical
  induction h with
  | @hyp Φ φ hm => exact ⟨{φ}, by simp [hm], .hyp (by simp)⟩
  | andIntro _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨s₁, hs₁, hp₁⟩; rcases ih₂ with ⟨s₂, hs₂, hp₂⟩
    exact ⟨s₁ ∪ s₂, by simp [Set.union_subset, hs₁, hs₂],
      .andIntro (hp₁.mono (by simp)) (hp₂.mono (by simp))⟩
  | andElimLeft _ ih => rcases ih with ⟨s, hs, hp⟩; exact ⟨s, hs, .andElimLeft hp⟩
  | andElimRight _ ih => rcases ih with ⟨s, hs, hp⟩; exact ⟨s, hs, .andElimRight hp⟩
  | @impIntro Φ φ ψ _ ih =>
    rcases ih with ⟨s, hs, hp⟩
    refine ⟨s.erase φ, fun x hx ↦ ?_, .impIntro (hp.mono ?_)⟩
    · have hx' := Finset.mem_coe.mp hx
      exact (Set.mem_insert_iff.mp
        (hs (Finset.mem_coe.mpr (Finset.mem_erase.mp hx').2))).resolve_left
        (Finset.mem_erase.mp hx').1
    · intro x hx
      by_cases hxf : x = φ
      · subst hxf; exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hxf, hx⟩))
  | impElim _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨s₁, hs₁, hp₁⟩; rcases ih₂ with ⟨s₂, hs₂, hp₂⟩
    exact ⟨s₁ ∪ s₂, by simp [Set.union_subset, hs₁, hs₂],
      .impElim (hp₁.mono (by simp)) (hp₂.mono (by simp))⟩
  | loriIntroLeft _ ih => rcases ih with ⟨s, hs, hp⟩; exact ⟨s, hs, .loriIntroLeft hp⟩
  | loriIntroRight _ ih => rcases ih with ⟨s, hs, hp⟩; exact ⟨s, hs, .loriIntroRight hp⟩
  | @loriElim Φ φ ψ χ _ _ _ ih₁ ih₂ ih₃ =>
    rcases ih₁ with ⟨s₁, hs₁, hp₁⟩
    rcases ih₂ with ⟨s₂, hs₂, hp₂⟩
    rcases ih₃ with ⟨s₃, hs₃, hp₃⟩
    obtain ⟨hsub, h1, h2, h3⟩ := Provable.finset_elim_pack hs₁ hs₂ hs₃
    exact ⟨s₁.erase φ ∪ s₂.erase ψ ∪ s₃, hsub,
      .loriElim (hp₁.mono h1) (hp₂.mono h2) (hp₃.mono h3)⟩
  | botElim _ ih => rcases ih with ⟨s, hs, hp⟩; exact ⟨s, hs, .botElim hp⟩
  | splitRule hα hlf _ ih => rcases ih with ⟨s, hs, hp⟩; exact ⟨s, hs, .splitRule hα hlf hp⟩

/-- Translation of intuitionistic propositional formulas `IntFormula P` into the $\lor$-free
fragment by translating intuitionistic `.or` as inquisitive `.lori`. -/
def ofIntFormulaAsLori : IntFormula P → Formula P
  | .var p => .var p
  | .bot => .bot
  | .and φ ψ => .and (ofIntFormulaAsLori φ) (ofIntFormulaAsLori ψ)
  | .or φ ψ => .lori (ofIntFormulaAsLori φ) (ofIntFormulaAsLori ψ)
  | .imp φ ψ => .imp (ofIntFormulaAsLori φ) (ofIntFormulaAsLori ψ)

/-- Every `IntProvable Γ α` translates into `LorFreeProvable` with `.lori` as disjunction. -/
theorem of_intProvable_asLori {Γ : Set (IntFormula P)} {α : IntFormula P} (h : IntProvable Γ α) :
    LorFreeProvable (ofIntFormulaAsLori '' Γ) (ofIntFormulaAsLori α) := by
  induction h with
  | hyp hm => exact .hyp ⟨_, hm, rfl⟩
  | mp _ _ ih₁ ih₂ => exact .impElim ih₂ ih₁
  | axI1 _ _ => exact .impIntro (.impIntro (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
  | axI2 _ _ _ =>
    refine .impIntro (.impIntro (.impIntro ?_))
    exact .impElim (.impElim (.hyp (Set.mem_insert _ _))
        (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
      (.impElim (.hyp (Set.mem_insert _ _))
        (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))))
  | axC1 _ _ => exact .impIntro (.andElimLeft (.hyp (Set.mem_insert _ _)))
  | axC2 _ _ => exact .impIntro (.andElimRight (.hyp (Set.mem_insert _ _)))
  | axC3 _ _ =>
    exact .impIntro (.impIntro (.andIntro
      (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) (.hyp (Set.mem_insert _ _))))
  | axD1 _ _ => exact .impIntro (.loriIntroLeft (.hyp (Set.mem_insert _ _)))
  | axD2 _ _ => exact .impIntro (.loriIntroRight (.hyp (Set.mem_insert _ _)))
  | axD3 _ _ _ =>
    refine .impIntro (.impIntro (.impIntro ?_))
    exact .loriElim
      (.impElim (.hyp (Set.mem_insert _ _))
        (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
          (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))))
      (.impElim (.hyp (Set.mem_insert _ _))
        (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))))
      (.hyp (Set.mem_insert _ _))
  | axEFQ _ => exact .impIntro (.botElim (.hyp (Set.mem_insert _ _)))

/-- On a formula `α` that is both standard and $\lor$-free,
`ofIntFormulaAsLori α.toIntFormula = α`. -/
theorem ofIntFormulaAsLori_toIntFormula {α : Formula P} (hstd : α.IsStandard)
    (hlf : α.IsLorFree) : ofIntFormulaAsLori α.toIntFormula = α := by
  induction α with
  | var _ | bot => rfl
  | and _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    simp [ofIntFormulaAsLori, ih₁ hstd.1 hlf.1, ih₂ hstd.2 hlf.2]
  | lor _ _ => exact hlf.elim
  | lori _ _ => exact hstd.elim

/-- Introduction of `bigLori l` in `LorFreeProvable`. -/
theorem bigLoriIntro {Φ : Set (Formula P)} {l : List (Formula P)} {α : Formula P}
    (hmem : α ∈ l) (hα : LorFreeProvable Φ α) : LorFreeProvable Φ (Formula.bigLori l) := by
  induction l with
  | nil => cases hmem
  | cons a r ih =>
    cases r with
    | nil => simp only [List.mem_singleton] at hmem; subst hmem; exact hα
    | cons b r' =>
      rw [Formula.bigLori_cons_cons]
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact .loriIntroLeft hα
      · exact .loriIntroRight (ih hmem')

/-- Elimination of `bigLori l` in `LorFreeProvable`. -/
theorem bigLoriElim {Φ : Set (Formula P)} {l : List (Formula P)} {χ : Formula P}
    (hl : l ≠ []) (h : ∀ α ∈ l, LorFreeProvable (insert α Φ) χ)
    (hbig : LorFreeProvable Φ (Formula.bigLori l)) : LorFreeProvable Φ χ := by
  induction l generalizing Φ with
  | nil => exact absurd rfl hl
  | cons a r ih =>
    cases r with
    | nil =>
      exact (h a (List.mem_cons_self ..)).cut fun x hx ↦
        (Set.mem_insert_iff.mp hx).elim (fun hx' ↦ hx' ▸ hbig) .hyp
    | cons b r' =>
      rw [Formula.bigLori_cons_cons] at hbig
      refine .loriElim (h a (List.mem_cons_self ..)) ?_ hbig
      refine ih (List.cons_ne_nil b r') ?_ (.hyp (Set.mem_insert _ _))
      intro α hα
      exact (h α (List.mem_cons_of_mem _ hα)).mono
        (Set.insert_subset_insert (Set.subset_insert _ _))

/-- Provable equivalence in $\mathsf{InqI}^-$ between a $\lor$-free formula $\varphi$ and
`Formula.bigLori φ.resolutions`. -/
theorem provable_equiv_bigLori_resolutions {φ : Formula P} (hφ : φ.IsLorFree) :
    LorFreeProvable {φ} (Formula.bigLori φ.resolutions) ∧
    LorFreeProvable {Formula.bigLori φ.resolutions} φ := by
  have hlori_pair : ∀ {a b c : Formula P},
      LorFreeProvable {a} c → LorFreeProvable {b} c → LorFreeProvable {Formula.lori a b} c :=
    fun h1 h2 ↦ .loriElim (h1.mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))
      (h2.mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))) (.hyp rfl)
  have h_append : ∀ {l₁ l₂ : List (Formula P)}, l₁ ≠ [] → l₂ ≠ [] →
      LorFreeProvable {.lori (Formula.bigLori l₁) (Formula.bigLori l₂)}
        (Formula.bigLori (Formula.listUnion l₁ l₂)) ∧
      LorFreeProvable {Formula.bigLori (Formula.listUnion l₁ l₂)}
        (.lori (Formula.bigLori l₁) (Formula.bigLori l₂)) := by
    intro l₁ l₂ h₁ h₂
    constructor
    · refine hlori_pair ?_ ?_
      · exact bigLoriElim h₁ (fun α hα ↦ bigLoriIntro (Formula.mem_listUnion_iff.mpr (Or.inl hα))
          (.hyp (Set.mem_insert _ _))) (.hyp rfl)
      · exact bigLoriElim h₂ (fun β hβ ↦ bigLoriIntro (Formula.mem_listUnion_iff.mpr (Or.inr hβ))
          (.hyp (Set.mem_insert _ _))) (.hyp rfl)
    · refine bigLoriElim (Formula.listUnion_ne_nil l₂ h₁) (fun γ hγ ↦ ?_) (.hyp rfl)
      rcases Formula.mem_listUnion_iff.mp hγ with hγ₁ | hγ₂
      · exact .loriIntroLeft (bigLoriIntro hγ₁ (.hyp (Set.mem_insert _ _)))
      · exact .loriIntroRight (bigLoriIntro hγ₂ (.hyp (Set.mem_insert _ _)))
  have h_and : ∀ {l₁ l₂ : List (Formula P)}, l₁ ≠ [] → l₂ ≠ [] →
      LorFreeProvable {.and (Formula.bigLori l₁) (Formula.bigLori l₂)}
        (Formula.bigLori (l₁.flatMap fun α ↦ l₂.map (Formula.and α))) ∧
      LorFreeProvable {Formula.bigLori (l₁.flatMap fun α ↦ l₂.map (Formula.and α))}
        (.and (Formula.bigLori l₁) (Formula.bigLori l₂)) := by
    intro l₁ l₂ h₁ h₂
    have hne : (l₁.flatMap fun α ↦ l₂.map (Formula.and α)) ≠ [] := by
      obtain ⟨α, hα⟩ := List.exists_mem_of_ne_nil l₁ h₁
      obtain ⟨β, hβ⟩ := List.exists_mem_of_ne_nil l₂ h₂
      exact List.ne_nil_of_mem (List.mem_flatMap.mpr ⟨α, hα, List.mem_map.mpr ⟨β, hβ, rfl⟩⟩)
    constructor
    · refine bigLoriElim h₁ (fun α hα ↦ ?_) (.andElimLeft (.hyp rfl))
      refine bigLoriElim h₂ (fun β hβ ↦ ?_) (.andElimRight (.hyp (Set.mem_insert_of_mem _ rfl)))
      exact bigLoriIntro (List.mem_flatMap.mpr ⟨α, hα, List.mem_map.mpr ⟨β, hβ, rfl⟩⟩)
        (.andIntro (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
          (.hyp (Set.mem_insert _ _)))
    · refine bigLoriElim hne (fun γ hγ ↦ ?_) (.hyp rfl)
      rcases List.mem_flatMap.mp hγ with ⟨α, hα, hγ'⟩
      rcases List.mem_map.mp hγ' with ⟨β, hβ, rfl⟩
      exact .andIntro (bigLoriIntro hα (.andElimLeft (.hyp (Set.mem_insert _ _))))
        (bigLoriIntro hβ (.andElimRight (.hyp (Set.mem_insert _ _))))
  have h_imp : ∀ {xs ys : List (Formula P)}, xs ≠ [] → ys ≠ [] →
      (∀ α ∈ xs, α.IsStandard ∧ α.IsLorFree) →
      LorFreeProvable {.imp (Formula.bigLori xs) (Formula.bigLori ys)}
        (Formula.bigLori (Formula.impResLists xs ys)) ∧
      LorFreeProvable {Formula.bigLori (Formula.impResLists xs ys)}
        (.imp (Formula.bigLori xs) (Formula.bigLori ys)) := by
    have hsplitList : ∀ (α : Formula P) (zs : List (Formula P)), α.IsStandard → α.IsLorFree →
        zs ≠ [] →
        LorFreeProvable {.imp α (Formula.bigLori zs)}
          (Formula.bigLori (zs.map (Formula.imp α))) ∧
        LorFreeProvable {Formula.bigLori (zs.map (Formula.imp α))}
          (.imp α (Formula.bigLori zs)) := by
      intro α zs hα hlf
      induction zs with
      | nil => intro h; exact absurd rfl h
      | cons b r ih =>
        intro _
        cases r with
        | nil => exact ⟨.hyp rfl, .hyp rfl⟩
        | cons c r' =>
          rw [Formula.bigLori_cons_cons, List.map_cons, List.map_cons, Formula.bigLori_cons_cons]
          have hih := ih (List.cons_ne_nil c r')
          constructor
          · refine .loriElim (.loriIntroLeft (.hyp (Set.mem_insert _ _))) ?_
              (.splitRule hα hlf (.hyp rfl))
            exact .loriIntroRight (hih.1.mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))
          · refine hlori_pair
              (.impIntro (.loriIntroLeft (.impElim (.hyp (Set.mem_insert _ _))
                (.hyp (Set.mem_insert_of_mem _ rfl))))) ?_
            exact .impIntro (.loriIntroRight (.impElim (.hyp (Set.mem_insert _ _))
              (hih.2.mono (Set.subset_insert _ _))))
    intro xs
    induction xs with
    | nil => intro _ h; exact absurd rfl h
    | cons α r ih =>
      intro ys _ hys hstd
      cases r with
      | nil =>
        exact hsplitList α ys (hstd α (List.mem_cons_self ..)).1
          (hstd α (List.mem_cons_self ..)).2 hys
      | cons α' r' =>
        have hrne : α' :: r' ≠ [] := List.cons_ne_nil α' r'
        have hih := ih hrne hys fun x hx ↦ hstd x (List.mem_cons_of_mem _ hx)
        have h1 := hsplitList α ys (hstd α (List.mem_cons_self ..)).1
          (hstd α (List.mem_cons_self ..)).2 hys
        have hstep1 : LorFreeProvable {(.imp (.lori α (Formula.bigLori (α' :: r')))
            (Formula.bigLori ys))}
            (.and (.imp α (Formula.bigLori ys))
              (.imp (Formula.bigLori (α' :: r')) (Formula.bigLori ys))) :=
          .andIntro
            (.impIntro (.impElim (.loriIntroLeft (.hyp (Set.mem_insert _ _)))
              (.hyp (Set.mem_insert_of_mem _ rfl))))
            (.impIntro (.impElim (.loriIntroRight (.hyp (Set.mem_insert _ _)))
              (.hyp (Set.mem_insert_of_mem _ rfl))))
        have hstep2 : LorFreeProvable {(.and (.imp α (Formula.bigLori ys))
              (.imp (Formula.bigLori (α' :: r')) (Formula.bigLori ys)))}
            (.imp (.lori α (Formula.bigLori (α' :: r'))) (Formula.bigLori ys)) := by
          refine .impIntro (.loriElim ?_ ?_ (.hyp (Set.mem_insert _ _)))
          · exact .impElim (.hyp (Set.mem_insert _ _))
              (.andElimLeft (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))))
          · exact .impElim (.hyp (Set.mem_insert _ _))
              (.andElimRight (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))))
        have hdist := h_and (l₁ := ys.map (Formula.imp α))
          (l₂ := Formula.impResLists (α' :: r') ys) (by simp [hys])
          (Formula.impResLists_ne_nil (α' :: r') hys)
        have hlisteq : ((ys.map (Formula.imp α)).flatMap
            fun x ↦ (Formula.impResLists (α' :: r') ys).map (Formula.and x)) =
            Formula.impResLists (α :: α' :: r') ys := by
          simp [Formula.impResLists_cons_cons, List.flatMap_map]
        rw [hlisteq] at hdist
        rw [Formula.bigLori_cons_cons]
        refine ⟨hstep1.trans ((LorFreeProvable.andIntro
            ((LorFreeProvable.andElimLeft (.hyp rfl)).trans h1.1)
            ((LorFreeProvable.andElimRight (.hyp rfl)).trans hih.1)).trans hdist.1),
          hdist.2.trans ((LorFreeProvable.andIntro
            ((LorFreeProvable.andElimLeft (.hyp rfl)).trans h1.2)
            ((LorFreeProvable.andElimRight (.hyp rfl)).trans hih.2)).trans hstep2)⟩
  induction φ with
  | var _ | bot => exact ⟨.hyp rfl, .hyp rfl⟩
  | lor _ _ => exact hφ.elim
  | and ψ χ ih₁ ih₂ =>
    have h1 := ih₁ hφ.1; have h2 := ih₂ hφ.2
    have hd := h_and ψ.resolutions_ne_nil χ.resolutions_ne_nil
    exact ⟨(LorFreeProvable.andIntro ((LorFreeProvable.andElimLeft (.hyp rfl)).trans h1.1)
        ((LorFreeProvable.andElimRight (.hyp rfl)).trans h2.1)).trans hd.1,
      hd.2.trans (LorFreeProvable.andIntro ((LorFreeProvable.andElimLeft (.hyp rfl)).trans h1.2)
        ((LorFreeProvable.andElimRight (.hyp rfl)).trans h2.2))⟩
  | imp ψ χ ih₁ ih₂ =>
    have h1 := ih₁ hφ.1; have h2 := ih₂ hφ.2
    have hd := h_imp ψ.resolutions_ne_nil χ.resolutions_ne_nil fun α hα ↦
      ⟨Formula.isStandard_of_mem_resolutions hα,
       Formula.isLorFree_of_mem_resolutions hφ.1 hα⟩
    refine ⟨(LorFreeProvable.impIntro ?_).trans hd.1, hd.2.trans (LorFreeProvable.impIntro ?_)⟩
    · exact (LorFreeProvable.impElim
        (h1.2.mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))
        (.hyp (Set.mem_insert_of_mem _ rfl))).trans h2.1
    · exact (LorFreeProvable.impElim
        (h1.1.mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))
        (.hyp (Set.mem_insert_of_mem _ rfl))).trans h2.2
  | lori ψ χ ih₁ ih₂ =>
    have h1 := ih₁ hφ.1; have h2 := ih₂ hφ.2
    have hd := h_append ψ.resolutions_ne_nil χ.resolutions_ne_nil
    exact ⟨(hlori_pair (.loriIntroLeft h1.1) (.loriIntroRight h2.1)).trans hd.1,
      hd.2.trans (hlori_pair (.loriIntroLeft h1.2) (.loriIntroRight h2.2))⟩

/-- Soundness and strong completeness for the $\lor$-free
fragment $\mathsf{InqI}^-$: for all $\lor$-free formulas $\Phi \cup \{\psi\}$,
$\Phi \models_{\mathsf{InqI}} \psi \iff \Phi \vdash_{\mathsf{InqI}^-} \psi$. -/
theorem lorFree_soundness_and_completeness {Φ : Set (Formula P)} {ψ : Formula P}
    (hΦ : ∀ φ ∈ Φ, φ.IsLorFree) (hψ : ψ.IsLorFree) :
    Entails.{u, u} Φ ψ ↔ LorFreeProvable Φ ψ := by
  refine ⟨fun hent ↦ ?_, LorFreeProvable.entails⟩
  by_contra hnot
  have hspec : ∀ {Δ : Set (Formula P)} {θ : Formula P}, θ ∈ Φ →
      ¬ LorFreeProvable (insert θ Δ) ψ → ∃ α ∈ θ.resolutions, ¬ LorFreeProvable (insert α Δ) ψ := by
    intro Δ θ hθΦ hnot'
    by_contra hall
    push Not at hall
    apply hnot'
    have hnf : LorFreeProvable (insert θ Δ) (Formula.bigLori θ.resolutions) :=
      (provable_equiv_bigLori_resolutions (hΦ θ hθΦ)).1.mono
        (Set.singleton_subset_iff.mpr (Set.mem_insert θ Δ))
    refine bigLoriElim θ.resolutions_ne_nil (fun α hα ↦ ?_) hnf
    exact (hall α hα).mono (Set.insert_subset_insert (Set.subset_insert θ Δ))
  obtain ⟨Γ, hΓstd, hΓsrc, hΓres, hΓnot⟩ :=
    zorn_traceable_failure (D := LorFreeProvable) LorFreeProvable.mono
      LorFreeProvable.exists_finset_subset hspec hnot
  have hΓlf : ∀ γ ∈ Γ, γ.IsLorFree := fun γ hγ ↦ by
    obtain ⟨φ, hφΦ, hγres⟩ := hΓsrc γ hγ
    exact Formula.isLorFree_of_mem_resolutions (hΦ φ hφΦ) hγres
  let Γ' : Set (IntFormula P) := Formula.toIntFormula '' Γ
  have hΓ_eq : ofIntFormulaAsLori '' Γ' = Γ := by
    ext x
    constructor
    · rintro ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩
      rwa [ofIntFormulaAsLori_toIntFormula (hΓstd γ hγ) (hΓlf γ hγ)]
    · intro hx
      exact ⟨x.toIntFormula, ⟨x, hx, rfl⟩,
        ofIntFormulaAsLori_toIntFormula (hΓstd x hx) (hΓlf x hx)⟩
  have hnot_res : ∀ α ∈ ψ.resolutions, ¬ IntProvable Γ' α.toIntFormula := by
    intro α hα hprov
    apply hΓnot
    have h1 : LorFreeProvable Γ α := by
      have h2 := of_intProvable_asLori hprov
      rwa [hΓ_eq, ofIntFormulaAsLori_toIntFormula (Formula.isStandard_of_mem_resolutions hα)
        (Formula.isLorFree_of_mem_resolutions hψ hα)] at h2
    exact (bigLoriIntro hα h1).trans (provable_equiv_bigLori_resolutions hψ).2
  let Mc : KripkeModel.{u, u} P := {
    World := HeytingSpectrum (IntLindenbaum Γ')
    instPartialOrder := inferInstance
    val := IntLindenbaum.spectrumValuation Γ'
  }
  have hw_exists : ∀ α ∈ ψ.resolutions, ∃ w : Mc.World,
      (∀ γ ∈ Γ, Truth Mc w γ) ∧ ¬ Truth Mc w α := by
    intro α hα
    obtain ⟨F₀, hP, _, hnotMem⟩ := Order.PFilter.exists_isPrime_mem_notMem_of_not_le (a := ⊤)
      (fun hle ↦ hnot_res α hα (IntLindenbaum.mk_eq_top_iff.mp (top_unique hle)))
    let w : Mc.World := ⟨F₀, hP⟩
    refine ⟨w, fun γ hγ ↦ ?_, fun htr ↦ ?_⟩
    · rw [← Formula.ofIntFormula_toIntFormula (hΓstd γ hγ), truth_ofIntFormula_iff_forces]
      have hmem : γ.toIntFormula ∈ Γ' := ⟨γ, hγ, rfl⟩
      exact IntLindenbaum.validInKripke_spectrumValuation_of_mem hmem w
    · rw [← Formula.ofIntFormula_toIntFormula (Formula.isStandard_of_mem_resolutions hα),
        truth_ofIntFormula_iff_forces, IntLindenbaum.forces_spectrumValuation_iff] at htr
      exact hnotMem htr
  let t : Team Mc := {w | ∃ α ∈ ψ.resolutions, (∀ γ ∈ Γ, Truth Mc w γ) ∧ ¬ Truth Mc w α}
  have htΦ : ∀ φ ∈ Φ, Supports Mc t φ := by
    intro φ hφ
    obtain ⟨α, hαres, hαΓ⟩ := hΓres φ hφ
    have hαt : Supports Mc t α := by
      rw [(hΓstd α hαΓ).isTruthConditional Mc t]
      rintro w ⟨_, _, hwΓ, _⟩
      exact hwΓ α hαΓ
    exact (supports_iff_exists_mem_resolutions Mc t φ).mpr ⟨α, hαres, hαt⟩
  have htψ : Supports Mc t ψ := hent Mc t htΦ
  obtain ⟨α, hα, htα⟩ := (supports_iff_exists_mem_resolutions Mc t ψ).mp htψ
  obtain ⟨w, hwΓ, hwnα⟩ := hw_exists α hα
  have hwt : w ∈ t := ⟨α, hα, hwΓ, hwnα⟩
  exact hwnα (htα.anti (Set.singleton_subset_iff.mpr hwt))

end LorFreeProvable

/-- The $\lor$-free fragment $\mathsf{InqI}^-$ validates
$(p \to q \lori r) \to (p \to q) \lori (p \to r)$, while substituting $p \mapsto q \lori r$ yields
an invalid formula (showing $\mathsf{InqI}^-$ is not closed under uniform substitution). -/
theorem not_closed_uniform_subst_lorFree {p q r : P} (hqr : q ≠ r) :
    Valid.{u, v} (.imp (.imp (.var p) (.lori (.var q) (.var r)))
      (.lori (.imp (.var p) (.var q)) (.imp (.var p) (.var r)))) ∧
    ¬ Valid.{u, 0} (.imp (.imp (.lori (.var q) (.var r)) (.lori (.var q) (.var r)))
      (.lori (.imp (.lori (.var q) (.var r)) (.var q))
        (.imp (.lori (.var q) (.var r)) (.var r)))) := by
  classical
  constructor
  · rw [valid_def, ← entails_insert_iff_imp]
    intro M t ht
    exact internal_split_property_lori (Formula.isStandard_var p).isTruthConditional M t
      fun _ hx ↦ ht _ (Set.mem_insert_iff.mpr (Or.inl (Set.mem_singleton_iff.mp hx)))
  · intro h
    let po : PartialOrder (ULift Bool) := {
      le := Eq
      lt := fun _ _ ↦ False
      le_refl := fun _ ↦ rfl
      le_trans := fun _ _ _ ↦ Eq.trans
      le_antisymm := fun _ _ h _ ↦ h
      lt_iff_le_not_ge := fun a b ↦ ⟨fun hf ↦ hf.elim, fun ⟨h1, h2⟩ ↦ h2 h1.symm⟩
    }
    let M : KripkeModel.{u, 0} P := {
      World := ULift Bool
      instPartialOrder := po
      val := fun a ↦
        if a = q then @UpperSet.mk _ po.toLE {ULift.up false}
          (fun _ _ hle hm ↦ (show _ = _ from hle) ▸ hm)
        else if a = r then @UpperSet.mk _ po.toLE {ULift.up true}
          (fun _ _ hle hm ↦ (show _ = _ from hle) ▸ hm)
        else @Top.top _ (@UpperSet.instTop _ po.toLE)
    }
    have hid : Supports M Set.univ (.imp (.lori (.var q) (.var r)) (.lori (.var q) (.var r))) :=
      fun _ _ hs ↦ hs
    have hres := valid_iff.mp h M Set.univ Set.univ (subset_upwardClosure M Set.univ) hid
    rcases hres with hq | hr
    · have htrue : Supports M {ULift.up true} (.lori (.var q) (.var r)) := by
        right; intro w hw; rw [Set.mem_singleton_iff.mp hw]
        change ULift.up true ∈ M.val r; simp only [M, hqr.symm, ↓reduceIte]; rfl
      have hsub : ({ULift.up true} : Team M) ⊆ upwardClosure M Set.univ :=
        fun x _ ↦ ⟨x, trivial, rfl⟩
      have hfalse := hq {ULift.up true} hsub htrue (ULift.up true) rfl
      simp only [M, ↓reduceIte] at hfalse
      exact Bool.false_ne_true (congrArg ULift.down (Set.mem_singleton_iff.mp hfalse)).symm
    · have hfalse : Supports M {ULift.up false} (.lori (.var q) (.var r)) := by
        left; intro w hw; rw [Set.mem_singleton_iff.mp hw]
        change ULift.up false ∈ M.val q; simp only [M, ↓reduceIte]; rfl
      have hsub : ({ULift.up false} : Team M) ⊆ upwardClosure M Set.univ :=
        fun x _ ↦ ⟨x, trivial, rfl⟩
      have htrue := hr {ULift.up false} hsub hfalse (ULift.up false) rfl
      simp only [M, hqr.symm, ↓reduceIte] at htrue
      exact Bool.false_ne_true (congrArg ULift.down (Set.mem_singleton_iff.mp htrue))

end NaturalDeduction
end Papers.arxiv_1704_01866
