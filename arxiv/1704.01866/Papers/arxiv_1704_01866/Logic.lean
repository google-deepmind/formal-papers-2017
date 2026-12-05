module

public import Papers.arxiv_1704_01866.Semantics
public import PaperLib.Logic.Intuitionistic.Kripke

import Mathlib.Data.List.Basic

/-!
# Entailment, Split Properties, Normal Form, Finite Model Property, and Truth-Conditionality
(Sections 4.1–4.3)

Complete formalization of Sections 4.1–4.3 of Ciardelli, Iemhoff, and Yang
(*Questions and dependency in intuitionistic logic*, `arXiv:1704.01866v1`):

- Conservativity of $\mathsf{InqI}$ over intuitionistic propositional logic $\mathsf{IPL}$
  (`entails_ofIntFormula_iff_ipl`).
- Semantic deduction theorem (`entails_insert_iff_imp`).
- Disjunction property for standard disjunction $\lor$ (`disjunction_property_lor`).
- Split property (`split_property_lori`), disjunction property (`disjunction_property_lori`),
  equivalence of valid $n$-ary disjunctions (`valid_bigLor_iff_bigLori`), and internal split
  property (`internal_split_property_lori`) for inquisitive disjunction $\lori$, plus separation
  witness between $\lor$ and $\lori$ (Figure 6).
- Inquisitive normal form (`equiv_bigLori_resolutions`) and finite model property
  (`finite_model_property`).
- Truth-conditionality and standard formulas: safe replacement of $\lori$ by $\lor$ outside
  implications (`truth_stdVariant_of_noLoriInImp`), failure inside implications (Figure 6),
  truth-condition coincidence with the standard disjunction of resolutions
  (`truth_iff_bigLor_resolutions`), exact characterization of truth-conditional formulas as
  formulas equivalent to a standard formula (and indeed to one of their own resolutions), and
  closure of truth-conditionality under implication with arbitrary antecedent
  (`isTruthConditional_imp_of_right`).

## Main declarations

- `Papers.arxiv_1704_01866.entails_ofIntFormula_iff_ipl`,
  `Papers.arxiv_1704_01866.entails_insert_iff_imp`: Section 4.1 conservativity and semantic
  deduction.
- `Papers.arxiv_1704_01866.disjunction_property_lor`,
  `Papers.arxiv_1704_01866.split_property_lori`,
  `Papers.arxiv_1704_01866.disjunction_property_lori`,
  `Papers.arxiv_1704_01866.valid_bigLor_iff_bigLori`,
  `Papers.arxiv_1704_01866.internal_split_property_lori`,
  `Papers.arxiv_1704_01866.lor_vs_lori_separation_witness`: Section 4.1 disjunction and split
  properties.
- `Papers.arxiv_1704_01866.equiv_bigLori_resolutions`,
  `Papers.arxiv_1704_01866.finite_model_property`: Section 4.2 inquisitive normal form and finite
  model property.
- `Papers.arxiv_1704_01866.truth_stdVariant_of_noLoriInImp`,
  `Papers.arxiv_1704_01866.truth_iff_bigLor_resolutions`,
  `Papers.arxiv_1704_01866.isTruthConditional_iff_exists_isStandard`,
  `Papers.arxiv_1704_01866.isTruthConditional_iff_exists_mem_resolutions`,
  `Papers.arxiv_1704_01866.isTruthConditional_imp_of_right`: Section 4.3 characterizations of
  truth-conditionality.

## Source correspondence

Corresponds to `QDilL_arXiv.tex` (`arXiv:1704.01866v1`), Sections 4.1–4.3 (lines 1590–1858):
- Section 4.1: `entails_ofIntFormula_iff_ipl` (Theorem 4.2), `entails_insert_iff_imp`
  (Proposition 4.3), `disjunction_property_lor` (Theorem 4.4), `split_property_lori` (Theorem 4.5),
  `disjunction_property_lori` (Corollary 4.6), `valid_bigLor_iff_bigLori` (Corollary 4.7),
  `internal_split_property_lori` (Theorem 4.8), `lor_vs_lori_separation_witness` (Figure 6).
- Section 4.2: `equiv_bigLori_resolutions` (Theorem 4.9), `finite_model_property` (Theorem 4.10).
- Section 4.3: `truth_stdVariant_of_noLoriInImp` (Proposition 4.12), `truth_iff_bigLor_resolutions`
  (Theorem 4.13), `isTruthConditional_iff_exists_isStandard` and
  `isTruthConditional_iff_exists_mem_resolutions` (Corollary 4.14),
  `isTruthConditional_imp_of_right` (Proposition 4.15).
-/

@[expose] public section

universe u v

namespace Papers.arxiv_1704_01866
section LogicAndNormalForm
variable {P : Type u}

/-! ### Helper: Disjoint Union of Two Kripke Models -/

/-- Disjoint union $M_1 \uplus M_2$ of two intuitionistic Kripke models on `M₁.World ⊕ M₂.World`. -/
def sumModel (M₁ M₂ : KripkeModel.{u, v} P) : KripkeModel.{u, v} P :=
  let po : PartialOrder (M₁.World ⊕ M₂.World) := {
    le := fun x y ↦ match x, y with
      | .inl a, .inl b => a ≤ b
      | .inr a, .inr b => a ≤ b
      | _, _ => False
    le_refl := fun x ↦ by cases x <;> exact le_rfl
    le_trans := fun x y z h₁ h₂ ↦ by
      cases x <;> cases y <;> cases z <;> first | exact le_trans h₁ h₂ | cases h₁ | cases h₂
    le_antisymm := fun x y h₁ h₂ ↦ by
      cases x <;> cases y <;> first | exact congrArg _ (le_antisymm h₁ h₂) | cases h₁
  }
  { World := M₁.World ⊕ M₂.World
    instPartialOrder := po
    val := fun p ↦ @UpperSet.mk (M₁.World ⊕ M₂.World) po.toLE
      {x | Sum.elim (· ∈ M₁.val p) (· ∈ M₂.val p) x} (by
        rintro (a | a) (b | b) hle ha
        · exact (M₁.val p).upper hle ha
        · exact False.elim hle
        · exact False.elim hle
        · exact (M₂.val p).upper hle ha) }

/-- Left inclusion into `sumModel M₁ M₂` preserves and reflects support. -/
theorem supports_sumModel_inl_iff (M₁ M₂ : KripkeModel.{u, v} P) (t₁ : Team M₁) (φ : Formula P) :
    Supports M₁ t₁ φ ↔ Supports (sumModel M₁ M₂) ((Sum.inl : M₁.World → _) '' t₁) φ :=
  supports_of_pMorphism (M₂ := sumModel M₁ M₂) (Sum.inl : M₁.World → M₁.World ⊕ M₂.World)
    (fun _ _ h ↦ h)
    (fun a y hle ↦ by
      cases y with
      | inl b => exact ⟨b, hle, rfl⟩
      | inr _ => exact False.elim hle)
    (fun _ _ ↦ Iff.rfl) t₁ φ

/-- Right inclusion into `sumModel M₁ M₂` preserves and reflects support. -/
theorem supports_sumModel_inr_iff (M₁ M₂ : KripkeModel.{u, v} P) (t₂ : Team M₂) (φ : Formula P) :
    Supports M₂ t₂ φ ↔ Supports (sumModel M₁ M₂) ((Sum.inr : M₂.World → _) '' t₂) φ :=
  supports_of_pMorphism (M₂ := sumModel M₁ M₂) (Sum.inr : M₂.World → M₁.World ⊕ M₂.World)
    (fun _ _ h ↦ h)
    (fun a y hle ↦ by
      cases y with
      | inl _ => exact False.elim hle
      | inr b => exact ⟨b, hle, rfl⟩)
    (fun _ _ ↦ Iff.rfl) t₂ φ

/-! ### Section 4.1: Entailment, Conservativity, Deduction, Disjunction and Split Properties -/

/-- Conservativity of $\mathsf{InqI}$ over intuitionistic propositional logic $\mathsf{IPL}$:
for standard formulas $\Gamma \cup \{\psi\} \subseteq \mathcal{L}_!$,
$\Gamma \models_{\mathsf{InqI}} \psi \iff \Gamma \models_{\mathsf{IPL}} \psi$ (equivalently
`IntProvable Γ ψ`). Stated at universe `u` so Kripke completeness of `IntProvable` applies. -/
theorem entails_ofIntFormula_iff_ipl (Γ : Set (IntFormula P)) (ψ : IntFormula P) :
    Entails.{u, u} (Formula.ofIntFormula '' Γ) (Formula.ofIntFormula ψ) ↔
      IntProvable Γ ψ := by
  rw [IntProvable.iff_forall_partialOrder_forces]
  constructor
  · intro h W _ V w hΓ
    let M : KripkeModel.{u, u} P := { World := W, instPartialOrder := inferInstance, val := V }
    have hsup : Supports M {w} (Formula.ofIntFormula ψ) :=
      h M {w} fun φ hφ ↦ by
        rcases hφ with ⟨γ, hγ, rfl⟩
        exact (truth_ofIntFormula_iff_forces M w γ).mpr (hΓ γ hγ)
    exact (truth_ofIntFormula_iff_forces M w ψ).mp hsup
  · intro h M t ht
    rw [(Formula.isStandard_ofIntFormula ψ).isTruthConditional M t]
    intro w hwt
    rw [truth_ofIntFormula_iff_forces]
    refine h M.World M.val w fun γ hγ ↦ ?_
    exact (truth_ofIntFormula_iff_forces M w γ).mp
      ((ht (Formula.ofIntFormula γ) ⟨γ, hγ, rfl⟩).anti (Set.singleton_subset_iff.mpr hwt))

/-- Semantic deduction theorem $\Phi, \psi \models_{\mathsf{InqI}} \chi \iff
\Phi \models_{\mathsf{InqI}} \psi \to \chi$. -/
theorem entails_insert_iff_imp (Φ : Set (Formula P)) (ψ χ : Formula P) :
    Entails.{u, v} (insert ψ Φ) χ ↔ Entails.{u, v} Φ (.imp ψ χ) := by
  constructor
  · intro h M t ht t' ht' hψ
    refine h M t' fun φ hφ ↦ ?_
    rcases Set.mem_insert_iff.mp hφ with rfl | hφΦ
    · exact hψ
    · exact (ht φ hφΦ).extend ht'
  · intro h M t ht
    have hΦ : ∀ φ ∈ Φ, Supports M t φ := fun φ hφ ↦ ht φ (Set.mem_insert_of_mem ψ hφ)
    exact h M t hΦ t (subset_upwardClosure M t) (ht ψ (Set.mem_insert ψ Φ))

/-- Disjunction property for standard disjunction $\lor$:
$\models_{\mathsf{InqI}} \varphi \lor \psi \implies \models_{\mathsf{InqI}} \varphi$ or
$\models_{\mathsf{InqI}} \psi$. -/
theorem disjunction_property_lor {φ ψ : Formula P} (h : Valid.{u, v} (.lor φ ψ)) :
    Valid.{u, v} φ ∨ Valid.{u, v} ψ := by
  by_contra hnot
  rw [not_or] at hnot
  rcases hnot with ⟨h1, h2⟩
  rw [valid_iff] at h1 h2
  push Not at h1 h2
  rcases h1 with ⟨M₁, t₁, ht₁⟩
  rcases h2 with ⟨M₂, t₂, ht₂⟩
  let M : KripkeModel.{u, v} P := addRoot (sumModel M₁ M₂)
  let r : M.World := (⊥ : WithBot (sumModel M₁ M₂).World)
  have hr : Truth M r (.lor φ ψ) := valid_iff.mp h M {r}
  rcases (truth_lor_iff M r φ ψ).mp hr with hφ | hψ
  · have ht₁' : Supports (sumModel M₁ M₂) ((Sum.inl : M₁.World → _) '' t₁) φ := by
      rw [← supports_addRoot_liftTeam_iff]
      exact hφ.extend fun x _ ↦ ⟨r, rfl, (bot_le : (⊥ : WithBot (sumModel M₁ M₂).World) ≤ x)⟩
    exact ht₁ ((supports_sumModel_inl_iff M₁ M₂ t₁ φ).mpr ht₁')
  · have ht₂' : Supports (sumModel M₁ M₂) ((Sum.inr : M₂.World → _) '' t₂) ψ := by
      rw [← supports_addRoot_liftTeam_iff]
      exact hψ.extend fun x _ ↦ ⟨r, rfl, (bot_le : (⊥ : WithBot (sumModel M₁ M₂).World) ≤ x)⟩
    exact ht₂ ((supports_sumModel_inr_iff M₁ M₂ t₂ ψ).mpr ht₂')

/-- Split property for inquisitive disjunction $\lori$: if every $\gamma \in \Gamma$ is
truth-conditional and $\Gamma \models_{\mathsf{InqI}} \varphi \lori \psi$, then
$\Gamma \models_{\mathsf{InqI}} \varphi$ or $\Gamma \models_{\mathsf{InqI}} \psi$. -/
theorem split_property_lori {Γ : Set (Formula P)} {φ ψ : Formula P}
    (hΓ : ∀ γ ∈ Γ, IsTruthConditional.{u, v} γ)
    (h : Entails.{u, v} Γ (.lori φ ψ)) :
    Entails.{u, v} Γ φ ∨ Entails.{u, v} Γ ψ := by
  by_contra hnot
  rw [not_or] at hnot
  rcases hnot with ⟨h1, h2⟩
  rw [entails_iff] at h1 h2
  push Not at h1 h2
  rcases h1 with ⟨M₁, t₁, ht₁Γ, ht₁nφ⟩
  rcases h2 with ⟨M₂, t₂, ht₂Γ, ht₂nψ⟩
  let M : KripkeModel.{u, v} P := sumModel M₁ M₂
  let t : Team M := ((Sum.inl : M₁.World → M.World) '' t₁) ∪ ((Sum.inr : M₂.World → M.World) '' t₂)
  have htΓ : ∀ γ ∈ Γ, Supports M t γ := fun γ hγ ↦ by
    rw [hΓ γ hγ M t]
    rintro w (⟨w₁, hw₁, rfl⟩ | ⟨w₂, hw₂, rfl⟩)
    · exact ((supports_sumModel_inl_iff M₁ M₂ t₁ γ).mp (ht₁Γ γ hγ)).anti
        (Set.singleton_subset_iff.mpr ⟨w₁, hw₁, rfl⟩)
    · exact ((supports_sumModel_inr_iff M₁ M₂ t₂ γ).mp (ht₂Γ γ hγ)).anti
        (Set.singleton_subset_iff.mpr ⟨w₂, hw₂, rfl⟩)
  rcases h M t htΓ with hφ | hψ
  · exact ht₁nφ ((supports_sumModel_inl_iff M₁ M₂ t₁ φ).mpr (hφ.anti Set.subset_union_left))
  · exact ht₂nψ ((supports_sumModel_inr_iff M₁ M₂ t₂ ψ).mpr (hψ.anti Set.subset_union_right))

/-- Disjunction property for inquisitive disjunction $\lori$:
$\models_{\mathsf{InqI}} \varphi \lori \psi \implies \models_{\mathsf{InqI}} \varphi$ or
$\models_{\mathsf{InqI}} \psi$. -/
theorem disjunction_property_lori {φ ψ : Formula P} (h : Valid.{u, v} (.lori φ ψ)) :
    Valid.{u, v} φ ∨ Valid.{u, v} ψ :=
  split_property_lori (fun _ hγ ↦ hγ.elim) h

/-- For any nonempty finite list of formulas $\varphi_1, \dots, \varphi_n \in \mathcal{L}$,
$\models_{\mathsf{InqI}} \varphi_1 \lor \dots \lor \varphi_n \iff
\models_{\mathsf{InqI}} \varphi_1 \lori \dots \lori \varphi_n$. -/
theorem valid_bigLor_iff_bigLori {l : List (Formula P)} (hl : l ≠ []) :
    Valid.{u, v} (Formula.bigLor l) ↔ Valid.{u, v} (Formula.bigLori l) := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a r ih =>
    cases r with
    | nil => rfl
    | cons b r' =>
      have hne : b :: r' ≠ [] := List.cons_ne_nil b r'
      rw [Formula.bigLor_cons_cons, Formula.bigLori_cons_cons]
      constructor
      · intro h
        rcases disjunction_property_lor h with ha | hbr
        · exact valid_iff.mpr fun M t ↦ Or.inl (valid_iff.mp ha M t)
        · exact valid_iff.mpr fun M t ↦ Or.inr (valid_iff.mp ((ih hne).mp hbr) M t)
      · intro h
        rcases disjunction_property_lori h with ha | hbr
        · exact valid_iff.mpr fun M t ↦
            ⟨t, ∅, (Set.union_empty t).symm, valid_iff.mp ha M t, supports_empty M _⟩
        · exact valid_iff.mpr fun M t ↦
            ⟨∅, t, (Set.empty_union t).symm, supports_empty M a,
              valid_iff.mp ((ih hne).mpr hbr) M t⟩

/-- Internal split property for inquisitive disjunction $\lori$: if $\alpha$ is truth-conditional,
then $\alpha \to (\varphi \lori \psi) \models_{\mathsf{InqI}} (\alpha \to \varphi) \lori
(\alpha \to \psi)$. -/
theorem internal_split_property_lori {α φ ψ : Formula P} (hα : IsTruthConditional.{u, v} α) :
    Entails.{u, v} {Formula.imp α (.lori φ ψ)} (.lori (.imp α φ) (.imp α ψ)) := by
  intro M t h
  have himp : Supports M t (.imp α (.lori φ ψ)) := h _ rfl
  by_contra hnot
  rw [supports_lori, not_or] at hnot
  rcases hnot with ⟨h1, h2⟩
  rw [supports_imp] at h1 h2
  push Not at h1 h2
  rcases h1 with ⟨s₁, hs₁t, hs₁α, hs₁nφ⟩
  rcases h2 with ⟨s₂, hs₂t, hs₂α, hs₂nψ⟩
  have hα_union : Supports M (s₁ ∪ s₂) α := by
    rw [hα M (s₁ ∪ s₂)]
    intro w hw
    exact hw.elim (fun h1 ↦ hs₁α.anti (Set.singleton_subset_iff.mpr h1))
      (fun h2 ↦ hs₂α.anti (Set.singleton_subset_iff.mpr h2))
  rcases himp (s₁ ∪ s₂) (Set.union_subset hs₁t hs₂t) hα_union with hφ | hψ
  · exact hs₁nφ (hφ.anti Set.subset_union_left)
  · exact hs₂nψ (hψ.anti Set.subset_union_right)

/-- For pairwise distinct $p, q, r$, there is a 3-world fork model (`Order.ForkPoset`) whose root
makes $p \to (q \lor r)$ true while falsifying both $p \to (q \lori r)$ and
$(p \to q) \lor (p \to r)$. -/
theorem lor_vs_lori_separation_witness {p q r : P} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ∃ (M : KripkeModel.{u, 0} P) (w : M.World),
      Truth M w (.imp (.var p) (.lor (.var q) (.var r))) ∧
      ¬ Truth M w (.imp (.var p) (.lori (.var q) (.var r))) ∧
      ¬ Truth M w (.lor (.imp (.var p) (.var q)) (.imp (.var p) (.var r))) := by
  classical
  let M : KripkeModel.{u, 0} P := {
    World := Order.ForkPoset
    instPartialOrder := inferInstance
    val := fun a ↦
      if a = p then ⟨{x | x = Order.ForkPoset.left ∨ x = Order.ForkPoset.right}, by
        rintro x y hxy (rfl | rfl)
        · left
          cases y using WithBot.recBotCoe with
          | bot => exact absurd hxy (not_le_of_gt (WithBot.bot_lt_coe _))
          | coe c =>
            rcases c with ⟨b, ⟨⟩⟩; cases b
            · rfl
            · exact absurd hxy Order.ForkPoset.not_left_le_right
        · right
          cases y using WithBot.recBotCoe with
          | bot => exact absurd hxy (not_le_of_gt (WithBot.bot_lt_coe _))
          | coe c =>
            rcases c with ⟨b, ⟨⟩⟩; cases b
            · exact absurd hxy Order.ForkPoset.not_right_le_left
            · rfl⟩
      else if a = q then ⟨{x | x = Order.ForkPoset.left}, by
        rintro x y hxy rfl
        cases y using WithBot.recBotCoe with
        | bot => exact absurd hxy (not_le_of_gt (WithBot.bot_lt_coe _))
        | coe c =>
          rcases c with ⟨b, ⟨⟩⟩; cases b
          · rfl
          · exact absurd hxy Order.ForkPoset.not_left_le_right⟩
      else if a = r then ⟨{x | x = Order.ForkPoset.right}, by
        rintro x y hxy rfl
        cases y using WithBot.recBotCoe with
        | bot => exact absurd hxy (not_le_of_gt (WithBot.bot_lt_coe _))
        | coe c =>
          rcases c with ⟨b, ⟨⟩⟩; cases b
          · exact absurd hxy Order.ForkPoset.not_right_le_left
          · rfl⟩
      else ⊤
  }
  refine ⟨M, Order.ForkPoset.root, ?_, ?_, ?_⟩
  · have hqr_std : (Formula.lor (.var q) (.var r)).IsStandard :=
      ⟨Formula.isStandard_var q, Formula.isStandard_var r⟩
    rw [truth_standard_imp M _ (Formula.isStandard_var p) hqr_std]
    intro v _ hvp
    rw [truth_standard_var] at hvp
    have hvp' : v = Order.ForkPoset.left ∨ v = Order.ForkPoset.right := by
      simp only [M, ↓reduceIte] at hvp
      exact hvp
    rw [truth_lor_iff, truth_standard_var, truth_standard_var]
    rcases hvp' with rfl | rfl
    · left; change Order.ForkPoset.left ∈ M.val q; simp [M, hpq.symm]
    · right; change Order.ForkPoset.right ∈ M.val r; simp [M, hpr.symm, hqr.symm]
  · intro h
    have hpair_sub : ({Order.ForkPoset.left, Order.ForkPoset.right} : Team M) ⊆
        upwardClosure M {Order.ForkPoset.root} :=
      Set.pair_subset ⟨Order.ForkPoset.root, rfl, Order.ForkPoset.root_le _⟩
        ⟨Order.ForkPoset.root, rfl, Order.ForkPoset.root_le _⟩
    have hpair_p :
        Supports M ({Order.ForkPoset.left, Order.ForkPoset.right} : Team M) (.var p) := by
      rintro x (rfl | rfl)
      · change Order.ForkPoset.left ∈ M.val p; simp only [M, ↓reduceIte]; exact Or.inl rfl
      · change Order.ForkPoset.right ∈ M.val p; simp only [M, ↓reduceIte]; exact Or.inr rfl
    rcases h _ hpair_sub hpair_p with hq | hr
    · have hqr' : Order.ForkPoset.right ∈ M.val q := hq Order.ForkPoset.right (Or.inr rfl)
      have heq : Order.ForkPoset.right = Order.ForkPoset.left := by
        simpa [M, hpq.symm] using hqr'
      exact Order.ForkPoset.not_right_le_left (heq ▸ le_rfl)
    · have hrl' : Order.ForkPoset.left ∈ M.val r := hr Order.ForkPoset.left (Or.inl rfl)
      have heq : Order.ForkPoset.left = Order.ForkPoset.right := by
        simpa [M, hpr.symm, hqr.symm] using hrl'
      exact Order.ForkPoset.not_left_le_right (heq ▸ le_rfl)
  · rw [truth_lor_iff, not_or]
    constructor
    · intro h
      have hrp : Truth M Order.ForkPoset.right (.var p) := by
        rw [truth_standard_var]
        change Order.ForkPoset.right ∈ M.val p; simp only [M, ↓reduceIte]; exact Or.inr rfl
      have hrq := (truth_standard_imp M _ (Formula.isStandard_var p)
        (Formula.isStandard_var q)).mp h Order.ForkPoset.right (Order.ForkPoset.root_le _) hrp
      rw [truth_standard_var] at hrq
      have heq : Order.ForkPoset.right = Order.ForkPoset.left := by
        simpa [M, hpq.symm] using hrq
      exact Order.ForkPoset.not_right_le_left (heq ▸ le_rfl)
    · intro h
      have hlp : Truth M Order.ForkPoset.left (.var p) := by
        rw [truth_standard_var]
        change Order.ForkPoset.left ∈ M.val p; simp only [M, ↓reduceIte]; exact Or.inl rfl
      have hlr := (truth_standard_imp M _ (Formula.isStandard_var p)
        (Formula.isStandard_var r)).mp h Order.ForkPoset.left (Order.ForkPoset.root_le _) hlp
      rw [truth_standard_var] at hlr
      have heq : Order.ForkPoset.left = Order.ForkPoset.right := by
        simpa [M, hpr.symm, hqr.symm] using hlr
      exact Order.ForkPoset.not_left_le_right (heq ▸ le_rfl)

/-! ### Section 4.2: Inquisitive Normal Form and Finite Model Property -/

/-- Every formula $\varphi \in \mathcal{L}$ is $\mathsf{InqI}$-equivalent to the inquisitive
disjunction of its resolutions $\mathcal{R}(\varphi)$. -/
theorem equiv_bigLori_resolutions (φ : Formula P) :
    Equiv.{u, v} φ (Formula.bigLori φ.resolutions) := by
  have himpList : ∀ (xs ys : List (Formula P)), xs ≠ [] → ys ≠ [] →
      (∀ α ∈ xs, α.IsStandard) →
      ∀ (M : KripkeModel.{u, v} P) (t : Team M),
        Supports M t (.imp (Formula.bigLori xs) (Formula.bigLori ys)) ↔
          Supports M t (Formula.bigLori (Formula.impResLists xs ys)) := by
    intro xs
    induction xs with
    | nil => intro _ hxs; exact absurd rfl hxs
    | cons α r ih =>
      intro ys _ hys hstd M t
      have hsplit_one : ∀ (zs : List (Formula P)), zs ≠ [] →
          (Supports M t (.imp α (Formula.bigLori zs)) ↔
            ∃ β ∈ zs, Supports M t (.imp α β)) := by
        intro zs hzs
        have hα : IsTruthConditional.{u, v} α :=
          (hstd α (List.mem_cons_self ..)).isTruthConditional
        constructor
        · intro h
          induction zs with
          | nil => exact absurd rfl hzs
          | cons b r' ihz =>
            cases r' with
            | nil => exact ⟨b, List.mem_cons_self .., h⟩
            | cons c r'' =>
              rw [Formula.bigLori_cons_cons] at h
              rcases internal_split_property_lori hα M t (fun _ hx ↦ hx ▸ h) with hb | hr'
              · exact ⟨b, List.mem_cons_self .., hb⟩
              · obtain ⟨β, hβ, hαβ⟩ := ihz (List.cons_ne_nil c r'') hr'
                exact ⟨β, List.mem_cons_of_mem _ hβ, hαβ⟩
        · rintro ⟨β, hβ, hαβ⟩ s hst hsα
          exact (supports_bigLori_iff M s hzs).mpr ⟨β, hβ, hαβ s hst hsα⟩
      cases r with
      | nil =>
        simp only [Formula.bigLori_singleton, Formula.impResLists_singleton]
        rw [supports_bigLori_iff M t (by simp [hys]), hsplit_one ys hys]
        simp only [List.mem_map]
        exact ⟨fun ⟨β, hβ, hαβ⟩ ↦ ⟨.imp α β, ⟨β, hβ, rfl⟩, hαβ⟩,
          fun ⟨_, ⟨β, hβ, rfl⟩, hαβ⟩ ↦ ⟨β, hβ, hαβ⟩⟩
      | cons α' r' =>
        have hrne : α' :: r' ≠ [] := List.cons_ne_nil α' r'
        have hstep : Supports M t (.imp (.lori α (Formula.bigLori (α' :: r')))
            (Formula.bigLori ys)) ↔
            Supports M t (.imp α (Formula.bigLori ys)) ∧
            Supports M t (.imp (Formula.bigLori (α' :: r')) (Formula.bigLori ys)) := by
          refine ⟨fun h ↦ ⟨fun s hst hs ↦ h s hst (Or.inl hs),
              fun s hst hs ↦ h s hst (Or.inr hs)⟩,
            fun ⟨h₁, h₂⟩ s hst hs ↦ hs.elim (h₁ s hst) (h₂ s hst)⟩
        rw [Formula.bigLori_cons_cons, hstep, hsplit_one ys hys,
          ih ys hrne hys (fun x hx ↦ hstd x (List.mem_cons_of_mem _ hx)) M t,
          supports_bigLori_iff M t (Formula.impResLists_ne_nil (α' :: r') hys),
          supports_bigLori_iff M t (Formula.impResLists_ne_nil (α :: α' :: r') hys)]
        simp only [Formula.impResLists_cons_cons, List.mem_flatMap, List.mem_map]
        exact ⟨fun ⟨⟨β, hβ, hαβ⟩, ⟨δ, hδ, hδt⟩⟩ ↦
            ⟨.and (.imp α β) δ, ⟨β, hβ, δ, hδ, rfl⟩, hαβ, hδt⟩,
          fun ⟨_, ⟨β, hβ, δ, hδ, rfl⟩, hαβ, hδt⟩ ↦ ⟨⟨β, hβ, hαβ⟩, ⟨δ, hδ, hδt⟩⟩⟩
  induction φ with
  | var _ | bot => intro _ _; rfl
  | and ψ χ ih₁ ih₂ =>
    intro M t
    rw [supports_and, ih₁ M t, ih₂ M t,
      supports_bigLori_iff M t ψ.resolutions_ne_nil,
      supports_bigLori_iff M t χ.resolutions_ne_nil,
      supports_bigLori_iff M t (Formula.and ψ χ).resolutions_ne_nil]
    simp only [Formula.resolutions_and, List.mem_flatMap, List.mem_map]
    exact ⟨fun ⟨⟨α, hα, htα⟩, ⟨β, hβ, htβ⟩⟩ ↦ ⟨.and α β, ⟨α, hα, β, hβ, rfl⟩, htα, htβ⟩,
      fun ⟨_, ⟨α, hα, β, hβ, rfl⟩, htα, htβ⟩ ↦ ⟨⟨α, hα, htα⟩, ⟨β, hβ, htβ⟩⟩⟩
  | lor ψ χ ih₁ ih₂ =>
    intro M t
    rw [supports_lor, supports_bigLori_iff M t (Formula.lor ψ χ).resolutions_ne_nil]
    simp only [Formula.resolutions_lor, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨t₁, t₂, heq, h₁, h₂⟩
      obtain ⟨α, hα, ht₁α⟩ := (supports_bigLori_iff M t₁ ψ.resolutions_ne_nil).mp ((ih₁ M t₁).mp h₁)
      obtain ⟨β, hβ, ht₂β⟩ := (supports_bigLori_iff M t₂ χ.resolutions_ne_nil).mp ((ih₂ M t₂).mp h₂)
      exact ⟨.lor α β, ⟨α, hα, β, hβ, rfl⟩, t₁, t₂, heq, ht₁α, ht₂β⟩
    · rintro ⟨_, ⟨α, hα, β, hβ, rfl⟩, t₁, t₂, heq, ht₁α, ht₂β⟩
      exact ⟨t₁, t₂, heq,
        (ih₁ M t₁).mpr ((supports_bigLori_iff M t₁ ψ.resolutions_ne_nil).mpr ⟨α, hα, ht₁α⟩),
        (ih₂ M t₂).mpr ((supports_bigLori_iff M t₂ χ.resolutions_ne_nil).mpr ⟨β, hβ, ht₂β⟩)⟩
  | imp ψ χ ih₁ ih₂ =>
    intro M t
    have hrew : Supports M t (.imp ψ χ) ↔
        Supports M t (.imp (Formula.bigLori ψ.resolutions) (Formula.bigLori χ.resolutions)) :=
      forall_congr' fun s ↦ imp_congr_right fun _ ↦ imp_congr (ih₁ M s) (ih₂ M s)
    rw [hrew, Formula.resolutions_imp]
    exact himpList ψ.resolutions χ.resolutions ψ.resolutions_ne_nil χ.resolutions_ne_nil
      (fun _ h ↦ Formula.isStandard_of_mem_resolutions h) M t
  | lori ψ χ ih₁ ih₂ =>
    intro M t
    rw [supports_lori, ih₁ M t, ih₂ M t,
      supports_bigLori_iff M t ψ.resolutions_ne_nil,
      supports_bigLori_iff M t χ.resolutions_ne_nil,
      supports_bigLori_iff M t (Formula.lori ψ χ).resolutions_ne_nil]
    simp only [Formula.resolutions_lori, Formula.mem_listUnion_iff]
    exact ⟨fun h ↦ h.elim (fun ⟨α, hα, htα⟩ ↦ ⟨α, Or.inl hα, htα⟩)
        (fun ⟨β, hβ, htβ⟩ ↦ ⟨β, Or.inr hβ, htβ⟩),
      fun ⟨γ, hγ, htγ⟩ ↦ hγ.elim (fun h1 ↦ Or.inl ⟨γ, h1, htγ⟩) (fun h2 ↦ Or.inr ⟨γ, h2, htγ⟩)⟩

/-- Direct consequence of normal form: `Supports M t φ` holds iff `t` supports some resolution
$\alpha \in \mathcal{R}(\varphi)$. -/
theorem supports_iff_exists_mem_resolutions (M : KripkeModel.{u, v} P) (t : Team M)
    (φ : Formula P) :
    Supports M t φ ↔ ∃ α ∈ φ.resolutions, Supports M t α :=
  (equiv_bigLori_resolutions φ M t).trans (supports_bigLori_iff M t φ.resolutions_ne_nil)

/-- Direct consequence of normal form + disjunction property:
$\models_{\mathsf{InqI}} \varphi \iff \exists \alpha \in \mathcal{R}(\varphi),\;
\models_{\mathsf{InqI}} \alpha$. -/
theorem valid_iff_exists_mem_resolutions (φ : Formula P) :
    Valid.{u, v} φ ↔ ∃ α ∈ φ.resolutions, Valid.{u, v} α := by
  have hlist : ∀ (l : List (Formula P)), l ≠ [] →
      (Valid.{u, v} (Formula.bigLori l) ↔ ∃ α ∈ l, Valid.{u, v} α) := by
    intro l
    induction l with
    | nil => intro h; exact absurd rfl h
    | cons a r ih =>
      intro _
      cases r with
      | nil => simp
      | cons b r' =>
        rw [Formula.bigLori_cons_cons]
        constructor
        · intro h
          rcases disjunction_property_lori h with ha | hbr
          · exact ⟨a, List.mem_cons_self .., ha⟩
          · obtain ⟨α, hα, hv⟩ := (ih (List.cons_ne_nil b r')).mp hbr
            exact ⟨α, List.mem_cons_of_mem _ hα, hv⟩
        · rintro ⟨α, hα, hv⟩
          rcases List.mem_cons.mp hα with rfl | hα'
          · exact valid_iff.mpr fun M t ↦ Or.inl (valid_iff.mp hv M t)
          · exact valid_iff.mpr fun M t ↦
              Or.inr (valid_iff.mp ((ih (List.cons_ne_nil b r')).mpr ⟨α, hα', hv⟩) M t)
  calc Valid.{u, v} φ
      ↔ Valid.{u, v} (Formula.bigLori φ.resolutions) := by
        simp only [valid_iff]
        exact forall₂_congr fun M t ↦ equiv_bigLori_resolutions φ M t
    _ ↔ ∃ α ∈ φ.resolutions, Valid.{u, v} α := hlist φ.resolutions φ.resolutions_ne_nil

/-- Indexed disjoint union of a finite family of intuitionistic Kripke models. -/
def finSumModel {n : ℕ} (M : Fin n → KripkeModel.{u, v} P) : KripkeModel.{u, v} P where
  World := Σ i : Fin n, (M i).World
  instPartialOrder := inferInstance
  val := fun p ↦ ⟨{x | x.2 ∈ (M x.1).val p}, by
    rintro ⟨i, a⟩ ⟨j, b⟩ hle ha
    cases hle with
    | fiber _ _ _ hle' => exact ((M i).val p).upper hle' ha⟩

/-- Coordinate inclusion into `finSumModel` preserves and reflects support. -/
theorem supports_finSumModel_iff {n : ℕ} (M : Fin n → KripkeModel.{u, v} P) (i : Fin n)
    (t : Team (M i)) (φ : Formula P) :
    Supports (M i) t φ ↔
      Supports (finSumModel M) ((fun w ↦ (⟨i, w⟩ : (finSumModel M).World)) '' t) φ :=
  supports_of_pMorphism (M₂ := finSumModel M) (fun w ↦ (⟨i, w⟩ : Σ j : Fin n, (M j).World))
    (fun _ _ h ↦ Sigma.LE.fiber _ _ _ h)
    (fun a y hle ↦ by
      rcases y with ⟨j, b⟩
      cases hle with
      | fiber _ _ b' hle' => exact ⟨b', hle', rfl⟩)
    (fun _ _ ↦ Iff.rfl) t φ

/-- If $\not\models_{\mathsf{InqI}} \varphi$, then there exists a finite intuitionistic Kripke model
$M$ (with `Finite M.World`) and a finite team $t$ in $M$ such that $M, t \not\models \varphi$. -/
theorem finite_model_property {φ : Formula P} (hnot : ¬ Valid.{u, u} φ) :
    ∃ (M : KripkeModel.{u, 0} P) (t : Team M),
      Finite M.World ∧ t.Finite ∧ ¬ Supports M t φ := by
  classical
  have hall : ∀ α ∈ φ.resolutions, ¬ IntProvable (∅ : Set (IntFormula P)) α.toIntFormula := by
    intro α hα hprov
    apply hnot
    rw [valid_iff_exists_mem_resolutions]
    refine ⟨α, hα, ?_⟩
    have hstd : α.IsStandard := Formula.isStandard_of_mem_resolutions hα
    have hent : Entails.{u, u} (Formula.ofIntFormula '' (∅ : Set (IntFormula P)))
        (Formula.ofIntFormula α.toIntFormula) :=
      (entails_ofIntFormula_iff_ipl ∅ α.toIntFormula).mpr hprov
    rw [Set.image_empty, Formula.ofIntFormula_toIntFormula hstd] at hent
    exact hent
  let n := φ.resolutions.length
  have hfin : ∀ i : Fin n,
      ∃ (W : Type) (_ : PartialOrder W) (_ : Finite W) (V : P → UpperSet W) (w : W),
        ¬ IntFormula.Forces V w (φ.resolutions[i.1]).toIntFormula := fun i ↦
    IntProvable.exists_finite_kripke_countermodel_of_not_intProvable
      (hall _ (List.getElem_mem i.2))
  let Ms : Fin n → KripkeModel.{u, 0} P := fun i ↦ {
    World := (hfin i).choose
    instPartialOrder := (hfin i).choose_spec.choose
    val := (hfin i).choose_spec.choose_spec.choose_spec.choose
  }
  have hMs_fin : ∀ i : Fin n, Finite (Ms i).World :=
    fun i ↦ (hfin i).choose_spec.choose_spec.choose
  let ws : ∀ i : Fin n, (Ms i).World :=
    fun i ↦ (hfin i).choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hws_not : ∀ i : Fin n,
      ¬ Truth (Ms i) (ws i) φ.resolutions[i.1] := fun i htr ↦ by
    have hstd : φ.resolutions[i.1].IsStandard :=
      Formula.isStandard_of_mem_resolutions (List.getElem_mem i.2)
    rw [← Formula.ofIntFormula_toIntFormula hstd, truth_ofIntFormula_iff_forces] at htr
    exact (hfin i).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec htr
  let M : KripkeModel.{u, 0} P := finSumModel Ms
  have hM_fin : Finite M.World := Finite.instSigma
  let t : Team M := Set.range (fun i : Fin n ↦ (⟨i, ws i⟩ : M.World))
  refine ⟨M, t, hM_fin, Set.finite_range _, fun hsup ↦ ?_⟩
  obtain ⟨α, hα, htα⟩ := (supports_iff_exists_mem_resolutions M t φ).mp hsup
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hα
  have hmem : (⟨⟨k, hk⟩, ws ⟨k, hk⟩⟩ : M.World) ∈ t := ⟨⟨k, hk⟩, rfl⟩
  have hsing : Supports M {(⟨⟨k, hk⟩, ws ⟨k, hk⟩⟩ : M.World)} φ.resolutions[k] :=
    htα.anti (Set.singleton_subset_iff.mpr hmem)
  have hsing' : Supports (Ms ⟨k, hk⟩) {ws ⟨k, hk⟩} φ.resolutions[k] := by
    refine (supports_finSumModel_iff Ms ⟨k, hk⟩ {ws ⟨k, hk⟩} φ.resolutions[k]).mpr ?_
    exact hsing.anti (by rintro _ ⟨w, hw, rfl⟩; rw [Set.mem_singleton_iff.mp hw]; rfl)
  exact hws_not ⟨k, hk⟩ hsing'

/-- Exact equivalence of validity across `Type u` models and validity across finite `Type 0`
Kripke models (corollary of `finite_model_property`). -/
theorem valid_iff_forall_finite (φ : Formula P) :
    Valid.{u, u} φ ↔
      ∀ (M : KripkeModel.{u, 0} P) [Finite M.World] (t : Team M), Supports M t φ := by
  constructor
  · intro h M _ t
    let M' : KripkeModel.{u, u} P := {
      World := ULift.{u, 0} M.World
      instPartialOrder := inferInstance
      val := fun p ↦ ⟨{x | x.down ∈ M.val p}, fun _ _ hle hmem ↦ (M.val p).upper hle hmem⟩
    }
    let e : M'.World ≃o M.World := { toEquiv := Equiv.ulift, map_rel_iff' := Iff.rfl }
    have hsup' : Supports M' (e.symm '' t) φ := valid_iff.mp h M' (e.symm '' t)
    have hsup := (supports_of_iso (M₁ := M') (M₂ := M) e (fun _ _ ↦ Iff.rfl) (e.symm '' t) φ).mp
      hsup'
    have himg : e '' (e.symm '' t) = t := by ext x; simp
    rwa [himg] at hsup
  · intro h
    by_contra hnot
    obtain ⟨M, t, hfin, _, hnt⟩ := finite_model_property hnot
    exact hnt (@h M hfin t)

/-! ### Section 4.3: Truth-Conditionality and Standard Formulas -/

/-- If no occurrence of $\lori$ lies within the scope of an implication in $\varphi$, then $\varphi$
and its standard variant $\varphi^s$ have the same truth-conditions at every world. -/
theorem truth_stdVariant_of_noLoriInImp {φ : Formula P} (h : φ.NoLoriInImp)
    (M : KripkeModel.{u, v} P) (w : M.World) :
    Truth M w φ ↔ Truth M w φ.stdVariant := by
  induction φ with
  | var _ | bot => rfl
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ h.1) (ih₂ h.2)
  | lor _ _ ih₁ ih₂ =>
    rw [Formula.stdVariant_lor, truth_lor_iff, truth_lor_iff]
    exact or_congr (ih₁ h.1) (ih₂ h.2)
  | lori _ _ ih₁ ih₂ =>
    rw [Formula.stdVariant_lori, truth_lori_iff, truth_lor_iff]
    exact or_congr (ih₁ h.1) (ih₂ h.2)
  | imp ψ χ _ _ =>
    have hstd : (Formula.imp ψ χ).IsStandard := h
    rw [Formula.stdVariant_eq_self hstd]

/-- Every formula $\varphi \in \mathcal{L}$ has the same world-level truth-conditions as the
standard disjunction $\alpha_1 \lor \dots \lor \alpha_n$ of its resolutions
$\mathcal{R}(\varphi)$. -/
theorem truth_iff_bigLor_resolutions (φ : Formula P) (M : KripkeModel.{u, v} P) (w : M.World) :
    Truth M w φ ↔ Truth M w (Formula.bigLor φ.resolutions) := by
  rw [truth_iff, equiv_bigLori_resolutions φ M {w},
    supports_bigLori_iff M {w} φ.resolutions_ne_nil,
    truth_bigLor_iff M w φ.resolutions_ne_nil]
  rfl

/-- A formula $\varphi \in \mathcal{L}$ is truth-conditional iff it is $\mathsf{InqI}$-equivalent to
some standard formula $\alpha \in \mathcal{L}_!$. -/
theorem isTruthConditional_iff_exists_isStandard (φ : Formula P) :
    IsTruthConditional.{u, v} φ ↔ ∃ α : Formula P, α.IsStandard ∧ Equiv.{u, v} φ α := by
  constructor
  · intro htc
    have hstd : (Formula.bigLor φ.resolutions).IsStandard :=
      Formula.isStandard_bigLor fun _ h ↦ Formula.isStandard_of_mem_resolutions h
    refine ⟨Formula.bigLor φ.resolutions, hstd, fun M t ↦ ?_⟩
    rw [htc M t, hstd.isTruthConditional M t]
    exact forall₂_congr fun w _ ↦ truth_iff_bigLor_resolutions φ M w
  · rintro ⟨α, hα, heq⟩ M t
    rw [heq M t, hα.isTruthConditional M t]
    exact forall₂_congr fun w _ ↦ (heq M {w}).symm

/-- A formula $\varphi \in \mathcal{L}$ is truth-conditional iff it is $\mathsf{InqI}$-equivalent to
a specific one of its resolutions $\alpha \in \mathcal{R}(\varphi)$. -/
theorem isTruthConditional_iff_exists_mem_resolutions (φ : Formula P) :
    IsTruthConditional.{u, v} φ ↔ ∃ α ∈ φ.resolutions, Equiv.{u, v} φ α := by
  constructor
  · intro htc
    have hstep : ∀ (l : List (Formula P)), l ≠ [] →
        Entails.{u, v} {φ} (Formula.bigLori l) → ∃ α ∈ l, Entails.{u, v} {φ} α := by
      intro l
      induction l with
      | nil => intro hl; exact absurd rfl hl
      | cons a r ih =>
        intro _ hent
        cases r with
        | nil => exact ⟨a, List.mem_cons_self .., hent⟩
        | cons b r' =>
          rw [Formula.bigLori_cons_cons] at hent
          rcases split_property_lori (fun _ hx ↦ (Set.mem_singleton_iff.mp hx) ▸ htc) hent with
            ha | hbr
          · exact ⟨a, List.mem_cons_self .., ha⟩
          · obtain ⟨α, hα, hφα⟩ := ih (List.cons_ne_nil b r') hbr
            exact ⟨α, List.mem_cons_of_mem _ hα, hφα⟩
    have hent_nf : Entails.{u, v} {φ} (Formula.bigLori φ.resolutions) :=
      fun M t h ↦ (equiv_bigLori_resolutions φ M t).mp (h φ rfl)
    obtain ⟨α, hα, hφα⟩ := hstep φ.resolutions φ.resolutions_ne_nil hent_nf
    refine ⟨α, hα, equiv_iff_entails.mpr ⟨hφα, fun M t ht ↦ ?_⟩⟩
    exact (supports_iff_exists_mem_resolutions M t φ).mpr ⟨α, hα, ht α rfl⟩
  · rintro ⟨α, hα, heq⟩
    exact (isTruthConditional_iff_exists_isStandard φ).mpr
      ⟨α, Formula.isStandard_of_mem_resolutions hα, heq⟩

/-- If $\psi$ is truth-conditional, then $\varphi \to \psi$ is truth-conditional for every formula
$\varphi \in \mathcal{L}$. -/
theorem isTruthConditional_imp_of_right (φ : Formula P) {ψ : Formula P}
    (hψ : IsTruthConditional.{u, v} ψ) :
    IsTruthConditional.{u, v} (.imp φ ψ) := by
  intro M t
  refine ⟨fun h w hw ↦ h.anti (Set.singleton_subset_iff.mpr hw), fun h t' ht' hφ ↦ ?_⟩
  rw [hψ M t']
  intro v hv
  obtain ⟨w, hwt, hwv⟩ := ht' hv
  exact h w hwt {v} (fun _ hu ↦ ⟨w, rfl, (Set.mem_singleton_iff.mp hu) ▸ hwv⟩)
    (hφ.anti (Set.singleton_subset_iff.mpr hv))

/-- Every negation $\neg\varphi$ is truth-conditional. -/
theorem isTruthConditional_neg (φ : Formula P) : IsTruthConditional.{u, v} φ.neg :=
  isTruthConditional_imp_of_right φ Formula.isStandard_bot.isTruthConditional

end LogicAndNormalForm
end Papers.arxiv_1704_01866
