module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hadrian Andradi and Weng Kin Ho, "A Topological Scott Convergence Theorem", arXiv:1710.03115 (v4)
(LMCS Vol. 15, Issue 1, 2019, DOI: 10.23638/LMCS-15(1:29)2019),
https://arxiv.org/abs/1710.03115. Original paper copyright (c) 2017-2019 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_1710_03115.DISpaces
public import Papers.arxiv_1710_03115.IStable
public import Papers.arxiv_1710_03115.MainTheorem

/-!
# Concrete Examples and Counterexamples: Part I
($T_1$, $\mathrm{A}\mathbb{R}$, $\Sigma\mathbb{R}_2$, and $\mathrm{A}T$)

This module formalizes general order-compatible topology comparisons together with parity and
order-topology classifications for $T_1$ spaces, continuous Scott spaces, Alexandroff spaces,
$\mathrm{A}\mathbb{R}$, $\Sigma\mathbb{R}_2$, and $\mathrm{A}T$:

- General order-compatible topologies $\nu(P) \subseteq \sigma(P) \subseteq \alpha(P)$ and $T_1$
  spaces (`(+ + + +)`, $\nu(P) \subseteq \tau \subseteq \sigma(P) = \alpha(P)$).
- The Alexandroff real line $\mathrm{A}\mathbb{R}$ (`Topology.WithUpperSet ℝ`, parity
  `(+ + - +)`, $\nu(\mathbb{R}) = \sigma(\mathbb{R}) \subsetneq \alpha(\mathbb{R})$).
- The two-branch real poset $\mathbb{R}_2$ (`TwoRealTop`) and Scott space $\Sigma\mathbb{R}_2$
  (parity `(+ - + +)`, $\nu(\mathbb{R}_2) = \sigma(\mathbb{R}_2) \subsetneq \alpha(\mathbb{R}_2)$).
- The poset $T$ (`PosetT`) and Alexandroff space $\mathrm{A}T$ (parity `(+ - - +)`,
  $\nu(T) = \sigma(T) \subsetneq \alpha(T)$).

Recall that in Mathlib's lattice order on `TopologicalSpace P`, `τ₁ ≤ τ₂` means `τ₁` is finer than
`τ₂` (every `τ₂`-open set is `τ₁`-open). Accordingly, the open-set inclusion chain
$\nu(P) \subseteq \sigma(P) \subseteq \alpha(P)$ is expressed in Lean as
`Topology.upperSet P ≤ Topology.scott P Set.univ` and
`Topology.scott P Set.univ ≤ Topology.upper P`.

## Main declarations

- `Papers.arxiv_1710_03115.isOpen_scott_iff`, `Papers.arxiv_1710_03115.isClosed_scott_iff`,
  `Papers.arxiv_1710_03115.isOpen_upperSet_iff`,
  `Papers.arxiv_1710_03115.specializes_withScott_iff`,
  `Papers.arxiv_1710_03115.isIStable_of_not_irrWayBelow`,
  `Papers.arxiv_1710_03115.not_isIContinuous_of_not_irrWayBelow`: shared order-topology and
  empty-way-below helpers for separating topological and order-theoretic properties.
- `Papers.arxiv_1710_03115.upperSet_le_scott_univ`,
  `Papers.arxiv_1710_03115.scott_univ_le_upper`: the general order-compatible topology chain
  $\nu(P) \subseteq \sigma(P) \subseteq \alpha(P)$ on any preorder `P`.
- `Papers.arxiv_1710_03115.t1Space_table1_parity`,
  `Papers.arxiv_1710_03115.t1Space_specialization_topologies`: every $T_1$ space satisfies
  `(+ + + +)` and $\nu(P) \subseteq \tau \subseteq \sigma(P) = \alpha(P)$ on `Specialization X`.
- `Papers.arxiv_1710_03115.wayBelow_real_iff`,
  `Papers.arxiv_1710_03115.isContinuousPreorder_real`,
  `Papers.arxiv_1710_03115.isIContinuous_withUpperSet_real`,
  `Papers.arxiv_1710_03115.not_isSupSober_withUpperSet_real`,
  `Papers.arxiv_1710_03115.upper_eq_scott_real`,
  `Papers.arxiv_1710_03115.upperSet_lt_scott_real`,
  `Papers.arxiv_1710_03115.withUpperSet_real_table1`: $\mathrm{A}\mathbb{R}$
  (`Topology.WithUpperSet ℝ`) has parity `(+ + - +)` and
  $\nu(\mathbb{R}) = \sigma(\mathbb{R}) \subsetneq \alpha(\mathbb{R})$.
- `Papers.arxiv_1710_03115.TwoRealTop`,
  `Papers.arxiv_1710_03115.upper_eq_scott_twoRealTop`,
  `Papers.arxiv_1710_03115.upperSet_lt_scott_twoRealTop`,
  `Papers.arxiv_1710_03115.isSupSober_withScott_twoRealTop`,
  `Papers.arxiv_1710_03115.isDISpace_withScott_twoRealTop`,
  `Papers.arxiv_1710_03115.not_irrWayBelow_withScott_twoRealTop`,
  `Papers.arxiv_1710_03115.isIStable_withScott_twoRealTop`,
  `Papers.arxiv_1710_03115.not_isIContinuous_withScott_twoRealTop`,
  `Papers.arxiv_1710_03115.withScott_twoRealTop_table1`: $\Sigma\mathbb{R}_2$
  (`Topology.WithScott TwoRealTop`) has parity `(+ - + +)` and
  $\nu(\mathbb{R}_2) = \sigma(\mathbb{R}_2) \subsetneq \alpha(\mathbb{R}_2)$.
- `Papers.arxiv_1710_03115.posetTCarrier`, `Papers.arxiv_1710_03115.PosetT`,
  `Papers.arxiv_1710_03115.not_isIContinuous_withUpperSet_posetT`,
  `Papers.arxiv_1710_03115.not_isSupSober_withUpperSet_posetT`,
  `Papers.arxiv_1710_03115.upper_eq_scott_posetT`,
  `Papers.arxiv_1710_03115.upperSet_lt_scott_posetT`,
  `Papers.arxiv_1710_03115.withUpperSet_posetT_table1`: $\mathrm{A}T$
  (`Topology.WithUpperSet PosetT`) has parity `(+ - - +)` and
  $\nu(T) = \sigma(T) \subsetneq \alpha(T)$.
- `Papers.arxiv_1710_03115.withScott_continuous_table1`,
  `Papers.arxiv_1710_03115.withUpperSet_table1`: parity and order-topology classification
  summaries for continuous Scott spaces $\Sigma P$ and Alexandroff spaces $\mathrm{A} P$.

## Source correspondence

- `arXiv:1710.03115v4` (`submission.tex`):
  - Appendix A (Appendix A and Table 1, lines 674–723):
    - Order-compatible topologies: `upperSet_le_scott_univ`, `scott_univ_le_upper`.
    - Table 1, Row 1 ($T_1$ spaces): `t1Space_table1_parity`,
      `t1Space_specialization_topologies`.
    - Table 1, Row 2 ($\Sigma P$, $P$ continuous): `withScott_continuous_table1`.
    - Table 1, Row 3 ($\mathrm{A} P$): `withUpperSet_table1`.
    - Table 1, Row 4 ($\mathrm{A}\mathbb{R}$): `withUpperSet_real_table1`.
    - Table 1, Row 5 ($\Sigma\mathbb{R}_2$): `TwoRealTop`, `withScott_twoRealTop_table1`.
    - Table 1, Row 6 ($\mathrm{A}T$): `PosetT`, `withUpperSet_posetT_table1`.
-/

public section

open Set TopologicalSpace Topology
open scoped Topology

universe u

namespace Papers.arxiv_1710_03115

/-! ### 0. Shared Order-Topology Helpers -/

section SharedHelpers

/-- Open-set characterization for `Topology.scott P Set.univ`. -/
lemma isOpen_scott_iff {P : Type*} [Preorder P] {U : Set P} :
    IsOpen[Topology.scott P univ] U ↔ IsUpperSet U ∧ DirSupInacc U := by
  let _ : TopologicalSpace P := Topology.scott P univ
  have : Topology.IsScott P univ := ⟨rfl⟩
  rw [Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ), dirSupInaccOn_univ]

/-- Closed-set characterization for `Topology.scott P Set.univ`. -/
lemma isClosed_scott_iff {P : Type*} [Preorder P] {F : Set P} :
    IsClosed[Topology.scott P univ] F ↔ IsLowerSet F ∧ DirSupClosed F := by
  let _ : TopologicalSpace P := Topology.scott P univ
  have : Topology.IsScott P univ := ⟨rfl⟩
  exact Topology.IsScott.isClosed_iff_isLowerSet_and_dirSupClosed

/-- Open-set characterization for `Topology.upperSet P`. -/
lemma isOpen_upperSet_iff {P : Type*} [Preorder P] {U : Set P} :
    IsOpen[Topology.upperSet P] U ↔ IsUpperSet U := by
  let _ : TopologicalSpace P := Topology.upperSet P
  have : Topology.IsUpperSet P := ⟨rfl⟩
  exact Topology.IsUpperSet.isOpen_iff_isUpperSet

/-- Specialization characterization in `Topology.WithScott P`. -/
lemma specializes_withScott_iff {P : Type*} [PartialOrder P] {a b : WithScott P} :
    a ⤳ b ↔ b ≤ a := by
  rw [specializes_iff_mem_closure, Topology.IsScott.closure_singleton, mem_Iic]

/-- If `irrWayBelow` is empty on `X`, then `X` is $\mathcal{I}$-stable. -/
lemma isIStable_of_not_irrWayBelow {X : Type u} [TopologicalSpace X] [T0Space X]
    (h : ∀ x y : X, ¬ irrWayBelow x y) : IsIStable X where
  isOpen_irrWayAboveUpper U _ := by
    have hempty : irrWayAboveUpper U = ∅ := by
      ext x
      simp only [mem_irrWayAboveUpper_iff, mem_empty_iff_false, iff_false, not_exists, not_and]
      intro y _
      exact h y x
    rw [hempty]
    exact isOpen_empty

/-- If `irrWayBelow` is empty on `X` and `X` is inhabited by `x₀`, then `X` is not
$\mathcal{I}$-continuous. -/
lemma not_isIContinuous_of_not_irrWayBelow {X : Type u} [TopologicalSpace X] [T0Space X]
    (x₀ : X) (h : ∀ x y : X, ¬ irrWayBelow x y) : ¬ IsIContinuous X := by
  intro hcont
  obtain ⟨x, hx⟩ := (isIContinuous_iff.mp hcont x₀).1.nonempty
  exact h x x₀ (mem_irrWayBelowSet_iff.mp hx)

private lemma irrWayBelow_withUpperSet_iff {P : Type u} [PartialOrder P]
    {a b : WithUpperSet P} :
    irrWayBelow a b ↔
      Order.WayBelow (WithUpperSet.ofUpperSet a) (WithUpperSet.ofUpperSet b) :=
  irrWayBelow_withUpperSet_iff_wayBelow

private lemma isSupSober_withScott_of_upper_eq_scott {P : Type u} [PartialOrder P]
    (h : Topology.upper P = Topology.scott P univ) : IsSupSober (WithScott P) := by
  rw [isSupSober_iff_eq_scottDerivative]
  refine le_antisymm (le_scottDerivative (WithScott P)) ?_
  intro U hU
  have hUscott : IsOpen[Topology.scott P univ] (WithScott.toScott ⁻¹' U) := by
    let tS : TopologicalSpace (WithScott P) := inferInstance
    change IsOpen[tS] U at hU
    exact hU
  have hUupper : IsOpen[Topology.upper P] (WithScott.toScott ⁻¹' U) := h ▸ hUscott
  have hgen : GenerateOpen {t : Set P | ∃ a : P, (Iic a)ᶜ = t} (WithScott.toScott ⁻¹' U) := by
    let _ : TopologicalSpace P := Topology.upper P
    have : Topology.IsUpper P := ⟨rfl⟩
    exact Topology.IsUpper.isOpen_iff_generate_Iic_compl.mp hUupper
  have himg_open : ∀ V : Set P,
      GenerateOpen {t : Set P | ∃ a : P, (Iic a)ᶜ = t} V →
      IsOpen[scottDerivative (WithScott P)] (WithScott.ofScott ⁻¹' V) := by
    intro V hVgen
    induction hVgen with
    | basic V hV =>
      rcases hV with ⟨a, rfl⟩
      have heq : (WithScott.ofScott ⁻¹' (Iic a)ᶜ : Set (WithScott P)) =
          (Iic (WithScott.toScott a))ᶜ := by
        ext x
        rfl
      rw [heq, isOpen_scottDerivative_iff]
      refine ⟨isClosed_Iic.isOpen_compl, fun E x _ hx hxU ↦ ?_⟩
      have hxlub : IsLUB E x := specLUB_withScott_iff.mp hx
      by_contra hdisj
      have hsub : E ⊆ Iic (WithScott.toScott a) := fun e heE ↦ by
        by_contra hea
        exact hdisj ⟨e, heE, hea⟩
      exact hxU (hxlub.2 hsub)
    | univ =>
      exact @isOpen_univ (WithScott P) (scottDerivative (WithScott P))
    | inter S T _ _ ih₁ ih₂ =>
      exact @IsOpen.inter (WithScott P) (scottDerivative (WithScott P)) _ _ ih₁ ih₂
    | sUnion 𝒮 _ ih =>
      have himg : (WithScott.ofScott ⁻¹' ⋃₀ 𝒮 : Set (WithScott P)) =
          ⋃₀ ((fun S : Set P ↦ (WithScott.ofScott ⁻¹' S : Set (WithScott P))) '' 𝒮) := by
        ext x
        simp
      rw [himg]
      refine @isOpen_sUnion (WithScott P) (scottDerivative (WithScott P)) _ ?_
      rintro _ ⟨S, hS, rfl⟩
      exact ih S hS
  have hUeq : WithScott.ofScott ⁻¹' (WithScott.toScott ⁻¹' U) = U := rfl
  rw [← hUeq]
  exact himg_open _ hgen

end SharedHelpers

/-! ### 1. General Order-Compatible Topologies and $T_1$ Spaces -/

section GeneralTopologies

/-- On any preorder `P`, the Alexandroff upper-set topology is finer than the Scott topology
(`Topology.upperSet P ≤ Topology.scott P Set.univ`, i.e., $\sigma(P) \subseteq \alpha(P)$ as
collections of open sets). -/
theorem upperSet_le_scott_univ (P : Type*) [Preorder P] :
    Topology.upperSet P ≤ Topology.scott P univ :=
  Topology.upperSet_le_scott

/-- On any preorder `P`, the Scott topology is finer than the upper topology
(`Topology.scott P Set.univ ≤ Topology.upper P`, i.e., $\nu(P) \subseteq \sigma(P)$ as
collections of open sets). -/
theorem scott_univ_le_upper (P : Type*) [Preorder P] :
    Topology.scott P univ ≤ Topology.upper P := by
  intro U hU
  have hgen : GenerateOpen {t : Set P | ∃ a : P, (Iic a)ᶜ = t} U := by
    let _ : TopologicalSpace P := Topology.upper P
    have : Topology.IsUpper P := ⟨rfl⟩
    exact Topology.IsUpper.isOpen_iff_generate_Iic_compl.mp hU
  have hscott : ∀ V : Set P, GenerateOpen {t : Set P | ∃ a : P, (Iic a)ᶜ = t} V →
      IsOpen[Topology.scott P univ] V := by
    let _ : TopologicalSpace P := Topology.scott P univ
    have : Topology.IsScott P univ := ⟨rfl⟩
    intro V hVgen
    induction hVgen with
    | basic _ hV =>
      rcases hV with ⟨a, rfl⟩
      exact isClosed_Iic.isOpen_compl
    | univ => exact @isOpen_univ P (Topology.scott P univ)
    | inter _ _ _ _ ih₁ ih₂ =>
      exact @IsOpen.inter P (Topology.scott P univ) _ _ ih₁ ih₂
    | sUnion _ _ ih =>
      exact @isOpen_sUnion P (Topology.scott P univ) _ ih
  exact hscott U hgen

/-- Every $T_1$ topological space is $\mathcal{I}$-stable, $\mathcal{I}$-continuous, sup-sober,
and $\mathcal{DI}$ (parity `(+ + + +)`). -/
theorem t1Space_table1_parity (X : Type u) [TopologicalSpace X] [T1Space X] :
    IsIStable X ∧ IsIContinuous X ∧ IsSupSober X ∧ IsDISpace X :=
  ⟨isIStable_of_t1Space, isIContinuous_of_t1Space, IsSupSober.of_t1Space, IsDISpace.of_t1Space⟩

/-- On the specialization poset `Specialization X` of a $T_1$ space `(X, t)`, both the Alexandroff
upper-set topology and the Scott topology equal the discrete topology `⊥`, and the transferred
topology `t_spec = TopologicalSpace.coinduced Specialization.toEquiv t` satisfies
$\nu(P) \subseteq \tau \subseteq \sigma(P) = \alpha(P)$ (in Mathlib's lattice order:
`Topology.upperSet = Topology.scott = ⊥ ≤ t_spec ≤ Topology.upper`). -/
theorem t1Space_specialization_topologies (X : Type u) [t : TopologicalSpace X] [T1Space X] :
    Topology.upperSet (Specialization X) = ⊥ ∧
      Topology.scott (Specialization X) univ = ⊥ ∧
      Topology.upperSet (Specialization X) = Topology.scott (Specialization X) univ ∧
      Topology.scott (Specialization X) univ ≤
        TopologicalSpace.coinduced Specialization.toEquiv t ∧
      TopologicalSpace.coinduced Specialization.toEquiv t ≤
        Topology.upper (Specialization X) := by
  have hle_eq : ∀ a b : Specialization X, a ≤ b ↔ a = b := fun a b ↦ by
    induction a with | _ x =>
    induction b with | _ y =>
    simp only [Specialization.toEquiv_le_toEquiv, Specialization.toEquiv_inj]
    exact ⟨fun h ↦ h.eq.symm, fun h ↦ h ▸ specializes_rfl⟩
  have hupperSet_bot : Topology.upperSet (Specialization X) = ⊥ := by
    refine le_antisymm ?_ bot_le
    intro U _
    rw [isOpen_upperSet_iff]
    intro a b hab ha
    exact (hle_eq a b).mp hab ▸ ha
  have hscott_bot : Topology.scott (Specialization X) univ = ⊥ := by
    refine le_antisymm ?_ bot_le
    intro U _
    rw [isOpen_scott_iff]
    refine ⟨fun a b hab ha ↦ (hle_eq a b).mp hab ▸ ha, fun D hDne _ s hs hsU ↦ ?_⟩
    obtain ⟨d, hdD⟩ := hDne
    have hds : d = s := (hle_eq d s).mp (hs.1 hdD)
    exact ⟨d, hdD, hds ▸ hsU⟩
  have hspec_le_upper :
      TopologicalSpace.coinduced Specialization.toEquiv t ≤
        Topology.upper (Specialization X) := by
    intro U hU
    have hgen : GenerateOpen {V : Set (Specialization X) | ∃ a, (Iic a)ᶜ = V} U := by
      let _ : TopologicalSpace (Specialization X) := Topology.upper (Specialization X)
      have : Topology.IsUpper (Specialization X) := ⟨rfl⟩
      exact Topology.IsUpper.isOpen_iff_generate_Iic_compl.mp hU
    have hopen : ∀ W : Set (Specialization X),
        GenerateOpen {V : Set (Specialization X) | ∃ a, (Iic a)ᶜ = V} W →
        IsOpen[TopologicalSpace.coinduced Specialization.toEquiv t] W := by
      let tSpec : TopologicalSpace (Specialization X) :=
        TopologicalSpace.coinduced Specialization.toEquiv t
      intro W hWgen
      induction hWgen with
      | basic _ hV =>
        rcases hV with ⟨a, rfl⟩
        induction a with | _ x =>
        have hpre :
            Specialization.toEquiv ⁻¹' (Iic (Specialization.toEquiv x))ᶜ = ({x} : Set X)ᶜ := by
          ext y
          simp only [mem_preimage, mem_compl_iff, mem_Iic, mem_singleton_iff,
            Specialization.toEquiv_le_toEquiv]
          exact not_congr ⟨fun h ↦ h.eq.symm, fun h ↦ h ▸ specializes_rfl⟩
        change IsOpen[t] (Specialization.toEquiv ⁻¹' (Iic (Specialization.toEquiv x))ᶜ)
        rw [hpre]
        exact isClosed_singleton.isOpen_compl
      | univ => exact @isOpen_univ (Specialization X) tSpec
      | inter _ _ _ _ ih₁ ih₂ =>
        exact @IsOpen.inter (Specialization X) tSpec _ _ ih₁ ih₂
      | sUnion _ _ ih =>
        exact @isOpen_sUnion (Specialization X) tSpec _ ih
    exact hopen U hgen
  exact ⟨hupperSet_bot, hscott_bot, hupperSet_bot.trans hscott_bot.symm,
    hscott_bot ▸ bot_le, hspec_le_upper⟩

/-- For any continuous partial order `P`, its Scott space `Topology.WithScott P` satisfies
`(+ + + +)` together with the order-compatible topology chain
$\nu(P) \subseteq \sigma(P) \subseteq \alpha(P)$. -/
theorem withScott_continuous_table1 (P : Type u) [PartialOrder P]
    [Order.IsContinuousPreorder P] :
    IsIStable (WithScott P) ∧
      IsIContinuous (WithScott P) ∧
      IsSupSober (WithScott P) ∧
      IsDISpace (WithScott P) ∧
      Topology.upperSet P ≤ Topology.scott P univ ∧
      Topology.scott P univ ≤ Topology.upper P :=
  ⟨isIStable_withScott_of_isContinuousPreorder P,
   isIContinuous_withScott_of_isContinuousPreorder P,
   isSupSober_withScott_of_isContinuousPreorder P,
   isDISpace_withScott_of_isContinuousPreorder P,
   upperSet_le_scott_univ P,
   scott_univ_le_upper P⟩

/-- For any partial order `P`, its Alexandroff space `Topology.WithUpperSet P` is
$\mathcal{I}$-stable and $\mathcal{DI}$, satisfies $\nu(P) \subseteq \sigma(P) \subseteq \alpha(P)$,
is $\mathcal{I}$-continuous iff `P` is a continuous poset, and is $\mathcal{I}$-continuous whenever
it is sup-sober. -/
theorem withUpperSet_table1 (P : Type u) [PartialOrder P] :
    IsIStable (WithUpperSet P) ∧
      IsDISpace (WithUpperSet P) ∧
      (IsIContinuous (WithUpperSet P) ↔ Order.IsContinuousPreorder P) ∧
      (IsSupSober (WithUpperSet P) → IsIContinuous (WithUpperSet P)) ∧
      Topology.upperSet P ≤ Topology.scott P univ ∧
      Topology.scott P univ ≤ Topology.upper P :=
  ⟨isIStable_withUpperSet P,
   isDISpace_withUpperSet P,
   isIContinuous_withUpperSet_iff_isContinuousPreorder,
   fun _ ↦ isIContinuous_withUpperSet_of_isSupSober,
   upperSet_le_scott_univ P,
   scott_univ_le_upper P⟩

end GeneralTopologies

/-! ### 2. The Alexandroff Real Line $\mathrm{A}\mathbb{R}$ -/

section RealLine

/-- On `ℝ` with its standard linear order, `Order.WayBelow x y` holds if and only if `x < y`. -/
theorem wayBelow_real_iff {x y : ℝ} : Order.WayBelow x y ↔ x < y := by
  rw [Order.wayBelow_iff]
  constructor
  · intro h
    have hne : (Iio y).Nonempty := ⟨y - 1, sub_one_lt y⟩
    have hdir : DirectedOn (· ≤ ·) (Iio y) := fun a ha b hb ↦
      ⟨max a b, max_lt ha hb, le_max_left a b, le_max_right a b⟩
    obtain ⟨d, hd, hxd⟩ := h y hne hdir isLUB_Iio le_rfl
    exact lt_of_le_of_lt hxd hd
  · intro hxy D u _ _ hDlub hyu
    by_contra hnone
    push Not at hnone
    have hub : x ∈ upperBounds D := fun d hd ↦ le_of_lt (hnone d hd)
    have hux : u ≤ x := hDlub.2 hub
    linarith

/-- `ℝ` with its standard linear order is a continuous poset (`Order.IsContinuousPreorder ℝ`). -/
theorem isContinuousPreorder_real : Order.IsContinuousPreorder ℝ := by
  rw [Order.isContinuousPreorder_iff]
  have hset : ∀ y : ℝ, {x : ℝ | Order.WayBelow x y} = Iio y := fun y ↦ by
    ext x
    exact wayBelow_real_iff
  refine ⟨fun y ↦ ?_, fun y ↦ ?_, fun y ↦ ?_⟩
  · rw [hset]
    exact ⟨y - 1, sub_one_lt y⟩
  · rw [hset]
    intro a ha b hb
    exact ⟨max a b, max_lt ha hb, le_max_left a b, le_max_right a b⟩
  · rw [hset]
    exact isLUB_Iio

/-- The Alexandroff upper-set space `Topology.WithUpperSet ℝ` ($\mathrm{A}\mathbb{R}$) is
$\mathcal{I}$-continuous. -/
theorem isIContinuous_withUpperSet_real : IsIContinuous (WithUpperSet ℝ) := by
  rw [isIContinuous_iff]
  intro y
  have hset : irrWayBelowSet y = Iio y := by
    ext x
    rw [mem_irrWayBelowSet_iff, irrWayBelow_withUpperSet_iff, wayBelow_real_iff]
    rfl
  rw [hset]
  have hne : (Iio y).Nonempty :=
    ⟨WithUpperSet.toUpperSet (WithUpperSet.ofUpperSet y - 1),
      sub_one_lt (WithUpperSet.ofUpperSet y)⟩
  have hdir : DirectedOn (· ≤ ·) (Iio y) := fun a ha b hb ↦ by
    have ha' : WithUpperSet.ofUpperSet a < WithUpperSet.ofUpperSet y :=
      (WithUpperSet.ofUpperSetOrderIso (α := ℝ)).lt_iff_lt.mpr ha
    have hb' : WithUpperSet.ofUpperSet b < WithUpperSet.ofUpperSet y :=
      (WithUpperSet.ofUpperSetOrderIso (α := ℝ)).lt_iff_lt.mpr hb
    refine ⟨WithUpperSet.toUpperSet (max (WithUpperSet.ofUpperSet a) (WithUpperSet.ofUpperSet b)),
      ?_, le_max_left (WithUpperSet.ofUpperSet a) (WithUpperSet.ofUpperSet b),
      le_max_right (WithUpperSet.ofUpperSet a) (WithUpperSet.ofUpperSet b)⟩
    exact (WithUpperSet.ofUpperSetOrderIso (α := ℝ)).lt_iff_lt.mp (max_lt ha' hb')
  refine ⟨isIrreducible_withUpperSet_iff_directed.mpr ⟨hne, hdir⟩, ?_⟩
  rw [specLUB_withUpperSet_iff]
  have hlubR : IsLUB (Iio (WithUpperSet.ofUpperSet y)) (WithUpperSet.ofUpperSet y) := isLUB_Iio
  refine ⟨fun x hx ↦ le_of_lt hx, fun u hu ↦ ?_⟩
  exact hlubR.2 fun r hr ↦ hu ((WithUpperSet.ofUpperSetOrderIso (α := ℝ)).lt_iff_lt.mp hr)

/-- The Alexandroff upper-set space `Topology.WithUpperSet ℝ` ($\mathrm{A}\mathbb{R}$) is not
sup-sober. -/
theorem not_isSupSober_withUpperSet_real : ¬ IsSupSober (WithUpperSet ℝ) := by
  intro hss
  let z : WithUpperSet ℝ := WithUpperSet.toUpperSet (0 : ℝ)
  let F : Set (WithUpperSet ℝ) := Iio z
  have hFne : F.Nonempty := ⟨WithUpperSet.toUpperSet (-1 : ℝ), by
    change (-1 : ℝ) < 0
    norm_num⟩
  have hFdir : DirectedOn (· ≤ ·) F := fun a ha b hb ↦ by
    have ha' : WithUpperSet.ofUpperSet a < (0 : ℝ) :=
      (WithUpperSet.ofUpperSetOrderIso (α := ℝ)).lt_iff_lt.mpr ha
    have hb' : WithUpperSet.ofUpperSet b < (0 : ℝ) :=
      (WithUpperSet.ofUpperSetOrderIso (α := ℝ)).lt_iff_lt.mpr hb
    refine ⟨WithUpperSet.toUpperSet (max (WithUpperSet.ofUpperSet a) (WithUpperSet.ofUpperSet b)),
      ?_, le_max_left (WithUpperSet.ofUpperSet a) (WithUpperSet.ofUpperSet b),
      le_max_right (WithUpperSet.ofUpperSet a) (WithUpperSet.ofUpperSet b)⟩
    exact (WithUpperSet.ofUpperSetOrderIso (α := ℝ)).lt_iff_lt.mp (max_lt ha' hb')
  have hFirr : IsIrreducible F := isIrreducible_withUpperSet_iff_directed.mpr ⟨hFne, hFdir⟩
  have hFcl : IsClosed F :=
    Topology.IsUpperSet.isClosed_iff_isLower.mpr (IsLowerSet.Iio z)
  have hFlub : SpecLUB F z := by
    rw [specLUB_withUpperSet_iff]
    have hlubR : IsLUB (Iio (0 : ℝ)) (0 : ℝ) := isLUB_Iio
    refine ⟨fun x hx ↦ le_of_lt hx, fun u hu ↦ ?_⟩
    exact hlubR.2 fun r hr ↦ hu ((WithUpperSet.ofUpperSetOrderIso (α := ℝ)).lt_iff_lt.mp hr)
  have hgen : IsGenericPoint z F :=
    (isSupSober_iff_isGenericPoint_of_specLUB.mp hss) hFirr hFcl hFlub
  have hzF : z ∈ F := hgen.mem
  exact lt_irrefl (0 : ℝ) hzF

/-- On `ℝ`, the upper topology coincides with the Scott topology
(`Topology.upper ℝ = Topology.scott ℝ Set.univ`, i.e., $\nu(\mathbb{R}) = \sigma(\mathbb{R})$). -/
theorem upper_eq_scott_real : Topology.upper ℝ = Topology.scott ℝ univ := by
  refine le_antisymm ?_ (scott_univ_le_upper ℝ)
  intro U hU
  obtain ⟨hUup, hUinacc⟩ := isOpen_scott_iff.mp hU
  let _ : TopologicalSpace ℝ := Topology.upper ℝ
  have : Topology.IsUpper ℝ := ⟨rfl⟩
  refine isOpen_iff_forall_mem_open.mpr fun x hxU ↦ ?_
  have hne : (Iio x).Nonempty := ⟨x - 1, sub_one_lt x⟩
  have hdir : DirectedOn (· ≤ ·) (Iio x) := fun a ha b hb ↦
    ⟨max a b, max_lt ha hb, le_max_left a b, le_max_right a b⟩
  obtain ⟨a, hax, haU⟩ := hUinacc hne hdir isLUB_Iio hxU
  refine ⟨(Iic a)ᶜ, fun y hy ↦ ?_, isClosed_Iic.isOpen_compl, ?_⟩
  · have hay : a ≤ y := le_of_lt (not_le.mp hy)
    exact hUup hay haU
  · exact not_le.mpr hax

/-- On `ℝ`, the Alexandroff upper-set topology is strictly finer than the Scott topology
(`Topology.upperSet ℝ < Topology.scott ℝ Set.univ`, i.e.,
$\sigma(\mathbb{R}) \subsetneq \alpha(\mathbb{R})$). -/
theorem upperSet_lt_scott_real : Topology.upperSet ℝ < Topology.scott ℝ univ := by
  refine lt_of_le_of_ne (upperSet_le_scott_univ ℝ) fun heq ↦ ?_
  have hopen_upperSet : IsOpen[Topology.upperSet ℝ] (Ici (0 : ℝ)) :=
    isOpen_upperSet_iff.mpr (IsUpperSet.Ici 0)
  have hopen_scott : IsOpen[Topology.scott ℝ univ] (Ici (0 : ℝ)) := heq ▸ hopen_upperSet
  have hinacc : DirSupInacc (Ici (0 : ℝ)) := (isOpen_scott_iff.mp hopen_scott).2
  have hne : (Iio (0 : ℝ)).Nonempty := ⟨-1, neg_one_lt_zero⟩
  have hdir : DirectedOn (· ≤ ·) (Iio (0 : ℝ)) := fun a ha b hb ↦
    ⟨max a b, max_lt ha hb, le_max_left a b, le_max_right a b⟩
  obtain ⟨d, hdlt, hdge⟩ := hinacc hne hdir isLUB_Iio (le_refl (0 : ℝ))
  exact not_lt_of_ge hdge hdlt

/-- Parity and order-topology classification for $\mathrm{A}\mathbb{R} = \mathrm{WithUpperSet}\
\mathbb{R}$: parity `(+ + - +)` and
$\nu(\mathbb{R}) = \sigma(\mathbb{R}) \subsetneq \alpha(\mathbb{R})$. -/
theorem withUpperSet_real_table1 :
    IsIStable (WithUpperSet ℝ) ∧
      IsIContinuous (WithUpperSet ℝ) ∧
      ¬ IsSupSober (WithUpperSet ℝ) ∧
      IsDISpace (WithUpperSet ℝ) ∧
      Topology.upper ℝ = Topology.scott ℝ univ ∧
      Topology.upperSet ℝ < Topology.scott ℝ univ :=
  ⟨isIStable_withUpperSet ℝ, isIContinuous_withUpperSet_real, not_isSupSober_withUpperSet_real,
    isDISpace_withUpperSet ℝ, upper_eq_scott_real, upperSet_lt_scott_real⟩

end RealLine

/-! ### 3. The Two-Branch Real Space $\Sigma\mathbb{R}_2$ -/

section TwoRealTopPoset

/-- The poset $\mathbb{R}_2 = (\{1, 2\} \times \mathbb{R}) \cup \{\top\}$ consisting of two
incomparable copies of `ℝ` (`false` for branch `1`, `true` for branch `2`) adjoined with a top
element `top`. -/
inductive TwoRealTop : Type
  /-- The point `r : ℝ` in branch `b : Bool`. -/
  | branch (b : Bool) (r : ℝ) : TwoRealTop
  /-- The top element $\top$ above both branches. -/
  | top : TwoRealTop

namespace TwoRealTop

/-- Defining partial-order relation on `TwoRealTop`: every element is below `top`, and
`branch b₁ r₁ ≤ branch b₂ r₂` if and only if `b₁ = b₂ ∧ r₁ ≤ r₂`. -/
@[expose]
def leRel : TwoRealTop → TwoRealTop → Prop
  | _, top => True
  | top, branch _ _ => False
  | branch b₁ r₁, branch b₂ r₂ => b₁ = b₂ ∧ r₁ ≤ r₂

/-- Unfolding equation for `TwoRealTop.leRel`. -/
theorem leRel_def (x y : TwoRealTop) :
    leRel x y =
      match x, y with
      | _, top => True
      | top, branch _ _ => False
      | branch b₁ r₁, branch b₂ r₂ => b₁ = b₂ ∧ r₁ ≤ r₂ :=
  rfl

end TwoRealTop

/-- Partial-order instance on `TwoRealTop`. -/
scoped instance instPartialOrderTwoRealTop : PartialOrder TwoRealTop where
  le := TwoRealTop.leRel
  le_refl x := by
    cases x with
    | branch _ _ => exact ⟨rfl, le_rfl⟩
    | top => trivial
  le_trans x y z hxy hyz := by
    cases z with
    | top => trivial
    | branch b₃ r₃ =>
      cases y with
      | top => exact False.elim hyz
      | branch b₂ r₂ =>
        cases x with
        | top => exact False.elim hxy
        | branch b₁ r₁ => exact ⟨hxy.1.trans hyz.1, hxy.2.trans hyz.2⟩
  le_antisymm x y hxy hyx := by
    cases x with
    | top =>
      cases y with
      | top => rfl
      | branch _ _ => exact False.elim hxy
    | branch b₁ r₁ =>
      cases y with
      | top => exact False.elim hyx
      | branch b₂ r₂ =>
        cases hxy.1
        rw [le_antisymm hxy.2 hyx.2]

/-- `TwoRealTop` is nontrivial (`branch false 0 ≠ top`). -/
scoped instance instNontrivialTwoRealTop : Nontrivial TwoRealTop :=
  ⟨⟨TwoRealTop.branch false 0, TwoRealTop.top, fun h ↦ TwoRealTop.noConfusion h⟩⟩

namespace TwoRealTop

/-- Unfolding equation for `≤` on `TwoRealTop`. -/
theorem le_def (x y : TwoRealTop) : (x ≤ y) = leRel x y :=
  rfl

@[simp]
theorem le_top (x : TwoRealTop) : x ≤ top := by
  cases x <;> trivial

@[simp, grind =]
theorem top_le_iff {x : TwoRealTop} : top ≤ x ↔ x = top := by
  cases x with
  | top => simp
  | branch _ _ =>
    constructor
    · intro h
      exact False.elim h
    · intro h
      exact TwoRealTop.noConfusion h

@[simp, grind =]
theorem branch_le_branch_iff {b₁ b₂ : Bool} {r₁ r₂ : ℝ} :
    branch b₁ r₁ ≤ branch b₂ r₂ ↔ b₁ = b₂ ∧ r₁ ≤ r₂ :=
  Iff.rfl

/-- Each branch `Set.range (TwoRealTop.branch b)` has least upper bound `TwoRealTop.top`. -/
theorem isLUB_range_branch (b : Bool) : IsLUB (range (branch b)) top := by
  refine ⟨fun _ _ ↦ le_top _, fun u hu ↦ ?_⟩
  cases u with
  | top => exact le_top _
  | branch c s =>
    have hle : branch b (s + 1) ≤ branch c s := hu ⟨s + 1, rfl⟩
    have hs : s + 1 ≤ s := (branch_le_branch_iff.mp hle).2
    linarith

/-- No element of `TwoRealTop` is way below any element of `TwoRealTop`. -/
theorem not_wayBelow (x y : TwoRealTop) : ¬ Order.WayBelow x y := by
  intro hwb
  have hbranch : ∀ b : Bool, ∃ r : ℝ, x ≤ branch b r := fun b ↦ by
    have hne : (range (branch b)).Nonempty := ⟨branch b 0, 0, rfl⟩
    have hdir : DirectedOn (· ≤ ·) (range (branch b)) := by
      rintro _ ⟨r₁, rfl⟩ _ ⟨r₂, rfl⟩
      exact ⟨branch b (max r₁ r₂), ⟨max r₁ r₂, rfl⟩,
        ⟨rfl, le_max_left r₁ r₂⟩, ⟨rfl, le_max_right r₁ r₂⟩⟩
    obtain ⟨_, ⟨r, rfl⟩, hxr⟩ :=
      (Order.wayBelow_iff.mp hwb) top hne hdir (isLUB_range_branch b) (le_top y)
    exact ⟨r, hxr⟩
  obtain ⟨r₁, h₁⟩ := hbranch false
  obtain ⟨r₂, h₂⟩ := hbranch true
  cases x with
  | top => exact TwoRealTop.noConfusion (top_le_iff.mp h₁)
  | branch b s =>
    have hb₁ : b = false := (branch_le_branch_iff.mp h₁).1
    have hb₂ : b = true := (branch_le_branch_iff.mp h₂).1
    exact Bool.noConfusion (hb₁.symm.trans hb₂)

/-- `TwoRealTop` is not a continuous poset (`¬ Order.IsContinuousPreorder TwoRealTop`). -/
theorem not_isContinuousPreorder : ¬ Order.IsContinuousPreorder TwoRealTop := by
  intro hcont
  obtain ⟨x, hx⟩ := hcont.nonempty_wayBelow top
  exact not_wayBelow x top hx

end TwoRealTop

/-- On `TwoRealTop`, the upper topology coincides with the Scott topology
(`Topology.upper TwoRealTop = Topology.scott TwoRealTop Set.univ`, i.e.,
$\nu(\mathbb{R}_2) = \sigma(\mathbb{R}_2)$). -/
theorem upper_eq_scott_twoRealTop :
    Topology.upper TwoRealTop = Topology.scott TwoRealTop univ := by
  refine le_antisymm ?_ (scott_univ_le_upper TwoRealTop)
  intro U hU
  have hF : IsClosed[Topology.scott TwoRealTop univ] Uᶜ := by
    let _ : TopologicalSpace TwoRealTop := Topology.scott TwoRealTop univ
    exact hU.isClosed_compl
  obtain ⟨hFlower, hFdsc⟩ := isClosed_scott_iff.mp hF
  suffices hcl : IsClosed[Topology.upper TwoRealTop] Uᶜ from
    (@isClosed_compl_iff TwoRealTop (Topology.upper TwoRealTop) U).mp hcl
  let _ : TopologicalSpace TwoRealTop := Topology.upper TwoRealTop
  have : Topology.IsUpper TwoRealTop := ⟨rfl⟩
  by_cases htop : TwoRealTop.top ∈ Uᶜ
  · have huniv : Uᶜ = univ :=
      eq_univ_iff_forall.mpr fun x ↦ hFlower (TwoRealTop.le_top x) htop
    rw [huniv]
    exact isClosed_univ
  · have hbranch_closed : ∀ b : Bool,
        IsClosed ({x ∈ Uᶜ | ∃ r : ℝ, x = TwoRealTop.branch b r}) := by
      intro b
      let S : Set ℝ := {r : ℝ | TwoRealTop.branch b r ∈ Uᶜ}
      have hSbdd : BddAbove S := by
        by_contra hunb
        rw [not_bddAbove_iff] at hunb
        let D : Set TwoRealTop := TwoRealTop.branch b '' S
        obtain ⟨r₀, hr₀S, _⟩ := hunb 0
        have hDne : D.Nonempty := ⟨TwoRealTop.branch b r₀, r₀, hr₀S, rfl⟩
        have hDdir : DirectedOn (· ≤ ·) D := by
          rintro _ ⟨r₁, hr₁, rfl⟩ _ ⟨r₂, hr₂, rfl⟩
          rcases le_total r₁ r₂ with h₁₂ | h₂₁
          · exact ⟨TwoRealTop.branch b r₂, ⟨r₂, hr₂, rfl⟩, ⟨rfl, h₁₂⟩, ⟨rfl, le_rfl⟩⟩
          · exact ⟨TwoRealTop.branch b r₁, ⟨r₁, hr₁, rfl⟩, ⟨rfl, le_rfl⟩, ⟨rfl, h₂₁⟩⟩
        have hDlub : IsLUB D TwoRealTop.top := by
          refine ⟨fun _ _ ↦ TwoRealTop.le_top _, fun u hu ↦ ?_⟩
          cases u with
          | top => exact TwoRealTop.le_top _
          | branch c s =>
            obtain ⟨r, hrS, hsr⟩ := hunb s
            have hle : TwoRealTop.branch b r ≤ TwoRealTop.branch c s := hu ⟨r, hrS, rfl⟩
            have hrs : r ≤ s := (TwoRealTop.branch_le_branch_iff.mp hle).2
            linarith
        have hDsub : D ⊆ Uᶜ := by
          rintro _ ⟨r, hrS, rfl⟩
          exact hrS
        exact htop (hFdsc hDsub hDne hDdir hDlub)
      by_cases hSne : S.Nonempty
      · let m : ℝ := sSup S
        let D : Set TwoRealTop := TwoRealTop.branch b '' S
        obtain ⟨r₀, hr₀S⟩ := hSne
        have hDne : D.Nonempty := ⟨TwoRealTop.branch b r₀, r₀, hr₀S, rfl⟩
        have hDdir : DirectedOn (· ≤ ·) D := by
          rintro _ ⟨r₁, hr₁, rfl⟩ _ ⟨r₂, hr₂, rfl⟩
          rcases le_total r₁ r₂ with h₁₂ | h₂₁
          · exact ⟨TwoRealTop.branch b r₂, ⟨r₂, hr₂, rfl⟩, ⟨rfl, h₁₂⟩, ⟨rfl, le_rfl⟩⟩
          · exact ⟨TwoRealTop.branch b r₁, ⟨r₁, hr₁, rfl⟩, ⟨rfl, le_rfl⟩, ⟨rfl, h₂₁⟩⟩
        have hDlub : IsLUB D (TwoRealTop.branch b m) := by
          refine ⟨?_, fun u hu ↦ ?_⟩
          · rintro _ ⟨r, hrS, rfl⟩
            exact ⟨rfl, le_csSup hSbdd hrS⟩
          · cases u with
            | top => exact TwoRealTop.le_top _
            | branch c s =>
              have hbc : b = c := (TwoRealTop.branch_le_branch_iff.mp (hu ⟨r₀, hr₀S, rfl⟩)).1
              have hms : m ≤ s := csSup_le ⟨r₀, hr₀S⟩ fun r hrS ↦
                (TwoRealTop.branch_le_branch_iff.mp (hu ⟨r, hrS, rfl⟩)).2
              exact ⟨hbc, hms⟩
        have hDsub : D ⊆ Uᶜ := by
          rintro _ ⟨r, hrS, rfl⟩
          exact hrS
        have hmF : TwoRealTop.branch b m ∈ Uᶜ := hFdsc hDsub hDne hDdir hDlub
        have heq : {x ∈ Uᶜ | ∃ r : ℝ, x = TwoRealTop.branch b r} = Iic (TwoRealTop.branch b m) := by
          ext x
          constructor
          · rintro ⟨hxF, r, rfl⟩
            exact ⟨rfl, le_csSup hSbdd hxF⟩
          · intro hle
            cases x with
            | top =>
              have hne : TwoRealTop.branch b m = TwoRealTop.top := TwoRealTop.top_le_iff.mp hle
              exact False.elim (TwoRealTop.noConfusion hne)
            | branch c r =>
              have hcr := TwoRealTop.branch_le_branch_iff.mp hle
              exact ⟨hFlower hle hmF, r, hcr.1 ▸ rfl⟩
        rw [heq]
        exact isClosed_Iic
      · have hempty : {x ∈ Uᶜ | ∃ r : ℝ, x = TwoRealTop.branch b r} = ∅ := by
          ext x
          simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_exists]
          intro hxF r hxr
          rw [hxr] at hxF
          exact hSne ⟨r, hxF⟩
        rw [hempty]
        exact isClosed_empty
    have hsplit : Uᶜ = {x ∈ Uᶜ | ∃ r : ℝ, x = TwoRealTop.branch false r} ∪
        {x ∈ Uᶜ | ∃ r : ℝ, x = TwoRealTop.branch true r} := by
      ext x
      constructor
      · intro hxF
        cases x with
        | top => exact absurd hxF htop
        | branch b r =>
          cases b
          · exact Or.inl ⟨hxF, r, rfl⟩
          · exact Or.inr ⟨hxF, r, rfl⟩
      · rintro (⟨hxF, _⟩ | ⟨hxF, _⟩) <;> exact hxF
    rw [hsplit]
    exact (hbranch_closed false).union (hbranch_closed true)

/-- On `TwoRealTop`, the Alexandroff upper-set topology is strictly finer than the Scott topology
(`Topology.upperSet TwoRealTop < Topology.scott TwoRealTop Set.univ`, i.e.,
$\sigma(\mathbb{R}_2) \subsetneq \alpha(\mathbb{R}_2)$). -/
theorem upperSet_lt_scott_twoRealTop :
    Topology.upperSet TwoRealTop < Topology.scott TwoRealTop univ := by
  refine lt_of_le_of_ne (upperSet_le_scott_univ TwoRealTop) fun heq ↦ ?_
  have hopen_upperSet :
      IsOpen[Topology.upperSet TwoRealTop] ({TwoRealTop.top} : Set TwoRealTop) := by
    rw [isOpen_upperSet_iff]
    intro a b hab ha
    rw [mem_singleton_iff] at ha ⊢
    exact TwoRealTop.top_le_iff.mp (ha ▸ hab)
  have hopen_scott :
      IsOpen[Topology.scott TwoRealTop univ] ({TwoRealTop.top} : Set TwoRealTop) :=
    heq ▸ hopen_upperSet
  have hinacc : DirSupInacc ({TwoRealTop.top} : Set TwoRealTop) :=
    (isOpen_scott_iff.mp hopen_scott).2
  have hne : (range (TwoRealTop.branch false)).Nonempty := ⟨TwoRealTop.branch false 0, 0, rfl⟩
  have hdir : DirectedOn (· ≤ ·) (range (TwoRealTop.branch false)) := by
    rintro _ ⟨r₁, rfl⟩ _ ⟨r₂, rfl⟩
    exact ⟨TwoRealTop.branch false (max r₁ r₂), ⟨max r₁ r₂, rfl⟩,
      ⟨rfl, le_max_left r₁ r₂⟩, ⟨rfl, le_max_right r₁ r₂⟩⟩
  obtain ⟨_, ⟨r, rfl⟩, htop⟩ :=
    hinacc hne hdir (TwoRealTop.isLUB_range_branch false) (mem_singleton _)
  exact TwoRealTop.noConfusion (mem_singleton_iff.mp htop)

/-- The Scott space `Topology.WithScott TwoRealTop` ($\Sigma\mathbb{R}_2$) is sup-sober. -/
theorem isSupSober_withScott_twoRealTop : IsSupSober (WithScott TwoRealTop) :=
  isSupSober_withScott_of_upper_eq_scott upper_eq_scott_twoRealTop

/-- The Scott space `Topology.WithScott TwoRealTop` ($\Sigma\mathbb{R}_2$) is a $\mathcal{DI}$
space. -/
theorem isDISpace_withScott_twoRealTop : IsDISpace (WithScott TwoRealTop) where
  exists_directed_subset_specLowerClosure E s hE hs := by
    have hlub : IsLUB E s := specLUB_withScott_iff.mp hs
    cases h : WithScott.ofScott s with
    | branch b r =>
      have hs_eq : s = WithScott.toScott (TwoRealTop.branch b r) := by
        rw [← WithScott.toScott_ofScott s, h]
      refine ⟨E, hE.nonempty, ?_, fun z hz ↦ ⟨z, hz, specializes_rfl⟩, hs⟩
      intro x hx y hy
      have hxle : WithScott.ofScott x ≤ TwoRealTop.branch b r := by
        have h1 := hlub.1 hx
        change WithScott.ofScott x ≤ WithScott.ofScott s at h1
        rwa [h] at h1
      have hyle : WithScott.ofScott y ≤ TwoRealTop.branch b r := by
        have h1 := hlub.1 hy
        change WithScott.ofScott y ≤ WithScott.ofScott s at h1
        rwa [h] at h1
      cases hx' : WithScott.ofScott x with
      | top =>
        rw [hx'] at hxle
        exact False.elim (TwoRealTop.noConfusion (TwoRealTop.top_le_iff.mp hxle))
      | branch bx rx =>
        cases hy' : WithScott.ofScott y with
        | top =>
          rw [hy'] at hyle
          exact False.elim (TwoRealTop.noConfusion (TwoRealTop.top_le_iff.mp hyle))
        | branch by' ry =>
          rw [hx'] at hxle
          rw [hy'] at hyle
          have hbx : bx = b := (TwoRealTop.branch_le_branch_iff.mp hxle).1
          have hby : by' = b := (TwoRealTop.branch_le_branch_iff.mp hyle).1
          rcases le_total rx ry with hxy | hyx
          · refine ⟨y, hy, specializes_withScott_iff.mpr ?_, specializes_rfl⟩
            change WithScott.ofScott x ≤ WithScott.ofScott y
            rw [hx', hy', TwoRealTop.branch_le_branch_iff]
            exact ⟨hbx.trans hby.symm, hxy⟩
          · refine ⟨x, hx, specializes_rfl, specializes_withScott_iff.mpr ?_⟩
            change WithScott.ofScott y ≤ WithScott.ofScott x
            rw [hx', hy', TwoRealTop.branch_le_branch_iff]
            exact ⟨hby.trans hbx.symm, hyx⟩
    | top =>
      have hs_eq : s = WithScott.toScott TwoRealTop.top := by
        rw [← WithScott.toScott_ofScott s, h]
      by_cases htopE : s ∈ E
      · refine ⟨{s}, singleton_nonempty s, ?_, ?_, specLUB_withScott_iff.mpr isLUB_singleton⟩
        · intro a ha b hb
          rw [mem_singleton_iff] at ha hb
          exact ⟨s, mem_singleton s, ha ▸ specializes_rfl, hb ▸ specializes_rfl⟩
        · intro z hz
          exact ⟨s, htopE, (mem_singleton_iff.mp hz) ▸ specializes_rfl⟩
      · let S : Bool → Set ℝ := fun b ↦ {r : ℝ | WithScott.toScott (TwoRealTop.branch b r) ∈ E}
        have hunb : ∃ b : Bool, ¬ BddAbove (S b) := by
          by_contra hboth
          push Not at hboth
          obtain ⟨M₀, hM₀⟩ := hboth false
          obtain ⟨M₁, hM₁⟩ := hboth true
          let C₀ : Set (WithScott TwoRealTop) :=
            Iic (WithScott.toScott (TwoRealTop.branch false M₀))
          let C₁ : Set (WithScott TwoRealTop) :=
            Iic (WithScott.toScott (TwoRealTop.branch true M₁))
          have hsub : E ⊆ C₀ ∪ C₁ := by
            intro x hxE
            cases hx' : WithScott.ofScott x with
            | top =>
              have hxs : x = s := by
                rw [← WithScott.toScott_ofScott x, hx', ← hs_eq]
              rw [hxs] at hxE
              exact absurd hxE htopE
            | branch b r =>
              have hx_eq : WithScott.toScott (TwoRealTop.branch b r) = x := by
                rw [← hx', WithScott.toScott_ofScott x]
              cases b
              · left
                change WithScott.ofScott x ≤ TwoRealTop.branch false M₀
                rw [hx']
                have hrS : r ∈ S false := by
                  change WithScott.toScott (TwoRealTop.branch false r) ∈ E
                  rwa [hx_eq]
                exact ⟨rfl, hM₀ hrS⟩
              · right
                change WithScott.ofScott x ≤ TwoRealTop.branch true M₁
                rw [hx']
                have hrS : r ∈ S true := by
                  change WithScott.toScott (TwoRealTop.branch true r) ∈ E
                  rwa [hx_eq]
                exact ⟨rfl, hM₁ hrS⟩
          have hsplit : E ⊆ C₀ ∨ E ⊆ C₁ :=
            isPreirreducible_iff_isClosed_union_isClosed.mp hE.isPreirreducible
              C₀ C₁ isClosed_Iic isClosed_Iic hsub
          rcases hsplit with h0 | h1
          · have hle : s ≤ WithScott.toScott (TwoRealTop.branch false M₀) := hlub.2 h0
            rw [hs_eq] at hle
            exact TwoRealTop.noConfusion (TwoRealTop.top_le_iff.mp hle)
          · have hle : s ≤ WithScott.toScott (TwoRealTop.branch true M₁) := hlub.2 h1
            rw [hs_eq] at hle
            exact TwoRealTop.noConfusion (TwoRealTop.top_le_iff.mp hle)
        obtain ⟨b, hb⟩ := hunb
        rw [not_bddAbove_iff] at hb
        let D : Set (WithScott TwoRealTop) :=
          range (fun r : ℝ ↦ WithScott.toScott (TwoRealTop.branch b r))
        refine ⟨D, ⟨WithScott.toScott (TwoRealTop.branch b 0), 0, rfl⟩, ?_, ?_, ?_⟩
        · rintro _ ⟨r₁, rfl⟩ _ ⟨r₂, rfl⟩
          exact ⟨WithScott.toScott (TwoRealTop.branch b (max r₁ r₂)), ⟨max r₁ r₂, rfl⟩,
            specializes_withScott_iff.mpr ⟨rfl, le_max_left r₁ r₂⟩,
            specializes_withScott_iff.mpr ⟨rfl, le_max_right r₁ r₂⟩⟩
        · rintro _ ⟨r, rfl⟩
          obtain ⟨r', hr'S, hrr'⟩ := hb r
          exact ⟨WithScott.toScott (TwoRealTop.branch b r'), hr'S,
            specializes_withScott_iff.mpr ⟨rfl, le_of_lt hrr'⟩⟩
        · rw [hs_eq, specLUB_withScott_iff]
          exact TwoRealTop.isLUB_range_branch b

/-- In `Topology.WithScott TwoRealTop`, the relation `irrWayBelow` is empty
(`∀ x y, ¬ x ≪_I y`). -/
theorem not_irrWayBelow_withScott_twoRealTop (x y : WithScott TwoRealTop) : ¬ irrWayBelow x y := by
  intro hwb
  have hbranch : ∀ b : Bool, ∃ r : ℝ, WithScott.ofScott x ≤ TwoRealTop.branch b r := fun b ↦ by
    let D : Set (WithScott TwoRealTop) :=
      range (fun r : ℝ ↦ WithScott.toScott (TwoRealTop.branch b r))
    have hDne : D.Nonempty := ⟨WithScott.toScott (TwoRealTop.branch b 0), 0, rfl⟩
    have hDdir : DirectedOn (fun u v ↦ v ⤳ u) D := by
      rintro _ ⟨r₁, rfl⟩ _ ⟨r₂, rfl⟩
      exact ⟨WithScott.toScott (TwoRealTop.branch b (max r₁ r₂)), ⟨max r₁ r₂, rfl⟩,
        specializes_withScott_iff.mpr ⟨rfl, le_max_left r₁ r₂⟩,
        specializes_withScott_iff.mpr ⟨rfl, le_max_right r₁ r₂⟩⟩
    have hDirr : IsIrreducible D := isIrreducible_of_directedOn_of_spec hDne hDdir
    have hDlub : SpecLUB D (WithScott.toScott TwoRealTop.top) :=
      specLUB_withScott_iff.mpr (TwoRealTop.isLUB_range_branch b)
    obtain ⟨_, ⟨r, rfl⟩, hrx⟩ :=
      (irrWayBelow_iff.mp hwb) hDirr hDlub (specializes_withScott_iff.mpr (TwoRealTop.le_top _))
    exact ⟨r, specializes_withScott_iff.mp hrx⟩
  obtain ⟨r₁, h₁⟩ := hbranch false
  obtain ⟨r₂, h₂⟩ := hbranch true
  cases hx : WithScott.ofScott x with
  | top =>
    rw [hx] at h₁
    exact TwoRealTop.noConfusion (TwoRealTop.top_le_iff.mp h₁)
  | branch b s =>
    rw [hx] at h₁ h₂
    have hb₁ : b = false := (TwoRealTop.branch_le_branch_iff.mp h₁).1
    have hb₂ : b = true := (TwoRealTop.branch_le_branch_iff.mp h₂).1
    exact Bool.noConfusion (hb₁.symm.trans hb₂)

/-- The Scott space `Topology.WithScott TwoRealTop` ($\Sigma\mathbb{R}_2$) is
$\mathcal{I}$-stable. -/
theorem isIStable_withScott_twoRealTop : IsIStable (WithScott TwoRealTop) :=
  isIStable_of_not_irrWayBelow not_irrWayBelow_withScott_twoRealTop

/-- The Scott space `Topology.WithScott TwoRealTop` ($\Sigma\mathbb{R}_2$) is not
$\mathcal{I}$-continuous. -/
theorem not_isIContinuous_withScott_twoRealTop : ¬ IsIContinuous (WithScott TwoRealTop) :=
  not_isIContinuous_of_not_irrWayBelow (WithScott.toScott TwoRealTop.top)
    not_irrWayBelow_withScott_twoRealTop

/-- Parity and order-topology classification for $\Sigma\mathbb{R}_2 = \mathrm{WithScott}\
\mathrm{TwoRealTop}$: parity `(+ - + +)` and
$\nu(\mathbb{R}_2) = \sigma(\mathbb{R}_2) \subsetneq \alpha(\mathbb{R}_2)$. -/
theorem withScott_twoRealTop_table1 :
    IsIStable (WithScott TwoRealTop) ∧
      ¬ IsIContinuous (WithScott TwoRealTop) ∧
      IsSupSober (WithScott TwoRealTop) ∧
      IsDISpace (WithScott TwoRealTop) ∧
      Topology.upper TwoRealTop = Topology.scott TwoRealTop univ ∧
      Topology.upperSet TwoRealTop < Topology.scott TwoRealTop univ :=
  ⟨isIStable_withScott_twoRealTop, not_isIContinuous_withScott_twoRealTop,
    isSupSober_withScott_twoRealTop, isDISpace_withScott_twoRealTop,
    upper_eq_scott_twoRealTop, upperSet_lt_scott_twoRealTop⟩

end TwoRealTopPoset

/-! ### 4. The Alexandroff Poset $\mathrm{A}T$ -/

section PosetTSpace

/-- Underlying subset of `ℝ × ℝ` defining the poset
$T = \{(1 - \frac{1}{n+1}, 0) \mid n \in \mathbb{N}\} \cup \{(0, 1), (1, 1)\}$. -/
@[expose]
def posetTCarrier : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | (∃ n : ℕ, p = (1 - 1 / ((n : ℝ) + 1), 0)) ∨ p = (0, 1) ∨ p = (1, 1)}

/-- Unfolding equation for `posetTCarrier`. -/
theorem posetTCarrier_def :
    posetTCarrier =
      {p : ℝ × ℝ | (∃ n : ℕ, p = (1 - 1 / ((n : ℝ) + 1), 0)) ∨ p = (0, 1) ∨ p = (1, 1)} :=
  rfl

@[grind =]
theorem mem_posetTCarrier_iff {p : ℝ × ℝ} :
    p ∈ posetTCarrier ↔ (∃ n : ℕ, p = (1 - 1 / ((n : ℝ) + 1), 0)) ∨ p = (0, 1) ∨ p = (1, 1) :=
  Iff.rfl

/-- The poset $T = \{(1 - \frac{1}{n+1}, 0) \mid n \in \mathbb{N}\} \cup \{(0, 1), (1, 1)\}$
equipped with the componentwise partial order inherited from `ℝ × ℝ`. -/
abbrev PosetT : Type :=
  {p : ℝ × ℝ // p ∈ posetTCarrier}

namespace PosetT

/-- The sequence element `(1 - 1 / (n + 1), 0)` in `PosetT`. -/
@[expose]
noncomputable def seq (n : ℕ) : PosetT :=
  ⟨(1 - 1 / ((n : ℝ) + 1), 0), Or.inl ⟨n, rfl⟩⟩

/-- Unfolding equation for `PosetT.seq`. -/
theorem seq_def (n : ℕ) : seq n = ⟨(1 - 1 / ((n : ℝ) + 1), 0), Or.inl ⟨n, rfl⟩⟩ :=
  rfl

/-- The element `(0, 1)` in `PosetT`. -/
@[expose]
def leftTop : PosetT :=
  ⟨(0, 1), Or.inr (Or.inl rfl)⟩

/-- Unfolding equation for `PosetT.leftTop`. -/
theorem leftTop_def : leftTop = ⟨(0, 1), Or.inr (Or.inl rfl)⟩ :=
  rfl

/-- The top element `(1, 1)` in `PosetT`. -/
@[expose]
def top : PosetT :=
  ⟨(1, 1), Or.inr (Or.inr rfl)⟩

/-- Unfolding equation for `PosetT.top`. -/
theorem top_def : top = ⟨(1, 1), Or.inr (Or.inr rfl)⟩ :=
  rfl

end PosetT

/-- `PosetT` is nontrivial (`leftTop ≠ top`). -/
scoped instance instNontrivialPosetT : Nontrivial PosetT :=
  ⟨⟨PosetT.leftTop, PosetT.top, fun h ↦ by
    have h1 : (0 : ℝ) = 1 := congrArg (fun x : PosetT ↦ x.1.1) h
    linarith⟩⟩

namespace PosetT

/-- Exhaustive case split for elements of `PosetT`. -/
theorem eq_seq_or_leftTop_or_top (x : PosetT) :
    (∃ n : ℕ, x = seq n) ∨ x = leftTop ∨ x = top := by
  rcases x with ⟨p, ⟨n, rfl⟩ | rfl | rfl⟩
  · exact Or.inl ⟨n, rfl⟩
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private lemma inv_succ_pos (n : ℕ) : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by
  positivity

@[simp, grind =]
theorem seq_le_seq_iff {m n : ℕ} : seq m ≤ seq n ↔ m ≤ n := by
  change (1 - 1 / ((m : ℝ) + 1) ≤ 1 - 1 / ((n : ℝ) + 1) ∧ (0 : ℝ) ≤ 0) ↔ m ≤ n
  simp only [le_refl, and_true, sub_le_sub_iff_left]
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [one_div_le_one_div hn hm]
  constructor
  · intro h
    exact_mod_cast (show (m : ℝ) ≤ (n : ℝ) by linarith)
  · intro h
    have h' : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
    linarith

@[simp, grind =]
theorem seq_le_leftTop_iff {n : ℕ} : seq n ≤ leftTop ↔ n = 0 := by
  change (1 - 1 / ((n : ℝ) + 1) ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 1) ↔ n = 0
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  simp only [h01, and_true]
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  constructor
  · intro h
    have h1 : (1 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by linarith
    have h2 : (n : ℝ) + 1 ≤ 1 := by
      have := (le_div_iff₀ hn).mp h1
      linarith
    have h3 : (n : ℝ) ≤ 0 := by linarith
    have h4 : n ≤ 0 := by exact_mod_cast h3
    omega
  · rintro rfl
    norm_num

@[simp]
theorem not_leftTop_le_seq (n : ℕ) : ¬ leftTop ≤ seq n := by
  intro h
  have h10 : (1 : ℝ) ≤ 0 := h.2
  linarith

@[simp]
theorem le_top (x : PosetT) : x ≤ top := by
  rcases eq_seq_or_leftTop_or_top x with ⟨n, rfl⟩ | rfl | rfl
  · change 1 - 1 / ((n : ℝ) + 1) ≤ 1 ∧ (0 : ℝ) ≤ 1
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := inv_succ_pos n
    constructor <;> linarith
  · change (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1
    norm_num
  · exact le_rfl

@[simp, grind =]
theorem top_le_iff {x : PosetT} : top ≤ x ↔ x = top := by
  rcases eq_seq_or_leftTop_or_top x with ⟨n, rfl⟩ | rfl | rfl
  · constructor
    · intro h
      have h10 : (1 : ℝ) ≤ 0 := h.2
      linarith
    · intro h
      have h10 : (seq n).1.2 = top.1.2 := congrArg (fun z : PosetT ↦ z.1.2) h
      change (0 : ℝ) = 1 at h10
      linarith
  · constructor
    · intro h
      have h10 : (1 : ℝ) ≤ 0 := h.1
      linarith
    · intro h
      have h10 : leftTop.1.1 = top.1.1 := congrArg (fun z : PosetT ↦ z.1.1) h
      change (0 : ℝ) = 1 at h10
      linarith
  · simp

/-- The strictly increasing chain `Set.range PosetT.seq` has least upper bound `PosetT.top`. -/
theorem isLUB_range_seq : IsLUB (range seq) top := by
  refine ⟨fun _ _ ↦ le_top _, fun u hu ↦ ?_⟩
  rcases eq_seq_or_leftTop_or_top u with ⟨m, rfl⟩ | rfl | rfl
  · have hle : seq (m + 1) ≤ seq m := hu ⟨m + 1, rfl⟩
    have := seq_le_seq_iff.mp hle
    omega
  · have hle : seq 1 ≤ leftTop := hu ⟨1, rfl⟩
    have := seq_le_leftTop_iff.mp hle
    omega
  · exact le_rfl

/-- `PosetT.leftTop` is not way below itself in `PosetT`. -/
theorem not_wayBelow_leftTop_self : ¬ Order.WayBelow leftTop leftTop := by
  intro hwb
  have hne : (range seq).Nonempty := ⟨seq 0, 0, rfl⟩
  have hdir : DirectedOn (· ≤ ·) (range seq) := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    exact ⟨seq (max m n), ⟨max m n, rfl⟩,
      seq_le_seq_iff.mpr (le_max_left m n), seq_le_seq_iff.mpr (le_max_right m n)⟩
  obtain ⟨_, ⟨n, rfl⟩, hle⟩ :=
    (Order.wayBelow_iff.mp hwb) top hne hdir isLUB_range_seq (le_top leftTop)
  exact not_leftTop_le_seq n hle

/-- Every element way below `PosetT.leftTop` in `PosetT` is equal to `PosetT.seq 0`. -/
theorem wayBelow_leftTop_subset : {x : PosetT | Order.WayBelow x leftTop} ⊆ {seq 0} := by
  intro x hx
  have hle : x ≤ leftTop := hx.le_of_preorder
  rcases eq_seq_or_leftTop_or_top x with ⟨n, rfl⟩ | rfl | rfl
  · rw [mem_singleton_iff, seq_le_leftTop_iff.mp hle]
  · exact absurd hx not_wayBelow_leftTop_self
  · have h10 : (1 : ℝ) ≤ 0 := hle.1
    linarith

/-- `PosetT` is not a continuous poset (`¬ Order.IsContinuousPreorder PosetT`). -/
theorem not_isContinuousPreorder : ¬ Order.IsContinuousPreorder PosetT := by
  intro hcont
  have hlub : IsLUB {x : PosetT | Order.WayBelow x leftTop} leftTop :=
    hcont.isLUB_wayBelow leftTop
  have hub : seq 0 ∈ upperBounds {x : PosetT | Order.WayBelow x leftTop} := fun x hx ↦
    (mem_singleton_iff.mp (wayBelow_leftTop_subset hx)).le
  exact not_leftTop_le_seq 0 (hlub.2 hub)

end PosetT

/-- The Alexandroff upper-set space `Topology.WithUpperSet PosetT` ($\mathrm{A}T$) is not
$\mathcal{I}$-continuous. -/
theorem not_isIContinuous_withUpperSet_posetT : ¬ IsIContinuous (WithUpperSet PosetT) := by
  intro hcont
  let a : WithUpperSet PosetT := WithUpperSet.toUpperSet PosetT.leftTop
  have hlub : IsLUB (irrWayBelowSet a) a :=
    specLUB_withUpperSet_iff.mp (isIContinuous_iff.mp hcont a).2
  have hub : WithUpperSet.toUpperSet (PosetT.seq 0) ∈ upperBounds (irrWayBelowSet a) := by
    intro x hx
    have hwb : Order.WayBelow (WithUpperSet.ofUpperSet x) PosetT.leftTop :=
      irrWayBelow_withUpperSet_iff.mp (mem_irrWayBelowSet_iff.mp hx)
    have hxeq : WithUpperSet.ofUpperSet x = PosetT.seq 0 :=
      mem_singleton_iff.mp (PosetT.wayBelow_leftTop_subset hwb)
    exact hxeq.le
  exact PosetT.not_leftTop_le_seq 0 (hlub.2 hub)

/-- The Alexandroff upper-set space `Topology.WithUpperSet PosetT` ($\mathrm{A}T$) is not
sup-sober. -/
theorem not_isSupSober_withUpperSet_posetT : ¬ IsSupSober (WithUpperSet PosetT) := by
  intro hss
  let F : Set (WithUpperSet PosetT) := range (fun n : ℕ ↦ WithUpperSet.toUpperSet (PosetT.seq n))
  have hFne : F.Nonempty := ⟨WithUpperSet.toUpperSet (PosetT.seq 0), 0, rfl⟩
  have hFdir : DirectedOn (· ≤ ·) F := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    exact ⟨WithUpperSet.toUpperSet (PosetT.seq (max m n)), ⟨max m n, rfl⟩,
      PosetT.seq_le_seq_iff.mpr (le_max_left m n),
      PosetT.seq_le_seq_iff.mpr (le_max_right m n)⟩
  have hFirr : IsIrreducible F := isIrreducible_withUpperSet_iff_directed.mpr ⟨hFne, hFdir⟩
  have hFlower : IsLowerSet F := by
    rintro _ x hle ⟨n, rfl⟩
    rcases PosetT.eq_seq_or_leftTop_or_top (WithUpperSet.ofUpperSet x) with ⟨k, hk⟩ | hk | hk
    · refine ⟨k, ?_⟩
      change WithUpperSet.toUpperSet (PosetT.seq k) = x
      rw [← hk]
      rfl
    · exact absurd (hk ▸ hle : PosetT.leftTop ≤ PosetT.seq n) (PosetT.not_leftTop_le_seq n)
    · have htop : PosetT.top ≤ PosetT.seq n := hk ▸ hle
      have h10 : (1 : ℝ) ≤ 0 := htop.2
      linarith
  have hFcl : IsClosed F := Topology.IsUpperSet.isClosed_iff_isLower.mpr hFlower
  have hFlub : SpecLUB F (WithUpperSet.toUpperSet PosetT.top) :=
    specLUB_withUpperSet_iff.mpr PosetT.isLUB_range_seq
  have hgen : IsGenericPoint (WithUpperSet.toUpperSet PosetT.top) F :=
    (isSupSober_iff_isGenericPoint_of_specLUB.mp hss) hFirr hFcl hFlub
  obtain ⟨n, hn⟩ := hgen.mem
  have h10 : (0 : ℝ) = 1 := congrArg (fun z : WithUpperSet PosetT ↦ (WithUpperSet.ofUpperSet z).1.2)
    hn
  linarith

/-- On `PosetT`, the upper topology coincides with the Scott topology
(`Topology.upper PosetT = Topology.scott PosetT Set.univ`, i.e., $\nu(T) = \sigma(T)$). -/
theorem upper_eq_scott_posetT : Topology.upper PosetT = Topology.scott PosetT univ := by
  refine le_antisymm ?_ (scott_univ_le_upper PosetT)
  intro U hU
  have hF : IsClosed[Topology.scott PosetT univ] Uᶜ := by
    let _ : TopologicalSpace PosetT := Topology.scott PosetT univ
    exact hU.isClosed_compl
  obtain ⟨hFlower, hFdsc⟩ := isClosed_scott_iff.mp hF
  suffices hcl : IsClosed[Topology.upper PosetT] Uᶜ from
    (@isClosed_compl_iff PosetT (Topology.upper PosetT) U).mp hcl
  let _ : TopologicalSpace PosetT := Topology.upper PosetT
  have : Topology.IsUpper PosetT := ⟨rfl⟩
  by_cases htop : PosetT.top ∈ Uᶜ
  · have huniv : Uᶜ = univ :=
      eq_univ_iff_forall.mpr fun x ↦ hFlower (PosetT.le_top x) htop
    rw [huniv]
    exact isClosed_univ
  · let S : Set ℕ := {n : ℕ | PosetT.seq n ∈ Uᶜ}
    have hSbdd : BddAbove S := by
      by_contra hunb
      rw [not_bddAbove_iff] at hunb
      let D : Set PosetT := PosetT.seq '' S
      obtain ⟨n₀, hn₀S, _⟩ := hunb 0
      have hDne : D.Nonempty := ⟨PosetT.seq n₀, n₀, hn₀S, rfl⟩
      have hDdir : DirectedOn (· ≤ ·) D := by
        rintro _ ⟨m, hmS, rfl⟩ _ ⟨n, hnS, rfl⟩
        rcases le_total m n with hmn | hnm
        · exact ⟨PosetT.seq n, ⟨n, hnS, rfl⟩, PosetT.seq_le_seq_iff.mpr hmn, le_rfl⟩
        · exact ⟨PosetT.seq m, ⟨m, hmS, rfl⟩, le_rfl, PosetT.seq_le_seq_iff.mpr hnm⟩
      have hDlub : IsLUB D PosetT.top := by
        refine ⟨fun _ _ ↦ PosetT.le_top _, fun u hu ↦ ?_⟩
        rcases PosetT.eq_seq_or_leftTop_or_top u with ⟨m, rfl⟩ | rfl | rfl
        · obtain ⟨n, hnS, hmn⟩ := hunb m
          have hnm : n ≤ m := PosetT.seq_le_seq_iff.mp (hu ⟨n, hnS, rfl⟩)
          omega
        · obtain ⟨n, hnS, hn0⟩ := hunb 0
          have hn_eq : n = 0 := PosetT.seq_le_leftTop_iff.mp (hu ⟨n, hnS, rfl⟩)
          omega
        · exact le_rfl
      have hDsub : D ⊆ Uᶜ := by
        rintro _ ⟨n, hnS, rfl⟩
        exact hnS
      exact htop (hFdsc hDsub hDne hDdir hDlub)
    have hseq_part : IsClosed ({x ∈ Uᶜ | ∃ n : ℕ, x = PosetT.seq n}) := by
      by_cases hSne : S.Nonempty
      · let nmax : ℕ := sSup S
        have hnmax_mem : PosetT.seq nmax ∈ Uᶜ := Nat.sSup_mem hSne hSbdd
        have heq : {x ∈ Uᶜ | ∃ n : ℕ, x = PosetT.seq n} = Iic (PosetT.seq nmax) := by
          ext x
          constructor
          · rintro ⟨hxF, n, rfl⟩
            exact PosetT.seq_le_seq_iff.mpr (le_csSup hSbdd hxF)
          · intro hle
            rcases PosetT.eq_seq_or_leftTop_or_top x with ⟨n, rfl⟩ | rfl | rfl
            · exact ⟨hFlower hle hnmax_mem, n, rfl⟩
            · exact absurd hle (PosetT.not_leftTop_le_seq nmax)
            · have h10 : (1 : ℝ) ≤ 0 := hle.2
              linarith
        rw [heq]
        exact isClosed_Iic
      · have hempty : {x ∈ Uᶜ | ∃ n : ℕ, x = PosetT.seq n} = ∅ := by
          ext x
          simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_exists]
          intro hxF n hxn
          rw [hxn] at hxF
          exact hSne ⟨n, hxF⟩
        rw [hempty]
        exact isClosed_empty
    by_cases hlt : PosetT.leftTop ∈ Uᶜ
    · have hsplit : Uᶜ = {x ∈ Uᶜ | ∃ n : ℕ, x = PosetT.seq n} ∪ Iic PosetT.leftTop := by
        ext x
        constructor
        · intro hxF
          rcases PosetT.eq_seq_or_leftTop_or_top x with ⟨n, rfl⟩ | rfl | rfl
          · exact Or.inl ⟨hxF, n, rfl⟩
          · exact Or.inr (mem_Iic.mpr le_rfl)
          · exact absurd hxF htop
        · rintro (⟨hxF, _⟩ | hle)
          · exact hxF
          · exact hFlower hle hlt
      rw [hsplit]
      exact hseq_part.union isClosed_Iic
    · have heq : Uᶜ = {x ∈ Uᶜ | ∃ n : ℕ, x = PosetT.seq n} := by
        ext x
        constructor
        · intro hxF
          rcases PosetT.eq_seq_or_leftTop_or_top x with ⟨n, rfl⟩ | rfl | rfl
          · exact ⟨hxF, n, rfl⟩
          · exact absurd hxF hlt
          · exact absurd hxF htop
        · exact fun h ↦ h.1
      rw [heq]
      exact hseq_part

/-- On `PosetT`, the Alexandroff upper-set topology is strictly finer than the Scott topology
(`Topology.upperSet PosetT < Topology.scott PosetT Set.univ`, i.e.,
$\sigma(T) \subsetneq \alpha(T)$). -/
theorem upperSet_lt_scott_posetT : Topology.upperSet PosetT < Topology.scott PosetT univ := by
  refine lt_of_le_of_ne (upperSet_le_scott_univ PosetT) fun heq ↦ ?_
  have hopen_upperSet : IsOpen[Topology.upperSet PosetT] ({PosetT.top} : Set PosetT) := by
    rw [isOpen_upperSet_iff]
    intro a b hab ha
    rw [mem_singleton_iff] at ha ⊢
    exact PosetT.top_le_iff.mp (ha ▸ hab)
  have hopen_scott : IsOpen[Topology.scott PosetT univ] ({PosetT.top} : Set PosetT) :=
    heq ▸ hopen_upperSet
  have hinacc : DirSupInacc ({PosetT.top} : Set PosetT) := (isOpen_scott_iff.mp hopen_scott).2
  have hne : (range PosetT.seq).Nonempty := ⟨PosetT.seq 0, 0, rfl⟩
  have hdir : DirectedOn (· ≤ ·) (range PosetT.seq) := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    exact ⟨PosetT.seq (max m n), ⟨max m n, rfl⟩,
      PosetT.seq_le_seq_iff.mpr (le_max_left m n), PosetT.seq_le_seq_iff.mpr (le_max_right m n)⟩
  obtain ⟨_, ⟨n, rfl⟩, htop⟩ := hinacc hne hdir PosetT.isLUB_range_seq (mem_singleton _)
  have h01 : (0 : ℝ) = 1 := congrArg (fun z : PosetT ↦ z.1.2) (mem_singleton_iff.mp htop)
  linarith

/-- Parity and order-topology classification for $\mathrm{A}T = \mathrm{WithUpperSet}\
\mathrm{PosetT}$: parity `(+ - - +)` and $\nu(T) = \sigma(T) \subsetneq \alpha(T)$. -/
theorem withUpperSet_posetT_table1 :
    IsIStable (WithUpperSet PosetT) ∧
      ¬ IsIContinuous (WithUpperSet PosetT) ∧
      ¬ IsSupSober (WithUpperSet PosetT) ∧
      IsDISpace (WithUpperSet PosetT) ∧
      Topology.upper PosetT = Topology.scott PosetT univ ∧
      Topology.upperSet PosetT < Topology.scott PosetT univ :=
  ⟨isIStable_withUpperSet PosetT, not_isIContinuous_withUpperSet_posetT,
    not_isSupSober_withUpperSet_posetT, isDISpace_withUpperSet PosetT,
    upper_eq_scott_posetT, upperSet_lt_scott_posetT⟩

end PosetTSpace

end Papers.arxiv_1710_03115
