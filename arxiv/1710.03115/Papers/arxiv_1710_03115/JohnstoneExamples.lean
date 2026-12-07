module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hadrian Andradi and Weng Kin Ho, "A Topological Scott Convergence Theorem", arXiv:1710.03115 (v4)
(LMCS Vol. 15, Issue 1, 2019, DOI: 10.23638/LMCS-15(1:29)2019),
https://arxiv.org/abs/1710.03115. Original paper copyright (c) 2017-2019 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_1710_03115.Examples
public import Papers.arxiv_1710_03115.MainTheorem

/-!
# Concrete Examples and Counterexamples: Part II
($\Sigma\mathbb{D}$, $\Sigma\mathbb{J}$, and $\Sigma\mathbb{J}^*$)

This module completes the parity classifications, order-compatible topology strict containments,
and non-$\mathcal{DI}$ counterexamples for $\Sigma\mathbb{D}$, $\Sigma\mathbb{J}$, and
$\Sigma\mathbb{J}^*$:

- The poset $\mathbb{D}$ (`PosetD`) and Scott space $\Sigma\mathbb{D}$ (parity `(+ - + -)`,
  $\nu(\mathbb{D}) \subsetneq \sigma(\mathbb{D}) \subsetneq \alpha(\mathbb{D})$, failing to be
  a $\mathcal{DI}$ space).
- Johnstone's space $\Sigma\mathbb{J}$ (`Topology.WithScott Johnstone`, parity `(- - + +)`,
  $\nu(\mathbb{J}) \subsetneq \sigma(\mathbb{J}) \subsetneq \alpha(\mathbb{J})$).
- The extended Johnstone poset $\mathbb{J}^*$ (`WithTop Johnstone`) and Scott space
  $\Sigma\mathbb{J}^*$ (parity `(+ - - -)`,
  $\nu(\mathbb{J}^*) \subsetneq \sigma(\mathbb{J}^*) \subsetneq \alpha(\mathbb{J}^*)$, failing
  to be a $\mathcal{DI}$ space).

## Main declarations

- `Papers.arxiv_1710_03115.PosetD`,
  `Papers.arxiv_1710_03115.isIrreducible_tailGrid_withScott_posetD`,
  `Papers.arxiv_1710_03115.not_isDISpace_withScott_posetD`,
  `Papers.arxiv_1710_03115.not_irrWayBelow_withScott_posetD`,
  `Papers.arxiv_1710_03115.isIStable_withScott_posetD`,
  `Papers.arxiv_1710_03115.not_isIContinuous_withScott_posetD`,
  `Papers.arxiv_1710_03115.isSupSober_withScott_posetD`,
  `Papers.arxiv_1710_03115.upperSet_lt_scott_posetD`,
  `Papers.arxiv_1710_03115.scott_lt_upper_posetD`,
  `Papers.arxiv_1710_03115.withScott_posetD_table1`: $\Sigma\mathbb{D}$
  (`Topology.WithScott PosetD`) has parity `(+ - + -)` and
  $\nu(\mathbb{D}) \subsetneq \sigma(\mathbb{D}) \subsetneq \alpha(\mathbb{D})$.
- `Papers.arxiv_1710_03115.upperSet_lt_scott_johnstone`,
  `Papers.arxiv_1710_03115.scott_lt_upper_johnstone`,
  `Papers.arxiv_1710_03115.withScott_johnstone_table1`: strict topology containments
  $\nu(\mathbb{J}) \subsetneq \sigma(\mathbb{J}) \subsetneq \alpha(\mathbb{J})$ and parity
  `(- - + +)` for $\Sigma\mathbb{J}$.
- `Papers.arxiv_1710_03115.isLUB_range_some_withTop_johnstone`,
  `Papers.arxiv_1710_03115.isClosed_range_some_withScott_withTop_johnstone`,
  `Papers.arxiv_1710_03115.isIrreducible_range_some_withScott_withTop_johnstone`,
  `Papers.arxiv_1710_03115.not_isSupSober_withScott_withTop_johnstone`,
  `Papers.arxiv_1710_03115.not_isDISpace_withScott_withTop_johnstone`,
  `Papers.arxiv_1710_03115.not_irrWayBelow_withScott_withTop_johnstone`,
  `Papers.arxiv_1710_03115.isIStable_withScott_withTop_johnstone`,
  `Papers.arxiv_1710_03115.not_isIContinuous_withScott_withTop_johnstone`,
  `Papers.arxiv_1710_03115.upperSet_lt_scott_withTop_johnstone`,
  `Papers.arxiv_1710_03115.scott_lt_upper_withTop_johnstone`,
  `Papers.arxiv_1710_03115.withScott_withTop_johnstone_table1`: $\Sigma\mathbb{J}^*$
  (`Topology.WithScott (WithTop Johnstone)`) has parity `(+ - - -)` and
  $\nu(\mathbb{J}^*) \subsetneq \sigma(\mathbb{J}^*) \subsetneq \alpha(\mathbb{J}^*)$.

## Source correspondence

- `arXiv:1710.03115v4` (`submission.tex`):
  - Section 4 (Examples 4.9, lines 525–528):
    - Item (5): `not_isDISpace_withScott_withTop_johnstone`.
    - Item (6): `not_isDISpace_withScott_posetD`.
  - Appendix A (Appendix A and Table 1, lines 674–723):
    - Table 1, Row 7 ($\Sigma\mathbb{D}$): `PosetD`, `withScott_posetD_table1`.
    - Table 1, Row 8 ($\Sigma\mathbb{J}$): `upperSet_lt_scott_johnstone`,
      `scott_lt_upper_johnstone`, `withScott_johnstone_table1`.
    - Table 1, Row 9 ($\Sigma\mathbb{J}^*$): `withScott_withTop_johnstone_table1`.
-/

public section

open Set TopologicalSpace Topology
open scoped Topology

namespace Papers.arxiv_1710_03115

/-! ### 1. The Poset $\mathbb{D}$ and Scott Space $\Sigma\mathbb{D}$ -/

section PosetDSpace

/-- The poset $\mathbb{D} = (\mathbb{N} \times (\mathbb{N} \cup \{\infty\})) \cup \{\top\}$
ordered by `x ≤ top` for all `x` and `(m, a) ≤ (p, b)` if and only if
`(m = p ∧ a ≤ b) ∨ (m ≤ p ∧ b = ⊤)`. -/
inductive PosetD : Type
  /-- Element `(fst, snd)` in $\mathbb{N} \times (\mathbb{N} \cup \{\infty\})$. -/
  | pair (fst : ℕ) (snd : WithTop ℕ) : PosetD
  /-- Top element $\top$ above all elements of $\mathbb{N} \times (\mathbb{N} \cup \{\infty\})$. -/
  | top : PosetD
  deriving DecidableEq

namespace PosetD

/-- Defining partial-order relation on `PosetD`. -/
@[expose]
def leRel : PosetD → PosetD → Prop
  | _, top => True
  | top, pair _ _ => False
  | pair m a, pair p b => (m = p ∧ a ≤ b) ∨ (m ≤ p ∧ b = ⊤)

/-- Unfolding equation for `PosetD.leRel`. -/
theorem leRel_def (x y : PosetD) :
    leRel x y =
      match x, y with
      | _, top => True
      | top, pair _ _ => False
      | pair m a, pair p b => (m = p ∧ a ≤ b) ∨ (m ≤ p ∧ b = ⊤) :=
  rfl

end PosetD

/-- Partial-order instance on `PosetD`. -/
scoped instance instPartialOrderPosetD : PartialOrder PosetD where
  le := PosetD.leRel
  le_refl x := by
    cases x with
    | pair _ _ => exact Or.inl ⟨rfl, le_rfl⟩
    | top => trivial
  le_trans x y z hxy hyz := by
    cases z with
    | top => trivial
    | pair r c =>
      cases y with
      | top => exact False.elim hyz
      | pair p b =>
        cases x with
        | top => exact False.elim hxy
        | pair m a =>
          rcases hxy with ⟨hmp, hab⟩ | ⟨hmp, hbtop⟩
          · rcases hyz with ⟨hpr, hbc⟩ | ⟨hpr, hctop⟩
            · exact Or.inl ⟨hmp.trans hpr, hab.trans hbc⟩
            · exact Or.inr ⟨hmp ▸ hpr, hctop⟩
          · rcases hyz with ⟨hpr, hbc⟩ | ⟨hpr, hctop⟩
            · rw [hbtop, _root_.top_le_iff] at hbc
              exact Or.inr ⟨hpr ▸ hmp, hbc⟩
            · exact Or.inr ⟨hmp.trans hpr, hctop⟩
  le_antisymm x y hxy hyx := by
    cases x with
    | top =>
      cases y with
      | top => rfl
      | pair _ _ => exact False.elim hxy
    | pair m a =>
      cases y with
      | top => exact False.elim hyx
      | pair p b =>
        rcases hxy with ⟨hmp, hab⟩ | ⟨hmp, hbtop⟩
        · rcases hyx with ⟨_, hba⟩ | ⟨_, hatop⟩
          · cases hmp
            rw [le_antisymm hab hba]
          · cases hmp
            rw [hatop, _root_.top_le_iff] at hab
            rw [hatop, hab]
        · rcases hyx with ⟨hpm, hba⟩ | ⟨hpm, hatop⟩
          · cases hpm
            rw [hbtop, _root_.top_le_iff] at hba
            rw [hbtop, hba]
          · rw [Nat.le_antisymm hmp hpm, hatop, hbtop]

/-- `PosetD` is nontrivial (`pair 0 (0 : ℕ) ≠ top`). -/
scoped instance instNontrivialPosetD : Nontrivial PosetD :=
  ⟨⟨PosetD.pair 0 (0 : ℕ), PosetD.top, fun h ↦ PosetD.noConfusion h⟩⟩

namespace PosetD

/-- Unfolding equation for `≤` on `PosetD`. -/
theorem le_def (x y : PosetD) : (x ≤ y) = leRel x y :=
  rfl

@[simp]
theorem le_top (x : PosetD) : x ≤ top := by
  cases x <;> trivial

@[simp, grind =]
theorem top_le_iff {x : PosetD} : top ≤ x ↔ x = top := by
  cases x with
  | top => simp
  | pair _ _ =>
    constructor
    · intro h
      exact False.elim h
    · intro h
      exact PosetD.noConfusion h

@[simp, grind =]
theorem pair_le_pair_iff {m p : ℕ} {a b : WithTop ℕ} :
    pair m a ≤ pair p b ↔ (m = p ∧ a ≤ b) ∨ (m ≤ p ∧ b = ⊤) :=
  Iff.rfl

/-- Elements below a finite-height pair `pair p (k : ℕ)` in `PosetD` lie in the same column `p` at
height `≤ k`. -/
theorem le_pair_coe_iff {x : PosetD} {p k : ℕ} :
    x ≤ pair p (k : ℕ) ↔ ∃ n : ℕ, x = pair p (n : ℕ) ∧ n ≤ k := by
  cases x with
  | top =>
    constructor
    · intro h
      exact False.elim h
    · rintro ⟨_, h, _⟩
      exact PosetD.noConfusion h
  | pair m a =>
    rw [pair_le_pair_iff]
    constructor
    · rintro (⟨rfl, hak⟩ | ⟨_, htop⟩)
      · cases a with
        | top =>
          rw [_root_.top_le_iff] at hak
          exact absurd hak WithTop.coe_ne_top
        | coe n =>
          exact ⟨n, rfl, WithTop.coe_le_coe.mp hak⟩
      · exact absurd htop WithTop.coe_ne_top
    · rintro ⟨n, h, hnk⟩
      cases h
      exact Or.inl ⟨rfl, WithTop.coe_le_coe.mpr hnk⟩

/-- Every column `{(m, n) | n : ℕ}` in `PosetD` has least upper bound `pair m ⊤`. -/
theorem isLUB_column (m : ℕ) :
    IsLUB {z : PosetD | ∃ n : ℕ, z = pair m (n : ℕ)} (pair m ⊤) := by
  refine ⟨?_, fun u hu ↦ ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact Or.inl ⟨rfl, _root_.le_top⟩
  · cases u with
    | top => exact le_top _
    | pair p b =>
      cases b with
      | top =>
        have h0 : pair m (0 : ℕ) ≤ pair p ⊤ := hu ⟨0, rfl⟩
        rcases pair_le_pair_iff.mp h0 with ⟨hmp, _⟩ | ⟨hmp, _⟩
        · exact Or.inr ⟨hmp.le, rfl⟩
        · exact Or.inr ⟨hmp, rfl⟩
      | coe k =>
        have hle : pair m ((k + 1 : ℕ) : WithTop ℕ) ≤ pair p (k : ℕ) := hu ⟨k + 1, rfl⟩
        obtain ⟨n, hEq, hnk⟩ := le_pair_coe_iff.mp hle
        injection hEq with _ h2
        have hnk' : k + 1 = n := WithTop.coe_eq_coe.mp h2
        omega

/-- The top-row chain `{(m, ⊤) | m : ℕ}` in `PosetD` has least upper bound `PosetD.top`. -/
theorem isLUB_topRow : IsLUB {z : PosetD | ∃ m : ℕ, z = pair m ⊤} top := by
  refine ⟨fun _ _ ↦ le_top _, fun u hu ↦ ?_⟩
  cases u with
  | top => exact le_top _
  | pair p b =>
    have hle : pair (p + 1) ⊤ ≤ pair p b := hu ⟨p + 1, rfl⟩
    rcases pair_le_pair_iff.mp hle with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega

/-- Every tail grid `{(m, n) | M ≤ m, n : ℕ}` in `PosetD` has least upper bound `PosetD.top`. -/
theorem isLUB_tailGrid (M : ℕ) :
    IsLUB {z : PosetD | ∃ m n : ℕ, M ≤ m ∧ z = pair m (n : ℕ)} top := by
  refine ⟨fun _ _ ↦ le_top _, fun u hu ↦ ?_⟩
  cases u with
  | top => exact le_top _
  | pair p b =>
    let m : ℕ := max M p + 1
    have hle : pair m (0 : ℕ) ≤ pair p b := hu ⟨m, 0, by omega, rfl⟩
    rcases pair_le_pair_iff.mp hle with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega

end PosetD

/-- Every tail grid `{(m, n) | M ≤ m, n : ℕ}` is irreducible in `Topology.WithScott PosetD`. -/
theorem isIrreducible_tailGrid_withScott_posetD (M : ℕ) :
    IsIrreducible
      {z : WithScott PosetD |
        ∃ m n : ℕ, M ≤ m ∧ z = WithScott.toScott (PosetD.pair m (n : ℕ))} := by
  refine ⟨⟨WithScott.toScott (PosetD.pair M (0 : ℕ)), M, 0, le_rfl, rfl⟩, ?_⟩
  rintro U V hU hV ⟨_, ⟨m₁, n₁, hm₁, rfl⟩, h₁U⟩ ⟨_, ⟨m₂, n₂, hm₂, rfl⟩, h₂V⟩
  have hUup : IsUpperSet U := Topology.IsScott.isUpperSet_of_isOpen (D := univ) hU
  have hVup : IsUpperSet V := Topology.IsScott.isUpperSet_of_isOpen (D := univ) hV
  let p : ℕ := max m₁ m₂
  have hMp : M ≤ p := hm₁.trans (le_max_left m₁ m₂)
  have hpU : WithScott.toScott (PosetD.pair p ⊤) ∈ U :=
    hUup (Or.inr ⟨le_max_left m₁ m₂, rfl⟩ :
      WithScott.toScott (PosetD.pair m₁ (n₁ : ℕ)) ≤ WithScott.toScott (PosetD.pair p ⊤)) h₁U
  have hpV : WithScott.toScott (PosetD.pair p ⊤) ∈ V :=
    hVup (Or.inr ⟨le_max_right m₁ m₂, rfl⟩ :
      WithScott.toScott (PosetD.pair m₂ (n₂ : ℕ)) ≤ WithScott.toScott (PosetD.pair p ⊤)) h₂V
  have hUVinacc : DirSupInacc (U ∩ V) := by
    have := (Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ)).mp (hU.inter hV)
    exact dirSupInaccOn_univ.mp this.2
  let C : Set (WithScott PosetD) :=
    {z : WithScott PosetD | ∃ n : ℕ, z = WithScott.toScott (PosetD.pair p (n : ℕ))}
  have hCne : C.Nonempty := ⟨WithScott.toScott (PosetD.pair p (0 : ℕ)), 0, rfl⟩
  have hCdir : DirectedOn (· ≤ ·) C := by
    rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩
    exact ⟨WithScott.toScott (PosetD.pair p (max k₁ k₂ : ℕ)), ⟨max k₁ k₂, rfl⟩,
      Or.inl ⟨rfl, WithTop.coe_le_coe.mpr (le_max_left k₁ k₂)⟩,
      Or.inl ⟨rfl, WithTop.coe_le_coe.mpr (le_max_right k₁ k₂)⟩⟩
  have hClub : IsLUB C (WithScott.toScott (PosetD.pair p ⊤)) := PosetD.isLUB_column p
  obtain ⟨z, ⟨n, rfl⟩, hzUV⟩ := hUVinacc hCne hCdir hClub ⟨hpU, hpV⟩
  exact ⟨WithScott.toScott (PosetD.pair p (n : ℕ)), ⟨p, n, hMp, rfl⟩, hzUV⟩

/-- `Topology.WithScott PosetD` ($\Sigma\mathbb{D}$) is not a $\mathcal{DI}$ space: the lower set
$\mathbb{N} \times \mathbb{N}$ is Scott-irreducible with supremum $\top$, yet contains no nonempty
directed subset with supremum $\top$. -/
theorem not_isDISpace_withScott_posetD : ¬ IsDISpace (WithScott PosetD) := by
  intro hDI
  let E : Set (WithScott PosetD) :=
    {z : WithScott PosetD | ∃ m n : ℕ, 0 ≤ m ∧ z = WithScott.toScott (PosetD.pair m (n : ℕ))}
  have hEirr : IsIrreducible E := isIrreducible_tailGrid_withScott_posetD 0
  have hElub : SpecLUB E (WithScott.toScott PosetD.top) :=
    specLUB_withScott_iff.mpr (PosetD.isLUB_tailGrid 0)
  obtain ⟨D, hDne, hDdir, hDsub, hDlub⟩ :=
    (isDISpace_iff.mp hDI) hEirr hElub
  have hDsubE : D ⊆ E := by
    intro z hzD
    obtain ⟨_, ⟨m, n, _, rfl⟩, hle⟩ := hDsub hzD
    obtain ⟨k, hzk, _⟩ := PosetD.le_pair_coe_iff.mp (specializes_withScott_iff.mp hle)
    refine ⟨m, k, Nat.zero_le m, ?_⟩
    rw [← WithScott.toScott_ofScott z, hzk]
    rfl
  obtain ⟨d₀, hd₀D⟩ := hDne
  obtain ⟨m₀, n₀, _, hd₀eq⟩ := hDsubE hd₀D
  have hub : WithScott.toScott (PosetD.pair m₀ ⊤) ∈ upperBounds D := by
    intro d hdD
    obtain ⟨u, huD, hud₀, hud⟩ := hDdir d₀ hd₀D d hdD
    obtain ⟨p, k, _, hueq⟩ := hDsubE huD
    have hd₀u : PosetD.pair m₀ (n₀ : ℕ) ≤ PosetD.pair p (k : ℕ) := by
      have h := specializes_withScott_iff.mp hud₀
      rw [hd₀eq, hueq] at h
      exact h
    obtain ⟨_, hEq₁, _⟩ := PosetD.le_pair_coe_iff.mp hd₀u
    injection hEq₁ with hm₀p _
    have hdu : WithScott.ofScott d ≤ PosetD.pair p (k : ℕ) := by
      have h := specializes_withScott_iff.mp hud
      rw [hueq] at h
      exact h
    obtain ⟨j, hdj, _⟩ := PosetD.le_pair_coe_iff.mp hdu
    change WithScott.ofScott d ≤ PosetD.pair m₀ ⊤
    rw [hdj, hm₀p]
    exact Or.inl ⟨rfl, _root_.le_top⟩
  have htop_le : WithScott.toScott PosetD.top ≤ WithScott.toScott (PosetD.pair m₀ ⊤) :=
    (specLUB_withScott_iff.mp hDlub).2 hub
  exact PosetD.noConfusion (PosetD.top_le_iff.mp htop_le)

/-- In `Topology.WithScott PosetD`, the relation `irrWayBelow` is empty (`∀ x y, ¬ x ≪_I y`). -/
theorem not_irrWayBelow_withScott_posetD (x y : WithScott PosetD) : ¬ irrWayBelow x y := by
  intro hwb
  cases hx : WithScott.ofScott x with
  | top =>
    have hEirr := isIrreducible_tailGrid_withScott_posetD 0
    have hElub : SpecLUB
        {z : WithScott PosetD | ∃ m n : ℕ, 0 ≤ m ∧ z = WithScott.toScott (PosetD.pair m (n : ℕ))}
        (WithScott.toScott PosetD.top) :=
      specLUB_withScott_iff.mpr (PosetD.isLUB_tailGrid 0)
    obtain ⟨_, ⟨m, n, _, rfl⟩, hex⟩ :=
      (irrWayBelow_iff.mp hwb) hEirr hElub (specializes_withScott_iff.mpr (PosetD.le_top _))
    have hle : PosetD.top ≤ PosetD.pair m (n : ℕ) := by
      have h := specializes_withScott_iff.mp hex
      change WithScott.ofScott x ≤ PosetD.pair m (n : ℕ) at h
      rwa [hx] at h
    exact PosetD.noConfusion (PosetD.top_le_iff.mp hle)
  | pair m a =>
    have hEirr := isIrreducible_tailGrid_withScott_posetD (m + 1)
    have hElub : SpecLUB
        {z : WithScott PosetD |
          ∃ p n : ℕ, m + 1 ≤ p ∧ z = WithScott.toScott (PosetD.pair p (n : ℕ))}
        (WithScott.toScott PosetD.top) :=
      specLUB_withScott_iff.mpr (PosetD.isLUB_tailGrid (m + 1))
    obtain ⟨_, ⟨p, n, hmp, rfl⟩, hex⟩ :=
      (irrWayBelow_iff.mp hwb) hEirr hElub (specializes_withScott_iff.mpr (PosetD.le_top _))
    have hle : PosetD.pair m a ≤ PosetD.pair p (n : ℕ) := by
      have h := specializes_withScott_iff.mp hex
      change WithScott.ofScott x ≤ PosetD.pair p (n : ℕ) at h
      rwa [hx] at h
    obtain ⟨_, hEq, _⟩ := PosetD.le_pair_coe_iff.mp hle
    injection hEq with hmp' _
    omega

/-- `Topology.WithScott PosetD` ($\Sigma\mathbb{D}$) is $\mathcal{I}$-stable. -/
theorem isIStable_withScott_posetD : IsIStable (WithScott PosetD) :=
  isIStable_of_not_irrWayBelow not_irrWayBelow_withScott_posetD

/-- `Topology.WithScott PosetD` ($\Sigma\mathbb{D}$) is not $\mathcal{I}$-continuous. -/
theorem not_isIContinuous_withScott_posetD : ¬ IsIContinuous (WithScott PosetD) :=
  not_isIContinuous_of_not_irrWayBelow (WithScott.toScott PosetD.top)
    not_irrWayBelow_withScott_posetD

private lemma bddAbove_column_of_not_pair_top_mem {F : Set (WithScott PosetD)}
    (hFdsc : DirSupClosed F) {m : ℕ}
    (hnot : WithScott.toScott (PosetD.pair m ⊤) ∉ F) :
    BddAbove {n : ℕ | WithScott.toScott (PosetD.pair m (n : ℕ)) ∈ F} := by
  by_contra hunb
  rw [not_bddAbove_iff] at hunb
  let D : Set (WithScott PosetD) :=
    {z : WithScott PosetD | ∃ n : ℕ, z = WithScott.toScott (PosetD.pair m (n : ℕ)) ∧ z ∈ F}
  obtain ⟨n₀, hn₀F, _⟩ := hunb 0
  have hDne : D.Nonempty := ⟨WithScott.toScott (PosetD.pair m (n₀ : ℕ)), n₀, rfl, hn₀F⟩
  have hDdir : DirectedOn (· ≤ ·) D := by
    rintro _ ⟨k₁, rfl, hk₁⟩ _ ⟨k₂, rfl, hk₂⟩
    rcases le_total k₁ k₂ with h₁₂ | h₂₁
    · exact ⟨WithScott.toScott (PosetD.pair m (k₂ : ℕ)), ⟨k₂, rfl, hk₂⟩,
        Or.inl ⟨rfl, WithTop.coe_le_coe.mpr h₁₂⟩, le_rfl⟩
    · exact ⟨WithScott.toScott (PosetD.pair m (k₁ : ℕ)), ⟨k₁, rfl, hk₁⟩,
        le_rfl, Or.inl ⟨rfl, WithTop.coe_le_coe.mpr h₂₁⟩⟩
  have hDlub : IsLUB D (WithScott.toScott (PosetD.pair m ⊤)) := by
    refine ⟨?_, fun u hu ↦ ?_⟩
    · rintro _ ⟨n, rfl, _⟩
      exact Or.inl ⟨rfl, _root_.le_top⟩
    · cases hu' : WithScott.ofScott u with
      | top =>
        change PosetD.pair m ⊤ ≤ WithScott.ofScott u
        rw [hu']
        exact PosetD.le_top _
      | pair p b =>
        cases b with
        | top =>
          have h0 : PosetD.pair m (n₀ : ℕ) ≤ PosetD.pair p ⊤ := by
            have := hu ⟨n₀, rfl, hn₀F⟩
            change PosetD.pair m (n₀ : ℕ) ≤ WithScott.ofScott u at this
            rwa [hu'] at this
          change PosetD.pair m ⊤ ≤ WithScott.ofScott u
          rw [hu']
          rcases PosetD.pair_le_pair_iff.mp h0 with ⟨hmp, _⟩ | ⟨hmp, _⟩
          · exact Or.inr ⟨hmp.le, rfl⟩
          · exact Or.inr ⟨hmp, rfl⟩
        | coe k =>
          obtain ⟨n, hnF, hkn⟩ := hunb k
          have hle : PosetD.pair m (n : ℕ) ≤ PosetD.pair p (k : ℕ) := by
            have := hu ⟨n, rfl, hnF⟩
            change PosetD.pair m (n : ℕ) ≤ WithScott.ofScott u at this
            rwa [hu'] at this
          obtain ⟨j, hEq, hjk⟩ := PosetD.le_pair_coe_iff.mp hle
          injection hEq with _ h2
          have hnj : n = j := WithTop.coe_eq_coe.mp h2
          omega
  have hDsub : D ⊆ F := by
    rintro _ ⟨_, _, hzF⟩
    exact hzF
  exact hnot (hFdsc hDsub hDne hDdir hDlub)

private lemma bddAbove_topRow_of_not_top_mem {F : Set (WithScott PosetD)}
    (hFdsc : DirSupClosed F) (hnot : WithScott.toScott PosetD.top ∉ F) :
    BddAbove {m : ℕ | WithScott.toScott (PosetD.pair m ⊤) ∈ F} := by
  by_contra hunb
  rw [not_bddAbove_iff] at hunb
  let D : Set (WithScott PosetD) :=
    {z : WithScott PosetD | ∃ m : ℕ, z = WithScott.toScott (PosetD.pair m ⊤) ∧ z ∈ F}
  obtain ⟨m₀, hm₀F, _⟩ := hunb 0
  have hDne : D.Nonempty := ⟨WithScott.toScott (PosetD.pair m₀ ⊤), m₀, rfl, hm₀F⟩
  have hDdir : DirectedOn (· ≤ ·) D := by
    rintro _ ⟨m₁, rfl, hm₁⟩ _ ⟨m₂, rfl, hm₂⟩
    rcases le_total m₁ m₂ with h₁₂ | h₂₁
    · exact ⟨WithScott.toScott (PosetD.pair m₂ ⊤), ⟨m₂, rfl, hm₂⟩,
        Or.inr ⟨h₁₂, rfl⟩, le_rfl⟩
    · exact ⟨WithScott.toScott (PosetD.pair m₁ ⊤), ⟨m₁, rfl, hm₁⟩,
        le_rfl, Or.inr ⟨h₂₁, rfl⟩⟩
  have hDlub : IsLUB D (WithScott.toScott PosetD.top) := by
    refine ⟨fun _ _ ↦ PosetD.le_top _, fun u hu ↦ ?_⟩
    cases hu' : WithScott.ofScott u with
    | top => rw [← WithScott.toScott_ofScott u, hu']
    | pair p b =>
      obtain ⟨m, hmF, hpm⟩ := hunb p
      have hle : PosetD.pair m ⊤ ≤ PosetD.pair p b := by
        have := hu ⟨m, rfl, hmF⟩
        change PosetD.pair m ⊤ ≤ WithScott.ofScott u at this
        rwa [hu'] at this
      rcases PosetD.pair_le_pair_iff.mp hle with ⟨hmp, _⟩ | ⟨hmp, _⟩ <;> omega
  have hDsub : D ⊆ F := by
    rintro _ ⟨_, _, hzF⟩
    exact hzF
  exact hnot (hFdsc hDsub hDne hDdir hDlub)

private lemma isClosed_tailExclude_posetD {F : Set (WithScott PosetD)}
    (hFlower : IsLowerSet F) (hFdsc : DirSupClosed F)
    {M p₀ : ℕ} (hM : ∀ m ≥ M, WithScott.toScott (PosetD.pair m ⊤) ∉ F) :
    IsClosed
      ((if M = 0 then (∅ : Set (WithScott PosetD))
        else Iic (WithScott.toScott (PosetD.pair (M - 1) ⊤))) ∪
        {x ∈ F | ∃ p n : ℕ, M ≤ p ∧ p ≠ p₀ ∧ x = WithScott.toScott (PosetD.pair p (n : ℕ))}) := by
  let Base : Set (WithScott PosetD) :=
    if M = 0 then ∅ else Iic (WithScott.toScott (PosetD.pair (M - 1) ⊤))
  let Tail : Set (WithScott PosetD) :=
    {x ∈ F | ∃ p n : ℕ, M ≤ p ∧ p ≠ p₀ ∧ x = WithScott.toScott (PosetD.pair p (n : ℕ))}
  have hBaseCl : IsClosed Base := by
    by_cases hM0 : M = 0
    · simp only [Base, hM0, ↓reduceIte]
      exact isClosed_empty
    · simp only [Base, hM0, ↓reduceIte]
      exact isClosed_Iic
  have hBaseLower : IsLowerSet Base := Topology.IsScott.isLowerSet_of_isClosed hBaseCl
  have hBaseDsc : DirSupClosed Base := Topology.IsScott.dirSupClosed_of_isClosed hBaseCl
  rw [Topology.IsScott.isClosed_iff_isLowerSet_and_dirSupClosed]
  refine ⟨?_, ?_⟩
  · intro y z hzy hy
    rcases hy with hyB | ⟨hyF, p, n, hMp, hpp₀, rfl⟩
    · exact Or.inl (hBaseLower hzy hyB)
    · obtain ⟨k, hzk, _⟩ := PosetD.le_pair_coe_iff.mp hzy
      have hz_eq : z = WithScott.toScott (PosetD.pair p (k : ℕ)) := by
        rw [← WithScott.toScott_ofScott z, hzk]
        rfl
      exact Or.inr ⟨hFlower hzy hyF, p, k, hMp, hpp₀, hz_eq⟩
  · intro D hDsub hDne hDdir u hDlub
    by_cases hhit : ∃ d₀ ∈ D, d₀ ∈ Tail
    · obtain ⟨d₀, hd₀D, _, p, n₀, hMp, hpp₀, hd₀eq⟩ := hhit
      have hDcol : ∀ d ∈ D, ∃ j : ℕ, d = WithScott.toScott (PosetD.pair p (j : ℕ)) ∧ d ∈ F := by
        intro d hdD
        obtain ⟨v, hvD, hd₀v, hdv⟩ := hDdir d₀ hd₀D d hdD
        have hvTail : v ∈ Tail := by
          rcases hDsub hvD with hvB | hvT
          · by_cases hM0 : M = 0
            · simp only [hM0, ↓reduceIte] at hvB
              exact False.elim hvB
            · simp only [hM0, ↓reduceIte, mem_Iic] at hvB
              have hle : PosetD.pair p (n₀ : ℕ) ≤ PosetD.pair (M - 1) ⊤ := by
                have h := hd₀v.trans hvB
                change WithScott.ofScott d₀ ≤ PosetD.pair (M - 1) ⊤ at h
                rwa [hd₀eq] at h
              rcases PosetD.pair_le_pair_iff.mp hle with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
          · exact hvT
        obtain ⟨hvF, q, k, _, _, hveq⟩ := hvTail
        have hd₀v' : PosetD.pair p (n₀ : ℕ) ≤ PosetD.pair q (k : ℕ) := by
          change WithScott.ofScott d₀ ≤ WithScott.ofScott v at hd₀v
          rwa [hd₀eq, hveq] at hd₀v
        obtain ⟨_, hEq₁, _⟩ := PosetD.le_pair_coe_iff.mp hd₀v'
        injection hEq₁ with hpq _
        have hdv' : WithScott.ofScott d ≤ PosetD.pair p (k : ℕ) := by
          change WithScott.ofScott d ≤ WithScott.ofScott v at hdv
          rwa [hveq, ← hpq] at hdv
        obtain ⟨j, hdj, _⟩ := PosetD.le_pair_coe_iff.mp hdv'
        refine ⟨j, ?_, hFlower hdv hvF⟩
        rw [← WithScott.toScott_ofScott d, hdj]
      let S : Set ℕ := {j : ℕ | WithScott.toScott (PosetD.pair p (j : ℕ)) ∈ D}
      have hSne : S.Nonempty := ⟨n₀, by
        change WithScott.toScott (PosetD.pair p (n₀ : ℕ)) ∈ D
        rwa [← hd₀eq]⟩
      have hSbddF : BddAbove {j : ℕ | WithScott.toScott (PosetD.pair p (j : ℕ)) ∈ F} :=
        bddAbove_column_of_not_pair_top_mem hFdsc (hM p hMp)
      have hSbdd : BddAbove S := by
        obtain ⟨N, hN⟩ := hSbddF
        refine ⟨N, fun j hjS ↦ hN ?_⟩
        obtain ⟨_, _, hjF⟩ := hDcol _ hjS
        exact hjF
      let jmax : ℕ := sSup S
      have hjmaxD : WithScott.toScott (PosetD.pair p (jmax : ℕ)) ∈ D := Nat.sSup_mem hSne hSbdd
      have hmaxLub : IsLUB D (WithScott.toScott (PosetD.pair p (jmax : ℕ))) := by
        refine ⟨fun d hdD ↦ ?_, fun w hw ↦ hw hjmaxD⟩
        obtain ⟨j, rfl, _⟩ := hDcol d hdD
        exact Or.inl ⟨rfl, WithTop.coe_le_coe.mpr (le_csSup hSbdd hdD)⟩
      have hu_eq : u = WithScott.toScott (PosetD.pair p (jmax : ℕ)) := hDlub.unique hmaxLub
      obtain ⟨_, _, hjmaxF⟩ := hDcol _ hjmaxD
      exact Or.inr ⟨hu_eq ▸ hjmaxF, p, jmax, hMp, hpp₀, hu_eq⟩
    · push Not at hhit
      have hDBase : D ⊆ Base := fun d hdD ↦ (hDsub hdD).resolve_right (hhit d hdD)
      exact Or.inl (hBaseDsc hDBase hDne hDdir hDlub)

/-- `Topology.WithScott PosetD` ($\Sigma\mathbb{D}$) is sup-sober. -/
theorem isSupSober_withScott_posetD : IsSupSober (WithScott PosetD) := by
  rw [isSupSober_iff_isGenericPoint_of_specLUB]
  intro F s hFirr hFcl hs
  have hlub : IsLUB F s := specLUB_withScott_iff.mp hs
  have hFlower : IsLowerSet F := Topology.IsScott.isLowerSet_of_isClosed hFcl
  have hFdsc : DirSupClosed F := Topology.IsScott.dirSupClosed_of_isClosed hFcl
  have hsF : s ∈ F := by
    by_contra hsnot
    cases hs' : WithScott.ofScott s with
    | pair m a =>
      have hs_eq : s = WithScott.toScott (PosetD.pair m a) := by
        rw [← WithScott.toScott_ofScott s, hs']
      cases a with
      | coe n =>
        rcases n with _ | k
        · obtain ⟨x, hxF⟩ := hFirr.nonempty
          have hle : WithScott.ofScott x ≤ PosetD.pair m (0 : ℕ) := by
            have h := hlub.1 hxF
            change WithScott.ofScott x ≤ WithScott.ofScott s at h
            rwa [hs'] at h
          obtain ⟨j, hxj, hj0⟩ := PosetD.le_pair_coe_iff.mp hle
          have hj_eq : j = 0 := Nat.eq_zero_of_le_zero hj0
          have hxs : x = s := by
            rw [← WithScott.toScott_ofScott x, hxj, hj_eq, hs_eq]
            rfl
          exact hsnot (hxs ▸ hxF)
        · have hub : WithScott.toScott (PosetD.pair m (k : ℕ)) ∈ upperBounds F := by
            intro x hxF
            have hle : WithScott.ofScott x ≤ PosetD.pair m ((k + 1 : ℕ) : WithTop ℕ) := by
              have h := hlub.1 hxF
              change WithScott.ofScott x ≤ WithScott.ofScott s at h
              rwa [hs'] at h
            obtain ⟨j, hxj, hjk⟩ := PosetD.le_pair_coe_iff.mp hle
            have hjne : j ≠ k + 1 := by
              intro heq
              have hxs : x = s := by
                rw [← WithScott.toScott_ofScott x, hxj, heq, hs_eq]
                rfl
              exact hsnot (hxs ▸ hxF)
            change WithScott.ofScott x ≤ PosetD.pair m (k : ℕ)
            rw [hxj]
            have hjk' : j ≤ k := by omega
            exact Or.inl ⟨rfl, WithTop.coe_le_coe.mpr hjk'⟩
          have hle : PosetD.pair m ((k + 1 : ℕ) : WithTop ℕ) ≤ PosetD.pair m (k : ℕ) := by
            have h := hlub.2 hub
            change WithScott.ofScott s ≤ PosetD.pair m (k : ℕ) at h
            rwa [hs'] at h
          obtain ⟨j, hEq, hjk⟩ := PosetD.le_pair_coe_iff.mp hle
          injection hEq with _ h2
          have hkj : k + 1 = j := WithTop.coe_eq_coe.mp h2
          omega
      | top =>
        obtain ⟨N, hN⟩ := bddAbove_column_of_not_pair_top_mem hFdsc (hs_eq ▸ hsnot)
        rcases m with _ | m'
        · have hub : WithScott.toScott (PosetD.pair 0 (N : ℕ)) ∈ upperBounds F := by
            intro x hxF
            have hle : WithScott.ofScott x ≤ PosetD.pair 0 ⊤ := by
              have h := hlub.1 hxF
              change WithScott.ofScott x ≤ WithScott.ofScott s at h
              rwa [hs'] at h
            cases hx' : WithScott.ofScott x with
            | top =>
              rw [hx'] at hle
              exact False.elim (PosetD.noConfusion (PosetD.top_le_iff.mp hle))
            | pair p c =>
              rw [hx'] at hle
              have hp0 : p = 0 := by
                rcases PosetD.pair_le_pair_iff.mp hle with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
              cases c with
              | top =>
                have hxs : x = s := by
                  rw [← WithScott.toScott_ofScott x, hx', hp0, hs_eq]
                exact absurd (hxs ▸ hxF) hsnot
              | coe j =>
                have hx_eq : WithScott.toScott (PosetD.pair 0 (j : ℕ)) = x := by
                  rw [← hp0, ← WithScott.toScott_ofScott x, hx']
                  rfl
                have hjN : j ≤ N := hN (by
                  change WithScott.toScott (PosetD.pair 0 (j : ℕ)) ∈ F
                  rwa [hx_eq])
                change WithScott.ofScott x ≤ PosetD.pair 0 (N : ℕ)
                rw [hx', hp0]
                exact Or.inl ⟨rfl, WithTop.coe_le_coe.mpr hjN⟩
          have hle : PosetD.pair 0 ⊤ ≤ PosetD.pair 0 (N : ℕ) := by
            have h := hlub.2 hub
            change WithScott.ofScott s ≤ PosetD.pair 0 (N : ℕ) at h
            rwa [hs'] at h
          obtain ⟨j, hEq, _⟩ := PosetD.le_pair_coe_iff.mp hle
          injection hEq with _ h2
          exact WithTop.coe_ne_top h2.symm
        · let C₁ : Set (WithScott PosetD) := Iic (WithScott.toScott (PosetD.pair m' ⊤))
          let C₂ : Set (WithScott PosetD) := Iic (WithScott.toScott (PosetD.pair (m' + 1) (N : ℕ)))
          have hsub : F ⊆ C₁ ∪ C₂ := by
            intro x hxF
            have hle : WithScott.ofScott x ≤ PosetD.pair (m' + 1) ⊤ := by
              have h := hlub.1 hxF
              change WithScott.ofScott x ≤ WithScott.ofScott s at h
              rwa [hs'] at h
            cases hx' : WithScott.ofScott x with
            | top =>
              rw [hx'] at hle
              exact False.elim (PosetD.noConfusion (PosetD.top_le_iff.mp hle))
            | pair p c =>
              rw [hx'] at hle
              have hpm : p ≤ m' + 1 := by
                rcases PosetD.pair_le_pair_iff.mp hle with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
              by_cases hlt : p ≤ m'
              · left
                change WithScott.ofScott x ≤ PosetD.pair m' ⊤
                rw [hx']
                exact Or.inr ⟨hlt, rfl⟩
              · have hp_eq : p = m' + 1 := by omega
                cases c with
                | top =>
                  have hxs : x = s := by
                    rw [← WithScott.toScott_ofScott x, hx', hp_eq, hs_eq]
                  exact absurd (hxs ▸ hxF) hsnot
                | coe j =>
                  have hx_eq : WithScott.toScott (PosetD.pair (m' + 1) (j : ℕ)) = x := by
                    rw [← hp_eq, ← WithScott.toScott_ofScott x, hx']
                    rfl
                  have hjN : j ≤ N := hN (by
                    change WithScott.toScott (PosetD.pair (m' + 1) (j : ℕ)) ∈ F
                    rwa [hx_eq])
                  right
                  change WithScott.ofScott x ≤ PosetD.pair (m' + 1) (N : ℕ)
                  rw [hx', hp_eq]
                  exact Or.inl ⟨rfl, WithTop.coe_le_coe.mpr hjN⟩
          rcases isPreirreducible_iff_isClosed_union_isClosed.mp hFirr.isPreirreducible
              C₁ C₂ isClosed_Iic isClosed_Iic hsub with h1 | h2
          · have hle : PosetD.pair (m' + 1) ⊤ ≤ PosetD.pair m' ⊤ := by
              have h := hlub.2 h1
              change WithScott.ofScott s ≤ PosetD.pair m' ⊤ at h
              rwa [hs'] at h
            rcases PosetD.pair_le_pair_iff.mp hle with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
          · have hle : PosetD.pair (m' + 1) ⊤ ≤ PosetD.pair (m' + 1) (N : ℕ) := by
              have h := hlub.2 h2
              change WithScott.ofScott s ≤ PosetD.pair (m' + 1) (N : ℕ) at h
              rwa [hs'] at h
            obtain ⟨j, hEq, _⟩ := PosetD.le_pair_coe_iff.mp hle
            injection hEq with _ h2'
            exact WithTop.coe_ne_top h2'.symm
    | top =>
      have hs_eq : s = WithScott.toScott PosetD.top := by
        rw [← WithScott.toScott_ofScott s, hs']
      obtain ⟨M₀, hM₀⟩ := bddAbove_topRow_of_not_top_mem hFdsc (hs_eq ▸ hsnot)
      let M : ℕ := M₀ + 1
      have hM : ∀ m ≥ M, WithScott.toScott (PosetD.pair m ⊤) ∉ F := by
        intro m hm hmF
        have : m ≤ M₀ := hM₀ hmF
        omega
      have hexists : ∃ p₀ n₀ : ℕ, M ≤ p₀ ∧ WithScott.toScott (PosetD.pair p₀ (n₀ : ℕ)) ∈ F := by
        by_contra hnone
        push Not at hnone
        have hub : WithScott.toScott (PosetD.pair M ⊤) ∈ upperBounds F := by
          intro x hxF
          cases hx' : WithScott.ofScott x with
          | top =>
            have hxs : x = s := by
              rw [← WithScott.toScott_ofScott x, hx', hs_eq]
            exact absurd (hxs ▸ hxF) hsnot
          | pair p c =>
            by_cases hMp : M ≤ p
            · cases c with
              | top =>
                have hx_eq : WithScott.toScott (PosetD.pair p ⊤) = x := by
                  rw [← WithScott.toScott_ofScott x, hx']
                rw [← hx_eq] at hxF
                exact absurd hxF (hM p hMp)
              | coe j =>
                have hx_eq : WithScott.toScott (PosetD.pair p (j : ℕ)) = x := by
                  rw [← WithScott.toScott_ofScott x, hx']
                  rfl
                rw [← hx_eq] at hxF
                exact absurd hxF (hnone p j hMp)
            · change WithScott.ofScott x ≤ PosetD.pair M ⊤
              rw [hx']
              exact Or.inr ⟨by omega, rfl⟩
        have hle : PosetD.top ≤ PosetD.pair M ⊤ := by
          have h := hlub.2 hub
          change WithScott.ofScott s ≤ PosetD.pair M ⊤ at h
          rwa [hs'] at h
        exact PosetD.noConfusion (PosetD.top_le_iff.mp hle)
      obtain ⟨p₀, n₀, hMp₀, hp₀n₀F⟩ := hexists
      obtain ⟨N₀, hN₀⟩ := bddAbove_column_of_not_pair_top_mem hFdsc (hM p₀ hMp₀)
      let C₁ : Set (WithScott PosetD) := Iic (WithScott.toScott (PosetD.pair p₀ (N₀ : ℕ)))
      let C₂ : Set (WithScott PosetD) :=
        (if M = 0 then ∅ else Iic (WithScott.toScott (PosetD.pair (M - 1) ⊤))) ∪
          {x ∈ F | ∃ p n : ℕ, M ≤ p ∧ p ≠ p₀ ∧ x = WithScott.toScott (PosetD.pair p (n : ℕ))}
      have hC₂cl : IsClosed C₂ := isClosed_tailExclude_posetD hFlower hFdsc hM
      have hsub : F ⊆ C₁ ∪ C₂ := by
        intro x hxF
        cases hx' : WithScott.ofScott x with
        | top =>
          have hxs : x = s := by
            rw [← WithScott.toScott_ofScott x, hx', hs_eq]
          exact absurd (hxs ▸ hxF) hsnot
        | pair p c =>
          by_cases hMp : M ≤ p
          · cases c with
            | top =>
              have hx_eq : WithScott.toScott (PosetD.pair p ⊤) = x := by
                rw [← hx', WithScott.toScott_ofScott x]
              rw [← hx_eq] at hxF
              exact absurd hxF (hM p hMp)
            | coe j =>
              have hx_eq : x = WithScott.toScott (PosetD.pair p (j : ℕ)) := by
                rw [← WithScott.toScott_ofScott x, hx']
                rfl
              by_cases hpp₀ : p = p₀
              · left
                subst hpp₀
                change WithScott.ofScott x ≤ PosetD.pair p (N₀ : ℕ)
                rw [hx']
                have hjF : WithScott.toScott (PosetD.pair p (j : ℕ)) ∈ F := by
                  rwa [← hx_eq]
                exact Or.inl ⟨rfl, WithTop.coe_le_coe.mpr (hN₀ hjF)⟩
              · exact Or.inr (Or.inr ⟨hxF, p, j, hMp, hpp₀, hx_eq⟩)
          · right
            left
            have hMne : M ≠ 0 := by omega
            simp only [hMne, ↓reduceIte, mem_Iic]
            change WithScott.ofScott x ≤ PosetD.pair (M - 1) ⊤
            rw [hx']
            exact Or.inr ⟨by omega, rfl⟩
      rcases isPreirreducible_iff_isClosed_union_isClosed.mp hFirr.isPreirreducible
          C₁ C₂ isClosed_Iic hC₂cl hsub with h1 | h2
      · have hle : PosetD.top ≤ PosetD.pair p₀ (N₀ : ℕ) := by
          have h := hlub.2 h1
          change WithScott.ofScott s ≤ PosetD.pair p₀ (N₀ : ℕ) at h
          rwa [hs'] at h
        exact PosetD.noConfusion (PosetD.top_le_iff.mp hle)
      · rcases h2 hp₀n₀F with hbase | ⟨_, p, _, _, hpp₀, hEq⟩
        · have hMne : M ≠ 0 := by omega
          simp only [hMne, ↓reduceIte, mem_Iic] at hbase
          have hle : PosetD.pair p₀ (n₀ : ℕ) ≤ PosetD.pair (M - 1) ⊤ := hbase
          rcases PosetD.pair_le_pair_iff.mp hle with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
        · injection (WithScott.toScott.injective hEq) with h1 _
          exact hpp₀ h1.symm
  rw [isGenericPoint_def, Topology.IsScott.closure_singleton]
  exact Subset.antisymm (fun y hys ↦ hFlower hys hsF) (fun y hyF ↦ hlub.1 hyF)

/-- On `PosetD`, the Alexandroff upper-set topology is strictly finer than the Scott topology
(`Topology.upperSet PosetD < Topology.scott PosetD Set.univ`, i.e.,
$\sigma(\mathbb{D}) \subsetneq \alpha(\mathbb{D})$). -/
theorem upperSet_lt_scott_posetD : Topology.upperSet PosetD < Topology.scott PosetD univ := by
  refine lt_of_le_of_ne (upperSet_le_scott_univ PosetD) fun heq ↦ ?_
  have hopen_upperSet : IsOpen[Topology.upperSet PosetD] ({PosetD.top} : Set PosetD) := by
    rw [isOpen_upperSet_iff]
    intro a b hab ha
    rw [mem_singleton_iff] at ha ⊢
    exact PosetD.top_le_iff.mp (ha ▸ hab)
  have hopen_scott : IsOpen[Topology.scott PosetD univ] ({PosetD.top} : Set PosetD) :=
    heq ▸ hopen_upperSet
  have hinacc : DirSupInacc ({PosetD.top} : Set PosetD) := (isOpen_scott_iff.mp hopen_scott).2
  let R : Set PosetD := {z : PosetD | ∃ m : ℕ, z = PosetD.pair m ⊤}
  have hRne : R.Nonempty := ⟨PosetD.pair 0 ⊤, 0, rfl⟩
  have hRdir : DirectedOn (· ≤ ·) R := by
    rintro _ ⟨m₁, rfl⟩ _ ⟨m₂, rfl⟩
    exact ⟨PosetD.pair (max m₁ m₂) ⊤, ⟨max m₁ m₂, rfl⟩,
      Or.inr ⟨le_max_left m₁ m₂, rfl⟩, Or.inr ⟨le_max_right m₁ m₂, rfl⟩⟩
  obtain ⟨_, ⟨m, rfl⟩, htop⟩ := hinacc hRne hRdir PosetD.isLUB_topRow (mem_singleton _)
  exact PosetD.noConfusion (mem_singleton_iff.mp htop)

/-- On `PosetD`, the Scott topology is strictly finer than the upper topology
(`Topology.scott PosetD Set.univ < Topology.upper PosetD`, i.e.,
$\nu(\mathbb{D}) \subsetneq \sigma(\mathbb{D})$). -/
theorem scott_lt_upper_posetD : Topology.scott PosetD univ < Topology.upper PosetD := by
  refine lt_of_le_of_ne (scott_univ_le_upper PosetD) fun heq ↦ ?_
  let F₀ : Set PosetD := {z : PosetD | ∃ m : ℕ, z = PosetD.pair m (0 : ℕ)}
  have hF₀closed : IsClosed[Topology.scott PosetD univ] F₀ := by
    rw [isClosed_scott_iff]
    refine ⟨?_, ?_⟩
    · rintro _ z hle ⟨m, rfl⟩
      obtain ⟨k, rfl, hk0⟩ := PosetD.le_pair_coe_iff.mp hle
      exact ⟨m, by rw [Nat.eq_zero_of_le_zero hk0]⟩
    · intro D hDsub hDne hDdir u hDlub
      obtain ⟨d₀, hd₀D⟩ := hDne
      obtain ⟨m₀, rfl⟩ := hDsub hd₀D
      have hDeq : D = {PosetD.pair m₀ (0 : ℕ)} := by
        refine Subset.antisymm (fun d hdD ↦ ?_) (singleton_subset_iff.mpr hd₀D)
        obtain ⟨v, hvD, hd₀v, hdv⟩ := hDdir _ hd₀D d hdD
        obtain ⟨p, rfl⟩ := hDsub hvD
        obtain ⟨_, hEq₁, _⟩ := PosetD.le_pair_coe_iff.mp hd₀v
        injection hEq₁ with hm₀p _
        obtain ⟨j, hdj, hj0⟩ := PosetD.le_pair_coe_iff.mp hdv
        rw [mem_singleton_iff, hdj, ← hm₀p, Nat.eq_zero_of_le_zero hj0]
      have hu_eq : u = PosetD.pair m₀ (0 : ℕ) := by
        rw [hDeq] at hDlub
        exact hDlub.unique isLUB_singleton
      exact ⟨m₀, hu_eq⟩
  have hUscott : IsOpen[Topology.scott PosetD univ] F₀ᶜ := by
    let _ : TopologicalSpace PosetD := Topology.scott PosetD univ
    exact hF₀closed.isOpen_compl
  have hUupper : IsOpen[Topology.upper PosetD] F₀ᶜ := heq ▸ hUscott
  let _ : TopologicalSpace PosetD := Topology.upper PosetD
  have : Topology.IsUpper PosetD := ⟨rfl⟩
  have htopU : PosetD.top ∈ F₀ᶜ := by
    rintro ⟨m, hm⟩
    exact PosetD.noConfusion hm
  obtain ⟨B, ⟨t, htfin, rfl⟩, htopB, hBU⟩ :=
    Topology.IsUpper.isTopologicalBasis.isOpen_iff.mp hUupper PosetD.top htopU
  let M : ℕ :=
    (htfin.toFinset.image fun z : PosetD ↦
      match z with
      | PosetD.pair p _ => p
      | PosetD.top => 0).sup id + 1
  have hyB : PosetD.pair M (0 : ℕ) ∈ (lowerClosure t : Set PosetD)ᶜ := by
    intro hmem
    obtain ⟨a, hat, hle⟩ := hmem
    cases a with
    | top => exact htopB ⟨PosetD.top, hat, le_rfl⟩
    | pair p b =>
      have hp_lt : p < M := by
        have hmem_img :
            p ∈ htfin.toFinset.image (fun z : PosetD ↦
              match z with
              | PosetD.pair q _ => q
              | PosetD.top => 0) :=
          Finset.mem_image.mpr ⟨PosetD.pair p b, htfin.mem_toFinset.mpr hat, rfl⟩
        have hle_sup : p ≤ (htfin.toFinset.image fun z : PosetD ↦
            match z with
            | PosetD.pair q _ => q
            | PosetD.top => 0).sup id := Finset.le_sup (f := id) hmem_img
        omega
      rcases PosetD.pair_le_pair_iff.mp hle with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
  exact hBU hyB ⟨M, rfl⟩

/-- Parity and order-topology classification for $\Sigma\mathbb{D} = \mathrm{WithScott}\
\mathrm{PosetD}$: parity `(+ - + -)` and
$\nu(\mathbb{D}) \subsetneq \sigma(\mathbb{D}) \subsetneq \alpha(\mathbb{D})$. -/
theorem withScott_posetD_table1 :
    IsIStable (WithScott PosetD) ∧
      ¬ IsIContinuous (WithScott PosetD) ∧
      IsSupSober (WithScott PosetD) ∧
      ¬ IsDISpace (WithScott PosetD) ∧
      Topology.upperSet PosetD < Topology.scott PosetD univ ∧
      Topology.scott PosetD univ < Topology.upper PosetD :=
  ⟨isIStable_withScott_posetD, not_isIContinuous_withScott_posetD,
    isSupSober_withScott_posetD, not_isDISpace_withScott_posetD,
    upperSet_lt_scott_posetD, scott_lt_upper_posetD⟩

end PosetDSpace

/-! ### 2. Johnstone's Space $\Sigma\mathbb{J}$ -/

section JohnstoneTopologies

/-- On Johnstone's poset `Johnstone`, the Alexandroff upper-set topology is strictly finer than
the Scott topology (`Topology.upperSet Johnstone < Topology.scott Johnstone Set.univ`, i.e.,
$\sigma(\mathbb{J}) \subsetneq \alpha(\mathbb{J})$). -/
theorem upperSet_lt_scott_johnstone :
    Topology.upperSet Johnstone < Topology.scott Johnstone univ := by
  refine lt_of_le_of_ne (upperSet_le_scott_univ Johnstone) fun heq ↦ ?_
  have hopen_upperSet : IsOpen[Topology.upperSet Johnstone] ({⟨0, ⊤⟩} : Set Johnstone) := by
    rw [isOpen_upperSet_iff]
    intro a b hab ha
    rw [mem_singleton_iff] at ha ⊢
    rw [ha, Johnstone.le_iff] at hab
    rcases hab with ⟨h1, h2⟩ | ⟨_, h2⟩
    · rw [_root_.top_le_iff] at h2
      exact Johnstone.ext h1.symm h2
    · rw [_root_.top_le_iff] at h2
      exact absurd h2 WithTop.coe_ne_top
  have hopen_scott : IsOpen[Topology.scott Johnstone univ] ({⟨0, ⊤⟩} : Set Johnstone) :=
    heq ▸ hopen_upperSet
  have hinacc : DirSupInacc ({⟨0, ⊤⟩} : Set Johnstone) := (isOpen_scott_iff.mp hopen_scott).2
  let C : Set Johnstone := {z : Johnstone | ∃ n : ℕ, z = ⟨0, (n : ℕ)⟩}
  have hCne : C.Nonempty := ⟨⟨0, (0 : ℕ)⟩, 0, rfl⟩
  have hCdir : DirectedOn (· ≤ ·) C := by
    rintro _ ⟨n₁, rfl⟩ _ ⟨n₂, rfl⟩
    exact ⟨⟨0, (max n₁ n₂ : ℕ)⟩, ⟨max n₁ n₂, rfl⟩,
      Or.inl ⟨rfl, WithTop.coe_le_coe.mpr (le_max_left n₁ n₂)⟩,
      Or.inl ⟨rfl, WithTop.coe_le_coe.mpr (le_max_right n₁ n₂)⟩⟩
  obtain ⟨_, ⟨n, rfl⟩, hmem⟩ := hinacc hCne hCdir (Johnstone.isLUB_column 0) (mem_singleton _)
  exact WithTop.coe_ne_top (congrArg Johnstone.snd (mem_singleton_iff.mp hmem))

/-- On Johnstone's poset `Johnstone`, the Scott topology is strictly finer than the upper topology
(`Topology.scott Johnstone Set.univ < Topology.upper Johnstone`, i.e.,
$\nu(\mathbb{J}) \subsetneq \sigma(\mathbb{J})$). -/
theorem scott_lt_upper_johnstone :
    Topology.scott Johnstone univ < Topology.upper Johnstone := by
  refine lt_of_le_of_ne (scott_univ_le_upper Johnstone) fun heq ↦ ?_
  let Fdiag : Set Johnstone := {z : Johnstone | ∃ m n : ℕ, n ≤ m ∧ z = ⟨m, (n : ℕ)⟩}
  have hFclosed : IsClosed[Topology.scott Johnstone univ] Fdiag := by
    rw [isClosed_scott_iff]
    refine ⟨?_, ?_⟩
    · rintro _ z hle ⟨m, n, hnm, rfl⟩
      rw [Johnstone.le_iff] at hle
      rcases hle with ⟨h1, h2⟩ | ⟨htop, _⟩
      · cases hz : z.snd with
        | top =>
          rw [hz, _root_.top_le_iff] at h2
          exact absurd h2 WithTop.coe_ne_top
        | coe k =>
          rw [hz] at h2
          exact ⟨m, k, (WithTop.coe_le_coe.mp h2).trans hnm, Johnstone.ext h1 hz⟩
      · exact absurd htop WithTop.coe_ne_top
    · intro D hDsub hDne hDdir u hDlub
      obtain ⟨d₀, hd₀D⟩ := hDne
      obtain ⟨m₀, n₀, _, rfl⟩ := hDsub hd₀D
      have hDcol : ∀ d ∈ D, ∃ k : ℕ, k ≤ m₀ ∧ d = ⟨m₀, (k : ℕ)⟩ := by
        intro d hdD
        obtain ⟨v, hvD, hd₀v, hdv⟩ := hDdir _ hd₀D d hdD
        obtain ⟨p, q, hqp, rfl⟩ := hDsub hvD
        rw [Johnstone.le_iff] at hd₀v hdv
        have hm₀p : m₀ = p := by
          rcases hd₀v with ⟨h1, _⟩ | ⟨htop, _⟩
          · exact h1
          · exact absurd htop WithTop.coe_ne_top
        rcases hdv with ⟨h1, h2⟩ | ⟨htop, _⟩
        · cases hd : d.snd with
          | top =>
            rw [hd, _root_.top_le_iff] at h2
            exact absurd h2 WithTop.coe_ne_top
          | coe k =>
            rw [hd] at h2
            exact ⟨k, (WithTop.coe_le_coe.mp h2).trans (hm₀p ▸ hqp),
              Johnstone.ext (h1.trans hm₀p.symm) hd⟩
        · exact absurd htop WithTop.coe_ne_top
      let S : Set ℕ := {k : ℕ | (⟨m₀, (k : ℕ)⟩ : Johnstone) ∈ D}
      have hSne : S.Nonempty := ⟨n₀, hd₀D⟩
      have hSbdd : BddAbove S := ⟨m₀, fun k hk ↦ by
        obtain ⟨j, hjm, hEq⟩ := hDcol _ hk
        have hkj : k = j := WithTop.coe_eq_coe.mp (congrArg Johnstone.snd hEq)
        omega⟩
      let kmax : ℕ := sSup S
      have hkmaxD : (⟨m₀, (kmax : ℕ)⟩ : Johnstone) ∈ D := Nat.sSup_mem hSne hSbdd
      have hmaxLub : IsLUB D (⟨m₀, (kmax : ℕ)⟩ : Johnstone) := by
        refine ⟨fun d hdD ↦ ?_, fun w hw ↦ hw hkmaxD⟩
        obtain ⟨k, _, rfl⟩ := hDcol d hdD
        exact Or.inl ⟨rfl, WithTop.coe_le_coe.mpr (le_csSup hSbdd hdD)⟩
      have hu_eq : u = ⟨m₀, (kmax : ℕ)⟩ := hDlub.unique hmaxLub
      exact hu_eq ▸ hDsub hkmaxD
  have hUscott : IsOpen[Topology.scott Johnstone univ] Fdiagᶜ := by
    let _ : TopologicalSpace Johnstone := Topology.scott Johnstone univ
    exact hFclosed.isOpen_compl
  have hUupper : IsOpen[Topology.upper Johnstone] Fdiagᶜ := heq ▸ hUscott
  let _ : TopologicalSpace Johnstone := Topology.upper Johnstone
  have : Topology.IsUpper Johnstone := ⟨rfl⟩
  have h0U : (⟨0, ⊤⟩ : Johnstone) ∈ Fdiagᶜ := by
    rintro ⟨m, n, _, hEq⟩
    exact WithTop.coe_ne_top (congrArg Johnstone.snd hEq).symm
  obtain ⟨B, ⟨t, htfin, rfl⟩, _, hBU⟩ :=
    Topology.IsUpper.isTopologicalBasis.isOpen_iff.mp hUupper ⟨0, ⊤⟩ h0U
  let M : ℕ := (htfin.toFinset.image Johnstone.fst).sup id + 1
  have hyB : (⟨M, (M : ℕ)⟩ : Johnstone) ∈ (lowerClosure t : Set Johnstone)ᶜ := by
    intro hmem
    obtain ⟨a, hat, hle⟩ := hmem
    have ha_lt : a.fst < M := by
      have hmem_img : a.fst ∈ htfin.toFinset.image Johnstone.fst :=
        Finset.mem_image.mpr ⟨a, htfin.mem_toFinset.mpr hat, rfl⟩
      have hle_sup : a.fst ≤ (htfin.toFinset.image Johnstone.fst).sup id :=
        Finset.le_sup (f := id) hmem_img
      omega
    rw [Johnstone.le_iff] at hle
    rcases hle with ⟨h1, _⟩ | ⟨_, h2⟩
    · dsimp only at h1
      omega
    · dsimp only at h2
      have hle' : M ≤ a.fst := WithTop.coe_le_coe.mp h2
      omega
  exact hBU hyB ⟨M, M, le_rfl, rfl⟩

/-- Parity and order-topology classification for Johnstone's space
$\Sigma\mathbb{J} = \mathrm{WithScott}\ \mathrm{Johnstone}$: parity `(- - + +)` and
$\nu(\mathbb{J}) \subsetneq \sigma(\mathbb{J}) \subsetneq \alpha(\mathbb{J})$. -/
theorem withScott_johnstone_table1 :
    ¬ IsIStable (WithScott Johnstone) ∧
      ¬ IsIContinuous (WithScott Johnstone) ∧
      IsSupSober (WithScott Johnstone) ∧
      IsDISpace (WithScott Johnstone) ∧
      Topology.upperSet Johnstone < Topology.scott Johnstone univ ∧
      Topology.scott Johnstone univ < Topology.upper Johnstone :=
  ⟨not_isIStable_withScott_johnstone, not_isIContinuous_withScott_johnstone,
    isSupSober_withScott_johnstone, isDISpace_withScott_johnstone,
    upperSet_lt_scott_johnstone, scott_lt_upper_johnstone⟩

end JohnstoneTopologies

/-! ### 3. The Extended Johnstone Space $\Sigma\mathbb{J}^*$ -/

section JohnstoneStarSpace

private lemma isLUB_image_some_withTop {P : Type*} [PartialOrder P] {D : Set P} {u : P}
    (hDlub : IsLUB D u) :
    IsLUB ((WithTop.some : P → WithTop P) '' D) (WithTop.some u) := by
  refine ⟨?_, fun b hb ↦ ?_⟩
  · rintro _ ⟨d, hd, rfl⟩
    exact WithTop.coe_le_coe.mpr (hDlub.1 hd)
  · cases b with
    | top => exact _root_.le_top
    | coe v =>
      exact WithTop.coe_le_coe.mpr (hDlub.2 fun d hd ↦
        WithTop.coe_le_coe.mp (hb ⟨d, hd, rfl⟩))

private lemma exists_isLUB_some_of_subset_range_some {D : Set (WithTop Johnstone)}
    (hDsub : D ⊆ range (WithTop.some : Johnstone → WithTop Johnstone))
    (hDne : D.Nonempty) (hDdir : DirectedOn (· ≤ ·) D) :
    ∃ u₀ : Johnstone, IsLUB D (WithTop.some u₀) := by
  let D₀ : Set Johnstone := WithTop.some ⁻¹' D
  have hDeq : WithTop.some '' D₀ = D := by
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw
    · intro hxD
      obtain ⟨w, rfl⟩ := hDsub hxD
      exact ⟨w, hxD, rfl⟩
  have hD₀ne : D₀.Nonempty := by
    obtain ⟨x, hxD⟩ := hDne
    obtain ⟨w, rfl⟩ := hDsub hxD
    exact ⟨w, hxD⟩
  have hD₀dir : DirectedOn (· ≤ ·) D₀ := by
    intro a ha b hb
    obtain ⟨c, hcD, hac, hbc⟩ := hDdir _ ha _ hb
    obtain ⟨w, rfl⟩ := hDsub hcD
    exact ⟨w, hcD, WithTop.coe_le_coe.mp hac, WithTop.coe_le_coe.mp hbc⟩
  obtain ⟨u₀, hu₀⟩ := Order.IsDirectedComplete.exists_isLUB hD₀ne hD₀dir
  exact ⟨u₀, hDeq ▸ isLUB_image_some_withTop hu₀⟩

/-- In the extended Johnstone poset `WithTop Johnstone` ($\mathbb{J}^*$), the embedded copy of
$\mathbb{J}$ (`Set.range WithTop.some`) has least upper bound `⊤`. -/
theorem isLUB_range_some_withTop_johnstone :
    IsLUB (range (WithTop.some : Johnstone → WithTop Johnstone)) (⊤ : WithTop Johnstone) := by
  refine ⟨fun _ _ ↦ _root_.le_top, fun u hu ↦ ?_⟩
  cases u with
  | top => exact _root_.le_top
  | coe w =>
    have hle : (⟨w.fst + 1, ⊤⟩ : Johnstone) ≤ w :=
      WithTop.coe_le_coe.mp (hu ⟨⟨w.fst + 1, ⊤⟩, rfl⟩)
    rw [Johnstone.le_iff] at hle
    rcases hle with ⟨h1, _⟩ | ⟨_, h2⟩
    · dsimp only at h1
      omega
    · dsimp only at h2
      rw [_root_.top_le_iff] at h2
      exact absurd h2 WithTop.coe_ne_top

/-- In `Topology.WithScott (WithTop Johnstone)` ($\Sigma\mathbb{J}^*$), the embedded copy of
$\mathbb{J}$ is Scott-closed. -/
theorem isClosed_range_some_withScott_withTop_johnstone :
    IsClosed
      (range (fun w : Johnstone ↦ WithScott.toScott (WithTop.some w)) :
        Set (WithScott (WithTop Johnstone))) := by
  rw [Topology.IsScott.isClosed_iff_isLowerSet_and_dirSupClosed]
  refine ⟨?_, ?_⟩
  · rintro _ z hle ⟨w, rfl⟩
    cases hz : WithScott.ofScott z with
    | top =>
      have htop : (⊤ : WithTop Johnstone) ≤ WithTop.some w := by
        change WithScott.ofScott z ≤ WithTop.some w at hle
        rwa [hz] at hle
      rw [_root_.top_le_iff] at htop
      exact absurd htop WithTop.coe_ne_top
    | coe v =>
      refine ⟨v, ?_⟩
      rw [← WithScott.toScott_ofScott z, hz]
  · intro D hDsub hDne hDdir u hDlub
    have hDsub' :
        WithScott.ofScott '' D ⊆ range (WithTop.some : Johnstone → WithTop Johnstone) := by
      rintro _ ⟨x, hxD, rfl⟩
      obtain ⟨w, rfl⟩ := hDsub hxD
      exact ⟨w, rfl⟩
    obtain ⟨u₀, hu₀⟩ := exists_isLUB_some_of_subset_range_some hDsub'
      (hDne.image _)
      (by
        rintro _ ⟨x, hxD, rfl⟩ _ ⟨y, hyD, rfl⟩
        obtain ⟨z, hzD, hxz, hyz⟩ := hDdir x hxD y hyD
        exact ⟨WithScott.ofScott z, ⟨z, hzD, rfl⟩, hxz, hyz⟩)
    have hDlub' : IsLUB (WithScott.ofScott '' D) (WithScott.ofScott u) :=
      ⟨by rintro _ ⟨x, hxD, rfl⟩; exact hDlub.1 hxD,
       fun b hb ↦ hDlub.2 fun x hxD ↦ hb ⟨x, hxD, rfl⟩⟩
    have hu_eq : WithScott.ofScott u = WithTop.some u₀ := hDlub'.unique hu₀
    refine ⟨u₀, ?_⟩
    rw [← WithScott.toScott_ofScott u, hu_eq]

/-- In `Topology.WithScott (WithTop Johnstone)` ($\Sigma\mathbb{J}^*$), the embedded copy of
$\mathbb{J}$ is Scott-irreducible. -/
theorem isIrreducible_range_some_withScott_withTop_johnstone :
    IsIrreducible
      (range (fun w : Johnstone ↦ WithScott.toScott (WithTop.some w)) :
        Set (WithScott (WithTop Johnstone))) := by
  let f : WithScott Johnstone → WithScott (WithTop Johnstone) :=
    fun x ↦ WithScott.toScott (WithTop.some (WithScott.ofScott x))
  have hfcont : Continuous f := by
    rw [continuous_def]
    intro U hU
    rw [Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ), dirSupInaccOn_univ]
    have hUup : IsUpperSet U := Topology.IsScott.isUpperSet_of_isOpen (D := univ) hU
    have hUinacc : DirSupInacc U :=
      dirSupInaccOn_univ.mp
        ((Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ)).mp hU).2
    refine ⟨fun a b hab ha ↦ hUup (WithTop.coe_le_coe.mpr hab) ha, ?_⟩
    intro D hDne hDdir s hDlub hs
    have hfDlub : IsLUB (f '' D) (f s) := isLUB_image_some_withTop hDlub
    have hfDdir : DirectedOn (· ≤ ·) (f '' D) := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      obtain ⟨z, hz, hxz, hyz⟩ := hDdir x hx y hy
      exact ⟨f z, ⟨z, hz, rfl⟩, WithTop.coe_le_coe.mpr hxz, WithTop.coe_le_coe.mpr hyz⟩
    obtain ⟨_, ⟨d, hdD, rfl⟩, hfdU⟩ := hUinacc (hDne.image f) hfDdir hfDlub hs
    exact ⟨d, hdD, hfdU⟩
  have himg :
      range (fun w : Johnstone ↦ WithScott.toScott (WithTop.some w)) = f '' univ := by
    ext z
    simp only [mem_range, image_univ]
    exact ⟨fun ⟨w, hw⟩ ↦ ⟨WithScott.toScott w, hw⟩, fun ⟨x, hx⟩ ↦ ⟨WithScott.ofScott x, hx⟩⟩
  rw [himg]
  exact isIrreducible_univ_withScott_johnstone.image f hfcont.continuousOn

/-- `Topology.WithScott (WithTop Johnstone)` ($\Sigma\mathbb{J}^*$) is not sup-sober. -/
theorem not_isSupSober_withScott_withTop_johnstone :
    ¬ IsSupSober (WithScott (WithTop Johnstone)) := by
  intro hss
  let F : Set (WithScott (WithTop Johnstone)) :=
    range (fun w : Johnstone ↦ WithScott.toScott (WithTop.some w))
  have hFlub : SpecLUB F (WithScott.toScott (⊤ : WithTop Johnstone)) :=
    specLUB_withScott_iff.mpr isLUB_range_some_withTop_johnstone
  have hgen : IsGenericPoint (WithScott.toScott (⊤ : WithTop Johnstone)) F :=
    (isSupSober_iff_isGenericPoint_of_specLUB.mp hss)
      isIrreducible_range_some_withScott_withTop_johnstone
      isClosed_range_some_withScott_withTop_johnstone
      hFlub
  obtain ⟨w, hw⟩ := hgen.mem
  exact WithTop.coe_ne_top (WithScott.toScott.injective hw)

/-- `Topology.WithScott (WithTop Johnstone)` ($\Sigma\mathbb{J}^*$) is not a $\mathcal{DI}$ space:
the embedded Johnstone space $\mathbb{J}$ is irreducible with supremum $\top$, yet every nonempty
directed subset of $\mathbb{J}$ has supremum in $\mathbb{J}$ strictly below $\top$. -/
theorem not_isDISpace_withScott_withTop_johnstone :
    ¬ IsDISpace (WithScott (WithTop Johnstone)) := by
  intro hDI
  let E : Set (WithScott (WithTop Johnstone)) :=
    range (fun w : Johnstone ↦ WithScott.toScott (WithTop.some w))
  have hElub : SpecLUB E (WithScott.toScott (⊤ : WithTop Johnstone)) :=
    specLUB_withScott_iff.mpr isLUB_range_some_withTop_johnstone
  obtain ⟨D, hDne, hDdir, hDsub, hDlub⟩ :=
    (isDISpace_iff.mp hDI) isIrreducible_range_some_withScott_withTop_johnstone hElub
  have hDsub' : WithScott.ofScott '' D ⊆ range (WithTop.some : Johnstone → WithTop Johnstone) := by
    rintro _ ⟨z, hzD, rfl⟩
    obtain ⟨_, ⟨w, rfl⟩, hle⟩ := hDsub hzD
    cases hz : WithScott.ofScott z with
    | top =>
      have htop : (⊤ : WithTop Johnstone) ≤ WithTop.some w := by
        have h := specializes_withScott_iff.mp hle
        change WithScott.ofScott z ≤ WithTop.some w at h
        rwa [hz] at h
      rw [_root_.top_le_iff] at htop
      exact absurd htop WithTop.coe_ne_top
    | coe v => exact ⟨v, rfl⟩
  obtain ⟨u₀, hu₀⟩ := exists_isLUB_some_of_subset_range_some hDsub'
    (hDne.image _)
    (by
      rintro _ ⟨x, hxD, rfl⟩ _ ⟨y, hyD, rfl⟩
      obtain ⟨z, hzD, hxz, hyz⟩ := hDdir x hxD y hyD
      exact ⟨WithScott.ofScott z, ⟨z, hzD, rfl⟩,
        specializes_withScott_iff.mp hxz, specializes_withScott_iff.mp hyz⟩)
  have hDlub' : IsLUB (WithScott.ofScott '' D) (⊤ : WithTop Johnstone) := by
    have h := specLUB_withScott_iff.mp hDlub
    exact ⟨by rintro _ ⟨x, hxD, rfl⟩; exact h.1 hxD,
      fun b hb ↦ h.2 fun x hxD ↦ hb ⟨x, hxD, rfl⟩⟩
  exact WithTop.coe_ne_top (hu₀.unique hDlub')

private lemma isIrreducible_finTail_withTop_johnstone (m : ℕ) :
    IsIrreducible
      {z : WithScott (WithTop Johnstone) |
        ∃ p n : ℕ, m < p ∧ z = WithScott.toScott (WithTop.some ⟨p, (n : ℕ)⟩)} := by
  refine ⟨⟨WithScott.toScott (WithTop.some ⟨m + 1, (0 : ℕ)⟩), m + 1, 0, by omega, rfl⟩, ?_⟩
  rintro U V hU hV ⟨_, ⟨p₁, n₁, _, rfl⟩, h₁U⟩ ⟨_, ⟨p₂, n₂, _, rfl⟩, h₂V⟩
  have hUup : IsUpperSet U := Topology.IsScott.isUpperSet_of_isOpen (D := univ) hU
  have hVup : IsUpperSet V := Topology.IsScott.isUpperSet_of_isOpen (D := univ) hV
  let r : ℕ := max (m + 1) (max n₁ n₂)
  have hmr : m < r := by omega
  have hn₁r : n₁ ≤ r := (le_max_left n₁ n₂).trans (le_max_right _ _)
  have hn₂r : n₂ ≤ r := (le_max_right n₁ n₂).trans (le_max_right _ _)
  have h1r : (⟨p₁, (n₁ : ℕ)⟩ : Johnstone) ≤ ⟨r, ⊤⟩ :=
    Or.inr ⟨rfl, WithTop.coe_le_coe.mpr hn₁r⟩
  have h2r : (⟨p₂, (n₂ : ℕ)⟩ : Johnstone) ≤ ⟨r, ⊤⟩ :=
    Or.inr ⟨rfl, WithTop.coe_le_coe.mpr hn₂r⟩
  have hrU : WithScott.toScott (WithTop.some (⟨r, ⊤⟩ : Johnstone)) ∈ U :=
    hUup (WithTop.coe_le_coe.mpr h1r) h₁U
  have hrV : WithScott.toScott (WithTop.some (⟨r, ⊤⟩ : Johnstone)) ∈ V :=
    hVup (WithTop.coe_le_coe.mpr h2r) h₂V
  have hUVinacc : DirSupInacc (U ∩ V) :=
    dirSupInaccOn_univ.mp
      ((Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ)).mp (hU.inter hV)).2
  let C : Set (WithScott (WithTop Johnstone)) :=
    {z | ∃ k : ℕ, z = WithScott.toScott (WithTop.some ⟨r, (k : ℕ)⟩)}
  have hCne : C.Nonempty := ⟨WithScott.toScott (WithTop.some ⟨r, (0 : ℕ)⟩), 0, rfl⟩
  have hCdir : DirectedOn (· ≤ ·) C := by
    rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩
    exact ⟨WithScott.toScott (WithTop.some ⟨r, (max k₁ k₂ : ℕ)⟩), ⟨max k₁ k₂, rfl⟩,
      WithTop.coe_le_coe.mpr (Or.inl ⟨rfl, WithTop.coe_le_coe.mpr (le_max_left k₁ k₂)⟩),
      WithTop.coe_le_coe.mpr (Or.inl ⟨rfl, WithTop.coe_le_coe.mpr (le_max_right k₁ k₂)⟩)⟩
  have hClub : IsLUB C (WithScott.toScott (WithTop.some (⟨r, ⊤⟩ : Johnstone))) := by
    have hCeq :
        C = (WithTop.some : Johnstone → WithTop Johnstone) ''
          {z : Johnstone | ∃ k : ℕ, z = ⟨r, (k : ℕ)⟩} := by
      ext x
      simp only [C, mem_ofPred_eq]
      exact ⟨fun ⟨k, hk⟩ ↦ ⟨⟨r, (k : ℕ)⟩, ⟨k, rfl⟩, hk.symm⟩,
        fun ⟨_, ⟨k, rfl⟩, hk⟩ ↦ ⟨k, hk.symm⟩⟩
    rw [hCeq]
    exact isLUB_image_some_withTop (Johnstone.isLUB_column r)
  obtain ⟨_, ⟨k, rfl⟩, hkUV⟩ := hUVinacc hCne hCdir hClub ⟨hrU, hrV⟩
  exact ⟨WithScott.toScott (WithTop.some ⟨r, (k : ℕ)⟩), ⟨r, k, hmr, rfl⟩, hkUV⟩

private lemma isLUB_finTail_withTop_johnstone (m : ℕ) :
    IsLUB
      {z : WithTop Johnstone | ∃ p n : ℕ, m < p ∧ z = WithTop.some ⟨p, (n : ℕ)⟩}
      (⊤ : WithTop Johnstone) := by
  refine ⟨fun _ _ ↦ _root_.le_top, fun u hu ↦ ?_⟩
  cases u with
  | top => exact _root_.le_top
  | coe w =>
    let p : ℕ := max m w.fst + 1
    let n : ℕ := w.fst + 1
    have hle : (⟨p, (n : ℕ)⟩ : Johnstone) ≤ w :=
      WithTop.coe_le_coe.mp (hu ⟨p, n, by omega, rfl⟩)
    rw [Johnstone.le_iff] at hle
    rcases hle with ⟨h1, _⟩ | ⟨_, h2⟩
    · dsimp only at h1
      omega
    · dsimp only at h2
      have hle' : n ≤ w.fst := WithTop.coe_le_coe.mp h2
      omega

/-- In `Topology.WithScott (WithTop Johnstone)`, the relation `irrWayBelow` is empty
(`∀ x y, ¬ x ≪_I y`). -/
theorem not_irrWayBelow_withScott_withTop_johnstone (x y : WithScott (WithTop Johnstone)) :
    ¬ irrWayBelow x y := by
  intro hwb
  cases hx : WithScott.ofScott x with
  | top =>
    have hEirr := isIrreducible_range_some_withScott_withTop_johnstone
    have hElub : SpecLUB
        (range (fun w : Johnstone ↦ WithScott.toScott (WithTop.some w)) :
          Set (WithScott (WithTop Johnstone)))
        (WithScott.toScott (⊤ : WithTop Johnstone)) :=
      specLUB_withScott_iff.mpr isLUB_range_some_withTop_johnstone
    have htopSpec : (WithScott.toScott (⊤ : WithTop Johnstone) :
        WithScott (WithTop Johnstone)) ⤳ y :=
      specializes_withScott_iff.mpr (_root_.le_top : WithScott.ofScott y ≤ ⊤)
    obtain ⟨_, ⟨w, rfl⟩, hex⟩ := (irrWayBelow_iff.mp hwb) hEirr hElub htopSpec
    have htop : (⊤ : WithTop Johnstone) ≤ WithTop.some w := by
      have h := specializes_withScott_iff.mp hex
      change WithScott.ofScott x ≤ WithTop.some w at h
      rwa [hx] at h
    rw [_root_.top_le_iff] at htop
    exact WithTop.coe_ne_top htop
  | coe w =>
    have hEirr := isIrreducible_finTail_withTop_johnstone w.fst
    have hElub : SpecLUB
        {z : WithScott (WithTop Johnstone) |
          ∃ p n : ℕ, w.fst < p ∧ z = WithScott.toScott (WithTop.some ⟨p, (n : ℕ)⟩)}
        (WithScott.toScott (⊤ : WithTop Johnstone)) :=
      specLUB_withScott_iff.mpr (isLUB_finTail_withTop_johnstone w.fst)
    have htopSpec : (WithScott.toScott (⊤ : WithTop Johnstone) :
        WithScott (WithTop Johnstone)) ⤳ y :=
      specializes_withScott_iff.mpr (_root_.le_top : WithScott.ofScott y ≤ ⊤)
    obtain ⟨_, ⟨p, n, hwp, rfl⟩, hex⟩ := (irrWayBelow_iff.mp hwb) hEirr hElub htopSpec
    have hle : w ≤ ⟨p, (n : ℕ)⟩ := by
      have h := specializes_withScott_iff.mp hex
      change WithScott.ofScott x ≤ WithTop.some ⟨p, (n : ℕ)⟩ at h
      rw [hx] at h
      exact WithTop.coe_le_coe.mp h
    rw [Johnstone.le_iff] at hle
    rcases hle with ⟨h1, _⟩ | ⟨htop, _⟩
    · dsimp only at h1
      omega
    · exact WithTop.coe_ne_top htop

/-- `Topology.WithScott (WithTop Johnstone)` ($\Sigma\mathbb{J}^*$) is $\mathcal{I}$-stable. -/
theorem isIStable_withScott_withTop_johnstone : IsIStable (WithScott (WithTop Johnstone)) :=
  isIStable_of_not_irrWayBelow not_irrWayBelow_withScott_withTop_johnstone

/-- `Topology.WithScott (WithTop Johnstone)` ($\Sigma\mathbb{J}^*$) is not
$\mathcal{I}$-continuous. -/
theorem not_isIContinuous_withScott_withTop_johnstone :
    ¬ IsIContinuous (WithScott (WithTop Johnstone)) :=
  not_isIContinuous_of_not_irrWayBelow (WithScott.toScott (⊤ : WithTop Johnstone))
    not_irrWayBelow_withScott_withTop_johnstone

/-- On `WithTop Johnstone` ($\mathbb{J}^*$), the Alexandroff upper-set topology is strictly finer
than the Scott topology
(`Topology.upperSet (WithTop Johnstone) < Topology.scott (WithTop Johnstone) Set.univ`, i.e.,
$\sigma(\mathbb{J}^*) \subsetneq \alpha(\mathbb{J}^*)$). -/
theorem upperSet_lt_scott_withTop_johnstone :
    Topology.upperSet (WithTop Johnstone) < Topology.scott (WithTop Johnstone) univ := by
  refine lt_of_le_of_ne (upperSet_le_scott_univ (WithTop Johnstone)) fun heq ↦ ?_
  let a : WithTop Johnstone := WithTop.some ⟨0, ⊤⟩
  have hopen_upperSet : IsOpen[Topology.upperSet (WithTop Johnstone)] (Ici a) :=
    isOpen_upperSet_iff.mpr (IsUpperSet.Ici a)
  have hopen_scott : IsOpen[Topology.scott (WithTop Johnstone) univ] (Ici a) :=
    heq ▸ hopen_upperSet
  have hinacc : DirSupInacc (Ici a) := (isOpen_scott_iff.mp hopen_scott).2
  let C : Set (WithTop Johnstone) :=
    (WithTop.some : Johnstone → WithTop Johnstone) '' {z : Johnstone | ∃ n : ℕ, z = ⟨0, (n : ℕ)⟩}
  have hCne : C.Nonempty := ⟨WithTop.some ⟨0, (0 : ℕ)⟩, ⟨0, (0 : ℕ)⟩, ⟨0, rfl⟩, rfl⟩
  have hCdir : DirectedOn (· ≤ ·) C := by
    rintro _ ⟨_, ⟨n₁, rfl⟩, rfl⟩ _ ⟨_, ⟨n₂, rfl⟩, rfl⟩
    exact ⟨WithTop.some ⟨0, (max n₁ n₂ : ℕ)⟩, ⟨⟨0, (max n₁ n₂ : ℕ)⟩, ⟨max n₁ n₂, rfl⟩, rfl⟩,
      WithTop.coe_le_coe.mpr (Or.inl ⟨rfl, WithTop.coe_le_coe.mpr (le_max_left n₁ n₂)⟩),
      WithTop.coe_le_coe.mpr (Or.inl ⟨rfl, WithTop.coe_le_coe.mpr (le_max_right n₁ n₂)⟩)⟩
  have hClub : IsLUB C a := isLUB_image_some_withTop (Johnstone.isLUB_column 0)
  obtain ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, hle⟩ := hinacc hCne hCdir hClub (mem_Ici.mpr le_rfl)
  have hle' : (⟨0, ⊤⟩ : Johnstone) ≤ ⟨0, (n : ℕ)⟩ := WithTop.coe_le_coe.mp hle
  rw [Johnstone.le_iff] at hle'
  rcases hle' with ⟨_, h2⟩ | ⟨htop, _⟩
  · dsimp only at h2
    rw [_root_.top_le_iff] at h2
    exact WithTop.coe_ne_top h2
  · exact WithTop.coe_ne_top htop

/-- On `WithTop Johnstone` ($\mathbb{J}^*$), the Scott topology is strictly finer than the upper
topology (`Topology.scott (WithTop Johnstone) Set.univ < Topology.upper (WithTop Johnstone)`, i.e.,
$\nu(\mathbb{J}^*) \subsetneq \sigma(\mathbb{J}^*)$). -/
theorem scott_lt_upper_withTop_johnstone :
    Topology.scott (WithTop Johnstone) univ < Topology.upper (WithTop Johnstone) := by
  refine lt_of_le_of_ne (scott_univ_le_upper (WithTop Johnstone)) fun heq ↦ ?_
  have hcompl :
      ({(⊤ : WithTop Johnstone)} : Set (WithTop Johnstone))ᶜ =
        range (WithTop.some : Johnstone → WithTop Johnstone) := by
    ext x
    cases x with
    | top =>
      simp only [mem_compl_iff, mem_singleton_iff, not_true_eq_false, mem_range, false_iff,
        not_exists]
      intro w
      exact WithTop.coe_ne_top
    | coe w =>
      simp only [mem_compl_iff, mem_singleton_iff, WithTop.coe_ne_top, not_false_eq_true,
        mem_range, true_iff]
      exact ⟨w, rfl⟩
  have hUscott :
      IsOpen[Topology.scott (WithTop Johnstone) univ] ({(⊤ : WithTop Johnstone)} :
        Set (WithTop Johnstone)) := by
    let _ : TopologicalSpace (WithTop Johnstone) := Topology.scott (WithTop Johnstone) univ
    rw [← isClosed_compl_iff, hcompl]
    exact isClosed_range_some_withScott_withTop_johnstone
  have hUupper :
      IsOpen[Topology.upper (WithTop Johnstone)] ({(⊤ : WithTop Johnstone)} :
        Set (WithTop Johnstone)) := heq ▸ hUscott
  let _ : TopologicalSpace (WithTop Johnstone) := Topology.upper (WithTop Johnstone)
  have : Topology.IsUpper (WithTop Johnstone) := ⟨rfl⟩
  obtain ⟨B, ⟨t, htfin, rfl⟩, htopB, hBU⟩ :=
    Topology.IsUpper.isTopologicalBasis.isOpen_iff.mp hUupper (⊤ : WithTop Johnstone)
      (mem_singleton _)
  let M : ℕ :=
    (htfin.toFinset.image fun z : WithTop Johnstone ↦
      match z with
      | WithTop.some w => w.fst
      | ⊤ => 0).sup id + 1
  have hyB : WithTop.some (⟨M, ⊤⟩ : Johnstone) ∈ (lowerClosure t : Set (WithTop Johnstone))ᶜ := by
    intro hmem
    obtain ⟨a, hat, hle⟩ := hmem
    cases a with
    | top => exact htopB ⟨⊤, hat, le_rfl⟩
    | coe w =>
      have hw_lt : w.fst < M := by
        have hmem_img :
            w.fst ∈ htfin.toFinset.image (fun z : WithTop Johnstone ↦
              match z with
              | WithTop.some v => v.fst
              | ⊤ => 0) :=
          Finset.mem_image.mpr ⟨WithTop.some w, htfin.mem_toFinset.mpr hat, rfl⟩
        have hle_sup : w.fst ≤ (htfin.toFinset.image fun z : WithTop Johnstone ↦
            match z with
            | WithTop.some v => v.fst
            | ⊤ => 0).sup id := Finset.le_sup (f := id) hmem_img
        omega
      have hle' : (⟨M, ⊤⟩ : Johnstone) ≤ w := WithTop.coe_le_coe.mp hle
      rw [Johnstone.le_iff] at hle'
      rcases hle' with ⟨h1, _⟩ | ⟨_, h2⟩
      · dsimp only at h1
        omega
      · dsimp only at h2
        rw [_root_.top_le_iff] at h2
        exact WithTop.coe_ne_top h2
  exact WithTop.coe_ne_top (mem_singleton_iff.mp (hBU hyB))

/-- Parity and order-topology classification for $\Sigma\mathbb{J}^* = \mathrm{WithScott}\
(\mathrm{WithTop}\ \mathrm{Johnstone})$: parity `(+ - - -)` and
$\nu(\mathbb{J}^*) \subsetneq \sigma(\mathbb{J}^*) \subsetneq \alpha(\mathbb{J}^*)$. -/
theorem withScott_withTop_johnstone_table1 :
    IsIStable (WithScott (WithTop Johnstone)) ∧
      ¬ IsIContinuous (WithScott (WithTop Johnstone)) ∧
      ¬ IsSupSober (WithScott (WithTop Johnstone)) ∧
      ¬ IsDISpace (WithScott (WithTop Johnstone)) ∧
      Topology.upperSet (WithTop Johnstone) < Topology.scott (WithTop Johnstone) univ ∧
      Topology.scott (WithTop Johnstone) univ < Topology.upper (WithTop Johnstone) :=
  ⟨isIStable_withScott_withTop_johnstone, not_isIContinuous_withScott_withTop_johnstone,
    not_isSupSober_withScott_withTop_johnstone, not_isDISpace_withScott_withTop_johnstone,
    upperSet_lt_scott_withTop_johnstone, scott_lt_upper_withTop_johnstone⟩

end JohnstoneStarSpace

end Papers.arxiv_1710_03115
