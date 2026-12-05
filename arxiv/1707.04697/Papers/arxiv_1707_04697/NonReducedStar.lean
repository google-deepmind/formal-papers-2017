module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. J. Nikmehr, S. M. Hosseini, "More on the
   Annihilator-Ideal Graph of a Commutative Ring", arXiv:1707.04697v1,
   https://arxiv.org/abs/1707.04697. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Artinian.Defs
public import Mathlib.RingTheory.Nilpotent.Lemmas
public import Papers.arxiv_1707_04697.Defs

import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Papers.arxiv_1707_04697.GirthFour
import Papers.arxiv_1707_04697.NonReducedNilpotent
import Papers.arxiv_1707_04697.ReducedIdentical
import Papers.arxiv_1707_04697.ReducedInfiniteGirth

/-!
# Star Annihilating-Ideal Graphs, Indecomposability, and Artinian Rings

This module formalizes the star-graph completeness and Artinian-ring theorems for commutative rings
in Section 3 of Nikmehr and Hosseini, *More on the Annihilator-Ideal Graph of a Commutative Ring*
(`arXiv:1707.04697v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_1707_04697.isIndecomposableRing_of_not_isReduced_of_isStarGraph`:
  every non-reduced commutative ring whose annihilating-ideal graph $\mathbb{AG}(R)$ is a star
  graph is indecomposable.
- `Papers.arxiv_1707_04697.rema123_k11_center_counterexample`,
  `Papers.arxiv_1707_04697.starGraph_center_isAtom_of_three_le_card`,
  `Papers.arxiv_1707_04697.starGraph_center_isAtom_of_card_ne_two`,
  `Papers.arxiv_1707_04697.exists_starGraph_center_isAtom`,
  `Papers.arxiv_1707_04697.annihilator_starGraph_center_eq_zeroDivisors`,
  `Papers.arxiv_1707_04697.isZeroDivisorIdeal_of_starGraph_center_sq_eq_bot`,
  `Papers.arxiv_1707_04697.isZeroDivisorIdeal_of_not_isReduced_of_isStarGraph`:
  minimality and square-zero properties of star centers of $\mathbb{AG}(R)$ (together with the
  $K_{1, 1}$ witness on $\mathbb{Z}/8\mathbb{Z}$), and equality of the center's annihilator with
  $Z(R)$.
- `Papers.arxiv_1707_04697.isIndecomposableRing_of_isStarGraph_of_ne`,
  `Papers.arxiv_1707_04697.annihilatorIdealGraph_eq_top_of_isStarGraph_of_ne`,
  `Papers.arxiv_1707_04697`
  `.isIndecomposableRing_and_annihilatorIdealGraph_eq_top_of_isStarGraph_of_ne`,
  `Papers.arxiv_1707_04697.nilradical_eq_zeroDivisors_of_isStarGraph_of_ne`:
  if $A_I(R) \neq \mathbb{AG}(R)$ and $\mathbb{AG}(R)$ is a star graph, then $R$ is indecomposable,
  $A_I(R)$ is complete, and $\mathrm{Nil}(R) = Z(R)$.
- `Papers.arxiv_1707_04697.annihilatorIdealGraph_eq_top_of_isArtinianRing_of_isStarGraph`:
  if $R$ is an Artinian commutative ring and $\mathbb{AG}(R)$ is a star graph, then $A_I(R)$ is
  complete.

## Source correspondence

- Section 3 (`arXiv:1707.04697v1`, Theorem 29, Theorem 30, and Remark 31):
  - indecomposability and completeness of $A_I(R)$ when $A_I(R) \neq \mathbb{AG}(R)$ and
    $\mathbb{AG}(R)$ is a star graph (Theorem 29), and completeness of $A_I(R)$ for Artinian rings
    whose $\mathbb{AG}(R)$ is a star graph (Theorem 30);
  - Remark 31 asserts for every star graph $\mathbb{AG}(R)$ and center $I$ that $I$ is a minimal
    ideal of $R$ and, if $R$ is non-reduced, $I^2 = (0)$. When $\mathbb{AG}(R) \cong K_{1, 1}$
    ($\lvert\mathbb{A}(R)^*\rvert = 2$), both vertices are graph-theoretic centers of $K_{1, 1}$;
    for $R = \mathbb{Z}/8\mathbb{Z}$, the center $I = (2)$ satisfies $(4) \subsetneq (2)$ and
    $I^2 = (4) \neq (0)$ (`rema123_k11_center_counterexample`). The universal center property
    holds whenever $\lvert\mathbb{A}(R)^*\rvert \neq 2$ (`starGraph_center_isAtom_of_card_ne_two`,
    `starGraph_center_isAtom_of_three_le_card`), and a minimal square-zero center always exists
    for every star graph $\mathbb{AG}(R)$ (`exists_starGraph_center_isAtom`).
-/

@[expose] public section

universe u

namespace Papers.arxiv_1707_04697

section PrivateHelpers

private lemma ideal_mul_eq_bot_iff_le_ann {R : Type*} [CommRing R] (I J : Ideal R) :
    I * J = ⊥ ↔ I ≤ J.annihilator := by
  rw [eq_bot_iff, Ideal.mul_le]
  simp [IsConcreteLE.le_iff, Submodule.mem_annihilator, smul_eq_mul]

private lemma prod_mul_ideal {R S : Type*} [CommRing R] [CommRing S] (I₁ I₂ : Ideal R)
    (J₁ J₂ : Ideal S) :
    Ideal.prod I₁ J₁ * Ideal.prod I₂ J₂ = Ideal.prod (I₁ * I₂) (J₁ * J₂) := by
  rw [Ideal.ideal_prod_eq (Ideal.prod I₁ J₁ * Ideal.prod I₂ J₂), Ideal.map_mul, Ideal.map_mul,
    Ideal.map_fst_prod, Ideal.map_fst_prod, Ideal.map_snd_prod, Ideal.map_snd_prod]

private lemma exists_ne_pair_of_three_le_card {V : Type*} (h3 : 3 ≤ ENat.card V) (a b : V) :
    ∃ c : V, c ≠ a ∧ c ≠ b := by
  classical
  by_contra! hall
  let f : V → Bool := fun v ↦ decide (v = a)
  have hf : Function.Injective f := fun x y hxy ↦ by
    by_cases hx : x = a <;> by_cases hy : y = a
    · exact hx.trans hy.symm
    · simp [f, hx, hy] at hxy
    · simp [f, hx, hy] at hxy
    · exact (hall x hx).trans (hall y hy).symm
  have hle : ENat.card V ≤ 2 := by
    have h2 : ENat.card Bool = 2 := by rw [ENat.card_eq_coe_fintype_card]; rfl
    exact (ENat.card_le_card_of_injective hf).trans_eq h2
  exact absurd (h3.trans hle) (by decide)

private lemma exists_pair_univ_of_nontrivial_of_not_three_le_card {V : Type*} [Nontrivial V]
    (hnot3 : ¬ 3 ≤ ENat.card V) :
    ∃ u v : V, u ≠ v ∧ ∀ w : V, w = u ∨ w = v := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  refine ⟨u, v, huv, fun w ↦ ?_⟩
  by_contra! hne
  apply hnot3
  let f : Fin 3 → V
    | 0 => u
    | 1 => v
    | 2 => w
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f, huv.symm, hne.1.symm, hne.2.symm]
  have h3 : ENat.card (Fin 3) = 3 := by rw [ENat.card_eq_coe_fintype_card]; rfl
  exact h3.symm.trans_le (ENat.card_le_card_of_injective hf)

private lemma not_isStarGraph_prod_of_not_isReduced_left {R₁ R₂ : Type u} [CommRing R₁]
    [CommRing R₂] [Nontrivial R₁] [Nontrivial R₂] (hnr : ¬ IsReduced R₁) :
    ¬ IsStarGraph (annihilatingIdealGraph (R₁ × R₂)) := by
  rintro ⟨c, hc⟩
  obtain ⟨x, hx0, hx2⟩ := exists_ne_zero_sq_eq_zero_of_not_isReduced hnr
  let K₁ : Ideal R₁ := Ideal.span {x}
  have hK1_ne_bot : K₁ ≠ ⊥ := by simpa [K₁] using hx0
  have hK1_ne_top : K₁ ≠ ⊤ := fun htop ↦ by
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp ((Ideal.eq_top_iff_one K₁).mp htop)
    have h1 : (1 : R₁) = 0 := by
      calc (1 : R₁) = 1 * 1 := (mul_one 1).symm
        _ = (x * r) * (x * r) := by rw [← hr]
        _ = x ^ 2 * r ^ 2 := by ring
        _ = 0 := by rw [hx2, zero_mul]
    exact one_ne_zero h1
  have hK1_sq : K₁ * K₁ = ⊥ := by
    rw [Ideal.span_singleton_mul_span_singleton, ← sq, hx2, Ideal.span_singleton_zero]
  let A : Ideal (R₁ × R₂) := Ideal.prod (⊤ : Ideal R₁) (⊥ : Ideal R₂)
  let B : Ideal (R₁ × R₂) := Ideal.prod (⊥ : Ideal R₁) (⊤ : Ideal R₂)
  let C : Ideal (R₁ × R₂) := Ideal.prod K₁ (⊥ : Ideal R₂)
  let D : Ideal (R₁ × R₂) := Ideal.prod K₁ (⊤ : Ideal R₂)
  have hA0 : A ≠ ⊥ := fun h ↦ one_ne_zero (α := R₁) (by
    have hmem : ((1 : R₁), (0 : R₂)) ∈ (⊥ : Ideal (R₁ × R₂)) :=
      h ▸ ((Ideal.mem_prod (⊤ : Ideal R₁) (⊥ : Ideal R₂)).mpr ⟨Submodule.mem_top, Ideal.zero_mem _⟩)
    exact congrArg Prod.fst (Ideal.mem_bot.mp hmem))
  have hB0 : B ≠ ⊥ := fun h ↦ one_ne_zero (α := R₂) (by
    have hmem : ((0 : R₁), (1 : R₂)) ∈ (⊥ : Ideal (R₁ × R₂)) :=
      h ▸ ((Ideal.mem_prod (⊥ : Ideal R₁) (⊤ : Ideal R₂)).mpr ⟨Ideal.zero_mem _, Submodule.mem_top⟩)
    exact congrArg Prod.snd (Ideal.mem_bot.mp hmem))
  have hC0 : C ≠ ⊥ := fun h ↦ hx0 (by
    have hmem : (x, (0 : R₂)) ∈ (⊥ : Ideal (R₁ × R₂)) :=
      h ▸ ((Ideal.mem_prod K₁ (⊥ : Ideal R₂)).mpr
        ⟨Ideal.mem_span_singleton_self x, Ideal.zero_mem _⟩)
    exact congrArg Prod.fst (Ideal.mem_bot.mp hmem))
  have hD0 : D ≠ ⊥ := fun h ↦ one_ne_zero (α := R₂) (by
    have hmem : ((0 : R₁), (1 : R₂)) ∈ (⊥ : Ideal (R₁ × R₂)) :=
      h ▸ ((Ideal.mem_prod K₁ (⊤ : Ideal R₂)).mpr ⟨K₁.zero_mem, Submodule.mem_top⟩)
    exact congrArg Prod.snd (Ideal.mem_bot.mp hmem))
  have hAB : A * B = ⊥ := by
    rw [prod_mul_ideal, Ideal.top_mul, Ideal.bot_mul, Ideal.prod_bot_bot]
  have hCD : C * D = ⊥ := by
    rw [prod_mul_ideal, hK1_sq, Ideal.bot_mul, Ideal.prod_bot_bot]
  have hAann : A.annihilator ≠ ⊥ := fun h ↦ hB0 (eq_bot_iff.mpr
    (h ▸ (ideal_mul_eq_bot_iff_le_ann B A).mp (mul_comm A B ▸ hAB)))
  have hBann : B.annihilator ≠ ⊥ := fun h ↦ hA0 (eq_bot_iff.mpr
    (h ▸ (ideal_mul_eq_bot_iff_le_ann A B).mp hAB))
  have hCann : C.annihilator ≠ ⊥ := fun h ↦ hD0 (eq_bot_iff.mpr
    (h ▸ (ideal_mul_eq_bot_iff_le_ann D C).mp (mul_comm C D ▸ hCD)))
  have hDann : D.annihilator ≠ ⊥ := fun h ↦ hC0 (eq_bot_iff.mpr
    (h ▸ (ideal_mul_eq_bot_iff_le_ann C D).mp hCD))
  let Av : AnnihilatingIdealVertex (R₁ × R₂) := ⟨A, hA0, hAann⟩
  let Bv : AnnihilatingIdealVertex (R₁ × R₂) := ⟨B, hB0, hBann⟩
  let Cv : AnnihilatingIdealVertex (R₁ × R₂) := ⟨C, hC0, hCann⟩
  let Dv : AnnihilatingIdealVertex (R₁ × R₂) := ⟨D, hD0, hDann⟩
  have hne_AB : Av ≠ Bv := fun h ↦ top_ne_bot (α := Ideal R₁)
    (Ideal.prod_inj.mp (congrArg Subtype.val h)).1
  have hne_CD : Cv ≠ Dv := fun h ↦ bot_ne_top (α := Ideal R₂)
    (Ideal.prod_inj.mp (congrArg Subtype.val h)).2
  have hne_AC : Av ≠ Cv := fun h ↦ hK1_ne_top
    (Ideal.prod_inj.mp (congrArg Subtype.val h)).1.symm
  have hne_AD : Av ≠ Dv := fun h ↦ bot_ne_top (α := Ideal R₂)
    (Ideal.prod_inj.mp (congrArg Subtype.val h)).2
  have hne_BC : Bv ≠ Cv := fun h ↦ top_ne_bot (α := Ideal R₂)
    (Ideal.prod_inj.mp (congrArg Subtype.val h)).2
  have hne_BD : Bv ≠ Dv := fun h ↦ hK1_ne_bot
    (Ideal.prod_inj.mp (congrArg Subtype.val h)).1.symm
  have hadj_AB : (SimpleGraph.starGraph c).Adj Av Bv :=
    hc ▸ annihilatingIdealGraph_adj.mpr ⟨hne_AB, hAB⟩
  have hadj_CD : (SimpleGraph.starGraph c).Adj Cv Dv :=
    hc ▸ annihilatingIdealGraph_adj.mpr ⟨hne_CD, hCD⟩
  rcases (SimpleGraph.starGraph_adj.mp hadj_AB).2 with rfl | rfl <;>
    rcases (SimpleGraph.starGraph_adj.mp hadj_CD).2 with h1 | h1
  · exact hne_AC h1.symm
  · exact hne_AD h1.symm
  · exact hne_BC h1.symm
  · exact hne_BD h1.symm

private lemma exists_mul_eq_of_mem_mul_span_singleton {R : Type*} [CommRing R]
    {H : Ideal R} {x : R} (hx : x ∈ H * Ideal.span {x}) :
    ∃ h ∈ H, x = h * x := by
  have hle : H * Ideal.span {x} ≤ Submodule.span R {h * x | h ∈ H} := by
    rw [Ideal.mul_le]
    intro h hh y hy
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hy
    have hmul : h * (x * r) = (h * r) * x := by ring
    rw [hmul]
    exact Submodule.subset_span ⟨h * r, H.mul_mem_right r hh, rfl⟩
  refine Submodule.span_induction (p := fun y _ ↦ ∃ h ∈ H, y = h * x) ?_
    ⟨0, H.zero_mem, by simp⟩
    (fun u v _ _ ⟨h₁, hh₁, hu⟩ ⟨h₂, hh₂, hv⟩ ↦
      ⟨h₁ + h₂, H.add_mem hh₁ hh₂, by rw [add_mul, ← hu, ← hv]⟩)
    (fun r u _ ⟨h₁, hh₁, hu⟩ ↦
      ⟨r * h₁, H.mul_mem_left r hh₁, by rw [smul_eq_mul, mul_assoc, ← hu]⟩) (hle hx)
  rintro _ ⟨h, hh, rfl⟩
  exact ⟨h, hh, rfl⟩

private lemma exists_pow_eq_mul_pow_succ_of_isArtinianRing {R : Type*} [CommRing R]
    [IsArtinianRing R] (a : R) :
    ∃ n : ℕ, ∃ r : R, a ^ n = a ^ (n + 1) * r := by
  let f : ℕ →o (Ideal R)ᵒᵈ :=
    { toFun := fun n ↦ OrderDual.toDual (Ideal.span {a ^ n})
      monotone' := fun m n hmn ↦ by
        change Ideal.span {a ^ n} ≤ Ideal.span {a ^ m}
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
        rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_span_singleton,
          pow_add]
        exact ⟨a ^ k, rfl⟩ }
  obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes f
  have heq : Ideal.span {a ^ n} = Ideal.span {a ^ (n + 1)} :=
    OrderDual.ofDual_inj.mpr (hn (n + 1) (Nat.le_succ n))
  have hmem : a ^ n ∈ Ideal.span {a ^ (n + 1)} := heq ▸ Ideal.mem_span_singleton_self (a ^ n)
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hmem
  exact ⟨n, r, hr⟩

private lemma isField_of_isArtinianRing_of_isDomain (D : Type*) [CommRing D] [IsDomain D]
    [IsArtinianRing D] : IsField D := by
  refine ⟨exists_pair_ne D, mul_comm, fun {d} hd ↦ ?_⟩
  obtain ⟨n, r, hr⟩ := exists_pow_eq_mul_pow_succ_of_isArtinianRing d
  refine ⟨r, ?_⟩
  have hmul : d ^ n * (d * r - 1) = 0 := by
    calc d ^ n * (d * r - 1) = d ^ (n + 1) * r - d ^ n := by ring
      _ = 0 := by rw [← hr, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (pow_ne_zero n hd))

private lemma isUnit_of_not_mem_zeroDivisors_of_isArtinianRing {R : Type*} [CommRing R]
    [IsArtinianRing R] {a : R} (ha : a ∉ zeroDivisors R) : IsUnit a := by
  have hpow_reg : ∀ k : ℕ, ∀ y : R, a ^ k * y = 0 → y = 0 := by
    intro k
    induction k with
    | zero =>
      intro y hy
      simpa using hy
    | succ k ih =>
      intro y hy
      apply ih
      by_contra hne
      apply ha
      refine ⟨a ^ k * y, hne, ?_⟩
      calc a * (a ^ k * y) = a ^ (k + 1) * y := by ring
        _ = 0 := hy
  obtain ⟨n, r, hr⟩ := exists_pow_eq_mul_pow_succ_of_isArtinianRing a
  have hmul : a ^ n * (a * r - 1) = 0 := by
    calc a ^ n * (a * r - 1) = a ^ (n + 1) * r - a ^ n := by ring
      _ = 0 := by rw [← hr, sub_self]
  exact isUnit_iff_exists_inv.mpr ⟨r, sub_eq_zero.mp (hpow_reg n (a * r - 1) hmul)⟩

end PrivateHelpers

section IndecomposabilityAndStarCenter

/-- Every non-reduced commutative ring whose annihilating-ideal graph `𝔸𝔾(R)` is a star graph is
indecomposable. -/
theorem isIndecomposableRing_of_not_isReduced_of_isStarGraph {R : Type u} [CommRing R]
    (hnr : ¬ IsReduced R) (hstar : IsStarGraph (annihilatingIdealGraph R)) :
    IsIndecomposableRing R := by
  have hntR : Nontrivial R := nontrivial_of_not_isReduced hnr
  rw [isIndecomposableRing_iff_not_exists_ringEquiv_prod]
  rintro ⟨R₁, R₂, _, _, _, _, ⟨e⟩⟩
  have hstar_prod : IsStarGraph (annihilatingIdealGraph (R₁ × R₂)) :=
    (iso_isStarGraph_iff (ringEquivAnnihilatingIdealGraphIso e)).mp hstar
  have hnr_prod : ¬ IsReduced (R₁ × R₂) := fun hred ↦ hnr ⟨fun x ⟨n, hn⟩ ↦
    e.injective ((IsReduced.eq_zero (e x)
      ⟨n, by rw [← map_pow, hn, map_zero]⟩).trans (map_zero e).symm)⟩
  by_cases hnr1 : ¬ IsReduced R₁
  · exact not_isStarGraph_prod_of_not_isReduced_left hnr1 hstar_prod
  · push Not at hnr1
    have hnr2 : ¬ IsReduced R₂ := fun hred2 ↦ hnr_prod ⟨fun ⟨a, b⟩ ⟨n, hn⟩ ↦
      Prod.ext (IsReduced.eq_zero a ⟨n, congrArg Prod.fst hn⟩)
        (IsReduced.eq_zero b ⟨n, congrArg Prod.snd hn⟩)⟩
    have hstar_swap : IsStarGraph (annihilatingIdealGraph (R₂ × R₁)) :=
      (iso_isStarGraph_iff
        (ringEquivAnnihilatingIdealGraphIso (RingEquiv.prodComm (R := R₁) (S := R₂)))).mp hstar_prod
    exact not_isStarGraph_prod_of_not_isReduced_left hnr2 hstar_swap

/-- If `𝔸𝔾(R)` is a star graph with center `I` and at least `3` vertices, then `I` is a minimal
ideal of `R`, and if `R` is non-reduced then `I * I = ⊥`. -/
theorem starGraph_center_isAtom_of_three_le_card {R : Type u} [CommRing R]
    {I : AnnihilatingIdealVertex R}
    (hstar : annihilatingIdealGraph R = SimpleGraph.starGraph I)
    (h3 : 3 ≤ ENat.card (AnnihilatingIdealVertex R)) :
    IsAtom I.1 ∧ (¬ IsReduced R → I.1 * I.1 = ⊥) := by
  have hIatom : IsAtom I.1 := by
    refine ⟨I.2.1, fun K hKI ↦ ?_⟩
    by_contra hK0
    let Kv : AnnihilatingIdealVertex R := ⟨K, mem_nonzeroAnnihilatingIdeals_of_le hK0 hKI.le I.2⟩
    have hKv_ne : Kv ≠ I := fun h ↦ hKI.ne (congrArg Subtype.val h)
    obtain ⟨Y, hYI, hYK⟩ := exists_ne_pair_of_three_le_card h3 I Kv
    have hIY_adj : (annihilatingIdealGraph R).Adj I Y :=
      hstar.symm ▸ SimpleGraph.starGraph_adj.mpr ⟨hYI.symm, Or.inl rfl⟩
    have hKY_mul : K * Y.1 = ⊥ := eq_bot_iff.mpr
      ((Ideal.mul_mono_left hKI.le).trans (annihilatingIdealGraph_adj.mp hIY_adj).2.le)
    have hKY_adj : (SimpleGraph.starGraph I).Adj Kv Y :=
      hstar ▸ annihilatingIdealGraph_adj.mpr ⟨hYK.symm, hKY_mul⟩
    exact (SimpleGraph.starGraph_adj.mp hKY_adj).2.elim hKv_ne hYI
  refine ⟨hIatom, fun hnr ↦ ?_⟩
  by_contra hI2
  have hII : I.1 * I.1 = I.1 := (hIatom.le_iff_eq hI2).mp Ideal.mul_le_left
  obtain ⟨a, haI, ha0⟩ := (Submodule.ne_bot_iff _).mp I.2.1
  have hspa : Ideal.span {a} = I.1 :=
    (hIatom.le_iff_eq (by simpa using ha0)).mp
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr haI))
  have ha_sq : a ∈ Ideal.span {a * a} := by
    rw [← Ideal.span_singleton_mul_span_singleton, hspa, hII, ← hspa]
    exact Ideal.mem_span_singleton_self a
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp ha_sq
  let e : R := r * a
  have he : IsIdempotentElem e := by
    rw [IsIdempotentElem]
    calc (r * a) * (r * a) = r * (a * a * r) := by ring
      _ = r * a := by rw [← hr]
  have hspe : Ideal.span {e} = I.1 := by
    rw [← hspa]
    exact le_antisymm
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_span_singleton.mpr
        ⟨r, mul_comm r a⟩)))
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_span_singleton.mpr
        ⟨a, by calc a = a * a * r := hr
          _ = (r * a) * a := by ring⟩)))
  have he0 : e ≠ 0 := fun h ↦ I.2.1 (by rw [← hspe, h, Ideal.span_singleton_zero])
  have he1 : e ≠ 1 := fun h ↦ ne_top_of_mem_nonzeroAnnihilatingIdeals I.2
    (by rw [← hspe, h, Ideal.span_singleton_one])
  have hind : IsIndecomposableRing R :=
    isIndecomposableRing_of_not_isReduced_of_isStarGraph hnr ⟨I, hstar⟩
  exact (hind.2 e he).elim he0 he1

/-- If `𝔸𝔾(R)` is a star graph with center `I` and `|𝔸(R)*| ≠ 2` (covering both `|𝔸(R)*| = 1` and
`|𝔸(R)*| ≥ 3`), then `I` is a minimal ideal of `R`, and if `R` is non-reduced then `I * I = ⊥`. -/
theorem starGraph_center_isAtom_of_card_ne_two {R : Type u} [CommRing R]
    {I : AnnihilatingIdealVertex R}
    (hstar : annihilatingIdealGraph R = SimpleGraph.starGraph I)
    (hne2 : ENat.card (AnnihilatingIdealVertex R) ≠ 2) :
    IsAtom I.1 ∧ (¬ IsReduced R → I.1 * I.1 = ⊥) := by
  by_cases h3 : 3 ≤ ENat.card (AnnihilatingIdealVertex R)
  · exact starGraph_center_isAtom_of_three_le_card hstar h3
  · have hsub : Subsingleton (AnnihilatingIdealVertex R) := by
      by_contra hnot
      rw [not_subsingleton_iff_nontrivial] at hnot
      obtain ⟨U, V, hUV, huniv⟩ := exists_pair_univ_of_nontrivial_of_not_three_le_card h3
      apply hne2
      classical
      let e2 : AnnihilatingIdealVertex R ≃ Bool :=
        { toFun := fun X ↦ decide (X = U)
          invFun := fun b ↦ if b then U else V
          left_inv := fun X ↦ by rcases huniv X with rfl | rfl <;> simp [hUV.symm]
          right_inv := by rintro ⟨⟩ <;> simp [hUV.symm] }
      exact (ENat.card_congr e2).trans (by rw [ENat.card_eq_coe_fintype_card]; rfl)
    refine ⟨⟨I.2.1, fun K hKI ↦ ?_⟩, fun hnr ↦ ?_⟩
    · by_contra hK0
      let Kv : AnnihilatingIdealVertex R := ⟨K, mem_nonzeroAnnihilatingIdeals_of_le hK0 hKI.le I.2⟩
      exact hKI.ne (congrArg Subtype.val (Subsingleton.elim Kv I))
    · obtain ⟨x, hx0, hx2⟩ := exists_ne_zero_sq_eq_zero_of_not_isReduced hnr
      let Xv : AnnihilatingIdealVertex R := ⟨Ideal.span {x},
        span_singleton_mem_nonzeroAnnihilatingIdeals_iff.mpr ⟨hx0, x, hx0, by simpa [sq] using hx2⟩⟩
      have hXI : Xv.1 = I.1 := congrArg Subtype.val (Subsingleton.elim Xv I)
      rw [← hXI]
      change Ideal.span {x} * Ideal.span {x} = ⊥
      rw [Ideal.span_singleton_mul_span_singleton, ← sq, hx2, Ideal.span_singleton_zero]

private lemma zmod8_elem_cases (x : ZMod 8) :
    x = 0 ∨ x * x = 1 ∨ x = 4 ∨ (x = 2 ∨ x = 6) := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  · exact Or.inr (Or.inl (by decide))

private lemma zmod8_not_mem_span_four : ¬ ((4 : ZMod 8) ∣ 2) := by
  rintro ⟨r, hr⟩
  fin_cases r <;> revert hr <;> decide

/-- Counterexample on `ZMod 8` showing that in the two-vertex star case `𝔸𝔾(R) ≃g K_{1, 1}`
(`|𝔸(R)*| = 2`), not every graph-theoretic center `I` of `𝔸𝔾(R)` is a minimal ideal with
`I * I = ⊥`: `I = (2)` satisfies `annihilatingIdealGraph (ZMod 8) = SimpleGraph.starGraph I`, yet
`(4) < (2)` (`¬ IsAtom I.1`) and `I * I = (4) ≠ ⊥`. -/
theorem rema123_k11_center_counterexample :
    ¬ IsReduced (ZMod 8) ∧
      ENat.card (AnnihilatingIdealVertex (ZMod 8)) = 2 ∧
      IsStarGraph (annihilatingIdealGraph (ZMod 8)) ∧
      ∃ I : AnnihilatingIdealVertex (ZMod 8),
        I.1 = Ideal.span {(2 : ZMod 8)} ∧
        annihilatingIdealGraph (ZMod 8) = SimpleGraph.starGraph I ∧
        ¬ IsAtom I.1 ∧
        I.1 * I.1 ≠ ⊥ := by
  have h2_ne0 : (2 : ZMod 8) ≠ 0 := by decide
  have h4_ne0 : (4 : ZMod 8) ≠ 0 := by decide
  have h24_mul : (2 : ZMod 8) * 4 = 0 := by decide
  have h44_mul : (4 : ZMod 8) ^ 2 = 0 := by decide
  have h22_eq4 : (2 : ZMod 8) * 2 = 4 := by decide
  have h23_eq6 : (2 : ZMod 8) * 3 = 6 := by decide
  have h63_eq2 : (6 : ZMod 8) * 3 = 2 := by decide
  have hnr : ¬ IsReduced (ZMod 8) := fun hred ↦
    h4_ne0 (IsReduced.eq_zero (4 : ZMod 8) ⟨2, h44_mul⟩)
  let I₂ : Ideal (ZMod 8) := Ideal.span {(2 : ZMod 8)}
  let I₄ : Ideal (ZMod 8) := Ideal.span {(4 : ZMod 8)}
  have hI2_mem : I₂ ∈ nonzeroAnnihilatingIdeals (ZMod 8) :=
    span_singleton_mem_nonzeroAnnihilatingIdeals_iff.mpr ⟨h2_ne0, 4, h4_ne0, h24_mul⟩
  have hI4_mem : I₄ ∈ nonzeroAnnihilatingIdeals (ZMod 8) :=
    span_singleton_mem_nonzeroAnnihilatingIdeals_iff.mpr
      ⟨h4_ne0, 2, h2_ne0, mul_comm (2 : ZMod 8) 4 ▸ h24_mul⟩
  let v₂ : AnnihilatingIdealVertex (ZMod 8) := ⟨I₂, hI2_mem⟩
  let v₄ : AnnihilatingIdealVertex (ZMod 8) := ⟨I₄, hI4_mem⟩
  have hI4_le_I2 : I₄ ≤ I₂ := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_span_singleton]
    exact ⟨2, h22_eq4.symm⟩
  have hI2_ne_I4 : I₂ ≠ I₄ := fun heq ↦ by
    have hmem : (2 : ZMod 8) ∈ I₄ := heq ▸ Ideal.mem_span_singleton_self 2
    exact zmod8_not_mem_span_four (Ideal.mem_span_singleton.mp hmem)
  have hv_ne : v₂ ≠ v₄ := fun h ↦ hI2_ne_I4 (congrArg Subtype.val h)
  have huniv : ∀ w : AnnihilatingIdealVertex (ZMod 8), w = v₂ ∨ w = v₄ := by
    intro w
    have hw_top : w.1 ≠ ⊤ := ne_top_of_mem_nonzeroAnnihilatingIdeals w.2
    have hno_unit : ∀ x ∈ w.1, x * x ≠ 1 := fun x hx h1 ↦
      hw_top ((Ideal.eq_top_iff_one w.1).mpr (h1 ▸ w.1.mul_mem_left x hx))
    by_cases h2w : (2 : ZMod 8) ∈ w.1 ∨ (6 : ZMod 8) ∈ w.1
    · left
      have h2_mem : (2 : ZMod 8) ∈ w.1 := by
        rcases h2w with h2 | h6
        · exact h2
        · exact h63_eq2 ▸ w.1.mul_mem_right 3 h6
      apply Subtype.ext
      apply le_antisymm
      · intro x hx
        rcases zmod8_elem_cases x with rfl | hunit | rfl | (rfl | rfl)
        · exact I₂.zero_mem
        · exact absurd hunit (hno_unit x hx)
        · exact hI4_le_I2 (Ideal.mem_span_singleton_self 4)
        · exact Ideal.mem_span_singleton_self 2
        · exact Ideal.mem_span_singleton.mpr ⟨3, h23_eq6.symm⟩
      · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h2_mem)
    · right
      push Not at h2w
      obtain ⟨x₀, hx₀, hx₀0⟩ := (Submodule.ne_bot_iff _).mp w.2.1
      have h4_mem : (4 : ZMod 8) ∈ w.1 := by
        rcases zmod8_elem_cases x₀ with rfl | hunit | rfl | (rfl | rfl)
        · exact absurd rfl hx₀0
        · exact absurd hunit (hno_unit x₀ hx₀)
        · exact hx₀
        · exact absurd hx₀ h2w.1
        · exact absurd hx₀ h2w.2
      apply Subtype.ext
      apply le_antisymm
      · intro x hx
        rcases zmod8_elem_cases x with rfl | hunit | rfl | (rfl | rfl)
        · exact I₄.zero_mem
        · exact absurd hunit (hno_unit x hx)
        · exact Ideal.mem_span_singleton_self 4
        · exact absurd hx h2w.1
        · exact absurd hx h2w.2
      · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h4_mem)
  have hstar_v2 : annihilatingIdealGraph (ZMod 8) = SimpleGraph.starGraph v₂ := by
    ext A B
    rw [annihilatingIdealGraph_adj, SimpleGraph.starGraph_adj]
    refine and_congr_right fun hAB ↦ ?_
    rcases huniv A with rfl | rfl <;> rcases huniv B with rfl | rfl
    · exact absurd rfl hAB
    · simp only [true_or, iff_true]
      change I₂ * I₄ = ⊥
      rw [Ideal.span_singleton_mul_span_singleton, h24_mul, Ideal.span_singleton_zero]
    · simp only [or_true, iff_true]
      change I₄ * I₂ = ⊥
      rw [Ideal.span_singleton_mul_span_singleton, mul_comm, h24_mul, Ideal.span_singleton_zero]
    · exact absurd rfl hAB
  have hcard2 : ENat.card (AnnihilatingIdealVertex (ZMod 8)) = 2 := by
    classical
    let e2 : AnnihilatingIdealVertex (ZMod 8) ≃ Bool :=
      { toFun := fun w ↦ decide (w = v₂)
        invFun := fun b ↦ if b then v₂ else v₄
        left_inv := fun w ↦ by rcases huniv w with rfl | rfl <;> simp [hv_ne.symm]
        right_inv := by rintro ⟨⟩ <;> simp [hv_ne.symm] }
    exact (ENat.card_congr e2).trans (by rw [ENat.card_eq_coe_fintype_card]; rfl)
  have hnatom : ¬ IsAtom v₂.1 := fun hatom ↦
    hI4_mem.1 (hatom.2 I₄ (lt_of_le_of_ne hI4_le_I2 hI2_ne_I4.symm))
  have hsq_ne : v₂.1 * v₂.1 ≠ ⊥ := by
    change I₂ * I₂ ≠ ⊥
    rw [Ideal.span_singleton_mul_span_singleton, h22_eq4]
    exact hI4_mem.1
  exact ⟨hnr, hcard2, ⟨v₂, hstar_v2⟩, v₂, rfl, hstar_v2, hnatom, hsq_ne⟩

/-- Whenever `𝔸𝔾(R)` is a star graph, it admits a center `I` that is a minimal ideal of `R` and
satisfies `I * I = ⊥` whenever `R` is non-reduced. -/
theorem exists_starGraph_center_isAtom {R : Type u} [CommRing R]
    (hstar : IsStarGraph (annihilatingIdealGraph R)) :
    ∃ I : AnnihilatingIdealVertex R,
      annihilatingIdealGraph R = SimpleGraph.starGraph I ∧
      IsAtom I.1 ∧ (¬ IsReduced R → I.1 * I.1 = ⊥) := by
  by_cases hcard2 : ENat.card (AnnihilatingIdealVertex R) = 2
  · obtain ⟨c, hc⟩ := hstar
    have hnot3 : ¬ 3 ≤ ENat.card (AnnihilatingIdealVertex R) := by rw [hcard2]; decide
    have hnt : Nontrivial (AnnihilatingIdealVertex R) := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      have hle1 : ENat.card (AnnihilatingIdealVertex R) ≤ 1 := by
        let f : AnnihilatingIdealVertex R → Unit := fun _ ↦ ()
        have hf : Function.Injective f := fun _ _ _ ↦ Subsingleton.elim _ _
        have h1 : ENat.card Unit = 1 := by rw [ENat.card_eq_coe_fintype_card]; rfl
        exact (ENat.card_le_card_of_injective hf).trans_eq h1
      rw [hcard2] at hle1
      exact absurd hle1 (by decide)
    obtain ⟨U, V, hUV, huniv⟩ := exists_pair_univ_of_nontrivial_of_not_three_le_card hnot3
    have hstar_of : ∀ X : AnnihilatingIdealVertex R,
        annihilatingIdealGraph R = SimpleGraph.starGraph X := by
      intro X
      rw [hc]
      ext A B
      rw [SimpleGraph.starGraph_adj, SimpleGraph.starGraph_adj]
      refine and_congr_right fun hAB ↦ ?_
      rcases huniv c with rfl | rfl <;> rcases huniv X with rfl | rfl <;>
        rcases huniv A with rfl | rfl <;> rcases huniv B with rfl | rfl <;>
        simp_all
    have hUV_mul : U.1 * V.1 = ⊥ :=
      (annihilatingIdealGraph_adj.mp ((hstar_of U).symm ▸
        SimpleGraph.starGraph_adj.mpr ⟨hUV, Or.inl rfl⟩)).2
    by_cases hUatom : IsAtom U.1
    · by_cases hVatom : IsAtom V.1
      · by_cases hnr : ¬ IsReduced R
        · obtain ⟨x, hx0, hx2⟩ := exists_ne_zero_sq_eq_zero_of_not_isReduced hnr
          have hxmem : Ideal.span {x} ∈ nonzeroAnnihilatingIdeals R :=
            span_singleton_mem_nonzeroAnnihilatingIdeals_iff.mpr
              ⟨hx0, x, hx0, by simpa [sq] using hx2⟩
          let Xv : AnnihilatingIdealVertex R := ⟨Ideal.span {x}, hxmem⟩
          have hX2 : Xv.1 * Xv.1 = ⊥ := by
            change Ideal.span {x} * Ideal.span {x} = ⊥
            rw [Ideal.span_singleton_mul_span_singleton, ← sq, hx2, Ideal.span_singleton_zero]
          rcases huniv Xv with hXU | hXV
          · exact ⟨U, hstar_of U, hUatom, fun _ ↦ hXU ▸ hX2⟩
          · exact ⟨V, hstar_of V, hVatom, fun _ ↦ hXV ▸ hX2⟩
        · exact ⟨U, hstar_of U, hUatom, fun h ↦ absurd h hnr⟩
      · have hlt : ∃ K : Ideal R, K < V.1 ∧ K ≠ ⊥ := by
          by_contra! hall
          exact hVatom ⟨V.2.1, hall⟩
        obtain ⟨K, hKV, hK0⟩ := hlt
        let Kv : AnnihilatingIdealVertex R :=
          ⟨K, mem_nonzeroAnnihilatingIdeals_of_le hK0 hKV.le V.2⟩
        have hKU : Kv = U := (huniv Kv).resolve_right (fun h ↦ hKV.ne (congrArg Subtype.val h))
        have hUV_lt : U.1 < V.1 := congrArg Subtype.val hKU ▸ hKV
        have hU2 : U.1 * U.1 = ⊥ := eq_bot_iff.mpr
          ((Ideal.mul_mono_right hUV_lt.le).trans hUV_mul.le)
        exact ⟨U, hstar_of U, hUatom, fun _ ↦ hU2⟩
    · have hlt : ∃ K : Ideal R, K < U.1 ∧ K ≠ ⊥ := by
        by_contra! hall
        exact hUatom ⟨U.2.1, hall⟩
      obtain ⟨K, hKU, hK0⟩ := hlt
      let Kv : AnnihilatingIdealVertex R :=
        ⟨K, mem_nonzeroAnnihilatingIdeals_of_le hK0 hKU.le U.2⟩
      have hKV : Kv = V := (huniv Kv).resolve_left (fun h ↦ hKU.ne (congrArg Subtype.val h))
      have hVU_lt : V.1 < U.1 := congrArg Subtype.val hKV ▸ hKU
      have hVatom : IsAtom V.1 := by
        refine ⟨V.2.1, fun L hLV ↦ ?_⟩
        by_contra hL0
        let Lv : AnnihilatingIdealVertex R :=
          ⟨L, mem_nonzeroAnnihilatingIdeals_of_le hL0 hLV.le V.2⟩
        rcases huniv Lv with hLU | hLV'
        · exact (hLV.trans hVU_lt).ne (congrArg Subtype.val hLU)
        · exact hLV.ne (congrArg Subtype.val hLV')
      have hV2 : V.1 * V.1 = ⊥ := eq_bot_iff.mpr
        ((Ideal.mul_mono_left hVU_lt.le).trans hUV_mul.le)
      exact ⟨V, hstar_of V, hVatom, fun _ ↦ hV2⟩
  · obtain ⟨I, hIstar⟩ := hstar
    obtain ⟨hIatom, hI2⟩ := starGraph_center_isAtom_of_card_ne_two hIstar hcard2
    exact ⟨I, hIstar, hIatom, hI2⟩

/-- If `𝔸𝔾(R)` is a star graph with center `I` satisfying `I * I = ⊥`, then `Ann_R(I) = Z(R)`. -/
theorem annihilator_starGraph_center_eq_zeroDivisors {R : Type*} [CommRing R]
    {I : AnnihilatingIdealVertex R}
    (hstar : annihilatingIdealGraph R = SimpleGraph.starGraph I)
    (hI2 : I.1 * I.1 = ⊥) :
    (I.1.annihilator : Set R) = zeroDivisors R := by
  ext r
  constructor
  · intro hr
    obtain ⟨a, haI, ha0⟩ := (Submodule.ne_bot_iff _).mp I.2.1
    rw [SetLike.mem_coe, Submodule.mem_annihilator] at hr
    exact ⟨a, ha0, by simpa [smul_eq_mul] using hr a haI⟩
  · intro hr
    rw [SetLike.mem_coe]
    by_cases hr0 : r = 0
    · exact hr0 ▸ I.1.annihilator.zero_mem
    · let Rv : AnnihilatingIdealVertex R :=
        ⟨Ideal.span {r}, span_singleton_mem_nonzeroAnnihilatingIdeals_of_mem_zeroDivisors hr0 hr⟩
      have hmul : Rv.1 * I.1 = ⊥ := by
        by_cases hRI : Rv = I
        · rw [hRI]; exact hI2
        · have hadj : (annihilatingIdealGraph R).Adj Rv I :=
            hstar.symm ▸ SimpleGraph.starGraph_adj.mpr ⟨hRI, Or.inr rfl⟩
          exact (annihilatingIdealGraph_adj.mp hadj).2
      exact ((ideal_mul_eq_bot_iff_le_ann Rv.1 I.1).mp hmul) (Ideal.mem_span_singleton_self r)

/-- If `𝔸𝔾(R)` is a star graph with center `I` satisfying `I * I = ⊥`, then `Z(R)` is an ideal. -/
theorem isZeroDivisorIdeal_of_starGraph_center_sq_eq_bot {R : Type*} [CommRing R]
    {I : AnnihilatingIdealVertex R}
    (hstar : annihilatingIdealGraph R = SimpleGraph.starGraph I)
    (hI2 : I.1 * I.1 = ⊥) :
    IsZeroDivisorIdeal R :=
  ⟨I.1.annihilator, annihilator_starGraph_center_eq_zeroDivisors hstar hI2⟩

/-- If `R` is non-reduced and `𝔸𝔾(R)` is a star graph, then `Z(R)` is an ideal of `R`. -/
theorem isZeroDivisorIdeal_of_not_isReduced_of_isStarGraph {R : Type u} [CommRing R]
    (hnr : ¬ IsReduced R) (hstar : IsStarGraph (annihilatingIdealGraph R)) :
    IsZeroDivisorIdeal R := by
  obtain ⟨I, hIstar, _, hI2⟩ := exists_starGraph_center_isAtom hstar
  exact isZeroDivisorIdeal_of_starGraph_center_sq_eq_bot hIstar (hI2 hnr)

end IndecomposabilityAndStarCenter

section StarGraphCompleteness

private lemma not_isReduced_of_isStarGraph_of_ne {R : Type u} [CommRing R]
    (hne : annihilatorIdealGraph R ≠ annihilatingIdealGraph R)
    (hstar : IsStarGraph (annihilatingIdealGraph R)) : ¬ IsReduced R := by
  intro hred
  have ⟨v₀, _⟩ := hstar
  obtain ⟨a, _, ha0⟩ := (Submodule.ne_bot_iff _).mp v₀.2.1
  have hntR : Nontrivial R := ⟨⟨a, 0, ha0⟩⟩
  have hnd : ¬ IsDomain R := fun hdom ↦ (instIsEmptyAnnihilatingIdealVertex (R := R)).false v₀
  have htop : (annihilatingIdealGraph R).egirth = ⊤ := isStarGraph_egirth_eq_top hstar
  have h32 := (annihilatorIdealGraph_egirth_eq_top_tfae_of_isReduced hnd (R := R)).out 3 2
  exact hne (h32.mp htop).1

/-- If `A_I(R) ≠ 𝔸𝔾(R)` and `𝔸𝔾(R)` is a star graph, then `R` is indecomposable. -/
theorem isIndecomposableRing_of_isStarGraph_of_ne {R : Type u} [CommRing R]
    (hne : annihilatorIdealGraph R ≠ annihilatingIdealGraph R)
    (hstar : IsStarGraph (annihilatingIdealGraph R)) :
    IsIndecomposableRing R :=
  isIndecomposableRing_of_not_isReduced_of_isStarGraph
    (not_isReduced_of_isStarGraph_of_ne hne hstar) hstar

/-- If `A_I(R) ≠ 𝔸𝔾(R)` and `𝔸𝔾(R)` is a star graph, then `A_I(R)` is a complete graph. -/
theorem annihilatorIdealGraph_eq_top_of_isStarGraph_of_ne {R : Type u} [CommRing R]
    (hne : annihilatorIdealGraph R ≠ annihilatingIdealGraph R)
    (hstar : IsStarGraph (annihilatingIdealGraph R)) :
    annihilatorIdealGraph R = ⊤ := by
  have hnr : ¬ IsReduced R := not_isReduced_of_isStarGraph_of_ne hne hstar
  obtain ⟨I, hIstar⟩ := hstar
  have hntV : Nontrivial (AnnihilatingIdealVertex R) := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    refine hne ?_
    ext A B
    exact ⟨fun h ↦ absurd (Subsingleton.elim A B) h.ne,
      fun h ↦ absurd (Subsingleton.elim A B) h.ne⟩
  have h3 : 3 ≤ ENat.card (AnnihilatingIdealVertex R) := by
    by_contra hnot3
    obtain ⟨U, V, _, huniv⟩ := exists_pair_univ_of_nontrivial_of_not_three_le_card hnot3
    have hag_top : annihilatingIdealGraph R = ⊤ := by
      rw [hIstar]
      ext A B
      rw [SimpleGraph.starGraph_adj, SimpleGraph.top_adj]
      refine ⟨fun h ↦ h.1, fun hAB ↦ ⟨hAB, ?_⟩⟩
      rcases huniv I with rfl | rfl <;> rcases huniv A with rfl | rfl <;>
        rcases huniv B with rfl | rfl <;> simp_all
    have hai_top : annihilatorIdealGraph R = ⊤ :=
      top_unique (hag_top ▸ annihilatingIdealGraph_le_annihilatorIdealGraph)
    exact hne (hai_top.trans hag_top.symm)
  obtain ⟨hIatom, hI2_imp⟩ := starGraph_center_isAtom_of_three_le_card hIstar h3
  have hI2 : I.1 * I.1 = ⊥ := hI2_imp hnr
  have hIannZ : (I.1.annihilator : Set R) = zeroDivisors R :=
    annihilator_starGraph_center_eq_zeroDivisors hIstar hI2
  have hI_mul : ∀ X : AnnihilatingIdealVertex R, I.1 * X.1 = ⊥ := by
    intro X
    by_cases hXI : X = I
    · rw [hXI]; exact hI2
    · exact (annihilatingIdealGraph_adj.mp (hIstar.symm ▸
        SimpleGraph.starGraph_adj.mpr ⟨Ne.symm hXI, Or.inl rfl⟩)).2
  have hle_Iann : ∀ X : AnnihilatingIdealVertex R, X.1 ≤ I.1.annihilator := fun X ↦
    (ideal_mul_eq_bot_iff_le_ann X.1 I.1).mp (mul_comm I.1 X.1 ▸ hI_mul X)
  have hI_le_ann : ∀ X : AnnihilatingIdealVertex R, I.1 ≤ X.1.annihilator := fun X ↦
    (ideal_mul_eq_bot_iff_le_ann I.1 X.1).mp (hI_mul X)
  have hmul_ne_bot : ∀ {A B : AnnihilatingIdealVertex R}, A ≠ B → A ≠ I → B ≠ I →
      A.1 * B.1 ≠ ⊥ := fun hAB hAI hBI hbot ↦
    (SimpleGraph.starGraph_adj.mp
      (hIstar ▸ annihilatingIdealGraph_adj.mpr ⟨hAB, hbot⟩)).2.elim hAI hBI
  have hmul_eq_bot_cases : ∀ {Z U : AnnihilatingIdealVertex R}, U ≠ I → Z.1 * U.1 = ⊥ →
      Z = I ∨ Z = U := by
    intro Z U hUI hbot
    by_cases hZU : Z = U
    · exact Or.inr hZU
    · exact Or.inl ((SimpleGraph.starGraph_adj.mp
        (hIstar ▸ annihilatingIdealGraph_adj.mpr ⟨hZU, hbot⟩)).2.resolve_right hUI)
  have hann_of_sq_ne : ∀ {X : AnnihilatingIdealVertex R}, X ≠ I → X.1 * X.1 ≠ ⊥ →
      X.1.annihilator = I.1 := by
    intro X hXI hX2
    let Xa : AnnihilatingIdealVertex R :=
      ⟨X.1.annihilator, annihilator_mem_nonzeroAnnihilatingIdeals X.2⟩
    have hXaX : Xa.1 * X.1 = ⊥ := (ideal_mul_eq_bot_iff_le_ann Xa.1 X.1).mpr le_rfl
    have hne_XaX : Xa ≠ X := fun h ↦ hX2 (by
      have h1 : Xa.1 = X.1 := congrArg Subtype.val h
      simpa [h1] using hXaX)
    exact congrArg Subtype.val ((hmul_eq_bot_cases hXI hXaX).resolve_right hne_XaX)
  have hann_of_sq_eq : ∀ {X : AnnihilatingIdealVertex R}, X ≠ I → X.1 * X.1 = ⊥ →
      X.1.annihilator = X.1 := by
    intro X hXI hX2
    let Xa : AnnihilatingIdealVertex R :=
      ⟨X.1.annihilator, annihilator_mem_nonzeroAnnihilatingIdeals X.2⟩
    have hXaX : Xa.1 * X.1 = ⊥ := (ideal_mul_eq_bot_iff_le_ann Xa.1 X.1).mpr le_rfl
    have hne_XaI : Xa ≠ I := fun h ↦ hXI (Subtype.ext ((hIatom.le_iff_eq X.2.1).mp
      (congrArg Subtype.val h ▸ (ideal_mul_eq_bot_iff_le_ann X.1 X.1).mp hX2)))
    exact congrArg Subtype.val ((hmul_eq_bot_cases hXI hXaX).resolve_left hne_XaI)
  have hadj_of_mul_eq_I : ∀ {A B : AnnihilatingIdealVertex R}, A ≠ B → A.1 * B.1 = I.1 →
      (annihilatorIdealGraph R).Adj A B := by
    intro A B hAB hmul
    by_contra hnadj
    rcases (not_annihilatorIdealGraph_adj_iff hAB).mp hnadj with hA | hB
    · have hBA : B.1 * A.1 = ⊥ := (ideal_mul_eq_bot_iff_le_ann B.1 A.1).mpr
        (by rw [← hA, hmul]; exact hle_Iann B)
      exact I.2.1 (by rw [← hmul, mul_comm, hBA])
    · have hAB' : A.1 * B.1 = ⊥ := (ideal_mul_eq_bot_iff_le_ann A.1 B.1).mpr
        (by rw [← hB, hmul]; exact hle_Iann A)
      exact I.2.1 (by rw [← hmul, hAB'])
  ext A B
  rw [SimpleGraph.top_adj]
  refine ⟨fun h ↦ h.ne, fun hAB ↦ ?_⟩
  by_cases hAI : A = I
  · exact annihilatorIdealGraph_adj_of_annihilatingIdealGraph_adj
      (hIstar.symm ▸ SimpleGraph.starGraph_adj.mpr ⟨hAB, Or.inl hAI⟩)
  by_cases hBI : B = I
  · exact annihilatorIdealGraph_adj_of_annihilatingIdealGraph_adj
      (hIstar.symm ▸ SimpleGraph.starGraph_adj.mpr ⟨hAB, Or.inr hBI⟩)
  by_cases hex_sq : ∃ J : AnnihilatingIdealVertex R, J ≠ I ∧ J.1 * J.1 = ⊥
  · have hmul_of_sq_eq : ∀ {J H : AnnihilatingIdealVertex R},
        J ≠ I → J.1 * J.1 = ⊥ → H ≠ I → H ≠ J → J.1 * H.1 = I.1 := by
      intro J H hJI hJ2 hHI hHJ
      have hJann : J.1.annihilator = J.1 := hann_of_sq_eq hJI hJ2
      have hI_le_J : I.1 ≤ J.1 := hJann ▸ hI_le_ann J
      have hnot_J_le_I : ¬ J.1 ≤ I.1 := fun hle ↦ hJI (Subtype.ext (le_antisymm hle hI_le_J))
      obtain ⟨x, hxJ, hxI⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_J_le_I
      have hx0 : x ≠ 0 := fun h ↦ hxI (h ▸ I.1.zero_mem)
      let Xv : AnnihilatingIdealVertex R :=
        ⟨Ideal.span {x}, mem_nonzeroAnnihilatingIdeals_of_le (by simpa using hx0)
          (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxJ)) J.2⟩
      have hXvJ : Xv.1 * J.1 = ⊥ := eq_bot_iff.mpr
        ((Ideal.mul_mono_left (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxJ))).trans hJ2.le)
      have hXv_ne_I : Xv ≠ I := fun h ↦
        hxI (congrArg Subtype.val h ▸ Ideal.mem_span_singleton_self x)
      have hspanx : Ideal.span {x} = J.1 :=
        congrArg Subtype.val ((hmul_eq_bot_cases hJI hXvJ).resolve_left hXv_ne_I)
      have hJH_ne : J.1 * H.1 ≠ ⊥ := hmul_ne_bot hHJ.symm hJI hHI
      let JH : AnnihilatingIdealVertex R :=
        ⟨J.1 * H.1, mul_mem_nonzeroAnnihilatingIdeals H.1 J.2 hJH_ne⟩
      have hJHJ : JH.1 * J.1 = ⊥ := by
        change (J.1 * H.1) * J.1 = ⊥
        rw [mul_comm J.1 H.1, mul_assoc, hJ2, Ideal.mul_bot]
      rcases hmul_eq_bot_cases hJI hJHJ with h1 | h2
      · exact congrArg Subtype.val h1
      · exfalso
        have hJH_eq : J.1 * H.1 = J.1 := congrArg Subtype.val h2
        have hx_mem : x ∈ H.1 * Ideal.span {x} := by
          rw [hspanx, mul_comm, hJH_eq]
          exact hxJ
        obtain ⟨h, hhH, hxh⟩ := exists_mul_eq_of_mem_mul_span_singleton hx_mem
        have hh_ann : h ∈ I.1.annihilator := by
          change h ∈ (I.1.annihilator : Set R)
          rw [hIannZ]
          exact mem_zeroDivisors_of_mem_nonzeroAnnihilatingIdeals H.2 hhH
        have h1h_ann : 1 - h ∈ I.1.annihilator := by
          change 1 - h ∈ (I.1.annihilator : Set R)
          rw [hIannZ]
          exact ⟨x, hx0, by rw [sub_mul, one_mul, ← hxh, sub_self]⟩
        have h1_ann : (1 : R) ∈ (I.1.annihilator : Set R) := by
          have h1 : (1 : R) = h + (1 - h) := by ring
          exact h1 ▸ I.1.annihilator.add_mem hh_ann h1h_ann
        rw [hIannZ] at h1_ann
        obtain ⟨s, hs0, h1s⟩ := h1_ann
        exact hs0 (by simpa using h1s)
    obtain ⟨J, hJI, hJ2⟩ := hex_sq
    by_cases hAJ : A = J
    · subst hAJ
      exact hadj_of_mul_eq_I hAB (hmul_of_sq_eq hJI hJ2 hBI hAB.symm)
    by_cases hBJ : B = J
    · subst hBJ
      exact hadj_of_mul_eq_I hAB (mul_comm B.1 A.1 ▸ hmul_of_sq_eq hJI hJ2 hAI hAB)
    have hAB_ne : A.1 * B.1 ≠ ⊥ := hmul_ne_bot hAB hAI hBI
    let ABv : AnnihilatingIdealVertex R :=
      ⟨A.1 * B.1, mul_mem_nonzeroAnnihilatingIdeals B.1 A.2 hAB_ne⟩
    have hJB_eq : J.1 * B.1 = I.1 := hmul_of_sq_eq hJI hJ2 hBI hBJ
    have hABJ : ABv.1 * J.1 = ⊥ := by
      change (A.1 * B.1) * J.1 = ⊥
      rw [mul_assoc, mul_comm B.1 J.1, hJB_eq, mul_comm, hI_mul A]
    rcases hmul_eq_bot_cases hJI hABJ with h1 | h2
    · exact hadj_of_mul_eq_I hAB (congrArg Subtype.val h1)
    · have hAB_eq : A.1 * B.1 = J.1 := congrArg Subtype.val h2
      have hA2 : A.1 * A.1 ≠ ⊥ := fun hbot ↦ hJI (Subtype.ext
        (hAB_eq.symm.trans (hmul_of_sq_eq hAI hbot hBI hAB.symm)))
      have hB2 : B.1 * B.1 ≠ ⊥ := fun hbot ↦ hJI (Subtype.ext
        (hAB_eq.symm.trans (mul_comm B.1 A.1 ▸ hmul_of_sq_eq hBI hbot hAI hAB)))
      have hAann : A.1.annihilator = I.1 := hann_of_sq_ne hAI hA2
      have hBann : B.1.annihilator = I.1 := hann_of_sq_ne hBI hB2
      have hJann : J.1.annihilator = J.1 := hann_of_sq_eq hJI hJ2
      by_contra hnadj
      rcases (not_annihilatorIdealGraph_adj_iff hAB).mp hnadj with h1 | h1 <;>
        exact hJI (Subtype.ext (by rw [← hJann, ← hAB_eq, h1]; first | exact hAann | exact hBann))
  · push Not at hex_sq
    have hex_edge : ∃ J K : AnnihilatingIdealVertex R,
        (annihilatorIdealGraph R).Adj J K ∧ ¬ (annihilatingIdealGraph R).Adj J K := by
      by_contra! hall
      apply hne
      ext X Y
      exact ⟨fun h ↦ hall X Y h, fun h ↦ annihilatorIdealGraph_adj_of_annihilatingIdealGraph_adj h⟩
    obtain ⟨J, K, hJK_ai, hJK_nag⟩ := hex_edge
    have hJK : J ≠ K := hJK_ai.ne
    have hJI : J ≠ I := fun h ↦ hJK_nag (hIstar.symm ▸
      SimpleGraph.starGraph_adj.mpr ⟨hJK, Or.inl h⟩)
    have hKI : K ≠ I := fun h ↦ hJK_nag (hIstar.symm ▸
      SimpleGraph.starGraph_adj.mpr ⟨hJK, Or.inr h⟩)
    have hJK_ne : J.1 * K.1 ≠ ⊥ := fun h ↦ hJK_nag (annihilatingIdealGraph_adj.mpr ⟨hJK, h⟩)
    let JKv : AnnihilatingIdealVertex R :=
      ⟨J.1 * K.1, mul_mem_nonzeroAnnihilatingIdeals K.1 J.2 hJK_ne⟩
    have hJK_eq : J.1 * K.1 = I.1 := by
      by_contra hneI
      have hJK_neI : JKv ≠ I := fun h ↦ hneI (congrArg Subtype.val h)
      have hJK_ann : JKv.1.annihilator = I.1 := hann_of_sq_ne hJK_neI (hex_sq JKv hJK_neI)
      have hJ_ann : J.1.annihilator = I.1 := hann_of_sq_ne hJI (hex_sq J hJI)
      exact absurd hJK_ai ((not_annihilatorIdealGraph_adj_iff hJK).mpr
        (Or.inl (hJK_ann.trans hJ_ann.symm)))
    have hJ2_eq : J.1 * J.1 = I.1 := by
      have hJ2_ne : J.1 * J.1 ≠ ⊥ := hex_sq J hJI
      let J2v : AnnihilatingIdealVertex R :=
        ⟨J.1 * J.1, mul_mem_nonzeroAnnihilatingIdeals J.1 J.2 hJ2_ne⟩
      have hJ2K : J2v.1 * K.1 = ⊥ := by
        change (J.1 * J.1) * K.1 = ⊥
        rw [mul_assoc, hJK_eq, mul_comm, hI_mul J]
      rcases hmul_eq_bot_cases hKI hJ2K with h1 | h2
      · exact congrArg Subtype.val h1
      · have h2' : J2v.1 = K.1 := congrArg Subtype.val h2
        exact absurd (by simpa [h2'] using hJ2K) (hex_sq K hKI)
    have hJH_eq : ∀ H : AnnihilatingIdealVertex R, H ≠ I → J.1 * H.1 = I.1 := by
      intro H hHI
      by_cases hHJ : H = J
      · rw [hHJ]; exact hJ2_eq
      · have hJH_ne : J.1 * H.1 ≠ ⊥ := hmul_ne_bot (Ne.symm hHJ) hJI hHI
        let JHv : AnnihilatingIdealVertex R :=
          ⟨J.1 * H.1, mul_mem_nonzeroAnnihilatingIdeals H.1 J.2 hJH_ne⟩
        have hJHJ : JHv.1 * J.1 = ⊥ := by
          change (J.1 * H.1) * J.1 = ⊥
          rw [mul_comm J.1 H.1, mul_assoc, hJ2_eq, mul_comm, hI_mul H]
        rcases hmul_eq_bot_cases hJI hJHJ with h1 | h2
        · exact congrArg Subtype.val h1
        · have h2' : JHv.1 = J.1 := congrArg Subtype.val h2
          exact absurd (by simpa [h2'] using hJHJ) (hex_sq J hJI)
    have hA2_eq : A.1 * A.1 = I.1 := by
      have hA2_ne : A.1 * A.1 ≠ ⊥ := hex_sq A hAI
      let A2v : AnnihilatingIdealVertex R :=
        ⟨A.1 * A.1, mul_mem_nonzeroAnnihilatingIdeals A.1 A.2 hA2_ne⟩
      have hA2J : A2v.1 * J.1 = ⊥ := by
        change (A.1 * A.1) * J.1 = ⊥
        rw [mul_assoc, mul_comm A.1 J.1, hJH_eq A hAI, mul_comm, hI_mul A]
      rcases hmul_eq_bot_cases hJI hA2J with h1 | h2
      · exact congrArg Subtype.val h1
      · have h2' : A2v.1 = J.1 := congrArg Subtype.val h2
        exact absurd (by simpa [h2'] using hA2J) (hex_sq J hJI)
    have hAB_eq : A.1 * B.1 = I.1 := by
      have hAB_ne : A.1 * B.1 ≠ ⊥ := hmul_ne_bot hAB hAI hBI
      let ABv : AnnihilatingIdealVertex R :=
        ⟨A.1 * B.1, mul_mem_nonzeroAnnihilatingIdeals B.1 A.2 hAB_ne⟩
      have hABA : ABv.1 * A.1 = ⊥ := by
        change (A.1 * B.1) * A.1 = ⊥
        rw [mul_comm A.1 B.1, mul_assoc, hA2_eq, mul_comm, hI_mul B]
      rcases hmul_eq_bot_cases hAI hABA with h1 | h2
      · exact congrArg Subtype.val h1
      · have h2' : ABv.1 = A.1 := congrArg Subtype.val h2
        exact absurd (by simpa [h2'] using hABA) (hex_sq A hAI)
    exact hadj_of_mul_eq_I hAB hAB_eq

/-- If `A_I(R) ≠ 𝔸𝔾(R)` and `𝔸𝔾(R)` is a star graph, then `R` is indecomposable and `A_I(R)` is a
complete graph. -/
theorem isIndecomposableRing_and_annihilatorIdealGraph_eq_top_of_isStarGraph_of_ne
    {R : Type u} [CommRing R]
    (hne : annihilatorIdealGraph R ≠ annihilatingIdealGraph R)
    (hstar : IsStarGraph (annihilatingIdealGraph R)) :
    IsIndecomposableRing R ∧ annihilatorIdealGraph R = ⊤ :=
  ⟨isIndecomposableRing_of_isStarGraph_of_ne hne hstar,
    annihilatorIdealGraph_eq_top_of_isStarGraph_of_ne hne hstar⟩

/-- If `A_I(R) ≠ 𝔸𝔾(R)` and `𝔸𝔾(R)` is a star graph, then every zero-divisor of `R` is nilpotent
(`Nil(R) = Z(R)`). -/
theorem nilradical_eq_zeroDivisors_of_isStarGraph_of_ne {R : Type u} [CommRing R]
    (hne : annihilatorIdealGraph R ≠ annihilatingIdealGraph R)
    (hstar : IsStarGraph (annihilatingIdealGraph R)) :
    (nilradical R : Set R) = zeroDivisors R := by
  have hnr : ¬ IsReduced R := not_isReduced_of_isStarGraph_of_ne hne hstar
  have hntR : Nontrivial R := nontrivial_of_not_isReduced hnr
  have hai_top : annihilatorIdealGraph R = ⊤ :=
    annihilatorIdealGraph_eq_top_of_isStarGraph_of_ne hne hstar
  obtain ⟨I, hIstar, _, hI2_imp⟩ := exists_starGraph_center_isAtom hstar
  have hI2 : I.1 * I.1 = ⊥ := hI2_imp hnr
  have hIannZ : (I.1.annihilator : Set R) = zeroDivisors R :=
    annihilator_starGraph_center_eq_zeroDivisors hIstar hI2
  have hmul_eq_bot_cases : ∀ {Z U : AnnihilatingIdealVertex R}, U ≠ I → Z.1 * U.1 = ⊥ →
      Z = I ∨ Z = U := by
    intro Z U hUI hbot
    by_cases hZU : Z = U
    · exact Or.inr hZU
    · exact Or.inl ((SimpleGraph.starGraph_adj.mp
        (hIstar ▸ annihilatingIdealGraph_adj.mpr ⟨hZU, hbot⟩)).2.resolve_right hUI)
  have hann_of_sq_ne : ∀ {X : AnnihilatingIdealVertex R}, X ≠ I → X.1 * X.1 ≠ ⊥ →
      X.1.annihilator = I.1 := by
    intro X hXI hX2
    let Xa : AnnihilatingIdealVertex R :=
      ⟨X.1.annihilator, annihilator_mem_nonzeroAnnihilatingIdeals X.2⟩
    have hXaX : Xa.1 * X.1 = ⊥ := (ideal_mul_eq_bot_iff_le_ann Xa.1 X.1).mpr le_rfl
    have hne_XaX : Xa ≠ X := fun h ↦ hX2 (by
      have h1 : Xa.1 = X.1 := congrArg Subtype.val h
      simpa [h1] using hXaX)
    exact congrArg Subtype.val ((hmul_eq_bot_cases hXI hXaX).resolve_right hne_XaX)
  ext x
  constructor
  · intro hx
    by_cases hx0 : x = 0
    · exact hx0 ▸ ⟨1, one_ne_zero, zero_mul 1⟩
    · have hv : Ideal.span {x} ∈ nonzeroAnnihilatingIdeals R :=
        mem_nonzeroAnnihilatingIdeals_of_isNilpotent (by simpa using hx0)
          (by obtain ⟨n, hn⟩ := hx; exact ⟨n, by
            rw [Ideal.span_singleton_pow, Ideal.mem_bot.mp hn, Ideal.span_singleton_zero,
              Ideal.zero_eq_bot]⟩)
      exact mem_zeroDivisors_of_mem_nonzeroAnnihilatingIdeals hv (Ideal.mem_span_singleton_self x)
  · intro hx
    rw [SetLike.mem_coe]
    by_cases hx0 : x = 0
    · exact hx0 ▸ (nilradical R).zero_mem
    · let Xv : AnnihilatingIdealVertex R :=
        ⟨Ideal.span {x}, span_singleton_mem_nonzeroAnnihilatingIdeals_of_mem_zeroDivisors hx0 hx⟩
      by_cases hXI : Xv = I
      · refine ⟨2, Ideal.mem_bot.mpr ?_⟩
        have hmem : x * x ∈ Xv.1 * Xv.1 :=
          Ideal.mul_mem_mul (Ideal.mem_span_singleton_self x) (Ideal.mem_span_singleton_self x)
        rw [hXI, hI2, Ideal.mem_bot] at hmem
        simpa [sq] using hmem
      · by_cases hx2 : x ^ 2 = 0
        · exact ⟨2, Ideal.mem_bot.mpr hx2⟩
        · have hX2_eq : Xv.1 * Xv.1 = Ideal.span {x ^ 2} := by
            change Ideal.span {x} * Ideal.span {x} = Ideal.span {x ^ 2}
            rw [Ideal.span_singleton_mul_span_singleton, sq]
          have hX2_ne : Xv.1 * Xv.1 ≠ ⊥ := by rw [hX2_eq]; simpa using hx2
          let X2v : AnnihilatingIdealVertex R :=
            ⟨Xv.1 * Xv.1, mul_mem_nonzeroAnnihilatingIdeals Xv.1 Xv.2 hX2_ne⟩
          have hX2_ne_X : X2v ≠ Xv := by
            intro heq
            have hsp : Ideal.span {x ^ 2} = Ideal.span {x} :=
              hX2_eq.symm.trans (congrArg Subtype.val heq)
            obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp
              (hsp ▸ Ideal.mem_span_singleton_self x)
            have hrZ : x ^ 1 * r ∈ I.1.annihilator := by
              change x ^ 1 * r ∈ (I.1.annihilator : Set R)
              rw [hIannZ]
              exact mem_zeroDivisors_of_mem_nonzeroAnnihilatingIdeals Xv.2
                (by rw [pow_one]; exact Ideal.mul_mem_right r _ (Ideal.mem_span_singleton_self x))
            have h1rZ : 1 - x * r ∈ I.1.annihilator := by
              change 1 - x * r ∈ (I.1.annihilator : Set R)
              rw [hIannZ]
              refine ⟨x, hx0, ?_⟩
              calc (1 - x * r) * x = x - x ^ 2 * r := by ring
                _ = 0 := by rw [← hr, sub_self]
            have h1Z : (1 : R) ∈ zeroDivisors R := by
              rw [← hIannZ]
              have h1 : (1 : R) = x ^ 1 * r + (1 - x * r) := by ring
              exact h1 ▸ I.1.annihilator.add_mem hrZ h1rZ
            obtain ⟨s, hs0, h1s⟩ := h1Z
            exact hs0 (by simpa using h1s)
          have hadj : (annihilatorIdealGraph R).Adj Xv X2v :=
            hai_top ▸ (SimpleGraph.top_adj Xv X2v).mpr hX2_ne_X.symm
          have hXann : Xv.1.annihilator = I.1 := hann_of_sq_ne hXI hX2_ne
          by_cases hx6 : x ^ 6 = 0
          · exact ⟨6, Ideal.mem_bot.mpr hx6⟩
          · exfalso
            have hX3_eq : Xv.1 * X2v.1 = Ideal.span {x ^ 3} := by
              change Ideal.span {x} * (Xv.1 * Xv.1) = Ideal.span {x ^ 3}
              rw [hX2_eq, Ideal.span_singleton_mul_span_singleton]
              ring_nf
            have hx3 : x ^ 3 ≠ 0 := fun h0 ↦ hx6 (by
              calc x ^ 6 = (x ^ 3) ^ 2 := by ring
                _ = 0 := by rw [h0, zero_pow (by decide)])
            have hX3_ne : Xv.1 * X2v.1 ≠ ⊥ := by rw [hX3_eq]; simpa using hx3
            let X3v : AnnihilatingIdealVertex R :=
              ⟨Xv.1 * X2v.1, mul_mem_nonzeroAnnihilatingIdeals X2v.1 Xv.2 hX3_ne⟩
            have hX3_sq_eq : X3v.1 * X3v.1 = Ideal.span {x ^ 6} := by
              change (Xv.1 * X2v.1) * (Xv.1 * X2v.1) = Ideal.span {x ^ 6}
              rw [hX3_eq, Ideal.span_singleton_mul_span_singleton]
              ring_nf
            have hX3_sq_ne : X3v.1 * X3v.1 ≠ ⊥ := by rw [hX3_sq_eq]; simpa using hx6
            have hX3_ne_I : X3v ≠ I := fun h ↦ hX3_sq_ne (by rw [h]; exact hI2)
            have hX3ann : X3v.1.annihilator = I.1 := hann_of_sq_ne hX3_ne_I hX3_sq_ne
            exact absurd hadj ((not_annihilatorIdealGraph_adj_iff hX2_ne_X.symm).mpr
              (Or.inl (hX3ann.trans hXann.symm)))

end StarGraphCompleteness

section ArtinianStarGraph

/-- If `R` is an Artinian commutative ring and `𝔸𝔾(R)` is a star graph, then `A_I(R)` is a
complete graph. -/
theorem annihilatorIdealGraph_eq_top_of_isArtinianRing_of_isStarGraph
    {R : Type u} [CommRing R] [IsArtinianRing R]
    (hstar : IsStarGraph (annihilatingIdealGraph R)) :
    annihilatorIdealGraph R = ⊤ := by
  by_cases hred : IsReduced R
  · have ⟨v₀, _⟩ := hstar
    obtain ⟨a, _, ha0⟩ := (Submodule.ne_bot_iff _).mp v₀.2.1
    have hntR : Nontrivial R := ⟨⟨a, 0, ha0⟩⟩
    have hnd : ¬ IsDomain R := fun hdom ↦ (instIsEmptyAnnihilatingIdealVertex (R := R)).false v₀
    have htop : (annihilatingIdealGraph R).egirth = ⊤ := isStarGraph_egirth_eq_top hstar
    have h35 := (annihilatorIdealGraph_egirth_eq_top_tfae_of_isReduced hnd (R := R)).out 3 5
    obtain ⟨F, D, _, _, hF, hD, ⟨e⟩⟩ := h35.mp htop
    have hArt_prod : IsArtinianRing (F × D) := e.isArtinianRing
    have hArt_D : IsArtinianRing D :=
      Function.Surjective.isArtinianRing (f := RingHom.snd F D) Prod.snd_surjective
    have hDfield : IsField D := isField_of_isArtinianRing_of_isDomain D
    have h31 := (annihilatorIdealGraph_eq_top_tfae_of_isReduced hnd (R := R)).out 3 1
    exact h31.mp ⟨F, D, inferInstance, inferInstance, hF, hDfield, ⟨e⟩⟩
  · have hntR : Nontrivial R := nontrivial_of_not_isReduced hred
    obtain ⟨I, hIstar, _, hI2_imp⟩ := exists_starGraph_center_isAtom hstar
    have hI2 : I.1 * I.1 = ⊥ := hI2_imp hred
    let m : Ideal R := I.1.annihilator
    have hmZ : (m : Set R) = zeroDivisors R :=
      annihilator_starGraph_center_eq_zeroDivisors hIstar hI2
    have hmem_nonunits_iff : ∀ a : R, a ∈ nonunits R ↔ a ∈ m := by
      intro a
      rw [mem_nonunits_iff]
      constructor
      · intro hnu
        by_contra ham
        exact hnu (isUnit_of_not_mem_zeroDivisors_of_isArtinianRing (by rwa [← hmZ]))
      · intro ham hu
        have haZ : a ∈ zeroDivisors R := hmZ ▸ ham
        obtain ⟨y, hy0, hay⟩ := haZ
        obtain ⟨u, hu'⟩ := isUnit_iff_exists_inv'.mp hu
        have hy : y = 0 := by
          calc y = 1 * y := (one_mul y).symm
            _ = (u * a) * y := by rw [hu']
            _ = u * (a * y) := mul_assoc u a y
            _ = 0 := by rw [hay, mul_zero]
        exact hy0 hy
    have hloc : IsLocalRing R := IsLocalRing.of_nonunits_add fun a b ha hb ↦
      (hmem_nonunits_iff (a + b)).mpr
        (m.add_mem ((hmem_nonunits_iff a).mp ha) ((hmem_nonunits_iff b).mp hb))
    have hnil_max : IsNilpotent (IsLocalRing.maximalIdeal R) :=
      (isArtinianRing_iff_isNilpotent_maximalIdeal R).mp ‹IsArtinianRing R›
    have hnil_vert : ∀ J : AnnihilatingIdealVertex R, IsNilpotent J.1 := by
      intro J
      have hJle : J.1 ≤ IsLocalRing.maximalIdeal R :=
        IsLocalRing.le_maximalIdeal (ne_top_of_mem_nonzeroAnnihilatingIdeals J.2)
      obtain ⟨n, hn⟩ := hnil_max
      rw [Ideal.zero_eq_bot] at hn
      refine ⟨n, ?_⟩
      rw [Ideal.zero_eq_bot, eq_bot_iff]
      have hpow_le : ∀ k : ℕ, J.1 ^ k ≤ IsLocalRing.maximalIdeal R ^ k := fun k ↦ by
        induction k with
        | zero => exact le_rfl
        | succ k ih => rw [pow_succ, pow_succ]; exact Ideal.mul_mono ih hJle
      exact (hpow_le n).trans (le_of_eq hn)
    ext U V
    rw [SimpleGraph.top_adj]
    refine ⟨fun h ↦ h.ne, fun hne ↦ ?_⟩
    have hcomp := annihilatorIdealGraph_induce_nilpotent_eq_top R
    let U' : {K : AnnihilatingIdealVertex R | IsNilpotent K.1} := ⟨U, hnil_vert U⟩
    let V' : {K : AnnihilatingIdealVertex R | IsNilpotent K.1} := ⟨V, hnil_vert V⟩
    have hne' : U' ≠ V' := fun h ↦ hne (congrArg Subtype.val h)
    have hadj : ((annihilatorIdealGraph R).induce _).Adj U' V' :=
      hcomp ▸ (SimpleGraph.top_adj U' V').mpr hne'
    exact (SimpleGraph.induce_adj).mp hadj

end ArtinianStarGraph

end Papers.arxiv_1707_04697
