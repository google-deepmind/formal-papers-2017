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

public import Mathlib.Data.List.TFAE
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.Nilpotent.Lemmas
public import Papers.arxiv_1707_04697.Defs

import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Papers.arxiv_1707_04697.GirthFour
import Papers.arxiv_1707_04697.NonReducedNilpotent
import Papers.arxiv_1707_04697.NonReducedStar

/-!
# Infinite Girth and Star Annihilator-Ideal Graphs of Non-Reduced Rings

This module formalizes the characterization of star annihilator-ideal graphs (infinite girth) for
non-reduced commutative rings in Section 3 of Nikmehr and Hosseini, *More on the Annihilator-Ideal
Graph of a Commutative Ring* (`arXiv:1707.04697v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_1707_04697.annihilatorIdealGraph_egirth_eq_top_tfae_of_not_isReduced`:
  six-way equivalence characterizing star annihilator-ideal graphs and $\mathrm{gr}(A_I(R)) =
  \infty$ for non-reduced commutative rings with $|\mathbb{A}(R)^*| \geq 2$.
- `Papers.arxiv_1707_04697.example_zmod8_starTwo`:
  witness on $\mathbb{Z}/8\mathbb{Z}$ for the two-vertex branch
  ($Z(R) = \mathrm{Nil}(R)$, $|\mathbb{A}(R)^*| = 2$, $A_I(R) = \mathbb{AG}(R) \cong K_{1, 1}$).

## Source correspondence

- Section 3 (`arXiv:1707.04697v1`, Theorem 32):
  characterization of non-reduced rings whose annihilator-ideal graph is a star graph. Condition
  `(6)` in the source omits the $Z(R) \neq \mathrm{Nil}(R)$ side condition in the $K_{1, \infty}$
  branch (see `infinity_condition6_counterexample` in `NonReducedInfiniteExamples.lean` over
  $F[\varepsilon_1, \varepsilon_2] / (\varepsilon_1^2, \varepsilon_2^2)$); adding
  $Z(R) \neq \mathrm{Nil}(R)$ in the $K_{1, \infty}$ branch yields the verified six-way
  equivalence.
-/

@[expose] public section

universe u

namespace Papers.arxiv_1707_04697

section NonReducedInfiniteGirth

private lemma ideal_mul_eq_bot_iff_le_ann {R : Type*} [CommRing R] (I J : Ideal R) :
    I * J = ⊥ ↔ I ≤ J.annihilator := by
  rw [eq_bot_iff, Ideal.mul_le]
  simp [IsConcreteLE.le_iff, Submodule.mem_annihilator, smul_eq_mul]

private lemma nontrivial_of_two_le_card {V : Type*} (h2 : 2 ≤ ENat.card V) : Nontrivial V := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  have hle : ENat.card V ≤ 1 := by
    let f : V → Unit := fun _ ↦ ()
    have hf : Function.Injective f := fun _ _ _ ↦ Subsingleton.elim _ _
    have h1 : ENat.card Unit = 1 := by rw [ENat.card_eq_coe_fintype_card]; rfl
    exact (ENat.card_le_card_of_injective hf).trans_eq h1
  exact absurd (h2.trans hle) (by decide)

private lemma eq_or_eq_of_card_le_two {V : Type*} (hle2 : ENat.card V ≤ 2) {a b : V}
    (hab : a ≠ b) (x : V) : x = a ∨ x = b := by
  by_contra! hne
  let f : Fin 3 → V
    | 0 => a
    | 1 => b
    | 2 => x
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f, hab.symm, hne.1.symm, hne.2.symm]
  have h3 : (3 : ℕ∞) ≤ ENat.card V := by
    have hc3 : ENat.card (Fin 3) = 3 := by rw [ENat.card_eq_coe_fintype_card]; rfl
    exact hc3.symm.trans_le (ENat.card_le_card_of_injective hf)
  exact absurd (h3.trans hle2) (by decide)

private lemma card_eq_two_of_pair_univ {V : Type*} {a b : V} (hab : a ≠ b)
    (huniv : ∀ x : V, x = a ∨ x = b) : ENat.card V = 2 := by
  classical
  let e : V ≃ Bool :=
    { toFun := fun x ↦ decide (x = a)
      invFun := fun z ↦ if z then a else b
      left_inv := fun x ↦ by
        rcases huniv x with rfl | rfl
        · simp
        · simp [hab.symm]
      right_inv := fun z ↦ by
        cases z
        · simp [hab.symm]
        · simp }
  rw [ENat.card_congr e, ENat.card_eq_coe_fintype_card]
  rfl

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

private lemma isPrime_nilradical_of_eq_zeroDivisors {R : Type*} [CommRing R] [Nontrivial R]
    (hZ : (nilradical R : Set R) = zeroDivisors R) : (nilradical R).IsPrime := by
  rw [Ideal.isPrime_iff]
  refine ⟨?_, fun {a b} hab ↦ ?_⟩
  · intro htop
    have h1 : (1 : R) ∈ zeroDivisors R :=
      hZ ▸ (htop ▸ Submodule.mem_top : (1 : R) ∈ (nilradical R : Set R))
    obtain ⟨s, hs0, h1s⟩ := h1
    exact hs0 (by simpa using h1s)
  · by_contra! hnot
    have haZ : a ∉ zeroDivisors R := fun h ↦ hnot.1 (by rwa [← SetLike.mem_coe, hZ])
    have hbZ : b ∉ zeroDivisors R := fun h ↦ hnot.2 (by rwa [← SetLike.mem_coe, hZ])
    have hab_reg : ∀ r : R, (a * b) * r = 0 → r = 0 := fun r hr ↦ by
      have hbr : b * r = 0 := by
        by_contra hne
        exact haZ ⟨b * r, hne, by rwa [← mul_assoc]⟩
      by_contra hne
      exact hbZ ⟨r, hne, hbr⟩
    have hpow_reg : ∀ n : ℕ, (a * b) ^ n = 0 → False := by
      intro n hn
      induction n with
      | zero => simp at hn
      | succ k ih =>
        rw [pow_succ'] at hn
        exact ih (hab_reg ((a * b) ^ k) hn)
    obtain ⟨n, hn⟩ := hab
    exact hpow_reg n (Ideal.mem_bot.mp hn)

private lemma nilradical_subset_zeroDivisors {R : Type*} [CommRing R] [Nontrivial R] :
    (nilradical R : Set R) ⊆ zeroDivisors R := by
  intro x hx
  by_cases hx0 : x = 0
  · exact hx0 ▸ ⟨1, one_ne_zero, zero_mul 1⟩
  · obtain ⟨n, hn⟩ := hx
    have hv : Ideal.span {x} ∈ nonzeroAnnihilatingIdeals R :=
      mem_nonzeroAnnihilatingIdeals_of_isNilpotent (by simpa using hx0)
        ⟨n, by rw [Ideal.span_singleton_pow, Ideal.mem_bot.mp hn, Ideal.span_singleton_zero,
          Ideal.zero_eq_bot]⟩
    exact mem_zeroDivisors_of_mem_nonzeroAnnihilatingIdeals hv (Ideal.mem_span_singleton_self x)

/-- Six-way equivalence characterizing star annihilator-ideal graphs (`gr(A_I(R)) = ∞`) for
non-reduced commutative rings `R` with `|𝔸(R)*| ≥ 2`:
1. `A_I(R)` is a star graph,
2. `gr(A_I(R)) = ∞`,
3. `𝔸𝔾(R) = A_I(R)` and `gr(𝔸𝔾(R)) = ∞`,
4. `Nil(R)` is a prime ideal and either (`Z(R) = Nil(R)` and `|𝔸(R)*| = 2`) or
   (`Z(R) ≠ Nil(R)` and `Nil(R)` is a minimal ideal of `R`),
5. `A_I(R) ≃g K_{1, 1}` or `A_I(R) ≃g K_{1, ∞}`,
6. `𝔸𝔾(R) ≃g K_{1, 1}`, or (`𝔸𝔾(R) ≃g K_{1, ∞}` and `Z(R) ≠ Nil(R)`). -/
theorem annihilatorIdealGraph_egirth_eq_top_tfae_of_not_isReduced
    {R : Type u} [CommRing R] (hnr : ¬ IsReduced R)
    (hcard : 2 ≤ ENat.card (AnnihilatingIdealVertex R)) :
    List.TFAE [
      IsStarGraph (annihilatorIdealGraph R),
      (annihilatorIdealGraph R).egirth = ⊤,
      annihilatingIdealGraph R = annihilatorIdealGraph R ∧
        (annihilatingIdealGraph R).egirth = ⊤,
      (nilradical R).IsPrime ∧
        (((nilradical R : Set R) = zeroDivisors R ∧
            ENat.card (AnnihilatingIdealVertex R) = 2) ∨
          ((nilradical R : Set R) ≠ zeroDivisors R ∧ IsAtom (nilradical R))),
      IsStarTwoGraph (annihilatorIdealGraph R) ∨ IsStarInfGraph (annihilatorIdealGraph R),
      IsStarTwoGraph (annihilatingIdealGraph R) ∨
        (IsStarInfGraph (annihilatingIdealGraph R) ∧
          (nilradical R : Set R) ≠ zeroDivisors R)
    ] := by
  have hntR : Nontrivial R := nontrivial_of_not_isReduced hnr
  have hnd : ¬ IsDomain R := not_isDomain_of_not_isReduced hnr
  have hntV : Nontrivial (AnnihilatingIdealVertex R) := nontrivial_of_two_le_card hcard
  tfae_have 1 → 2 := isStarGraph_egirth_eq_top
  tfae_have 2 → 3 := by
    intro hgtop
    have heq : annihilatingIdealGraph R = annihilatorIdealGraph R := by
      by_contra hne
      rcases annihilatorIdealGraph_egirth_eq_three_or_four (Ne.symm hne) with h3 | h4 <;>
        rw [hgtop] at * <;> exact absurd ‹_› (by decide)
    exact ⟨heq, heq.symm ▸ hgtop⟩
  tfae_have 3 → 4 := by
    rintro ⟨heq, hgtop⟩
    have htf : ∀ u v w : AnnihilatingIdealVertex R,
        ¬ ((annihilatingIdealGraph R).Adj u v ∧
           (annihilatingIdealGraph R).Adj v w ∧
           (annihilatingIdealGraph R).Adj w u) := by
      rintro u v w ⟨huv, hvw, hwu⟩
      let c : (annihilatingIdealGraph R).Walk u u := .cons huv (.cons hvw (.cons hwu .nil))
      have hc : c.IsCycle := by
        rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
        dsimp [c]
        exact ⟨(SimpleGraph.Walk.IsPath.nil.cons (by simpa using hwu.ne)).cons
          (by simpa using ⟨hvw.ne, huv.symm.ne⟩), by simp⟩
      have hle3 : (annihilatingIdealGraph R).egirth ≤ 3 :=
        hc.egirth_le_length.trans_eq (by simp [c])
      rw [hgtop] at hle3
      exact absurd hle3 (by decide)
    obtain ⟨I, hIatom, hI2, hIstar, hcard_nil⟩ :=
      exists_isAtom_starGraph_of_no_triangle hnr heq.symm htf
    have hIannZ : (I.1.annihilator : Set R) = zeroDivisors R :=
      annihilator_starGraph_center_eq_zeroDivisors hIstar hI2
    have hI_nil : IsNilpotent I.1 := ⟨2, by rw [sq, Ideal.zero_eq_bot]; exact hI2⟩
    let S := {K : AnnihilatingIdealVertex R | IsNilpotent K.1}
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
    by_cases hexJ : ∃ J : S, J.1 ≠ I
    · obtain ⟨⟨J, hJ_nil⟩, hJI⟩ := hexJ
      have hunivS : ∀ K : S, K.1 = I ∨ K.1 = J := fun K ↦ by
        have hIJ_S : (⟨I, hI_nil⟩ : S) ≠ ⟨J, hJ_nil⟩ := fun h ↦ hJI (congrArg Subtype.val h.symm)
        rcases eq_or_eq_of_card_le_two hcard_nil hIJ_S K with h1 | h1
        · exact Or.inl (congrArg Subtype.val h1)
        · exact Or.inr (congrArg Subtype.val h1)
      have hIJ_mul : I.1 * J.1 = ⊥ :=
        (annihilatingIdealGraph_adj.mp
          (hIstar.symm ▸ SimpleGraph.starGraph_adj.mpr ⟨hJI.symm, Or.inl rfl⟩)).2
      have hsup_nil : IsNilpotent (I.1 ⊔ J.1) := by
        obtain ⟨n, hn⟩ := hJ_nil
        rw [Ideal.zero_eq_bot] at hn
        have hsq_sup : (I.1 ⊔ J.1) ^ 2 = J.1 ^ 2 := by
          rw [sq, sq, Ideal.mul_sup, Ideal.sup_mul, Ideal.sup_mul, hI2, hIJ_mul,
            mul_comm J.1 I.1, hIJ_mul, bot_sup_eq, bot_sup_eq, bot_sup_eq]
        refine ⟨2 * n, ?_⟩
        rw [Ideal.zero_eq_bot, pow_mul, hsq_sup, ← pow_mul, mul_comm 2 n, pow_mul, hn,
          Ideal.bot_pow (by decide)]
      have hsup_ne_bot : I.1 ⊔ J.1 ≠ ⊥ := fun h ↦ I.2.1 (le_bot_iff.mp (le_sup_left.trans h.le))
      let SupV : S :=
        ⟨⟨I.1 ⊔ J.1, mem_nonzeroAnnihilatingIdeals_of_isNilpotent hsup_ne_bot hsup_nil⟩, hsup_nil⟩
      have hI_le_J : I.1 ≤ J.1 := by
        rcases hunivS SupV with h1 | h1
        · have hJleI : J.1 ≤ I.1 := le_sup_right.trans (congrArg Subtype.val h1).le
          exact absurd (Subtype.ext ((hIatom.le_iff_eq J.2.1).mp hJleI)) hJI
        · exact le_sup_left.trans (congrArg Subtype.val h1).le
      have hnot_J_le_I : ¬ J.1 ≤ I.1 := fun hle ↦ hJI (Subtype.ext (le_antisymm hle hI_le_J))
      obtain ⟨x₀, hx₀J, hx₀I⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_J_le_I
      have hx₀0 : x₀ ≠ 0 := fun h ↦ hx₀I (h ▸ I.1.zero_mem)
      have hx₀_nil : IsNilpotent (Ideal.span {x₀}) := by
        obtain ⟨n, hn⟩ := hJ_nil
        rw [Ideal.zero_eq_bot] at hn
        refine ⟨n, ?_⟩
        rw [Ideal.zero_eq_bot, eq_bot_iff]
        have hle : Ideal.span {x₀} ≤ J.1 := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx₀J)
        have hp : ∀ k : ℕ, (Ideal.span {x₀}) ^ k ≤ J.1 ^ k := fun k ↦ by
          induction k with
          | zero => exact le_rfl
          | succ k ih => rw [pow_succ, pow_succ]; exact Ideal.mul_mono ih hle
        exact (hp n).trans hn.le
      let X0v : S :=
        ⟨⟨Ideal.span {x₀}, mem_nonzeroAnnihilatingIdeals_of_isNilpotent (by simpa using hx₀0)
          hx₀_nil⟩, hx₀_nil⟩
      have hJ_span : Ideal.span {x₀} = J.1 := by
        rcases hunivS X0v with h1 | h1
        · exact absurd (congrArg Subtype.val h1 ▸ Ideal.mem_span_singleton_self x₀) hx₀I
        · exact congrArg Subtype.val h1
      have hnil_eq_J : nilradical R = J.1 := by
        apply le_antisymm
        · intro y hy
          by_cases hy0 : y = 0
          · exact hy0 ▸ J.1.zero_mem
          · obtain ⟨n, hn⟩ := hy
            have hy_nil : IsNilpotent (Ideal.span {y}) :=
              ⟨n, by rw [Ideal.span_singleton_pow, Ideal.mem_bot.mp hn, Ideal.span_singleton_zero,
                Ideal.zero_eq_bot]⟩
            let Yv : S :=
              ⟨⟨Ideal.span {y}, mem_nonzeroAnnihilatingIdeals_of_isNilpotent (by simpa using hy0)
                hy_nil⟩, hy_nil⟩
            rcases hunivS Yv with h1 | h1
            · exact hI_le_J ((congrArg Subtype.val h1) ▸ Ideal.mem_span_singleton_self y)
            · exact (congrArg Subtype.val h1) ▸ Ideal.mem_span_singleton_self y
        · intro y hy
          obtain ⟨n, hn⟩ := hJ_nil
          rw [Ideal.zero_eq_bot] at hn
          exact ⟨n, Ideal.mem_bot.mpr (Ideal.mem_bot.mp (by
            rw [← hn]
            exact Ideal.pow_mem_pow hy n))⟩
      have hZ_eq : (nilradical R : Set R) = zeroDivisors R := by
        refine Set.Subset.antisymm nilradical_subset_zeroDivisors ?_
        intro w hw
        rw [SetLike.mem_coe, hnil_eq_J]
        by_contra hwJ
        have hw0 : w ≠ 0 := fun h ↦ hwJ (h ▸ J.1.zero_mem)
        let Rw : AnnihilatingIdealVertex R :=
          ⟨Ideal.span {w}, span_singleton_mem_nonzeroAnnihilatingIdeals_of_mem_zeroDivisors hw0 hw⟩
        have hRw_ne_J : Rw ≠ J := fun h ↦
          hwJ (congrArg Subtype.val h ▸ Ideal.mem_span_singleton_self w)
        have hRw_ne_I : Rw ≠ I := fun h ↦
          hwJ (hI_le_J (congrArg Subtype.val h ▸ Ideal.mem_span_singleton_self w))
        have hJRw_ne : J.1 * Rw.1 ≠ ⊥ := fun hbot ↦
          (SimpleGraph.starGraph_adj.mp
            (hIstar ▸ annihilatingIdealGraph_adj.mpr ⟨hRw_ne_J.symm, hbot⟩)).2.elim hJI hRw_ne_I
        have hJRw_nil : IsNilpotent (J.1 * Rw.1) := by
          obtain ⟨n, hn⟩ := hJ_nil
          rw [Ideal.zero_eq_bot] at hn
          refine ⟨n, ?_⟩
          rw [Ideal.zero_eq_bot, eq_bot_iff]
          have hp : ∀ k : ℕ, (J.1 * Rw.1) ^ k ≤ J.1 ^ k := fun k ↦ by
            induction k with
            | zero => exact le_rfl
            | succ k ih => rw [pow_succ, pow_succ]; exact Ideal.mul_mono ih Ideal.mul_le_left
          exact (hp n).trans hn.le
        let JRwS : S :=
          ⟨⟨J.1 * Rw.1, mul_mem_nonzeroAnnihilatingIdeals Rw.1 J.2 hJRw_ne⟩, hJRw_nil⟩
        rcases hunivS JRwS with hJRw_I | hJRw_J
        · have hJRw_eq : J.1 * Rw.1 = I.1 := congrArg Subtype.val hJRw_I
          let K : Ideal R := I.1 ⊔ Rw.1
          have hK0 : K ≠ ⊥ := fun h ↦ Rw.2.1 (le_bot_iff.mp (le_sup_right.trans h.le))
          have hIK_mul : I.1 * K = ⊥ := by
            have hIRw : I.1 * Rw.1 = ⊥ :=
              (annihilatingIdealGraph_adj.mp
                (hIstar.symm ▸ SimpleGraph.starGraph_adj.mpr ⟨hRw_ne_I.symm, Or.inl rfl⟩)).2
            rw [Ideal.mul_sup, hI2, hIRw, bot_sup_eq]
          have hK_mem : K ∈ nonzeroAnnihilatingIdeals R :=
            ⟨hK0, fun hann ↦ I.2.1 (eq_bot_iff.mpr
              (hann ▸ (ideal_mul_eq_bot_iff_le_ann I.1 K).mp hIK_mul))⟩
          let Kv : AnnihilatingIdealVertex R := ⟨K, hK_mem⟩
          have hKv_ne_J : Kv ≠ J := fun h ↦ hwJ
            ((congrArg Subtype.val h) ▸ Submodule.mem_sup_right (Ideal.mem_span_singleton_self w))
          have hKv_ne_I : Kv ≠ I := fun h ↦ hwJ (hI_le_J
            ((congrArg Subtype.val h) ▸ Submodule.mem_sup_right (Ideal.mem_span_singleton_self w)))
          have hK2_ne : Kv.1 * Kv.1 ≠ ⊥ := fun hbot ↦ by
            let Ks : S := ⟨Kv, ⟨2, by rw [sq, Ideal.zero_eq_bot]; exact hbot⟩⟩
            exact (hunivS Ks).elim hKv_ne_I hKv_ne_J
          have hKann : Kv.1.annihilator = I.1 := hann_of_sq_ne hKv_ne_I hK2_ne
          have hJann_le : J.1.annihilator ≤ J.1 := by
            by_cases hJ2 : J.1 * J.1 = ⊥
            · let Ja : AnnihilatingIdealVertex R :=
                ⟨J.1.annihilator, annihilator_mem_nonzeroAnnihilatingIdeals J.2⟩
              have hJaJ : Ja.1 * J.1 = ⊥ := (ideal_mul_eq_bot_iff_le_ann Ja.1 J.1).mpr le_rfl
              have hJa_ne_I : Ja ≠ I := fun h ↦ hnot_J_le_I
                ((congrArg Subtype.val h) ▸ (ideal_mul_eq_bot_iff_le_ann J.1 J.1).mp hJ2)
              exact (congrArg Subtype.val
                ((hmul_eq_bot_cases hJI hJaJ).resolve_left hJa_ne_I)).le
            · exact (hann_of_sq_ne hJI hJ2).le.trans hI_le_J
          have hJK_eq : J.1 * Kv.1 = I.1 := by
            change J.1 * (I.1 ⊔ Rw.1) = I.1
            rw [Ideal.mul_sup, mul_comm J.1 I.1, hIJ_mul, hJRw_eq, bot_sup_eq]
          have hadj_JK : (annihilatorIdealGraph R).Adj J Kv := by
            refine annihilatorIdealGraph_adj.mpr ⟨hKv_ne_J.symm, fun hset ↦ hwJ ?_⟩
            have hw_in : w ∈ ((J.1 * Kv.1).annihilator : Set R) := by
              rw [hJK_eq, hIannZ]
              exact hw
            rw [hset, Set.mem_union, SetLike.mem_coe, SetLike.mem_coe] at hw_in
            exact hw_in.elim (fun h ↦ hJann_le h) (fun h ↦ hI_le_J (hKann ▸ h))
          have hadj_ag : (annihilatingIdealGraph R).Adj J Kv := heq ▸ hadj_JK
          exact I.2.1 (hJK_eq ▸ (annihilatingIdealGraph_adj.mp hadj_ag).2)
        · have hJRw_eq : J.1 * Rw.1 = J.1 := congrArg Subtype.val hJRw_J
          have hx₀_mem : x₀ ∈ Rw.1 * Ideal.span {x₀} := by
            rw [hJ_span, mul_comm, hJRw_eq]
            exact hx₀J
          obtain ⟨h, hhRw, hxh⟩ := exists_mul_eq_of_mem_mul_span_singleton hx₀_mem
          have hhZ : h ∈ I.1.annihilator := by
            change h ∈ (I.1.annihilator : Set R)
            rw [hIannZ]
            exact mem_zeroDivisors_of_mem_nonzeroAnnihilatingIdeals Rw.2 hhRw
          have h1hZ : 1 - h ∈ I.1.annihilator := by
            change 1 - h ∈ (I.1.annihilator : Set R)
            rw [hIannZ]
            exact ⟨x₀, hx₀0, by rw [sub_mul, one_mul, ← hxh, sub_self]⟩
          have h1Z : (1 : R) ∈ zeroDivisors R := by
            rw [← hIannZ]
            have h1 : (1 : R) = h + (1 - h) := by ring
            exact h1 ▸ I.1.annihilator.add_mem hhZ h1hZ
          obtain ⟨s, hs0, h1s⟩ := h1Z
          exact hs0 (by simpa using h1s)
      have hcard_two : ENat.card (AnnihilatingIdealVertex R) = 2 := by
        refine card_eq_two_of_pair_univ hJI.symm fun V ↦ ?_
        have hV_le_J : V.1 ≤ J.1 := by
          intro v hv
          have hvZ : v ∈ zeroDivisors R :=
            mem_zeroDivisors_of_mem_nonzeroAnnihilatingIdeals V.2 hv
          have hvnil : v ∈ nilradical R := by rwa [← SetLike.mem_coe, hZ_eq]
          rwa [hnil_eq_J] at hvnil
        have hV_nil : IsNilpotent V.1 := by
          obtain ⟨n, hn⟩ := hJ_nil
          rw [Ideal.zero_eq_bot] at hn
          refine ⟨n, ?_⟩
          rw [Ideal.zero_eq_bot, eq_bot_iff]
          have hp : ∀ k : ℕ, V.1 ^ k ≤ J.1 ^ k := fun k ↦ by
            induction k with
            | zero => exact le_rfl
            | succ k ih => rw [pow_succ, pow_succ]; exact Ideal.mul_mono ih hV_le_J
          exact (hp n).trans hn.le
        exact hunivS ⟨V, hV_nil⟩
      exact ⟨isPrime_nilradical_of_eq_zeroDivisors hZ_eq, Or.inl ⟨hZ_eq, hcard_two⟩⟩
    · push Not at hexJ
      have hnil_eq_I : nilradical R = I.1 := by
        apply le_antisymm
        · intro y hy
          by_cases hy0 : y = 0
          · exact hy0 ▸ I.1.zero_mem
          · obtain ⟨n, hn⟩ := hy
            have hy_nil : IsNilpotent (Ideal.span {y}) :=
              ⟨n, by rw [Ideal.span_singleton_pow, Ideal.mem_bot.mp hn, Ideal.span_singleton_zero,
                Ideal.zero_eq_bot]⟩
            let Yv : S :=
              ⟨⟨Ideal.span {y}, mem_nonzeroAnnihilatingIdeals_of_isNilpotent (by simpa using hy0)
                hy_nil⟩, hy_nil⟩
            exact (congrArg Subtype.val (hexJ Yv)) ▸ Ideal.mem_span_singleton_self y
        · intro y hy
          exact ⟨2, Ideal.mem_bot.mpr (by
            have hm : y * y ∈ I.1 * I.1 := Ideal.mul_mem_mul hy hy
            rw [hI2, Ideal.mem_bot] at hm
            simpa [sq] using hm)⟩
      have hZ_ne : (nilradical R : Set R) ≠ zeroDivisors R := by
        intro hZeq
        obtain ⟨K, hKI⟩ := exists_ne I
        have hKleI : K.1 ≤ I.1 := by
          intro y hy
          have hyZ : y ∈ zeroDivisors R :=
            mem_zeroDivisors_of_mem_nonzeroAnnihilatingIdeals K.2 hy
          have hynil : y ∈ nilradical R := by rwa [← SetLike.mem_coe, hZeq]
          rwa [hnil_eq_I] at hynil
        exact hKI (Subtype.ext ((hIatom.le_iff_eq K.2.1).mp hKleI))
      have hprime : (nilradical R).IsPrime := by
        rw [hnil_eq_I, Ideal.isPrime_iff]
        refine ⟨ne_top_of_mem_nonzeroAnnihilatingIdeals I.2, fun {x y} hxy ↦ ?_⟩
        by_contra! hnot
        obtain ⟨hxI, hyI⟩ := hnot
        have hx0 : x ≠ 0 := fun h ↦ hxI (h ▸ I.1.zero_mem)
        have hy0 : y ≠ 0 := fun h ↦ hyI (h ▸ I.1.zero_mem)
        have hsq_ne_zero : ∀ {u : R}, u ∉ I.1 → u ^ 2 ≠ 0 := fun {u} huI hu2 ↦ by
          have hu0 : u ≠ 0 := fun h ↦ huI (h ▸ I.1.zero_mem)
          have hu_nil : IsNilpotent (Ideal.span {u}) :=
            ⟨2, by rw [Ideal.span_singleton_pow, hu2, Ideal.span_singleton_zero, Ideal.zero_eq_bot]⟩
          let Uv : S :=
            ⟨⟨Ideal.span {u}, mem_nonzeroAnnihilatingIdeals_of_isNilpotent (by simpa using hu0)
              hu_nil⟩, hu_nil⟩
          exact huI ((congrArg Subtype.val (hexJ Uv)) ▸ Ideal.mem_span_singleton_self u)
        by_cases hxy0 : x * y = 0
        · let Rx : AnnihilatingIdealVertex R :=
            ⟨Ideal.span {x}, span_singleton_mem_nonzeroAnnihilatingIdeals_iff.mpr
              ⟨hx0, y, hy0, hxy0⟩⟩
          let Ry : AnnihilatingIdealVertex R :=
            ⟨Ideal.span {y}, span_singleton_mem_nonzeroAnnihilatingIdeals_iff.mpr
              ⟨hy0, x, hx0, mul_comm y x ▸ hxy0⟩⟩
          have hRxI : Rx ≠ I := fun h ↦
            hxI (congrArg Subtype.val h ▸ Ideal.mem_span_singleton_self x)
          have hRyI : Ry ≠ I := fun h ↦
            hyI (congrArg Subtype.val h ▸ Ideal.mem_span_singleton_self y)
          have hRxRy_bot : Rx.1 * Ry.1 = ⊥ := by
            change Ideal.span {x} * Ideal.span {y} = ⊥
            rw [Ideal.span_singleton_mul_span_singleton, hxy0, Ideal.span_singleton_zero]
          have hRx_eq_Ry : Rx = Ry :=
            (hmul_eq_bot_cases hRyI hRxRy_bot).resolve_left hRxI
          have hx2 : x ^ 2 = 0 := by
            have hm : x * x ∈ Rx.1 * Rx.1 :=
              Ideal.mul_mem_mul (Ideal.mem_span_singleton_self x) (Ideal.mem_span_singleton_self x)
            have hbot : Rx.1 * Rx.1 = ⊥ := by
              calc Rx.1 * Rx.1 = Rx.1 * Ry.1 := by rw [congrArg Subtype.val hRx_eq_Ry]
                _ = ⊥ := hRxRy_bot
            rw [hbot, Ideal.mem_bot] at hm
            simpa [sq] using hm
          exact hsq_ne_zero hxI hx2
        · let z : R := x * y
          have hzI : z ∈ I.1 := hxy
          have hz2 : z * z = 0 := Ideal.mem_bot.mp (hI2 ▸ Ideal.mul_mem_mul hzI hzI)
          have hxZ_and_hyZ : x ∈ zeroDivisors R ∧ y ∈ zeroDivisors R := by
            by_cases hyz : y * z = 0
            · have hyZ : y ∈ zeroDivisors R := ⟨z, hxy0, hyz⟩
              have hy_ann : y ∈ I.1.annihilator := by
                change y ∈ (I.1.annihilator : Set R)
                rwa [hIannZ]
              have hzy : z * y = 0 := by
                rw [mul_comm]
                exact Submodule.mem_annihilator.mp hy_ann z hzI
              have hx_y2 : x * y ^ 2 = 0 := by
                calc x * y ^ 2 = (x * y) * y := by ring
                  _ = z * y := rfl
                  _ = 0 := hzy
              exact ⟨⟨y ^ 2, hsq_ne_zero hyI, hx_y2⟩, hyZ⟩
            · have hxZ : x ∈ zeroDivisors R := ⟨y * z, hyz, by
                calc x * (y * z) = z * z := by ring
                  _ = 0 := hz2⟩
              have hx_ann : x ∈ I.1.annihilator := by
                change x ∈ (I.1.annihilator : Set R)
                rwa [hIannZ]
              have hxz : x * z = 0 := Submodule.mem_annihilator.mp hx_ann z hzI
              have hy_x2 : y * x ^ 2 = 0 := by
                calc y * x ^ 2 = x * (x * y) := by ring
                  _ = x * z := rfl
                  _ = 0 := hxz
              exact ⟨hxZ, ⟨x ^ 2, hsq_ne_zero hxI, hy_x2⟩⟩
          let Rx : AnnihilatingIdealVertex R :=
            ⟨Ideal.span {x},
              span_singleton_mem_nonzeroAnnihilatingIdeals_of_mem_zeroDivisors hx0 hxZ_and_hyZ.1⟩
          let Ry : AnnihilatingIdealVertex R :=
            ⟨Ideal.span {y},
              span_singleton_mem_nonzeroAnnihilatingIdeals_of_mem_zeroDivisors hy0 hxZ_and_hyZ.2⟩
          have hRxI : Rx ≠ I := fun h ↦
            hxI (congrArg Subtype.val h ▸ Ideal.mem_span_singleton_self x)
          have hRyI : Ry ≠ I := fun h ↦
            hyI (congrArg Subtype.val h ▸ Ideal.mem_span_singleton_self y)
          have hRx2 : Rx.1 * Rx.1 ≠ ⊥ := by
            change Ideal.span {x} * Ideal.span {x} ≠ ⊥
            rw [Ideal.span_singleton_mul_span_singleton, ← sq]
            simpa using hsq_ne_zero hxI
          have hRy2 : Ry.1 * Ry.1 ≠ ⊥ := by
            change Ideal.span {y} * Ideal.span {y} ≠ ⊥
            rw [Ideal.span_singleton_mul_span_singleton, ← sq]
            simpa using hsq_ne_zero hyI
          have hRxRy_eq : Rx.1 * Ry.1 = I.1 := by
            change Ideal.span {x} * Ideal.span {y} = I.1
            rw [Ideal.span_singleton_mul_span_singleton]
            exact (hIatom.le_iff_eq (by simpa [z] using hxy0)).mp
              (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hzI))
          by_cases hRxy : Rx = Ry
          · have hRx3 : Rx.1 ^ 3 = ⊥ := by
              have hp3 : Rx.1 ^ 3 = (Rx.1 * Ry.1) * Rx.1 := by
                rw [← congrArg Subtype.val hRxy]
                ring
              rw [hp3, hRxRy_eq]
              exact (annihilatingIdealGraph_adj.mp
                (hIstar.symm ▸ SimpleGraph.starGraph_adj.mpr ⟨hRxI.symm, Or.inl rfl⟩)).2
            let RxS : S := ⟨Rx, ⟨3, by rwa [Ideal.zero_eq_bot]⟩⟩
            exact hRxI (hexJ RxS)
          · have hadj_ai : (annihilatorIdealGraph R).Adj Rx Ry := by
              refine annihilatorIdealGraph_adj.mpr ⟨hRxy, ?_⟩
              rw [hRxRy_eq, hIannZ, hann_of_sq_ne hRxI hRx2, hann_of_sq_ne hRyI hRy2,
                Set.union_self, ← hnil_eq_I]
              exact hZ_ne.symm
            have hadj_ag : (annihilatingIdealGraph R).Adj Rx Ry := heq ▸ hadj_ai
            exact I.2.1 (hRxRy_eq ▸ (annihilatingIdealGraph_adj.mp hadj_ag).2)
      exact ⟨hprime, Or.inr ⟨hZ_ne, hnil_eq_I ▸ hIatom⟩⟩
  tfae_have 4 → 5 := by
    rintro ⟨hprime, ⟨_, hcard2⟩ | ⟨hZne, hatom⟩⟩
    · left
      rw [isStarTwoGraph_iff]
      refine ⟨hcard2, ?_⟩
      ext A B
      rw [SimpleGraph.top_adj]
      refine ⟨fun h ↦ h.ne, fun hAB ↦ ?_⟩
      by_contra hnadj
      obtain ⟨K, hKI, hKJ, _, _, _, _⟩ := exists_path_two_of_not_annihilatorIdealGraph_adj hAB hnadj
      have h3 : (3 : ℕ∞) ≤ ENat.card (AnnihilatingIdealVertex R) := by
        let f : Fin 3 → AnnihilatingIdealVertex R
          | 0 => A
          | 1 => B
          | 2 => K
        have hf : Function.Injective f := by
          intro i j hij
          fin_cases i <;> fin_cases j <;> simp_all [f, hAB.symm, hKI.symm, hKJ.symm]
        have hc3 : ENat.card (Fin 3) = 3 := by rw [ENat.card_eq_coe_fintype_card]; rfl
        exact hc3.symm.trans_le (ENat.card_le_card_of_injective hf)
      rw [hcard2] at h3
      exact absurd h3 (by decide)
    · right
      let N : Ideal R := nilradical R
      have hN_mem : N ∈ nonzeroAnnihilatingIdeals R :=
        isAtom_mem_nonzeroAnnihilatingIdeals hnd hatom
      let Nv : AnnihilatingIdealVertex R := ⟨N, hN_mem⟩
      have hann_eq_N : ∀ {X : AnnihilatingIdealVertex R}, X ≠ Nv → X.1.annihilator = N := by
        intro X hXN
        have hnot_le : ¬ X.1 ≤ N := fun hle ↦
          hXN (Subtype.ext ((hatom.le_iff_eq X.2.1).mp hle))
        obtain ⟨b, hbX, hbN⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le
        have hle_N : X.1.annihilator ≤ N := by
          intro a ha
          rw [Submodule.mem_annihilator] at ha
          have hab0 : a * b = 0 := ha b hbX
          exact (hprime.mem_or_mem (hab0 ▸ N.zero_mem)).resolve_right hbN
        exact (hatom.le_iff_eq X.2.2).mp hle_N
      have hai_star : annihilatorIdealGraph R = SimpleGraph.starGraph Nv := by
        ext A B
        rw [SimpleGraph.starGraph_adj]
        refine ⟨fun hadj ↦ ⟨hadj.ne, ?_⟩, ?_⟩
        · by_contra! hnotN
          obtain ⟨hAN, hBN⟩ := hnotN
          have hnotA : ¬ A.1 ≤ N := fun hle ↦
            hAN (Subtype.ext ((hatom.le_iff_eq A.2.1).mp hle))
          have hnotB : ¬ B.1 ≤ N := fun hle ↦
            hBN (Subtype.ext ((hatom.le_iff_eq B.2.1).mp hle))
          obtain ⟨a, haA, haN⟩ := IsConcreteLE.not_le_iff_exists.mp hnotA
          obtain ⟨b, hbB, hbN⟩ := IsConcreteLE.not_le_iff_exists.mp hnotB
          have hab_notN : a * b ∉ N := fun h ↦ (hprime.mem_or_mem h).elim haN hbN
          have hab0 : a * b ≠ 0 := fun h ↦ hab_notN (h ▸ N.zero_mem)
          have hAB_ne : A.1 * B.1 ≠ ⊥ := fun hbot ↦
            hab0 (Ideal.mem_bot.mp (hbot ▸ Ideal.mul_mem_mul haA hbB))
          let ABv : AnnihilatingIdealVertex R :=
            ⟨A.1 * B.1, mul_mem_nonzeroAnnihilatingIdeals B.1 A.2 hAB_ne⟩
          have hAB_neN : ABv ≠ Nv := fun h ↦ hab_notN (by
            rw [← show A.1 * B.1 = N from congrArg Subtype.val h]
            exact Ideal.mul_mem_mul haA hbB)
          have hnadj : ¬ (annihilatorIdealGraph R).Adj A B :=
            (not_annihilatorIdealGraph_adj_iff hadj.ne).mpr
              (Or.inl ((hann_eq_N hAB_neN).trans (hann_eq_N hAN).symm))
          exact hnadj hadj
        · rintro ⟨hAB, rfl | rfl⟩
          · have hmul : Nv.1 * B.1 = ⊥ :=
              (ideal_mul_eq_bot_iff_le_ann Nv.1 B.1).mpr (hann_eq_N hAB.symm).symm.le
            exact annihilatorIdealGraph_adj_of_annihilatingIdealGraph_adj
              (annihilatingIdealGraph_adj.mpr ⟨hAB, hmul⟩)
          · have hmul : A.1 * Nv.1 = ⊥ := by
              rw [mul_comm]
              exact (ideal_mul_eq_bot_iff_le_ann Nv.1 A.1).mpr (hann_eq_N hAB).symm.le
            exact annihilatorIdealGraph_adj_of_annihilatingIdealGraph_adj
              (annihilatingIdealGraph_adj.mpr ⟨hAB, hmul⟩)
      have hex_y : ∃ y ∈ zeroDivisors R, y ∉ N := by
        by_contra! hall
        exact hZne (Set.Subset.antisymm nilradical_subset_zeroDivisors hall)
      obtain ⟨y, hyZ, hyN⟩ := hex_y
      have hy_pow_notN : ∀ n : ℕ, y ^ n ∉ N := fun n hmem ↦ hyN (hprime.mem_of_pow_mem n hmem)
      have hy_pow_mem : ∀ n : ℕ, Ideal.span {y ^ (n + 1)} ∈ nonzeroAnnihilatingIdeals R := by
        intro n
        have hyn0 : y ^ (n + 1) ≠ 0 := fun h0 ↦ hy_pow_notN (n + 1) (h0 ▸ N.zero_mem)
        have hle : Ideal.span {y ^ (n + 1)} ≤ Ideal.span {y} := by
          rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_span_singleton,
            pow_succ']
          exact ⟨y ^ n, rfl⟩
        have hy0 : y ≠ 0 := fun h0 ↦ hyN (h0 ▸ N.zero_mem)
        exact mem_nonzeroAnnihilatingIdeals_of_le (by simpa using hyn0) hle
          (span_singleton_mem_nonzeroAnnihilatingIdeals_of_mem_zeroDivisors hy0 hyZ)
      have hstrict : ∀ n : ℕ, Ideal.span {y ^ (n + 1)} ≠ Ideal.span {y ^ (n + 2)} := by
        intro n heq
        have hmem : y ^ (n + 1) ∈ Ideal.span {y ^ (n + 2)} :=
          heq ▸ Ideal.mem_span_singleton_self (y ^ (n + 1))
        obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hmem
        have hmul0 : y ^ (n + 1) * (1 - r * y) = 0 := by
          calc y ^ (n + 1) * (1 - r * y) = y ^ (n + 1) - y ^ (n + 2) * r := by ring
            _ = 0 := by rw [← hr, sub_self]
        have h1ry_N : 1 - r * y ∈ N :=
          (hprime.mem_or_mem (hmul0 ▸ N.zero_mem)).resolve_left (hy_pow_notN (n + 1))
        have hu_ry : IsUnit (r * y) := by
          have heq' : r * y = 1 - (1 - r * y) := by ring
          rw [heq']
          exact IsNilpotent.isUnit_one_sub h1ry_N
        have hu_y : IsUnit y := isUnit_of_mul_isUnit_right hu_ry
        obtain ⟨w, hw0, hyw⟩ := hyZ
        exact hw0 (hu_y.mul_right_eq_zero.mp hyw)
      let seq : ℕ → AnnihilatingIdealVertex R := fun n ↦ ⟨Ideal.span {y ^ (n + 1)}, hy_pow_mem n⟩
      have hseq_inj : Function.Injective seq := by
        have hlt_imp_ne : ∀ {i j : ℕ}, i < j → seq i ≠ seq j := by
          intro i j hij hseq
          have heq_ij : Ideal.span {y ^ (i + 1)} = Ideal.span {y ^ (j + 1)} :=
            congrArg Subtype.val hseq
          have hle1 : Ideal.span {y ^ (i + 2)} ≤ Ideal.span {y ^ (i + 1)} := by
            rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_span_singleton]
            exact ⟨y, by ring⟩
          have hle2 : Ideal.span {y ^ (j + 1)} ≤ Ideal.span {y ^ (i + 2)} := by
            obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hij)
            rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_span_singleton]
            exact ⟨y ^ k, by rw [Nat.succ_eq_add_one]; ring⟩
          exact hstrict i (le_antisymm (heq_ij.le.trans hle2) hle1)
        intro i j hij
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · exact absurd hij (hlt_imp_ne hlt)
        · rfl
        · exact absurd hij.symm (hlt_imp_ne hgt)
      exact (isStarInfGraph_iff (annihilatorIdealGraph R)).mpr
        ⟨Infinite.of_injective seq hseq_inj, ⟨Nv, hai_star⟩⟩
  tfae_have 5 → 6 := by
    intro h5
    have hstar_ai : IsStarGraph (annihilatorIdealGraph R) :=
      h5.elim isStarGraph_of_isStarTwoGraph isStarGraph_of_isStarInfGraph
    have hgtop : (annihilatorIdealGraph R).egirth = ⊤ := isStarGraph_egirth_eq_top hstar_ai
    have heq : annihilatingIdealGraph R = annihilatorIdealGraph R := by
      by_contra hne
      rcases annihilatorIdealGraph_egirth_eq_three_or_four (Ne.symm hne) with h3 | h4 <;>
        rw [hgtop] at * <;> exact absurd ‹_› (by decide)
    rcases h5 with htwo | hinf
    · exact Or.inl (heq.symm ▸ htwo)
    · right
      refine ⟨heq.symm ▸ hinf, ?_⟩
      intro hZeq
      have hinfV : Infinite (AnnihilatingIdealVertex R) :=
        ((isStarInfGraph_iff (annihilatorIdealGraph R)).mp hinf).1
      obtain ⟨I, _, hI2, hIstar, hcard_nil⟩ := exists_isAtom_starGraph_of_no_triangle hnr heq.symm
        (fun u v w ⟨huv, hvw, hwu⟩ ↦ by
          let c : (annihilatingIdealGraph R).Walk u u := .cons huv (.cons hvw (.cons hwu .nil))
          have hc : c.IsCycle := by
            rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
            dsimp [c]
            exact ⟨(SimpleGraph.Walk.IsPath.nil.cons (by simpa using hwu.ne)).cons
              (by simpa using ⟨hvw.ne, huv.symm.ne⟩), by simp⟩
          have hle3 : (annihilatingIdealGraph R).egirth ≤ 3 :=
            hc.egirth_le_length.trans_eq (by simp [c])
          rw [heq, hgtop] at hle3
          exact absurd hle3 (by decide))
      obtain ⟨s, hs⟩ := Cardinal.exists_finset_eq_card (α := AnnihilatingIdealVertex R)
        (Cardinal.ofNat_le_toENat.mp (by rw [ENat.card_eq_top_of_infinite]; exact le_top :
          (3 : ℕ∞) ≤ ENat.card (AnnihilatingIdealVertex R)))
      obtain ⟨a, b, c, hab, hac, hbc, _⟩ := Finset.card_eq_three.mp hs.symm
      have hU_in_S : ∀ U : AnnihilatingIdealVertex R, IsNilpotent U.1 := by
        let S := {K : AnnihilatingIdealVertex R | IsNilpotent K.1}
        have hI_nil : IsNilpotent I.1 := ⟨2, by rw [sq, Ideal.zero_eq_bot]; exact hI2⟩
        by_cases hexJ : ∃ J : S, J.1 ≠ I
        · obtain ⟨⟨J, hJ_nil⟩, hJI⟩ := hexJ
          have hunivS : ∀ K : S, K.1 = I ∨ K.1 = J := fun K ↦ by
            have hIJ_S : (⟨I, hI_nil⟩ : S) ≠ ⟨J, hJ_nil⟩ := fun h ↦
              hJI (congrArg Subtype.val h.symm)
            rcases eq_or_eq_of_card_le_two hcard_nil hIJ_S K with h1 | h1
            · exact Or.inl (congrArg Subtype.val h1)
            · exact Or.inr (congrArg Subtype.val h1)
          have hIJ_mul : I.1 * J.1 = ⊥ :=
            (annihilatingIdealGraph_adj.mp
              (hIstar.symm ▸ SimpleGraph.starGraph_adj.mpr ⟨hJI.symm, Or.inl rfl⟩)).2
          have hsup_nil : IsNilpotent (I.1 ⊔ J.1) := by
            obtain ⟨n, hn⟩ := hJ_nil
            rw [Ideal.zero_eq_bot] at hn
            have hsq_sup : (I.1 ⊔ J.1) ^ 2 = J.1 ^ 2 := by
              rw [sq, sq, Ideal.mul_sup, Ideal.sup_mul, Ideal.sup_mul, hI2, hIJ_mul,
                mul_comm J.1 I.1, hIJ_mul, bot_sup_eq, bot_sup_eq, bot_sup_eq]
            refine ⟨2 * n, ?_⟩
            rw [Ideal.zero_eq_bot, pow_mul, hsq_sup, ← pow_mul, mul_comm 2 n, pow_mul, hn,
              Ideal.bot_pow (by decide)]
          intro U
          have hU_le : U.1 ≤ I.1 ⊔ J.1 := by
            intro x hx
            by_cases hx0 : x = 0
            · exact hx0 ▸ (I.1 ⊔ J.1).zero_mem
            · have hx_mem : x ∈ nilradical R := by
                rw [← SetLike.mem_coe, hZeq]
                exact mem_zeroDivisors_of_mem_nonzeroAnnihilatingIdeals U.2 hx
              obtain ⟨n, hn⟩ := hx_mem
              have hx_nil : IsNilpotent (Ideal.span {x}) :=
                ⟨n, by rw [Ideal.span_singleton_pow, Ideal.mem_bot.mp hn,
                  Ideal.span_singleton_zero, Ideal.zero_eq_bot]⟩
              let Xv : S := ⟨⟨Ideal.span {x},
                mem_nonzeroAnnihilatingIdeals_of_isNilpotent (by simpa using hx0) hx_nil⟩, hx_nil⟩
              rcases hunivS Xv with h1 | h1
              · exact Submodule.mem_sup_left ((congrArg Subtype.val h1) ▸
                  Ideal.mem_span_singleton_self x)
              · exact Submodule.mem_sup_right ((congrArg Subtype.val h1) ▸
                  Ideal.mem_span_singleton_self x)
          obtain ⟨m, hm⟩ := hsup_nil
          rw [Ideal.zero_eq_bot] at hm
          refine ⟨m, ?_⟩
          rw [Ideal.zero_eq_bot, eq_bot_iff]
          have hp : ∀ k : ℕ, U.1 ^ k ≤ (I.1 ⊔ J.1) ^ k := fun k ↦ by
            induction k with
            | zero => exact le_rfl
            | succ k ih => rw [pow_succ, pow_succ]; exact Ideal.mul_mono ih hU_le
          exact (hp m).trans hm.le
        · push Not at hexJ
          intro U
          have hU_le : U.1 ≤ I.1 := by
            intro x hx
            by_cases hx0 : x = 0
            · exact hx0 ▸ I.1.zero_mem
            · have hx_mem : x ∈ nilradical R := by
                rw [← SetLike.mem_coe, hZeq]
                exact mem_zeroDivisors_of_mem_nonzeroAnnihilatingIdeals U.2 hx
              obtain ⟨n, hn⟩ := hx_mem
              have hx_nil : IsNilpotent (Ideal.span {x}) :=
                ⟨n, by rw [Ideal.span_singleton_pow, Ideal.mem_bot.mp hn,
                  Ideal.span_singleton_zero, Ideal.zero_eq_bot]⟩
              let Xv : S := ⟨⟨Ideal.span {x},
                mem_nonzeroAnnihilatingIdeals_of_isNilpotent (by simpa using hx0) hx_nil⟩, hx_nil⟩
              exact (congrArg Subtype.val (hexJ Xv)) ▸ Ideal.mem_span_singleton_self x
          exact ⟨2, by
            rw [Ideal.zero_eq_bot, sq, eq_bot_iff]
            exact (Ideal.mul_mono hU_le hU_le).trans hI2.le⟩
      let f : Fin 3 → {K : AnnihilatingIdealVertex R | IsNilpotent K.1}
        | 0 => ⟨a, hU_in_S a⟩
        | 1 => ⟨b, hU_in_S b⟩
        | 2 => ⟨c, hU_in_S c⟩
      have hf : Function.Injective f := by
        intro i j hij
        have hij' : (f i).1 = (f j).1 := congrArg Subtype.val hij
        fin_cases i <;> fin_cases j <;> dsimp [f] at hij'
        · rfl
        · exact absurd hij' hab
        · exact absurd hij' hac
        · exact absurd hij'.symm hab
        · rfl
        · exact absurd hij' hbc
        · exact absurd hij'.symm hac
        · exact absurd hij'.symm hbc
        · rfl
      have h3 : (3 : ℕ∞) ≤ ENat.card {K : AnnihilatingIdealVertex R | IsNilpotent K.1} := by
        have hc3 : ENat.card (Fin 3) = 3 := by rw [ENat.card_eq_coe_fintype_card]; rfl
        exact hc3.symm.trans_le (ENat.card_le_card_of_injective hf)
      exact absurd (h3.trans hcard_nil) (by decide)
  tfae_have 6 → 1 := by
    rintro (htwo | ⟨hinf, hZne⟩)
    · obtain ⟨hcard2, hag_top⟩ := (isStarTwoGraph_iff (annihilatingIdealGraph R)).mp htwo
      have hai_top : annihilatorIdealGraph R = ⊤ :=
        top_unique (hag_top ▸ annihilatingIdealGraph_le_annihilatorIdealGraph)
      exact isStarGraph_of_isStarTwoGraph
        ((isStarTwoGraph_iff (annihilatorIdealGraph R)).mpr ⟨hcard2, hai_top⟩)
    · have hstar_ag : IsStarGraph (annihilatingIdealGraph R) :=
        isStarGraph_of_isStarInfGraph hinf
      have heq : annihilatorIdealGraph R = annihilatingIdealGraph R := by
        by_contra hne
        exact hZne (nilradical_eq_zeroDivisors_of_isStarGraph_of_ne hne hstar_ag)
      exact heq ▸ hstar_ag
  tfae_finish

private lemma zmod8_ideal_cases (I : Ideal (ZMod 8)) :
    I = ⊥ ∨ I = Ideal.span {(2 : ZMod 8)} ∨ I = Ideal.span {(4 : ZMod 8)} ∨ I = ⊤ := by
  let f : ℤ →+* ZMod 8 := Int.castRingHom (ZMod 8)
  have hmap : (I.comap f).map f = I :=
    Ideal.map_comap_of_surjective f (ZMod.ringHom_surjective f) I
  let g : ℤ := Submodule.IsPrincipal.generator (I.comap f)
  have hspan : I = Ideal.span {f g} := by
    rw [← hmap, (Submodule.IsPrincipal.span_singleton_generator (I.comap f)).symm, Ideal.map_span,
      Set.image_singleton]
  rw [hspan]
  obtain ⟨k, hk, heqk⟩ : ∃ k : ℕ, k < 8 ∧ (k : ZMod 8) = f g :=
    ⟨(f g).val, ZMod.val_lt (f g), ZMod.natCast_zmod_val (f g)⟩
  rw [← heqk]
  have hunit_span : ∀ u : ZMod 8, IsUnit u → Ideal.span {u} = ⊤ := fun _ hu ↦
    Ideal.span_singleton_eq_top.mpr hu
  interval_cases k
  · exact Or.inl Ideal.span_singleton_zero
  · exact Or.inr (Or.inr (Or.inr (hunit_span 1 isUnit_one)))
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inr (hunit_span 3 (by decide))))
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (hunit_span 5 (by decide))))
  · right; left
    apply le_antisymm
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_span_singleton]
      exact ⟨3, by decide⟩
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_span_singleton]
      exact ⟨3, by decide⟩
  · exact Or.inr (Or.inr (Or.inr (hunit_span 7 (by decide))))

/-- Witness on `ℤ/8ℤ` for the two-vertex branch of
`annihilatorIdealGraph_egirth_eq_top_tfae_of_not_isReduced`: `ℤ/8ℤ` is non-reduced with
`Z(R) = Nil(R) = (2)`, `|𝔸(R)*| = 2`, and `𝔸𝔾(ℤ/8ℤ) = A_I(ℤ/8ℤ) ≃g K_{1, 1}`. -/
theorem example_zmod8_starTwo :
    ¬ IsReduced (ZMod 8) ∧
      (nilradical (ZMod 8)).IsPrime ∧
      (nilradical (ZMod 8) : Set (ZMod 8)) = zeroDivisors (ZMod 8) ∧
      ENat.card (AnnihilatingIdealVertex (ZMod 8)) = 2 ∧
      IsStarTwoGraph (annihilatorIdealGraph (ZMod 8)) ∧
      annihilatingIdealGraph (ZMod 8) = annihilatorIdealGraph (ZMod 8) := by
  have : Nontrivial (ZMod 8) := ⟨⟨0, 1, by decide⟩⟩
  have hnr : ¬ IsReduced (ZMod 8) := fun hred ↦
    absurd (IsReduced.eq_zero (4 : ZMod 8) ⟨2, by decide⟩) (by decide)
  let I₂ : Ideal (ZMod 8) := Ideal.span {(2 : ZMod 8)}
  let I₄ : Ideal (ZMod 8) := Ideal.span {(4 : ZMod 8)}
  have hI2_mem : I₂ ∈ nonzeroAnnihilatingIdeals (ZMod 8) :=
    span_singleton_mem_nonzeroAnnihilatingIdeals_iff.mpr ⟨by decide, 4, by decide, by decide⟩
  have hI4_mem : I₄ ∈ nonzeroAnnihilatingIdeals (ZMod 8) :=
    span_singleton_mem_nonzeroAnnihilatingIdeals_iff.mpr ⟨by decide, 2, by decide, by decide⟩
  let v₂ : AnnihilatingIdealVertex (ZMod 8) := ⟨I₂, hI2_mem⟩
  let v₄ : AnnihilatingIdealVertex (ZMod 8) := ⟨I₄, hI4_mem⟩
  have hv_ne : v₂ ≠ v₄ := fun h ↦ by
    have hmem : (2 : ZMod 8) ∈ I₄ := by
      rw [← show I₂ = I₄ from congrArg Subtype.val h]
      exact Ideal.mem_span_singleton_self 2
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hmem
    revert r
    decide
  have huniv : ∀ v : AnnihilatingIdealVertex (ZMod 8), v = v₂ ∨ v = v₄ := by
    intro v
    rcases zmod8_ideal_cases v.1 with h0 | h2 | h4 | htop
    · exact absurd h0 v.2.1
    · exact Or.inl (Subtype.ext h2)
    · exact Or.inr (Subtype.ext h4)
    · exact absurd htop (ne_top_of_mem_nonzeroAnnihilatingIdeals v.2)
  have hcard2 : ENat.card (AnnihilatingIdealVertex (ZMod 8)) = 2 :=
    card_eq_two_of_pair_univ hv_ne huniv
  have hZ_eq : (nilradical (ZMod 8) : Set (ZMod 8)) = zeroDivisors (ZMod 8) := by
    refine Set.Subset.antisymm nilradical_subset_zeroDivisors ?_
    intro x hx
    rw [SetLike.mem_coe]
    refine ⟨3, Ideal.mem_bot.mpr ?_⟩
    obtain ⟨y, hy0, hxy⟩ := hx
    revert x y
    decide
  have hprime : (nilradical (ZMod 8)).IsPrime := isPrime_nilradical_of_eq_zeroDivisors hZ_eq
  have htfae := annihilatorIdealGraph_egirth_eq_top_tfae_of_not_isReduced hnr
    (by rw [hcard2] : 2 ≤ ENat.card (AnnihilatingIdealVertex (ZMod 8)))
  have h4 : (nilradical (ZMod 8)).IsPrime ∧
      (((nilradical (ZMod 8) : Set (ZMod 8)) = zeroDivisors (ZMod 8) ∧
          ENat.card (AnnihilatingIdealVertex (ZMod 8)) = 2) ∨
        ((nilradical (ZMod 8) : Set (ZMod 8)) ≠ zeroDivisors (ZMod 8) ∧
          IsAtom (nilradical (ZMod 8)))) := ⟨hprime, Or.inl ⟨hZ_eq, hcard2⟩⟩
  have h5 := (htfae.out 4 5).mp h4
  have h3 := (htfae.out 4 3).mp h4
  have htwo : IsStarTwoGraph (annihilatorIdealGraph (ZMod 8)) := by
    rcases h5 with htwo | hinf
    · exact htwo
    · exfalso
      have hinfV := ((isStarInfGraph_iff _).mp hinf).1
      have htop : ENat.card (AnnihilatingIdealVertex (ZMod 8)) = ⊤ := ENat.card_eq_top_of_infinite
      rw [hcard2] at htop
      exact absurd htop (by decide)
  exact ⟨hnr, hprime, hZ_eq, hcard2, htwo, h3.1⟩

end NonReducedInfiniteGirth

end Papers.arxiv_1707_04697
