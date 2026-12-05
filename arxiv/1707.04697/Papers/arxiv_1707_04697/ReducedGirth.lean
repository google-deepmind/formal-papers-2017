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

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Rat.Init
public import Papers.arxiv_1707_04697.Defs
public import Papers.arxiv_1707_04697.ReducedIdentical

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Papers.arxiv_1707_04697.GirthFour

/-!
# Girth Four and Polynomial Example for Reduced Rings

This module formalizes the girth-four characterization and the polynomial quotient example
$K[X, Y] / (XY)$ for reduced rings in Section 3 of Nikmehr and Hosseini, *More on the
Annihilator-Ideal Graph of a Commutative Ring* (`arXiv:1707.04697v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1707_04697.star_condition4_counterexample`:
  witness on $\mathbb{Q} \times \mathbb{Q}$ showing that $|\mathrm{Min}(R)| = 2$ alone does not
  imply $\mathrm{gr}(A_I(R)) = 4$.
- `Papers.arxiv_1707_04697.annihilatorIdealGraph_egirth_eq_four_tfae_of_isReduced`:
  six-way equivalence for $\mathrm{gr}(A_I(R)) = 4$ in reduced rings (excluding star graphs).
- `Papers.arxiv_1707_04697.Example4Ring`,
  `Papers.arxiv_1707_04697.example4InlX`,
  `Papers.arxiv_1707_04697.example4InlY`, and
  `Papers.arxiv_1707_04697.example4_properties`:
  the polynomial quotient $K[X, Y] / (XY)$ over a field $K$ with $|\mathrm{Min}(R)| = 2$,
  $\mathrm{gr}(A_I(R)) = \mathrm{gr}(\mathbb{AG}(R)) = 4$, and complete-bipartite decomposition
  into two infinite parts.

## Source correspondence

- Section 3 (`arXiv:1707.04697v1`, Theorem 17 and Example 18): girth-four characterization and
  polynomial example $K[X, Y] / (XY)$ for reduced rings. Condition `(4)` of Theorem 17 states
  $|\mathrm{Min}(R)| = 2$ without excluding star graphs ($R \cong F \times D$, such as
  $\mathbb{Q} \times \mathbb{Q}$ or $\mathbb{Q} \times \mathbb{Z}$, where
  $\mathrm{gr}(A_I(R)) = \infty$); the amended condition `(4)` requires
  `¬ IsStarGraph (annihilatingIdealGraph R)`.
-/

@[expose] public section

universe u

namespace Papers.arxiv_1707_04697

section ReducedGirthHelpers

private lemma pow_eq_zero' {M : Type*} [MonoidWithZero M] [NoZeroDivisors M] [Nontrivial M]
    {x : M} {n : ℕ} (h : x ^ n = 0) : x = 0 := by
  induction n with
  | zero => rw [pow_zero] at h; exact absurd h one_ne_zero
  | succ k ih =>
    rw [pow_succ] at h
    exact (mul_eq_zero.mp h).elim ih id

private lemma prod_mul_ideal {R S : Type*} [CommRing R] [CommRing S] (I₁ I₂ : Ideal R)
    (J₁ J₂ : Ideal S) :
    Ideal.prod I₁ J₁ * Ideal.prod I₂ J₂ = Ideal.prod (I₁ * I₂) (J₁ * J₂) := by
  rw [Ideal.ideal_prod_eq (Ideal.prod I₁ J₁ * Ideal.prod I₂ J₂), Ideal.map_mul, Ideal.map_mul,
    Ideal.map_fst_prod, Ideal.map_fst_prod, Ideal.map_snd_prod, Ideal.map_snd_prod]

private lemma annihilator_prod_ideal {R S : Type*} [CommRing R] [CommRing S] (I : Ideal R)
    (J : Ideal S) :
    (Ideal.prod I J).annihilator = Ideal.prod I.annihilator J.annihilator := by
  ext ⟨x, y⟩
  simp only [Submodule.mem_annihilator, Ideal.mem_prod, smul_eq_mul, Prod.forall, Prod.mk_mul_mk,
    Prod.mk_eq_zero]
  exact ⟨fun h ↦ ⟨fun a ha ↦ (h a 0 ⟨ha, J.zero_mem⟩).1, fun b hb ↦ (h 0 b ⟨I.zero_mem, hb⟩).2⟩,
    fun ⟨hx, hy⟩ a b ⟨ha, hb⟩ ↦ ⟨hx a ha, hy b hb⟩⟩

private lemma field_ideal_cases {F : Type*} [CommRing F] (hF : IsField F) (J : Ideal F) :
    J = ⊥ ∨ J = ⊤ := by
  by_cases hJ : J = ⊥
  · exact Or.inl hJ
  · right
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hJ
    obtain ⟨y, hy⟩ := hF.mul_inv_cancel hx0
    rw [Ideal.eq_top_iff_one]
    exact hy ▸ J.mul_mem_right y hx

private lemma egirth_eq_three_of_triangle {V : Type*} {G : SimpleGraph V} {x y z : V}
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x) : G.egirth = 3 := by
  let c : G.Walk x x := .cons hxy (.cons hyz (.cons hzx .nil))
  have hc : c.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
    dsimp [c]
    exact ⟨(SimpleGraph.Walk.IsPath.nil.cons (by simpa using hzx.ne)).cons
      (by simpa using ⟨hyz.ne, hxy.symm.ne⟩), by simp⟩
  exact le_antisymm (hc.egirth_le_length.trans_eq (by simp [c])) SimpleGraph.three_le_egirth

private lemma annihilatingIdealGraph_egirth_eq_three_of_three_le_minimalPrimes
    {R : Type u} [CommRing R] [IsReduced R] (h3 : 3 ≤ ENat.card (minimalPrimes R)) :
    (annihilatingIdealGraph R).egirth = 3 := by
  obtain ⟨x, y, z, hx0, hy0, hz0, hxy, hyz, hxz⟩ :=
    exists_three_orthogonal_of_three_le_card_minimalPrimes h3
  have hmem : ∀ u : R, u ≠ 0 → ∀ v : R, v ≠ 0 → u * v = 0 →
      Ideal.span {u} ∈ nonzeroAnnihilatingIdeals R := fun u hu0 v hv0 huv ↦
    ⟨by simpa using hu0, (Submodule.ne_bot_iff _).mpr ⟨v, by
      rw [Submodule.mem_annihilator_span_singleton, smul_eq_mul, mul_comm]; exact huv, hv0⟩⟩
  let Ix : AnnihilatingIdealVertex R := ⟨Ideal.span {x}, hmem x hx0 y hy0 hxy⟩
  let Iy : AnnihilatingIdealVertex R := ⟨Ideal.span {y}, hmem y hy0 z hz0 hyz⟩
  let Iz : AnnihilatingIdealVertex R := ⟨Ideal.span {z}, hmem z hz0 x hx0 (mul_comm x z ▸ hxz)⟩
  have hne : ∀ (u v : R) (hu0 : u ≠ 0) (hv0 : v ≠ 0) (huv : u * v = 0),
      (⟨Ideal.span {u}, hmem u hu0 v hv0 huv⟩ : AnnihilatingIdealVertex R) ≠
      ⟨Ideal.span {v}, hmem v hv0 u hu0 (mul_comm u v ▸ huv)⟩ := fun u v hu0 _ huv heq ↦ by
    have hval : Ideal.span {u} = Ideal.span {v} := congrArg Subtype.val heq
    have hu_mem : u ∈ Ideal.span {v} := hval ▸ Ideal.mem_span_singleton_self u
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hu_mem
    have hsq : (v * r) * (v * r) = 0 := by
      calc (v * r) * (v * r) = ((v * r) * v) * r := by ring
        _ = 0 * r := by rw [huv]
        _ = 0 := zero_mul r
    exact hu0 (IsReduced.eq_zero (v * r) ⟨2, by rw [sq]; exact hsq⟩)
  have hxy_ne : Ix ≠ Iy := hne x y hx0 hy0 hxy
  have hyz_ne : Iy ≠ Iz := hne y z hy0 hz0 hyz
  have hzx_ne : Iz ≠ Ix := hne z x hz0 hx0 (mul_comm x z ▸ hxz)
  have hmul : ∀ u v : R, u * v = 0 → Ideal.span {u} * Ideal.span {v} = (⊥ : Ideal R) :=
    fun u v huv ↦ by rw [Ideal.span_singleton_mul_span_singleton, huv, Ideal.span_singleton_zero]
  exact egirth_eq_three_of_triangle
    (annihilatingIdealGraph_adj.mpr ⟨hxy_ne, hmul x y hxy⟩)
    (annihilatingIdealGraph_adj.mpr ⟨hyz_ne, hmul y z hyz⟩)
    (annihilatingIdealGraph_adj.mpr ⟨hzx_ne, hmul z x (mul_comm x z ▸ hxz)⟩)

/-- A reduced non-domain whose `𝔸𝔾(R)` does not have girth `3` has exactly two minimal primes. -/
theorem card_minimalPrimes_eq_two_of_egirth_ne_three {R : Type u} [CommRing R] [Nontrivial R]
    (hnd : ¬ IsDomain R) [IsReduced R] (hne3 : (annihilatingIdealGraph R).egirth ≠ 3) :
    ENat.card (minimalPrimes R) = 2 := by
  have hge2 := two_le_card_minimalPrimes_of_isReduced hnd
  by_contra hne2
  have hge3 : 3 ≤ ENat.card (minimalPrimes R) := by
    rcases eq_or_ne (ENat.card (minimalPrimes R)) ⊤ with htop | hntop
    · rw [htop]; decide
    · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hntop
      rw [← hn] at hge2 hne2 ⊢
      have hn2 : 2 ≤ n := ENat.natCast_le_natCast.mp hge2
      have hnne : n ≠ 2 := fun h ↦ hne2 (by rw [h]; rfl)
      have hn3 : 3 ≤ n := by omega
      exact ENat.natCast_le_natCast.mpr hn3
  exact hne3 (annihilatingIdealGraph_egirth_eq_three_of_three_le_minimalPrimes hge3)

private lemma completeBipartiteIso_of_minimalPrimes_pair {R : Type u} [CommRing R]
    {p₁ p₂ : Ideal R} (hp₁ : p₁ ∈ minimalPrimes R) (hp₂ : p₂ ∈ minimalPrimes R)
    (hinf : p₁ ⊓ p₂ = ⊥) (hann12 : p₁.annihilator = p₂) (hann21 : p₂.annihilator = p₁) :
    Nonempty (annihilatingIdealGraph R ≃g completeBipartiteGraph
      ({I : AnnihilatingIdealVertex R | I.1 ≤ p₁} : Set (AnnihilatingIdealVertex R))
      ({I : AnnihilatingIdealVertex R | I.1 ≤ p₂} : Set (AnnihilatingIdealVertex R))) := by
  let V₁ : Set (AnnihilatingIdealVertex R) := {I | I.1 ≤ p₁}
  let V₂ : Set (AnnihilatingIdealVertex R) := {I | I.1 ≤ p₂}
  classical
  let toFun : AnnihilatingIdealVertex R → V₁ ⊕ V₂ := fun I ↦
    if h : I.1 ≤ p₁ then Sum.inl ⟨I, h⟩
    else Sum.inr ⟨I, (vertex_trichotomy_of_pair hp₁ hp₂ hinf hann12 hann21 I).resolve_left
      (fun h' ↦ h h'.1) |>.1⟩
  let invFun : V₁ ⊕ V₂ → AnnihilatingIdealVertex R
    | Sum.inl I => I.1
    | Sum.inr J => J.1
  have left_inv : Function.LeftInverse invFun toFun := fun I ↦ by
    dsimp [toFun, invFun]
    split_ifs <;> rfl
  have right_inv : Function.RightInverse invFun toFun := fun x ↦ by
    rcases x with ⟨I, hI⟩ | ⟨J, hJ⟩
    · change I.1 ≤ p₁ at hI
      simp [toFun, invFun, hI]
    · have hnJ : ¬ J.1 ≤ p₁ :=
        (vertex_trichotomy_of_pair hp₁ hp₂ hinf hann12 hann21 J).resolve_left
          (fun h' ↦ h'.2.1 hJ) |>.2.1
      simp [toFun, invFun, hnJ]
  let e : AnnihilatingIdealVertex R ≃ V₁ ⊕ V₂ :=
    { toFun := toFun, invFun := invFun, left_inv := left_inv, right_inv := right_inv }
  have hadj : ∀ I J : AnnihilatingIdealVertex R,
      (completeBipartiteGraph V₁ V₂).Adj (e I) (e J) ↔ (annihilatingIdealGraph R).Adj I J := by
    intro I J
    rcases vertex_trichotomy_of_pair hp₁ hp₂ hinf hann12 hann21 I with
      ⟨hIp1, hnIp2, _⟩ | ⟨hIp2, hnIp1, _⟩ <;>
      rcases vertex_trichotomy_of_pair hp₁ hp₂ hinf hann12 hann21 J with
      ⟨hJp1, hnJp2, _⟩ | ⟨hJp2, hnJp1, _⟩
    · have h1 : e I = Sum.inl ⟨I, hIp1⟩ := by simp [e, toFun, hIp1]
      have h2' : e J = Sum.inl ⟨J, hJp1⟩ := by simp [e, toFun, hJp1]
      have hadj_lhs : ¬ (completeBipartiteGraph V₁ V₂).Adj (e I) (e J) := by
        rw [h1, h2']
        simp
      rw [eq_false hadj_lhs, false_iff]
      intro hadj
      have hmul : I.1 * J.1 = ⊥ := (annihilatingIdealGraph_adj.mp hadj).2
      have hIJ_le : I.1 ≤ p₂ := by
        have hle : I.1 * J.1 ≤ p₂ := hmul ▸ bot_le
        rcases hp₂.isPrime.mul_le.mp hle with h | h
        · exact h
        · exact absurd h hnJp2
      exact hnIp2 hIJ_le
    · have h1 : e I = Sum.inl ⟨I, hIp1⟩ := by simp [e, toFun, hIp1]
      have h2' : e J = Sum.inr ⟨J, hJp2⟩ := by simp [e, toFun, hnJp1]
      have hadj_lhs : (completeBipartiteGraph V₁ V₂).Adj (e I) (e J) := by
        rw [h1, h2']
        simp
      rw [eq_true hadj_lhs, true_iff]
      refine annihilatingIdealGraph_adj.mpr
        ⟨fun heq ↦ hnJp1 ((congrArg Subtype.val heq) ▸ hIp1), ?_⟩
      exact eq_bot_iff.mpr (Ideal.mul_le_inf.trans (hinf ▸ inf_le_inf hIp1 hJp2))
    · have h1 : e I = Sum.inr ⟨I, hIp2⟩ := by simp [e, toFun, hnIp1]
      have h2' : e J = Sum.inl ⟨J, hJp1⟩ := by simp [e, toFun, hJp1]
      have hadj_lhs : (completeBipartiteGraph V₁ V₂).Adj (e I) (e J) := by
        rw [h1, h2']
        simp
      rw [eq_true hadj_lhs, true_iff]
      refine annihilatingIdealGraph_adj.mpr
        ⟨fun heq ↦ hnIp1 ((congrArg Subtype.val heq).symm ▸ hJp1), ?_⟩
      exact eq_bot_iff.mpr (Ideal.mul_le_inf.trans (by
        rw [← hinf, inf_comm]; exact inf_le_inf hJp1 hIp2))
    · have h1 : e I = Sum.inr ⟨I, hIp2⟩ := by simp [e, toFun, hnIp1]
      have h2' : e J = Sum.inr ⟨J, hJp2⟩ := by simp [e, toFun, hnJp1]
      have hadj_lhs : ¬ (completeBipartiteGraph V₁ V₂).Adj (e I) (e J) := by
        rw [h1, h2']
        simp
      rw [eq_false hadj_lhs, false_iff]
      intro hadj
      have hmul : I.1 * J.1 = ⊥ := (annihilatingIdealGraph_adj.mp hadj).2
      have hIJ_le : I.1 ≤ p₁ := by
        have hle : I.1 * J.1 ≤ p₁ := hmul ▸ bot_le
        rcases hp₁.isPrime.mul_le.mp hle with h | h
        · exact h
        · exact absurd h hnJp1
      exact hnIp1 hIJ_le
  exact ⟨{ toEquiv := e, map_rel_iff' := hadj _ _ }⟩

/-- When `R` is reduced with `|Min(R)| = 2`, `𝔸𝔾(R)` is a complete bipartite graph with two
nonempty parts. -/
theorem completeBipartite_of_card_minimalPrimes_eq_two {R : Type u} [CommRing R]
    [IsReduced R] (h2 : ENat.card (minimalPrimes R) = 2) :
    ∃ (V₁ V₂ : Type u), Nonempty V₁ ∧ Nonempty V₂ ∧
      Nonempty (annihilatingIdealGraph R ≃g completeBipartiteGraph V₁ V₂) := by
  obtain ⟨p₁, p₂, hp₁, hp₂, _, _, hinf, hann12, hann21, hp1_0, hp2_0⟩ :=
    minimalPrimes_pair_structure h2
  let u₁ : AnnihilatingIdealVertex R := ⟨p₁, hp1_0, by rw [hann12]; exact hp2_0⟩
  let u₂ : AnnihilatingIdealVertex R := ⟨p₂, hp2_0, by rw [hann21]; exact hp1_0⟩
  exact ⟨{I : AnnihilatingIdealVertex R | I.1 ≤ p₁},
    {I : AnnihilatingIdealVertex R | I.1 ≤ p₂},
    ⟨⟨u₁, (le_rfl : u₁.1 ≤ p₁)⟩⟩,
    ⟨⟨u₂, (le_rfl : u₂.1 ≤ p₂)⟩⟩,
    completeBipartiteIso_of_minimalPrimes_pair hp₁ hp₂ hinf hann12 hann21⟩

private lemma two_le_card_of_not_subsingleton {V : Type*} (hnot : ¬ Subsingleton V) :
    2 ≤ ENat.card V := by
  rw [not_subsingleton_iff_nontrivial] at hnot
  obtain ⟨a, b, hab⟩ := exists_pair_ne V
  let f : Bool → V := fun t ↦ if t then a else b
  have hf : Function.Injective f := by rintro ⟨⟩ ⟨⟩ h <;> simp [f, hab, hab.symm] at h ⊢
  have h2 : ENat.card Bool = 2 := by rw [ENat.card_eq_coe_fintype_card]; rfl
  exact h2.symm.trans_le (ENat.card_le_card_of_injective hf)

private lemma isStarGraph_of_completeBipartite_subsingleton {V : Type u} {G : SimpleGraph V}
    {V₁ V₂ : Type u} (hv1 : Nonempty V₁) (hv2 : Nonempty V₂)
    (e : G ≃g completeBipartiteGraph V₁ V₂) (hsub : Subsingleton V₁ ∨ Subsingleton V₂) :
    IsStarGraph G := by
  rw [isStarGraph_iff_exists_iso_completeBipartiteGraph]
  rcases hsub with hs1 | hs2
  · obtain ⟨v₁⟩ := hv1
    let e₁ : V₁ ≃ Unit :=
      { toFun := fun _ ↦ ()
        invFun := fun _ ↦ v₁
        left_inv := fun a ↦ (Subsingleton.elim a v₁).symm
        right_inv := by rintro ⟨⟩; rfl }
    refine ⟨V₂, ⟨e.trans ?_⟩⟩
    exact
      { toEquiv := e₁.sumCongr (Equiv.refl V₂)
        map_rel_iff' := by
          rintro (a | b) (a' | b') <;> simp [completeBipartiteGraph_adj] }
  · obtain ⟨v₂⟩ := hv2
    let e₂ : V₂ ≃ Unit :=
      { toFun := fun _ ↦ ()
        invFun := fun _ ↦ v₂
        left_inv := fun b ↦ (Subsingleton.elim b v₂).symm
        right_inv := by rintro ⟨⟩; rfl }
    refine ⟨V₁, ⟨e.trans ?_⟩⟩
    exact
      { toEquiv := ((Equiv.refl V₁).sumCongr e₂).trans (Equiv.sumComm V₁ Unit)
        map_rel_iff' := by
          rintro (a | b) (a' | b') <;> simp [completeBipartiteGraph_adj] }

/-- A complete bipartite star graph with nonempty parts has at least one subsingleton part. -/
theorem subsingleton_of_isStarGraph_completeBipartite {V₁ V₂ : Type u}
    (_hv1 : Nonempty V₁) (_hv2 : Nonempty V₂)
    (hstar : IsStarGraph (completeBipartiteGraph V₁ V₂)) :
    Subsingleton V₁ ∨ Subsingleton V₂ := by
  by_contra hnot
  rw [not_or] at hnot
  obtain ⟨hn1, hn2⟩ := hnot
  have hcb : IsCompleteBipartiteTwoGe (completeBipartiteGraph V₁ V₂) :=
    ⟨V₁, V₂, two_le_card_of_not_subsingleton hn1, two_le_card_of_not_subsingleton hn2,
      ⟨SimpleGraph.Iso.refl⟩⟩
  have h4 := isCompleteBipartiteTwoGe_egirth_eq_four hcb
  have htop := isStarGraph_egirth_eq_top hstar
  rw [h4] at htop
  exact absurd htop (by decide)

/-- A direct product of two integral domains has exactly two minimal prime ideals. -/
theorem minimalPrimes_prod_card_eq_two {A B : Type*} [CommRing A] [CommRing B]
    [IsDomain A] [IsDomain B] :
    ENat.card (minimalPrimes (A × B)) = 2 := by
  let p₁ : Ideal (A × B) := Ideal.prod (⊥ : Ideal A) (⊤ : Ideal B)
  let p₂ : Ideal (A × B) := Ideal.prod (⊤ : Ideal A) (⊥ : Ideal B)
  have hp1_prime : p₁.IsPrime := by
    refine ⟨fun htop ↦ ?_, fun {x y} hxy ↦ ?_⟩
    · have h1 : ((1 : A), (1 : B)) ∈ p₁ := htop ▸ Submodule.mem_top
      rw [Ideal.mem_prod, Ideal.mem_bot] at h1
      exact one_ne_zero h1.1
    · rw [Ideal.mem_prod, Ideal.mem_bot] at hxy ⊢
      rcases mul_eq_zero.mp hxy.1 with hx | hy
      · exact Or.inl ⟨hx, Submodule.mem_top⟩
      · exact Or.inr ⟨hy, Submodule.mem_top⟩
  have hp2_prime : p₂.IsPrime := by
    refine ⟨fun htop ↦ ?_, fun {x y} hxy ↦ ?_⟩
    · have h1 : ((1 : A), (1 : B)) ∈ p₂ := htop ▸ Submodule.mem_top
      rw [Ideal.mem_prod, Ideal.mem_bot] at h1
      exact one_ne_zero h1.2
    · rw [Ideal.mem_prod, Ideal.mem_bot] at hxy ⊢
      rcases mul_eq_zero.mp hxy.2 with hx | hy
      · exact Or.inl ⟨Submodule.mem_top, hx⟩
      · exact Or.inr ⟨Submodule.mem_top, hy⟩
  have huniv : minimalPrimes (A × B) = {p₁, p₂} := by
    ext q
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hq
      have hmul : p₁ * p₂ ≤ q := by
        rw [prod_mul_ideal, Ideal.bot_mul, Ideal.mul_bot, Ideal.prod_bot_bot]
        exact bot_le
      rcases hq.isPrime.mul_le.mp hmul with h1 | h2
      · exact Or.inl (le_antisymm (hq.2 ⟨hp1_prime, bot_le⟩ h1) h1)
      · exact Or.inr (le_antisymm (hq.2 ⟨hp2_prime, bot_le⟩ h2) h2)
    · rintro (rfl | rfl)
      · refine ⟨⟨hp1_prime, bot_le⟩, fun r ⟨hr_prime, _⟩ hr_le ↦ ?_⟩
        have h01 : ((0 : A), (1 : B)) ∈ r := by
          have hmul : ((1 : A), (0 : B)) * ((0 : A), (1 : B)) ∈ r := by
            rw [Prod.mk_mul_mk, one_mul, zero_mul]
            exact r.zero_mem
          rcases hr_prime.mem_or_mem hmul with h10 | h01
          · exfalso
            have h10' := hr_le h10
            rw [Ideal.mem_prod, Ideal.mem_bot] at h10'
            exact one_ne_zero h10'.1
          · exact h01
        intro ⟨a, b⟩ hab
        rw [Ideal.mem_prod, Ideal.mem_bot] at hab
        rcases hab with ⟨rfl, _⟩
        simpa using r.mul_mem_left ((0 : A), b) h01
      · refine ⟨⟨hp2_prime, bot_le⟩, fun r ⟨hr_prime, _⟩ hr_le ↦ ?_⟩
        have h10 : ((1 : A), (0 : B)) ∈ r := by
          have hmul : ((1 : A), (0 : B)) * ((0 : A), (1 : B)) ∈ r := by
            rw [Prod.mk_mul_mk, one_mul, zero_mul]
            exact r.zero_mem
          rcases hr_prime.mem_or_mem hmul with h10 | h01
          · exact h10
          · exfalso
            have h01' := hr_le h01
            rw [Ideal.mem_prod, Ideal.mem_bot] at h01'
            exact one_ne_zero h01'.2
        intro ⟨a, b⟩ hab
        rw [Ideal.mem_prod, Ideal.mem_bot] at hab
        rcases hab with ⟨_, rfl⟩
        simpa using r.mul_mem_left (a, (0 : B)) h10
  have hpne : p₁ ≠ p₂ := fun h ↦ by
    have h10 : ((1 : A), (0 : B)) ∈ p₁ := h ▸ (by
      change ((1 : A), (0 : B)) ∈ Ideal.prod (⊤ : Ideal A) (⊥ : Ideal B)
      rw [Ideal.mem_prod]; exact ⟨Submodule.mem_top, Ideal.zero_mem _⟩)
    rw [Ideal.mem_prod] at h10
    exact one_ne_zero (Ideal.mem_bot.mp h10.1)
  rw [huniv]
  classical
  let e2 : ({p₁, p₂} : Set (Ideal (A × B))) ≃ Bool :=
    { toFun := fun q ↦ decide (q.1 = p₁)
      invFun := fun b ↦ if b then ⟨p₁, Or.inl rfl⟩ else ⟨p₂, Or.inr rfl⟩
      left_inv := fun ⟨q, hq⟩ ↦ by rcases hq with rfl | rfl <;> simp [hpne.symm]
      right_inv := by rintro ⟨⟩ <;> simp [hpne.symm] }
  exact (ENat.card_congr e2).trans (by rw [ENat.card_eq_coe_fintype_card]; rfl)

/-- For a field `F` and an integral domain `D`, `𝔸𝔾(F × D)` is a star graph. -/
theorem prod_field_domain_isStarGraph {F D : Type u} [CommRing F] [CommRing D]
    (hF : IsField F) [IsDomain D] :
    IsStarGraph (annihilatingIdealGraph (F × D)) := by
  have hntF : Nontrivial F := let ⟨x, y, hxy⟩ := hF.exists_pair_ne; ⟨⟨x, y, hxy⟩⟩
  let _ : Nontrivial F := hntF
  have huniv : ∀ K : AnnihilatingIdealVertex (F × D),
      K.1 = Ideal.prod (⊤ : Ideal F) (⊥ : Ideal D) ∨
      ∃ J : Ideal D, J ≠ ⊥ ∧ K.1 = Ideal.prod (⊥ : Ideal F) J := by
    intro K
    have hK_prod := Ideal.ideal_prod_eq K.1
    rcases field_ideal_cases hF (K.1.map (RingHom.fst F D)) with hA | hA
    · right
      refine ⟨K.1.map (RingHom.snd F D), fun hB ↦ K.2.1 (by
        rw [hK_prod, hA, hB, Ideal.prod_bot_bot]), ?_⟩
      rw [← hA, ← hK_prod]
    · left
      suffices hB : K.1.map (RingHom.snd F D) = ⊥ by rw [hK_prod, hA, hB]
      by_contra hB0
      obtain ⟨b, hb, hb0⟩ := (Submodule.ne_bot_iff _).mp hB0
      obtain ⟨⟨x, y⟩, hxy, hxy0⟩ := (Submodule.ne_bot_iff _).mp K.2.2
      rw [Submodule.mem_annihilator] at hxy
      have h10 : ((1 : F), (0 : D)) ∈ K.1 := by
        have : ((1 : F), (0 : D)) ∈ Ideal.prod (⊤ : Ideal F) (K.1.map (RingHom.snd F D)) := by
          rw [Ideal.mem_prod]
          exact ⟨Submodule.mem_top, Ideal.zero_mem _⟩
        rwa [← hA, ← hK_prod] at this
      have h0b : ((0 : F), b) ∈ K.1 := by
        have : ((0 : F), b) ∈ Ideal.prod (⊤ : Ideal F) (K.1.map (RingHom.snd F D)) := by
          rw [Ideal.mem_prod]
          exact ⟨Submodule.mem_top, hb⟩
        rwa [← hA, ← hK_prod] at this
      have hx0 : x = 0 := by
        have hmul := hxy ((1 : F), (0 : D)) h10
        simpa [smul_eq_mul] using congrArg Prod.fst hmul
      have hy0 : y = 0 := by
        have hmul := hxy ((0 : F), b) h0b
        have hby : y * b = 0 := by simpa [smul_eq_mul] using congrArg Prod.snd hmul
        exact (mul_eq_zero.mp hby).resolve_right hb0
      exact hxy0 (Prod.ext hx0 hy0)
  let I₀ : AnnihilatingIdealVertex (F × D) :=
    ⟨Ideal.prod (⊤ : Ideal F) (⊥ : Ideal D),
      fun h ↦ one_ne_zero (by
        have hmem : ((1 : F), (0 : D)) ∈ (⊥ : Ideal (F × D)) := h ▸ (by
          rw [Ideal.mem_prod]; exact ⟨Submodule.mem_top, Ideal.zero_mem (⊥ : Ideal D)⟩)
        exact congrArg Prod.fst (Ideal.mem_bot.mp hmem)),
      fun h ↦ one_ne_zero (by
        have hmem : ((0 : F), (1 : D)) ∈ (⊥ : Ideal (F × D)) := h ▸ (by
          rw [annihilator_prod_ideal, Ideal.mem_prod, Submodule.annihilator_bot]
          exact ⟨Ideal.zero_mem _, Submodule.mem_top⟩)
        exact congrArg Prod.snd (Ideal.mem_bot.mp hmem))⟩
  let L : Type u := {J : Ideal D // J ≠ ⊥}
  classical
  let toFun : AnnihilatingIdealVertex (F × D) → Unit ⊕ L := fun K ↦
    if h : K = I₀ then Sum.inl ()
    else
      let J := K.1.map (RingHom.snd F D)
      have hJ : J ≠ ⊥ := by
        rcases huniv K with hK | ⟨J', hJ', hK⟩
        · exact absurd (Subtype.ext hK) h
        · have hJJ' : J = J' := by
            dsimp [J]
            rw [hK, Ideal.map_snd_prod]
          exact hJJ' ▸ hJ'
      Sum.inr ⟨J, hJ⟩
  let invFun : Unit ⊕ L → AnnihilatingIdealVertex (F × D)
    | Sum.inl () => I₀
    | Sum.inr J =>
      ⟨Ideal.prod (⊥ : Ideal F) J.1,
        fun h ↦ J.2 (by
          have : J.1 = (Ideal.prod (⊥ : Ideal F) J.1).map (RingHom.snd F D) :=
            (Ideal.map_snd_prod _ _).symm
          rw [this, h, Ideal.map_bot]),
        fun h ↦ one_ne_zero (by
          have hmem : ((1 : F), (0 : D)) ∈ (⊥ : Ideal (F × D)) := h ▸ (by
            rw [annihilator_prod_ideal, Ideal.mem_prod, Submodule.annihilator_bot]
            exact ⟨Submodule.mem_top, Ideal.zero_mem _⟩)
          exact congrArg Prod.fst (Ideal.mem_bot.mp hmem))⟩
  have left_inv : Function.LeftInverse invFun toFun := fun K ↦ by
    dsimp [toFun, invFun]
    split_ifs with h
    · exact h.symm
    · ext ⟨x, y⟩
      rcases huniv K with hK | ⟨J', _, hK⟩
      · exact absurd (Subtype.ext hK) h
      · simp [hK, Ideal.map_snd_prod]
  have right_inv : Function.RightInverse invFun toFun := fun x ↦ by
    rcases x with ⟨⟩ | ⟨J, hJ⟩
    · simp [toFun, invFun]
    · have hne : invFun (Sum.inr ⟨J, hJ⟩) ≠ I₀ := by
        intro h
        have h10 : ((1 : F), (0 : D)) ∈ Ideal.prod (⊥ : Ideal F) J := by
          have : ((1 : F), (0 : D)) ∈ I₀.1 := by
            rw [Ideal.mem_prod]; exact ⟨Submodule.mem_top, Ideal.zero_mem _⟩
          rwa [← congrArg Subtype.val h] at this
        rw [Ideal.mem_prod] at h10
        exact one_ne_zero (Ideal.mem_bot.mp h10.1)
      dsimp [toFun, invFun]
      split_ifs with h
      · exact absurd (Subtype.ext (congrArg Subtype.val h)) hne
      · simp [Ideal.map_snd_prod]
  let e : AnnihilatingIdealVertex (F × D) ≃ Unit ⊕ L :=
    { toFun := toFun, invFun := invFun, left_inv := left_inv, right_inv := right_inv }
  have hadj : ∀ A B : AnnihilatingIdealVertex (F × D),
      (completeBipartiteGraph Unit L).Adj (e A) (e B) ↔
        (annihilatingIdealGraph (F × D)).Adj A B := by
    intro A B
    rcases huniv A with hA | ⟨JA, hJA, hA'⟩ <;> rcases huniv B with hB | ⟨JB, hJB, hB'⟩
    · have hA0 : A = I₀ := Subtype.ext hA
      have hB0 : B = I₀ := Subtype.ext hB
      simp [e, toFun, hA0, hB0]
    · have hA0 : A = I₀ := Subtype.ext hA
      have hB0 : B ≠ I₀ := fun h ↦ by
        have h10 : ((1 : F), (0 : D)) ∈ B.1 := by
          rw [congrArg Subtype.val h, Ideal.mem_prod]; exact ⟨Submodule.mem_top, Ideal.zero_mem _⟩
        rw [hB', Ideal.mem_prod] at h10
        exact one_ne_zero (Ideal.mem_bot.mp h10.1)
      have hB_map : B.1.map (RingHom.snd F D) ≠ ⊥ := by
        rw [hB', Ideal.map_snd_prod]; exact hJB
      have eA : e A = Sum.inl () := by simp [e, toFun, hA0]
      have eB : e B = Sum.inr ⟨B.1.map (RingHom.snd F D), hB_map⟩ := by simp [e, toFun, hB0]
      have hadj_lhs : (completeBipartiteGraph Unit L).Adj (e A) (e B) := by
        rw [eA, eB]; simp
      rw [eq_true hadj_lhs, true_iff]
      refine annihilatingIdealGraph_adj.mpr ⟨fun h ↦ hB0 (h ▸ hA0), ?_⟩
      rw [hA, hB', prod_mul_ideal, Ideal.top_mul, Ideal.bot_mul, Ideal.prod_bot_bot]
    · have hB0 : B = I₀ := Subtype.ext hB
      have hA0 : A ≠ I₀ := fun h ↦ by
        have h10 : ((1 : F), (0 : D)) ∈ A.1 := by
          rw [congrArg Subtype.val h, Ideal.mem_prod]; exact ⟨Submodule.mem_top, Ideal.zero_mem _⟩
        rw [hA', Ideal.mem_prod] at h10
        exact one_ne_zero (Ideal.mem_bot.mp h10.1)
      have hA_map : A.1.map (RingHom.snd F D) ≠ ⊥ := by
        rw [hA', Ideal.map_snd_prod]; exact hJA
      have eA : e A = Sum.inr ⟨A.1.map (RingHom.snd F D), hA_map⟩ := by simp [e, toFun, hA0]
      have eB : e B = Sum.inl () := by simp [e, toFun, hB0]
      have hadj_lhs : (completeBipartiteGraph Unit L).Adj (e A) (e B) := by
        rw [eA, eB]; simp
      rw [eq_true hadj_lhs, true_iff]
      refine annihilatingIdealGraph_adj.mpr ⟨fun h ↦ hA0 (h.trans hB0), ?_⟩
      rw [hA', hB, prod_mul_ideal, Ideal.bot_mul, Ideal.mul_bot, Ideal.prod_bot_bot]
    · have hA0 : A ≠ I₀ := fun h ↦ by
        have h10 : ((1 : F), (0 : D)) ∈ A.1 := by
          rw [congrArg Subtype.val h, Ideal.mem_prod]; exact ⟨Submodule.mem_top, Ideal.zero_mem _⟩
        rw [hA', Ideal.mem_prod] at h10
        exact one_ne_zero (Ideal.mem_bot.mp h10.1)
      have hB0 : B ≠ I₀ := fun h ↦ by
        have h10 : ((1 : F), (0 : D)) ∈ B.1 := by
          rw [congrArg Subtype.val h, Ideal.mem_prod]; exact ⟨Submodule.mem_top, Ideal.zero_mem _⟩
        rw [hB', Ideal.mem_prod] at h10
        exact one_ne_zero (Ideal.mem_bot.mp h10.1)
      have hA_map : A.1.map (RingHom.snd F D) ≠ ⊥ := by
        rw [hA', Ideal.map_snd_prod]; exact hJA
      have hB_map : B.1.map (RingHom.snd F D) ≠ ⊥ := by
        rw [hB', Ideal.map_snd_prod]; exact hJB
      have eA : e A = Sum.inr ⟨A.1.map (RingHom.snd F D), hA_map⟩ := by simp [e, toFun, hA0]
      have eB : e B = Sum.inr ⟨B.1.map (RingHom.snd F D), hB_map⟩ := by simp [e, toFun, hB0]
      have hadj_lhs : ¬ (completeBipartiteGraph Unit L).Adj (e A) (e B) := by
        rw [eA, eB]; simp
      rw [eq_false hadj_lhs, false_iff]
      intro hadj
      have hmul : A.1 * B.1 = ⊥ := (annihilatingIdealGraph_adj.mp hadj).2
      rw [hA', hB', prod_mul_ideal, Ideal.bot_mul, Ideal.prod_eq_bot_iff] at hmul
      obtain ⟨a, ha, ha0⟩ := (Submodule.ne_bot_iff _).mp hJA
      obtain ⟨b, hb, hb0⟩ := (Submodule.ne_bot_iff _).mp hJB
      have hab : a * b = 0 := by
        rw [← Ideal.mem_bot, ← hmul.2]
        exact Ideal.mul_mem_mul ha hb
      exact (mul_eq_zero.mp hab).elim ha0 hb0
  rw [isStarGraph_iff_exists_iso_completeBipartiteGraph]
  exact ⟨L, ⟨{ toEquiv := e, map_rel_iff' := hadj _ _ }⟩⟩

end ReducedGirthHelpers

section ReducedGirthFour

/-- Counterexample showing that condition `(4)` of the reduced girth-four theorem in the source
(`|Min(R)| = 2` without excluding star graphs) is insufficient: for `R = ℚ × ℚ`, `R` is a
reduced commutative ring that is not an integral domain with `|Min(R)| = 2`, yet `A_I(R)` is a
star graph (`K_{1,1}`) with `gr(A_I(R)) = ⊤ ≠ 4`. -/
theorem star_condition4_counterexample :
    Nontrivial (ℚ × ℚ) ∧ ¬ IsDomain (ℚ × ℚ) ∧ IsReduced (ℚ × ℚ) ∧
      ENat.card (minimalPrimes (ℚ × ℚ)) = 2 ∧
      (annihilatorIdealGraph (ℚ × ℚ)).egirth ≠ 4 := by
  have hnd : ¬ IsDomain (ℚ × ℚ) := fun h ↦ by
    have hmul : ((1 : ℚ), (0 : ℚ)) * ((0 : ℚ), (1 : ℚ)) = 0 := by simp
    rcases mul_eq_zero.mp hmul with h1 | h2
    · exact one_ne_zero (congrArg Prod.fst h1)
    · exact one_ne_zero (congrArg Prod.snd h2)
  have hred : IsReduced (ℚ × ℚ) := ⟨fun ⟨a, b⟩ ⟨n, hn⟩ ↦ by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp at hn
    · exact Prod.ext (pow_eq_zero' (congrArg Prod.fst hn)) (pow_eq_zero' (congrArg Prod.snd hn))⟩
  have h2 : ENat.card (minimalPrimes (ℚ × ℚ)) = 2 := minimalPrimes_prod_card_eq_two
  have hstar_ag : IsStarGraph (annihilatingIdealGraph (ℚ × ℚ)) :=
    prod_field_domain_isStarGraph (Field.toIsField ℚ)
  have heq_g : annihilatorIdealGraph (ℚ × ℚ) = annihilatingIdealGraph (ℚ × ℚ) :=
    (annihilatorIdealGraph_eq_annihilatingIdealGraph_iff_card_minimalPrimes_eq_two hnd).mpr h2
  have htop : (annihilatorIdealGraph (ℚ × ℚ)).egirth = ⊤ := by
    rw [heq_g]
    exact isStarGraph_egirth_eq_top hstar_ag
  refine ⟨inferInstance, hnd, hred, h2, ?_⟩
  rw [htop]
  decide

/-- Repaired girth-four characterization for reduced rings: for a reduced ring `R` that is not an
integral domain, six equivalent conditions characterize `gr(A_I(R)) = 4`, with condition `(4)`
requiring both `|Min(R)| = 2` and `¬ IsStarGraph (annihilatingIdealGraph R)`. -/
theorem annihilatorIdealGraph_egirth_eq_four_tfae_of_isReduced
    {R : Type u} [CommRing R] [Nontrivial R] (hnd : ¬ IsDomain R) [IsReduced R] :
    List.TFAE [
      (annihilatorIdealGraph R).egirth = 4,
      annihilatorIdealGraph R = annihilatingIdealGraph R ∧ (annihilatingIdealGraph R).egirth = 4,
      (annihilatingIdealGraph R).egirth = 4,
      ENat.card (minimalPrimes R) = 2 ∧ ¬ IsStarGraph (annihilatingIdealGraph R),
      IsCompleteBipartiteTwoGe (annihilatingIdealGraph R),
      IsCompleteBipartiteTwoGe (annihilatorIdealGraph R)
    ] := by
  tfae_have 1 → 2 := by
    intro hg4
    have heq : annihilatorIdealGraph R = annihilatingIdealGraph R := by
      by_contra hne
      have h3 := (annihilatorIdealGraph_egirth_eq_three_of_isReduced hne).1
      rw [hg4] at h3
      exact absurd h3 (by decide)
    exact ⟨heq, heq ▸ hg4⟩
  tfae_have 2 → 3 := fun h ↦ h.2
  tfae_have 3 → 4 := by
    intro hg4
    have h2 : ENat.card (minimalPrimes R) = 2 :=
      card_minimalPrimes_eq_two_of_egirth_ne_three hnd (by rw [hg4]; decide)
    refine ⟨h2, fun hstar ↦ ?_⟩
    have htop := isStarGraph_egirth_eq_top hstar
    rw [hg4] at htop
    exact absurd htop (by decide)
  tfae_have 4 → 5 := by
    rintro ⟨h2, hnstar⟩
    obtain ⟨V₁, V₂, hv1, hv2, ⟨e⟩⟩ := completeBipartite_of_card_minimalPrimes_eq_two h2
    have hn1 : ¬ Subsingleton V₁ := fun hs ↦
      hnstar (isStarGraph_of_completeBipartite_subsingleton hv1 hv2 e (Or.inl hs))
    have hn2 : ¬ Subsingleton V₂ := fun hs ↦
      hnstar (isStarGraph_of_completeBipartite_subsingleton hv1 hv2 e (Or.inr hs))
    exact ⟨V₁, V₂, two_le_card_of_not_subsingleton hn1, two_le_card_of_not_subsingleton hn2, ⟨e⟩⟩
  tfae_have 5 → 6 := by
    intro hcb
    have hg4 := isCompleteBipartiteTwoGe_egirth_eq_four hcb
    have h2 : ENat.card (minimalPrimes R) = 2 :=
      card_minimalPrimes_eq_two_of_egirth_ne_three hnd (by rw [hg4]; decide)
    have heq : annihilatorIdealGraph R = annihilatingIdealGraph R :=
      (annihilatorIdealGraph_eq_annihilatingIdealGraph_iff_card_minimalPrimes_eq_two hnd).mpr h2
    rwa [heq]
  tfae_have 6 → 1 := isCompleteBipartiteTwoGe_egirth_eq_four
  tfae_finish

end ReducedGirthFour

section PolynomialExample

/-- The polynomial quotient ring `K[X, Y] / (X * Y)` over a field `K`. -/
abbrev Example4Ring (K : Type u) [Field K] : Type u :=
  MvPolynomial (Fin 2) K ⧸
    (Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1} : Ideal (MvPolynomial (Fin 2) K))

/-- Canonical `K`-algebra homomorphic embedding `K[X] →+* K[X, Y] / (X * Y)` sending `X ↦ x`. -/
noncomputable def example4InlX (K : Type u) [Field K] : Polynomial K →+* Example4Ring K :=
  Polynomial.eval₂RingHom (algebraMap K (Example4Ring K))
    (Ideal.Quotient.mk _ (MvPolynomial.X 0))

/-- Canonical `K`-algebra homomorphic embedding `K[Y] →+* K[X, Y] / (X * Y)` sending `Y ↦ y`. -/
noncomputable def example4InlY (K : Type u) [Field K] : Polynomial K →+* Example4Ring K :=
  Polynomial.eval₂RingHom (algebraMap K (Example4Ring K))
    (Ideal.Quotient.mk _ (MvPolynomial.X 1))

private noncomputable def evalXHom {K : Type u} [Field K] :
    MvPolynomial (Fin 2) K →+* Polynomial K :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i : Fin 2 ↦ if i.1 = 0 then Polynomial.X else 0)

private noncomputable def evalYHom {K : Type u} [Field K] :
    MvPolynomial (Fin 2) K →+* Polynomial K :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i : Fin 2 ↦ if i.1 = 1 then Polynomial.X else 0)

private lemma evalXHom_monomial {K : Type u} [Field K] (m : Fin 2 →₀ ℕ) (a : K) :
    evalXHom (MvPolynomial.monomial m a) =
      if m 1 = 0 then Polynomial.monomial (m 0) a else 0 := by
  dsimp [evalXHom]
  rw [MvPolynomial.eval₂_monomial, Finsupp.prod_of_support_subset _ (Finset.subset_univ _)]
  · simp only [Fin.prod_univ_two, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero]
    rcases eq_or_ne (m 1) 0 with h1 | h1
    · simp [h1, Polynomial.C_mul_X_pow_eq_monomial]
    · simp [h1, zero_pow h1]
  · intro i _; simp

private lemma evalYHom_monomial {K : Type u} [Field K] (m : Fin 2 →₀ ℕ) (a : K) :
    evalYHom (MvPolynomial.monomial m a) =
      if m 0 = 0 then Polynomial.monomial (m 1) a else 0 := by
  dsimp [evalYHom]
  rw [MvPolynomial.eval₂_monomial, Finsupp.prod_of_support_subset _ (Finset.subset_univ _)]
  · simp only [Fin.prod_univ_two, Fin.val_zero, zero_ne_one, ↓reduceIte, Fin.val_one]
    rcases eq_or_ne (m 0) 0 with h0 | h0
    · simp [h0, Polynomial.C_mul_X_pow_eq_monomial]
    · simp [h0, zero_pow h0]
  · intro i _; simp

private lemma coeff_evalXHom {K : Type u} [Field K] (f : MvPolynomial (Fin 2) K) (k : ℕ) :
    (evalXHom f).coeff k = f.coeff (Finsupp.single 0 k) := by
  change (Polynomial.lcoeff K k) (evalXHom f) = f.coeff (Finsupp.single 0 k)
  conv_lhs => rw [f.as_sum]
  rw [map_sum, map_sum]
  have hsingle : (∑ m ∈ f.support, (evalXHom (MvPolynomial.monomial m (f.coeff m))).coeff k) =
      ∑ m ∈ f.support, (if m = Finsupp.single 0 k then f.coeff m else 0) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hm : m = Finsupp.single 0 k
    · subst hm
      simp [evalXHom_monomial]
    · rw [ite_eq_right hm, evalXHom_monomial]
      split_ifs with h1
      · have hne' : m 0 ≠ k := fun heq ↦ hm (by ext i; fin_cases i <;> simp [heq, h1])
        simp [Polynomial.coeff_monomial, hne']
      · simp
  dsimp [Polynomial.lcoeff]
  rw [hsingle, Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · exact (MvPolynomial.notMem_support_iff.mp hmem).symm

private lemma coeff_evalYHom {K : Type u} [Field K] (f : MvPolynomial (Fin 2) K) (k : ℕ) :
    (evalYHom f).coeff k = f.coeff (Finsupp.single 1 k) := by
  change (Polynomial.lcoeff K k) (evalYHom f) = f.coeff (Finsupp.single 1 k)
  conv_lhs => rw [f.as_sum]
  rw [map_sum, map_sum]
  have hsingle : (∑ m ∈ f.support, (evalYHom (MvPolynomial.monomial m (f.coeff m))).coeff k) =
      ∑ m ∈ f.support, (if m = Finsupp.single 1 k then f.coeff m else 0) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hm : m = Finsupp.single 1 k
    · subst hm
      simp [evalYHom_monomial]
    · rw [ite_eq_right hm, evalYHom_monomial]
      split_ifs with h0
      · have hne' : m 1 ≠ k := fun heq ↦ hm (by ext i; fin_cases i <;> simp [heq, h0])
        simp [Polynomial.coeff_monomial, hne']
      · simp
  dsimp [Polynomial.lcoeff]
  rw [hsingle, Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · exact (MvPolynomial.notMem_support_iff.mp hmem).symm

private lemma monomial_mem_span_X01 {K : Type u} [Field K] (m : Fin 2 →₀ ℕ) (a : K)
    (h0 : m 0 ≠ 0) (h1 : m 1 ≠ 0) :
    MvPolynomial.monomial m a ∈
      (Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1} : Ideal (MvPolynomial (Fin 2) K)) := by
  obtain ⟨k₀, hk₀⟩ := Nat.exists_eq_succ_of_ne_zero h0
  obtain ⟨k₁, hk₁⟩ := Nat.exists_eq_succ_of_ne_zero h1
  have hm_eq : m = (Finsupp.single 0 1 + Finsupp.single 1 1) +
      (Finsupp.single 0 k₀ + Finsupp.single 1 k₁) := by
    ext i; fin_cases i <;> simp [hk₀, hk₁] <;> omega
  have hX0_eq : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) =
      MvPolynomial.monomial (Finsupp.single 0 1) 1 := rfl
  have hX1_eq : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) =
      MvPolynomial.monomial (Finsupp.single 1 1) 1 := rfl
  have h11 : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) * MvPolynomial.X 1 =
      MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
    rw [hX0_eq, hX1_eq, MvPolynomial.monomial_mul_monomial, one_mul]
  rw [hm_eq, ← one_mul a, ← MvPolynomial.monomial_mul_monomial, ← h11]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))

private lemma ker_evalX_inf_evalY {K : Type u} [Field K] (f : MvPolynomial (Fin 2) K) :
    evalXHom f = 0 → evalYHom f = 0 →
      f ∈ (Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1} : Ideal (MvPolynomial (Fin 2) K)) := by
  intro hX hY
  rw [f.as_sum]
  refine Submodule.sum_mem _ fun m hm ↦ ?_
  have hne : f.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  have h0 : m 0 ≠ 0 := fun hm0 ↦ hne (by
    have hm_eq : m = Finsupp.single 1 (m 1) := by ext i; fin_cases i <;> simp [hm0]
    rw [hm_eq, ← coeff_evalYHom, hY, Polynomial.coeff_zero])
  have h1 : m 1 ≠ 0 := fun hm1 ↦ hne (by
    have hm_eq : m = Finsupp.single 0 (m 0) := by ext i; fin_cases i <;> simp [hm1]
    rw [hm_eq, ← coeff_evalXHom, hX, Polynomial.coeff_zero])
  exact monomial_mem_span_X01 m (f.coeff m) h0 h1

private lemma poly_eval_zero_eq_coeff_zero {K : Type u} [Field K] (p : Polynomial K) :
    p.eval 0 = p.coeff 0 := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => rw [Polynomial.eval_add, Polynomial.coeff_add, ih₁, ih₂]
  | monomial n a =>
    rcases n with _ | k
    · simp
    · simp [zero_pow (Nat.succ_ne_zero k)]

/-- Properties of `Example4Ring K = K[X, Y] / (X * Y)`: `R` is a reduced ring that is not an
integral domain, `|Min(R)| = 2`, `A_I(R) = 𝔸𝔾(R)`, `gr(A_I(R)) = gr(𝔸𝔾(R)) = 4`, and both
graphs are complete bipartite with the two infinite parts
`V₁ = {(f(x)) | f ∈ K[X], f(0) = 0, f ≠ 0}` and `V₂ = {(g(y)) | g ∈ K[Y], g(0) = 0, g ≠ 0}`. -/
theorem example4_properties (K : Type u) [Field K] :
    Nontrivial (Example4Ring K) ∧ ¬ IsDomain (Example4Ring K) ∧
      IsReduced (Example4Ring K) ∧ ENat.card (minimalPrimes (Example4Ring K)) = 2 ∧
      annihilatorIdealGraph (Example4Ring K) = annihilatingIdealGraph (Example4Ring K) ∧
      (annihilatorIdealGraph (Example4Ring K)).egirth = 4 ∧
      (annihilatingIdealGraph (Example4Ring K)).egirth = 4 ∧
      IsCompleteBipartiteTwoGe (annihilatingIdealGraph (Example4Ring K)) ∧
      IsCompleteBipartiteTwoGe (annihilatorIdealGraph (Example4Ring K)) ∧
      let V₁ : Set (AnnihilatingIdealVertex (Example4Ring K)) :=
        {v | ∃ f : Polynomial K, f.eval 0 = 0 ∧ f ≠ 0 ∧ v.1 = Ideal.span {example4InlX K f}}
      let V₂ : Set (AnnihilatingIdealVertex (Example4Ring K)) :=
        {v | ∃ g : Polynomial K, g.eval 0 = 0 ∧ g ≠ 0 ∧ v.1 = Ideal.span {example4InlY K g}}
      Infinite V₁ ∧ Infinite V₂ ∧
        Nonempty (annihilatingIdealGraph (Example4Ring K) ≃g completeBipartiteGraph V₁ V₂) ∧
        Nonempty (annihilatorIdealGraph (Example4Ring K) ≃g completeBipartiteGraph V₁ V₂) := by
  let I₀ : Ideal (MvPolynomial (Fin 2) K) := Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1}
  let mk : MvPolynomial (Fin 2) K →+* Example4Ring K := Ideal.Quotient.mk I₀
  let x : Example4Ring K := mk (MvPolynomial.X 0)
  let y : Example4Ring K := mk (MvPolynomial.X 1)
  have hkerX : I₀ ≤ RingHom.ker (evalXHom (K := K)) := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, map_mul]
    have hx1 : evalXHom (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) = 0 := by
      simp [evalXHom]
    rw [hx1, mul_zero]
  have hkerY : I₀ ≤ RingHom.ker (evalYHom (K := K)) := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, map_mul]
    have hx0 : evalYHom (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) = 0 := by
      simp [evalYHom]
    rw [hx0, zero_mul]
  have hkerX' : ∀ a ∈ I₀, evalXHom a = 0 := fun a ha ↦ hkerX ha
  have hkerY' : ∀ a ∈ I₀, evalYHom a = 0 := fun a ha ↦ hkerY ha
  let φX : Example4Ring K →+* Polynomial K := Ideal.Quotient.lift I₀ evalXHom hkerX'
  let φY : Example4Ring K →+* Polynomial K := Ideal.Quotient.lift I₀ evalYHom hkerY'
  have hφX_x : φX x = Polynomial.X := by simp [φX, x, mk, evalXHom]
  have hφX_y : φX y = 0 := by simp [φX, y, mk, evalXHom]
  have hφY_x : φY x = 0 := by simp [φY, x, mk, evalYHom]
  have hφY_y : φY y = Polynomial.X := by simp [φY, y, mk, evalYHom]
  have hx0 : x ≠ 0 := fun h ↦
    Polynomial.X_ne_zero (hφX_x.symm.trans ((congrArg φX h).trans (map_zero φX)))
  have hy0 : y ≠ 0 := fun h ↦
    Polynomial.X_ne_zero (hφY_y.symm.trans ((congrArg φY h).trans (map_zero φY)))
  have hxy : x * y = 0 := by
    change mk (MvPolynomial.X 0) * mk (MvPolynomial.X 1) = 0
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hnt : Nontrivial (Example4Ring K) := ⟨⟨x, 0, hx0⟩⟩
  have hnd : ¬ IsDomain (Example4Ring K) := fun h ↦
    (mul_eq_zero.mp hxy).elim hx0 hy0
  have hred : IsReduced (Example4Ring K) := ⟨fun r ⟨n, hn⟩ ↦ by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp at hn
    · obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
      have hX0 : evalXHom f = 0 := by
        apply pow_eq_zero' (n := n)
        have h1 : φX (mk f ^ n) = φX 0 := congrArg φX hn
        dsimp [φX, mk] at h1
        rw [← map_pow, Ideal.Quotient.lift_mk, map_zero] at h1
        exact (map_pow evalXHom f n).symm.trans h1
      have hY0 : evalYHom f = 0 := by
        apply pow_eq_zero' (n := n)
        have h1 : φY (mk f ^ n) = φY 0 := congrArg φY hn
        dsimp [φY, mk] at h1
        rw [← map_pow, Ideal.Quotient.lift_mk, map_zero] at h1
        exact (map_pow evalYHom f n).symm.trans h1
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (ker_evalX_inf_evalY f hX0 hY0)⟩
  let px : Ideal (Example4Ring K) := Ideal.span {x}
  let py : Ideal (Example4Ring K) := Ideal.span {y}
  have hkerY_eq : RingHom.ker φY = px := by
    apply le_antisymm
    · intro r hr
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
      rw [RingHom.mem_ker] at hr
      have hfY : evalYHom f = 0 := hr
      rw [f.as_sum, map_sum]
      refine Submodule.sum_mem _ fun m hm ↦ ?_
      have hne : f.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
      have h0 : m 0 ≠ 0 := fun hm0 ↦ hne (by
        have hm_eq : m = Finsupp.single 1 (m 1) := by ext i; fin_cases i <;> simp [hm0]
        rw [hm_eq, ← coeff_evalYHom, hfY, Polynomial.coeff_zero])
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
      have hm_eq : m = Finsupp.single 0 1 + (Finsupp.single 0 k + Finsupp.single 1 (m 1)) := by
        ext i
        fin_cases i
        · simp [hk]; omega
        · simp
      have hX0_eq : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) =
          MvPolynomial.monomial (Finsupp.single 0 1) 1 := rfl
      generalize hc : f.coeff m = c
      rw [hm_eq, ← one_mul c, ← MvPolynomial.monomial_mul_monomial, ← hX0_eq, map_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
      exact hφY_x
  have hpx_prime : px.IsPrime := hkerY_eq ▸ RingHom.ker_isPrime φY
  have hkerX_eq : RingHom.ker φX = py := by
    apply le_antisymm
    · intro r hr
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
      rw [RingHom.mem_ker] at hr
      have hfX : evalXHom f = 0 := hr
      rw [f.as_sum, map_sum]
      refine Submodule.sum_mem _ fun m hm ↦ ?_
      have hne : f.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
      have h1 : m 1 ≠ 0 := fun hm1 ↦ hne (by
        have hm_eq : m = Finsupp.single 0 (m 0) := by ext i; fin_cases i <;> simp [hm1]
        rw [hm_eq, ← coeff_evalXHom, hfX, Polynomial.coeff_zero])
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h1
      have hm_eq : m = Finsupp.single 1 1 + (Finsupp.single 0 (m 0) + Finsupp.single 1 k) := by
        ext i
        fin_cases i
        · simp
        · simp [hk]; omega
      have hX1_eq : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) =
          MvPolynomial.monomial (Finsupp.single 1 1) 1 := rfl
      generalize hc : f.coeff m = c
      rw [hm_eq, ← one_mul c, ← MvPolynomial.monomial_mul_monomial, ← hX1_eq, map_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
      exact hφX_y
  have hpy_prime : py.IsPrime := hkerX_eq ▸ RingHom.ker_isPrime φX
  have hinf_pxy : px ⊓ py = ⊥ := by
    rw [eq_bot_iff]
    rintro r ⟨hrx, hry⟩
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
    have hfY : evalYHom f = 0 := by
      change φY (mk f) = 0
      exact RingHom.mem_ker.mp (hkerY_eq.symm ▸ hrx)
    have hfX : evalXHom f = 0 := by
      change φX (mk f) = 0
      exact RingHom.mem_ker.mp (hkerX_eq.symm ▸ hry)
    exact Ideal.mem_bot.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr (ker_evalX_inf_evalY f hfX hfY))
  have hann_px : px.annihilator = py := by
    apply le_antisymm
    · intro r hr
      rw [← hkerX_eq, RingHom.mem_ker]
      have hrx : r * x = 0 := by
        change r ∈ (Ideal.span {x}).annihilator at hr
        rw [Submodule.mem_annihilator_span_singleton, smul_eq_mul] at hr
        exact hr
      have h := congrArg φX hrx
      rw [map_mul, hφX_x, map_zero] at h
      exact (mul_eq_zero.mp h).resolve_right Polynomial.X_ne_zero
    · change Ideal.span {y} ≤ (Ideal.span {x}).annihilator
      rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
        Submodule.mem_annihilator_span_singleton, smul_eq_mul, mul_comm]
      exact hxy
  have hann_py : py.annihilator = px := by
    apply le_antisymm
    · intro r hr
      rw [← hkerY_eq, RingHom.mem_ker]
      have hry : r * y = 0 := by
        change r ∈ (Ideal.span {y}).annihilator at hr
        rw [Submodule.mem_annihilator_span_singleton, smul_eq_mul] at hr
        exact hr
      have h := congrArg φY hry
      rw [map_mul, hφY_y, map_zero] at h
      exact (mul_eq_zero.mp h).resolve_right Polynomial.X_ne_zero
    · change Ideal.span {x} ≤ (Ideal.span {y}).annihilator
      rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
        Submodule.mem_annihilator_span_singleton, smul_eq_mul]
      exact hxy
  have hmp_eq : minimalPrimes (Example4Ring K) = {px, py} := by
    ext q
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hq
      have hmul : px * py ≤ q := by
        rw [Ideal.span_singleton_mul_span_singleton, hxy, Ideal.span_singleton_zero]
        exact bot_le
      rcases hq.isPrime.mul_le.mp hmul with h1 | h2
      · exact Or.inl (le_antisymm (hq.2 ⟨hpx_prime, bot_le⟩ h1) h1)
      · exact Or.inr (le_antisymm (hq.2 ⟨hpy_prime, bot_le⟩ h2) h2)
    · rintro (rfl | rfl)
      · refine ⟨⟨hpx_prime, bot_le⟩, fun r ⟨hr_prime, _⟩ hr_le ↦ ?_⟩
        rw [Ideal.span_le, Set.singleton_subset_iff]
        have hmul : x * y ∈ r := hxy ▸ r.zero_mem
        rcases hr_prime.mem_or_mem hmul with hx | hy
        · exact hx
        · exfalso
          have h0 : φY y = 0 := RingHom.mem_ker.mp (hkerY_eq.symm ▸ hr_le hy)
          exact Polynomial.X_ne_zero (hφY_y.symm.trans h0)
      · refine ⟨⟨hpy_prime, bot_le⟩, fun r ⟨hr_prime, _⟩ hr_le ↦ ?_⟩
        rw [Ideal.span_le, Set.singleton_subset_iff]
        have hmul : x * y ∈ r := hxy ▸ r.zero_mem
        rcases hr_prime.mem_or_mem hmul with hx | hy
        · exfalso
          have h0 : φX x = 0 := RingHom.mem_ker.mp (hkerX_eq.symm ▸ hr_le hx)
          exact Polynomial.X_ne_zero (hφX_x.symm.trans h0)
        · exact hy
  have hpxy_ne : px ≠ py := fun h ↦ by
    have hx_py : x ∈ py := h ▸ Ideal.mem_span_singleton_self x
    have h0 : φX x = 0 := RingHom.mem_ker.mp (hkerX_eq.symm ▸ hx_py)
    exact Polynomial.X_ne_zero (hφX_x.symm.trans h0)
  have h2 : ENat.card (minimalPrimes (Example4Ring K)) = 2 := by
    rw [hmp_eq]
    classical
    let e2 : ({px, py} : Set (Ideal (Example4Ring K))) ≃ Bool :=
      { toFun := fun q ↦ decide (q.1 = px)
        invFun := fun b ↦ if b then ⟨px, Or.inl rfl⟩ else ⟨py, Or.inr rfl⟩
        left_inv := fun ⟨q, hq⟩ ↦ by rcases hq with rfl | rfl <;> simp [hpxy_ne.symm]
        right_inv := by rintro ⟨⟩ <;> simp [hpxy_ne.symm] }
    exact (ENat.card_congr e2).trans (by rw [ENat.card_eq_coe_fintype_card]; rfl)
  have heq_g : annihilatorIdealGraph (Example4Ring K) = annihilatingIdealGraph (Example4Ring K) :=
    (annihilatorIdealGraph_eq_annihilatingIdealGraph_iff_card_minimalPrimes_eq_two hnd).mpr h2
  have hx2 : x ^ 2 ≠ 0 := fun h ↦ hx0 (IsReduced.eq_zero x ⟨2, h⟩)
  have hy2 : y ^ 2 ≠ 0 := fun h ↦ hy0 (IsReduced.eq_zero y ⟨2, h⟩)
  have hv : ∀ u v : Example4Ring K, u ≠ 0 → v ≠ 0 → u * v = 0 →
      Ideal.span {u} ∈ nonzeroAnnihilatingIdeals (Example4Ring K) := fun u v hu0 hv0 huv ↦
    ⟨by simpa using hu0, (Submodule.ne_bot_iff _).mpr ⟨v, by
      rw [Submodule.mem_annihilator_span_singleton, smul_eq_mul, mul_comm]; exact huv, hv0⟩⟩
  let a₁ : AnnihilatingIdealVertex (Example4Ring K) := ⟨Ideal.span {x}, hv x y hx0 hy0 hxy⟩
  let a₂ : AnnihilatingIdealVertex (Example4Ring K) :=
    ⟨Ideal.span {x ^ 2}, hv (x ^ 2) y hx2 hy0 (by rw [sq, mul_assoc, hxy, mul_zero])⟩
  let b₁ : AnnihilatingIdealVertex (Example4Ring K) :=
    ⟨Ideal.span {y}, hv y x hy0 hx0 (mul_comm x y ▸ hxy)⟩
  let b₂ : AnnihilatingIdealVertex (Example4Ring K) :=
    ⟨Ideal.span {y ^ 2}, hv (y ^ 2) x hy2 hx0 (by rw [sq, mul_assoc, mul_comm y x, hxy, mul_zero])⟩
  have ha_ne : a₁ ≠ a₂ := fun h ↦ by
    have hval : (a₁ : Ideal (Example4Ring K)) = a₂ := congrArg Subtype.val h
    have hx_mem : x ∈ Ideal.span {x ^ 2} := by
      change x ∈ (a₂ : Ideal (Example4Ring K))
      rw [← hval]
      exact Ideal.mem_span_singleton_self x
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hx_mem
    have hX : φX x = φX (x ^ 2 * r) := congrArg φX hr
    have hX' : Polynomial.X = Polynomial.X ^ 2 * φX r := by
      simpa [φX, x, mk, evalXHom, map_mul, map_pow] using hX
    have hc1 := congrArg (fun p : Polynomial K ↦ p.coeff 1) hX'
    simp [sq, mul_assoc] at hc1
  have hb_ne : b₁ ≠ b₂ := fun h ↦ by
    have hval : (b₁ : Ideal (Example4Ring K)) = b₂ := congrArg Subtype.val h
    have hy_mem : y ∈ Ideal.span {y ^ 2} := by
      change y ∈ (b₂ : Ideal (Example4Ring K))
      rw [← hval]
      exact Ideal.mem_span_singleton_self y
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hy_mem
    have hY : φY y = φY (y ^ 2 * r) := congrArg φY hr
    have hY' : Polynomial.X = Polynomial.X ^ 2 * φY r := by
      simpa [φY, y, mk, evalYHom, map_mul, map_pow] using hY
    have hc1 := congrArg (fun p : Polynomial K ↦ p.coeff 1) hY'
    simp [sq, mul_assoc] at hc1
  have hxy_ne_span : ∀ (m n : ℕ), Ideal.span {x ^ (m + 1)} ≠ Ideal.span {y ^ (n + 1)} :=
    fun m n h ↦ by
      have hx_mem : x ^ (m + 1) ∈ Ideal.span {y ^ (n + 1)} :=
        h ▸ Ideal.mem_span_singleton_self _
      have h0 : φX (x ^ (m + 1)) = 0 := by
        have hker : Ideal.span {y ^ (n + 1)} ≤ RingHom.ker φX := by
          rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, map_pow]
          rw [hφX_y, zero_pow (Nat.succ_ne_zero n)]
        exact hker hx_mem
      have h1 : φX (x ^ (m + 1)) = Polynomial.X ^ (m + 1) := by rw [map_pow, hφX_x]
      exact pow_ne_zero (m + 1) Polynomial.X_ne_zero (h1.symm.trans h0)
  have hab11 : (annihilatingIdealGraph (Example4Ring K)).Adj a₁ b₁ :=
    annihilatingIdealGraph_adj.mpr ⟨fun h ↦ hxy_ne_span 0 0 (by simpa [a₁, b₁] using h),
      by rw [Ideal.span_singleton_mul_span_singleton, hxy, Ideal.span_singleton_zero]⟩
  have hab12 : (annihilatingIdealGraph (Example4Ring K)).Adj a₁ b₂ :=
    annihilatingIdealGraph_adj.mpr ⟨fun h ↦ hxy_ne_span 0 1 (by simpa [a₁, b₂] using h),
      by rw [Ideal.span_singleton_mul_span_singleton, sq, ← mul_assoc, hxy, zero_mul,
        Ideal.span_singleton_zero]⟩
  have hab21 : (annihilatingIdealGraph (Example4Ring K)).Adj a₂ b₁ :=
    annihilatingIdealGraph_adj.mpr ⟨fun h ↦ hxy_ne_span 1 0 (by simpa [a₂, b₁] using h),
      by rw [Ideal.span_singleton_mul_span_singleton, sq, mul_assoc, hxy, mul_zero,
        Ideal.span_singleton_zero]⟩
  have hab22 : (annihilatingIdealGraph (Example4Ring K)).Adj a₂ b₂ :=
    annihilatingIdealGraph_adj.mpr ⟨fun h ↦ hxy_ne_span 1 1 (by simpa [a₂, b₂] using h),
      by rw [Ideal.span_singleton_mul_span_singleton, sq, sq, mul_assoc x x, ← mul_assoc x y,
        hxy, zero_mul, mul_zero, Ideal.span_singleton_zero]⟩
  have hnstar : ¬ IsStarGraph (annihilatingIdealGraph (Example4Ring K)) := by
    intro hstar
    let w : (annihilatingIdealGraph (Example4Ring K)).Walk a₁ a₁ :=
      .cons hab11 (.cons hab21.symm (.cons hab22 (.cons hab12.symm .nil)))
    have hw : w.IsCycle := by
      rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
      dsimp [w]
      exact ⟨((SimpleGraph.Walk.IsPath.nil.cons (by simpa using hab12.symm.ne)).cons
        (by simpa using ⟨hab22.ne, ha_ne.symm⟩)).cons
        (by simpa using ⟨hab21.symm.ne, hb_ne, hab11.symm.ne⟩), by simp⟩
    have hle4 : (annihilatingIdealGraph (Example4Ring K)).egirth ≤ 4 :=
      hw.egirth_le_length.trans_eq (by simp [w])
    have htop := isStarGraph_egirth_eq_top hstar
    rw [htop] at hle4
    exact absurd hle4 (by decide)
  have htfae :=
    annihilatorIdealGraph_egirth_eq_four_tfae_of_isReduced hnd (R := Example4Ring K)
  have h14 := htfae.out 1 4
  have h45 := htfae.out 4 5
  have h46 := htfae.out 4 6
  have hg4 : (annihilatorIdealGraph (Example4Ring K)).egirth = 4 := h14.mpr ⟨h2, hnstar⟩
  have hcb_ag : IsCompleteBipartiteTwoGe (annihilatingIdealGraph (Example4Ring K)) :=
    h45.mp ⟨h2, hnstar⟩
  have hcb_ai : IsCompleteBipartiteTwoGe (annihilatorIdealGraph (Example4Ring K)) :=
    h46.mp ⟨h2, hnstar⟩
  have hφX_alg : ∀ a : K, φX (algebraMap K (Example4Ring K) a) = Polynomial.C a := fun a ↦ by
    change φX (mk (MvPolynomial.C a)) = Polynomial.C a
    simp [φX, mk, evalXHom]
  have hφY_alg : ∀ a : K, φY (algebraMap K (Example4Ring K) a) = Polynomial.C a := fun a ↦ by
    change φY (mk (MvPolynomial.C a)) = Polynomial.C a
    simp [φY, mk, evalYHom]
  have hcompXX : φX.comp (example4InlX K) = RingHom.id (Polynomial K) := by
    apply Polynomial.ringHom_ext'
    · refine RingHom.ext fun a ↦ ?_
      simp [RingHom.comp_apply, example4InlX, hφX_alg]
    · simpa [RingHom.comp_apply, example4InlX] using hφX_x
  have hφX_inlX : ∀ f : Polynomial K, φX (example4InlX K f) = f := RingHom.congr_fun hcompXX
  have hcompYY : φY.comp (example4InlY K) = RingHom.id (Polynomial K) := by
    apply Polynomial.ringHom_ext'
    · refine RingHom.ext fun a ↦ ?_
      simp [RingHom.comp_apply, example4InlY, hφY_alg]
    · simpa [RingHom.comp_apply, example4InlY] using hφY_y
  have hφY_inlY : ∀ g : Polynomial K, φY (example4InlY K g) = g := RingHom.congr_fun hcompYY
  have hcompYX : φY.comp (example4InlX K) = Polynomial.C.comp (Polynomial.evalRingHom 0) := by
    apply Polynomial.ringHom_ext'
    · refine RingHom.ext fun a ↦ ?_
      simp [RingHom.comp_apply, example4InlX, hφY_alg]
    · simpa [RingHom.comp_apply, example4InlX] using hφY_x
  have hφY_inlX : ∀ f : Polynomial K, φY (example4InlX K f) = Polynomial.C (f.eval 0) :=
    fun f ↦ by simpa [RingHom.comp_apply] using RingHom.congr_fun hcompYX f
  have hcompXY : φX.comp (example4InlY K) = Polynomial.C.comp (Polynomial.evalRingHom 0) := by
    apply Polynomial.ringHom_ext'
    · refine RingHom.ext fun a ↦ ?_
      simp [RingHom.comp_apply, example4InlY, hφX_alg]
    · simpa [RingHom.comp_apply, example4InlY] using hφX_y
  have hφX_inlY : ∀ g : Polynomial K, φX (example4InlY K g) = Polynomial.C (g.eval 0) :=
    fun g ↦ by simpa [RingHom.comp_apply] using RingHom.congr_fun hcompXY g
  have heval0_eq : ∀ r : Example4Ring K, (φX r).eval 0 = (φY r).eval 0 := fun r ↦ by
    obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective r
    rw [poly_eval_zero_eq_coeff_zero, poly_eval_zero_eq_coeff_zero]
    change (evalXHom F).coeff 0 = (evalYHom F).coeff 0
    rw [coeff_evalXHom, Finsupp.single_zero, ← Finsupp.single_zero (1 : Fin 2), ← coeff_evalYHom]
  have hpx_retract : ∀ {r : Example4Ring K}, r ∈ px →
      (φX r).eval 0 = 0 ∧ r = example4InlX K (φX r) := by
    intro r hr
    have hYr : φY r = 0 := RingHom.mem_ker.mp (hkerY_eq.symm ▸ hr)
    have hev0 : (φX r).eval 0 = 0 := by rw [heval0_eq, hYr, Polynomial.eval_zero]
    refine ⟨hev0, sub_eq_zero.mp ?_⟩
    rw [← Ideal.mem_bot, ← hinf_pxy, Ideal.mem_inf]
    refine ⟨?_, ?_⟩
    · rw [← hkerY_eq, RingHom.mem_ker, map_sub, hYr, hφY_inlX, hev0, map_zero, sub_self]
    · rw [← hkerX_eq, RingHom.mem_ker, map_sub, hφX_inlX, sub_self]
  have hpy_retract : ∀ {r : Example4Ring K}, r ∈ py →
      (φY r).eval 0 = 0 ∧ r = example4InlY K (φY r) := by
    intro r hr
    have hXr : φX r = 0 := RingHom.mem_ker.mp (hkerX_eq.symm ▸ hr)
    have hev0 : (φY r).eval 0 = 0 := by rw [← heval0_eq, hXr, Polynomial.eval_zero]
    refine ⟨hev0, sub_eq_zero.mp ?_⟩
    rw [← Ideal.mem_bot, ← hinf_pxy, Ideal.mem_inf]
    refine ⟨?_, ?_⟩
    · rw [← hkerY_eq, RingHom.mem_ker, map_sub, hφY_inlY, sub_self]
    · rw [← hkerX_eq, RingHom.mem_ker, map_sub, hXr, hφX_inlY, hev0, map_zero, sub_self]
  have hsurjX : Function.Surjective φX := fun f ↦ ⟨example4InlX K f, hφX_inlX f⟩
  have hsurjY : Function.Surjective φY := fun g ↦ ⟨example4InlY K g, hφY_inlY g⟩
  let V₁ : Set (AnnihilatingIdealVertex (Example4Ring K)) :=
    {v | ∃ f : Polynomial K, f.eval 0 = 0 ∧ f ≠ 0 ∧ v.1 = Ideal.span {example4InlX K f}}
  let V₂ : Set (AnnihilatingIdealVertex (Example4Ring K)) :=
    {v | ∃ g : Polynomial K, g.eval 0 = 0 ∧ g ≠ 0 ∧ v.1 = Ideal.span {example4InlY K g}}
  have hV1_eq : V₁ = {v : AnnihilatingIdealVertex (Example4Ring K) | v.1 ≤ px} := by
    ext v
    constructor
    · rintro ⟨f, hf0, _, hsp⟩
      change v.1 ≤ px
      rw [hsp, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
        ← hkerY_eq, RingHom.mem_ker, hφY_inlX, hf0, map_zero]
    · intro hv_px
      change v.1 ≤ px at hv_px
      let f : Polynomial K := Submodule.IsPrincipal.generator (v.1.map φX)
      have hf_span : Ideal.span {f} = v.1.map φX :=
        Submodule.IsPrincipal.span_singleton_generator (v.1.map φX)
      have hf_mem : f ∈ v.1.map φX := hf_span ▸ Ideal.mem_span_singleton_self f
      obtain ⟨r₀, hr₀, hφr₀⟩ := (Ideal.mem_map_iff_of_surjective φX hsurjX).mp hf_mem
      obtain ⟨hev0, hr₀_eq⟩ := hpx_retract (hv_px hr₀)
      have hsp_eq : v.1 = Ideal.span {example4InlX K f} := by
        apply le_antisymm
        · intro r hr
          have hφr : φX r ∈ Ideal.span {f} := hf_span.symm ▸ Ideal.mem_map_of_mem φX hr
          obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hφr
          rw [(hpx_retract (hv_px hr)).2, hq, map_mul]
          exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
        · rw [Ideal.span_le, Set.singleton_subset_iff]
          rwa [← hφr₀, ← hr₀_eq]
      have hf_ne : f ≠ 0 := fun hf0 ↦ v.2.1 (by
        rw [hsp_eq, hf0, map_zero, Ideal.span_singleton_zero])
      exact ⟨f, hφr₀ ▸ hev0, hf_ne, hsp_eq⟩
  have hV2_eq : V₂ = {v : AnnihilatingIdealVertex (Example4Ring K) | v.1 ≤ py} := by
    ext v
    constructor
    · rintro ⟨g, hg0, _, hsp⟩
      change v.1 ≤ py
      rw [hsp, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
        ← hkerX_eq, RingHom.mem_ker, hφX_inlY, hg0, map_zero]
    · intro hv_py
      change v.1 ≤ py at hv_py
      let g : Polynomial K := Submodule.IsPrincipal.generator (v.1.map φY)
      have hg_span : Ideal.span {g} = v.1.map φY :=
        Submodule.IsPrincipal.span_singleton_generator (v.1.map φY)
      have hg_mem : g ∈ v.1.map φY := hg_span ▸ Ideal.mem_span_singleton_self g
      obtain ⟨r₀, hr₀, hφr₀⟩ := (Ideal.mem_map_iff_of_surjective φY hsurjY).mp hg_mem
      obtain ⟨hev0, hr₀_eq⟩ := hpy_retract (hv_py hr₀)
      have hsp_eq : v.1 = Ideal.span {example4InlY K g} := by
        apply le_antisymm
        · intro r hr
          have hφr : φY r ∈ Ideal.span {g} := hg_span.symm ▸ Ideal.mem_map_of_mem φY hr
          obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hφr
          rw [(hpy_retract (hv_py hr)).2, hq, map_mul]
          exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
        · rw [Ideal.span_le, Set.singleton_subset_iff]
          rwa [← hφr₀, ← hr₀_eq]
      have hg_ne : g ≠ 0 := fun hg0 ↦ v.2.1 (by
        rw [hsp_eq, hg0, map_zero, Ideal.span_singleton_zero])
      exact ⟨g, hφr₀ ▸ hev0, hg_ne, hsp_eq⟩
  have hXpow_inj : ∀ {m n : ℕ},
      Ideal.span {(Polynomial.X : Polynomial K) ^ m} =
        Ideal.span {(Polynomial.X : Polynomial K) ^ n} → m = n := by
    intro m n hmn
    obtain ⟨p, hp⟩ := Ideal.mem_span_singleton.mp (hmn ▸ Ideal.mem_span_singleton_self _)
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (hmn.symm ▸ Ideal.mem_span_singleton_self _)
    have hp0 : p ≠ 0 := fun h0 ↦ pow_ne_zero m Polynomial.X_ne_zero (by rw [hp, h0, mul_zero])
    have hq0 : q ≠ 0 := fun h0 ↦ pow_ne_zero n Polynomial.X_ne_zero (by rw [hq, h0, mul_zero])
    have hd1 : m = n + p.natDegree := by
      have := congrArg Polynomial.natDegree hp
      rwa [Polynomial.natDegree_X_pow,
        Polynomial.natDegree_mul (pow_ne_zero n Polynomial.X_ne_zero) hp0,
        Polynomial.natDegree_X_pow] at this
    have hd2 : n = m + q.natDegree := by
      have := congrArg Polynomial.natDegree hq
      rwa [Polynomial.natDegree_X_pow,
        Polynomial.natDegree_mul (pow_ne_zero m Polynomial.X_ne_zero) hq0,
        Polynomial.natDegree_X_pow] at this
    omega
  have hinfV1 : Infinite V₁ := by
    rw [hV1_eq]
    refine Infinite.of_injective (fun n : ℕ ↦
      ⟨⟨Ideal.span {x ^ (n + 1)}, hv (x ^ (n + 1)) y
        (fun h ↦ hx0 (IsReduced.eq_zero x ⟨n + 1, h⟩)) hy0
        (by rw [pow_succ, mul_assoc, hxy, mul_zero])⟩,
        Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
          (by rw [pow_succ']; exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self x)))⟩) ?_
    intro m n hmn
    have hsp : Ideal.span {x ^ (m + 1)} = Ideal.span {x ^ (n + 1)} :=
      congrArg (fun u : {v : AnnihilatingIdealVertex (Example4Ring K) | v.1 ≤ px} ↦ u.1.1) hmn
    have hmap := congrArg (Ideal.map φX) hsp
    simp only [Ideal.map_span, Set.image_singleton, map_pow, hφX_x] at hmap
    exact Nat.succ.inj (hXpow_inj hmap)
  have hinfV2 : Infinite V₂ := by
    rw [hV2_eq]
    refine Infinite.of_injective (fun n : ℕ ↦
      ⟨⟨Ideal.span {y ^ (n + 1)}, hv (y ^ (n + 1)) x
        (fun h ↦ hy0 (IsReduced.eq_zero y ⟨n + 1, h⟩)) hx0
        (by rw [pow_succ, mul_assoc, mul_comm y x, hxy, mul_zero])⟩,
        Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
          (by rw [pow_succ']; exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self y)))⟩) ?_
    intro m n hmn
    have hsp : Ideal.span {y ^ (m + 1)} = Ideal.span {y ^ (n + 1)} :=
      congrArg (fun u : {v : AnnihilatingIdealVertex (Example4Ring K) | v.1 ≤ py} ↦ u.1.1) hmn
    have hmap := congrArg (Ideal.map φY) hsp
    simp only [Ideal.map_span, Set.image_singleton, map_pow, hφY_y] at hmap
    exact Nat.succ.inj (hXpow_inj hmap)
  have hpx_mp : px ∈ minimalPrimes (Example4Ring K) := by rw [hmp_eq]; exact Set.mem_insert _ _
  have hpy_mp : py ∈ minimalPrimes (Example4Ring K) := by
    rw [hmp_eq]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
  have hiso_ag : Nonempty (annihilatingIdealGraph (Example4Ring K) ≃g
      completeBipartiteGraph V₁ V₂) := by
    rw [hV1_eq, hV2_eq]
    exact completeBipartiteIso_of_minimalPrimes_pair hpx_mp hpy_mp hinf_pxy hann_px hann_py
  have hiso_ai : Nonempty (annihilatorIdealGraph (Example4Ring K) ≃g
      completeBipartiteGraph V₁ V₂) := heq_g ▸ hiso_ag
  exact ⟨hnt, hnd, hred, h2, heq_g, hg4, heq_g ▸ hg4, hcb_ag, hcb_ai,
    hinfV1, hinfV2, hiso_ag, hiso_ai⟩

end PolynomialExample

end Papers.arxiv_1707_04697
