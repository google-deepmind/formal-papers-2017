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

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.Nilpotent.Lemmas
public import Papers.arxiv_1707_04697.Defs

import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Papers.arxiv_1707_04697.GirthFour

/-!
# Non-Reduced Rings: Zero-Divisor Ideals, Nilpotent Ideals, and Minimal Ideals

This module formalizes the first part of the non-reduced ring theory in Section 3 of Nikmehr and
Hosseini, *More on the Annihilator-Ideal Graph of a Commutative Ring* (`arXiv:1707.04697v1`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_1707_04697.annihilatorIdealGraph_ne_of_not_isZeroDivisorIdeal`:
  if $R$ is non-reduced and $Z(R)$ is not an ideal, then $A_I(R) \neq \mathbb{AG}(R)$.
- `Papers.arxiv_1707_04697.annihilatorIdealGraph_induce_nilpotent_eq_top`:
  the induced subgraph of $A_I(R)$ on nonzero nilpotent ideals is complete.
- `Papers.arxiv_1707_04697.annihilatingIdealGraph_induce_nilpotent_eq_top_of_nilradical_sq_eq_bot`,
  `Papers.arxiv_1707_04697.lemma_non1_converse_counterexample`,
  `Papers.arxiv_1707_04697.nilradical_sq_eq_bot_iff_induce_nilpotent_eq_top_of_eq`:
  completeness of the induced subgraph of $\mathbb{AG}(R)$ on nilpotent ideals when
  $(\mathrm{Nil}(R))^2 = (0)$, a counterexample on $\mathbb{Z}[T] \times \mathbb{Z}/8\mathbb{Z}$
  to the unqualified non-PIR converse, and the repaired converse.
- `Papers.arxiv_1707_04697.exists_nilradical_pow_eq_bot_of_isPrincipalIdealRing`,
  `Papers.arxiv_1707_04697.nilpotent_ideal_eq_nilradical_pow_of_isLocalRing_of_isPIR`,
  `Papers.arxiv_1707_04697.annihilatingIdealGraph_induce_nilpotent_eq_top_of_isLocalRing_of_isPIR`,
  `Papers.arxiv_1707_04697.pir_remark_decomposable_counterexample`:
  nilpotency of $\mathrm{Nil}(R)$ in non-reduced principal ideal rings, classification of nonzero
  nilpotent ideals and completeness for $n \in \{2, 3\}$ in local (special) principal ideal rings,
  and a decomposable-PIR counterexample on $\mathbb{Z}/8\mathbb{Z} \times \mathbb{Z}/8\mathbb{Z}$.
- `Papers.arxiv_1707_04697.annihilatorIdealGraph_ne_and_egirth_eq_three_of_not_isPIR`:
  for a non-reduced ring $R$ that is not a principal ideal ring with $(\mathrm{Nil}(R))^2 \neq (0)$,
  $A_I(R) \neq \mathbb{AG}(R)$ and $\mathrm{gr}(A_I(R)) = 3$.
- `Papers.arxiv_1707_04697.isAtom_mem_nonzeroAnnihilatingIdeals` and
  `Papers.arxiv_1707_04697.neighborSet_annihilatingIdealGraph_eq_of_isAtom`:
  minimal ideals are vertices of $\mathbb{AG}(R)$ and have identical neighborhoods in
  $\mathbb{AG}(R)$ and $A_I(R)$.
- `Papers.arxiv_1707_04697.mul_eq_bot_of_isZeroDivisorIdeal_of_isAtom` and
  `Papers.arxiv_1707_04697.exists_isAtom_starGraph_of_no_triangle`:
  structural star-center lemmas for minimal ideals when $Z(R)$ is an ideal and when
  $\mathbb{AG}(R)$ is triangle-free.

## Source correspondence

- Section 3 (`arXiv:1707.04697v1`, Theorem 21 through Lemma 26):
  - Theorem 21 (`annihilatorIdealGraph_ne_of_not_isZeroDivisorIdeal`) and Theorem 22
    (`annihilatorIdealGraph_induce_nilpotent_eq_top`);
  - Lemma 23 (`annihilatingIdealGraph_induce_nilpotent_eq_top_of_nilradical_sq_eq_bot`,
    `nilradical_sq_eq_bot_iff_induce_nilpotent_eq_top_of_eq`): the unqualified non-PIR converse in
    the source is refuted by `lemma_non1_converse_counterexample` on
    $\mathbb{Z}[T] \times \mathbb{Z}/8\mathbb{Z}$, which is non-reduced and not a PIR with
    $(\mathrm{Nil}(R))^2 \neq (0)$ while its only nonzero nilpotent ideals $0 \times (2)$ and
    $0 \times (4)$ have product $(0)$;
  - Remark 24 (`exists_nilradical_pow_eq_bot_of_isPrincipalIdealRing`,
    `nilpotent_ideal_eq_nilradical_pow_of_isLocalRing_of_isPIR`,
    `annihilatingIdealGraph_induce_nilpotent_eq_top_of_isLocalRing_of_isPIR`): while
    $(\mathrm{Nil}(R))^n = (0)$ holds for every non-reduced PIR, the full classification of nonzero
    nilpotent ideals and $n = 3$ completeness require $R$ to be local/indecomposable, as shown by
    `pir_remark_decomposable_counterexample` on
    $\mathbb{Z}/8\mathbb{Z} \times \mathbb{Z}/8\mathbb{Z}$;
  - Theorem 25 (`annihilatorIdealGraph_ne_and_egirth_eq_three_of_not_isPIR`) and Lemma 26
    (`isAtom_mem_nonzeroAnnihilatingIdeals`, `neighborSet_annihilatingIdealGraph_eq_of_isAtom`,
    `mul_eq_bot_of_isZeroDivisorIdeal_of_isAtom`, `exists_isAtom_starGraph_of_no_triangle`).
-/

@[expose] public section

universe u

namespace Papers.arxiv_1707_04697

section BasicNonReduced

/-- Every non-reduced commutative ring contains a nonzero square-zero element. -/
theorem exists_ne_zero_sq_eq_zero_of_not_isReduced {R : Type*} [CommRing R] (hnr : ¬ IsReduced R) :
    ∃ x : R, x ≠ 0 ∧ x ^ 2 = 0 := by
  have hnil : ∃ y : R, IsNilpotent y ∧ y ≠ 0 := by
    by_contra! hall
    exact hnr ⟨fun y hy ↦ hall y hy⟩
  obtain ⟨y, ⟨n, hn⟩, hy0⟩ := hnil
  classical
  have hex : ∃ m : ℕ, 1 ≤ m ∧ y ^ m = 0 := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [pow_zero] at hn
      exact ⟨1, le_rfl, by rw [pow_one, ← mul_one y, hn, mul_zero]⟩
    · exact ⟨n, Nat.pos_of_ne_zero hn0, hn⟩
  let m := Nat.find hex
  have hm : 1 ≤ m ∧ y ^ m = 0 := Nat.find_spec hex
  have hm2 : 2 ≤ m := by
    by_contra hlt
    have hm1 : m = 1 := by omega
    exact hy0 (by simpa [hm1] using hm.2)
  have hprev : y ^ (m - 1) ≠ 0 := by
    intro h0
    have hlt : m - 1 < m := by omega
    exact Nat.find_min hex hlt ⟨by omega, h0⟩
  refine ⟨y ^ (m - 1), hprev, ?_⟩
  have hexp : 2 * (m - 1) = m + (m - 2) := by omega
  rw [← pow_mul, mul_comm, hexp, pow_add, hm.2, zero_mul]

/-- Every non-reduced commutative ring is nontrivial. -/
theorem nontrivial_of_not_isReduced {R : Type*} [CommRing R] (hnr : ¬ IsReduced R) :
    Nontrivial R := by
  obtain ⟨x, hx0, _⟩ := exists_ne_zero_sq_eq_zero_of_not_isReduced hnr
  exact ⟨⟨x, 0, hx0⟩⟩

/-- Every non-reduced commutative ring is not an integral domain. -/
theorem not_isDomain_of_not_isReduced {R : Type*} [CommRing R] (hnr : ¬ IsReduced R) :
    ¬ IsDomain R := by
  intro hdom
  obtain ⟨x, hx0, hx2⟩ := exists_ne_zero_sq_eq_zero_of_not_isReduced hnr
  rw [sq] at hx2
  exact (mul_eq_zero.mp hx2).elim hx0 hx0

private lemma ideal_mul_eq_bot_iff_le_ann {R : Type*} [CommRing R] (I J : Ideal R) :
    I * J = ⊥ ↔ I ≤ J.annihilator := by
  rw [eq_bot_iff, Ideal.mul_le]
  simp [IsConcreteLE.le_iff, Submodule.mem_annihilator, smul_eq_mul]

/-- Every nonzero nilpotent ideal of `R` belongs to `𝔸(R)*`. -/
theorem mem_nonzeroAnnihilatingIdeals_of_isNilpotent {R : Type*} [CommRing R] {I : Ideal R}
    (hI0 : I ≠ ⊥) (hnil : IsNilpotent I) : I ∈ nonzeroAnnihilatingIdeals R := by
  classical
  obtain ⟨n, hn⟩ := hnil
  rw [Ideal.zero_eq_bot] at hn
  have hex : ∃ m : ℕ, 1 ≤ m ∧ I ^ m = ⊥ := by
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [pow_zero, Ideal.one_eq_top] at hn
      exact ⟨1, le_rfl, by rw [pow_one]; exact eq_bot_iff.mpr (hn ▸ le_top)⟩
    · exact ⟨n, Nat.pos_of_ne_zero hn0, hn⟩
  let m := Nat.find hex
  have hm : 1 ≤ m ∧ I ^ m = ⊥ := Nat.find_spec hex
  have hm2 : 2 ≤ m := by
    by_contra hlt
    have hm1 : m = 1 := by omega
    exact hI0 (by simpa [hm1] using hm.2)
  have hprev : I ^ (m - 1) ≠ ⊥ := fun h0 ↦ Nat.find_min hex (by omega) ⟨by omega, h0⟩
  refine ⟨hI0, fun hann ↦ hprev (eq_bot_iff.mpr (hann ▸ ?_))⟩
  rw [← ideal_mul_eq_bot_iff_le_ann, ← pow_succ, Nat.sub_add_cancel (by omega)]
  exact hm.2

private lemma adj_of_mul_ne_bot_of_ann_inf_eq_bot {R : Type*} [CommRing R]
    {U V : AnnihilatingIdealVertex R} (hUV : U.1 * V.1 ≠ ⊥)
    (hinf : U.1.annihilator ⊓ V.1.annihilator = ⊥) :
    (annihilatorIdealGraph R).Adj U V ∧ ¬ (annihilatingIdealGraph R).Adj U V := by
  have h1 : ¬ U.1.annihilator ≤ V.1.annihilator := fun hle ↦
    U.2.2 (by rw [← inf_eq_left.mpr hle, hinf])
  have h2 : ¬ V.1.annihilator ≤ U.1.annihilator := fun hle ↦
    V.2.2 (by rw [← inf_eq_right.mpr hle, hinf])
  exact ⟨annihilatorIdealGraph_adj_of_not_le h1 h2,
    fun hadj ↦ hUV (annihilatingIdealGraph_adj.mp hadj).2⟩

/-- If `R` is non-reduced and `Z(R)` is not an ideal of `R`, then `A_I(R) ≠ 𝔸𝔾(R)`. -/
theorem annihilatorIdealGraph_ne_of_not_isZeroDivisorIdeal {R : Type*} [CommRing R]
    (hnr : ¬ IsReduced R) (hnz : ¬ IsZeroDivisorIdeal R) :
    annihilatorIdealGraph R ≠ annihilatingIdealGraph R := by
  obtain ⟨x, hx0, hx2⟩ := exists_ne_zero_sq_eq_zero_of_not_isReduced hnr
  have hadd : ∃ a b : R, a ∈ zeroDivisors R ∧ b ∈ zeroDivisors R ∧
      a + b ∉ zeroDivisors R := by
    by_contra! hclosed
    apply hnz
    refine ⟨{
      carrier := zeroDivisors R
      add_mem' := fun ha hb ↦ hclosed _ _ ha hb
      zero_mem' := ⟨x, hx0, zero_mul x⟩
      smul_mem' := fun r a ⟨s, hs0, has⟩ ↦ ⟨s, hs0, by rw [smul_eq_mul, mul_assoc, has, mul_zero]⟩
    }, rfl⟩
  obtain ⟨a, b, haZ, hbZ, habZ⟩ := hadd
  have hreg : ∀ r : R, r * (a + b) = 0 → r = 0 := by
    intro r hr
    by_contra hr0
    exact habZ ⟨r, hr0, mul_comm (a + b) r ▸ hr⟩
  by_cases hab : a * b ≠ 0
  · have ha0 : a ≠ 0 := fun h ↦ hab (by simp [h])
    have hb0 : b ≠ 0 := fun h ↦ hab (by simp [h])
    let U : AnnihilatingIdealVertex R :=
      ⟨Ideal.span {a}, span_singleton_mem_nonzeroAnnihilatingIdeals_of_mem_zeroDivisors ha0 haZ⟩
    let V : AnnihilatingIdealVertex R :=
      ⟨Ideal.span {b}, span_singleton_mem_nonzeroAnnihilatingIdeals_of_mem_zeroDivisors hb0 hbZ⟩
    have hUV : U.1 * V.1 ≠ ⊥ := by
      intro hbot
      apply hab
      have hmem : a * b ∈ (⊥ : Ideal R) := hbot ▸
        Ideal.mul_mem_mul (Ideal.mem_span_singleton_self a) (Ideal.mem_span_singleton_self b)
      exact Ideal.mem_bot.mp hmem
    have hinf : U.1.annihilator ⊓ V.1.annihilator = ⊥ := by
      rw [eq_bot_iff]
      intro r hr
      rw [Ideal.mem_inf, Submodule.mem_annihilator_span_singleton,
        Submodule.mem_annihilator_span_singleton, smul_eq_mul, smul_eq_mul] at hr
      rw [Ideal.mem_bot]
      exact hreg r (by rw [mul_add, hr.1, hr.2, add_zero])
    have ⟨hadj, hnadj⟩ := adj_of_mul_ne_bot_of_ann_inf_eq_bot hUV hinf
    exact fun heq ↦ hnadj (heq ▸ hadj)
  · push Not at hab
    have haux : ∀ p q : R, p ∈ zeroDivisors R → q ∈ zeroDivisors R →
        p + q ∉ zeroDivisors R → p * q = 0 → q * x ≠ 0 →
        annihilatorIdealGraph R ≠ annihilatingIdealGraph R := by
      intro p q _ hqZ hpqZ hpq hqx0
      have hreg' : ∀ r : R, r * (p + q) = 0 → r = 0 := fun r hr ↦ by
        by_contra hr0
        exact hpqZ ⟨r, hr0, mul_comm (p + q) r ▸ hr⟩
      have hq0 : q ≠ 0 := fun h ↦ hqx0 (by simp [h])
      have hU0 : Ideal.span ({p, x} : Set R) ≠ ⊥ := fun h ↦ hx0 (Ideal.mem_bot.mp
        (h ▸ Ideal.subset_span (Set.mem_insert_of_mem p rfl)))
      have hUann : (Ideal.span ({p, x} : Set R)).annihilator ≠ ⊥ := by
        rw [Submodule.ne_bot_iff]
        refine ⟨q * x, ?_, hqx0⟩
        rw [Submodule.mem_annihilator]
        intro z hz
        rw [smul_eq_mul]
        refine Submodule.span_induction ?_ (by simp) (fun u v _ _ hu hv ↦ by
          rw [mul_add, hu, hv, add_zero]) (fun r u _ hu ↦ by
          rw [smul_eq_mul, ← mul_assoc, mul_comm (q * x) r, mul_assoc, hu, mul_zero]) hz
        rintro y (hy | hy)
        · rw [hy]
          calc (q * x) * p = (p * q) * x := by ring
            _ = 0 := by rw [hpq, zero_mul]
        · rw [Set.mem_singleton_iff.mp hy]
          calc (q * x) * x = q * x ^ 2 := by ring
            _ = 0 := by rw [hx2, mul_zero]
      let U : AnnihilatingIdealVertex R := ⟨Ideal.span {p, x}, hU0, hUann⟩
      let V : AnnihilatingIdealVertex R :=
        ⟨Ideal.span {q}, span_singleton_mem_nonzeroAnnihilatingIdeals_of_mem_zeroDivisors hq0 hqZ⟩
      have hUV : U.1 * V.1 ≠ ⊥ := fun hbot ↦ hqx0 (by
        have hmem : x * q ∈ (⊥ : Ideal R) := hbot ▸ Ideal.mul_mem_mul
          (Ideal.subset_span (Set.mem_insert_of_mem p rfl)) (Ideal.mem_span_singleton_self q)
        rw [mul_comm] at hmem
        exact Ideal.mem_bot.mp hmem)
      have hinf : U.1.annihilator ⊓ V.1.annihilator = ⊥ := by
        rw [eq_bot_iff]
        intro r hr
        rw [Ideal.mem_inf, Submodule.mem_annihilator, Submodule.mem_annihilator_span_singleton,
          smul_eq_mul] at hr
        have hrp : r * p = 0 := hr.1 p (Ideal.subset_span (Set.mem_insert p {x}))
        rw [Ideal.mem_bot]
        exact hreg' r (by rw [mul_add, hrp, hr.2, add_zero])
      have ⟨hadj, hnadj⟩ := adj_of_mul_ne_bot_of_ann_inf_eq_bot hUV hinf
      exact fun heq ↦ hnadj (heq ▸ hadj)
    have habx : (a + b) * x ≠ 0 := fun h ↦ hx0 (hreg x (mul_comm (a + b) x ▸ h))
    by_cases hbx : b * x ≠ 0
    · exact haux a b haZ hbZ habZ hab hbx
    · push Not at hbx
      have hax : a * x ≠ 0 := fun h ↦ habx (by rw [add_mul, h, hbx, add_zero])
      exact haux b a hbZ haZ (by rwa [add_comm]) (mul_comm a b ▸ hab) hax

end BasicNonReduced

section NilpotentClique

/-- The induced subgraph of `A_I(R)` on nonzero nilpotent ideals is a complete graph. -/
theorem annihilatorIdealGraph_induce_nilpotent_eq_top (R : Type*) [CommRing R] :
    (annihilatorIdealGraph R).induce {I : AnnihilatingIdealVertex R | IsNilpotent I.1} = ⊤ := by
  classical
  ext ⟨I, hInil⟩ ⟨J, hJnil⟩
  rw [SimpleGraph.induce_adj, SimpleGraph.top_adj]
  refine ⟨fun h ↦ fun heq ↦ h.ne (congrArg Subtype.val heq), fun hne ↦ ?_⟩
  have hne' : I ≠ J := fun h ↦ hne (Subtype.ext h)
  by_cases hIJ : I.1 * J.1 = ⊥
  · exact annihilatorIdealGraph_adj_of_annihilatingIdealGraph_adj
      (annihilatingIdealGraph_adj.mpr ⟨hne', hIJ⟩)
  · by_contra hnadj
    have hor := (not_annihilatorIdealGraph_adj_iff hne').mp hnadj
    have hstep : ∀ A B : AnnihilatingIdealVertex R, IsNilpotent B.1 →
        A.1 * B.1 ≠ ⊥ → (A.1 * B.1).annihilator = A.1.annihilator → False := by
      intro A B ⟨n, hn⟩ hAB heq
      rw [Ideal.zero_eq_bot] at hn
      have hex : ∃ k : ℕ, 1 ≤ k ∧ A.1 * B.1 ^ k = ⊥ := by
        rcases eq_or_ne n 0 with rfl | hn0
        · rw [pow_zero, Ideal.one_eq_top] at hn
          exact ⟨1, le_rfl, by rw [pow_one]; exact eq_bot_iff.mpr (hn ▸ le_top)⟩
        · exact ⟨n, Nat.pos_of_ne_zero hn0, by rw [hn, Ideal.mul_bot]⟩
      let k := Nat.find hex
      have hk : 1 ≤ k ∧ A.1 * B.1 ^ k = ⊥ := Nat.find_spec hex
      have hk2 : 2 ≤ k := by
        by_contra hlt
        have hk1 : k = 1 := by omega
        exact hAB (by simpa [hk1] using hk.2)
      have hprev : A.1 * B.1 ^ (k - 1) ≠ ⊥ := fun h0 ↦
        Nat.find_min hex (by omega) ⟨by omega, h0⟩
      have hle_ann : B.1 ^ (k - 1) ≤ (A.1 * B.1).annihilator := by
        rw [← ideal_mul_eq_bot_iff_le_ann, mul_comm, mul_assoc, ← pow_succ',
          Nat.sub_add_cancel (by omega)]
        exact hk.2
      rw [heq, ← ideal_mul_eq_bot_iff_le_ann, mul_comm] at hle_ann
      exact hprev hle_ann
    rcases hor with h1 | h2
    · exact hstep I J hJnil hIJ h1
    · exact hstep J I hInil (mul_comm I.1 J.1 ▸ hIJ) (mul_comm I.1 J.1 ▸ h2)

/-- If `(Nil(R))^2 = ⊥`, then the induced subgraph of `𝔸𝔾(R)` on nonzero nilpotent ideals is
complete. -/
theorem annihilatingIdealGraph_induce_nilpotent_eq_top_of_nilradical_sq_eq_bot
    {R : Type*} [CommRing R] (hsq : nilradical R ^ 2 = ⊥) :
    (annihilatingIdealGraph R).induce {I : AnnihilatingIdealVertex R | IsNilpotent I.1} = ⊤ := by
  ext ⟨I, hInil⟩ ⟨J, hJnil⟩
  rw [SimpleGraph.induce_adj, SimpleGraph.top_adj, annihilatingIdealGraph_adj]
  refine ⟨fun h ↦ fun heq ↦ h.1 (congrArg Subtype.val heq), fun hne ↦ ⟨fun h ↦ hne (Subtype.ext h),
    ?_⟩⟩
  have hle : ∀ K : Ideal R, IsNilpotent K → K ≤ nilradical R := by
    rintro K ⟨n, hn⟩ x hx
    rw [Ideal.zero_eq_bot] at hn
    exact ⟨n, Ideal.mem_bot.mp (hn ▸ Ideal.pow_mem_pow hx n)⟩
  have hmul : I.1 * J.1 ≤ nilradical R ^ 2 := by
    rw [sq]
    exact Ideal.mul_mono (hle I.1 hInil) (hle J.1 hJnil)
  exact eq_bot_iff.mpr (hmul.trans (le_of_eq hsq))

/-- Counterexample showing that a non-reduced commutative ring that is not a principal ideal ring
with a complete induced subgraph of `𝔸𝔾(R)` on nonzero nilpotent ideals need not satisfy
`(Nil(R))^2 = ⊥`: witnessed by `R = ℤ[T] × ℤ/8ℤ`. -/
theorem lemma_non1_converse_counterexample :
    ¬ IsReduced (Polynomial ℤ × ZMod 8) ∧
      ¬ IsPrincipalIdealRing (Polynomial ℤ × ZMod 8) ∧
      nilradical (Polynomial ℤ × ZMod 8) ^ 2 ≠ ⊥ ∧
      (annihilatingIdealGraph (Polynomial ℤ × ZMod 8)).induce
        {I : AnnihilatingIdealVertex (Polynomial ℤ × ZMod 8) | IsNilpotent I.1} = ⊤ := by
  have hnr : ¬ IsReduced (Polynomial ℤ × ZMod 8) := by
    intro hred
    have h0 : ((0 : Polynomial ℤ), (2 : ZMod 8)) = 0 :=
      IsReduced.eq_zero _ ⟨3, Prod.ext (by simp) (by decide)⟩
    exact (by decide : (2 : ZMod 8) ≠ 0) (congrArg Prod.snd h0)
  have hnpir : ¬ IsPrincipalIdealRing (Polynomial ℤ × ZMod 8) := by
    intro hpir
    let I₀ : Ideal (Polynomial ℤ) := Ideal.span {(2 : Polynomial ℤ), Polynomial.X}
    let I : Ideal (Polynomial ℤ × ZMod 8) := Ideal.prod I₀ ⊥
    have hpr : I.IsPrincipal := hpir.principal I
    obtain ⟨g, hg⟩ := hpr.principal
    have hI0 : I₀ = Ideal.span {g.1} := by
      have h1 : I.map (RingHom.fst (Polynomial ℤ) (ZMod 8)) = I₀ := Ideal.map_fst_prod I₀ ⊥
      rw [← h1, hg, Ideal.map_span, Set.image_singleton]
      rfl
    have h2 : (2 : Polynomial ℤ) ∈ Ideal.span {g.1} :=
      hI0 ▸ Ideal.subset_span (Set.mem_insert _ _)
    have hX : Polynomial.X ∈ Ideal.span {g.1} :=
      hI0 ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    obtain ⟨p, hp⟩ := Ideal.mem_span_singleton.mp h2
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hX
    have h2ne0 : (2 : Polynomial ℤ) ≠ 0 := by
      intro h
      have := congrArg (Polynomial.eval 0) h
      simp at this
    have hg0 : g.1 ≠ 0 := fun h ↦ by
      rw [h, zero_mul] at hp
      exact h2ne0 hp
    have hp0 : p ≠ 0 := fun h ↦ by
      rw [h, mul_zero] at hp
      exact h2ne0 hp
    have hdeg2 : (2 : Polynomial ℤ).natDegree = 0 := Polynomial.natDegree_ofNat 2
    have hdeg_add : g.1.natDegree + p.natDegree = 0 := by
      rw [← Polynomial.natDegree_mul hg0 hp0, ← hp, hdeg2]
    have hdeg_g : g.1.natDegree = 0 := by omega
    have hgC : g.1 = Polynomial.C (g.1.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero hdeg_g
    have h1eq : (1 : ℤ) = g.1.coeff 0 * q.coeff 1 := by
      have hc := congrArg (fun f : Polynomial ℤ ↦ f.coeff 1) hq
      rw [hgC, Polynomial.coeff_C_mul] at hc
      simpa using hc
    have hunit : IsUnit (g.1.coeff 0) := isUnit_iff_exists_inv.mpr ⟨q.coeff 1, h1eq.symm⟩
    have hunit_g : IsUnit g.1 := by
      rw [hgC]
      exact hunit.map Polynomial.C
    have htop : I₀ = ⊤ := by
      rw [hI0]
      exact Ideal.span_singleton_eq_top.mpr hunit_g
    have h1mem : (1 : Polynomial ℤ) ∈ I₀ := htop ▸ Submodule.mem_top
    have heven : ∀ f ∈ I₀, Even (Polynomial.eval 0 f) := by
      intro f hf
      refine Submodule.span_induction ?_ (by simp) (fun u v _ _ hu hv ↦ by
        rw [Polynomial.eval_add]; exact hu.add hv) (fun r u _ hu ↦ by
        rw [smul_eq_mul, Polynomial.eval_mul]; exact hu.mul_left _) hf
      rintro y (rfl | rfl)
      · exact ⟨1, by simp⟩
      · exact ⟨0, by simp⟩
    obtain ⟨k, hk⟩ := heven 1 h1mem
    simp only [Polynomial.eval_one] at hk
    omega
  have hsq : nilradical (Polynomial ℤ × ZMod 8) ^ 2 ≠ ⊥ := by
    intro hbot
    have hmem : ((0 : Polynomial ℤ), (2 : ZMod 8)) ∈ nilradical (Polynomial ℤ × ZMod 8) :=
      ⟨3, Ideal.mem_bot.mpr (Prod.ext (by simp) (by decide))⟩
    have hmem2 : ((0 : Polynomial ℤ), (4 : ZMod 8)) ∈ nilradical (Polynomial ℤ × ZMod 8) ^ 2 := by
      have h4 : ((0 : Polynomial ℤ), (4 : ZMod 8)) =
          ((0 : Polynomial ℤ), (2 : ZMod 8)) ^ 2 := Prod.ext (by simp) (by decide)
      rw [h4]
      exact Ideal.pow_mem_pow hmem 2
    rw [hbot, Ideal.mem_bot] at hmem2
    exact (by decide : (4 : ZMod 8) ≠ 0) (congrArg Prod.snd hmem2)
  have hcomp : (annihilatingIdealGraph (Polynomial ℤ × ZMod 8)).induce
      {I : AnnihilatingIdealVertex (Polynomial ℤ × ZMod 8) | IsNilpotent I.1} = ⊤ := by
    have hnt8 : Nontrivial (ZMod 8) := ⟨⟨0, 1, by decide⟩⟩
    have hclass : ∀ I : Ideal (Polynomial ℤ × ZMod 8), I ≠ ⊥ → IsNilpotent I →
        I = Ideal.prod ⊥ (Ideal.span {(2 : ZMod 8)}) ∨
        I = Ideal.prod ⊥ (Ideal.span {(4 : ZMod 8)}) := by
      intro I hI0 ⟨n, hn⟩
      rw [Ideal.zero_eq_bot] at hn
      have hI_prod := Ideal.ideal_prod_eq I
      have hfst : I.map (RingHom.fst (Polynomial ℤ) (ZMod 8)) = ⊥ := by
        rw [eq_bot_iff]
        intro f hf
        obtain ⟨⟨f', c⟩, hfc, rfl⟩ :=
          (Ideal.mem_map_iff_of_surjective _ Prod.fst_surjective).mp hf
        have hpow : ((f', c) ^ n : Polynomial ℤ × ZMod 8) = 0 :=
          Ideal.mem_bot.mp (hn ▸ Ideal.pow_mem_pow hfc n)
        have hfn : f' ^ n = 0 := congrArg Prod.fst hpow
        rw [Ideal.mem_bot]
        exact IsReduced.eq_zero f' ⟨n, hfn⟩
      let J : Ideal (ZMod 8) := I.map (RingHom.snd (Polynomial ℤ) (ZMod 8))
      have hIJ : I = Ideal.prod ⊥ J := by simpa [hfst, J] using hI_prod
      have hJ0 : J ≠ ⊥ := fun h ↦ hI0 (by rw [hIJ, h, Ideal.prod_bot_bot])
      have hJle : J ≤ Ideal.span {(2 : ZMod 8)} := by
        intro c hc
        obtain ⟨⟨f, c'⟩, hfc, rfl⟩ :=
          (Ideal.mem_map_iff_of_surjective _ Prod.snd_surjective).mp hc
        have hpow : ((f, c') ^ n : Polynomial ℤ × ZMod 8) = 0 :=
          Ideal.mem_bot.mp (hn ▸ Ideal.pow_mem_pow hfc n)
        have hcn : c' ^ n = 0 := congrArg Prod.snd hpow
        change c' ∈ Ideal.span {(2 : ZMod 8)}
        fin_cases c'
        · exact Ideal.zero_mem _
        · exfalso
          change (1 : ZMod 8) ^ n = 0 at hcn
          rw [one_pow] at hcn
          exact (by decide : (1 : ZMod 8) ≠ 0) hcn
        · exact Ideal.mem_span_singleton_self 2
        · exfalso
          have hu : IsUnit (3 : ZMod 8) := isUnit_iff_exists_inv.mpr ⟨3, by decide⟩
          exact (hu.pow n).ne_zero hcn
        · exact Ideal.mem_span_singleton.mpr ⟨2, by change (4 : ZMod 8) = 2 * 2; decide⟩
        · exfalso
          have hu : IsUnit (5 : ZMod 8) := isUnit_iff_exists_inv.mpr ⟨5, by decide⟩
          exact (hu.pow n).ne_zero hcn
        · exact Ideal.mem_span_singleton.mpr ⟨3, by change (6 : ZMod 8) = 2 * 3; decide⟩
        · exfalso
          have hu : IsUnit (7 : ZMod 8) := isUnit_iff_exists_inv.mpr ⟨7, by decide⟩
          exact (hu.pow n).ne_zero hcn
      by_cases h2J : (2 : ZMod 8) ∈ J
      · left
        rw [hIJ]
        congr 1
        exact le_antisymm hJle (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h2J))
      · by_cases h6J : (6 : ZMod 8) ∈ J
        · left
          have h2J' : (2 : ZMod 8) ∈ J := by
            have : (3 : ZMod 8) * 6 = 2 := by decide
            exact this ▸ J.mul_mem_left 3 h6J
          exact absurd h2J' h2J
        · right
          rw [hIJ]
          congr 1
          have hmul_cases : ∀ r : ZMod 8, (2 : ZMod 8) * r ∈ J →
              (2 : ZMod 8) * r = 0 ∨ (2 : ZMod 8) * r = 4 := by
            intro r hr
            fin_cases r
            · exact Or.inl (by decide)
            · exact absurd ((show (2 : ZMod 8) * 1 = 2 by decide) ▸ hr) h2J
            · exact Or.inr (by decide)
            · exact absurd ((show (2 : ZMod 8) * 3 = 6 by decide) ▸ hr) h6J
            · exact Or.inl (by decide)
            · exact absurd ((show (2 : ZMod 8) * 5 = 2 by decide) ▸ hr) h2J
            · exact Or.inr (by decide)
            · exact absurd ((show (2 : ZMod 8) * 7 = 6 by decide) ▸ hr) h6J
          apply le_antisymm
          · intro c hc
            obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp (hJle hc)
            rcases hmul_cases r hc with h0 | h4
            · rw [h0]; exact Ideal.zero_mem _
            · rw [h4]; exact Ideal.mem_span_singleton_self 4
          · rw [Ideal.span_le, Set.singleton_subset_iff]
            obtain ⟨c, hcJ, hc0⟩ := (Submodule.ne_bot_iff _).mp hJ0
            obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp (hJle hcJ)
            rcases hmul_cases r hcJ with h0 | h4
            · exact absurd h0 hc0
            · exact h4 ▸ hcJ
    ext ⟨I₁, h1⟩ ⟨I₂, h2⟩
    rw [SimpleGraph.induce_adj, SimpleGraph.top_adj, annihilatingIdealGraph_adj]
    refine ⟨fun h heq ↦ h.1 (congrArg Subtype.val heq), fun hne ↦ ⟨fun h ↦ hne (Subtype.ext h),
      ?_⟩⟩
    have hmul24 : Ideal.prod (⊥ : Ideal (Polynomial ℤ)) (Ideal.span {(2 : ZMod 8)}) *
        Ideal.prod (⊥ : Ideal (Polynomial ℤ)) (Ideal.span {(4 : ZMod 8)}) = ⊥ := by
      rw [Ideal.ideal_prod_eq (_ * _), Ideal.map_mul, Ideal.map_mul, Ideal.map_fst_prod,
        Ideal.map_fst_prod, Ideal.map_snd_prod, Ideal.map_snd_prod, Ideal.mul_bot,
        Ideal.span_singleton_mul_span_singleton]
      have h8 : (2 : ZMod 8) * 4 = 0 := by decide
      rw [h8, Ideal.span_singleton_zero, Ideal.prod_bot_bot]
    rcases hclass I₁.1 I₁.2.1 h1 with hI1 | hI1 <;>
      rcases hclass I₂.1 I₂.2.1 h2 with hI2 | hI2
    · exact absurd (Subtype.ext (Subtype.ext (hI1.trans hI2.symm))) hne
    · rw [hI1, hI2, hmul24]
    · rw [hI1, hI2, mul_comm, hmul24]
    · exact absurd (Subtype.ext (Subtype.ext (hI1.trans hI2.symm))) hne
  exact ⟨hnr, hnpir, hsq, hcomp⟩

/-- Structural classification of non-reduced rings where the induced subgraph of `𝔸𝔾(R)` on
nonzero nilpotent ideals is complete yet `(Nil(R))^2 ≠ ⊥`: the nilradical is principal `Rx` with
`x ^ 2 ≠ 0`, `x ^ 3 = 0`, and `Ann_R(x ^ 2)` is maximal. -/
theorem nilradical_principal_of_induce_nilpotent_eq_top_of_sq_ne_bot {R : Type*} [CommRing R]
    (hcomp : (annihilatingIdealGraph R).induce
      {I : AnnihilatingIdealVertex R | IsNilpotent I.1} = ⊤)
    (hsq : nilradical R ^ 2 ≠ ⊥) :
    ∃ x : R, nilradical R = Ideal.span {x} ∧ x ^ 2 ≠ 0 ∧ x ^ 3 = 0 ∧
      (Ideal.span {x ^ 2}).annihilator.IsMaximal := by
  have hmul_ne : ∀ I J : Ideal R, I ≠ ⊥ → J ≠ ⊥ → IsNilpotent I → IsNilpotent J →
      I ≠ J → I * J = ⊥ := by
    intro I J hI0 hJ0 hInil hJnil hne
    let Iv : {K : AnnihilatingIdealVertex R | IsNilpotent K.1} :=
      ⟨⟨I, mem_nonzeroAnnihilatingIdeals_of_isNilpotent hI0 hInil⟩, hInil⟩
    let Jv : {K : AnnihilatingIdealVertex R | IsNilpotent K.1} :=
      ⟨⟨J, mem_nonzeroAnnihilatingIdeals_of_isNilpotent hJ0 hJnil⟩, hJnil⟩
    have hne' : Iv ≠ Jv := fun h ↦ hne (congrArg (fun v ↦ v.1.1) h)
    have hadj : ((annihilatingIdealGraph R).induce _).Adj Iv Jv :=
      hcomp ▸ (SimpleGraph.top_adj Iv Jv).mpr hne'
    exact (annihilatingIdealGraph_adj.mp ((SimpleGraph.induce_adj).mp hadj)).2
  have hnil_span : ∀ a : R, IsNilpotent a → IsNilpotent (Ideal.span {a}) := by
    rintro a ⟨n, hn⟩
    exact ⟨n, by rw [Ideal.span_singleton_pow, hn, Ideal.span_singleton_zero, Ideal.zero_eq_bot]⟩
  have hex_sq : ∃ x : R, IsNilpotent x ∧ x ^ 2 ≠ 0 := by
    by_contra! hall
    apply hsq
    rw [sq, eq_bot_iff, Ideal.mul_le]
    intro a ha b hb
    rw [Ideal.mem_bot]
    by_cases ha0 : a = 0
    · simp [ha0]
    · by_cases hb0 : b = 0
      · simp [hb0]
      · by_cases hsp : Ideal.span {a} = Ideal.span {b}
        · obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (hsp ▸ Ideal.mem_span_singleton_self a)
          have hba : a * b = r * b ^ 2 := by rw [hr]; ring
          rw [hba, hall b hb, mul_zero]
        · have hbot := hmul_ne (Ideal.span {a}) (Ideal.span {b}) (by simpa using ha0)
            (by simpa using hb0) (hnil_span a ha) (hnil_span b hb) hsp
          rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_eq_bot] at hbot
          exact hbot
  obtain ⟨x, hxnil, hx2⟩ := hex_sq
  have hxnil' : IsNilpotent x := hxnil
  have hx0 : x ≠ 0 := fun h ↦ hx2 (by simp [h])
  have hx_ne_sq : Ideal.span {x} ≠ Ideal.span {x ^ 2} := by
    intro heq
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (heq ▸ Ideal.mem_span_singleton_self x)
    have hxr : IsNilpotent (x * r) := (nilradical R).mul_mem_right r hxnil'
    have hunit : IsUnit (1 - x * r) := hxr.isUnit_one_sub
    have h0 : (1 - x * r) * x = 0 := by
      calc (1 - x * r) * x = x - x ^ 2 * r := by ring
        _ = 0 := by rw [← hr, sub_self]
    exact hx0 (hunit.mul_right_eq_zero.mp h0)
  have hx3 : x ^ 3 = 0 := by
    have hxsq_nil : IsNilpotent (x ^ 2) := by
      rw [sq]
      exact (nilradical R).mul_mem_right x hxnil'
    have hbot := hmul_ne (Ideal.span {x}) (Ideal.span {x ^ 2}) (by simpa using hx0)
      (by simpa using hx2) (hnil_span x hxnil') (hnil_span (x ^ 2) hxsq_nil)
      hx_ne_sq
    rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_eq_bot] at hbot
    simpa [pow_succ'] using hbot
  have hnil_eq : nilradical R = Ideal.span {x} := by
    apply le_antisymm
    · intro y hy
      by_contra hynot
      have hy0 : y ≠ 0 := fun h ↦ hynot (h ▸ Ideal.zero_mem _)
      have hne_y : Ideal.span {x} ≠ Ideal.span {y} := fun h ↦
        hynot (h ▸ Ideal.mem_span_singleton_self y)
      have hxy : x * y = 0 := by
        have hbot := hmul_ne (Ideal.span {x}) (Ideal.span {y}) (by simpa using hx0)
          (by simpa using hy0) (hnil_span x hxnil') (hnil_span y hy) hne_y
        rwa [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_eq_bot] at hbot
      have hxy0 : x + y ≠ 0 := fun h ↦ hynot (by
        have hyx : y = -x := eq_neg_of_add_eq_zero_right h
        rw [hyx]
        exact (Ideal.span {x}).neg_mem (Ideal.mem_span_singleton_self x))
      have hne_xy : Ideal.span {x} ≠ Ideal.span {x + y} := fun h ↦ hynot (by
        have hmem : x + y ∈ Ideal.span {x} := h ▸ Ideal.mem_span_singleton_self (x + y)
        have := (Ideal.span {x}).sub_mem hmem (Ideal.mem_span_singleton_self x)
        simpa using this)
      have hnil_xy : IsNilpotent (x + y) := (nilradical R).add_mem hxnil' hy
      have hbot := hmul_ne (Ideal.span {x}) (Ideal.span {x + y}) (by simpa using hx0)
        (by simpa using hxy0) (hnil_span x hxnil') (hnil_span (x + y) hnil_xy) hne_xy
      rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_eq_bot] at hbot
      have hx2' : x ^ 2 = 0 := by
        calc x ^ 2 = x * (x + y) - x * y := by ring
          _ = 0 := by rw [hbot, hxy, sub_self]
      exact hx2 hx2'
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact hxnil'
  have hmax : (Ideal.span {x ^ 2}).annihilator.IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨fun h1 ↦ hx2 (by
      rw [Submodule.mem_annihilator_span_singleton, smul_eq_mul, one_mul] at h1
      exact h1), fun J r hle hrnot hrJ ↦ ?_⟩
    have hrx0 : r * x ≠ 0 := fun h ↦ hrnot (by
      rw [Submodule.mem_annihilator_span_singleton, smul_eq_mul]
      calc r * x ^ 2 = (r * x) * x := by ring
        _ = 0 := by rw [h, zero_mul])
    have hrx_eq : Ideal.span {r * x} = Ideal.span {x} := by
      by_contra hne
      have hrx_nil : IsNilpotent (r * x) := (nilradical R).mul_mem_left r hxnil'
      have hbot := hmul_ne (Ideal.span {r * x}) (Ideal.span {x}) (by simpa using hrx0)
        (by simpa using hx0) (hnil_span (r * x) hrx_nil)
        (hnil_span x hxnil') hne
      rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_eq_bot] at hbot
      apply hrnot
      rw [Submodule.mem_annihilator_span_singleton, smul_eq_mul]
      simpa [sq, mul_assoc] using hbot
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp (hrx_eq ▸ Ideal.mem_span_singleton_self x)
    have h1sr : 1 - s * r ∈ (Ideal.span {x ^ 2}).annihilator := by
      rw [Submodule.mem_annihilator_span_singleton, smul_eq_mul]
      calc (1 - s * r) * x ^ 2 = (x - r * x * s) * x := by ring
        _ = 0 := by rw [← hs, sub_self, zero_mul]
    have h1mem : (1 : R) = (1 - s * r) + s * r := by ring
    rw [h1mem]
    exact J.add_mem (hle h1sr) (J.mul_mem_left s hrJ)
  exact ⟨x, hnil_eq, hx2, hx3, hmax⟩

/-- If `R` is a non-reduced ring that is not a principal ideal ring and `(Nil(R))^2 ≠ ⊥`, then
`A_I(R) ≠ 𝔸𝔾(R)` and `gr(A_I(R)) = 3`. -/
theorem annihilatorIdealGraph_ne_and_egirth_eq_three_of_not_isPIR {R : Type u} [CommRing R]
    (hnr : ¬ IsReduced R) (hnpir : ¬ IsPrincipalIdealRing R) (hsq : nilradical R ^ 2 ≠ ⊥) :
    annihilatorIdealGraph R ≠ annihilatingIdealGraph R ∧
      (annihilatorIdealGraph R).egirth = 3 := by
  have hne : annihilatorIdealGraph R ≠ annihilatingIdealGraph R := by
    intro heq
    have hZ : IsZeroDivisorIdeal R := by
      by_contra hnz
      exact annihilatorIdealGraph_ne_of_not_isZeroDivisorIdeal hnr hnz heq
    obtain ⟨Z, hZset⟩ := hZ
    have hcomp : (annihilatingIdealGraph R).induce
        {I : AnnihilatingIdealVertex R | IsNilpotent I.1} = ⊤ := by
      rw [← heq]
      exact annihilatorIdealGraph_induce_nilpotent_eq_top R
    obtain ⟨x, hnil_eq, hx2, hx3, hmax⟩ :=
      nilradical_principal_of_induce_nilpotent_eq_top_of_sq_ne_bot hcomp hsq
    let m : Ideal R := (Ideal.span {x ^ 2}).annihilator
    have hx0 : x ≠ 0 := fun h ↦ hx2 (by simp [h])
    have hm_le_Z : m ≤ Z := by
      intro r hr
      change r ∈ (Z : Set R)
      rw [hZset]
      refine ⟨x ^ 2, hx2, ?_⟩
      rw [Submodule.mem_annihilator_span_singleton, smul_eq_mul] at hr
      exact hr
    have hZ_ne_top : Z ≠ ⊤ := fun htop ↦ by
      have h1Z : (1 : R) ∈ zeroDivisors R := hZset ▸ (htop ▸ Submodule.mem_top)
      obtain ⟨s, hs0, h1s⟩ := h1Z
      exact hs0 (by simpa using h1s)
    have hZm : m = Z := hmax.eq_of_le hZ_ne_top hm_le_Z
    have hxm : x ∈ m := by
      rw [Submodule.mem_annihilator_span_singleton, smul_eq_mul]
      simpa [pow_succ'] using hx3
    have hxm_eq : Ideal.span {x} = m := by
      by_contra hne_xm
      have hIv : Ideal.span {x} ∈ nonzeroAnnihilatingIdeals R :=
        mem_nonzeroAnnihilatingIdeals_of_isNilpotent (by simpa using hx0)
          ⟨3, by rw [Ideal.span_singleton_pow, hx3, Ideal.span_singleton_zero, Ideal.zero_eq_bot]⟩
      have hm0 : m ≠ ⊥ := fun h ↦ hx0 (Ideal.mem_bot.mp (h ▸ hxm))
      have hmann : m.annihilator ≠ ⊥ := by
        rw [Submodule.ne_bot_iff]
        refine ⟨x ^ 2, ?_, hx2⟩
        rw [Submodule.mem_annihilator]
        intro r hr
        rw [Submodule.mem_annihilator_span_singleton, smul_eq_mul] at hr
        rw [smul_eq_mul, mul_comm]
        exact hr
      let Iv : AnnihilatingIdealVertex R := ⟨Ideal.span {x}, hIv⟩
      let Mv : AnnihilatingIdealVertex R := ⟨m, hm0, hmann⟩
      have hne_v : Iv ≠ Mv := fun h ↦ hne_xm (congrArg Subtype.val h)
      have hmul_ne : Iv.1 * Mv.1 ≠ ⊥ := fun hbot ↦ hx2 (Ideal.mem_bot.mp (hbot ▸ (by
        rw [sq]
        exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self x) hxm)))
      have hx_in : x ∈ (Iv.1 * Mv.1).annihilator := by
        rw [Submodule.mem_annihilator]
        intro z hz
        rw [smul_eq_mul, ← Ideal.mem_bot]
        have hle : Iv.1 * Mv.1 ≤ Ideal.span {x} * m := le_rfl
        have hmem : z ∈ Ideal.span {x} * m := hle hz
        have hmul0 : Ideal.span {x} * (Ideal.span {x} * m) = ⊥ := by
          rw [← mul_assoc, Ideal.span_singleton_mul_span_singleton, ← sq,
            mul_comm, ideal_mul_eq_bot_iff_le_ann]
        exact hmul0 ▸ Ideal.mul_mem_mul (Ideal.mem_span_singleton_self x) hmem
      have hx_notI : x ∉ Iv.1.annihilator := fun h ↦ hx2 (by
        rw [Submodule.mem_annihilator_span_singleton, smul_eq_mul, ← sq] at h
        exact h)
      have hx_notM : x ∉ Mv.1.annihilator := fun h ↦ hx2 (by
        rw [Submodule.mem_annihilator] at h
        have := h x hxm
        rwa [smul_eq_mul, ← sq] at this)
      have hadj : (annihilatorIdealGraph R).Adj Iv Mv := by
        rw [annihilatorIdealGraph_adj]
        refine ⟨hne_v, fun hset ↦ ?_⟩
        have hmem : x ∈ (Iv.1.annihilator : Set R) ∪ (Mv.1.annihilator : Set R) := hset ▸ hx_in
        exact hmem.elim hx_notI hx_notM
      rw [heq, annihilatingIdealGraph_adj] at hadj
      exact hmul_ne hadj.2
    have hunit_of_notMem : ∀ r : R, r ∉ m → IsUnit r := by
      intro r hrnot
      have h1mem : (1 : R) ∈ m ⊔ Ideal.span {r} :=
        (Ideal.isMaximal_iff.mp hmax).2 (m ⊔ Ideal.span {r}) r le_sup_left hrnot
          (Submodule.mem_sup_right (Ideal.mem_span_singleton_self r))
      rw [Submodule.mem_sup] at h1mem
      obtain ⟨a, ha, b, hb, hab⟩ := h1mem
      obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp hb
      have hanil : IsNilpotent a := by
        rw [← hxm_eq, ← hnil_eq] at ha
        exact ha
      have hu : IsUnit (r * s) := by
        have hrs : r * s = 1 - a := by rw [← hab]; ring
        rw [hrs]
        exact hanil.isUnit_one_sub
      exact isUnit_of_mul_isUnit_left hu
    apply hnpir
    refine ⟨fun K ↦ ?_⟩
    by_cases hKtop : K = ⊤
    · exact ⟨1, by rw [hKtop]; exact Ideal.span_singleton_one.symm⟩
    · have hKm : K ≤ m := by
        intro y hy
        by_contra hynot
        exact hKtop (Ideal.eq_top_of_isUnit_mem K hy (hunit_of_notMem y hynot))
      by_cases hK0 : K = ⊥
      · exact ⟨0, by rw [hK0]; exact Ideal.span_singleton_zero.symm⟩
      · by_cases hK2 : K ≤ Ideal.span {x ^ 2}
        · refine ⟨x ^ 2, le_antisymm hK2 ?_⟩
          obtain ⟨y, hyK, hy0⟩ := (Submodule.ne_bot_iff _).mp hK0
          obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp (hK2 hyK)
          have hu_notm : u ∉ m := fun hum ↦ hy0 (by
            rw [Submodule.mem_annihilator_span_singleton, smul_eq_mul] at hum
            rw [hu, mul_comm, hum])
          have hux : x ^ 2 ∈ K := by
            obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp (hunit_of_notMem u hu_notm)
            have : x ^ 2 = v * y := by
              calc x ^ 2 = (u * v) * x ^ 2 := by rw [hv, one_mul]
                _ = v * (x ^ 2 * u) := by ring
                _ = v * y := by rw [← hu]
            rw [this]
            exact K.mul_mem_left v hyK
          exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hux)
        · refine ⟨x, le_antisymm (hKm.trans (le_of_eq hxm_eq.symm)) ?_⟩
          obtain ⟨y, hyK, hy2⟩ := IsConcreteLE.not_le_iff_exists.mp hK2
          obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp (hxm_eq.symm ▸ hKm hyK)
          have hu_notm : u ∉ m := fun hum ↦ hy2 (by
            obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp (hxm_eq.symm ▸ hum)
            rw [Ideal.mem_span_singleton]
            exact ⟨t, by rw [hu, ht]; ring⟩)
          have hxK : x ∈ K := by
            obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp (hunit_of_notMem u hu_notm)
            have : x = v * y := by
              calc x = (u * v) * x := by rw [hv, one_mul]
                _ = v * (x * u) := by ring
                _ = v * y := by rw [← hu]
            rw [this]
            exact K.mul_mem_left v hyK
          exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxK)
  refine ⟨hne, ?_⟩
  rcases annihilatorIdealGraph_egirth_eq_three_or_four hne with h3 | h4
  · exact h3
  · exfalso
    obtain ⟨F, S, _, _, hF, hS, ⟨e⟩⟩ :=
      (annihilatorIdealGraph_egirth_eq_four_iff_exists_ringEquiv_prod hne).mp h4
    obtain ⟨I, ⟨hI0, hItop, hII, _⟩, _⟩ := hasUniqueNonzeroProperIdeal_sq_eq_bot hS
    obtain ⟨I', ⟨hI'0, hI'top⟩, huniqS⟩ := hS
    have hIeq : I = I' := huniqS I ⟨hI0, hItop⟩
    have hnil_le : nilradical (F × S) ≤ Ideal.prod ⊥ I := by
      rintro ⟨a, b⟩ ⟨n, hn⟩
      rw [Ideal.mem_prod, Ideal.mem_bot]
      have ha : a = 0 := by
        have han : a ^ n = 0 := congrArg Prod.fst (Ideal.mem_bot.mp hn)
        have hdomF : IsDomain F := hF.isDomain
        exact IsReduced.eq_zero a ⟨n, han⟩
      refine ⟨ha, ?_⟩
      by_cases hb0 : b = 0
      · exact hb0 ▸ I.zero_mem
      · have hbn : b ^ n = 0 := congrArg Prod.snd (Ideal.mem_bot.mp hn)
        have hsp_top : Ideal.span {b} ≠ ⊤ := fun htop ↦ by
          have hu : IsUnit b := Ideal.span_singleton_eq_top.mp htop
          have hntS : Nontrivial S :=
            hasUniqueNonzeroProperIdeal_nontrivial ⟨I', ⟨hI'0, hI'top⟩, huniqS⟩
          exact (hu.pow n).ne_zero hbn
        have hsp_eq : Ideal.span {b} = I :=
          (huniqS (Ideal.span {b}) ⟨by simpa using hb0, hsp_top⟩).trans hIeq.symm
        exact hsp_eq ▸ Ideal.mem_span_singleton_self b
    have hfs_sq : nilradical (F × S) ^ 2 = ⊥ := by
      rw [eq_bot_iff, sq]
      calc nilradical (F × S) * nilradical (F × S) ≤ Ideal.prod ⊥ I * Ideal.prod ⊥ I :=
            Ideal.mul_mono hnil_le hnil_le
        _ = Ideal.prod (⊥ * ⊥) (I * I) := by
            rw [Ideal.ideal_prod_eq (_ * _), Ideal.map_mul, Ideal.map_mul, Ideal.map_fst_prod,
              Ideal.map_snd_prod]
        _ = ⊥ := by rw [Ideal.mul_bot, hII, Ideal.prod_bot_bot]
    apply hsq
    rw [eq_bot_iff, sq, Ideal.mul_le]
    intro a ha b hb
    rw [Ideal.mem_bot]
    have hea : e a ∈ nilradical (F × S) := by
      obtain ⟨n, hn⟩ := ha
      exact ⟨n, Ideal.mem_bot.mpr (by rw [← map_pow, Ideal.mem_bot.mp hn, map_zero])⟩
    have heb : e b ∈ nilradical (F × S) := by
      obtain ⟨n, hn⟩ := hb
      exact ⟨n, Ideal.mem_bot.mpr (by rw [← map_pow, Ideal.mem_bot.mp hn, map_zero])⟩
    have heab : e (a * b) = 0 := by
      rw [map_mul, ← Ideal.mem_bot, ← hfs_sq, sq]
      exact Ideal.mul_mem_mul hea heb
    exact e.injective (heab.trans (map_zero e).symm)

/-- For a non-reduced ring `R` that is not a principal ideal ring with `A_I(R) = 𝔸𝔾(R)`,
`(Nil(R))^2 = ⊥` holds iff the induced subgraph of `𝔸𝔾(R)` on nonzero nilpotent ideals is
complete. -/
theorem nilradical_sq_eq_bot_iff_induce_nilpotent_eq_top_of_eq {R : Type u} [CommRing R]
    (hnr : ¬ IsReduced R) (hnpir : ¬ IsPrincipalIdealRing R)
    (heq : annihilatorIdealGraph R = annihilatingIdealGraph R) :
    nilradical R ^ 2 = ⊥ ↔
      (annihilatingIdealGraph R).induce {I : AnnihilatingIdealVertex R | IsNilpotent I.1} = ⊤ :=
  ⟨annihilatingIdealGraph_induce_nilpotent_eq_top_of_nilradical_sq_eq_bot, fun _ ↦ by
    by_contra hsq
    exact (annihilatorIdealGraph_ne_and_egirth_eq_three_of_not_isPIR hnr hnpir hsq).1 heq⟩

/-- In every non-reduced commutative principal ideal ring `R`, `(Nil(R))^n = ⊥` holds for a minimal
exponent `n ≥ 2`. -/
theorem exists_nilradical_pow_eq_bot_of_isPrincipalIdealRing {R : Type*} [CommRing R]
    [IsPrincipalIdealRing R] (hnr : ¬ IsReduced R) :
    ∃ n : ℕ, 2 ≤ n ∧ nilradical R ^ n = ⊥ ∧ ∀ k : ℕ, k < n → nilradical R ^ k ≠ ⊥ := by
  have _ : Nontrivial R := nontrivial_of_not_isReduced hnr
  obtain ⟨z, hz⟩ := (IsPrincipalIdealRing.principal (nilradical R)).principal
  have hz_mem : z ∈ nilradical R := hz ▸ Ideal.mem_span_singleton_self z
  obtain ⟨m, hm⟩ := hz_mem
  have hex : ∃ n : ℕ, nilradical R ^ n = ⊥ := by
    refine ⟨max m 1, ?_⟩
    rw [hz, Ideal.span_singleton_pow]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_max_left m 1)
    rw [hd, pow_add, Ideal.mem_bot.mp hm, zero_mul, Ideal.span_singleton_zero]
  classical
  let n := Nat.find hex
  have hn : nilradical R ^ n = ⊥ := Nat.find_spec hex
  have hmin : ∀ k : ℕ, k < n → nilradical R ^ k ≠ ⊥ := fun k hk ↦ Nat.find_min hex hk
  have hn2 : 2 ≤ n := by
    by_contra hlt
    interval_cases n
    · rw [pow_zero, Ideal.one_eq_top] at hn
      exact top_ne_bot hn
    · rw [pow_one] at hn
      obtain ⟨x, hx0, hx2⟩ := exists_ne_zero_sq_eq_zero_of_not_isReduced hnr
      exact hx0 (Ideal.mem_bot.mp (hn ▸ ⟨2, Ideal.mem_bot.mpr hx2⟩))
  exact ⟨n, hn2, hn, hmin⟩

/-- In a local non-reduced principal ideal ring `R` with `(Nil(R))^n = ⊥`, every nonzero nilpotent
ideal equals `(Nil(R))^k` for some `1 ≤ k < n`. -/
theorem nilpotent_ideal_eq_nilradical_pow_of_isLocalRing_of_isPIR {R : Type*} [CommRing R]
    [IsLocalRing R] [IsPrincipalIdealRing R] (hnr : ¬ IsReduced R) {n : ℕ}
    (hn : nilradical R ^ n = ⊥) {I : Ideal R} (hI0 : I ≠ ⊥) (hInil : IsNilpotent I) :
    ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ I = nilradical R ^ k := by
  let m : Ideal R := IsLocalRing.maximalIdeal R
  have hm_ne_top : m ≠ ⊤ := (IsLocalRing.maximalIdeal.isMaximal R).ne_top
  have hiInf : ⨅ i : ℕ, m ^ i = ⊥ := Ideal.iInf_pow_eq_bot_of_isLocalRing m hm_ne_top
  obtain ⟨π, hπ⟩ := (IsPrincipalIdealRing.principal m).principal
  have hπ' : m = Ideal.span {π} := hπ
  have hpow_eq : ∀ {K : Ideal R}, K ≠ ⊥ → K ≠ ⊤ → ∃ k : ℕ, 1 ≤ k ∧ K = m ^ k := by
    intro K hK0 hKtop
    have hKm : K ≤ m := IsLocalRing.le_maximalIdeal hKtop
    have hex : ∃ t : ℕ, ¬ K ≤ m ^ t := by
      by_contra! hall
      exact hK0 (le_bot_iff.mp (hiInf ▸ le_iInf hall))
    classical
    let t := Nat.find hex
    have ht : ¬ K ≤ m ^ t := Nat.find_spec hex
    have ht2 : 2 ≤ t := by
      by_contra hlt
      interval_cases t
      · exact ht (by rw [pow_zero, Ideal.one_eq_top]; exact le_top)
      · exact ht (by rwa [pow_one])
    let k := t - 1
    have hk1 : 1 ≤ k := by omega
    have hk_le : K ≤ m ^ k := by
      by_contra hnot
      exact Nat.find_min hex (by omega) hnot
    have hk_not : ¬ K ≤ m ^ (k + 1) := by rwa [Nat.sub_add_cancel (by omega)]
    obtain ⟨x, hxK, hxnot⟩ := IsConcreteLE.not_le_iff_exists.mp hk_not
    have hmk : m ^ k = Ideal.span {π ^ k} := by rw [hπ', Ideal.span_singleton_pow]
    have hmk1 : m ^ (k + 1) = Ideal.span {π ^ (k + 1)} := by rw [hπ', Ideal.span_singleton_pow]
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp (hmk ▸ hk_le hxK)
    have hu_notm : u ∉ m := fun hum ↦ hxnot (by
      obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp (hπ' ▸ hum)
      rw [hmk1, Ideal.mem_span_singleton]
      exact ⟨v, by rw [hu, hv]; ring⟩)
    obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.mp (IsLocalRing.notMem_maximalIdeal.mp hu_notm)
    have hπk : π ^ k ∈ K := by
      have heq : π ^ k = x * w := by
        calc π ^ k = π ^ k * (u * w) := by rw [hw, mul_one]
          _ = x * w := by rw [hu]; ring
      exact heq ▸ K.mul_mem_right w hxK
    exact ⟨k, hk1, le_antisymm hk_le (hmk ▸ Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hπk))⟩
  have hnil0 : nilradical R ≠ ⊥ := fun h0 ↦ by
    obtain ⟨x, hx0, hx2⟩ := exists_ne_zero_sq_eq_zero_of_not_isReduced hnr
    exact hx0 (Ideal.mem_bot.mp (h0 ▸ ⟨2, Ideal.mem_bot.mpr hx2⟩))
  have hnil_top : nilradical R ≠ ⊤ := (Ideal.ne_top_iff_one _).mpr fun ⟨r, hr⟩ ↦ by
    have h10 := Ideal.mem_bot.mp hr
    simp at h10
  obtain ⟨k₀, _, hnil_mk⟩ := hpow_eq hnil0 hnil_top
  have hπ_nil : π ∈ nilradical R := by
    have hmem : π ^ k₀ ∈ nilradical R := by
      rw [hnil_mk, hπ', Ideal.span_singleton_pow]
      exact Ideal.mem_span_singleton_self (π ^ k₀)
    obtain ⟨r, hr⟩ := hmem
    exact ⟨k₀ * r, Ideal.mem_bot.mpr (by rw [pow_mul]; exact Ideal.mem_bot.mp hr)⟩
  have hnil_eq_m : nilradical R = m :=
    le_antisymm (IsLocalRing.le_maximalIdeal hnil_top)
      (hπ' ▸ Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hπ_nil))
  have hItop : I ≠ ⊤ := fun htop ↦ by
    obtain ⟨s, hs⟩ := hInil
    rw [Ideal.zero_eq_bot, htop, Ideal.top_pow] at hs
    exact top_ne_bot hs
  obtain ⟨k, hk1, hIk⟩ := hpow_eq hI0 hItop
  rw [← hnil_eq_m] at hIk
  have hkn : k < n := by
    by_contra! hle
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    apply hI0
    rw [hIk, pow_add, hn, Ideal.bot_mul]
  exact ⟨k, hk1, hkn, hIk⟩

/-- In a local non-reduced principal ideal ring `R` with `(Nil(R))^3 = ⊥` (minimal exponent `n = 2`
or `n = 3`), the induced subgraph of `𝔸𝔾(R)` on nonzero nilpotent ideals is complete. -/
theorem annihilatingIdealGraph_induce_nilpotent_eq_top_of_isLocalRing_of_isPIR {R : Type*}
    [CommRing R] [IsLocalRing R] [IsPrincipalIdealRing R] (hnr : ¬ IsReduced R)
    (hcube : nilradical R ^ 3 = ⊥) :
    (annihilatingIdealGraph R).induce {I : AnnihilatingIdealVertex R | IsNilpotent I.1} = ⊤ := by
  ext ⟨I, hInil⟩ ⟨J, hJnil⟩
  rw [SimpleGraph.induce_adj, SimpleGraph.top_adj, annihilatingIdealGraph_adj]
  refine ⟨fun h heq ↦ h.1 (congrArg Subtype.val heq), fun hne ↦ ⟨fun h ↦ hne (Subtype.ext h), ?_⟩⟩
  obtain ⟨i, hi1, hi3, hIi⟩ :=
    nilpotent_ideal_eq_nilradical_pow_of_isLocalRing_of_isPIR hnr hcube I.2.1 hInil
  obtain ⟨j, hj1, hj3, hJj⟩ :=
    nilpotent_ideal_eq_nilradical_pow_of_isLocalRing_of_isPIR hnr hcube J.2.1 hJnil
  have hij_ne : i ≠ j := fun heq ↦ hne (Subtype.ext (Subtype.ext (by rw [hIi, hJj, heq])))
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (by omega : 3 ≤ i + j)
  rw [hIi, hJj, ← pow_add, hd, pow_add, hcube, Ideal.bot_mul]

/-- Counterexample on the decomposable principal ideal ring `R = ℤ/8ℤ × ℤ/8ℤ` (`n = 3`):
`(Nil(R))^2 ≠ ⊥` and `(Nil(R))^3 = ⊥`, yet `I = (2) × ⊥` is a nonzero nilpotent ideal not equal to
`Nil(R)` or `Nil(R)^2`, and the induced subgraph of `𝔸𝔾(R)` on nonzero nilpotent ideals is not
complete. -/
theorem pir_remark_decomposable_counterexample :
    ¬ IsReduced (ZMod 8 × ZMod 8) ∧
      IsPrincipalIdealRing (ZMod 8 × ZMod 8) ∧
      nilradical (ZMod 8 × ZMod 8) ^ 2 ≠ ⊥ ∧
      nilradical (ZMod 8 × ZMod 8) ^ 3 = ⊥ ∧
      (∃ I : Ideal (ZMod 8 × ZMod 8), I ≠ ⊥ ∧ IsNilpotent I ∧
        ∀ k : ℕ, 1 ≤ k → k < 3 → I ≠ nilradical (ZMod 8 × ZMod 8) ^ k) ∧
      (annihilatingIdealGraph (ZMod 8 × ZMod 8)).induce
        {I : AnnihilatingIdealVertex (ZMod 8 × ZMod 8) | IsNilpotent I.1} ≠ ⊤ := by
  let R := ZMod 8 × ZMod 8
  have hnr : ¬ IsReduced R := fun hred ↦
    (by decide : (2 : ZMod 8) ≠ 0)
      (congrArg Prod.fst (IsReduced.eq_zero ((2 : ZMod 8), (0 : ZMod 8))
        ⟨3, Prod.ext (by decide) (by decide)⟩))
  have hpir8 : IsPrincipalIdealRing (ZMod 8) := ⟨fun I ↦ by
    let f : ℤ →+* ZMod 8 := Int.castRingHom (ZMod 8)
    have hmap : (I.comap f).map f = I :=
      Ideal.map_comap_of_surjective f (ZMod.ringHom_surjective f) I
    let g : ℤ := Submodule.IsPrincipal.generator (I.comap f)
    refine ⟨⟨f g, ?_⟩⟩
    change I = Ideal.span {f g}
    rw [← hmap, (Submodule.IsPrincipal.span_singleton_generator (I.comap f)).symm, Ideal.map_span,
      Set.image_singleton]⟩
  have hpir : IsPrincipalIdealRing R := isPrincipalIdealRing_prod_iff.mpr ⟨hpir8, hpir8⟩
  have h20_nil : ((2 : ZMod 8), (0 : ZMod 8)) ∈ nilradical R :=
    ⟨3, Ideal.mem_bot.mpr (Prod.ext (by decide) (by decide))⟩
  have h02_nil : ((0 : ZMod 8), (2 : ZMod 8)) ∈ nilradical R :=
    ⟨3, Ideal.mem_bot.mpr (Prod.ext (by decide) (by decide))⟩
  have hsq_ne : nilradical R ^ 2 ≠ ⊥ := fun hbot ↦ by
    have hm : ((4 : ZMod 8), (0 : ZMod 8)) ∈ nilradical R ^ 2 := by
      have heq : ((4 : ZMod 8), (0 : ZMod 8)) = ((2 : ZMod 8), (0 : ZMod 8)) ^ 2 :=
        Prod.ext (by decide) (by decide)
      exact heq ▸ Ideal.pow_mem_pow h20_nil 2
    exact (by decide : (4 : ZMod 8) ≠ 0) (congrArg Prod.fst (Ideal.mem_bot.mp (hbot ▸ hm)))
  have h2div : ∀ c : ZMod 8, ∀ m : ℕ, c ^ m = 0 → ∃ u : ZMod 8, (2 : ZMod 8) * u = c := by
    intro c m hcm
    have hnunit : ¬ IsUnit c := fun hu ↦ by
      have _ : Nontrivial (ZMod 8) := ⟨⟨0, 1, by decide⟩⟩
      exact (hu.pow m).ne_zero hcm
    fin_cases c
    · exact ⟨0, rfl⟩
    · exact absurd isUnit_one hnunit
    · exact ⟨1, rfl⟩
    · exact absurd (isUnit_iff_exists_inv.mpr ⟨3, by decide⟩) hnunit
    · exact ⟨2, rfl⟩
    · exact absurd (isUnit_iff_exists_inv.mpr ⟨5, by decide⟩) hnunit
    · exact ⟨3, rfl⟩
    · exact absurd (isUnit_iff_exists_inv.mpr ⟨7, by decide⟩) hnunit
  have hnil_le : nilradical R ≤ Ideal.span {((2 : ZMod 8), (2 : ZMod 8))} := by
    rintro ⟨a, b⟩ ⟨m, hm⟩
    obtain ⟨u, rfl⟩ := h2div a m (congrArg Prod.fst (Ideal.mem_bot.mp hm))
    obtain ⟨v, rfl⟩ := h2div b m (congrArg Prod.snd (Ideal.mem_bot.mp hm))
    exact Ideal.mem_span_singleton.mpr ⟨(u, v), rfl⟩
  have hcube_bot : nilradical R ^ 3 = ⊥ := by
    rw [eq_bot_iff]
    have hp : nilradical R ^ 3 ≤ Ideal.span {((2 : ZMod 8), (2 : ZMod 8))} ^ 3 := by
      have h3 : ∀ K : Ideal R, K ^ 3 = (K * K) * K := fun K ↦ by ring
      rw [h3, h3]
      exact Ideal.mul_mono (Ideal.mul_mono hnil_le hnil_le) hnil_le
    refine hp.trans ?_
    rw [Ideal.span_singleton_pow]
    have h0 : (((2 : ZMod 8), (2 : ZMod 8)) ^ 3 : R) = 0 := Prod.ext (by decide) (by decide)
    rw [h0, Ideal.span_singleton_zero]
  let I₀ : Ideal R := Ideal.span {((2 : ZMod 8), (0 : ZMod 8))}
  have hI0_ne : I₀ ≠ ⊥ := fun h ↦ by
    have hm : ((2 : ZMod 8), (0 : ZMod 8)) ∈ (⊥ : Ideal R) := by
      rw [← h]
      exact Ideal.mem_span_singleton_self ((2 : ZMod 8), (0 : ZMod 8))
    exact (by decide : (2 : ZMod 8) ≠ 0) (congrArg Prod.fst (Ideal.mem_bot.mp hm))
  have hI0_nil : IsNilpotent I₀ := ⟨3, by
    rw [Ideal.zero_eq_bot, Ideal.span_singleton_pow]
    have h0 : (((2 : ZMod 8), (0 : ZMod 8)) ^ 3 : R) = 0 := Prod.ext (by decide) (by decide)
    rw [h0, Ideal.span_singleton_zero]⟩
  have hI0_snd0 : ∀ z ∈ I₀, z.2 = 0 := fun z hz ↦ by
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hz
    exact zero_mul r.2
  have hI0_not_pow : ∀ k : ℕ, 1 ≤ k → k < 3 → I₀ ≠ nilradical R ^ k := by
    intro k hk1 hk3 heq
    interval_cases k
    · rw [pow_one] at heq
      exact (by decide : (2 : ZMod 8) ≠ 0) (hI0_snd0 _ (heq ▸ h02_nil))
    · have hm4 : ((0 : ZMod 8), (4 : ZMod 8)) ∈ nilradical R ^ 2 := by
        have h4 : ((0 : ZMod 8), (4 : ZMod 8)) = ((0 : ZMod 8), (2 : ZMod 8)) ^ 2 :=
          Prod.ext (by decide) (by decide)
        exact h4 ▸ Ideal.pow_mem_pow h02_nil 2
      exact (by decide : (4 : ZMod 8) ≠ 0) (hI0_snd0 _ (heq ▸ hm4))
  let J₀ : Ideal R := Ideal.span {((2 : ZMod 8), (4 : ZMod 8))}
  have hJ0_ne : J₀ ≠ ⊥ := fun h ↦ by
    have hm : ((2 : ZMod 8), (4 : ZMod 8)) ∈ (⊥ : Ideal R) := by
      rw [← h]
      exact Ideal.mem_span_singleton_self ((2 : ZMod 8), (4 : ZMod 8))
    exact (by decide : (2 : ZMod 8) ≠ 0) (congrArg Prod.fst (Ideal.mem_bot.mp hm))
  have hJ0_nil : IsNilpotent J₀ := ⟨3, by
    rw [Ideal.zero_eq_bot, Ideal.span_singleton_pow]
    have h0 : (((2 : ZMod 8), (4 : ZMod 8)) ^ 3 : R) = 0 := Prod.ext (by decide) (by decide)
    rw [h0, Ideal.span_singleton_zero]⟩
  have hnot_top :
      (annihilatingIdealGraph R).induce {I : AnnihilatingIdealVertex R | IsNilpotent I.1} ≠ ⊤ := by
    intro htop
    let u : {I : AnnihilatingIdealVertex R | IsNilpotent I.1} :=
      ⟨⟨I₀, mem_nonzeroAnnihilatingIdeals_of_isNilpotent hI0_ne hI0_nil⟩, hI0_nil⟩
    let v : {I : AnnihilatingIdealVertex R | IsNilpotent I.1} :=
      ⟨⟨J₀, mem_nonzeroAnnihilatingIdeals_of_isNilpotent hJ0_ne hJ0_nil⟩, hJ0_nil⟩
    have huv : u ≠ v := fun h ↦ by
      have heq : I₀ = J₀ := congrArg (fun w ↦ w.1.1) h
      have hm24 : ((2 : ZMod 8), (4 : ZMod 8)) ∈ I₀ := by
        rw [heq]
        exact Ideal.mem_span_singleton_self ((2 : ZMod 8), (4 : ZMod 8))
      exact (by decide : (4 : ZMod 8) ≠ 0) (hI0_snd0 _ hm24)
    have hadj : ((annihilatingIdealGraph R).induce _).Adj u v :=
      htop ▸ (SimpleGraph.top_adj u v).mpr huv
    have hmul0 : I₀ * J₀ = ⊥ :=
      (annihilatingIdealGraph_adj.mp (SimpleGraph.induce_adj.mp hadj)).2
    have hm40 : ((4 : ZMod 8), (0 : ZMod 8)) ∈ I₀ * J₀ := by
      have heq : ((4 : ZMod 8), (0 : ZMod 8)) =
          ((2 : ZMod 8), (0 : ZMod 8)) * ((2 : ZMod 8), (4 : ZMod 8)) :=
        Prod.ext (by decide) (by decide)
      rw [heq]
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (Ideal.mem_span_singleton_self _)
    exact (by decide : (4 : ZMod 8) ≠ 0) (congrArg Prod.fst (Ideal.mem_bot.mp (hmul0 ▸ hm40)))
  exact ⟨hnr, hpir, hsq_ne, hcube_bot, ⟨I₀, hI0_ne, hI0_nil, hI0_not_pow⟩, hnot_top⟩

end NilpotentClique

section MinimalIdealsAndStarCenter

/-- Every minimal ideal of a commutative ring that is not an integral domain belongs to `𝔸(R)*`. -/
theorem isAtom_mem_nonzeroAnnihilatingIdeals {R : Type*} [CommRing R] [Nontrivial R]
    (hnd : ¬ IsDomain R) {I : Ideal R} (hI : IsAtom I) :
    I ∈ nonzeroAnnihilatingIdeals R := by
  refine ⟨hI.1, ?_⟩
  by_cases hII : I * I = ⊥
  · intro hann
    apply hI.1
    exact eq_bot_iff.mpr (hann ▸ (ideal_mul_eq_bot_iff_le_ann I I).mp hII)
  · have hIIeq : I * I = I := (hI.le_iff_eq hII).mp Ideal.mul_le_left
    obtain ⟨a, haI, ha0⟩ := (Submodule.ne_bot_iff _).mp hI.1
    have hspa : Ideal.span {a} = I :=
      (hI.le_iff_eq (by simpa using ha0)).mp (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr haI))
    have ha2 : a ∈ Ideal.span {a * a} := by
      rw [← Ideal.span_singleton_mul_span_singleton, hspa, hIIeq, ← hspa]
      exact Ideal.mem_span_singleton_self a
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp ha2
    let e : R := r * a
    have he2 : e * e = e := by
      calc (r * a) * (r * a) = r * (a * a * r) := by ring
        _ = r * a := by rw [← hr]
    have hspe : Ideal.span {e} = I := by
      rw [← hspa]
      exact le_antisymm
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_span_singleton.mpr
          ⟨r, mul_comm r a⟩)))
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_span_singleton.mpr
          ⟨a, by calc a = a * a * r := hr
            _ = (r * a) * a := by ring⟩)))
    have h1e0 : 1 - e ≠ 0 := by
      intro h0
      have he1 : e = 1 := (sub_eq_zero.mp h0).symm
      have hItop : I = ⊤ := by rw [← hspe, he1, Ideal.span_singleton_one]
      have hfield : IsField R := isField_of_no_nonzero_proper_ideals fun K ↦ by
        rcases hI.le_iff.mp (hItop.symm ▸ le_top : K ≤ I) with hbot | heqI
        · exact Or.inl hbot
        · exact Or.inr (heqI.trans hItop)
      exact hnd hfield.isDomain
    rw [Submodule.ne_bot_iff]
    refine ⟨1 - e, ?_, h1e0⟩
    rw [← hspe, Submodule.mem_annihilator_span_singleton, smul_eq_mul, sub_mul, one_mul, he2,
      sub_self]

/-- If `I` is a minimal ideal of `R`, then its neighborhood in `𝔸𝔾(R)` equals its neighborhood in
`A_I(R)`. -/
theorem neighborSet_annihilatingIdealGraph_eq_of_isAtom {R : Type*} [CommRing R]
    {I : AnnihilatingIdealVertex R} (hI : IsAtom I.1) :
    (annihilatingIdealGraph R).neighborSet I = (annihilatorIdealGraph R).neighborSet I := by
  ext J
  simp only [SimpleGraph.mem_neighborSet]
  refine ⟨annihilatorIdealGraph_adj_of_annihilatingIdealGraph_adj, fun hadj ↦ ?_⟩
  rw [annihilatingIdealGraph_adj]
  refine ⟨hadj.ne, ?_⟩
  rcases hI.le_iff.mp (inf_le_left : I.1 ⊓ J.1 ≤ I.1) with hbot | heq
  · exact eq_bot_iff.mpr (Ideal.mul_le_inf.trans (le_of_eq hbot))
  · by_contra hmul
    have hIJ : I.1 * J.1 = I.1 := (hI.le_iff_eq hmul).mp Ideal.mul_le_left
    have hnadj : ¬ (annihilatorIdealGraph R).Adj I J :=
      (not_annihilatorIdealGraph_adj_iff hadj.ne).mpr (Or.inl (by rw [hIJ]))
    exact hnadj hadj

/-- If `Z(R)` is an ideal of `R` and `P` is a minimal ideal of `R`, then `A * P = ⊥` for every
`A ∈ 𝔸(R)*`. -/
theorem mul_eq_bot_of_isZeroDivisorIdeal_of_isAtom {R : Type*} [CommRing R]
    (hZ : IsZeroDivisorIdeal R) {P : Ideal R} (hP : IsAtom P)
    {A : Ideal R} (hA : A ∈ nonzeroAnnihilatingIdeals R) : A * P = ⊥ := by
  obtain ⟨Z, hZset⟩ := hZ
  by_contra hAP
  have hAPeq : A * P = P := (hP.le_iff_eq hAP).mp Ideal.mul_le_right
  obtain ⟨p, hpP, hp0⟩ := (Submodule.ne_bot_iff _).mp hP.1
  have hspp : Ideal.span {p} = P :=
    (hP.le_iff_eq (by simpa using hp0)).mp (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hpP))
  have hp_mem : p ∈ A * Ideal.span {p} := by
    rw [hspp, hAPeq]
    exact hpP
  have hex_a : ∃ a ∈ A, p = a * p := by
    have hle : A * Ideal.span {p} ≤ Submodule.span R {a * p | a ∈ A} := by
      rw [Ideal.mul_le]
      intro a ha y hy
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hy
      have : a * (p * r) = (a * r) * p := by ring
      rw [this]
      exact Submodule.subset_span ⟨a * r, A.mul_mem_right r ha, rfl⟩
    have hp' : p ∈ Submodule.span R {a * p | a ∈ A} := hle hp_mem
    refine Submodule.span_induction (p := fun y _ ↦ ∃ a ∈ A, y = a * p) ?_
      ⟨0, A.zero_mem, by simp⟩
      (fun u v _ _ ⟨a₁, ha₁, h1⟩ ⟨a₂, ha₂, h2⟩ ↦
        ⟨a₁ + a₂, A.add_mem ha₁ ha₂, by rw [add_mul, ← h1, ← h2]⟩)
      (fun r u _ ⟨a₁, ha₁, h1⟩ ↦
        ⟨r * a₁, A.mul_mem_left r ha₁, by rw [smul_eq_mul, mul_assoc, ← h1]⟩) hp'
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a, ha, rfl⟩
  obtain ⟨a, haA, hap⟩ := hex_a
  have haZ : a ∈ Z := by
    change a ∈ (Z : Set R)
    rw [hZset]
    exact mem_zeroDivisors_of_mem_nonzeroAnnihilatingIdeals hA haA
  have h1aZ : 1 - a ∈ Z := by
    change 1 - a ∈ (Z : Set R)
    rw [hZset]
    refine ⟨p, hp0, ?_⟩
    rw [sub_mul, one_mul, ← hap, sub_self]
  have h1Z : (1 : R) ∈ zeroDivisors R := by
    rw [← hZset]
    have h1 : (1 : R) = a + (1 - a) := by ring
    exact h1 ▸ Z.add_mem haZ h1aZ
  obtain ⟨s, hs0, h1s⟩ := h1Z
  exact hs0 (by simpa using h1s)

/-- If `R` is non-reduced, `A_I(R) = 𝔸𝔾(R)`, and `𝔸𝔾(R)` is triangle-free, then `R` has at most
two nonzero nilpotent ideals, and there is a minimal nilpotent ideal `I` with `I^2 = ⊥` that is
a star center of `𝔸𝔾(R)`. -/
theorem exists_isAtom_starGraph_of_no_triangle {R : Type*} [CommRing R]
    (hnr : ¬ IsReduced R) (heq : annihilatorIdealGraph R = annihilatingIdealGraph R)
    (htf : ∀ u v w : AnnihilatingIdealVertex R,
      ¬ ((annihilatingIdealGraph R).Adj u v ∧
         (annihilatingIdealGraph R).Adj v w ∧
         (annihilatingIdealGraph R).Adj w u)) :
    ∃ I : AnnihilatingIdealVertex R,
      IsAtom I.1 ∧ I.1 * I.1 = ⊥ ∧
      annihilatingIdealGraph R = SimpleGraph.starGraph I ∧
      ENat.card {K : AnnihilatingIdealVertex R | IsNilpotent K.1} ≤ 2 := by
  have hZ : IsZeroDivisorIdeal R := by
    by_contra hnz
    exact annihilatorIdealGraph_ne_of_not_isZeroDivisorIdeal hnr hnz heq
  have hcomp : (annihilatingIdealGraph R).induce
      {K : AnnihilatingIdealVertex R | IsNilpotent K.1} = ⊤ := by
    rw [← heq]
    exact annihilatorIdealGraph_induce_nilpotent_eq_top R
  let S := {K : AnnihilatingIdealVertex R | IsNilpotent K.1}
  have hcard_le : ENat.card S ≤ 2 := by
    by_contra hgt
    have h3 : 3 ≤ ENat.card S := by
      rcases eq_or_ne (ENat.card S) ⊤ with htop | hntop
      · rw [htop]; decide
      · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hntop
        have hnotle : ¬ n ≤ 2 := fun h ↦ hgt (by rw [← hn]; exact ENat.natCast_le_natCast.mpr h)
        have hn3 : 3 ≤ n := by omega
        exact le_of_le_of_eq (ENat.natCast_le_natCast.mpr hn3) hn
    obtain ⟨s, hs⟩ := Cardinal.exists_finset_eq_card <| Cardinal.ofNat_le_toENat.mp h3
    obtain ⟨a, b, c, hab, hac, hbc, _⟩ := Finset.card_eq_three.mp hs.symm
    have hadj : ∀ x y : S, x ≠ y → (annihilatingIdealGraph R).Adj x.1 y.1 := fun x y hxy ↦
      (SimpleGraph.induce_adj).mp (hcomp ▸ (SimpleGraph.top_adj x y).mpr hxy)
    exact htf a.1 b.1 c.1 ⟨hadj a b hab, hadj b c hbc, hadj c a hac.symm⟩
  obtain ⟨x, hx0, hx2⟩ := exists_ne_zero_sq_eq_zero_of_not_isReduced hnr
  have hv0_nil : IsNilpotent (Ideal.span {x}) :=
    ⟨2, by rw [Ideal.span_singleton_pow, hx2, Ideal.span_singleton_zero, Ideal.zero_eq_bot]⟩
  let v₀ : S :=
    ⟨⟨Ideal.span {x}, mem_nonzeroAnnihilatingIdeals_of_isNilpotent (by simpa using hx0) hv0_nil⟩,
      hv0_nil⟩
  have hex_min : ∃ I : S, ∀ K : S, K.1.1 ≤ I.1.1 → K = I := by
    by_cases hex : ∃ K : S, K.1.1 < v₀.1.1
    · obtain ⟨K, hK⟩ := hex
      refine ⟨K, fun L hLK ↦ ?_⟩
      by_contra hne
      have hLv0 : L ≠ v₀ := fun h ↦ hK.ne (le_antisymm hK.le (h ▸ hLK))
      have hKv0 : K ≠ v₀ := fun h ↦ hK.ne (congrArg (fun u ↦ u.1.1) h)
      have hadj : ∀ a b : S, a ≠ b → (annihilatingIdealGraph R).Adj a.1 b.1 := fun a b hab ↦
        (SimpleGraph.induce_adj).mp (hcomp ▸ (SimpleGraph.top_adj a b).mpr hab)
      exact htf L.1 K.1 v₀.1 ⟨hadj L K hne, hadj K v₀ hKv0, hadj v₀ L hLv0.symm⟩
    · push Not at hex
      exact ⟨v₀, fun K hK ↦ Subtype.ext (Subtype.ext (eq_of_le_of_not_lt hK (hex K)))⟩
  obtain ⟨I, hImin⟩ := hex_min
  have hIatom : IsAtom I.1.1 := by
    refine ⟨I.1.2.1, fun K hKI ↦ ?_⟩
    by_contra hK0
    have hKnil : IsNilpotent K := by
      obtain ⟨n, hn⟩ := I.2
      rw [Ideal.zero_eq_bot] at hn
      have hpow_le : ∀ m : ℕ, K ^ m ≤ I.1.1 ^ m := fun m ↦ by
        induction m with
        | zero => exact le_rfl
        | succ m ih => rw [pow_succ, pow_succ]; exact Ideal.mul_mono ih hKI.le
      exact ⟨n, by rw [Ideal.zero_eq_bot, eq_bot_iff]; exact (hpow_le n).trans (le_of_eq hn)⟩
    let Kv : S := ⟨⟨K, mem_nonzeroAnnihilatingIdeals_of_isNilpotent hK0 hKnil⟩, hKnil⟩
    exact hKI.ne (congrArg (fun u ↦ u.1.1) (hImin Kv hKI.le))
  have hI2 : I.1.1 * I.1.1 = ⊥ := mul_eq_bot_of_isZeroDivisorIdeal_of_isAtom hZ hIatom I.1.2
  have hstar : annihilatingIdealGraph R = SimpleGraph.starGraph I.1 := by
    ext u v
    rw [SimpleGraph.starGraph_adj]
    constructor
    · intro huv
      refine ⟨huv.ne, ?_⟩
      by_contra hnot
      push Not at hnot
      have huI : (annihilatingIdealGraph R).Adj u I.1 := annihilatingIdealGraph_adj.mpr
        ⟨hnot.1, mul_eq_bot_of_isZeroDivisorIdeal_of_isAtom hZ hIatom u.2⟩
      have hIv : (annihilatingIdealGraph R).Adj I.1 v := annihilatingIdealGraph_adj.mpr
        ⟨hnot.2.symm, mul_comm v.1 I.1.1 ▸
          mul_eq_bot_of_isZeroDivisorIdeal_of_isAtom hZ hIatom v.2⟩
      exact htf u v I.1 ⟨huv, hIv.symm, huI.symm⟩
    · rintro ⟨hne, rfl | rfl⟩
      · exact annihilatingIdealGraph_adj.mpr
          ⟨hne, mul_comm v.1 I.1.1 ▸ mul_eq_bot_of_isZeroDivisorIdeal_of_isAtom hZ hIatom v.2⟩
      · exact annihilatingIdealGraph_adj.mpr
          ⟨hne, mul_eq_bot_of_isZeroDivisorIdeal_of_isAtom hZ hIatom u.2⟩
  exact ⟨I.1, hIatom, hI2, hstar, hcard_le⟩

end MinimalIdealsAndStarCenter

end Papers.arxiv_1707_04697
