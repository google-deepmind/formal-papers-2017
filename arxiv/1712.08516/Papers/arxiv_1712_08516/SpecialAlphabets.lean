module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hans-Jürgen Bandelt and Maurice Pouzet,
"A syntactic approach to the MacNeille completion of $\Lambda^{\ast}$, the free monoid over an
ordered alphabet $\Lambda$", arXiv:1712.08516 (v1), https://arxiv.org/abs/1712.08516.
Original paper copyright (c) 2017 Hans-Jürgen Bandelt and Maurice Pouzet, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1712_08516.MainTheorem

/-!
# Syntactic Characterizations for Special Alphabets and the Conditional Lattice Conjecture

Formalization of the end of Section 4 (*Closed upper sets*, lines 974–1046) and Section 5 (*Final
remark*, lines 1050–1052) of Hans-Jürgen Bandelt and Maurice Pouzet, *A syntactic approach to the
MacNeille completion of $\Lambda^{\ast}$, the free monoid over an ordered alphabet $\Lambda$*
(`arXiv:1712.08516v1`), together with intended-domain inhabitation and rule-independence witnesses:

1. **Bounded-below finite meets and joins and compatible lattice structures**: equivalence between
   existence of meets and joins for all nonempty bounded-below finite subsets of $\Lambda$ and for
   all bounded-below pairs in $\Lambda$, together with characterizations of compatible `Lattice` and
   `LinearOrder` structures on a partially ordered alphabet $\Lambda$.
2. **Redundancy of syntactic rules over special classes of alphabets**: over a nonempty well-founded
   partially ordered alphabet $\Lambda$ in which every nonempty bounded-below finite subset has both
   a meet and a join, exact equivalences between $\Lambda$ being:
   - `(a)` a lattice and closed upper sets of $\Lambda^{\ast}$ being characterized by the reduction,
     permutation, and meet rules;
   - `(b)` a dual forest and closed upper sets being characterized by the cancellation, reduction,
     and permutation rules;
   - `(c)` a disjoint union of chains and closed upper sets being characterized by the cancellation
     and reduction rules;
   - `(d)` a chain and closed upper sets being characterized by the reduction rule;
   - `(e)` an antichain and closed upper sets being characterized by the cancellation rule.
3. **The conditional lattice conjecture and the three-letter $\vee$-poset**: the statement of
   Bandelt and Pouzet's conjecture for well-founded conditional lattices, unconditional proofs of
   its necessity direction and its bounded-above compatible special case, its conditional
   specialization to `ThreeLetterVPoset`, and the obstruction showing that `ThreeLetterVPoset` does
   not satisfy the bounded-above compatibility hypothesis.
4. **Two-letter sign alphabet $\{+,-\}$**: syntactic characterization of MacNeille closed upper sets
   of `FreeOrderedMonoid SignAlphabet` by the cancellation rule alone.
5. **Intended-domain inhabitation and complete rule-separation witnesses**: verification on the
   6-element alphabet `(Bool × Bool) ⊕ Bool` (disjoint union of the 4-element diamond lattice and a
   2-element chain) that all standing hypotheses of Sections 3 and 4 hold simultaneously while none
   of the four syntactic rules can be omitted, alongside concrete separation witnesses for each
   individual branch `(a)`–`(e)` on `Bool × Bool`, `ThreeLetterVPosetᵒᵈ`, `Bool ⊕ Bool`, `ℕ`, and
   `Order.DiscreteAntichain ℕ`.

## Main declarations

- `FreeOrderedMonoid.forall_finset_bddBelow_isGLB_isLUB_iff_pair`,
  `FreeOrderedMonoid.forall_isGLB_isLUB_iff_nonempty_lattice`.
- `FreeOrderedMonoid.nonempty_lattice_iff_closedUpper_reduction_permutation_meet`,
  `FreeOrderedMonoid.isDualForestPoset_iff_closedUpper_cancellation_reduction_permutation`,
  `FreeOrderedMonoid.isDisjointUnionOfChains_iff_closedUpper_cancellation_reduction`,
  `FreeOrderedMonoid.exists_sigma_linearOrder_iff_closedUpper_cancellation_reduction`,
  `FreeOrderedMonoid.total_le_iff_closedUpper_reduction`,
  `FreeOrderedMonoid.nonempty_linearOrder_iff_closedUpper_reduction`,
  `FreeOrderedMonoid.isChain_univ_iff_closedUpper_reduction`,
  `FreeOrderedMonoid.isAntichain_univ_iff_closedUpper_cancellation`.
- `FreeOrderedMonoid.BandeltPouzetConjecture`,
  `FreeOrderedMonoid.bandeltPouzetConjecture_def`,
  `FreeOrderedMonoid.bandeltPouzetConjecture_iff`,
  `FreeOrderedMonoid.isUpperSet_and_isSyntacticallyStable_of_isMacNeilleClosedUpper`,
  `FreeOrderedMonoid.isMacNeilleClosedUpper_iff_of_isConditionalLattice_of_bddAbove`,
  `FreeOrderedMonoid.isMacNeilleClosedUpper_threeLetterVPoset_iff_of_conjecture`,
  `FreeOrderedMonoid.threeLetterVPoset_not_compatible_bddAbove`.
- `FreeOrderedMonoid.isMacNeilleClosedUpper_signAlphabet_iff`.
- `FreeOrderedMonoid.diamondSumBool_standing_hypotheses`,
  `FreeOrderedMonoid.diamondSumBool_not_special_classes`,
  `FreeOrderedMonoid.diamondSumBool_complete_rule_irredundancy`,
  `FreeOrderedMonoid.boolProdBool_lattice_not_dualForest`,
  `FreeOrderedMonoid.dualThreeLetterVPoset_dualForest_not_lattice_not_disjointChains`,
  `FreeOrderedMonoid.boolSumBool_disjointChains_not_lattice_not_chain_not_antichain`,
  `FreeOrderedMonoid.nat_chain_infinite_not_antichain`,
  `FreeOrderedMonoid.discreteAntichain_nat_infinite_not_wqo_cancellation`.

## Source correspondence

- `arXiv:1712.08516v1`, Section 4, Corollary 4.5 (lines 978–1022):
  `FreeOrderedMonoid.forall_finset_bddBelow_isGLB_isLUB_iff_pair`,
  `FreeOrderedMonoid.forall_isGLB_isLUB_iff_nonempty_lattice`,
  `FreeOrderedMonoid.nonempty_lattice_iff_closedUpper_reduction_permutation_meet`,
  `FreeOrderedMonoid.isDualForestPoset_iff_closedUpper_cancellation_reduction_permutation`,
  `FreeOrderedMonoid.isDisjointUnionOfChains_iff_closedUpper_cancellation_reduction`,
  `FreeOrderedMonoid.exists_sigma_linearOrder_iff_closedUpper_cancellation_reduction`,
  `FreeOrderedMonoid.total_le_iff_closedUpper_reduction`,
  `FreeOrderedMonoid.nonempty_linearOrder_iff_closedUpper_reduction`,
  `FreeOrderedMonoid.isChain_univ_iff_closedUpper_reduction`,
  `FreeOrderedMonoid.isAntichain_univ_iff_closedUpper_cancellation`.
- `arXiv:1712.08516v1`, Section 4, Conjecture 4.6 and remarks (lines 1024–1035):
  `FreeOrderedMonoid.BandeltPouzetConjecture`,
  `FreeOrderedMonoid.bandeltPouzetConjecture_def`,
  `FreeOrderedMonoid.bandeltPouzetConjecture_iff`,
  `FreeOrderedMonoid.isUpperSet_and_isSyntacticallyStable_of_isMacNeilleClosedUpper`,
  `FreeOrderedMonoid.isMacNeilleClosedUpper_iff_of_isConditionalLattice_of_bddAbove`,
  `FreeOrderedMonoid.isMacNeilleClosedUpper_threeLetterVPoset_iff_of_conjecture`,
  `FreeOrderedMonoid.threeLetterVPoset_not_compatible_bddAbove`.
- `arXiv:1712.08516v1`, Section 5, Final remark (lines 1050–1052):
  `FreeOrderedMonoid.isMacNeilleClosedUpper_signAlphabet_iff`.

-/

@[expose] public section

namespace Papers.arxiv_1712_08516

open scoped Pointwise

namespace FreeOrderedMonoid

universe u

/-! ### 1. Bounded-below finite meets and joins and compatible order structures -/

section BoundedBelowFinsetBounds
variable {Λ : Type*} [PartialOrder Λ]

/-- In any partially ordered set `Λ`, every nonempty bounded-below finite subset `S : Finset Λ`
admits both a meet (`IsGLB`) and a join (`IsLUB`) in `Λ` if and only if every bounded-below pair
`{a, b}` admits both a meet and a join in `Λ`. -/
theorem forall_finset_bddBelow_isGLB_isLUB_iff_pair :
    (∀ S : Finset Λ, S.Nonempty → BddBelow (S : Set Λ) →
      (∃ m : Λ, IsGLB (S : Set Λ) m) ∧ (∃ j : Λ, IsLUB (S : Set Λ) j)) ↔
    (∀ ⦃a b : Λ⦄, BddBelow ({a, b} : Set Λ) →
      (∃ m : Λ, IsGLB ({a, b} : Set Λ) m) ∧ (∃ j : Λ, IsLUB ({a, b} : Set Λ) j)) := by
  classical
  constructor
  · intro h a b hbdd
    simpa only [Finset.coe_insert, Finset.coe_singleton] using
      h {a, b} (Finset.insert_nonempty a {b})
        (by simpa only [Finset.coe_insert, Finset.coe_singleton] using hbdd)
  · intro hpair S hS hbdd
    induction hS using Finset.Nonempty.cons_induction with
    | singleton a =>
      simpa only [Finset.coe_singleton] using ⟨⟨a, isGLB_singleton⟩, ⟨a, isLUB_singleton⟩⟩
    | cons a s ha hs_ne ih =>
      rw [Finset.coe_cons] at hbdd ⊢
      obtain ⟨c, hc⟩ := hbdd
      have hca : c ≤ a := hc (Set.mem_insert a _)
      have hcs : BddBelow (s : Set Λ) := ⟨c, fun x hx ↦ hc (Set.mem_insert_of_mem a hx)⟩
      obtain ⟨⟨m₀, hm₀⟩, ⟨j₀, hj₀⟩⟩ := ih hcs
      have hcm₀ : c ≤ m₀ := hm₀.2 fun x hx ↦ hc (Set.mem_insert_of_mem a hx)
      obtain ⟨s₀, hs₀⟩ := hs_ne
      have hcj₀ : c ≤ j₀ :=
        (hc (Set.mem_insert_of_mem a (Finset.mem_coe.mpr hs₀))).trans
          (hj₀.1 (Finset.mem_coe.mpr hs₀))
      have hbdd_m : BddBelow ({a, m₀} : Set Λ) :=
        ⟨c, fun x hx ↦ by rcases hx with rfl | rfl <;> assumption⟩
      have hbdd_j : BddBelow ({a, j₀} : Set Λ) :=
        ⟨c, fun x hx ↦ by rcases hx with rfl | rfl <;> assumption⟩
      obtain ⟨m, hm⟩ := (hpair hbdd_m).1
      obtain ⟨j, hj⟩ := (hpair hbdd_j).2
      refine ⟨⟨m, ⟨?_, fun l hl ↦ ?_⟩⟩, ⟨j, ⟨?_, fun u hu ↦ ?_⟩⟩⟩
      · intro x hx
        rcases Set.mem_insert_iff.mp hx with hxa | hxs
        · exact hxa ▸ hm.1 (Set.mem_insert a {m₀})
        · exact (hm.1 (Set.mem_insert_of_mem a rfl)).trans (hm₀.1 hxs)
      · have hla : l ≤ a := hl (Set.mem_insert a _)
        have hlm₀ : l ≤ m₀ := hm₀.2 fun x hx ↦ hl (Set.mem_insert_of_mem a hx)
        exact hm.2 fun x hx ↦ by rcases hx with rfl | rfl <;> assumption
      · intro x hx
        rcases Set.mem_insert_iff.mp hx with hxa | hxs
        · exact hxa ▸ hj.1 (Set.mem_insert a {j₀})
        · exact (hj₀.1 hxs).trans (hj.1 (Set.mem_insert_of_mem a rfl))
      · have hau : a ≤ u := hu (Set.mem_insert a _)
        have hj₀u : j₀ ≤ u := hj₀.2 fun x hx ↦ hu (Set.mem_insert_of_mem a hx)
        exact hj.2 fun x hx ↦ by rcases hx with rfl | rfl <;> assumption

/-- Every pair `{a, b}` in a partially ordered set `Λ` admits both a greatest lower bound and a
least upper bound if and only if `Λ` carries a `Lattice` structure extending its ambient
`PartialOrder`. -/
theorem forall_isGLB_isLUB_iff_nonempty_lattice :
    (∀ a b : Λ, (∃ m : Λ, IsGLB ({a, b} : Set Λ) m) ∧ (∃ j : Λ, IsLUB ({a, b} : Set Λ) j)) ↔
      Nonempty {L : Lattice Λ // L.toPartialOrder = (inferInstance : PartialOrder Λ)} := by
  constructor
  · intro h
    refine ⟨⟨{ ‹PartialOrder Λ› with
      inf := fun a b ↦ (h a b).1.choose
      inf_le_left := fun a b ↦ (h a b).1.choose_spec.1 (Set.mem_insert a {b})
      inf_le_right := fun a b ↦ (h a b).1.choose_spec.1 (Set.mem_insert_of_mem a rfl)
      le_inf := fun a b c hab hac ↦
        (h b c).1.choose_spec.2 (by rintro x (rfl | rfl) <;> assumption)
      sup := fun a b ↦ (h a b).2.choose
      le_sup_left := fun a b ↦ (h a b).2.choose_spec.1 (Set.mem_insert a {b})
      le_sup_right := fun a b ↦ (h a b).2.choose_spec.1 (Set.mem_insert_of_mem a rfl)
      sup_le := fun a b c hac hbc ↦
        (h a b).2.choose_spec.2 (by rintro x (rfl | rfl) <;> assumption) }, rfl⟩⟩
  · rintro ⟨⟨L, hL⟩⟩ a b
    have hglb :
        @IsGLB Λ L.toPartialOrder.toLE ({a, b} : Set Λ)
          (@SemilatticeInf.inf Λ L.toSemilatticeInf a b) :=
      @isGLB_pair Λ L.toSemilatticeInf a b
    have hlub :
        @IsLUB Λ L.toPartialOrder.toLE ({a, b} : Set Λ)
          (@SemilatticeSup.sup Λ L.toSemilatticeSup a b) :=
      @isLUB_pair Λ L.toSemilatticeSup a b
    rw [hL] at hglb hlub
    exact ⟨⟨_, hglb⟩, ⟨_, hlub⟩⟩

private lemma pair_isGLB_isLUB_of_comparable {a b : Λ} (h : a ≤ b ∨ b ≤ a) :
    (∃ m : Λ, IsGLB ({a, b} : Set Λ) m) ∧ (∃ j : Λ, IsLUB ({a, b} : Set Λ) j) := by
  rcases h with hab | hba
  · refine ⟨⟨a, ⟨by rintro x (rfl | rfl); exacts [le_rfl, hab],
        fun c hc ↦ hc (Set.mem_insert a {b})⟩⟩,
      ⟨b, ⟨by rintro x (rfl | rfl); exacts [hab, le_rfl],
        fun c hc ↦ hc (Set.mem_insert_of_mem a rfl)⟩⟩⟩
  · refine ⟨⟨b, ⟨by rintro x (rfl | rfl); exacts [hba, le_rfl],
        fun c hc ↦ hc (Set.mem_insert_of_mem a rfl)⟩⟩,
      ⟨a, ⟨by rintro x (rfl | rfl); exacts [le_rfl, hba],
        fun c hc ↦ hc (Set.mem_insert a {b})⟩⟩⟩

private lemma forall_finset_bddBelow_isGLB_isLUB_of_isDualForestPoset
    (hDF : Order.IsDualForestPoset Λ) :
    ∀ S : Finset Λ, S.Nonempty → BddBelow (S : Set Λ) →
      (∃ m : Λ, IsGLB (S : Set Λ) m) ∧ (∃ j : Λ, IsLUB (S : Set Λ) j) := by
  refine forall_finset_bddBelow_isGLB_isLUB_iff_pair.mpr fun a b ⟨c, hc⟩ ↦ ?_
  exact pair_isGLB_isLUB_of_comparable
    (Order.isDualForestPoset_iff.mp hDF (hc (Set.mem_insert a {b}))
      (hc (Set.mem_insert_of_mem a rfl)))

end BoundedBelowFinsetBounds

/-! ### 2. Word-factorization helpers for syntactic counterexample upper sets -/

section WordHelpers
variable {Λ : Type*} [PartialOrder Λ]

private lemma of_le_mul_of_mul_iff {ξ δ : Λ} {y z : FreeOrderedMonoid Λ} :
    of ξ ≤ y * of δ * z ↔ ξ ≤ δ ∨ of ξ ≤ y * z := by
  simp only [of_le_iff, toList_mul, toList_of, List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨c, (hcy | rfl) | hcz, hξc⟩
    · exact Or.inr ⟨c, Or.inl hcy, hξc⟩
    · exact Or.inl hξc
    · exact Or.inr ⟨c, Or.inr hcz, hξc⟩
  · rintro (hξδ | ⟨c, hcy | hcz, hξc⟩)
    · exact ⟨δ, Or.inl (Or.inr rfl), hξδ⟩
    · exact ⟨c, Or.inl (Or.inl hcy), hξc⟩
    · exact ⟨c, Or.inr hcz, hξc⟩

private lemma of_mul_of_le_mul_of_mul_cases {a b δ : Λ} {y z : FreeOrderedMonoid Λ}
    (h : of a * of b ≤ y * of δ * z) :
    of a * of b ≤ y * z ∨ (a ≤ δ ∧ of b ≤ z) ∨ (of a ≤ y ∧ b ≤ δ) := by
  obtain ⟨u, v, huv, hu, hv⟩ := le_mul_iff.mp h
  have hlist : [a, b] = u.toList ++ v.toList := by
    simpa only [toList_mul, toList_of, List.singleton_append] using congrArg toList huv
  rcases h_ul : u.toList with _ | ⟨x, _ | ⟨x₂, rest⟩⟩
  · rw [h_ul, List.nil_append] at hlist
    have hv_eq : v = of a * of b := ext (by simp [← hlist])
    exact Or.inl ((hv_eq ▸ hv).trans (le_mul_left z y))
  · rw [h_ul, List.cons_append, List.nil_append, List.cons.injEq] at hlist
    obtain ⟨rfl, hv_list⟩ := hlist
    have hu_eq : u = of a := ext (by simp [h_ul])
    have hv_eq : v = of b := ext (by simp [← hv_list])
    have hbz : of b ≤ z := hv_eq ▸ hv
    have hx_le : of a ≤ y * of δ * 1 := by simpa only [mul_one] using (hu_eq ▸ hu)
    rcases of_le_mul_of_mul_iff.mp hx_le with hxδ | hxy
    · exact Or.inr (Or.inl ⟨hxδ, hbz⟩)
    · rw [mul_one] at hxy
      exact Or.inl (FreeOrderedMonoid.mul_le_mul' hxy hbz)
  · rw [h_ul, List.cons_append, List.cons_append, List.cons.injEq, List.cons.injEq] at hlist
    obtain ⟨rfl, rfl, hrest⟩ := hlist
    have hrest_nil : rest = [] ∧ v.toList = [] := List.append_eq_nil_iff.mp hrest.symm
    have hu_eq : u = of a * of b := ext (by simp [h_ul, hrest_nil.1])
    obtain ⟨p, q, hpq, hp, hq⟩ := le_mul_iff.mp (hu_eq ▸ hu)
    rcases le_of_iff.mp hq with rfl | ⟨c, rfl, hcδ⟩
    · rw [mul_one] at hpq
      exact Or.inl ((hpq ▸ hp).trans (le_mul_right y z))
    · have hpq_list : [a, b] = p.toList ++ [c] := by
        simpa only [toList_mul, toList_of, List.singleton_append] using congrArg toList hpq
      rcases h_pl : p.toList with _ | ⟨d, _ | ⟨d₂, prest⟩⟩
      · simp [h_pl] at hpq_list
      · rw [h_pl, List.singleton_append, List.cons.injEq, List.singleton_inj] at hpq_list
        obtain ⟨rfl, rfl⟩ := hpq_list
        have hp_eq : p = of a := ext (by simp [h_pl])
        exact Or.inr (Or.inr ⟨hp_eq ▸ hp, hcδ⟩)
      · rw [h_pl, List.cons_append, List.cons_append, List.cons.injEq, List.cons.injEq] at hpq_list
        exact (List.cons_ne_nil c [] (List.append_eq_nil_iff.mp hpq_list.2.2.symm).2).elim

private lemma isConditionalMeetSemilattice_and_bddAbove_of_finset_hyp
    (hΛ : ∀ S : Finset Λ, S.Nonempty → BddBelow (S : Set Λ) →
      (∃ m : Λ, IsGLB (S : Set Λ) m) ∧ (∃ j : Λ, IsLUB (S : Set Λ) j)) :
    IsConditionalMeetSemilattice Λ ∧
      ∀ ⦃a b : Λ⦄, BddBelow ({a, b} : Set Λ) → BddAbove ({a, b} : Set Λ) := by
  have hpair := forall_finset_bddBelow_isGLB_isLUB_iff_pair.mp hΛ
  refine ⟨isConditionalMeetSemilattice_iff.mpr fun a b hbdd ↦ (hpair hbdd).1,
    fun a b hbdd ↦ ?_⟩
  obtain ⟨j, hj⟩ := (hpair hbdd).2
  exact ⟨j, hj.1⟩

private lemma upperClosure_gamma_mul_properties {α β γ₀ : Λ}
    (hinc : AreIncomparable α β)
    (hlub : IsLUB ({α, β} : Set Λ) γ₀) :
    let Z : Set (FreeOrderedMonoid Λ) :=
      (upperClosure ({of γ₀, of α * of β} : Set (FreeOrderedMonoid Λ)) : Set (FreeOrderedMonoid Λ))
    IsUpperSet Z ∧ IsCancellationStable Z ∧ IsReductionStable Z ∧ ¬ IsMacNeilleClosedUpper Z := by
  intro Z
  obtain ⟨hnαβ, hnβα⟩ := areIncomparable_iff.mp hinc
  have hαγ₀ : α ≤ γ₀ := hlub.1 (Set.mem_insert α {β})
  have hβγ₀ : β ≤ γ₀ := hlub.1 (Set.mem_insert_of_mem α rfl)
  have hmemZ : ∀ {w : FreeOrderedMonoid Λ}, w ∈ Z ↔ of γ₀ ≤ w ∨ of α * of β ≤ w := by
    intro w
    simp only [Z, SetLike.mem_coe, mem_upperClosure, Set.mem_insert_iff, Set.mem_singleton_iff,
      exists_eq_or_imp, exists_eq_left]
  refine ⟨(upperClosure _).upper, ?_, ?_, ?_⟩
  · rw [isCancellationStable_iff]
    intro y z δ₁ δ₂ hincmp h₁ h₂
    by_contra hnot
    have hstep : ∀ {δ : Λ}, y * of δ * z ∈ Z →
        (α ≤ δ ∨ of α ≤ y) ∧ (β ≤ δ ∨ of β ≤ z) := by
      intro δ hδ
      rcases hmemZ.mp hδ with hγ | hαβ_le
      · rcases of_le_mul_of_mul_iff.mp hγ with hγδ | hγyz
        · exact ⟨Or.inl (hαγ₀.trans hγδ), Or.inl (hβγ₀.trans hγδ)⟩
        · exact (hnot (hmemZ.mpr (Or.inl hγyz))).elim
      · rcases of_mul_of_le_mul_of_mul_cases hαβ_le with hαβ_yz | ⟨hαδ, hβz⟩ | ⟨hαy, hβδ⟩
        · exact (hnot (hmemZ.mpr (Or.inr hαβ_yz))).elim
        · exact ⟨Or.inl hαδ, Or.inr hβz⟩
        · exact ⟨Or.inr hαy, Or.inl hβδ⟩
    obtain ⟨h1a, h1b⟩ := hstep h₁
    obtain ⟨h2a, h2b⟩ := hstep h₂
    by_cases hαy : of α ≤ y
    · by_cases hβz : of β ≤ z
      · exact hnot (hmemZ.mpr (Or.inr (FreeOrderedMonoid.mul_le_mul' hαy hβz)))
      · have hβδ₁ : β ≤ δ₁ := h1b.resolve_right hβz
        have hβδ₂ : β ≤ δ₂ := h2b.resolve_right hβz
        exact areIncompatible_iff.mp hincmp
          ⟨β, fun x hx ↦ by rcases hx with rfl | rfl <;> assumption⟩
    · have hαδ₁ : α ≤ δ₁ := h1a.resolve_right hαy
      have hαδ₂ : α ≤ δ₂ := h2a.resolve_right hαy
      exact areIncompatible_iff.mp hincmp
        ⟨α, fun x hx ↦ by rcases hx with rfl | rfl <;> assumption⟩
  · rw [isReductionStable_iff]
    intro y z δ η _ h₁ _
    by_contra hnot
    rcases hmemZ.mp h₁ with hγ | hαβ_le
    · have hγ' : of γ₀ ≤ (y * of δ) * of δ * z := by simpa only [mul_assoc] using hγ
      rcases of_le_mul_of_mul_iff.mp hγ' with hγδ | hγ_ydz
      · have hδ_le : of δ ≤ y * of δ * z :=
          (le_mul_left (of δ) y).trans (le_mul_right (y * of δ) z)
        exact hnot (hmemZ.mpr (Or.inl ((of_le_of_iff.mpr hγδ).trans hδ_le)))
      · exact hnot (hmemZ.mpr (Or.inl hγ_ydz))
    · have hαβ' : of α * of β ≤ (y * of δ) * of δ * z := by simpa only [mul_assoc] using hαβ_le
      rcases of_mul_of_le_mul_of_mul_cases hαβ' with h_ydz | ⟨hαδ, hβz⟩ | ⟨hα_yd, hβδ⟩
      · exact hnot (hmemZ.mpr (Or.inr h_ydz))
      · have hα_yd : of α ≤ y * of δ := (of_le_of_iff.mpr hαδ).trans (le_mul_left (of δ) y)
        exact hnot (hmemZ.mpr (Or.inr (FreeOrderedMonoid.mul_le_mul' hα_yd hβz)))
      · have hα_yd1 : of α ≤ y * of δ * 1 := by simpa only [mul_one] using hα_yd
        rcases of_le_mul_of_mul_iff.mp hα_yd1 with hαδ | hαy
        · have hγ₀δ : γ₀ ≤ δ := hlub.2 (by rintro x (rfl | rfl) <;> assumption)
          have hδ_le : of δ ≤ y * of δ * z :=
            (le_mul_left (of δ) y).trans (le_mul_right (y * of δ) z)
          exact hnot (hmemZ.mpr (Or.inl ((of_le_of_iff.mpr hγ₀δ).trans hδ_le)))
        · rw [mul_one] at hαy
          have hβ_dz : of β ≤ of δ * z := (of_le_of_iff.mpr hβδ).trans (le_mul_right (of δ) z)
          have h_ydz : of α * of β ≤ y * of δ * z := by
            simpa only [mul_assoc] using FreeOrderedMonoid.mul_le_mul' hαy hβ_dz
          exact hnot (hmemZ.mpr (Or.inr h_ydz))
  · intro hClosed
    have hsub : ({of α * of β, of γ₀} : Set (FreeOrderedMonoid Λ)) ⊆ Z := by
      rintro w (rfl | rfl)
      · exact hmemZ.mpr (Or.inr le_rfl)
      · exact hmemZ.mpr (Or.inl le_rfl)
    have hmem_ba : of β * of α ∈
        macNeilleUpperClosure ({of α * of β, of γ₀} : Set (FreeOrderedMonoid Λ)) := by
      rw [macNeilleUpperClosure_mul_of_areIncomparable hinc hαγ₀ hβγ₀]
      rintro w (rfl | rfl)
      · exact le_mul_left (of α) (of β)
      · exact le_mul_right (of β) (of α)
    have hbaZ : of β * of α ∈ Z := by
      rw [← isMacNeilleClosedUpper_iff_macNeilleUpperClosure_eq.mp hClosed]
      exact macNeilleUpperClosure_mono hsub hmem_ba
    rcases hmemZ.mp hbaZ with hγ | hαβ_ba
    · obtain ⟨ξ, hξ, hγξ⟩ := of_le_iff.mp hγ
      rw [toList_mul, toList_of, toList_of, List.singleton_append, List.mem_cons,
        List.mem_singleton] at hξ
      rcases hξ with rfl | rfl
      · exact hnαβ (hαγ₀.trans hγξ)
      · exact hnβα (hβγ₀.trans hγξ)
    · have hf2 := forall₂_of_le_of_length_le hαβ_ba (by simp)
      rw [toList_mul, toList_mul, toList_of, toList_of, List.singleton_append,
        List.singleton_append, List.forall₂_cons] at hf2
      exact hnαβ hf2.1

private lemma upperClosure_sq_lt_properties {α β : Λ} (hαβ : α < β) :
    let Z : Set (FreeOrderedMonoid Λ) :=
      (upperClosure ({of α * of α, of β} : Set (FreeOrderedMonoid Λ)) : Set (FreeOrderedMonoid Λ))
    IsUpperSet Z ∧ IsCancellationStable Z ∧ ¬ IsMacNeilleClosedUpper Z := by
  intro Z
  have hmemZ : ∀ {w : FreeOrderedMonoid Λ}, w ∈ Z ↔ of α * of α ≤ w ∨ of β ≤ w := by
    intro w
    simp only [Z, SetLike.mem_coe, mem_upperClosure, Set.mem_insert_iff, Set.mem_singleton_iff,
      exists_eq_or_imp, exists_eq_left]
  refine ⟨(upperClosure _).upper, ?_, ?_⟩
  · rw [isCancellationStable_iff]
    intro y z δ₁ δ₂ hincmp h₁ h₂
    by_contra hnot
    have hle_α : ∀ {δ : Λ}, y * of δ * z ∈ Z → α ≤ δ := by
      intro δ hδ
      rcases hmemZ.mp hδ with hαα | hβ
      · rcases of_mul_of_le_mul_of_mul_cases hαα with hαα_yz | ⟨hαδ, _⟩ | ⟨_, hαδ⟩
        · exact (hnot (hmemZ.mpr (Or.inl hαα_yz))).elim
        · exact hαδ
        · exact hαδ
      · rcases of_le_mul_of_mul_iff.mp hβ with hβδ | hβ_yz
        · exact hαβ.le.trans hβδ
        · exact (hnot (hmemZ.mpr (Or.inr hβ_yz))).elim
    exact areIncompatible_iff.mp hincmp
      ⟨α, fun x hx ↦ by rcases hx with rfl | rfl; exacts [hle_α h₁, hle_α h₂]⟩
  · intro hClosed
    have hsub : ({of α * of α, of β} : Set (FreeOrderedMonoid Λ)) ⊆ Z := by
      rintro w (rfl | rfl)
      · exact hmemZ.mpr (Or.inl le_rfl)
      · exact hmemZ.mpr (Or.inr le_rfl)
    have hα_mem : of α ∈
        macNeilleUpperClosure ({of α * of α, of β} : Set (FreeOrderedMonoid Λ)) := by
      rw [macNeilleUpperClosure_sq_of_lt hαβ]
      exact Set.mem_Ici.mpr le_rfl
    have hαZ : of α ∈ Z := by
      rw [← isMacNeilleClosedUpper_iff_macNeilleUpperClosure_eq.mp hClosed]
      exact macNeilleUpperClosure_mono hsub hα_mem
    rcases hmemZ.mp hαZ with hαα | hβα
    · have hlen := length_le_of_le hαα
      simp only [length_mul, length_of] at hlen
      omega
    · exact not_le_of_gt hαβ (of_le_of_iff.mp hβα)

end WordHelpers

/-! ### 3. Syntactic characterizations over special classes of alphabets -/

section SpecialAlphabetCharacterizations
variable {Λ : Type u} [PartialOrder Λ] [Nonempty Λ] [WellFoundedLT Λ]

/-- Over a nonempty well-founded partially ordered alphabet `Λ` in which every nonempty
bounded-below finite subset has both a meet and a join, `Λ` carries a compatible `Lattice` structure
if and only if the MacNeille closed upper sets of `FreeOrderedMonoid Λ` are precisely the upper sets
stable under the reduction, permutation, and meet rules. -/
theorem nonempty_lattice_iff_closedUpper_reduction_permutation_meet
    (hΛ : ∀ S : Finset Λ, S.Nonempty → BddBelow (S : Set Λ) →
      (∃ m : Λ, IsGLB (S : Set Λ) m) ∧ (∃ j : Λ, IsLUB (S : Set Λ) j)) :
    Nonempty {L : Lattice Λ // L.toPartialOrder = (inferInstance : PartialOrder Λ)} ↔
      ∀ Z : Set (FreeOrderedMonoid Λ),
        IsMacNeilleClosedUpper Z ↔
          IsUpperSet Z ∧ IsReductionStable Z ∧ IsPermutationStable Z ∧ IsMeetStable Z := by
  obtain ⟨hMeet, hUpper⟩ := isConditionalMeetSemilattice_and_bddAbove_of_finset_hyp hΛ
  constructor
  · intro hLat Z
    have hAll := forall_isGLB_isLUB_iff_nonempty_lattice.mpr hLat
    refine ⟨fun hZ ↦ ⟨hZ.isUpperSet, hZ.isReductionStable, hZ.isPermutationStable, hZ.isMeetStable⟩,
      fun ⟨hU, hR, hP, hM⟩ ↦ ?_⟩
    refine (isMacNeilleClosedUpper_iff_isSyntacticallyStable hMeet hUpper Z).mpr
      ⟨hU, isSyntacticallyStable_iff.mpr ⟨?_, hR, hP, hM⟩⟩
    rw [isCancellationStable_iff]
    intro _ _ α β hincmp
    obtain ⟨m, hm⟩ := (hAll α β).1
    exact (areIncompatible_iff.mp hincmp ⟨m, hm.1⟩).elim
  · intro hChar
    let Z : Set (FreeOrderedMonoid Λ) := {w : FreeOrderedMonoid Λ | w ≠ 1}
    have hU : IsUpperSet Z := fun u v huv hu hv1 ↦ hu (le_one_iff.mp (hv1 ▸ huv))
    have hne_of_mul : ∀ (y : FreeOrderedMonoid Λ) (a : Λ) (z : FreeOrderedMonoid Λ),
        y * of a * z ∈ Z := by
      intro y a z h1
      have hlen : (y * of a * z).length = 0 := by simp [h1]
      simp only [length_mul, length_of] at hlen
      omega
    have hR : IsReductionStable Z :=
      isReductionStable_iff.mpr fun y z α _ _ _ _ ↦ hne_of_mul y α z
    have hP : IsPermutationStable Z :=
      isPermutationStable_iff.mpr fun y z α β _ _ _ _ _ _ ↦ hne_of_mul (y * of β) α z
    have hM : IsMeetStable Z :=
      isMeetStable_iff.mpr fun y z _ _ m _ _ _ _ ↦ hne_of_mul y m z
    have hClosed : upperBounds (lowerBounds Z) = Z :=
      isMacNeilleClosedUpper_iff.mp ((hChar Z).mpr ⟨hU, hR, hP, hM⟩)
    have h1_not : (1 : FreeOrderedMonoid Λ) ∉ upperBounds (lowerBounds Z) := by
      rw [hClosed]
      exact fun h ↦ h rfl
    have hex_lb : ∃ w ∈ lowerBounds Z, ¬ w ≤ 1 := by
      by_contra hall
      push Not at hall
      exact h1_not hall
    obtain ⟨w, hw_lb, hw_nle1⟩ := hex_lb
    have hw_ne1 : w ≠ 1 := fun h ↦ hw_nle1 h.le
    obtain ⟨x₀⟩ := ‹Nonempty Λ›
    have hw_le_x₀ : w ≤ of x₀ := hw_lb (of_ne_one x₀)
    rcases le_of_iff.mp hw_le_x₀ with rfl | ⟨b₀, rfl, -⟩
    · exact (hw_ne1 rfl).elim
    · have hb₀_min : ∀ x : Λ, b₀ ≤ x := fun x ↦ of_le_of_iff.mp (hw_lb (of_ne_one x))
      have hpair := forall_finset_bddBelow_isGLB_isLUB_iff_pair.mp hΛ
      exact forall_isGLB_isLUB_iff_nonempty_lattice.mp fun a b ↦
        hpair ⟨b₀, fun x hx ↦ by rcases hx with rfl | rfl <;> exact hb₀_min _⟩

/-- Over a nonempty well-founded partially ordered alphabet `Λ` in which every nonempty
bounded-below finite subset has both a meet and a join, `Λ` is a dual forest
(`Order.IsDualForestPoset Λ`) if and only if the MacNeille closed upper sets of
`FreeOrderedMonoid Λ` are precisely the upper sets stable under the cancellation, reduction, and
permutation rules. -/
theorem isDualForestPoset_iff_closedUpper_cancellation_reduction_permutation
    (hΛ : ∀ S : Finset Λ, S.Nonempty → BddBelow (S : Set Λ) →
      (∃ m : Λ, IsGLB (S : Set Λ) m) ∧ (∃ j : Λ, IsLUB (S : Set Λ) j)) :
    Order.IsDualForestPoset Λ ↔
      ∀ Z : Set (FreeOrderedMonoid Λ),
        IsMacNeilleClosedUpper Z ↔
          IsUpperSet Z ∧ IsCancellationStable Z ∧ IsReductionStable Z ∧ IsPermutationStable Z := by
  obtain ⟨hMeet, hUpper⟩ := isConditionalMeetSemilattice_and_bddAbove_of_finset_hyp hΛ
  constructor
  · intro hDF Z
    refine ⟨fun hZ ↦
        ⟨hZ.isUpperSet, hZ.isCancellationStable, hZ.isReductionStable, hZ.isPermutationStable⟩,
      fun ⟨hU, hC, hR, hP⟩ ↦ ?_⟩
    refine (isMacNeilleClosedUpper_iff_isSyntacticallyStable hMeet hUpper Z).mpr
      ⟨hU, isSyntacticallyStable_iff.mpr ⟨hC, hR, hP, ?_⟩⟩
    rw [isMeetStable_iff]
    intro _ _ α β m hinc hm
    exact (areIncompatible_iff.mp
      (isDualForestPoset_iff_incompatible_of_incomparable.mp hDF hinc) ⟨m, hm.1⟩).elim
  · intro hChar
    rw [isDualForestPoset_iff_incompatible_of_incomparable]
    intro α β hinc
    by_contra hcomp
    have hbdd : BddBelow ({α, β} : Set Λ) := not_not.mp (areIncompatible_iff.not.mp hcomp)
    obtain ⟨m, hm⟩ := (forall_finset_bddBelow_isGLB_isLUB_iff_pair.mp hΛ hbdd).1
    obtain ⟨hnαβ, hnβα⟩ := areIncomparable_iff.mp hinc
    have hmα : m ≤ α := hm.1 (Set.mem_insert α {β})
    have hmβ : m ≤ β := hm.1 (Set.mem_insert_of_mem α rfl)
    let Z : Set (FreeOrderedMonoid Λ) :=
      (upperClosure ({of α, of β} : Set (FreeOrderedMonoid Λ)) : Set (FreeOrderedMonoid Λ))
    have hmemZ : ∀ {w : FreeOrderedMonoid Λ}, w ∈ Z ↔ of α ≤ w ∨ of β ≤ w := by
      intro w
      simp only [Z, SetLike.mem_coe, mem_upperClosure, Set.mem_insert_iff, Set.mem_singleton_iff,
        exists_eq_or_imp, exists_eq_left]
    have hU : IsUpperSet Z := (upperClosure _).upper
    have hC : IsCancellationStable Z := by
      rw [isCancellationStable_iff]
      intro y z δ₁ δ₂ hincmp h₁ h₂
      by_contra hnot
      have hm_le : ∀ {δ : Λ}, y * of δ * z ∈ Z → m ≤ δ := by
        intro δ hδ
        rcases hmemZ.mp hδ with hα | hβ
        · rcases of_le_mul_of_mul_iff.mp hα with hαδ | hαyz
          · exact hmα.trans hαδ
          · exact (hnot (hmemZ.mpr (Or.inl hαyz))).elim
        · rcases of_le_mul_of_mul_iff.mp hβ with hβδ | hβyz
          · exact hmβ.trans hβδ
          · exact (hnot (hmemZ.mpr (Or.inr hβyz))).elim
      exact areIncompatible_iff.mp hincmp
        ⟨m, fun x hx ↦ by rcases hx with rfl | rfl; exacts [hm_le h₁, hm_le h₂]⟩
    have hR : IsReductionStable Z := by
      rw [isReductionStable_iff]
      intro y z δ _ _ h₁ _
      have hsub_list : ∀ {ξ : Λ}, of ξ ≤ y * of δ * of δ * z → of ξ ≤ y * of δ * z := by
        intro ξ hξ
        have hξ' : of ξ ≤ (y * of δ) * of δ * z := by simpa only [mul_assoc] using hξ
        rcases of_le_mul_of_mul_iff.mp hξ' with hξδ | hξ_ydz
        · exact (of_le_of_iff.mpr hξδ).trans
            ((le_mul_left (of δ) y).trans (le_mul_right (y * of δ) z))
        · exact hξ_ydz
      exact hmemZ.mpr ((hmemZ.mp h₁).imp hsub_list hsub_list)
    have hP : IsPermutationStable Z := by
      rw [isPermutationStable_iff]
      intro y z δ₁ δ₂ _ _ _ _ h₁ _
      have hswap : ∀ {ξ : Λ}, of ξ ≤ y * of δ₁ * of δ₂ * z → of ξ ≤ y * of δ₂ * of δ₁ * z := by
        intro ξ hξ
        have hξ' : of ξ ≤ (y * of δ₁) * of δ₂ * z := by simpa only [mul_assoc] using hξ
        rcases of_le_mul_of_mul_iff.mp hξ' with hξδ₂ | hξ_yd₁z
        · exact (of_le_of_iff.mpr hξδ₂).trans
            ((le_mul_left (of δ₂) y).trans
              (le_mul_right (y * of δ₂) (of δ₁ * z) |>.trans (by simp [mul_assoc])))
        · rcases of_le_mul_of_mul_iff.mp hξ_yd₁z with hξδ₁ | hξ_yz
          · exact (of_le_of_iff.mpr hξδ₁).trans
              ((le_mul_left (of δ₁) (y * of δ₂)).trans (le_mul_right (y * of δ₂ * of δ₁) z))
          · have hle : y * z ≤ y * of δ₂ * of δ₁ * z :=
              FreeOrderedMonoid.mul_le_mul'
                ((le_mul_right y (of δ₂)).trans (le_mul_right (y * of δ₂) (of δ₁))) le_rfl
            exact hξ_yz.trans hle
      exact hmemZ.mpr ((hmemZ.mp h₁).imp hswap hswap)
    have hClosed : IsMacNeilleClosedUpper Z := (hChar Z).mpr ⟨hU, hC, hR, hP⟩
    have hsub : ({of α, of β} : Set (FreeOrderedMonoid Λ)) ⊆ Z := by
      rintro w (rfl | rfl)
      · exact hmemZ.mpr (Or.inl le_rfl)
      · exact hmemZ.mpr (Or.inr le_rfl)
    have hm_mem : of m ∈ macNeilleUpperClosure ({of α, of β} : Set (FreeOrderedMonoid Λ)) := by
      rw [macNeilleUpperClosure_pair_of_isGLB hm]
      exact Set.mem_Ici.mpr le_rfl
    have hmZ : of m ∈ Z := by
      rw [← isMacNeilleClosedUpper_iff_macNeilleUpperClosure_eq.mp hClosed]
      exact macNeilleUpperClosure_mono hsub hm_mem
    rcases hmemZ.mp hmZ with hαm | hβm
    · exact hnαβ ((of_le_of_iff.mp hαm).trans hmβ)
    · exact hnβα ((of_le_of_iff.mp hβm).trans hmα)

/-- Over a nonempty well-founded partially ordered alphabet `Λ` in which every nonempty
bounded-below finite subset has both a meet and a join, `Λ` is a disjoint union of chains
(`IsDisjointUnionOfChains Λ`) if and only if the MacNeille closed upper sets of
`FreeOrderedMonoid Λ` are precisely the upper sets stable under the cancellation and reduction
rules. -/
theorem isDisjointUnionOfChains_iff_closedUpper_cancellation_reduction
    (hΛ : ∀ S : Finset Λ, S.Nonempty → BddBelow (S : Set Λ) →
      (∃ m : Λ, IsGLB (S : Set Λ) m) ∧ (∃ j : Λ, IsLUB (S : Set Λ) j)) :
    IsDisjointUnionOfChains Λ ↔
      ∀ Z : Set (FreeOrderedMonoid Λ),
        IsMacNeilleClosedUpper Z ↔
          IsUpperSet Z ∧ IsCancellationStable Z ∧ IsReductionStable Z := by
  rw [isDisjointUnionOfChains_iff]
  constructor
  · rintro ⟨hF, hDF⟩ Z
    have hDF_char :=
      (isDualForestPoset_iff_closedUpper_cancellation_reduction_permutation hΛ).mp hDF Z
    refine ⟨fun hZ ↦ ⟨hZ.isUpperSet, hZ.isCancellationStable, hZ.isReductionStable⟩,
      fun ⟨hU, hC, hR⟩ ↦ hDF_char.mpr ⟨hU, hC, hR, ?_⟩⟩
    rw [isPermutationStable_iff]
    intro _ _ α β γ hinc hαγ hβγ
    obtain ⟨hnαβ, hnβα⟩ := areIncomparable_iff.mp hinc
    exact ((Order.isForestPoset_iff.mp hF hαγ hβγ).elim hnαβ hnβα).elim
  · intro hChar
    have hDF : Order.IsDualForestPoset Λ := by
      refine (isDualForestPoset_iff_closedUpper_cancellation_reduction_permutation hΛ).mpr fun Z ↦
        ⟨fun hZ ↦
          ⟨hZ.isUpperSet, hZ.isCancellationStable, hZ.isReductionStable, hZ.isPermutationStable⟩,
         fun ⟨hU, hC, hR, _⟩ ↦ (hChar Z).mpr ⟨hU, hC, hR⟩⟩
    refine ⟨?_, hDF⟩
    rw [Order.isForestPoset_iff]
    intro α β γ hαγ hβγ
    by_contra hncmp
    push Not at hncmp
    have hinc : AreIncomparable α β := areIncomparable_iff.mpr hncmp
    let U : Set Λ := {ξ : Λ | α ≤ ξ ∧ β ≤ ξ}
    obtain ⟨γ₀, ⟨hαγ₀, hβγ₀⟩, hmin⟩ := wellFounded_lt.has_min U ⟨γ, hαγ, hβγ⟩
    have hlub : IsLUB ({α, β} : Set Λ) γ₀ := by
      refine ⟨fun x hx ↦ by rcases hx with rfl | rfl; exacts [hαγ₀, hβγ₀], fun ξ hξ ↦ ?_⟩
      have hαξ : α ≤ ξ := hξ (Set.mem_insert α {β})
      have hβξ : β ≤ ξ := hξ (Set.mem_insert_of_mem α rfl)
      rcases Order.isDualForestPoset_iff.mp hDF hαγ₀ hαξ with hle | hge
      · exact hle
      · exact (eq_of_le_of_not_lt hge (hmin ξ ⟨hαξ, hβξ⟩)).symm.le
    obtain ⟨hU, hC, hR, hnClosed⟩ := upperClosure_gamma_mul_properties hinc hlub
    exact hnClosed ((hChar _).mpr ⟨hU, hC, hR⟩)

/-- Over a nonempty well-founded partially ordered alphabet `Λ` in which every nonempty
bounded-below finite subset has both a meet and a join, `Λ` is order-isomorphic to a disjoint union
`Σ i, C i` of linear orders if and only if the MacNeille closed upper sets of `FreeOrderedMonoid Λ`
are precisely the upper sets stable under the cancellation and reduction rules. -/
theorem exists_sigma_linearOrder_iff_closedUpper_cancellation_reduction
    (hΛ : ∀ S : Finset Λ, S.Nonempty → BddBelow (S : Set Λ) →
      (∃ m : Λ, IsGLB (S : Set Λ) m) ∧ (∃ j : Λ, IsLUB (S : Set Λ) j)) :
    (∃ (ι : Type u) (C : ι → Type u) (_ : ∀ i, LinearOrder (C i)), Nonempty (Λ ≃o Σ i, C i)) ↔
      ∀ Z : Set (FreeOrderedMonoid Λ),
        IsMacNeilleClosedUpper Z ↔
          IsUpperSet Z ∧ IsCancellationStable Z ∧ IsReductionStable Z := by
  rw [← isDisjointUnionOfChains_iff_exists_sigma_linearOrder,
    isDisjointUnionOfChains_iff_closedUpper_cancellation_reduction hΛ]

/-- Over a nonempty well-founded partially ordered alphabet `Λ` in which every nonempty
bounded-below finite subset has both a meet and a join, the order on `Λ` is total
(`Std.Total (· ≤ ·)`) if and only if the MacNeille closed upper sets of `FreeOrderedMonoid Λ` are
precisely the upper sets stable under the reduction rule. -/
theorem total_le_iff_closedUpper_reduction
    (hΛ : ∀ S : Finset Λ, S.Nonempty → BddBelow (S : Set Λ) →
      (∃ m : Λ, IsGLB (S : Set Λ) m) ∧ (∃ j : Λ, IsLUB (S : Set Λ) j)) :
    Std.Total (· ≤ · : Λ → Λ → Prop) ↔
      ∀ Z : Set (FreeOrderedMonoid Λ),
        IsMacNeilleClosedUpper Z ↔ IsUpperSet Z ∧ IsReductionStable Z := by
  obtain ⟨hMeet, hUpper⟩ := isConditionalMeetSemilattice_and_bddAbove_of_finset_hyp hΛ
  constructor
  · intro hTot Z
    refine ⟨fun hZ ↦ ⟨hZ.isUpperSet, hZ.isReductionStable⟩, fun ⟨hU, hR⟩ ↦ ?_⟩
    have hninc : ∀ ⦃α β : Λ⦄, ¬ AreIncomparable α β := by
      intro α β hinc
      obtain ⟨hnαβ, hnβα⟩ := areIncomparable_iff.mp hinc
      exact (hTot.total α β).elim hnαβ hnβα
    refine (isMacNeilleClosedUpper_iff_isSyntacticallyStable hMeet hUpper Z).mpr
      ⟨hU, isSyntacticallyStable_iff.mpr ⟨?_, hR, ?_, ?_⟩⟩
    · exact isCancellationStable_iff.mpr fun _ _ _ _ hincmp ↦
        (hninc hincmp.areIncomparable).elim
    · exact isPermutationStable_iff.mpr fun _ _ _ _ _ hinc ↦ (hninc hinc).elim
    · exact isMeetStable_iff.mpr fun _ _ _ _ _ hinc ↦ (hninc hinc).elim
  · intro hChar
    have hLat :
        Nonempty {L : Lattice Λ // L.toPartialOrder = (inferInstance : PartialOrder Λ)} := by
      refine (nonempty_lattice_iff_closedUpper_reduction_permutation_meet hΛ).mpr fun Z ↦
        ⟨fun hZ ↦
          ⟨hZ.isUpperSet, hZ.isReductionStable, hZ.isPermutationStable, hZ.isMeetStable⟩,
         fun ⟨hU, hR, _, _⟩ ↦ (hChar Z).mpr ⟨hU, hR⟩⟩
    have hDUC : IsDisjointUnionOfChains Λ := by
      refine (isDisjointUnionOfChains_iff_closedUpper_cancellation_reduction hΛ).mpr fun Z ↦
        ⟨fun hZ ↦ ⟨hZ.isUpperSet, hZ.isCancellationStable, hZ.isReductionStable⟩,
         fun ⟨hU, _, hR⟩ ↦ (hChar Z).mpr ⟨hU, hR⟩⟩
    have hAll := forall_isGLB_isLUB_iff_nonempty_lattice.mpr hLat
    have hDF : Order.IsDualForestPoset Λ := (isDisjointUnionOfChains_iff.mp hDUC).2
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨m, hm⟩ := (hAll a b).1
    exact Order.isDualForestPoset_iff.mp hDF (hm.1 (Set.mem_insert a {b}))
      (hm.1 (Set.mem_insert_of_mem a rfl))

/-- Over a nonempty well-founded partially ordered alphabet `Λ` in which every nonempty
bounded-below finite subset has both a meet and a join, `Λ` carries a compatible `LinearOrder`
structure if and only if the MacNeille closed upper sets of `FreeOrderedMonoid Λ` are precisely the
upper sets stable under the reduction rule. -/
theorem nonempty_linearOrder_iff_closedUpper_reduction
    (hΛ : ∀ S : Finset Λ, S.Nonempty → BddBelow (S : Set Λ) →
      (∃ m : Λ, IsGLB (S : Set Λ) m) ∧ (∃ j : Λ, IsLUB (S : Set Λ) j)) :
    Nonempty {L : LinearOrder Λ // L.toPartialOrder = (inferInstance : PartialOrder Λ)} ↔
      ∀ Z : Set (FreeOrderedMonoid Λ),
        IsMacNeilleClosedUpper Z ↔ IsUpperSet Z ∧ IsReductionStable Z := by
  rw [← total_le_iff_closedUpper_reduction hΛ]
  constructor
  · rintro ⟨⟨L, hL⟩⟩
    have htot :
        ∀ a b : Λ,
          @LE.le Λ L.toPartialOrder.toLE a b ∨ @LE.le Λ L.toPartialOrder.toLE b a :=
      @LinearOrder.le_total Λ L
    rw [hL] at htot
    exact ⟨htot⟩
  · intro hTot
    classical
    exact ⟨⟨{ ‹PartialOrder Λ› with
      le_total := hTot.total
      toDecidableLE := Classical.decRel _
      toDecidableEq := Classical.decEq _
      toDecidableLT := Classical.decRel _ }, rfl⟩⟩

/-- Over a nonempty well-founded partially ordered alphabet `Λ` in which every nonempty
bounded-below finite subset has both a meet and a join, `Set.univ : Set Λ` is a chain if and only
if the MacNeille closed upper sets of `FreeOrderedMonoid Λ` are precisely the upper sets stable
under the reduction rule. -/
theorem isChain_univ_iff_closedUpper_reduction
    (hΛ : ∀ S : Finset Λ, S.Nonempty → BddBelow (S : Set Λ) →
      (∃ m : Λ, IsGLB (S : Set Λ) m) ∧ (∃ j : Λ, IsLUB (S : Set Λ) j)) :
    IsChain (· ≤ ·) (Set.univ : Set Λ) ↔
      ∀ Z : Set (FreeOrderedMonoid Λ),
        IsMacNeilleClosedUpper Z ↔ IsUpperSet Z ∧ IsReductionStable Z := by
  rw [← total_le_iff_closedUpper_reduction hΛ]
  refine ⟨fun hC ↦ ⟨fun a b ↦ ?_⟩, fun hTot a _ b _ _ ↦ hTot.total a b⟩
  by_cases hab : a = b
  · exact Or.inl hab.le
  · exact hC trivial trivial hab

/-- Over a nonempty well-founded partially ordered alphabet `Λ` in which every nonempty
bounded-below finite subset has both a meet and a join, `Λ` is an antichain
(`IsAntichain (· ≤ ·) Set.univ`) if and only if the MacNeille closed upper sets of
`FreeOrderedMonoid Λ` are precisely the upper sets stable under the cancellation rule. -/
theorem isAntichain_univ_iff_closedUpper_cancellation
    (hΛ : ∀ S : Finset Λ, S.Nonempty → BddBelow (S : Set Λ) →
      (∃ m : Λ, IsGLB (S : Set Λ) m) ∧ (∃ j : Λ, IsLUB (S : Set Λ) j)) :
    IsAntichain (· ≤ ·) (Set.univ : Set Λ) ↔
      ∀ Z : Set (FreeOrderedMonoid Λ),
        IsMacNeilleClosedUpper Z ↔ IsUpperSet Z ∧ IsCancellationStable Z := by
  obtain ⟨hMeet, hUpper⟩ := isConditionalMeetSemilattice_and_bddAbove_of_finset_hyp hΛ
  constructor
  · intro hAnti Z
    refine ⟨fun hZ ↦ ⟨hZ.isUpperSet, hZ.isCancellationStable⟩, fun ⟨hU, hC⟩ ↦ ?_⟩
    have heq_of_le : ∀ {a b : Λ}, a ≤ b → a = b := fun {a b} hab ↦ by
      by_contra hne
      exact hAnti trivial trivial hne hab
    refine (isMacNeilleClosedUpper_iff_isSyntacticallyStable hMeet hUpper Z).mpr
      ⟨hU, isSyntacticallyStable_iff.mpr ⟨hC, ?_, ?_, ?_⟩⟩
    · exact isReductionStable_iff.mpr fun _ _ _ _ hlt ↦ (hlt.ne (heq_of_le hlt.le)).elim
    · exact isPermutationStable_iff.mpr fun _ _ _ _ _ hinc hαγ hβγ ↦
        ((areIncomparable_iff.mp hinc).1 ((heq_of_le hαγ).trans (heq_of_le hβγ).symm).le).elim
    · exact isMeetStable_iff.mpr fun _ _ α β m hinc hm ↦
        ((areIncomparable_iff.mp hinc).1
          ((heq_of_le (hm.1 (Set.mem_insert α {β}))).symm.trans
            (heq_of_le (hm.1 (Set.mem_insert_of_mem α rfl)))).le).elim
  · intro hChar α _ β _ hne hle
    have hlt : α < β := lt_of_le_of_ne hle hne
    obtain ⟨hU, hC, hnClosed⟩ := upperClosure_sq_lt_properties hlt
    exact hnClosed ((hChar _).mpr ⟨hU, hC⟩)

end SpecialAlphabetCharacterizations

/-! ### 4. The Bandelt–Pouzet conditional lattice conjecture and the three-letter $\vee$-poset -/

/-- **Bandelt–Pouzet conditional lattice conjecture** (`arXiv:1712.08516v1`, Section 4, lines
1024–1027): over every nonempty well-founded conditional lattice `Λ`, the MacNeille closed upper
sets of `FreeOrderedMonoid Λ` are precisely the upper sets stable under the cancellation, reduction,
permutation, and meet rules. -/
def BandeltPouzetConjecture : Prop :=
  ∀ (Λ : Type u) [PartialOrder Λ] [Nonempty Λ] [WellFoundedLT Λ],
    IsConditionalLattice Λ →
    ∀ Z : Set (FreeOrderedMonoid Λ),
      IsMacNeilleClosedUpper Z ↔ IsUpperSet Z ∧ IsSyntacticallyStable Z

/-- Definitional unfolding of `FreeOrderedMonoid.BandeltPouzetConjecture`. -/
theorem bandeltPouzetConjecture_def :
    BandeltPouzetConjecture.{u} =
      ∀ (Λ : Type u) [PartialOrder Λ] [Nonempty Λ] [WellFoundedLT Λ],
        IsConditionalLattice Λ →
        ∀ Z : Set (FreeOrderedMonoid Λ),
          IsMacNeilleClosedUpper Z ↔ IsUpperSet Z ∧ IsSyntacticallyStable Z := rfl

@[simp, grind =]
theorem bandeltPouzetConjecture_iff :
    BandeltPouzetConjecture.{u} ↔
      ∀ (Λ : Type u) [PartialOrder Λ] [Nonempty Λ] [WellFoundedLT Λ],
        IsConditionalLattice Λ →
        ∀ Z : Set (FreeOrderedMonoid Λ),
          IsMacNeilleClosedUpper Z ↔ IsUpperSet Z ∧ IsSyntacticallyStable Z := Iff.rfl

section ConjectureAnalysis

/-- Unconditional necessity direction of `BandeltPouzetConjecture`: over any partially ordered
alphabet `Λ`, every MacNeille closed upper set `Z : Set (FreeOrderedMonoid Λ)` is an upper set
satisfying all four syntactic stability rules. -/
theorem isUpperSet_and_isSyntacticallyStable_of_isMacNeilleClosedUpper
    {Λ : Type*} [PartialOrder Λ] {Z : Set (FreeOrderedMonoid Λ)}
    (hZ : IsMacNeilleClosedUpper Z) :
    IsUpperSet Z ∧ IsSyntacticallyStable Z :=
  ⟨hZ.isUpperSet, hZ.isSyntacticallyStable⟩

/-- Unconditional special case of `BandeltPouzetConjecture`: over any nonempty well-founded
conditional lattice `Λ` in which every bounded-below pair is bounded above, the MacNeille closed
upper sets of `FreeOrderedMonoid Λ` are precisely the syntactically stable upper sets. -/
theorem isMacNeilleClosedUpper_iff_of_isConditionalLattice_of_bddAbove
    {Λ : Type*} [PartialOrder Λ] [Nonempty Λ] [WellFoundedLT Λ]
    (hΛ : IsConditionalLattice Λ)
    (hUpper : ∀ ⦃a b : Λ⦄, BddBelow ({a, b} : Set Λ) → BddAbove ({a, b} : Set Λ))
    (Z : Set (FreeOrderedMonoid Λ)) :
    IsMacNeilleClosedUpper Z ↔ IsUpperSet Z ∧ IsSyntacticallyStable Z :=
  isMacNeilleClosedUpper_iff_isSyntacticallyStable hΛ.isConditionalMeetSemilattice hUpper Z

/-- Conditional specialization of `BandeltPouzetConjecture.{0}` to the three-letter $\vee$-poset
`ThreeLetterVPoset = {nu, lam, mu}` (`nu < lam`, `nu < mu`, `lam` and `mu` incomparable). -/
theorem isMacNeilleClosedUpper_threeLetterVPoset_iff_of_conjecture
    (h : BandeltPouzetConjecture.{0})
    (Z : Set (FreeOrderedMonoid ThreeLetterVPoset)) :
    IsMacNeilleClosedUpper Z ↔ IsUpperSet Z ∧ IsSyntacticallyStable Z :=
  bandeltPouzetConjecture_iff.mp h ThreeLetterVPoset ThreeLetterVPoset.isConditionalLattice Z

/-- `ThreeLetterVPoset` is a well-founded conditional lattice in which the bounded-below pair
`{lam, mu}` has no upper bound, obstructing direct application of
`isMacNeilleClosedUpper_iff_isSyntacticallyStable`. -/
theorem threeLetterVPoset_not_compatible_bddAbove :
    IsConditionalLattice ThreeLetterVPoset ∧
      ¬ (∀ ⦃a b : ThreeLetterVPoset⦄,
          BddBelow ({a, b} : Set ThreeLetterVPoset) →
            BddAbove ({a, b} : Set ThreeLetterVPoset)) := by
  refine ⟨ThreeLetterVPoset.isConditionalLattice, fun hUpper ↦ ?_⟩
  exact ThreeLetterVPoset.not_bddAbove_lam_mu
    (hUpper ⟨ThreeLetterVPoset.nu, ThreeLetterVPoset.isGLB_lam_mu.1⟩)

end ConjectureAnalysis

/-! ### 5. Syntactic characterization on the two-letter sign alphabet $\{+,-\}$ -/

/-- Over the two-letter sign alphabet `SignAlphabet = {plus, minus}` ordered as an antichain, a
subset `Z : Set (FreeOrderedMonoid SignAlphabet)` is a MacNeille closed upper set if and only if
`Z` is an upper set satisfying the cancellation rule. -/
theorem isMacNeilleClosedUpper_signAlphabet_iff
    (Z : Set (FreeOrderedMonoid SignAlphabet)) :
    IsMacNeilleClosedUpper Z ↔ IsUpperSet Z ∧ IsCancellationStable Z := by
  have hSign : ∀ S : Finset SignAlphabet, S.Nonempty → BddBelow (S : Set SignAlphabet) →
      (∃ m : SignAlphabet, IsGLB (S : Set SignAlphabet) m) ∧
        (∃ j : SignAlphabet, IsLUB (S : Set SignAlphabet) j) :=
    forall_finset_bddBelow_isGLB_isLUB_of_isDualForestPoset SignAlphabet.isDualForestPoset
  exact (isAntichain_univ_iff_closedUpper_cancellation hSign).mp SignAlphabet.isAntichain_univ Z

/-! ### 6. Intended-domain inhabitation and rule-separation witnesses -/

section SeparationWitnesses

private lemma sum_isGLB_isLUB_inl {P Q : Type*} [Lattice P] [PartialOrder Q] (a b : P) :
    IsGLB ({Sum.inl a, Sum.inl b} : Set (P ⊕ Q)) (Sum.inl (a ⊓ b)) ∧
      IsLUB ({Sum.inl a, Sum.inl b} : Set (P ⊕ Q)) (Sum.inl (a ⊔ b)) := by
  refine ⟨⟨by rintro _ (rfl | rfl); exacts [Sum.inl_le_inl_iff.mpr inf_le_left,
      Sum.inl_le_inl_iff.mpr inf_le_right], fun z hz ↦ ?_⟩,
    ⟨by rintro _ (rfl | rfl); exacts [Sum.inl_le_inl_iff.mpr le_sup_left,
      Sum.inl_le_inl_iff.mpr le_sup_right], fun z hz ↦ ?_⟩⟩
  · rcases z with d | d
    · exact Sum.inl_le_inl_iff.mpr (le_inf
        (Sum.inl_le_inl_iff.mp (hz (Set.mem_insert _ _)))
        (Sum.inl_le_inl_iff.mp (hz (Set.mem_insert_of_mem _ rfl))))
    · exact (Sum.not_inr_le_inl (hz (Set.mem_insert _ _))).elim
  · rcases z with d | d
    · exact Sum.inl_le_inl_iff.mpr (sup_le
        (Sum.inl_le_inl_iff.mp (hz (Set.mem_insert _ _)))
        (Sum.inl_le_inl_iff.mp (hz (Set.mem_insert_of_mem _ rfl))))
    · exact (Sum.not_inl_le_inr (hz (Set.mem_insert _ _))).elim

private lemma sum_isGLB_isLUB_inr {P Q : Type*} [PartialOrder P] [Lattice Q] (a b : Q) :
    IsGLB ({Sum.inr a, Sum.inr b} : Set (P ⊕ Q)) (Sum.inr (a ⊓ b)) ∧
      IsLUB ({Sum.inr a, Sum.inr b} : Set (P ⊕ Q)) (Sum.inr (a ⊔ b)) := by
  refine ⟨⟨by rintro _ (rfl | rfl); exacts [Sum.inr_le_inr_iff.mpr inf_le_left,
      Sum.inr_le_inr_iff.mpr inf_le_right], fun z hz ↦ ?_⟩,
    ⟨by rintro _ (rfl | rfl); exacts [Sum.inr_le_inr_iff.mpr le_sup_left,
      Sum.inr_le_inr_iff.mpr le_sup_right], fun z hz ↦ ?_⟩⟩
  · rcases z with d | d
    · exact (Sum.not_inl_le_inr (hz (Set.mem_insert _ _))).elim
    · exact Sum.inr_le_inr_iff.mpr (le_inf
        (Sum.inr_le_inr_iff.mp (hz (Set.mem_insert _ _)))
        (Sum.inr_le_inr_iff.mp (hz (Set.mem_insert_of_mem _ rfl))))
  · rcases z with d | d
    · exact (Sum.not_inr_le_inl (hz (Set.mem_insert _ _))).elim
    · exact Sum.inr_le_inr_iff.mpr (sup_le
        (Sum.inr_le_inr_iff.mp (hz (Set.mem_insert _ _)))
        (Sum.inr_le_inr_iff.mp (hz (Set.mem_insert_of_mem _ rfl))))

private lemma sum_lattice_bddBelow_pair_isGLB_isLUB {P Q : Type*} [Lattice P] [Lattice Q] :
    ∀ ⦃x y : P ⊕ Q⦄, BddBelow ({x, y} : Set (P ⊕ Q)) →
      (∃ m : P ⊕ Q, IsGLB ({x, y} : Set (P ⊕ Q)) m) ∧
        (∃ j : P ⊕ Q, IsLUB ({x, y} : Set (P ⊕ Q)) j) := by
  rintro (a₁ | a₂) (b₁ | b₂) ⟨c | c, hc⟩
  · exact ⟨⟨_, (sum_isGLB_isLUB_inl a₁ b₁).1⟩, ⟨_, (sum_isGLB_isLUB_inl a₁ b₁).2⟩⟩
  · exact (Sum.not_inr_le_inl (hc (Set.mem_insert _ _))).elim
  · exact (Sum.not_inl_le_inr (hc (Set.mem_insert_of_mem _ rfl))).elim
  · exact (Sum.not_inr_le_inl (hc (Set.mem_insert _ _))).elim
  · exact (Sum.not_inl_le_inr (hc (Set.mem_insert _ _))).elim
  · exact (Sum.not_inr_le_inl (hc (Set.mem_insert_of_mem _ rfl))).elim
  · exact (Sum.not_inl_le_inr (hc (Set.mem_insert _ _))).elim
  · exact ⟨⟨_, (sum_isGLB_isLUB_inr a₂ b₂).1⟩, ⟨_, (sum_isGLB_isLUB_inr a₂ b₂).2⟩⟩

private lemma sum_lattice_finset_bddBelow_isGLB_isLUB {P Q : Type*} [Lattice P] [Lattice Q] :
    ∀ S : Finset (P ⊕ Q), S.Nonempty → BddBelow (S : Set (P ⊕ Q)) →
      (∃ m : P ⊕ Q, IsGLB (S : Set (P ⊕ Q)) m) ∧
        (∃ j : P ⊕ Q, IsLUB (S : Set (P ⊕ Q)) j) :=
  forall_finset_bddBelow_isGLB_isLUB_iff_pair.mpr sum_lattice_bddBelow_pair_isGLB_isLUB

private lemma not_compatible_lattice_sum {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    [Nonempty P] [Nonempty Q] :
    ¬ Nonempty {L : Lattice (P ⊕ Q) // L.toPartialOrder = (inferInstance : PartialOrder _)} := by
  intro hLat
  obtain ⟨p⟩ := ‹Nonempty P›
  obtain ⟨q⟩ := ‹Nonempty Q›
  obtain ⟨m, hm⟩ := (forall_isGLB_isLUB_iff_nonempty_lattice.mpr hLat (Sum.inl p) (Sum.inr q)).1
  have h1 : m ≤ Sum.inl p := hm.1 (Set.mem_insert _ _)
  have h2 : m ≤ Sum.inr q := hm.1 (Set.mem_insert_of_mem _ rfl)
  rcases m with a | b
  · exact Sum.not_inl_le_inr h2
  · exact Sum.not_inr_le_inl h1

/-- Joint intended-domain inhabitation on the 6-element alphabet `(Bool × Bool) ⊕ Bool` (disjoint
union of the 4-element diamond lattice and a 2-element chain): `(Bool × Bool) ⊕ Bool` is nontrivial
and well-founded, every nonempty bounded-below `Finset` has both a meet and a join, principal lower
sets have finitely generated intersections, every compatible pair is bounded above,
`IsConditionalLattice` holds, all MacNeille closed lower sets of
`FreeOrderedMonoid ((Bool × Bool) ⊕ Bool)` consist of `Set.univ` and nonempty finitely generated
lower sets, and MacNeille closed upper sets are characterized by the four syntactic rules. -/
theorem diamondSumBool_standing_hypotheses :
    Nontrivial ((Bool × Bool) ⊕ Bool) ∧
      WellFoundedLT ((Bool × Bool) ⊕ Bool) ∧
      IsConditionalLattice ((Bool × Bool) ⊕ Bool) ∧
      (∀ α β : (Bool × Bool) ⊕ Bool, IsFGLowerSet (Set.Iic α ∩ Set.Iic β)) ∧
      (∀ ⦃α β : (Bool × Bool) ⊕ Bool⦄,
        AreCompatible α β → BddAbove ({α, β} : Set ((Bool × Bool) ⊕ Bool))) ∧
      (∀ S : Finset ((Bool × Bool) ⊕ Bool),
        S.Nonempty → BddBelow (S : Set ((Bool × Bool) ⊕ Bool)) →
          (∃ m : (Bool × Bool) ⊕ Bool, IsGLB (S : Set ((Bool × Bool) ⊕ Bool)) m) ∧
            (∃ j : (Bool × Bool) ⊕ Bool, IsLUB (S : Set ((Bool × Bool) ⊕ Bool)) j)) ∧
      (∀ W : Set (FreeOrderedMonoid ((Bool × Bool) ⊕ Bool)),
        Order.IsNormalCut W ↔ W = Set.univ ∨ IsNonemptyFGLowerSet W) ∧
      (∀ Z : Set (FreeOrderedMonoid ((Bool × Bool) ⊕ Bool)),
        IsMacNeilleClosedUpper Z ↔ IsUpperSet Z ∧ IsSyntacticallyStable Z) := by
  have hwf : WellFoundedLT ((Bool × Bool) ⊕ Bool) := Finite.to_wellFoundedLT
  have hFin := sum_lattice_finset_bddBelow_isGLB_isLUB (P := Bool × Bool) (Q := Bool)
  obtain ⟨hMeet, hUpper⟩ := isConditionalMeetSemilattice_and_bddAbove_of_finset_hyp hFin
  have hCL : IsConditionalLattice ((Bool × Bool) ⊕ Bool) := by
    refine isConditionalLattice_iff.mpr ⟨hMeet, ?_⟩
    rintro (a₁ | a₂) (b₁ | b₂) ⟨u | u, hu⟩
    · exact ⟨_, (sum_isGLB_isLUB_inl a₁ b₁).2⟩
    · exact (Sum.not_inl_le_inr (hu (Set.mem_insert _ _))).elim
    · exact (Sum.not_inr_le_inl (hu (Set.mem_insert_of_mem _ rfl))).elim
    · exact (Sum.not_inl_le_inr (hu (Set.mem_insert _ _))).elim
    · exact (Sum.not_inr_le_inl (hu (Set.mem_insert _ _))).elim
    · exact (Sum.not_inl_le_inr (hu (Set.mem_insert_of_mem _ rfl))).elim
    · exact (Sum.not_inr_le_inl (hu (Set.mem_insert _ _))).elim
    · exact ⟨_, (sum_isGLB_isLUB_inr a₂ b₂).2⟩
  have hInter : ∀ α β : (Bool × Bool) ⊕ Bool, IsFGLowerSet (Set.Iic α ∩ Set.Iic β) := by
    intro α β
    by_cases hbdd : BddBelow ({α, β} : Set ((Bool × Bool) ⊕ Bool))
    · obtain ⟨m, hm⟩ := isConditionalMeetSemilattice_iff.mp hMeet hbdd
      refine isFGLowerSet_iff.mpr ⟨{m}, ?_⟩
      ext x
      simp only [Finset.coe_singleton, SetLike.mem_coe, mem_lowerClosure, Set.mem_singleton_iff,
        exists_eq_left, Set.mem_inter_iff, Set.mem_Iic]
      exact ⟨fun hx ↦ ⟨hx.trans (hm.1 (Set.mem_insert α {β})),
          hx.trans (hm.1 (Set.mem_insert_of_mem α rfl))⟩,
        fun ⟨hxα, hxβ⟩ ↦ hm.2 fun w hw ↦ by rcases hw with rfl | rfl <;> assumption⟩
    · refine isFGLowerSet_iff.mpr ⟨∅, ?_⟩
      ext x
      simp only [Finset.coe_empty, lowerClosure_empty, LowerSet.coe_bot, Set.mem_empty_iff_false,
        Set.mem_inter_iff, Set.mem_Iic, false_iff, not_and]
      intro hxα hxβ
      exact hbdd ⟨x, fun w hw ↦ by rcases hw with rfl | rfl <;> assumption⟩
  have hCompat : ∀ ⦃α β : (Bool × Bool) ⊕ Bool⦄,
      AreCompatible α β → BddAbove ({α, β} : Set ((Bool × Bool) ⊕ Bool)) :=
    fun _ _ h ↦ hUpper (areCompatible_iff.mp h)
  have hLowerChar :
      ∀ W : Set (FreeOrderedMonoid ((Bool × Bool) ⊕ Bool)),
        Order.IsNormalCut W ↔ W = Set.univ ∨ IsNonemptyFGLowerSet W :=
    (closedLower_characterization_iff.mpr
      ⟨hwf, fun α β _ hcomp ↦ ⟨hCompat hcomp, hInter α β⟩⟩).2
  exact ⟨inferInstance, hwf, hCL, hInter, hCompat, hFin, hLowerChar,
    isMacNeilleClosedUpper_iff_isSyntacticallyStable hMeet hUpper⟩

/-- The 6-element alphabet `(Bool × Bool) ⊕ Bool` belongs to none of the five special poset classes:
it is neither a lattice, nor a dual forest, nor a disjoint union of chains, nor a chain, nor an
antichain. -/
theorem diamondSumBool_not_special_classes :
    ¬ Nonempty
        {L : Lattice ((Bool × Bool) ⊕ Bool) //
          L.toPartialOrder = (inferInstance : PartialOrder _)} ∧
      ¬ Order.IsDualForestPoset ((Bool × Bool) ⊕ Bool) ∧
      ¬ IsDisjointUnionOfChains ((Bool × Bool) ⊕ Bool) ∧
      ¬ Std.Total (· ≤ · : (Bool × Bool) ⊕ Bool → (Bool × Bool) ⊕ Bool → Prop) ∧
      ¬ IsAntichain (· ≤ ·) (Set.univ : Set ((Bool × Bool) ⊕ Bool)) := by
  have hnLat := not_compatible_lattice_sum (P := Bool × Bool) (Q := Bool)
  have hnDF : ¬ Order.IsDualForestPoset ((Bool × Bool) ⊕ Bool) := by
    rw [Order.isDualForestPoset_sum_iff]
    exact fun h ↦ Order.not_isDualForestPoset_bool_prod_bool h.1
  have hnDUC : ¬ IsDisjointUnionOfChains ((Bool × Bool) ⊕ Bool) := by
    rw [isDisjointUnionOfChains_iff]
    exact fun h ↦ hnDF h.2
  have hnTot : ¬ Std.Total (· ≤ · : (Bool × Bool) ⊕ Bool → (Bool × Bool) ⊕ Bool → Prop) := by
    intro hTot
    rcases hTot.total (Sum.inl (false, false)) (Sum.inr false) with h | h
    · exact Sum.not_inl_le_inr h
    · exact Sum.not_inr_le_inl h
  have hnAnti : ¬ IsAntichain (· ≤ ·) (Set.univ : Set ((Bool × Bool) ⊕ Bool)) := by
    intro hAnti
    exact hAnti trivial trivial (by decide : (Sum.inr false : (Bool × Bool) ⊕ Bool) ≠ Sum.inr true)
      (Sum.inr_le_inr_iff.mpr (Bool.false_le true))
  exact ⟨hnLat, hnDF, hnDUC, hnTot, hnAnti⟩

/-- Complete irredundancy of the four syntactic rules on `FreeOrderedMonoid ((Bool × Bool) ⊕ Bool)`:
the four syntactic rules together characterize MacNeille closed upper sets, whereas omitting any
single one of `IsCancellationStable`, `IsReductionStable`, `IsPermutationStable`, or `IsMeetStable`
fails to characterize MacNeille closed upper sets. -/
theorem diamondSumBool_complete_rule_irredundancy :
    (∀ Z : Set (FreeOrderedMonoid ((Bool × Bool) ⊕ Bool)),
      IsMacNeilleClosedUpper Z ↔ IsUpperSet Z ∧ IsSyntacticallyStable Z) ∧
    ¬ (∀ Z : Set (FreeOrderedMonoid ((Bool × Bool) ⊕ Bool)),
      IsMacNeilleClosedUpper Z ↔
        IsUpperSet Z ∧ IsReductionStable Z ∧ IsPermutationStable Z ∧ IsMeetStable Z) ∧
    ¬ (∀ Z : Set (FreeOrderedMonoid ((Bool × Bool) ⊕ Bool)),
      IsMacNeilleClosedUpper Z ↔
        IsUpperSet Z ∧ IsCancellationStable Z ∧ IsPermutationStable Z ∧ IsMeetStable Z) ∧
    ¬ (∀ Z : Set (FreeOrderedMonoid ((Bool × Bool) ⊕ Bool)),
      IsMacNeilleClosedUpper Z ↔
        IsUpperSet Z ∧ IsCancellationStable Z ∧ IsReductionStable Z ∧ IsMeetStable Z) ∧
    ¬ (∀ Z : Set (FreeOrderedMonoid ((Bool × Bool) ⊕ Bool)),
      IsMacNeilleClosedUpper Z ↔
        IsUpperSet Z ∧ IsCancellationStable Z ∧ IsReductionStable Z ∧ IsPermutationStable Z) := by
  let _ : WellFoundedLT ((Bool × Bool) ⊕ Bool) := Finite.to_wellFoundedLT
  have hFin := sum_lattice_finset_bddBelow_isGLB_isLUB (P := Bool × Bool) (Q := Bool)
  obtain ⟨hnLat, hnDF, _, _, _⟩ := diamondSumBool_not_special_classes
  have hFull := diamondSumBool_standing_hypotheses.2.2.2.2.2.2.2
  have hnNoCancel :
      ¬ (∀ Z : Set (FreeOrderedMonoid ((Bool × Bool) ⊕ Bool)),
        IsMacNeilleClosedUpper Z ↔
          IsUpperSet Z ∧ IsReductionStable Z ∧ IsPermutationStable Z ∧ IsMeetStable Z) :=
    fun h ↦ hnLat ((nonempty_lattice_iff_closedUpper_reduction_permutation_meet hFin).mpr h)
  have hnNoMeet :
      ¬ (∀ Z : Set (FreeOrderedMonoid ((Bool × Bool) ⊕ Bool)),
        IsMacNeilleClosedUpper Z ↔
          IsUpperSet Z ∧ IsCancellationStable Z ∧ IsReductionStable Z ∧ IsPermutationStable Z) :=
    fun h ↦ hnDF
      ((isDualForestPoset_iff_closedUpper_cancellation_reduction_permutation hFin).mpr h)
  have hnNoRed :
      ¬ (∀ Z : Set (FreeOrderedMonoid ((Bool × Bool) ⊕ Bool)),
        IsMacNeilleClosedUpper Z ↔
          IsUpperSet Z ∧ IsCancellationStable Z ∧ IsPermutationStable Z ∧ IsMeetStable Z) := by
    intro hChar
    let α : (Bool × Bool) ⊕ Bool := Sum.inr false
    let β : (Bool × Bool) ⊕ Bool := Sum.inr true
    have hαβ : α < β :=
      lt_of_le_of_ne (Sum.inr_le_inr_iff.mpr (Bool.false_le true)) (by decide)
    obtain ⟨hU, hC, hnClosed⟩ := upperClosure_sq_lt_properties hαβ
    let Z : Set (FreeOrderedMonoid ((Bool × Bool) ⊕ Bool)) :=
      (upperClosure ({of α * of α, of β} : Set _) : Set _)
    have hmemZ : ∀ {w : FreeOrderedMonoid ((Bool × Bool) ⊕ Bool)},
        w ∈ Z ↔ of α * of α ≤ w ∨ of β ≤ w := by
      intro w
      simp only [Z, SetLike.mem_coe, mem_upperClosure, Set.mem_insert_iff, Set.mem_singleton_iff,
        exists_eq_or_imp, exists_eq_left]
    have hinl_drop : ∀ {b : Bool × Bool} {y z : FreeOrderedMonoid ((Bool × Bool) ⊕ Bool)},
        y * of (Sum.inl b) * z ∈ Z → y * z ∈ Z := by
      intro b y z hmem
      rcases hmemZ.mp hmem with hαα | hβw
      · rcases of_mul_of_le_mul_of_mul_cases hαα with h_yz | ⟨hα_inl, _⟩ | ⟨_, hα_inl⟩
        · exact hmemZ.mpr (Or.inl h_yz)
        · exact (Sum.not_inr_le_inl hα_inl).elim
        · exact (Sum.not_inr_le_inl hα_inl).elim
      · rcases of_le_mul_of_mul_iff.mp hβw with hβ_inl | hβ_yz
        · exact (Sum.not_inr_le_inl hβ_inl).elim
        · exact hmemZ.mpr (Or.inr hβ_yz)
    have h_inc_inl : ∀ {δ₁ δ₂ : (Bool × Bool) ⊕ Bool},
        AreIncomparable δ₁ δ₂ →
          (BddAbove ({δ₁, δ₂} : Set _) ∨ BddBelow ({δ₁, δ₂} : Set _)) →
          ∃ b₁ b₂ : Bool × Bool, δ₁ = Sum.inl b₁ ∧ δ₂ = Sum.inl b₂ := by
      rintro (b₁ | r₁) (b₂ | r₂) hinc hbound
      · exact ⟨b₁, b₂, rfl, rfl⟩
      · rcases hbound with ⟨c | c, hc⟩ | ⟨c | c, hc⟩
        · exact (Sum.not_inr_le_inl (hc (Set.mem_insert_of_mem _ rfl))).elim
        · exact (Sum.not_inl_le_inr (hc (Set.mem_insert _ _))).elim
        · exact (Sum.not_inl_le_inr (hc (Set.mem_insert_of_mem _ rfl))).elim
        · exact (Sum.not_inr_le_inl (hc (Set.mem_insert _ _))).elim
      · rcases hbound with ⟨c | c, hc⟩ | ⟨c | c, hc⟩
        · exact (Sum.not_inr_le_inl (hc (Set.mem_insert _ _))).elim
        · exact (Sum.not_inl_le_inr (hc (Set.mem_insert_of_mem _ rfl))).elim
        · exact (Sum.not_inl_le_inr (hc (Set.mem_insert _ _))).elim
        · exact (Sum.not_inr_le_inl (hc (Set.mem_insert_of_mem _ rfl))).elim
      · obtain ⟨hn1, hn2⟩ := areIncomparable_iff.mp hinc
        exact ((le_total r₁ r₂).elim
          (fun h ↦ hn1 (Sum.inr_le_inr_iff.mpr h))
          (fun h ↦ hn2 (Sum.inr_le_inr_iff.mpr h))).elim
    have hP : IsPermutationStable Z := by
      rw [isPermutationStable_iff]
      intro y z δ₁ δ₂ γ hinc hδ₁γ hδ₂γ h₁ _
      obtain ⟨b₁, b₂, rfl, rfl⟩ :=
        h_inc_inl hinc (Or.inl ⟨γ, fun x hx ↦ by rcases hx with rfl | rfl <;> assumption⟩)
      have hyz : y * z ∈ Z :=
        hinl_drop (hinl_drop (y := y * of (Sum.inl b₁)) (by simpa only [mul_assoc] using h₁))
      have hle : y * z ≤ y * of (Sum.inl b₂) * of (Sum.inl b₁) * z :=
        FreeOrderedMonoid.mul_le_mul'
          ((le_mul_right y _).trans (le_mul_right _ _)) le_rfl
      exact hU hle hyz
    have hM : IsMeetStable Z := by
      rw [isMeetStable_iff]
      intro y z δ₁ δ₂ m hinc hm h₁ _
      obtain ⟨b₁, _, rfl, _⟩ := h_inc_inl hinc (Or.inr ⟨m, hm.1⟩)
      have hyz : y * z ∈ Z := hinl_drop h₁
      exact hU (FreeOrderedMonoid.mul_le_mul' (le_mul_right y (of m)) le_rfl) hyz
    exact hnClosed ((hChar Z).mpr ⟨hU, hC, hP, hM⟩)
  have hnNoPerm :
      ¬ (∀ Z : Set (FreeOrderedMonoid ((Bool × Bool) ⊕ Bool)),
        IsMacNeilleClosedUpper Z ↔
          IsUpperSet Z ∧ IsCancellationStable Z ∧ IsReductionStable Z ∧ IsMeetStable Z) := by
    intro hChar
    let α : (Bool × Bool) ⊕ Bool := Sum.inl (true, false)
    let β : (Bool × Bool) ⊕ Bool := Sum.inl (false, true)
    let γ₀ : (Bool × Bool) ⊕ Bool := Sum.inl (true, true)
    have hinc : AreIncomparable α β :=
      areIncomparable_iff.mpr
        ⟨fun h ↦ absurd (Sum.inl_le_inl_iff.mp h) (by decide),
         fun h ↦ absurd (Sum.inl_le_inl_iff.mp h) (by decide)⟩
    have hlub : IsLUB ({α, β} : Set ((Bool × Bool) ⊕ Bool)) γ₀ := by
      refine ⟨fun x hx ↦ ?_, fun u hu ↦ ?_⟩
      · rcases hx with rfl | rfl <;> exact Sum.inl_le_inl_iff.mpr (by decide)
      · have h1 : α ≤ u := hu (Set.mem_insert α {β})
        have h2 : β ≤ u := hu (Set.mem_insert_of_mem α rfl)
        rcases u with ⟨u₁, u₂⟩ | u
        · have h1' : (true, false) ≤ (u₁, u₂) := Sum.inl_le_inl_iff.mp h1
          have h2' : (false, true) ≤ (u₁, u₂) := Sum.inl_le_inl_iff.mp h2
          exact Sum.inl_le_inl_iff.mpr (by revert h1' h2'; rcases u₁ <;> rcases u₂ <;> decide)
        · exact (Sum.not_inl_le_inr h1).elim
    obtain ⟨hU, hC, hR, hnClosed⟩ := upperClosure_gamma_mul_properties hinc hlub
    let Z : Set (FreeOrderedMonoid ((Bool × Bool) ⊕ Bool)) :=
      (upperClosure ({of γ₀, of α * of β} : Set _) : Set _)
    have hmemZ : ∀ {w : FreeOrderedMonoid ((Bool × Bool) ⊕ Bool)},
        w ∈ Z ↔ of γ₀ ≤ w ∨ of α * of β ≤ w := by
      intro w
      simp only [Z, SetLike.mem_coe, mem_upperClosure, Set.mem_insert_iff, Set.mem_singleton_iff,
        exists_eq_or_imp, exists_eq_left]
    have hM : IsMeetStable Z := by
      rw [isMeetStable_iff]
      intro y z δ₁ δ₂ m hinc_δ hm h₁ h₂
      have hcases : (δ₁ = α ∧ δ₂ = β) ∨ (δ₁ = β ∧ δ₂ = α) := by
        obtain ⟨hn1, hn2⟩ := areIncomparable_iff.mp hinc_δ
        have hm1 : m ≤ δ₁ := hm.1 (Set.mem_insert _ _)
        have hm2 : m ≤ δ₂ := hm.1 (Set.mem_insert_of_mem _ rfl)
        rcases m with ⟨m₁, m₂⟩ | m
        · rcases δ₁ with ⟨a₁, a₂⟩ | r₁
          · rcases δ₂ with ⟨b₁, b₂⟩ | r₂
            · have hn1' : ¬ (a₁, a₂) ≤ (b₁, b₂) := fun h ↦ hn1 (Sum.inl_le_inl_iff.mpr h)
              have hn2' : ¬ (b₁, b₂) ≤ (a₁, a₂) := fun h ↦ hn2 (Sum.inl_le_inl_iff.mpr h)
              have heq :
                  ((a₁, a₂) = (true, false) ∧ (b₁, b₂) = (false, true)) ∨
                    ((a₁, a₂) = (false, true) ∧ (b₁, b₂) = (true, false)) := by
                revert hn1' hn2'
                rcases a₁ <;> rcases a₂ <;> rcases b₁ <;> rcases b₂ <;> decide
              rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
              · exact Or.inl ⟨congrArg Sum.inl ha, congrArg Sum.inl hb⟩
              · exact Or.inr ⟨congrArg Sum.inl ha, congrArg Sum.inl hb⟩
            · exact (Sum.not_inl_le_inr hm2).elim
          · exact (Sum.not_inl_le_inr hm1).elim
        · rcases δ₁ with _ | r₁
          · exact (Sum.not_inr_le_inl hm1).elim
          · rcases δ₂ with _ | r₂
            · exact (Sum.not_inr_le_inl hm2).elim
            · exact ((le_total r₁ r₂).elim
                (fun h ↦ hn1 (Sum.inr_le_inr_iff.mpr h))
                (fun h ↦ hn2 (Sum.inr_le_inr_iff.mpr h))).elim
      have hyz_of_ab : y * of α * z ∈ Z → y * of β * z ∈ Z → y * z ∈ Z := by
        intro hα_mem hβ_mem
        by_contra hnot
        have hβz : of β ≤ z := by
          rcases hmemZ.mp hα_mem with hγ | hαβ_le
          · rcases of_le_mul_of_mul_iff.mp hγ with hγα | hγ_yz
            · exact absurd (Sum.inl_le_inl_iff.mp hγα) (by decide)
            · exact (hnot (hmemZ.mpr (Or.inl hγ_yz))).elim
          · rcases of_mul_of_le_mul_of_mul_cases hαβ_le with h_yz | ⟨_, hβz⟩ | ⟨_, hβα⟩
            · exact (hnot (hmemZ.mpr (Or.inr h_yz))).elim
            · exact hβz
            · exact absurd (Sum.inl_le_inl_iff.mp hβα) (by decide)
        have hαy : of α ≤ y := by
          rcases hmemZ.mp hβ_mem with hγ | hαβ_le
          · rcases of_le_mul_of_mul_iff.mp hγ with hγβ | hγ_yz
            · exact absurd (Sum.inl_le_inl_iff.mp hγβ) (by decide)
            · exact (hnot (hmemZ.mpr (Or.inl hγ_yz))).elim
          · rcases of_mul_of_le_mul_of_mul_cases hαβ_le with h_yz | ⟨hαβ_c, _⟩ | ⟨hαy, _⟩
            · exact (hnot (hmemZ.mpr (Or.inr h_yz))).elim
            · exact absurd (Sum.inl_le_inl_iff.mp hαβ_c) (by decide)
            · exact hαy
        exact hnot (hmemZ.mpr (Or.inr (FreeOrderedMonoid.mul_le_mul' hαy hβz)))
      have hyz : y * z ∈ Z := by
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hyz_of_ab h₁ h₂
        · exact hyz_of_ab h₂ h₁
      exact hU (FreeOrderedMonoid.mul_le_mul' (le_mul_right y (of m)) le_rfl) hyz
    exact hnClosed ((hChar Z).mpr ⟨hU, hC, hR, hM⟩)
  exact ⟨hFull, hnNoCancel, hnNoRed, hnNoPerm, hnNoMeet⟩

/-- Concrete witness for branch `(a)` separated from `(b)`: `Bool × Bool` is a finite well-founded
lattice (so closed upper sets are characterized by reduction, permutation, and meet), yet is not a
dual forest (so omitting meet fails). -/
theorem boolProdBool_lattice_not_dualForest :
    Nonempty
        {L : Lattice (Bool × Bool) // L.toPartialOrder = (inferInstance : PartialOrder _)} ∧
      ¬ Order.IsDualForestPoset (Bool × Bool) ∧
      (∀ Z : Set (FreeOrderedMonoid (Bool × Bool)),
        IsMacNeilleClosedUpper Z ↔
          IsUpperSet Z ∧ IsReductionStable Z ∧ IsPermutationStable Z ∧ IsMeetStable Z) ∧
      ¬ (∀ Z : Set (FreeOrderedMonoid (Bool × Bool)),
        IsMacNeilleClosedUpper Z ↔
          IsUpperSet Z ∧ IsCancellationStable Z ∧ IsReductionStable Z ∧ IsPermutationStable Z) := by
  let _ : WellFoundedLT (Bool × Bool) := Finite.to_wellFoundedLT
  have hLat :
      Nonempty {L : Lattice (Bool × Bool) // L.toPartialOrder = (inferInstance : PartialOrder _)} :=
    ⟨⟨inferInstance, rfl⟩⟩
  have hFin : ∀ S : Finset (Bool × Bool), S.Nonempty → BddBelow (S : Set (Bool × Bool)) →
      (∃ m : Bool × Bool, IsGLB (S : Set (Bool × Bool)) m) ∧
        (∃ j : Bool × Bool, IsLUB (S : Set (Bool × Bool)) j) :=
    forall_finset_bddBelow_isGLB_isLUB_iff_pair.mpr fun a b _ ↦
      forall_isGLB_isLUB_iff_nonempty_lattice.mpr hLat a b
  have hnDF : ¬ Order.IsDualForestPoset (Bool × Bool) := Order.not_isDualForestPoset_bool_prod_bool
  exact ⟨hLat, hnDF,
    (nonempty_lattice_iff_closedUpper_reduction_permutation_meet hFin).mp hLat,
    fun h ↦ hnDF
      ((isDualForestPoset_iff_closedUpper_cancellation_reduction_permutation hFin).mpr h)⟩

/-- Concrete witness for branch `(b)` separated from `(a)` and `(c)`: the inverted-$\vee$ poset
`ThreeLetterVPosetᵒᵈ` is a well-founded dual forest satisfying bounded-below finite meets and joins
(so closed upper sets are characterized by cancellation, reduction, and permutation), yet is neither
a lattice nor a disjoint union of chains. -/
theorem dualThreeLetterVPoset_dualForest_not_lattice_not_disjointChains :
    Order.IsDualForestPoset ThreeLetterVPosetᵒᵈ ∧
      ¬ Nonempty
        {L : Lattice ThreeLetterVPosetᵒᵈ // L.toPartialOrder = (inferInstance : PartialOrder _)} ∧
      ¬ IsDisjointUnionOfChains ThreeLetterVPosetᵒᵈ ∧
      (∀ Z : Set (FreeOrderedMonoid ThreeLetterVPosetᵒᵈ),
        IsMacNeilleClosedUpper Z ↔
          IsUpperSet Z ∧ IsCancellationStable Z ∧ IsReductionStable Z ∧ IsPermutationStable Z) ∧
      ¬ (∀ Z : Set (FreeOrderedMonoid ThreeLetterVPosetᵒᵈ),
        IsMacNeilleClosedUpper Z ↔
          IsUpperSet Z ∧ IsCancellationStable Z ∧ IsReductionStable Z) := by
  let _ : WellFoundedLT ThreeLetterVPosetᵒᵈ := Finite.to_wellFoundedLT
  have hF_V : Order.IsForestPoset ThreeLetterVPoset := by
    rw [Order.isForestPoset_iff]
    rintro (_ | _ | _) (_ | _ | _) (_ | _ | _) h1 h2 <;>
      first | exact Or.inl (by decide) | exact Or.inr (by decide) |
        exact absurd h1 (by decide) | exact absurd h2 (by decide)
  have hDF : Order.IsDualForestPoset ThreeLetterVPosetᵒᵈ := hF_V.orderDual
  have hFin := forall_finset_bddBelow_isGLB_isLUB_of_isDualForestPoset hDF
  have hnLat :
      ¬ Nonempty
        {L : Lattice ThreeLetterVPosetᵒᵈ //
          L.toPartialOrder = (inferInstance : PartialOrder _)} := by
    intro hLat
    obtain ⟨m, hm⟩ := (forall_isGLB_isLUB_iff_nonempty_lattice.mpr hLat
      (OrderDual.toDual ThreeLetterVPoset.lam) (OrderDual.toDual ThreeLetterVPoset.mu)).1
    have h1 : ThreeLetterVPoset.lam ≤ OrderDual.ofDual m := hm.1 (Set.mem_insert _ _)
    have h2 : ThreeLetterVPoset.mu ≤ OrderDual.ofDual m := hm.1 (Set.mem_insert_of_mem _ rfl)
    exact ThreeLetterVPoset.not_bddAbove_lam_mu
      ⟨OrderDual.ofDual m, fun x hx ↦ by rcases hx with rfl | rfl <;> assumption⟩
  have hnDUC : ¬ IsDisjointUnionOfChains ThreeLetterVPosetᵒᵈ := by
    rw [isDisjointUnionOfChains_iff, Order.isForestPoset_orderDual_iff]
    rintro ⟨hDF_V, _⟩
    rcases Order.isDualForestPoset_iff.mp hDF_V ThreeLetterVPoset.nu_lt_lam.le
        ThreeLetterVPoset.nu_lt_mu.le with h | h
    · exact ThreeLetterVPoset.areIncomparable_lam_mu.1 h
    · exact ThreeLetterVPoset.areIncomparable_lam_mu.2 h
  exact ⟨hDF, hnLat, hnDUC,
    (isDualForestPoset_iff_closedUpper_cancellation_reduction_permutation hFin).mp hDF,
    fun h ↦ hnDUC ((isDisjointUnionOfChains_iff_closedUpper_cancellation_reduction hFin).mpr h)⟩

/-- Concrete witness for branch `(c)` separated from `(a)`, `(d)`, and `(e)`: `Bool ⊕ Bool` is a
disjoint union of two 2-element chains (so closed upper sets are characterized by cancellation and
reduction), yet is neither a lattice, nor a chain, nor an antichain. -/
theorem boolSumBool_disjointChains_not_lattice_not_chain_not_antichain :
    IsDisjointUnionOfChains (Bool ⊕ Bool) ∧
      ¬ Nonempty
        {L : Lattice (Bool ⊕ Bool) // L.toPartialOrder = (inferInstance : PartialOrder _)} ∧
      ¬ Std.Total (· ≤ · : Bool ⊕ Bool → Bool ⊕ Bool → Prop) ∧
      ¬ IsAntichain (· ≤ ·) (Set.univ : Set (Bool ⊕ Bool)) ∧
      (∀ Z : Set (FreeOrderedMonoid (Bool ⊕ Bool)),
        IsMacNeilleClosedUpper Z ↔
          IsUpperSet Z ∧ IsCancellationStable Z ∧ IsReductionStable Z) ∧
      ¬ (∀ Z : Set (FreeOrderedMonoid (Bool ⊕ Bool)),
        IsMacNeilleClosedUpper Z ↔ IsUpperSet Z ∧ IsReductionStable Z) ∧
      ¬ (∀ Z : Set (FreeOrderedMonoid (Bool ⊕ Bool)),
        IsMacNeilleClosedUpper Z ↔ IsUpperSet Z ∧ IsCancellationStable Z) := by
  let _ : WellFoundedLT (Bool ⊕ Bool) := Finite.to_wellFoundedLT
  have hDF : Order.IsDualForestPoset (Bool ⊕ Bool) :=
    (Order.IsDualForestPoset.of_linearOrder Bool).sum (Order.IsDualForestPoset.of_linearOrder Bool)
  have hDUC : IsDisjointUnionOfChains (Bool ⊕ Bool) :=
    isDisjointUnionOfChains_iff.mpr
      ⟨(Order.IsForestPoset.of_linearOrder Bool).sum (Order.IsForestPoset.of_linearOrder Bool), hDF⟩
  have hFin := forall_finset_bddBelow_isGLB_isLUB_of_isDualForestPoset hDF
  have hnLat := not_compatible_lattice_sum (P := Bool) (Q := Bool)
  have hnTot : ¬ Std.Total (· ≤ · : Bool ⊕ Bool → Bool ⊕ Bool → Prop) := by
    intro hTot
    rcases hTot.total (Sum.inl false) (Sum.inr false) with h | h
    · exact Sum.not_inl_le_inr h
    · exact Sum.not_inr_le_inl h
  have hnAnti : ¬ IsAntichain (· ≤ ·) (Set.univ : Set (Bool ⊕ Bool)) := by
    intro hAnti
    exact hAnti trivial trivial (by decide : (Sum.inl false : Bool ⊕ Bool) ≠ Sum.inl true)
      (Sum.inl_le_inl_iff.mpr (Bool.false_le true))
  exact ⟨hDUC, hnLat, hnTot, hnAnti,
    (isDisjointUnionOfChains_iff_closedUpper_cancellation_reduction hFin).mp hDUC,
    fun h ↦ hnTot ((total_le_iff_closedUpper_reduction hFin).mpr h),
    fun h ↦ hnAnti ((isAntichain_univ_iff_closedUpper_cancellation hFin).mpr h)⟩

/-- Concrete infinite witness for branch `(d)` separated from `(e)`: the infinite well-ordered chain
`ℕ` characterizes MacNeille closed upper sets of `FreeOrderedMonoid ℕ` by the reduction rule alone,
while the cancellation rule alone does not suffice. -/
theorem nat_chain_infinite_not_antichain :
    Infinite ℕ ∧
      Std.Total (· ≤ · : ℕ → ℕ → Prop) ∧
      ¬ IsAntichain (· ≤ ·) (Set.univ : Set ℕ) ∧
      (∀ Z : Set (FreeOrderedMonoid ℕ),
        IsMacNeilleClosedUpper Z ↔ IsUpperSet Z ∧ IsReductionStable Z) ∧
      ¬ (∀ Z : Set (FreeOrderedMonoid ℕ),
        IsMacNeilleClosedUpper Z ↔ IsUpperSet Z ∧ IsCancellationStable Z) := by
  have hFin :=
    forall_finset_bddBelow_isGLB_isLUB_of_isDualForestPoset
      (Order.IsDualForestPoset.of_linearOrder ℕ)
  have hTot : Std.Total (· ≤ · : ℕ → ℕ → Prop) := ⟨le_total⟩
  have hnAnti : ¬ IsAntichain (· ≤ ·) (Set.univ : Set ℕ) := fun h ↦
    h trivial trivial (by decide : (0 : ℕ) ≠ 1) (Nat.zero_le 1)
  exact ⟨inferInstance, hTot, hnAnti,
    (total_le_iff_closedUpper_reduction hFin).mp hTot,
    fun h ↦ hnAnti ((isAntichain_univ_iff_closedUpper_cancellation hFin).mpr h)⟩

/-- Concrete infinite non-WQO witness for branch `(e)`: on the countably infinite discrete antichain
`Order.DiscreteAntichain ℕ`, `WellQuasiOrderedLE` fails yet `WellFoundedLT` holds and MacNeille
closed upper sets of `FreeOrderedMonoid (Order.DiscreteAntichain ℕ)` are characterized by the
cancellation rule alone. -/
theorem discreteAntichain_nat_infinite_not_wqo_cancellation :
    Infinite (Order.DiscreteAntichain ℕ) ∧
      ¬ WellQuasiOrderedLE (Order.DiscreteAntichain ℕ) ∧
      IsAntichain (· ≤ ·) (Set.univ : Set (Order.DiscreteAntichain ℕ)) ∧
      (∀ Z : Set (FreeOrderedMonoid (Order.DiscreteAntichain ℕ)),
        IsMacNeilleClosedUpper Z ↔ IsUpperSet Z ∧ IsCancellationStable Z) := by
  have hDF : Order.IsDualForestPoset (Order.DiscreteAntichain ℕ) := by
    rw [Order.isDualForestPoset_iff]
    intro x y y' hxy hxy'
    rw [Order.DiscreteAntichain.le_iff_eq] at hxy hxy' ⊢
    exact Or.inl (hxy.symm.trans hxy')
  have hFin := forall_finset_bddBelow_isGLB_isLUB_of_isDualForestPoset hDF
  have hAnti :=
    Order.DiscreteAntichain.isAntichain_subset (Set.univ : Set (Order.DiscreteAntichain ℕ))
  exact ⟨inferInstance, not_wellQuasiOrderedLE_discreteAntichain_nat, hAnti,
    (isAntichain_univ_iff_closedUpper_cancellation hFin).mp hAnti⟩

end SeparationWitnesses

end FreeOrderedMonoid

end Papers.arxiv_1712_08516
