module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hans-Jürgen Bandelt and Maurice Pouzet,
"A syntactic approach to the MacNeille completion of $\Lambda^{\ast}$, the free monoid over an
ordered alphabet $\Lambda$", arXiv:1712.08516 (v2), https://arxiv.org/abs/1712.08516.
Original paper copyright (c) 2017 Hans-Jürgen Bandelt and Maurice Pouzet, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1712_08516.Completion

/-!
# Syntactic Stability Rules for Closed Upper Sets of $\Lambda^{\ast}$

Formalization of the syntactic rule theory in Section 4 (*Closed upper sets*, lines 711–859) of
Hans-Jürgen Bandelt and Maurice Pouzet, *A syntactic approach to the MacNeille completion of
$\Lambda^{\ast}$, the free monoid over an ordered alphabet $\Lambda$* (`arXiv:1712.08516v2`),
establishing:

1. **MacNeille pair closures and stability of closed upper sets**: explicit formulas for the
   MacNeille upper closures $\{\alpha, \beta\}^{\nabla\Delta}$,
   $\{\alpha\alpha, \beta\}^{\nabla\Delta}$, and $\{\alpha\beta, \gamma\}^{\nabla\Delta}$, the
   circumfix closure identity $\{yuz, yvz\}^{\nabla\Delta} = (\uparrow y)\{u,v\}^{\nabla\Delta}
   (\uparrow z)$, and stability of every MacNeille closed upper set under the cancellation,
   reduction, permutation, and meet rules.
2. **Extended syntactic rules and conditional meet-semilattice characterization**: stability of
   MacNeille closed upper sets under the permuto-reduction rule, derivation of strict intermediate
   letter insertion from the reduction rule on upper sets, characterization of greatest lower bounds
   of incomparable letter pairs $\{\alpha, \beta\}$ in $\Lambda^{\ast}$, equivalence between
   existence of meets of incomparable letters in $\Lambda^{\ast}$ and conditional
   meet-semilattice structure on $\Lambda$, and equivalence of the extended meet rule with combined
   cancellation and meet stability.
3. **Equivalence with the compound syntactic rule**: over a conditional meet-semilattice $\Lambda$,
   an upper set in $\Lambda^{\ast}$ is syntactically stable if and only if it satisfies the compound
   rule replacing a word $\alpha_1 \dots \alpha_n$ (with $\beta \not\le \alpha_i$) against $\beta$
   by any duplicate-free enumeration of the maximal elements among the existing meets
   $\alpha_i \wedge \beta$.
4. **Concatenation stability and closure inclusion**: preservation of cancellation, reduction,
   permutation, meet, and full syntactic stability under pointwise multiplication $UV$ of upper
   sets, and the general inclusion $[Y] \subseteq Y^{\nabla\Delta}$ for every subset
   $Y \subseteq \Lambda^{\ast}$.

## Main declarations

- `FreeOrderedMonoid.macNeilleUpperClosure_pair_of_areIncompatible`,
  `FreeOrderedMonoid.macNeilleUpperClosure_pair_of_isGLB`,
  `FreeOrderedMonoid.macNeilleUpperClosure_sq_of_lt`,
  `FreeOrderedMonoid.macNeilleUpperClosure_mul_of_areIncomparable`,
  `FreeOrderedMonoid.macNeilleUpperClosure_mul_eq_upperClosure_of_isLUB`,
  `FreeOrderedMonoid.macNeilleUpperClosure_circumfix_pair`,
  `FreeOrderedMonoid.IsMacNeilleClosedUpper.mul_mem_of_mem_macNeilleUpperClosure_pair`.
- `FreeOrderedMonoid.IsMacNeilleClosedUpper.isCancellationStable`,
  `FreeOrderedMonoid.IsMacNeilleClosedUpper.isReductionStable`,
  `FreeOrderedMonoid.IsMacNeilleClosedUpper.isPermutationStable`,
  `FreeOrderedMonoid.IsMacNeilleClosedUpper.isMeetStable`,
  `FreeOrderedMonoid.IsMacNeilleClosedUpper.isSyntacticallyStable`.
- `FreeOrderedMonoid.IsMacNeilleClosedUpper.isPermutoReductionStable`,
  `FreeOrderedMonoid.mem_of_lt_of_isReductionStable`.
- `FreeOrderedMonoid.isGLB_pair_of_areIncompatible`,
  `FreeOrderedMonoid.isGLB_pair_of_isGLB`,
  `FreeOrderedMonoid.isGLB_pair_iff`,
  `FreeOrderedMonoid.forall_areIncomparable_exists_isGLB_iff_isConditionalMeetSemilattice`,
  `FreeOrderedMonoid.isExtendedMeetStable_iff_isCancellationStable_and_isMeetStable`,
  `FreeOrderedMonoid.IsMacNeilleClosedUpper.isExtendedMeetStable`.
- `FreeOrderedMonoid.isSyntacticallyStable_iff_isCompoundStable`.
- `FreeOrderedMonoid.IsCancellationStable.mul`,
  `FreeOrderedMonoid.IsReductionStable.mul`,
  `FreeOrderedMonoid.IsPermutationStable.mul`,
  `FreeOrderedMonoid.IsMeetStable.mul`,
  `FreeOrderedMonoid.IsSyntacticallyStable.mul`,
  `FreeOrderedMonoid.syntacticClosure_subset_macNeilleUpperClosure`.

## Source correspondence

- `arXiv:1712.08516v2`, Section 4, Lemma 4.1 (lines 726–771):
  `FreeOrderedMonoid.macNeilleUpperClosure_pair_of_areIncompatible`,
  `FreeOrderedMonoid.macNeilleUpperClosure_pair_of_isGLB`,
  `FreeOrderedMonoid.macNeilleUpperClosure_sq_of_lt`,
  `FreeOrderedMonoid.macNeilleUpperClosure_mul_of_areIncomparable`,
  `FreeOrderedMonoid.macNeilleUpperClosure_mul_eq_upperClosure_of_isLUB`,
  `FreeOrderedMonoid.macNeilleUpperClosure_circumfix_pair`,
  `FreeOrderedMonoid.IsMacNeilleClosedUpper.mul_mem_of_mem_macNeilleUpperClosure_pair`,
  `FreeOrderedMonoid.IsMacNeilleClosedUpper.isCancellationStable`,
  `FreeOrderedMonoid.IsMacNeilleClosedUpper.isReductionStable`,
  `FreeOrderedMonoid.IsMacNeilleClosedUpper.isPermutationStable`,
  `FreeOrderedMonoid.IsMacNeilleClosedUpper.isMeetStable`,
  `FreeOrderedMonoid.IsMacNeilleClosedUpper.isSyntacticallyStable`.
- `arXiv:1712.08516v2`, Section 4, permuto-reduction and extended meet remarks (lines 774–794):
  `FreeOrderedMonoid.IsMacNeilleClosedUpper.isPermutoReductionStable`,
  `FreeOrderedMonoid.mem_of_lt_of_isReductionStable`,
  `FreeOrderedMonoid.isGLB_pair_of_areIncompatible`,
  `FreeOrderedMonoid.isGLB_pair_of_isGLB`,
  `FreeOrderedMonoid.isGLB_pair_iff`,
  `FreeOrderedMonoid.forall_areIncomparable_exists_isGLB_iff_isConditionalMeetSemilattice`,
  `FreeOrderedMonoid.isExtendedMeetStable_iff_isCancellationStable_and_isMeetStable`,
  `FreeOrderedMonoid.IsMacNeilleClosedUpper.isExtendedMeetStable`.
- `arXiv:1712.08516v2`, Section 4, Lemma 4.2 (lines 795–832):
  `FreeOrderedMonoid.isSyntacticallyStable_iff_isCompoundStable`.
- `arXiv:1712.08516v2`, Section 4, Lemma 4.3 (lines 836–850):
  `FreeOrderedMonoid.IsCancellationStable.mul`,
  `FreeOrderedMonoid.IsReductionStable.mul`,
  `FreeOrderedMonoid.IsPermutationStable.mul`,
  `FreeOrderedMonoid.IsMeetStable.mul`,
  `FreeOrderedMonoid.IsSyntacticallyStable.mul`.
- `arXiv:1712.08516v2`, Section 4, syntactic closure inclusion (line 858):
  `FreeOrderedMonoid.syntacticClosure_subset_macNeilleUpperClosure`.

-/

@[expose] public section

namespace Papers.arxiv_1712_08516

open scoped Pointwise

namespace FreeOrderedMonoid

/-! ### 1. Pair closures and syntactic stability of MacNeille closed upper sets -/

section AllRules
variable {Λ : Type*} [PartialOrder Λ]

private lemma of_le_of_mul_iff {x c : Λ} {u : FreeOrderedMonoid Λ} :
    of x ≤ of c * u ↔ x ≤ c ∨ of x ≤ u := by
  simp only [of_le_iff, toList_of_mul, List.mem_cons, exists_eq_or_imp]

private lemma mem_upperBounds_pair_iff_of_areIncomparable {α β : Λ}
    (hinc : AreIncomparable α β) {w : FreeOrderedMonoid Λ} :
    w ∈ upperBounds ({of α, of β} : Set (FreeOrderedMonoid Λ)) ↔
      of α * of β ≤ w ∨ of β * of α ≤ w ∨ ∃ δ : Λ, α < δ ∧ β < δ ∧ of δ ≤ w := by
  constructor
  · intro hw
    have hα : of α ≤ w := hw (Set.mem_insert _ _)
    have hβ : of β ≤ w := hw (Set.mem_insert_of_mem _ rfl)
    clear hw
    induction w using FreeOrderedMonoid.inductionOn with
    | one => exact (of_ne_one α (le_one_iff.mp hα)).elim
    | of_mul c u ih =>
      rw [of_le_of_mul_iff] at hα hβ
      obtain ⟨hnαβ, hnβα⟩ := areIncomparable_iff.mp hinc
      rcases hα with hαc | hαu <;> rcases hβ with hβc | hβu
      · have hαc_lt : α < c := lt_of_le_not_ge hαc fun hcα ↦ hnβα (hβc.trans hcα)
        have hβc_lt : β < c := lt_of_le_not_ge hβc fun hcβ ↦ hnαβ (hαc.trans hcβ)
        exact Or.inr (Or.inr ⟨c, hαc_lt, hβc_lt, le_mul_right _ _⟩)
      · exact Or.inl (FreeOrderedMonoid.mul_le_mul' (of_le_of_iff.mpr hαc) hβu)
      · exact Or.inr (Or.inl (FreeOrderedMonoid.mul_le_mul' (of_le_of_iff.mpr hβc) hαu))
      · rcases ih hαu hβu with h₁ | h₂ | ⟨δ, hαδ, hβδ, hδu⟩
        · exact Or.inl (h₁.trans (le_mul_left u (of c)))
        · exact Or.inr (Or.inl (h₂.trans (le_mul_left u (of c))))
        · exact Or.inr (Or.inr ⟨δ, hαδ, hβδ, hδu.trans (le_mul_left u (of c))⟩)
  · rintro (h₁ | h₂ | ⟨δ, hαδ, hβδ, hδw⟩) x hx
    · rcases hx with rfl | rfl
      · exact (le_mul_right (of α) (of β)).trans h₁
      · exact (le_mul_left (of β) (of α)).trans h₁
    · rcases hx with rfl | rfl
      · exact (le_mul_left (of α) (of β)).trans h₂
      · exact (le_mul_right (of β) (of α)).trans h₂
    · rcases hx with rfl | rfl
      · exact (of_le_of_iff.mpr hαδ.le).trans hδw
      · exact (of_le_of_iff.mpr hβδ.le).trans hδw

/-- If `α` and `β` are incompatible in `Λ`, then `{of α, of β}^{\nabla\Delta} = Set.univ` in
`FreeOrderedMonoid Λ`. -/
theorem macNeilleUpperClosure_pair_of_areIncompatible {α β : Λ}
    (h : AreIncompatible α β) :
    macNeilleUpperClosure ({of α, of β} : Set (FreeOrderedMonoid Λ)) = Set.univ := by
  refine Set.eq_univ_of_forall fun w ↦ ?_
  rw [mem_macNeilleUpperClosure_iff]
  intro l hl
  have hlα : l ≤ of α := hl (Set.mem_insert _ _)
  have hlβ : l ≤ of β := hl (Set.mem_insert_of_mem _ rfl)
  rcases le_of_iff.mp hlα with rfl | ⟨c, rfl, hcα⟩
  · exact one_le w
  · have hcβ : c ≤ β := of_le_of_iff.mp hlβ
    refine (areIncompatible_iff.mp h ⟨c, ?_⟩).elim
    rintro d (rfl | rfl)
    · exact hcα
    · exact hcβ

/-- If `m` is the greatest lower bound of `{α, β}` in `Λ`, then
`{of α, of β}^{\nabla\Delta} = Set.Ici (of m)` in `FreeOrderedMonoid Λ`. -/
theorem macNeilleUpperClosure_pair_of_isGLB {α β m : Λ}
    (hm : IsGLB ({α, β} : Set Λ) m) :
    macNeilleUpperClosure ({of α, of β} : Set (FreeOrderedMonoid Λ)) = Set.Ici (of m) := by
  ext w
  rw [mem_macNeilleUpperClosure_iff, Set.mem_Ici]
  constructor
  · intro hw
    refine hw (of m) ?_
    rintro x (rfl | rfl)
    · exact of_le_of_iff.mpr (hm.1 (Set.mem_insert α {β}))
    · exact of_le_of_iff.mpr (hm.1 (Set.mem_insert_of_mem α rfl))
  · intro hmw l hl
    rcases le_of_iff.mp (hl (Set.mem_insert _ _)) with rfl | ⟨c, rfl, hcα⟩
    · exact one_le w
    · have hcβ : c ≤ β := of_le_of_iff.mp (hl (Set.mem_insert_of_mem _ rfl))
      have hcm : c ≤ m := hm.2 (by rintro d (rfl | rfl) <;> assumption)
      exact (of_le_of_iff.mpr hcm).trans hmw

/-- If `α < β` in `Λ`, then `{of α * of α, of β}^{\nabla\Delta} = Set.Ici (of α)` in
`FreeOrderedMonoid Λ`. -/
theorem macNeilleUpperClosure_sq_of_lt {α β : Λ} (h : α < β) :
    macNeilleUpperClosure ({of α * of α, of β} : Set (FreeOrderedMonoid Λ)) =
      Set.Ici (of α) := by
  ext w
  rw [mem_macNeilleUpperClosure_iff, Set.mem_Ici]
  constructor
  · intro hw
    refine hw (of α) ?_
    rintro x (rfl | rfl)
    · exact le_mul_right (of α) (of α)
    · exact of_le_of_iff.mpr h.le
  · intro hαw l hl
    rcases le_of_iff.mp (hl (Set.mem_insert_of_mem _ rfl)) with rfl | ⟨c, rfl, -⟩
    · exact one_le w
    · obtain ⟨d, hd, hcd⟩ := of_le_iff.mp (hl (Set.mem_insert _ _))
      rw [toList_mul, toList_of, List.singleton_append, List.mem_cons, List.mem_singleton] at hd
      rcases hd with rfl | rfl <;> exact (of_le_of_iff.mpr hcd).trans hαw

/-- If `α` and `β` are incomparable in `Λ` with `α ≤ γ` and `β ≤ γ`, then
`{of α * of β, of γ}^{\nabla\Delta} = upperBounds {of α, of β}` in `FreeOrderedMonoid Λ`. -/
theorem macNeilleUpperClosure_mul_of_areIncomparable {α β γ : Λ}
    (hinc : AreIncomparable α β) (hαγ : α ≤ γ) (hβγ : β ≤ γ) :
    macNeilleUpperClosure ({of α * of β, of γ} : Set (FreeOrderedMonoid Λ)) =
      upperBounds ({of α, of β} : Set (FreeOrderedMonoid Λ)) := by
  ext w
  rw [mem_macNeilleUpperClosure_iff]
  constructor
  · intro hw x hx
    rcases hx with rfl | rfl
    · refine hw (of α) ?_
      rintro u (rfl | rfl)
      · exact le_mul_right (of α) (of β)
      · exact of_le_of_iff.mpr hαγ
    · refine hw (of β) ?_
      rintro u (rfl | rfl)
      · exact le_mul_left (of β) (of α)
      · exact of_le_of_iff.mpr hβγ
  · intro hw l hl
    rcases le_of_iff.mp (hl (Set.mem_insert_of_mem _ rfl)) with rfl | ⟨c, rfl, -⟩
    · exact one_le w
    · obtain ⟨d, hd, hcd⟩ := of_le_iff.mp (hl (Set.mem_insert _ _))
      rw [toList_mul, toList_of, toList_of, List.singleton_append, List.mem_cons,
        List.mem_singleton] at hd
      rcases hd with rfl | rfl
      · exact (of_le_of_iff.mpr hcd).trans (hw (Set.mem_insert _ _))
      · exact (of_le_of_iff.mpr hcd).trans (hw (Set.mem_insert_of_mem _ rfl))

/-- If `α` and `β` are incomparable in `Λ` with `α ≤ γ`, `β ≤ γ`, and join `j` (`IsLUB {α, β} j`),
then `{of α * of β, of γ}^{\nabla\Delta}` equals the finitely generated upper set
`upperClosure {of α * of β, of β * of α, of j}`. -/
theorem macNeilleUpperClosure_mul_eq_upperClosure_of_isLUB {α β γ j : Λ}
    (hinc : AreIncomparable α β) (hαγ : α ≤ γ) (hβγ : β ≤ γ)
    (hj : IsLUB ({α, β} : Set Λ) j) :
    macNeilleUpperClosure ({of α * of β, of γ} : Set (FreeOrderedMonoid Λ)) =
      (upperClosure ({of α * of β, of β * of α, of j} : Set (FreeOrderedMonoid Λ)) :
        Set (FreeOrderedMonoid Λ)) := by
  rw [macNeilleUpperClosure_mul_of_areIncomparable hinc hαγ hβγ]
  ext w
  rw [mem_upperBounds_pair_iff_of_areIncomparable hinc, SetLike.mem_coe, mem_upperClosure]
  constructor
  · rintro (h₁ | h₂ | ⟨δ, hαδ, hβδ, hδw⟩)
    · exact ⟨of α * of β, Set.mem_insert _ _, h₁⟩
    · exact ⟨of β * of α, Set.mem_insert_of_mem _ (Set.mem_insert _ _), h₂⟩
    · have hjδ : j ≤ δ := hj.2 (by rintro d (rfl | rfl); exacts [hαδ.le, hβδ.le])
      exact ⟨of j, Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)),
        (of_le_of_iff.mpr hjδ).trans hδw⟩
  · rintro ⟨x, hx, hxw⟩
    rw [← mem_upperBounds_pair_iff_of_areIncomparable hinc]
    intro a ha
    rcases hx with rfl | rfl | rfl
    · rcases ha with rfl | rfl
      · exact (le_mul_right (of α) (of β)).trans hxw
      · exact (le_mul_left (of β) (of α)).trans hxw
    · rcases ha with rfl | rfl
      · exact (le_mul_left (of α) (of β)).trans hxw
      · exact (le_mul_right (of β) (of α)).trans hxw
    · rcases ha with rfl | rfl
      · exact (of_le_of_iff.mpr (hj.1 (Set.mem_insert α {β}))).trans hxw
      · exact (of_le_of_iff.mpr (hj.1 (Set.mem_insert_of_mem α rfl))).trans hxw

/-- Circumfix pair-closure identity in `FreeOrderedMonoid Λ`:
`{y * u * z, y * v * z}^{\nabla\Delta} = Set.Ici y * {u, v}^{\nabla\Delta} * Set.Ici z`. -/
theorem macNeilleUpperClosure_circumfix_pair (y u v z : FreeOrderedMonoid Λ) :
    macNeilleUpperClosure ({y * u * z, y * v * z} : Set (FreeOrderedMonoid Λ)) =
      Set.Ici y * macNeilleUpperClosure ({u, v} : Set (FreeOrderedMonoid Λ)) * Set.Ici z := by
  have hset :
      ({y * u * z, y * v * z} : Set (FreeOrderedMonoid Λ)) =
        ({y} : Set (FreeOrderedMonoid Λ)) * {u, v} * {z} := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_mul, exists_eq_left]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨y * u, ⟨u, Or.inl rfl, rfl⟩, rfl⟩
      · exact ⟨y * v, ⟨v, Or.inr rfl, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨t, rfl | rfl, rfl⟩, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
  rw [hset, macNeilleUpperClosure_mul, macNeilleUpperClosure_mul, macNeilleUpperClosure_singleton,
    macNeilleUpperClosure_singleton]

/-- Circumfix closure principle for MacNeille closed upper sets: if `Z` is MacNeille closed,
`y * u * z ∈ Z`, `y * v * z ∈ Z`, and `w ∈ {u, v}^{\nabla\Delta}`, then `y * w * z ∈ Z`. -/
theorem IsMacNeilleClosedUpper.mul_mem_of_mem_macNeilleUpperClosure_pair
    {Z : Set (FreeOrderedMonoid Λ)} (hZ : IsMacNeilleClosedUpper Z)
    {y u v z w : FreeOrderedMonoid Λ} (hu : y * u * z ∈ Z) (hv : y * v * z ∈ Z)
    (hw : w ∈ macNeilleUpperClosure ({u, v} : Set (FreeOrderedMonoid Λ))) :
    y * w * z ∈ Z := by
  have hsub :
      macNeilleUpperClosure ({y * u * z, y * v * z} : Set (FreeOrderedMonoid Λ)) ⊆ Z := by
    rw [← isMacNeilleClosedUpper_iff_macNeilleUpperClosure_eq.mp hZ]
    refine macNeilleUpperClosure_mono ?_
    rintro x (rfl | rfl)
    · exact hu
    · exact hv
  refine hsub ?_
  rw [macNeilleUpperClosure_circumfix_pair]
  exact ⟨y * w, ⟨y, Set.mem_Ici.mpr le_rfl, w, hw, rfl⟩, z, Set.mem_Ici.mpr le_rfl, rfl⟩

/-- Every MacNeille closed upper set in `FreeOrderedMonoid Λ` is stable under cancellation of
incompatible letters. -/
theorem IsMacNeilleClosedUpper.isCancellationStable {Z : Set (FreeOrderedMonoid Λ)}
    (hZ : IsMacNeilleClosedUpper Z) :
    IsCancellationStable Z := by
  rw [isCancellationStable_iff]
  intro y z α β hinc hα hβ
  have h1 : (1 : FreeOrderedMonoid Λ) ∈
      macNeilleUpperClosure ({of α, of β} : Set (FreeOrderedMonoid Λ)) := by
    rw [macNeilleUpperClosure_pair_of_areIncompatible hinc]
    exact Set.mem_univ 1
  simpa only [mul_one] using hZ.mul_mem_of_mem_macNeilleUpperClosure_pair hα hβ h1

/-- Every MacNeille closed upper set in `FreeOrderedMonoid Λ` is stable under the reduction rule. -/
theorem IsMacNeilleClosedUpper.isReductionStable {Z : Set (FreeOrderedMonoid Λ)}
    (hZ : IsMacNeilleClosedUpper Z) :
    IsReductionStable Z := by
  rw [isReductionStable_iff]
  intro y z α γ hlt hαα hγ
  have hmem : of α ∈ macNeilleUpperClosure ({of α * of α, of γ} : Set (FreeOrderedMonoid Λ)) := by
    rw [macNeilleUpperClosure_sq_of_lt hlt]
    exact Set.mem_Ici.mpr le_rfl
  exact hZ.mul_mem_of_mem_macNeilleUpperClosure_pair (by simpa only [mul_assoc] using hαα) hγ hmem

/-- Every MacNeille closed upper set in `FreeOrderedMonoid Λ` is stable under the permutation
rule. -/
theorem IsMacNeilleClosedUpper.isPermutationStable {Z : Set (FreeOrderedMonoid Λ)}
    (hZ : IsMacNeilleClosedUpper Z) :
    IsPermutationStable Z := by
  rw [isPermutationStable_iff]
  intro y z α β γ hinc hαγ hβγ hαβ hγ
  have hmem : of β * of α ∈
      macNeilleUpperClosure ({of α * of β, of γ} : Set (FreeOrderedMonoid Λ)) := by
    rw [macNeilleUpperClosure_mul_of_areIncomparable hinc hαγ hβγ]
    rintro x (rfl | rfl)
    · exact le_mul_left (of α) (of β)
    · exact le_mul_right (of β) (of α)
  simpa only [mul_assoc] using
    hZ.mul_mem_of_mem_macNeilleUpperClosure_pair (by simpa only [mul_assoc] using hαβ) hγ hmem

/-- Every MacNeille closed upper set in `FreeOrderedMonoid Λ` is stable under the meet rule. -/
theorem IsMacNeilleClosedUpper.isMeetStable {Z : Set (FreeOrderedMonoid Λ)}
    (hZ : IsMacNeilleClosedUpper Z) :
    IsMeetStable Z := by
  rw [isMeetStable_iff]
  intro y z α β m _ hm hα hβ
  have hmem : of m ∈ macNeilleUpperClosure ({of α, of β} : Set (FreeOrderedMonoid Λ)) := by
    rw [macNeilleUpperClosure_pair_of_isGLB hm]
    exact Set.mem_Ici.mpr le_rfl
  exact hZ.mul_mem_of_mem_macNeilleUpperClosure_pair hα hβ hmem

/-- Every MacNeille closed upper set in `FreeOrderedMonoid Λ` is syntactically stable (stable under
cancellation, reduction, permutation, and meet). -/
theorem IsMacNeilleClosedUpper.isSyntacticallyStable {Z : Set (FreeOrderedMonoid Λ)}
    (hZ : IsMacNeilleClosedUpper Z) :
    IsSyntacticallyStable Z := by
  rw [isSyntacticallyStable_iff]
  exact ⟨hZ.isCancellationStable, hZ.isReductionStable, hZ.isPermutationStable, hZ.isMeetStable⟩

end AllRules

/-! ### 2. Extended syntactic rules and conditional meet-semilattice characterization -/

section ExtendedRules
variable {Λ : Type*} [PartialOrder Λ]

/-- Every MacNeille closed upper set in `FreeOrderedMonoid Λ` satisfies the permuto-reduction
rule. -/
theorem IsMacNeilleClosedUpper.isPermutoReductionStable {Z : Set (FreeOrderedMonoid Λ)}
    (hZ : IsMacNeilleClosedUpper Z) :
    IsPermutoReductionStable Z := by
  rw [isPermutoReductionStable_iff]
  intro y z α β γ hinc hαγ hβγ hαβ hγ
  refine ⟨isPermutationStable_iff.mp hZ.isPermutationStable hinc hαγ hβγ hαβ hγ, ?_⟩
  intro δ hαδ hβδ
  have hmem : of δ ∈ macNeilleUpperClosure ({of α * of β, of γ} : Set (FreeOrderedMonoid Λ)) := by
    rw [macNeilleUpperClosure_mul_of_areIncomparable hinc hαγ hβγ]
    rintro x (rfl | rfl)
    · exact of_le_of_iff.mpr hαδ.le
    · exact of_le_of_iff.mpr hβδ.le
  exact hZ.mul_mem_of_mem_macNeilleUpperClosure_pair (by simpa only [mul_assoc] using hαβ) hγ hmem

/-- In any reduction-stable upper set `Z`, if `α < δ`, `β < δ`, `δ < γ`, `y * of α * of β * z ∈ Z`,
and `y * of γ * z ∈ Z`, then `y * of δ * z ∈ Z`. -/
theorem mem_of_lt_of_isReductionStable {Z : Set (FreeOrderedMonoid Λ)}
    (hZ : IsUpperSet Z) (hRed : IsReductionStable Z)
    {y z : FreeOrderedMonoid Λ} {α β δ γ : Λ}
    (hαδ : α < δ) (hβδ : β < δ) (hδγ : δ < γ)
    (h1 : y * of α * of β * z ∈ Z) (h2 : y * of γ * z ∈ Z) :
    y * of δ * z ∈ Z := by
  have hδδ : y * of δ * of δ * z ∈ Z :=
    hZ (FreeOrderedMonoid.mul_le_mul'
      (FreeOrderedMonoid.mul_le_mul'
        (FreeOrderedMonoid.mul_le_mul' le_rfl (of_le_of_iff.mpr hαδ.le))
        (of_le_of_iff.mpr hβδ.le))
      le_rfl) h1
  exact isReductionStable_iff.mp hRed hδγ hδδ h2

/-- If `α` and `β` are incompatible in `Λ`, then the empty word `1` is the greatest lower bound of
`{of α, of β}` in `FreeOrderedMonoid Λ`. -/
theorem isGLB_pair_of_areIncompatible {α β : Λ} (h : AreIncompatible α β) :
    IsGLB ({of α, of β} : Set (FreeOrderedMonoid Λ)) 1 := by
  refine ⟨fun _ _ ↦ one_le _, fun l hl ↦ ?_⟩
  rcases le_of_iff.mp (hl (Set.mem_insert _ _)) with rfl | ⟨c, rfl, hcα⟩
  · exact le_rfl
  · have hcβ : c ≤ β := of_le_of_iff.mp (hl (Set.mem_insert_of_mem _ rfl))
    refine (areIncompatible_iff.mp h ⟨c, ?_⟩).elim
    rintro d (rfl | rfl)
    · exact hcα
    · exact hcβ

/-- If `m` is the greatest lower bound of `{α, β}` in `Λ`, then `of m` is the greatest lower bound
of `{of α, of β}` in `FreeOrderedMonoid Λ`. -/
theorem isGLB_pair_of_isGLB {α β m : Λ} (h : IsGLB ({α, β} : Set Λ) m) :
    IsGLB ({of α, of β} : Set (FreeOrderedMonoid Λ)) (of m) := by
  refine ⟨?_, fun l hl ↦ ?_⟩
  · rintro x (rfl | rfl)
    · exact of_le_of_iff.mpr (h.1 (Set.mem_insert α {β}))
    · exact of_le_of_iff.mpr (h.1 (Set.mem_insert_of_mem α rfl))
  · rcases le_of_iff.mp (hl (Set.mem_insert _ _)) with rfl | ⟨c, rfl, hcα⟩
    · exact one_le (of m)
    · have hcβ : c ≤ β := of_le_of_iff.mp (hl (Set.mem_insert_of_mem _ rfl))
      exact of_le_of_iff.mpr (h.2 (by rintro d (rfl | rfl) <;> assumption))

/-- For incomparable letters `α` and `β` in `Λ`, a word `w` is the greatest lower bound of
`{of α, of β}` in `FreeOrderedMonoid Λ` if and only if either `α` and `β` are incompatible with
`w = 1`, or `{α, β}` has a meet `m` in `Λ` with `w = of m`. -/
theorem isGLB_pair_iff {α β : Λ} (hinc : AreIncomparable α β)
    {w : FreeOrderedMonoid Λ} :
    IsGLB ({of α, of β} : Set (FreeOrderedMonoid Λ)) w ↔
      (AreIncompatible α β ∧ w = 1) ∨
        ∃ m : Λ, IsGLB ({α, β} : Set Λ) m ∧ w = of m := by
  constructor
  · intro hw
    have hwα : w ≤ of α := hw.1 (Set.mem_insert _ _)
    have hwβ : w ≤ of β := hw.1 (Set.mem_insert_of_mem _ rfl)
    rcases le_of_iff.mp hwα with rfl | ⟨m, rfl, hmα⟩
    · refine Or.inl ⟨areIncompatible_iff.mpr fun ⟨c, hc⟩ ↦ ?_, rfl⟩
      have hc_lb : of c ∈ lowerBounds ({of α, of β} : Set (FreeOrderedMonoid Λ)) := by
        rintro x (rfl | rfl)
        · exact of_le_of_iff.mpr (hc (Set.mem_insert α {β}))
        · exact of_le_of_iff.mpr (hc (Set.mem_insert_of_mem α rfl))
      exact of_ne_one c (le_one_iff.mp (hw.2 hc_lb))
    · have hmβ : m ≤ β := of_le_of_iff.mp hwβ
      refine Or.inr ⟨m, ⟨by rintro x (rfl | rfl) <;> assumption, fun c hc ↦ ?_⟩, rfl⟩
      have hc_lb : of c ∈ lowerBounds ({of α, of β} : Set (FreeOrderedMonoid Λ)) := by
        rintro x (rfl | rfl)
        · exact of_le_of_iff.mpr (hc (Set.mem_insert α {β}))
        · exact of_le_of_iff.mpr (hc (Set.mem_insert_of_mem α rfl))
      exact of_le_of_iff.mp (hw.2 hc_lb)
  · rintro (⟨h, rfl⟩ | ⟨m, hm, rfl⟩)
    · exact isGLB_pair_of_areIncompatible h
    · exact isGLB_pair_of_isGLB hm

/-- Every pair of incomparable letters in `Λ` has a greatest lower bound in `FreeOrderedMonoid Λ`
if and only if `Λ` is a conditional meet-semilattice. -/
theorem forall_areIncomparable_exists_isGLB_iff_isConditionalMeetSemilattice :
    (∀ ⦃α β : Λ⦄, AreIncomparable α β →
      ∃ w : FreeOrderedMonoid Λ, IsGLB ({of α, of β} : Set (FreeOrderedMonoid Λ)) w) ↔
      IsConditionalMeetSemilattice Λ := by
  rw [isConditionalMeetSemilattice_iff]
  constructor
  · intro h α β hbdd
    by_cases hαβ : α ≤ β
    · refine ⟨α, ?_, fun c hc ↦ hc (Set.mem_insert α {β})⟩
      rintro x (rfl | rfl)
      · exact le_rfl
      · exact hαβ
    · by_cases hβα : β ≤ α
      · refine ⟨β, ?_, fun c hc ↦ hc (Set.mem_insert_of_mem α rfl)⟩
        rintro x (rfl | rfl)
        · exact hβα
        · exact le_rfl
      · have hinc : AreIncomparable α β := areIncomparable_iff.mpr ⟨hαβ, hβα⟩
        obtain ⟨w, hw⟩ := h hinc
        rcases (isGLB_pair_iff hinc).mp hw with ⟨hincmp, -⟩ | ⟨m, hm, -⟩
        · exact (areIncompatible_iff.mp hincmp hbdd).elim
        · exact ⟨m, hm⟩
  · intro hΛ α β _
    by_cases hbdd : BddBelow ({α, β} : Set Λ)
    · obtain ⟨m, hm⟩ := hΛ hbdd
      exact ⟨of m, isGLB_pair_of_isGLB hm⟩
    · exact ⟨1, isGLB_pair_of_areIncompatible (areIncompatible_iff.mpr hbdd)⟩

/-- Stability under the extended meet rule is equivalent to simultaneous cancellation stability and
meet stability. -/
theorem isExtendedMeetStable_iff_isCancellationStable_and_isMeetStable
    {Z : Set (FreeOrderedMonoid Λ)} :
    IsExtendedMeetStable Z ↔ IsCancellationStable Z ∧ IsMeetStable Z := by
  rw [isExtendedMeetStable_iff, isCancellationStable_iff, isMeetStable_iff]
  constructor
  · intro h
    refine ⟨fun y z α β hincmp hα hβ ↦ ?_,
      fun y z α β m hinc hm hα hβ ↦ h hinc (isGLB_pair_of_isGLB hm) hα hβ⟩
    simpa only [mul_one] using
      h hincmp.areIncomparable (isGLB_pair_of_areIncompatible hincmp) hα hβ
  · rintro ⟨hCan, hMeet⟩ y z w α β hinc hw hα hβ
    rcases (isGLB_pair_iff hinc).mp hw with ⟨hincmp, rfl⟩ | ⟨m, hm, rfl⟩
    · simpa only [mul_one] using hCan hincmp hα hβ
    · exact hMeet hinc hm hα hβ

/-- Every MacNeille closed upper set in `FreeOrderedMonoid Λ` is stable under the extended meet
rule. -/
theorem IsMacNeilleClosedUpper.isExtendedMeetStable {Z : Set (FreeOrderedMonoid Λ)}
    (hZ : IsMacNeilleClosedUpper Z) :
    IsExtendedMeetStable Z :=
  isExtendedMeetStable_iff_isCancellationStable_and_isMeetStable.mpr
    ⟨hZ.isCancellationStable, hZ.isMeetStable⟩

end ExtendedRules

/-! ### 3. Equivalence with the compound syntactic rule -/

section CompoundRule
variable {Λ : Type*} [PartialOrder Λ]

private lemma isGLB_pair_left_of_le {a b : Λ} (h : a ≤ b) : IsGLB ({a, b} : Set Λ) a :=
  ⟨by rintro x (rfl | rfl); exacts [le_rfl, h], fun c hc ↦ hc (Set.mem_insert a {b})⟩

private lemma exists_glb_list_of_mem (hΛ : IsConditionalMeetSemilattice Λ)
    {Z : Set (FreeOrderedMonoid Λ)} (hZ : IsUpperSet Z)
    (hCan : IsCancellationStable Z) (hMeet : IsMeetStable Z)
    {y z : FreeOrderedMonoid Λ} {αs : List Λ} {β : Λ}
    (hβαs : ∀ α ∈ αs, ¬ β ≤ α) (h1 : y * ofList αs * z ∈ Z) (h2 : y * of β * z ∈ Z) :
    ∃ μs : List Λ,
      y * ofList μs * z ∈ Z ∧
        (∀ μ ∈ μs, μ < β) ∧
        {m : Λ | m ∈ μs} = {m : Λ | ∃ α ∈ αs, IsGLB ({α, β} : Set Λ) m} := by
  induction αs generalizing y with
  | nil =>
    refine ⟨[], h1, by simp, ?_⟩
    ext m
    simp
  | cons α rest ih =>
    have hβα : ¬ β ≤ α := hβαs α List.mem_cons_self
    have hβrest : ∀ a ∈ rest, ¬ β ≤ a := fun a ha ↦ hβαs a (List.mem_cons_of_mem α ha)
    have h1_cons : y * of α * (ofList rest * z) ∈ Z := by
      simpa only [ofList_cons, mul_assoc] using h1
    have h2_rest : y * of β * (ofList rest * z) ∈ Z :=
      hZ (FreeOrderedMonoid.mul_le_mul' le_rfl (le_mul_left z (ofList rest)))
        (by simpa only [mul_assoc] using h2)
    by_cases hbdd : BddBelow ({α, β} : Set Λ)
    · obtain ⟨μ, hμ⟩ := isConditionalMeetSemilattice_iff.mp hΛ hbdd
      have hμ_mem : y * of μ * (ofList rest * z) ∈ Z := by
        by_cases hαβ : α ≤ β
        · have hμα : μ = α := hμ.unique (isGLB_pair_left_of_le hαβ)
          exact hμα ▸ h1_cons
        · have hinc : AreIncomparable α β := areIncomparable_iff.mpr ⟨hαβ, hβα⟩
          exact isMeetStable_iff.mp hMeet hinc hμ h1_cons h2_rest
      have hμ_lt : μ < β :=
        lt_of_le_not_ge (hμ.1 (Set.mem_insert_of_mem α rfl)) fun hβμ ↦
          hβα (hβμ.trans (hμ.1 (Set.mem_insert α {β})))
      have h2_μ : (y * of μ) * of β * z ∈ Z :=
        hZ (FreeOrderedMonoid.mul_le_mul'
          (FreeOrderedMonoid.mul_le_mul' (le_mul_right y (of μ)) le_rfl) le_rfl) h2
      obtain ⟨μs', hμs'_mem, hμs'_lt, hμs'_set⟩ :=
        ih hβrest (by simpa only [mul_assoc] using hμ_mem) h2_μ
      refine ⟨μ :: μs', by simpa only [ofList_cons, mul_assoc] using hμs'_mem, ?_, ?_⟩
      · intro m hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact hμ_lt
        · exact hμs'_lt m hm
      · ext m
        simp only [Set.mem_ofPred_eq, List.mem_cons, exists_eq_or_imp]
        refine or_congr ⟨fun hm ↦ hm ▸ hμ, fun hm ↦ hm.unique hμ⟩ ?_
        exact Set.ext_iff.mp hμs'_set m
    · have hincmp : AreIncompatible α β := areIncompatible_iff.mpr hbdd
      have hrest_mem : y * ofList rest * z ∈ Z := by
        simpa only [mul_assoc] using isCancellationStable_iff.mp hCan hincmp h1_cons h2_rest
      obtain ⟨μs, hμs_mem, hμs_lt, hμs_set⟩ := ih hβrest hrest_mem h2
      refine ⟨μs, hμs_mem, hμs_lt, ?_⟩
      ext m
      have hm_iff : m ∈ μs ↔ ∃ a ∈ rest, IsGLB ({a, β} : Set Λ) m := Set.ext_iff.mp hμs_set m
      simp only [Set.mem_ofPred_eq, List.mem_cons, exists_eq_or_imp]
      rw [hm_iff]
      exact ⟨Or.inr, fun h ↦ h.elim (fun hm ↦ (hbdd ⟨m, hm.1⟩).elim) id⟩

private lemma absorb_left_of_le {Z : Set (FreeOrderedMonoid Λ)} (hZ : IsUpperSet Z)
    (hRed : IsReductionStable Z) {y z : FreeOrderedMonoid Λ} {a b β : Λ}
    (hab : a ≤ b) (hbβ : b < β)
    (h1 : y * of a * of b * z ∈ Z) (h2 : y * of β * z ∈ Z) :
    y * of b * z ∈ Z := by
  have hbb : y * of b * of b * z ∈ Z :=
    hZ (FreeOrderedMonoid.mul_le_mul'
      (FreeOrderedMonoid.mul_le_mul'
        (FreeOrderedMonoid.mul_le_mul' le_rfl (of_le_of_iff.mpr hab)) le_rfl) le_rfl) h1
  exact isReductionStable_iff.mp hRed hbβ hbb h2

private lemma absorb_right_of_le {Z : Set (FreeOrderedMonoid Λ)} (hZ : IsUpperSet Z)
    (hRed : IsReductionStable Z) {y z : FreeOrderedMonoid Λ} {a b β : Λ}
    (hba : b ≤ a) (haβ : a < β)
    (h1 : y * of a * of b * z ∈ Z) (h2 : y * of β * z ∈ Z) :
    y * of a * z ∈ Z := by
  have haa : y * of a * of a * z ∈ Z :=
    hZ (FreeOrderedMonoid.mul_le_mul'
      (FreeOrderedMonoid.mul_le_mul' le_rfl (of_le_of_iff.mpr hba)) le_rfl) h1
  exact isReductionStable_iff.mp hRed haβ haa h2

private lemma eliminate_dominated_head {Z : Set (FreeOrderedMonoid Λ)} (hZ : IsUpperSet Z)
    (hRed : IsReductionStable Z) (hPerm : IsPermutationStable Z)
    {y z : FreeOrderedMonoid Λ} {a β : Λ} {as : List Λ}
    (haβ : a < β) (hasβ : ∀ x ∈ as, x < β)
    (has_inc : as.Pairwise AreIncomparable) (hdom : ∃ x ∈ as, a ≤ x)
    (h1 : y * ofList (a :: as) * z ∈ Z) (h2 : y * of β * z ∈ Z) :
    y * ofList as * z ∈ Z := by
  induction as generalizing y with
  | nil => obtain ⟨_, hx, _⟩ := hdom; exact (List.not_mem_nil hx).elim
  | cons c cs ih =>
    obtain ⟨hc_rel, hcs_inc⟩ := List.pairwise_cons.mp has_inc
    have hcβ : c < β := hasβ c List.mem_cons_self
    have hcsβ : ∀ x ∈ cs, x < β := fun x hx ↦ hasβ x (List.mem_cons_of_mem c hx)
    have h1' : y * of a * of c * (ofList cs * z) ∈ Z := by
      simpa only [ofList_cons, mul_assoc] using h1
    have h2' : y * of β * (ofList cs * z) ∈ Z :=
      hZ (FreeOrderedMonoid.mul_le_mul' le_rfl (le_mul_left z (ofList cs)))
        (by simpa only [mul_assoc] using h2)
    by_cases hac : a ≤ c
    · simpa only [ofList_cons, mul_assoc] using absorb_left_of_le hZ hRed hac hcβ h1' h2'
    · obtain ⟨x, hx_mem, hax⟩ := hdom
      have hx_cs : x ∈ cs := by
        rcases List.mem_cons.mp hx_mem with rfl | hx_cs
        · exact (hac hax).elim
        · exact hx_cs
      have hnca : ¬ c ≤ a := fun hca ↦
        (areIncomparable_iff.mp (hc_rel x hx_cs)).1 (hca.trans hax)
      have hinc_ac : AreIncomparable a c := areIncomparable_iff.mpr ⟨hac, hnca⟩
      have hswap : (y * of c) * ofList (a :: cs) * z ∈ Z := by
        simpa only [ofList_cons, mul_assoc] using
          isPermutationStable_iff.mp hPerm hinc_ac haβ.le hcβ.le h1' h2'
      have h2_c : (y * of c) * of β * z ∈ Z :=
        hZ (FreeOrderedMonoid.mul_le_mul'
          (FreeOrderedMonoid.mul_le_mul' (le_mul_right y (of c)) le_rfl) le_rfl) h2
      simpa only [ofList_cons, mul_assoc] using
        ih hcsβ hcs_inc ⟨x, hx_cs, hax⟩ hswap h2_c

private lemma insert_undominated_head {Z : Set (FreeOrderedMonoid Λ)} (hZ : IsUpperSet Z)
    (hRed : IsReductionStable Z) (hPerm : IsPermutationStable Z)
    {y z : FreeOrderedMonoid Λ} {a β : Λ} {as : List Λ}
    (haβ : a < β) (hasβ : ∀ x ∈ as, x < β)
    (has_nodup : as.Nodup) (has_inc : as.Pairwise AreIncomparable)
    (hundom : ∀ x ∈ as, ¬ a ≤ x)
    (h1 : y * ofList (a :: as) * z ∈ Z) (h2 : y * of β * z ∈ Z) :
    ∃ as' : List Λ,
      as'.Nodup ∧
        as'.Pairwise AreIncomparable ∧
        (∀ x ∈ as', x < β) ∧
        {m : Λ | m ∈ as'} = insert a {x : Λ | x ∈ as ∧ ¬ x ≤ a} ∧
        y * ofList as' * z ∈ Z := by
  induction as generalizing y with
  | nil =>
    refine ⟨[a], List.nodup_singleton a, List.pairwise_singleton _ a, ?_, ?_, h1⟩
    · rintro x hx; rw [List.mem_singleton.mp hx]; exact haβ
    · ext m; simp
  | cons c cs ih =>
    obtain ⟨hc_not_mem, hcs_nodup⟩ := List.nodup_cons.mp has_nodup
    obtain ⟨hc_rel, hcs_inc⟩ := List.pairwise_cons.mp has_inc
    have hcβ : c < β := hasβ c List.mem_cons_self
    have hcsβ : ∀ x ∈ cs, x < β := fun x hx ↦ hasβ x (List.mem_cons_of_mem c hx)
    have hnac : ¬ a ≤ c := hundom c List.mem_cons_self
    have hundom_cs : ∀ x ∈ cs, ¬ a ≤ x := fun x hx ↦ hundom x (List.mem_cons_of_mem c hx)
    have h1' : y * of a * of c * (ofList cs * z) ∈ Z := by
      simpa only [ofList_cons, mul_assoc] using h1
    have h2' : y * of β * (ofList cs * z) ∈ Z :=
      hZ (FreeOrderedMonoid.mul_le_mul' le_rfl (le_mul_left z (ofList cs)))
        (by simpa only [mul_assoc] using h2)
    by_cases hca : c ≤ a
    · have habs : y * ofList (a :: cs) * z ∈ Z := by
        simpa only [ofList_cons, mul_assoc] using absorb_right_of_le hZ hRed hca haβ h1' h2'
      obtain ⟨as', hn, hp, hlt, hset, hmem⟩ := ih hcsβ hcs_nodup hcs_inc hundom_cs habs h2
      refine ⟨as', hn, hp, hlt, ?_, hmem⟩
      rw [hset]
      ext m
      simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, List.mem_cons]
      refine or_congr_right ⟨fun hm ↦ ⟨Or.inr hm.1, hm.2⟩, ?_⟩
      rintro ⟨rfl | hm, hnma⟩
      · exact (hnma hca).elim
      · exact ⟨hm, hnma⟩
    · have hinc_ac : AreIncomparable a c := areIncomparable_iff.mpr ⟨hnac, hca⟩
      have hswap : (y * of c) * ofList (a :: cs) * z ∈ Z := by
        simpa only [ofList_cons, mul_assoc] using
          isPermutationStable_iff.mp hPerm hinc_ac haβ.le hcβ.le h1' h2'
      have h2_c : (y * of c) * of β * z ∈ Z :=
        hZ (FreeOrderedMonoid.mul_le_mul'
          (FreeOrderedMonoid.mul_le_mul' (le_mul_right y (of c)) le_rfl) le_rfl) h2
      obtain ⟨cs', hn, hp, hlt, hset, hmem⟩ := ih hcsβ hcs_nodup hcs_inc hundom_cs hswap h2_c
      have hc_inc_cs' : ∀ x ∈ cs', AreIncomparable c x := by
        intro x hx
        have hx' : x ∈ insert a {x : Λ | x ∈ cs ∧ ¬ x ≤ a} := by rwa [← hset]
        rcases hx' with rfl | ⟨hx_cs, -⟩
        · exact hinc_ac.symm
        · exact hc_rel x hx_cs
      have hc_notin_cs' : c ∉ cs' := fun hc_in ↦ (hc_inc_cs' c hc_in).ne rfl
      refine ⟨c :: cs', List.nodup_cons.mpr ⟨hc_notin_cs', hn⟩,
        List.pairwise_cons.mpr ⟨hc_inc_cs', hp⟩, ?_, ?_,
        by simpa only [ofList_cons, mul_assoc] using hmem⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hcβ
        · exact hlt x hx
      · ext m
        simp only [Set.mem_ofPred_eq, List.mem_cons, Set.mem_insert_iff]
        rw [show (m ∈ cs') ↔ m ∈ insert a {x : Λ | x ∈ cs ∧ ¬ x ≤ a} from Set.ext_iff.mp hset m]
        simp only [Set.mem_insert_iff, Set.mem_ofPred_eq]
        constructor
        · rintro (rfl | rfl | ⟨hm, hnma⟩)
          · exact Or.inr ⟨Or.inl rfl, hca⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨Or.inr hm, hnma⟩
        · rintro (rfl | ⟨rfl | hm, hnma⟩)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨hm, hnma⟩)

private lemma maximalElements_insert_eq_of_finite {S : Set Λ} (hS : S.Finite) (a : Λ) :
    Order.maximalElements (insert a S) =
      Order.maximalElements (insert a (Order.maximalElements S)) := by
  ext q
  simp only [Order.mem_maximalElements_iff, Set.mem_insert_iff]
  constructor
  · rintro ⟨rfl | hqS, hmax⟩
    · exact ⟨Or.inl rfl, fun q' hq' hle ↦
        hmax q' (hq'.elim Or.inl fun h ↦ Or.inr (Order.mem_maximalElements_iff.mp h).1) hle⟩
    · refine ⟨Or.inr (Order.mem_maximalElements_iff.mpr
        ⟨hqS, fun s hs hqs ↦ hmax s (Or.inr hs) hqs⟩), fun q' hq' hle ↦ ?_⟩
      exact hmax q' (hq'.elim Or.inl fun h ↦ Or.inr (Order.mem_maximalElements_iff.mp h).1) hle
  · rintro ⟨hqM, hmax⟩
    refine ⟨hqM.elim Or.inl fun h ↦ Or.inr (Order.mem_maximalElements_iff.mp h).1,
      fun s hs hqs ↦ ?_⟩
    rcases hs with rfl | hsS
    · exact hmax s (Or.inl rfl) hqs
    · obtain ⟨m, hmM, hsm⟩ := Order.exists_le_mem_maximalElements_of_finite hS hsS
      have hmq : m = q := hmax m (Or.inr hmM) (hqs.trans hsm)
      exact le_antisymm (hmq ▸ hsm) hqs

private lemma eq_of_mem_of_pairwise_areIncomparable {as : List Λ}
    (h : as.Pairwise AreIncomparable) {x y : Λ}
    (hx : x ∈ as) (hy : y ∈ as) (hxy : x ≤ y) :
    y = x := by
  induction h with
  | nil => exact (List.not_mem_nil hx).elim
  | @cons a l ha _ ih =>
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exact ((areIncomparable_iff.mp (ha y hy')).1 hxy).elim
    · exact ((areIncomparable_iff.mp (ha x hx')).2 hxy).elim
    · exact ih hx' hy'

private lemma exists_antichain_maximal_of_mem {Z : Set (FreeOrderedMonoid Λ)} (hZ : IsUpperSet Z)
    (hRed : IsReductionStable Z) (hPerm : IsPermutationStable Z)
    {y z : FreeOrderedMonoid Λ} {μs : List Λ} {β : Λ}
    (hμs_lt : ∀ μ ∈ μs, μ < β)
    (h1 : y * ofList μs * z ∈ Z) (h2 : y * of β * z ∈ Z) :
    ∃ as : List Λ,
      as.Nodup ∧
        as.Pairwise AreIncomparable ∧
        (∀ x ∈ as, x < β) ∧
        {m : Λ | m ∈ as} = Order.maximalElements {m : Λ | m ∈ μs} ∧
        y * ofList as * z ∈ Z := by
  classical
  induction μs generalizing y with
  | nil =>
    refine ⟨[], List.nodup_nil, List.Pairwise.nil, by simp, ?_, h1⟩
    ext m
    simp [Order.mem_maximalElements_iff]
  | cons a rest ih =>
    have haβ : a < β := hμs_lt a List.mem_cons_self
    have hrest_lt : ∀ μ ∈ rest, μ < β := fun μ hμ ↦ hμs_lt μ (List.mem_cons_of_mem a hμ)
    have h2_a : (y * of a) * of β * z ∈ Z :=
      hZ (FreeOrderedMonoid.mul_le_mul'
        (FreeOrderedMonoid.mul_le_mul' (le_mul_right y (of a)) le_rfl) le_rfl) h2
    obtain ⟨as, has_nodup, has_inc, has_lt, has_set, has_mem⟩ :=
      ih hrest_lt (by simpa only [ofList_cons, mul_assoc] using h1) h2_a
    have h1_aas : y * ofList (a :: as) * z ∈ Z := by
      simpa only [ofList_cons, mul_assoc] using has_mem
    have hrest_fin : {m : Λ | m ∈ rest}.Finite :=
      rest.toFinset.finite_toSet.subset fun _ hm ↦ Finset.mem_coe.mpr (List.mem_toFinset.mpr hm)
    have hmax_step :
        Order.maximalElements {m : Λ | m ∈ a :: rest} =
          Order.maximalElements (insert a {m : Λ | m ∈ as}) := by
      have hcons_eq : {m : Λ | m ∈ a :: rest} = insert a {m : Λ | m ∈ rest} := by
        ext m; simp
      rw [hcons_eq, maximalElements_insert_eq_of_finite hrest_fin a, ← has_set]
    have has_anti : ∀ ⦃x y : Λ⦄, x ∈ as → y ∈ as → x ≤ y → y = x :=
      fun _ _ hx hy hxy ↦ eq_of_mem_of_pairwise_areIncomparable has_inc hx hy hxy
    by_cases hdom : ∃ x ∈ as, a ≤ x
    · have hkeep := eliminate_dominated_head hZ hRed hPerm haβ has_lt has_inc hdom h1_aas h2
      refine ⟨as, has_nodup, has_inc, has_lt, ?_, hkeep⟩
      rw [hmax_step]
      ext q
      simp only [Set.mem_ofPred_eq, Order.mem_maximalElements_iff, Set.mem_insert_iff]
      obtain ⟨x₀, hx₀, hax₀⟩ := hdom
      constructor
      · intro hq
        refine ⟨Or.inr hq, ?_⟩
        rintro q' (rfl | hq') hqq'
        · have hx₀q : x₀ = q := has_anti hq hx₀ (hqq'.trans hax₀)
          exact le_antisymm (hx₀q ▸ hax₀) hqq'
        · exact has_anti hq hq' hqq'
      · rintro ⟨rfl | hq, hmax⟩
        · exact (hmax x₀ (Or.inr hx₀) hax₀) ▸ hx₀
        · exact hq
    · push Not at hdom
      obtain ⟨as', hn, hp, hlt, hset, hmem⟩ :=
        insert_undominated_head hZ hRed hPerm haβ has_lt has_nodup has_inc hdom h1_aas h2
      refine ⟨as', hn, hp, hlt, ?_, hmem⟩
      rw [hset, hmax_step]
      ext q
      simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, Order.mem_maximalElements_iff]
      constructor
      · rintro (rfl | ⟨hq, hnqa⟩)
        · refine ⟨Or.inl rfl, ?_⟩
          rintro q' (rfl | hq') hqq'
          · rfl
          · exact (hdom q' hq' hqq').elim
        · refine ⟨Or.inr hq, ?_⟩
          rintro q' (rfl | hq') hqq'
          · exact (hnqa hqq').elim
          · exact has_anti hq hq' hqq'
      · rintro ⟨rfl | hq, hmax⟩
        · exact Or.inl rfl
        · refine Or.inr ⟨hq, fun hqa ↦ ?_⟩
          have haq : a = q := hmax a (Or.inl rfl) hqa
          exact hdom q hq (haq ▸ le_rfl)

private lemma mem_of_perm_antichain {Z : Set (FreeOrderedMonoid Λ)} (hZ : IsUpperSet Z)
    (hPerm : IsPermutationStable Z) {y z : FreeOrderedMonoid Λ} {l₁ l₂ : List Λ} {β : Λ}
    (hp : l₁.Perm l₂) (hl₁_inc : l₁.Pairwise AreIncomparable)
    (hl₁_lt : ∀ x ∈ l₁, x < β)
    (h1 : y * ofList l₁ * z ∈ Z) (h2 : y * of β * z ∈ Z) :
    y * ofList l₂ * z ∈ Z := by
  induction hp generalizing y with
  | nil => exact h1
  | cons x hp' ih =>
    obtain ⟨_, hinc'⟩ := List.pairwise_cons.mp hl₁_inc
    have hlt' : ∀ a ∈ _, a < β := fun a ha ↦ hl₁_lt a (List.mem_cons_of_mem x ha)
    have h2' : (y * of x) * of β * z ∈ Z :=
      hZ (FreeOrderedMonoid.mul_le_mul'
        (FreeOrderedMonoid.mul_le_mul' (le_mul_right y (of x)) le_rfl) le_rfl) h2
    simpa only [ofList_cons, mul_assoc] using
      ih hinc' hlt' (by simpa only [ofList_cons, mul_assoc] using h1) h2'
  | swap x c l =>
    obtain ⟨hc_rel, _⟩ := List.pairwise_cons.mp hl₁_inc
    have hinc_cx : AreIncomparable c x := hc_rel x List.mem_cons_self
    have hcβ : c < β := hl₁_lt c List.mem_cons_self
    have hxβ : x < β := hl₁_lt x (List.mem_cons_of_mem c List.mem_cons_self)
    have h1' : y * of c * of x * (ofList l * z) ∈ Z := by
      simpa only [ofList_cons, mul_assoc] using h1
    have h2' : y * of β * (ofList l * z) ∈ Z :=
      hZ (FreeOrderedMonoid.mul_le_mul' le_rfl (le_mul_left z (ofList l)))
        (by simpa only [mul_assoc] using h2)
    simpa only [ofList_cons, mul_assoc] using
      isPermutationStable_iff.mp hPerm hinc_cx hcβ.le hxβ.le h1' h2'
  | trans hp₁ hp₂ ih₁ ih₂ =>
    have hl₂_inc := (hp₁.pairwise_iff AreIncomparable.symm).mp hl₁_inc
    have hl₂_lt : ∀ x ∈ _, x < β := fun x hx ↦ hl₁_lt x (hp₁.mem_iff.mpr hx)
    exact ih₂ hl₂_inc hl₂_lt (ih₁ hl₁_inc hl₁_lt h1 h2) h2

/-- Over a conditional meet-semilattice `Λ`, an upper set `Z` in `FreeOrderedMonoid Λ` is
syntactically stable (stable under cancellation, reduction, permutation, and meet) if and only if
`Z` satisfies the compound rule (`IsCompoundStable Z`). -/
theorem isSyntacticallyStable_iff_isCompoundStable
    (hΛ : IsConditionalMeetSemilattice Λ) {Z : Set (FreeOrderedMonoid Λ)}
    (hZ : IsUpperSet Z) :
    IsSyntacticallyStable Z ↔ IsCompoundStable Z := by
  constructor
  · intro hSyn
    rw [isCompoundStable_iff]
    intro y z αs β _ hβαs h1 h2 t ht_nodup ht_set
    obtain ⟨μs, hμs_mem, hμs_lt, hμs_set⟩ :=
      exists_glb_list_of_mem hΛ hZ hSyn.isCancellationStable hSyn.isMeetStable hβαs h1 h2
    obtain ⟨as, has_nodup, has_inc, has_lt, has_set, has_mem⟩ :=
      exists_antichain_maximal_of_mem hZ hSyn.isReductionStable hSyn.isPermutationStable
        hμs_lt hμs_mem h2
    have hperm : as.Perm t := by
      rw [List.perm_ext_iff_of_nodup has_nodup ht_nodup]
      intro m
      change m ∈ {x : Λ | x ∈ as} ↔ m ∈ {x : Λ | x ∈ t}
      rw [has_set, hμs_set, ht_set]
    exact mem_of_perm_antichain hZ hSyn.isPermutationStable hperm has_inc has_lt has_mem h2
  · intro hComp
    have hC := isCompoundStable_iff.mp hComp
    rw [isSyntacticallyStable_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [isCancellationStable_iff]
      intro y z α β hincmp hα hβ
      have hnβα : ¬ β ≤ α := (areIncomparable_iff.mp hincmp.areIncomparable).2
      have hmax_empty :
          ({m : Λ | m ∈ ([] : List Λ)} : Set Λ) =
            Order.maximalElements {m : Λ | ∃ a ∈ [α], IsGLB ({a, β} : Set Λ) m} := by
        ext m
        simp only [Set.mem_ofPred_eq, List.not_mem_nil, Order.mem_maximalElements_iff,
          List.mem_singleton, exists_eq_left, false_iff, not_and]
        intro hm _
        exact (areIncompatible_iff.mp hincmp ⟨m, hm.1⟩).elim
      simpa only [ofList_nil, mul_one] using
        hC (List.cons_ne_nil α [])
          (fun a ha ↦ (List.mem_singleton.mp ha) ▸ hnβα)
          (by simpa only [ofList_singleton] using hα) hβ [] List.nodup_nil hmax_empty
    · rw [isReductionStable_iff]
      intro y z α γ hlt hαα hγ
      have hmax_sq :
          ({m : Λ | m ∈ [α]} : Set Λ) =
            Order.maximalElements {m : Λ | ∃ a ∈ [α, α], IsGLB ({a, γ} : Set Λ) m} := by
        have hglb : IsGLB ({α, γ} : Set Λ) α := isGLB_pair_left_of_le hlt.le
        ext m
        simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false, or_self,
          Order.mem_maximalElements_iff, exists_eq_left]
        exact ⟨fun hm ↦ ⟨hm ▸ hglb, fun q' hq' _ ↦ hq'.unique (hm ▸ hglb)⟩,
          fun ⟨hm, _⟩ ↦ hm.unique hglb⟩
      simpa only [ofList_singleton] using
        hC (List.cons_ne_nil α [α])
          (fun a ha ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at ha
            exact ha ▸ not_le_of_gt hlt)
          (by simpa only [ofList_cons, ofList_nil, mul_one, mul_assoc] using hαα)
          hγ [α] (List.nodup_singleton α) hmax_sq
    · rw [isPermutationStable_iff]
      intro y z α β γ hinc hαγ hβγ hαβ hγ
      obtain ⟨hnαβ, hnβα⟩ := areIncomparable_iff.mp hinc
      have hnγα : ¬ γ ≤ α := fun hγα ↦ hnβα (hβγ.trans hγα)
      have hnγβ : ¬ γ ≤ β := fun hγβ ↦ hnαβ (hαγ.trans hγβ)
      have hglb_α : IsGLB ({α, γ} : Set Λ) α := isGLB_pair_left_of_le hαγ
      have hglb_β : IsGLB ({β, γ} : Set Λ) β := isGLB_pair_left_of_le hβγ
      have hS_eq : {m : Λ | ∃ a ∈ [α, β], IsGLB ({a, γ} : Set Λ) m} = ({α, β} : Set Λ) := by
        ext m
        simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
          exists_eq_or_imp, exists_eq_left, Set.mem_insert_iff, Set.mem_singleton_iff]
        exact or_congr ⟨fun hm ↦ hm.unique hglb_α, fun hm ↦ hm ▸ hglb_α⟩
          ⟨fun hm ↦ hm.unique hglb_β, fun hm ↦ hm ▸ hglb_β⟩
      have hmax_pair :
          ({m : Λ | m ∈ [β, α]} : Set Λ) =
            Order.maximalElements {m : Λ | ∃ a ∈ [α, β], IsGLB ({a, γ} : Set Λ) m} := by
        rw [hS_eq]
        ext m
        simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
          Order.mem_maximalElements_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro (rfl | rfl)
          · refine ⟨Or.inr rfl, ?_⟩
            rintro q' (rfl | rfl) hle
            · exact (hnβα hle).elim
            · rfl
          · refine ⟨Or.inl rfl, ?_⟩
            rintro q' (rfl | rfl) hle
            · rfl
            · exact (hnαβ hle).elim
        · rintro ⟨rfl | rfl, -⟩
          · exact Or.inr rfl
          · exact Or.inl rfl
      have hnodup_βα : ([β, α] : List Λ).Nodup := by
        rw [List.nodup_cons, List.mem_singleton]
        exact ⟨hinc.symm.ne, List.nodup_singleton α⟩
      simpa only [ofList_cons, ofList_nil, mul_one, mul_assoc] using
        hC (List.cons_ne_nil α [β])
          (fun a ha ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl
            · exact hnγα
            · exact hnγβ)
          (by simpa only [ofList_cons, ofList_nil, mul_one, mul_assoc] using hαβ)
          hγ [β, α] hnodup_βα hmax_pair
    · rw [isMeetStable_iff]
      intro y z α β m hinc hm hα hβ
      have hnβα : ¬ β ≤ α := (areIncomparable_iff.mp hinc).2
      have hmax_meet :
          ({x : Λ | x ∈ [m]} : Set Λ) =
            Order.maximalElements {x : Λ | ∃ a ∈ [α], IsGLB ({a, β} : Set Λ) x} := by
        ext x
        simp only [Set.mem_ofPred_eq, List.mem_singleton, Order.mem_maximalElements_iff,
          exists_eq_left]
        exact ⟨fun hx ↦ ⟨hx ▸ hm, fun q' hq' _ ↦ hq'.unique (hx ▸ hm)⟩,
          fun ⟨hx, _⟩ ↦ hx.unique hm⟩
      simpa only [ofList_singleton] using
        hC (List.cons_ne_nil α [])
          (fun a ha ↦ (List.mem_singleton.mp ha) ▸ hnβα)
          (by simpa only [ofList_singleton] using hα)
          hβ [m] (List.nodup_singleton m) hmax_meet

end CompoundRule

/-! ### 4. Concatenation stability and syntactic closure inclusion -/

private lemma exists_mul_eq_of_mul_eq_mul {Λ : Type*} {a b u v : FreeOrderedMonoid Λ}
    (h : a * b = u * v) (hlen : u.length ≤ a.length) :
    ∃ x : FreeOrderedMonoid Λ, a = u * x ∧ v = x * b := by
  have hlst : a.toList ++ b.toList = u.toList ++ v.toList := by
    simpa only [toList_mul] using congrArg toList h
  have hlen' : u.toList.length ≤ a.toList.length := by
    simpa only [length_def] using hlen
  have htake : a.toList.take u.toList.length = u.toList := by
    have h1 := congrArg (List.take u.toList.length) hlst
    rwa [List.take_append_of_le_length hlen', List.take_left] at h1
  let x : FreeOrderedMonoid Λ := ofList (a.toList.drop u.toList.length)
  have ha : a = u * x := by
    apply ext
    calc a.toList
      _ = a.toList.take u.toList.length ++ a.toList.drop u.toList.length :=
          (List.take_append_drop _ _).symm
      _ = (u * x).toList := by rw [toList_mul, htake, toList_ofList]
  refine ⟨x, ha, mul_left_cancel (a := u) ?_⟩
  rw [← h, ha, mul_assoc]

section ConcatenationAndClosure
variable {Λ : Type*} [PartialOrder Λ]

private lemma mul_mem_of_single_letter_rule {U V : Set (FreeOrderedMonoid Λ)}
    (hU_up : IsUpperSet U) (hV_up : IsUpperSet V)
    {s t : FreeOrderedMonoid Λ} {lam : Λ}
    (hU_rule : ∀ ⦃y' z' : FreeOrderedMonoid Λ⦄,
      y' * s * z' ∈ U → y' * of lam * z' ∈ U → y' * t * z' ∈ U)
    (hV_rule : ∀ ⦃y' z' : FreeOrderedMonoid Λ⦄,
      y' * s * z' ∈ V → y' * of lam * z' ∈ V → y' * t * z' ∈ V)
    {y z : FreeOrderedMonoid Λ}
    (hs : y * s * z ∈ U * V) (hlam : y * of lam * z ∈ U * V) :
    y * t * z ∈ U * V := by
  classical
  obtain ⟨u₀, hu₀, v₀, hv₀, heq₀⟩ := hlam
  rcases le_or_gt u₀.length y.length with hpre | hsuf
  · have heq₀' : y * (of lam * z) = u₀ * v₀ := by
      simpa only [mul_assoc] using heq₀.symm
    obtain ⟨x₀, hy_x₀, -⟩ := exists_mul_eq_of_mul_eq_mul heq₀' hpre
    have hyU : y ∈ U := hy_x₀ ▸ hU_up (le_mul_right u₀ x₀) hu₀
    let P : ℕ → Prop := fun k ↦ ∃ u x : FreeOrderedMonoid Λ, y = u * x ∧ u ∈ U ∧ u.length = k
    have hex : ∃ k, P k := ⟨y.length, y, 1, (mul_one y).symm, hyU, rfl⟩
    obtain ⟨u, x, hy_eq, huU, hu_len⟩ := Nat.find_spec hex
    have h_in_V : ∀ {w : FreeOrderedMonoid Λ}, y * w * z ∈ U * V → x * w * z ∈ V := by
      rintro w ⟨u₁, hu₁, v₁, hv₁, hw_eq⟩
      have hw_eq' : u * (x * w * z) = u₁ * v₁ := by
        simpa only [hy_eq, mul_assoc] using hw_eq.symm
      rcases le_or_gt u.length u₁.length with hle | hlt
      · obtain ⟨q, _, hxv⟩ := exists_mul_eq_of_mul_eq_mul hw_eq'.symm hle
        exact hV_up (hxv ▸ le_mul_left v₁ q) hv₁
      · obtain ⟨q, hu_q, _⟩ := exists_mul_eq_of_mul_eq_mul hw_eq' hlt.le
        have hlt_find : u₁.length < Nat.find hex := hu_len ▸ hlt
        refine (Nat.find_min hex hlt_find ⟨u₁, q * x, ?_, hu₁, rfl⟩).elim
        rw [hy_eq, hu_q, mul_assoc]
    have hxtz : x * t * z ∈ V := hV_rule (h_in_V hs) (h_in_V ⟨u₀, hu₀, v₀, hv₀, heq₀⟩)
    exact ⟨u, huU, x * t * z, hxtz, by simp only [hy_eq, mul_assoc]⟩
  · have hsuf' : (y * of lam).length ≤ u₀.length := by
      simp only [length_mul, length_of]
      omega
    obtain ⟨x₀, _, hz_x₀⟩ := exists_mul_eq_of_mul_eq_mul heq₀ hsuf'
    have hzV : z ∈ V := hz_x₀ ▸ hV_up (le_mul_left v₀ x₀) hv₀
    let P : ℕ → Prop := fun k ↦ ∃ x v : FreeOrderedMonoid Λ, z = x * v ∧ v ∈ V ∧ v.length = k
    have hex : ∃ k, P k := ⟨z.length, 1, z, (one_mul z).symm, hzV, rfl⟩
    obtain ⟨x, v, hz_eq, hvV, hv_len⟩ := Nat.find_spec hex
    have h_in_U : ∀ {w : FreeOrderedMonoid Λ}, y * w * z ∈ U * V → y * w * x ∈ U := by
      rintro w ⟨u₁, hu₁, v₁, hv₁, hw_eq⟩
      have hw_eq' : (y * w * x) * v = u₁ * v₁ := by
        simpa only [hz_eq, mul_assoc] using hw_eq.symm
      rcases le_or_gt u₁.length (y * w * x).length with hle | hlt
      · obtain ⟨q, hywx, _⟩ := exists_mul_eq_of_mul_eq_mul hw_eq' hle
        exact hU_up (hywx ▸ le_mul_right u₁ q) hu₁
      · obtain ⟨q, hu₁_eq, hv_eq⟩ := exists_mul_eq_of_mul_eq_mul hw_eq'.symm hlt.le
        have hq_pos : 0 < q.length := by
          have h1 := congrArg length hu₁_eq
          rw [length_mul] at h1
          omega
        have hv₁_lt : v₁.length < Nat.find hex := by
          have h2 := congrArg length hv_eq
          rw [length_mul] at h2
          omega
        refine (Nat.find_min hex hv₁_lt ⟨x * q, v₁, ?_, hv₁, rfl⟩).elim
        rw [hz_eq, hv_eq, mul_assoc]
    have hytx : y * t * x ∈ U := hU_rule (h_in_U hs) (h_in_U ⟨u₀, hu₀, v₀, hv₀, heq₀⟩)
    exact ⟨y * t * x, hytx, v, hvV, by simp only [hz_eq, mul_assoc]⟩

/-- Pointwise concatenation of two cancellation-stable upper sets in `FreeOrderedMonoid Λ` is
cancellation-stable. -/
theorem IsCancellationStable.mul {U V : Set (FreeOrderedMonoid Λ)}
    (hU_up : IsUpperSet U) (hV_up : IsUpperSet V)
    (hU : IsCancellationStable U) (hV : IsCancellationStable V) :
    IsCancellationStable (U * V) := by
  rw [isCancellationStable_iff]
  intro y z α β hinc hα hβ
  simpa only [mul_one] using
    mul_mem_of_single_letter_rule hU_up hV_up (s := of α) (t := 1) (lam := β)
      (fun y' z' h₁ h₂ ↦ by simpa only [mul_one] using isCancellationStable_iff.mp hU hinc h₁ h₂)
      (fun y' z' h₁ h₂ ↦ by simpa only [mul_one] using isCancellationStable_iff.mp hV hinc h₁ h₂)
      hα hβ

/-- Pointwise concatenation of two reduction-stable upper sets in `FreeOrderedMonoid Λ` is
reduction-stable. -/
theorem IsReductionStable.mul {U V : Set (FreeOrderedMonoid Λ)}
    (hU_up : IsUpperSet U) (hV_up : IsUpperSet V)
    (hU : IsReductionStable U) (hV : IsReductionStable V) :
    IsReductionStable (U * V) := by
  rw [isReductionStable_iff]
  intro y z α γ hlt hαα hγ
  exact mul_mem_of_single_letter_rule hU_up hV_up (s := of α * of α) (t := of α) (lam := γ)
    (fun y' z' h₁ h₂ ↦ isReductionStable_iff.mp hU hlt (by simpa only [mul_assoc] using h₁) h₂)
    (fun y' z' h₁ h₂ ↦ isReductionStable_iff.mp hV hlt (by simpa only [mul_assoc] using h₁) h₂)
    (by simpa only [mul_assoc] using hαα) hγ

/-- Pointwise concatenation of two permutation-stable upper sets in `FreeOrderedMonoid Λ` is
permutation-stable. -/
theorem IsPermutationStable.mul {U V : Set (FreeOrderedMonoid Λ)}
    (hU_up : IsUpperSet U) (hV_up : IsUpperSet V)
    (hU : IsPermutationStable U) (hV : IsPermutationStable V) :
    IsPermutationStable (U * V) := by
  rw [isPermutationStable_iff]
  intro y z α β γ hinc hαγ hβγ hαβ hγ
  simpa only [mul_assoc] using
    mul_mem_of_single_letter_rule hU_up hV_up (s := of α * of β) (t := of β * of α) (lam := γ)
      (fun y' z' h₁ h₂ ↦ by
        simpa only [mul_assoc] using
          isPermutationStable_iff.mp hU hinc hαγ hβγ (by simpa only [mul_assoc] using h₁) h₂)
      (fun y' z' h₁ h₂ ↦ by
        simpa only [mul_assoc] using
          isPermutationStable_iff.mp hV hinc hαγ hβγ (by simpa only [mul_assoc] using h₁) h₂)
      (by simpa only [mul_assoc] using hαβ) hγ

/-- Pointwise concatenation of two meet-stable upper sets in `FreeOrderedMonoid Λ` is
meet-stable. -/
theorem IsMeetStable.mul {U V : Set (FreeOrderedMonoid Λ)}
    (hU_up : IsUpperSet U) (hV_up : IsUpperSet V)
    (hU : IsMeetStable U) (hV : IsMeetStable V) :
    IsMeetStable (U * V) := by
  rw [isMeetStable_iff]
  intro y z α β m hinc hm hα hβ
  exact mul_mem_of_single_letter_rule hU_up hV_up (s := of α) (t := of m) (lam := β)
    (fun y' z' h₁ h₂ ↦ isMeetStable_iff.mp hU hinc hm h₁ h₂)
    (fun y' z' h₁ h₂ ↦ isMeetStable_iff.mp hV hinc hm h₁ h₂)
    hα hβ

/-- Pointwise concatenation `U * V` of two syntactically stable upper sets `U` and `V` in
`FreeOrderedMonoid Λ` is syntactically stable. -/
theorem IsSyntacticallyStable.mul {U V : Set (FreeOrderedMonoid Λ)}
    (hU_up : IsUpperSet U) (hV_up : IsUpperSet V)
    (hU : IsSyntacticallyStable U) (hV : IsSyntacticallyStable V) :
    IsSyntacticallyStable (U * V) := by
  rw [isSyntacticallyStable_iff]
  exact ⟨hU.isCancellationStable.mul hU_up hV_up hV.isCancellationStable,
    hU.isReductionStable.mul hU_up hV_up hV.isReductionStable,
    hU.isPermutationStable.mul hU_up hV_up hV.isPermutationStable,
    hU.isMeetStable.mul hU_up hV_up hV.isMeetStable⟩

/-- For every subset `Y` of `FreeOrderedMonoid Λ`, the syntactic closure `[Y]` is contained in the
MacNeille upper closure $Y^{\nabla\Delta}$. -/
theorem syntacticClosure_subset_macNeilleUpperClosure (Y : Set (FreeOrderedMonoid Λ)) :
    syntacticClosure Y ⊆ macNeilleUpperClosure Y :=
  syntacticClosure_minimal (subset_macNeilleUpperClosure Y)
    (isMacNeilleClosedUpper_macNeilleUpperClosure Y).isUpperSet
    (isMacNeilleClosedUpper_macNeilleUpperClosure Y).isSyntacticallyStable

end ConcatenationAndClosure

end FreeOrderedMonoid

end Papers.arxiv_1712_08516
