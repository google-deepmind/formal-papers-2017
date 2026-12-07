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

public import Papers.arxiv_1712_08516.Defs

/-!
# Multiplicative Structure of the MacNeille Completion of $\Lambda^{\ast}$

Cone multiplication laws, closure of MacNeille closed sets under pointwise word concatenation,
complete-lattice-ordered monoid structure and distributivity laws on the collection of MacNeille
closed upper sets of $\Lambda^{\ast}$, and concrete worked examples over the two-letter sign
alphabet $\{+,-\}$ for Hans-Jürgen Bandelt and Maurice Pouzet, *A syntactic approach to the
MacNeille completion of $\Lambda^{\ast}$, the free monoid over an ordered alphabet $\Lambda$*
(`arXiv:1712.08516v2`).

## Main declarations

- `FreeOrderedMonoid.lowerBounds_mul`, `FreeOrderedMonoid.upperBounds_mul`,
  `FreeOrderedMonoid.macNeilleUpperClosure_mul`, `FreeOrderedMonoid.dmClosure_mul`,
  `FreeOrderedMonoid.dmClosure_empty_mul_singleton_ne`: interaction of lower/upper cones and
  MacNeille closures with pointwise word multiplication, together with a sharpness witness for the
  nonemptiness hypothesis on lower-closure multiplication.
- `FreeOrderedMonoid.IsMacNeilleClosedUpper.mul`, `FreeOrderedMonoid.isNormalCut_mul`: stability of
  MacNeille closed upper sets and normal cuts of $\Lambda^{\ast}$ under pointwise multiplication.
- `FreeOrderedMonoid.instMonoidSubtypeIsMacNeilleClosedUpper`,
  `FreeOrderedMonoid.instCompleteLatticeSubtypeIsMacNeilleClosedUpper`,
  `FreeOrderedMonoid.mul_iInter_of_isMacNeilleClosedUpper`,
  `FreeOrderedMonoid.iInter_mul_of_isMacNeilleClosedUpper`,
  `FreeOrderedMonoid.mul_iInter_empty_counterexample`,
  `FreeOrderedMonoid.mul_closedUnion_of_isMacNeilleClosedUpper`,
  `FreeOrderedMonoid.closedUnion_mul_of_isMacNeilleClosedUpper`: monoid and complete lattice
  structures on `{Y : Set (FreeOrderedMonoid Λ) // IsMacNeilleClosedUpper Y}`, distributivity of
  multiplication over nonempty intersections and arbitrary closed unions, and a counterexample for
  empty intersections.
- `FreeOrderedMonoid.lowerBounds_signAlphabet_triple_eq_lowerClosure`,
  `FreeOrderedMonoid.upperBounds_signAlphabet_pair_eq_upperClosure`,
  `FreeOrderedMonoid.isMacNeilleClosedUpper_upperClosure_signAlphabet_triple`,
  `FreeOrderedMonoid.not_isMacNeilleClosedUpper_upperClosure_plus_minus`,
  `FreeOrderedMonoid.eq_univ_of_isCancellationStable_of_triple_mem`,
  `FreeOrderedMonoid.eq_univ_of_isMacNeilleClosedUpper_of_triple_mem`: worked examples over
  `SignAlphabet` from Sections 1 and 2.

## Source correspondence

- `arXiv:1712.08516v2`, Section 1 (lines 309–318):
  `FreeOrderedMonoid.eq_univ_of_isCancellationStable_of_triple_mem`,
  `FreeOrderedMonoid.eq_univ_of_isMacNeilleClosedUpper_of_triple_mem`.
- `arXiv:1712.08516v2`, Section 2 (lines 412–421):
  `FreeOrderedMonoid.lowerBounds_signAlphabet_triple_eq_lowerClosure`,
  `FreeOrderedMonoid.upperBounds_signAlphabet_pair_eq_upperClosure`,
  `FreeOrderedMonoid.isMacNeilleClosedUpper_upperClosure_signAlphabet_triple`,
  `FreeOrderedMonoid.not_isMacNeilleClosedUpper_upperClosure_plus_minus`.
- `arXiv:1712.08516v2`, Section 2, Lemma 2.1 (lines 428–469):
  `FreeOrderedMonoid.lowerBounds_mul`, `FreeOrderedMonoid.upperBounds_mul`,
  `FreeOrderedMonoid.macNeilleUpperClosure_mul`, `FreeOrderedMonoid.dmClosure_mul`,
  `FreeOrderedMonoid.dmClosure_empty_mul_singleton_ne`,
  `FreeOrderedMonoid.IsMacNeilleClosedUpper.mul`, `FreeOrderedMonoid.isNormalCut_mul`.
- `arXiv:1712.08516v2`, Section 2, Proposition 2.2 (lines 474–496):
  `FreeOrderedMonoid.instMonoidSubtypeIsMacNeilleClosedUpper`,
  `FreeOrderedMonoid.instCompleteLatticeSubtypeIsMacNeilleClosedUpper`,
  `FreeOrderedMonoid.mul_iInter_of_isMacNeilleClosedUpper`,
  `FreeOrderedMonoid.iInter_mul_of_isMacNeilleClosedUpper`,
  `FreeOrderedMonoid.mul_iInter_empty_counterexample`,
  `FreeOrderedMonoid.mul_closedUnion_of_isMacNeilleClosedUpper`,
  `FreeOrderedMonoid.closedUnion_mul_of_isMacNeilleClosedUpper`,
  `FreeOrderedMonoid.mul_iInf_subtypeIsMacNeilleClosedUpper`,
  `FreeOrderedMonoid.iInf_mul_subtypeIsMacNeilleClosedUpper`,
  `FreeOrderedMonoid.mul_iSup_subtypeIsMacNeilleClosedUpper`,
  `FreeOrderedMonoid.iSup_mul_subtypeIsMacNeilleClosedUpper`.

## Formalization Notes

- In `arXiv:1712.08516v2`, Section 2, Proposition 2.2 (lines 478–482), the
  intersection distributivity identities $Y(\bigcap_{i \in I} Z_i) = \bigcap_{i \in I} Y Z_i$ and
  $(\bigcap_{i \in I} Z_i) Y = \bigcap_{i \in I} Z_i Y$ are stated "for any index set $I$". When
  $I = \emptyset$, the empty intersection in $\mathcal{P}(\Lambda^{\ast})$ is $\Lambda^{\ast}$, so
  $Y(\bigcap_{i \in \emptyset} Z_i) = Y \Lambda^{\ast} = Y$, whereas
  $\bigcap_{i \in \emptyset} Y Z_i = \Lambda^{\ast}$; these sets differ whenever
  $Y \neq \Lambda^{\ast}$ (in the proof on line 492, $\bigcup_{i \in I} Z_i^{\nabla} = \emptyset$
  when $I = \emptyset$, so the nonemptiness hypothesis of Lemma 2.1 for $(-)^{\Delta}$ is not
  satisfied). `FreeOrderedMonoid.mul_iInter_empty_counterexample` exhibits this over `SignAlphabet`
  with $Y = \uparrow(+)$, and `FreeOrderedMonoid.mul_iInter_of_isMacNeilleClosedUpper` and
  `FreeOrderedMonoid.iInter_mul_of_isMacNeilleClosedUpper` include `[Nonempty I]`. Closed-union
  distributivity holds unconditionally for all index types `I`, including empty `I`.
-/

@[expose] public section

namespace Papers.arxiv_1712_08516

open scoped Pointwise

namespace FreeOrderedMonoid

/-! ### 1. Cone multiplication laws and MacNeille closedness under concatenation -/

section ConeMultiplication

private lemma exists_step_false {n : ℕ} {P : ℕ → Prop} (h0 : P 0) (hn : ¬ P n) :
    ∃ i < n, P i ∧ ¬ P (i + 1) := by
  induction n with
  | zero => exact (hn h0).elim
  | succ m ih =>
    by_cases hm : P m
    · exact ⟨m, Nat.lt_succ_self m, hm, hn⟩
    · obtain ⟨i, hi, hPi, hPi1⟩ := ih hm
      exact ⟨i, Nat.lt_succ_of_lt hi, hPi, hPi1⟩

private lemma exists_step_true {n : ℕ} {P : ℕ → Prop} (h0 : ¬ P 0) (hn : P n) :
    ∃ i < n, ¬ P i ∧ P (i + 1) := by
  induction n with
  | zero => exact (h0 hn).elim
  | succ m ih =>
    by_cases hm : P m
    · obtain ⟨i, hi, hPi, hPi1⟩ := ih hm
      exact ⟨i, Nat.lt_succ_of_lt hi, hPi, hPi1⟩
    · exact ⟨m, Nat.lt_succ_self m, hm, hn⟩

private lemma ofList_take_mul_drop {Λ : Type*} (w : FreeOrderedMonoid Λ) (k : ℕ) :
    ofList (w.toList.take k) * ofList (w.toList.drop k) = w := by
  rw [← ofList_append, List.take_append_drop, ofList_toList]

section ListSlices
variable {Λ : Type*} [Preorder Λ]

private lemma ofList_take_mono (l : List Λ) {a b : ℕ} (hab : a ≤ b) :
    ofList (l.take a) ≤ ofList (l.take b) := by
  have hsplit : l.take b = l.take a ++ (l.take b).drop a := by
    have htake : (l.take b).take a = l.take a := by
      rw [List.take_take, Nat.min_eq_left hab]
    simpa only [htake] using (List.take_append_drop a (l.take b)).symm
  rw [hsplit, ofList_append]
  exact le_mul_right _ _

private lemma ofList_drop_anti (l : List Λ) {a b : ℕ} (hab : a ≤ b) :
    ofList (l.drop b) ≤ ofList (l.drop a) := by
  have hsplit : l.drop a = (l.drop a).take (b - a) ++ l.drop b := by
    have hdrop : (l.drop a).drop (b - a) = l.drop b := by
      rw [List.drop_drop, Nat.add_sub_of_le hab]
    simpa only [hdrop] using (List.take_append_drop (b - a) (l.drop a)).symm
  rw [hsplit, ofList_append]
  exact le_mul_left _ _

end ListSlices

section PartialOrder
variable {Λ : Type*} [PartialOrder Λ]

/-- Lower-cone multiplicativity in `FreeOrderedMonoid Λ`: for any word sets `X` and `Y`
(including empty sets), $(XY)^\nabla = X^\nabla Y^\nabla$. -/
theorem lowerBounds_mul (X Y : Set (FreeOrderedMonoid Λ)) :
    lowerBounds (X * Y) = lowerBounds X * lowerBounds Y := by
  refine Set.Subset.antisymm ?_ ?_
  · intro w hw
    by_contra hnot
    have h1X : (1 : FreeOrderedMonoid Λ) ∈ lowerBounds X := fun _ _ ↦ one_le _
    have h1Y : (1 : FreeOrderedMonoid Λ) ∈ lowerBounds Y := fun _ _ ↦ one_le _
    have h0X : ofList (w.toList.take 0) ∈ lowerBounds X := by
      simpa only [List.take_zero, ofList_nil] using h1X
    have hnY : ofList (w.toList.drop w.toList.length) ∈ lowerBounds Y := by
      simpa only [List.drop_length, ofList_nil] using h1Y
    have hnX : ofList (w.toList.take w.toList.length) ∉ lowerBounds X := by
      intro hmem
      apply hnot
      have hw_eq : ofList (w.toList.take w.toList.length) * 1 = w := by
        simp only [List.take_length, ofList_toList, mul_one]
      exact ⟨ofList (w.toList.take w.toList.length), hmem, 1, h1Y, hw_eq⟩
    have h0Y : ofList (w.toList.drop 0) ∉ lowerBounds Y := by
      intro hmem
      apply hnot
      have hw_eq : 1 * ofList (w.toList.drop 0) = w := by
        simp only [List.drop_zero, ofList_toList, one_mul]
      exact ⟨1, h1X, ofList (w.toList.drop 0), hmem, hw_eq⟩
    obtain ⟨i, -, hi_mem, hi_not⟩ :=
      exists_step_false (P := fun k ↦ ofList (w.toList.take k) ∈ lowerBounds X) h0X hnX
    obtain ⟨r, -, hr_not, hr1_mem⟩ :=
      exists_step_true (P := fun k ↦ ofList (w.toList.drop k) ∈ lowerBounds Y) h0Y hnY
    have hir : i ≤ r := by
      by_contra hlt
      have hle : r + 1 ≤ i := Nat.succ_le_of_lt (Nat.lt_of_not_ge hlt)
      have hdrop_i : ofList (w.toList.drop i) ∈ lowerBounds Y := fun y hy ↦
        (ofList_drop_anti w.toList hle).trans (hr1_mem hy)
      exact hnot ⟨ofList (w.toList.take i), hi_mem, ofList (w.toList.drop i), hdrop_i,
        ofList_take_mul_drop w i⟩
    have hx_ex : ∃ x ∈ X, ¬ ofList (w.toList.take (i + 1)) ≤ x := by
      by_contra hall
      push Not at hall
      exact hi_not hall
    have hy_ex : ∃ y ∈ Y, ¬ ofList (w.toList.drop r) ≤ y := by
      by_contra hall
      push Not at hall
      exact hr_not hall
    obtain ⟨x, hx, hnx⟩ := hx_ex
    obtain ⟨y, hy, hny⟩ := hy_ex
    obtain ⟨w₁, w₂, hw_eq, hw₁, hw₂⟩ := le_mul_iff.mp (hw (Set.mul_mem_mul hx hy))
    have hl_eq : w.toList = w₁.toList ++ w₂.toList := by
      simpa only [toList_mul] using congrArg toList hw_eq
    let k := w₁.toList.length
    have htake_k : ofList (w.toList.take k) = w₁ := by
      rw [hl_eq, List.take_left, ofList_toList]
    have hdrop_k : ofList (w.toList.drop k) = w₂ := by
      rw [hl_eq, List.drop_left, ofList_toList]
    rcases show i + 1 ≤ k ∨ k ≤ r by omega with hik | hkr
    · exact hnx (((ofList_take_mono w.toList hik).trans htake_k.le).trans hw₁)
    · exact hny (((ofList_drop_anti w.toList hkr).trans hdrop_k.le).trans hw₂)
  · rintro _ ⟨u, hu, v, hv, rfl⟩ _ ⟨x, hx, y, hy, rfl⟩
    exact FreeOrderedMonoid.mul_le_mul' (hu hx) (hv hy)

/-- Upper-cone multiplicativity in `FreeOrderedMonoid Λ`: for nonempty word sets `X` and `Y`,
$(XY)^\Delta = X^\Delta Y^\Delta$. -/
theorem upperBounds_mul {X Y : Set (FreeOrderedMonoid Λ)} (hX : X.Nonempty) (hY : Y.Nonempty) :
    upperBounds (X * Y) = upperBounds X * upperBounds Y := by
  refine Set.Subset.antisymm ?_ ?_
  · intro z hz
    by_contra hnot
    obtain ⟨x₀, hx₀⟩ := hX
    obtain ⟨y₀, hy₀⟩ := hY
    have hzX : z ∈ upperBounds X := fun x hx ↦
      (le_mul_right x y₀).trans (hz (Set.mul_mem_mul hx hy₀))
    have hzY : z ∈ upperBounds Y := fun y hy ↦
      (le_mul_left y x₀).trans (hz (Set.mul_mem_mul hx₀ hy))
    have hnX : ofList (z.toList.take z.toList.length) ∈ upperBounds X := by
      simpa only [List.take_length, ofList_toList] using hzX
    have h0Y : ofList (z.toList.drop 0) ∈ upperBounds Y := by
      simpa only [List.drop_zero, ofList_toList] using hzY
    have h0X : ofList (z.toList.take 0) ∉ upperBounds X := by
      intro hmem
      apply hnot
      have hz_eq : ofList (z.toList.take 0) * z = z := by
        simp only [List.take_zero, ofList_nil, one_mul]
      exact ⟨ofList (z.toList.take 0), hmem, z, hzY, hz_eq⟩
    have hnY : ofList (z.toList.drop z.toList.length) ∉ upperBounds Y := by
      intro hmem
      apply hnot
      have hz_eq : z * ofList (z.toList.drop z.toList.length) = z := by
        simp only [List.drop_length, ofList_nil, mul_one]
      exact ⟨z, hzX, ofList (z.toList.drop z.toList.length), hmem, hz_eq⟩
    obtain ⟨i, -, hi_not, hi1_mem⟩ :=
      exists_step_true (P := fun k ↦ ofList (z.toList.take k) ∈ upperBounds X) h0X hnX
    obtain ⟨r, -, hr_mem, hr1_not⟩ :=
      exists_step_false (P := fun k ↦ ofList (z.toList.drop k) ∈ upperBounds Y) h0Y hnY
    have hri : r ≤ i := by
      by_contra hlt
      have hle : i + 1 ≤ r := Nat.succ_le_of_lt (Nat.lt_of_not_ge hlt)
      have hdrop_i1 : ofList (z.toList.drop (i + 1)) ∈ upperBounds Y := fun y hy ↦
        (hr_mem hy).trans (ofList_drop_anti z.toList hle)
      exact hnot ⟨ofList (z.toList.take (i + 1)), hi1_mem, ofList (z.toList.drop (i + 1)),
        hdrop_i1, ofList_take_mul_drop z (i + 1)⟩
    have hx_ex : ∃ x ∈ X, ¬ x ≤ ofList (z.toList.take i) := by
      by_contra hall
      push Not at hall
      exact hi_not hall
    have hy_ex : ∃ y ∈ Y, ¬ y ≤ ofList (z.toList.drop (r + 1)) := by
      by_contra hall
      push Not at hall
      exact hr1_not hall
    obtain ⟨x, hx, hnx⟩ := hx_ex
    obtain ⟨y, hy, hny⟩ := hy_ex
    obtain ⟨z₁, z₂, hz_eq, hz₁, hz₂⟩ := mul_le_iff.mp (hz (Set.mul_mem_mul hx hy))
    have hl_eq : z.toList = z₁.toList ++ z₂.toList := by
      simpa only [toList_mul] using congrArg toList hz_eq
    let k := z₁.toList.length
    have htake_k : ofList (z.toList.take k) = z₁ := by
      rw [hl_eq, List.take_left, ofList_toList]
    have hdrop_k : ofList (z.toList.drop k) = z₂ := by
      rw [hl_eq, List.drop_left, ofList_toList]
    rcases show k ≤ i ∨ r + 1 ≤ k by omega with hki | hrk
    · exact hnx (hz₁.trans (htake_k ▸ ofList_take_mono z.toList hki))
    · exact hny (hz₂.trans (hdrop_k ▸ ofList_drop_anti z.toList hrk))
  · rintro _ ⟨u, hu, v, hv, rfl⟩ _ ⟨x, hx, y, hy, rfl⟩
    exact FreeOrderedMonoid.mul_le_mul' (hu hx) (hv hy)

/-- The MacNeille upper closure preserves pointwise word multiplication unconditionally for all
subsets `X` and `Y` of `FreeOrderedMonoid Λ`: $(XY)^{\nabla\Delta} = X^{\nabla\Delta}
Y^{\nabla\Delta}$. -/
theorem macNeilleUpperClosure_mul (X Y : Set (FreeOrderedMonoid Λ)) :
    macNeilleUpperClosure (X * Y) = macNeilleUpperClosure X * macNeilleUpperClosure Y := by
  rw [macNeilleUpperClosure_def, macNeilleUpperClosure_def, macNeilleUpperClosure_def,
    lowerBounds_mul, upperBounds_mul ⟨1, fun _ _ ↦ one_le _⟩ ⟨1, fun _ _ ↦ one_le _⟩]

/-- For nonempty word sets `X` and `Y` in `FreeOrderedMonoid Λ`, the Dedekind–MacNeille lower
closure `Order.dmClosure` preserves pointwise multiplication:
$(XY)^{\Delta\nabla} = X^{\Delta\nabla} Y^{\Delta\nabla}$. -/
theorem dmClosure_mul {X Y : Set (FreeOrderedMonoid Λ)} (hX : X.Nonempty) (hY : Y.Nonempty) :
    Order.dmClosure (FreeOrderedMonoid Λ) (X * Y) =
      Order.dmClosure (FreeOrderedMonoid Λ) X * Order.dmClosure (FreeOrderedMonoid Λ) Y := by
  rw [Order.dmClosure_apply, Order.dmClosure_apply, Order.dmClosure_apply,
    upperBounds_mul hX hY, lowerBounds_mul]

/-- MacNeille closed upper sets in `FreeOrderedMonoid Λ` are closed under pointwise word
multiplication. -/
theorem IsMacNeilleClosedUpper.mul {Y₁ Y₂ : Set (FreeOrderedMonoid Λ)}
    (h₁ : IsMacNeilleClosedUpper Y₁) (h₂ : IsMacNeilleClosedUpper Y₂) :
    IsMacNeilleClosedUpper (Y₁ * Y₂) := by
  rw [isMacNeilleClosedUpper_iff_macNeilleUpperClosure_eq] at h₁ h₂ ⊢
  rw [macNeilleUpperClosure_mul, h₁, h₂]

/-- Normal cuts (`Order.IsNormalCut`) in `FreeOrderedMonoid Λ` are closed under pointwise word
multiplication. -/
theorem isNormalCut_mul {W₁ W₂ : Set (FreeOrderedMonoid Λ)}
    (h₁ : Order.IsNormalCut W₁) (h₂ : Order.IsNormalCut W₂) :
    Order.IsNormalCut (W₁ * W₂) := by
  have h₁_ne : W₁.Nonempty := ⟨1, by
    rw [← Order.isNormalCut_iff_dmClosure_eq.mp h₁, Order.mem_dmClosure_iff]
    exact fun _ _ ↦ one_le _⟩
  have h₂_ne : W₂.Nonempty := ⟨1, by
    rw [← Order.isNormalCut_iff_dmClosure_eq.mp h₂, Order.mem_dmClosure_iff]
    exact fun _ _ ↦ one_le _⟩
  rw [Order.isNormalCut_iff_dmClosure_eq] at h₁ h₂ ⊢
  rw [dmClosure_mul h₁_ne h₂_ne, h₁, h₂]

end PartialOrder

/-- Sharpness witness for the nonemptiness hypotheses of `dmClosure_mul`: over `SignAlphabet`,
$(\emptyset \cdot \{+\})^{\Delta\nabla} = \{1\}$ whereas
$\emptyset^{\Delta\nabla} \cdot \{+\}^{\Delta\nabla} = \{1, +\}$. -/
theorem dmClosure_empty_mul_singleton_ne :
    Order.dmClosure (FreeOrderedMonoid SignAlphabet)
        ((∅ : Set (FreeOrderedMonoid SignAlphabet)) * {of .plus}) ≠
      Order.dmClosure (FreeOrderedMonoid SignAlphabet) ∅ *
        Order.dmClosure (FreeOrderedMonoid SignAlphabet) {of .plus} := by
  intro h
  have hmem_rhs :
      of SignAlphabet.plus ∈
        Order.dmClosure (FreeOrderedMonoid SignAlphabet) ∅ *
          Order.dmClosure (FreeOrderedMonoid SignAlphabet) {of .plus} :=
    ⟨1, Order.mem_dmClosure_iff.mpr fun _ _ ↦ one_le _,
      of .plus, Order.subset_dmClosure _ (Set.mem_singleton _), one_mul _⟩
  rw [← h, Set.empty_mul, Order.mem_dmClosure_iff] at hmem_rhs
  exact of_ne_one SignAlphabet.plus (le_one_iff.mp (hmem_rhs 1 fun _ hx ↦ hx.elim))

end ConeMultiplication

/-! ### 2. Monoid, complete lattice, and distributivity on MacNeille closed upper sets -/

section ClosedUpperLatticeMonoid

private lemma set_mul_iUnion {Λ I : Type*} (A : Set (FreeOrderedMonoid Λ))
    (B : I → Set (FreeOrderedMonoid Λ)) :
    A * (⋃ i, B i) = ⋃ i, (A * B i) := by
  ext w
  simp only [Set.mem_mul, Set.mem_iUnion]
  exact ⟨fun ⟨a, ha, b, ⟨i, hb⟩, hw⟩ ↦ ⟨i, a, ha, b, hb, hw⟩,
    fun ⟨i, a, ha, b, hb, hw⟩ ↦ ⟨a, ha, b, ⟨i, hb⟩, hw⟩⟩

private lemma set_iUnion_mul {Λ I : Type*} (A : I → Set (FreeOrderedMonoid Λ))
    (B : Set (FreeOrderedMonoid Λ)) :
    (⋃ i, A i) * B = ⋃ i, (A i * B) := by
  ext w
  simp only [Set.mem_mul, Set.mem_iUnion]
  exact ⟨fun ⟨a, ⟨i, ha⟩, b, hb, hw⟩ ↦ ⟨i, a, ha, b, hb, hw⟩,
    fun ⟨i, a, ha, b, hb, hw⟩ ↦ ⟨a, ⟨i, ha⟩, b, hb, hw⟩⟩

section PartialOrder
variable {Λ : Type*} [PartialOrder Λ]

/-- Concatenation monoid structure on the subtype of MacNeille closed upper sets of
`FreeOrderedMonoid Λ`, with identity element `Set.univ` and pointwise word multiplication. -/
instance instMonoidSubtypeIsMacNeilleClosedUpper :
    Monoid {Y : Set (FreeOrderedMonoid Λ) // IsMacNeilleClosedUpper Y} where
  mul Y₁ Y₂ := ⟨Y₁.1 * Y₂.1, Y₁.2.mul Y₂.2⟩
  one := ⟨Set.univ, isMacNeilleClosedUpper_univ⟩
  mul_assoc Y₁ Y₂ Y₃ := Subtype.ext (mul_assoc Y₁.1 Y₂.1 Y₃.1)
  one_mul Y := Subtype.ext <| Set.Subset.antisymm
    (by rintro _ ⟨u, -, y, hy, rfl⟩; exact Y.2.isUpperSet (le_mul_left y u) hy)
    fun y hy ↦ ⟨1, trivial, y, hy, one_mul y⟩
  mul_one Y := Subtype.ext <| Set.Subset.antisymm
    (by rintro _ ⟨y, hy, u, -, rfl⟩; exact Y.2.isUpperSet (le_mul_right y u) hy)
    fun y hy ↦ ⟨y, hy, 1, trivial, mul_one y⟩

@[simp]
theorem coe_one_subtypeIsMacNeilleClosedUpper :
    ((1 : {Y : Set (FreeOrderedMonoid Λ) // IsMacNeilleClosedUpper Y}) :
      Set (FreeOrderedMonoid Λ)) = Set.univ := rfl

@[simp, grind =]
theorem coe_mul_subtypeIsMacNeilleClosedUpper
    (Y₁ Y₂ : {Y : Set (FreeOrderedMonoid Λ) // IsMacNeilleClosedUpper Y}) :
    ((Y₁ * Y₂ : {Y : Set (FreeOrderedMonoid Λ) // IsMacNeilleClosedUpper Y}) :
      Set (FreeOrderedMonoid Λ)) = Y₁.1 * Y₂.1 := rfl

/-- Complete lattice structure on `{Y : Set (FreeOrderedMonoid Λ) // IsMacNeilleClosedUpper Y}`
ordered by set inclusion (dual to `DedekindCut (FreeOrderedMonoid Λ)` via
`dedekindCutOrderIsoClosedUpper`), with infima given by set-theoretic intersections and suprema
given by MacNeille upper closures of unions. -/
instance instCompleteLatticeSubtypeIsMacNeilleClosedUpper :
    CompleteLattice {Y : Set (FreeOrderedMonoid Λ) // IsMacNeilleClosedUpper Y} where
  __ := (inferInstance : PartialOrder {Y : Set (FreeOrderedMonoid Λ) // IsMacNeilleClosedUpper Y})
  inf Y₁ Y₂ := ⟨Y₁.1 ∩ Y₂.1, Y₁.2.inter Y₂.2⟩
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ h₁ h₂ := Set.subset_inter h₁ h₂
  sup Y₁ Y₂ := ⟨macNeilleUpperClosure (Y₁.1 ∪ Y₂.1), isMacNeilleClosedUpper_macNeilleUpperClosure _⟩
  le_sup_left _ _ := Set.subset_union_left.trans (subset_macNeilleUpperClosure _)
  le_sup_right _ _ := Set.subset_union_right.trans (subset_macNeilleUpperClosure _)
  sup_le _ _ Z h₁ h₂ :=
    (macNeilleUpperClosure_mono (Set.union_subset h₁ h₂)).trans
      (isMacNeilleClosedUpper_iff_macNeilleUpperClosure_eq.mp Z.2).subset
  top := ⟨Set.univ, isMacNeilleClosedUpper_univ⟩
  le_top _ := Set.subset_univ _
  bot := ⟨macNeilleUpperClosure ∅, isMacNeilleClosedUpper_macNeilleUpperClosure ∅⟩
  bot_le Z :=
    (macNeilleUpperClosure_mono (Set.empty_subset _)).trans
      (isMacNeilleClosedUpper_iff_macNeilleUpperClosure_eq.mp Z.2).subset
  sInf S := ⟨⋂ Y ∈ S, Y.1,
    Set.Subset.antisymm
      (Set.subset_iInter₂ fun Y hY ↦
        (macNeilleUpperClosure_mono (Set.biInter_subset_of_mem hY)).trans
          (isMacNeilleClosedUpper_iff_macNeilleUpperClosure_eq.mp Y.2).subset)
      (subset_macNeilleUpperClosure _)⟩
  isGLB_sInf _ :=
    ⟨fun _ hY ↦ Set.biInter_subset_of_mem hY, fun _ hZ ↦ Set.subset_iInter₂ fun _ hY ↦ hZ hY⟩
  sSup S := ⟨macNeilleUpperClosure (⋃ Y ∈ S, Y.1), isMacNeilleClosedUpper_macNeilleUpperClosure _⟩
  isLUB_sSup S :=
    ⟨fun _ hY ↦ (Set.subset_biUnion_of_mem (u := fun W : {Y // IsMacNeilleClosedUpper Y} ↦ W.1)
        hY).trans (subset_macNeilleUpperClosure _),
      fun Z hZ ↦ (macNeilleUpperClosure_mono
        (Set.iUnion₂_subset fun (Y : {Y // IsMacNeilleClosedUpper Y}) (hY : Y ∈ S) ↦
          @hZ Y hY)).trans
        (isMacNeilleClosedUpper_iff_macNeilleUpperClosure_eq.mp Z.2).subset⟩

@[simp] theorem coe_top_subtypeIsMacNeilleClosedUpper :
    ((⊤ : {Y : Set (FreeOrderedMonoid Λ) // IsMacNeilleClosedUpper Y}) :
      Set (FreeOrderedMonoid Λ)) = Set.univ := rfl

@[simp] theorem coe_bot_subtypeIsMacNeilleClosedUpper :
    ((⊥ : {Y : Set (FreeOrderedMonoid Λ) // IsMacNeilleClosedUpper Y}) :
      Set (FreeOrderedMonoid Λ)) = macNeilleUpperClosure ∅ := rfl

@[simp, grind =] theorem coe_inf_subtypeIsMacNeilleClosedUpper
    (Y₁ Y₂ : {Y : Set (FreeOrderedMonoid Λ) // IsMacNeilleClosedUpper Y}) :
    ((Y₁ ⊓ Y₂ : {Y : Set (FreeOrderedMonoid Λ) // IsMacNeilleClosedUpper Y}) :
      Set (FreeOrderedMonoid Λ)) = Y₁.1 ∩ Y₂.1 := rfl

@[simp, grind =] theorem coe_sup_subtypeIsMacNeilleClosedUpper
    (Y₁ Y₂ : {Y : Set (FreeOrderedMonoid Λ) // IsMacNeilleClosedUpper Y}) :
    ((Y₁ ⊔ Y₂ : {Y : Set (FreeOrderedMonoid Λ) // IsMacNeilleClosedUpper Y}) :
      Set (FreeOrderedMonoid Λ)) = macNeilleUpperClosure (Y₁.1 ∪ Y₂.1) := rfl

@[simp, grind =] theorem coe_sInf_subtypeIsMacNeilleClosedUpper
    (S : Set {Y : Set (FreeOrderedMonoid Λ) // IsMacNeilleClosedUpper Y}) :
    ((sInf S : {Y : Set (FreeOrderedMonoid Λ) // IsMacNeilleClosedUpper Y}) :
      Set (FreeOrderedMonoid Λ)) = ⋂ Y ∈ S, Y.1 := rfl

@[simp, grind =] theorem coe_sSup_subtypeIsMacNeilleClosedUpper
    (S : Set {Y : Set (FreeOrderedMonoid Λ) // IsMacNeilleClosedUpper Y}) :
    ((sSup S : {Y : Set (FreeOrderedMonoid Λ) // IsMacNeilleClosedUpper Y}) :
      Set (FreeOrderedMonoid Λ)) = macNeilleUpperClosure (⋃ Y ∈ S, Y.1) := rfl

@[simp, grind =] theorem coe_iInf_subtypeIsMacNeilleClosedUpper {I : Type*}
    (Z : I → {Y : Set (FreeOrderedMonoid Λ) // IsMacNeilleClosedUpper Y}) :
    ((⨅ i, Z i : {Y : Set (FreeOrderedMonoid Λ) // IsMacNeilleClosedUpper Y}) :
      Set (FreeOrderedMonoid Λ)) = ⋂ i, (Z i).1 :=
  Set.biInter_range

@[simp, grind =] theorem coe_iSup_subtypeIsMacNeilleClosedUpper {I : Type*}
    (Z : I → {Y : Set (FreeOrderedMonoid Λ) // IsMacNeilleClosedUpper Y}) :
    ((⨆ i, Z i : {Y : Set (FreeOrderedMonoid Λ) // IsMacNeilleClosedUpper Y}) :
      Set (FreeOrderedMonoid Λ)) = closedUnion (fun i ↦ (Z i).1) := by
  change macNeilleUpperClosure (⋃ Y ∈ Set.range Z, Y.1) = closedUnion (fun i ↦ (Z i).1)
  rw [Set.biUnion_range, closedUnion_def]

private lemma upperBounds_iUnion_eq {I : Type*} (f : I → Set (FreeOrderedMonoid Λ)) :
    upperBounds (⋃ i, f i) = ⋂ i, upperBounds (f i) := by
  ext x
  simp only [Set.mem_iInter]
  exact ⟨fun h i a ha ↦ h (Set.mem_iUnion.mpr ⟨i, ha⟩),
    fun h a ha ↦ let ⟨i, hi⟩ := Set.mem_iUnion.mp ha; h i hi⟩

/-- Left distributivity of word-set multiplication over nonempty intersections of MacNeille closed
upper sets: $Y (\bigcap_{i \in I} Z_i) = \bigcap_{i \in I} Y Z_i$ whenever `I` is nonempty. -/
theorem mul_iInter_of_isMacNeilleClosedUpper {I : Type*} [Nonempty I]
    {Y : Set (FreeOrderedMonoid Λ)} {Z : I → Set (FreeOrderedMonoid Λ)}
    (hY : IsMacNeilleClosedUpper Y) (hZ : ∀ i, IsMacNeilleClosedUpper (Z i)) :
    Y * (⋂ i, Z i) = ⋂ i, (Y * Z i) := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have hY_ne : (lowerBounds Y).Nonempty := ⟨1, fun _ _ ↦ one_le _⟩
  have hZi_ne : ∀ i, (lowerBounds (Z i)).Nonempty := fun _ ↦ ⟨1, fun _ _ ↦ one_le _⟩
  have hU_ne : (⋃ i, lowerBounds (Z i)).Nonempty :=
    ⟨1, Set.mem_iUnion.mpr ⟨i₀, fun _ _ ↦ one_le _⟩⟩
  have hInter : (⋂ i, Z i) = upperBounds (⋃ i, lowerBounds (Z i)) := by
    calc (⋂ i, Z i)
      _ = ⋂ i, upperBounds (lowerBounds (Z i)) :=
          Set.iInter_congr fun i ↦ (isMacNeilleClosedUpper_iff.mp (hZ i)).symm
      _ = upperBounds (⋃ i, lowerBounds (Z i)) := (upperBounds_iUnion_eq _).symm
  calc Y * (⋂ i, Z i)
    _ = upperBounds (lowerBounds Y) * upperBounds (⋃ i, lowerBounds (Z i)) :=
        congrArg₂ (· * ·) (isMacNeilleClosedUpper_iff.mp hY).symm hInter
    _ = upperBounds (lowerBounds Y * (⋃ i, lowerBounds (Z i))) :=
        (upperBounds_mul hY_ne hU_ne).symm
    _ = upperBounds (⋃ i, (lowerBounds Y * lowerBounds (Z i))) := by
        rw [set_mul_iUnion]
    _ = ⋂ i, upperBounds (lowerBounds Y * lowerBounds (Z i)) :=
        upperBounds_iUnion_eq _
    _ = ⋂ i, (upperBounds (lowerBounds Y) * upperBounds (lowerBounds (Z i))) :=
        Set.iInter_congr fun i ↦ upperBounds_mul hY_ne (hZi_ne i)
    _ = ⋂ i, (Y * Z i) :=
        Set.iInter_congr fun i ↦
          congrArg₂ (· * ·) (isMacNeilleClosedUpper_iff.mp hY)
            (isMacNeilleClosedUpper_iff.mp (hZ i))

/-- Right distributivity of word-set multiplication over nonempty intersections of MacNeille closed
upper sets: $(\bigcap_{i \in I} Z_i) Y = \bigcap_{i \in I} Z_i Y$ whenever `I` is nonempty. -/
theorem iInter_mul_of_isMacNeilleClosedUpper {I : Type*} [Nonempty I]
    {Y : Set (FreeOrderedMonoid Λ)} {Z : I → Set (FreeOrderedMonoid Λ)}
    (hY : IsMacNeilleClosedUpper Y) (hZ : ∀ i, IsMacNeilleClosedUpper (Z i)) :
    (⋂ i, Z i) * Y = ⋂ i, (Z i * Y) := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have hY_ne : (lowerBounds Y).Nonempty := ⟨1, fun _ _ ↦ one_le _⟩
  have hZi_ne : ∀ i, (lowerBounds (Z i)).Nonempty := fun _ ↦ ⟨1, fun _ _ ↦ one_le _⟩
  have hU_ne : (⋃ i, lowerBounds (Z i)).Nonempty :=
    ⟨1, Set.mem_iUnion.mpr ⟨i₀, fun _ _ ↦ one_le _⟩⟩
  have hInter : (⋂ i, Z i) = upperBounds (⋃ i, lowerBounds (Z i)) := by
    calc (⋂ i, Z i)
      _ = ⋂ i, upperBounds (lowerBounds (Z i)) :=
          Set.iInter_congr fun i ↦ (isMacNeilleClosedUpper_iff.mp (hZ i)).symm
      _ = upperBounds (⋃ i, lowerBounds (Z i)) := (upperBounds_iUnion_eq _).symm
  calc (⋂ i, Z i) * Y
    _ = upperBounds (⋃ i, lowerBounds (Z i)) * upperBounds (lowerBounds Y) :=
        congrArg₂ (· * ·) hInter (isMacNeilleClosedUpper_iff.mp hY).symm
    _ = upperBounds ((⋃ i, lowerBounds (Z i)) * lowerBounds Y) :=
        (upperBounds_mul hU_ne hY_ne).symm
    _ = upperBounds (⋃ i, (lowerBounds (Z i) * lowerBounds Y)) := by
        rw [set_iUnion_mul]
    _ = ⋂ i, upperBounds (lowerBounds (Z i) * lowerBounds Y) :=
        upperBounds_iUnion_eq _
    _ = ⋂ i, (upperBounds (lowerBounds (Z i)) * upperBounds (lowerBounds Y)) :=
        Set.iInter_congr fun i ↦ upperBounds_mul (hZi_ne i) hY_ne
    _ = ⋂ i, (Z i * Y) :=
        Set.iInter_congr fun i ↦
          congrArg₂ (· * ·) (isMacNeilleClosedUpper_iff.mp (hZ i))
            (isMacNeilleClosedUpper_iff.mp hY)

/-- Left distributivity of multiplication over nonempty `iInf` in the complete lattice of MacNeille
closed upper sets. -/
theorem mul_iInf_subtypeIsMacNeilleClosedUpper {I : Type*} [Nonempty I]
    (Y : {W : Set (FreeOrderedMonoid Λ) // IsMacNeilleClosedUpper W})
    (Z : I → {W : Set (FreeOrderedMonoid Λ) // IsMacNeilleClosedUpper W}) :
    Y * (⨅ i, Z i) = ⨅ i, (Y * Z i) :=
  Subtype.ext <| by
    rw [coe_mul_subtypeIsMacNeilleClosedUpper, coe_iInf_subtypeIsMacNeilleClosedUpper,
      coe_iInf_subtypeIsMacNeilleClosedUpper]
    exact mul_iInter_of_isMacNeilleClosedUpper Y.2 fun i ↦ (Z i).2

/-- Right distributivity of multiplication over nonempty `iInf` in the complete lattice of MacNeille
closed upper sets. -/
theorem iInf_mul_subtypeIsMacNeilleClosedUpper {I : Type*} [Nonempty I]
    (Y : {W : Set (FreeOrderedMonoid Λ) // IsMacNeilleClosedUpper W})
    (Z : I → {W : Set (FreeOrderedMonoid Λ) // IsMacNeilleClosedUpper W}) :
    (⨅ i, Z i) * Y = ⨅ i, (Z i * Y) :=
  Subtype.ext <| by
    rw [coe_mul_subtypeIsMacNeilleClosedUpper, coe_iInf_subtypeIsMacNeilleClosedUpper,
      coe_iInf_subtypeIsMacNeilleClosedUpper]
    exact iInter_mul_of_isMacNeilleClosedUpper Y.2 fun i ↦ (Z i).2

/-- Left distributivity of multiplication over arbitrary `iSup` (`closedUnion`) in the complete
lattice of MacNeille closed upper sets. -/
theorem mul_iSup_subtypeIsMacNeilleClosedUpper {I : Type*}
    (Y : {W : Set (FreeOrderedMonoid Λ) // IsMacNeilleClosedUpper W})
    (Z : I → {W : Set (FreeOrderedMonoid Λ) // IsMacNeilleClosedUpper W}) :
    Y * (⨆ i, Z i) = ⨆ i, (Y * Z i) :=
  Subtype.ext <| by
    calc (Y * (⨆ i, Z i)).1
      _ = Y.1 * macNeilleUpperClosure (⋃ i, (Z i).1) := by
          rw [coe_mul_subtypeIsMacNeilleClosedUpper, coe_iSup_subtypeIsMacNeilleClosedUpper,
            closedUnion_def]
      _ = macNeilleUpperClosure Y.1 * macNeilleUpperClosure (⋃ i, (Z i).1) :=
          congrArg (· * _) (isMacNeilleClosedUpper_iff_macNeilleUpperClosure_eq.mp Y.2).symm
      _ = macNeilleUpperClosure (Y.1 * (⋃ i, (Z i).1)) :=
          (macNeilleUpperClosure_mul Y.1 _).symm
      _ = macNeilleUpperClosure (⋃ i, (Y.1 * (Z i).1)) := by
          rw [set_mul_iUnion]
      _ = (⨆ i, (Y * Z i)).1 := by rw [coe_iSup_subtypeIsMacNeilleClosedUpper, closedUnion_def]; rfl

/-- Right distributivity of multiplication over arbitrary `iSup` (`closedUnion`) in the complete
lattice of MacNeille closed upper sets. -/
theorem iSup_mul_subtypeIsMacNeilleClosedUpper {I : Type*}
    (Y : {W : Set (FreeOrderedMonoid Λ) // IsMacNeilleClosedUpper W})
    (Z : I → {W : Set (FreeOrderedMonoid Λ) // IsMacNeilleClosedUpper W}) :
    (⨆ i, Z i) * Y = ⨆ i, (Z i * Y) :=
  Subtype.ext <| by
    calc ((⨆ i, Z i) * Y).1
      _ = macNeilleUpperClosure (⋃ i, (Z i).1) * Y.1 := by
          rw [coe_mul_subtypeIsMacNeilleClosedUpper, coe_iSup_subtypeIsMacNeilleClosedUpper,
            closedUnion_def]
      _ = macNeilleUpperClosure (⋃ i, (Z i).1) * macNeilleUpperClosure Y.1 :=
          congrArg (_ * ·) (isMacNeilleClosedUpper_iff_macNeilleUpperClosure_eq.mp Y.2).symm
      _ = macNeilleUpperClosure ((⋃ i, (Z i).1) * Y.1) := (macNeilleUpperClosure_mul _ Y.1).symm
      _ = macNeilleUpperClosure (⋃ i, ((Z i).1 * Y.1)) := by rw [set_iUnion_mul]
      _ = (⨆ i, (Z i * Y)).1 := by rw [coe_iSup_subtypeIsMacNeilleClosedUpper, closedUnion_def]; rfl

/-- Left distributivity of word-set multiplication over arbitrary closed unions of MacNeille closed
upper sets (including over an empty index type `I`):
$Y (\bigsqcup_{i \in I} Z_i) = \bigsqcup_{i \in I} Y Z_i$. -/
theorem mul_closedUnion_of_isMacNeilleClosedUpper {I : Type*}
    {Y : Set (FreeOrderedMonoid Λ)} {Z : I → Set (FreeOrderedMonoid Λ)}
    (hY : IsMacNeilleClosedUpper Y) (hZ : ∀ i, IsMacNeilleClosedUpper (Z i)) :
    Y * closedUnion Z = closedUnion (fun i ↦ Y * Z i) := by
  simpa only [coe_mul_subtypeIsMacNeilleClosedUpper, coe_iSup_subtypeIsMacNeilleClosedUpper] using
    congrArg Subtype.val (mul_iSup_subtypeIsMacNeilleClosedUpper ⟨Y, hY⟩ fun i ↦ ⟨Z i, hZ i⟩)

/-- Right distributivity of word-set multiplication over arbitrary closed unions of MacNeille closed
upper sets (including over an empty index type `I`):
$(\bigsqcup_{i \in I} Z_i) Y = \bigsqcup_{i \in I} Z_i Y$. -/
theorem closedUnion_mul_of_isMacNeilleClosedUpper {I : Type*}
    {Y : Set (FreeOrderedMonoid Λ)} {Z : I → Set (FreeOrderedMonoid Λ)}
    (hY : IsMacNeilleClosedUpper Y) (hZ : ∀ i, IsMacNeilleClosedUpper (Z i)) :
    closedUnion Z * Y = closedUnion (fun i ↦ Z i * Y) := by
  simpa only [coe_mul_subtypeIsMacNeilleClosedUpper, coe_iSup_subtypeIsMacNeilleClosedUpper] using
    congrArg Subtype.val (iSup_mul_subtypeIsMacNeilleClosedUpper ⟨Y, hY⟩ fun i ↦ ⟨Z i, hZ i⟩)

end PartialOrder

end ClosedUpperLatticeMonoid

/-- Counterexample showing that intersection distributivity fails for an empty index set
`I = Empty`: over `SignAlphabet`, `Y = Set.Ici (of .plus)` is MacNeille closed and `Z = Empty.elim`
is vacuously a family of MacNeille closed upper sets, yet
`Y * (⋂ i, Z i) = Y ≠ Set.univ = ⋂ i, (Y * Z i)`. -/
theorem mul_iInter_empty_counterexample :
    IsMacNeilleClosedUpper (Set.Ici (of SignAlphabet.plus)) ∧
      (∀ i : Empty, IsMacNeilleClosedUpper
        ((Empty.elim : Empty → Set (FreeOrderedMonoid SignAlphabet)) i)) ∧
      Set.Ici (of SignAlphabet.plus) *
          (⋂ i : Empty, (Empty.elim : Empty → Set (FreeOrderedMonoid SignAlphabet)) i) ≠
        ⋂ i : Empty, (Set.Ici (of SignAlphabet.plus) *
          (Empty.elim : Empty → Set (FreeOrderedMonoid SignAlphabet)) i) := by
  refine ⟨isMacNeilleClosedUpper_Ici (of SignAlphabet.plus), fun i ↦ i.elim, fun h ↦ ?_⟩
  have h1_rhs : (1 : FreeOrderedMonoid SignAlphabet) ∈
      ⋂ i : Empty, (Set.Ici (of SignAlphabet.plus) *
        (Empty.elim : Empty → Set (FreeOrderedMonoid SignAlphabet)) i) :=
    Set.mem_iInter.mpr fun i ↦ i.elim
  rw [← h] at h1_rhs
  obtain ⟨u, hu, v, -, huv⟩ := h1_rhs
  obtain ⟨rfl, -⟩ := mul_eq_one.mp huv
  exact of_ne_one SignAlphabet.plus (le_one_iff.mp hu)

/-! ### 3. Concrete worked examples over `SignAlphabet` -/

section SignAlphabetExamples

private lemma prefix_le_of_append_cons_eq {Λ : Type*} [Preorder Λ]
    {l₁ l₂ r₁ r₂ : FreeOrderedMonoid Λ} {c₁ c₂ : Λ}
    (heq : l₁ * of c₁ * r₁ = l₂ * of c₂ * r₂) (hlen : l₁.toList.length < l₂.toList.length) :
    l₁ * of c₁ ≤ l₂ := by
  have hlst : (l₁.toList ++ [c₁]) ++ r₁.toList = l₂.toList ++ (c₂ :: r₂.toList) := by
    simpa only [toList_mul, toList_of, List.append_assoc, List.singleton_append] using
      congrArg toList heq
  have hlen1 : (l₁.toList ++ [c₁]).length ≤ l₂.toList.length := by
    simp only [List.length_append, List.length_singleton]
    omega
  have htake : l₂.toList.take (l₁.toList ++ [c₁]).length = l₁.toList ++ [c₁] := by
    have h := congrArg (List.take (l₁.toList ++ [c₁]).length) hlst
    rw [List.take_left, List.take_append_of_le_length hlen1] at h
    exact h.symm
  have hsplit : l₂ = (l₁ * of c₁) * ofList (l₂.toList.drop (l₁.toList ++ [c₁]).length) := by
    have hl₂ := (List.take_append_drop (l₁.toList ++ [c₁]).length l₂.toList).symm
    rw [htake] at hl₂
    calc l₂
      _ = ofList l₂.toList := (ofList_toList l₂).symm
      _ = ofList ((l₁.toList ++ [c₁]) ++ l₂.toList.drop (l₁.toList ++ [c₁]).length) :=
          congrArg ofList hl₂
      _ = (l₁ * of c₁) * ofList (l₂.toList.drop (l₁.toList ++ [c₁]).length) := by
          rw [ofList_append, ofList_append, ofList_toList, ofList_singleton]
  rw [hsplit]
  exact le_mul_right _ _

private lemma isCancellationStable_of_isMacNeilleClosedUpper {Λ : Type*} [PartialOrder Λ]
    {Z : Set (FreeOrderedMonoid Λ)} (hZ : IsMacNeilleClosedUpper Z) :
    IsCancellationStable Z := by
  rw [isCancellationStable_iff]
  intro y z α β hinc hα hβ
  rw [← isMacNeilleClosedUpper_iff.mp hZ]
  intro l hl
  obtain ⟨p₁, r₁, rfl, hp₁, hr₁⟩ := le_mul_iff.mp (hl hα)
  obtain ⟨l₁, m₁, rfl, hl₁, hm₁⟩ := le_mul_iff.mp hp₁
  rcases le_of_iff.mp hm₁ with rfl | ⟨c₁, rfl, hc₁⟩
  · simpa only [mul_one] using FreeOrderedMonoid.mul_le_mul' hl₁ hr₁
  · obtain ⟨p₂, r₂, heq, hp₂, hr₂⟩ := le_mul_iff.mp (hl hβ)
    obtain ⟨l₂, m₂, rfl, hl₂, hm₂⟩ := le_mul_iff.mp hp₂
    rcases le_of_iff.mp hm₂ with rfl | ⟨c₂, rfl, hc₂⟩
    · rw [heq, mul_one]
      exact FreeOrderedMonoid.mul_le_mul' hl₂ hr₂
    · rcases lt_trichotomy l₁.toList.length l₂.toList.length with hlt | heq_len | hgt
      · exact FreeOrderedMonoid.mul_le_mul'
          ((prefix_le_of_append_cons_eq heq hlt).trans hl₂) hr₁
      · have hlst : l₁.toList ++ (c₁ :: r₁.toList) = l₂.toList ++ (c₂ :: r₂.toList) := by
          simpa only [mul_assoc, toList_mul, toList_of, List.singleton_append] using
            congrArg toList heq
        have hcons : c₁ :: r₁.toList = c₂ :: r₂.toList := (List.append_inj hlst heq_len).2
        have hc_eq : c₁ = c₂ := (List.cons.inj hcons).1
        refine (areIncompatible_iff.mp hinc ⟨c₁, ?_⟩).elim
        rintro d (rfl | rfl)
        · exact hc₁
        · exact hc_eq ▸ hc₂
      · rw [heq]
        exact FreeOrderedMonoid.mul_le_mul'
          ((prefix_le_of_append_cons_eq heq.symm hgt).trans hl₁) hr₂

private lemma signAlphabet_mp_pm_le_imp {y : FreeOrderedMonoid SignAlphabet}
    (hmp : ofList [.minus, .plus] ≤ y) (hpm : ofList [.plus, .minus] ≤ y) :
    ofList [.plus, .minus, .plus] ≤ y ∨ ofList [.minus, .plus, .minus] ≤ y := by
  induction y using FreeOrderedMonoid.inductionOn with
  | one => exact absurd (le_one_iff.mp hmp) (by decide)
  | of_mul a y' _ =>
    rcases a with _ | _
    · rw [ofList_cons, of_mul_le_of_mul_iff] at hmp
      rcases hmp with ⟨hab, _⟩ | hmp'
      · exact absurd hab (by decide)
      · rw [← ofList_cons] at hmp'
        refine Or.inl ?_
        rw [ofList_cons]
        exact FreeOrderedMonoid.mul_le_mul' le_rfl hmp'
    · rw [ofList_cons, of_mul_le_of_mul_iff] at hpm
      rcases hpm with ⟨hab, _⟩ | hpm'
      · exact absurd hab (by decide)
      · rw [← ofList_cons] at hpm'
        refine Or.inr ?_
        rw [ofList_cons]
        exact FreeOrderedMonoid.mul_le_mul' le_rfl hpm'

private lemma signAlphabet_mmp_mpm_le_imp {x : FreeOrderedMonoid SignAlphabet}
    (hmmp : ofList [.minus, .minus, .plus] ≤ x) (hmpm : ofList [.minus, .plus, .minus] ≤ x) :
    ofList [.minus, .plus, .minus, .plus] ≤ x ∨
      ofList [.minus, .minus, .plus, .minus] ≤ x := by
  induction x using FreeOrderedMonoid.inductionOn with
  | one => exact absurd (le_one_iff.mp hmmp) (by decide)
  | of_mul a x' ih =>
    rcases a with _ | _
    · rw [ofList_cons, of_mul_le_of_mul_iff] at hmmp hmpm
      have hmmp' : ofList [.minus, .minus, .plus] ≤ x' :=
        hmmp.elim (fun ⟨h, _⟩ ↦ absurd h (by decide)) fun h ↦ by rwa [← ofList_cons] at h
      have hmpm' : ofList [.minus, .plus, .minus] ≤ x' :=
        hmpm.elim (fun ⟨h, _⟩ ↦ absurd h (by decide)) fun h ↦ by rwa [← ofList_cons] at h
      rcases ih hmmp' hmpm' with h₁ | h₂
      · exact Or.inl (h₁.trans (le_mul_left x' (of .plus)))
      · exact Or.inr (h₂.trans (le_mul_left x' (of .plus)))
    · have hmp' : ofList [.minus, .plus] ≤ x' := by
        rw [ofList_cons, of_mul_le_of_mul_iff] at hmmp
        rcases hmmp with ⟨_, h⟩ | h
        · exact h
        · rw [← ofList_cons] at h
          exact (show ofList [SignAlphabet.minus, .plus] ≤
            ofList [SignAlphabet.minus, .minus, .plus] by decide).trans h
      rw [ofList_cons, of_mul_le_of_mul_iff] at hmpm
      rcases hmpm with ⟨_, hpm'⟩ | hmpm'
      · rcases signAlphabet_mp_pm_le_imp hmp' hpm' with hpmp | hmpm''
        · refine Or.inl ?_
          rw [ofList_cons]
          exact FreeOrderedMonoid.mul_le_mul' le_rfl hpmp
        · refine Or.inr ?_
          rw [ofList_cons]
          exact FreeOrderedMonoid.mul_le_mul' le_rfl hmpm''
      · rw [← ofList_cons] at hmpm'
        refine Or.inr ?_
        rw [ofList_cons]
        exact FreeOrderedMonoid.mul_le_mul' le_rfl hmpm'

/-- Concrete lower-cone computation over `SignAlphabet`:
$\{-+-+-, +-+-+, +--+- \}^\nabla = {\downarrow}\{--+, +-+-\}$. -/
theorem lowerBounds_signAlphabet_triple_eq_lowerClosure :
    lowerBounds
        ({ofList [.minus, .plus, .minus, .plus, .minus],
          ofList [.plus, .minus, .plus, .minus, .plus],
          ofList [.plus, .minus, .minus, .plus, .minus]} :
          Set (FreeOrderedMonoid SignAlphabet)) =
      (lowerClosure
        ({ofList [.minus, .minus, .plus],
          ofList [.plus, .minus, .plus, .minus]} :
          Set (FreeOrderedMonoid SignAlphabet)) :
        Set (FreeOrderedMonoid SignAlphabet)) := by
  ext u
  rw [SetLike.mem_coe, mem_lowerClosure]
  constructor
  · intro hu
    have hu₁ : u ≤ ofList [.minus, .plus, .minus, .plus, .minus] := hu (Set.mem_insert _ _)
    have hu₂ : u ≤ ofList [.plus, .minus, .plus, .minus, .plus] :=
      hu (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    have hu₃ : u ≤ ofList [.plus, .minus, .minus, .plus, .minus] :=
      hu (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    clear hu
    induction u using FreeOrderedMonoid.inductionOn with
    | one => exact ⟨ofList [.minus, .minus, .plus], Set.mem_insert _ _, one_le _⟩
    | of_mul a u' _ =>
      rcases a with _ | _
      · rw [ofList_cons, of_mul_le_of_mul_iff] at hu₁
        have hv₂ : of .plus * u' ≤ ofList [.plus, .minus, .plus, .minus] :=
          hu₁.elim (fun ⟨h, _⟩ ↦ absurd h (by decide)) id
        exact ⟨ofList [.plus, .minus, .plus, .minus],
          Set.mem_insert_of_mem _ (Set.mem_singleton _), hv₂⟩
      · induction u' using FreeOrderedMonoid.inductionOn with
        | one =>
          exact ⟨ofList [.minus, .minus, .plus], Set.mem_insert _ _, by decide⟩
        | of_mul b u'' _ =>
          rcases b with _ | _
          · rw [ofList_cons, of_mul_le_of_mul_iff] at hu₃
            have h1 : of .minus * (of .plus * u'') ≤ ofList [.minus, .minus, .plus, .minus] :=
              hu₃.elim (fun ⟨h, _⟩ ↦ absurd h (by decide)) id
            rw [ofList_cons, of_mul_le_of_mul_iff] at h1
            have h2 : of .minus * (of .plus * u'') ≤ ofList [.minus, .plus, .minus] := by
              rcases h1 with ⟨_, h1'⟩ | h1'
              · rw [ofList_cons, of_mul_le_of_mul_iff] at h1'
                have hpm : of .plus * u'' ≤ ofList [.plus, .minus] :=
                  h1'.elim (fun ⟨h, _⟩ ↦ absurd h (by decide)) id
                rw [ofList_cons]
                exact FreeOrderedMonoid.mul_le_mul' le_rfl hpm
              · exact h1'
            exact ⟨ofList [.plus, .minus, .plus, .minus],
              Set.mem_insert_of_mem _ (Set.mem_singleton _),
              h2.trans (by decide)⟩
          · rw [ofList_cons, of_mul_le_of_mul_iff] at hu₂
            have h1 : of .minus * (of .minus * u'') ≤ ofList [.minus, .plus, .minus, .plus] :=
              hu₂.elim (fun ⟨h, _⟩ ↦ absurd h (by decide)) id
            rw [ofList_cons, of_mul_le_of_mul_iff] at h1
            have h2 : of .minus * u'' ≤ ofList [.minus, .plus] := by
              rcases h1 with ⟨_, h1'⟩ | h1'
              · rw [ofList_cons, of_mul_le_of_mul_iff] at h1'
                exact h1'.elim (fun ⟨h, _⟩ ↦ absurd h (by decide)) id
              · rw [ofList_cons, of_mul_le_of_mul_iff] at h1'
                have hbad : of .minus * (of .minus * u'') ≤ ofList [.minus, .plus] :=
                  h1'.elim (fun ⟨h, _⟩ ↦ absurd h (by decide)) id
                exact (le_mul_left _ _).trans hbad
            rw [ofList_cons, of_mul_le_of_mul_iff] at h2
            have hu'' : u'' ≤ ofList [.plus] := by
              rcases h2 with ⟨_, h2'⟩ | h2'
              · exact h2'
              · rw [ofList_singleton, le_of_iff] at h2'
                rcases h2' with hnil | ⟨c, hc, _⟩
                · exact absurd (mul_eq_one.mp hnil).1 (of_ne_one _)
                · have hlen := congrArg length hc
                  simp only [length_mul, length_of] at hlen
                  have hu''1 : u'' = 1 := length_eq_zero_iff.mp (by omega)
                  subst hu''1
                  exact one_le _
            refine ⟨ofList [.minus, .minus, .plus], Set.mem_insert _ _, ?_⟩
            rw [ofList_cons, ofList_cons]
            exact FreeOrderedMonoid.mul_le_mul' le_rfl (FreeOrderedMonoid.mul_le_mul' le_rfl hu'')
  · rintro ⟨v, hv, huv⟩ w hw
    rcases hv with rfl | rfl <;> rcases hw with rfl | rfl | rfl <;> exact huv.trans (by decide)

/-- Concrete upper-cone computation over `SignAlphabet`:
$\{--+, +-+-\}^\Delta = {\uparrow}\{-+-+-, +-+-+, +--+- \}$. -/
theorem upperBounds_signAlphabet_pair_eq_upperClosure :
    upperBounds
        ({ofList [.minus, .minus, .plus],
          ofList [.plus, .minus, .plus, .minus]} :
          Set (FreeOrderedMonoid SignAlphabet)) =
      (upperClosure
        ({ofList [.minus, .plus, .minus, .plus, .minus],
          ofList [.plus, .minus, .plus, .minus, .plus],
          ofList [.plus, .minus, .minus, .plus, .minus]} :
          Set (FreeOrderedMonoid SignAlphabet)) :
        Set (FreeOrderedMonoid SignAlphabet)) := by
  ext u
  rw [SetLike.mem_coe, mem_upperClosure]
  constructor
  · intro hu
    have hv₁ : ofList [.minus, .minus, .plus] ≤ u := hu (Set.mem_insert _ _)
    have hv₂ : ofList [.plus, .minus, .plus, .minus] ≤ u :=
      hu (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    clear hu
    suffices
        ofList [.minus, .plus, .minus, .plus, .minus] ≤ u ∨
          ofList [.plus, .minus, .plus, .minus, .plus] ≤ u ∨
          ofList [.plus, .minus, .minus, .plus, .minus] ≤ u by
      rcases this with h₁ | h₂ | h₃
      · exact ⟨_, Set.mem_insert _ _, h₁⟩
      · exact ⟨_, Set.mem_insert_of_mem _ (Set.mem_insert _ _), h₂⟩
      · exact ⟨_, Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)), h₃⟩
    induction u using FreeOrderedMonoid.inductionOn with
    | one => exact absurd (le_one_iff.mp hv₁) (by decide)
    | of_mul a u' ih =>
      rcases a with _ | _
      · rw [ofList_cons, of_mul_le_of_mul_iff] at hv₁ hv₂
        have hv₁' : ofList [.minus, .minus, .plus] ≤ u' :=
          hv₁.elim (fun ⟨h, _⟩ ↦ absurd h (by decide)) fun h ↦ by rwa [← ofList_cons] at h
        rcases hv₂ with ⟨_, hmpm⟩ | hv₂'
        · rcases signAlphabet_mmp_mpm_le_imp hv₁' hmpm with hmpmp | hmmpm
          · refine Or.inr (Or.inl ?_)
            rw [ofList_cons]
            exact FreeOrderedMonoid.mul_le_mul' le_rfl hmpmp
          · refine Or.inr (Or.inr ?_)
            rw [ofList_cons]
            exact FreeOrderedMonoid.mul_le_mul' le_rfl hmmpm
        · rw [← ofList_cons] at hv₂'
          rcases ih hv₁' hv₂' with h₁ | h₂ | h₃
          · exact Or.inl (h₁.trans (le_mul_left u' (of .plus)))
          · exact Or.inr (Or.inl (h₂.trans (le_mul_left u' (of .plus))))
          · exact Or.inr (Or.inr (h₃.trans (le_mul_left u' (of .plus))))
      · rw [ofList_cons, of_mul_le_of_mul_iff] at hv₂
        have hv₂' : ofList [.plus, .minus, .plus, .minus] ≤ u' :=
          hv₂.elim (fun ⟨h, _⟩ ↦ absurd h (by decide)) fun h ↦ by rwa [← ofList_cons] at h
        refine Or.inl ?_
        rw [ofList_cons]
        exact FreeOrderedMonoid.mul_le_mul' le_rfl hv₂'
  · rintro ⟨w, hw, hwu⟩ v hv
    rcases hv with rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
      exact le_trans (by decide) hwu

/-- Over `SignAlphabet`, the finitely generated upper set
${\uparrow}\{-+-+-, +-+-+, +--+- \}$ is MacNeille closed. -/
theorem isMacNeilleClosedUpper_upperClosure_signAlphabet_triple :
    IsMacNeilleClosedUpper
      (upperClosure
        ({ofList [.minus, .plus, .minus, .plus, .minus],
          ofList [.plus, .minus, .plus, .minus, .plus],
          ofList [.plus, .minus, .minus, .plus, .minus]} :
          Set (FreeOrderedMonoid SignAlphabet)) :
        Set (FreeOrderedMonoid SignAlphabet)) :=
  isMacNeilleClosedUpper_iff_exists_upperBounds.mpr
    ⟨{ofList [.minus, .minus, .plus], ofList [.plus, .minus, .plus, .minus]},
      upperBounds_signAlphabet_pair_eq_upperClosure.symm⟩

/-- Over `SignAlphabet`, the upper set ${\uparrow}\{+,-\}$ of all nonempty words is not MacNeille
closed. -/
theorem not_isMacNeilleClosedUpper_upperClosure_plus_minus :
    ¬ IsMacNeilleClosedUpper
      (upperClosure
        ({of SignAlphabet.plus, of SignAlphabet.minus} :
          Set (FreeOrderedMonoid SignAlphabet)) :
        Set (FreeOrderedMonoid SignAlphabet)) := by
  intro h
  have huniv :
      (Set.univ : Set (FreeOrderedMonoid SignAlphabet)) ⊆
        (upperClosure ({of SignAlphabet.plus, of SignAlphabet.minus} : Set _) : Set _) := by
    rw [← SignAlphabet.macNeilleUpperClosure_plus_minus_eq_univ,
      ← isMacNeilleClosedUpper_iff_macNeilleUpperClosure_eq.mp h]
    exact macNeilleUpperClosure_mono subset_upperClosure
  have h1 := huniv (Set.mem_univ (1 : FreeOrderedMonoid SignAlphabet))
  rw [SetLike.mem_coe, mem_upperClosure] at h1
  rcases h1 with ⟨x, hx, hx1⟩
  have hx_eq : x = 1 := le_one_iff.mp hx1
  rcases hx with rfl | rfl <;> exact of_ne_one _ hx_eq

/-- If a cancellation-stable upper set `Z` in `FreeOrderedMonoid SignAlphabet` contains both `+++`
and `---`, then `Z = Set.univ`. -/
theorem eq_univ_of_isCancellationStable_of_triple_mem
    {Z : Set (FreeOrderedMonoid SignAlphabet)} (hU : IsUpperSet Z)
    (hC : IsCancellationStable Z)
    (hp : ofList [.plus, .plus, .plus] ∈ Z)
    (hm : ofList [.minus, .minus, .minus] ∈ Z) :
    Z = Set.univ := by
  have hinc_pm : AreIncompatible SignAlphabet.plus SignAlphabet.minus :=
    SignAlphabet.areIncompatible_plus_minus
  have hinc_mp : AreIncompatible SignAlphabet.minus SignAlphabet.plus := hinc_pm.symm
  have hC' := isCancellationStable_iff.mp hC
  have cancel_head : ∀ {a b : SignAlphabet} (hab : AreIncompatible a b)
      (r : List SignAlphabet), ofList (a :: r) ∈ Z → ofList (b :: r) ∈ Z → ofList r ∈ Z := by
    intro a b hab r ha hb
    simpa only [one_mul] using
      hC' (y := 1) (z := ofList r) hab
        (by simpa only [one_mul, ofList_cons] using ha)
        (by simpa only [one_mul, ofList_cons] using hb)
  have hmpmp : ofList [.minus, .plus, .minus, .plus] ∈ Z :=
    cancel_head hinc_pm [.minus, .plus, .minus, .plus] (hU (by decide) hp) (hU (by decide) hm)
  have hpmp : ofList [.plus, .minus, .plus] ∈ Z :=
    cancel_head hinc_pm [.plus, .minus, .plus] (hU (by decide) hp) hmpmp
  have hpp : ofList [.plus, .plus] ∈ Z := hC' (y := of .plus) (z := of .plus) hinc_pm hp hpmp
  have hpmpm : ofList [.plus, .minus, .plus, .minus] ∈ Z :=
    cancel_head hinc_mp [.plus, .minus, .plus, .minus] (hU (by decide) hm) (hU (by decide) hp)
  have hmpm : ofList [.minus, .plus, .minus] ∈ Z :=
    cancel_head hinc_mp [.minus, .plus, .minus] (hU (by decide) hm) hpmpm
  have hmm : ofList [.minus, .minus] ∈ Z := hC' (y := of .minus) (z := of .minus) hinc_mp hm hmpm
  have hmp : ofList [.minus, .plus] ∈ Z :=
    cancel_head hinc_pm [.minus, .plus] hpmp (hU (by decide) hmm)
  have hp1 : ofList [.plus] ∈ Z := cancel_head hinc_pm [.plus] hpp hmp
  have hpm : ofList [.plus, .minus] ∈ Z :=
    cancel_head hinc_pm [.plus, .minus] (hU (by decide) hpp) hmpm
  have hm1 : ofList [.minus] ∈ Z := cancel_head hinc_pm [.minus] hpm hmm
  have h1 : (1 : FreeOrderedMonoid SignAlphabet) ∈ Z := by
    simpa only [ofList_nil] using cancel_head hinc_pm [] hp1 hm1
  exact Set.eq_univ_of_forall fun w ↦ hU (one_le w) h1

/-- If a MacNeille closed upper set `Z` in `FreeOrderedMonoid SignAlphabet` contains both `+++`
and `---`, then `Z = Set.univ`. -/
theorem eq_univ_of_isMacNeilleClosedUpper_of_triple_mem
    {Z : Set (FreeOrderedMonoid SignAlphabet)} (hZ : IsMacNeilleClosedUpper Z)
    (hp : ofList [.plus, .plus, .plus] ∈ Z) (hm : ofList [.minus, .minus, .minus] ∈ Z) :
    Z = Set.univ :=
  eq_univ_of_isCancellationStable_of_triple_mem hZ.isUpperSet
    (isCancellationStable_of_isMacNeilleClosedUpper hZ) hp hm

end SignAlphabetExamples

end FreeOrderedMonoid

end Papers.arxiv_1712_08516
