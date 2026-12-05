module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anjan Kumar Bhuniya, Kalyan Hansda, "On
   completely regular and Clifford ordered semigroups", arXiv:1701.01282,
   https://arxiv.org/abs/1701.01282. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1701_01282.GroupLike
public import Mathlib.Data.List.TFAE
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Countable

/-!
# Left and Right Clifford Ordered Semigroups

This module formalizes Section 5.2 ("Left Clifford ordered semigroups") and its dual remark on
right Clifford ordered semigroups from Bhuniya and Hansda, *On completely regular and Clifford
ordered semigroups* (`arXiv:1701.01282v1`):

- Left (resp. right) group-like ordered semigroups are left (resp. right) Clifford
  (`isLeftCliffordOrderedSemigroup_of_isLeftGroupLikeOrderedSemigroup`,
  `isRightCliffordOrderedSemigroup_of_isRightGroupLikeOrderedSemigroup`).
- **Theorem 5.8** (`thm_5_8`, plus direct equivalences `isLeftClifford_iff_exists_le_mul_left`,
  `isLeftClifford_iff_orderedIdempotent_le_mul_left`, `isLeftClifford_iff_greenR_le_greenL`):
  five equivalent characterizations of left Clifford ordered semigroups among regular ordered
  semigroups.
- **Theorem 5.9** (`thm_5_9`): unconditional characterization of left Clifford ordered semigroups
  by $a \in (a S a^2]$ for all $a \in S$ and $e f \in (e f S f e]$ for all $e, f \in E_\leq(S)$.
- **Theorem 5.10** (`isLeastCompleteSemilatticeCongruence_greenL_of_isLeftClifford`, `thm_5_10`,
  and the Baer–Levi counterexample `BaerLeviOp` / `thm_5_10_counterexample_without_regular`):
  every left Clifford ordered semigroup has $\mathcal{L}$ as its least complete semilattice
  congruence; among regular ordered semigroups this characterizes left Clifford ordered semigroups,
  while without regularity the converse fails on a discretely ordered left simple semigroup
  without zero.
- **Theorem 5.11** (`thm_5_11`): a regular ordered semigroup is left Clifford if and only if it is
  a complete semilattice of left group-like ordered subsemigroups.
- Dual characterizations of right Clifford ordered semigroups (`thm_5_8_dual`,
  `isRightClifford_iff_exists_le_mul_right`, `isRightClifford_iff_orderedIdempotent_le_mul_right`,
  `isRightClifford_iff_greenL_le_greenR`, `thm_5_9_dual`,
  `isLeastCompleteSemilatticeCongruence_greenR_of_isRightClifford`, `thm_5_10_dual`,
  `thm_5_11_dual`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1701_01282

open PaperLib PaperLib.OrderedSemigroup

section SemilatticeCongruenceHelpers

private theorem semilatticeCongruence_mul_self_right {S : Type*} [Semigroup S]
    {ξ : S → S → Prop} (hξ : IsSemilatticeCongruence ξ) (u v : S) :
    ξ (u * v * u) (u * v) := by
  rw [mul_assoc]
  refine hξ.isCongruence.trans (hξ.isCongruence.mul_left u (hξ.comm v u)) ?_
  rw [← mul_assoc]
  exact hξ.isCongruence.mul_right v (hξ.isCongruence.symm (hξ.idem u))

private theorem semilatticeCongruence_mul_self_left {S : Type*} [Semigroup S]
    {ξ : S → S → Prop} (hξ : IsSemilatticeCongruence ξ) (u v : S) :
    ξ (v * (u * v)) (u * v) := by
  refine hξ.isCongruence.trans (hξ.comm v (u * v)) ?_
  rw [mul_assoc]
  exact hξ.isCongruence.mul_left u (hξ.isCongruence.symm (hξ.idem v))

private theorem completeSemilatticeCongruence_rel_mul_of_le_mul_left {S : Type*} [Semigroup S]
    [LE S] {ξ : S → S → Prop} (hξ : IsCompleteSemilatticeCongruence ξ) {a b u : S}
    (h : a ≤ u * b) :
    ξ a (a * b) := by
  have h1 : ξ a (a * (u * b)) := hξ.complete h
  have h2 : ξ (a * (u * b)) ((a * (u * b)) * b) := by
    rw [← mul_assoc a u b, mul_assoc (a * u) b b]
    exact hξ.isCongruence.mul_left (a * u) (hξ.1.idem b)
  have h3 : ξ ((a * (u * b)) * b) (a * b) :=
    hξ.isCongruence.mul_right b (hξ.isCongruence.symm h1)
  exact hξ.isCongruence.trans h1 (hξ.isCongruence.trans h2 h3)

private theorem completeSemilatticeCongruence_rel_mul_of_le_mul_right {S : Type*} [Semigroup S]
    [LE S] {ξ : S → S → Prop} (hξ : IsCompleteSemilatticeCongruence ξ) {a b u : S}
    (h : a ≤ b * u) :
    ξ a (a * b) := by
  have h1 : ξ a (a * (b * u)) := hξ.complete h
  have h1' : ξ a (a * (u * b)) :=
    hξ.isCongruence.trans h1 (hξ.isCongruence.mul_left a (hξ.1.comm b u))
  have h2 : ξ (a * (u * b)) ((a * (u * b)) * b) := by
    rw [← mul_assoc a u b, mul_assoc (a * u) b b]
    exact hξ.isCongruence.mul_left (a * u) (hξ.1.idem b)
  have h3 : ξ ((a * (u * b)) * b) (a * b) :=
    hξ.isCongruence.mul_right b (hξ.isCongruence.symm h1')
  exact hξ.isCongruence.trans h1' (hξ.isCongruence.trans h2 h3)

private theorem completeSemilatticeCongruence_rel_of_le_mul_mul {S : Type*} [Semigroup S] [LE S]
    {ξ : S → S → Prop} (hξ : IsCompleteSemilatticeCongruence ξ) {a s : S}
    (has : a ≤ a * s * a) :
    ξ a (s * a * s) := by
  have h1 : ξ a (a * (a * s * a)) := hξ.complete has
  have h2 : ξ (a * (a * s * a)) (a * s * a) := by
    rw [← mul_assoc, ← mul_assoc]
    exact hξ.isCongruence.mul_right a
      (hξ.isCongruence.mul_right s (hξ.isCongruence.symm (hξ.1.idem a)))
  have h3 : ξ (a * s * a) (a * s) := semilatticeCongruence_mul_self_right hξ.1 a s
  have h4 : ξ (a * s) (s * a * s) := by
    refine hξ.isCongruence.trans (hξ.1.comm a s) ?_
    exact hξ.isCongruence.symm (semilatticeCongruence_mul_self_right hξ.1 s a)
  exact hξ.isCongruence.trans h1 (hξ.isCongruence.trans h2 (hξ.isCongruence.trans h3 h4))

end SemilatticeCongruenceHelpers

section LeftGroupLikeAndTheorem58

variable {S : Type*} [Semigroup S] [PartialOrder S] [MulLeftMono S] [MulRightMono S]

/-- Every left group-like ordered semigroup is a left Clifford ordered semigroup. -/
theorem isLeftCliffordOrderedSemigroup_of_isLeftGroupLikeOrderedSemigroup
    [IsLeftGroupLikeOrderedSemigroup S] :
    IsLeftCliffordOrderedSemigroup S where
  toIsRegularOrderedSemigroup := inferInstance
  downClosure_mul_subset a u _ := by
    obtain ⟨x, hux⟩ := IsLeftGroupLikeOrderedSemigroup.exists_le_mul u a
    exact mem_downClosure_iff.mpr ⟨x * a, ⟨x, rfl⟩, hux⟩

/-- Every right group-like ordered semigroup is a right Clifford ordered semigroup. -/
theorem isRightCliffordOrderedSemigroup_of_isRightGroupLikeOrderedSemigroup
    [IsRightGroupLikeOrderedSemigroup S] :
    IsRightCliffordOrderedSemigroup S where
  toIsRegularOrderedSemigroup := inferInstance
  downClosure_mul_subset a u _ := by
    obtain ⟨y, huy⟩ := IsRightGroupLikeOrderedSemigroup.exists_le_mul u a
    exact mem_downClosure_iff.mpr ⟨a * y, ⟨y, rfl⟩, huy⟩

/-- **Theorem 5.8**: In a regular ordered semigroup $S$, the following are equivalent:
(1) $S$ is left Clifford;
(2) $(e S] \subseteq (S e]$ for every ordered idempotent $e \in E_\leq(S)$;
(3) for all $a \in S$ and $e \in E_\leq(S)$ there exists $x \in S$ with $e a \leq x e$;
(4) for all $a, b \in S$ there exists $x \in S$ with $a b \leq x a$;
(5) $\mathcal{R} \subseteq \mathcal{L}$ on $S$. -/
theorem thm_5_8 [IsRegularOrderedSemigroup S] :
    [ IsLeftCliffordOrderedSemigroup S,
      ∀ e ∈ orderedIdempotents S,
        downClosure {z : S | ∃ s : S, z = e * s} ⊆ downClosure {z : S | ∃ s : S, z = s * e},
      ∀ a : S, ∀ e ∈ orderedIdempotents S, ∃ x : S, e * a ≤ x * e,
      ∀ a b : S, ∃ x : S, a * b ≤ x * a,
      ∀ a b : S, greenR a b → greenL a b ].TFAE := by
  tfae_have 1 → 2 := fun h e _ ↦ h.downClosure_mul_subset e
  tfae_have 2 → 3 := fun h a e he ↦ by
    have hmem : e * a ∈ downClosure {z : S | ∃ s : S, z = s * e} :=
      h e he (mem_downClosure_iff.mpr ⟨e * a, ⟨a, rfl⟩, le_rfl⟩)
    rcases mem_downClosure_iff.mp hmem with ⟨_, ⟨x, rfl⟩, hx⟩
    exact ⟨x, hx⟩
  tfae_have 3 → 4 := fun h a b ↦ by
    obtain ⟨s, has⟩ := IsRegularOrderedSemigroup.orderedRegular a
    have hsa_idem : s * a ∈ orderedIdempotents S :=
      mul_mem_orderedIdempotents_right_of_le_mul_mul has
    obtain ⟨u, hu⟩ := h b (s * a) hsa_idem
    refine ⟨a * u * s, ?_⟩
    calc
      a * b ≤ (a * s * a) * b := mul_le_mul_left has b
      _ = a * ((s * a) * b) := by simp only [mul_assoc]
      _ ≤ a * (u * (s * a)) := mul_le_mul_right hu a
      _ = (a * u * s) * a := by simp only [mul_assoc]
  tfae_have 4 → 5 := fun h a b hR ↦ by
    rcases (greenR_iff_exists_le a b).mp hR with ⟨⟨s, hs⟩, ⟨t, ht⟩⟩
    obtain ⟨x, hx⟩ := h b s
    obtain ⟨y, hy⟩ := h a t
    exact (greenL_iff_exists_le a b).mpr ⟨⟨x, hs.trans hx⟩, ⟨y, ht.trans hy⟩⟩
  tfae_have 5 → 1 := fun h ↦ by
    refine ⟨fun a u hu ↦ ?_⟩
    rcases mem_downClosure_iff.mp hu with ⟨_, ⟨s, rfl⟩, hus⟩
    obtain ⟨t, htas⟩ := IsRegularOrderedSemigroup.orderedRegular (a * s)
    have hR : greenR (a * s) (a * s * t * a) := by
      refine (greenR_iff_exists_le (a * s) (a * s * t * a)).mpr ⟨⟨s, ?_⟩, ⟨t * a, ?_⟩⟩
      · simpa only [mul_assoc] using htas
      · simp only [mul_assoc, le_rfl]
    have hL : greenL (a * s) (a * s * t * a) := h (a * s) (a * s * t * a) hR
    obtain ⟨⟨x, hx⟩, _⟩ := (greenL_iff_exists_le (a * s) (a * s * t * a)).mp hL
    refine mem_downClosure_iff.mpr ⟨(x * a * s * t) * a, ⟨x * a * s * t, rfl⟩, ?_⟩
    calc
      u ≤ a * s := hus
      _ ≤ x * (a * s * t * a) := hx
      _ = (x * a * s * t) * a := by simp only [mul_assoc]
  tfae_finish

/-- Equivalence `(1) ↔ (4)` of Theorem 5.8: a regular ordered semigroup $S$ is left Clifford if
and only if for all $a, b \in S$ there exists $x \in S$ with $a b \leq x a$. -/
theorem isLeftClifford_iff_exists_le_mul_left [IsRegularOrderedSemigroup S] :
    IsLeftCliffordOrderedSemigroup S ↔ ∀ a b : S, ∃ x : S, a * b ≤ x * a :=
  thm_5_8.out 1 4

/-- Equivalence `(1) ↔ (3)` of Theorem 5.8: a regular ordered semigroup $S$ is left Clifford if
and only if for all $a \in S$ and $e \in E_\leq(S)$ there exists $x \in S$ with $e a \leq x e$. -/
theorem isLeftClifford_iff_orderedIdempotent_le_mul_left [IsRegularOrderedSemigroup S] :
    IsLeftCliffordOrderedSemigroup S ↔
      ∀ a : S, ∀ e ∈ orderedIdempotents S, ∃ x : S, e * a ≤ x * e :=
  thm_5_8.out 1 3

/-- Equivalence `(1) ↔ (5)` of Theorem 5.8: a regular ordered semigroup $S$ is left Clifford if
and only if $\mathcal{R} \subseteq \mathcal{L}$ on $S$. -/
theorem isLeftClifford_iff_greenR_le_greenL [IsRegularOrderedSemigroup S] :
    IsLeftCliffordOrderedSemigroup S ↔ ∀ a b : S, greenR a b → greenL a b :=
  thm_5_8.out 1 5

end LeftGroupLikeAndTheorem58

section Theorem59

variable {S : Type*} [Semigroup S] [PartialOrder S] [MulLeftMono S] [MulRightMono S]

/-- **Theorem 5.9**: An ordered semigroup $S$ is left Clifford if and only if $a \in (a S a^2]$
for every $a \in S$ and $e f \in (e f S f e]$ for all ordered idempotents $e, f \in E_\leq(S)$. -/
theorem thm_5_9 :
    IsLeftCliffordOrderedSemigroup S ↔
      (∀ a : S, a ∈ downClosure {z : S | ∃ s : S, z = a * s * (a * a)}) ∧
      (∀ e ∈ orderedIdempotents S, ∀ f ∈ orderedIdempotents S,
        e * f ∈ downClosure {z : S | ∃ s : S, z = (e * f) * s * (f * e)}) := by
  constructor
  · intro hLC
    have : IsRegularOrderedSemigroup S := hLC.toIsRegularOrderedSemigroup
    have h4 : ∀ a b : S, ∃ x : S, a * b ≤ x * a := isLeftClifford_iff_exists_le_mul_left.mp hLC
    have h1 : ∀ a : S, a ∈ downClosure {z : S | ∃ s : S, z = a * s * (a * a)} := by
      intro a
      obtain ⟨x, hax⟩ := IsRegularOrderedSemigroup.orderedRegular a
      obtain ⟨x₁, hx₁⟩ := h4 a x
      refine mem_downClosure_iff.mpr ⟨a * (x * x₁) * (a * a), ⟨x * x₁, rfl⟩, ?_⟩
      calc
        a ≤ a * x * a := hax
        _ ≤ (a * x) * (a * x * a) := mul_le_mul_right hax (a * x)
        _ = a * x * (a * x) * a := by simp only [mul_assoc]
        _ ≤ a * x * (x₁ * a) * a := mul_le_mul_left (mul_le_mul_right hx₁ (a * x)) a
        _ = a * (x * x₁) * (a * a) := by simp only [mul_assoc]
    refine ⟨h1, fun e _ f _ ↦ ?_⟩
    rcases mem_downClosure_iff.mp (h1 (e * f)) with ⟨_, ⟨x₂, rfl⟩, hx₂⟩
    obtain ⟨x₃, hx₃⟩ := h4 (f * e) f
    refine mem_downClosure_iff.mpr ⟨(e * f) * (x₂ * e * x₃) * (f * e), ⟨x₂ * e * x₃, rfl⟩, ?_⟩
    calc
      e * f ≤ (e * f) * x₂ * ((e * f) * (e * f)) := hx₂
      _ = (e * f) * (x₂ * e) * ((f * e) * f) := by simp only [mul_assoc]
      _ ≤ (e * f) * (x₂ * e) * (x₃ * (f * e)) := mul_le_mul_right hx₃ ((e * f) * (x₂ * e))
      _ = (e * f) * (x₂ * e * x₃) * (f * e) := by simp only [mul_assoc]
  · rintro ⟨h1, h2⟩
    have hreg : IsRegularOrderedSemigroup S :=
      ⟨fun a ↦ by
        rcases mem_downClosure_iff.mp (h1 a) with ⟨_, ⟨s, rfl⟩, hs⟩
        exact ⟨s * a, by simpa only [mul_assoc] using hs⟩⟩
    refine isLeftClifford_iff_orderedIdempotent_le_mul_left.mpr fun b e he ↦ ?_
    let c : S := e * b
    obtain ⟨c', hc'⟩ := (hreg.orderedRegular c).exists_isOrderedInverse
    have hf : c * c' ∈ orderedIdempotents S := hc'.mul_mem_orderedIdempotents_left
    have hg : c' * c ∈ orderedIdempotents S := hc'.mul_mem_orderedIdempotents_right
    rcases mem_downClosure_iff.mp (h1 c') with ⟨_, ⟨s, rfl⟩, hs⟩
    have hc_le : c ≤ (c * c' * s * c') * ((c * c') * (c' * c)) := by
      calc
        c ≤ c * c' * c := hc'.1
        _ ≤ c * (c' * s * (c' * c')) * c := mul_le_mul_left (mul_le_mul_right hs c) c
        _ = (c * c' * s) * c' * (c' * c) := by simp only [mul_assoc]
        _ ≤ (c * c' * s) * (c' * c * c') * (c' * c) :=
          mul_le_mul_left (mul_le_mul_right hc'.2 (c * c' * s)) (c' * c)
        _ = (c * c' * s * c') * ((c * c') * (c' * c)) := by simp only [mul_assoc]
    rcases mem_downClosure_iff.mp (h2 (c * c') hf (c' * c) hg) with ⟨_, ⟨u, rfl⟩, hu⟩
    let W₁ : S := c * c' * s * c' * ((c * c') * (c' * c)) * u * (c' * c)
    have hc_W₁ : c ≤ W₁ * (c * c') := by
      calc
        c ≤ (c * c' * s * c') * ((c * c') * (c' * c)) := hc_le
        _ ≤ (c * c' * s * c') * (((c * c') * (c' * c)) * u * ((c' * c) * (c * c'))) :=
          mul_le_mul_right hu (c * c' * s * c')
        _ = W₁ * (c * c') := by simp only [W₁, mul_assoc]
    have he_idem : e ≤ e * e := isOrderedIdempotent_iff.mp (mem_orderedIdempotents_iff.mp he)
    have hf_ef : c * c' ≤ e * (c * c') := by
      calc
        c * c' = (e * b) * c' := rfl
        _ ≤ ((e * e) * b) * c' := mul_le_mul_left (mul_le_mul_left he_idem b) c'
        _ = e * (c * c') := by simp only [c, mul_assoc]
    rcases mem_downClosure_iff.mp (h2 e he (c * c') hf) with ⟨_, ⟨v, rfl⟩, hv⟩
    refine ⟨W₁ * (e * (c * c')) * v * (c * c'), ?_⟩
    calc
      e * b = c := rfl
      _ ≤ W₁ * (c * c') := hc_W₁
      _ ≤ W₁ * (e * (c * c')) := mul_le_mul_right hf_ef W₁
      _ ≤ W₁ * ((e * (c * c')) * v * ((c * c') * e)) := mul_le_mul_right hv W₁
      _ = (W₁ * (e * (c * c')) * v * (c * c')) * e := by simp only [mul_assoc]

end Theorem59

section Theorem510AndCounterexample

variable {S : Type*} [Semigroup S] [PartialOrder S] [MulLeftMono S] [MulRightMono S]

/-- Forward direction of **Theorem 5.10**: in any left Clifford ordered semigroup $S$, Green's
relation $\mathcal{L}$ is the least complete semilattice congruence on $S$. -/
theorem isLeastCompleteSemilatticeCongruence_greenL_of_isLeftClifford
    [IsLeftCliffordOrderedSemigroup S] :
    IsLeastCompleteSemilatticeCongruence (greenL (S := S)) := by
  have h4 : ∀ a b : S, ∃ x : S, a * b ≤ x * a :=
    isLeftClifford_iff_exists_le_mul_left.mp inferInstance
  have hLeft : IsLeftCongruence (greenL (S := S)) := by
    refine ⟨equivalence_greenL, fun a b c hab ↦ ?_⟩
    rcases (greenL_iff_exists_le a b).mp hab with ⟨⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩⟩
    obtain ⟨u, hu⟩ := h4 c s₁
    obtain ⟨v, hv⟩ := h4 c s₂
    refine (greenL_iff_exists_le (c * a) (c * b)).mpr ⟨⟨u, ?_⟩, ⟨v, ?_⟩⟩
    · calc
        c * a ≤ c * (s₁ * b) := mul_le_mul_right hs₁ c
        _ = (c * s₁) * b := (mul_assoc c s₁ b).symm
        _ ≤ (u * c) * b := mul_le_mul_left hu b
        _ = u * (c * b) := mul_assoc u c b
    · calc
        c * b ≤ c * (s₂ * a) := mul_le_mul_right hs₂ c
        _ = (c * s₂) * a := (mul_assoc c s₂ a).symm
        _ ≤ (v * c) * a := mul_le_mul_left hv a
        _ = v * (c * a) := mul_assoc v c a
  have hRight : IsRightCongruence (greenL (S := S)) :=
    ⟨equivalence_greenL, fun _ _ c hab ↦ greenL_mul_right c hab⟩
  have hIdem_le : ∀ a : S, ∃ w : S, a ≤ w * (a * a) := fun a ↦ by
    obtain ⟨y, hay⟩ := IsRegularOrderedSemigroup.orderedRegular a
    obtain ⟨w, hw⟩ := h4 a y
    refine ⟨w, ?_⟩
    calc
      a ≤ a * y * a := hay
      _ ≤ (w * a) * a := mul_le_mul_left hw a
      _ = w * (a * a) := mul_assoc w a a
  have hComm_le : ∀ p q : S, ∃ z : S, p * q ≤ z * (q * p) := fun p q ↦ by
    obtain ⟨x, hx⟩ := IsRegularOrderedSemigroup.orderedRegular (p * q)
    obtain ⟨u₁, hu₁⟩ := h4 p q
    obtain ⟨u₂, hu₂⟩ := h4 q (x * u₁)
    refine ⟨p * u₂, ?_⟩
    calc
      p * q ≤ (p * q) * x * (p * q) := hx
      _ ≤ (p * q) * x * (u₁ * p) := mul_le_mul_right hu₁ ((p * q) * x)
      _ = p * (q * (x * u₁)) * p := by simp only [mul_assoc]
      _ ≤ p * (u₂ * q) * p := mul_le_mul_left (mul_le_mul_right hu₂ p) p
      _ = (p * u₂) * (q * p) := by simp only [mul_assoc]
  have hSemi : IsSemilatticeCongruence (greenL (S := S)) := by
    refine ⟨⟨hLeft, hRight⟩, fun a ↦ ?_, fun a b ↦ ?_⟩
    · exact (greenL_iff_exists_le a (a * a)).mpr ⟨hIdem_le a, ⟨a, le_rfl⟩⟩
    · exact (greenL_iff_exists_le (a * b) (b * a)).mpr ⟨hComm_le a b, hComm_le b a⟩
  have hComp : IsCompleteSemilatticeCongruence (greenL (S := S)) := by
    refine ⟨hSemi, fun a b hab ↦ ?_⟩
    obtain ⟨w, hw⟩ := hIdem_le a
    obtain ⟨v, hv⟩ := h4 a b
    refine (greenL_iff_exists_le a (a * b)).mpr ⟨⟨w, ?_⟩, ⟨v, hv⟩⟩
    calc
      a ≤ w * (a * a) := hw
      _ ≤ w * (a * b) := mul_le_mul_right (mul_le_mul_right hab a) w
  refine ⟨hComp, fun ξ hξ a b hab ↦ ?_⟩
  rcases (greenL_iff_exists_le a b).mp hab with ⟨⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩
  have hξa : ξ a (a * b) := completeSemilatticeCongruence_rel_mul_of_le_mul_left hξ ht₁
  have hξb : ξ b (b * a) := completeSemilatticeCongruence_rel_mul_of_le_mul_left hξ ht₂
  exact hξ.isCongruence.trans hξa
    (hξ.isCongruence.trans (hξ.1.comm a b) (hξ.isCongruence.symm hξb))

/-- **Theorem 5.10** (repaired with regularity): A regular ordered semigroup $S$ is left Clifford
if and only if Green's relation $\mathcal{L}$ is the least complete semilattice congruence on
$S$. -/
theorem thm_5_10 [IsRegularOrderedSemigroup S] :
    IsLeftCliffordOrderedSemigroup S ↔ IsLeastCompleteSemilatticeCongruence (greenL (S := S)) := by
  constructor
  · intro hLC
    exact isLeastCompleteSemilatticeCongruence_greenL_of_isLeftClifford
  · intro hL
    refine isLeftClifford_iff_exists_le_mul_left.mpr fun a b ↦ ?_
    have hcomm : greenL (a * b) (b * a) := hL.1.1.comm a b
    obtain ⟨⟨u, hu⟩, _⟩ := (greenL_iff_exists_le (a * b) (b * a)).mp hcomm
    exact ⟨u * b, by simpa only [mul_assoc] using hu⟩

/-- The opposite of the Baer–Levi semigroup on $\mathbb{N}$: injective self-maps of $\mathbb{N}$
whose range has infinite complement, equipped with composition and the discrete partial order. -/
@[expose] def BaerLeviOp : Type :=
  {f : ℕ → ℕ // Function.Injective f ∧ (Set.range f)ᶜ.Infinite}

namespace BaerLeviOp

/-- Extensionality for `BaerLeviOp`. -/
@[ext]
theorem ext {f g : BaerLeviOp} (h : f.1 = g.1) : f = g :=
  Subtype.ext h

instance : Semigroup BaerLeviOp where
  mul f g :=
    ⟨f.1 ∘ g.1, f.2.1.comp g.2.1,
      f.2.2.mono (Set.compl_subset_compl.mpr (Set.range_comp_subset_range g.1 f.1))⟩
  mul_assoc _ _ _ := Subtype.ext rfl

@[simp]
theorem val_mul (f g : BaerLeviOp) : (f * g).1 = f.1 ∘ g.1 :=
  rfl

instance : PartialOrder BaerLeviOp where
  le := (· = ·)
  le_refl _ := rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm _ _ h _ := h

@[simp]
theorem le_iff {f g : BaerLeviOp} : f ≤ g ↔ f = g :=
  Iff.rfl

instance : MulLeftMono BaerLeviOp where
  elim _ _ _ h := h ▸ rfl

instance : MulRightMono BaerLeviOp where
  elim _ _ _ h := h ▸ rfl

/-- The doubling map $n \mapsto 2 n$ as an element of `BaerLeviOp`. -/
def double : BaerLeviOp :=
  ⟨fun n ↦ 2 * n,
    fun _ _ h ↦ by dsimp only at h; omega,
    Set.infinite_of_injective_forall_mem (f := fun n ↦ 2 * n + 1)
      (fun _ _ h ↦ by dsimp only at h; omega)
      (fun n ⟨k, hk⟩ ↦ by dsimp only at hk; omega)⟩

/-- `BaerLeviOp` has no right-absorbing (in particular, no zero) element. -/
theorem no_zero (z : BaerLeviOp) : ∃ f : BaerLeviOp, z * f ≠ z := by
  refine ⟨double, fun h ↦ ?_⟩
  have h1 : (z * double).1 1 = z.1 1 := congrFun (congrArg Subtype.val h) 1
  rw [val_mul] at h1
  have h2 : z.1 2 = z.1 1 := h1
  have hne : (2 : ℕ) = 1 := z.2.1 h2
  omega

/-- `BaerLeviOp` is left simple: for all $f, g \in \mathrm{BaerLeviOp}$ there exists $h$ with
$h * g = f$. -/
theorem exists_mul_eq (f g : BaerLeviOp) : ∃ h : BaerLeviOp, h * g = f := by
  classical
  let e : ℕ ↪ ↥(Set.range f.1)ᶜ := f.2.2.natEmbedding
  let hfun : ℕ → ℕ := fun y ↦
    if hy : y ∈ Set.range g.1 then f.1 hy.choose else (e (2 * y)).1
  have hcomp : hfun ∘ g.1 = f.1 := by
    funext x
    change hfun (g.1 x) = f.1 x
    have hx : g.1 x ∈ Set.range g.1 := ⟨x, rfl⟩
    simp only [hfun, hx, ↓reduceDIte]
    have hch : g.1 hx.choose = g.1 x := hx.choose_spec
    rw [g.2.1 hch]
  have hinj : Function.Injective hfun := by
    intro y₁ y₂ heq
    dsimp only [hfun] at heq
    split_ifs at heq with hy₁ hy₂ hy₂
    · have hch : hy₁.choose = hy₂.choose := f.2.1 heq
      rw [← hy₁.choose_spec, ← hy₂.choose_spec, hch]
    · exfalso
      exact (e (2 * y₂)).2 ⟨hy₁.choose, heq⟩
    · exfalso
      exact (e (2 * y₁)).2 ⟨hy₂.choose, heq.symm⟩
    · have he_eq : e (2 * y₁) = e (2 * y₂) := Subtype.ext heq
      have hmul : 2 * y₁ = 2 * y₂ := e.injective he_eq
      omega
  have hinf : (Set.range hfun)ᶜ.Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun n ↦ (e (2 * n + 1)).1) ?_ ?_
    · intro m n hmn
      have he_eq : e (2 * m + 1) = e (2 * n + 1) := Subtype.ext hmn
      have hmul : 2 * m + 1 = 2 * n + 1 := e.injective he_eq
      omega
    · rintro n ⟨y, hy⟩
      dsimp only [hfun] at hy
      split_ifs at hy with hyg
      · exact (e (2 * n + 1)).2 ⟨hyg.choose, hy⟩
      · have he_eq : e (2 * y) = e (2 * n + 1) := Subtype.ext hy
        have hmul : 2 * y = 2 * n + 1 := e.injective he_eq
        omega
  refine ⟨⟨hfun, hinj, hinf⟩, ?_⟩
  exact ext hcomp

/-- Every pair of elements in `BaerLeviOp` is $\mathcal{L}$-related. -/
theorem greenL_all (a b : BaerLeviOp) : greenL a b := by
  have huniv : ∀ c : BaerLeviOp, principalLeftIdeal c = Set.univ := fun c ↦ by
    ext x
    simp only [Set.mem_univ, iff_true, mem_principalLeftIdeal_iff]
    obtain ⟨h, hh⟩ := exists_mul_eq x c
    exact Or.inr ⟨h, hh.symm⟩
  rw [greenL_iff, huniv a, huniv b]

/-- Green's relation $\mathcal{L}$ is the least complete semilattice congruence on
`BaerLeviOp`. -/
theorem isLeastCompleteSemilatticeCongruence_greenL :
    IsLeastCompleteSemilatticeCongruence (greenL (S := BaerLeviOp)) := by
  have hComp : IsCompleteSemilatticeCongruence (greenL (S := BaerLeviOp)) :=
    ⟨⟨⟨⟨equivalence_greenL, fun _ _ _ _ ↦ greenL_all _ _⟩,
       ⟨equivalence_greenL, fun _ _ _ _ ↦ greenL_all _ _⟩⟩,
      fun _ ↦ greenL_all _ _, fun _ _ ↦ greenL_all _ _⟩,
     fun _ _ _ ↦ greenL_all _ _⟩
  refine ⟨hComp, fun ξ hξ a b _ ↦ ?_⟩
  obtain ⟨t₁, ht₁⟩ := exists_mul_eq a b
  obtain ⟨t₂, ht₂⟩ := exists_mul_eq b a
  have hξa : ξ a (a * b) := completeSemilatticeCongruence_rel_mul_of_le_mul_left hξ ht₁.symm
  have hξb : ξ b (b * a) := completeSemilatticeCongruence_rel_mul_of_le_mul_left hξ ht₂.symm
  exact hξ.isCongruence.trans hξa
    (hξ.isCongruence.trans (hξ.1.comm a b) (hξ.isCongruence.symm hξb))

/-- `BaerLeviOp` is not a regular ordered semigroup. -/
theorem not_isRegularOrderedSemigroup : ¬ IsRegularOrderedSemigroup BaerLeviOp := by
  intro hreg
  obtain ⟨g, hg⟩ := hreg.orderedRegular double
  have hEq : double = double * g * double := hg
  have hsurj : ∀ n : ℕ, n ∈ Set.range g.1 := fun n ↦ by
    have hn : double.1 n = (double * g * double).1 n :=
      congrFun (congrArg Subtype.val hEq) n
    rw [val_mul, val_mul] at hn
    exact ⟨double.1 n, (double.2.1 hn).symm⟩
  obtain ⟨m, hm⟩ := g.2.2.nonempty
  exact hm (hsurj m)

/-- `BaerLeviOp` is not a left Clifford ordered semigroup. -/
theorem not_isLeftCliffordOrderedSemigroup : ¬ IsLeftCliffordOrderedSemigroup BaerLeviOp :=
  fun hLC ↦ not_isRegularOrderedSemigroup hLC.toIsRegularOrderedSemigroup

end BaerLeviOp

/-- Counterexample to the un-repaired converse of Theorem 5.10 without the regularity hypothesis:
there exists an ordered semigroup without zero on which $\mathcal{L}$ is the least complete
semilattice congruence, yet $S$ is not left Clifford. -/
theorem thm_5_10_counterexample_without_regular :
    ∃ (S : Type) (_ : Semigroup S) (_ : PartialOrder S) (_ : MulLeftMono S) (_ : MulRightMono S),
      (∀ z : S, ∃ f : S, z * f ≠ z) ∧
      IsLeastCompleteSemilatticeCongruence (greenL (S := S)) ∧
      ¬ IsLeftCliffordOrderedSemigroup S :=
  ⟨BaerLeviOp, inferInstance, inferInstance, inferInstance, inferInstance,
    BaerLeviOp.no_zero, BaerLeviOp.isLeastCompleteSemilatticeCongruence_greenL,
    BaerLeviOp.not_isLeftCliffordOrderedSemigroup⟩

end Theorem510AndCounterexample

section Theorem511

variable {S : Type*} [Semigroup S] [PartialOrder S] [MulLeftMono S] [MulRightMono S]

/-- **Theorem 5.11**: A regular ordered semigroup $S$ is left Clifford if and only if it is a
complete semilattice of left group-like ordered subsemigroups. -/
theorem thm_5_11 [IsRegularOrderedSemigroup S] :
    IsLeftCliffordOrderedSemigroup S ↔
      IsCompleteSemilatticeOf (IsLeftGroupLikeSubsemigroup (S := S)) := by
  constructor
  · intro hLC
    have hComp : IsCompleteSemilatticeCongruence (greenL (S := S)) :=
      (isLeastCompleteSemilatticeCongruence_greenL_of_isLeftClifford (S := S)).1
    refine ⟨greenL (S := S), hComp, fun c ↦ ?_⟩
    have hmul : ∀ ⦃a b : S⦄, a ∈ relClass greenL c → b ∈ relClass greenL c →
        a * b ∈ relClass greenL c := fun _ _ ha hb ↦ hComp.1.mul_mem_relClass ha hb
    refine ⟨hmul, ⟨c, greenL_refl c⟩, hmul, ?_, ?_⟩
    · intro a ha
      obtain ⟨s, has⟩ := IsRegularOrderedSemigroup.orderedRegular a
      refine ⟨s * a * s, ?_, ?_⟩
      · exact greenL_trans ha (completeSemilatticeCongruence_rel_of_le_mul_mul hComp has)
      · calc
          a ≤ a * s * a := has
          _ ≤ (a * s) * (a * s * a) := mul_le_mul_right has (a * s)
          _ = a * (s * a * s) * a := by simp only [mul_assoc]
    · intro a b ha hb
      have hab : greenL a b := greenL_trans (greenL_symm ha) hb
      obtain ⟨⟨x, hax⟩, _⟩ := (greenL_iff_exists_le a b).mp hab
      obtain ⟨s, has⟩ := IsRegularOrderedSemigroup.orderedRegular a
      obtain ⟨t, hbt⟩ := IsRegularOrderedSemigroup.orderedRegular b
      let u : S := a * s * x * b * t
      have ha_ub : a ≤ u * b := by
        calc
          a ≤ a * s * a := has
          _ ≤ (a * s) * (x * b) := mul_le_mul_right hax (a * s)
          _ = (a * s * x) * b := by simp only [mul_assoc]
          _ ≤ (a * s * x) * (b * t * b) := mul_le_mul_right hbt (a * s * x)
          _ = u * b := by simp only [u, mul_assoc]
      have ha_u : greenL a u := by
        have h1 : greenL a (a * (u * b)) := hComp.complete ha_ub
        have h_au : greenL (a * u) u := by
          change greenL (a * (a * s * x * b * t)) (a * s * x * b * t)
          have heq : a * (a * s * x * b * t) = (a * a) * (s * x * b * t) := by
            simp only [mul_assoc]
          have heq' : a * s * x * b * t = a * (s * x * b * t) := by
            simp only [mul_assoc]
          rw [heq, heq']
          exact hComp.isCongruence.mul_right (s * x * b * t)
            (hComp.isCongruence.symm (hComp.1.idem a))
        have h_ub : greenL (u * b) u := by
          change greenL ((a * s * x * b * t) * b) (a * s * x * b * t)
          have heq : (a * s * x * b * t) * b = (a * s * x) * (b * t * b) := by
            simp only [mul_assoc]
          have heq' : a * s * x * b * t = (a * s * x) * (b * t) := by
            simp only [mul_assoc]
          rw [heq, heq']
          exact hComp.isCongruence.mul_left (a * s * x)
            (semilatticeCongruence_mul_self_right hComp.1 b t)
        have h2 : greenL (a * (u * b)) (u * b) := by
          rw [← mul_assoc]
          exact hComp.isCongruence.mul_right b h_au
        exact greenL_trans h1 (greenL_trans h2 h_ub)
      exact ⟨u, greenL_trans ha ha_u, ha_ub⟩
  · rintro ⟨r, hr, hL⟩
    refine isLeftClifford_iff_exists_le_mul_left.mpr fun a b ↦ ?_
    have hab : a * b ∈ relClass r (a * b) := hr.isCongruence.refl (a * b)
    have hba : b * a ∈ relClass r (a * b) := hr.1.comm a b
    obtain ⟨y, _, hy⟩ := (hL (a * b)).2.2.2.2 hab hba
    exact ⟨y * b, by simpa only [mul_assoc] using hy⟩

end Theorem511

section RightCliffordDuals

variable {S : Type*} [Semigroup S] [PartialOrder S] [MulLeftMono S] [MulRightMono S]

/-- Dual of **Theorem 5.8** for right Clifford ordered semigroups: in a regular ordered semigroup
$S$, the following are equivalent:
(1) $S$ is right Clifford;
(2) $(S e] \subseteq (e S]$ for every ordered idempotent $e \in E_\leq(S)$;
(3) for all $a \in S$ and $e \in E_\leq(S)$ there exists $x \in S$ with $a e \leq e x$;
(4) for all $a, b \in S$ there exists $x \in S$ with $a b \leq b x$;
(5) $\mathcal{L} \subseteq \mathcal{R}$ on $S$. -/
theorem thm_5_8_dual [IsRegularOrderedSemigroup S] :
    [ IsRightCliffordOrderedSemigroup S,
      ∀ e ∈ orderedIdempotents S,
        downClosure {z : S | ∃ s : S, z = s * e} ⊆ downClosure {z : S | ∃ s : S, z = e * s},
      ∀ a : S, ∀ e ∈ orderedIdempotents S, ∃ x : S, a * e ≤ e * x,
      ∀ a b : S, ∃ x : S, a * b ≤ b * x,
      ∀ a b : S, greenL a b → greenR a b ].TFAE := by
  tfae_have 1 → 2 := fun h e _ ↦ h.downClosure_mul_subset e
  tfae_have 2 → 3 := fun h a e he ↦ by
    have hmem : a * e ∈ downClosure {z : S | ∃ s : S, z = e * s} :=
      h e he (mem_downClosure_iff.mpr ⟨a * e, ⟨a, rfl⟩, le_rfl⟩)
    rcases mem_downClosure_iff.mp hmem with ⟨_, ⟨x, rfl⟩, hx⟩
    exact ⟨x, hx⟩
  tfae_have 3 → 4 := fun h a b ↦ by
    obtain ⟨s, hbs⟩ := IsRegularOrderedSemigroup.orderedRegular b
    have hbs_idem : b * s ∈ orderedIdempotents S :=
      mul_mem_orderedIdempotents_of_le_mul_mul hbs
    obtain ⟨u, hu⟩ := h a (b * s) hbs_idem
    refine ⟨s * u * b, ?_⟩
    calc
      a * b ≤ a * (b * s * b) := mul_le_mul_right hbs a
      _ = (a * (b * s)) * b := by simp only [mul_assoc]
      _ ≤ ((b * s) * u) * b := mul_le_mul_left hu b
      _ = b * (s * u * b) := by simp only [mul_assoc]
  tfae_have 4 → 5 := fun h a b hL ↦ by
    rcases (greenL_iff_exists_le a b).mp hL with ⟨⟨s, hs⟩, ⟨t, ht⟩⟩
    obtain ⟨x, hx⟩ := h s b
    obtain ⟨y, hy⟩ := h t a
    exact (greenR_iff_exists_le a b).mpr ⟨⟨x, hs.trans hx⟩, ⟨y, ht.trans hy⟩⟩
  tfae_have 5 → 1 := fun h ↦ by
    refine ⟨fun a u hu ↦ ?_⟩
    rcases mem_downClosure_iff.mp hu with ⟨_, ⟨s, rfl⟩, hus⟩
    obtain ⟨t, htsa⟩ := IsRegularOrderedSemigroup.orderedRegular (s * a)
    have hL : greenL (s * a) (a * t * s * a) := by
      refine (greenL_iff_exists_le (s * a) (a * t * s * a)).mpr ⟨⟨s, ?_⟩, ⟨a * t, ?_⟩⟩
      · simpa only [mul_assoc] using htsa
      · simp only [mul_assoc, le_rfl]
    have hR : greenR (s * a) (a * t * s * a) := h (s * a) (a * t * s * a) hL
    obtain ⟨⟨x, hx⟩, _⟩ := (greenR_iff_exists_le (s * a) (a * t * s * a)).mp hR
    refine mem_downClosure_iff.mpr ⟨a * (t * s * a * x), ⟨t * s * a * x, rfl⟩, ?_⟩
    calc
      u ≤ s * a := hus
      _ ≤ (a * t * s * a) * x := hx
      _ = a * (t * s * a * x) := by simp only [mul_assoc]
  tfae_finish

/-- Equivalence `(1) ↔ (4)` of `thm_5_8_dual`: a regular ordered semigroup $S$ is right Clifford
if and only if for all $a, b \in S$ there exists $x \in S$ with $a b \leq b x$. -/
theorem isRightClifford_iff_exists_le_mul_right [IsRegularOrderedSemigroup S] :
    IsRightCliffordOrderedSemigroup S ↔ ∀ a b : S, ∃ x : S, a * b ≤ b * x :=
  thm_5_8_dual.out 1 4

/-- Equivalence `(1) ↔ (3)` of `thm_5_8_dual`: a regular ordered semigroup $S$ is right Clifford
if and only if for all $a \in S$ and $e \in E_\leq(S)$ there exists $x \in S$ with
$a e \leq e x$. -/
theorem isRightClifford_iff_orderedIdempotent_le_mul_right [IsRegularOrderedSemigroup S] :
    IsRightCliffordOrderedSemigroup S ↔
      ∀ a : S, ∀ e ∈ orderedIdempotents S, ∃ x : S, a * e ≤ e * x :=
  thm_5_8_dual.out 1 3

/-- Equivalence `(1) ↔ (5)` of `thm_5_8_dual`: a regular ordered semigroup $S$ is right Clifford
if and only if $\mathcal{L} \subseteq \mathcal{R}$ on $S$. -/
theorem isRightClifford_iff_greenL_le_greenR [IsRegularOrderedSemigroup S] :
    IsRightCliffordOrderedSemigroup S ↔ ∀ a b : S, greenL a b → greenR a b :=
  thm_5_8_dual.out 1 5

/-- Dual of **Theorem 5.9**: An ordered semigroup $S$ is right Clifford if and only if
$a \in (a^2 S a]$ for every $a \in S$ and $e f \in (f e S e f]$ for all ordered idempotents
$e, f \in E_\leq(S)$. -/
theorem thm_5_9_dual :
    IsRightCliffordOrderedSemigroup S ↔
      (∀ a : S, a ∈ downClosure {z : S | ∃ s : S, z = (a * a) * s * a}) ∧
      (∀ e ∈ orderedIdempotents S, ∀ f ∈ orderedIdempotents S,
        e * f ∈ downClosure {z : S | ∃ s : S, z = (f * e) * s * (e * f)}) := by
  constructor
  · intro hRC
    have : IsRegularOrderedSemigroup S := hRC.toIsRegularOrderedSemigroup
    have h4 : ∀ a b : S, ∃ x : S, a * b ≤ b * x := isRightClifford_iff_exists_le_mul_right.mp hRC
    have h1 : ∀ a : S, a ∈ downClosure {z : S | ∃ s : S, z = (a * a) * s * a} := by
      intro a
      obtain ⟨x, hax⟩ := IsRegularOrderedSemigroup.orderedRegular a
      obtain ⟨x₁, hx₁⟩ := h4 x a
      refine mem_downClosure_iff.mpr ⟨(a * a) * (x₁ * x) * a, ⟨x₁ * x, rfl⟩, ?_⟩
      calc
        a ≤ a * x * a := hax
        _ ≤ (a * x * a) * x * a := mul_le_mul_left (mul_le_mul_left hax x) a
        _ = a * (x * a) * (x * a) := by simp only [mul_assoc]
        _ ≤ a * (a * x₁) * (x * a) := mul_le_mul_left (mul_le_mul_right hx₁ a) (x * a)
        _ = (a * a) * (x₁ * x) * a := by simp only [mul_assoc]
    refine ⟨h1, fun e _ f _ ↦ ?_⟩
    rcases mem_downClosure_iff.mp (h1 (e * f)) with ⟨_, ⟨x₂, rfl⟩, hx₂⟩
    obtain ⟨x₃, hx₃⟩ := h4 e (f * e)
    refine mem_downClosure_iff.mpr ⟨(f * e) * (x₃ * f * x₂) * (e * f), ⟨x₃ * f * x₂, rfl⟩, ?_⟩
    calc
      e * f ≤ ((e * f) * (e * f)) * x₂ * (e * f) := hx₂
      _ = (e * (f * e)) * (f * x₂ * (e * f)) := by simp only [mul_assoc]
      _ ≤ ((f * e) * x₃) * (f * x₂ * (e * f)) := mul_le_mul_left hx₃ (f * x₂ * (e * f))
      _ = (f * e) * (x₃ * f * x₂) * (e * f) := by simp only [mul_assoc]
  · rintro ⟨h1, h2⟩
    have hreg : IsRegularOrderedSemigroup S :=
      ⟨fun a ↦ by
        rcases mem_downClosure_iff.mp (h1 a) with ⟨_, ⟨s, rfl⟩, hs⟩
        exact ⟨a * s, by simpa only [mul_assoc] using hs⟩⟩
    refine isRightClifford_iff_orderedIdempotent_le_mul_right.mpr fun b e he ↦ ?_
    let c : S := b * e
    obtain ⟨c', hc'⟩ := (hreg.orderedRegular c).exists_isOrderedInverse
    have hf : c * c' ∈ orderedIdempotents S := hc'.mul_mem_orderedIdempotents_left
    have hg : c' * c ∈ orderedIdempotents S := hc'.mul_mem_orderedIdempotents_right
    rcases mem_downClosure_iff.mp (h1 c') with ⟨_, ⟨s, rfl⟩, hs⟩
    have hc_le : c ≤ ((c * c') * (c' * c)) * (c' * s * c' * c) := by
      calc
        c ≤ c * c' * c := hc'.1
        _ ≤ c * ((c' * c') * s * c') * c := mul_le_mul_left (mul_le_mul_right hs c) c
        _ = (c * c') * c' * (s * c' * c) := by simp only [mul_assoc]
        _ ≤ (c * c') * (c' * c * c') * (s * c' * c) :=
          mul_le_mul_left (mul_le_mul_right hc'.2 (c * c')) (s * c' * c)
        _ = ((c * c') * (c' * c)) * (c' * s * c' * c) := by simp only [mul_assoc]
    rcases mem_downClosure_iff.mp (h2 (c * c') hf (c' * c) hg) with ⟨_, ⟨u, rfl⟩, hu⟩
    let W₁ : S := (c * c') * u * ((c * c') * (c' * c)) * (c' * s * c' * c)
    have hc_W₁ : c ≤ (c' * c) * W₁ := by
      calc
        c ≤ ((c * c') * (c' * c)) * (c' * s * c' * c) := hc_le
        _ ≤ (((c' * c) * (c * c')) * u * ((c * c') * (c' * c))) * (c' * s * c' * c) :=
          mul_le_mul_left hu (c' * s * c' * c)
        _ = (c' * c) * W₁ := by simp only [W₁, mul_assoc]
    have he_idem : e ≤ e * e := isOrderedIdempotent_iff.mp (mem_orderedIdempotents_iff.mp he)
    have hg_ge : c' * c ≤ (c' * c) * e := by
      calc
        c' * c = c' * (b * e) := rfl
        _ ≤ c' * (b * (e * e)) := mul_le_mul_right (mul_le_mul_right he_idem b) c'
        _ = (c' * c) * e := by simp only [c, mul_assoc]
    rcases mem_downClosure_iff.mp (h2 (c' * c) hg e he) with ⟨_, ⟨v, rfl⟩, hv⟩
    refine ⟨(c' * c) * v * ((c' * c) * e) * W₁, ?_⟩
    calc
      b * e = c := rfl
      _ ≤ (c' * c) * W₁ := hc_W₁
      _ ≤ ((c' * c) * e) * W₁ := mul_le_mul_left hg_ge W₁
      _ ≤ ((e * (c' * c)) * v * ((c' * c) * e)) * W₁ := mul_le_mul_left hv W₁
      _ = e * ((c' * c) * v * ((c' * c) * e) * W₁) := by simp only [mul_assoc]

/-- Forward direction of the dual of **Theorem 5.10**: in any right Clifford ordered semigroup $S$,
Green's relation $\mathcal{R}$ is the least complete semilattice congruence on $S$. -/
theorem isLeastCompleteSemilatticeCongruence_greenR_of_isRightClifford
    [IsRightCliffordOrderedSemigroup S] :
    IsLeastCompleteSemilatticeCongruence (greenR (S := S)) := by
  have h4 : ∀ a b : S, ∃ x : S, a * b ≤ b * x :=
    isRightClifford_iff_exists_le_mul_right.mp inferInstance
  have hLeft : IsLeftCongruence (greenR (S := S)) :=
    ⟨equivalence_greenR, fun _ _ c hab ↦ greenR_mul_left c hab⟩
  have hRight : IsRightCongruence (greenR (S := S)) := by
    refine ⟨equivalence_greenR, fun a b c hab ↦ ?_⟩
    rcases (greenR_iff_exists_le a b).mp hab with ⟨⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩⟩
    obtain ⟨u, hu⟩ := h4 s₁ c
    obtain ⟨v, hv⟩ := h4 s₂ c
    refine (greenR_iff_exists_le (a * c) (b * c)).mpr ⟨⟨u, ?_⟩, ⟨v, ?_⟩⟩
    · calc
        a * c ≤ (b * s₁) * c := mul_le_mul_left hs₁ c
        _ = b * (s₁ * c) := mul_assoc b s₁ c
        _ ≤ b * (c * u) := mul_le_mul_right hu b
        _ = (b * c) * u := (mul_assoc b c u).symm
    · calc
        b * c ≤ (a * s₂) * c := mul_le_mul_left hs₂ c
        _ = a * (s₂ * c) := mul_assoc a s₂ c
        _ ≤ a * (c * v) := mul_le_mul_right hv a
        _ = (a * c) * v := (mul_assoc a c v).symm
  have hIdem_le : ∀ a : S, ∃ w : S, a ≤ (a * a) * w := fun a ↦ by
    obtain ⟨y, hay⟩ := IsRegularOrderedSemigroup.orderedRegular a
    obtain ⟨w, hw⟩ := h4 y a
    refine ⟨w, ?_⟩
    calc
      a ≤ a * y * a := hay
      _ = a * (y * a) := mul_assoc a y a
      _ ≤ a * (a * w) := mul_le_mul_right hw a
      _ = (a * a) * w := (mul_assoc a a w).symm
  have hComm_le : ∀ p q : S, ∃ z : S, p * q ≤ (q * p) * z := fun p q ↦ by
    obtain ⟨x, hx⟩ := IsRegularOrderedSemigroup.orderedRegular (p * q)
    obtain ⟨u₁, hu₁⟩ := h4 p q
    obtain ⟨u₂, hu₂⟩ := h4 (u₁ * x) p
    refine ⟨u₂ * q, ?_⟩
    calc
      p * q ≤ (p * q) * x * (p * q) := hx
      _ ≤ (q * u₁) * x * (p * q) := mul_le_mul_left (mul_le_mul_left hu₁ x) (p * q)
      _ = q * ((u₁ * x) * p) * q := by simp only [mul_assoc]
      _ ≤ q * (p * u₂) * q := mul_le_mul_left (mul_le_mul_right hu₂ q) q
      _ = (q * p) * (u₂ * q) := by simp only [mul_assoc]
  have hSemi : IsSemilatticeCongruence (greenR (S := S)) := by
    refine ⟨⟨hLeft, hRight⟩, fun a ↦ ?_, fun a b ↦ ?_⟩
    · exact (greenR_iff_exists_le a (a * a)).mpr ⟨hIdem_le a, ⟨a, le_rfl⟩⟩
    · exact (greenR_iff_exists_le (a * b) (b * a)).mpr ⟨hComm_le a b, hComm_le b a⟩
  have hComp : IsCompleteSemilatticeCongruence (greenR (S := S)) := by
    refine ⟨hSemi, fun a b hab ↦ ?_⟩
    obtain ⟨w, hw⟩ := hIdem_le a
    refine (greenR_iff_exists_le a (a * b)).mpr ⟨⟨w, ?_⟩, ⟨b, le_rfl⟩⟩
    calc
      a ≤ (a * a) * w := hw
      _ ≤ (a * b) * w := mul_le_mul_left (mul_le_mul_right hab a) w
  refine ⟨hComp, fun ξ hξ a b hab ↦ ?_⟩
  rcases (greenR_iff_exists_le a b).mp hab with ⟨⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩
  have hξa : ξ a (a * b) := completeSemilatticeCongruence_rel_mul_of_le_mul_right hξ ht₁
  have hξb : ξ b (b * a) := completeSemilatticeCongruence_rel_mul_of_le_mul_right hξ ht₂
  exact hξ.isCongruence.trans hξa
    (hξ.isCongruence.trans (hξ.1.comm a b) (hξ.isCongruence.symm hξb))

/-- Dual of **Theorem 5.10** (with regularity): A regular ordered semigroup $S$ is right Clifford
if and only if Green's relation $\mathcal{R}$ is the least complete semilattice congruence on
$S$. -/
theorem thm_5_10_dual [IsRegularOrderedSemigroup S] :
    IsRightCliffordOrderedSemigroup S ↔ IsLeastCompleteSemilatticeCongruence (greenR (S := S)) := by
  constructor
  · intro hRC
    exact isLeastCompleteSemilatticeCongruence_greenR_of_isRightClifford
  · intro hR
    refine isRightClifford_iff_exists_le_mul_right.mpr fun a b ↦ ?_
    have hcomm : greenR (a * b) (b * a) := hR.1.1.comm a b
    obtain ⟨⟨u, hu⟩, _⟩ := (greenR_iff_exists_le (a * b) (b * a)).mp hcomm
    exact ⟨a * u, by simpa only [mul_assoc] using hu⟩

/-- Dual of **Theorem 5.11**: A regular ordered semigroup $S$ is right Clifford if and only if it
is a complete semilattice of right group-like ordered subsemigroups. -/
theorem thm_5_11_dual [IsRegularOrderedSemigroup S] :
    IsRightCliffordOrderedSemigroup S ↔
      IsCompleteSemilatticeOf (IsRightGroupLikeSubsemigroup (S := S)) := by
  constructor
  · intro hRC
    have hComp : IsCompleteSemilatticeCongruence (greenR (S := S)) :=
      (isLeastCompleteSemilatticeCongruence_greenR_of_isRightClifford (S := S)).1
    refine ⟨greenR (S := S), hComp, fun c ↦ ?_⟩
    have hmul : ∀ ⦃a b : S⦄, a ∈ relClass greenR c → b ∈ relClass greenR c →
        a * b ∈ relClass greenR c := fun _ _ ha hb ↦ hComp.1.mul_mem_relClass ha hb
    refine ⟨hmul, ⟨c, greenR_refl c⟩, hmul, ?_, ?_⟩
    · intro a ha
      obtain ⟨s, has⟩ := IsRegularOrderedSemigroup.orderedRegular a
      refine ⟨s * a * s, ?_, ?_⟩
      · exact greenR_trans ha (completeSemilatticeCongruence_rel_of_le_mul_mul hComp has)
      · calc
          a ≤ a * s * a := has
          _ ≤ (a * s) * (a * s * a) := mul_le_mul_right has (a * s)
          _ = a * (s * a * s) * a := by simp only [mul_assoc]
    · intro a b ha hb
      have hab : greenR a b := greenR_trans (greenR_symm ha) hb
      obtain ⟨⟨x, hax⟩, _⟩ := (greenR_iff_exists_le a b).mp hab
      obtain ⟨s, has⟩ := IsRegularOrderedSemigroup.orderedRegular a
      obtain ⟨t, hbt⟩ := IsRegularOrderedSemigroup.orderedRegular b
      let u : S := t * b * x * s * a
      have ha_bu : a ≤ b * u := by
        calc
          a ≤ a * s * a := has
          _ ≤ (b * x) * s * a := mul_le_mul_left (mul_le_mul_left hax s) a
          _ = b * (x * s * a) := by simp only [mul_assoc]
          _ ≤ (b * t * b) * (x * s * a) := mul_le_mul_left hbt (x * s * a)
          _ = b * u := by simp only [u, mul_assoc]
      have ha_u : greenR a u := by
        have h1 : greenR a (a * (b * u)) := hComp.complete ha_bu
        have h_bu : greenR (b * u) u := by
          change greenR (b * (t * b * x * s * a)) (t * b * x * s * a)
          have heq : b * (t * b * x * s * a) = (b * (t * b)) * (x * s * a) := by
            simp only [mul_assoc]
          have heq' : t * b * x * s * a = (t * b) * (x * s * a) := by
            simp only [mul_assoc]
          rw [heq, heq']
          exact hComp.isCongruence.mul_right (x * s * a)
            (semilatticeCongruence_mul_self_left hComp.1 t b)
        have h_au : greenR (a * u) u := by
          change greenR (a * (t * b * x * s * a)) (t * b * x * s * a)
          exact semilatticeCongruence_mul_self_left hComp.1 (t * b * x * s) a
        have h2 : greenR (a * (b * u)) (a * u) := hComp.isCongruence.mul_left a h_bu
        exact greenR_trans h1 (greenR_trans h2 h_au)
      exact ⟨u, greenR_trans ha ha_u, ha_bu⟩
  · rintro ⟨r, hr, hR⟩
    refine isRightClifford_iff_exists_le_mul_right.mpr fun a b ↦ ?_
    have hab : a * b ∈ relClass r (a * b) := hr.isCongruence.refl (a * b)
    have hba : b * a ∈ relClass r (a * b) := hr.1.comm a b
    obtain ⟨y, _, hy⟩ := (hR (a * b)).2.2.2.2 hab hba
    exact ⟨a * y, by simpa only [mul_assoc] using hy⟩

end RightCliffordDuals

end Papers.arxiv_1701_01282
