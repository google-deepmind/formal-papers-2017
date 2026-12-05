module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anjan Kumar Bhuniya, Kalyan Hansda, "On
   completely regular and Clifford ordered semigroups", arXiv:1701.01282,
   https://arxiv.org/abs/1701.01282. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1701_01282.CompletelyRegular

/-!
# Idempotent Group-Like Components and Clifford's Theorem for Completely Regular Ordered Semigroups

This module formalizes the second part of Section 4.2 of Bhuniya and Hansda,
*On completely regular and Clifford ordered semigroups* (`arXiv:1701.01282v1`):

- **Lemma 4.9** (`lemma_4_9`): Every completely regular element $a \in Gr_\leq(S)$ of an ordered
  semigroup admits an ordered idempotent $e \in E_\leq(S)$ with $a \leq e a$ and $a \leq a e$.
- **Lemma 4.10** (`lemma_4_10`): For $e \in E_\leq(S)$ and $a \in e S e$, $a \leq e a$ and
  $a \leq a e$.
- Nonemptiness of the idempotent component $G_e$ (`self_mem_idempotentGroupComponent`,
  `idempotentGroupComponent_nonempty`).
- **Lemma 4.11** (`lemma_4_11`, `exists_mem_idempotentGroupComponent`): In a completely regular
  ordered semigroup $S$, for every $a \in S$ there exist $e \in E_\leq(S)$ and $z \in G_e$ such
  that $a \leq e a$, $a \leq a e$, $e \leq z a$, and $e \leq a z$ (so $a \in G_e$).
- **Theorem 4.12** (`thm_4_12`): For every $e \in E_\leq(S)$, the subset $G_e$ is a group-like
  ordered subsemigroup of $S$.
- **Lemma 4.13** (`isCompleteSemilatticeCongruence_greenJ`, `lemma_4_13`, `greenJ_iff_greenN`,
  `greenJ_eq_greenN`): In a completely regular ordered semigroup $S$, Green's relation
  $\mathcal{J}$ is the least complete semilattice congruence on $S$ (hence $\mathcal{J} =
  \mathcal{N}$).
- **Theorem 4.14** (`isCompletelySimpleSubsemigroup_greenJClass`, `thm_4_14`): Clifford's theorem
  that an ordered semigroup is completely regular if and only if it is a complete semilattice of
  completely simple ordered semigroups.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1701_01282

open PaperLib PaperLib.OrderedSemigroup

section IdempotentGroupComponents

/-- Every ordered idempotent $e \in E_\leq(S)$ belongs to its own component $G_e$. -/
theorem self_mem_idempotentGroupComponent {S : Type*} [Mul S] [LE S] {e : S}
    (he : e ∈ orderedIdempotents S) :
    e ∈ idempotentGroupComponent e :=
  ⟨he, he, e, he, he⟩

/-- For every ordered idempotent $e \in E_\leq(S)$, the component $G_e$ is nonempty. -/
theorem idempotentGroupComponent_nonempty {S : Type*} [Mul S] [LE S] {e : S}
    (he : e ∈ orderedIdempotents S) :
    (idempotentGroupComponent e).Nonempty :=
  ⟨e, self_mem_idempotentGroupComponent he⟩

variable {S : Type*} [Semigroup S] [PartialOrder S] [MulLeftMono S] [MulRightMono S]

private theorem mul_le_idempotent_witness {a t : S} (ht : a ≤ (a * a) * t * (a * a)) :
    let e : S := (a * a) * t * (a * a) * t * (a * a)
    e ∈ orderedIdempotents S ∧ a ≤ e * a ∧ a ≤ a * e := by
  intro e
  have ha_ae : a ≤ a * e := by
    calc
      a ≤ (a * a) * t * (a * a) := ht
      _ = a * a * (t * (a * a)) := by simp only [mul_assoc]
      _ ≤ a * ((a * a) * t * (a * a)) * (t * (a * a)) :=
        mul_le_mul_left (mul_le_mul_right ht a) (t * (a * a))
      _ = a * e := by simp only [e, mul_assoc]
  have ha_ea : a ≤ e * a := by
    calc
      a ≤ (a * a) * t * (a * a) := ht
      _ = ((a * a) * t) * a * a := by simp only [mul_assoc]
      _ ≤ ((a * a) * t) * ((a * a) * t * (a * a)) * a :=
        mul_le_mul_left (mul_le_mul_right ht ((a * a) * t)) a
      _ = e * a := by simp only [e, mul_assoc]
  have he : e ∈ orderedIdempotents S := by
    change e ≤ e * e
    calc
      e = ((a * a) * t * (a * a) * t * a) * a := by simp only [e, mul_assoc]
      _ ≤ ((a * a) * t * (a * a) * t * a) * (a * e) := mul_le_mul_right ha_ae _
      _ = e * e := by simp only [e, mul_assoc]
  exact ⟨he, ha_ea, ha_ae⟩

/-- **Lemma 4.9**: For every completely regular element $a \in Gr_\leq(S)$ of an ordered semigroup
$S$, there exists an ordered idempotent $e \in E_\leq(S)$ such that $a \leq e a$ and
$a \leq a e$. -/
theorem lemma_4_9 {a : S} (ha : a ∈ completelyRegularElements S) :
    ∃ e ∈ orderedIdempotents S, a ≤ e * a ∧ a ≤ a * e := by
  obtain ⟨t, ht⟩ := ha
  obtain ⟨he, ha_ea, ha_ae⟩ := mul_le_idempotent_witness ht
  exact ⟨(a * a) * t * (a * a) * t * (a * a), he, ha_ea, ha_ae⟩

/-- **Lemma 4.10**: Let $S$ be an ordered semigroup and $e \in E_\leq(S)$. Then every $a \in e S e$
satisfies $a \leq e a$ and $a \leq a e$. -/
theorem lemma_4_10 {e a : S} (he : e ∈ orderedIdempotents S)
    (ha : a ∈ {z : S | ∃ s : S, z = e * s * e}) :
    a ≤ e * a ∧ a ≤ a * e := by
  rcases ha with ⟨s, rfl⟩
  have he' : e ≤ e * e := he
  constructor
  · calc
      e * s * e ≤ (e * e) * s * e := mul_le_mul_left (mul_le_mul_left he' s) e
      _ = e * (e * s * e) := by simp only [mul_assoc]
  · calc
      e * s * e ≤ (e * s) * (e * e) := mul_le_mul_right he' (e * s)
      _ = (e * s * e) * e := by simp only [mul_assoc]

/-- **Lemma 4.11**: In a completely regular ordered semigroup $S$, for every $a \in S$ there exist
$e \in E_\leq(S)$ and $z \in G_e$ such that $a \leq e a$, $a \leq a e$, $e \leq z a$, and
$e \leq a z$. -/
theorem lemma_4_11 [IsCompletelyRegularOrderedSemigroup S] (a : S) :
    ∃ e ∈ orderedIdempotents S, ∃ z ∈ idempotentGroupComponent e,
      a ≤ e * a ∧ a ≤ a * e ∧ e ≤ z * a ∧ e ≤ a * z := by
  obtain ⟨t, ht⟩ := IsCompletelyRegularOrderedSemigroup.completelyRegular a
  let e : S := (a * a) * t * (a * a) * t * (a * a)
  let z : S := (a * a) * t * (a * a) * t * (a * a) * t * (a * a)
  obtain ⟨he, ha_ea, ha_ae⟩ := mul_le_idempotent_witness ht
  have he_za : e ≤ z * a := by
    calc
      e = ((a * a) * t * (a * a) * t) * a * a := by simp only [e, mul_assoc]
      _ ≤ ((a * a) * t * (a * a) * t) * ((a * a) * t * (a * a)) * a :=
        mul_le_mul_left (mul_le_mul_right ht _) a
      _ = z * a := by simp only [z, mul_assoc]
  have he_az : e ≤ a * z := by
    calc
      e = a * a * (t * (a * a) * t * (a * a)) := by simp only [e, mul_assoc]
      _ ≤ a * ((a * a) * t * (a * a)) * (t * (a * a) * t * (a * a)) :=
        mul_le_mul_left (mul_le_mul_right ht a) _
      _ = a * z := by simp only [z, mul_assoc]
  have hz_ez : z ≤ e * z := by
    calc
      z = a * (a * t * (a * a) * t * (a * a) * t * (a * a)) := by simp only [z, mul_assoc]
      _ ≤ (e * a) * (a * t * (a * a) * t * (a * a) * t * (a * a)) := mul_le_mul_left ha_ea _
      _ = e * z := by simp only [z, mul_assoc]
  have hz_ze : z ≤ z * e := by
    calc
      z = ((a * a) * t * (a * a) * t * (a * a) * t * a) * a := by simp only [z, mul_assoc]
      _ ≤ ((a * a) * t * (a * a) * t * (a * a) * t * a) * (a * e) := mul_le_mul_right ha_ae _
      _ = z * e := by simp only [z, mul_assoc]
  have hz_mem : z ∈ idempotentGroupComponent e := ⟨hz_ez, hz_ze, a, he_az, he_za⟩
  exact ⟨e, he, z, hz_mem, ha_ea, ha_ae, he_za, he_az⟩

/-- Corollary of **Lemma 4.11**: Every element $a$ of a completely regular ordered semigroup $S$
belongs to $G_e$ for some ordered idempotent $e \in E_\leq(S)$. -/
theorem exists_mem_idempotentGroupComponent [IsCompletelyRegularOrderedSemigroup S] (a : S) :
    ∃ e ∈ orderedIdempotents S, a ∈ idempotentGroupComponent e := by
  obtain ⟨e, he, z, _, ha_ea, ha_ae, he_za, he_az⟩ := lemma_4_11 a
  exact ⟨e, he, ha_ea, ha_ae, z, he_za, he_az⟩

/-- **Theorem 4.12**: For every ordered idempotent $e \in E_\leq(S)$ of an ordered semigroup $S$
(in particular, of a completely regular ordered semigroup), the subset
$G_e = \{a \in S \mid a \leq e a \wedge a \leq a e \wedge
\exists z \in S,\, e \leq z a \wedge e \leq a z\}$ is a group-like ordered subsemigroup of $S$. -/
theorem thm_4_12 {e : S} (he : e ∈ orderedIdempotents S) :
    IsGroupLikeSubsemigroup (idempotentGroupComponent e) := by
  have hmul : ∀ ⦃a b : S⦄, a ∈ idempotentGroupComponent e → b ∈ idempotentGroupComponent e →
      a * b ∈ idempotentGroupComponent e := by
    rintro a b ⟨ha_ea, ha_ae, w₁, hw₁_l, hw₁_r⟩ ⟨hb_eb, hb_be, z₁, hz₁_l, hz₁_r⟩
    have hab_l : a * b ≤ e * (a * b) := by
      calc
        a * b ≤ (e * a) * b := mul_le_mul_left ha_ea b
        _ = e * (a * b) := mul_assoc e a b
    have hab_r : a * b ≤ (a * b) * e := by
      calc
        a * b ≤ a * (b * e) := mul_le_mul_right hb_be a
        _ = (a * b) * e := (mul_assoc a b e).symm
    refine ⟨hab_l, hab_r, z₁ * w₁, ?_, ?_⟩
    · calc
        e ≤ z₁ * b := hz₁_l
        _ ≤ z₁ * (e * b) := mul_le_mul_right hb_eb z₁
        _ ≤ z₁ * ((w₁ * a) * b) := mul_le_mul_right (mul_le_mul_left hw₁_l b) z₁
        _ = (z₁ * w₁) * (a * b) := by simp only [mul_assoc]
    · calc
        e ≤ a * w₁ := hw₁_r
        _ ≤ (a * e) * w₁ := mul_le_mul_left ha_ae w₁
        _ ≤ (a * (b * z₁)) * w₁ := mul_le_mul_left (mul_le_mul_right hz₁_r a) w₁
        _ = (a * b) * (z₁ * w₁) := by simp only [mul_assoc]
  refine ⟨idempotentGroupComponent_nonempty he, hmul, ?_⟩
  rintro x y hx hy
  have ⟨hx_ex, hx_xe, _⟩ := hx
  have ⟨hy_ey, hy_ye, s, hsy, hys⟩ := hy
  have hmem_ese : e * s * e ∈ idempotentGroupComponent e := by
    obtain ⟨hese_l, hese_r⟩ := lemma_4_10 he ⟨s, rfl⟩
    have he' : e ≤ e * e := he
    refine ⟨hese_l, hese_r, y, ?_, ?_⟩
    · calc
        e ≤ e * e := he'
        _ ≤ (y * s) * e := mul_le_mul_left hys e
        _ ≤ ((y * e) * s) * e := mul_le_mul_left (mul_le_mul_left hy_ye s) e
        _ = y * (e * s * e) := by simp only [mul_assoc]
    · calc
        e ≤ e * e := he'
        _ ≤ e * (s * y) := mul_le_mul_right hsy e
        _ ≤ e * (s * (e * y)) := mul_le_mul_right (mul_le_mul_right hy_ey s) e
        _ = (e * s * e) * y := by simp only [mul_assoc]
  constructor
  · refine ⟨x * (e * s * e), hmul hx hmem_ese, ?_⟩
    calc
      x ≤ x * e := hx_xe
      _ ≤ x * (s * y) := mul_le_mul_right hsy x
      _ ≤ (x * e) * (s * (e * y)) := mul_le_mul' hx_xe (mul_le_mul_right hy_ey s)
      _ = (x * (e * s * e)) * y := by simp only [mul_assoc]
  · refine ⟨(e * s * e) * x, hmul hmem_ese hx, ?_⟩
    calc
      x ≤ e * x := hx_ex
      _ ≤ (y * s) * x := mul_le_mul_left hys x
      _ ≤ ((y * e) * s) * (e * x) := mul_le_mul' (mul_le_mul_left hy_ye s) hx_ex
      _ = y * ((e * s * e) * x) := by simp only [mul_assoc]

end IdempotentGroupComponents

section CliffordDecomposition

private theorem semilattice_mul_self_right {S : Type*} [Semigroup S] {ξ : S → S → Prop}
    (hξ : IsSemilatticeCongruence ξ) (u v : S) :
    ξ (u * v * u) (u * v) := by
  rw [mul_assoc]
  refine hξ.isCongruence.trans (hξ.isCongruence.mul_left u (hξ.comm v u)) ?_
  rw [← mul_assoc]
  exact hξ.isCongruence.mul_right v (hξ.isCongruence.symm (hξ.idem u))

private theorem semilattice_swap_outer {S : Type*} [Semigroup S] {ξ : S → S → Prop}
    (hξ : IsSemilatticeCongruence ξ) (a p b q : S) :
    ξ (a * (p * b * q)) (b * (p * a * q)) := by
  have h1 : ξ (a * p * b) (b * (p * a)) := by
    refine hξ.isCongruence.trans (hξ.comm (a * p) b) ?_
    exact hξ.isCongruence.mul_left b (hξ.comm a p)
  have h2 : ξ ((a * p * b) * q) ((b * (p * a)) * q) := hξ.isCongruence.mul_right q h1
  simpa only [mul_assoc] using h2

variable {S : Type*} [Semigroup S] [PartialOrder S] [MulLeftMono S] [MulRightMono S]

private theorem greenJ_idem [IsCompletelyRegularOrderedSemigroup S] (a : S) :
    greenJ a (a * a) := by
  obtain ⟨t, ht⟩ := IsCompletelyRegularOrderedSemigroup.completelyRegular a
  rw [greenJ_iff_exists_le]
  refine ⟨⟨(a * a) * t * (a * a) * t, a, ?_⟩, ⟨(a * a) * t * a, a, ?_⟩⟩
  · calc
      a ≤ (a * a) * t * (a * a) := ht
      _ = ((a * a) * t) * a * a := by simp only [mul_assoc]
      _ ≤ ((a * a) * t) * ((a * a) * t * (a * a)) * a :=
        mul_le_mul_left (mul_le_mul_right ht ((a * a) * t)) a
      _ = ((a * a) * t * (a * a) * t) * (a * a) * a := by simp only [mul_assoc]
  · calc
      a * a ≤ ((a * a) * t * (a * a)) * a := mul_le_mul_left ht a
      _ = ((a * a) * t * a) * a * a := by simp only [mul_assoc]

private theorem exists_le_mul_swap [IsCompletelyRegularOrderedSemigroup S] (a b : S) :
    ∃ u v : S, a * b ≤ u * (b * a) * v := by
  obtain ⟨⟨u, v, huv⟩, _⟩ := (greenJ_iff_exists_le (a * b) ((a * b) * (a * b))).mp
    (greenJ_idem (a * b))
  refine ⟨u * a, b * v, ?_⟩
  calc
    a * b ≤ u * ((a * b) * (a * b)) * v := huv
    _ = (u * a) * (b * a) * (b * v) := by simp only [mul_assoc]

private theorem greenJ_comm [IsCompletelyRegularOrderedSemigroup S] (a b : S) :
    greenJ (a * b) (b * a) :=
  (greenJ_iff_exists_le (a * b) (b * a)).mpr ⟨exists_le_mul_swap a b, exists_le_mul_swap b a⟩

private theorem exists_le_mul_right_of_le [IsCompletelyRegularOrderedSemigroup S]
    {a b u v : S} (c : S) (hab : a ≤ u * b * v) :
    ∃ x y : S, a * c ≤ x * (b * c) * y := by
  obtain ⟨⟨p, q, hpq⟩, _⟩ := (greenJ_iff_exists_le (a * c) (a * c)).mp (greenJ_refl (a * c))
  obtain ⟨s₁, t₁, hst₁⟩ := exists_le_mul_swap b (v * c)
  obtain ⟨s₂, t₂, hst₂⟩ := exists_le_mul_swap c b
  refine ⟨p * u * s₁ * v * s₂, t₂ * t₁ * q, ?_⟩
  calc
    a * c ≤ p * (a * c) * q := hpq
    _ ≤ p * ((u * b * v) * c) * q := mul_le_mul_left (mul_le_mul_right (mul_le_mul_left hab c) p) q
    _ = (p * u) * (b * (v * c)) * q := by simp only [mul_assoc]
    _ ≤ (p * u) * (s₁ * ((v * c) * b) * t₁) * q :=
      mul_le_mul_left (mul_le_mul_right hst₁ (p * u)) q
    _ = (p * u * s₁ * v) * (c * b) * (t₁ * q) := by simp only [mul_assoc]
    _ ≤ (p * u * s₁ * v) * (s₂ * (b * c) * t₂) * (t₁ * q) :=
      mul_le_mul_left (mul_le_mul_right hst₂ _) (t₁ * q)
    _ = (p * u * s₁ * v * s₂) * (b * c) * (t₂ * t₁ * q) := by simp only [mul_assoc]

/-- First part of **Lemma 4.13**: In a completely regular ordered semigroup $S$, Green's relation
$\mathcal{J}$ is a complete semilattice congruence on $S$. -/
theorem isCompleteSemilatticeCongruence_greenJ [IsCompletelyRegularOrderedSemigroup S] :
    IsCompleteSemilatticeCongruence (greenJ (S := S)) := by
  have hR : IsRightCongruence (greenJ (S := S)) := by
    refine ⟨equivalence_greenJ, fun a b c hab ↦ ?_⟩
    obtain ⟨⟨u, v, huv⟩, ⟨x, y, hxy⟩⟩ := (greenJ_iff_exists_le a b).mp hab
    exact (greenJ_iff_exists_le (a * c) (b * c)).mpr
      ⟨exists_le_mul_right_of_le c huv, exists_le_mul_right_of_le c hxy⟩
  have hL : IsLeftCongruence (greenJ (S := S)) := by
    refine ⟨equivalence_greenJ, fun a b c hab ↦ ?_⟩
    exact greenJ_trans (greenJ_comm c a)
      (greenJ_trans (hR.2 a b c hab) (greenJ_comm b c))
  refine ⟨⟨⟨hL, hR⟩, greenJ_idem, greenJ_comm⟩, fun a b hab ↦ ?_⟩
  rw [greenJ_iff_exists_le]
  obtain ⟨⟨u, v, huv⟩, _⟩ := (greenJ_iff_exists_le a (a * a)).mp (greenJ_idem a)
  obtain ⟨⟨x, y, hxy⟩, _⟩ := (greenJ_iff_exists_le a a).mp (greenJ_refl a)
  refine ⟨⟨u, v, ?_⟩, ⟨x, y * b, ?_⟩⟩
  · calc
      a ≤ u * (a * a) * v := huv
      _ ≤ u * (a * b) * v := mul_le_mul_left (mul_le_mul_right (mul_le_mul_right hab a) u) v
  · calc
      a * b ≤ (x * a * y) * b := mul_le_mul_left hxy b
      _ = x * a * (y * b) := mul_assoc (x * a) y b

/-- **Lemma 4.13**: In a completely regular ordered semigroup $S$, Green's relation $\mathcal{J}$ is
the least complete semilattice congruence on $S$. -/
theorem lemma_4_13 [IsCompletelyRegularOrderedSemigroup S] :
    IsLeastCompleteSemilatticeCongruence (greenJ (S := S)) := by
  refine ⟨isCompleteSemilatticeCongruence_greenJ, fun ξ hξ a b hab ↦ ?_⟩
  obtain ⟨⟨x, y, ha⟩, ⟨u, v, hb⟩⟩ := (greenJ_iff_exists_le a b).mp hab
  have ha' : a ≤ x * u * x * b * y * v * y := by
    calc
      a ≤ x * b * y := ha
      _ ≤ x * (u * a * v) * y := mul_le_mul_left (mul_le_mul_right hb x) y
      _ ≤ x * (u * (x * b * y) * v) * y :=
        mul_le_mul_left (mul_le_mul_right (mul_le_mul_left (mul_le_mul_right ha u) v) x) y
      _ = x * u * x * b * y * v * y := by simp only [mul_assoc]
  have hb' : b ≤ u * x * u * a * v * y * v := by
    calc
      b ≤ u * a * v := hb
      _ ≤ u * (x * b * y) * v := mul_le_mul_left (mul_le_mul_right ha u) v
      _ ≤ u * (x * (u * a * v) * y) * v :=
        mul_le_mul_left (mul_le_mul_right (mul_le_mul_left (mul_le_mul_right hb x) y) u) v
      _ = u * x * u * a * v * y * v := by simp only [mul_assoc]
  have h1 : ξ a (a * (x * u * x * b * y * v * y)) := hξ.complete ha'
  have h2 : ξ b (b * (u * x * u * a * v * y * v)) := hξ.complete hb'
  have hSemi := hξ.isSemilatticeCongruence
  have hCong := hξ.isCongruence
  have h_lhs : ξ (a * (x * u * x * b * y * v * y)) (a * ((u * x) * b * (v * y))) := by
    have hxu : ξ (x * u * x) (u * x) :=
      hCong.trans (semilattice_mul_self_right hSemi x u) (hSemi.comm x u)
    have hyv : ξ (y * v * y) (v * y) :=
      hCong.trans (semilattice_mul_self_right hSemi y v) (hSemi.comm y v)
    have hmid : ξ ((x * u * x) * b * (y * v * y)) ((u * x) * b * (v * y)) :=
      hCong.mul (hCong.mul_right b hxu) hyv
    have hfull := hCong.mul_left a hmid
    simpa only [mul_assoc] using hfull
  have h_rhs : ξ (b * (u * x * u * a * v * y * v)) (b * ((u * x) * a * (v * y))) := by
    have hux : ξ (u * x * u) (u * x) := semilattice_mul_self_right hSemi u x
    have hvy : ξ (v * y * v) (v * y) := semilattice_mul_self_right hSemi v y
    have hmid : ξ ((u * x * u) * a * (v * y * v)) ((u * x) * a * (v * y)) :=
      hCong.mul (hCong.mul_right a hux) hvy
    have hfull := hCong.mul_left b hmid
    simpa only [mul_assoc] using hfull
  have h_swap : ξ (a * ((u * x) * b * (v * y))) (b * ((u * x) * a * (v * y))) :=
    semilattice_swap_outer hSemi a (u * x) b (v * y)
  exact hCong.trans h1
    (hCong.trans h_lhs (hCong.trans h_swap (hCong.trans (hCong.symm h_rhs) (hCong.symm h2))))

/-- In a completely regular ordered semigroup $S$, Green's relation $\mathcal{J}$ coincides
pointwise with Kehayopulu's filter congruence $\mathcal{N}$. -/
theorem greenJ_iff_greenN [IsCompletelyRegularOrderedSemigroup S] {a b : S} :
    greenJ a b ↔ greenN a b :=
  ⟨(lemma_4_13 (S := S)).2 greenN isLeastCompleteSemilatticeCongruence_greenN.1 a b,
    (isLeastCompleteSemilatticeCongruence_greenN (S := S)).2 greenJ
      isCompleteSemilatticeCongruence_greenJ a b⟩

/-- In a completely regular ordered semigroup $S$, Green's relation $\mathcal{J}$ equals
Kehayopulu's filter congruence $\mathcal{N}$. -/
theorem greenJ_eq_greenN [IsCompletelyRegularOrderedSemigroup S] :
    (greenJ (S := S)) = greenN := by
  funext a b
  exact propext greenJ_iff_greenN

/-- Forward component of **Theorem 4.14**: In a completely regular ordered semigroup $S$, every
$\mathcal{J}$-class is a completely simple ordered subsemigroup of $S$. -/
theorem isCompletelySimpleSubsemigroup_greenJClass [IsCompletelyRegularOrderedSemigroup S]
    (c : S) :
    IsCompletelySimpleSubsemigroup (relClass greenJ c) := by
  have hJ : IsCompleteSemilatticeCongruence (greenJ (S := S)) :=
    isCompleteSemilatticeCongruence_greenJ
  have hSemi := hJ.isSemilatticeCongruence
  have hCong := hJ.isCongruence
  refine ⟨⟨c, greenJ_refl c⟩, fun a b ha hb ↦ hSemi.mul_mem_relClass ha hb, ?_, ?_⟩
  · intro a b ha hb
    have hab : greenJ a b := greenJ_trans (greenJ_symm ha) hb
    obtain ⟨⟨x, y, haxy⟩, _⟩ := (greenJ_iff_exists_le a b).mp hab
    obtain ⟨u, _, hau⟩ := lemma_4_4 a
    have heq1 : a ≤ (x * b * y * x) * b * (y * u * x * b * y) := by
      calc
        a ≤ (a * a) * u * a := hau
        _ ≤ ((x * b * y) * (x * b * y)) * u * (x * b * y) :=
          mul_le_mul' (mul_le_mul_left (mul_le_mul' haxy haxy) u) haxy
        _ = (x * b * y * x) * b * (y * u * x * b * y) := by simp only [mul_assoc]
    have ha_xby : greenJ a (x * b * y) := by
      have h1 : greenJ a (a * (x * b * y)) := hJ.complete haxy
      have h2 : greenJ (a * (x * b * y)) (b * (x * b * y)) := hCong.mul_right (x * b * y) hab
      have h3 : greenJ (b * (x * b * y)) (x * b * y) := by
        have hbx : greenJ (b * x * b) (x * b) :=
          hCong.trans (semilattice_mul_self_right hSemi b x) (hSemi.comm b x)
        have hmul_y : greenJ ((b * x * b) * y) ((x * b) * y) := hCong.mul_right y hbx
        simpa only [mul_assoc] using hmul_y
      exact hCong.trans h1 (hCong.trans h2 h3)
    have ha_xbyx : greenJ a (x * b * y * x) := by
      have hdup : greenJ (x * (b * y) * x) (x * (b * y)) :=
        semilattice_mul_self_right hSemi x (b * y)
      have hdup' : greenJ (x * b * y * x) (x * b * y) := by simpa only [mul_assoc] using hdup
      exact hCong.trans ha_xby (hCong.symm hdup')
    have ha_yuxby : greenJ a (y * u * x * b * y) := by
      let w : S := y * u * x * b * y
      have h1 : greenJ a (a * ((x * b * y * x) * b * w)) := hJ.complete heq1
      have hxb_a : greenJ ((x * b * y * x) * b) a :=
        hCong.trans (hCong.mul (hCong.symm ha_xbyx) (hCong.symm hab))
          (hCong.symm (hSemi.idem a))
      have h2 : greenJ (a * ((x * b * y * x) * b * w)) (a * w) := by
        have h2a : greenJ (a * ((x * b * y * x) * b * w)) (a * (a * w)) :=
          hCong.mul_left a (hCong.mul_right w hxb_a)
        have h2b : greenJ (a * (a * w)) (a * w) := by
          rw [← mul_assoc]
          exact hCong.mul_right w (hCong.symm (hSemi.idem a))
        exact hCong.trans h2a h2b
      have h3 : greenJ (a * w) w := by
        have hw_eq : w = (y * u) * (x * b * y) := by simp only [w, mul_assoc]
        have h3a : greenJ (a * w) ((x * b * y) * ((y * u) * (x * b * y))) := by
          rw [hw_eq]
          exact hCong.mul_right ((y * u) * (x * b * y)) ha_xby
        have h3b : greenJ ((x * b * y) * ((y * u) * (x * b * y))) ((x * b * y) * (y * u)) := by
          rw [← mul_assoc]
          exact semilattice_mul_self_right hSemi (x * b * y) (y * u)
        have h3c : greenJ ((x * b * y) * (y * u)) w := by
          rw [hw_eq]
          exact hSemi.comm (x * b * y) (y * u)
        exact hCong.trans h3a (hCong.trans h3b h3c)
      exact hCong.trans h1 (hCong.trans h2 h3)
    exact ⟨x * b * y * x, greenJ_trans ha ha_xbyx, y * u * x * b * y,
      greenJ_trans ha ha_yuxby, heq1⟩
  · intro a ha
    obtain ⟨_, hHmul, hHgl⟩ := isGroupLikeSubsemigroup_greenHClass (S := S) a
    have haH : a ∈ relClass greenH a := greenH_refl a
    have ha2H : a * a ∈ relClass greenH a := hHmul haH haH
    obtain ⟨⟨s, hsH, hs⟩, _⟩ := hHgl haH ha2H
    obtain ⟨_, ⟨t, htH, ht⟩⟩ := hHgl hsH ha2H
    have htJ : t ∈ relClass greenJ c :=
      greenJ_trans ha (greenL_le_greenJ (greenH_le_greenL htH))
    exact ⟨t, htJ, hs.trans (mul_le_mul_left ht (a * a))⟩

/-- **Theorem 4.14** (Clifford): An ordered semigroup $S$ is completely regular if and only if it is
a complete semilattice of completely simple ordered semigroups. -/
theorem thm_4_14 :
    IsCompletelyRegularOrderedSemigroup S ↔
      IsCompleteSemilatticeOf (S := S) IsCompletelySimpleSubsemigroup := by
  constructor
  · intro hCR
    refine ⟨greenJ, isCompleteSemilatticeCongruence_greenJ, fun c ↦ ?_⟩
    have hCS := isCompletelySimpleSubsemigroup_greenJClass (S := S) c
    exact ⟨hCS.2.1, hCS⟩
  · rintro ⟨r, hr, hP⟩
    refine ⟨fun a ↦ ?_⟩
    have ha : a ∈ relClass r a := hr.isCongruence.refl a
    obtain ⟨x, _, hx⟩ := (hP a).2.2.2.2 ha
    exact ⟨x, hx⟩

end CliffordDecomposition

end Papers.arxiv_1701_01282
