module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yilmaz Simsek, "Combinatorial applications of the special numbers and polynomials",
arXiv:1701.02158v1 (2017-01-09; published in Filomat 32 (2018), no. 20, 6869–6877,
DOI: 10.2298/FIL1820869S), https://arxiv.org/abs/1701.02158. Original paper copyright (c) 2017
Yilmaz Simsek, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical definitions, statements, and proofs translated and formalized in Lean 4; no endorsement
by the original author is implied. See README.md. -/

public import Mathlib.Data.Finset.Card
public import Papers.arxiv_1701_02158.SpecialNumbers

import Mathlib.Tactic

/-!
# Three-Dimensional Triangular Rook Placements and Central Factorial Numbers

This module formalizes Remark 1 of Yilmaz Simsek, *"Combinatorial applications of the special
numbers and polynomials"* (`arXiv:1701.02158v1`): the exact enumeration of non-attacking placements
of `k` rooks on the three-dimensional triangular board of size `m`,
$$B_m = \{(x, y, z) \in \mathbb{N}^3 : x \le z,\; y \le z,\; z < m\},$$
and proves that this count equals the central factorial number of the second kind
`T(m + 1, m + 1 - k)` for all `0 ≤ k ≤ m`.

## Main declarations

- `Papers.arxiv_1701_02158.triBoard3D`: finite board `Finset (ℕ × ℕ × ℕ)` of cells `(x, y, z)`
  with `x ≤ z`, `y ≤ z`, and `z < m`.
- `Papers.arxiv_1701_02158.IsNonAttackingRook3D`: pairwise distinctness of all three coordinates
  across rook placements.
- `Papers.arxiv_1701_02158.rook3DPlacements`: `Finset (Finset (ℕ × ℕ × ℕ))` of `k`-element
  non-attacking rook subsets of `triBoard3D m`.
- `Papers.arxiv_1701_02158.card_rook3DPlacements_eq_centralFactorialT`:
  `(rook3DPlacements m k).card = T(m + 1, m + 1 - k)` for `k ≤ m`.

## Source correspondence

- Remark 1 (`arXiv:1701.02158v1`, Section 1, lines 201–209):
  `triBoard3D`, `IsNonAttackingRook3D`, `rook3DPlacements`,
  `card_rook3DPlacements_eq_centralFactorialT`.
-/

public section

namespace Papers.arxiv_1701_02158

open Finset
open scoped PowerSeries

/-- The three-dimensional triangular board of size `m` (Alayont--Krzywonos), consisting of all
grid cells `(x, y, z) : ℕ × ℕ × ℕ` satisfying `x ≤ z`, `y ≤ z`, and `z < m`. -/
def triBoard3D (m : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range m ×ˢ Finset.range m ×ˢ Finset.range m).filter
    fun p ↦ p.1 ≤ p.2.2 ∧ p.2.1 ≤ p.2.2

/-- Unfolding identity for `triBoard3D`. -/
theorem triBoard3D_def (m : ℕ) :
    triBoard3D m =
      (Finset.range m ×ˢ Finset.range m ×ˢ Finset.range m).filter
        fun p ↦ p.1 ≤ p.2.2 ∧ p.2.1 ≤ p.2.2 :=
  (rfl)

@[simp, grind =]
theorem mem_triBoard3D {m : ℕ} {p : ℕ × ℕ × ℕ} :
    p ∈ triBoard3D m ↔ p.1 ≤ p.2.2 ∧ p.2.1 ≤ p.2.2 ∧ p.2.2 < m := by
  simp only [triBoard3D_def, mem_filter, mem_product, mem_range]
  constructor
  · rintro ⟨⟨_, _, hz⟩, hx, hy⟩
    exact ⟨hx, hy, hz⟩
  · rintro ⟨hx, hy, hz⟩
    exact ⟨⟨by omega, by omega, hz⟩, hx, hy⟩

/-- Non-attacking predicate for a finite set of rooks in `ℕ × ℕ × ℕ`: any two distinct rooks
have pairwise distinct `x`, `y`, and `z` coordinates. -/
def IsNonAttackingRook3D (S : Finset (ℕ × ℕ × ℕ)) : Prop :=
  (∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.1 ≠ q.1) ∧
    (∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.2.1 ≠ q.2.1) ∧
    (∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.2.2 ≠ q.2.2)

/-- Unfolding identity for `IsNonAttackingRook3D`. -/
theorem isNonAttackingRook3D_def (S : Finset (ℕ × ℕ × ℕ)) :
    IsNonAttackingRook3D S =
      ((∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.1 ≠ q.1) ∧
        (∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.2.1 ≠ q.2.1) ∧
        (∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.2.2 ≠ q.2.2)) :=
  (rfl)

@[simp, grind =]
theorem isNonAttackingRook3D_iff (S : Finset (ℕ × ℕ × ℕ)) :
    IsNonAttackingRook3D S ↔
      (∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.1 ≠ q.1) ∧
        (∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.2.1 ≠ q.2.1) ∧
        (∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.2.2 ≠ q.2.2) := by
  rw [isNonAttackingRook3D_def]

instance instDecidablePredIsNonAttackingRook3D : DecidablePred IsNonAttackingRook3D := fun S ↦
  decidable_of_iff' _ (isNonAttackingRook3D_iff S)

/-- The finite set of all non-attacking placements of `k` rooks on the size-`m` 3D triangular
board `triBoard3D m`. -/
def rook3DPlacements (m k : ℕ) : Finset (Finset (ℕ × ℕ × ℕ)) :=
  ((triBoard3D m).powersetCard k).filter IsNonAttackingRook3D

/-- Unfolding identity for `rook3DPlacements`. -/
theorem rook3DPlacements_def (m k : ℕ) :
    rook3DPlacements m k = ((triBoard3D m).powersetCard k).filter IsNonAttackingRook3D :=
  (rfl)

@[simp, grind =]
theorem mem_rook3DPlacements {m k : ℕ} {S : Finset (ℕ × ℕ × ℕ)} :
    S ∈ rook3DPlacements m k ↔
      S ⊆ triBoard3D m ∧ S.card = k ∧ IsNonAttackingRook3D S := by
  simp [rook3DPlacements_def, mem_powersetCard, and_assoc]

/-- Direct recurrence for non-attacking rook placements on `triBoard3D (m + 1)`:
placing `k` rooks on levels `< m + 1` either places all `k` rooks on levels `< m`, or places
`k - 1` rooks on levels `< m` and one rook at `(x, y, m)` avoiding the `k - 1` previously occupied
`x` and `y` coordinates (all of which automatically satisfy `< m ≤ m`). -/
theorem card_rook3DPlacements_succ (m k : ℕ) :
    (rook3DPlacements (m + 1) k).card =
      (rook3DPlacements m k).card +
        if k = 0 then 0 else (m + 1 - (k - 1)) ^ 2 * (rook3DPlacements m (k - 1)).card := by
  have hdisj :
      Disjoint
        ((rook3DPlacements (m + 1) k).filter fun S ↦ ∀ p ∈ S, p.2.2 < m)
        ((rook3DPlacements (m + 1) k).filter fun S ↦ ∃ p ∈ S, p.2.2 = m) := by
    rw [Finset.disjoint_left]
    intro S h1 h2
    rw [mem_filter] at h1 h2
    rcases h2.2 with ⟨p, hp, hpm⟩
    exact absurd (h1.2 p hp) (by omega)
  have hunion :
      rook3DPlacements (m + 1) k =
        ((rook3DPlacements (m + 1) k).filter fun S ↦ ∀ p ∈ S, p.2.2 < m) ∪
          ((rook3DPlacements (m + 1) k).filter fun S ↦ ∃ p ∈ S, p.2.2 = m) := by
    ext S
    simp only [mem_union, mem_filter]
    constructor
    · intro hS
      by_cases hlt : ∀ p ∈ S, p.2.2 < m
      · exact Or.inl ⟨hS, hlt⟩
      · push Not at hlt
        rcases hlt with ⟨p, hpS, hpm⟩
        have hmem := ((mem_rook3DPlacements.mp hS).1 hpS)
        rw [mem_triBoard3D] at hmem
        exact Or.inr ⟨hS, p, hpS, by omega⟩
    · rintro (⟨hS, _⟩ | ⟨hS, _⟩) <;> exact hS
  have hbelow :
      ((rook3DPlacements (m + 1) k).filter fun S ↦ ∀ p ∈ S, p.2.2 < m) =
        rook3DPlacements m k := by
    ext S
    simp only [mem_filter, mem_rook3DPlacements]
    constructor
    · rintro ⟨⟨hsub, hcard, hna⟩, hlt⟩
      refine ⟨fun p hp ↦ ?_, hcard, hna⟩
      have h1 := mem_triBoard3D.mp (hsub hp)
      exact mem_triBoard3D.mpr ⟨h1.1, h1.2.1, hlt p hp⟩
    · rintro ⟨hsub, hcard, hna⟩
      refine ⟨⟨fun p hp ↦ ?_, hcard, hna⟩, fun p hp ↦ (mem_triBoard3D.mp (hsub hp)).2.2⟩
      have h1 := mem_triBoard3D.mp (hsub hp)
      exact mem_triBoard3D.mpr ⟨h1.1, h1.2.1, Nat.lt_succ_of_lt h1.2.2⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj, hbelow]
  congr 1
  rcases k with _ | k
  · simp only [↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S hS
    have hcard := (mem_rook3DPlacements.mp hS).2.1
    rw [Finset.card_eq_zero.mp hcard]
    simp
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    by_cases hkm : k ≤ m
    · let topPart := (rook3DPlacements (m + 1) (k + 1)).filter fun S ↦ ∃ p ∈ S, p.2.2 = m
      change topPart.card = (m + 1 - k) ^ 2 * (rook3DPlacements m k).card
      let fiber (T : Finset (ℕ × ℕ × ℕ)) : Finset (Finset (ℕ × ℕ × ℕ)) :=
        topPart.filter fun S ↦ (S.filter fun p ↦ p.2.2 < m) = T
      have hmaps : ∀ S ∈ topPart, (S.filter fun p ↦ p.2.2 < m) ∈ rook3DPlacements m k := by
        intro S hS
        rw [mem_filter] at hS
        rcases hS with ⟨hSrook, ⟨p₀, hp₀, hp₀m⟩⟩
        rcases mem_rook3DPlacements.mp hSrook with ⟨hsub, hcard, hna⟩
        have hp₀_not : p₀ ∉ S.filter fun p ↦ p.2.2 < m := by
          simp [hp₀m]
        have heq_ins : insert p₀ (S.filter fun p ↦ p.2.2 < m) = S := by
          ext q
          simp only [mem_insert, mem_filter]
          constructor
          · rintro (rfl | ⟨hq, _⟩) <;> assumption
          · intro hq
            by_cases hqm : q.2.2 < m
            · exact Or.inr ⟨hq, hqm⟩
            · have hqmem := mem_triBoard3D.mp (hsub hq)
              have hqeq_m : q.2.2 = m := by omega
              by_cases hqp : q = p₀
              · exact Or.inl hqp
              · exact absurd (hqeq_m.trans hp₀m.symm) (hna.2.2 q hq p₀ hp₀ hqp)
        have hsubT : (S.filter fun p ↦ p.2.2 < m) ⊆ triBoard3D m := by
          intro q hq
          rw [mem_filter] at hq
          have h1 := mem_triBoard3D.mp (hsub hq.1)
          exact mem_triBoard3D.mpr ⟨h1.1, h1.2.1, hq.2⟩
        have hcardT : (S.filter fun p ↦ p.2.2 < m).card = k := by
          have h1 := congrArg Finset.card heq_ins
          rw [Finset.card_insert_of_notMem hp₀_not, hcard] at h1
          omega
        have hnaT : IsNonAttackingRook3D (S.filter fun p ↦ p.2.2 < m) :=
          ⟨fun a ha b hb hab ↦ hna.1 a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab,
            fun a ha b hb hab ↦ hna.2.1 a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab,
            fun a ha b hb hab ↦ hna.2.2 a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab⟩
        exact mem_rook3DPlacements.mpr ⟨hsubT, hcardT, hnaT⟩
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      have hfib_card : ∀ T ∈ rook3DPlacements m k,
          (topPart.filter fun S ↦ (S.filter fun p ↦ p.2.2 < m) = T).card = (m + 1 - k) ^ 2 := by
        intro T hT
        rcases mem_rook3DPlacements.mp hT with ⟨hTsub, hTcard, hTna⟩
        let availX : Finset ℕ := (Finset.range (m + 1)) \ (T.image Prod.fst)
        let availY : Finset ℕ := (Finset.range (m + 1)) \ (T.image (fun p ↦ p.2.1))
        have hx_sub : T.image Prod.fst ⊆ Finset.range (m + 1) := by
          intro x hx
          rcases mem_image.mp hx with ⟨p, hpT, rfl⟩
          have hp := mem_triBoard3D.mp (hTsub hpT)
          rw [mem_range]
          omega
        have hy_sub : T.image (fun p ↦ p.2.1) ⊆ Finset.range (m + 1) := by
          intro y hy
          rcases mem_image.mp hy with ⟨p, hpT, rfl⟩
          have hp := mem_triBoard3D.mp (hTsub hpT)
          rw [mem_range]
          omega
        have hx_inj : (T : Set (ℕ × ℕ × ℕ)).InjOn Prod.fst := fun a ha b hb hab ↦ by
          by_contra hne
          exact hTna.1 a ha b hb hne hab
        have hy_inj : (T : Set (ℕ × ℕ × ℕ)).InjOn (fun p ↦ p.2.1) := fun a ha b hb hab ↦ by
          by_contra hne
          exact hTna.2.1 a ha b hb hne hab
        have hcx : availX.card = m + 1 - k := by
          dsimp [availX]
          rw [Finset.card_sdiff_of_subset hx_sub, Finset.card_range,
            Finset.card_image_of_injOn hx_inj, hTcard]
        have hcy : availY.card = m + 1 - k := by
          dsimp [availY]
          rw [Finset.card_sdiff_of_subset hy_sub, Finset.card_range,
            Finset.card_image_of_injOn hy_inj, hTcard]
        have hprod_card : (availX ×ˢ availY).card = (m + 1 - k) ^ 2 := by
          rw [Finset.card_product, hcx, hcy, sq]
        rw [← hprod_card]
        symm
        refine Finset.card_bij (fun xy _ ↦ insert (xy.1, xy.2, m) T) ?_ ?_ ?_
        · rintro ⟨x, y⟩ hxy
          rw [Finset.mem_product] at hxy
          rcases hxy with ⟨hx, hy⟩
          dsimp [availX, availY] at hx hy
          rw [mem_sdiff, mem_range, mem_image] at hx hy
          have hxm : x ≤ m := by omega
          have hym : y ≤ m := by omega
          have hp_mem : (x, y, m) ∈ triBoard3D (m + 1) := by
            rw [mem_triBoard3D]
            exact ⟨hxm, hym, Nat.lt_succ_self m⟩
          have hp_notT : (x, y, m) ∉ T := fun hmem ↦ by
            have h1 := mem_triBoard3D.mp (hTsub hmem)
            exact absurd h1.2.2 (Nat.lt_irrefl m)
          have hsub_ins : insert (x, y, m) T ⊆ triBoard3D (m + 1) := by
            intro q hq
            rcases mem_insert.mp hq with rfl | hqT
            · exact hp_mem
            · have h1 := mem_triBoard3D.mp (hTsub hqT)
              exact mem_triBoard3D.mpr ⟨h1.1, h1.2.1, Nat.lt_succ_of_lt h1.2.2⟩
          have hcard_ins : (insert (x, y, m) T).card = k + 1 := by
            rw [Finset.card_insert_of_notMem hp_notT, hTcard]
          have hna_ins : IsNonAttackingRook3D (insert (x, y, m) T) := by
            refine ⟨?_, ?_, ?_⟩
            · intro a ha b hb hab
              rcases mem_insert.mp ha with rfl | haT <;> rcases mem_insert.mp hb with rfl | hbT
              · exact absurd rfl hab
              · intro heq; exact hx.2 ⟨b, hbT, heq.symm⟩
              · intro heq; exact hx.2 ⟨a, haT, heq⟩
              · exact hTna.1 a haT b hbT hab
            · intro a ha b hb hab
              rcases mem_insert.mp ha with rfl | haT <;> rcases mem_insert.mp hb with rfl | hbT
              · exact absurd rfl hab
              · intro heq; exact hy.2 ⟨b, hbT, heq.symm⟩
              · intro heq; exact hy.2 ⟨a, haT, heq⟩
              · exact hTna.2.1 a haT b hbT hab
            · intro a ha b hb hab
              rcases mem_insert.mp ha with rfl | haT <;> rcases mem_insert.mp hb with rfl | hbT
              · exact absurd rfl hab
              · exact Nat.ne_of_gt (mem_triBoard3D.mp (hTsub hbT)).2.2
              · exact Nat.ne_of_lt (mem_triBoard3D.mp (hTsub haT)).2.2
              · exact hTna.2.2 a haT b hbT hab
          have hfilt : (insert (x, y, m) T).filter (fun p ↦ p.2.2 < m) = T := by
            ext q
            simp only [mem_filter, mem_insert]
            constructor
            · rintro ⟨(rfl | hqT), hqm⟩
              · exact absurd hqm (Nat.lt_irrefl m)
              · exact hqT
            · intro hqT
              have h1 := mem_triBoard3D.mp (hTsub hqT)
              exact ⟨Or.inr hqT, h1.2.2⟩
          rw [mem_filter, mem_filter]
          refine ⟨⟨mem_rook3DPlacements.mpr ⟨hsub_ins, hcard_ins, hna_ins⟩,
            ⟨(x, y, m), mem_insert_self _ _, rfl⟩⟩, hfilt⟩
        · rintro ⟨x₁, y₁⟩ hxy₁ ⟨x₂, y₂⟩ hxy₂ heq
          have hnot₁ : (x₁, y₁, m) ∉ T := fun h ↦
            absurd (mem_triBoard3D.mp (hTsub h)).2.2 (Nat.lt_irrefl m)
          have hmem₁ : (x₁, y₁, m) ∈ insert (x₂, y₂, m) T := by
            rw [← heq]
            exact mem_insert_self _ _
          rcases mem_insert.mp hmem₁ with hpair | hmemT
          · cases hpair
            rfl
          · exact absurd hmemT hnot₁
        · intro S hS
          rw [mem_filter, mem_filter] at hS
          rcases hS with ⟨⟨hSrook, ⟨p₀, hp₀, hp₀m⟩⟩, hfilt⟩
          rcases mem_rook3DPlacements.mp hSrook with ⟨hsub, _, hna⟩
          have hp₀_mem := mem_triBoard3D.mp (hsub hp₀)
          have hS_eq : insert p₀ T = S := by
            ext q
            simp only [mem_insert, ← hfilt, mem_filter]
            constructor
            · rintro (rfl | ⟨hq, _⟩) <;> assumption
            · intro hq
              by_cases hqm : q.2.2 < m
              · exact Or.inr ⟨hq, hqm⟩
              · have hq_mem := mem_triBoard3D.mp (hsub hq)
                have hqm' : q.2.2 = m := by omega
                by_cases hqp : q = p₀
                · exact Or.inl hqp
                · exact absurd (hqm'.trans hp₀m.symm) (hna.2.2 q hq p₀ hp₀ hqp)
          have hx_avail : p₀.1 ∈ availX := by
            rw [mem_sdiff, mem_range, mem_image]
            refine ⟨by omega, ?_⟩
            rintro ⟨q, hqT, hqx⟩
            have hqS : q ∈ S := hS_eq ▸ mem_insert_of_mem hqT
            have hq_mem := mem_triBoard3D.mp (hTsub hqT)
            have hqp : q ≠ p₀ := fun h ↦ by subst h; omega
            exact hna.1 q hqS p₀ hp₀ hqp hqx
          have hy_avail : p₀.2.1 ∈ availY := by
            rw [mem_sdiff, mem_range, mem_image]
            refine ⟨by omega, ?_⟩
            rintro ⟨q, hqT, hqy⟩
            have hqS : q ∈ S := hS_eq ▸ mem_insert_of_mem hqT
            have hq_mem := mem_triBoard3D.mp (hTsub hqT)
            have hqp : q ≠ p₀ := fun h ↦ by subst h; omega
            exact hna.2.1 q hqS p₀ hp₀ hqp hqy
          refine ⟨(p₀.1, p₀.2.1), Finset.mem_product.mpr ⟨hx_avail, hy_avail⟩, ?_⟩
          have hp₀_eq : (p₀.1, p₀.2.1, m) = p₀ := by
            rcases p₀ with ⟨x₀, y₀, z₀⟩
            simp only at hp₀m
            subst hp₀m
            rfl
          rw [hp₀_eq, hS_eq]
      rw [Finset.sum_congr rfl hfib_card, Finset.sum_const, smul_eq_mul, mul_comm]
    · have hkm_gt : m < k := Nat.lt_of_not_ge hkm
      have hzero_top :
          ((rook3DPlacements (m + 1) (k + 1)).filter fun S ↦ ∃ p ∈ S, p.2.2 = m).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro S hS
        rcases mem_rook3DPlacements.mp hS with ⟨hsub, hcard, hna⟩
        have hinj : (S : Set (ℕ × ℕ × ℕ)).InjOn (fun p ↦ p.2.2) := fun a ha b hb hab ↦ by
          by_contra hne
          exact hna.2.2 a ha b hb hne hab
        have himg_sub : S.image (fun p ↦ p.2.2) ⊆ Finset.range (m + 1) := by
          intro z hz
          rcases mem_image.mp hz with ⟨p, hp, rfl⟩
          rw [mem_range]
          exact (mem_triBoard3D.mp (hsub hp)).2.2
        have hle := Finset.card_le_card himg_sub
        rw [Finset.card_image_of_injOn hinj, hcard, Finset.card_range] at hle
        omega
      have hzero_k : (rook3DPlacements m k).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro T hT
        rcases mem_rook3DPlacements.mp hT with ⟨hTsub, hTcard, hTna⟩
        have hinj : (T : Set (ℕ × ℕ × ℕ)).InjOn (fun p ↦ p.2.2) := fun a ha b hb hab ↦ by
          by_contra hne
          exact hTna.2.2 a ha b hb hne hab
        have himg_sub : T.image (fun p ↦ p.2.2) ⊆ Finset.range m := by
          intro z hz
          rcases mem_image.mp hz with ⟨p, hp, rfl⟩
          rw [mem_range]
          exact (mem_triBoard3D.mp (hTsub hp)).2.2
        have hle := Finset.card_le_card himg_sub
        rw [Finset.card_image_of_injOn hinj, hTcard, Finset.card_range] at hle
        omega
      rw [hzero_top, hzero_k, mul_zero]

private lemma centralFactorialT_succ_succ (n k : ℕ) :
    centralFactorialT (n + 1) (k + 1) =
      (((k + 1 : ℕ) : ℚ) ^ 2) * centralFactorialT n (k + 1) + centralFactorialT n k := by
  have hderiv_rescale : ∀ r : ℚ, d⁄dX (PowerSeries.rescale r (PowerSeries.exp ℚ)) =
      PowerSeries.C r * PowerSeries.rescale r (PowerSeries.exp ℚ) := fun r ↦ by
    ext m
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
      PowerSeries.coeff_rescale, PowerSeries.coeff_exp, PowerSeries.coeff_exp, Nat.factorial_succ]
    simp only [Algebra.algebraMap_self, RingHom.id_apply, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hm : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
    field_simp [hm, hm1]
    ring
  have hderiv_sub : ∀ f g : ℚ⟦X⟧, d⁄dX (f - g) = d⁄dX f - d⁄dX g := fun f g ↦ map_sub _ f g
  have hderiv_add : ∀ f g : ℚ⟦X⟧, d⁄dX (f + g) = d⁄dX f + d⁄dX g := fun f g ↦ map_add _ f g
  have hderiv_mul : ∀ f g : ℚ⟦X⟧, d⁄dX (f * g) = f * d⁄dX g + g * d⁄dX f := fun f g ↦ by
    simp [smul_eq_mul]
  have hderiv_C_mul : ∀ (c : ℚ) (f : ℚ⟦X⟧),
      d⁄dX (PowerSeries.C c * f) = PowerSeries.C c * d⁄dX f := fun c f ↦ by
    rw [hderiv_mul, PowerSeries.derivative_C, mul_zero, add_zero]
  let u : ℚ⟦X⟧ := PowerSeries.rescale (1 / 2 : ℚ) (PowerSeries.exp ℚ) -
      PowerSeries.rescale (-1 / 2 : ℚ) (PowerSeries.exp ℚ)
  let v : ℚ⟦X⟧ := PowerSeries.rescale (1 / 2 : ℚ) (PowerSeries.exp ℚ) +
      PowerSeries.rescale (-1 / 2 : ℚ) (PowerSeries.exp ℚ)
  have hcmhalf : PowerSeries.C (-1 / 2 : ℚ) = -PowerSeries.C (1 / 2 : ℚ) := by
    rw [show (-1 / 2 : ℚ) = -(1 / 2 : ℚ) by ring, map_neg]
  have hu : d⁄dX u = PowerSeries.C (1 / 2 : ℚ) * v := by
    dsimp [u, v]
    rw [hderiv_sub, hderiv_rescale, hderiv_rescale, hcmhalf]
    ring
  have hv : d⁄dX v = PowerSeries.C (1 / 2 : ℚ) * u := by
    dsimp [u, v]
    rw [hderiv_add, hderiv_rescale, hderiv_rescale, hcmhalf]
    ring
  have hv2 : v ^ 2 = u ^ 2 + 4 := by
    have hprod : PowerSeries.rescale (1 / 2 : ℚ) (PowerSeries.exp ℚ) *
        PowerSeries.rescale (-1 / 2 : ℚ) (PowerSeries.exp ℚ) = 1 := by
      rw [PowerSeries.exp_mul_exp_eq_exp_add]
      norm_num
    dsimp [u, v]
    linear_combination 4 * hprod
  have hd2 : ∀ r : ℕ, d⁄dX (d⁄dX (u ^ (2 * (r + 1)))) =
      PowerSeries.C (((r + 1 : ℕ) : ℚ) ^ 2) * u ^ (2 * (r + 1)) +
        PowerSeries.C ((2 * (r + 1) * (2 * (r + 1) - 1) : ℕ) : ℚ) * u ^ (2 * r) := by
    intro r
    have h1 : d⁄dX (u ^ (2 * (r + 1))) =
        PowerSeries.C ((r : ℚ) + 1) * (u ^ (2 * r + 1) * v) := by
      rw [PowerSeries.derivative_pow, show 2 * (r + 1) - 1 = 2 * r + 1 by omega, hu,
        ← map_natCast PowerSeries.C]
      calc
        PowerSeries.C ((2 * (r + 1) : ℕ) : ℚ) * u ^ (2 * r + 1) *
            (PowerSeries.C (1 / 2 : ℚ) * v)
            = (PowerSeries.C ((2 * (r + 1) : ℕ) : ℚ) * PowerSeries.C (1 / 2 : ℚ)) *
                (u ^ (2 * r + 1) * v) := by ring
        _ = PowerSeries.C (((2 * (r + 1) : ℕ) : ℚ) * (1 / 2 : ℚ)) *
              (u ^ (2 * r + 1) * v) := by rw [← map_mul]
        _ = PowerSeries.C ((r : ℚ) + 1) * (u ^ (2 * r + 1) * v) := by
              congr 2; push_cast; ring
    rw [h1, hderiv_C_mul, hderiv_mul, hv, PowerSeries.derivative_pow,
      show 2 * r + 1 - 1 = 2 * r by omega, hu]
    have hl : (u ^ (2 * r + 1)) * (PowerSeries.C (1 / 2 : ℚ) * u) =
        PowerSeries.C (1 / 2 : ℚ) * u ^ (2 * (r + 1)) := by
      rw [show 2 * (r + 1) = 2 * r + 1 + 1 by omega, pow_succ]
      ring
    have hr :
        v * (((2 * r + 1 : ℕ) : ℚ⟦X⟧) * u ^ (2 * r) * (PowerSeries.C (1 / 2 : ℚ) * v)) =
          PowerSeries.C (((2 * r + 1 : ℕ) : ℚ) * (1 / 2 : ℚ)) * (u ^ (2 * r) * v ^ 2) := by
      rw [← map_natCast PowerSeries.C]
      calc
        v * (PowerSeries.C ((2 * r + 1 : ℕ) : ℚ) * u ^ (2 * r) *
            (PowerSeries.C (1 / 2 : ℚ) * v))
            = (PowerSeries.C ((2 * r + 1 : ℕ) : ℚ) * PowerSeries.C (1 / 2 : ℚ)) *
                (u ^ (2 * r) * v ^ 2) := by ring
        _ = PowerSeries.C (((2 * r + 1 : ℕ) : ℚ) * (1 / 2 : ℚ)) * (u ^ (2 * r) * v ^ 2) := by
              rw [← map_mul]
    rw [hl, hr, hv2]
    rw [show 2 * (r + 1) = 2 * r + 2 by omega,
      show u ^ (2 * r + 2) = u ^ (2 * r) * u ^ 2 by rw [pow_add]]
    calc
      PowerSeries.C ((r : ℚ) + 1) *
          (PowerSeries.C (1 / 2 : ℚ) * (u ^ (2 * r) * u ^ 2) +
            PowerSeries.C (((2 * r + 1 : ℕ) : ℚ) * (1 / 2 : ℚ)) *
              (u ^ (2 * r) * (u ^ 2 + 4)))
          = (PowerSeries.C ((r : ℚ) + 1) * PowerSeries.C (1 / 2 : ℚ) +
              PowerSeries.C ((r : ℚ) + 1) *
                PowerSeries.C (((2 * r + 1 : ℕ) : ℚ) * (1 / 2 : ℚ))) *
              (u ^ (2 * r) * u ^ 2) +
            (PowerSeries.C ((r : ℚ) + 1) *
              PowerSeries.C (((2 * r + 1 : ℕ) : ℚ) * (1 / 2 : ℚ)) *
              PowerSeries.C (4 : ℚ)) * u ^ (2 * r) := by
            rw [map_ofNat]; ring
      _ = PowerSeries.C (((r + 1 : ℕ) : ℚ) ^ 2) * (u ^ (2 * r) * u ^ 2) +
            PowerSeries.C ((2 * (r + 1) * (2 * (r + 1) - 1) : ℕ) : ℚ) * u ^ (2 * r) := by
            congr 2
            · simp only [← map_mul, ← map_add]
              congr 1
              push_cast
              ring
            · simp only [← map_mul]
              congr 1
              rw [show 2 * (r + 1) - 1 = 2 * r + 1 by omega]
              push_cast
              ring
  have hu_eq : ∀ r : ℕ, u ^ (2 * r) =
      ((2 * r).factorial : ℚ) • centralFactorialTSeries ℚ r := fun r ↦ by
    rw [centralFactorialTSeries_def]
    simpa [u] using PowerSeries.exp_half_sub_exp_neg_half_pow ℚ (2 * r)
  have hdk := congrArg (fun S : ℚ⟦X⟧ ↦ PowerSeries.coeff (2 * n) S) (hd2 k)
  have hL : PowerSeries.coeff (2 * n) (d⁄dX (d⁄dX (u ^ (2 * (k + 1))))) =
      ((2 * (k + 1)).factorial : ℚ) *
        (centralFactorialT (n + 1) (k + 1) / ((2 * n).factorial : ℚ)) := by
    rw [hu_eq (k + 1)]
    have hd_smul : ∀ (c : ℚ) (S : ℚ⟦X⟧),
        d⁄dX (c • S) = PowerSeries.C c * d⁄dX S := fun c S ↦ by
      rw [PowerSeries.smul_eq_C_mul, hderiv_C_mul]
    rw [hd_smul, hderiv_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_derivative,
      PowerSeries.coeff_derivative]
    have hcoeff := coeff_centralFactorialTSeries_two_mul (R := ℚ) (k + 1) (n + 1)
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega] at hcoeff
    rw [hcoeff, Algebra.algebraMap_self, RingHom.id_apply, Nat.factorial_succ (2 * n + 1),
      Nat.factorial_succ (2 * n)]
    have hn0 : ((2 * n).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * n))
    push_cast
    field_simp [hn0]
  rw [hL, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    hu_eq (k + 1), hu_eq k, PowerSeries.coeff_smul, PowerSeries.coeff_smul, smul_eq_mul,
    smul_eq_mul, coeff_centralFactorialTSeries_two_mul,
    coeff_centralFactorialTSeries_two_mul] at hdk
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hdk
  have hfac2k : ((2 * k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac2n : ((2 * n).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac_rel : ((2 * (k + 1)).factorial : ℚ) =
      ((2 * (k + 1) * (2 * (k + 1) - 1) : ℕ) : ℚ) * ((2 * k).factorial : ℚ) := by
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, Nat.factorial_succ, Nat.factorial_succ,
      show 2 * k + 2 - 1 = 2 * k + 1 by omega]
    push_cast
    ring
  rw [hfac_rel] at hdk
  have hmul_ne : ((2 * (k + 1) * (2 * (k + 1) - 1) : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  field_simp [hfac2k, hfac2n, hmul_ne] at hdk ⊢
  linarith

/-- Exact enumeration of 3D triangular non-attacking rook placements: the number of ways to
place `k` non-attacking rooks on the 3D triangular board of size `m` equals
`T(m + 1, m + 1 - k)` for all `0 ≤ k ≤ m`. -/
theorem card_rook3DPlacements_eq_centralFactorialT (m k : ℕ) (hkm : k ≤ m) :
    ((rook3DPlacements m k).card : ℚ) = centralFactorialT (m + 1) (m + 1 - k) := by
  induction m generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    have hcard : (rook3DPlacements 0 0).card = 1 := by
      have huniq : rook3DPlacements 0 0 = {∅} := by
        ext S
        simp only [mem_rook3DPlacements, Finset.mem_singleton]
        constructor
        · rintro ⟨hsub, _⟩
          rw [triBoard3D_def, Finset.range_zero, Finset.empty_product, Finset.filter_empty] at hsub
          exact Finset.subset_empty.mp hsub
        · rintro rfl
          refine ⟨Finset.empty_subset _, rfl, ?_⟩
          refine ⟨?_, ?_, ?_⟩ <;> intro p hp <;> exact absurd hp (Finset.notMem_empty p)
      rw [huniq, Finset.card_singleton]
    rw [hcard]
    simp
  | succ m ih =>
    rw [card_rook3DPlacements_succ]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [↓reduceIte, add_zero, Nat.sub_zero]
      rw [ih 0 (Nat.zero_le m), Nat.sub_zero, centralFactorialT_self, centralFactorialT_self]
    · simp only [hk0, ↓reduceIte]
      have hsub1 : k - 1 ≤ m := by omega
      rcases eq_or_ne k (m + 1) with rfl | hklt
      · have hzero : (rook3DPlacements m (m + 1)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro S hS
          rcases mem_rook3DPlacements.mp hS with ⟨hsub, hcard, hna⟩
          have hinj : (S : Set (ℕ × ℕ × ℕ)).InjOn (fun p ↦ p.2.2) := fun a ha b hb hab ↦ by
            by_contra hne
            exact hna.2.2 a ha b hb hne hab
          have himg_sub : S.image (fun p ↦ p.2.2) ⊆ Finset.range m := by
            intro z hz
            rcases mem_image.mp hz with ⟨p, hp, rfl⟩
            rw [mem_range]
            exact (mem_triBoard3D.mp (hsub hp)).2.2
          have hle := Finset.card_le_card himg_sub
          rw [Finset.card_image_of_injOn hinj, hcard, Finset.card_range] at hle
          omega
        rw [hzero, zero_add, Nat.add_sub_cancel, show m + 1 - m = 1 by omega,
          show m + 1 + 1 - (m + 1) = 1 by omega]
        push_cast
        rw [ih m (le_refl m), show m + 1 - m = 1 by omega,
          show (1 : ℕ) = 0 + 1 from rfl, centralFactorialT_succ_succ (m + 1) 0,
          centralFactorialT_zero_right]
        simp
      · have hk_le_m : k ≤ m := by omega
        push_cast
        rw [ih k hk_le_m, ih (k - 1) hsub1]
        have heq1 : m + 1 + 1 - k = (m + 1 - k) + 1 := by omega
        have heq2 : m + 1 - (k - 1) = (m + 1 - k) + 1 := by omega
        rw [heq1, heq2, centralFactorialT_succ_succ (m + 1) (m + 1 - k)]
        ring

/-- Non-vacuity witness for `card_rook3DPlacements_eq_centralFactorialT`: on the size-`2`
3D triangular board, there are `5 = T(3, 2)` single-rook placements and `1 = T(3, 1)`
two-rook non-attacking placements. -/
theorem card_rook3DPlacements_two_witness :
    (rook3DPlacements 2 1).card = 5 ∧ (rook3DPlacements 2 2).card = 1 := by
  have h1 := card_rook3DPlacements_eq_centralFactorialT 2 1 (by norm_num)
  have h2 := card_rook3DPlacements_eq_centralFactorialT 2 2 (by norm_num)
  have ht21 : centralFactorialT 2 1 = 1 := by
    have h := centralFactorialT_succ_succ 1 0
    rw [centralFactorialT_self, centralFactorialT_zero_right] at h
    norm_num at h
    exact h
  have ht32 : centralFactorialT 3 2 = 5 := by
    have h := centralFactorialT_succ_succ 2 1
    rw [centralFactorialT_self, ht21] at h
    norm_num at h
    exact h
  have ht31 : centralFactorialT 3 1 = 1 := by
    have h := centralFactorialT_succ_succ 2 0
    rw [ht21, centralFactorialT_zero_right] at h
    norm_num at h
    exact h
  rw [show 2 + 1 = 3 by rfl, show 3 - 1 = 2 by rfl, ht32] at h1
  rw [show 2 + 1 = 3 by rfl, show 3 - 2 = 1 by rfl, ht31] at h2
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

end Papers.arxiv_1701_02158
