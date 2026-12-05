module

public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Ideal.Prod
public import Mathlib.RingTheory.Localization.Ideal
public import Papers.arxiv_1701_06194.Basic

import Mathlib.Tactic.Ring

/-!
# Characterizations, Quotients, Localizations, and Direct Products of `I`-Prime Ideals

This module establishes the colon-ideal and ideal-product characterizations of `I`-prime ideals,
the radical-product containment `P * radical (I * P) ≤ I * P` for non-prime `I`-prime ideals,
permanence under quotients and localizations, and the sharp three-type classification of
`(I₁ × I₂)`-prime ideals in a direct product of commutative rings `R₁ × R₂`.

## Main declarations

* `isIPrime_tfae`: four-way `List.TFAE` characterization of `I`-prime ideals via colon ideals
  `(P : x)` and ideal products `J * K`.
* `IsIPrime.mul_radical_mul_le_of_not_isPrime`: for a non-prime `I`-prime ideal `P`,
  `P * (I * P).radical ≤ I * P`.
* `map_quotientMk_mul_map_quotientMk`, `IsIPrime.map_quotientMk`: quotient permanence
  of `I`-prime ideals in `R ⧸ J` for `J ≤ P`.
* `IsIPrime.map_isLocalization`, `IsIPrime.comap_map_isLocalization_eq_of_ne`,
  `IsIPrime.map_localization`, `IsIPrime.comap_map_localization_eq_of_ne`:
  localization permanence of `I`-prime ideals for a submonoid `S` disjoint from `P`, and
  contraction recovery `(S⁻¹ P) ∩ R = P` when `S⁻¹ P ≠ S⁻¹ (I * P)`.
* `isIPrime_prod_of_mul_eq`, `isIPrime_prod_top_of_isIPrime_of_top`,
  `isIPrime_top_prod_of_isIPrime_of_top`, `isIPrime_prod_iff`,
  `isIPrime_prod_exclusivity`, `isIPrime_prod_top_not_top_counterexample`:
  sharp mutually exclusive classification of `(I₁ × I₂)`-prime ideals in `R₁ × R₂` together with
  a concrete counterexample in `ℤ × ℤ` showing that prime factor ideals need not satisfy
  `I₂ * R₂ = R₂` or `I₁ * R₁ = R₁`.

## Source correspondence

* `I-prime_ideal.tex` (`arXiv:1701.06194v1`):
  * Section 2, Theorem 2.12 (lines 187–199): `isIPrime_tfae`.
  * Section 2, Corollary 2.13 (lines 201–206):
    `IsIPrime.mul_radical_mul_le_of_not_isPrime`.
  * Section 2, Proposition 2.14 (lines 209–219):
    `map_quotientMk_mul_map_quotientMk`, `IsIPrime.map_quotientMk`,
    `IsIPrime.map_isLocalization`, `IsIPrime.comap_map_isLocalization_eq_of_ne`,
    `IsIPrime.map_localization`, `IsIPrime.comap_map_localization_eq_of_ne`.
  * Section 2, Theorem 2.15 (lines 226–238):
    `isIPrime_prod_of_mul_eq`, `isIPrime_prod_top_of_isIPrime_of_top`,
    `isIPrime_top_prod_of_isIPrime_of_top`, `isIPrime_prod_iff`,
    `isIPrime_prod_exclusivity`, `isIPrime_prod_top_not_top_counterexample`.

## Formalization notes

In `I-prime_ideal.tex` (`arXiv:1701.06194v1`), Types (2) and (3) of Theorem 2.15 require
`I₂ * R₂ = R₂` (respectively `I₁ * R₁ = R₁`), omitting the case where `P₁` (respectively `P₂`)
is prime with proper `I₂` (respectively `I₁`). See `isIPrime_prod_top_not_top_counterexample` for
a formal counterexample on `ℤ × ℤ`, `isIPrime_prod_iff` and `isIPrime_prod_exclusivity` for the
sharp amended classification, and `README.md` (`## Formalization Notes`) for details.
-/

namespace Papers.arxiv_1701_06194

open Ideal

public section

section Characterizations

variable {R : Type*} [CommRing R]

/-- If an ideal `A` is contained in the set-theoretic union of two ideals `B` and `C`, then
`A ≤ B` or `A ≤ C`. -/
private theorem ideal_le_or_le_of_subset_union {A B C : Ideal R}
    (h : (A : Set R) ⊆ (B : Set R) ∪ (C : Set R)) : A ≤ B ∨ A ≤ C := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hAB, hAC⟩
  rw [IsConcreteLE.not_le_iff_exists] at hAB hAC
  rcases hAB with ⟨x, hxA, hxB⟩
  rcases hAC with ⟨y, hyA, hyC⟩
  have hxC : x ∈ C := (h hxA).resolve_left hxB
  have hyB : y ∈ B := (h hyA).resolve_right hyC
  rcases h (A.add_mem hxA hyA) with hxyB | hxyC
  · exact hxB (by simpa using B.sub_mem hxyB hyB)
  · exact hyC (by simpa using C.sub_mem hxyC hxC)

/-- Four-way characterization of `I`-prime ideals: for a proper ideal `P` of `R`, the following are
equivalent:
1. `P` is `I`-prime.
2. For all `x ∈ R`, `x ∉ P` implies `(P : x) = P ∪ (I * P : x)` as sets.
3. For all `x ∈ R`, `x ∉ P` implies `(P : x) = P` or `(P : x) = (I * P : x)`.
4. For all ideals `J, K` of `R`, `J * K ≤ P` and `¬ J * K ≤ I * P` imply `J ≤ P` or `K ≤ P`. -/
theorem isIPrime_tfae {I P : Ideal R} (hPne : P ≠ ⊤) :
    List.TFAE
      [ IsIPrime P I,
        ∀ x : R, x ∉ P →
          ((P.colon (span {x}) : Ideal R) : Set R) =
            (P : Set R) ∪ (((I * P).colon (span {x}) : Ideal R) : Set R),
        ∀ x : R, x ∉ P →
          P.colon (span {x}) = P ∨ P.colon (span {x}) = (I * P).colon (span {x}),
        ∀ J K : Ideal R, J * K ≤ P → ¬ J * K ≤ I * P → J ≤ P ∨ K ≤ P ] := by
  tfae_have 1 → 2 := by
    intro hP x hx
    ext s
    simp only [SetLike.mem_coe, Submodule.mem_colon_span_singleton, smul_eq_mul, Set.mem_union]
    constructor
    · intro hsx
      rw [mul_comm s x] at hsx
      by_cases hxsIP : x * s ∈ I * P
      · exact Or.inr (by rwa [mul_comm s x])
      · exact Or.inl ((hP.mem_or_mem hsx hxsIP).resolve_left hx)
    · rintro (hsP | hsxIP)
      · exact P.mul_mem_right x hsP
      · exact mul_le_right hsxIP
  tfae_have 2 → 3 := by
    intro h2 x hx
    have hsub := (h2 x hx).subset
    rcases ideal_le_or_le_of_subset_union hsub with hleP | hleIP
    · left
      refine le_antisymm hleP fun s hs ↦ ?_
      rw [Submodule.mem_colon_span_singleton, smul_eq_mul]
      exact P.mul_mem_right x hs
    · right
      refine le_antisymm hleIP fun s hs ↦ ?_
      rw [Submodule.mem_colon_span_singleton, smul_eq_mul] at hs ⊢
      exact mul_le_right hs
  tfae_have 3 → 4 := by
    intro h3 J K hJK hnotIP
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hJP, hKP⟩
    apply hnotIP
    rw [Ideal.mul_le]
    intro r hrJ t htK
    have hrK_of_not_mem : ∀ u ∈ J, u ∉ P → u * t ∈ I * P := by
      intro u huJ huP
      have hKle : K ≤ P.colon (span {u}) := by
        intro k hk
        rw [Submodule.mem_colon_span_singleton, smul_eq_mul, mul_comm k u]
        exact hJK (mul_mem_mul huJ hk)
      rcases h3 u huP with hEqP | hEqIP
      · exact absurd (hEqP ▸ hKle) hKP
      · have htcol : t ∈ (I * P).colon (span {u}) := hEqIP ▸ hKle htK
        rw [Submodule.mem_colon_span_singleton, smul_eq_mul, mul_comm t u] at htcol
        exact htcol
    by_cases hrP : r ∈ P
    · rw [IsConcreteLE.not_le_iff_exists] at hJP
      rcases hJP with ⟨s, hsJ, hsP⟩
      have hrsJ : r + s ∈ J := J.add_mem hrJ hsJ
      have hrsP : r + s ∉ P := fun hmem ↦ hsP (by simpa using P.sub_mem hmem hrP)
      have hst : s * t ∈ I * P := hrK_of_not_mem s hsJ hsP
      have hrst : (r + s) * t ∈ I * P := hrK_of_not_mem (r + s) hrsJ hrsP
      have heq : r * t = (r + s) * t - s * t := by ring
      rw [heq]
      exact (I * P).sub_mem hrst hst
    · exact hrK_of_not_mem r hrJ hrP
  tfae_have 4 → 1 := by
    intro h4
    refine ⟨hPne, fun {a b} hab hnot ↦ ?_⟩
    have hleP : span {a} * span {b} ≤ P := by
      rw [span_singleton_mul_span_singleton, span_singleton_le_iff_mem]
      exact hab
    have hnotIP : ¬ span {a} * span {b} ≤ I * P := by
      rw [span_singleton_mul_span_singleton, span_singleton_le_iff_mem]
      exact hnot
    rcases h4 (span {a}) (span {b}) hleP hnotIP with ha | hb
    · exact Or.inl (ha (subset_span rfl))
    · exact Or.inr (hb (subset_span rfl))
  tfae_finish

/-- If `P` is an `I`-prime ideal that is not prime, then `P * radical (I * P) ≤ I * P`. -/
theorem IsIPrime.mul_radical_mul_le_of_not_isPrime {I P : Ideal R} (hP : IsIPrime P I)
    (hnot : ¬ P.IsPrime) : P * (I * P).radical ≤ I * P := by
  classical
  rw [Ideal.mul_le]
  intro p hp r hr
  by_cases hrP : r ∈ P
  · have hpr : p * r ∈ P ^ 2 := by
      rw [pow_two]
      exact mul_mem_mul hp hrP
    exact hP.sq_le_mul_of_not_isPrime hnot hpr
  · have h3 := (isIPrime_tfae (I := I) hP.ne_top).out 1 3
    rcases h3.mp hP r hrP with hcolP | hcolIP
    · exfalso
      rcases hr with ⟨n, hn⟩
      let m := Nat.find (⟨n, hn⟩ : ∃ k : ℕ, r ^ k ∈ I * P)
      have hm : r ^ m ∈ I * P := Nat.find_spec (⟨n, hn⟩ : ∃ k : ℕ, r ^ k ∈ I * P)
      rcases m with _ | k
      · have h1 : (1 : R) ∈ P := mul_le_right (by simpa using hm)
        exact hP.ne_top ((eq_top_iff_one P).mpr h1)
      · have hmemP : r ^ (k + 1) ∈ P := mul_le_right hm
        have hpow_le : ∀ t : ℕ, r ^ (t + 1) ∈ P → r ∈ P := by
          intro t
          induction t with
          | zero => simp
          | succ s ih =>
            intro hs
            have hscol : r ^ (s + 1) ∈ P.colon (span {r}) := by
              rw [Submodule.mem_colon_span_singleton, smul_eq_mul, ← pow_succ]
              exact hs
            rw [hcolP] at hscol
            exact ih hscol
        exact hrP (hpow_le k hmemP)
    · have hpcol : p ∈ (I * P).colon (span {r}) := by
        rw [← hcolIP, Submodule.mem_colon_span_singleton, smul_eq_mul]
        exact P.mul_mem_right r hp
      rw [Submodule.mem_colon_span_singleton, smul_eq_mul] at hpcol
      exact hpcol

end Characterizations

section QuotientLocalization

variable {R : Type*} [CommRing R]

/-- In a quotient ring `R ⧸ J`, the product of the image ideals `I / J` and `P / J` equals the
image of `I * P ⊔ J` (`(I * P + J) / J`). -/
theorem map_quotientMk_mul_map_quotientMk (I J P : Ideal R) :
    I.map (Ideal.Quotient.mk J) * P.map (Ideal.Quotient.mk J) =
      (I * P ⊔ J).map (Ideal.Quotient.mk J) := by
  rw [← Ideal.map_mul, Ideal.map_sup, Ideal.map_quotient_self, sup_bot_eq]

/-- If `P` is an `I`-prime ideal of `R` and `J ≤ P`, then `P / J` is an `(I / J)`-prime ideal of
`R ⧸ J`. -/
theorem IsIPrime.map_quotientMk {I J P : Ideal R} (hP : IsIPrime P I) (hJP : J ≤ P) :
    IsIPrime (P.map (Ideal.Quotient.mk J)) (I.map (Ideal.Quotient.mk J)) := by
  have hmem_iff : ∀ r : R, Ideal.Quotient.mk J r ∈ P.map (Ideal.Quotient.mk J) ↔ r ∈ P := by
    intro r
    rw [mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
    constructor
    · rintro ⟨x, hxP, hxr⟩
      have hsub : x - r ∈ J := Ideal.Quotient.eq.mp hxr
      have hr : r = x - (x - r) := by ring
      rw [hr]
      exact P.sub_mem hxP (hJP hsub)
    · intro hr
      exact ⟨r, hr, rfl⟩
  refine ⟨?_, fun {a b} hab hnot ↦ ?_⟩
  · intro htop
    apply hP.ne_top
    rw [eq_top_iff_one, ← hmem_iff, map_one, htop]
    exact Submodule.mem_top
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_mul, hmem_iff] at hab
    have hxyIP : x * y ∉ I * P := by
      intro hmem
      apply hnot
      rw [← Ideal.map_mul, ← map_mul]
      exact mem_map_of_mem _ hmem
    rcases hP.mem_or_mem hab hxyIP with hx | hy
    · exact Or.inl ((hmem_iff x).mpr hx)
    · exact Or.inr ((hmem_iff y).mpr hy)

/-- For any localization `Rₛ` of `R` at a submonoid `S` disjoint from an `I`-prime ideal `P`, the
extended ideal `S⁻¹ P` is `(S⁻¹ I)`-prime in `Rₛ`. -/
theorem IsIPrime.map_isLocalization {I P : Ideal R} (hP : IsIPrime P I) (S : Submonoid R)
    (Rₛ : Type*) [CommRing Rₛ] [Algebra R Rₛ] [IsLocalization S Rₛ]
    (hdisj : Disjoint (S : Set R) (P : Set R)) :
    IsIPrime (P.map (algebraMap R Rₛ)) (I.map (algebraMap R Rₛ)) := by
  refine ⟨(IsLocalization.map_algebraMap_ne_top_iff_disjoint S Rₛ P).mpr hdisj,
    fun {x y} hxy hnot ↦ ?_⟩
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective S x
  obtain ⟨⟨b, t⟩, rfl⟩ := IsLocalization.mk'_surjective S y
  have hmul_eq : IsLocalization.mk' Rₛ a s * IsLocalization.mk' Rₛ b t =
      IsLocalization.mk' Rₛ (a * b) (s * t) :=
    (IsLocalization.mk'_mul Rₛ a b s t).symm
  rw [hmul_eq] at hxy hnot
  rw [IsLocalization.mk'_mem_map_algebraMap_iff S] at hxy
  rcases hxy with ⟨k, hkS, hkab⟩
  have hkab_not : k * (a * b) ∉ I * P := by
    intro hmem
    apply hnot
    rw [← Ideal.map_mul, IsLocalization.mk'_mem_map_algebraMap_iff S]
    exact ⟨k, hkS, hmem⟩
  have hassoc : a * (b * k) = k * (a * b) := by ring
  rcases hP.mem_or_mem (hassoc.symm ▸ hkab) (hassoc.symm ▸ hkab_not) with haP | hbkP
  · left
    rw [IsLocalization.mk'_mem_map_algebraMap_iff S]
    exact ⟨1, S.one_mem, by simpa using haP⟩
  · right
    rw [IsLocalization.mk'_mem_map_algebraMap_iff S]
    exact ⟨k, hkS, by simpa [mul_comm] using hbkP⟩

/-- For any localization `Rₛ` of `R` at a submonoid `S` disjoint from an `I`-prime ideal `P`, if
`S⁻¹ P ≠ S⁻¹ (I * P)`, then the contraction `(S⁻¹ P) ∩ R` equals `P`. -/
theorem IsIPrime.comap_map_isLocalization_eq_of_ne {I P : Ideal R} (hP : IsIPrime P I)
    (S : Submonoid R) (Rₛ : Type*) [CommRing Rₛ] [Algebra R Rₛ] [IsLocalization S Rₛ]
    (hdisj : Disjoint (S : Set R) (P : Set R))
    (hne : P.map (algebraMap R Rₛ) ≠ (I * P).map (algebraMap R Rₛ)) :
    (P.map (algebraMap R Rₛ)).comap (algebraMap R Rₛ) = P := by
  have hsub :
      (((P.map (algebraMap R Rₛ)).comap (algebraMap R Rₛ) : Ideal R) : Set R) ⊆
        (P : Set R) ∪
          ((((I * P).map (algebraMap R Rₛ)).comap (algebraMap R Rₛ) : Ideal R) : Set R) := by
    intro a ha
    rw [SetLike.mem_coe, mem_comap, IsLocalization.algebraMap_mem_map_algebraMap_iff S] at ha
    rcases ha with ⟨u, huS, huaP⟩
    by_cases huaIP : u * a ∈ I * P
    · right
      rw [SetLike.mem_coe, mem_comap, IsLocalization.algebraMap_mem_map_algebraMap_iff S]
      exact ⟨u, huS, huaIP⟩
    · left
      rcases hP.mem_or_mem huaP huaIP with huP | haP
      · exact absurd huP (Set.disjoint_left.mp hdisj huS)
      · exact haP
  rcases ideal_le_or_le_of_subset_union hsub with hleP | hleIP
  · exact le_antisymm hleP le_comap_map
  · exfalso
    apply hne
    refine le_antisymm ?_ (Ideal.map_mono mul_le_right)
    calc
      P.map (algebraMap R Rₛ) = ((P.map (algebraMap R Rₛ)).under R).map (algebraMap R Rₛ) :=
        (IsLocalization.map_under (M := S) (S := Rₛ) (P.map (algebraMap R Rₛ))).symm
      _ ≤ (((I * P).map (algebraMap R Rₛ)).under R).map (algebraMap R Rₛ) := Ideal.map_mono hleIP
      _ = (I * P).map (algebraMap R Rₛ) :=
        IsLocalization.map_under (M := S) (S := Rₛ) ((I * P).map (algebraMap R Rₛ))

/-- Specialization to `Localization S`: if `S` is a submonoid of `R` disjoint from an `I`-prime
ideal `P`, then `S⁻¹ P` is `(S⁻¹ I)`-prime in `Localization S`. -/
theorem IsIPrime.map_localization {I P : Ideal R} (hP : IsIPrime P I) (S : Submonoid R)
    (hdisj : Disjoint (S : Set R) (P : Set R)) :
    IsIPrime (P.map (algebraMap R (Localization S)))
      (I.map (algebraMap R (Localization S))) :=
  hP.map_isLocalization S (Localization S) hdisj

/-- Specialization to `Localization S`: if `S` is disjoint from an `I`-prime ideal `P` and
`S⁻¹ P ≠ S⁻¹ (I * P)`, then `(S⁻¹ P) ∩ R = P`. -/
theorem IsIPrime.comap_map_localization_eq_of_ne {I P : Ideal R} (hP : IsIPrime P I)
    (S : Submonoid R) (hdisj : Disjoint (S : Set R) (P : Set R))
    (hne : P.map (algebraMap R (Localization S)) ≠
      (I * P).map (algebraMap R (Localization S))) :
    (P.map (algebraMap R (Localization S))).comap (algebraMap R (Localization S)) = P :=
  hP.comap_map_isLocalization_eq_of_ne S (Localization S) hdisj hne

end QuotientLocalization

section ProductClassification

variable {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]

private theorem prod_mul_prod' (I₁ I₂ : Ideal R₁) (J₁ J₂ : Ideal R₂) :
    Ideal.prod I₁ J₁ * Ideal.prod I₂ J₂ = Ideal.prod (I₁ * I₂) (J₁ * J₂) := by
  rw [Ideal.ideal_prod_eq (Ideal.prod I₁ J₁ * Ideal.prod I₂ J₂), Ideal.map_mul, Ideal.map_mul,
    Ideal.map_fst_prod, Ideal.map_fst_prod, Ideal.map_snd_prod, Ideal.map_snd_prod]

/-- If `P₁ × P₂` is proper (`P₁ ≠ ⊤ ∨ P₂ ≠ ⊤`) with `I₁ * P₁ = P₁` and `I₂ * P₂ = P₂`,
then `P₁ × P₂` is `(I₁ × I₂)`-prime in `R₁ × R₂`. -/
theorem isIPrime_prod_of_mul_eq {I₁ P₁ : Ideal R₁} {I₂ P₂ : Ideal R₂}
    (hP : P₁ ≠ ⊤ ∨ P₂ ≠ ⊤) (h1 : I₁ * P₁ = P₁) (h2 : I₂ * P₂ = P₂) :
    IsIPrime (Ideal.prod P₁ P₂) (Ideal.prod I₁ I₂) := by
  refine isIPrime_of_mul_eq ?_ ?_
  · intro htop
    rcases prod_eq_top_iff.mp htop with ⟨ht1, ht2⟩
    exact hP.elim (fun h ↦ h ht1) (fun h ↦ h ht2)
  · rw [prod_mul_prod', h1, h2]

/-- If `P₁` is `I₁`-prime in `R₁` and `I₂ = ⊤`, then `P₁ × ⊤` is `(I₁ × I₂)`-prime in `R₁ × R₂`. -/
theorem isIPrime_prod_top_of_isIPrime_of_top {I₁ P₁ : Ideal R₁} {I₂ : Ideal R₂}
    (hP₁ : IsIPrime P₁ I₁) (hI₂ : I₂ = ⊤) :
    IsIPrime (Ideal.prod P₁ (⊤ : Ideal R₂)) (Ideal.prod I₁ I₂) := by
  refine ⟨?_, fun {x y} hxy hnot ↦ ?_⟩
  · intro htop
    exact hP₁.ne_top (prod_eq_top_iff.mp htop).1
  · rw [hI₂, prod_mul_prod', top_mul] at hnot
    simp only [mem_prod, Prod.fst_mul, Prod.snd_mul, Submodule.mem_top, and_true] at hxy hnot ⊢
    exact hP₁.mem_or_mem hxy hnot

/-- If `P₂` is `I₂`-prime in `R₂` and `I₁ = ⊤`, then `⊤ × P₂` is `(I₁ × I₂)`-prime in `R₁ × R₂`. -/
theorem isIPrime_top_prod_of_isIPrime_of_top {I₁ : Ideal R₁} {I₂ P₂ : Ideal R₂}
    (hP₂ : IsIPrime P₂ I₂) (hI₁ : I₁ = ⊤) :
    IsIPrime (Ideal.prod (⊤ : Ideal R₁) P₂) (Ideal.prod I₁ I₂) := by
  refine ⟨?_, fun {x y} hxy hnot ↦ ?_⟩
  · intro htop
    exact hP₂.ne_top (prod_eq_top_iff.mp htop).2
  · rw [hI₁, prod_mul_prod', top_mul] at hnot
    simp only [mem_prod, Prod.fst_mul, Prod.snd_mul, Submodule.mem_top, true_and] at hxy hnot ⊢
    exact hP₂.mem_or_mem hxy hnot

/-- Sharp classification of `(I₁ × I₂)`-prime ideals in `R₁ × R₂`: an ideal `P` of `R₁ × R₂` is
`(I₁ × I₂)`-prime if and only if it belongs to one of the following three mutually exclusive
types:
1. `P = P₁ × P₂` where `P₁ ≠ ⊤`, `P₂ ≠ ⊤`, `I₁ * P₁ = P₁`, and `I₂ * P₂ = P₂`;
2. `P = P₁ × ⊤` where `P₁` is `I₁`-prime and either `I₂ = ⊤` or `P₁` is prime;
3. `P = ⊤ × P₂` where `P₂` is `I₂`-prime and either `I₁ = ⊤` or `P₂` is prime. -/
theorem isIPrime_prod_iff (I₁ : Ideal R₁) (I₂ : Ideal R₂) (P : Ideal (R₁ × R₂)) :
    IsIPrime P (Ideal.prod I₁ I₂) ↔
      (∃ (P₁ : Ideal R₁) (P₂ : Ideal R₂),
        P = Ideal.prod P₁ P₂ ∧ P₁ ≠ ⊤ ∧ P₂ ≠ ⊤ ∧ I₁ * P₁ = P₁ ∧ I₂ * P₂ = P₂) ∨
      (∃ P₁ : Ideal R₁, P = Ideal.prod P₁ ⊤ ∧ IsIPrime P₁ I₁ ∧ (I₂ = ⊤ ∨ P₁.IsPrime)) ∨
      (∃ P₂ : Ideal R₂, P = Ideal.prod ⊤ P₂ ∧ IsIPrime P₂ I₂ ∧ (I₁ = ⊤ ∨ P₂.IsPrime)) := by
  constructor
  · intro hP
    set P₁ : Ideal R₁ := P.map (RingHom.fst R₁ R₂)
    set P₂ : Ideal R₂ := P.map (RingHom.snd R₁ R₂)
    have hPeq : P = Ideal.prod P₁ P₂ := Ideal.ideal_prod_eq P
    have hP1_cond : ∀ a b : R₁, a * b ∈ P₁ → a * b ∉ I₁ * P₁ → a ∈ P₁ ∨ b ∈ P₁ := by
      intro a b hab hnot
      have h1 : ((a, (0 : R₂)) : R₁ × R₂) * (b, 0) ∈ P := by
        rw [hPeq, mem_prod]
        exact ⟨hab, by simp⟩
      have h2 : ((a, (0 : R₂)) : R₁ × R₂) * (b, 0) ∉ Ideal.prod I₁ I₂ * P := by
        rw [hPeq, prod_mul_prod', mem_prod]
        intro hmem
        exact hnot hmem.1
      rcases hP.mem_or_mem h1 h2 with ha | hb
      · rw [hPeq, mem_prod] at ha
        exact Or.inl ha.1
      · rw [hPeq, mem_prod] at hb
        exact Or.inr hb.1
    have hP2_cond : ∀ a b : R₂, a * b ∈ P₂ → a * b ∉ I₂ * P₂ → a ∈ P₂ ∨ b ∈ P₂ := by
      intro a b hab hnot
      have h1 : (((0 : R₁), a) : R₁ × R₂) * (0, b) ∈ P := by
        rw [hPeq, mem_prod]
        exact ⟨by simp, hab⟩
      have h2 : (((0 : R₁), a) : R₁ × R₂) * (0, b) ∉ Ideal.prod I₁ I₂ * P := by
        rw [hPeq, prod_mul_prod', mem_prod]
        intro hmem
        exact hnot hmem.2
      rcases hP.mem_or_mem h1 h2 with ha | hb
      · rw [hPeq, mem_prod] at ha
        exact Or.inl ha.2
      · rw [hPeq, mem_prod] at hb
        exact Or.inr hb.2
    by_cases hP1top : P₁ = ⊤
    · right; right
      have hP2ne : P₂ ≠ ⊤ := fun h2top ↦
        hP.ne_top (by rw [hPeq, hP1top, h2top, prod_top_top])
      have hP2_ip : IsIPrime P₂ I₂ := ⟨hP2ne, fun {a b} hab hnot ↦ hP2_cond a b hab hnot⟩
      by_cases hI1top : I₁ = ⊤
      · exact ⟨P₂, by rw [hPeq, hP1top], hP2_ip, Or.inl hI1top⟩
      · have hP2_prime : P₂.IsPrime := by
          refine ⟨hP2ne, fun {a b} hab ↦ ?_⟩
          have h1 : (((1 : R₁), a) : R₁ × R₂) * (1, b) ∈ P := by
            rw [hPeq, hP1top, mem_prod]
            exact ⟨Submodule.mem_top, hab⟩
          have h2 : (((1 : R₁), a) : R₁ × R₂) * (1, b) ∉ Ideal.prod I₁ I₂ * P := by
            rw [hPeq, hP1top, prod_mul_prod', mul_top, mem_prod]
            intro hmem
            exact hI1top ((eq_top_iff_one I₁).mpr (by simpa using hmem.1))
          rcases hP.mem_or_mem h1 h2 with h1a | h1b
          · rw [hPeq, mem_prod] at h1a
            exact Or.inl h1a.2
          · rw [hPeq, mem_prod] at h1b
            exact Or.inr h1b.2
        exact ⟨P₂, by rw [hPeq, hP1top], hP2_ip, Or.inr hP2_prime⟩
    · by_cases hP2top : P₂ = ⊤
      · right; left
        have hP1_ip : IsIPrime P₁ I₁ := ⟨hP1top, fun {a b} hab hnot ↦ hP1_cond a b hab hnot⟩
        by_cases hI2top : I₂ = ⊤
        · exact ⟨P₁, by rw [hPeq, hP2top], hP1_ip, Or.inl hI2top⟩
        · have hP1_prime : P₁.IsPrime := by
            refine ⟨hP1top, fun {a b} hab ↦ ?_⟩
            have h1 : ((a, (1 : R₂)) : R₁ × R₂) * (b, 1) ∈ P := by
              rw [hPeq, hP2top, mem_prod]
              exact ⟨hab, Submodule.mem_top⟩
            have h2 : ((a, (1 : R₂)) : R₁ × R₂) * (b, 1) ∉ Ideal.prod I₁ I₂ * P := by
              rw [hPeq, hP2top, prod_mul_prod', mul_top, mem_prod]
              intro hmem
              exact hI2top ((eq_top_iff_one I₂).mpr (by simpa using hmem.2))
            rcases hP.mem_or_mem h1 h2 with ha1 | hb1
            · rw [hPeq, mem_prod] at ha1
              exact Or.inl ha1.1
            · rw [hPeq, mem_prod] at hb1
              exact Or.inr hb1.1
          exact ⟨P₁, by rw [hPeq, hP2top], hP1_ip, Or.inr hP1_prime⟩
      · left
        have h1eq : I₁ * P₁ = P₁ := by
          refine le_antisymm mul_le_right fun x hxP1 ↦ ?_
          by_contra hxIP1
          have hprod_in : ((x, (1 : R₂)) : R₁ × R₂) * (1, 0) ∈ P := by
            rw [hPeq, mem_prod]
            exact ⟨by simpa using hxP1, by simp⟩
          have hprod_not : ((x, (1 : R₂)) : R₁ × R₂) * (1, 0) ∉ Ideal.prod I₁ I₂ * P := by
            rw [hPeq, prod_mul_prod', mem_prod]
            intro hmem
            exact hxIP1 (by simpa using hmem.1)
          rcases hP.mem_or_mem hprod_in hprod_not with hx1 | h10
          · rw [hPeq, mem_prod] at hx1
            exact hP2top ((eq_top_iff_one P₂).mpr hx1.2)
          · rw [hPeq, mem_prod] at h10
            exact hP1top ((eq_top_iff_one P₁).mpr h10.1)
        have h2eq : I₂ * P₂ = P₂ := by
          refine le_antisymm mul_le_right fun y hyP2 ↦ ?_
          by_contra hyIP2
          have hprod_in : (((1 : R₁), y) : R₁ × R₂) * (0, 1) ∈ P := by
            rw [hPeq, mem_prod]
            exact ⟨by simp, by simpa using hyP2⟩
          have hprod_not : (((1 : R₁), y) : R₁ × R₂) * (0, 1) ∉ Ideal.prod I₁ I₂ * P := by
            rw [hPeq, prod_mul_prod', mem_prod]
            intro hmem
            exact hyIP2 (by simpa using hmem.2)
          rcases hP.mem_or_mem hprod_in hprod_not with h1y | h01
          · rw [hPeq, mem_prod] at h1y
            exact hP1top ((eq_top_iff_one P₁).mpr h1y.1)
          · rw [hPeq, mem_prod] at h01
            exact hP2top ((eq_top_iff_one P₂).mpr h01.2)
        exact ⟨P₁, P₂, hPeq, hP1top, hP2top, h1eq, h2eq⟩
  · rintro (⟨P₁, P₂, rfl, hP₁, _, h1, h2⟩ | ⟨P₁, rfl, hP₁, hI2 | hprime⟩ |
      ⟨P₂, rfl, hP₂, hI1 | hprime⟩)
    · exact isIPrime_prod_of_mul_eq (Or.inl hP₁) h1 h2
    · exact isIPrime_prod_top_of_isIPrime_of_top hP₁ hI2
    · exact isIPrime_of_isPrime (isPrime_ideal_prod_top (I := P₁) (S := R₂) (h := hprime)) _
    · exact isIPrime_top_prod_of_isIPrime_of_top hP₂ hI1
    · exact isIPrime_of_isPrime (isPrime_ideal_prod_top' (I := P₂) (R := R₁) (h := hprime)) _

/-- Pairwise mutual exclusivity of the three types in `isIPrime_prod_iff`: no ideal `P` of
`R₁ × R₂` belongs to more than one of the three forms simultaneously. -/
theorem isIPrime_prod_exclusivity (I₁ : Ideal R₁) (I₂ : Ideal R₂) (P : Ideal (R₁ × R₂)) :
    let T₁ := ∃ (P₁ : Ideal R₁) (P₂ : Ideal R₂),
      P = Ideal.prod P₁ P₂ ∧ P₁ ≠ ⊤ ∧ P₂ ≠ ⊤ ∧ I₁ * P₁ = P₁ ∧ I₂ * P₂ = P₂
    let T₂ := ∃ P₁ : Ideal R₁, P = Ideal.prod P₁ ⊤ ∧ IsIPrime P₁ I₁ ∧ (I₂ = ⊤ ∨ P₁.IsPrime)
    let T₃ := ∃ P₂ : Ideal R₂, P = Ideal.prod ⊤ P₂ ∧ IsIPrime P₂ I₂ ∧ (I₁ = ⊤ ∨ P₂.IsPrime)
    ¬ (T₁ ∧ T₂) ∧ ¬ (T₁ ∧ T₃) ∧ ¬ (T₂ ∧ T₃) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨P₁, P₂, h12, _, hP₂, _, _⟩, ⟨Q₁, hQ, _, _⟩⟩
    exact hP₂ (prod_inj.mp (h12.symm.trans hQ)).2
  · rintro ⟨⟨P₁, P₂, h12, hP₁, _, _, _⟩, ⟨Q₂, hQ, _, _⟩⟩
    exact hP₁ (prod_inj.mp (h12.symm.trans hQ)).1
  · rintro ⟨⟨P₁, h1, hP₁, _⟩, ⟨P₂, h2, _, _⟩⟩
    exact hP₁.ne_top (prod_inj.mp (h1.symm.trans h2)).1

/-- Counterexample in `ℤ × ℤ` showing that a prime ideal of the form `P₁ × ⊤` is `(I₁ × I₂)`-prime
even when `I₁ = ⊥` and `I₂ = ⊥` (so `I₂ * ⊤ = ⊥ ≠ ⊤`, `I₁ * P₁ ≠ P₁`, and `P₁ ≠ ⊤`). -/
theorem isIPrime_prod_top_not_top_counterexample :
    let I₁ : Ideal ℤ := ⊥
    let I₂ : Ideal ℤ := ⊥
    let P₁ : Ideal ℤ := span {(2 : ℤ)}
    IsIPrime (Ideal.prod P₁ (⊤ : Ideal ℤ)) (Ideal.prod I₁ I₂) ∧
      I₁ * P₁ ≠ P₁ ∧
      I₂ * (⊤ : Ideal ℤ) ≠ ⊤ ∧
      P₁ ≠ ⊤ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hprime : (span ({(2 : ℤ)} : Set ℤ)).IsPrime := by
      refine ⟨?_, fun {a b} hab ↦ ?_⟩
      · intro htop
        rw [span_singleton_eq_top] at htop
        exact absurd htop (by decide)
      · rw [mem_span_singleton] at hab
        rcases hab with ⟨k, hk⟩
        by_cases ha : a % 2 = 0
        · exact Or.inl (mem_span_singleton.mpr ⟨a / 2, by omega⟩)
        · right
          rw [mem_span_singleton]
          by_cases hb : b % 2 = 0
          · exact ⟨b / 2, by omega⟩
          · exfalso
            have ha1 : a = 2 * (a / 2) + 1 := by omega
            have hb1 : b = 2 * (b / 2) + 1 := by omega
            have heq : 2 * k = 2 * (2 * (a / 2) * (b / 2) + a / 2 + b / 2) + 1 := by
              calc
                2 * k = a * b := hk.symm
                _ = (2 * (a / 2) + 1) * (2 * (b / 2) + 1) := by rw [← ha1, ← hb1]
                _ = 2 * (2 * (a / 2) * (b / 2) + a / 2 + b / 2) + 1 := by ring
            omega
    exact isIPrime_of_isPrime (isPrime_ideal_prod_top (I := span {(2 : ℤ)}) (S := ℤ) (h := hprime))
      _
  · intro heq
    rw [bot_mul] at heq
    have h2 : (2 : ℤ) ∈ (⊥ : Ideal ℤ) := heq ▸ subset_span rfl
    rw [Submodule.mem_bot] at h2
    exact absurd h2 (by decide)
  · simp
  · intro htop
    rw [span_singleton_eq_top] at htop
    exact absurd htop (by decide)

end ProductClassification

end

end Papers.arxiv_1701_06194
