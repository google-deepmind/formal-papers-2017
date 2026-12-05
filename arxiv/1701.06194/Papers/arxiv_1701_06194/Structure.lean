module

public import Mathlib.Algebra.TrivSqZeroExt.Ideal
public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Ideal.Prod
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.ZMod.LocalRing
public import Papers.arxiv_1701_06194.Basic
public import TauCeti.RingTheory.Idempotents.Connected.Spectrum
public import TauCeti.RingTheory.Idempotents.Corner.Basic
public import TauCeti.RingTheory.KrullSchmidt.Indecomposable

import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.Ideal.IdempotentFG
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Idempotent Splittings, Indecomposable Rings, and Principal `I`-Prime Ideals

This module formalizes the direct-product lifting, Nakayama idempotent splitting, indecomposable
and Noetherian-domain corollaries, and principal-ideal characterizations of `I`-prime ideals:

* Direct-product lifting of weakly prime ideals `P × ⊤` in `R × S` and idempotent splitting of
  finitely generated `I`-prime ideals satisfying `I * P ≤ P ^ 3` into `R ≃+* (1 - e)R × eR`
  (`peirceRingEquiv`), where `eR` corresponds to `P ^ 2` and `P` corresponds to `J × ⊤` for a
  weakly prime ideal `J` with `J ^ 2 = ⊥`.
* Consequences for indecomposable commutative rings (`TauCeti.IsIndecomposableModule R R` and
  `ConnectedSpace (PrimeSpectrum R)`) and Noetherian integral domains, together with a concrete
  non-degenerate benchmark witness in `TrivSqZeroExt (ZMod 4) (ZMod 4 ⧸ (2)) × ℤ` inhabiting the
  nontrivial idempotent splitting branch with strict containment `I * P < P`.
* Principal `I`-prime ideals: the `(0 : a) ≤ (a)` primality criterion, the quasi-local
  `I * (a) ≤ (a) ^ 3` weakly-prime criterion, and the quasi-local `m`-prime vs. irreducibility
  characterizations for nonzero non-units `a ≠ 0`, paired with a counterexample at `a = 0` in the
  non-field quasi-local ring `ZMod (2 ^ 2)` (`ℤ/4ℤ`).

## Main declarations

* `peirceRingEquiv`: commutative Peirce ring equivalence `R ≃+* he.one_sub.Corner × he.Corner`.
* `isIPrime_prod_top_of_isWeaklyPrime`: direct-product lifting of a weakly prime ideal `P`
  to an `I`-prime ideal `P × ⊤` in `R × S`.
* `IsIPrime.isWeaklyPrime_or_exists_idempotent_splitting`: Nakayama/Peirce splitting of a
  finitely generated `I`-prime ideal with `I * P ≤ P ^ 3` via `peirceRingEquiv`.
* `IsIPrime.isIPrime_of_iInf_pow_le_mul`: `I'`-primality whenever
  `⨅ n, P ^ (n + 1) ≤ I' * P` for an `I`-prime ideal `P` with `I * P ≤ P ^ 3`.
* `IsIPrime.isWeaklyPrime_of_isIndecomposableModule_of_fg`,
  `IsIPrime.isWeaklyPrime_of_connectedSpace_of_fg`: finitely generated `I`-prime ideals with
  `I * P ≤ P ^ 3` in an indecomposable (connected) commutative ring are weakly prime.
* `isPrime_iff_isIPrime_sq_of_isNoetherianRing_isDomain`: in a Noetherian integral domain,
  `P` is prime iff `P` is `P ^ 2`-prime.
* `isIPrime_splitting_nontrivial_witness`: non-degenerate benchmark witness in
  `TrivSqZeroExt (ZMod 4) (ZMod 4 ⧸ span {2}) × ℤ` jointly satisfying `P.FG`, `I ≠ ⊤`,
  `IsIPrime P I`, `I * P < P`, `I * P ≤ P ^ 3`, `¬ P.IsPrime`, `¬ IsWeaklyPrime P`, and
  `P ^ 2 ≠ ⊥`.
* `isIPrime_span_singleton_iff_isPrime_of_colon_le`,
  `isIPrime_span_singleton_iff_isWeaklyPrime_of_isLocalRing`,
  `isIPrime_maximalIdeal_span_singleton_iff_irreducible`,
  `isIPrime_maximalIdeal_span_singleton_iff_forall_mul_mem`,
  `isIPrime_maximalIdeal_span_zero_zmod4_counterexample`: principal `I`-prime ideal criteria
  and the `a = 0` counterexample in `ZMod (2 ^ 2)`.

## Source correspondence

* `I-prime_ideal.tex` (`arXiv:1701.06194v1`):
  * Section 2, Theorem 2.8 (lines 151–159):
    `isIPrime_prod_top_of_isWeaklyPrime`,
    `IsIPrime.isWeaklyPrime_or_exists_idempotent_splitting`,
    `IsIPrime.isIPrime_of_iInf_pow_le_mul`,
    `isIPrime_splitting_nontrivial_witness`.
  * Section 2, Corollary 2.9 (lines 161–163):
    `IsIPrime.isWeaklyPrime_of_isIndecomposableModule_of_fg`,
    `IsIPrime.isWeaklyPrime_of_connectedSpace_of_fg`.
  * Section 2, Corollary 2.10 (lines 166–168):
    `isPrime_iff_isIPrime_sq_of_isNoetherianRing_isDomain`.
  * Section 2, Theorem 2.11 (lines 171–182):
    `isIPrime_span_singleton_iff_isPrime_of_colon_le`,
    `isIPrime_span_singleton_iff_isWeaklyPrime_of_isLocalRing`,
    `isIPrime_maximalIdeal_span_singleton_iff_irreducible`,
    `isIPrime_maximalIdeal_span_singleton_iff_forall_mul_mem`,
    `isIPrime_maximalIdeal_span_zero_zmod4_counterexample`.

## Formalization notes

In `I-prime_ideal.tex` (`arXiv:1701.06194v1`), Theorem 2.11(3) omits the hypothesis `a ≠ 0`: in
any quasi-local ring `(R, m)`, `(0)` is vacuously `m`-prime, whereas `0` is neither `Irreducible`
nor associate-irreducible in general (e.g. `0 = 2 * 2` in `ZMod (2 ^ 2)`). See
`isIPrime_maximalIdeal_span_zero_zmod4_counterexample` and `README.md` (`## Formalization Notes`).
-/

namespace Papers.arxiv_1701_06194

open Ideal

public section

section Splitting

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Two-factor Peirce ring equivalence `R ≃+* (1 - e)R × eR` associated to an idempotent `e`
of a commutative ring `R`, sending `x ↦ (he.one_sub.compress x, he.compress x)` with inverse
`(a, b) ↦ a.1 + b.1`. -/
@[expose] def peirceRingEquiv {e : R} (he : IsIdempotentElem e) :
    R ≃+* he.one_sub.Corner × he.Corner where
  toFun x := (he.one_sub.compress x, he.compress x)
  invFun p := p.1.1 + p.2.1
  left_inv x := by
    calc
      (he.one_sub.compress x).1 + (he.compress x).1
          = (1 - e) * (1 - e) * x + e * e * x := by
            simp only [IsIdempotentElem.val_compress]
            ring
      _ = ((1 - e) + e) * x := by rw [he.one_sub.eq, he.eq, add_mul]
      _ = x := by rw [sub_add_cancel, one_mul]
  right_inv p := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · have hb : (1 - e) * p.2.1 = 0 := by
        rw [← he.mul_corner_val p.2, ← mul_assoc, he.one_sub_mul_self, zero_mul]
      simp only [IsIdempotentElem.val_compress, mul_add, he.one_sub.mul_corner_val,
        he.one_sub.corner_val_mul, hb, add_zero]
    · have ha : e * p.1.1 = 0 := by
        rw [← he.one_sub.mul_corner_val p.1, ← mul_assoc, he.mul_one_sub_self, zero_mul]
      simp only [IsIdempotentElem.val_compress, mul_add, he.mul_corner_val, he.corner_val_mul,
        ha, zero_add]
  map_mul' x y := by
    have hmul : ∀ {u : R} (hu : IsIdempotentElem u),
        hu.compress (x * y) = hu.compress x * hu.compress y := fun {u} hu ↦ by
      apply Subtype.ext
      simp only [IsIdempotentElem.val_compress, IsIdempotentElem.Corner.val_mul]
      have hcu : ∀ z : R, u * z * u = u * z := fun z ↦ by
        rw [mul_comm (u * z) u, ← mul_assoc, hu.eq]
      rw [hcu, hcu, hcu]
      calc
        u * (x * y) = u * u * (x * y) := by rw [hu.eq]
        _ = u * x * (u * y) := by ring
    exact Prod.ext (hmul he.one_sub) (hmul he)
  map_add' x y := Prod.ext (he.one_sub.compress_add x y) (he.compress_add x y)

/-- First projection of `peirceRingEquiv`. -/
theorem peirceRingEquiv_apply_fst {e : R} (he : IsIdempotentElem e) (x : R) :
    (peirceRingEquiv he x).1 = he.one_sub.compress x :=
  rfl

/-- Second projection of `peirceRingEquiv`. -/
theorem peirceRingEquiv_apply_snd {e : R} (he : IsIdempotentElem e) (x : R) :
    (peirceRingEquiv he x).2 = he.compress x :=
  rfl

/-- Inverse evaluation formula for `peirceRingEquiv`. -/
theorem peirceRingEquiv_symm_apply {e : R} (he : IsIdempotentElem e)
    (p : he.one_sub.Corner × he.Corner) :
    (peirceRingEquiv he).symm p = p.1.1 + p.2.1 :=
  rfl

private theorem prod_mul_prod (I₁ I₂ : Ideal R) (J₁ J₂ : Ideal S) :
    Ideal.prod I₁ J₁ * Ideal.prod I₂ J₂ = Ideal.prod (I₁ * I₂) (J₁ * J₂) := by
  rw [Ideal.ideal_prod_eq (Ideal.prod I₁ J₁ * Ideal.prod I₂ J₂), Ideal.map_mul, Ideal.map_mul,
    Ideal.map_fst_prod, Ideal.map_fst_prod, Ideal.map_snd_prod, Ideal.map_snd_prod]

private theorem prod_pow_succ (I : Ideal R) (J : Ideal S) (n : ℕ) :
    Ideal.prod I J ^ (n + 1) = Ideal.prod (I ^ (n + 1)) (J ^ (n + 1)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ (Ideal.prod I J) (k + 1), pow_succ I (k + 1), pow_succ J (k + 1), ih,
      prod_mul_prod]

/-- If `P` is a weakly prime (`0`-prime) ideal of `R`, then `P × ⊤` is an `I`-prime ideal of
`R × S` for every ideal `I` of `R × S` satisfying
`⨅ n : ℕ, (P × ⊤) ^ (n + 1) ≤ I * (P × ⊤)`. -/
theorem isIPrime_prod_top_of_isWeaklyPrime {P : Ideal R} (hP : IsWeaklyPrime P)
    {I : Ideal (R × S)} (hI : (⨅ n : ℕ, (Ideal.prod P (⊤ : Ideal S)) ^ (n + 1)) ≤
      I * Ideal.prod P (⊤ : Ideal S)) :
    IsIPrime (Ideal.prod P (⊤ : Ideal S)) I := by
  by_cases hprime : P.IsPrime
  · exact isIPrime_of_isPrime (isPrime_ideal_prod_top (I := P) (S := S) (h := hprime)) I
  · have hP2 : P ^ 2 = ⊥ := hP.sq_eq_bot_of_not_isPrime hprime
    have hinf_eq : (⨅ n : ℕ, (Ideal.prod P (⊤ : Ideal S)) ^ (n + 1)) =
        Ideal.prod (⊥ : Ideal R) (⊤ : Ideal S) := by
      refine le_antisymm ?_ (le_iInf fun n ↦ ?_)
      · calc
          (⨅ n : ℕ, (Ideal.prod P (⊤ : Ideal S)) ^ (n + 1)) ≤
              (Ideal.prod P (⊤ : Ideal S)) ^ 2 :=
            iInf_le (fun n : ℕ ↦ (Ideal.prod P (⊤ : Ideal S)) ^ (n + 1)) 1
          _ = Ideal.prod (P ^ 2) ((⊤ : Ideal S) ^ 2) := prod_pow_succ P ⊤ 1
          _ = Ideal.prod ⊥ ⊤ := by rw [hP2, Ideal.top_pow]
      · rw [prod_pow_succ, Ideal.top_pow]
        exact prod_mono bot_le le_rfl
    have hbase :
        IsIPrime (Ideal.prod P (⊤ : Ideal S)) (Ideal.prod (⊥ : Ideal R) (⊤ : Ideal S)) := by
      refine ⟨?_, fun {x y} hxy hnot ↦ ?_⟩
      · intro htop
        exact hP.ne_top (prod_eq_top_iff.mp htop).1
      · rw [prod_mul_prod, bot_mul, top_mul] at hnot
        simp only [mem_prod, Prod.fst_mul, Prod.snd_mul, Submodule.mem_top, and_true,
          Submodule.mem_bot] at hxy hnot ⊢
        exact hP.mem_or_mem hxy hnot
    have hmul_eq : Ideal.prod (⊥ : Ideal R) (⊤ : Ideal S) * Ideal.prod P (⊤ : Ideal S) =
        ⨅ n : ℕ, (Ideal.prod P (⊤ : Ideal S)) ^ (n + 1) := by
      rw [prod_mul_prod, bot_mul, top_mul, hinf_eq]
    exact hbase.of_mul_le (hmul_eq.le.trans hI)

/-- Let `P` be a finitely generated `I`-prime ideal of `R` satisfying `I * P ≤ P ^ 3`. Then either
`P` is weakly prime (`0`-prime), or `P ^ 2 ≠ ⊥` is idempotent and generated by a nontrivial
idempotent `e` such that under the Peirce product isomorphism `peirceRingEquiv he :
R ≃+* (1 - e)R × eR`, `P ^ 2` maps to `⊥ × ⊤` and `P` maps to `J × ⊤` for a weakly prime ideal
`J` of `(1 - e)R` with `J ^ 2 = ⊥`. -/
theorem IsIPrime.isWeaklyPrime_or_exists_idempotent_splitting {I P : Ideal R} (hfg : P.FG)
    (hP : IsIPrime P I) (hIP : I * P ≤ P ^ 3) :
    IsWeaklyPrime P ∨
      (P ^ 2 ≠ ⊥ ∧ IsIdempotentElem (P ^ 2) ∧
        ∃ (e : R) (he : IsIdempotentElem e),
          e ≠ 0 ∧ e ≠ 1 ∧ P ^ 2 = span {e} ∧
            ∃ J : Ideal he.one_sub.Corner,
              IsWeaklyPrime J ∧ J ^ 2 = ⊥ ∧
                (P ^ 2).map (peirceRingEquiv he : R →+* he.one_sub.Corner × he.Corner) =
                  Ideal.prod ⊥ ⊤ ∧
                P.map (peirceRingEquiv he : R →+* he.one_sub.Corner × he.Corner) =
                  Ideal.prod J ⊤) := by
  by_cases hprime : P.IsPrime
  · exact Or.inl (isWeaklyPrime_of_isPrime hprime)
  · have hidem : IsIdempotentElem (P ^ 2) :=
      hP.isIdempotentElem_sq_of_not_isPrime_of_mul_le_cube hprime hIP
    have h23 : P ^ 2 = P ^ 3 :=
      hP.sq_eq_cube_of_not_isPrime_of_mul_le_cube hprime hIP
    by_cases hP2 : P ^ 2 = ⊥
    · left
      have hIP0 : I * P = ⊥ := by
        rw [← h23, hP2] at hIP
        exact le_bot_iff.mp hIP
      rw [isWeaklyPrime_iff_isIPrime_bot]
      exact hP.of_mul_le (by rw [hIP0]; exact bot_le)
    · right
      have hfg2 : (P ^ 2).FG := by
        rw [pow_two]
        exact hfg.mul hfg
      obtain ⟨e, he, hspan⟩ := ((P ^ 2).isIdempotentElem_iff_of_fg hfg2).mp hidem
      have hspan' : P ^ 2 = span {e} := hspan
      have he0 : e ≠ 0 := by
        intro h0
        apply hP2
        rw [hspan', h0, span_singleton_eq_bot]
      have he1 : e ≠ 1 := by
        intro h1
        apply hP.ne_top
        have htop : P ^ 2 = ⊤ := by rw [hspan', h1, span_singleton_one]
        exact top_le_iff.mp (htop.symm.le.trans (Ideal.pow_le_self (by omega)))
      let φ : R ≃+* he.one_sub.Corner × he.Corner := peirceRingEquiv he
      have hφ_surj : Function.Surjective ((φ : R →+* he.one_sub.Corner × he.Corner) : R → _) :=
        φ.surjective
      let J : Ideal he.one_sub.Corner :=
        Ideal.map (RingHom.fst _ _) (P.map (φ : R →+* he.one_sub.Corner × he.Corner))
      have hmapP : P.map (φ : R →+* he.one_sub.Corner × he.Corner) = Ideal.prod J ⊤ := by
        rw [Ideal.ideal_prod_eq (P.map (φ : R →+* he.one_sub.Corner × he.Corner))]
        congr 1
        rw [eq_top_iff_one, mem_map_iff_of_surjective _ Prod.snd_surjective]
        have heP : e ∈ P := (Ideal.pow_le_self (by omega : 2 ≠ 0))
          (hspan'.symm ▸ subset_span rfl)
        refine ⟨φ e, mem_map_of_mem _ heP, ?_⟩
        apply Subtype.ext
        simp only [φ, RingHom.coe_snd, peirceRingEquiv_apply_snd,
          IsIdempotentElem.val_compress, IsIdempotentElem.Corner.val_one, he.eq]
      have hP2_map_J :
          (P ^ 2).map (φ : R →+* he.one_sub.Corner × he.Corner) = Ideal.prod (J ^ 2) ⊤ := by
        rw [Ideal.map_pow, hmapP, prod_pow_succ J ⊤ 1, Ideal.top_pow]
      have hJ2 : J ^ 2 = ⊥ := by
        rw [eq_bot_iff]
        intro x hx
        have hxprod : (x, (0 : he.Corner)) ∈ Ideal.prod (J ^ 2) ⊤ := ⟨hx, Submodule.mem_top⟩
        rw [← hP2_map_J,
          mem_map_iff_of_surjective (φ : R →+* he.one_sub.Corner × he.Corner) hφ_surj] at hxprod
        rcases hxprod with ⟨r, hrP2, hrφ⟩
        have hr_eq : (φ r).1 = x := congrArg Prod.fst hrφ
        rw [hspan', mem_span_singleton] at hrP2
        rcases hrP2 with ⟨c, rfl⟩
        rw [Submodule.mem_bot, ← hr_eq]
        apply Subtype.ext
        simp only [φ, peirceRingEquiv_apply_fst, IsIdempotentElem.val_compress,
          IsIdempotentElem.Corner.val_zero]
        have heeq : e * e = e := he.eq
        linear_combination c * (e - 1) * heeq
      have hP2_map_bot :
          (P ^ 2).map (φ : R →+* he.one_sub.Corner × he.Corner) = Ideal.prod ⊥ ⊤ := by
        rw [hP2_map_J, hJ2]
      have hJ_ne_top : J ≠ ⊤ := by
        intro hJtop
        apply hP.ne_top
        have hmaptop : P.map (φ : R →+* he.one_sub.Corner × he.Corner) = ⊤ := by
          rw [hmapP, hJtop, prod_top_top]
        rw [eq_top_iff_one]
        have h1 : (1 : he.one_sub.Corner × he.Corner) ∈
            P.map (φ : R →+* he.one_sub.Corner × he.Corner) := hmaptop.symm ▸ Submodule.mem_top
        rw [mem_map_iff_of_surjective (φ : R →+* he.one_sub.Corner × he.Corner) hφ_surj] at h1
        rcases h1 with ⟨r, hrP, hr1⟩
        exact (φ.injective (by simpa using hr1)) ▸ hrP
      have hJ_wp : IsWeaklyPrime J := by
        refine ⟨hJ_ne_top, fun {a b} hab hne ↦ ?_⟩
        have hφP : IsIPrime (P.map (φ : R →+* he.one_sub.Corner × he.Corner))
            (I.map (φ : R →+* he.one_sub.Corner × he.Corner)) := hP.map_ringEquiv φ
        have hmul_in : (a, (1 : he.Corner)) * (b, (1 : he.Corner)) ∈
            P.map (φ : R →+* he.one_sub.Corner × he.Corner) := by
          rw [hmapP, mem_prod]
          exact ⟨hab, Submodule.mem_top⟩
        have hmul_not : (a, (1 : he.Corner)) * (b, (1 : he.Corner)) ∉
            I.map (φ : R →+* he.one_sub.Corner × he.Corner) *
              P.map (φ : R →+* he.one_sub.Corner × he.Corner) := by
          intro hmem
          have hle3 :
              I.map (φ : R →+* he.one_sub.Corner × he.Corner) *
                  P.map (φ : R →+* he.one_sub.Corner × he.Corner) ≤
                Ideal.prod (⊥ : Ideal he.one_sub.Corner) (⊤ : Ideal he.Corner) := by
            rw [← Ideal.map_mul]
            calc
              (I * P).map (φ : R →+* he.one_sub.Corner × he.Corner) ≤
                  (P ^ 3).map (φ : R →+* he.one_sub.Corner × he.Corner) := Ideal.map_mono hIP
              _ = (Ideal.prod J ⊤) ^ 3 := by rw [Ideal.map_pow, hmapP]
              _ = Ideal.prod (J ^ 3) ⊤ := by rw [prod_pow_succ J ⊤ 2, Ideal.top_pow]
              _ = Ideal.prod ⊥ ⊤ := by rw [pow_succ, hJ2, bot_mul]
          have hab0 := ((mem_prod (⊥ : Ideal he.one_sub.Corner) (⊤ : Ideal he.Corner)).mp
            (hle3 hmem)).1
          exact hne ((Submodule.mem_bot _).mp hab0)
        rcases hφP.mem_or_mem hmul_in hmul_not with ha | hb
        · rw [hmapP, mem_prod] at ha
          exact Or.inl ha.1
        · rw [hmapP, mem_prod] at hb
          exact Or.inr hb.1
      exact ⟨hP2, hidem, e, he, he0, he1, hspan', J, hJ_wp, hJ2, hP2_map_bot, hmapP⟩

/-- If `P` is an `I`-prime ideal of `R` satisfying `I * P ≤ P ^ 3`, then `P` is `I'`-prime for
every ideal `I'` of `R` satisfying `⨅ n : ℕ, P ^ (n + 1) ≤ I' * P` (without requiring `P.FG`). -/
theorem IsIPrime.isIPrime_of_iInf_pow_le_mul {I I' P : Ideal R}
    (hP : IsIPrime P I) (hIP : I * P ≤ P ^ 3)
    (hI' : (⨅ n : ℕ, P ^ (n + 1)) ≤ I' * P) : IsIPrime P I' := by
  by_cases hprime : P.IsPrime
  · exact isIPrime_of_isPrime hprime I'
  · have h23 : P ^ 2 = P ^ 3 :=
      hP.sq_eq_cube_of_not_isPrime_of_mul_le_cube hprime hIP
    have hpow : ∀ n : ℕ, 2 ≤ n → P ^ n = P ^ 2 := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => rfl
      | succ k hk ih =>
        rw [pow_succ, ih, ← pow_succ, ← h23]
    have hiInf : (⨅ n : ℕ, P ^ (n + 1)) = P ^ 2 := by
      refine le_antisymm (iInf_le (fun n : ℕ ↦ P ^ (n + 1)) 1) (le_iInf fun n ↦ ?_)
      rcases n with _ | m
      · simpa using (Ideal.pow_le_pow_right (I := P) (by omega : 1 ≤ 2))
      · rw [hpow (m + 2) (by omega)]
    have hle : I * P ≤ I' * P := by
      calc
        I * P ≤ P ^ 3 := hIP
        _ = P ^ 2 := h23.symm
        _ = ⨅ n : ℕ, P ^ (n + 1) := hiInf.symm
        _ ≤ I' * P := hI'
    exact hP.of_mul_le hle

/-- In an indecomposable commutative ring `R` (`TauCeti.IsIndecomposableModule R R`), every
finitely generated `I`-prime ideal `P` satisfying `I * P ≤ P ^ 3` is weakly prime. -/
theorem IsIPrime.isWeaklyPrime_of_isIndecomposableModule_of_fg {I P : Ideal R}
    (hR : TauCeti.IsIndecomposableModule R R) (hfg : P.FG) (hP : IsIPrime P I)
    (hIP : I * P ≤ P ^ 3) : IsWeaklyPrime P := by
  have hind := (TauCeti.isIndecomposableModule_self_iff R).mp hR
  rcases hP.isWeaklyPrime_or_exists_idempotent_splitting hfg hIP with
    hwp | ⟨_, _, e, he, he0, he1, _⟩
  · exact hwp
  · rcases hind.2 e he with rfl | rfl
    · exact absurd rfl he0
    · exact absurd rfl he1

/-- In a commutative ring `R` with connected prime spectrum (`ConnectedSpace (PrimeSpectrum R)`),
every finitely generated `I`-prime ideal `P` satisfying `I * P ≤ P ^ 3` is weakly prime. -/
theorem IsIPrime.isWeaklyPrime_of_connectedSpace_of_fg [ConnectedSpace (PrimeSpectrum R)]
    {I P : Ideal R} (hfg : P.FG) (hP : IsIPrime P I) (hIP : I * P ≤ P ^ 3) :
    IsWeaklyPrime P := by
  have hnt : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
  have hR : TauCeti.IsIndecomposableModule R R :=
    (TauCeti.isIndecomposableModule_self_iff R).mpr
      ⟨hnt, (TauCeti.connectedSpace_primeSpectrum_iff_idempotent_eq_zero_or_one (R := R)).mp
        inferInstance⟩
  exact hP.isWeaklyPrime_of_isIndecomposableModule_of_fg hR hfg hIP

/-- In a Noetherian integral domain `R`, an ideal `P` is prime if and only if `P` is
`P ^ 2`-prime. -/
theorem isPrime_iff_isIPrime_sq_of_isNoetherianRing_isDomain [IsNoetherianRing R] [IsDomain R]
    {P : Ideal R} : P.IsPrime ↔ IsIPrime P (P ^ 2) := by
  refine ⟨fun h ↦ isIPrime_of_isPrime h (P ^ 2), fun hP ↦ ?_⟩
  have hfg : P.FG := IsNoetherian.noetherian P
  have hIP : P ^ 2 * P ≤ P ^ 3 := by rw [← pow_succ]
  have hwp : IsWeaklyPrime P := hP.isWeaklyPrime_of_connectedSpace_of_fg hfg hIP
  by_contra hnot
  have hP2 : P ^ 2 = ⊥ := hwp.sq_eq_bot_of_not_isPrime hnot
  have hP0 : P = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    have hx2 : x * x ∈ P ^ 2 := by
      rw [pow_two]
      exact mul_mem_mul hx hx
    rw [hP2, Submodule.mem_bot] at hx2
    exact mul_self_eq_zero.mp hx2
  exact hnot (hP0 ▸ Ideal.isPrime_bot)

/-- Concrete non-degenerate benchmark witness in
`TrivSqZeroExt (ZMod 4) (ZMod 4 ⧸ span {2}) × ℤ`: the finitely generated ideal
`P = kerIdeal × ℤ` and proper ideal `I = ⊥ × ℤ` jointly satisfy `P.FG`, `I ≠ ⊤`, `IsIPrime P I`,
strict containment `I * P < P` (`P \ (I * P) ≠ ∅`), `I * P ≤ P ^ 3`, `¬ P.IsPrime`,
`¬ IsWeaklyPrime P`, and `P ^ 2 ≠ ⊥`. -/
theorem isIPrime_splitting_nontrivial_witness :
    let K : Ideal (ZMod 4) := span {(2 : ZMod 4)}
    let T := TrivSqZeroExt (ZMod 4) (ZMod 4 ⧸ K)
    let J : Ideal T := TrivSqZeroExt.kerIdeal (ZMod 4) (ZMod 4 ⧸ K)
    let P : Ideal (T × ℤ) := Ideal.prod J ⊤
    let I : Ideal (T × ℤ) := Ideal.prod ⊥ ⊤
    P.FG ∧ I ≠ ⊤ ∧ IsIPrime P I ∧ I * P < P ∧ I * P ≤ P ^ 3 ∧
      ¬ P.IsPrime ∧ ¬ IsWeaklyPrime P ∧ P ^ 2 ≠ ⊥ := by
  dsimp only
  set K : Ideal (ZMod 4) := span {(2 : ZMod 4)}
  set J : Ideal (TrivSqZeroExt (ZMod 4) (ZMod 4 ⧸ K)) :=
    TrivSqZeroExt.kerIdeal (ZMod 4) (ZMod 4 ⧸ K)
  have hK_ne_top : K ≠ ⊤ := by
    intro htop
    have h1 : (1 : ZMod 4) ∈ K := htop ▸ Submodule.mem_top
    rw [mem_span_singleton] at h1
    rcases h1 with ⟨c, hc⟩
    exact (by decide : ∀ c : ZMod 4, (1 : ZMod 4) ≠ 2 * c) c hc
  have h1_quo_ne : (Ideal.Quotient.mk K 1 : ZMod 4 ⧸ K) ≠ 0 := by
    rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
    intro h1
    exact hK_ne_top ((eq_top_iff_one K).mpr h1)
  have hJ_span : J = span ({TrivSqZeroExt.inr (1 : ZMod 4 ⧸ K)} :
      Set (TrivSqZeroExt (ZMod 4) (ZMod 4 ⧸ K))) := by
    refine le_antisymm ?_ ?_
    · intro x hx
      rw [TrivSqZeroExt.mem_kerIdeal_iff_inr] at hx
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective x.snd
      rw [mem_span_singleton]
      refine ⟨TrivSqZeroExt.inl r, ?_⟩
      rw [hx, ← hr, mul_comm, TrivSqZeroExt.inl_mul_inr]
      congr 1
      rw [Algebra.smul_def, mul_one]
      rfl
    · rw [span_singleton_le_iff_mem, TrivSqZeroExt.mem_kerIdeal_iff_inr, TrivSqZeroExt.snd_inr]
  have hJ_ne_top : J ≠ ⊤ := by
    intro htop
    have h1 : (1 : TrivSqZeroExt (ZMod 4) (ZMod 4 ⧸ K)) ∈ J := htop ▸ Submodule.mem_top
    rw [TrivSqZeroExt.mem_kerIdeal_iff_inr] at h1
    have hfst := congrArg TrivSqZeroExt.fst h1
    simp only [TrivSqZeroExt.fst_one, TrivSqZeroExt.fst_inr] at hfst
    exact (by decide : (1 : ZMod 4) ≠ 0) hfst
  have hJ_wp : IsWeaklyPrime J := by
    refine ⟨hJ_ne_top, fun {a b} hab hne ↦ ?_⟩
    rw [TrivSqZeroExt.mem_kerIdeal_iff_inr] at hab
    have hfst0 : a.fst * b.fst = 0 := by
      have h := congrArg TrivSqZeroExt.fst hab
      rwa [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inr] at h
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨haJ, hbJ⟩
    have hafst : a.fst ≠ 0 := by
      intro h0
      apply haJ
      rw [TrivSqZeroExt.mem_kerIdeal_iff_inr]
      exact TrivSqZeroExt.ext h0 rfl
    have hbfst : b.fst ≠ 0 := by
      intro h0
      apply hbJ
      rw [TrivSqZeroExt.mem_kerIdeal_iff_inr]
      exact TrivSqZeroExt.ext h0 rfl
    have ha2 : a.fst = 2 ∧ b.fst = 2 :=
      (by decide : ∀ x y : ZMod 4, x * y = 0 → x ≠ 0 → y ≠ 0 → x = 2 ∧ y = 2)
        a.fst b.fst hfst0 hafst hbfst
    have h2smul : ∀ m : ZMod 4 ⧸ K,
        (2 : ZMod 4) • m = 0 ∧ MulOpposite.op (2 : ZMod 4) • m = 0 := by
      intro m
      rw [op_smul_eq_smul]
      have hsmul : (2 : ZMod 4) • m = 0 := by
        rw [Algebra.smul_def]
        have hmk2 : (algebraMap (ZMod 4) (ZMod 4 ⧸ K) 2) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (subset_span rfl)
        rw [hmk2, zero_mul]
      exact ⟨hsmul, hsmul⟩
    apply hne
    refine TrivSqZeroExt.ext hfst0 ?_
    simp only [TrivSqZeroExt.snd_mul, ha2.1, ha2.2, (h2smul _).1, (h2smul _).2, add_zero,
      TrivSqZeroExt.snd_zero]
  have hP_fg : (Ideal.prod J (⊤ : Ideal ℤ)).FG := by
    have hP_span : Ideal.prod J (⊤ : Ideal ℤ) =
        span ({(TrivSqZeroExt.inr (1 : ZMod 4 ⧸ K), (1 : ℤ))} :
          Set (TrivSqZeroExt (ZMod 4) (ZMod 4 ⧸ K) × ℤ)) := by
      ext ⟨x, y⟩
      rw [mem_prod, hJ_span, mem_span_singleton, mem_span_singleton]
      exact ⟨fun ⟨⟨c, hc⟩, _⟩ ↦ ⟨(c, y), Prod.ext hc (one_mul y).symm⟩,
        fun ⟨⟨c, _⟩, hxy⟩ ↦ ⟨⟨c, congrArg Prod.fst hxy⟩, Submodule.mem_top⟩⟩
    rw [hP_span]
    exact Submodule.fg_span_singleton _
  have hI_ne_top :
      Ideal.prod (⊥ : Ideal (TrivSqZeroExt (ZMod 4) (ZMod 4 ⧸ K))) (⊤ : Ideal ℤ) ≠ ⊤ := by
    intro htop
    have hbot : (⊥ : Ideal (TrivSqZeroExt (ZMod 4) (ZMod 4 ⧸ K))) = ⊤ :=
      (prod_eq_top_iff.mp htop).1
    have h10 : (1 : TrivSqZeroExt (ZMod 4) (ZMod 4 ⧸ K)) = 0 :=
      (Submodule.mem_bot _).mp (hbot.symm ▸ Submodule.mem_top)
    exact (by decide : (1 : ZMod 4) ≠ 0) (congrArg TrivSqZeroExt.fst h10)
  have hJ2 : J ^ 2 = ⊥ := TrivSqZeroExt.kerIdeal_sq (ZMod 4) (ZMod 4 ⧸ K)
  have hInf_le :
      (⨅ n : ℕ, Ideal.prod J (⊤ : Ideal ℤ) ^ (n + 1)) ≤
        Ideal.prod (⊥ : Ideal (TrivSqZeroExt (ZMod 4) (ZMod 4 ⧸ K))) (⊤ : Ideal ℤ) *
          Ideal.prod J (⊤ : Ideal ℤ) := by
    calc
      (⨅ n : ℕ, Ideal.prod J (⊤ : Ideal ℤ) ^ (n + 1)) ≤ Ideal.prod J (⊤ : Ideal ℤ) ^ 2 :=
        iInf_le (fun n : ℕ ↦ Ideal.prod J (⊤ : Ideal ℤ) ^ (n + 1)) 1
      _ = Ideal.prod ⊥ ⊤ := by rw [prod_pow_succ _ _ 1, hJ2, Ideal.top_pow]
      _ = Ideal.prod (⊥ : Ideal (TrivSqZeroExt (ZMod 4) (ZMod 4 ⧸ K))) (⊤ : Ideal ℤ) *
            Ideal.prod J (⊤ : Ideal ℤ) := by
        rw [prod_mul_prod, bot_mul, top_mul]
  have hP_ip : IsIPrime (Ideal.prod J (⊤ : Ideal ℤ)) (Ideal.prod ⊥ ⊤) :=
    isIPrime_prod_top_of_isWeaklyPrime hJ_wp hInf_le
  have hIP_lt_P :
      Ideal.prod (⊥ : Ideal (TrivSqZeroExt (ZMod 4) (ZMod 4 ⧸ K))) (⊤ : Ideal ℤ) *
          Ideal.prod J (⊤ : Ideal ℤ) <
        Ideal.prod J (⊤ : Ideal ℤ) := by
    refine lt_of_le_of_ne mul_le_right fun heq ↦ ?_
    have hin :
        (TrivSqZeroExt.inr (Ideal.Quotient.mk K 1), (0 : ℤ)) ∈ Ideal.prod J (⊤ : Ideal ℤ) := by
      rw [mem_prod]
      exact ⟨by rw [TrivSqZeroExt.mem_kerIdeal_iff_inr, TrivSqZeroExt.snd_inr], Submodule.mem_top⟩
    rw [← heq, prod_mul_prod, bot_mul, top_mul, mem_prod, Submodule.mem_bot] at hin
    exact h1_quo_ne (congrArg TrivSqZeroExt.snd hin.1)
  have hIP_le_cube :
      Ideal.prod (⊥ : Ideal (TrivSqZeroExt (ZMod 4) (ZMod 4 ⧸ K))) (⊤ : Ideal ℤ) *
          Ideal.prod J (⊤ : Ideal ℤ) ≤
        Ideal.prod J (⊤ : Ideal ℤ) ^ 3 := by
    rw [prod_mul_prod, bot_mul, top_mul, prod_pow_succ _ _ 2, Ideal.top_pow]
    exact prod_mono bot_le le_rfl
  have hP_not_wp : ¬ IsWeaklyPrime (Ideal.prod J (⊤ : Ideal ℤ)) := by
    intro hwp
    let z : TrivSqZeroExt (ZMod 4) (ZMod 4 ⧸ K) × ℤ := (TrivSqZeroExt.inl (2 : ZMod 4), 1)
    have hz_mul : z * z ∈ Ideal.prod J (⊤ : Ideal ℤ) := by
      rw [mem_prod]
      refine ⟨?_, Submodule.mem_top⟩
      rw [TrivSqZeroExt.mem_kerIdeal_iff_inr]
      apply TrivSqZeroExt.ext
      · change (2 : ZMod 4) * 2 = 0
        decide
      · simp [z]
    have hz_ne : z * z ≠ 0 := fun h0 ↦ one_ne_zero (α := ℤ) (congrArg Prod.snd h0)
    have hzP : z ∈ Ideal.prod J (⊤ : Ideal ℤ) := (hwp.mem_or_mem hz_mul hz_ne).elim id id
    rw [mem_prod, TrivSqZeroExt.mem_kerIdeal_iff_inr] at hzP
    have h20 : (2 : ZMod 4) = 0 := congrArg TrivSqZeroExt.fst hzP.1
    exact absurd h20 (by decide)
  have hP_not_prime : ¬ (Ideal.prod J (⊤ : Ideal ℤ)).IsPrime :=
    fun hp ↦ hP_not_wp (isWeaklyPrime_of_isPrime hp)
  have hP2_ne_bot : Ideal.prod J (⊤ : Ideal ℤ) ^ 2 ≠ ⊥ := by
    rw [prod_pow_succ _ _ 1, hJ2, Ideal.top_pow]
    intro hbot
    have htop_bot : (⊤ : Ideal ℤ) = ⊥ := (prod_eq_bot_iff.mp hbot).2
    exact one_ne_zero (α := ℤ) ((Submodule.mem_bot _).mp (htop_bot ▸ Submodule.mem_top))
  exact ⟨hP_fg, hI_ne_top, hP_ip, hIP_lt_P, hIP_le_cube, hP_not_prime, hP_not_wp, hP2_ne_bot⟩

end Splitting

section Principal

variable {R : Type*} [CommRing R]

/-- For any element `a ∈ R` satisfying `(0 : a) ≤ (a)` and any ideal `I` with
`I * (a) ≤ (a) ^ 2`, the principal ideal `(a)` is `I`-prime if and only if `(a)` is prime. -/
theorem isIPrime_span_singleton_iff_isPrime_of_colon_le {a : R}
    (hcol : (⊥ : Ideal R).colon (span {a}) ≤ span {a}) {I : Ideal R}
    (hI : I * span {a} ≤ span {a} ^ 2) :
    IsIPrime (span {a}) I ↔ (span {a}).IsPrime := by
  refine ⟨fun hP ↦ ⟨hP.ne_top, fun {b c} hbc ↦ ?_⟩, fun hP ↦ isIPrime_of_isPrime hP I⟩
  by_cases hbcI : b * c ∈ I * span {a}
  · have h1 : (b + a) * c ∈ span {a} := by
      rw [add_mul]
      exact (span {a}).add_mem hbc ((span {a}).mul_mem_right c (subset_span rfl))
    by_cases h1I : (b + a) * c ∈ I * span {a}
    · have hacI : a * c ∈ I * span {a} := by
        have hsub := (I * span {a}).sub_mem h1I hbcI
        have heq : (b + a) * c - b * c = a * c := by ring
        exact heq ▸ hsub
      have hac2 : a * c ∈ span {a} ^ 2 := hI hacI
      rw [pow_two, span_singleton_mul_span_singleton, mem_span_singleton] at hac2
      rcases hac2 with ⟨z, hz⟩
      have hcz : c - z * a ∈ (⊥ : Ideal R).colon (span {a}) := by
        rw [Submodule.mem_colon_span_singleton, smul_eq_mul, Submodule.mem_bot]
        linear_combination hz
      have hc : c ∈ span {a} := by
        have hmem := hcol hcz
        have hza : z * a ∈ span {a} := (span {a}).mul_mem_left z (subset_span rfl)
        simpa using (span {a}).add_mem hmem hza
      exact Or.inr hc
    · rcases hP.mem_or_mem h1 h1I with hba | hc
      · exact Or.inl (by simpa using (span {a}).sub_mem hba (subset_span rfl))
      · exact Or.inr hc
  · exact hP.mem_or_mem hbc hbcI

/-- In a quasi-local ring `R`, for any `a ∈ R` and any ideal `I` satisfying `I * (a) ≤ (a) ^ 3`,
the principal ideal `(a)` is `I`-prime if and only if `(a)` is weakly prime (`0`-prime). -/
theorem isIPrime_span_singleton_iff_isWeaklyPrime_of_isLocalRing [IsLocalRing R] {a : R}
    {I : Ideal R} (hI : I * span {a} ≤ span {a} ^ 3) :
    IsIPrime (span {a}) I ↔ IsWeaklyPrime (span {a}) :=
  ⟨fun hP ↦ hP.isWeaklyPrime_of_connectedSpace_of_fg ⟨{a}, by simp⟩ hI,
    fun hwp ↦ hwp.isIPrime I⟩

private theorem isUnit_sub_of_isUnit_of_mem_maximalIdeal [IsLocalRing R] {u m : R}
    (hu : IsUnit u) (hm : m ∈ IsLocalRing.maximalIdeal R) : IsUnit (u - m) := by
  have hsum : IsUnit ((u - m) + m) := by simpa [sub_add_cancel] using hu
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hsum with h | hm_u
  · exact h
  · exact absurd hm_u ((IsLocalRing.mem_maximalIdeal m).mp hm)

/-- In a quasi-local ring `(R, m)`, for any nonzero non-unit `a ∈ R`, the principal ideal `(a)` is
`m`-prime if and only if `a` is irreducible. -/
theorem isIPrime_maximalIdeal_span_singleton_iff_irreducible [IsLocalRing R] {a : R}
    (ha_nu : ¬ IsUnit a) (ha_ne : a ≠ 0) :
    IsIPrime (span {a}) (IsLocalRing.maximalIdeal R) ↔ Irreducible a := by
  have hdiff : ∀ x y : R,
      x * y ∈ span {a} ∧ x * y ∉ IsLocalRing.maximalIdeal R * span {a} ↔
        ∃ u : Rˣ, x * y = (u : R) * a := by
    intro x y
    constructor
    · rintro ⟨hmem, hnot⟩
      rw [mem_span_singleton] at hmem
      rcases hmem with ⟨z, hz⟩
      have hzu : IsUnit z := by
        by_contra hnu
        apply hnot
        rw [hz, mul_comm a z]
        exact mul_mem_mul ((IsLocalRing.mem_maximalIdeal z).mpr hnu) (subset_span rfl)
      rcases hzu with ⟨u, rfl⟩
      exact ⟨u, by rw [hz, mul_comm]⟩
    · rintro ⟨u, hxy⟩
      refine ⟨mem_span_singleton.mpr ⟨(u : R), by rw [hxy, mul_comm]⟩, fun hmem ↦ ?_⟩
      have hle : IsLocalRing.maximalIdeal R * span {a} ≤
          Submodule.map (LinearMap.mulLeft R a) (IsLocalRing.maximalIdeal R) := by
        rw [mul_comm, Ideal.mul_le]
        intro r hr s hs
        rw [mem_span_singleton] at hr
        rcases hr with ⟨t, rfl⟩
        rw [Submodule.mem_map]
        refine ⟨t * s, (IsLocalRing.maximalIdeal R).mul_mem_left t hs, ?_⟩
        simp only [LinearMap.mulLeft_apply]
        ring
      rcases Submodule.mem_map.mp (hle hmem) with ⟨m, hm, hma⟩
      simp only [LinearMap.mulLeft_apply] at hma
      have hu_sub : ((u : R) - m) * a = 0 := by
        linear_combination -hxy - hma
      have hunit : IsUnit ((u : R) - m) := isUnit_sub_of_isUnit_of_mem_maximalIdeal u.isUnit hm
      exact ha_ne (hunit.mul_right_eq_zero.mp hu_sub)
  constructor
  · intro hP
    refine ⟨ha_nu, fun {x y} haxy ↦ ?_⟩
    have hmem : x * y ∈ span {a} ∧ x * y ∉ IsLocalRing.maximalIdeal R * span {a} :=
      (hdiff x y).mpr ⟨1, by simp [haxy]⟩
    rcases hP.mem_or_mem hmem.1 hmem.2 with hx | hy
    · rw [mem_span_singleton] at hx
      rcases hx with ⟨z, rfl⟩
      right
      have h1zy : (1 - z * y) * a = 0 := by
        linear_combination haxy
      by_contra hny
      have hzy : z * y ∈ IsLocalRing.maximalIdeal R :=
        (IsLocalRing.maximalIdeal R).mul_mem_left z ((IsLocalRing.mem_maximalIdeal y).mpr hny)
      have hunit : IsUnit (1 - z * y) := isUnit_sub_of_isUnit_of_mem_maximalIdeal isUnit_one hzy
      exact ha_ne (hunit.mul_right_eq_zero.mp h1zy)
    · rw [mem_span_singleton] at hy
      rcases hy with ⟨z, rfl⟩
      left
      have h1xz : (1 - x * z) * a = 0 := by
        linear_combination haxy
      by_contra hnx
      have hxz : x * z ∈ IsLocalRing.maximalIdeal R :=
        (IsLocalRing.maximalIdeal R).mul_mem_right z ((IsLocalRing.mem_maximalIdeal x).mpr hnx)
      have hunit : IsUnit (1 - x * z) := isUnit_sub_of_isUnit_of_mem_maximalIdeal isUnit_one hxz
      exact ha_ne (hunit.mul_right_eq_zero.mp h1xz)
  · intro hirr
    refine ⟨?_, fun {x y} hmem hnot ↦ ?_⟩
    · intro htop
      rw [span_singleton_eq_top] at htop
      exact ha_nu htop
    · rcases (hdiff x y).mp ⟨hmem, hnot⟩ with ⟨u, hxy⟩
      have ha_eq : a = ((u⁻¹ : Rˣ) * x) * y := by
        calc
          a = (u⁻¹ : Rˣ) * ((u : R) * a) := by simp [← mul_assoc]
          _ = (u⁻¹ : Rˣ) * (x * y) := by rw [hxy]
          _ = ((u⁻¹ : Rˣ) * x) * y := by ring
      rcases hirr.isUnit_or_isUnit ha_eq with hux | hy
      · right
        have hux' : IsUnit x := by
          have : x = (u : R) * ((u⁻¹ : Rˣ) * x) := by simp [← mul_assoc]
          rw [this]
          exact u.isUnit.mul hux
        rcases hux' with ⟨v, rfl⟩
        rw [mem_span_singleton]
        refine ⟨(v⁻¹ : Rˣ) * (u : R), ?_⟩
        calc
          y = (v⁻¹ : Rˣ) * ((v : R) * y) := by simp [← mul_assoc]
          _ = (v⁻¹ : Rˣ) * ((u : R) * a) := by rw [hxy]
          _ = a * ((v⁻¹ : Rˣ) * (u : R)) := by ring
      · left
        rcases hy with ⟨v, rfl⟩
        rw [mem_span_singleton]
        refine ⟨(v⁻¹ : Rˣ) * (u : R), ?_⟩
        calc
          x = (v⁻¹ : Rˣ) * (x * (v : R)) := by rw [mul_comm x (v : R), ← mul_assoc]; simp
          _ = (v⁻¹ : Rˣ) * ((u : R) * a) := by rw [hxy]
          _ = a * ((v⁻¹ : Rˣ) * (u : R)) := by ring

/-- Associate-irreducibility formulation in a quasi-local ring `(R, m)`: for any nonzero non-unit
`a ∈ R`, `(a)` is `m`-prime if and only if every factorization `a = x * y` satisfies `x ∈ (a)` or
`y ∈ (a)`. -/
theorem isIPrime_maximalIdeal_span_singleton_iff_forall_mul_mem [IsLocalRing R] {a : R}
    (ha_nu : ¬ IsUnit a) (ha_ne : a ≠ 0) :
    IsIPrime (span {a}) (IsLocalRing.maximalIdeal R) ↔
      ∀ x y : R, a = x * y → x ∈ span {a} ∨ y ∈ span {a} := by
  rw [isIPrime_maximalIdeal_span_singleton_iff_irreducible ha_nu ha_ne]
  constructor
  · intro hirr x y hxy
    rcases hirr.isUnit_or_isUnit hxy with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · right
      rw [mem_span_singleton]
      exact ⟨(u⁻¹ : Rˣ), by rw [hxy, mul_comm (u : R) y, mul_assoc]; simp⟩
    · left
      rw [mem_span_singleton]
      exact ⟨(u⁻¹ : Rˣ), by rw [hxy, mul_assoc]; simp⟩
  · intro hmem
    refine ⟨ha_nu, fun {x y} hxy ↦ ?_⟩
    rcases hmem x y hxy with hx | hy
    · right
      rw [mem_span_singleton] at hx
      rcases hx with ⟨z, rfl⟩
      have h1zy : (1 - z * y) * a = 0 := by linear_combination hxy
      by_contra hny
      have hzy : z * y ∈ IsLocalRing.maximalIdeal R :=
        (IsLocalRing.maximalIdeal R).mul_mem_left z ((IsLocalRing.mem_maximalIdeal y).mpr hny)
      have hunit : IsUnit (1 - z * y) := isUnit_sub_of_isUnit_of_mem_maximalIdeal isUnit_one hzy
      exact ha_ne (hunit.mul_right_eq_zero.mp h1zy)
    · left
      rw [mem_span_singleton] at hy
      rcases hy with ⟨z, rfl⟩
      have h1xz : (1 - x * z) * a = 0 := by linear_combination hxy
      by_contra hnx
      have hxz : x * z ∈ IsLocalRing.maximalIdeal R :=
        (IsLocalRing.maximalIdeal R).mul_mem_right z ((IsLocalRing.mem_maximalIdeal x).mpr hnx)
      have hunit : IsUnit (1 - x * z) := isUnit_sub_of_isUnit_of_mem_maximalIdeal isUnit_one hxz
      exact ha_ne (hunit.mul_right_eq_zero.mp h1xz)

/-- Counterexample at `a = 0` in the non-field quasi-local ring `ZMod (2 ^ 2)` (`ℤ/4ℤ`): the
maximal ideal `m` is nonzero and proper, `0` is a non-unit, and `(0)` is `m`-prime, yet `0` is
neither `Irreducible` nor associate-irreducible (`0 = 2 * 2` with `2 ∉ (0)`). -/
theorem isIPrime_maximalIdeal_span_zero_zmod4_counterexample :
    IsLocalRing.maximalIdeal (ZMod (2 ^ 2)) ≠ ⊥ ∧
      IsLocalRing.maximalIdeal (ZMod (2 ^ 2)) ≠ ⊤ ∧
      ¬ IsUnit (0 : ZMod (2 ^ 2)) ∧
      IsIPrime (span ({(0 : ZMod (2 ^ 2))} : Set (ZMod (2 ^ 2))))
        (IsLocalRing.maximalIdeal (ZMod (2 ^ 2))) ∧
      ¬ Irreducible (0 : ZMod (2 ^ 2)) ∧
      ∃ x y : ZMod (2 ^ 2),
        (0 : ZMod (2 ^ 2)) = x * y ∧
          x ∉ span ({(0 : ZMod (2 ^ 2))} : Set (ZMod (2 ^ 2))) ∧
          y ∉ span ({(0 : ZMod (2 ^ 2))} : Set (ZMod (2 ^ 2))) := by
  refine ⟨?_, (IsLocalRing.maximalIdeal.isMaximal (ZMod (2 ^ 2))).ne_top, not_isUnit_zero, ?_,
    not_irreducible_zero, 2, 2, by decide, ?_, ?_⟩
  · intro hbot
    have h2 : (2 : ZMod (2 ^ 2)) ∈ IsLocalRing.maximalIdeal (ZMod (2 ^ 2)) := by
      rw [IsLocalRing.mem_maximalIdeal]
      intro hu
      rcases isUnit_iff_exists_inv.mp hu with ⟨c, hc⟩
      exact (by decide : ∀ c : ZMod 4, (2 : ZMod 4) * c ≠ 1) c hc
    rw [hbot, Submodule.mem_bot] at h2
    exact absurd h2 (by decide)
  · have hbot : span ({(0 : ZMod (2 ^ 2))} : Set (ZMod (2 ^ 2))) = ⊥ :=
      span_singleton_eq_bot.mpr rfl
    rw [hbot]
    exact isIPrime_of_mul_eq bot_ne_top (mul_bot _)
  · rw [span_singleton_eq_bot.mpr rfl, Submodule.mem_bot]
    decide
  · rw [span_singleton_eq_bot.mpr rfl, Submodule.mem_bot]
    decide

end Principal

end

end Papers.arxiv_1701_06194
