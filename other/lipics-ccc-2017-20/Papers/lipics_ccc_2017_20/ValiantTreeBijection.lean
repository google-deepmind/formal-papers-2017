module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Bringmann, Christian Ikenmeyer, Jeroen
   Zuiddam, "On Algebraic Branching Programs of Small Width", lipics-ccc-2017-20, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2017.20. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2017_20.ValiantVNP
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reverse Inclusion of Valiant's Characterization (`VNP ⊆ VNP_e`)

This module completes Theorem 4.1 (`VNPe F = VNP F` over every field `F`, including
characteristic `2`) from Bringmann, Ikenmeyer, and Zuiddam (LIPIcs CCC 2017,
doi:10.4230/LIPIcs.CCC.2017.20) on standard Lean axioms, by expressing any polynomial computed by
a polynomial-size, polynomially degree-bounded arithmetic circuit as a polynomial-size Boolean sum
of a polynomial-size arithmetic formula using a canonical pre-order binary parse-tree encoding.
-/

public section

namespace Papers.lipics_ccc_2017_20

open PaperLib Cslib Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

universe u

section ParseTreeEncoding

/-! ### 1. Program Homogenization and Linearized Degree Expansion -/

/-- Polynomial computed at wire `w` of arithmetic program `p`. -/
@[expose] noncomputable def wirePoly {F : Type*} [CommSemiring F] {n s : ℕ}
    (p : Program (arithSignature F) n s) (w : Wire n s) : MvPolynomial (Fin n) F :=
  p.trace (arithInterpretationWith F C) X w

lemma wirePoly_input {F : Type*} [CommSemiring F] {n s : ℕ}
    (p : Program (arithSignature F) n s) (i : Fin n) :
    wirePoly p (.input i) = X i := rfl

private lemma wirePoly_gate_castSucc {F : Type*} [CommSemiring F] {n k : ℕ}
    (p : Program (arithSignature F) n k) (line : Line (arithSignature F) n k) (w : Wire n k) :
    wirePoly (p.gate line) w.castSucc = wirePoly p w := by
  simp [wirePoly]

private lemma wirePoly_gate_last {F : Type*} [CommSemiring F] {n k : ℕ}
    (p : Program (arithSignature F) n k) (line : Line (arithSignature F) n k) :
    wirePoly (p.gate line) (.gate (Fin.last k)) =
      match line with
      | ⟨.add, ws⟩ => wirePoly p (ws 0) + wirePoly p (ws 1)
      | ⟨.mul, ws⟩ => wirePoly p (ws 0) * wirePoly p (ws 1)
      | ⟨.const c, _⟩ => C c := by
  rcases line with ⟨op, ws⟩
  change (p.gate ⟨op, ws⟩).eval (arithInterpretationWith F C) X (Fin.last k) = _
  rw [Program.eval_gate_last, Line.eval]
  cases op <;> rfl

/-- Degree-`d` homogeneous component of the polynomial computed at wire `w` of `p`. -/
@[expose] noncomputable def HComp {F : Type*} [CommSemiring F] {n s : ℕ}
    (p : Program (arithSignature F) n s) (d : ℕ) (w : Wire n s) : MvPolynomial (Fin n) F :=
  MvPolynomial.homogeneousComponent d (wirePoly p w)

lemma HComp_zero {F : Type*} [CommSemiring F] {n s : ℕ}
    (p : Program (arithSignature F) n s) (w : Wire n s) :
    HComp p 0 w = C ((wirePoly p w).coeff 0) := by
  ext m
  rw [HComp, MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_C]
  by_cases hm0 : m = 0
  · subst hm0; simp
  · have hdeg : m.degree ≠ 0 := by
      intro hm; apply hm0; ext x
      by_contra hx
      have hpos : 0 < m x := Nat.pos_of_ne_zero hx
      have hle : m x ≤ m.sum fun _ e ↦ e :=
        Finset.single_le_sum (f := fun y ↦ m y) (fun _ _ ↦ Nat.zero_le _)
          (Finsupp.mem_support_iff.mpr hx)
      change m.sum (fun _ e ↦ e) = 0 at hm
      omega
    have hmne : (0 : Fin n →₀ ℕ) ≠ m := Ne.symm hm0
    simp only [hdeg, ↓reduceIte, hmne]

lemma HComp_one {F : Type*} [CommSemiring F] {n s : ℕ}
    (p : Program (arithSignature F) n s) (w : Wire n s) :
    HComp p 1 w = ∑ i : Fin n, C ((wirePoly p w).coeff (Finsupp.single i 1)) * X i := by
  ext m
  rw [HComp, MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
  by_cases hm : m.degree = 1
  · simp only [hm, ↓reduceIte]
    change m.sum (fun _ e ↦ e) = 1 at hm
    have hsupp : m.support.card = 1 := by
      have hpos : 0 < m.support.card := by
        by_contra h0
        have hemp : m.support = ∅ := Finset.card_eq_zero.mp (by omega)
        rw [Finsupp.sum, hemp, Finset.sum_empty] at hm; omega
      by_contra hne
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < m.support.card)
      have hx1 : 1 ≤ m x := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
      have hy1 : 1 ≤ m y := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hy)
      have hge : m x + m y ≤ m.sum (fun _ e ↦ e) := by
        rw [Finsupp.sum]
        calc m x + m y = ∑ z ∈ ({x, y} : Finset (Fin n)), m z := by rw [Finset.sum_pair hxy]
          _ ≤ ∑ z ∈ m.support, m z := Finset.sum_le_sum_of_subset
              (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy))
      omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hsupp
    have hmx : m x = 1 := by rw [Finsupp.sum, hx, Finset.sum_singleton] at hm; exact hm
    have hm_eq : m = Finsupp.single x 1 := by
      ext y; by_cases hy : y = x
      · subst hy; simp [hmx]
      · rw [Finsupp.single_eq_of_ne hy]
        exact Finsupp.notMem_support_iff.mp (by rw [hx]; simp [hy])
    subst hm_eq
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hyx
      have hne : Finsupp.single x (1 : ℕ) ≠ Finsupp.single y 1 := by
        intro h; have := congrArg (fun f : Fin n →₀ ℕ ↦ f y) h
        simp [Finsupp.single_eq_of_ne hyx] at this
      simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ x) h
  · simp only [hm, ↓reduceIte]
    symm; refine Finset.sum_eq_zero fun i _ ↦ ?_
    split_ifs with hi
    · subst hi; simp at hm
    · simp

private lemma homogeneousComponent_mul {F : Type*} [CommSemiring F] {σ : Type*}
    (p q : MvPolynomial σ F) (d : ℕ) :
    MvPolynomial.homogeneousComponent d (p * q) =
      ∑ d₁ ∈ Finset.range (d + 1),
        MvPolynomial.homogeneousComponent d₁ p * MvPolynomial.homogeneousComponent (d - d₁) q := by
  classical
  ext m
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_sum, MvPolynomial.coeff_mul]
  simp_rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_homogeneousComponent]
  by_cases hm : m.degree = d
  · simp only [hm, ↓reduceIte]
    have hsum : ∀ ab ∈ Finset.antidiagonal m, ab.1.degree + ab.2.degree = d := by
      intro ab hab; rw [Finset.mem_antidiagonal] at hab
      change ab.1.sum (fun _ e ↦ e) + ab.2.sum (fun _ e ↦ e) = d
      rw [← Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), hab]
      exact hm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_
    have hdeg := hsum ab hab
    have hlt : ab.1.degree < d + 1 := by omega
    rw [Finset.sum_eq_single ab.1.degree]
    · have h2 : ab.2.degree = d - ab.1.degree := by omega
      simp [h2]
    · intro d₁ _ hd₁
      have h1 : ¬ ab.1.degree = d₁ := fun h ↦ hd₁ h.symm
      simp [h1]
    · intro hnot; exact absurd (Finset.mem_range.mpr hlt) hnot
  · simp only [hm, ↓reduceIte]
    symm; refine Finset.sum_eq_zero fun d₁ hd₁ ↦ Finset.sum_eq_zero fun ab hab ↦ ?_
    rw [Finset.mem_antidiagonal] at hab
    rw [Finset.mem_range] at hd₁
    split_ifs with h1 h2
    · exfalso; apply hm
      change m.sum (fun _ e ↦ e) = d
      rw [← hab, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
      change ab.1.degree + ab.2.degree = d; omega
    · simp
    · simp
    · simp

/-- Coefficient table `mulCoeff p w d g d₁` expressing `HComp p d w` (`d ≥ 2`) as a linear
combination of `HComp p d₁ (u_g) * HComp p (d - d₁) (v_g)` (`1 ≤ d₁ < d`) over multiplication
gates `g`. -/
@[expose] noncomputable def mulCoeff {F : Type*} [CommSemiring F] {n : ℕ} :
    ∀ {s : ℕ} (_p : Program (arithSignature F) n s),
      Wire n s → ℕ → Fin s → ℕ → F
  | 0, .empty, _, _, g, _ => Fin.elim0 g
  | _k + 1, .gate p line, w, d, g, d₁ =>
    Wire.lastCases
      (match line with
      | ⟨.const _, _⟩ => 0
      | ⟨.add, ws⟩ =>
        Fin.lastCases 0 (fun j ↦ mulCoeff p (ws 0) d j d₁ + mulCoeff p (ws 1) d j d₁) g
      | ⟨.mul, ws⟩ =>
        let c0 := (wirePoly p (ws 0)).coeff 0
        let c1 := (wirePoly p (ws 1)).coeff 0
        Fin.lastCases
          (if 1 ≤ d₁ ∧ d₁ < d then 1 else 0)
          (fun j ↦ c0 * mulCoeff p (ws 1) d j d₁ +
            c1 * mulCoeff p (ws 0) d j d₁) g)
      (fun w' ↦
        Fin.lastCases 0 (fun j ↦ mulCoeff p w' d j d₁) g)
      w

private lemma mulCoeff_castSucc {F : Type*} [CommSemiring F] {n k : ℕ}
    (p : Program (arithSignature F) n k) (line : Line (arithSignature F) n k)
    (w : Wire n k) (d : ℕ) (g : Fin (k + 1)) (d₁ : ℕ) :
    mulCoeff (p.gate line) w.castSucc d g d₁ =
      Fin.lastCases 0 (fun j ↦ mulCoeff p w d j d₁) g := by
  cases w with
  | input i => rfl
  | gate j =>
    conv_lhs => unfold mulCoeff
    simp [Wire.castSucc, Wire.lastCases, Fin.lastCases_castSucc]

/-- Left and right wire inputs of gate `g` in `p` (defined cleanly using `Fin.lastCases`). -/
@[expose] def mulWirePair {F : Type*} {n : ℕ} :
    ∀ {s : ℕ} (_p : Program (arithSignature F) n s), Fin s → Wire n s × Wire n s
  | 0, .empty, g => Fin.elim0 g
  | k + 1, .gate _p line, g =>
    Fin.lastCases
      (match line with
      | ⟨.mul, ws⟩ => ((ws 0).castSucc, (ws 1).castSucc)
      | _ => (.gate (Fin.last k), .gate (Fin.last k)))
      (fun j ↦ let uv := mulWirePair _p j; (uv.1.castSucc, uv.2.castSucc))
      g

private lemma HComp_eq_sum_mulCoeff {F : Type*} [CommSemiring F] {n : ℕ} :
    ∀ {s : ℕ} (p : Program (arithSignature F) n s) (d : ℕ), 2 ≤ d → ∀ (w : Wire n s),
      HComp p d w =
        ∑ g : Fin s, ∑ d₁ ∈ Finset.Icc 1 (d - 1),
          C (mulCoeff p w d g d₁) *
            (HComp p d₁ (mulWirePair p g).1 * HComp p (d - d₁) (mulWirePair p g).2) := by
  intro s p
  induction p with
  | empty =>
    intro d _hd w
    cases w with
    | input i =>
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      ext m
      rw [HComp, wirePoly_input, MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_X]
      simp only [AddMonoidAlgebra.coeff_zero]
      split_ifs with hm h1
      · rw [← h1] at hm; simp at hm; omega
      · rfl
      · rfl
    | gate j => exact Fin.elim0 j
  | gate p line ih =>
    intro d hd w
    have hcast_eq : ∀ (w' : Wire n _) (d' : ℕ),
        HComp (p.gate line) d' w'.castSucc = HComp p d' w' := fun w' d' ↦ by
      simp only [HComp, wirePoly_gate_castSucc]
    have hmw : ∀ g : Fin _,
        mulWirePair (p.gate line) g.castSucc =
          ((mulWirePair p g).1.castSucc, (mulWirePair p g).2.castSucc) := fun g ↦ by
      rcases line with ⟨op, ws⟩
      cases op <;> simp [mulWirePair, Fin.lastCases_castSucc]
    have hsum_cast : ∀ w' : Wire n _,
        (∑ g : Fin (_ + 1), ∑ d₁ ∈ Finset.Icc 1 (d - 1),
          C (Fin.lastCases 0 (fun j ↦ mulCoeff p w' d j d₁) g) *
            (HComp (p.gate line) d₁ (mulWirePair (p.gate line) g).1 *
              HComp (p.gate line) (d - d₁) (mulWirePair (p.gate line) g).2)) =
        ∑ g : Fin _, ∑ d₁ ∈ Finset.Icc 1 (d - 1),
          C (mulCoeff p w' d g d₁) *
            (HComp p d₁ (mulWirePair p g).1 * HComp p (d - d₁) (mulWirePair p g).2) := by
      intro w'
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.lastCases_last, map_zero, zero_mul, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun d₁ _ ↦ ?_
      simp [hmw, hcast_eq, Fin.lastCases_castSucc]
    cases w using Wire.lastCases with
    | castSucc w' =>
      rw [hcast_eq w' d, ih d hd w']
      simp_rw [mulCoeff_castSucc]
      exact (hsum_cast w').symm
    | last =>
      rcases line with ⟨op, ws⟩
      cases op with
      | const c =>
        have hcoeff0 : ∀ g d₁, mulCoeff (p.gate ⟨.const c, ws⟩) (.gate (Fin.last _)) d g d₁ = 0 :=
          fun _ _ ↦ by simp [mulCoeff, Wire.lastCases]
        simp_rw [hcoeff0, map_zero, zero_mul, Finset.sum_const_zero]
        ext m
        rw [HComp, wirePoly_gate_last, MvPolynomial.coeff_homogeneousComponent,
          MvPolynomial.coeff_C]
        simp only [AddMonoidAlgebra.coeff_zero]
        split_ifs with hm h0
        · subst h0; simp at hm; omega
        · rfl
        · rfl
      | add =>
        have hcoeff_add : ∀ g d₁,
            mulCoeff (p.gate ⟨.add, ws⟩) (.gate (Fin.last _)) d g d₁ =
              Fin.lastCases 0 (fun j ↦ mulCoeff p (ws 0) d j d₁) g +
                Fin.lastCases 0 (fun j ↦ mulCoeff p (ws 1) d j d₁) g := fun g d₁ ↦ by
          simp only [mulCoeff, Wire.lastCases, Fin.lastCases_last]
          cases g using Fin.lastCases <;> simp
        have hadd : HComp (p.gate ⟨.add, ws⟩) d (.gate (Fin.last _)) =
            HComp p d (ws 0) + HComp p d (ws 1) := by
          simp only [HComp, wirePoly_gate_last, map_add]
        rw [hadd, ih d hd (ws 0), ih d hd (ws 1)]
        simp_rw [hcoeff_add, map_add, add_mul, Finset.sum_add_distrib]
        rw [hsum_cast (ws 0), hsum_cast (ws 1)]
      | mul =>
        let u := ws 0
        let v := ws 1
        have hcoeff_mul : ∀ g d₁,
            mulCoeff (p.gate ⟨.mul, ws⟩) (.gate (Fin.last _)) d g d₁ =
              Fin.lastCases (if 1 ≤ d₁ ∧ d₁ < d then 1 else 0)
                (fun j ↦ (wirePoly p u).coeff 0 * mulCoeff p v d j d₁ +
                  (wirePoly p v).coeff 0 * mulCoeff p u d j d₁) g := fun g d₁ ↦ by
          cases g using Fin.lastCases <;> simp [mulCoeff, Wire.lastCases, u, v]
        have hmul_comp : HComp (p.gate ⟨.mul, ws⟩) d (.gate (Fin.last _)) =
            C ((wirePoly p u).coeff 0) * HComp p d v +
              C ((wirePoly p v).coeff 0) * HComp p d u +
              ∑ d₁ ∈ Finset.Icc 1 (d - 1), HComp p d₁ u * HComp p (d - d₁) v := by
          rw [HComp, wirePoly_gate_last, homogeneousComponent_mul]
          rw [Finset.sum_range_succ, Nat.sub_self]
          conv_lhs =>
            arg 1; arg 1
            rw [show Finset.range d = Finset.range ((d - 1) + 1) from by congr 1; omega]
          rw [Finset.sum_range_succ']
          simp only [Nat.sub_zero]
          have h0u : MvPolynomial.homogeneousComponent 0 (wirePoly p u) =
              C ((wirePoly p u).coeff 0) := HComp_zero p u
          have h0v : MvPolynomial.homogeneousComponent 0 (wirePoly p v) =
              C ((wirePoly p v).coeff 0) := HComp_zero p v
          rw [h0u, h0v]
          have hmid : (∑ x ∈ Finset.range (d - 1),
              MvPolynomial.homogeneousComponent (x + 1) (wirePoly p u) *
                MvPolynomial.homogeneousComponent (d - (x + 1)) (wirePoly p v)) =
              ∑ d₁ ∈ Finset.Icc 1 (d - 1), HComp p d₁ u * HComp p (d - d₁) v := by
            refine Finset.sum_bij (fun x _ ↦ x + 1)
              (fun x hx ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hx; omega⟩)
              (fun _ _ _ _ h ↦ by omega)
              (fun d₁ hd₁ ↦ ⟨d₁ - 1, Finset.mem_range.mpr (by
                rw [Finset.mem_Icc] at hd₁; omega), by rw [Finset.mem_Icc] at hd₁; omega⟩)
              (fun _ _ ↦ rfl)
          rw [hmid]
          change _ + C ((wirePoly p u).coeff 0) * HComp p d v +
            HComp p d u * C ((wirePoly p v).coeff 0) = _
          ring
        simp_rw [hcoeff_mul]
        rw [hmul_comp, ih d hd v, ih d hd u, Fin.sum_univ_castSucc]
        have hlast_term : (∑ d₁ ∈ Finset.Icc 1 (d - 1),
            C (if 1 ≤ d₁ ∧ d₁ < d then (1 : F) else 0) *
              (HComp (p.gate ⟨.mul, ws⟩) d₁
                  (mulWirePair (p.gate ⟨.mul, ws⟩) (Fin.last _)).1 *
                HComp (p.gate ⟨.mul, ws⟩) (d - d₁)
                  (mulWirePair (p.gate ⟨.mul, ws⟩) (Fin.last _)).2)) =
            ∑ d₁ ∈ Finset.Icc 1 (d - 1), HComp p d₁ u * HComp p (d - d₁) v := by
          refine Finset.sum_congr rfl fun d₁ hd₁ ↦ ?_
          rw [Finset.mem_Icc] at hd₁
          have h1d : 1 ≤ d₁ ∧ d₁ < d := ⟨hd₁.1, by omega⟩
          simp only [h1d, and_self, ↓reduceIte, map_one, one_mul, mulWirePair,
            Fin.lastCases_last, hcast_eq]
          rfl
        simp_rw [Fin.lastCases_last]
        rw [hlast_term]
        congr 1
        simp_rw [Fin.lastCases_castSucc, map_add, map_mul, add_mul, mul_assoc]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
        simp only [mulWirePair, Fin.lastCases_castSucc, hcast_eq]

/-! ### 2. Pre-Order Binary Parse Tree Formula Encoding -/

/-- Boolean variable index for pre-order binary parse trees over `M` slots, `W` wires,
degrees `< D`, and `S` multiplication gates. -/
inductive TreeBit (M W D S : ℕ) : Type
  | used (p : Fin M)
  | wire (p : Fin M) (w : Fin W)
  | deg (p : Fin M) (d : Fin D)
  | mul (p : Fin M) (g : Fin S) (d₁ : Fin D)
  deriving DecidableEq

/-- Canonical equivalence between `TreeBit M W D S` and a nested sum of finite index types. -/
@[expose] def treeBitEquiv (M W D S : ℕ) :
    (Fin M ⊕ (Fin M × Fin W) ⊕ (Fin M × Fin D) ⊕ (Fin M × Fin S × Fin D)) ≃ TreeBit M W D S where
  toFun := fun
    | .inl p => .used p
    | .inr (.inl (p, w)) => .wire p w
    | .inr (.inr (.inl (p, d))) => .deg p d
    | .inr (.inr (.inr (p, g, d₁))) => .mul p g d₁
  invFun := fun
    | .used p => .inl p
    | .wire p w => .inr (.inl (p, w))
    | .deg p d => .inr (.inr (.inl (p, d)))
    | .mul p g d₁ => .inr (.inr (.inr (p, g, d₁)))
  left_inv := fun x ↦ by rcases x with p | ⟨p, w⟩ | ⟨p, d⟩ | ⟨p, g, d₁⟩ <;> rfl
  right_inv := fun x ↦ by cases x <;> rfl

instance instFintypeTreeBit (M W D S : ℕ) : Fintype (TreeBit M W D S) :=
  Fintype.ofEquiv _ (treeBitEquiv M W D S)

lemma card_treeBit_le (M W D S : ℕ) :
    Fintype.card (TreeBit M W D S) = M + M * W + M * D + M * S * D := by
  rw [← Fintype.card_congr (treeBitEquiv M W D S)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- Algebraic formula representing `1 - φ`. -/
@[expose] def subOneFormula {F σ : Type*} [CommRing F] (φ : AlgebraicFormula F σ) :
    AlgebraicFormula F σ :=
  .add (.const 1) (.mul (.const (-1)) φ)

lemma toMvPolynomial_subOneFormula {F σ : Type*} [CommRing F]
    (φ : AlgebraicFormula F σ) :
    (subOneFormula φ).toMvPolynomial = 1 - φ.toMvPolynomial := by
  simp [subOneFormula, sub_eq_add_neg]

lemma leafSize_subOneFormula {F σ : Type*} [CommRing F]
    (φ : AlgebraicFormula F σ) :
    (subOneFormula φ).leafSize = 2 + φ.leafSize := by
  rw [subOneFormula, AlgebraicFormula.leafSize_add, AlgebraicFormula.leafSize_mul,
    AlgebraicFormula.leafSize_const, AlgebraicFormula.leafSize_const]
  omega

/-- Algebraic formula representing Boolean implication `a → b` as `1 - a * (1 - b)`. -/
@[expose] def impFormula {F σ : Type*} [CommRing F]
    (a b : AlgebraicFormula F σ) : AlgebraicFormula F σ :=
  subOneFormula (a.mul (subOneFormula b))

lemma toMvPolynomial_impFormula {F σ : Type*} [CommRing F]
    (a b : AlgebraicFormula F σ) :
    (impFormula a b).toMvPolynomial = 1 - a.toMvPolynomial * (1 - b.toMvPolynomial) := by
  simp [impFormula, toMvPolynomial_subOneFormula]

/-- Algebraic formula representing `1 - a * b` (Boolean implication `a → ¬b`). -/
@[expose] def impNotFormula {F σ : Type*} [CommRing F]
    (a b : AlgebraicFormula F σ) : AlgebraicFormula F σ :=
  subOneFormula (a.mul b)

lemma toMvPolynomial_impNotFormula {F σ : Type*} [CommRing F]
    (a b : AlgebraicFormula F σ) :
    (impNotFormula a b).toMvPolynomial = 1 - a.toMvPolynomial * b.toMvPolynomial := by
  simp [impNotFormula, toMvPolynomial_subOneFormula]

/-- Product of a `Fin k`-indexed family of algebraic formulas. -/
@[expose] def prodFinFormula {F σ : Type*} [One F] :
    {k : ℕ} → (Fin k → AlgebraicFormula F σ) → AlgebraicFormula F σ
  | 0, _ => .const 1
  | 1, Q => Q 0
  | k + 2, Q => (prodFinFormula (fun i : Fin (k + 1) ↦ Q i.castSucc)).mul (Q (Fin.last (k + 1)))

lemma toMvPolynomial_prodFinFormula {F σ : Type*} [CommSemiring F] :
    ∀ {k : ℕ} (Q : Fin k → AlgebraicFormula F σ),
      (prodFinFormula Q).toMvPolynomial = ∏ i : Fin k, (Q i).toMvPolynomial
  | 0, _ => by simp [prodFinFormula]
  | 1, Q => by simp [prodFinFormula]
  | k + 2, Q => by
    change ((prodFinFormula (fun i : Fin (k + 1) ↦ Q i.castSucc)).mul
      (Q (Fin.last (k + 1)))).toMvPolynomial = _
    rw [AlgebraicFormula.toMvPolynomial_mul,
      toMvPolynomial_prodFinFormula (fun i : Fin (k + 1) ↦ Q i.castSucc)]
    conv_rhs => rw [Fin.prod_univ_castSucc]

lemma leafSize_prodFinFormula_le {F σ : Type*} [One F] :
    ∀ {k s : ℕ} (Q : Fin k → AlgebraicFormula F σ),
      (∀ i, (Q i).leafSize ≤ s) → (prodFinFormula Q).leafSize ≤ max 1 (k * s)
  | 0, _, _, _ => by simp [prodFinFormula]
  | 1, s, Q, hQ => by simp only [prodFinFormula, one_mul, le_max_iff]; exact Or.inr (hQ 0)
  | k + 2, s, Q, hQ => by
    have ih := leafSize_prodFinFormula_le (fun i : Fin (k + 1) ↦ Q i.castSucc) (fun i ↦ hQ _)
    change (prodFinFormula (fun i : Fin (k + 1) ↦ Q i.castSucc)).leafSize +
      (Q (Fin.last (k + 1))).leafSize ≤ max 1 ((k + 2) * s)
    have h1 : 1 ≤ (Q (Fin.last (k + 1))).leafSize := AlgebraicFormula.one_le_leafSize _
    have hlast := hQ (Fin.last (k + 1))
    have hpos : 1 ≤ s := h1.trans hlast
    have hk1 : 1 ≤ (k + 1) * s := Nat.mul_pos (Nat.succ_pos k) hpos
    rw [max_eq_right hk1] at ih
    exact le_max_of_le_right (by
      calc _ ≤ (k + 1) * s + s := Nat.add_le_add ih hlast
        _ = (k + 2) * s := by ring)

/-- Product of a `Fintype α`-indexed family of algebraic formulas. -/
@[expose] noncomputable def prodFintypeFormula {F σ α : Type*} [One F] [Fintype α]
    (Q : α → AlgebraicFormula F σ) : AlgebraicFormula F σ :=
  prodFinFormula (Q ∘ (Fintype.equivFin α).symm)

lemma toMvPolynomial_prodFintypeFormula {F σ α : Type*} [CommSemiring F] [Fintype α]
    (Q : α → AlgebraicFormula F σ) :
    (prodFintypeFormula Q).toMvPolynomial = ∏ a : α, (Q a).toMvPolynomial := by
  rw [prodFintypeFormula, toMvPolynomial_prodFinFormula]
  exact Fintype.prod_equiv (Fintype.equivFin α).symm _ (fun a ↦ (Q a).toMvPolynomial)
    fun _ ↦ rfl

lemma leafSize_prodFintypeFormula_le {F σ α : Type*} [One F] [Fintype α] {s : ℕ}
    (Q : α → AlgebraicFormula F σ) (hQ : ∀ a, (Q a).leafSize ≤ s) :
    (prodFintypeFormula Q).leafSize ≤ max 1 (Fintype.card α * s) :=
  leafSize_prodFinFormula_le _ fun _ ↦ hQ _

/-- Sum of a `Fintype α`-indexed family of algebraic formulas. -/
@[expose] noncomputable def sumFintypeFormula {F σ α : Type*} [Zero F] [Fintype α]
    (Q : α → AlgebraicFormula F σ) : AlgebraicFormula F σ :=
  AlgebraicFormula.sumFin (Q ∘ (Fintype.equivFin α).symm)

lemma toMvPolynomial_sumFintypeFormula {F σ α : Type*} [CommSemiring F] [Fintype α]
    (Q : α → AlgebraicFormula F σ) :
    (sumFintypeFormula Q).toMvPolynomial = ∑ a : α, (Q a).toMvPolynomial := by
  rw [sumFintypeFormula, AlgebraicFormula.toMvPolynomial_sumFin]
  exact Fintype.sum_equiv (Fintype.equivFin α).symm _ (fun a ↦ (Q a).toMvPolynomial)
    fun _ ↦ rfl

lemma leafSize_sumFintypeFormula_le {F σ α : Type*} [Zero F] [Fintype α] {s : ℕ}
    (_h1 : 1 ≤ s) (Q : α → AlgebraicFormula F σ) (hQ : ∀ a, (Q a).leafSize ≤ s) :
    (sumFintypeFormula Q).leafSize ≤ max 1 (Fintype.card α * s) :=
  AlgebraicFormula.leafSize_sumFin_le _ fun _ ↦ hQ _

/-- Formula asserting that at most one of `Q a` is `1` and at least one is `1` (over `{0, 1}`). -/
@[expose] noncomputable def exactOneFormula {F σ : Type*} [CommRing F] {k : ℕ}
    (Q : Fin k → AlgebraicFormula F σ) : AlgebraicFormula F σ :=
  (AlgebraicFormula.sumFin Q).mul
    (prodFintypeFormula fun p : Fin k × Fin k ↦
      if p.1 < p.2 then impNotFormula (Q p.1) (Q p.2) else .const 1)

/-- Valuation mapping input variables to `X i` and `TreeBit` atoms to `{0, 1}` via `b`. -/
@[expose] noncomputable def evalBoolTreeBit {F : Type*} [CommSemiring F] {n M W D S : ℕ}
    (b : TreeBit M W D S → Bool) (x : Fin n ⊕ TreeBit M W D S) : MvPolynomial (Fin n) F :=
  match x with
  | .inl i => X i
  | .inr t => if b t then 1 else 0

lemma evalBoolTreeBit_var {F : Type*} [CommSemiring F] {n M W D S : ℕ}
    (b : TreeBit M W D S → Bool) (t : TreeBit M W D S) :
    MvPolynomial.aeval (evalBoolTreeBit (F := F) b)
      (AlgebraicFormula.var (Sum.inr t) :
        AlgebraicFormula F (Fin n ⊕ TreeBit M W D S)).toMvPolynomial =
      if b t then 1 else 0 := by
  simp [evalBoolTreeBit]

lemma aeval_exactOneFormula {F : Type*} [CommRing F] {n M W D S k : ℕ}
    (b : TreeBit M W D S → Bool) (Q : Fin k → AlgebraicFormula F (Fin n ⊕ TreeBit M W D S))
    (f : Fin k → Bool) [Decidable (∃! i, f i = true)]
    (hf : ∀ i, MvPolynomial.aeval (evalBoolTreeBit (F := F) b) (Q i).toMvPolynomial =
      if f i then 1 else 0) :
    MvPolynomial.aeval (evalBoolTreeBit (F := F) b) (exactOneFormula Q).toMvPolynomial =
      if (∃! i, f i = true) then 1 else 0 := by
  have hsum : MvPolynomial.aeval (evalBoolTreeBit (F := F) b)
      (AlgebraicFormula.sumFin Q).toMvPolynomial =
      ∑ i : Fin k, (if f i then (1 : MvPolynomial (Fin n) F) else 0) := by
    rw [AlgebraicFormula.toMvPolynomial_sumFin, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hf i
  have hprod : MvPolynomial.aeval (evalBoolTreeBit (F := F) b)
      (prodFintypeFormula fun p : Fin k × Fin k ↦
        if p.1 < p.2 then impNotFormula (Q p.1) (Q p.2) else .const 1).toMvPolynomial =
      ∏ p : Fin k × Fin k, if p.1 < p.2 then
        (1 - (if f p.1 then (1 : MvPolynomial (Fin n) F) else 0) *
          (if f p.2 then 1 else 0)) else 1 := by
    rw [toMvPolynomial_prodFintypeFormula, map_prod]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    by_cases hlt : p.1 < p.2
    · simp only [hlt, ↓reduceIte, toMvPolynomial_impNotFormula, map_sub, map_one, map_mul,
        hf p.1, hf p.2]
    · simp only [hlt, ↓reduceIte, AlgebraicFormula.toMvPolynomial_const, map_one]
  rw [exactOneFormula, AlgebraicFormula.toMvPolynomial_mul, map_mul, hsum, hprod]
  by_cases hex : ∃! i, f i = true
  · simp only [hex, ↓reduceIte]
    obtain ⟨i₀, hi₀, huniq⟩ := hex
    have hs1 : (∑ i : Fin k, if f i then (1 : MvPolynomial (Fin n) F) else 0) = 1 := by
      rw [Finset.sum_eq_single i₀]
      · simp [hi₀]
      · intro i _ hi; have hfi : f i = false := Bool.eq_false_iff.mpr fun h ↦ hi (huniq i h)
        simp [hfi]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    have hp1 : (∏ p : Fin k × Fin k, if p.1 < p.2 then
        (1 - (if f p.1 then (1 : MvPolynomial (Fin n) F) else 0) *
          (if f p.2 then 1 else 0)) else 1) = 1 := by
      refine Finset.prod_eq_one fun p _ ↦ ?_
      by_cases hlt : p.1 < p.2
      · by_cases h1 : f p.1 = true
        · have hp2 : p.2 ≠ i₀ := by
            have := huniq p.1 h1; subst this; exact ne_of_gt hlt
          have h2 : f p.2 = false := Bool.eq_false_iff.mpr fun h ↦ hp2 (huniq p.2 h)
          simp [hlt, h1, h2]
        · have h1f : f p.1 = false := Bool.eq_false_iff.mpr h1
          simp [hlt, h1f]
      · simp [hlt]
    rw [hs1, hp1, mul_one]
  · simp only [hex, ↓reduceIte]
    by_cases hany : ∃ i, f i = true
    · obtain ⟨i₁, hi₁⟩ := hany
      have hex2 : ∃ i₂, f i₂ = true ∧ i₂ ≠ i₁ := by
        by_contra hall; push Not at hall
        exact hex ⟨i₁, hi₁, fun j hj ↦ by by_contra hne; exact hne (hall j hj)⟩
      obtain ⟨i₂, hi₂, hne⟩ := hex2
      let p : Fin k × Fin k := if i₁ < i₂ then (i₁, i₂) else (i₂, i₁)
      have hp_lt : p.1 < p.2 := by
        dsimp [p]; split_ifs with h
        · exact h
        · exact lt_of_le_of_ne (not_lt.mp h) hne
      have hp1 : f p.1 = true := by dsimp [p]; split_ifs <;> assumption
      have hp2 : f p.2 = true := by dsimp [p]; split_ifs <;> assumption
      have hzero : (∏ q : Fin k × Fin k, if q.1 < q.2 then
          (1 - (if f q.1 then (1 : MvPolynomial (Fin n) F) else 0) *
            (if f q.2 then 1 else 0)) else 1) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ p) (by simp [hp_lt, hp1, hp2])
      rw [hzero, mul_zero]
    · push Not at hany
      have hsum0 : (∑ i : Fin k, if f i then (1 : MvPolynomial (Fin n) F) else 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          have hfi : f i = false := Bool.eq_false_iff.mpr (hany i)
          simp [hfi]
      rw [hsum0, zero_mul]

lemma leafSize_exactOneFormula_le {F σ : Type*} [CommRing F] {k : ℕ}
    (Q : Fin k → AlgebraicFormula F σ) (hQ : ∀ i, (Q i).leafSize = 1) :
    (exactOneFormula Q).leafSize ≤ max 1 k + max 1 (k * k * 5) := by
  rw [exactOneFormula, AlgebraicFormula.leafSize_mul]
  refine Nat.add_le_add ?_ ?_
  · by_cases hk : k = 0
    · subst hk; simp
    · exact le_trans (AlgebraicFormula.leafSize_sumFin_of_pos (Nat.pos_of_ne_zero hk)
        (fun i ↦ (hQ i).le)) (by simp)
  · refine (leafSize_prodFintypeFormula_le (s := 5) _ fun p ↦ ?_).trans ?_
    · split_ifs
      · simp [impNotFormula, leafSize_subOneFormula, hQ p.1, hQ p.2]
      · simp
    · simp [Fintype.card_prod, Nat.mul_assoc]

/-! ### 3. ParseNode Tree Type and Bijection with Valid Pre-Order Bit Assignments -/

/-- Binary parse tree rooted at wire `w` of total degree `d` over multiplication gates
`mulWire`. -/
inductive ParseNode (W S : ℕ) (mulWire : Fin S → Fin W × Fin W) : Fin W → ℕ → Type
  | leaf (w : Fin W) : ParseNode W S mulWire w 1
  | node (w : Fin W) {d : ℕ} (hd : 2 ≤ d) (g : Fin S) {d₁ : ℕ} (h1 : 1 ≤ d₁) (h2 : d₁ < d)
      (L : ParseNode W S mulWire (mulWire g).1 d₁)
      (R : ParseNode W S mulWire (mulWire g).2 (d - d₁)) : ParseNode W S mulWire w d

/-- Multivariate polynomial represented by a `ParseNode`, using `linForm` at leaves and
`mulCoeffFn` at internal multiplication nodes. -/
@[expose] noncomputable def evalParseNode {F : Type*} [CommSemiring F] {n S : ℕ}
    {W : ℕ} (mulWire : Fin S → Fin W × Fin W)
    (mulCoeffFn : Fin W → ℕ → Fin S → ℕ → F)
    (linForm : Fin W → MvPolynomial (Fin n) F) :
    ∀ {w : Fin W} {d : ℕ}, ParseNode W S mulWire w d → MvPolynomial (Fin n) F
  | w, 1, .leaf _ => linForm w
  | w, d, .node _ _ g (d₁ := d₁) _ _ L R =>
    C (mulCoeffFn w d g d₁) *
      (evalParseNode mulWire mulCoeffFn linForm L * evalParseNode mulWire mulCoeffFn linForm R)

private def parseNodeGate {W S : ℕ} {mulWire : Fin S → Fin W × Fin W} {w : Fin W} {d : ℕ} :
    ParseNode W S mulWire w d → Option (Fin S)
  | .leaf _ => none
  | .node _ _ g _ _ _ _ => some g

private def parseNodeLeftDeg {W S : ℕ} {mulWire : Fin S → Fin W × Fin W} {w : Fin W} {d : ℕ} :
    ParseNode W S mulWire w d → ℕ
  | .leaf _ => 0
  | .node _ _ _ (d₁ := d₁) _ _ _ _ => d₁

private lemma parseNode_node_inj {W S : ℕ} {mulWire : Fin S → Fin W × Fin W} {w : Fin W}
    {d : ℕ} {hd₁ hd₂ : 2 ≤ d} {g₁ g₂ : Fin S} {d₁ d₂ : {x : Fin d // 1 ≤ x.val}}
    {L₁ : ParseNode W S mulWire (mulWire g₁).1 d₁.1.val}
    {R₁ : ParseNode W S mulWire (mulWire g₁).2 (d - d₁.1.val)}
    {L₂ : ParseNode W S mulWire (mulWire g₂).1 d₂.1.val}
    {R₂ : ParseNode W S mulWire (mulWire g₂).2 (d - d₂.1.val)}
    (heq : ParseNode.node w hd₁ g₁ d₁.2 d₁.1.isLt L₁ R₁ =
      ParseNode.node w hd₂ g₂ d₂.2 d₂.1.isLt L₂ R₂) :
    (⟨g₁, d₁, L₁, R₁⟩ : (g : Fin S) × (d₁ : {x : Fin d // 1 ≤ x.val}) ×
      ParseNode W S mulWire (mulWire g).1 d₁.1.val ×
      ParseNode W S mulWire (mulWire g).2 (d - d₁.1.val)) = ⟨g₂, d₂, L₂, R₂⟩ := by
  have hg : g₁ = g₂ := Option.some.inj (congrArg parseNodeGate heq)
  have hd : d₁ = d₂ := Subtype.ext (Fin.ext (congrArg parseNodeLeftDeg heq))
  subst hg; subst hd; cases heq; rfl

/-- Explicit `Fintype` structure on `ParseNode W S mulWire w d`, constructed by recursion on
`d`. -/
def parseNodeFintype (W S : ℕ) (mulWire : Fin S → Fin W × Fin W) :
    ∀ (d : ℕ) (w : Fin W), Fintype (ParseNode W S mulWire w d)
  | 0, _ => ⟨∅, fun x ↦ by cases x with | node _ hd _ _ _ _ _ => omega⟩
  | 1, w =>
    { elems := {.leaf w}
      complete := fun x ↦ by
        cases x with
        | leaf => simp
        | node _ hd _ _ _ _ _ => omega }
  | d + 2, w =>
    let instSub : Fintype ((g : Fin S) × (d₁ : {x : Fin (d + 2) // 1 ≤ x.val}) ×
        ParseNode W S mulWire (mulWire g).1 d₁.1.val ×
        ParseNode W S mulWire (mulWire g).2 (d + 2 - d₁.1.val)) :=
      @Sigma.instFintype _ _ (fun g ↦
        @Sigma.instFintype _ _ (fun (d₁ : {x : Fin (d + 2) // 1 ≤ x.val}) ↦
          @instFintypeProd _ _ (parseNodeFintype W S mulWire d₁.1.val (mulWire g).1)
            (parseNodeFintype W S mulWire (d + 2 - d₁.1.val) (mulWire g).2))
          (Subtype.fintype _)) (Fin.fintype S)
    let subs := @Finset.univ _ instSub
    have hd2 : 2 ≤ d + 2 := by omega
    { elems := subs.map
        ⟨fun ⟨g, d₁, L, R⟩ ↦ .node w hd2 g d₁.2 d₁.1.isLt L R,
          fun _ _ h ↦ parseNode_node_inj h⟩
      complete := fun x ↦
        match x with
        | .node _ _ g (d₁ := d₁) h1 h2 L R => by
          simp only [Finset.mem_map]
          exact ⟨⟨g, ⟨⟨d₁, h2⟩, h1⟩, L, R⟩, @Finset.mem_univ _ instSub _, rfl⟩ }
termination_by d => d

instance instFintypeParseNode (W S : ℕ) (mulWire : Fin S → Fin W × Fin W)
    (d : ℕ) (w : Fin W) : Fintype (ParseNode W S mulWire w d) :=
  parseNodeFintype W S mulWire d w

lemma HComp_eq_sum_parseNode {F : Type*} [CommSemiring F] {n s : ℕ}
    (p : Program (arithSignature F) n s) :
    let W := n + s
    let eW : Wire n s ≃ Fin W := (Wire.equiv n s).trans finSumFinEquiv
    let mulWire : Fin s → Fin W × Fin W := fun g ↦
      let uv := mulWirePair p g
      (eW uv.1, eW uv.2)
    let mulCoeffFn : Fin W → ℕ → Fin s → ℕ → F := fun w d g d₁ ↦
      mulCoeff p (eW.symm w) d g d₁
    let linForm : Fin W → MvPolynomial (Fin n) F := fun w ↦
      HComp p 1 (eW.symm w)
    ∀ (d : ℕ), 1 ≤ d → ∀ (w : Fin W),
      @Finset.sum (ParseNode W s mulWire w d) _ _ (@Finset.univ _
        (instFintypeParseNode W s mulWire d w))
        (evalParseNode mulWire mulCoeffFn linForm) = HComp p d (eW.symm w) := by
  intro W eW mulWire mulCoeffFn linForm d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd w
    match d with
    | 0 => omega
    | 1 =>
      have hu : (@Finset.univ (ParseNode W s mulWire w 1)
          (instFintypeParseNode W s mulWire 1 w)) = {.leaf w} := by
        ext t
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        cases t with
        | leaf => rfl
        | node _ hd _ _ _ _ _ => omega
      rw [hu, Finset.sum_singleton]
      rfl
    | m + 2 =>
      have hrec := HComp_eq_sum_mulCoeff p (m + 2) (by omega) (eW.symm w)
      rw [hrec]
      let f_node := evalParseNode mulWire mulCoeffFn linForm (w := w) (d := m + 2)
      have huniv : (@Finset.univ (ParseNode W s mulWire w (m + 2))
          (instFintypeParseNode W s mulWire (m + 2) w)).sum f_node =
          ∑ g : Fin s, ∑ d₁ : {x : Fin (m + 2) // 1 ≤ x.val},
            ∑ L ∈ (@Finset.univ _ (instFintypeParseNode W s mulWire d₁.1.val (mulWire g).1)),
              ∑ R ∈ (@Finset.univ _ (instFintypeParseNode W s mulWire (m +
                2 - d₁.1.val) (mulWire g).2)),
                f_node (.node w (by omega) g d₁.2 d₁.1.isLt L R) := by
        have hm2 : 2 ≤ m + 2 := by omega
        have hu_eq : @Finset.univ (ParseNode W s mulWire w (m + 2))
            (instFintypeParseNode W s mulWire (m + 2) w) =
            (Finset.univ (α := (g : Fin s) × (d₁ : {x : Fin (m + 2) // 1 ≤ x.val}) ×
              ParseNode W s mulWire (mulWire g).1 d₁.1.val ×
              ParseNode W s mulWire (mulWire g).2 (m + 2 - d₁.1.val))).map
              ⟨fun x ↦ .node w hm2 x.1 x.2.1.2 x.2.1.1.isLt x.2.2.1 x.2.2.2, by
                rintro ⟨g₁, d₁, L₁, R₁⟩ ⟨g₂, d₂, L₂, R₂⟩ h
                exact parseNode_node_inj h⟩ := by
          ext t
          simp only [Finset.mem_univ, Finset.mem_map, true_iff]
          match t with
          | .node _ _ g (d₁ := d₁) h1 h2 L R =>
            exact ⟨⟨g, ⟨⟨d₁, h2⟩, h1⟩, L, R⟩, trivial, rfl⟩
        rw [hu_eq, Finset.sum_map, Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
        rw [Fintype.sum_prod_type]
        rfl
      change (@Finset.univ (ParseNode W s mulWire w (m + 2))
          (instFintypeParseNode W s mulWire (m + 2) w)).sum f_node = _
      rw [huniv]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      have hsub_sum : (∑ d₁ : {x : Fin (m + 2) // 1 ≤ x.val},
            ∑ L ∈ (@Finset.univ _ (instFintypeParseNode W s mulWire d₁.1.val (mulWire g).1)),
              ∑ R ∈ (@Finset.univ _ (instFintypeParseNode W s mulWire (m +
                2 - d₁.1.val) (mulWire g).2)),
                f_node (.node w (by omega) g d₁.2 d₁.1.isLt L R)) =
          ∑ d₁ : {x : Fin (m + 2) // 1 ≤ x.val},
            C (mulCoeff p (eW.symm w) (m + 2) g d₁.1.val) *
              (HComp p d₁.1.val (mulWirePair p g).1 *
                HComp p (m + 2 - d₁.1.val) (mulWirePair p g).2) := by
        refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
        have hnode_eq : ∀ (L : ParseNode W s mulWire (mulWire g).1 d₁.1.val)
            (R : ParseNode W s mulWire (mulWire g).2 (m + 2 - d₁.1.val)),
            f_node (.node w (by omega) g d₁.2 d₁.1.isLt L R) =
              C (mulCoeff p (eW.symm w) (m + 2) g d₁.1.val) *
                (evalParseNode mulWire mulCoeffFn linForm L *
                  evalParseNode mulWire mulCoeffFn linForm R) := by
          intro L R; dsimp only [f_node, evalParseNode]; rfl
        simp_rw [hnode_eq, ← Finset.mul_sum, ← Finset.sum_mul]
        congr 1
        have hL := ih d₁.1.val d₁.1.isLt d₁.2 (mulWire g).1
        have hR := ih (m + 2 - d₁.1.val) (by have := d₁.2; omega)
          (by have := d₁.1.isLt; omega) (mulWire g).2
        have hw1 : eW.symm (mulWire g).1 = (mulWirePair p g).1 := eW.symm_apply_apply _
        have hw2 : eW.symm (mulWire g).2 = (mulWirePair p g).2 := eW.symm_apply_apply _
        rw [hL, hR, hw1, hw2]
      rw [hsub_sum]
      refine Finset.sum_bij (fun d₁ _ ↦ d₁.1.val)
        (fun d₁ _ ↦ Finset.mem_Icc.mpr ⟨d₁.2, by have := d₁.1.isLt; omega⟩)
        (fun a _ b _ h ↦ Subtype.ext (Fin.ext h))
        (fun x hx ↦ ⟨⟨⟨x, by have := (Finset.mem_Icc.mp hx).2; omega⟩,
          (Finset.mem_Icc.mp hx).1⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)

private lemma parseNode_one_le {W S : ℕ} {mulWire : Fin S → Fin W × Fin W}
    {w : Fin W} {d : ℕ} (t : ParseNode W S mulWire w d) : 1 ≤ d := by
  cases t with
  | leaf => exact le_rfl
  | node _ hd _ _ _ _ _ => omega

/-- Pre-order lookup returning `(wire, degree, Option (gate, leftDeg))` at position `q` for a
subtree rooted at position `p₀`. -/
@[expose] def nodeAt {W S : ℕ} {mulWire : Fin S → Fin W × Fin W} :
    ∀ {w : Fin W} {d : ℕ}, ParseNode W S mulWire w d → ℕ → ℕ →
      Option ((_ : Fin W) × (_ : ℕ) × Option (Fin S × ℕ))
  | w, _, .leaf _, p₀, q =>
    if q = p₀ then some ⟨w, 1, none⟩ else none
  | w, d, .node _ _ g (d₁ := d₁) _ _ L R, p₀, q =>
    if q = p₀ then some ⟨w, d, some (g, d₁)⟩
    else if q < p₀ + 2 * d₁ then nodeAt L (p₀ + 1) q
    else nodeAt R (p₀ + 2 * d₁) q

lemma nodeAt_isSome_iff {W S : ℕ} {mulWire : Fin S → Fin W × Fin W} :
    ∀ {w : Fin W} {d : ℕ} (t : ParseNode W S mulWire w d) (p₀ q : ℕ),
      (nodeAt t p₀ q).isSome ↔ p₀ ≤ q ∧ q < p₀ + 2 * d - 1
  | w, _, .leaf _, p₀, q => by
    simp only [nodeAt]
    split_ifs with h
    · subst h; simp
    · simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_and, not_lt]; omega
  | w, d, .node _ hd g (d₁ := d₁) h1 h2 L R, p₀, q => by
    simp only [nodeAt]
    have ihL := nodeAt_isSome_iff L (p₀ + 1) q
    have ihR := nodeAt_isSome_iff R (p₀ + 2 * d₁) q
    split_ifs with hq hlt
    · subst hq; simp; omega
    · rw [ihL]; omega
    · rw [ihR]; omega

lemma nodeAt_root {W S : ℕ} {mulWire : Fin S → Fin W × Fin W}
    {w : Fin W} {d : ℕ} (t : ParseNode W S mulWire w d) (p₀ : ℕ) :
    ∃ m : Option (Fin S × ℕ), nodeAt t p₀ p₀ = some ⟨w, d, m⟩ :=
  match t with
  | .leaf _ => ⟨none, by simp [nodeAt]⟩
  | .node _ _ g (d₁ := d₁) _ _ _ _ => ⟨some (g, d₁), by simp [nodeAt]⟩

lemma nodeAt_child_spec {W S : ℕ} {mulWire : Fin S → Fin W × Fin W} :
    ∀ {w : Fin W} {d : ℕ} (t : ParseNode W S mulWire w d) (p₀ q : ℕ)
      {w' : Fin W} {d' : ℕ} {g : Fin S} {d₁ : ℕ},
      nodeAt t p₀ q = some ⟨w', d', some (g, d₁)⟩ →
      2 ≤ d' ∧ 1 ≤ d₁ ∧ d₁ < d' ∧ q + 2 * d' - 1 ≤ p₀ + 2 * d - 1 ∧
        (∃ mL, nodeAt t p₀ (q + 1) = some ⟨(mulWire g).1, d₁, mL⟩) ∧
        (∃ mR, nodeAt t p₀ (q + 2 * d₁) = some ⟨(mulWire g).2, d' - d₁, mR⟩)
  | w, _, .leaf _, p₀, q, w', d', g, d₁, h => by
    simp only [nodeAt] at h
    split_ifs at h; cases h
  | w, d, .node _ hd g₀ (d₁ := d₁₀) h1₀ h2₀ L R, p₀, q, w', d', g, d₁, h => by
    simp only [nodeAt] at h
    split_ifs at h with hq hlt
    · cases h; have hqp : q = p₀ := hq; clear hq; subst q
      obtain ⟨mL, hmL⟩ := nodeAt_root L (p₀ + 1)
      obtain ⟨mR, hmR⟩ := nodeAt_root R (p₀ + 2 * d₁₀)
      have hL_eq : nodeAt (.node w hd g₀ h1₀ h2₀ L R) p₀ (p₀ + 1) =
          nodeAt L (p₀ + 1) (p₀ + 1) := by
        simp [nodeAt, show p₀ + 1 < p₀ + 2 * d₁₀ by omega]
      have hR_eq : nodeAt (.node w hd g₀ h1₀ h2₀ L R) p₀ (p₀ + 2 * d₁₀) =
          nodeAt R (p₀ + 2 * d₁₀) (p₀ + 2 * d₁₀) := by
        simp [nodeAt, show d₁₀ ≠ 0 by omega]
      exact ⟨hd, h1₀, h2₀, le_rfl, ⟨mL, hL_eq.trans hmL⟩, ⟨mR, hR_eq.trans hmR⟩⟩
    · obtain ⟨hd', h1', h2', hbd, ⟨mL, hmL⟩, ⟨mR, hmR⟩⟩ :=
        nodeAt_child_spec L (p₀ + 1) q h
      have hq_ge : p₀ + 1 ≤ q := by
        have := (nodeAt_isSome_iff L (p₀ + 1) q).mp (by simp [h])
        exact this.1
      have hL_eq : nodeAt (.node w hd g₀ h1₀ h2₀ L R) p₀ (q + 1) = nodeAt L (p₀ + 1) (q + 1) := by
        simp [nodeAt, show q + 1 ≠ p₀ by omega, show q + 1 < p₀ + 2 * d₁₀ by omega]
      have hR_eq : nodeAt (.node w hd g₀ h1₀ h2₀ L R) p₀ (q + 2 * d₁) =
          nodeAt L (p₀ + 1) (q + 2 * d₁) := by
        simp [nodeAt, show q + 2 * d₁ ≠ p₀ by omega, show q + 2 * d₁ < p₀ + 2 * d₁₀ by omega]
      exact ⟨hd', h1', h2', by omega, ⟨mL, hL_eq.trans hmL⟩, ⟨mR, hR_eq.trans hmR⟩⟩
    · obtain ⟨hd', h1', h2', hbd, ⟨mL, hmL⟩, ⟨mR, hmR⟩⟩ :=
        nodeAt_child_spec R (p₀ + 2 * d₁₀) q h
      have hL_eq : nodeAt (.node w hd g₀ h1₀ h2₀ L R) p₀ (q + 1) =
        nodeAt R (p₀ + 2 * d₁₀) (q + 1) := by
        simp [nodeAt, show q + 1 ≠ p₀ by omega, show ¬ (q + 1 < p₀ + 2 * d₁₀) by omega]
      have hR_eq : nodeAt (.node w hd g₀ h1₀ h2₀ L R) p₀ (q + 2 * d₁) =
          nodeAt R (p₀ + 2 * d₁₀) (q + 2 * d₁) := by
        simp [nodeAt, show q + 2 * d₁ ≠ p₀ by omega, show ¬ (q + 2 * d₁ < p₀ + 2 * d₁₀) by omega]
      exact ⟨hd', h1', h2', by omega, ⟨mL, hL_eq.trans hmL⟩, ⟨mR, hR_eq.trans hmR⟩⟩

lemma nodeAt_deg_pos {W S : ℕ} {mulWire : Fin S → Fin W × Fin W} :
    ∀ {w : Fin W} {d : ℕ} (t : ParseNode W S mulWire w d) (p₀ q : ℕ)
      {w' : Fin W} {d' : ℕ} {m' : Option (Fin S × ℕ)},
      nodeAt t p₀ q = some ⟨w', d', m'⟩ → 1 ≤ d' ∧ d' ≤ d ∧ (m' = none ↔ d' = 1)
  | w, _, .leaf _, p₀, q, w', d', m', h => by
    simp only [nodeAt] at h
    split_ifs at h
    cases h; simp
  | w, d, .node _ hd g (d₁ := d₁) h1 h2 L R, p₀, q, w', d', m', h => by
    simp only [nodeAt] at h
    split_ifs at h
    · cases h; refine ⟨by omega, le_rfl, ?_⟩; constructor <;> intro hh <;> simp_all
    · obtain ⟨hlo, hhi, hiff⟩ := nodeAt_deg_pos L (p₀ + 1) q h
      exact ⟨hlo, by omega, hiff⟩
    · obtain ⟨hlo, hhi, hiff⟩ := nodeAt_deg_pos R (p₀ + 2 * d₁) q h
      exact ⟨hlo, by omega, hiff⟩

private lemma nodeAt_ext {W S : ℕ} {mulWire : Fin S → Fin W × Fin W} :
    ∀ {w : Fin W} {d : ℕ} (t₁ t₂ : ParseNode W S mulWire w d) (p₀ : ℕ),
      (∀ q, p₀ ≤ q → q < p₀ + 2 * d - 1 → nodeAt t₁ p₀ q = nodeAt t₂ p₀ q) → t₁ = t₂
  | w, _, .leaf _, .leaf _, _, _ => rfl
  | w, _, .leaf _, .node _ hd _ _ _ _ _, _, _ => by omega
  | w, _, .node _ hd _ _ _ _ _, .leaf _, _, _ => by omega
  | w, d, .node _ hd₁ g₁ (d₁ := d₁) h1₁ h2₁ L₁ R₁,
      .node _ hd₂ g₂ (d₁ := d₂) h1₂ h2₂ L₂ R₂, p₀, h => by
    have h0 := h p₀ le_rfl (by omega)
    simp only [nodeAt, ↓reduceIte] at h0
    have h1 := Option.some.inj h0
    have hopt := congrArg (fun s : (_ : Fin W) × (_ : ℕ) × Option (Fin S × ℕ) ↦ s.2.2) h1
    have hpair := Option.some.inj hopt
    have hg : g₁ = g₂ := congrArg Prod.fst hpair
    have hd_eq : d₁ = d₂ := congrArg Prod.snd hpair
    subst hg; subst hd_eq
    have hL : L₁ = L₂ := nodeAt_ext L₁ L₂ (p₀ + 1) fun q hq1 hq2 ↦ by
      have hq := h q (by omega) (by omega)
      simp only [nodeAt, show q ≠ p₀ by omega, ↓reduceIte, show q < p₀ + 2 * d₁ by omega] at hq
      exact hq
    have hR : R₁ = R₂ := nodeAt_ext R₁ R₂ (p₀ + 2 * d₁) fun q hq1 hq2 ↦ by
      have hq := h q (by omega) (by omega)
      simp only [nodeAt, show q ≠ p₀ by omega, ↓reduceIte, show ¬ (q < p₀ + 2 * d₁) by omega] at hq
      exact hq
    subst hL; subst hR; rfl

lemma evalParseNode_eq_prod_Ico {F : Type*} [CommSemiring F] {n W S : ℕ}
    {mulWire : Fin S → Fin W × Fin W} (mulCoeffFn : Fin W → ℕ → Fin S → ℕ → F)
    (linForm : Fin W → MvPolynomial (Fin n) F) :
    ∀ {w : Fin W} {d : ℕ} (t : ParseNode W S mulWire w d) (p₀ : ℕ),
      evalParseNode mulWire mulCoeffFn linForm t =
        ∏ q ∈ Finset.Ico p₀ (p₀ + 2 * d - 1),
          match nodeAt t p₀ q with
          | some ⟨w', _, none⟩ => linForm w'
          | some ⟨w', d', some (g, d₁)⟩ => C (mulCoeffFn w' d' g d₁)
          | none => 1
  | w, _, .leaf _, p₀ => by
    have hico : Finset.Ico p₀ (p₀ + 2 * 1 - 1) = {p₀} := by
      rw [show p₀ + 2 * 1 - 1 = p₀ + 1 by omega, Nat.Ico_succ_singleton]
    rw [hico, Finset.prod_singleton]
    simp [nodeAt, evalParseNode]
  | w, d, .node _ hd g (d₁ := d₁) h1 h2 L R, p₀ => by
    have hsplit1 : Finset.Ico p₀ (p₀ + 2 * d - 1) =
        insert p₀ (Finset.Ico (p₀ + 1) (p₀ + 2 * d - 1)) := by
      ext q; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnotmem : p₀ ∉ Finset.Ico (p₀ + 1) (p₀ + 2 * d - 1) := by simp
    have hsplit2 : Finset.Ico (p₀ + 1) (p₀ + 2 * d - 1) =
        Finset.Ico (p₀ + 1) (p₀ + 2 * d₁) ∪ Finset.Ico (p₀ + 2 * d₁) (p₀ + 2 * d - 1) := by
      ext q; simp only [Finset.mem_Ico, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Ico (p₀ + 1) (p₀ + 2 * d₁))
        (Finset.Ico (p₀ + 2 * d₁) (p₀ + 2 * d - 1)) :=
      Finset.Ico_disjoint_Ico_consecutive _ _ _
    rw [hsplit1, Finset.prod_insert hnotmem, hsplit2, Finset.prod_union hdisj]
    have h0 : nodeAt (.node w hd g h1 h2 L R) p₀ p₀ = some ⟨w, d, some (g, d₁)⟩ := by
      simp [nodeAt]
    have hL : (∏ q ∈ Finset.Ico (p₀ + 1) (p₀ + 2 * d₁),
        match nodeAt (.node w hd g h1 h2 L R) p₀ q with
        | some ⟨w', _, none⟩ => linForm w'
        | some ⟨w', d', some (g, d₁)⟩ => C (mulCoeffFn w' d' g d₁)
        | none => 1) =
        evalParseNode mulWire mulCoeffFn linForm L := by
      have heq : (∏ q ∈ Finset.Ico (p₀ + 1) (p₀ + 2 * d₁),
          match nodeAt (.node w hd g h1 h2 L R) p₀ q with
          | some ⟨w', _, none⟩ => linForm w'
          | some ⟨w', d', some (g, d₁)⟩ => C (mulCoeffFn w' d' g d₁)
          | none => 1) =
          ∏ q ∈ Finset.Ico (p₀ + 1) ((p₀ + 1) + 2 * d₁ - 1),
          match nodeAt L (p₀ + 1) q with
          | some ⟨w', _, none⟩ => linForm w'
          | some ⟨w', d', some (g, d₁)⟩ => C (mulCoeffFn w' d' g d₁)
          | none => 1 := by
        rw [show (p₀ + 1) + 2 * d₁ - 1 = p₀ + 2 * d₁ by omega]
        refine Finset.prod_congr rfl fun q hq ↦ ?_
        rw [Finset.mem_Ico] at hq
        simp [nodeAt, show q ≠ p₀ by omega, hq.2]
      rw [heq, ← evalParseNode_eq_prod_Ico mulCoeffFn linForm L (p₀ + 1)]
    have hR : (∏ q ∈ Finset.Ico (p₀ + 2 * d₁) (p₀ + 2 * d - 1),
        match nodeAt (.node w hd g h1 h2 L R) p₀ q with
        | some ⟨w', _, none⟩ => linForm w'
        | some ⟨w', d', some (g, d₁)⟩ => C (mulCoeffFn w' d' g d₁)
        | none => 1) =
        evalParseNode mulWire mulCoeffFn linForm R := by
      have heq : (∏ q ∈ Finset.Ico (p₀ + 2 * d₁) (p₀ + 2 * d - 1),
          match nodeAt (.node w hd g h1 h2 L R) p₀ q with
          | some ⟨w', _, none⟩ => linForm w'
          | some ⟨w', d', some (g, d₁)⟩ => C (mulCoeffFn w' d' g d₁)
          | none => 1) =
          ∏ q ∈ Finset.Ico (p₀ + 2 * d₁) ((p₀ + 2 * d₁) + 2 * (d - d₁) - 1),
          match nodeAt R (p₀ + 2 * d₁) q with
          | some ⟨w', _, none⟩ => linForm w'
          | some ⟨w', d', some (g, d₁)⟩ => C (mulCoeffFn w' d' g d₁)
          | none => 1 := by
        rw [show (p₀ + 2 * d₁) + 2 * (d - d₁) - 1 = p₀ + 2 * d - 1 by omega]
        refine Finset.prod_congr rfl fun q hq ↦ ?_
        rw [Finset.mem_Ico] at hq
        simp [nodeAt, show q ≠ p₀ by omega, show ¬ (q < p₀ + 2 * d₁) by omega]
      rw [heq, ← evalParseNode_eq_prod_Ico mulCoeffFn linForm R (p₀ + 2 * d₁)]
    rw [h0, hL, hR]; simp only [evalParseNode]

/-- Predicate characterizing Boolean assignments `b : TreeBit M W D s → Bool` that validly
encode a pre-order `ParseNode` rooted at `rootWire` of degree `< D` within `M` slots. -/
structure ValidTree (M W D s : ℕ) (mulWire : Fin s → Fin W × Fin W)
    (rootWire : Fin W) (hD : 1 < D) (hM : 2 * D ≤ M) (b : TreeBit M W D s → Bool) : Prop where
  used_zero : b (.used ⟨0, by omega⟩) = true
  wire_zero : b (.wire ⟨0, by omega⟩ rootWire) = true
  deg_zero_zero : b (.deg ⟨0, by omega⟩ ⟨0, by omega⟩) = false
  used_iff : ∀ p : Fin M, b (.used p) = true ↔
    ∃ d₀ : Fin D, b (.deg ⟨0, by omega⟩ d₀) = true ∧ p.val < 2 * d₀.val - 1
  unused_false : ∀ p : Fin M, b (.used p) = false →
    (∀ w, b (.wire p w) = false) ∧ (∀ d, b (.deg p d) = false) ∧ (∀ g d₁, b (.mul p g d₁) = false)
  wire_uniq : ∀ p : Fin M, b (.used p) = true → ∃! w, b (.wire p w) = true
  deg_uniq : ∀ p : Fin M, b (.used p) = true → ∃! d, b (.deg p d) = true
  deg_pos : ∀ p : Fin M, b (.deg p ⟨0, by omega⟩) = false
  leaf_no_mul : ∀ p : Fin M, b (.deg p ⟨1, hD⟩) = true → ∀ g d₁, b (.mul p g d₁) = false
  node_mul_uniq : ∀ p : Fin M, ∀ d : Fin D, 2 ≤ d.val → b (.deg p d) = true →
    ∃! gd : Fin s × Fin D, b (.mul p gd.1 gd.2) = true
  node_children : ∀ p : Fin M, ∀ d : Fin D, 2 ≤ d.val → ∀ g : Fin s, ∀ d₁ : Fin D,
    b (.deg p d) = true → b (.mul p g d₁) = true →
    1 ≤ d₁.val ∧ d₁.val < d.val ∧ p.val + 2 * d.val - 1 ≤ M ∧
      ∀ (hL : p.val + 1 < M) (hR : p.val + 2 * d₁.val < M) (hd2 : d.val - d₁.val < D),
        b (.used ⟨p.val + 1, hL⟩) = true ∧
        b (.wire ⟨p.val + 1, hL⟩ (mulWire g).1) = true ∧
        b (.deg ⟨p.val + 1, hL⟩ d₁) = true ∧
        b (.used ⟨p.val + 2 * d₁.val, hR⟩) = true ∧
        b (.wire ⟨p.val + 2 * d₁.val, hR⟩ (mulWire g).2) = true ∧
        b (.deg ⟨p.val + 2 * d₁.val, hR⟩ ⟨d.val - d₁.val, hd2⟩) = true

/-- Pre-order Boolean bit encoding `TreeBit M W D s → Bool` of a `ParseNode` rooted at
`rootWire` of degree `d₀`. -/
@[expose] def encodeTree (M W D s : ℕ) {mulWire : Fin s → Fin W × Fin W} {rootWire : Fin W}
    (d₀ : ℕ) (t : ParseNode W s mulWire rootWire d₀) : TreeBit M W D s → Bool
  | .used p => decide (p.val < 2 * d₀ - 1)
  | .wire p w => match nodeAt t 0 p.val with | some ⟨w', _, _⟩ => decide (w = w') | none => false
  | .deg p d => match nodeAt t 0 p.val with | some ⟨_, d', _⟩ => decide (d.val = d') | none => false
  | .mul p g d₁ =>
    match nodeAt t 0 p.val with
    | some ⟨_, _, some (g', d₁')⟩ => decide (g = g' ∧ d₁.val = d₁')
    | _ => false

lemma encodeTree_valid {M W D s : ℕ} {mulWire : Fin s → Fin W × Fin W}
    {rootWire : Fin W} (hD : 1 < D) (hM : 2 * D ≤ M)
    {d₀ : ℕ} (hd₀ : 1 ≤ d₀ ∧ d₀ < D) (t : ParseNode W s mulWire rootWire d₀) :
    ValidTree M W D s mulWire rootWire hD hM (encodeTree M W D s d₀ t) := by
  have hroot0 := nodeAt_root t 0
  refine ⟨by simp [encodeTree]; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨m, hm⟩ := hroot0
    simp [encodeTree, hm]
  · obtain ⟨m, hm⟩ := hroot0
    simp [encodeTree, hm]; omega
  · intro p
    simp only [encodeTree, decide_eq_true_eq]
    constructor
    · intro hp
      obtain ⟨m, hm⟩ := hroot0
      exact ⟨⟨d₀, hd₀.2⟩, by simp [hm], hp⟩
    · rintro ⟨d', hd', hp⟩
      obtain ⟨m, hm⟩ := hroot0
      simp only [hm, decide_eq_true_eq] at hd'
      omega
  · intro p hp
    simp only [encodeTree, decide_eq_false_iff_not, not_lt] at hp
    have hnone : nodeAt t 0 p.val = none := by
      cases h : nodeAt t 0 p.val with
      | none => rfl
      | some v =>
        exfalso
        have hlt := ((nodeAt_isSome_iff t 0 p.val).mp (by simp [h])).2
        omega
    refine ⟨fun w ↦ by simp [encodeTree, hnone], fun d ↦ by simp [encodeTree, hnone],
      fun g d₁ ↦ by simp [encodeTree, hnone]⟩
  · intro p hp
    simp only [encodeTree, decide_eq_true_eq] at hp
    have hsome := (nodeAt_isSome_iff t 0 p.val).mpr ⟨Nat.zero_le _, by simpa using hp⟩
    obtain ⟨⟨w', d', m'⟩, hm⟩ := Option.isSome_iff_exists.mp hsome
    refine ⟨w', by simp [encodeTree, hm], fun w hw ↦ ?_⟩
    simpa [encodeTree, hm] using hw
  · intro p hp
    simp only [encodeTree, decide_eq_true_eq] at hp
    have hsome := (nodeAt_isSome_iff t 0 p.val).mpr ⟨Nat.zero_le _, by simpa using hp⟩
    obtain ⟨⟨w', d', m'⟩, hm⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨_hd_pos, hd_le, _⟩ := nodeAt_deg_pos t 0 p.val hm
    refine ⟨⟨d', by omega⟩, by simp [encodeTree, hm], fun d hd ↦ ?_⟩
    ext; simpa [encodeTree, hm] using hd
  · intro p
    simp only [encodeTree]
    cases h : nodeAt t 0 p.val with
    | none => rfl
    | some v =>
      rcases v with ⟨w', d', m'⟩
      obtain ⟨hd_pos, _, _⟩ := nodeAt_deg_pos t 0 p.val h
      simp; omega
  · intro p hp g d₁
    simp only [encodeTree] at hp ⊢
    cases h : nodeAt t 0 p.val with
    | none => simp [h] at hp
    | some v =>
      rcases v with ⟨w', d', m'⟩
      simp only [h, decide_eq_true_eq] at hp
      obtain ⟨_, _, hiff⟩ := nodeAt_deg_pos t 0 p.val h
      rw [hiff.mpr hp.symm]
  · intro p d hd hp
    simp only [encodeTree] at hp
    cases h : nodeAt t 0 p.val with
    | none => simp [h] at hp
    | some v =>
      rcases v with ⟨w', d', m'⟩
      simp only [h, decide_eq_true_eq] at hp
      obtain ⟨_, _hd_le, hiff⟩ := nodeAt_deg_pos t 0 p.val h
      cases hm' : m' with
      | none => exfalso; have := hiff.mp hm'; omega
      | some gd =>
        rcases gd with ⟨g₀, d₁₀⟩
        have hch := nodeAt_child_spec t 0 p.val (hm' ▸ h)
        refine ⟨(g₀, ⟨d₁₀, by omega⟩), by simp [encodeTree, h, hm'], fun ⟨g, d₁⟩ hmul ↦ ?_⟩
        simp only [encodeTree, h, hm', decide_eq_true_eq] at hmul
        ext <;> simp [hmul]
  · intro p d hd g d₁ hdeg hmul
    simp only [encodeTree] at hdeg hmul
    cases h : nodeAt t 0 p.val with
    | none => simp [h] at hdeg
    | some v =>
      rcases v with ⟨w', d', m'⟩
      simp only [h, decide_eq_true_eq] at hdeg
      cases hm' : m' with
      | none => simp [h, hm'] at hmul
      | some gd =>
        rcases gd with ⟨g₀, d₁₀⟩
        simp only [h, hm', decide_eq_true_eq] at hmul
        obtain ⟨rfl, hd₁_eq⟩ := hmul
        have hch := nodeAt_child_spec t 0 p.val (hm' ▸ h)
        rcases hch with ⟨_, h1, h2, hbd, ⟨mL, hmL⟩, ⟨mR, hmR⟩⟩
        refine ⟨by omega, by omega, by omega, fun hL hR hd2 ↦ ?_⟩
        have hL_lt : p.val + 1 < 2 * d₀ - 1 := by omega
        have hR_lt : p.val + 2 * d₁.val < 2 * d₀ - 1 := by omega
        refine ⟨by simp [encodeTree, hL_lt], by simp [encodeTree, hmL],
          by simp [encodeTree, hmL, hd₁_eq], by simp [encodeTree, hR_lt],
          by simp [encodeTree, hd₁_eq, hmR], by simp [encodeTree, hd₁_eq, hmR, hdeg]⟩

lemma encodeTree_injective {M W D s : ℕ} {mulWire : Fin s → Fin W × Fin W}
    {rootWire : Fin W} (_hD : 1 < D) (hM : 2 * D ≤ M)
    {d₁ d₂ : {x : ℕ // 1 ≤ x ∧ x < D}}
    (t₁ : ParseNode W s mulWire rootWire d₁.1)
    (t₂ : ParseNode W s mulWire rootWire d₂.1)
    (h : encodeTree M W D s d₁.1 t₁ = encodeTree M W D s d₂.1 t₂) :
    d₁ = d₂ ∧ HEq t₁ t₂ := by
  have hd_eq : d₁ = d₂ := by
    have h1 := congrFun h (.deg ⟨0, by omega⟩ ⟨d₁.1, d₁.2.2⟩)
    obtain ⟨m₁, hm₁⟩ := nodeAt_root t₁ 0
    obtain ⟨m₂, hm₂⟩ := nodeAt_root t₂ 0
    simp only [encodeTree, hm₁, hm₂, decide_true, true_eq_decide_iff] at h1
    exact Subtype.ext h1
  subst hd_eq
  refine ⟨rfl, heq_of_eq (nodeAt_ext t₁ t₂ 0 fun q hq1 hq2 ↦ ?_)⟩
  have hlt : q < M := by have := d₁.2.2; omega
  let p : Fin M := ⟨q, hlt⟩
  have hsome1 : ∃ w₁ d₁' m₁, nodeAt t₁ 0 q = some ⟨w₁, d₁', m₁⟩ := by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ((nodeAt_isSome_iff t₁ 0 q).mpr ⟨hq1, hq2⟩)
    rcases v with ⟨w₁, d₁', m₁⟩; exact ⟨w₁, d₁', m₁, hv⟩
  have hsome2 : ∃ w₂ d₂' m₂, nodeAt t₂ 0 q = some ⟨w₂, d₂', m₂⟩ := by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ((nodeAt_isSome_iff t₂ 0 q).mpr ⟨hq1, hq2⟩)
    rcases v with ⟨w₂, d₂', m₂⟩; exact ⟨w₂, d₂', m₂, hv⟩
  obtain ⟨w₁, d₁', m₁, hv₁⟩ := hsome1
  obtain ⟨w₂, d₂', m₂, hv₂⟩ := hsome2
  have hw := congrFun h (.wire p w₁)
  simp only [encodeTree, p, hv₁, hv₂, decide_true, true_eq_decide_iff] at hw
  subst hw
  obtain ⟨_, hd₁'_le, hiff₁⟩ := nodeAt_deg_pos t₁ 0 q hv₁
  have hd_bit := congrFun h (.deg p ⟨d₁', by have := d₁.2.2; omega⟩)
  simp only [encodeTree, p, hv₁, hv₂, decide_true, true_eq_decide_iff] at hd_bit
  subst hd_bit
  have hm_eq : m₁ = m₂ := by
    cases hm1 : m₁ with
    | none =>
      have hd1 : d₁' = 1 := hiff₁.mp hm1
      obtain ⟨_, _, hiff₂⟩ := nodeAt_deg_pos t₂ 0 q hv₂
      exact (hiff₂.mpr hd1).symm
    | some gd₁ =>
      rcases gd₁ with ⟨g₁, a₁⟩
      have hch₁ := nodeAt_child_spec t₁ 0 q (hm1 ▸ hv₁)
      have hmul := congrFun h (.mul p g₁ ⟨a₁, by have := d₁.2.2; omega⟩)
      simp only [encodeTree, p, hv₁, hv₂, hm1, decide_true, and_self] at hmul
      cases hm2 : m₂ with
      | none => simp [hm2] at hmul
      | some gd₂ =>
        rcases gd₂ with ⟨g₂, a₂⟩
        simp only [hm2, true_eq_decide_iff] at hmul
        rw [hmul.1, hmul.2]
  rw [hv₁, hv₂, hm_eq]

private noncomputable def decodeSubtree {M W D s : ℕ} {mulWire : Fin s → Fin W × Fin W}
    {rootWire : Fin W} {hD : 1 < D} {hM : 2 * D ≤ M}
    {b : TreeBit M W D s → Bool} (hb : ValidTree M W D s mulWire rootWire hD hM b) :
    ∀ (d : ℕ) (hd : 1 ≤ d ∧ d < D) (p₀ : ℕ) (hp₀ : p₀ + 2 * d - 1 ≤ M) (w : Fin W),
      b (.used ⟨p₀, by omega⟩) = true →
      b (.wire ⟨p₀, by omega⟩ w) = true →
      b (.deg ⟨p₀, by omega⟩ ⟨d, hd.2⟩) = true →
      ParseNode W s mulWire w d
  | 0, hd, _, _, _, _, _, _ => by omega
  | 1, _, _, _, w, _, _, _ => .leaf w
  | d + 2, hd, p₀, hp₀, w, _hused, _hwire, hdeg =>
    let p : Fin M := ⟨p₀, by omega⟩
    let dF : Fin D := ⟨d + 2, hd.2⟩
    let ex := hb.node_mul_uniq p dF (by change 2 ≤ d + 2; omega) hdeg
    let gd := Classical.choose ex
    let hgd : b (.mul p gd.1 gd.2) = true := (Classical.choose_spec ex).1
    let hch := hb.node_children p dF (by change 2 ≤ d + 2; omega) gd.1 gd.2 hdeg hgd
    have h1 : 1 ≤ gd.2.val := hch.1
    have h2 : gd.2.val < d + 2 := hch.2.1
    have hp : p.val = p₀ := rfl
    have hL : p₀ + 1 < M := by omega
    have hR : p₀ + 2 * gd.2.val < M := by omega
    have hd2 : (d + 2) - gd.2.val < D := by omega
    have hch' := hch.2.2.2 hL hR hd2
    let L := decodeSubtree hb gd.2.val ⟨h1, by omega⟩ (p₀ + 1) (by omega)
      (mulWire gd.1).1 hch'.1 hch'.2.1 hch'.2.2.1
    let R := decodeSubtree hb (d + 2 - gd.2.val) ⟨by omega, hd2⟩ (p₀ + 2 * gd.2.val)
      (by omega) (mulWire gd.1).2 hch'.2.2.2.1 hch'.2.2.2.2.1 hch'.2.2.2.2.2
    .node w (by omega) gd.1 h1 h2 L R
termination_by d => d
decreasing_by
  · exact h2
  · exact Nat.sub_lt (by omega) h1

private lemma decodeSubtree_nodeAt {M W D s : ℕ} {mulWire : Fin s → Fin W × Fin W}
    {rootWire : Fin W} {hD : 1 < D} {hM : 2 * D ≤ M}
    {b : TreeBit M W D s → Bool} (hb : ValidTree M W D s mulWire rootWire hD hM b) :
    ∀ (d : ℕ) (hd : 1 ≤ d ∧ d < D) (p₀ : ℕ) (hp₀ : p₀ + 2 * d - 1 ≤ M) (w : Fin W)
      (hused : b (.used ⟨p₀, by omega⟩) = true)
      (hwire : b (.wire ⟨p₀, by omega⟩ w) = true)
      (hdeg : b (.deg ⟨p₀, by omega⟩ ⟨d, hd.2⟩) = true)
      (q : ℕ) (_hq1 : p₀ ≤ q) (hq2 : q < p₀ + 2 * d - 1),
      let t := decodeSubtree hb d hd p₀ hp₀ w hused hwire hdeg
      let p : Fin M := ⟨q, by omega⟩
      (∀ w', b (.wire p w') = match nodeAt t p₀ q with
        | some ⟨w₀, _, _⟩ => decide (w' = w₀) | none => false) ∧
      (∀ d', b (.deg p d') = match nodeAt t p₀ q with
        | some ⟨_, d₀, _⟩ => decide (d'.val = d₀) | none => false) ∧
      (∀ g d₁, b (.mul p g d₁) = match nodeAt t p₀ q with
        | some ⟨_, _, some (g₀, d₁₀)⟩ => decide (g = g₀ ∧ d₁.val = d₁₀) | _ => false)
  | 0, hd, _, _, _, _, _, _, _, _, _ => by omega
  | 1, hd, p₀, hp₀, w, hused, hwire, hdeg, q, _hq1, hq2 => by
    have hqp : q = p₀ := by omega
    subst hqp
    intro t p
    have ht1 : t = .leaf w := by simp only [t]; unfold decodeSubtree; rfl
    rw [ht1]
    simp only [nodeAt, ↓reduceIte]
    refine ⟨fun w' ↦ ?_, fun d' ↦ ?_, fun g d₁ ↦ ?_⟩
    · apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      constructor
      · intro hw'
        exact (hb.wire_uniq ⟨q, by omega⟩ hused).unique hw' hwire
      · rintro rfl; exact hwire
    · apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      constructor
      · intro hd'
        have := (hb.deg_uniq ⟨q, by omega⟩ hused).unique hd' hdeg
        exact congrArg Fin.val this
      · intro hd'
        have heq : d' = ⟨1, hd.2⟩ := Fin.ext hd'
        exact heq ▸ hdeg
    · exact hb.leaf_no_mul ⟨q, by omega⟩ hdeg g d₁
  | d + 2, hd, p₀, hp₀, w, hused, hwire, hdeg, q, hq1, hq2 => by
    let p0 : Fin M := ⟨p₀, by omega⟩
    let dF : Fin D := ⟨d + 2, hd.2⟩
    let ex := hb.node_mul_uniq p0 dF (by change 2 ≤ d + 2; omega) hdeg
    let gd := Classical.choose ex
    let hgd : b (.mul p0 gd.1 gd.2) = true := (Classical.choose_spec ex).1
    let hch := hb.node_children p0 dF (by change 2 ≤ d + 2; omega) gd.1 gd.2 hdeg hgd
    have h1 : 1 ≤ gd.2.val := hch.1
    have h2 : gd.2.val < d + 2 := hch.2.1
    have hp0_val : p0.val = p₀ := rfl
    have hL : p₀ + 1 < M := by omega
    have hR : p₀ + 2 * gd.2.val < M := by omega
    have hd2 : (d + 2) - gd.2.val < D := by omega
    have hch' := hch.2.2.2 hL hR hd2
    let hd_le : 2 ≤ d + 2 := by omega
    let L := decodeSubtree hb gd.2.val ⟨h1, by omega⟩ (p₀ + 1) (by omega)
      (mulWire gd.1).1 hch'.1 hch'.2.1 hch'.2.2.1
    let R := decodeSubtree hb (d + 2 - gd.2.val) ⟨by omega, hd2⟩ (p₀ + 2 * gd.2.val)
      (by omega) (mulWire gd.1).2 hch'.2.2.2.1 hch'.2.2.2.2.1 hch'.2.2.2.2.2
    have ht_eq : decodeSubtree hb (d + 2) hd p₀ hp₀ w hused hwire hdeg =
        .node w hd_le gd.1 h1 h2 L R := by
      conv_lhs => unfold decodeSubtree
    intro t p
    dsimp only [t]
    rw [ht_eq]
    by_cases hqp : q = p₀
    · subst hqp
      simp only [nodeAt, ↓reduceIte]
      refine ⟨fun w' ↦ ?_, fun d' ↦ ?_, fun g d₁ ↦ ?_⟩
      · apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
        constructor
        · intro hw'; exact (hb.wire_uniq p0 hused).unique hw' hwire
        · rintro rfl; exact hwire
      · apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
        constructor
        · intro hd'
          have := (hb.deg_uniq p0 hused).unique hd' hdeg
          exact congrArg Fin.val this
        · intro hd'; exact (Fin.ext hd' : d' = dF) ▸ hdeg
      · apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
        constructor
        · intro hm
          have hm'' : b (.mul p0 (g, d₁).1 (g, d₁).2) = true := hm
          have := (hb.node_mul_uniq p0 dF (by change 2 ≤ d + 2; omega) hdeg).unique hm'' hgd
          exact ⟨congrArg Prod.fst this, congrArg (fun x ↦ x.2.val) this⟩
        · rintro ⟨rfl, hd₁⟩
          have heq : d₁ = gd.2 := Fin.ext hd₁
          exact heq ▸ hgd
    · by_cases hqL : q < p₀ + 2 * gd.2.val
      · have hna : nodeAt (.node w hd_le gd.1 h1 h2 L R) p₀ q = nodeAt L (p₀ + 1) q := by
          simp [nodeAt, hqp, hqL]
        rw [hna]
        exact decodeSubtree_nodeAt hb gd.2.val ⟨h1, by omega⟩ (p₀ + 1) (by omega)
          (mulWire gd.1).1 hch'.1 hch'.2.1 hch'.2.2.1 q (by omega) (by omega)
      · have hna : nodeAt (.node w hd_le gd.1 h1 h2 L R) p₀ q =
            nodeAt R (p₀ + 2 * gd.2.val) q := by
          simp [nodeAt, hqp, hqL]
        rw [hna]
        exact decodeSubtree_nodeAt hb (d + 2 - gd.2.val) ⟨by omega, hd2⟩ (p₀ + 2 * gd.2.val)
          (by omega) (mulWire gd.1).2 hch'.2.2.2.1 hch'.2.2.2.2.1 hch'.2.2.2.2.2 q
          (by omega) (by omega)
termination_by d => d
decreasing_by
  · exact h2
  · exact Nat.sub_lt (by omega) h1

lemma encodeTree_surjective {M W D s : ℕ} {mulWire : Fin s → Fin W × Fin W}
    {rootWire : Fin W} (hD : 1 < D) (hM : 2 * D ≤ M)
    {b : TreeBit M W D s → Bool} (hb : ValidTree M W D s mulWire rootWire hD hM b) :
    ∃ (d₀ : {x : ℕ // 1 ≤ x ∧ x < D}) (t : ParseNode W s mulWire rootWire d₀.1),
      encodeTree M W D s d₀.1 t = b := by
  obtain ⟨d₀, hd₀, hd₀_uniq⟩ := hb.deg_uniq ⟨0, by omega⟩ hb.used_zero
  have hd₀_pos : 1 ≤ d₀.val := by
    by_contra h0
    have hz : d₀ = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
    exact absurd (hz ▸ hd₀) (by simp [hb.deg_pos ⟨0, by omega⟩])
  have hp₀_bd : 0 + 2 * d₀.val - 1 ≤ M := by have := d₀.isLt; omega
  let t := decodeSubtree hb d₀.val ⟨hd₀_pos, d₀.isLt⟩ 0 hp₀_bd rootWire
    hb.used_zero hb.wire_zero (by simpa using hd₀)
  refine ⟨⟨d₀.val, hd₀_pos, d₀.isLt⟩, t, ?_⟩
  funext bit
  cases bit with
  | used p =>
    apply Bool.eq_iff_iff.mpr
    simp only [encodeTree, decide_eq_true_eq, hb.used_iff]
    constructor
    · intro hp; exact ⟨d₀, hd₀, hp⟩
    · rintro ⟨d', hd', hp⟩
      have := hd₀_uniq d' hd'; subst this; exact hp
  | wire p w' =>
    by_cases hp : p.val < 2 * d₀.val - 1
    · exact (decodeSubtree_nodeAt hb d₀.val ⟨hd₀_pos, d₀.isLt⟩ 0 hp₀_bd rootWire
        hb.used_zero hb.wire_zero (by simpa using hd₀) p.val (Nat.zero_le _)
        (by simpa using hp)).1 w' |>.symm
    · have hused_f : b (.used p) = false := Bool.eq_false_iff.mpr fun h ↦ by
        obtain ⟨d', hd', hlt⟩ := (hb.used_iff p).mp h
        have := hd₀_uniq d' hd'; subst this; exact hp hlt
      have hnone : nodeAt t 0 p.val = none := by
        cases h : nodeAt t 0 p.val with
        | none => rfl
        | some _ =>
          exfalso; exact hp (by simpa using ((nodeAt_isSome_iff t 0 p.val).mp (by simp [h])).2)
      simp [encodeTree, hnone, (hb.unused_false p hused_f).1 w']
  | deg p d' =>
    by_cases hp : p.val < 2 * d₀.val - 1
    · exact (decodeSubtree_nodeAt hb d₀.val ⟨hd₀_pos, d₀.isLt⟩ 0 hp₀_bd rootWire
        hb.used_zero hb.wire_zero (by simpa using hd₀) p.val (Nat.zero_le _)
        (by simpa using hp)).2.1 d' |>.symm
    · have hused_f : b (.used p) = false := Bool.eq_false_iff.mpr fun h ↦ by
        obtain ⟨d', hd', hlt⟩ := (hb.used_iff p).mp h
        have := hd₀_uniq d' hd'; subst this; exact hp hlt
      have hnone : nodeAt t 0 p.val = none := by
        cases h : nodeAt t 0 p.val with
        | none => rfl
        | some _ =>
          exfalso; exact hp (by simpa using ((nodeAt_isSome_iff t 0 p.val).mp (by simp [h])).2)
      simp [encodeTree, hnone, (hb.unused_false p hused_f).2.1 d']
  | mul p g d₁ =>
    by_cases hp : p.val < 2 * d₀.val - 1
    · exact (decodeSubtree_nodeAt hb d₀.val ⟨hd₀_pos, d₀.isLt⟩ 0 hp₀_bd rootWire
        hb.used_zero hb.wire_zero (by simpa using hd₀) p.val (Nat.zero_le _)
        (by simpa using hp)).2.2 g d₁ |>.symm
    · have hused_f : b (.used p) = false := Bool.eq_false_iff.mpr fun h ↦ by
        obtain ⟨d', hd', hlt⟩ := (hb.used_iff p).mp h
        have := hd₀_uniq d' hd'; subst this; exact hp hlt
      have hnone : nodeAt t 0 p.val = none := by
        cases h : nodeAt t 0 p.val with
        | none => rfl
        | some _ =>
          exfalso; exact hp (by simpa using ((nodeAt_isSome_iff t 0 p.val).mp (by simp [h])).2)
      simp [encodeTree, hnone, (hb.unused_false p hused_f).2.2 g d₁]


end ParseTreeEncoding

end Papers.lipics_ccc_2017_20
