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

public import Papers.lipics_ccc_2017_20.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.AdjoinRoot
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Section 9: Separation of `VNPk 1 .g (ZMod 2)` and `VNP (ZMod 2)`

This module formalizes Section 9 of Bringmann, Ikenmeyer, and Zuiddam
(LIPIcs CCC 2017, doi:10.4230/LIPIcs.CCC.2017.20) on standard Lean axioms:

- **Proposition 9.1** (`not_exists_hypercube_sum_affine_prod_F2`, `proposition_9_1`): over
  `ZMod 2`, `(x, y) ↦ 1 + x * y` cannot be written as a hypercube sum of a product of affine
  linear forms, and hence `VNPk 1 .g (ZMod 2) ⊂ VNP (ZMod 2)`.
- **Section 9 Remark** (`remark_section_9_char2_cubeRoot`, `F4`, `remark_section_9_F4`): over
  `F4` (or any characteristic-2 commutative ring containing a primitive cube root of unity `z`),
  `1 + X 0 * X 1` is a hypercube sum of a product of three affine linear forms.
-/

public section

namespace Papers.lipics_ccc_2017_20

open PaperLib Cslib Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

universe u

local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private def widthOneFactorsList {F σ : Type*} [Zero F] (B : LayeredABP F σ 1) :
    List (AffineForm F σ) :=
  B.src 0 :: (List.ofFn fun l : Fin B.length ↦ B.layers l 0 0) ++ [B.snk 0]

private theorem widthOneFactorsList_length {F σ : Type*} [Zero F] (B : LayeredABP F σ 1) :
    (widthOneFactorsList B).length = B.length + 2 := by
  simp [widthOneFactorsList]

private theorem prod_map_ofFn' {R : Type*} [CommMonoid R] :
    ∀ {n : ℕ} (f : Fin n → R), (List.ofFn f).prod = ∏ i : Fin n, f i
  | 0, _ => by simp
  | _ + 1, f => by rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, prod_map_ofFn']

private theorem prod_widthOneFactorsList {F σ : Type*} [CommSemiring F] (B : LayeredABP F σ 1) :
    ((widthOneFactorsList B).map AffineForm.toMvPolynomial).prod = B.evalPoly := by
  rw [B.evalPoly_width_one, widthOneFactorsList]
  simp [List.prod_cons, List.prod_append, prod_map_ofFn', mul_assoc]

private theorem list_prod_map_eq_fin_prod {α R : Type*} [CommMonoid R] (L : List α) (f : α → R) :
    (L.map f).prod = ∏ r : Fin L.length, f (L.get r) := by
  induction L with
  | nil => simp
  | cons a as ih =>
    change (f a :: as.map f).prod = ∏ r : Fin (as.length + 1), f ((a :: as).get r)
    rw [List.prod_cons, Fin.prod_univ_succ, ih]; rfl

/-- **Proposition 9.1 (function-level impossibility over `F_2`)**: there do not exist `m : ℕ`
and affine linear forms `L` over `ZMod 2` in `2 + m` variables whose hypercube sum of products
computes the function `(x, y) ↦ 1 + x * y` on `ZMod 2 × ZMod 2`. -/
theorem not_exists_hypercube_sum_affine_prod_F2 :
    ¬ ∃ (m : ℕ) (L : List (AffineForm (ZMod 2) (Fin (2 + m)))),
      ∀ x y : ZMod 2,
        (1 : ZMod 2) + x * y =
          ∑ b : Fin m → Bool,
            (L.map fun ℓ ↦
              ℓ.eval (Fin.append ![x, y] (fun i ↦ bif b i then (1 : ZMod 2) else 0))).prod := by
  rintro ⟨m, L, hL⟩
  let boolToZ2 : Bool ≃ ZMod 2 :=
    { toFun := fun b ↦ bif b then 1 else 0, invFun := fun z ↦ decide (z = 1),
      left_inv := fun b ↦ by cases b <;> rfl, right_inv := fun z ↦ by fin_cases z <;> rfl }
  let eFin : (Fin m → Bool) ≃ (Fin m → ZMod 2) := Equiv.arrowCongr (Equiv.refl (Fin m)) boolToZ2
  let M : (Fin m → ZMod 2) → (Fin L.length → ZMod 2) :=
    fun b r ↦ ∑ i : Fin m, (L.get r).linear (Fin.natAdd 2 i) * b i
  have hM_add : ∀ b₁ b₂, M (b₁ + b₂) = M b₁ + M b₂ := fun b₁ b₂ ↦ by
    funext r; simp only [M, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  let t : ZMod 2 → ZMod 2 → (Fin L.length → ZMod 2) := fun x y r ↦
    1 + (L.get r).const + (L.get r).linear (Fin.castAdd m 0) * x +
      (L.get r).linear (Fin.castAdd m 1) * y
  let S : ZMod 2 → ZMod 2 → Finset (Fin m → ZMod 2) :=
    fun x y ↦ Finset.univ.filter fun b ↦ M b = t x y
  have heval_eq : ∀ (x y : ZMod 2) (b : Fin m → ZMod 2) (r : Fin L.length),
      (L.get r).eval (Fin.append ![x, y] b) =
        (L.get r).const + (L.get r).linear (Fin.castAdd m 0) * x +
          (L.get r).linear (Fin.castAdd m 1) * y + M b r := fun x y b r ↦ by
    rw [← AffineForm.eval_toMvPolynomial, AffineForm.toMvPolynomial_mk, map_add,
      MvPolynomial.eval_C, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), map_sum,
      Fin.sum_univ_add, Fin.sum_univ_two]
    simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Fin.append_left,
      Fin.append_right, Matrix.cons_val_zero, Matrix.cons_val_one, M]; ring
  have hprod_eq : ∀ (x y : ZMod 2) (b : Fin m → ZMod 2),
      (L.map fun ℓ ↦ ℓ.eval (Fin.append ![x, y] b)).prod =
        if M b = t x y then (1 : ZMod 2) else 0 := fun x y b ↦ by
    rw [list_prod_map_eq_fin_prod]
    by_cases hmb : M b = t x y
    · simp only [hmb, ↓reduceIte]; refine Finset.prod_eq_one fun r _ ↦ ?_
      rw [heval_eq, hmb]; dsimp only [t]; have h2 : (2 : ZMod 2) = 0 := rfl
      linear_combination ((L.get r).const + (L.get r).linear (Fin.castAdd m 0) * x +
        (L.get r).linear (Fin.castAdd m 1) * y) * h2
    · simp only [hmb, ↓reduceIte]
      have hex : ∃ r : Fin L.length, M b r ≠ t x y r := by
        by_contra hall; push Not at hall; exact hmb (funext hall)
      obtain ⟨r, hr⟩ := hex
      refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
      rw [heval_eq]
      exact (by decide : ∀ u v : ZMod 2, u ≠ 1 + v → v + u = 0) _ _
        (by simpa only [t, add_assoc] using hr)
  have hcard : ∀ x y : ZMod 2, ((S x y).card : ZMod 2) = 1 + x * y := fun x y ↦ by
    rw [hL x y, ← Equiv.sum_comp eFin.symm]
    simp_rw [show ∀ b : Fin m →
      ZMod 2, (fun i ↦ bif eFin.symm b i then (1 : ZMod 2) else 0) = b from
      fun b ↦ funext fun i ↦ boolToZ2.apply_symm_apply (b i), hprod_eq]
    simp [S, Finset.sum_boole]
  have hS10 : (S 1 0).Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    have := hcard 1 0; rw [h] at this; simp at this
  have hS01 : (S 0 1).Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    have := hcard 0 1; rw [h] at this; simp at this
  obtain ⟨b₂, hb₂⟩ := hS10; obtain ⟨b₃, hb₃⟩ := hS01
  have hMb₂ : M b₂ = t 1 0 := (Finset.mem_filter.mp hb₂).2
  have hMb₃ : M b₃ = t 0 1 := (Finset.mem_filter.mp hb₃).2
  have ht_sum : t 0 0 + t 1 0 + t 0 1 = t 1 1 := by
    funext r; simp only [Pi.add_apply, t, mul_zero, mul_one, add_zero]
    have h2 : (2 : ZMod 2) = 0 := rfl; linear_combination (1 + (L.get r).const) * h2
  have hcard_eq : (S 0 0).card = (S 1 1).card := by
    have h2m : ∀ u : Fin m → ZMod 2, u + u = 0 := fun u ↦ funext fun i ↦
      (by decide : ∀ z : ZMod 2, z + z = 0) (u i)
    have h2f : ∀ u : Fin L.length → ZMod 2, u + u = 0 := fun u ↦ funext fun r ↦
      (by decide : ∀ z : ZMod 2, z + z = 0) (u r)
    refine Finset.card_bij (fun b _ ↦ b + b₂ + b₃) ?_ ?_ ?_
    · intro b hb; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [hM_add, hM_add, (Finset.mem_filter.mp hb).2, hMb₂, hMb₃, ht_sum]⟩
    · intro a _ b _ hab
      calc a = a + ((b₂ + b₃) + (b₂ + b₃)) := by rw [h2m, add_zero]
        _ = (a + b₂ + b₃) + (b₂ + b₃) := by abel
        _ = (b + b₂ + b₃) + (b₂ + b₃) := by rw [hab]
        _ = b + ((b₂ + b₃) + (b₂ + b₃)) := by abel
        _ = b := by rw [h2m, add_zero]
    · intro b hb
      refine ⟨b + b₂ + b₃, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [hM_add, hM_add, (Finset.mem_filter.mp hb).2, hMb₂, hMb₃, ← ht_sum]
        calc t 0 0 + t 1 0 + t 0 1 + t 1 0 + t 0 1
            = t 0 0 + (t 1 0 + t 1 0) + (t 0 1 + t 0 1) := by abel
          _ = t 0 0 := by rw [h2f, h2f, add_zero, add_zero]
      · calc b + b₂ + b₃ + b₂ + b₃ = b + (b₂ + b₂) + (b₃ + b₃) := by abel
          _ = b := by rw [h2m, h2m, add_zero, add_zero]
  have h00 := hcard 0 0; have h11 := hcard 1 1
  rw [hcard_eq, h11] at h00; exact absurd h00 (by decide)

private theorem synthesis_affineForm {F : Type u} [Field F] {n : ℕ}
    (ℓ : AffineForm F (Fin n)) :
    Synthesis (arithInterpretationWith F (C : F → MvPolynomial (Fin n) F)) (inputs n)
      {fun x ↦ C ℓ.const + ∑ i : Fin n, C (ℓ.linear i) * x i} (3 * n + 3) := by
  have hconst : Synthesis (arithInterpretationWith F (C : F → MvPolynomial (Fin n) F)) (inputs n)
      {fun _ ↦ C ℓ.const} 1 := Synthesis.arith_const ℓ.const
  have hzero : Synthesis (arithInterpretationWith F (C : F → MvPolynomial (Fin n) F)) (inputs n)
      {fun _ ↦ (0 : MvPolynomial (Fin n) F)} 1 := by
    simpa using Synthesis.arith_const (K := F) (R := MvPolynomial (Fin n) F) (constant := C)
      (s := inputs n) (0 : F)
  have hterms : ∀ i : Fin n,
      Synthesis (arithInterpretationWith F (C : F → MvPolynomial (Fin n) F))
        (inputs n ∪ {fun _ ↦ (0 : MvPolynomial (Fin n) F)})
        {fun x ↦ C (ℓ.linear i) * x i} 2 := fun i ↦ by
    have hci : Synthesis (arithInterpretationWith F (C : F → MvPolynomial (Fin n) F))
        (inputs n ∪ {fun _ ↦ (0 : MvPolynomial (Fin n) F)})
        {fun _ ↦ C (ℓ.linear i)} 1 := Synthesis.arith_const (ℓ.linear i)
    have hxi : Synthesis (arithInterpretationWith F (C : F → MvPolynomial (Fin n) F))
        (inputs n ∪ {fun _ ↦ (0 : MvPolynomial (Fin n) F)})
        {fun x ↦ x i} 0 := Synthesis.of_mem (Set.mem_union_left _ ⟨i, rfl⟩)
    simpa using hci.combine hxi
      (Synthesis.arith_mul (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl))
  have hsum : Synthesis (arithInterpretationWith F (C : F → MvPolynomial (Fin n) F)) (inputs n)
      {fun x ↦ ∑ i : Fin n, C (ℓ.linear i) * x i} (1 + 3 * n) := by
    have hs := Synthesis.arith_sum (Finset.univ : Finset (Fin n))
      (fun i x ↦ C (ℓ.linear i) * x i) (fun _ ↦ 2) (Set.mem_union_right _ rfl) (fun i _ ↦ hterms i)
    have hcost : ∑ _i : Fin n, (2 + 1) = 3 * n := by simp [mul_comm]
    rw [hcost] at hs; exact hzero.trans hs
  exact (hconst.combine hsum
    (Synthesis.arith_add (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl))).mono
    Set.Subset.rfl Set.Subset.rfl (by omega)

private theorem synthesis_affineForm_list {F : Type u} [Field F] {n : ℕ}
    (L : List (AffineForm F (Fin n))) :
    Synthesis (arithInterpretationWith F (C : F → MvPolynomial (Fin n) F)) (inputs n)
      {fun x ↦ (L.map fun ℓ ↦ C ℓ.const + ∑ i : Fin n, C (ℓ.linear i) * x i).prod}
      (L.length * (3 * n + 4) + 1) := by
  induction L with
  | nil =>
    simpa using (Synthesis.arith_const (K := F) (R := MvPolynomial (Fin n) F)
      (constant := C) (s := inputs n) (1 : F))
  | cons ℓ ℓs ih =>
    have hcomb := (synthesis_affineForm ℓ).combine ih
      (Synthesis.arith_mul (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl))
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    exact hcomb.mono Set.Subset.rfl Set.Subset.rfl (by ring_nf; omega)

/-- Width-1 general ABPs lie inside `VP F` over any field `F`. -/
theorem VPk_one_g_subset_VP (F : Type u) [Field F] :
    VPk 1 .g F ⊆ Cslib.Circuits.Arithmetic.VP F := by
  intro f hf; obtain ⟨hv, L, hL, hB⟩ := (mem_VPk_iff).mp hf; choose B _ hlen hev using hB
  have hdeg : PolynomiallyBounded fun n ↦ (f.poly n).totalDegree := by
    refine (hL.add (PolynomiallyBounded.const 2)).mono_of_le fun n ↦ ?_
    rw [← hev n, ← prod_widthOneFactorsList (B n)]
    have hlist_deg : ∀ M : List (AffineForm F (Fin (f.vars n))),
        (M.map AffineForm.toMvPolynomial).prod.totalDegree ≤ M.length := fun M ↦ by
      induction M with
      | nil => simp
      | cons a as ih =>
        rw [List.map_cons, List.prod_cons, List.length_cons]
        exact (le_trans (MvPolynomial.totalDegree_mul _ _)
          (Nat.add_le_add a.totalDegree_toMvPolynomial_le_one ih)).trans (by omega)
    calc ((widthOneFactorsList (B n)).map AffineForm.toMvPolynomial).prod.totalDegree
        ≤ (widthOneFactorsList (B n)).length := hlist_deg _
      _ = (B n).length + 2 := widthOneFactorsList_length _
      _ ≤ L n + 2 := Nat.add_le_add_right (hlen n) 2
  refine VP.of_synthesis ⟨hv, hdeg⟩
    (((hL.add (PolynomiallyBounded.const 2)).mul
      (((PolynomiallyBounded.const 3).mul hv).add (PolynomiallyBounded.const 4))).add
      (PolynomiallyBounded.const 1))
    (fun n x ↦ ((widthOneFactorsList (B n)).map
      fun ℓ ↦ C ℓ.const + ∑ i : Fin (f.vars n), C (ℓ.linear i) * x i).prod)
    (fun n ↦ ?_) (fun n ↦ ?_)
  · rw [← hev n, ← prod_widthOneFactorsList (B n)]; congr 1
    exact List.map_congr_left fun ℓ _ ↦ by
      rw [AffineForm.toMvPolynomial_mk, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  · refine (synthesis_affineForm_list (widthOneFactorsList (B n))).mono
      Set.Subset.rfl Set.Subset.rfl ?_
    rw [widthOneFactorsList_length]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.add_le_add_right (hlen n) 2)) 1

/-- **Proposition 9.1**: over `ZMod 2`, `VNPk 1 .g (ZMod 2) ⊂ VNP (ZMod 2)`. -/
theorem proposition_9_1 :
    VNPk 1 .g (ZMod 2) ⊂ Cslib.Circuits.Arithmetic.VNP (ZMod 2) := by
  have hsub : VNPk 1 .g (ZMod 2) ⊆ Cslib.Circuits.Arithmetic.VNP (ZMod 2) := by
    rw [← nondetClosure_VP_eq_VNP (ZMod 2)]; exact nondetClosure_mono (VPk_one_g_subset_VP (ZMod 2))
  refine ⟨hsub, fun hrev ↦ ?_⟩
  let f : PolynomialFamily (ZMod 2) := ⟨fun _ ↦ 2, fun _ ↦ 1 + X 0 * X 1⟩
  have hf_vp : f ∈ Cslib.Circuits.Arithmetic.VP (ZMod 2) := by
    have hdeg : PolynomiallyBounded fun n ↦ (f.poly n).totalDegree :=
      (PolynomiallyBounded.const ((1 + X (0 : Fin 2) * X 1 :
        MvPolynomial (Fin 2) (ZMod 2)).totalDegree)).mono_of_le fun _ ↦ le_rfl
    refine VP.of_synthesis ⟨PolynomiallyBounded.const 2, hdeg⟩
      (PolynomiallyBounded.const 3) (fun _ x ↦ C (1 : ZMod 2) + x 0 * x 1)
      (fun _ ↦ by simp [f]) (fun _ ↦ ?_)
    have h1 : Synthesis (arithInterpretationWith (ZMod 2) (C : ZMod 2 →
      MvPolynomial (Fin 2) (ZMod 2)))
        (inputs 2) {fun _ ↦ C (1 : ZMod 2)} 1 := Synthesis.arith_const 1
    have hx0 : Synthesis (arithInterpretationWith (ZMod 2) (C : ZMod 2 →
      MvPolynomial (Fin 2) (ZMod 2)))
        (inputs 2) {fun x ↦ x 0} 0 := Synthesis.of_mem ⟨0, rfl⟩
    have hx1 : Synthesis (arithInterpretationWith (ZMod 2) (C : ZMod 2 →
      MvPolynomial (Fin 2) (ZMod 2)))
        (inputs 2) {fun x ↦ x 1} 0 := Synthesis.of_mem ⟨1, rfl⟩
    have hmul : Synthesis (arithInterpretationWith (ZMod 2) (C : ZMod 2 →
      MvPolynomial (Fin 2) (ZMod 2)))
        (inputs 2) {fun x ↦ x 0 * x 1} 1 := by
      simpa using hx0.combine hx1
        (Synthesis.arith_mul (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl))
    simpa using h1.combine hmul
      (Synthesis.arith_add (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl))
  obtain ⟨g, p, q, hg, _, _, hv, heq⟩ := (mem_nondetClosure_iff).mp (hrev (VP_subset_VNP hf_vp))
  obtain ⟨_, _, _, hB⟩ := (mem_VPk_iff).mp hg; obtain ⟨B, _, _, hev⟩ := hB (q 0)
  refine not_exists_hypercube_sum_affine_prod_F2
    ⟨p 0, (widthOneFactorsList B).map (AffineForm.rename (Fin.cast (hv 0))), ?_⟩
  intro x y
  have hpoly := heq 0; rw [← hev, ← prod_widthOneFactorsList B] at hpoly
  have h0 := congrArg (MvPolynomial.eval ![x, y]) hpoly
  have hlhs : MvPolynomial.eval ![x, y] (f.poly 0) = 1 + x * y := by simp [f]
  rw [hlhs] at h0; rw [h0, booleanSum, map_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [map_list_prod, map_list_prod, map_list_prod, List.map_map, List.map_map, List.map_map,
    List.map_map]
  congr 1; refine List.map_congr_left fun ℓ _ ↦ ?_
  simp only [Function.comp_apply, AffineForm.toMvPolynomial_rename,
    ← AffineForm.eval_toMvPolynomial]
  change ((MvPolynomial.aeval ![x, y]).comp (projection (booleanAssignment b)))
    (MvPolynomial.rename (Fin.cast (hv 0)) ℓ.toMvPolynomial) =
    MvPolynomial.aeval _ (MvPolynomial.rename (Fin.cast (hv 0)) ℓ.toMvPolynomial)
  congr 1; refine MvPolynomial.algHom_ext fun i ↦ ?_
  simp only [AlgHom.comp_apply, projection_X, MvPolynomial.aeval_X]
  induction i using Fin.addCases with
  | left j => simp [booleanAssignment, Fin.append_left]
  | right j => simp [booleanAssignment, Fin.append_right]

/-- **Section 9 Remark (general characteristic-2 identity)**: over any commutative ring `R` of
characteristic 2 with `z ^ 2 + z + 1 = 0`, `1 + X 0 * X 1` is a hypercube sum of a product
of three affine linear forms. -/
theorem remark_section_9_char2_cubeRoot {R : Type*} [CommRing R] [CharP R 2]
    (z : R) (hz : z ^ 2 + z + 1 = 0) :
    ∑ b : Bool,
      (X (0 : Fin 2) + C (z ^ 2) * X 1 + C (z * (bif b then 1 else 0))) *
      (X 0 + C z * X 1 + C (z ^ 2 * (bif b then 1 else 0))) *
      (X 0 + X 1 + C (bif b then 1 else 0)) =
    (1 : MvPolynomial (Fin 2) R) + X 0 * X 1 := by
  rw [Fintype.sum_bool]
  simp only [Bool.cond_true, Bool.cond_false, mul_one, mul_zero, map_zero, map_one, add_zero]
  have h2 : (2 : MvPolynomial (Fin 2) R) = 0 := by
    change ((2 : ℕ) : MvPolynomial (Fin 2) R) = 0
    rw [← map_natCast C 2, CharP.cast_eq_zero R 2, map_zero]
  have hzC : C z ^ 2 + C z + 1 = (0 : MvPolynomial (Fin 2) R) := by
    rw [← map_pow, ← map_one C, ← map_add, ← map_add, hz, map_zero]
  have hz3 : C z ^ 3 - 1 = (0 : MvPolynomial (Fin 2) R) := by linear_combination (C z - 1) * hzC
  have hq0 : (X (0 : Fin 2) + C (z ^ 2) * X 1) * (X 0 + C z * X 1) =
      X 0 ^ 2 - X 0 * X 1 + X 1 ^ 2 := by
    rw [map_pow]; linear_combination (X (0 : Fin 2) * X 1) * hzC + X 1 ^ 2 * hz3
  have hq1 : (X (0 : Fin 2) + C (z ^ 2) * X 1 + C z) *
      (X 0 + C z * X 1 + C (z ^ 2)) =
      X 0 ^ 2 - X 0 * X 1 + X 1 ^ 2 - X 0 - X 1 + 1 := by
    rw [map_pow]
    linear_combination (X (0 : Fin 2) * X 1 + X 0 + X 1) * hzC +
      (X (1 : Fin 2) ^ 2 + C z * X 1 + 1) * hz3
  rw [hq0, hq1]
  linear_combination (X (0 : Fin 2) ^ 3 + X 1 ^ 3 - 2 * X 0 * X 1) * h2

/-- The four-element field `F_4 = F_2[Z] / (Z^2 + Z + 1)`. -/
abbrev F4 : Type :=
  AdjoinRoot (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2))

/-- **Section 9 Remark (`F_4` instantiation)**: over `F4`, `1 + X 0 * X 1` equals the hypercube
sum `∑_{b ∈ {0, 1}} (X 0 + z^2 X 1 + z b) * (X 0 + z X 1 + z^2 b) * (X 0 + X 1 + b)`. -/
theorem remark_section_9_F4 :
    let z : F4 := AdjoinRoot.root (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2))
    ∑ b : Bool,
      (X (0 : Fin 2) + C (z ^ 2) * X 1 + C (z * (bif b then 1 else 0))) *
      (X 0 + C z * X 1 + C (z ^ 2 * (bif b then 1 else 0))) *
      (X 0 + X 1 + C (bif b then 1 else 0)) =
    (1 : MvPolynomial (Fin 2) F4) + X 0 * X 1 := by
  intro z
  have hchar : CharP F4 2 := by
    have h2 : (2 : F4) = 0 := by
      change ((2 : ℕ) : F4) = 0
      rw [← map_natCast (AdjoinRoot.of _) 2]
      change AdjoinRoot.of _ (0 : ZMod 2) = 0; exact map_zero _
    refine ⟨fun n ↦ ⟨fun hn ↦ ?_, by rintro ⟨k, rfl⟩; push_cast; rw [h2, zero_mul]⟩⟩
    by_contra hndiv; have hodd : n % 2 = 1 := by omega
    have h1 : (n : F4) = 1 := by
      calc (n : F4) = ((2 * (n / 2) + n % 2 : ℕ) : F4) := by rw [Nat.div_add_mod]
        _ = (2 : F4) * (n / 2 : ℕ) + (n % 2 : ℕ) := by push_cast; rfl
        _ = 1 := by rw [h2, zero_mul, zero_add, hodd]; simp
    have hne : Nontrivial F4 := by
      have hdeg : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree = 2 := by
        compute_degree!
      refine ⟨⟨0, 1, fun h01 ↦ ?_⟩⟩
      have hdvd : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)) ∣ 1 := by
        have : AdjoinRoot.mk (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)) 1 = 0 := by
          simpa using h01.symm
        exact AdjoinRoot.mk_eq_zero.mp this
      have hle := Polynomial.natDegree_le_of_dvd hdvd one_ne_zero; simp [hdeg] at hle
    exact one_ne_zero (h1.symm.trans hn)
  have hz : z ^ 2 + z + 1 = 0 := by
    have hr := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2))
    simpa [z] using hr
  exact remark_section_9_char2_cubeRoot z hz

end Papers.lipics_ccc_2017_20
