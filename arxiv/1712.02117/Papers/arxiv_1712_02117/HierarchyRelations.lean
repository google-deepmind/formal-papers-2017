module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J J H Bashingwa, A H Kara, "A basis of
   hierarchy of generalized symmetries and their conservation laws for the (3+1)-dimensional
   diffusion equation", arXiv:1712.02117v1, https://arxiv.org/abs/1712.02117. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Data.List.Sort
public import Papers.arxiv_1712_02117.RecursionOperators

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Hierarchy Relations, Normal Ordering, and Second-Order Recursion Basis

This module constructs the `ℝ`-linear PBW coefficient functional (`wformCoeff`, `wtermCoeffLinear`)
and computable triangular linear-independence criteria on `spatialOp`, proves the general PBW
normal-ordering theorem reducing unordered `recOp` words to ordered `i₁ ≤ ⋯ ≤ i_k` spans of length
`≤ n`, defines the 50-element basis `sec22BasisOp : Fin 50 → spatialOp` with spanning and linear
independence (`finrank = 50`), and establishes all 22 mixed second-to-third-order dependencies and
18 same-order third-order dependencies on `recOp 0 .. recOp 8`, under standard Lean axioms.

## Main declarations

- `wformCoeff`, `wtermCoeffLinear`, `wtermCoeffLinear_evalWForm`, `checkTriangularForms`,
  `isValidTriangularPivots`, `linearIndependent_evalWForm_of_triangular`,
  `linearIndependent_evalWForm_of_pivots`: PBW coefficient extraction and triangular independence.
- `recOpWordSpan`, `recOpOrderedSpan`, `recOp_prod_sub_insertionSort_mem_wordSpan`,
  `recOp_prod_mem_orderedSpan`, `recOpWordSpan_eq_orderedSpan`: general PBW ordering theorem.
- `sec22Word`, `wformWord`, `wformSec22`, `sec22BasisOp`, `one_mem_span_sec22BasisOp`,
  `recOp_mem_span_sec22BasisOp`, `recOp_mul_mem_span_sec22BasisOp`, `finrank_span_sec22BasisOp`,
  `span_sec22BasisOp_eq_recOpOrderedSpan_two`, `span_sec22BasisOp_eq_recOpWordSpan_two`,
  `linearIndependent_sec22BasisOp`: 50-element basis, spanning, and linear independence.
- `recOp_zero_mul_three_eq` .. `recOp_six_mul_eight_eq` (22 mixed dependencies) and
  `recOp_zero_mul_two_mul_three_eq` .. `recOp_five_mul_six_mul_eight_eq` (18 third-order relations).

## Source correspondence

- `main.tex`, Section 2.2 (lines 344–395: PBW ordering and the
  50-element basis) and Section 2.3 (mixed and same-order third-order dependencies, lines
  396–471).

## Formalization notes

- Line 425 (mixed third-order dependency): `main.tex` prints `R_5 R_8 = -R_1 R_8 R_9 + R_3 R_6 R_6`;
  `recOp_four_mul_seven_eq` proves `recOp 4 * recOp 7 = -recOp 0 * recOp 7 * recOp 8 +
  recOp 2 * recOp 5 * recOp 7`.
- Line 445 (same-order third-order dependency): `main.tex` prints `+R_1 R_3 R_6` at the end of
  `R_3 R_4 R_4`; `recOp_two_mul_three_mul_three_eq` proves the identity with
  `-recOp 0 * recOp 2 * recOp 5`.
- Line 459 (same-order third-order dependency): `main.tex` prints
  `R_6 R_7 R_7 = R_5 R_7 R_8 - R_1 R_9 R_9 - R_3 R_6 R_9 - R_4 R_7 R_9 - R_1 R_8 R_8 - R_2 R_6 R_9`;
  `recOp_five_mul_six_mul_six_eq` proves `recOp 5 * recOp 6 * recOp 6 = recOp 4 * recOp 6 * recOp 7`
  `+ recOp 0 * recOp 8 * recOp 8 - recOp 2 * recOp 5 * recOp 8 - recOp 3 * recOp 6 * recOp 8`
  `+ recOp 0 * recOp 7 * recOp 7 - recOp 1 * recOp 5 * recOp 7`.
-/

public section

namespace Papers.arxiv_1712_02117

/-! ### 1. PBW Coefficient Extraction and Triangular Linear Independence -/

/-- Integer coefficient of a normal-form Weyl monomial `t : WTerm` in `f : WForm`. -/
@[expose]
def wformCoeff (t : WTerm) (f : WForm) : ℤ :=
  f.foldr (fun tc acc ↦ (if tc.1 = t then tc.2 else 0) + acc) 0

/-- `ℝ`-linear functional extracting the normally ordered PBW coefficient of `t : WTerm` from an
operator in `spatialOp` via `weylSymbol ∘ spatialToWeyl`. -/
@[expose]
noncomputable def wtermCoeffLinear (t : WTerm) : spatialOp →ₗ[ℝ] ℝ where
  toFun R :=
    ((weylSymbol (spatialToWeyl R)).coeff
      (Finsupp.single 1 t.b0 + Finsupp.single 2 t.b1 + Finsupp.single 3 t.b2)).coeff
      (Finsupp.single 0 t.a0 + Finsupp.single 1 t.a1 +
        Finsupp.single 2 t.a2 + Finsupp.single 3 t.a3)
  map_add' R₁ R₂ := by simp [spatialToWeyl_add]
  map_smul' r R := by simp

private noncomputable def wtermXExp (t : WTerm) : Fin 4 →₀ ℕ :=
  Finsupp.single 0 t.a0 + Finsupp.single 1 t.a1 + Finsupp.single 2 t.a2 + Finsupp.single 3 t.a3
private noncomputable def wtermDExp (t : WTerm) : Fin 4 →₀ ℕ :=
  Finsupp.single 1 t.b0 + Finsupp.single 2 t.b1 + Finsupp.single 3 t.b2
private theorem wtermCoeffLinear_apply_exp (t : WTerm) (R : spatialOp) :
    wtermCoeffLinear t R =
      ((weylSymbol (spatialToWeyl R)).coeff (wtermDExp t)).coeff (wtermXExp t) := by rfl
private theorem xOp_pow_apply (i : Fin 4) (k : ℕ) (q : MvPolynomial (Fin 4) ℝ) :
    ((xOp i ^ k : WeylOp) : Module.End ℝ (MvPolynomial (Fin 4) ℝ)) q =
      MvPolynomial.X i ^ k * q := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Subalgebra.coe_mul, mul_apply_eq_comp, ih, coe_xOp, MvPolynomial.weylMulX_apply,
      pow_succ', mul_assoc]
private theorem spatialToWeyl_evalWTerm (t : WTerm) :
    spatialToWeyl (evalWTerm t) =
      mulLeftOp (MvPolynomial.monomial (wtermXExp t) 1) * dMonomialOp (wtermDExp t) := by
  have hx : xOp 0 ^ t.a0 * xOp 1 ^ t.a1 * xOp 2 ^ t.a2 * xOp 3 ^ t.a3 =
      mulLeftOp (MvPolynomial.monomial (wtermXExp t) 1) := by
    apply Subtype.ext; apply LinearMap.ext; intro q
    simp only [Subalgebra.coe_mul, mul_apply_eq_comp, xOp_pow_apply, coe_mulLeftOp,
      LinearMap.mulLeft_apply]
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial,
      MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, one_mul, one_mul,
      one_mul]; rfl
  have hd : dOp 1 ^ t.b0 * dOp 2 ^ t.b1 * dOp 3 ^ t.b2 = dMonomialOp (wtermDExp t) :=
    Subtype.ext (by simp [wtermDExp, MvPolynomial.weylPderivMonomial_add])
  change spatialToWeyl
      (spatialXOp 0 ^ t.a0 * spatialXOp 1 ^ t.a1 * spatialXOp 2 ^ t.a2 * spatialXOp 3 ^ t.a3 *
        spatialDOp 0 ^ t.b0 * spatialDOp 1 ^ t.b1 * spatialDOp 2 ^ t.b2) = _
  simp only [map_mul, map_pow, spatialToWeyl_spatialXOp, spatialToWeyl_spatialDOp,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, show (2 : Fin 3).succ = 3 from rfl]
  rw [mul_assoc (xOp 0 ^ t.a0 * xOp 1 ^ t.a1 * xOp 2 ^ t.a2 * xOp 3 ^ t.a3),
    mul_assoc (xOp 0 ^ t.a0 * xOp 1 ^ t.a1 * xOp 2 ^ t.a2 * xOp 3 ^ t.a3), hx, hd]
private theorem wtermDExp_and_wtermXExp_eq_iff (t' t : WTerm) :
    wtermDExp t' = wtermDExp t ∧ wtermXExp t' = wtermXExp t ↔ t' = t := by
  refine ⟨fun ⟨hd, hx⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨rfl, rfl⟩⟩
  have hb0 := congrArg (fun f ↦ f 1) hd; have hb1 := congrArg (fun f ↦ f 2) hd
  have hb2 := congrArg (fun f ↦ f 3) hd; have ha0 := congrArg (fun f ↦ f 0) hx
  have ha1 := congrArg (fun f ↦ f 1) hx; have ha2 := congrArg (fun f ↦ f 2) hx
  have ha3 := congrArg (fun f ↦ f 3) hx
  simp only [wtermDExp, wtermXExp, Finsupp.add_apply, Finsupp.single_apply,
    Fin.reduceEq, ↓reduceIte, add_zero, zero_add] at hb0 hb1 hb2 ha0 ha1 ha2 ha3
  exact WTerm.ext ha0 ha1 ha2 ha3 hb0 hb1 hb2
private theorem wtermCoeffLinear_evalWTerm (t t' : WTerm) :
    wtermCoeffLinear t (evalWTerm t') = if t' = t then 1 else 0 := by
  rw [wtermCoeffLinear_apply_exp, spatialToWeyl_evalWTerm, weylSymbol_mulLeftOp_mul_dMonomialOp,
    MvPolynomial.coeff_monomial]
  split_ifs with hd hteq hteq2
  · subst hteq; simp [MvPolynomial.coeff_monomial]
  · have hne : wtermXExp t' ≠ wtermXExp t := fun hx ↦
      hteq ((wtermDExp_and_wtermXExp_eq_iff t' t).mp ⟨hd, hx⟩)
    simp [MvPolynomial.coeff_monomial, hne]
  · exact absurd (hteq2 ▸ rfl) hd
  · simp

/-- Evaluating `wtermCoeffLinear t` on `evalWForm f` recovers `(wformCoeff t f : ℝ)`. -/
@[simp] theorem wtermCoeffLinear_evalWForm (t : WTerm) (f : WForm) :
    wtermCoeffLinear t (evalWForm f) = (wformCoeff t f : ℝ) := by
  induction f with
  | nil => simp [wformCoeff]
  | cons hd tl ih =>
    rcases hd with ⟨t', c⟩
    change wtermCoeffLinear t ((c : ℝ) • evalWTerm t' + evalWForm tl) =
      (((if t' = t then c else 0) + wformCoeff t tl : ℤ) : ℝ)
    rw [map_add, map_smul, wtermCoeffLinear_evalWTerm, ih, smul_eq_mul, Int.cast_add]
    split_ifs <;> simp

private theorem linearIndependent_evalWForm_of_order {ι α : Type*} [LinearOrder α]
    (f : ι → WForm) (rk : ι → α) (piv : ι → WTerm) (hinj : Function.Injective rk)
    (hdiag : ∀ i, wformCoeff (piv i) (f i) ≠ 0)
    (htri : ∀ i j, rk i < rk j → wformCoeff (piv i) (f j) = 0) :
    LinearIndependent ℝ (fun i ↦ evalWForm (f i)) := by
  rw [linearIndependent_iffₛ]; intro l₁ l₂ hl
  suffices hd : l₁ - l₂ = 0 from sub_eq_zero.mp hd
  by_contra hne; let d := l₁ - l₂
  have hsupp : (d.support.image rk).Nonempty := (Finsupp.support_nonempty_iff.mpr hne).image rk
  rcases Finset.mem_image.mp ((d.support.image rk).min'_mem hsupp) with ⟨i₀, hi₀, hrk₀⟩
  let φ : (ι →₀ ℝ) →ₗ[ℝ] ℝ :=
    (wtermCoeffLinear (piv i₀)).comp (Finsupp.linearCombination ℝ (fun i ↦ evalWForm (f i)))
  have hφ0 : φ d = 0 := by
    change φ (l₁ - l₂) = 0; rw [map_sub, LinearMap.comp_apply, LinearMap.comp_apply, hl, sub_self]
  have hφsum : φ d = ∑ j ∈ d.support, d j * (wformCoeff (piv i₀) (f j) : ℝ) := by
    simp [φ, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  rw [hφsum, Finset.sum_eq_single i₀] at hφ0
  · exact (Finsupp.mem_support_iff.mp hi₀)
      ((mul_eq_zero.mp hφ0).resolve_right (Int.cast_ne_zero.mpr (hdiag i₀)))
  · intro j hj hjne
    have hlt : rk i₀ < rk j := lt_of_le_of_ne
      (hrk₀.trans_le ((d.support.image rk).min'_le (rk j) (Finset.mem_image_of_mem rk hj)))
      (fun heq ↦ hjne (hinj heq).symm)
    simp [htri i₀ j hlt]
  · intro hnot; exact absurd hi₀ hnot

/-- Any `WForm` family indexed by a linearly ordered type `ι` with diagonal nonzero pivot
coefficients and vanishing pivot coefficients strictly above each index is `ℝ`-linearly independent
after `evalWForm`. -/
theorem linearIndependent_evalWForm_of_triangular {ι : Type*} [LinearOrder ι] (f : ι → WForm)
    (piv : ι → WTerm) (hdiag : ∀ i, wformCoeff (piv i) (f i) ≠ 0)
    (htri : ∀ i j, i < j → wformCoeff (piv i) (f j) = 0) :
    LinearIndependent ℝ (fun i ↦ evalWForm (f i)) :=
  linearIndependent_evalWForm_of_order f id piv Function.injective_id hdiag htri

/-- Computable upper-triangularity test on pre-evaluated `(WForm, pivot)` pairs. -/
@[expose]
def checkTriangularForms : List (WForm × WTerm) → Bool
  | [] => true
  | (wf, t) :: rest =>
    (wformCoeff t wf != 0) && rest.all (fun gp ↦ wformCoeff t gp.1 == 0) &&
      checkTriangularForms rest

/-- Computable certificate checking that `pivs` covers `Fin m` and is upper-triangular for `f`. -/
@[expose]
def isValidTriangularPivots (m : ℕ) (f : Fin m → WForm) (pivs : List (Fin m × WTerm)) : Bool :=
  (List.finRange m).all (fun k ↦ pivs.any (fun p ↦ p.1 == k)) &&
    checkTriangularForms (pivs.map fun p ↦ (f p.1, p.2))

private theorem checkTriangularForms_get (ps : List (WForm × WTerm))
    (h : checkTriangularForms ps = true) :
    (∀ (n : ℕ) (hn : n < ps.length), wformCoeff ps[n].2 ps[n].1 ≠ 0) ∧
      (∀ (r s : ℕ) (hr : r < ps.length) (hs : s < ps.length),
        r < s → wformCoeff ps[r].2 ps[s].1 = 0) := by
  induction ps with
  | nil => simp
  | cons hd rest ih =>
    rcases hd with ⟨wf, t⟩
    simp only [checkTriangularForms, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true,
      beq_iff_eq] at h
    rcases h with ⟨⟨hd0, hrest⟩, htail⟩; rcases ih htail with ⟨ihd, iht⟩
    refine ⟨fun n hn ↦ ?_, fun r s hr hs hrs ↦ ?_⟩
    · cases n with | zero => exact hd0 | succ n' => exact ihd n' (Nat.lt_of_succ_lt_succ hn)
    · cases r with
      | zero =>
        cases s with
        | zero => exact absurd hrs (lt_irrefl _)
        | succ s' => exact hrest (rest[s']'(Nat.lt_of_succ_lt_succ hs)) (List.getElem_mem _)
      | succ r' =>
        cases s with
        | zero => exact absurd hrs (Nat.not_lt_zero _)
        | succ s' =>
          exact iht r' s' (Nat.lt_of_succ_lt_succ hr) (Nat.lt_of_succ_lt_succ hs)
            (Nat.lt_of_succ_lt_succ hrs)

/-- Computable pivot-list linear-independence criterion: if `isValidTriangularPivots m f pivs`
evaluates to `true`, then `fun k ↦ evalWForm (f k)` is `ℝ`-linearly independent in `spatialOp`. -/
theorem linearIndependent_evalWForm_of_pivots {m : ℕ} (f : Fin m → WForm)
    (pivs : List (Fin m × WTerm)) (h : isValidTriangularPivots m f pivs = true) :
    LinearIndependent ℝ (fun k ↦ evalWForm (f k)) := by
  simp only [isValidTriangularPivots, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    beq_iff_eq] at h
  rcases h with ⟨hcov, htri⟩
  rcases checkTriangularForms_get (pivs.map fun p ↦ (f p.1, p.2)) htri with ⟨hdiag, hupp⟩
  have hex (k : Fin m) : ∃ (n : ℕ) (hn : n < pivs.length), pivs[n].1 = k := by
    rcases hcov k (List.mem_finRange k) with ⟨p, hp, rfl⟩
    rcases List.mem_iff_getElem.mp hp with ⟨n, hn, rfl⟩; exact ⟨n, hn, rfl⟩
  choose idx hlt hidx using hex
  refine linearIndependent_evalWForm_of_order f idx (fun k ↦ (pivs[idx k]'(hlt k)).2)
    (fun i j hij ↦ ?_) (fun k ↦ ?_) (fun i j hij ↦ ?_)
  · have hi := hidx i; have hj := hidx j; simp only [hij] at hi; exact hi.symm.trans hj
  · have hd := hdiag (idx k) (by simp [hlt k])
    simp only [List.getElem_map, hidx k] at hd; exact hd
  · have hu := hupp (idx i) (idx j) (by simp [hlt i]) (by simp [hlt j]) hij
    simp only [List.getElem_map, hidx j] at hu; exact hu

/-! ### 2. General PBW Normal-Ordering Theorem on `recOp` -/

/-- `ℝ`-submodule of `spatialOp` spanned by all unordered recursion-operator products
`(l.map recOp).prod` of word length at most `n`. -/
@[expose]
noncomputable def recOpWordSpan (n : ℕ) : Submodule ℝ spatialOp :=
  Submodule.span ℝ { R : spatialOp | ∃ l : List (Fin 9), l.length ≤ n ∧ (l.map recOp).prod = R }

/-- `ℝ`-submodule of `spatialOp` spanned by all nondecreasingly ordered recursion-operator products
`(l.map recOp).prod` (`l.SortedLE`) of word length at most `n`. -/
@[expose]
noncomputable def recOpOrderedSpan (n : ℕ) : Submodule ℝ spatialOp :=
  Submodule.span ℝ
    { R : spatialOp | ∃ l : List (Fin 9), l.SortedLE ∧ l.length ≤ n ∧ (l.map recOp).prod = R }

private theorem recOpOrderedSpan_mono {m n : ℕ} (hmn : m ≤ n) :
    recOpOrderedSpan m ≤ recOpOrderedSpan n :=
  Submodule.span_mono fun _ ⟨l, hs, hl, hR⟩ ↦ ⟨l, hs, hl.trans hmn, hR⟩
private theorem mul_recOp_mem_wordSpan (b : Fin 9) {d : ℕ} {x : spatialOp}
    (hx : x ∈ recOpWordSpan d) : recOp b * x ∈ recOpWordSpan (d + 1) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨u, hu, rfl⟩; exact Submodule.subset_span ⟨b :: u, Nat.succ_le_succ hu, rfl⟩
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add y z _ _ ihy ihz => rw [mul_add]; exact Submodule.add_mem _ ihy ihz
  | smul r y _ ihy => rw [mul_smul_comm]; exact Submodule.smul_mem _ r ihy
private def bracketEntry (i j : Fin 9) : ℤ × Option (Fin 9) :=
  if i.val < j.val then
    let t := ptGenTerm i.val j.val
    if hk : t.1.2.val < 9 then (t.1.1, some ⟨t.1.2.val, hk⟩)
    else if t.1.2.val = 9 then (-t.1.1, none) else (0, none)
  else if j.val < i.val then
    let t := ptGenTerm j.val i.val
    if hk : t.1.2.val < 9 then (-t.1.1, some ⟨t.1.2.val, hk⟩)
    else if t.1.2.val = 9 then (t.1.1, none) else (0, none)
  else (0, none)
private theorem wformRecBracket_eq_entry :
    ∀ i j : Fin 9, wformRecBracket i j =
      match bracketEntry i j with
      | (c, none) => wformSmul c wformOne
      | (c, some k) => wformSmul c (wformRec k) := by decide
private theorem comm_recOp_mul_prod_mem_wordSpan (a b : Fin 9) (u : List (Fin 9)) :
    (recOp a * recOp b - recOp b * recOp a) * (u.map recOp).prod ∈
      recOpWordSpan (u.length + 1) := by
  have hev := congrArg evalWForm (wformRecBracket_eq_entry a b)
  rw [evalWForm_wformRecBracket, ← comm_recOp_eq] at hev; rw [hev]
  rcases bracketEntry a b with ⟨c, _ | k⟩
  · simp only [evalWForm_smul, evalWForm_one, smul_mul_assoc, one_mul]
    exact Submodule.smul_mem _ (c : ℝ) (Submodule.subset_span ⟨u, Nat.le_succ u.length, rfl⟩)
  · simp only [evalWForm_smul, evalWForm_wformRec, smul_mul_assoc]
    exact Submodule.smul_mem _ (c : ℝ) (Submodule.subset_span ⟨k :: u, le_rfl, rfl⟩)
private theorem recOp_mul_sub_orderedInsert_mem_wordSpan (a : Fin 9) (s : List (Fin 9)) :
    recOp a * (s.map recOp).prod - ((s.orderedInsert (· ≤ ·) a).map recOp).prod ∈
      recOpWordSpan s.length := by
  induction s with
  | nil =>
    simp only [List.orderedInsert_nil, List.map_nil, List.map_cons, List.prod_nil, List.prod_cons,
      sub_self]; exact Submodule.zero_mem _
  | cons b s' ih =>
    by_cases hab : a ≤ b
    · rw [List.orderedInsert_cons_of_le (· ≤ ·) s' hab]
      simp only [List.map_cons, List.prod_cons, sub_self]; exact Submodule.zero_mem _
    · rw [List.orderedInsert_of_not_le (· ≤ ·) s' hab]
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      have hdecomp : recOp a * (recOp b * (s'.map recOp).prod) -
          recOp b * ((s'.orderedInsert (· ≤ ·) a).map recOp).prod =
        (recOp a * recOp b - recOp b * recOp a) * (s'.map recOp).prod +
          recOp b * (recOp a * (s'.map recOp).prod -
            ((s'.orderedInsert (· ≤ ·) a).map recOp).prod) := by noncomm_ring
      rw [hdecomp]
      exact Submodule.add_mem _ (comm_recOp_mul_prod_mem_wordSpan a b s')
        (mul_recOp_mem_wordSpan b ih)

/-- Normal-ordering a nonempty word `(a :: l)` via `List.insertionSort (· ≤ ·)` changes
`((a :: l).map recOp).prod` only by lower-order terms in `recOpWordSpan l.length`. -/
theorem recOp_prod_sub_insertionSort_mem_wordSpan (a : Fin 9) (l : List (Fin 9)) :
    ((a :: l).map recOp).prod - (((a :: l).insertionSort (· ≤ ·)).map recOp).prod ∈
      recOpWordSpan l.length := by
  induction l generalizing a with
  | nil =>
    simp only [List.insertionSort_cons, List.insertionSort_nil, List.orderedInsert_nil, sub_self]
    exact Submodule.zero_mem _
  | cons b l' ih =>
    rw [List.insertionSort_cons]
    have hdecomp : ((a :: b :: l').map recOp).prod -
        ((((b :: l').insertionSort (· ≤ ·)).orderedInsert (· ≤ ·) a).map recOp).prod =
      recOp a * (((b :: l').map recOp).prod -
          (((b :: l').insertionSort (· ≤ ·)).map recOp).prod) +
        (recOp a * (((b :: l').insertionSort (· ≤ ·)).map recOp).prod -
          ((((b :: l').insertionSort (· ≤ ·)).orderedInsert (· ≤ ·) a).map recOp).prod) := by
      simp only [List.map_cons, List.prod_cons, mul_sub]; abel
    rw [hdecomp]
    have h2 := recOp_mul_sub_orderedInsert_mem_wordSpan a ((b :: l').insertionSort (· ≤ ·))
    rw [List.length_insertionSort] at h2
    exact Submodule.add_mem _ (mul_recOp_mem_wordSpan a (ih b)) h2

/-- **General PBW ordering lemma**: for every word `l : List (Fin 9)` of length at most `n`, the
product `(l.map recOp).prod` belongs to the `ℝ`-span `recOpOrderedSpan n` of nondecreasingly
ordered products `i₁ ≤ ⋯ ≤ i_k` of length `≤ n`. -/
theorem recOp_prod_mem_orderedSpan {n : ℕ} {l : List (Fin 9)} (hl : l.length ≤ n) :
    (l.map recOp).prod ∈ recOpOrderedSpan n := by
  have hmain : ∀ k : ℕ, ∀ u : List (Fin 9), u.length = k →
      (u.map recOp).prod ∈ recOpOrderedSpan k := fun k ↦
    Nat.strongRecOn k fun k ih u hu ↦ by
      cases u with
      | nil => subst hu; exact Submodule.subset_span ⟨[], List.sortedLE_nil, le_rfl, rfl⟩
      | cons a tail =>
        subst hu
        have hdiff := recOp_prod_sub_insertionSort_mem_wordSpan a tail
        have hlow : recOpWordSpan tail.length ≤ recOpOrderedSpan (a :: tail).length := by
          refine Submodule.span_le.mpr ?_; rintro _ ⟨v, hv, rfl⟩
          exact recOpOrderedSpan_mono (hv.trans (Nat.le_succ _))
            (ih v.length (Nat.lt_succ_of_le hv) v rfl)
        have hsort_mem : (((a :: tail).insertionSort (· ≤ ·)).map recOp).prod ∈
            recOpOrderedSpan (a :: tail).length :=
          Submodule.subset_span ⟨(a :: tail).insertionSort (· ≤ ·),
            List.sortedLE_insertionSort, (List.length_insertionSort (· ≤ ·) (a :: tail)).le, rfl⟩
        have hadd := Submodule.add_mem _ (hlow hdiff) hsort_mem
        rwa [sub_add_cancel] at hadd
  exact recOpOrderedSpan_mono hl (hmain l.length l rfl)

/-- Unordered and nondecreasingly ordered recursion-operator spans of length `≤ n` coincide. -/
theorem recOpWordSpan_eq_orderedSpan (n : ℕ) : recOpWordSpan n = recOpOrderedSpan n := by
  refine le_antisymm (Submodule.span_le.mpr ?_)
    (Submodule.span_mono fun _ ⟨l, _, hl, hR⟩ ↦ ⟨l, hl, hR⟩)
  rintro _ ⟨l, hl, rfl⟩; exact recOp_prod_mem_orderedSpan hl

/-! ### 3. Fifty-Element Second-Order Basis (`sec22BasisOp`) and Spanning -/

/-- Word table for the fifty up-to-second-order recursion basis elements (`0..48` list the 49
ordered monomials of degree 1 and 2, and `49` represents the unit `1`). -/
@[expose]
def sec22Word (k : Fin 50) : List (Fin 9) :=
  match k.val with
  | 0 => [0] | 1 => [0, 0] | 2 => [1] | 3 => [0, 1] | 4 => [1, 1] | 5 => [2]
  | 6 => [0, 2] | 7 => [1, 2] | 8 => [2, 2] | 9 => [0, 3] | 10 => [1, 3] | 11 => [3, 3]
  | 12 => [0, 4] | 13 => [1, 4] | 14 => [2, 4] | 15 => [3, 4] | 16 => [4, 4] | 17 => [5]
  | 18 => [0, 5] | 19 => [1, 5] | 20 => [2, 5] | 21 => [3, 5] | 22 => [4, 5] | 23 => [5, 5]
  | 24 => [0, 6] | 25 => [1, 6] | 26 => [2, 6] | 27 => [3, 6] | 28 => [4, 6] | 29 => [6, 6]
  | 30 => [7] | 31 => [0, 7] | 32 => [1, 7] | 33 => [2, 7] | 34 => [3, 7] | 35 => [4, 7]
  | 36 => [5, 7] | 37 => [6, 7] | 38 => [7, 7] | 39 => [8] | 40 => [0, 8] | 41 => [1, 8]
  | 42 => [2, 8] | 43 => [3, 8] | 44 => [4, 8] | 45 => [5, 8] | 46 => [6, 8] | 47 => [7, 8]
  | 48 => [8, 8] | _ => []

/-- Normal-form `WForm` product of a word of recursion-operator indices `w : List (Fin 9)`. -/
@[expose]
def wformWord (w : List (Fin 9)) : WForm := w.foldr (fun i ↦ wformMul (wformRec i)) wformOne

/-- Evaluating `wformWord w` yields the spatial operator product `(w.map recOp).prod`. -/
@[simp] theorem evalWForm_wformWord (w : List (Fin 9)) :
    evalWForm (wformWord w) = (w.map recOp).prod := by
  induction w with
  | nil => simp [wformWord]
  | cons i tl ih =>
    rw [wformWord, List.foldr_cons, evalWForm_mul, evalWForm_wformRec, ← wformWord, ih]; rfl

/-- Normal-form `WForm` family for the fifty-element up-to-second-order recursion basis. -/
@[expose]
def wformSec22 (k : Fin 50) : WForm := wformWord (sec22Word k)
/-- The fifty-element basis of up-to-second-order recursion operator monomials in `spatialOp`. -/
@[expose]
noncomputable def sec22BasisOp (k : Fin 50) : spatialOp := ((sec22Word k).map recOp).prod
/-- Evaluating `wformSec22 k` recovers `sec22BasisOp k`. -/
@[simp] theorem evalWForm_wformSec22 (k : Fin 50) : evalWForm (wformSec22 k) = sec22BasisOp k :=
  evalWForm_wformWord (sec22Word k)

private theorem sub_mem_span_sec22 {x y : spatialOp}
    (hx : x ∈ Submodule.span ℝ (Set.range sec22BasisOp))
    (hy : y ∈ Submodule.span ℝ (Set.range sec22BasisOp)) :
    x - y ∈ Submodule.span ℝ (Set.range sec22BasisOp) := by
  have h : x - y = x + (-1 : ℝ) • y := by rw [neg_smul, one_smul, ← sub_eq_add_neg]
  rw [h]; exact Submodule.add_mem _ hx (Submodule.smul_mem _ (-1) hy)
private def findSec22Pair (i j : Fin 9) : Fin 50 :=
  ((List.finRange 50).find? (fun k ↦ sec22Word k == [i, j])).getD 0
private theorem sec22Word_findSec22Pair :
    ∀ i j : Fin 9, i ≤ j → (i, j) ≠ (2, 3) → (i, j) ≠ (5, 6) →
      sec22Word (findSec22Pair i j) = [i, j] := by decide
private theorem sec22BasisOp_pair_mem {i j : Fin 9} (hk : ∃ k : Fin 50, sec22Word k = [i, j]) :
    recOp i * recOp j ∈ Submodule.span ℝ (Set.range sec22BasisOp) := by
  rcases hk with ⟨k, hk⟩; refine Submodule.subset_span ⟨k, ?_⟩; simp [sec22BasisOp, hk]

/-- The multiplicative identity `1` belongs to `Submodule.span ℝ (Set.range sec22BasisOp)`. -/
theorem one_mem_span_sec22BasisOp : (1 : spatialOp) ∈ Submodule.span ℝ (Set.range sec22BasisOp) :=
  Submodule.subset_span ⟨49, by simp [sec22BasisOp, sec22Word]⟩

private theorem ordered_mul_mem_span_sec22BasisOp {i j : Fin 9} (hij : i ≤ j) :
    recOp i * recOp j ∈ Submodule.span ℝ (Set.range sec22BasisOp) := by
  by_cases h23 : (i, j) = (2, 3)
  · rcases Prod.mk.inj h23 with ⟨rfl, rfl⟩; rw [recOp_two_mul_three_eq]
    exact sub_mem_span_sec22 (sec22BasisOp_pair_mem ⟨13, rfl⟩) (sec22BasisOp_pair_mem ⟨24, rfl⟩)
  · by_cases h56 : (i, j) = (5, 6)
    · rcases Prod.mk.inj h56 with ⟨rfl, rfl⟩; rw [recOp_five_mul_six_eq]
      exact sub_mem_span_sec22 (sec22BasisOp_pair_mem ⟨35, rfl⟩) (sec22BasisOp_pair_mem ⟨43, rfl⟩)
    · exact sec22BasisOp_pair_mem ⟨findSec22Pair i j, sec22Word_findSec22Pair i j hij h23 h56⟩

/-- Every recursion operator `recOp i` (`i : Fin 9`) belongs to
`Submodule.span ℝ (Set.range sec22BasisOp)`. -/
theorem recOp_mem_span_sec22BasisOp (i : Fin 9) :
    recOp i ∈ Submodule.span ℝ (Set.range sec22BasisOp) := by
  have hsingle (k : Fin 50) : ((sec22Word k).map recOp).prod ∈
      Submodule.span ℝ (Set.range sec22BasisOp) := Submodule.subset_span ⟨k, rfl⟩
  have hdiff {a b c d : Fin 9} (h1 : ∃ k, sec22Word k = [a, b]) (h2 : ∃ k, sec22Word k = [c, d]) :
      -recOp a * recOp b + recOp c * recOp d ∈ Submodule.span ℝ (Set.range sec22BasisOp) := by
    have heq : -recOp a * recOp b + recOp c * recOp d = recOp c * recOp d - recOp a * recOp b := by
      rw [neg_mul]; abel
    rw [heq]; exact sub_mem_span_sec22 (sec22BasisOp_pair_mem h2) (sec22BasisOp_pair_mem h1)
  rcases (by fin_cases i <;> simp :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa [sec22Word] using hsingle 0
  · simpa [sec22Word] using hsingle 2
  · simpa [sec22Word] using hsingle 5
  · rw [recOp_three_eq]; exact hdiff ⟨31, rfl⟩ ⟨19, rfl⟩
  · rw [recOp_four_eq]; exact hdiff ⟨40, rfl⟩ ⟨20, rfl⟩
  · simpa [sec22Word] using hsingle 17
  · rw [recOp_six_eq]; exact hdiff ⟨41, rfl⟩ ⟨33, rfl⟩
  · simpa [sec22Word] using hsingle 30
  · simpa [sec22Word] using hsingle 39

private theorem sec22Word_sorted_and_len :
    ∀ k : Fin 50, decide ((sec22Word k).SortedLE ∧ (sec22Word k).length ≤ 2) = true := by decide

/-- `sec22BasisOp` spans the exact submodule `recOpOrderedSpan 2` of nondecreasingly ordered
recursion-operator products of length at most `2`. -/
theorem span_sec22BasisOp_eq_recOpOrderedSpan_two :
    Submodule.span ℝ (Set.range sec22BasisOp) = recOpOrderedSpan 2 := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨k, rfl⟩
    rcases of_decide_eq_true (sec22Word_sorted_and_len k) with ⟨hs, hlen⟩
    exact Submodule.subset_span ⟨sec22Word k, hs, hlen, rfl⟩
  · rintro _ ⟨l, hs, hlen, rfl⟩
    rcases l with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    · simpa using one_mem_span_sec22BasisOp
    · simpa using recOp_mem_span_sec22BasisOp a
    · rw [List.sortedLE_cons] at hs
      simpa using ordered_mul_mem_span_sec22BasisOp (hs.1 b List.mem_cons_self)
    · simp only [List.length_cons] at hlen; omega

/-- `sec22BasisOp` spans the full submodule `recOpWordSpan 2` of all unordered recursion-operator
products of length at most `2`. -/
theorem span_sec22BasisOp_eq_recOpWordSpan_two :
    Submodule.span ℝ (Set.range sec22BasisOp) = recOpWordSpan 2 := by
  rw [span_sec22BasisOp_eq_recOpOrderedSpan_two, recOpWordSpan_eq_orderedSpan]

/-- Every product `recOp i * recOp j` (for arbitrary `i j : Fin 9`, ordered or unordered) lies in
`Submodule.span ℝ (Set.range sec22BasisOp)`. -/
theorem recOp_mul_mem_span_sec22BasisOp (i j : Fin 9) :
    recOp i * recOp j ∈ Submodule.span ℝ (Set.range sec22BasisOp) := by
  rw [span_sec22BasisOp_eq_recOpWordSpan_two]; exact Submodule.subset_span ⟨[i, j], le_rfl, by simp⟩

private def sec22Pivots : List (Fin 50 × WTerm) :=
  [(0, ⟨0,1,0,0,0,0,0⟩), (1, ⟨0,2,0,0,0,0,0⟩), (2, ⟨0,0,1,0,0,0,0⟩), (3, ⟨0,1,1,0,0,0,0⟩),
   (4, ⟨0,0,2,0,0,0,0⟩), (5, ⟨0,0,0,1,0,0,0⟩), (6, ⟨0,1,0,1,0,0,0⟩), (7, ⟨0,0,1,1,0,0,0⟩),
   (8, ⟨0,0,0,2,0,0,0⟩), (9, ⟨0,1,1,0,1,0,0⟩), (10, ⟨0,0,2,0,1,0,0⟩), (11, ⟨0,0,2,0,2,0,0⟩),
   (12, ⟨0,1,0,1,1,0,0⟩), (13, ⟨0,0,1,1,1,0,0⟩), (14, ⟨0,0,0,2,1,0,0⟩), (15, ⟨0,0,1,1,2,0,0⟩),
   (16, ⟨0,0,0,2,2,0,0⟩), (17, ⟨0,0,0,0,1,0,0⟩), (18, ⟨0,1,0,0,1,0,0⟩), (19, ⟨0,0,1,0,1,0,0⟩),
   (20, ⟨0,0,0,1,1,0,0⟩), (21, ⟨0,0,1,0,2,0,0⟩), (22, ⟨0,0,0,1,2,0,0⟩), (23, ⟨0,0,0,0,2,0,0⟩),
   (24, ⟨0,1,0,1,0,1,0⟩), (25, ⟨0,0,1,1,0,1,0⟩), (26, ⟨0,0,0,2,0,1,0⟩), (27, ⟨0,0,1,1,1,1,0⟩),
   (28, ⟨0,0,0,2,1,1,0⟩), (29, ⟨0,0,0,2,0,2,0⟩), (30, ⟨0,0,0,0,0,1,0⟩), (31, ⟨0,1,0,0,0,1,0⟩),
   (32, ⟨0,0,1,0,0,1,0⟩), (33, ⟨0,0,0,1,0,1,0⟩), (34, ⟨0,0,1,0,1,1,0⟩), (35, ⟨0,0,0,1,1,1,0⟩),
   (36, ⟨0,0,0,0,1,1,0⟩), (37, ⟨0,0,0,1,0,2,0⟩), (38, ⟨0,0,0,0,0,2,0⟩), (39, ⟨0,0,0,0,0,0,1⟩),
   (40, ⟨0,1,0,0,0,0,1⟩), (41, ⟨0,0,1,0,0,0,1⟩), (42, ⟨0,0,0,1,0,0,1⟩), (43, ⟨0,0,1,0,1,0,1⟩),
   (44, ⟨0,0,0,1,1,0,1⟩), (45, ⟨0,0,0,0,1,0,1⟩), (46, ⟨0,0,0,1,0,1,1⟩), (47, ⟨0,0,0,0,0,1,1⟩),
   (48, ⟨0,0,0,0,0,0,2⟩), (49, ⟨0,0,0,0,0,0,0⟩)]

private theorem isValidTriangularPivots_wformSec22 :
    isValidTriangularPivots 50 wformSec22 sec22Pivots = true := by decide

/-- The fifty basis operators `sec22BasisOp : Fin 50 → spatialOp` are `ℝ`-linearly independent. -/
theorem linearIndependent_sec22BasisOp : LinearIndependent ℝ sec22BasisOp := by
  have hli := linearIndependent_evalWForm_of_pivots wformSec22 sec22Pivots
    isValidTriangularPivots_wformSec22
  simpa only [evalWForm_wformSec22] using hli

/-- The `ℝ`-span of `sec22BasisOp` (equivalently `recOpWordSpan 2`) has exact dimension `50`. -/
theorem finrank_span_sec22BasisOp :
    Module.finrank ℝ (Submodule.span ℝ (Set.range sec22BasisOp)) = 50 := by
  rw [finrank_span_eq_card linearIndependent_sec22BasisOp, Fintype.card_fin]

/-! ### 4. All 22 Mixed Second-to-Third-Order Dependencies -/

private def wRec2 (i j : Fin 9) : WForm := wformMul (wformRec i) (wformRec j)
private def wRec3 (i j k : Fin 9) : WForm :=
  wformMul (wformRec i) (wformMul (wformRec j) (wformRec k))
private def wNeg3 (i j k : Fin 9) : WForm := wformSmul (-1) (wRec3 i j k)

@[simp] private theorem evalWForm_wRec2 (i j : Fin 9) :
    evalWForm (wRec2 i j) = recOp i * recOp j := by simp [wRec2]
@[simp] private theorem evalWForm_wRec3 (i j k : Fin 9) :
    evalWForm (wRec3 i j k) = recOp i * recOp j * recOp k := by simp [wRec3, mul_assoc]
@[simp] private theorem evalWForm_wNeg3 (i j k : Fin 9) :
    evalWForm (wNeg3 i j k) = -recOp i * recOp j * recOp k := by
  rw [wNeg3, evalWForm_smul, evalWForm_wRec3, Int.cast_neg, Int.cast_one, neg_smul, one_smul,
    neg_mul, neg_mul]
private theorem eq_of_wform (f g : WForm) (h : f = g) : evalWForm f = evalWForm g :=
  congrArg evalWForm h
private theorem d23 (a b i j k p q r : Fin 9)
    (h : wRec2 a b = wformAdd (wNeg3 i j k) (wRec3 p q r)) :
    recOp a * recOp b = -recOp i * recOp j * recOp k + recOp p * recOp q * recOp r := by
  simpa using congrArg evalWForm h

/-- Mixed second-to-third-order dependency for `recOp 0 * recOp 3`. -/
theorem recOp_zero_mul_three_eq : recOp 0 * recOp 3 =
    -recOp 0 * recOp 0 * recOp 7 + recOp 0 * recOp 1 * recOp 5 := d23 0 3 0 0 7 0 1 5 (by decide)
/-- Mixed second-to-third-order dependency for `recOp 3 * recOp 3`. -/
theorem recOp_three_mul_three_eq :
    recOp 3 * recOp 3 = -recOp 0 * recOp 3 * recOp 7 + recOp 1 * recOp 3 * recOp 5 -
        recOp 1 * recOp 7 - recOp 0 * recOp 5 := by
  simpa using eq_of_wform (wRec2 3 3)
    (wformSub (wformSub (wformAdd (wNeg3 0 3 7) (wRec3 1 3 5)) (wRec2 1 7)) (wRec2 0 5)) (by decide)
/-- Mixed second-to-third-order dependency for `recOp 1 * recOp 3`. -/
theorem recOp_one_mul_three_eq : recOp 1 * recOp 3 =
    -recOp 0 * recOp 1 * recOp 7 + recOp 1 * recOp 1 * recOp 5 := d23 1 3 0 1 7 1 1 5 (by decide)
/-- Mixed second-to-third-order dependency for `recOp 3 * recOp 4`. -/
theorem recOp_three_mul_four_eq : recOp 3 * recOp 4 =
    -recOp 0 * recOp 4 * recOp 7 + recOp 1 * recOp 4 * recOp 5 - recOp 1 * recOp 8 := by
  simpa using eq_of_wform (wRec2 3 4)
    (wformSub (wformAdd (wNeg3 0 4 7) (wRec3 1 4 5)) (wRec2 1 8)) (by decide)
/-- Mixed second-to-third-order dependency for `recOp 3 * recOp 5`. -/
theorem recOp_three_mul_five_eq : recOp 3 * recOp 5 =
    -recOp 0 * recOp 5 * recOp 7 + recOp 1 * recOp 5 * recOp 5 := d23 3 5 0 5 7 1 5 5 (by decide)
/-- Mixed second-to-third-order dependency for `recOp 3 * recOp 7`. -/
theorem recOp_three_mul_seven_eq : recOp 3 * recOp 7 =
    -recOp 0 * recOp 7 * recOp 7 + recOp 1 * recOp 5 * recOp 7 := d23 3 7 0 7 7 1 5 7 (by decide)
/-- Mixed second-to-third-order dependency for `recOp 3 * recOp 8`. -/
theorem recOp_three_mul_eight_eq : recOp 3 * recOp 8 =
    -recOp 0 * recOp 7 * recOp 8 + recOp 1 * recOp 5 * recOp 8 := d23 3 8 0 7 8 1 5 8 (by decide)

/-- Mixed second-to-third-order dependency for `recOp 0 * recOp 4`. -/
theorem recOp_zero_mul_four_eq : recOp 0 * recOp 4 =
    -recOp 0 * recOp 0 * recOp 8 + recOp 0 * recOp 2 * recOp 5 := d23 0 4 0 0 8 0 2 5 (by decide)
/-- Mixed second-to-third-order dependency for `recOp 1 * recOp 4`. -/
theorem recOp_one_mul_four_eq : recOp 1 * recOp 4 =
    -recOp 0 * recOp 1 * recOp 8 + recOp 1 * recOp 2 * recOp 5 := d23 1 4 0 1 8 1 2 5 (by decide)
/-- Mixed second-to-third-order dependency for `recOp 2 * recOp 4`. -/
theorem recOp_two_mul_four_eq : recOp 2 * recOp 4 =
    -recOp 0 * recOp 2 * recOp 8 + recOp 2 * recOp 2 * recOp 5 := d23 2 4 0 2 8 2 2 5 (by decide)
/-- Mixed second-to-third-order dependency for `recOp 4 * recOp 4`. -/
theorem recOp_four_mul_four_eq :
    recOp 4 * recOp 4 = -recOp 0 * recOp 4 * recOp 8 - recOp 2 * recOp 8 +
        recOp 2 * recOp 4 * recOp 5 - recOp 0 * recOp 5 := by
  simpa using eq_of_wform (wRec2 4 4)
    (wformSub (wformAdd (wformSub (wNeg3 0 4 8) (wRec2 2 8)) (wRec3 2 4 5)) (wRec2 0 5)) (by decide)
/-- Mixed second-to-third-order dependency for `recOp 4 * recOp 5`. -/
theorem recOp_four_mul_five_eq : recOp 4 * recOp 5 =
    -recOp 0 * recOp 5 * recOp 8 + recOp 2 * recOp 5 * recOp 5 := d23 4 5 0 5 8 2 5 5 (by decide)
/-- Mixed second-to-third-order dependency for `recOp 4 * recOp 6`. -/
theorem recOp_four_mul_six_eq : recOp 4 * recOp 6 =
    -recOp 0 * recOp 6 * recOp 8 - recOp 0 * recOp 7 + recOp 2 * recOp 5 * recOp 6 := by
  simpa using eq_of_wform (wRec2 4 6)
    (wformAdd (wformSub (wNeg3 0 6 8) (wRec2 0 7)) (wRec3 2 5 6)) (by decide)
/-- Repaired mixed second-to-third-order dependency for `recOp 4 * recOp 7`. -/
theorem recOp_four_mul_seven_eq : recOp 4 * recOp 7 =
    -recOp 0 * recOp 7 * recOp 8 + recOp 2 * recOp 5 * recOp 7 := d23 4 7 0 7 8 2 5 7 (by decide)
/-- Mixed second-to-third-order dependency for `recOp 4 * recOp 8`. -/
theorem recOp_four_mul_eight_eq : recOp 4 * recOp 8 =
    -recOp 0 * recOp 8 * recOp 8 + recOp 2 * recOp 5 * recOp 8 := d23 4 8 0 8 8 2 5 8 (by decide)

/-- Mixed second-to-third-order dependency for `recOp 0 * recOp 6`. -/
theorem recOp_zero_mul_six_eq : recOp 0 * recOp 6 =
    -recOp 0 * recOp 1 * recOp 8 + recOp 0 * recOp 2 * recOp 7 := d23 0 6 0 1 8 0 2 7 (by decide)
/-- Mixed second-to-third-order dependency for `recOp 1 * recOp 6`. -/
theorem recOp_one_mul_six_eq : recOp 1 * recOp 6 =
    -recOp 1 * recOp 1 * recOp 8 + recOp 1 * recOp 2 * recOp 7 := d23 1 6 1 1 8 1 2 7 (by decide)
/-- Mixed second-to-third-order dependency for `recOp 2 * recOp 6`. -/
theorem recOp_two_mul_six_eq : recOp 2 * recOp 6 =
    -recOp 1 * recOp 2 * recOp 8 + recOp 2 * recOp 2 * recOp 7 := d23 2 6 1 2 8 2 2 7 (by decide)
/-- Mixed second-to-third-order dependency for `recOp 3 * recOp 6`. -/
theorem recOp_three_mul_six_eq : recOp 3 * recOp 6 =
    -recOp 1 * recOp 3 * recOp 8 + recOp 0 * recOp 8 + recOp 2 * recOp 3 * recOp 7 := by
  simpa using eq_of_wform (wRec2 3 6)
    (wformAdd (wformAdd (wNeg3 1 3 8) (wRec2 0 8)) (wRec3 2 3 7)) (by decide)
/-- Mixed second-to-third-order dependency for `recOp 6 * recOp 6`. -/
theorem recOp_six_mul_six_eq :
    recOp 6 * recOp 6 = -recOp 1 * recOp 6 * recOp 8 + recOp 2 * recOp 6 * recOp 7 -
        recOp 2 * recOp 8 - recOp 1 * recOp 7 := by
  simpa using eq_of_wform (wRec2 6 6)
    (wformSub (wformSub (wformAdd (wNeg3 1 6 8) (wRec3 2 6 7)) (wRec2 2 8)) (wRec2 1 7)) (by decide)
/-- Mixed second-to-third-order dependency for `recOp 6 * recOp 7`. -/
theorem recOp_six_mul_seven_eq : recOp 6 * recOp 7 =
    -recOp 1 * recOp 7 * recOp 8 + recOp 2 * recOp 7 * recOp 7 := d23 6 7 1 7 8 2 7 7 (by decide)
/-- Mixed second-to-third-order dependency for `recOp 6 * recOp 8`. -/
theorem recOp_six_mul_eight_eq : recOp 6 * recOp 8 =
    -recOp 1 * recOp 8 * recOp 8 + recOp 2 * recOp 7 * recOp 8 := d23 6 8 1 8 8 2 7 8 (by decide)

/-! ### 5. All 18 Same-Order Third-Order Dependencies -/

private theorem swap_recOp_4_3 : recOp 4 * recOp 3 = recOp 3 * recOp 4 - recOp 6 := by
  simpa using eq_of_wform (wRec2 4 3) (wformSub (wRec2 3 4) (wformRec 6)) (by decide)
private theorem swap_recOp_6_3 : recOp 6 * recOp 3 = recOp 3 * recOp 6 + recOp 4 := by
  simpa using eq_of_wform (wRec2 6 3) (wformAdd (wRec2 3 6) (wformRec 4)) (by decide)
private theorem swap_recOp_6_4 : recOp 6 * recOp 4 = recOp 4 * recOp 6 - recOp 3 := by
  simpa using eq_of_wform (wRec2 6 4) (wformSub (wRec2 4 6) (wformRec 3)) (by decide)
private theorem swap_recOp_6_5 : recOp 6 * recOp 5 = recOp 5 * recOp 6 := by
  simpa using eq_of_wform (wRec2 6 5) (wRec2 5 6) (by decide)
private theorem swap_recOp_7_6 : recOp 7 * recOp 6 = recOp 6 * recOp 7 - recOp 8 := by
  simpa using eq_of_wform (wRec2 7 6) (wformSub (wRec2 6 7) (wformRec 8)) (by decide)
private theorem swap_recOp_8_6 : recOp 8 * recOp 6 = recOp 6 * recOp 8 + recOp 7 := by
  simpa using eq_of_wform (wRec2 8 6) (wformAdd (wRec2 6 8) (wformRec 7)) (by decide)
private theorem swap_recOp_8_7 : recOp 8 * recOp 7 = recOp 7 * recOp 8 := by
  simpa using eq_of_wform (wRec2 8 7) (wRec2 7 8) (by decide)
private theorem r23_right (k : Fin 9) :
    recOp 2 * recOp 3 * recOp k = recOp 1 * recOp 4 * recOp k - recOp 0 * recOp 6 * recOp k := by
  rw [recOp_two_mul_three_eq, sub_mul]
private theorem r56_left (i : Fin 9) :
    recOp i * recOp 5 * recOp 6 = recOp i * recOp 4 * recOp 7 - recOp i * recOp 3 * recOp 8 := by
  rw [mul_assoc, recOp_five_mul_six_eq, mul_sub, ← mul_assoc, ← mul_assoc]

/-- Third-order recursion operator dependency for `recOp 0 * recOp 2 * recOp 3`. -/
theorem recOp_zero_mul_two_mul_three_eq :
    recOp 0 * recOp 2 * recOp 3 = recOp 0 * recOp 1 * recOp 4 - recOp 0 * recOp 0 * recOp 6 := by
  rw [mul_assoc, recOp_two_mul_three_eq, mul_sub, ← mul_assoc, ← mul_assoc]
/-- Repaired third-order recursion operator dependency for `recOp 2 * recOp 3 * recOp 3`. -/
theorem recOp_two_mul_three_mul_three_eq :
    recOp 2 * recOp 3 * recOp 3 =
      recOp 1 * recOp 3 * recOp 4 + recOp 1 * recOp 1 * recOp 8 -
        recOp 1 * recOp 2 * recOp 7 - recOp 0 * recOp 3 * recOp 6 +
        recOp 0 * recOp 0 * recOp 8 - recOp 0 * recOp 2 * recOp 5 := by
  rw [recOp_two_mul_three_eq, sub_mul, mul_assoc (recOp 1), swap_recOp_4_3, mul_sub,
    ← mul_assoc (recOp 1), recOp_one_mul_six_eq, mul_assoc (recOp 0), swap_recOp_6_3, mul_add,
    ← mul_assoc (recOp 0), recOp_zero_mul_four_eq]; noncomm_ring
/-- Third-order recursion operator dependency for `recOp 1 * recOp 2 * recOp 3`. -/
theorem recOp_one_mul_two_mul_three_eq :
    recOp 1 * recOp 2 * recOp 3 = recOp 1 * recOp 1 * recOp 4 - recOp 0 * recOp 1 * recOp 6 := by
  have hc : recOp 1 * recOp 0 = recOp 0 * recOp 1 := by
    simpa using eq_of_wform (wRec2 1 0) (wRec2 0 1) (by decide)
  rw [mul_assoc, recOp_two_mul_three_eq, mul_sub, ← mul_assoc, ← mul_assoc, hc]
/-- Third-order recursion operator dependency for `recOp 2 * recOp 3 * recOp 5`. -/
theorem recOp_two_mul_three_mul_five_eq : recOp 2 * recOp 3 * recOp 5 =
    recOp 1 * recOp 4 * recOp 5 - recOp 0 * recOp 4 * recOp 7 + recOp 0 * recOp 3 * recOp 8 := by
  rw [recOp_two_mul_three_eq, sub_mul, mul_assoc (recOp 0), swap_recOp_6_5, recOp_five_mul_six_eq]
  noncomm_ring
/-- Third-order recursion operator dependency for `recOp 2 * recOp 2 * recOp 3`. -/
theorem recOp_two_mul_two_mul_three_eq :
    recOp 2 * recOp 2 * recOp 3 = recOp 1 * recOp 2 * recOp 4 - recOp 0 * recOp 2 * recOp 6 := by
  have hc1 : recOp 2 * recOp 1 = recOp 1 * recOp 2 := by
    simpa using eq_of_wform (wRec2 2 1) (wRec2 1 2) (by decide)
  have hc0 : recOp 2 * recOp 0 = recOp 0 * recOp 2 := by
    simpa using eq_of_wform (wRec2 2 0) (wRec2 0 2) (by decide)
  rw [mul_assoc, recOp_two_mul_three_eq, mul_sub, ← mul_assoc, ← mul_assoc, hc1, hc0]
/-- Third-order recursion operator dependency for `recOp 2 * recOp 3 * recOp 4`. -/
theorem recOp_two_mul_three_mul_four_eq :
    recOp 2 * recOp 3 * recOp 4 = recOp 1 * recOp 4 * recOp 4 - recOp 0 * recOp 4 * recOp 6 -
        recOp 0 * recOp 0 * recOp 7 + recOp 0 * recOp 1 * recOp 5 := by
  rw [recOp_two_mul_three_eq, sub_mul, mul_assoc (recOp 0), swap_recOp_6_4, mul_sub,
    ← mul_assoc (recOp 0), recOp_zero_mul_three_eq]; noncomm_ring
/-- Third-order recursion operator dependency for `recOp 2 * recOp 3 * recOp 6`. -/
theorem recOp_two_mul_three_mul_six_eq : recOp 2 * recOp 3 * recOp 6 =
    recOp 1 * recOp 4 * recOp 6 - recOp 0 * recOp 6 * recOp 6 := r23_right 6
/-- Third-order recursion operator dependency for `recOp 2 * recOp 3 * recOp 7`. -/
theorem recOp_two_mul_three_mul_seven_eq : recOp 2 * recOp 3 * recOp 7 =
    recOp 1 * recOp 4 * recOp 7 - recOp 0 * recOp 6 * recOp 7 := r23_right 7
/-- Third-order recursion operator dependency for `recOp 2 * recOp 3 * recOp 8`. -/
theorem recOp_two_mul_three_mul_eight_eq : recOp 2 * recOp 3 * recOp 8 =
    recOp 1 * recOp 4 * recOp 8 - recOp 0 * recOp 6 * recOp 8 := r23_right 8

/-- Third-order recursion operator dependency for `recOp 0 * recOp 5 * recOp 6`. -/
theorem recOp_zero_mul_five_mul_six_eq : recOp 0 * recOp 5 * recOp 6 =
    recOp 0 * recOp 4 * recOp 7 - recOp 0 * recOp 3 * recOp 8 := r56_left 0
/-- Third-order recursion operator dependency for `recOp 1 * recOp 5 * recOp 6`. -/
theorem recOp_one_mul_five_mul_six_eq : recOp 1 * recOp 5 * recOp 6 =
    recOp 1 * recOp 4 * recOp 7 - recOp 1 * recOp 3 * recOp 8 := r56_left 1
/-- Third-order recursion operator dependency for `recOp 2 * recOp 5 * recOp 6`. -/
theorem recOp_two_mul_five_mul_six_eq : recOp 2 * recOp 5 * recOp 6 =
    recOp 2 * recOp 4 * recOp 7 - recOp 1 * recOp 4 * recOp 8 + recOp 0 * recOp 6 * recOp 8 := by
  rw [mul_assoc, recOp_five_mul_six_eq, mul_sub, ← mul_assoc, ← mul_assoc, recOp_two_mul_three_eq]
  noncomm_ring
/-- Third-order recursion operator dependency for `recOp 3 * recOp 5 * recOp 6`. -/
theorem recOp_three_mul_five_mul_six_eq : recOp 3 * recOp 5 * recOp 6 =
    recOp 3 * recOp 4 * recOp 7 - recOp 3 * recOp 3 * recOp 8 := r56_left 3
/-- Third-order recursion operator dependency for `recOp 4 * recOp 5 * recOp 6`. -/
theorem recOp_four_mul_five_mul_six_eq :
    recOp 4 * recOp 5 * recOp 6 = recOp 4 * recOp 4 * recOp 7 - recOp 3 * recOp 4 * recOp 8 -
        recOp 1 * recOp 8 * recOp 8 + recOp 2 * recOp 7 * recOp 8 := by
  rw [mul_assoc, recOp_five_mul_six_eq, mul_sub, ← mul_assoc, ← mul_assoc, swap_recOp_4_3, sub_mul,
    recOp_six_mul_eight_eq]; noncomm_ring
/-- Third-order recursion operator dependency for `recOp 5 * recOp 5 * recOp 6`. -/
theorem recOp_five_mul_five_mul_six_eq :
    recOp 5 * recOp 5 * recOp 6 = recOp 4 * recOp 5 * recOp 7 - recOp 3 * recOp 5 * recOp 8 := by
  have hc4 : recOp 5 * recOp 4 = recOp 4 * recOp 5 - recOp 8 := by
    simpa using eq_of_wform (wRec2 5 4) (wformSub (wRec2 4 5) (wformRec 8)) (by decide)
  have hc3 : recOp 5 * recOp 3 = recOp 3 * recOp 5 - recOp 7 := by
    simpa using eq_of_wform (wRec2 5 3) (wformSub (wRec2 3 5) (wformRec 7)) (by decide)
  rw [mul_assoc, recOp_five_mul_six_eq, mul_sub, ← mul_assoc, ← mul_assoc, hc4, hc3, sub_mul,
    sub_mul, swap_recOp_8_7]; noncomm_ring
/-- Repaired third-order recursion operator dependency for `recOp 5 * recOp 6 * recOp 6`. -/
theorem recOp_five_mul_six_mul_six_eq :
    recOp 5 * recOp 6 * recOp 6 =
      recOp 4 * recOp 6 * recOp 7 + recOp 0 * recOp 8 * recOp 8 -
        recOp 2 * recOp 5 * recOp 8 - recOp 3 * recOp 6 * recOp 8 +
        recOp 0 * recOp 7 * recOp 7 - recOp 1 * recOp 5 * recOp 7 := by
  rw [recOp_five_mul_six_eq, sub_mul, mul_assoc (recOp 4), swap_recOp_7_6, mul_sub,
    ← mul_assoc (recOp 4), recOp_four_mul_eight_eq, mul_assoc (recOp 3), swap_recOp_8_6, mul_add,
    ← mul_assoc (recOp 3), recOp_three_mul_seven_eq]; noncomm_ring
/-- Third-order recursion operator dependency for `recOp 5 * recOp 6 * recOp 7`. -/
theorem recOp_five_mul_six_mul_seven_eq :
    recOp 5 * recOp 6 * recOp 7 = recOp 4 * recOp 7 * recOp 7 - recOp 3 * recOp 7 * recOp 8 := by
  rw [recOp_five_mul_six_eq, sub_mul, mul_assoc (recOp 3), swap_recOp_8_7, ← mul_assoc (recOp 3)]
/-- Third-order recursion operator dependency for `recOp 5 * recOp 6 * recOp 8`. -/
theorem recOp_five_mul_six_mul_eight_eq : recOp 5 * recOp 6 * recOp 8 =
    recOp 4 * recOp 7 * recOp 8 - recOp 3 * recOp 8 * recOp 8 := by
  rw [recOp_five_mul_six_eq, sub_mul]

end Papers.arxiv_1712_02117
