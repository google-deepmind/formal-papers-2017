module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Curtis Bright, "A New Form of Williamson's
   Product Theorem", arXiv:1711.07056v1, https://arxiv.org/abs/1711.07056v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied.
   See README.md.
-/

public import Papers.arxiv_1711_07056.GroupRing

/-!
# Even-Order Williamson Product Theorem and `2`-Compression Congruence (`arXiv:1711.07056v1`)

Modulo-`2` reduction of Equations `(1)` and `(2)` for even order `n = 2m`, odd-index coefficient
vanishing, two-solution decomposition at even indices `k = 2i`, Williamson's even-order product
theorem (Theorem 2), and its `2`-compression modulo-`4` corollary (Corollary 1) for Curtis Bright,
*A New Form of Williamson's Product Theorem* (`arXiv:1711.07056v1`,
`williamson-product-theorem.tex`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1711_07056.mod2Hom_posSupportElem_sum_sq_even`,
  `Papers.arxiv_1711_07056.coeff_mod2Hom_posSupportElem_sum_sq_odd_eq_zero`,
  `Papers.arxiv_1711_07056.coeff_mod2Hom_posSupportElem_sum_sq_eq_zero_even`:
  even-order modulo-`2` vanishing of all coefficients in Equations `(1)` and `(2)`.
* `Papers.arxiv_1711_07056.zmod_two_mul_eq_two_mul_even_iff` and
  `Papers.arxiv_1711_07056.coeff_sum_cyclGenMod2_pow_two_even`:
  two-solution characterization `t = i` and `t = i + m` of `u^k = u^{2t}` for `k = 2i`.
* `Papers.arxiv_1711_07056.eightEntries`, `eightPosCount`, `eightNegCount`,
  `even_eightPosCount_even`, `williamson_eight_prod_eq_one_even`:
  eight-entry `±1` counting and product-`1` identity.
* `Papers.arxiv_1711_07056.williamson_product_even_fin`,
  `Papers.arxiv_1711_07056.williamson_product_even`,
  `Papers.arxiv_1711_07056.williamson_product_even_of_eq`,
  `Papers.arxiv_1711_07056.williamson_product_even_matrices`:
  Theorem 2.
* `Papers.arxiv_1711_07056.twoCompression_sum_modEq_four_fin`,
  `Papers.arxiv_1711_07056.twoCompression_sum_modEq_four`,
  `Papers.arxiv_1711_07056.seqCompress_two_sum_modEq_four`,
  `Papers.arxiv_1711_07056.twoCompression_sum_modEq_four_of_isTwoCompression`,
  `Papers.arxiv_1711_07056.twoCompression_sum_dvd_four`: Corollary 1.
* `Papers.arxiv_1711_07056.williamsonSix_product_even` and
  `Papers.arxiv_1711_07056.williamsonSix_twoCompression_sum_modEq_four`: `n = 6` witness checks.

## Source correspondence

* Even-order Equations `(1)` & `(2)` mod `2` (`williamson-product-theorem.tex` lines 108–112):
  `mod2Hom_posSupportElem_sum_sq_even`, `coeff_mod2Hom_posSupportElem_sum_sq_const_even`,
  `coeff_mod2Hom_posSupportElem_sum_sq_odd_eq_zero`,
  `coeff_mod2Hom_posSupportElem_sum_sq_eq_zero_even`.
* Two-solution decomposition & product `= 1` (lines 114–123):
  `zmod_two_mul_eq_two_mul_even_iff`, `coeff_sum_cyclGenMod2_pow_two_even`,
  `even_eightPosCount_even`, `williamson_eight_prod_eq_one_even`.
* Theorem 2 (lines 86–89): `williamson_product_even_fin`, `williamson_product_even`,
  `williamson_product_even_of_eq`, `williamson_product_even_matrices`.
* Corollary 1 (lines 130–144): `eightPosCount_add_eightNegCount`,
  `eightPosCount_sub_eightNegCount`, `twoCompression_sum_modEq_four_fin`,
  `twoCompression_sum_modEq_four`, `seqCompress_two_sum_modEq_four`,
  `twoCompression_sum_modEq_four_of_isTwoCompression`, `twoCompression_sum_dvd_four`.
-/

public section

namespace Papers.arxiv_1711_07056

open Matrix

/-! ### Even-order reduction of Equations `(1)` and `(2)` modulo `2` -/

/-- For even order `n = 2 * m`, Hall's positive-support sum-of-squares identity reduces modulo
`2` to `(p_A + p_B + p_C + p_D) • ∑_{i=0}^{n-1} u^i`. -/
theorem mod2Hom_posSupportElem_sum_sq_even {m : ℕ} {a b c d : Fin (2 * m) → ℤ}
    (hW : Matrix.IsWilliamsonSeq a b c d) :
    mod2Hom (2 * m) (posSupportElem a ^ 2 + posSupportElem b ^ 2 +
        posSupportElem c ^ 2 + posSupportElem d ^ 2) =
      (((posCount a : ℤ) + posCount b + posCount c + posCount d : ℤ) : ZMod 2) •
        allOnesElemMod2 (2 * m) := by
  have h1 := congrArg (mod2Hom (2 * m)) (hall_posSupportElem_sum_sq hW)
  have h2m : (((2 * m : ℕ) : ℤ) : ZMod 2) = 0 := by
    rw [Int.cast_natCast, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 from by decide, zero_mul]
  conv_rhs at h1 =>
    rw [map_add, mod2Hom_zsmul, mod2Hom_zsmul, mod2Hom_allOnesElem, map_one, h2m, zero_smul,
      add_zero, Int.cast_sub, h2m, sub_zero]
  exact h1

/-- Consequently, when `0 < m`, all coefficients of
`mod2Hom (2 * m) (P_A^2 + P_B^2 + P_C^2 + P_D^2)` are equal. -/
theorem coeff_mod2Hom_posSupportElem_sum_sq_const_even {m : ℕ} (hm : 0 < m)
    {a b c d : Fin (2 * m) → ℤ} (hW : Matrix.IsWilliamsonSeq a b c d) (k : ZMod (2 * m)) :
    (mod2Hom (2 * m) (posSupportElem a ^ 2 + posSupportElem b ^ 2 +
        posSupportElem c ^ 2 + posSupportElem d ^ 2)).coeff (Multiplicative.ofAdd k) =
      (((posCount a : ℤ) + posCount b + posCount c + posCount d : ℤ) : ZMod 2) := by
  have : NeZero (2 * m) := ⟨by omega⟩
  rw [mod2Hom_posSupportElem_sum_sq_even hW, MonoidAlgebra.coeff_smul_apply,
    coeff_allOnesElemMod2, smul_eq_mul, mul_one]

/-- No element `(2 * t : ZMod (2 * m))` can equal `(k : ZMod (2 * m))` when `k` is odd. -/
theorem zmod_two_mul_ne_of_odd {m k : ℕ} (hk : Odd k) (t : Fin (2 * m)) :
    (2 * (t : ℕ) : ZMod (2 * m)) ≠ (k : ZMod (2 * m)) := by
  intro h
  have hcast : ((2 * (t : ℕ) : ℕ) : ZMod (2 * m)) = (k : ZMod (2 * m)) := by
    simpa [Nat.cast_mul] using h
  have hmod := (ZMod.natCast_eq_natCast_iff' (2 * (t : ℕ)) k (2 * m)).mp hcast
  have h2 := congrArg (· % 2) hmod
  rw [Nat.mod_mod_of_dvd _ ⟨m, rfl⟩, Nat.mod_mod_of_dvd _ ⟨m, rfl⟩] at h2
  obtain ⟨r, rfl⟩ := hk
  omega

/-- Modulo `2`, every odd-index coefficient of `∑_{x_t = 1} u^{2t}` in `(ZMod 2)[C_{2m}]`
vanishes. -/
theorem coeff_sum_cyclGenMod2_pow_two_odd_eq_zero {m k : ℕ} (hk : Odd k)
    (x : Fin (2 * m) → ℤ) :
    (∑ t : Fin (2 * m) with x t = 1, (cyclGenMod2 (2 * m)) ^ (2 * (t : ℕ))).coeff
        (Multiplicative.ofAdd (k : ZMod (2 * m))) = 0 := by
  rw [coeff_sum_cyclGenMod2_pow_two]
  have hfilt : (Finset.univ.filter fun t : Fin (2 * m) ↦
      x t = 1 ∧ (2 * (t : ℕ) : ZMod (2 * m)) = (k : ZMod (2 * m))) = ∅ := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_and]
    intro _ h
    exact zmod_two_mul_ne_of_odd hk t h
  rw [hfilt]
  simp

/-- Every odd-index coefficient of `mod2Hom (2 * m) (P_A^2 + P_B^2 + P_C^2 + P_D^2)` is `0` in
`ZMod 2`. -/
theorem coeff_mod2Hom_posSupportElem_sum_sq_odd_eq_zero {m k : ℕ} (hk : Odd k)
    (a b c d : Fin (2 * m) → ℤ) :
    (mod2Hom (2 * m) (posSupportElem a ^ 2 + posSupportElem b ^ 2 +
        posSupportElem c ^ 2 + posSupportElem d ^ 2)).coeff
        (Multiplicative.ofAdd (k : ZMod (2 * m))) = 0 := by
  rw [mod2Hom_posSupportElem_sum_sq, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_add,
    MonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
    coeff_sum_cyclGenMod2_pow_two_odd_eq_zero hk, coeff_sum_cyclGenMod2_pow_two_odd_eq_zero hk,
    coeff_sum_cyclGenMod2_pow_two_odd_eq_zero hk, coeff_sum_cyclGenMod2_pow_two_odd_eq_zero hk]
  simp

/-- For even order `2 * m` (`0 < m`), every coefficient of
`mod2Hom (2 * m) (P_A^2 + P_B^2 + P_C^2 + P_D^2)` vanishes in `ZMod 2`. -/
theorem coeff_mod2Hom_posSupportElem_sum_sq_eq_zero_even {m : ℕ} (hm : 0 < m)
    {a b c d : Fin (2 * m) → ℤ} (hW : Matrix.IsWilliamsonSeq a b c d) (k : ZMod (2 * m)) :
    (mod2Hom (2 * m) (posSupportElem a ^ 2 + posSupportElem b ^ 2 +
        posSupportElem c ^ 2 + posSupportElem d ^ 2)).coeff (Multiplicative.ofAdd k) = 0 := by
  have hk := coeff_mod2Hom_posSupportElem_sum_sq_const_even hm hW k
  have h1 := coeff_mod2Hom_posSupportElem_sum_sq_const_even hm hW (1 : ZMod (2 * m))
  have hodd := coeff_mod2Hom_posSupportElem_sum_sq_odd_eq_zero (k := 1) odd_one a b c d
  rw [Nat.cast_one] at hodd
  rw [hk, ← h1, hodd]

/-! ### Two-solution decomposition at even indices `k = 2i` -/

/-- For even order `n = 2 * m` and `i : Fin m`, the congruence `u^{2t} = u^{2i}` in `C_{2m}`
has the two distinct solutions `t = i` and `t = i + m`. -/
theorem zmod_two_mul_eq_two_mul_even_iff {m : ℕ} (i : Fin m) (t : Fin (2 * m)) :
    (2 * (t : ℕ) : ZMod (2 * m)) = (2 * (i : ℕ) : ZMod (2 * m)) ↔
      t = ⟨i.val, by omega⟩ ∨ t = ⟨i.val + m, by omega⟩ := by
  constructor
  · intro h
    have hcast : ((2 * (t : ℕ) : ℕ) : ZMod (2 * m)) = ((2 * (i : ℕ) : ℕ) : ZMod (2 * m)) := by
      simpa [Nat.cast_mul] using h
    have hmod := (ZMod.natCast_eq_natCast_iff' (2 * (t : ℕ)) (2 * (i : ℕ)) (2 * m)).mp hcast
    rw [Nat.mod_eq_of_lt (by omega : 2 * (i : ℕ) < 2 * m)] at hmod
    by_cases htm : (t : ℕ) < m
    · left
      rw [Nat.mod_eq_of_lt (by omega : 2 * (t : ℕ) < 2 * m)] at hmod
      exact Fin.ext (by dsimp; omega)
    · right
      have hsub : 2 * (t : ℕ) = (2 * (t : ℕ) - 2 * m) + 2 * m := by omega
      have hlt : 2 * (t : ℕ) - 2 * m < 2 * m := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hlt] at hmod
      exact Fin.ext (by dsimp; omega)
  · rintro (rfl | rfl)
    · rfl
    · simp only [mul_add, Nat.cast_add]
      have h2m : (2 : ZMod (2 * m)) * (m : ZMod (2 * m)) = 0 := by
        rw [show (2 : ZMod (2 * m)) * (m : ZMod (2 * m)) = ((2 * m : ℕ) : ZMod (2 * m)) by
          push_cast; rfl]
        exact ZMod.natCast_self (2 * m)
      rw [h2m, add_zero]

/-- Explicit coefficient of `∑_{x_t = 1} u^{2t}` at the even index `2 * i` (`0 ≤ i < m`). -/
theorem coeff_sum_cyclGenMod2_pow_two_even {m : ℕ} (x : Fin (2 * m) → ℤ) (i : Fin m) :
    (∑ t : Fin (2 * m) with x t = 1, (cyclGenMod2 (2 * m)) ^ (2 * (t : ℕ))).coeff
        (Multiplicative.ofAdd (2 * (i : ℕ) : ZMod (2 * m))) =
      (if x ⟨i.val, by omega⟩ = 1 then (1 : ZMod 2) else 0) +
        (if x ⟨i.val + m, by omega⟩ = 1 then 1 else 0) := by
  let i₁ : Fin (2 * m) := ⟨i.val, by omega⟩
  let i₂ : Fin (2 * m) := ⟨i.val + m, by omega⟩
  have hne : i₁ ≠ i₂ := fun h ↦ by
    have hv := congrArg Fin.val h
    dsimp [i₁, i₂] at hv
    have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
    omega
  rw [coeff_sum_cyclGenMod2_pow_two]
  have hfilt : (Finset.univ.filter fun t : Fin (2 * m) ↦
      x t = 1 ∧ (2 * (t : ℕ) : ZMod (2 * m)) = (2 * (i : ℕ) : ZMod (2 * m))) =
      (if x i₁ = 1 then {i₁} else ∅) ∪ (if x i₂ = 1 then {i₂} else ∅) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, zmod_two_mul_eq_two_mul_even_iff i t,
      Finset.mem_union]
    constructor
    · rintro ⟨hxt, rfl | rfl⟩
      · left; have hx1 : x i₁ = 1 := hxt; simp only [hx1, ↓reduceIte, Finset.mem_singleton]; rfl
      · right; have hx2 : x i₂ = 1 := hxt; simp only [hx2, ↓reduceIte, Finset.mem_singleton]; rfl
    · rintro (ht | ht)
      · split_ifs at ht with hx1
        · rcases Finset.mem_singleton.mp ht with rfl
          exact ⟨hx1, Or.inl rfl⟩
        · simp at ht
      · split_ifs at ht with hx2
        · rcases Finset.mem_singleton.mp ht with rfl
          exact ⟨hx2, Or.inr rfl⟩
        · simp at ht
  have hdisj : Disjoint (if x i₁ = 1 then ({i₁} : Finset (Fin (2 * m))) else ∅)
      (if x i₂ = 1 then {i₂} else ∅) := by
    split_ifs <;> simp [hne]
  rw [hfilt, Finset.card_union_of_disjoint hdisj, Nat.cast_add]
  split_ifs <;> simp

/-! ### Eight-entry counts `N_+` and `N_-`, even-order product theorem, and `2`-compression -/

/-- The eight entries `(a_i, b_i, c_i, d_i, a_{i+m}, b_{i+m}, c_{i+m}, d_{i+m})` for `0 ≤ i < m`. -/
def eightEntries {m : ℕ} (a b c d : Fin (2 * m) → ℤ) (i : Fin m) : Fin 8 → ℤ
  | ⟨0, _⟩ => a ⟨i.val, by omega⟩
  | ⟨1, _⟩ => b ⟨i.val, by omega⟩
  | ⟨2, _⟩ => c ⟨i.val, by omega⟩
  | ⟨3, _⟩ => d ⟨i.val, by omega⟩
  | ⟨4, _⟩ => a ⟨i.val + m, by omega⟩
  | ⟨5, _⟩ => b ⟨i.val + m, by omega⟩
  | ⟨6, _⟩ => c ⟨i.val + m, by omega⟩
  | ⟨7, _⟩ => d ⟨i.val + m, by omega⟩

@[simp] theorem eightEntries_zero {m : ℕ} (a b c d : Fin (2 * m) → ℤ) (i : Fin m) :
    eightEntries a b c d i 0 = a ⟨i.val, by omega⟩ := by rfl
@[simp] theorem eightEntries_one {m : ℕ} (a b c d : Fin (2 * m) → ℤ) (i : Fin m) :
    eightEntries a b c d i 1 = b ⟨i.val, by omega⟩ := by rfl
@[simp] theorem eightEntries_two {m : ℕ} (a b c d : Fin (2 * m) → ℤ) (i : Fin m) :
    eightEntries a b c d i 2 = c ⟨i.val, by omega⟩ := by rfl
@[simp] theorem eightEntries_three {m : ℕ} (a b c d : Fin (2 * m) → ℤ) (i : Fin m) :
    eightEntries a b c d i 3 = d ⟨i.val, by omega⟩ := by rfl
@[simp] theorem eightEntries_four {m : ℕ} (a b c d : Fin (2 * m) → ℤ) (i : Fin m) :
    eightEntries a b c d i 4 = a ⟨i.val + m, by omega⟩ := by rfl
@[simp] theorem eightEntries_five {m : ℕ} (a b c d : Fin (2 * m) → ℤ) (i : Fin m) :
    eightEntries a b c d i 5 = b ⟨i.val + m, by omega⟩ := by rfl
@[simp] theorem eightEntries_six {m : ℕ} (a b c d : Fin (2 * m) → ℤ) (i : Fin m) :
    eightEntries a b c d i 6 = c ⟨i.val + m, by omega⟩ := by rfl
@[simp] theorem eightEntries_seven {m : ℕ} (a b c d : Fin (2 * m) → ℤ) (i : Fin m) :
    eightEntries a b c d i 7 = d ⟨i.val + m, by omega⟩ := by rfl

/-- Number `N_+` of `1`s among an eight-tuple `v : Fin 8 → ℤ`. -/
def eightPosCount (v : Fin 8 → ℤ) : ℕ :=
  (Finset.univ.filter fun j : Fin 8 ↦ v j = 1).card

/-- Definitional unfolding lemma for `eightPosCount`. -/
theorem eightPosCount_def (v : Fin 8 → ℤ) :
    eightPosCount v = (Finset.univ.filter fun j : Fin 8 ↦ v j = 1).card := by rfl

/-- Number `N_-` of `-1`s among an eight-tuple `v : Fin 8 → ℤ`. -/
def eightNegCount (v : Fin 8 → ℤ) : ℕ :=
  (Finset.univ.filter fun j : Fin 8 ↦ v j = -1).card

/-- Definitional unfolding lemma for `eightNegCount`. -/
theorem eightNegCount_def (v : Fin 8 → ℤ) :
    eightNegCount v = (Finset.univ.filter fun j : Fin 8 ↦ v j = -1).card := by rfl

/-- For any eight `±1` entries, `N_+ + N_- = 8`. -/
theorem eightPosCount_add_eightNegCount {v : Fin 8 → ℤ} (hv : ∀ j : Fin 8, v j = 1 ∨ v j = -1) :
    eightPosCount v + eightNegCount v = 8 := by
  rw [eightPosCount_def, eightNegCount_def]
  have hdisj : Disjoint (Finset.univ.filter fun j : Fin 8 ↦ v j = 1)
      (Finset.univ.filter fun j : Fin 8 ↦ v j = -1) := by
    rw [Finset.disjoint_filter]
    intro j _ h1 h2
    omega
  have hunion : (Finset.univ.filter fun j : Fin 8 ↦ v j = 1) ∪
      (Finset.univ.filter fun j : Fin 8 ↦ v j = -1) = Finset.univ := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact hv j
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]

/-- For any eight `±1` entries, `N_+ - N_- = ∑ j : Fin 8, v j`. -/
theorem eightPosCount_sub_eightNegCount {v : Fin 8 → ℤ} (hv : ∀ j : Fin 8, v j = 1 ∨ v j = -1) :
    (eightPosCount v : ℤ) - (eightNegCount v : ℤ) = ∑ j : Fin 8, v j := by
  have hpos : (eightPosCount v : ℤ) = ∑ j : Fin 8, if v j = 1 then (1 : ℤ) else 0 := by
    rw [eightPosCount_def, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]; simp
  have hneg : (eightNegCount v : ℤ) = ∑ j : Fin 8, if v j = -1 then (1 : ℤ) else 0 := by
    rw [eightNegCount_def, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]; simp
  rw [hpos, hneg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases hv j with h | h <;> simp [h]

private lemma eightPosCount_cast_zmod2 (v : Fin 8 → ℤ) :
    (eightPosCount v : ZMod 2) = ∑ j : Fin 8, if v j = 1 then (1 : ZMod 2) else 0 := by
  rw [eightPosCount_def, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]; simp

private lemma even_eightPosCount_iff_zmod2 (v : Fin 8 → ℤ) :
    Even (eightPosCount v) ↔ (eightPosCount v : ZMod 2) = 0 := by
  rw [even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff]

/-- Every entry of `eightEntries a b c d i` is `±1` for a Williamson sequence `(a, b, c, d)`. -/
theorem eightEntries_pmOne {m : ℕ} {a b c d : Fin (2 * m) → ℤ}
    (hW : Matrix.IsWilliamsonSeq a b c d) (i : Fin m) (j : Fin 8) :
    eightEntries a b c d i j = 1 ∨ eightEntries a b c d i j = -1 := by
  rcases isPmOneSeq_of_isWilliamsonSeq hW with ⟨ha, hb, hc, hd⟩
  rw [isPmOneSeq_iff] at ha hb hc hd
  fin_cases j
  · exact ha _
  · exact hb _
  · exact hc _
  · exact hd _
  · exact ha _
  · exact hb _
  · exact hc _
  · exact hd _

/-- The sum of the eight entries equals the sum of the `2`-compressed entries at index `i`. -/
theorem sum_eightEntries_eq_twoCompression {m : ℕ} (a b c d : Fin (2 * m) → ℤ) (i : Fin m) :
    ∑ j : Fin 8, eightEntries a b c d i j =
      twoCompression a i + twoCompression b i + twoCompression c i + twoCompression d i := by
  rw [Fin.sum_univ_eight, eightEntries_zero, eightEntries_one, eightEntries_two,
    eightEntries_three, eightEntries_four, eightEntries_five, eightEntries_six, eightEntries_seven,
    twoCompression_apply, twoCompression_apply, twoCompression_apply, twoCompression_apply]
  ring

/-- Modulo `2`, `N_+` of `eightEntries a b c d i` equals the `2i`-th coefficient of
`mod2Hom (2 * m) (P_A^2 + P_B^2 + P_C^2 + P_D^2)` and therefore vanishes. -/
theorem even_eightPosCount_even {m : ℕ} {a b c d : Fin (2 * m) → ℤ}
    (hW : Matrix.IsWilliamsonSeq a b c d) (i : Fin m) :
    Even (eightPosCount (eightEntries a b c d i)) := by
  have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
  have hzero := coeff_mod2Hom_posSupportElem_sum_sq_eq_zero_even hm hW
    (2 * (i : ℕ) : ZMod (2 * m))
  rw [mod2Hom_posSupportElem_sum_sq, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_add,
    MonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
    coeff_sum_cyclGenMod2_pow_two_even a i, coeff_sum_cyclGenMod2_pow_two_even b i,
    coeff_sum_cyclGenMod2_pow_two_even c i, coeff_sum_cyclGenMod2_pow_two_even d i] at hzero
  rw [even_eightPosCount_iff_zmod2, eightPosCount_cast_zmod2, Fin.sum_univ_eight,
    eightEntries_zero, eightEntries_one, eightEntries_two, eightEntries_three,
    eightEntries_four, eightEntries_five, eightEntries_six, eightEntries_seven]
  linear_combination hzero

/-- The product of the eight entries `a_i a_{i+m} b_i b_{i+m} c_i c_{i+m} d_i d_{i+m}` equals `1`
for any even-order Williamson sequence `(a, b, c, d)`. -/
theorem williamson_eight_prod_eq_one_even {m : ℕ} {a b c d : Fin (2 * m) → ℤ}
    (hW : Matrix.IsWilliamsonSeq a b c d) (i : Fin m) :
    a ⟨i.val, by omega⟩ * a ⟨i.val + m, by omega⟩ *
      b ⟨i.val, by omega⟩ * b ⟨i.val + m, by omega⟩ *
      c ⟨i.val, by omega⟩ * c ⟨i.val + m, by omega⟩ *
      d ⟨i.val, by omega⟩ * d ⟨i.val + m, by omega⟩ = 1 := by
  have heven := even_eightPosCount_even hW i
  rw [even_eightPosCount_iff_zmod2, eightPosCount_cast_zmod2, Fin.sum_univ_eight,
    eightEntries_zero, eightEntries_one, eightEntries_two, eightEntries_three,
    eightEntries_four, eightEntries_five, eightEntries_six, eightEntries_seven] at heven
  rcases isPmOneSeq_of_isWilliamsonSeq hW with ⟨hpa, hpb, hpc, hpd⟩
  rw [isPmOneSeq_iff] at hpa hpb hpc hpd
  have hp1 := pmOne_four_prod_eq_iff_zmod2 (hpa ⟨i.val, by omega⟩) (hpb ⟨i.val, by omega⟩)
    (hpc ⟨i.val, by omega⟩) (hpd ⟨i.val, by omega⟩)
  have hp2 := pmOne_four_prod_eq_iff_zmod2 (hpa ⟨i.val + m, by omega⟩)
    (hpb ⟨i.val + m, by omega⟩) (hpc ⟨i.val + m, by omega⟩) (hpd ⟨i.val + m, by omega⟩)
  let s₁ : ZMod 2 :=
    (if a ⟨i.val, by omega⟩ = 1 then 1 else 0) + (if b ⟨i.val, by omega⟩ = 1 then 1 else 0) +
      (if c ⟨i.val, by omega⟩ = 1 then 1 else 0) + (if d ⟨i.val, by omega⟩ = 1 then 1 else 0)
  let s₂ : ZMod 2 :=
    (if a ⟨i.val + m, by omega⟩ = 1 then 1 else 0) +
      (if b ⟨i.val + m, by omega⟩ = 1 then 1 else 0) +
      (if c ⟨i.val + m, by omega⟩ = 1 then 1 else 0) +
      (if d ⟨i.val + m, by omega⟩ = 1 then 1 else 0)
  have hs12 : s₁ + s₂ = 0 := by
    change _ = _ at heven
    linear_combination heven
  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z ↦ by
    fin_cases z
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hs_eq : s₁ = s₂ := by
    rcases hz2 s₁ with h0 | h1 <;> rcases hz2 s₂ with h0' | h1'
    · exact h0.trans h0'.symm
    · simp [h0, h1'] at hs12
    · simp [h1, h0'] at hs12
    · exact h1.trans h1'.symm
  have hprod_eq :
      a ⟨i.val, by omega⟩ * b ⟨i.val, by omega⟩ * c ⟨i.val, by omega⟩ * d ⟨i.val, by omega⟩ =
        a ⟨i.val + m, by omega⟩ * b ⟨i.val + m, by omega⟩ *
          c ⟨i.val + m, by omega⟩ * d ⟨i.val + m, by omega⟩ := by
    rcases hz2 s₁ with h0 | h1
    · rw [hp1.1.mpr h0, hp2.1.mpr (hs_eq.symm.trans h0)]
    · rw [hp1.2.mpr h1, hp2.2.mpr (hs_eq.symm.trans h1)]
  rcases isPmOneSeq_of_isWilliamsonSeq hW with ⟨hpa', hpb', hpc', hpd'⟩
  calc a ⟨i.val, by omega⟩ * a ⟨i.val + m, by omega⟩ *
        b ⟨i.val, by omega⟩ * b ⟨i.val + m, by omega⟩ *
        c ⟨i.val, by omega⟩ * c ⟨i.val + m, by omega⟩ *
        d ⟨i.val, by omega⟩ * d ⟨i.val + m, by omega⟩
      = (a ⟨i.val, by omega⟩ * b ⟨i.val, by omega⟩ * c ⟨i.val, by omega⟩ * d ⟨i.val, by omega⟩) *
          (a ⟨i.val + m, by omega⟩ * b ⟨i.val + m, by omega⟩ *
            c ⟨i.val + m, by omega⟩ * d ⟨i.val + m, by omega⟩) := by ring
    _ = (a ⟨i.val + m, by omega⟩ * b ⟨i.val + m, by omega⟩ *
          c ⟨i.val + m, by omega⟩ * d ⟨i.val + m, by omega⟩) *
          (a ⟨i.val + m, by omega⟩ * b ⟨i.val + m, by omega⟩ *
            c ⟨i.val + m, by omega⟩ * d ⟨i.val + m, by omega⟩) := by rw [hprod_eq]
    _ = (a ⟨i.val + m, by omega⟩ * a ⟨i.val + m, by omega⟩) *
          (b ⟨i.val + m, by omega⟩ * b ⟨i.val + m, by omega⟩) *
          (c ⟨i.val + m, by omega⟩ * c ⟨i.val + m, by omega⟩) *
          (d ⟨i.val + m, by omega⟩ * d ⟨i.val + m, by omega⟩) := by ring
    _ = 1 := by
        rw [hpa'.mul_self_eq_one _, hpb'.mul_self_eq_one _,
          hpc'.mul_self_eq_one _, hpd'.mul_self_eq_one _]
        ring

/-- Even-order Williamson product identity (`Fin m` form): if `a, b, c, d` is a Williamson
sequence of even order `n = 2 * m`, then `a_i b_i c_i d_i = a_{i+m} b_{i+m} c_{i+m} d_{i+m}` for
all `i : Fin m`. -/
theorem williamson_product_even_fin {m : ℕ} {a b c d : Fin (2 * m) → ℤ}
    (hW : Matrix.IsWilliamsonSeq a b c d) (i : Fin m) :
    a ⟨i.val, by omega⟩ * b ⟨i.val, by omega⟩ * c ⟨i.val, by omega⟩ * d ⟨i.val, by omega⟩ =
      a ⟨i.val + m, by omega⟩ * b ⟨i.val + m, by omega⟩ *
        c ⟨i.val + m, by omega⟩ * d ⟨i.val + m, by omega⟩ := by
  have h8 := williamson_eight_prod_eq_one_even hW i
  rcases isPmOneSeq_of_isWilliamsonSeq hW with ⟨hpa, hpb, hpc, hpd⟩
  calc a ⟨i.val, by omega⟩ * b ⟨i.val, by omega⟩ * c ⟨i.val, by omega⟩ * d ⟨i.val, by omega⟩
      = (a ⟨i.val, by omega⟩ * a ⟨i.val + m, by omega⟩ *
          b ⟨i.val, by omega⟩ * b ⟨i.val + m, by omega⟩ *
          c ⟨i.val, by omega⟩ * c ⟨i.val + m, by omega⟩ *
          d ⟨i.val, by omega⟩ * d ⟨i.val + m, by omega⟩) *
          (a ⟨i.val + m, by omega⟩ * b ⟨i.val + m, by omega⟩ *
            c ⟨i.val + m, by omega⟩ * d ⟨i.val + m, by omega⟩) := by
        calc a ⟨i.val, by omega⟩ * b ⟨i.val, by omega⟩ * c ⟨i.val, by omega⟩ * d ⟨i.val, by omega⟩
            = (a ⟨i.val, by omega⟩ * b ⟨i.val, by omega⟩ *
                c ⟨i.val, by omega⟩ * d ⟨i.val, by omega⟩) *
                ((a ⟨i.val + m, by omega⟩ * a ⟨i.val + m, by omega⟩) *
                  (b ⟨i.val + m, by omega⟩ * b ⟨i.val + m, by omega⟩) *
                  (c ⟨i.val + m, by omega⟩ * c ⟨i.val + m, by omega⟩) *
                  (d ⟨i.val + m, by omega⟩ * d ⟨i.val + m, by omega⟩)) := by
              rw [hpa.mul_self_eq_one _, hpb.mul_self_eq_one _,
                hpc.mul_self_eq_one _, hpd.mul_self_eq_one _]; ring
          _ = _ := by ring
    _ = a ⟨i.val + m, by omega⟩ * b ⟨i.val + m, by omega⟩ *
          c ⟨i.val + m, by omega⟩ * d ⟨i.val + m, by omega⟩ := by
        rw [h8, one_mul]

/-- Even-order Williamson product identity: if `a, b, c, d` is a Williamson sequence of even order
`2 * m`, then `a_i b_i c_i d_i = a_{i+m} b_{i+m} c_{i+m} d_{i+m}` for all `0 ≤ i < m`. -/
theorem williamson_product_even {m : ℕ} {a b c d : Fin (2 * m) → ℤ}
    (hW : Matrix.IsWilliamsonSeq a b c d) {i : ℕ} (hi : i < m) :
    a ⟨i, by omega⟩ * b ⟨i, by omega⟩ * c ⟨i, by omega⟩ * d ⟨i, by omega⟩ =
      a ⟨i + m, by omega⟩ * b ⟨i + m, by omega⟩ *
        c ⟨i + m, by omega⟩ * d ⟨i + m, by omega⟩ :=
  williamson_product_even_fin hW ⟨i, hi⟩

/-- Even-order Williamson product identity with explicit `hn : n = 2 * m` hypothesis: if
`a, b, c, d` is a Williamson sequence of order `n = 2 * m`, then
`a_i b_i c_i d_i = a_{i+m} b_{i+m} c_{i+m} d_{i+m}` for all `0 ≤ i < m`. -/
theorem williamson_product_even_of_eq {n m : ℕ} (hn : n = 2 * m) {a b c d : Fin n → ℤ}
    (hW : Matrix.IsWilliamsonSeq a b c d) {i : ℕ} (hi : i < m) :
    a ⟨i, by omega⟩ * b ⟨i, by omega⟩ * c ⟨i, by omega⟩ * d ⟨i, by omega⟩ =
      a ⟨i + m, by omega⟩ * b ⟨i + m, by omega⟩ *
        c ⟨i + m, by omega⟩ * d ⟨i + m, by omega⟩ := by
  subst hn
  exact williamson_product_even hW hi

/-- Matrix first-row form of the even-order Williamson product identity: for circulant Williamson
matrices `A, B, C, D` of even order `n = 2 * m`,
`A 0 i * B 0 i * C 0 i * D 0 i = A 0 (i + m) * B 0 (i + m) * C 0 (i + m) * D 0 (i + m)` for all
`0 ≤ i < m`. -/
theorem williamson_product_even_matrices {n m : ℕ} (hn : n = 2 * m)
    {A B C D : Matrix (Fin n) (Fin n) ℤ} (hM : Matrix.IsWilliamsonCirculant A B C D)
    {i : ℕ} (hi : i < m) :
    A ⟨0, by omega⟩ ⟨i, by omega⟩ * B ⟨0, by omega⟩ ⟨i, by omega⟩ *
        C ⟨0, by omega⟩ ⟨i, by omega⟩ * D ⟨0, by omega⟩ ⟨i, by omega⟩ =
      A ⟨0, by omega⟩ ⟨i + m, by omega⟩ * B ⟨0, by omega⟩ ⟨i + m, by omega⟩ *
        C ⟨0, by omega⟩ ⟨i + m, by omega⟩ * D ⟨0, by omega⟩ ⟨i + m, by omega⟩ := by
  have : NeZero n := ⟨by omega⟩
  rcases exists_isWilliamsonSeq_of_isWilliamsonCirculant hM with
    ⟨a, b, c, d, rfl, rfl, rfl, rfl, hW⟩
  simpa [show (⟨0, by omega⟩ : Fin n) = 0 from rfl, Matrix.rowCirculant_row_zero] using
    williamson_product_even_of_eq hn hW hi

/-! ### Corollary 1: `2`-compression modulo-`4` congruence -/

private lemma even_eightPosCount_of_williamson_product_even {m : ℕ}
    {a b c d : Fin (2 * m) → ℤ} (hW : Matrix.IsWilliamsonSeq a b c d) (i : Fin m) :
    Even (eightPosCount (eightEntries a b c d i)) := by
  have hthm2 := williamson_product_even_fin hW i
  rcases isPmOneSeq_of_isWilliamsonSeq hW with ⟨hpa, hpb, hpc, hpd⟩
  rw [isPmOneSeq_iff] at hpa hpb hpc hpd
  have hp1 := pmOne_four_prod_eq_iff_zmod2 (hpa ⟨i.val, by omega⟩) (hpb ⟨i.val, by omega⟩)
    (hpc ⟨i.val, by omega⟩) (hpd ⟨i.val, by omega⟩)
  have hp2 := pmOne_four_prod_eq_iff_zmod2 (hpa ⟨i.val + m, by omega⟩)
    (hpb ⟨i.val + m, by omega⟩) (hpc ⟨i.val + m, by omega⟩) (hpd ⟨i.val + m, by omega⟩)
  rw [even_eightPosCount_iff_zmod2, eightPosCount_cast_zmod2, Fin.sum_univ_eight,
    eightEntries_zero, eightEntries_one, eightEntries_two, eightEntries_three,
    eightEntries_four, eightEntries_five, eightEntries_six, eightEntries_seven]
  have hcases :
      a ⟨i.val + m, by omega⟩ * b ⟨i.val + m, by omega⟩ *
          c ⟨i.val + m, by omega⟩ * d ⟨i.val + m, by omega⟩ = 1 ∨
        a ⟨i.val + m, by omega⟩ * b ⟨i.val + m, by omega⟩ *
          c ⟨i.val + m, by omega⟩ * d ⟨i.val + m, by omega⟩ = -1 := by
    rcases hpa ⟨i.val + m, by omega⟩ with ha | ha <;>
      rcases hpb ⟨i.val + m, by omega⟩ with hb | hb <;>
      rcases hpc ⟨i.val + m, by omega⟩ with hc | hc <;>
      rcases hpd ⟨i.val + m, by omega⟩ with hd | hd <;>
      simp [ha, hb, hc, hd]
  rcases hcases with h1 | h1
  · have hz1 := hp1.1.mp (hthm2.trans h1)
    have hz2 := hp2.1.mp h1
    linear_combination hz1 + hz2
  · have hz1 := hp1.2.mp (hthm2.trans h1)
    have hz2 := hp2.2.mp h1
    have h2 : (1 : ZMod 2) + 1 = 0 := by decide
    linear_combination hz1 + hz2 + h2

/-- Expresses `a'_i + b'_i + c'_i + d'_i` as `2 * N_+ - 8`. -/
theorem twoCompression_sum_eq_two_mul_eightPosCount_sub_eight {m : ℕ}
    {a b c d : Fin (2 * m) → ℤ} (hW : Matrix.IsWilliamsonSeq a b c d) (i : Fin m) :
    twoCompression a i + twoCompression b i + twoCompression c i + twoCompression d i =
      2 * (eightPosCount (eightEntries a b c d i) : ℤ) - 8 := by
  have h8 := eightPosCount_add_eightNegCount (eightEntries_pmOne hW i)
  have hsub := eightPosCount_sub_eightNegCount (eightEntries_pmOne hW i)
  rw [sum_eightEntries_eq_twoCompression] at hsub
  omega

/-- `2`-compression modulo-`4` congruence (`Fin m` form): if `a', b', c', d'` is the
`2`-compression of a Williamson sequence of even order `n = 2 * m`, then
`a'_i + b'_i + c'_i + d'_i ≡ 0 [ZMOD 4]` for all `i : Fin m`. -/
theorem twoCompression_sum_modEq_four_fin {m : ℕ} {a b c d : Fin (2 * m) → ℤ}
    (hW : Matrix.IsWilliamsonSeq a b c d) (i : Fin m) :
    twoCompression a i + twoCompression b i + twoCompression c i + twoCompression d i ≡
      0 [ZMOD 4] := by
  have heq := twoCompression_sum_eq_two_mul_eightPosCount_sub_eight hW i
  obtain ⟨k, hk⟩ := even_eightPosCount_of_williamson_product_even hW i
  have hdvd : (4 : ℤ) ∣
      twoCompression a i + twoCompression b i + twoCompression c i + twoCompression d i := by
    refine ⟨(k : ℤ) - 2, ?_⟩
    rw [heq, hk, show k + k = 2 * k by omega, Nat.cast_mul, Nat.cast_ofNat]
    ring
  exact Int.modEq_zero_iff_dvd.mpr hdvd

/-- `2`-compression modulo-`4` congruence for all `0 ≤ i < m`. -/
theorem twoCompression_sum_modEq_four {m : ℕ} {a b c d : Fin (2 * m) → ℤ}
    (hW : Matrix.IsWilliamsonSeq a b c d) {i : ℕ} (hi : i < m) :
    twoCompression a ⟨i, hi⟩ + twoCompression b ⟨i, hi⟩ +
      twoCompression c ⟨i, hi⟩ + twoCompression d ⟨i, hi⟩ ≡ 0 [ZMOD 4] :=
  twoCompression_sum_modEq_four_fin hW ⟨i, hi⟩

/-- Canonical `Matrix.seqCompress` form of the `2`-compression congruence: for a Williamson
sequence of order `m * 2`, the `2`-compressed sequences via `Matrix.seqCompress` satisfy
`seqCompress a i + seqCompress b i + seqCompress c i + seqCompress d i ≡ 0 [ZMOD 4]`. -/
theorem seqCompress_two_sum_modEq_four {m : ℕ} {a b c d : Fin (m * 2) → ℤ}
    (hW : Matrix.IsWilliamsonSeq a b c d) (i : Fin m) :
    Matrix.seqCompress (d := m) (m := 2) a i + Matrix.seqCompress (d := m) (m := 2) b i +
      Matrix.seqCompress (d := m) (m := 2) c i + Matrix.seqCompress (d := m) (m := 2) d i ≡
      0 [ZMOD 4] := by
  have hW' := isWilliamsonSeq_castOrder (Nat.mul_comm m 2) hW
  simpa [twoCompression_apply] using twoCompression_sum_modEq_four_fin hW' i

/-- Relational `IsTwoCompression` form of the `2`-compression congruence: for any sequences
`a', b', c', d'` satisfying `IsTwoCompression hn` of a Williamson sequence of even order
`n = 2 * m`, `a' i + b' i + c' i + d' i ≡ 0 [ZMOD 4]` for all `i : Fin m`. -/
theorem twoCompression_sum_modEq_four_of_isTwoCompression {n m : ℕ} (hn : n = 2 * m)
    {a b c d : Fin n → ℤ} (hW : Matrix.IsWilliamsonSeq a b c d)
    {a' b' c' d' : Fin m → ℤ}
    (ha' : IsTwoCompression hn a a') (hb' : IsTwoCompression hn b b')
    (hc' : IsTwoCompression hn c c') (hd' : IsTwoCompression hn d d') (i : Fin m) :
    a' i + b' i + c' i + d' i ≡ 0 [ZMOD 4] := by
  rw [isTwoCompression_eq_twoCompression_cast ha',
    isTwoCompression_eq_twoCompression_cast hb',
    isTwoCompression_eq_twoCompression_cast hc',
    isTwoCompression_eq_twoCompression_cast hd']
  exact twoCompression_sum_modEq_four_fin (isWilliamsonSeq_castOrder hn hW) i

/-- Divisibility form of the `2`-compression congruence: `4 ∣ a'_i + b'_i + c'_i + d'_i`. -/
theorem twoCompression_sum_dvd_four {n m : ℕ} (hn : n = 2 * m)
    {a b c d : Fin n → ℤ} (hW : Matrix.IsWilliamsonSeq a b c d)
    {a' b' c' d' : Fin m → ℤ}
    (ha' : IsTwoCompression hn a a') (hb' : IsTwoCompression hn b b')
    (hc' : IsTwoCompression hn c c') (hd' : IsTwoCompression hn d d') (i : Fin m) :
    (4 : ℤ) ∣ a' i + b' i + c' i + d' i := by
  have hmod := twoCompression_sum_modEq_four_of_isTwoCompression hn hW ha' hb' hc' hd' i
  simpa using (Int.modEq_zero_iff_dvd.mp hmod)

/-! ### Explicit `n = 6` (`m = 3`) witness checks -/

/-- Even-order Williamson product identity instantiated on the explicit `n = 6 = 2 · 3`
Williamson sequence witness. -/
theorem williamsonSix_product_even {i : ℕ} (hi : i < 3) :
    williamsonSixA ⟨i, by omega⟩ * williamsonSixB ⟨i, by omega⟩ *
      williamsonSixC ⟨i, by omega⟩ * williamsonSixD ⟨i, by omega⟩ =
      williamsonSixA ⟨i + 3, by omega⟩ * williamsonSixB ⟨i + 3, by omega⟩ *
        williamsonSixC ⟨i + 3, by omega⟩ * williamsonSixD ⟨i + 3, by omega⟩ :=
  williamson_product_even isWilliamsonSeq_six hi

/-- `2`-compression modulo-`4` congruence instantiated on the explicit `n = 6 = 2 · 3`
Williamson sequence witness. -/
theorem williamsonSix_twoCompression_sum_modEq_four (i : Fin 3) :
    twoCompression williamsonSixA i + twoCompression williamsonSixB i +
      twoCompression williamsonSixC i + twoCompression williamsonSixD i ≡ 0 [ZMOD 4] :=
  twoCompression_sum_modEq_four_fin isWilliamsonSeq_six i

end Papers.arxiv_1711_07056
