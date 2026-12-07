module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvain Attan, Donatien Gaparayi, A. Nourou
   Issa, "Another super-identity equivalent to the Hom-Malcev super-identity", arXiv:1708.03349v2
   (https://arxiv.org/abs/1708.03349). Copyright (c) 2017 Sylvain Attan, Donatien Gaparayi,
   A. Nourou Issa, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1708_03349.Defs

/-!
# Counterexample to the Converse Implication `Eq. (4) → Eq. (5)` in Section 1

In Theorem 1.1 (`main.tex` lines 71–79) and the unnumbered "Moreover..." equivalence paragraph
immediately following it (`main.tex` lines 80–91) of `arXiv:1708.03349v2`, Attan, Gaparayi, and
Issa state that in any super anticommutative multiplicative Hom-superalgebra over a field of
characteristic zero, the Hom-Malcev super-identity (Eq. (4), Definition 2.3), the alternative
Hom-Malcev super-identity (Eq. (5)), and the main super-identity (Eq. (3)) are pairwise
equivalent. While `Eq. (3) ↔ Eq. (5)` and `Eq. (5) → Eq. (4)` hold unconditionally over any
characteristic-zero domain with torsion-free module (proved in
`Papers.arxiv_1708_03349.MainTheorem`), the converse implication `Eq. (4) → Eq. (5)` (and hence
`Eq. (4) → Eq. (3)`) is false in general.

This module constructs an explicit `13`-dimensional nilpotent anticommutative algebra over `ℚ`,
equipped with the purely even superalgebra grading `purelyEvenGrading ℚ (Fin 13 → ℚ)` and
identity twisting map `LinearMap.id`, that satisfies all standing hypotheses including
`SatisfiesHomMalcevIdentity` (Eq. (4)), while violating both `SatisfiesHomMalcevAltIdentity`
(Eq. (5), with `LHS - RHS` having `e₁₂`-coordinate `+2`) and `SatisfiesMainSuperIdentity`
(Eq. (3), with `LHS - RHS` having `e₁₂`-coordinate `+3`) on the basis tuple `(e₀, e₁, e₂, e₃)`.
Because the structure constants lie in `{-1, 0, 1} ⊆ ℚ`, base change extends the counterexample
directly to any characteristic-zero field, including algebraically closed `ℂ` (`main.tex` line
109).

## Main declarations

- `Papers.arxiv_1708_03349.counterexampleHomSuperalgebra`: `HomSuperalgebra ℚ` structure on
  `purelyEvenGrading ℚ (Fin 13 → ℚ)` with `twist = LinearMap.id`.
- `Papers.arxiv_1708_03349.counterexampleHomMalcevSuperalgebra`: `HomMalcevSuperalgebra ℚ`
  instance certifying super anticommutativity and the Hom-Malcev super-identity (Eq. (4)).
- `Papers.arxiv_1708_03349.counterexample_satisfiesHomMalcevIdentity`: proof of Eq. (4).
- `Papers.arxiv_1708_03349.counterexample_not_altIdentity`: disproof of Eq. (5).
- `Papers.arxiv_1708_03349.counterexample_not_mainSuperIdentity`: disproof of Eq. (3).

## Source correspondence

- `main.tex` (`arXiv:1708.03349v2`):
  - Theorem 1.1 (Eq. (3), lines 71–79), unnumbered "Moreover..." equivalence paragraph
    (Eqs. (4)–(5), lines 80–91), and Definition 2.3 (lines 136–144): counterexample showing
    `Eq. (4)` does not imply `Eq. (5)` or `Eq. (3)`.
-/

public section

namespace Papers.arxiv_1708_03349

open Superalgebra

/-! ### Basis Structure Constants and Nilpotent Grading on `Fin 13 → ℚ` -/

private def ceDeg : Fin 13 → ℕ
  | 0 | 1 | 2 | 3 => 1
  | 4 | 5 | 6 | 7 => 2
  | 8 | 9 | 10 | 11 => 3
  | 12 => 4

private def ceMulBasis : Fin 13 → Fin 13 → Fin 13 → ℚ
  | 0, 1, 4 | 2, 1, 5 | 2, 3, 6 | 0, 3, 7
  | 4, 2, 8 | 5, 0, 9 | 6, 0, 10 | 7, 2, 11
  | 8, 3, 12 | 9, 3, 12 | 10, 1, 12 | 11, 1, 12 => 1
  | 1, 0, 4 | 1, 2, 5 | 3, 2, 6 | 3, 0, 7
  | 2, 4, 8 | 0, 5, 9 | 0, 6, 10 | 2, 7, 11
  | 3, 8, 12 | 3, 9, 12 | 1, 10, 12 | 1, 11, 12 => -1
  | _, _, _ => 0

private lemma ceMulBasis_skew (a b c : Fin 13) :
    ceMulBasis a b c = -ceMulBasis b a c := by
  revert a b c; decide

private lemma ceMulBasis_deg (a b c : Fin 13) (h : ceMulBasis a b c ≠ 0) :
    ceDeg c = ceDeg a + ceDeg b := by
  revert a b c; decide

private lemma ceDeg_pos (a : Fin 13) : 1 ≤ ceDeg a := by
  revert a; decide

private lemma ceDeg_le_four (a : Fin 13) : ceDeg a ≤ 4 := by
  revert a; decide

private lemma ceDeg_eq_one_iff (a : Fin 13) : ceDeg a = 1 ↔ a.val < 4 := by
  revert a; decide

private def ceMul : (Fin 13 → ℚ) →ₗ[ℚ] (Fin 13 → ℚ) →ₗ[ℚ] (Fin 13 → ℚ) where
  toFun x :=
    { toFun := fun y c ↦ ∑ a : Fin 13, ∑ b : Fin 13, x a * y b * ceMulBasis a b c
      map_add' := fun y₁ y₂ ↦ by
        ext c
        simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r y ↦ by
        ext c
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        congr 1; ext a; congr 1; ext b; ring }
  map_add' x₁ x₂ := by
    apply LinearMap.ext; intro y; ext c
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, add_mul,
      Finset.sum_add_distrib]
  map_smul' r x := by
    apply LinearMap.ext; intro y; ext c
    simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, Finset.mul_sum]
    congr 1; ext a; congr 1; ext b; ring

private abbrev ceBasis (a : Fin 13) : Fin 13 → ℚ := Pi.single a (1 : ℚ)

private lemma ceMul_basis (a b : Fin 13) :
    ceMul (ceBasis a) (ceBasis b) = fun c ↦ ceMulBasis a b c := by
  ext c
  simp only [ceMul, LinearMap.coe_mk, AddHom.coe_mk, ceBasis]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro b' _ hb'
      simp [Pi.single_eq_of_ne hb']
    · intro hb
      exact absurd (Finset.mem_univ b) hb
  · intro a' _ ha'
    simp [Pi.single_eq_of_ne ha']
  · intro ha
    exact absurd (Finset.mem_univ a) ha

private lemma ceMul_skew (x y : Fin 13 → ℚ) : ceMul x y = -ceMul y x := by
  ext c
  simp only [ceMul, LinearMap.coe_mk, AddHom.coe_mk, Pi.neg_apply, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  congr 1; ext b; congr 1; ext a
  rw [ceMulBasis_skew a b c]
  ring

private lemma ceMul_supported_deg {d : ℕ} {x y : Fin 13 → ℚ}
    (hx : ∀ a : Fin 13, x a ≠ 0 → d ≤ ceDeg a) :
    ∀ c : Fin 13, ceMul x y c ≠ 0 → d + 1 ≤ ceDeg c := by
  intro c hc
  by_contra hlt
  apply hc
  simp only [ceMul, LinearMap.coe_mk, AddHom.coe_mk]
  apply Finset.sum_eq_zero
  intro a _
  apply Finset.sum_eq_zero
  intro b _
  by_cases hxa : x a = 0
  · simp [hxa]
  · by_cases hmb : ceMulBasis a b c = 0
    · simp [hmb]
    · exfalso
      have hd1 := hx a hxa
      have hd2 := ceDeg_pos b
      have hdc := ceMulBasis_deg a b c hmb
      omega

private lemma ceMul_supported_deg_right {d : ℕ} {x y : Fin 13 → ℚ}
    (hy : ∀ b : Fin 13, y b ≠ 0 → d ≤ ceDeg b) :
    ∀ c : Fin 13, ceMul x y c ≠ 0 → d + 1 ≤ ceDeg c := by
  intro c hc
  rw [ceMul_skew x y, Pi.neg_apply, neg_ne_zero] at hc
  exact ceMul_supported_deg hy c hc

private lemma ceMul_eq_zero_of_deg_ge_four {x : Fin 13 → ℚ}
    (hx : ∀ a : Fin 13, x a ≠ 0 → 4 ≤ ceDeg a) (y : Fin 13 → ℚ) :
    ceMul x y = 0 := by
  ext c
  by_contra hc
  have h5 := ceMul_supported_deg hx c hc
  have h4 := ceDeg_le_four c
  omega

/-! ### Hom-Superalgebra and Hom-Malcev Superalgebra Structure -/

/-- Multiplicative Hom-superalgebra structure on `purelyEvenGrading ℚ (Fin 13 → ℚ)` with
anticommutative product `ceMul` and identity twist `LinearMap.id`. -/
@[instance_reducible]
def counterexampleHomSuperalgebra :
    HomSuperalgebra ℚ (purelyEvenGrading ℚ (Fin 13 → ℚ)) where
  mul := ceMul
  mul_mem_grading {i j x y} hx hy := by
    rcases eq_zero_or_eq_one i with rfl | rfl
    · rcases eq_zero_or_eq_one j with rfl | rfl
      · exact mem_purelyEvenGrading_zero ℚ (Fin 13 → ℚ) _
      · have hy0 : y = 0 := (mem_purelyEvenGrading_one_iff ℚ (Fin 13 → ℚ)).mp hy
        subst hy0
        simp
    · have hx0 : x = 0 := (mem_purelyEvenGrading_one_iff ℚ (Fin 13 → ℚ)).mp hx
      subst hx0
      simp
  twist := LinearMap.id
  twist_mem_grading _ _ hx := hx
  map_mul _ _ := rfl

instance : HomSuperalgebra ℚ (purelyEvenGrading ℚ (Fin 13 → ℚ)) :=
  counterexampleHomSuperalgebra

instance : IsSuperAnticommutative ℚ (purelyEvenGrading ℚ (Fin 13 → ℚ)) where
  mul_skew {i j x y} hx hy := by
    rcases eq_zero_or_eq_one i with rfl | rfl
    · rw [koszulSign_zero_left, one_smul]
      exact ceMul_skew x y
    · have hx0 : x = 0 := (mem_purelyEvenGrading_one_iff ℚ (Fin 13 → ℚ)).mp hx
      subst hx0
      simp

/-! ### Verification of the Hom-Malcev Identity (Eq. (4)) -/

private def ceMulFn (x y : Fin 13 → ℚ) (c : Fin 13) : ℚ :=
  ∑ a : Fin 13, ∑ b : Fin 13, x a * y b * ceMulBasis a b c

private lemma ceMul_eq_ceMulFn (x y : Fin 13 → ℚ) : ceMul x y = ceMulFn x y := rfl

private lemma ce_mul_eq (x y : Fin 13 → ℚ) :
    HomSuperalgebra.mul (purelyEvenGrading ℚ (Fin 13 → ℚ)) x y = ceMulFn x y := rfl

private lemma ce_twist_eq (x : Fin 13 → ℚ) :
    HomSuperalgebra.twist (purelyEvenGrading ℚ (Fin 13 → ℚ)) x = x := rfl

private def malcevDefect (t x y z : Fin 13 → ℚ) : Fin 13 → ℚ :=
  let ℳ := purelyEvenGrading ℚ (Fin 13 → ℚ)
  (2 : ℚ) • ceMul t (homSuperJacobian ℳ 0 0 0 x y z) -
    (homSuperJacobian ℳ 0 0 0 t x (ceMul y z) +
      homSuperJacobian ℳ 0 0 0 t y (ceMul z x) +
      homSuperJacobian ℳ 0 0 0 t z (ceMul x y))

private lemma ceMul_supported_deg_both {dx dy : ℕ} {x y : Fin 13 → ℚ}
    (hx : ∀ a : Fin 13, x a ≠ 0 → dx ≤ ceDeg a)
    (hy : ∀ b : Fin 13, y b ≠ 0 → dy ≤ ceDeg b) :
    ∀ c : Fin 13, ceMul x y c ≠ 0 → dx + dy ≤ ceDeg c := by
  intro c hc
  by_contra hlt
  apply hc
  simp only [ceMul, LinearMap.coe_mk, AddHom.coe_mk]
  apply Finset.sum_eq_zero
  intro a _
  apply Finset.sum_eq_zero
  intro b _
  by_cases hxa : x a = 0
  · simp [hxa]
  · by_cases hyb : y b = 0
    · simp [hyb]
    · by_cases hmb : ceMulBasis a b c = 0
      · simp [hmb]
      · exfalso
        have hd1 := hx a hxa
        have hd2 := hy b hyb
        have hdc := ceMulBasis_deg a b c hmb
        omega

private lemma malcevDefect_eq_zero_of_deg_ge_five {a b c d : Fin 13}
    (hdeg : 5 ≤ ceDeg a + ceDeg b + ceDeg c + ceDeg d) :
    malcevDefect (ceBasis a) (ceBasis b) (ceBasis c) (ceBasis d) = 0 := by
  have h1 : ∀ u : Fin 13, ceBasis a u ≠ 0 → ceDeg a ≤ ceDeg u := by
    intro u hu
    have : u = a := by
      by_contra hne
      exact hu (Pi.single_eq_of_ne hne _)
    subst this; exact le_rfl
  have h2 : ∀ u : Fin 13, ceBasis b u ≠ 0 → ceDeg b ≤ ceDeg u := by
    intro u hu
    have : u = b := by
      by_contra hne
      exact hu (Pi.single_eq_of_ne hne _)
    subst this; exact le_rfl
  have h3 : ∀ u : Fin 13, ceBasis c u ≠ 0 → ceDeg c ≤ ceDeg u := by
    intro u hu
    have : u = c := by
      by_contra hne
      exact hu (Pi.single_eq_of_ne hne _)
    subst this; exact le_rfl
  have h4 : ∀ u : Fin 13, ceBasis d u ≠ 0 → ceDeg d ≤ ceDeg u := by
    intro u hu
    have : u = d := by
      by_contra hne
      exact hu (Pi.single_eq_of_ne hne _)
    subst this; exact le_rfl
  have hquad : ∀ {p q r s : Fin 13 → ℚ} {dp dq dr ds : ℕ},
      5 ≤ dp + dq + dr + ds →
      (∀ u, p u ≠ 0 → dp ≤ ceDeg u) →
      (∀ u, q u ≠ 0 → dq ≤ ceDeg u) →
      (∀ u, r u ≠ 0 → dr ≤ ceDeg u) →
      (∀ u, s u ≠ 0 → ds ≤ ceDeg u) →
      ceMul p (ceMul (ceMul q r) s) = 0 ∧
        ceMul (ceMul p q) (ceMul r s) = 0 ∧
        ceMul (ceMul (ceMul p q) r) s = 0 ∧
        ceMul (ceMul p (ceMul q r)) s = 0 := by
    intro p q r s dp dq dr ds hsum hp hq hr hs
    have hqr := ceMul_supported_deg_both hq hr
    have hqrs := ceMul_supported_deg_both hqr hs
    have hpq := ceMul_supported_deg_both hp hq
    have hrs := ceMul_supported_deg_both hr hs
    have hpqr := ceMul_supported_deg_both hpq hr
    have hp_qr := ceMul_supported_deg_both hp hqr
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext u; by_contra hu
      have h_u := ceMul_supported_deg_both hp hqrs u hu
      have h_le := ceDeg_le_four u
      omega
    · ext u; by_contra hu
      have h_u := ceMul_supported_deg_both hpq hrs u hu
      have h_le := ceDeg_le_four u
      omega
    · ext u; by_contra hu
      have h_u := ceMul_supported_deg_both hpqr hs u hu
      have h_le := ceDeg_le_four u
      omega
    · ext u; by_contra hu
      have h_u := ceMul_supported_deg_both hp_qr hs u hu
      have h_le := ceDeg_le_four u
      omega
  obtain ⟨h_t_bc_d, _, _, _⟩ := hquad hdeg h1 h2 h3 h4
  obtain ⟨h_t_cd_b, _, _, _⟩ :=
    hquad (by omega : 5 ≤ ceDeg a + ceDeg c + ceDeg d + ceDeg b) h1 h3 h4 h2
  obtain ⟨h_t_db_c, _, _, _⟩ :=
    hquad (by omega : 5 ≤ ceDeg a + ceDeg d + ceDeg b + ceDeg c) h1 h4 h2 h3
  obtain ⟨_, h_tb_cd, h_tb_c_d, _⟩ := hquad hdeg h1 h2 h3 h4
  obtain ⟨_, _, h_cd_t_b, _⟩ :=
    hquad (by omega : 5 ≤ ceDeg c + ceDeg d + ceDeg a + ceDeg b) h3 h4 h1 h2
  obtain ⟨_, _, _, h_b_cd_t⟩ :=
    hquad (by omega : 5 ≤ ceDeg b + ceDeg c + ceDeg d + ceDeg a) h2 h3 h4 h1
  obtain ⟨_, h_tc_db, _, _⟩ :=
    hquad (by omega : 5 ≤ ceDeg a + ceDeg c + ceDeg d + ceDeg b) h1 h3 h4 h2
  obtain ⟨_, _, h_db_t_c, _⟩ :=
    hquad (by omega : 5 ≤ ceDeg d + ceDeg b + ceDeg a + ceDeg c) h4 h2 h1 h3
  obtain ⟨_, _, _, h_c_db_t⟩ :=
    hquad (by omega : 5 ≤ ceDeg c + ceDeg d + ceDeg b + ceDeg a) h3 h4 h2 h1
  obtain ⟨_, h_td_bc, _, _⟩ :=
    hquad (by omega : 5 ≤ ceDeg a + ceDeg d + ceDeg b + ceDeg c) h1 h4 h2 h3
  obtain ⟨_, _, h_bc_t_d, _⟩ :=
    hquad (by omega : 5 ≤ ceDeg b + ceDeg c + ceDeg a + ceDeg d) h2 h3 h1 h4
  obtain ⟨_, _, _, h_d_bc_t⟩ :=
    hquad (by omega : 5 ≤ ceDeg d + ceDeg b + ceDeg c + ceDeg a) h4 h2 h3 h1
  simp only [malcevDefect, homSuperJacobian_apply, ce_mul_eq, ce_twist_eq, koszulSign_zero_left,
    one_smul, map_add, ← ceMul_eq_ceMulFn]
  rw [h_t_bc_d, h_t_cd_b, h_t_db_c, h_tb_cd, h_b_cd_t, h_cd_t_b,
    h_tc_db, h_db_t_c, h_c_db_t, h_td_bc, h_d_bc_t, h_bc_t_d]
  simp

private lemma ceMulFn_basis (a b : Fin 13) :
    ceMulFn (ceBasis a) (ceBasis b) = fun c ↦ ceMulBasis a b c :=
  ceMul_basis a b

private lemma ceMulFn_neg_left (x y : Fin 13 → ℚ) :
    ceMulFn (-x) y = -ceMulFn x y := by
  rw [← ceMul_eq_ceMulFn, ← ceMul_eq_ceMulFn, map_neg, LinearMap.neg_apply]

private lemma ceMulFn_neg_right (x y : Fin 13 → ℚ) :
    ceMulFn x (-y) = -ceMulFn x y := by
  rw [← ceMul_eq_ceMulFn, ← ceMul_eq_ceMulFn, map_neg]

private lemma ceMulFn_add_left (x₁ x₂ y : Fin 13 → ℚ) :
    ceMulFn (x₁ + x₂) y = ceMulFn x₁ y + ceMulFn x₂ y := by
  rw [← ceMul_eq_ceMulFn, ← ceMul_eq_ceMulFn, ← ceMul_eq_ceMulFn, map_add, LinearMap.add_apply]

private lemma ceMulFn_add_right (x y₁ y₂ : Fin 13 → ℚ) :
    ceMulFn x (y₁ + y₂) = ceMulFn x y₁ + ceMulFn x y₂ := by
  rw [← ceMul_eq_ceMulFn, ← ceMul_eq_ceMulFn, ← ceMul_eq_ceMulFn, map_add]

private lemma ceMulFn_zero_left (y : Fin 13 → ℚ) : ceMulFn 0 y = 0 := by
  rw [← ceMul_eq_ceMulFn, map_zero, LinearMap.zero_apply]

private lemma ceMulFn_zero_right (x : Fin 13 → ℚ) : ceMulFn x 0 = 0 := by
  rw [← ceMul_eq_ceMulFn, map_zero]

private lemma ceMulFn_self (x : Fin 13 → ℚ) : ceMulFn x x = 0 := by
  ext c
  have h := congrFun (ceMul_skew x x) c
  rw [ceMul_eq_ceMulFn] at h
  simp only [Pi.neg_apply, Pi.zero_apply] at h ⊢
  linarith

private lemma ceMulBasis_eq_basis {a b c : Fin 13}
    (h : ∀ u : Fin 13, ceMulBasis a b u = ceBasis c u) :
    (fun u ↦ ceMulBasis a b u) = ceBasis c :=
  funext h

private lemma ceMulBasis_eq_neg_basis {a b c : Fin 13}
    (h : ∀ u : Fin 13, ceMulBasis a b u = -ceBasis c u) :
    (fun u ↦ ceMulBasis a b u) = -ceBasis c :=
  funext h

private lemma ceMulBasis_eq_zero {a b : Fin 13}
    (h : ∀ u : Fin 13, ceMulBasis a b u = 0) :
    (fun u ↦ ceMulBasis a b u) = 0 :=
  funext h

private lemma ceMulFn_0_1 : ceMulFn (ceBasis 0) (ceBasis 1) = ceBasis 4 :=
  (ceMulFn_basis 0 1).trans (ceMulBasis_eq_basis (by decide))
private lemma ceMulFn_1_0 : ceMulFn (ceBasis 1) (ceBasis 0) = -ceBasis 4 :=
  (ceMulFn_basis 1 0).trans (ceMulBasis_eq_neg_basis (by decide))
private lemma ceMulFn_2_1 : ceMulFn (ceBasis 2) (ceBasis 1) = ceBasis 5 :=
  (ceMulFn_basis 2 1).trans (ceMulBasis_eq_basis (by decide))
private lemma ceMulFn_1_2 : ceMulFn (ceBasis 1) (ceBasis 2) = -ceBasis 5 :=
  (ceMulFn_basis 1 2).trans (ceMulBasis_eq_neg_basis (by decide))
private lemma ceMulFn_2_3 : ceMulFn (ceBasis 2) (ceBasis 3) = ceBasis 6 :=
  (ceMulFn_basis 2 3).trans (ceMulBasis_eq_basis (by decide))
private lemma ceMulFn_3_2 : ceMulFn (ceBasis 3) (ceBasis 2) = -ceBasis 6 :=
  (ceMulFn_basis 3 2).trans (ceMulBasis_eq_neg_basis (by decide))
private lemma ceMulFn_0_3 : ceMulFn (ceBasis 0) (ceBasis 3) = ceBasis 7 :=
  (ceMulFn_basis 0 3).trans (ceMulBasis_eq_basis (by decide))
private lemma ceMulFn_3_0 : ceMulFn (ceBasis 3) (ceBasis 0) = -ceBasis 7 :=
  (ceMulFn_basis 3 0).trans (ceMulBasis_eq_neg_basis (by decide))
private lemma ceMulFn_0_2 : ceMulFn (ceBasis 0) (ceBasis 2) = 0 :=
  (ceMulFn_basis 0 2).trans (ceMulBasis_eq_zero (by decide))
private lemma ceMulFn_2_0 : ceMulFn (ceBasis 2) (ceBasis 0) = 0 :=
  (ceMulFn_basis 2 0).trans (ceMulBasis_eq_zero (by decide))
private lemma ceMulFn_1_3 : ceMulFn (ceBasis 1) (ceBasis 3) = 0 :=
  (ceMulFn_basis 1 3).trans (ceMulBasis_eq_zero (by decide))
private lemma ceMulFn_3_1 : ceMulFn (ceBasis 3) (ceBasis 1) = 0 :=
  (ceMulFn_basis 3 1).trans (ceMulBasis_eq_zero (by decide))

private lemma ceMulFn_4_0 : ceMulFn (ceBasis 4) (ceBasis 0) = 0 :=
  (ceMulFn_basis 4 0).trans (ceMulBasis_eq_zero (by decide))
private lemma ceMulFn_0_4 : ceMulFn (ceBasis 0) (ceBasis 4) = 0 :=
  (ceMulFn_basis 0 4).trans (ceMulBasis_eq_zero (by decide))
private lemma ceMulFn_4_1 : ceMulFn (ceBasis 4) (ceBasis 1) = 0 :=
  (ceMulFn_basis 4 1).trans (ceMulBasis_eq_zero (by decide))
private lemma ceMulFn_1_4 : ceMulFn (ceBasis 1) (ceBasis 4) = 0 :=
  (ceMulFn_basis 1 4).trans (ceMulBasis_eq_zero (by decide))
private lemma ceMulFn_4_2 : ceMulFn (ceBasis 4) (ceBasis 2) = ceBasis 8 :=
  (ceMulFn_basis 4 2).trans (ceMulBasis_eq_basis (by decide))
private lemma ceMulFn_2_4 : ceMulFn (ceBasis 2) (ceBasis 4) = -ceBasis 8 :=
  (ceMulFn_basis 2 4).trans (ceMulBasis_eq_neg_basis (by decide))
private lemma ceMulFn_4_3 : ceMulFn (ceBasis 4) (ceBasis 3) = 0 :=
  (ceMulFn_basis 4 3).trans (ceMulBasis_eq_zero (by decide))
private lemma ceMulFn_3_4 : ceMulFn (ceBasis 3) (ceBasis 4) = 0 :=
  (ceMulFn_basis 3 4).trans (ceMulBasis_eq_zero (by decide))

private lemma ceMulFn_5_0 : ceMulFn (ceBasis 5) (ceBasis 0) = ceBasis 9 :=
  (ceMulFn_basis 5 0).trans (ceMulBasis_eq_basis (by decide))
private lemma ceMulFn_0_5 : ceMulFn (ceBasis 0) (ceBasis 5) = -ceBasis 9 :=
  (ceMulFn_basis 0 5).trans (ceMulBasis_eq_neg_basis (by decide))
private lemma ceMulFn_5_1 : ceMulFn (ceBasis 5) (ceBasis 1) = 0 :=
  (ceMulFn_basis 5 1).trans (ceMulBasis_eq_zero (by decide))
private lemma ceMulFn_1_5 : ceMulFn (ceBasis 1) (ceBasis 5) = 0 :=
  (ceMulFn_basis 1 5).trans (ceMulBasis_eq_zero (by decide))
private lemma ceMulFn_5_2 : ceMulFn (ceBasis 5) (ceBasis 2) = 0 :=
  (ceMulFn_basis 5 2).trans (ceMulBasis_eq_zero (by decide))
private lemma ceMulFn_2_5 : ceMulFn (ceBasis 2) (ceBasis 5) = 0 :=
  (ceMulFn_basis 2 5).trans (ceMulBasis_eq_zero (by decide))
private lemma ceMulFn_5_3 : ceMulFn (ceBasis 5) (ceBasis 3) = 0 :=
  (ceMulFn_basis 5 3).trans (ceMulBasis_eq_zero (by decide))
private lemma ceMulFn_3_5 : ceMulFn (ceBasis 3) (ceBasis 5) = 0 :=
  (ceMulFn_basis 3 5).trans (ceMulBasis_eq_zero (by decide))

private lemma ceMulFn_6_0 : ceMulFn (ceBasis 6) (ceBasis 0) = ceBasis 10 :=
  (ceMulFn_basis 6 0).trans (ceMulBasis_eq_basis (by decide))
private lemma ceMulFn_0_6 : ceMulFn (ceBasis 0) (ceBasis 6) = -ceBasis 10 :=
  (ceMulFn_basis 0 6).trans (ceMulBasis_eq_neg_basis (by decide))
private lemma ceMulFn_6_1 : ceMulFn (ceBasis 6) (ceBasis 1) = 0 :=
  (ceMulFn_basis 6 1).trans (ceMulBasis_eq_zero (by decide))
private lemma ceMulFn_1_6 : ceMulFn (ceBasis 1) (ceBasis 6) = 0 :=
  (ceMulFn_basis 1 6).trans (ceMulBasis_eq_zero (by decide))
private lemma ceMulFn_6_2 : ceMulFn (ceBasis 6) (ceBasis 2) = 0 :=
  (ceMulFn_basis 6 2).trans (ceMulBasis_eq_zero (by decide))
private lemma ceMulFn_2_6 : ceMulFn (ceBasis 2) (ceBasis 6) = 0 :=
  (ceMulFn_basis 2 6).trans (ceMulBasis_eq_zero (by decide))
private lemma ceMulFn_6_3 : ceMulFn (ceBasis 6) (ceBasis 3) = 0 :=
  (ceMulFn_basis 6 3).trans (ceMulBasis_eq_zero (by decide))
private lemma ceMulFn_3_6 : ceMulFn (ceBasis 3) (ceBasis 6) = 0 :=
  (ceMulFn_basis 3 6).trans (ceMulBasis_eq_zero (by decide))

private lemma ceMulFn_7_0 : ceMulFn (ceBasis 7) (ceBasis 0) = 0 :=
  (ceMulFn_basis 7 0).trans (ceMulBasis_eq_zero (by decide))
private lemma ceMulFn_0_7 : ceMulFn (ceBasis 0) (ceBasis 7) = 0 :=
  (ceMulFn_basis 0 7).trans (ceMulBasis_eq_zero (by decide))
private lemma ceMulFn_7_1 : ceMulFn (ceBasis 7) (ceBasis 1) = 0 :=
  (ceMulFn_basis 7 1).trans (ceMulBasis_eq_zero (by decide))
private lemma ceMulFn_1_7 : ceMulFn (ceBasis 1) (ceBasis 7) = 0 :=
  (ceMulFn_basis 1 7).trans (ceMulBasis_eq_zero (by decide))
private lemma ceMulFn_7_2 : ceMulFn (ceBasis 7) (ceBasis 2) = ceBasis 11 :=
  (ceMulFn_basis 7 2).trans (ceMulBasis_eq_basis (by decide))
private lemma ceMulFn_2_7 : ceMulFn (ceBasis 2) (ceBasis 7) = -ceBasis 11 :=
  (ceMulFn_basis 2 7).trans (ceMulBasis_eq_neg_basis (by decide))
private lemma ceMulFn_7_3 : ceMulFn (ceBasis 7) (ceBasis 3) = 0 :=
  (ceMulFn_basis 7 3).trans (ceMulBasis_eq_zero (by decide))
private lemma ceMulFn_3_7 : ceMulFn (ceBasis 3) (ceBasis 7) = 0 :=
  (ceMulFn_basis 3 7).trans (ceMulBasis_eq_zero (by decide))

private lemma ceMulFn_8_0 : ceMulFn (ceBasis 8) (ceBasis 0) = 0 :=
  (ceMulFn_basis 8 0).trans (ceMulBasis_eq_zero (by decide))
private lemma ceMulFn_0_8 : ceMulFn (ceBasis 0) (ceBasis 8) = 0 :=
  (ceMulFn_basis 0 8).trans (ceMulBasis_eq_zero (by decide))
private lemma ceMulFn_8_1 : ceMulFn (ceBasis 8) (ceBasis 1) = 0 :=
  (ceMulFn_basis 8 1).trans (ceMulBasis_eq_zero (by decide))
private lemma ceMulFn_1_8 : ceMulFn (ceBasis 1) (ceBasis 8) = 0 :=
  (ceMulFn_basis 1 8).trans (ceMulBasis_eq_zero (by decide))
private lemma ceMulFn_8_2 : ceMulFn (ceBasis 8) (ceBasis 2) = 0 :=
  (ceMulFn_basis 8 2).trans (ceMulBasis_eq_zero (by decide))
private lemma ceMulFn_2_8 : ceMulFn (ceBasis 2) (ceBasis 8) = 0 :=
  (ceMulFn_basis 2 8).trans (ceMulBasis_eq_zero (by decide))
private lemma ceMulFn_8_3 : ceMulFn (ceBasis 8) (ceBasis 3) = ceBasis 12 :=
  (ceMulFn_basis 8 3).trans (ceMulBasis_eq_basis (by decide))
private lemma ceMulFn_3_8 : ceMulFn (ceBasis 3) (ceBasis 8) = -ceBasis 12 :=
  (ceMulFn_basis 3 8).trans (ceMulBasis_eq_neg_basis (by decide))

private lemma ceMulFn_9_0 : ceMulFn (ceBasis 9) (ceBasis 0) = 0 :=
  (ceMulFn_basis 9 0).trans (ceMulBasis_eq_zero (by decide))
private lemma ceMulFn_0_9 : ceMulFn (ceBasis 0) (ceBasis 9) = 0 :=
  (ceMulFn_basis 0 9).trans (ceMulBasis_eq_zero (by decide))
private lemma ceMulFn_9_1 : ceMulFn (ceBasis 9) (ceBasis 1) = 0 :=
  (ceMulFn_basis 9 1).trans (ceMulBasis_eq_zero (by decide))
private lemma ceMulFn_1_9 : ceMulFn (ceBasis 1) (ceBasis 9) = 0 :=
  (ceMulFn_basis 1 9).trans (ceMulBasis_eq_zero (by decide))
private lemma ceMulFn_9_2 : ceMulFn (ceBasis 9) (ceBasis 2) = 0 :=
  (ceMulFn_basis 9 2).trans (ceMulBasis_eq_zero (by decide))
private lemma ceMulFn_2_9 : ceMulFn (ceBasis 2) (ceBasis 9) = 0 :=
  (ceMulFn_basis 2 9).trans (ceMulBasis_eq_zero (by decide))
private lemma ceMulFn_9_3 : ceMulFn (ceBasis 9) (ceBasis 3) = ceBasis 12 :=
  (ceMulFn_basis 9 3).trans (ceMulBasis_eq_basis (by decide))
private lemma ceMulFn_3_9 : ceMulFn (ceBasis 3) (ceBasis 9) = -ceBasis 12 :=
  (ceMulFn_basis 3 9).trans (ceMulBasis_eq_neg_basis (by decide))

private lemma ceMulFn_10_0 : ceMulFn (ceBasis 10) (ceBasis 0) = 0 :=
  (ceMulFn_basis 10 0).trans (ceMulBasis_eq_zero (by decide))
private lemma ceMulFn_0_10 : ceMulFn (ceBasis 0) (ceBasis 10) = 0 :=
  (ceMulFn_basis 0 10).trans (ceMulBasis_eq_zero (by decide))
private lemma ceMulFn_10_1 : ceMulFn (ceBasis 10) (ceBasis 1) = ceBasis 12 :=
  (ceMulFn_basis 10 1).trans (ceMulBasis_eq_basis (by decide))
private lemma ceMulFn_1_10 : ceMulFn (ceBasis 1) (ceBasis 10) = -ceBasis 12 :=
  (ceMulFn_basis 1 10).trans (ceMulBasis_eq_neg_basis (by decide))
private lemma ceMulFn_10_2 : ceMulFn (ceBasis 10) (ceBasis 2) = 0 :=
  (ceMulFn_basis 10 2).trans (ceMulBasis_eq_zero (by decide))
private lemma ceMulFn_2_10 : ceMulFn (ceBasis 2) (ceBasis 10) = 0 :=
  (ceMulFn_basis 2 10).trans (ceMulBasis_eq_zero (by decide))
private lemma ceMulFn_10_3 : ceMulFn (ceBasis 10) (ceBasis 3) = 0 :=
  (ceMulFn_basis 10 3).trans (ceMulBasis_eq_zero (by decide))
private lemma ceMulFn_3_10 : ceMulFn (ceBasis 3) (ceBasis 10) = 0 :=
  (ceMulFn_basis 3 10).trans (ceMulBasis_eq_zero (by decide))

private lemma ceMulFn_11_0 : ceMulFn (ceBasis 11) (ceBasis 0) = 0 :=
  (ceMulFn_basis 11 0).trans (ceMulBasis_eq_zero (by decide))
private lemma ceMulFn_0_11 : ceMulFn (ceBasis 0) (ceBasis 11) = 0 :=
  (ceMulFn_basis 0 11).trans (ceMulBasis_eq_zero (by decide))
private lemma ceMulFn_11_1 : ceMulFn (ceBasis 11) (ceBasis 1) = ceBasis 12 :=
  (ceMulFn_basis 11 1).trans (ceMulBasis_eq_basis (by decide))
private lemma ceMulFn_1_11 : ceMulFn (ceBasis 1) (ceBasis 11) = -ceBasis 12 :=
  (ceMulFn_basis 1 11).trans (ceMulBasis_eq_neg_basis (by decide))
private lemma ceMulFn_11_2 : ceMulFn (ceBasis 11) (ceBasis 2) = 0 :=
  (ceMulFn_basis 11 2).trans (ceMulBasis_eq_zero (by decide))
private lemma ceMulFn_2_11 : ceMulFn (ceBasis 2) (ceBasis 11) = 0 :=
  (ceMulFn_basis 2 11).trans (ceMulBasis_eq_zero (by decide))
private lemma ceMulFn_11_3 : ceMulFn (ceBasis 11) (ceBasis 3) = 0 :=
  (ceMulFn_basis 11 3).trans (ceMulBasis_eq_zero (by decide))
private lemma ceMulFn_3_11 : ceMulFn (ceBasis 3) (ceBasis 11) = 0 :=
  (ceMulFn_basis 3 11).trans (ceMulBasis_eq_zero (by decide))

private lemma ceMulFn_mid_zero {a b : Fin 13} (ha : 4 ≤ a.val) (hb : 4 ≤ b.val) :
    ceMulFn (ceBasis a) (ceBasis b) = 0 := by
  rw [ceMulFn_basis]
  ext c
  have h0 : ∀ a b c : Fin 13, 4 ≤ a.val → 4 ≤ b.val → ceMulBasis a b c = 0 := by decide
  exact h0 a b c ha hb

private lemma ceMulFn_4_5 : ceMulFn (ceBasis 4) (ceBasis 5) = 0 :=
  ceMulFn_mid_zero (by decide) (by decide)
private lemma ceMulFn_4_6 : ceMulFn (ceBasis 4) (ceBasis 6) = 0 :=
  ceMulFn_mid_zero (by decide) (by decide)
private lemma ceMulFn_4_7 : ceMulFn (ceBasis 4) (ceBasis 7) = 0 :=
  ceMulFn_mid_zero (by decide) (by decide)
private lemma ceMulFn_5_4 : ceMulFn (ceBasis 5) (ceBasis 4) = 0 :=
  ceMulFn_mid_zero (by decide) (by decide)
private lemma ceMulFn_5_6 : ceMulFn (ceBasis 5) (ceBasis 6) = 0 :=
  ceMulFn_mid_zero (by decide) (by decide)
private lemma ceMulFn_5_7 : ceMulFn (ceBasis 5) (ceBasis 7) = 0 :=
  ceMulFn_mid_zero (by decide) (by decide)
private lemma ceMulFn_6_4 : ceMulFn (ceBasis 6) (ceBasis 4) = 0 :=
  ceMulFn_mid_zero (by decide) (by decide)
private lemma ceMulFn_6_5 : ceMulFn (ceBasis 6) (ceBasis 5) = 0 :=
  ceMulFn_mid_zero (by decide) (by decide)
private lemma ceMulFn_6_7 : ceMulFn (ceBasis 6) (ceBasis 7) = 0 :=
  ceMulFn_mid_zero (by decide) (by decide)
private lemma ceMulFn_7_4 : ceMulFn (ceBasis 7) (ceBasis 4) = 0 :=
  ceMulFn_mid_zero (by decide) (by decide)
private lemma ceMulFn_7_5 : ceMulFn (ceBasis 7) (ceBasis 5) = 0 :=
  ceMulFn_mid_zero (by decide) (by decide)
private lemma ceMulFn_7_6 : ceMulFn (ceBasis 7) (ceBasis 6) = 0 :=
  ceMulFn_mid_zero (by decide) (by decide)

private def ceBasis4 : Fin 4 → (Fin 13 → ℚ)
  | 0 => ceBasis 0
  | 1 => ceBasis 1
  | 2 => ceBasis 2
  | 3 => ceBasis 3

private lemma ceBasis4_eq (i : Fin 4) : ceBasis4 i = ceBasis ⟨i.val, by omega⟩ := by
  fin_cases i <;> rfl

attribute [local simp] ceMulFn_self ceMulFn_zero_left ceMulFn_zero_right
  ceMulFn_neg_left ceMulFn_neg_right ceMulFn_add_right
  ceMulFn_0_1 ceMulFn_1_0 ceMulFn_2_1 ceMulFn_1_2 ceMulFn_2_3 ceMulFn_3_2
  ceMulFn_0_3 ceMulFn_3_0 ceMulFn_0_2 ceMulFn_2_0 ceMulFn_1_3 ceMulFn_3_1
  ceMulFn_4_0 ceMulFn_0_4 ceMulFn_4_1 ceMulFn_1_4 ceMulFn_4_2 ceMulFn_2_4
  ceMulFn_4_3 ceMulFn_3_4 ceMulFn_5_0 ceMulFn_0_5 ceMulFn_5_1 ceMulFn_1_5
  ceMulFn_5_2 ceMulFn_2_5 ceMulFn_5_3 ceMulFn_3_5 ceMulFn_6_0 ceMulFn_0_6
  ceMulFn_6_1 ceMulFn_1_6 ceMulFn_6_2 ceMulFn_2_6 ceMulFn_6_3 ceMulFn_3_6
  ceMulFn_7_0 ceMulFn_0_7 ceMulFn_7_1 ceMulFn_1_7 ceMulFn_7_2 ceMulFn_2_7
  ceMulFn_7_3 ceMulFn_3_7 ceMulFn_8_0 ceMulFn_0_8 ceMulFn_8_1 ceMulFn_1_8
  ceMulFn_8_2 ceMulFn_2_8 ceMulFn_8_3 ceMulFn_3_8 ceMulFn_9_0 ceMulFn_0_9
  ceMulFn_9_1 ceMulFn_1_9 ceMulFn_9_2 ceMulFn_2_9 ceMulFn_9_3 ceMulFn_3_9
  ceMulFn_10_0 ceMulFn_0_10 ceMulFn_10_1 ceMulFn_1_10 ceMulFn_10_2 ceMulFn_2_10
  ceMulFn_10_3 ceMulFn_3_10 ceMulFn_11_0 ceMulFn_0_11 ceMulFn_11_1 ceMulFn_1_11
  ceMulFn_11_2 ceMulFn_2_11 ceMulFn_11_3 ceMulFn_3_11
  ceMulFn_4_5 ceMulFn_4_6 ceMulFn_4_7
  ceMulFn_5_4 ceMulFn_5_6 ceMulFn_5_7
  ceMulFn_6_4 ceMulFn_6_5 ceMulFn_6_7
  ceMulFn_7_4 ceMulFn_7_5 ceMulFn_7_6

private lemma malcevDefect_basis4_eval (a b c d : Fin 4) :
    malcevDefect (ceBasis4 a) (ceBasis4 b) (ceBasis4 c) (ceBasis4 d) =
      (2 : ℚ) • ceMulFn (ceBasis4 a)
        (ceMulFn (ceMulFn (ceBasis4 b) (ceBasis4 c)) (ceBasis4 d) +
          (ceMulFn (ceMulFn (ceBasis4 c) (ceBasis4 d)) (ceBasis4 b) +
            ceMulFn (ceMulFn (ceBasis4 d) (ceBasis4 b)) (ceBasis4 c))) -
      ((ceMulFn (ceMulFn (ceBasis4 a) (ceBasis4 b)) (ceMulFn (ceBasis4 c) (ceBasis4 d)) +
          ceMulFn (ceMulFn (ceBasis4 b) (ceMulFn (ceBasis4 c) (ceBasis4 d))) (ceBasis4 a) +
          ceMulFn (ceMulFn (ceMulFn (ceBasis4 c) (ceBasis4 d)) (ceBasis4 a)) (ceBasis4 b)) +
        (ceMulFn (ceMulFn (ceBasis4 a) (ceBasis4 c)) (ceMulFn (ceBasis4 d) (ceBasis4 b)) +
          ceMulFn (ceMulFn (ceBasis4 c) (ceMulFn (ceBasis4 d) (ceBasis4 b))) (ceBasis4 a) +
          ceMulFn (ceMulFn (ceMulFn (ceBasis4 d) (ceBasis4 b)) (ceBasis4 a)) (ceBasis4 c)) +
        (ceMulFn (ceMulFn (ceBasis4 a) (ceBasis4 d)) (ceMulFn (ceBasis4 b) (ceBasis4 c)) +
          ceMulFn (ceMulFn (ceBasis4 d) (ceMulFn (ceBasis4 b) (ceBasis4 c))) (ceBasis4 a) +
          ceMulFn (ceMulFn (ceMulFn (ceBasis4 b) (ceBasis4 c)) (ceBasis4 a)) (ceBasis4 d))) := by
  simp only [malcevDefect, homSuperJacobian_apply, ce_mul_eq, ce_twist_eq,
    koszulSign_zero_left, one_smul, ceMul_eq_ceMulFn, add_assoc]

private lemma malcevDefect_basis4_0 (b c d : Fin 4) :
    malcevDefect (ceBasis4 0) (ceBasis4 b) (ceBasis4 c) (ceBasis4 d) = 0 := by
  rw [malcevDefect_basis4_eval]; fin_cases b <;> fin_cases c <;> fin_cases d <;> simp [ceBasis4]

private lemma malcevDefect_basis4_1 (b c d : Fin 4) :
    malcevDefect (ceBasis4 1) (ceBasis4 b) (ceBasis4 c) (ceBasis4 d) = 0 := by
  rw [malcevDefect_basis4_eval]; fin_cases b <;> fin_cases c <;> fin_cases d <;> simp [ceBasis4]

private lemma malcevDefect_basis4_2 (b c d : Fin 4) :
    malcevDefect (ceBasis4 2) (ceBasis4 b) (ceBasis4 c) (ceBasis4 d) = 0 := by
  rw [malcevDefect_basis4_eval]; fin_cases b <;> fin_cases c <;> fin_cases d <;> simp [ceBasis4]

private lemma malcevDefect_basis4_3 (b c d : Fin 4) :
    malcevDefect (ceBasis4 3) (ceBasis4 b) (ceBasis4 c) (ceBasis4 d) = 0 := by
  rw [malcevDefect_basis4_eval]; fin_cases b <;> fin_cases c <;> fin_cases d <;> simp [ceBasis4]

private lemma malcevDefect_basis4 (a b c d : Fin 4) :
    malcevDefect (ceBasis4 a) (ceBasis4 b) (ceBasis4 c) (ceBasis4 d) = 0 := by
  fin_cases a
  · exact malcevDefect_basis4_0 b c d
  · exact malcevDefect_basis4_1 b c d
  · exact malcevDefect_basis4_2 b c d
  · exact malcevDefect_basis4_3 b c d

private lemma malcevDefect_basis (a b c d : Fin 13) :
    malcevDefect (ceBasis a) (ceBasis b) (ceBasis c) (ceBasis d) = 0 := by
  by_cases h5 : 5 ≤ ceDeg a + ceDeg b + ceDeg c + ceDeg d
  · exact malcevDefect_eq_zero_of_deg_ge_five h5
  · have hda := ceDeg_pos a
    have hdb := ceDeg_pos b
    have hdc := ceDeg_pos c
    have hdd := ceDeg_pos d
    have ha : a.val < 4 := (ceDeg_eq_one_iff a).mp (by omega)
    have hb : b.val < 4 := (ceDeg_eq_one_iff b).mp (by omega)
    have hc : c.val < 4 := (ceDeg_eq_one_iff c).mp (by omega)
    have hd : d.val < 4 := (ceDeg_eq_one_iff d).mp (by omega)
    have h := malcevDefect_basis4 ⟨a.val, ha⟩ ⟨b.val, hb⟩ ⟨c.val, hc⟩ ⟨d.val, hd⟩
    simpa only [ceBasis4_eq] using h

private lemma malcevDefect_linear_1 (t₁ t₂ x y z : Fin 13 → ℚ) :
    malcevDefect (t₁ + t₂) x y z = malcevDefect t₁ x y z + malcevDefect t₂ x y z := by
  simp only [malcevDefect, homSuperJacobian_apply, koszulSign_zero_left, one_smul,
    map_add, LinearMap.add_apply, smul_add]
  abel

private lemma malcevDefect_smul_1 (r : ℚ) (t x y z : Fin 13 → ℚ) :
    malcevDefect (r • t) x y z = r • malcevDefect t x y z := by
  simp only [malcevDefect, homSuperJacobian_apply, koszulSign_zero_left, one_smul,
    map_smul, LinearMap.smul_apply, smul_add, smul_sub, smul_comm (2 : ℚ) r]

private lemma malcevDefect_linear_2 (t x₁ x₂ y z : Fin 13 → ℚ) :
    malcevDefect t (x₁ + x₂) y z = malcevDefect t x₁ y z + malcevDefect t x₂ y z := by
  simp only [malcevDefect, homSuperJacobian_apply, koszulSign_zero_left, one_smul,
    map_add, LinearMap.add_apply, smul_add]
  abel

private lemma malcevDefect_smul_2 (r : ℚ) (t x y z : Fin 13 → ℚ) :
    malcevDefect t (r • x) y z = r • malcevDefect t x y z := by
  simp only [malcevDefect, homSuperJacobian_apply, koszulSign_zero_left, one_smul,
    map_smul, map_add, LinearMap.smul_apply, smul_add, smul_sub, smul_comm (2 : ℚ) r]

private lemma malcevDefect_linear_3 (t x y₁ y₂ z : Fin 13 → ℚ) :
    malcevDefect t x (y₁ + y₂) z = malcevDefect t x y₁ z + malcevDefect t x y₂ z := by
  simp only [malcevDefect, homSuperJacobian_apply, koszulSign_zero_left, one_smul,
    map_add, LinearMap.add_apply, smul_add]
  abel

private lemma malcevDefect_smul_3 (r : ℚ) (t x y z : Fin 13 → ℚ) :
    malcevDefect t x (r • y) z = r • malcevDefect t x y z := by
  simp only [malcevDefect, homSuperJacobian_apply, koszulSign_zero_left, one_smul,
    map_smul, map_add, LinearMap.smul_apply, smul_add, smul_sub, smul_comm (2 : ℚ) r]

private lemma malcevDefect_linear_4 (t x y z₁ z₂ : Fin 13 → ℚ) :
    malcevDefect t x y (z₁ + z₂) = malcevDefect t x y z₁ + malcevDefect t x y z₂ := by
  simp only [malcevDefect, homSuperJacobian_apply, koszulSign_zero_left, one_smul,
    map_add, LinearMap.add_apply, smul_add]
  abel

private lemma malcevDefect_smul_4 (r : ℚ) (t x y z : Fin 13 → ℚ) :
    malcevDefect t x y (r • z) = r • malcevDefect t x y z := by
  simp only [malcevDefect, homSuperJacobian_apply, koszulSign_zero_left, one_smul,
    map_smul, map_add, LinearMap.smul_apply, smul_add, smul_sub, smul_comm (2 : ℚ) r]

private lemma vec_eq_sum_ceBasis (v : Fin 13 → ℚ) :
    v = ∑ a : Fin 13, v a • ceBasis a := by
  ext c
  rw [Finset.sum_apply, Finset.sum_eq_single c]
  · simp [ceBasis]
  · intro a _ ha
    simp [ceBasis, Pi.single_eq_of_ne ha.symm]
  · intro hc
    exact absurd (Finset.mem_univ c) hc

private lemma malcevDefect_eq_zero (t x y z : Fin 13 → ℚ) :
    malcevDefect t x y z = 0 := by
  conv_lhs =>
    rw [vec_eq_sum_ceBasis t, vec_eq_sum_ceBasis x, vec_eq_sum_ceBasis y, vec_eq_sum_ceBasis z]
  have hsum1 : ∀ (s : Finset (Fin 13)) (u v w : Fin 13 → ℚ),
      malcevDefect (∑ a ∈ s, t a • ceBasis a) u v w =
        ∑ a ∈ s, t a • malcevDefect (ceBasis a) u v w := by
    intro s u v w
    induction s using Finset.induction_on with
    | empty =>
      have h0 : malcevDefect 0 u v w = 0 := by
        simpa using malcevDefect_smul_1 0 0 u v w
      simpa using h0
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, malcevDefect_linear_1, malcevDefect_smul_1, ih,
        Finset.sum_insert ha]
  have hsum2 : ∀ (s : Finset (Fin 13)) (a : Fin 13) (v w : Fin 13 → ℚ),
      malcevDefect (ceBasis a) (∑ b ∈ s, x b • ceBasis b) v w =
        ∑ b ∈ s, x b • malcevDefect (ceBasis a) (ceBasis b) v w := by
    intro s a v w
    induction s using Finset.induction_on with
    | empty =>
      have h0 : malcevDefect (ceBasis a) 0 v w = 0 := by
        simpa using malcevDefect_smul_2 0 (ceBasis a) 0 v w
      simpa using h0
    | @insert b s hb ih =>
      rw [Finset.sum_insert hb, malcevDefect_linear_2, malcevDefect_smul_2, ih,
        Finset.sum_insert hb]
  have hsum3 : ∀ (s : Finset (Fin 13)) (a b : Fin 13) (w : Fin 13 → ℚ),
      malcevDefect (ceBasis a) (ceBasis b) (∑ c ∈ s, y c • ceBasis c) w =
        ∑ c ∈ s, y c • malcevDefect (ceBasis a) (ceBasis b) (ceBasis c) w := by
    intro s a b w
    induction s using Finset.induction_on with
    | empty =>
      have h0 : malcevDefect (ceBasis a) (ceBasis b) 0 w = 0 := by
        simpa using malcevDefect_smul_3 0 (ceBasis a) (ceBasis b) 0 w
      simpa using h0
    | @insert c s hc ih =>
      rw [Finset.sum_insert hc, malcevDefect_linear_3, malcevDefect_smul_3, ih,
        Finset.sum_insert hc]
  have hsum4 : ∀ (s : Finset (Fin 13)) (a b c : Fin 13),
      malcevDefect (ceBasis a) (ceBasis b) (ceBasis c) (∑ d ∈ s, z d • ceBasis d) =
        ∑ d ∈ s, z d • malcevDefect (ceBasis a) (ceBasis b) (ceBasis c) (ceBasis d) := by
    intro s a b c
    induction s using Finset.induction_on with
    | empty =>
      have h0 : malcevDefect (ceBasis a) (ceBasis b) (ceBasis c) 0 = 0 := by
        simpa using malcevDefect_smul_4 0 (ceBasis a) (ceBasis b) (ceBasis c) 0
      simpa using h0
    | @insert d s hd ih =>
      rw [Finset.sum_insert hd, malcevDefect_linear_4, malcevDefect_smul_4, ih,
        Finset.sum_insert hd]
  rw [hsum1]
  apply Finset.sum_eq_zero
  intro a _
  rw [hsum2, Finset.sum_eq_zero]
  · simp
  · intro b _
    rw [hsum3, Finset.sum_eq_zero]
    · simp
    · intro c _
      rw [hsum4, Finset.sum_eq_zero]
      · simp
      · intro d _
        rw [malcevDefect_basis, smul_zero]

/-- The `13`-dimensional algebra on `purelyEvenGrading ℚ (Fin 13 → ℚ)` satisfies the Hom-Malcev
super-identity (Eq. (4), Definition 2.3). -/
theorem counterexample_satisfiesHomMalcevIdentity :
    SatisfiesHomMalcevIdentity (purelyEvenGrading ℚ (Fin 13 → ℚ)) := by
  intro l i j k t x y z ht hx hy hz
  rcases eq_zero_or_eq_one l with rfl | rfl
  · rcases eq_zero_or_eq_one i with rfl | rfl
    · rcases eq_zero_or_eq_one j with rfl | rfl
      · rcases eq_zero_or_eq_one k with rfl | rfl
        · apply sub_eq_zero.mp
          simpa [malcevDefect, ce_mul_eq, ce_twist_eq, ceMul_eq_ceMulFn] using
            malcevDefect_eq_zero t x y z
        · have hz0 : z = 0 := (mem_purelyEvenGrading_one_iff ℚ (Fin 13 → ℚ)).mp hz
          subst hz0
          simp [homSuperJacobian_zero_mid, homSuperJacobian_zero_right]
      · have hy0 : y = 0 := (mem_purelyEvenGrading_one_iff ℚ (Fin 13 → ℚ)).mp hy
        subst hy0
        simp [homSuperJacobian_zero_mid, homSuperJacobian_zero_right]
    · have hx0 : x = 0 := (mem_purelyEvenGrading_one_iff ℚ (Fin 13 → ℚ)).mp hx
      subst hx0
      simp [homSuperJacobian_zero_left, homSuperJacobian_zero_mid,
        homSuperJacobian_zero_right]
  · have ht0 : t = 0 := (mem_purelyEvenGrading_one_iff ℚ (Fin 13 → ℚ)).mp ht
    subst ht0
    simp [homSuperJacobian_zero_left]

/-- `HomMalcevSuperalgebra ℚ` structure on `purelyEvenGrading ℚ (Fin 13 → ℚ)`. -/
@[instance_reducible]
def counterexampleHomMalcevSuperalgebra :
    HomMalcevSuperalgebra ℚ (purelyEvenGrading ℚ (Fin 13 → ℚ)) where
  hom_malcev := counterexample_satisfiesHomMalcevIdentity

/-! ### Failure of Eq. (5) and Eq. (3) on `(e₀, e₁, e₂, e₃)` -/

/-- Counterexample to the converse implication `Eq. (4) → Eq. (5)` asserted in the unnumbered
"Moreover..." paragraph (`main.tex` lines 80–91): the Hom-Malcev superalgebra
`purelyEvenGrading ℚ (Fin 13 → ℚ)` fails the alternative Hom-Malcev super-identity (Eq. (5)) on
`(e₀, e₁, e₂, e₃)`. -/
theorem counterexample_not_altIdentity :
    ¬ SatisfiesHomMalcevAltIdentity (purelyEvenGrading ℚ (Fin 13 → ℚ)) := by
  intro halt
  have h := halt (mem_purelyEvenGrading_zero ℚ (Fin 13 → ℚ) (ceBasis 0))
    (mem_purelyEvenGrading_zero ℚ (Fin 13 → ℚ) (ceBasis 1))
    (mem_purelyEvenGrading_zero ℚ (Fin 13 → ℚ) (ceBasis 2))
    (mem_purelyEvenGrading_zero ℚ (Fin 13 → ℚ) (ceBasis 3))
  have hc := congrFun h 12
  simp only [homSuperJacobian_apply, ce_mul_eq, ce_twist_eq, zero_add, koszulSign_zero_left,
    one_smul, ceMulFn_0_1, ceMulFn_1_0, ceMulFn_2_1, ceMulFn_2_3, ceMulFn_3_1, ceMulFn_1_2,
    ceMulFn_0_3, ceMulFn_6_4, ceMulFn_3_4, ceMulFn_4_2, ceMulFn_4_3, ceMulFn_6_1, ceMulFn_5_3,
    ceMulFn_5_0, ceMulFn_7_1, ceMulFn_7_5, ceMulFn_3_5, ceMulFn_8_3, ceMulFn_9_3,
    ceMulFn_zero_left, ceMulFn_neg_left, Pi.add_apply, Pi.neg_apply, Pi.zero_apply,
    Pi.smul_apply] at hc
  simp only [ceBasis, Pi.single_apply] at hc
  norm_num at hc

/-- Counterexample to `Eq. (4) → Eq. (3)` asserted in Theorem 1.1 and the subsequent
"Moreover..." paragraph (`main.tex` lines 71–91): the Hom-Malcev superalgebra
`purelyEvenGrading ℚ (Fin 13 → ℚ)` fails the main super-identity (Eq. (3)) on `(e₀, e₁, e₂, e₃)`. -/
theorem counterexample_not_mainSuperIdentity :
    ¬ SatisfiesMainSuperIdentity (purelyEvenGrading ℚ (Fin 13 → ℚ)) := by
  intro hs1
  have h := hs1 (mem_purelyEvenGrading_zero ℚ (Fin 13 → ℚ) (ceBasis 0))
    (mem_purelyEvenGrading_zero ℚ (Fin 13 → ℚ) (ceBasis 1))
    (mem_purelyEvenGrading_zero ℚ (Fin 13 → ℚ) (ceBasis 2))
    (mem_purelyEvenGrading_zero ℚ (Fin 13 → ℚ) (ceBasis 3))
  have hc := congrFun h 12
  simp only [homSuperJacobian_apply, ce_mul_eq, ce_twist_eq, zero_add, koszulSign_zero_left,
    one_smul, ceMulFn_0_1, ceMulFn_2_3, ceMulFn_3_1, ceMulFn_1_2, ceMulFn_0_2,
    ceMulFn_3_0, ceMulFn_4_2, ceMulFn_4_6, ceMulFn_6_4, ceMulFn_3_4, ceMulFn_6_1,
    ceMulFn_6_0, ceMulFn_5_3, ceMulFn_7_2, ceMulFn_1_6, ceMulFn_8_3,
    ceMulFn_10_1, ceMulFn_11_1, ceMulFn_zero_left, ceMulFn_zero_right,
    ceMulFn_neg_left, ceMulFn_neg_right, ceMulFn_add_left, ceMulFn_add_right,
    Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at hc
  simp only [ceBasis, Pi.single_apply] at hc
  norm_num at hc

end Papers.arxiv_1708_03349
