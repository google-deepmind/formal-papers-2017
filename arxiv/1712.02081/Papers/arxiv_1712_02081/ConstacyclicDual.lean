module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongsheng Tang, Ting Yao, Shixin Zhu,
   Xiaoshan Kai, "A family of constacyclic codes over $\mathbb{F}_{2^{m}}+u\mathbb{F}_{2^{m}}$
   and its application to quantum codes", arXiv:1712.02081 (v2),
   https://arxiv.org/abs/1712.02081. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1712_02081.CyclicGenPolys
public import TauCeti.InformationTheory.Coding.EuclideanDual

/-!
# Canonical Generator Triples and Euclidean Duals for `(1+u)`-Constacyclic Codes (`Theorem 6.1`)

Existence, uniqueness, cardinality, and Euclidean dual generator polynomials for odd-length
`(1+u)`-constacyclic linear codes over $R = \mathbb{F}_{2^m} + u\mathbb{F}_{2^m}$
(`DualNumber F`), formalizing `Theorem 6.1` of `arXiv:1712.02081v2` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1712_02081.isUnit_coeff_zero_factors`,
  `Papers.arxiv_1712_02081.reciprocal_triple_prod`,
  `Papers.arxiv_1712_02081.constacyclicPolyCode_natCard_and_dual`.
* `Papers.arxiv_1712_02081.existsUnique_constacyclic_genPolys_and_dual` (`Theorem 6.1`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:1712.02081v2`), Section 6,
Theorem 6.1.
-/

public section

namespace Papers.arxiv_1712_02081

open Polynomial

/-! ### Canonical generator triples and Euclidean duals (`Theorem 6.1`) -/

section Theorem61

private lemma coeff_zero_mul {R : Type*} [CommRing R] (f g : R[X]) :
    (f * g).coeff 0 = f.coeff 0 * g.coeff 0 := by
  simp only [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul]

private lemma coeff_mul_reflect_eq_dotProduct_dual {R : Type*} [CommRing R] {n : ℕ} [NeZero n]
    (x y : Fin n → R) :
    (TauCeti.codewordToPoly x * Polynomial.reflect (n - 1) (TauCeti.codewordToPoly y)).coeff
      (n - 1) = x ⬝ᵥ y := by
  have hsucc : (n - 1).succ = n := Nat.succ_pred_eq_of_pos (NeZero.pos n)
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ (TauCeti.codewordToPoly x).coeff i *
      (Polynomial.reflect (n - 1) (TauCeti.codewordToPoly y)).coeff j),
    hsucc, dotProduct, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrev : Polynomial.revAt (n - 1) (n - 1 - (i : ℕ)) = (i : ℕ) := by
    rw [Polynomial.revAt_le (Nat.sub_le _ _)]; omega
  rw [TauCeti.coeff_codewordToPoly, Polynomial.coeff_reflect, hrev, TauCeti.coeff_codewordToPoly]

/-- Every factor in `f * g * h = X ^ n - C (onePlusU F)` (`n ≠ 0`) has invertible constant
coefficient. -/
theorem isUnit_coeff_zero_factors {F : Type*} [Field F] [CharP F 2] {n : ℕ} [NeZero n]
    {f g h : (DualNumber F)[X]} (hfgh : f * g * h = X ^ n - Polynomial.C (onePlusU F)) :
    IsUnit (f.coeff 0) ∧ IsUnit (g.coeff 0) ∧ IsUnit (h.coeff 0) := by
  have hM0 : IsUnit ((X ^ n - Polynomial.C (onePlusU F)).coeff 0) := by
    have _ : CharP (DualNumber F) 2 := charP_two_dualNumber F
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (NeZero.ne n).symm), zero_sub,
      Polynomial.coeff_C_zero, CharTwo.neg_eq]
    exact (onePlusUUnit F).isUnit
  have hprod0 : f.coeff 0 * g.coeff 0 * h.coeff 0 =
      (X ^ n - Polynomial.C (onePlusU F)).coeff 0 := by
    rw [← coeff_zero_mul, ← coeff_zero_mul, hfgh]
  refine ⟨IsUnit.of_mul_eq_one
      (g.coeff 0 * h.coeff 0 * ((hM0.unit⁻¹ : (DualNumber F)ˣ) : DualNumber F)) ?_,
    IsUnit.of_mul_eq_one
      (f.coeff 0 * h.coeff 0 * ((hM0.unit⁻¹ : (DualNumber F)ˣ) : DualNumber F)) ?_,
    IsUnit.of_mul_eq_one
      (f.coeff 0 * g.coeff 0 * ((hM0.unit⁻¹ : (DualNumber F)ˣ) : DualNumber F)) ?_⟩
  · calc f.coeff 0 * (g.coeff 0 * h.coeff 0 * ((hM0.unit⁻¹ : (DualNumber F)ˣ) : DualNumber F))
        = ((hM0.unit⁻¹ : (DualNumber F)ˣ) : DualNumber F) *
            (f.coeff 0 * g.coeff 0 * h.coeff 0) := by ring
      _ = 1 := by rw [hprod0]; exact Units.inv_mul_of_eq hM0.unit_spec
  · calc g.coeff 0 * (f.coeff 0 * h.coeff 0 * ((hM0.unit⁻¹ : (DualNumber F)ˣ) : DualNumber F))
        = ((hM0.unit⁻¹ : (DualNumber F)ˣ) : DualNumber F) *
            (f.coeff 0 * g.coeff 0 * h.coeff 0) := by ring
      _ = 1 := by rw [hprod0]; exact Units.inv_mul_of_eq hM0.unit_spec
  · calc h.coeff 0 * (f.coeff 0 * g.coeff 0 * ((hM0.unit⁻¹ : (DualNumber F)ˣ) : DualNumber F))
        = ((hM0.unit⁻¹ : (DualNumber F)ˣ) : DualNumber F) *
            (f.coeff 0 * g.coeff 0 * h.coeff 0) := by ring
      _ = 1 := by rw [hprod0]; exact Units.inv_mul_of_eq hM0.unit_spec

/-- If `f * g * h = X ^ n - C (onePlusU F)` with monic factors, then
`g* * f* * h* = X ^ n - C (onePlusU F)`. -/
theorem reciprocal_triple_prod {F : Type*} [Field F] [CharP F 2] {n : ℕ} [NeZero n]
    {f g h : (DualNumber F)[X]} (hmf : f.Monic) (hmg : g.Monic) (hmh : h.Monic)
    (hfgh : f * g * h = X ^ n - Polynomial.C (onePlusU F))
    (hf0 : IsUnit (f.coeff 0)) (hg0 : IsUnit (g.coeff 0)) (hh0 : IsUnit (h.coeff 0)) :
    reciprocalPoly g hg0 * reciprocalPoly f hf0 * reciprocalPoly h hh0 =
      X ^ n - Polynomial.C (onePlusU F) := by
  have hM0 : IsUnit ((X ^ n - Polynomial.C (onePlusU F)).coeff 0) := by
    rw [← hfgh, coeff_zero_mul, coeff_zero_mul]; exact (hf0.mul hg0).mul hh0
  have hmul1 :=
    reciprocalPoly_mul (by rw [coeff_zero_mul]; exact hf0.mul hg0) hh0 (hmf.mul hmg) hmh
  rw [reciprocalPoly_mul hf0 hg0 hmf hmg] at hmul1
  have hself : reciprocalPoly (f * g * h)
      (by rw [coeff_zero_mul, coeff_zero_mul]; exact (hf0.mul hg0).mul hh0) =
      X ^ n - Polynomial.C (onePlusU F) := by
    simpa only [hfgh] using reciprocalPoly_X_pow_sub_onePlusU (NeZero.pos n) hM0
  calc reciprocalPoly g hg0 * reciprocalPoly f hf0 * reciprocalPoly h hh0
      = reciprocalPoly f hf0 * reciprocalPoly g hg0 * reciprocalPoly h hh0 := by ring
    _ = X ^ n - Polynomial.C (onePlusU F) := hmul1.symm.trans hself

private lemma constacyclicPolyCode_dual_le {F : Type*} [Field F] [CharP F 2] {n : ℕ} [NeZero n]
    {f g h : (DualNumber F)[X]} (hmf : f.Monic) (hmg : g.Monic) (hmh : h.Monic)
    (hfgh : f * g * h = X ^ n - Polynomial.C (onePlusU F))
    (hf0 : IsUnit (f.coeff 0)) (hg0 : IsUnit (g.coeff 0)) (hh0 : IsUnit (h.coeff 0)) :
    constacyclicPolyCode n
        (reciprocalPoly g hg0 * reciprocalPoly h hh0)
        (Polynomial.C DualNumber.eps * reciprocalPoly g hg0 * reciprocalPoly f hf0) ≤
      Submodule.euclideanDual
        (constacyclicPolyCode n (f * h) (Polynomial.C DualNumber.eps * f * g)) := by
  intro y hy
  rw [Submodule.mem_euclideanDual]
  intro x hx
  rw [mem_constacyclicPolyCode] at hx hy
  set a := onePlusU F
  set M : (DualNumber F)[X] := X ^ n - Polynomial.C a
  have hM_monic : M.Monic := Polynomial.monic_X_pow_sub_C a (NeZero.ne n)
  have hM_deg : M.natDegree = n := Polynomial.natDegree_X_pow_sub_C (n := n) (a := a)
  set fs := reciprocalPoly f hf0
  set gs := reciprocalPoly g hg0
  set hs := reciprocalPoly h hh0
  have hm_fs : fs.Monic := reciprocalPoly_monic f hf0
  have hm_gs : gs.Monic := reciprocalPoly_monic g hg0
  have hm_hs : hs.Monic := reciprocalPoly_monic h hh0
  have hdeg_sum : f.natDegree + g.natDegree + h.natDegree = n := by
    calc f.natDegree + g.natDegree + h.natDegree
        = (f * g).natDegree + h.natDegree := by rw [hmf.natDegree_mul hmg]
      _ = (f * g * h).natDegree := ((hmf.mul hmg).natDegree_mul hmh).symm
      _ = n := by rw [hfgh, hM_deg]
  have hfs_deg : fs.natDegree = f.natDegree := reciprocalPoly_natDegree f hf0
  have hgs_deg : gs.natDegree = g.natDegree := reciprocalPoly_natDegree g hg0
  have hhs_deg : hs.natDegree = h.natDegree := reciprocalPoly_natDegree h hh0
  have hprod_star : fs * gs * hs = M := by
    calc fs * gs * hs = gs * fs * hs := by ring
      _ = M := reciprocal_triple_prod hmf hmg hmh hfgh hf0 hg0 hh0
  obtain ⟨u₁, z₁, hz₁, hy_eq1⟩ := Ideal.mem_span_insert.mp hy
  obtain ⟨u₂, z₂, hz₂, hy_eq2⟩ := Ideal.mem_span_insert.mp hz₁
  obtain ⟨u₃, hy_eq3⟩ := Ideal.mem_span_singleton.mp hz₂
  have hy_eq : TauCeti.codewordToPoly y =
      u₁ * (gs * hs) + (u₂ * (Polynomial.C DualNumber.eps * gs * fs) + u₃ * M) := by
    simpa only [smul_eq_mul] using hy_eq1.trans (by rw [hy_eq2, hy_eq3, mul_comm M u₃])
  set q₁ := u₁ %ₘ fs
  set q₂ := u₂ %ₘ hs
  have hq₁_deg : q₁.degree < fs.degree := Polynomial.degree_modByMonic_lt u₁ hm_fs
  have hq₂_deg : q₂.degree < hs.degree := Polynomial.degree_modByMonic_lt u₂ hm_hs
  have h_deg1 : (q₁ * (gs * hs)).degree < (n : WithBot ℕ) := by
    by_cases hq10 : q₁ = 0
    · rw [hq10, zero_mul, Polynomial.degree_zero]; exact WithBot.bot_lt_coe n
    · have hq1_nat := (Polynomial.natDegree_lt_iff_degree_lt hq10).mpr
        (Polynomial.degree_eq_natDegree hm_fs.ne_zero ▸ hq₁_deg)
      rw [hfs_deg] at hq1_nat
      have hlc : q₁.leadingCoeff * (gs * hs).leadingCoeff ≠ 0 := by
        rw [(hm_gs.mul hm_hs).leadingCoeff, mul_one]
        exact Polynomial.leadingCoeff_ne_zero.mpr hq10
      have hprod1_ne : q₁ * (gs * hs) ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mp ((Polynomial.leadingCoeff_mul' hlc).symm ▸ hlc)
      rw [Polynomial.degree_eq_natDegree hprod1_ne,
        Polynomial.natDegree_mul' hlc, hm_gs.natDegree_mul hm_hs, hgs_deg, hhs_deg]
      have hlt : q₁.natDegree + (g.natDegree + h.natDegree) < n := by omega
      exact mod_cast hlt
  have h_deg2 : (q₂ * (Polynomial.C DualNumber.eps * gs * fs)).degree < (n : WithBot ℕ) := by
    by_cases hq20 : q₂ = 0
    · rw [hq20, zero_mul, Polynomial.degree_zero]; exact WithBot.bot_lt_coe n
    · have hq2_nat := (Polynomial.natDegree_lt_iff_degree_lt hq20).mpr
        (Polynomial.degree_eq_natDegree hm_hs.ne_zero ▸ hq₂_deg)
      rw [hhs_deg] at hq2_nat
      have h_le : (q₂ * (Polynomial.C DualNumber.eps * gs * fs)).natDegree ≤
          q₂.natDegree + (g.natDegree + f.natDegree) := by
        calc (q₂ * (Polynomial.C DualNumber.eps * gs * fs)).natDegree
            ≤ q₂.natDegree + (Polynomial.C DualNumber.eps * gs * fs).natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ q₂.natDegree + ((Polynomial.C DualNumber.eps * gs).natDegree + fs.natDegree) :=
              Nat.add_le_add_left Polynomial.natDegree_mul_le _
          _ ≤ q₂.natDegree + ((0 + gs.natDegree) + fs.natDegree) := by
              gcongr; exact Polynomial.natDegree_mul_le.trans (by simp)
          _ = q₂.natDegree + (g.natDegree + f.natDegree) := by rw [hgs_deg, hfs_deg]; omega
      by_cases hprod0 : q₂ * (Polynomial.C DualNumber.eps * gs * fs) = 0
      · rw [hprod0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe n
      · rw [Polynomial.degree_eq_natDegree hprod0]
        have hlt : (q₂ * (Polynomial.C DualNumber.eps * gs * fs)).natDegree < n := by omega
        exact mod_cast hlt
  have hsum_deg :
      (q₁ * (gs * hs) + q₂ * (Polynomial.C DualNumber.eps * gs * fs)).degree < M.degree := by
    rw [Polynomial.degree_eq_natDegree hM_monic.ne_zero, hM_deg]
    exact lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt h_deg1 h_deg2)
  have hmod_eq :
      TauCeti.codewordToPoly y = q₁ * (gs * hs) + q₂ * (Polynomial.C DualNumber.eps * gs * fs) := by
    have hdiff : TauCeti.codewordToPoly y -
        (q₁ * (gs * hs) + q₂ * (Polynomial.C DualNumber.eps * gs * fs)) =
        M * ((u₁ /ₘ fs) + Polynomial.C DualNumber.eps * (u₂ /ₘ hs) + u₃) := by
      rw [hy_eq]
      nth_rw 1 [← Polynomial.modByMonic_add_div u₁ fs, ← Polynomial.modByMonic_add_div u₂ hs]
      rw [← hprod_star]; ring
    have hy_deg : (TauCeti.codewordToPoly y).degree < M.degree := by
      rw [Polynomial.degree_eq_natDegree hM_monic.ne_zero, hM_deg]
      exact TauCeti.degree_codewordToPoly_lt y
    have hsub_deg : (TauCeti.codewordToPoly y -
        (q₁ * (gs * hs) + q₂ * (Polynomial.C DualNumber.eps * gs * fs))).degree < M.degree :=
      lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt hy_deg hsum_deg)
    by_contra hne
    have hr_ne : (u₁ /ₘ fs) + Polynomial.C DualNumber.eps * (u₂ /ₘ hs) + u₃ ≠ 0 := fun h ↦
      hne (sub_eq_zero.mp (by rw [hdiff, h, mul_zero]))
    have hlc : M.leadingCoeff *
        ((u₁ /ₘ fs) + Polynomial.C DualNumber.eps * (u₂ /ₘ hs) + u₃).leadingCoeff ≠ 0 := by
      rw [hM_monic.leadingCoeff, one_mul]; exact Polynomial.leadingCoeff_ne_zero.mpr hr_ne
    have hge : M.natDegree ≤ (TauCeti.codewordToPoly y -
        (q₁ * (gs * hs) + q₂ * (Polynomial.C DualNumber.eps * gs * fs))).natDegree := by
      rw [hdiff, Polynomial.natDegree_mul' hlc]; exact Nat.le_add_right _ _
    have hlt_nat := (Polynomial.natDegree_lt_iff_degree_lt (sub_ne_zero.mpr hne)).mpr
      (Polynomial.degree_eq_natDegree hM_monic.ne_zero ▸ hsub_deg)
    omega
  have hn_pos : 0 < n := NeZero.pos n
  have href_y : ∃ R₁ R₂ : (DualNumber F)[X],
      Polynomial.reflect (n - 1) (TauCeti.codewordToPoly y) =
        R₁ * (g * h) + R₂ * (Polynomial.C DualNumber.eps * g * f) := by
    rw [hmod_eq, Polynomial.reflect_add]
    have hd1 : (gs * hs).natDegree = g.natDegree + h.natDegree := by
      rw [hm_gs.natDegree_mul hm_hs, hgs_deg, hhs_deg]
    have hd2 : (gs * fs).natDegree = g.natDegree + f.natDegree := by
      rw [hm_gs.natDegree_mul hm_fs, hgs_deg, hfs_deg]
    have hrev_gh : ∃ c₁ : DualNumber F, (gs * hs).reverse = Polynomial.C c₁ * (g * h) := by
      have hgh0 : IsUnit ((g * h).coeff 0) := by rw [coeff_zero_mul]; exact hg0.mul hh0
      have hinv := reciprocalPoly_reciprocalPoly (g * h) hgh0 (hmg.mul hmh)
      have hrec_eq : reciprocalPoly (g * h) hgh0 = gs * hs :=
        reciprocalPoly_mul hg0 hh0 hmg hmh
      set r0 := reciprocalPoly_isUnit_coeff_zero (g * h) hgh0 (hmg.mul hmh)
      refine ⟨(r0.unit : DualNumber F), ?_⟩
      have h1 : Polynomial.C ((r0.unit : (DualNumber F)ˣ) : DualNumber F) *
          (Polynomial.C ((r0.unit⁻¹ : (DualNumber F)ˣ) : DualNumber F) * (gs * hs).reverse) =
          Polynomial.C ((r0.unit : (DualNumber F)ˣ) : DualNumber F) * (g * h) := by
        rw [← hrec_eq, ← reciprocalPoly_def _ r0, hinv]
      rw [← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul] at h1
      exact h1
    have hrev_gf : ∃ c₂ : DualNumber F, (gs * fs).reverse = Polynomial.C c₂ * (g * f) := by
      have hgf0 : IsUnit ((g * f).coeff 0) := by rw [coeff_zero_mul]; exact hg0.mul hf0
      have hinv := reciprocalPoly_reciprocalPoly (g * f) hgf0 (hmg.mul hmf)
      have hrec_eq : reciprocalPoly (g * f) hgf0 = gs * fs :=
        reciprocalPoly_mul hg0 hf0 hmg hmf
      set r0 := reciprocalPoly_isUnit_coeff_zero (g * f) hgf0 (hmg.mul hmf)
      refine ⟨(r0.unit : DualNumber F), ?_⟩
      have h1 : Polynomial.C ((r0.unit : (DualNumber F)ˣ) : DualNumber F) *
          (Polynomial.C ((r0.unit⁻¹ : (DualNumber F)ˣ) : DualNumber F) * (gs * fs).reverse) =
          Polynomial.C ((r0.unit : (DualNumber F)ˣ) : DualNumber F) * (g * f) := by
        rw [← hrec_eq, ← reciprocalPoly_def _ r0, hinv]
      rw [← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul] at h1
      exact h1
    have href1 : ∃ R₁ : (DualNumber F)[X],
        Polynomial.reflect (n - 1) (q₁ * (gs * hs)) = R₁ * (g * h) := by
      by_cases hq10 : q₁ = 0
      · exact ⟨0, by simp [hq10]⟩
      · have hq1_lt := (Polynomial.natDegree_lt_iff_degree_lt hq10).mpr
          (Polynomial.degree_eq_natDegree hm_fs.ne_zero ▸ hq₁_deg)
        have hq1_nat : q₁.natDegree ≤ n - 1 - (g.natDegree + h.natDegree) := by omega
        have hn1 : (n - 1 - (g.natDegree + h.natDegree)) + (gs * hs).natDegree = n - 1 := by
          rw [hd1]; omega
        obtain ⟨c₁, hc₁⟩ := hrev_gh
        refine ⟨Polynomial.reflect (n - 1 - (g.natDegree + h.natDegree)) q₁ * Polynomial.C c₁, ?_⟩
        conv_lhs => rw [← hn1]
        rw [Polynomial.reflect_mul q₁ (gs * hs) hq1_nat le_rfl, ← Polynomial.reverse, hc₁]; ring
    have href2 : ∃ R₂ : (DualNumber F)[X],
        Polynomial.reflect (n - 1) (q₂ * (Polynomial.C DualNumber.eps * gs * fs)) =
          R₂ * (Polynomial.C DualNumber.eps * g * f) := by
      by_cases hq20 : q₂ = 0
      · exact ⟨0, by simp [hq20]⟩
      · have hq2_lt := (Polynomial.natDegree_lt_iff_degree_lt hq20).mpr
          (Polynomial.degree_eq_natDegree hm_hs.ne_zero ▸ hq₂_deg)
        have hq2_nat : (Polynomial.C DualNumber.eps * q₂).natDegree ≤
            n - 1 - (g.natDegree + f.natDegree) := by
          exact Polynomial.natDegree_mul_le.trans (by simp; omega)
        have hn2 : (n - 1 - (g.natDegree + f.natDegree)) + (gs * fs).natDegree = n - 1 := by
          rw [hd2]; omega
        obtain ⟨c₂, hc₂⟩ := hrev_gf
        refine ⟨Polynomial.reflect (n - 1 - (g.natDegree + f.natDegree)) q₂ * Polynomial.C c₂, ?_⟩
        rw [show q₂ * (Polynomial.C DualNumber.eps * gs * fs) =
          (Polynomial.C DualNumber.eps * q₂) * (gs * fs) by ring]
        conv_lhs => rw [← hn2]
        rw [Polynomial.reflect_mul _ _ hq2_nat le_rfl, ← Polynomial.reverse, hc₂,
          Polynomial.reflect_C_mul]
        ring
    obtain ⟨R₁, hR1⟩ := href1
    obtain ⟨R₂, hR2⟩ := href2
    exact ⟨R₁, R₂, by rw [hR1, hR2]⟩
  obtain ⟨R₁, R₂, href_y_eq⟩ := href_y
  obtain ⟨v₁, w₁, hw₁, hx_eq1⟩ := Ideal.mem_span_insert.mp hx
  obtain ⟨v₂, w₂, hw₂, hx_eq2⟩ := Ideal.mem_span_insert.mp hw₁
  obtain ⟨v₃, hx_eq3⟩ := Ideal.mem_span_singleton.mp hw₂
  have hx_eq : TauCeti.codewordToPoly x =
      v₁ * (f * h) + (v₂ * (Polynomial.C DualNumber.eps * f * g) + v₃ * M) := by
    simpa only [smul_eq_mul] using hx_eq1.trans (by rw [hx_eq2, hx_eq3, mul_comm M v₃])
  have heps2 : (Polynomial.C DualNumber.eps : (DualNumber F)[X]) *
      Polynomial.C DualNumber.eps = 0 := by rw [← map_mul]; simp
  obtain ⟨r, hr⟩ : M ∣
      TauCeti.codewordToPoly x * Polynomial.reflect (n - 1) (TauCeti.codewordToPoly y) := by
    refine ⟨v₁ * R₁ * h + Polynomial.C DualNumber.eps * v₁ * R₂ * f +
      Polynomial.C DualNumber.eps * v₂ * R₁ * g +
      v₃ * (R₁ * (g * h) + R₂ * (Polynomial.C DualNumber.eps * g * f)), ?_⟩
    rw [hx_eq, href_y_eq, ← hfgh]
    calc (v₁ * (f * h) + (v₂ * (Polynomial.C DualNumber.eps * f * g) + v₃ * (f * g * h))) *
          (R₁ * (g * h) + R₂ * (Polynomial.C DualNumber.eps * g * f))
        = (f * g * h) * (v₁ * R₁ * h + Polynomial.C DualNumber.eps * v₁ * R₂ * f +
            Polynomial.C DualNumber.eps * v₂ * R₁ * g +
            v₃ * (R₁ * (g * h) + R₂ * (Polynomial.C DualNumber.eps * g * f))) +
          (Polynomial.C DualNumber.eps * Polynomial.C DualNumber.eps) *
            (v₂ * f * g * R₂ * g * f) := by ring
      _ = _ := by rw [heps2, zero_mul, add_zero]
  rw [← coeff_mul_reflect_eq_dotProduct_dual x y, hr]
  by_cases hr0 : r = 0
  · simp [hr0]
  · have hx_deg : (TauCeti.codewordToPoly x).natDegree ≤ n - 1 :=
      Nat.le_sub_one_of_lt (TauCeti.natDegree_codewordToPoly_lt x)
    have href_deg : (Polynomial.reflect (n - 1) (TauCeti.codewordToPoly y)).natDegree ≤ n - 1 := by
      have h1 := Polynomial.natDegree_reflect_le (p := TauCeti.codewordToPoly y) (N := n - 1)
      have h2 : (TauCeti.codewordToPoly y).natDegree ≤ n - 1 :=
        Nat.le_sub_one_of_lt (TauCeti.natDegree_codewordToPoly_lt y)
      omega
    have hlc : M.leadingCoeff * r.leadingCoeff ≠ 0 := by
      rw [hM_monic.leadingCoeff, one_mul]; exact Polynomial.leadingCoeff_ne_zero.mpr hr0
    have hr_bound : n + r.natDegree ≤ (n - 1) + (n - 1) := by
      calc n + r.natDegree = (M * r).natDegree := by rw [Polynomial.natDegree_mul' hlc, hM_deg]
        _ ≤ (TauCeti.codewordToPoly x).natDegree +
              (Polynomial.reflect (n - 1) (TauCeti.codewordToPoly y)).natDegree := by
            rw [← hr]; exact Polynomial.natDegree_mul_le
        _ ≤ (n - 1) + (n - 1) := Nat.add_le_add hx_deg href_deg
    have hr_lt : r.natDegree < n - 1 := by omega
    rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul',
      ite_eq_right_iff.mpr (fun h ↦ by omega), Polynomial.coeff_C_mul,
      Polynomial.coeff_eq_zero_of_natDegree_lt hr_lt, mul_zero, sub_zero]

/-- Product of the cardinalities of a linear code over `DualNumber F` and its Euclidean dual. -/
theorem natCard_mul_natCard_euclideanDual_dualNumber {F : Type*} [Field F] [Fintype F]
    {m n : ℕ} (hm : Fintype.card F = 2 ^ m)
    (C : TauCeti.LinearCode (DualNumber F) (Fin n)) :
    Nat.card C * Nat.card (Submodule.euclideanDual C) = 2 ^ (2 * m * n) := by
  let ψ : (Fin n → DualNumber F) ≃ₗ[F] (Fin 2 × Fin n → F) :=
    { toFun := fun v p ↦ if p.1 = 0 then (v p.2).fst else (v p.2).snd
      invFun := fun w i ↦ TrivSqZeroExt.inl (w (0, i)) + TrivSqZeroExt.inr (w (1, i))
      left_inv := fun v ↦ funext fun i ↦ by rw [TrivSqZeroExt.ext_iff]; simp
      right_inv := fun w ↦ funext fun ⟨b, i⟩ ↦ by fin_cases b <;> simp
      map_add' := fun u v ↦ funext fun ⟨b, i⟩ ↦ by fin_cases b <;> simp
      map_smul' := fun r v ↦ funext fun ⟨b, i⟩ ↦ by fin_cases b <;> simp }
  let swap : (Fin 2 × Fin n → F) ≃ₗ[F] (Fin 2 × Fin n → F) :=
    { toFun := fun w p ↦ if p.1 = 0 then w (1, p.2) else w (0, p.2)
      invFun := fun w p ↦ if p.1 = 0 then w (1, p.2) else w (0, p.2)
      left_inv := fun w ↦ funext fun ⟨b, i⟩ ↦ by fin_cases b <;> simp
      right_inv := fun w ↦ funext fun ⟨b, i⟩ ↦ by fin_cases b <;> simp
      map_add' := fun u v ↦ funext fun ⟨b, i⟩ ↦ by fin_cases b <;> simp
      map_smul' := fun r v ↦ funext fun ⟨b, i⟩ ↦ by fin_cases b <;> simp }
  let CF : Submodule F (Fin 2 × Fin n → F) := (C.restrictScalars F).map ψ.toLinearMap
  have hcard_C : Nat.card C = Nat.card CF := by
    let e₁ : C ≃ C.restrictScalars F :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    exact Nat.card_congr
      (e₁.trans (Submodule.equivMapOfInjective ψ.toLinearMap ψ.injective _).toEquiv)
  have hdual_iff : ∀ y : Fin n → DualNumber F,
      y ∈ Submodule.euclideanDual C ↔ swap (ψ y) ∈ Submodule.euclideanDual CF := by
    intro y
    rw [Submodule.mem_euclideanDual, Submodule.mem_euclideanDual]
    have hdot_snd : ∀ x : Fin n → DualNumber F,
        TrivSqZeroExt.snd (x ⬝ᵥ y) = ψ x ⬝ᵥ swap (ψ y) := fun x ↦ by
      rw [dotProduct, TrivSqZeroExt.snd_sum, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [ψ, swap]
    constructor
    · rintro hy _ ⟨x, hxC, rfl⟩
      change ψ x ⬝ᵥ swap (ψ y) = 0
      rw [← hdot_snd x, hy x hxC, TrivSqZeroExt.snd_zero]
    · intro hy x hxC
      rw [TrivSqZeroExt.ext_iff]
      refine ⟨?_, ?_⟩
      · have heps_x : DualNumber.eps • x ∈ C := C.smul_mem DualNumber.eps hxC
        have h0 := hy (ψ (DualNumber.eps • x)) ⟨DualNumber.eps • x, heps_x, rfl⟩
        change ψ (DualNumber.eps • x) ⬝ᵥ swap (ψ y) = 0 at h0
        rw [← hdot_snd] at h0
        simp [dotProduct, TrivSqZeroExt.snd_sum] at h0
        simpa [dotProduct, TrivSqZeroExt.fst_sum] using h0
      · rw [hdot_snd x]; exact hy (ψ x) ⟨x, hxC, rfl⟩
  let eDual : Submodule.euclideanDual C ≃ Submodule.euclideanDual CF :=
    { toFun := fun y ↦ ⟨swap (ψ y.1), (hdual_iff y.1).mp y.2⟩
      invFun := fun w ↦ ⟨ψ.symm (swap.symm w.1), (hdual_iff _).mpr (by simp [w.2])⟩
      left_inv := fun y ↦ Subtype.ext (by simp)
      right_inv := fun w ↦ Subtype.ext (by simp) }
  rw [hcard_C, Nat.card_congr eDual, Submodule.natCard_mul_natCard_euclideanDual CF,
    Nat.card_eq_fintype_card, hm, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    ← pow_mul]
  ring_nf

/-- Cardinality and Euclidean dual of `constacyclicPolyCode n (f * h) (C DualNumber.eps * f * g)`
for a monic pairwise coprime triple `f * g * h = X ^ n - C (onePlusU F)` (`Odd n`). -/
theorem constacyclicPolyCode_natCard_and_dual
    {F : Type*} [Field F] [Fintype F] [CharP F 2] {m n : ℕ}
    (hm : Fintype.card F = 2 ^ m) (hn : Odd n)
    {f g h : (DualNumber F)[X]} (hmf : f.Monic) (hmg : g.Monic) (hmh : h.Monic)
    (hcop_fg : IsCoprime f g) (hcop_fh : IsCoprime f h) (hcop_gh : IsCoprime g h)
    (hfgh : f * g * h = X ^ n - Polynomial.C (onePlusU F))
    (hf0 : IsUnit (f.coeff 0)) (hg0 : IsUnit (g.coeff 0)) (hh0 : IsUnit (h.coeff 0)) :
    Nat.card (constacyclicPolyCode n (f * h) (Polynomial.C DualNumber.eps * f * g)) =
      2 ^ (m * (2 * g.natDegree + h.natDegree)) ∧
    Submodule.euclideanDual
        (constacyclicPolyCode n (f * h) (Polynomial.C DualNumber.eps * f * g)) =
      constacyclicPolyCode n
        (reciprocalPoly g hg0 * reciprocalPoly h hh0)
        (Polynomial.C DualNumber.eps * reciprocalPoly g hg0 * reciprocalPoly f hf0) ∧
    Nat.card (Submodule.euclideanDual
      (constacyclicPolyCode n (f * h) (Polynomial.C DualNumber.eps * f * g))) =
      2 ^ (m * (2 * f.natDegree + h.natDegree)) := by
  have _ : NeZero n := ⟨hn.pos.ne'⟩
  set J1 : Ideal (DualNumber F)[X] := Ideal.span {X ^ n - 1}
  set Ja : Ideal (DualNumber F)[X] := Ideal.span {X ^ n - Polynomial.C (onePlusU F)}
  let eQuot := oddTwistQuotEquiv (F := F) hn
  have hcard_code : ∀ (a b c : (DualNumber F)[X]),
      a.Monic → b.Monic → c.Monic →
      IsCoprime a b → IsCoprime a c → IsCoprime b c →
      a * b * c = X ^ n - Polynomial.C (onePlusU F) →
      Nat.card (constacyclicPolyCode n (a * c) (Polynomial.C DualNumber.eps * a * b)) =
        2 ^ (m * (2 * b.natDegree + c.natDegree)) := by
    intro a b c hma hmb hmc hcop_ab hcop_ac hcop_bc habc
    set D := constacyclicPolyCode n (a * c) (Polynomial.C DualNumber.eps * a * b)
    set ID := Ideal.span
      ({Ideal.Quotient.mk J1 (twistMonic a * twistMonic c),
        Ideal.Quotient.mk J1 (Polynomial.C DualNumber.eps * twistMonic a * twistMonic b)} :
        Set ((DualNumber F)[X] ⧸ J1))
    have hmap_ID : ID.map eQuot.toRingHom =
        Ideal.span ({Ideal.Quotient.mk Ja (a * c),
          Ideal.Quotient.mk Ja (Polynomial.C DualNumber.eps * a * b)} :
          Set ((DualNumber F)[X] ⧸ Ja)) := by
      have h1 := oddTwistQuotEquiv_map_span_two (F := F) hn (a * c)
        (Polynomial.C DualNumber.eps * a * b)
      rwa [twistMonic_mul hma hmc, twistMonic_C_eps_mul hma hmb] at h1
    have hJa : Ideal.span ({X ^ n - Polynomial.C (onePlusUUnit F : DualNumber F)} :
        Set (DualNumber F)[X]) = Ja := by
      simp only [Ja, onePlusUUnit_val]
    let eqv :
        ((DualNumber F)[X] ⧸
          Ideal.span ({X ^ n - Polynomial.C (onePlusUUnit F : DualNumber F)} :
            Set (DualNumber F)[X])) ≃+*
        ((DualNumber F)[X] ⧸ Ja) :=
      Ideal.quotEquivOfEq hJa
    have heqv_mk : ∀ q, eqv (Ideal.Quotient.mk _ q) = Ideal.Quotient.mk Ja q :=
      Ideal.quotEquivOfEq_mk hJa
    let eD : D ≃ ID :=
      { toFun := fun v ↦ ⟨eQuot.symm (eqv (codewordQuotEquiv n (onePlusUUnit F) v.1)), by
          have hm1 : eqv (codewordQuotEquiv n (onePlusUUnit F) v.1) ∈
              Ideal.span ({Ideal.Quotient.mk Ja (a * c),
                Ideal.Quotient.mk Ja (Polynomial.C DualNumber.eps * a * b)} :
                Set ((DualNumber F)[X] ⧸ Ja)) := by
            rw [codewordQuotEquiv_apply, heqv_mk, mem_span_two_quot_iff]
            exact v.2
          rw [← hmap_ID, Ideal.mem_map_iff_of_surjective eQuot.toRingHom eQuot.surjective] at hm1
          rcases hm1 with ⟨z, hz, hzeq⟩
          have hz' : eQuot.symm (eqv (codewordQuotEquiv n (onePlusUUnit F) v.1)) = z := by
            simpa using congrArg eQuot.symm hzeq.symm
          exact hz' ▸ hz⟩
        invFun := fun x ↦ ⟨(codewordQuotEquiv n (onePlusUUnit F)).symm (eqv.symm (eQuot x.1)), by
          have hm1 : eQuot x.1 ∈ Ideal.map eQuot.toRingHom ID := Ideal.mem_map_of_mem _ x.2
          rw [hmap_ID] at hm1
          rw [mem_constacyclicPolyCode, ← mem_span_two_quot_iff]
          have heqv : Ideal.Quotient.mk Ja (TauCeti.codewordToPoly
              ((codewordQuotEquiv n (onePlusUUnit F)).symm (eqv.symm (eQuot x.1)))) =
              eQuot x.1 := by
            have h1 := codewordQuotEquiv_apply n (onePlusUUnit F)
              ((codewordQuotEquiv n (onePlusUUnit F)).symm (eqv.symm (eQuot x.1)))
            rw [LinearEquiv.apply_symm_apply] at h1
            have h2 := congrArg eqv h1
            rw [eqv.apply_symm_apply, heqv_mk] at h2
            exact h2.symm
          exact heqv.symm ▸ hm1⟩
        left_inv := fun v ↦ Subtype.ext (by
          dsimp only
          rw [eQuot.apply_symm_apply, eqv.symm_apply_apply, LinearEquiv.symm_apply_apply])
        right_inv := fun x ↦ Subtype.ext (by
          dsimp only
          rw [LinearEquiv.apply_symm_apply, eqv.apply_symm_apply, eQuot.symm_apply_apply]) }
    have hcard' := cyclic_genPolys_card_eq hm hn ID
      (twistMonic_monic hma) (twistMonic_monic hmb) (twistMonic_monic hmc)
      (twistMonic_isCoprime_iff.mpr hcop_ab) (twistMonic_isCoprime_iff.mpr hcop_ac)
      (twistMonic_isCoprime_iff.mpr hcop_bc)
      (twistMonic_triple_X_pow_sub_onePlusU hn hma hmb hmc habc) rfl
    rw [twistMonic_natDegree hmb, twistMonic_natDegree hmc] at hcard'
    exact (Nat.card_congr eD).trans hcard'
  have hcard_C := hcard_code f g h hmf hmg hmh hcop_fg hcop_fh hcop_gh hfgh
  set fs := reciprocalPoly f hf0
  set gs := reciprocalPoly g hg0
  set hs := reciprocalPoly h hh0
  have hprod_star : gs * fs * hs = X ^ n - Polynomial.C (onePlusU F) :=
    reciprocal_triple_prod hmf hmg hmh hfgh hf0 hg0 hh0
  have hcop_star : IsCoprime gs fs ∧ IsCoprime gs hs ∧ IsCoprime fs hs := by
    have hsep : (X ^ n - 1 : F[X]).Separable := separable_X_pow_sub_one_of_odd hn
    have hfst_star : fstPoly gs * fstPoly fs * fstPoly hs = X ^ n - 1 := by
      rw [← map_mul, ← map_mul, hprod_star, fstPoly_X_pow_sub_onePlusU]
    refine ⟨isCoprime_of_fstPoly
        (isCoprime_of_squarefree_mul
          (Squarefree.squarefree_of_dvd ⟨fstPoly hs, hfst_star.symm⟩ hsep.squarefree)),
      isCoprime_of_fstPoly
        (isCoprime_of_squarefree_mul
          (Squarefree.squarefree_of_dvd ⟨fstPoly fs, by rw [← hfst_star]; ring⟩
            hsep.squarefree)),
      isCoprime_of_fstPoly
        (isCoprime_of_squarefree_mul
          (Squarefree.squarefree_of_dvd ⟨fstPoly gs, by rw [← hfst_star]; ring⟩
            hsep.squarefree))⟩
  set C := constacyclicPolyCode n (f * h) (Polynomial.C DualNumber.eps * f * g)
  set D_dual := constacyclicPolyCode n (gs * hs) (Polynomial.C DualNumber.eps * gs * fs)
  have hcard_D_dual : Nat.card D_dual = 2 ^ (m * (2 * f.natDegree + h.natDegree)) := by
    rw [← reciprocalPoly_natDegree f hf0, ← reciprocalPoly_natDegree h hh0]
    exact hcard_code gs fs hs (reciprocalPoly_monic g hg0) (reciprocalPoly_monic f hf0)
      (reciprocalPoly_monic h hh0) hcop_star.1 hcop_star.2.1 hcop_star.2.2 hprod_star
  have hdual_le : D_dual ≤ Submodule.euclideanDual C :=
    constacyclicPolyCode_dual_le hmf hmg hmh hfgh hf0 hg0 hh0
  have hcard_dual : Nat.card (Submodule.euclideanDual C) = Nat.card D_dual := by
    have htot := natCard_mul_natCard_euclideanDual_dualNumber hm C
    rw [hcard_C] at htot
    rw [hcard_D_dual]
    have hdeg_sum : f.natDegree + g.natDegree + h.natDegree = n := by
      calc f.natDegree + g.natDegree + h.natDegree
          = (f * g).natDegree + h.natDegree := by rw [hmf.natDegree_mul hmg]
        _ = (f * g * h).natDegree := ((hmf.mul hmg).natDegree_mul hmh).symm
        _ = n := by rw [hfgh, Polynomial.natDegree_X_pow_sub_C]
    have hprod_cards :
        2 ^ (m * (2 * g.natDegree + h.natDegree)) * 2 ^ (m * (2 * f.natDegree + h.natDegree)) =
        2 ^ (2 * m * n) := by
      rw [← pow_add, ← hdeg_sum]; ring_nf
    rw [← hprod_cards] at htot
    exact Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) _) htot
  have hdual_eq : Submodule.euclideanDual C = D_dual := by
    classical
    have _ : Finite (DualNumber F) :=
      Finite.of_equiv (F × F) ⟨fun p ↦ ⟨p.1, p.2⟩, fun q ↦ (q.fst, q.snd),
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    have _ := Fintype.ofFinite D_dual
    have _ := Fintype.ofFinite (Submodule.euclideanDual C)
    let ι : D_dual → Submodule.euclideanDual C := fun x ↦ ⟨x.1, hdual_le x.2⟩
    have hbij : Function.Bijective ι :=
      (Fintype.bijective_iff_injective_and_card ι).mpr
        ⟨fun a b h ↦ Subtype.ext
            (congrArg (fun z : Submodule.euclideanDual C ↦ (z : Fin n → DualNumber F)) h),
          by simpa only [Nat.card_eq_fintype_card] using hcard_dual.symm⟩
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ hdual_le hx⟩
    obtain ⟨y, hy⟩ := hbij.2 ⟨x, hx⟩
    have hy' : (y : Fin n → DualNumber F) = x :=
      congrArg (fun z : Submodule.euclideanDual C ↦ (z : Fin n → DualNumber F)) hy
    exact hy' ▸ y.2
  exact ⟨hcard_C, hdual_eq, hcard_dual.trans hcard_D_dual⟩

/-- **Theorem 6.1 (`arXiv:1712.02081v2`, Section 6)**: every `(1+u)`-constacyclic code `C` of odd
length `n` over `R = F_{2^m} + u F_{2^m}` (`DualNumber F`) is uniquely generated by monic pairwise
coprime polynomials `f, g, h` with `f * g * h = X ^ n - (1 + u)`, `C = ⟨f * h, u * f * g⟩`,
`|C| = 2^{m(2 deg g + deg h)}`, and `C^⊥ = ⟨g* h*, u g* f*⟩` with
`|C^⊥| = 2^{m(2 deg f + deg h)}`. -/
theorem existsUnique_constacyclic_genPolys_and_dual
    {F : Type*} [Field F] [Fintype F] [CharP F 2] {m n : ℕ}
    (hm : Fintype.card F = 2 ^ m) (hn : Odd n)
    (C : TauCeti.LinearCode (DualNumber F) (Fin n))
    (hC : TauCeti.IsConstacyclicCode (onePlusUUnit F) C) :
    ∃! t : (DualNumber F)[X] × (DualNumber F)[X] × (DualNumber F)[X],
      let f := t.1
      let g := t.2.1
      let h := t.2.2
      f.Monic ∧ g.Monic ∧ h.Monic ∧
      IsCoprime f g ∧ IsCoprime f h ∧ IsCoprime g h ∧
      f * g * h = X ^ n - Polynomial.C (onePlusU F) ∧
      C = constacyclicPolyCode n (f * h) (Polynomial.C DualNumber.eps * f * g) ∧
      Nat.card C = 2 ^ (m * (2 * g.natDegree + h.natDegree)) ∧
      ∃ (hf0 : IsUnit (f.coeff 0)) (hg0 : IsUnit (g.coeff 0)) (hh0 : IsUnit (h.coeff 0)),
        Submodule.euclideanDual C =
          constacyclicPolyCode n
            (reciprocalPoly g hg0 * reciprocalPoly h hh0)
            (Polynomial.C DualNumber.eps * reciprocalPoly g hg0 * reciprocalPoly f hf0) ∧
        Nat.card (Submodule.euclideanDual C) = 2 ^ (m * (2 * f.natDegree + h.natDegree)) := by
  have _ : NeZero n := ⟨hn.pos.ne'⟩
  set J1 : Ideal (DualNumber F)[X] := Ideal.span {X ^ n - 1}
  set Ja : Ideal (DualNumber F)[X] := Ideal.span {X ^ n - Polynomial.C (onePlusU F)}
  have hJa : Ideal.span ({X ^ n - Polynomial.C (onePlusUUnit F : DualNumber F)} :
      Set (DualNumber F)[X]) = Ja := by
    simp only [Ja, onePlusUUnit_val]
  let eqv :
      ((DualNumber F)[X] ⧸
        Ideal.span ({X ^ n - Polynomial.C (onePlusUUnit F : DualNumber F)} :
          Set (DualNumber F)[X])) ≃+*
      ((DualNumber F)[X] ⧸ Ja) :=
    Ideal.quotEquivOfEq hJa
  have heqv_mk : ∀ q, eqv (Ideal.Quotient.mk _ q) = Ideal.Quotient.mk Ja q :=
    Ideal.quotEquivOfEq_mk hJa
  let eQuot := oddTwistQuotEquiv (F := F) hn
  obtain ⟨Ia0, hIa0⟩ := constacyclic_ideal_of_code C hC
  let Ia : Ideal ((DualNumber F)[X] ⧸ Ja) := Ia0.map eqv.toRingHom
  have hIa : ∀ v : Fin n → DualNumber F,
      v ∈ C ↔ eqv (codewordQuotEquiv n (onePlusUUnit F) v) ∈ Ia := by
    intro v
    rw [hIa0 v]
    constructor
    · intro hv; exact Ideal.mem_map_of_mem _ hv
    · intro hv
      obtain ⟨x, hx, hxeq⟩ :=
        (Ideal.mem_map_iff_of_surjective eqv.toRingHom eqv.surjective).mp hv
      exact eqv.injective hxeq ▸ hx
  set I₀ : Ideal ((DualNumber F)[X] ⧸ J1) := Ia.comap eQuot.toRingHom
  obtain ⟨⟨f₀, g₀, h₀⟩, ⟨hmf₀, hmg₀, hmh₀, hcop_fg₀, hcop_fh₀, hcop_gh₀, hfgh₀, hI₀, _⟩, huniq₀⟩ :=
    existsUnique_cyclic_genPolys_and_card hm hn I₀
  have hspan_iff : ∀ (p₁ p₂ : (DualNumber F)[X]),
      (C = constacyclicPolyCode n p₁ p₂) ↔
      (I₀ = Ideal.span
        ({Ideal.Quotient.mk J1 (twistMonic p₁),
          Ideal.Quotient.mk J1 (twistMonic p₂)} : Set ((DualNumber F)[X] ⧸ J1))) := by
    intro p₁ p₂
    have htw_span :
        Ideal.span ({Ideal.Quotient.mk J1 (twistMonic p₁),
          Ideal.Quotient.mk J1 (twistMonic p₂)} : Set ((DualNumber F)[X] ⧸ J1)) =
        (Ideal.span ({Ideal.Quotient.mk Ja p₁,
          Ideal.Quotient.mk Ja p₂} : Set ((DualNumber F)[X] ⧸ Ja))).comap eQuot.toRingHom := by
      have hmap := oddTwistQuotEquiv_map_span_two (F := F) hn p₁ p₂
      have hcomap := congrArg (Ideal.comap eQuot.toRingHom) hmap
      dsimp only [eQuot] at hcomap
      rwa [Ideal.comap_map_of_bijective (oddTwistQuotEquiv (F := F) hn).toRingHom
        (oddTwistQuotEquiv (F := F) hn).bijective] at hcomap
    rw [htw_span]
    constructor
    · intro hC_eq
      have hIa_eq : Ia = Ideal.span ({Ideal.Quotient.mk Ja p₁, Ideal.Quotient.mk Ja p₂} :
          Set ((DualNumber F)[X] ⧸ Ja)) := by
        ext y
        obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
        have hM_monic : (X ^ n - Polynomial.C (onePlusU F) : (DualNumber F)[X]).Monic :=
          Polynomial.monic_X_pow_sub_C _ (NeZero.ne n)
        have hrem_deg : (q %ₘ (X ^ n - Polynomial.C (onePlusU F))).degree < (n : WithBot ℕ) := by
          rw [← Polynomial.degree_X_pow_sub_C (NeZero.pos n) (onePlusU F)]
          exact Polynomial.degree_modByMonic_lt q hM_monic
        have hq_eq : Ideal.Quotient.mk Ja (q %ₘ (X ^ n - Polynomial.C (onePlusU F))) =
            Ideal.Quotient.mk Ja q := by
          rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
          refine ⟨-(q /ₘ (X ^ n - Polynomial.C (onePlusU F))), ?_⟩
          nth_rw 2 [← Polynomial.modByMonic_add_div q (X ^ n - Polynomial.C (onePlusU F))]
          ring
        have hq_mem : Ideal.Quotient.mk Ja q ∈ Ia ↔
            TauCeti.polyToCodeword n (q %ₘ (X ^ n - Polynomial.C (onePlusU F))) ∈ C := by
          rw [hIa]
          have h1 : eqv (codewordQuotEquiv n (onePlusUUnit F)
              (TauCeti.polyToCodeword n (q %ₘ (X ^ n - Polynomial.C (onePlusU F))))) =
              Ideal.Quotient.mk Ja q := by
            rw [codewordQuotEquiv_apply, heqv_mk,
              TauCeti.codewordToPoly_polyToCodeword_of_degree_lt hrem_deg, hq_eq]
          rw [h1]
        rw [hq_mem, hC_eq, polyToCodeword_modByMonic_mem, ← mem_span_two_quot_iff]
      rw [show I₀ = Ia.comap eQuot.toRingHom from rfl, hIa_eq]
    · intro hI₀_eq
      have hIa_eq : Ia = Ideal.span ({Ideal.Quotient.mk Ja p₁, Ideal.Quotient.mk Ja p₂} :
          Set ((DualNumber F)[X] ⧸ Ja)) := by
        have h1 := congrArg (Ideal.map eQuot.toRingHom) hI₀_eq
        dsimp only [I₀] at h1
        rwa [Ideal.map_comap_of_surjective eQuot.toRingHom eQuot.surjective,
          Ideal.map_comap_of_surjective eQuot.toRingHom eQuot.surjective] at h1
      ext v
      rw [hIa v, hIa_eq, codewordQuotEquiv_apply, heqv_mk, mem_constacyclicPolyCode,
        mem_span_two_quot_iff]
  set f := twistMonic f₀
  set g := twistMonic g₀
  set h := twistMonic h₀
  have hmf : f.Monic := twistMonic_monic hmf₀
  have hmg : g.Monic := twistMonic_monic hmg₀
  have hmh : h.Monic := twistMonic_monic hmh₀
  have hcop_fg : IsCoprime f g := twistMonic_isCoprime_iff.mpr hcop_fg₀
  have hcop_fh : IsCoprime f h := twistMonic_isCoprime_iff.mpr hcop_fh₀
  have hcop_gh : IsCoprime g h := twistMonic_isCoprime_iff.mpr hcop_gh₀
  have hfgh : f * g * h = X ^ n - Polynomial.C (onePlusU F) :=
    twistMonic_triple_X_pow_sub_one hn hmf₀ hmg₀ hmh₀ hfgh₀
  have hC_eq : C = constacyclicPolyCode n (f * h) (Polynomial.C DualNumber.eps * f * g) := by
    rw [hspan_iff, twistMonic_mul hmf hmh, twistMonic_C_eps_mul hmf hmg,
      twistMonic_invol hmf₀, twistMonic_invol hmg₀, twistMonic_invol hmh₀]
    exact hI₀
  obtain ⟨hf0, hg0, hh0⟩ := isUnit_coeff_zero_factors hfgh
  obtain ⟨hcard_C, hdual_eq, hcard_dual⟩ :=
    constacyclicPolyCode_natCard_and_dual hm hn hmf hmg hmh hcop_fg hcop_fh hcop_gh hfgh hf0 hg0 hh0
  let eCI : C ≃ I₀ :=
    { toFun := fun v ↦ ⟨eQuot.symm (eqv (codewordQuotEquiv n (onePlusUUnit F) v.1)), by
        have h1 : eqv (codewordQuotEquiv n (onePlusUUnit F) v.1) ∈ Ia := (hIa v.1).mp v.2
        change eQuot (eQuot.symm _) ∈ Ia
        rwa [eQuot.apply_symm_apply]⟩
      invFun := fun x ↦ ⟨(codewordQuotEquiv n (onePlusUUnit F)).symm (eqv.symm (eQuot x.1)), by
        rw [hIa]
        have hx : eQuot x.1 ∈ Ia := x.2
        rwa [LinearEquiv.apply_symm_apply, eqv.apply_symm_apply]⟩
      left_inv := fun v ↦ Subtype.ext (by
        dsimp only
        rw [eQuot.apply_symm_apply, eqv.symm_apply_apply, LinearEquiv.symm_apply_apply])
      right_inv := fun x ↦ Subtype.ext (by
        dsimp only
        rw [LinearEquiv.apply_symm_apply, eqv.apply_symm_apply, eQuot.symm_apply_apply]) }
  have hcard_I₀_C : Nat.card I₀ = Nat.card C := (Nat.card_congr eCI).symm
  refine ⟨(f, g, h),
    ⟨hmf, hmg, hmh, hcop_fg, hcop_fh, hcop_gh, hfgh, hC_eq,
      by rw [hC_eq]; exact hcard_C,
      hf0, hg0, hh0, by rw [hC_eq]; exact hdual_eq, by rw [hC_eq]; exact hcard_dual⟩, ?_⟩
  rintro ⟨f', g', h'⟩ ⟨hmf', hmg', hmh', hcop_fg', hcop_fh', hcop_gh', hfgh', hC_eq', hcard_C', _⟩
  dsimp only at hmf' hmg' hmh' hcop_fg' hcop_fh' hcop_gh' hfgh' hC_eq' hcard_C'
  have hI₀' : I₀ = Ideal.span
      ({Ideal.Quotient.mk J1 (twistMonic f' * twistMonic h'),
        Ideal.Quotient.mk J1 (Polynomial.C DualNumber.eps * twistMonic f' * twistMonic g')} :
        Set ((DualNumber F)[X] ⧸ J1)) := by
    rw [← twistMonic_mul hmf' hmh', ← twistMonic_C_eps_mul hmf' hmg']
    exact (hspan_iff (f' * h') (Polynomial.C DualNumber.eps * f' * g')).mp hC_eq'
  have heq₀ : (twistMonic f', twistMonic g', twistMonic h') = (f₀, g₀, h₀) :=
    huniq₀ (twistMonic f', twistMonic g', twistMonic h')
      ⟨twistMonic_monic hmf', twistMonic_monic hmg', twistMonic_monic hmh',
        twistMonic_isCoprime_iff.mpr hcop_fg', twistMonic_isCoprime_iff.mpr hcop_fh',
        twistMonic_isCoprime_iff.mpr hcop_gh',
        twistMonic_triple_X_pow_sub_onePlusU hn hmf' hmg' hmh' hfgh', hI₀',
        by rw [twistMonic_natDegree hmg', twistMonic_natDegree hmh', hcard_I₀_C, hcard_C']⟩
  have hf_eq : f' = f := by
    rw [← twistMonic_invol hmf', show twistMonic f' = f₀ from congrArg (fun x ↦ x.1) heq₀]
  have hg_eq : g' = g := by
    rw [← twistMonic_invol hmg', show twistMonic g' = g₀ from congrArg (fun x ↦ x.2.1) heq₀]
  have hh_eq : h' = h := by
    rw [← twistMonic_invol hmh', show twistMonic h' = h₀ from congrArg (fun x ↦ x.2.2) heq₀]
  exact Prod.ext hf_eq (Prod.ext hg_eq hh_eq)

end Theorem61

end Papers.arxiv_1712_02081
