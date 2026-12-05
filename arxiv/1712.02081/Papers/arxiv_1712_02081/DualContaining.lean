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

public import Papers.arxiv_1712_02081.ConstacyclicDual
public import Papers.arxiv_1712_02081.OddLengthCyclic

/-!
# Dual-Containing Criterion for Odd-Length `(1+u)`-Constacyclic Codes (`Theorem 6.2`)

Necessary and sufficient divisibility condition $C^\perp \subseteq C \iff f \mid g^*$ for
odd-length `(1+u)`-constacyclic codes $C = \langle f h, u f g \rangle$ over
$R = \mathbb{F}_{2^m} + u\mathbb{F}_{2^m}$ (`DualNumber F`), formalizing `Theorem 6.2` (and its
Section 6 cyclic-code specialization remark over `DualNumber F`) of `arXiv:1712.02081v2` under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_1712_02081.euclideanDual_le_iff_dvd_reciprocal` (`Theorem 6.2`).
* `Papers.arxiv_1712_02081.cyclicCode_euclideanDual_le_iff_dvd_reciprocal` (Section 6 Remark).

## Source correspondence

Corresponds to `main.tex` (`arXiv:1712.02081v2`), Section 6,
Theorem 6.2 and Remark (`main.tex:617–618`, odd-length cyclic codes over
$R = \mathbb{F}_{2^m} + u\mathbb{F}_{2^m}$).
-/

public section

namespace Papers.arxiv_1712_02081

open Polynomial

/-! ### Dual-containing criterion (`Theorem 6.2`) -/

section Theorem62

private lemma rev_dvd_fstPoly_of_dvd_reciprocal {F : Type*} [Field F] {n : ℕ}
    [NeZero n] {a : (DualNumber F)[X]} (hma : a.Monic) (ha0 : IsUnit (a.coeff 0))
    (ha_dvd : a ∣ X ^ n - Polynomial.C (onePlusU F))
    {p : F[X]} (hp : p ∣ fstPoly (reciprocalPoly a ha0)) :
    p.reverse ∣ fstPoly a := by
  have hrev_def : fstPoly (reciprocalPoly a ha0) =
      Polynomial.C ((ha0.unit⁻¹ : (DualNumber F)ˣ) : DualNumber F).fst * (fstPoly a).reverse := by
    ext k
    rw [coeff_fstPoly, reciprocalPoly_def, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      TrivSqZeroExt.fst_mul, Polynomial.coeff_reverse, Polynomial.coeff_reverse,
      natDegree_fstPoly_of_monic hma, coeff_fstPoly]
  have hu_fst : IsUnit ((ha0.unit⁻¹ : (DualNumber F)ˣ) : DualNumber F).fst := by
    refine IsUnit.mk0 _ fun h0 ↦ ?_
    have h1 := congrArg TrivSqZeroExt.fst (Units.inv_mul (ha0.unit⁻¹ : (DualNumber F)ˣ))
    simp only [TrivSqZeroExt.fst_mul, h0, mul_zero, TrivSqZeroExt.fst_one] at h1
    exact zero_ne_one h1
  rw [hrev_def] at hp
  obtain ⟨q, hq⟩ := (hu_fst.map (Polynomial.C : F →+* F[X]).toMonoidHom).dvd_mul_left.mp hp
  have ha_fst_dvd : fstPoly a ∣ X ^ n - 1 := by
    obtain ⟨w, hw⟩ := ha_dvd
    refine ⟨fstPoly w, ?_⟩
    have h1 := congrArg fstPoly hw
    rw [fstPoly_X_pow_sub_onePlusU, map_mul] at h1
    exact h1
  have ha_c0 : (fstPoly a).coeff 0 ≠ 0 := by
    simpa only [Polynomial.coeff_zero_eq_eval_zero] using
      TauCeti.eval_zero_ne_zero_of_dvd_X_pow_sub_one ha_fst_dvd
  refine ⟨q.reverse, ?_⟩
  rw [← Polynomial.reverse_mul_of_domain, ← hq,
    reverse_reverse_of_isUnit_coeff_zero (Ne.isUnit ha_c0)]

private lemma fstPoly_dvd_implies_dvd_of_dvd_X_pow_sub_onePlusU {F : Type*} [Field F]
    [CharP F 2] {n : ℕ} (hn : Odd n) {f g : (DualNumber F)[X]}
    (hf_dvd : f ∣ X ^ n - Polynomial.C (onePlusU F))
    (hg_dvd : g ∣ X ^ n - Polynomial.C (onePlusU F))
    (hfst_dvd : fstPoly f ∣ fstPoly g) :
    f ∣ g := by
  obtain ⟨qf, hqf⟩ := hf_dvd
  obtain ⟨qg, hqg⟩ := hg_dvd
  have hsep : (X ^ n - 1 : F[X]).Separable := separable_X_pow_sub_one_of_odd hn
  have hfst_g : fstPoly g * fstPoly qg = X ^ n - 1 := by
    have h1 := congrArg fstPoly hqg
    rw [fstPoly_X_pow_sub_onePlusU, map_mul] at h1
    exact h1.symm
  have hcop_g_qg : IsCoprime (fstPoly g) (fstPoly qg) :=
    isCoprime_of_squarefree_mul
      (Squarefree.squarefree_of_dvd ⟨1, by rw [mul_one, hfst_g]⟩ hsep.squarefree)
  obtain ⟨k, hk⟩ := hfst_dvd
  have hcop_f_qg : IsCoprime (fstPoly f) (fstPoly qg) := by
    rw [hk, IsCoprime.mul_left_iff] at hcop_g_qg
    exact hcop_g_qg.1
  exact (isCoprime_of_fstPoly hcop_f_qg).dvd_of_dvd_mul_right ⟨qf, hqg.symm.trans hqf⟩

/-- **Theorem 6.2 (`arXiv:1712.02081v2`, Section 6)**: for an odd-length `(1+u)`-constacyclic
code `C = ⟨f * h, u * f * g⟩` over `R = F_{2^m} + u F_{2^m}` (`f * g * h = X^n - (1 + u)`,
`f, g, h` monic pairwise coprime), `C^⊥ ≤ C` if and only if `f ∣ g*`. -/
theorem euclideanDual_le_iff_dvd_reciprocal
    {F : Type*} [Field F] [Fintype F] [CharP F 2] {m n : ℕ}
    (hm : Fintype.card F = 2 ^ m) (hn : Odd n)
    {f g h : (DualNumber F)[X]} (hmf : f.Monic) (hmg : g.Monic) (hmh : h.Monic)
    (hcop_fg : IsCoprime f g) (hcop_fh : IsCoprime f h) (hcop_gh : IsCoprime g h)
    (hfgh : f * g * h = X ^ n - Polynomial.C (onePlusU F))
    (hg0 : IsUnit (g.coeff 0)) :
    Submodule.euclideanDual
        (constacyclicPolyCode n (f * h) (Polynomial.C DualNumber.eps * f * g)) ≤
      constacyclicPolyCode n (f * h) (Polynomial.C DualNumber.eps * f * g) ↔
    f ∣ reciprocalPoly g hg0 := by
  classical
  have _ : NeZero n := ⟨hn.pos.ne'⟩
  obtain ⟨hf0, _, hh0⟩ := isUnit_coeff_zero_factors hfgh
  obtain ⟨_, hdual_eq, _⟩ :=
    constacyclicPolyCode_natCard_and_dual hm hn hmf hmg hmh hcop_fg hcop_fh hcop_gh hfgh
      hf0 hg0 hh0
  rw [hdual_eq]
  set M : (DualNumber F)[X] := X ^ n - Polynomial.C (onePlusU F)
  set IC : Ideal (DualNumber F)[X] :=
    Ideal.span ({f * h, Polynomial.C DualNumber.eps * f * g, M} : Set (DualNumber F)[X])
  set fs := reciprocalPoly f hf0
  set gs := reciprocalPoly g hg0
  set hs := reciprocalPoly h hh0
  have hprod_star : gs * fs * hs = M :=
    reciprocal_triple_prod hmf hmg hmh hfgh hf0 hg0 hh0
  have hceps : fstPoly (Polynomial.C (DualNumber.eps : DualNumber F)) = 0 := by simp
  constructor
  · intro hle
    have hmem1 : gs * hs ∈ IC := (polyToCodeword_modByMonic_mem _ _ (gs * hs)).mp (hle <|
      (polyToCodeword_modByMonic_mem _ _ (gs * hs)).mpr (Ideal.subset_span (by simp)))
    have hmem2 : Polynomial.C DualNumber.eps * gs * fs ∈ IC :=
      (polyToCodeword_modByMonic_mem _ _ (Polynomial.C DualNumber.eps * gs * fs)).mp (hle <|
        (polyToCodeword_modByMonic_mem _ _ _).mpr (Ideal.subset_span (by simp)))
    have hdvd1 : fstPoly f ∣ fstPoly gs * fstPoly hs := by
      obtain ⟨a, z₁, hz₁, ha₁⟩ := Ideal.mem_span_insert.mp hmem1
      obtain ⟨b, z₂, hz₂, hb₁⟩ := Ideal.mem_span_insert.mp hz₁
      obtain ⟨c, hc₁⟩ := Ideal.mem_span_singleton.mp hz₂
      have habc : gs * hs = a * (f * h) + (b * (Polynomial.C DualNumber.eps * f * g) + c * M) := by
        simpa only [smul_eq_mul] using ha₁.trans (by rw [hb₁, hc₁, mul_comm M c])
      have h1 := congrArg fstPoly habc
      simp only [map_add, map_mul, hceps, zero_mul, mul_zero] at h1
      rw [← hfgh, map_mul, map_mul] at h1
      exact ⟨(fstPoly a + fstPoly c * fstPoly g) * fstPoly h, by rw [h1]; ring⟩
    have hdvd2 : fstPoly f ∣ fstPoly gs * fstPoly fs := by
      obtain ⟨a, z₁, hz₁, ha₁⟩ := Ideal.mem_span_insert.mp hmem2
      obtain ⟨b, z₂, hz₂, hb₁⟩ := Ideal.mem_span_insert.mp hz₁
      obtain ⟨c, hc₁⟩ := Ideal.mem_span_singleton.mp hz₂
      have habc : Polynomial.C DualNumber.eps * gs * fs =
          a * (f * h) + (b * (Polynomial.C DualNumber.eps * f * g) + c * M) := by
        simpa only [smul_eq_mul] using ha₁.trans (by rw [hb₁, hc₁, mul_comm M c])
      have hfst_eq := congrArg fstPoly habc
      simp only [map_add, map_mul, hceps, zero_mul, mul_zero] at hfst_eq
      rw [← hfgh, map_mul, map_mul] at hfst_eq
      have ha_eq : fstPoly a = -fstPoly c * fstPoly g := by
        have hmul0 : (fstPoly a + fstPoly c * fstPoly g) * (fstPoly f * fstPoly h) = 0 := by
          linear_combination -hfst_eq
        have hsum0 : fstPoly a + fstPoly c * fstPoly g = 0 :=
          (mul_eq_zero.mp hmul0).resolve_right
            ((fstPoly_monic hmf).mul (fstPoly_monic hmh)).ne_zero
        linear_combination hsum0
      have hsnd_eq := congrArg sndPoly habc
      rw [show Polynomial.C DualNumber.eps * gs * fs =
          Polynomial.C DualNumber.eps * (gs * fs) by ring,
        show b * (Polynomial.C DualNumber.eps * f * g) =
          Polynomial.C DualNumber.eps * (b * f * g) by ring, ← hfgh,
        sndPoly_C_eps_mul, sndPoly_add, sndPoly_add, sndPoly_C_eps_mul] at hsnd_eq
      simp only [sndPoly_mul, map_mul, ha_eq] at hsnd_eq
      refine ⟨sndPoly a * fstPoly h + fstPoly b * fstPoly g +
        fstPoly c * sndPoly g * fstPoly h + sndPoly c * fstPoly g * fstPoly h, ?_⟩
      linear_combination hsnd_eq
    have hsep : (X ^ n - 1 : F[X]).Separable := separable_X_pow_sub_one_of_odd hn
    have hfst_star : fstPoly gs * (fstPoly hs * fstPoly fs) = X ^ n - 1 := by
      have h1 : fstPoly (gs * fs * hs) = fstPoly M := congrArg fstPoly hprod_star
      rw [fstPoly_X_pow_sub_onePlusU, map_mul, map_mul] at h1
      linear_combination h1
    have hsq_hsfs : Squarefree (fstPoly hs * fstPoly fs) :=
      Squarefree.squarefree_of_dvd ⟨fstPoly gs, by linear_combination -hfst_star⟩ hsep.squarefree
    obtain ⟨s, t, hst⟩ := isCoprime_of_squarefree_mul hsq_hsfs
    obtain ⟨q1, hq1⟩ := hdvd1
    obtain ⟨q2, hq2⟩ := hdvd2
    have hfst_dvd : fstPoly f ∣ fstPoly gs := ⟨s * q1 + t * q2, by
      calc fstPoly gs = fstPoly gs * (s * fstPoly hs + t * fstPoly fs) := by rw [hst, mul_one]
        _ = s * (fstPoly gs * fstPoly hs) + t * (fstPoly gs * fstPoly fs) := by ring
        _ = fstPoly f * (s * q1 + t * q2) := by rw [hq1, hq2]; ring⟩
    exact fstPoly_dvd_implies_dvd_of_dvd_X_pow_sub_onePlusU hn
      ⟨g * h, by rw [← mul_assoc, hfgh]⟩
      ⟨fs * hs, by dsimp only [M] at hprod_star; rw [← hprod_star]; ring⟩
      hfst_dvd
  · rintro ⟨k, hgs_eq⟩ v hv
    rw [mem_constacyclicPolyCode] at hv ⊢
    obtain ⟨s, t, hst⟩ := hcop_gh
    have heps_mem : Polynomial.C DualNumber.eps * gs * fs ∈ IC := by
      have heq : Polynomial.C DualNumber.eps * gs * fs =
          (k * fs * s) * (Polynomial.C DualNumber.eps * f * g) +
            ((Polynomial.C DualNumber.eps * k * fs * t) * (f * h) + 0 * M) := by
        rw [hgs_eq]
        calc Polynomial.C DualNumber.eps * (f * k) * fs
              = Polynomial.C DualNumber.eps * (f * k) * fs * (s * g + t * h) := by
                  rw [hst, mul_one]
            _ = _ := by ring
      rw [heq]
      exact Submodule.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
        (Submodule.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
          (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))))
    have hprod_cancel : fs * k * hs = g * h := by
      have h1 : f * (fs * k * hs) = f * (g * h) := by
        calc f * (fs * k * hs) = fs * (f * k) * hs := by ring
          _ = gs * fs * hs := by rw [← hgs_eq]; ring
          _ = M := hprod_star
          _ = f * (g * h) := by rw [← hfgh]; ring
      exact hmf.isRegular.left h1
    have hcop_h_fs : IsCoprime (fstPoly h) (fstPoly fs) := by
      refine (EuclideanDomain.gcd_isUnit_iff).mp ?_
      set d := EuclideanDomain.gcd (fstPoly h) (fstPoly fs)
      by_contra hnu
      have hd0 : d ≠ 0 := fun hd0 ↦
        (fstPoly_monic hmh).ne_zero (zero_dvd_iff.mp (hd0 ▸ EuclideanDomain.gcd_dvd_left _ _))
      obtain ⟨p, hpr, hp_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hd0
      have hp_h : p ∣ fstPoly h := hp_dvd.trans (EuclideanDomain.gcd_dvd_left _ _)
      have hp_fs : p ∣ fstPoly fs := hp_dvd.trans (EuclideanDomain.gcd_dvd_right _ _)
      have prev_f : p.reverse ∣ fstPoly f :=
        rev_dvd_fstPoly_of_dvd_reciprocal (n := n) hmf hf0
          ⟨g * h, by dsimp only [M] at hfgh; rw [← mul_assoc, hfgh]⟩ hp_fs
      have prev_gs : p.reverse ∣ fstPoly gs := by
        rw [hgs_eq, map_mul]; exact dvd_mul_of_dvd_left prev_f _
      have prev_rev_g : p.reverse.reverse ∣ fstPoly g :=
        rev_dvd_fstPoly_of_dvd_reciprocal (n := n) hmg hg0
          ⟨f * h, by dsimp only [M] at hfgh; rw [← hfgh]; ring⟩ prev_gs
      have hp_dvd_M : p ∣ X ^ n - 1 := by
        have hh_dvd_M : fstPoly h ∣ X ^ n - 1 := ⟨fstPoly f * fstPoly g, by
          have h1 := congrArg fstPoly hfgh
          rw [fstPoly_X_pow_sub_onePlusU, map_mul, map_mul] at h1
          rw [← h1]; ring⟩
        exact hp_h.trans hh_dvd_M
      have hp_c0 : p.coeff 0 ≠ 0 := by
        simpa only [Polynomial.coeff_zero_eq_eval_zero] using
          TauCeti.eval_zero_ne_zero_of_dvd_X_pow_sub_one hp_dvd_M
      rw [reverse_reverse_of_isUnit_coeff_zero (Ne.isUnit hp_c0)] at prev_rev_g
      have huv' : fstPoly s * fstPoly g + fstPoly t * fstPoly h = 1 := by
        simpa only [map_add, map_mul, map_one] using congrArg fstPoly hst
      have hdiv1 : p ∣ fstPoly s * fstPoly g + fstPoly t * fstPoly h :=
        dvd_add (dvd_mul_of_dvd_right prev_rev_g _) (dvd_mul_of_dvd_right hp_h _)
      rw [huv'] at hdiv1
      exact hpr.not_isUnit (isUnit_of_dvd_one hdiv1)
    have hh_dvd_khs : fstPoly h ∣ fstPoly (k * hs) := by
      refine hcop_h_fs.dvd_of_dvd_mul_left ⟨fstPoly g, ?_⟩
      have h1 := congrArg fstPoly hprod_cancel
      rw [map_mul, map_mul, map_mul] at h1
      rw [map_mul]
      linear_combination h1
    obtain ⟨Q, hQ⟩ := hh_dvd_khs
    set W : (DualNumber F)[X] := inlPoly (sndPoly (k * hs)) - inlPoly Q * inlPoly (sndPoly h)
    have hkhs_decomp : k * hs = inlPoly Q * h + Polynomial.C DualNumber.eps * W := by
      conv_lhs => rw [poly_decomp_dual (k * hs), hQ, map_mul]
      conv_rhs => rw [poly_decomp_dual h]
      simp only [W]; ring
    have hgshs_mem : gs * hs ∈ IC := by
      have heq : gs * hs =
          (inlPoly Q + Polynomial.C DualNumber.eps * W * t) * (f * h) +
            ((W * s) * (Polynomial.C DualNumber.eps * f * g) + 0 * M) := by
        rw [hgs_eq, mul_assoc f k hs, hkhs_decomp]
        calc f * (inlPoly Q * h + Polynomial.C DualNumber.eps * W)
              = inlPoly Q * (f * h) +
                  (Polynomial.C DualNumber.eps * f * W) * (s * g + t * h) := by
                  rw [hst, mul_one]; ring
            _ = _ := by ring
      rw [heq]
      exact Submodule.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
        (Submodule.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
          (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))))
    have hsub : Ideal.span ({gs * hs, Polynomial.C DualNumber.eps * gs * fs, M} :
        Set (DualNumber F)[X]) ≤ IC := by
      rw [Ideal.span_le]
      rintro _ (rfl | rfl | rfl)
      · exact hgshs_mem
      · exact heps_mem
      · exact Ideal.subset_span (by simp)
    exact hsub hv

end Theorem62

/-! ### Cyclic-code specialization (`Section 6 Remark`) -/

section CyclicRemark

private lemma dotProduct_barMuEquiv {F : Type*} [CommRing F] [CharP F 2] {n : ℕ}
    (v w : Fin n → DualNumber F) :
    barMuEquiv F n v ⬝ᵥ barMuEquiv F n w = v ⬝ᵥ w := by
  simp only [dotProduct, barMuEquiv_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc (onePlusU F ^ (i : ℕ) * v i) * (onePlusU F ^ (i : ℕ) * w i)
      = onePlusU F ^ (2 * (i : ℕ)) * (v i * w i) := by rw [two_mul, pow_add]; ring
    _ = v i * w i := by rw [onePlusU_pow_even F (even_two_mul _), one_mul]

private lemma euclideanDual_map_barMuEquiv {F : Type*} [Field F] [CharP F 2] {n : ℕ}
    (C₀ : TauCeti.LinearCode (DualNumber F) (Fin n)) :
    Submodule.euclideanDual (C₀.map (barMuEquiv F n).toLinearMap) =
      (Submodule.euclideanDual C₀).map (barMuEquiv F n).toLinearMap := by
  ext y
  change y ∈ Submodule.euclideanDual (C₀.map (barMuEquiv F n).toLinearMap) ↔
    y ∈ (Submodule.euclideanDual C₀).map (barMuEquiv F n).toLinearMap
  constructor
  · intro hy
    refine ⟨barMuEquiv F n y, ?_, barMuEquiv_involutive F n y⟩
    rw [SetLike.mem_coe, Submodule.mem_euclideanDual]
    intro v hv
    have hy' := (Submodule.mem_euclideanDual).mp hy (barMuEquiv F n v) ⟨v, hv, rfl⟩
    rw [← dotProduct_barMuEquiv v (barMuEquiv F n y), barMuEquiv_involutive]
    exact hy'
  · rintro ⟨w, hw, rfl⟩
    rw [Submodule.mem_euclideanDual]
    rintro _ ⟨v, hv, rfl⟩
    simp only [LinearEquiv.coe_coe, dotProduct_barMuEquiv]
    exact (Submodule.mem_euclideanDual).mp hw v hv

private lemma codewordToPoly_barMuEquiv {F : Type*} [Field F] [CharP F 2] {n : ℕ}
    (v : Fin n → DualNumber F) :
    TauCeti.codewordToPoly (barMuEquiv F n v) =
      oddTwistAlgEquiv F (TauCeti.codewordToPoly v) := by
  rw [AddMonoidAlgebra.ext_iff, DFunLike.ext_iff]
  intro k
  by_cases hk : k < n
  · rw [coeff_oddTwistAlgEquiv, TauCeti.coeff_codewordToPoly _ ⟨k, hk⟩,
      TauCeti.coeff_codewordToPoly _ ⟨k, hk⟩, barMuEquiv_apply]
  · have hk' : n ≤ k := not_lt.mp hk
    rw [coeff_oddTwistAlgEquiv, TauCeti.coeff_codewordToPoly_of_ge _ hk',
      TauCeti.coeff_codewordToPoly_of_ge _ hk', mul_zero]

private lemma mem_span_cyclic_map_oddTwist_iff {F : Type*} [Field F] [CharP F 2] {n : ℕ}
    (hn : Odd n) (p₁ p₂ q : (DualNumber F)[X]) :
    q ∈ Ideal.span ({p₁, p₂, X ^ n - 1} : Set (DualNumber F)[X]) ↔
      oddTwistAlgEquiv F q ∈
        Ideal.span ({twistMonic p₁, twistMonic p₂, X ^ n - Polynomial.C (onePlusU F)} :
          Set (DualNumber F)[X]) := by
  have heq : (Ideal.span ({p₁, p₂, X ^ n - 1} : Set (DualNumber F)[X])).map
      (oddTwistAlgEquiv F : (DualNumber F)[X] →+* (DualNumber F)[X]) =
      Ideal.span ({twistMonic p₁, twistMonic p₂, X ^ n - Polynomial.C (onePlusU F)} :
        Set (DualNumber F)[X]) := by
    rw [Ideal.map_span, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
    have hM : oddTwistAlgEquiv F (X ^ n - 1) =
        Polynomial.C (onePlusU F) * (X ^ n - Polynomial.C (onePlusU F)) :=
      oddTwistAlgEquiv_X_pow_sub_one hn
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · rintro _ (rfl | rfl | rfl)
      · change oddTwistAlgEquiv F p₁ ∈ _
        have heq1 : Polynomial.C (onePlusU F ^ p₁.natDegree) * twistMonic p₁ =
            oddTwistAlgEquiv F p₁ := by
          rw [twistMonic_def, ← mul_assoc, ← Polynomial.C_mul, ← pow_add, ← two_mul,
            onePlusU_pow_even F (even_two_mul _), Polynomial.C_1, one_mul]
        rw [← heq1]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
      · change oddTwistAlgEquiv F p₂ ∈ _
        have heq2 : Polynomial.C (onePlusU F ^ p₂.natDegree) * twistMonic p₂ =
            oddTwistAlgEquiv F p₂ := by
          rw [twistMonic_def, ← mul_assoc, ← Polynomial.C_mul, ← pow_add, ← two_mul,
            onePlusU_pow_even F (even_two_mul _), Polynomial.C_1, one_mul]
        rw [← heq2]
        exact Ideal.mul_mem_left _ _
          (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
      · change oddTwistAlgEquiv F (X ^ n - 1) ∈ _
        rw [hM]
        exact Ideal.mul_mem_left _ _
          (Ideal.subset_span
            (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    · rintro _ (rfl | rfl | rfl)
      · rw [twistMonic_def]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
      · rw [twistMonic_def]
        exact Ideal.mul_mem_left _ _
          (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
      · have hM' : X ^ n - Polynomial.C (onePlusU F) =
            Polynomial.C (onePlusU F) * oddTwistAlgEquiv F (X ^ n - 1) := by
          rw [hM, ← mul_assoc, ← Polynomial.C_mul, onePlusU_sq F, Polynomial.C_1, one_mul]
        rw [hM']
        exact Ideal.mul_mem_left _ _
          (Ideal.subset_span
            (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  rw [← heq]
  exact ⟨fun h ↦ Ideal.mem_map_of_mem _ h, fun h ↦ by
    obtain ⟨x, hx, hxq⟩ := (Ideal.mem_map_iff_of_surjective _ (oddTwistAlgEquiv F).surjective).mp h
    exact ((oddTwistAlgEquiv F).injective hxq) ▸ hx⟩

private lemma twistMonic_reciprocalPoly {F : Type*} [Field F] [CharP F 2]
    {g : (DualNumber F)[X]} (hmg : g.Monic) (hg0 : IsUnit (g.coeff 0))
    (htw0 : IsUnit ((twistMonic g).coeff 0)) :
    twistMonic (reciprocalPoly g hg0) = reciprocalPoly (twistMonic g) htw0 := by
  have hunit_eq : ((htw0.unit⁻¹ : (DualNumber F)ˣ) : DualNumber F) =
      onePlusU F ^ g.natDegree * ((hg0.unit⁻¹ : (DualNumber F)ˣ) : DualNumber F) := by
    have hspec : (htw0.unit : DualNumber F) =
        ((onePlusUUnit F ^ g.natDegree * hg0.unit : (DualNumber F)ˣ) : DualNumber F) := by
      rw [IsUnit.unit_spec htw0, Units.val_mul, Units.val_pow_eq_pow_val, onePlusUUnit_val,
        twistMonic_def, Polynomial.coeff_C_mul, coeff_oddTwistAlgEquiv, pow_zero, one_mul,
        IsUnit.unit_spec hg0]
    have hu : htw0.unit = onePlusUUnit F ^ g.natDegree * hg0.unit := Units.ext hspec
    rw [hu, mul_inv, ← inv_pow, onePlusUUnit_inv, Units.val_mul,
      Units.val_pow_eq_pow_val, onePlusUUnit_val, mul_comm]
  rw [AddMonoidAlgebra.ext_iff, DFunLike.ext_iff]
  intro k
  have hdeg_rec : (reciprocalPoly g hg0).natDegree = g.natDegree :=
    reciprocalPoly_natDegree g hg0
  have hdeg_tw : (twistMonic g).natDegree = g.natDegree := twistMonic_natDegree hmg
  by_cases hk : k ≤ g.natDegree
  · rw [twistMonic_def, hdeg_rec, Polynomial.coeff_C_mul, coeff_oddTwistAlgEquiv,
      reciprocalPoly_def, Polynomial.coeff_C_mul, reciprocalPoly_def, Polynomial.coeff_C_mul,
      hunit_eq, Polynomial.coeff_reverse, Polynomial.coeff_reverse, hdeg_tw,
      Polynomial.revAt_le hk, twistMonic_def, Polynomial.coeff_C_mul, coeff_oddTwistAlgEquiv]
    have hpow : onePlusU F ^ g.natDegree * onePlusU F ^ k = onePlusU F ^ (g.natDegree - k) := by
      calc onePlusU F ^ g.natDegree * onePlusU F ^ k
          = onePlusU F ^ (g.natDegree - k + 2 * k) := by
            rw [← pow_add, show g.natDegree - k + 2 * k = g.natDegree + k by omega]
        _ = onePlusU F ^ (g.natDegree - k) * onePlusU F ^ (2 * k) := pow_add _ _ _
        _ = onePlusU F ^ (g.natDegree - k) := by
            rw [onePlusU_pow_even F (even_two_mul k), mul_one]
    have hpow2 : (onePlusU F ^ g.natDegree * ((hg0.unit⁻¹ : (DualNumber F)ˣ) : DualNumber F)) *
        (onePlusU F ^ g.natDegree *
          (onePlusU F ^ (g.natDegree - k) * g.coeff (g.natDegree - k))) =
        ((hg0.unit⁻¹ : (DualNumber F)ˣ) : DualNumber F) *
          (onePlusU F ^ (g.natDegree - k) * g.coeff (g.natDegree - k)) := by
      calc (onePlusU F ^ g.natDegree * ((hg0.unit⁻¹ : (DualNumber F)ˣ) : DualNumber F)) *
            (onePlusU F ^ g.natDegree * (onePlusU F ^ (g.natDegree - k) *
              g.coeff (g.natDegree - k)))
          = (onePlusU F ^ (2 * g.natDegree)) *
              (((hg0.unit⁻¹ : (DualNumber F)ˣ) : DualNumber F) *
                (onePlusU F ^ (g.natDegree - k) * g.coeff (g.natDegree - k))) := by
            rw [two_mul, pow_add]; ring
        _ = ((hg0.unit⁻¹ : (DualNumber F)ˣ) : DualNumber F) *
              (onePlusU F ^ (g.natDegree - k) * g.coeff (g.natDegree - k)) := by
            rw [onePlusU_pow_even F (even_two_mul _), one_mul]
    rw [hpow2]
    calc onePlusU F ^ g.natDegree *
          (onePlusU F ^ k *
            (((hg0.unit⁻¹ : (DualNumber F)ˣ) : DualNumber F) * g.coeff (g.natDegree - k)))
        = (onePlusU F ^ g.natDegree * onePlusU F ^ k) *
            (((hg0.unit⁻¹ : (DualNumber F)ˣ) : DualNumber F) * g.coeff (g.natDegree - k)) := by
            ring
      _ = _ := by rw [hpow]; ring
  · have hk' : g.natDegree < k := Nat.lt_of_not_ge hk
    have h1 : (twistMonic (reciprocalPoly g hg0)).natDegree < k := by
      rw [twistMonic_natDegree (reciprocalPoly_monic g hg0), hdeg_rec]; exact hk'
    have h2 : (reciprocalPoly (twistMonic g) htw0).natDegree < k := by
      rw [reciprocalPoly_natDegree, hdeg_tw]; exact hk'
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt h1, Polynomial.coeff_eq_zero_of_natDegree_lt h2]

private lemma twistMonic_dvd_iff {F : Type*} [Field F] [CharP F 2]
    {p q : (DualNumber F)[X]} :
    twistMonic p ∣ twistMonic q ↔ p ∣ q := by
  have hu : ∀ n : ℕ, IsUnit (Polynomial.C (onePlusU F ^ n)) := fun n ↦
    ((onePlusUUnit F ^ n).map
      (Polynomial.C : DualNumber F →+* (DualNumber F)[X]).toMonoidHom).isUnit
  rw [twistMonic_def, twistMonic_def, (hu p.natDegree).mul_left_dvd,
    (hu q.natDegree).dvd_mul_left]
  refine ⟨fun ⟨r, hr⟩ ↦ ⟨oddTwistAlgEquiv F r, ?_⟩, fun ⟨r, hr⟩ ↦ ⟨oddTwistAlgEquiv F r, ?_⟩⟩
  · have h := congrArg (oddTwistAlgEquiv F) hr
    rwa [map_mul, oddTwistAlgEquiv_invol, oddTwistAlgEquiv_invol] at h
  · rw [hr, map_mul]

/-- **Section 6 Remark (`arXiv:1712.02081v2`, `main.tex:617–618`)**, specialized to odd-length
cyclic codes `C₀ = ⟨f₀ * h₀, u * f₀ * g₀⟩` over `DualNumber F`: `C₀^⊥ ≤ C₀` if and only if
`f₀ ∣ g₀*`. -/
theorem cyclicCode_euclideanDual_le_iff_dvd_reciprocal
    {F : Type*} [Field F] [Fintype F] [CharP F 2] {m n : ℕ}
    (hm : Fintype.card F = 2 ^ m) (hn : Odd n)
    {f₀ g₀ h₀ : (DualNumber F)[X]} (hmf₀ : f₀.Monic) (hmg₀ : g₀.Monic) (hmh₀ : h₀.Monic)
    (hcop_fg₀ : IsCoprime f₀ g₀) (hcop_fh₀ : IsCoprime f₀ h₀) (hcop_gh₀ : IsCoprime g₀ h₀)
    (hfgh₀ : f₀ * g₀ * h₀ = X ^ n - 1) (hg₀0 : IsUnit (g₀.coeff 0))
    (C₀ : TauCeti.LinearCode (DualNumber F) (Fin n))
    (hC₀ : ∀ v : Fin n → DualNumber F, v ∈ C₀ ↔
      TauCeti.codewordToPoly v ∈
        Ideal.span ({f₀ * h₀, Polynomial.C DualNumber.eps * f₀ * g₀, X ^ n - 1} :
          Set (DualNumber F)[X])) :
    Submodule.euclideanDual C₀ ≤ C₀ ↔ f₀ ∣ reciprocalPoly g₀ hg₀0 := by
  have _ : NeZero n := ⟨hn.pos.ne'⟩
  set f := twistMonic f₀
  set g := twistMonic g₀
  set h := twistMonic h₀
  have hmf : f.Monic := twistMonic_monic hmf₀
  have hmg : g.Monic := twistMonic_monic hmg₀
  have hmh : h.Monic := twistMonic_monic hmh₀
  have hfgh : f * g * h = X ^ n - Polynomial.C (onePlusU F) :=
    twistMonic_triple_X_pow_sub_one hn hmf₀ hmg₀ hmh₀ hfgh₀
  obtain ⟨_, hg0, _⟩ := isUnit_coeff_zero_factors hfgh
  have hC_map : C₀.map (barMuEquiv F n).toLinearMap =
      constacyclicPolyCode n (f * h) (Polynomial.C DualNumber.eps * f * g) := by
    ext w
    rw [mem_constacyclicPolyCode]
    constructor
    · rintro ⟨v, hv, rfl⟩
      change v ∈ C₀ at hv
      rw [hC₀ v, mem_span_cyclic_map_oddTwist_iff hn, twistMonic_mul hmf₀ hmh₀,
        twistMonic_C_eps_mul hmf₀ hmg₀] at hv
      simpa only [LinearEquiv.coe_coe, codewordToPoly_barMuEquiv] using hv
    · intro hw
      refine ⟨barMuEquiv F n w, ?_, barMuEquiv_involutive F n w⟩
      change barMuEquiv F n w ∈ C₀
      rw [hC₀, mem_span_cyclic_map_oddTwist_iff hn, codewordToPoly_barMuEquiv,
        oddTwistAlgEquiv_invol, twistMonic_mul hmf₀ hmh₀, twistMonic_C_eps_mul hmf₀ hmg₀]
      exact hw
  have hle_iff : Submodule.euclideanDual C₀ ≤ C₀ ↔
      Submodule.euclideanDual (C₀.map (barMuEquiv F n).toLinearMap) ≤
        C₀.map (barMuEquiv F n).toLinearMap := by
    rw [euclideanDual_map_barMuEquiv]
    exact ⟨fun hle ↦ Submodule.map_mono hle, fun hle v hv ↦ by
      have hmem : barMuEquiv F n v ∈ C₀.map (barMuEquiv F n).toLinearMap := hle ⟨v, hv, rfl⟩
      rcases hmem with ⟨w, hw, hw_eq⟩
      exact (barMuEquiv F n).injective hw_eq ▸ hw⟩
  rw [hle_iff, hC_map, euclideanDual_le_iff_dvd_reciprocal hm hn hmf hmg hmh
      (twistMonic_isCoprime_iff.mpr hcop_fg₀) (twistMonic_isCoprime_iff.mpr hcop_fh₀)
      (twistMonic_isCoprime_iff.mpr hcop_gh₀) hfgh hg0,
    ← twistMonic_reciprocalPoly hmg₀ hg₀0 hg0, twistMonic_dvd_iff]

end CyclicRemark

end Papers.arxiv_1712_02081
