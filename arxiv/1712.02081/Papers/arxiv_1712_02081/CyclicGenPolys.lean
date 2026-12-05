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

public import Papers.arxiv_1712_02081.CyclicDualCRT

/-!
# Canonical Generator Triples and Cardinalities for Odd-Length Cyclic Codes over $R$

Existence, uniqueness, and exact cardinality `2^{m(2 deg g₀ + deg h₀)}` of the canonical generator
triple `(f₀, g₀, h₀)` of monic pairwise coprime divisors of `X ^ n - 1` generating any odd-length
cyclic ideal `I₀` in `(DualNumber F)[X] ⧸ Ideal.span {X ^ n - 1}` over a finite field `F` of
characteristic `2`, formalized under standard Lean axioms (`existsUnique_cyclic_genPolys_and_card`).

## Main declarations

* `Papers.arxiv_1712_02081.existsUnique_cyclic_genPolys_and_card`.

## Source correspondence

Corresponds to the cited odd-length cyclic structure over $R = \mathbb{F}_{2^m} + u\mathbb{F}_{2^m}$
used at the beginning of Section 6 (`Theorem 6.1`, citing Reference `[4]`) of
`main.tex` (`arXiv:1712.02081v2`).
-/

public section

namespace Papers.arxiv_1712_02081

open Polynomial

/-! ### Canonical generator triple for odd-length cyclic ideals over `DualNumber F` -/

section CyclicTriples

private lemma ideal_eq_of_map_ringEquiv {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) {I₁ I₂ : Ideal A} (h : I₁.map e.toRingHom = I₂.map e.toRingHom) :
    I₁ = I₂ := by
  calc I₁ = (I₁.map e.toRingHom).comap e.toRingHom :=
        (Ideal.comap_map_of_bijective e.toRingHom e.bijective).symm
    _ = (I₂.map e.toRingHom).comap e.toRingHom := by rw [h]
    _ = I₂ := Ideal.comap_map_of_bijective e.toRingHom e.bijective

private lemma natCard_ideal_map_ringEquiv {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) (I : Ideal A) : Nat.card I = Nat.card (I.map e.toRingHom) :=
  Nat.card_congr (Equiv.ofBijective
    (fun x : I ↦ (⟨e x.1, Ideal.mem_map_of_mem e.toRingHom x.2⟩ : I.map e.toRingHom))
    ⟨fun _ _ h ↦ Subtype.ext (e.injective (congrArg Subtype.val h)),
     fun ⟨_, hy⟩ ↦ by
       obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).mp hy
       exact ⟨⟨x, hx⟩, rfl⟩⟩)

private lemma cyclic_ideal_eq_span_of_partition {F : Type*} [Field F] [CharP F 2] {n : ℕ}
    (hn : Odd n)
    (I₀ : Ideal ((DualNumber F)[X] ⧸ Ideal.span ({X ^ n - 1} : Set (DualNumber F)[X])))
    {Sf Sh Sg : Finset F[X]}
    (hSfS : Sf ⊆ cyclicFactorsFinset (F := F) hn)
    (hShS : Sh ⊆ cyclicFactorsFinset (F := F) hn)
    (hSgS : Sg ⊆ cyclicFactorsFinset (F := F) hn)
    (hdisj_fh : Disjoint Sf Sh) (hdisj_fg : Disjoint Sf Sg) (hdisj_hg : Disjoint Sh Sg)
    (hpart : ∀ p : cyclicFactorsFinset (F := F) hn,
      (p.1 ∈ Sf ∧ p.1 ∉ Sh ∧ p.1 ∉ Sg) ∨
      (p.1 ∉ Sf ∧ p.1 ∈ Sh ∧ p.1 ∉ Sg) ∨
      (p.1 ∉ Sf ∧ p.1 ∉ Sh ∧ p.1 ∈ Sg))
    (hmem_L : ∀ (p : F[X]) (hp : p ∈ cyclicFactorsFinset (F := F) hn),
      let L := (I₀.map (cyclicCRTEquiv (F := F) hn).toRingHom).map
        (Pi.evalRingHom (cyclicCRTComp F hn) ⟨p, hp⟩)
      (p ∈ Sf ↔ L = ⊥) ∧ (p ∈ Sh ↔ L = Ideal.span {DualNumber.eps}) ∧ (p ∈ Sg ↔ L = ⊤)) :
    let J : Ideal (DualNumber F)[X] := Ideal.span ({X ^ n - 1} : Set (DualNumber F)[X])
    I₀ = Ideal.span
      ({Ideal.Quotient.mk J (inlPoly (∏ p ∈ Sf, p) * inlPoly (∏ p ∈ Sh, p)),
        Ideal.Quotient.mk J
          (Polynomial.C DualNumber.eps * inlPoly (∏ p ∈ Sf, p) * inlPoly (∏ p ∈ Sg, p))} :
        Set ((DualNumber F)[X] ⧸ J)) := by
  have hS_irred := (cyclicFactorsFinset_props (F := F) hn).2.1
  have hS_cop := (cyclicFactorsFinset_props (F := F) hn).2.2.2
  let fF : F[X] := ∏ p ∈ Sf, p
  let hF : F[X] := ∏ p ∈ Sh, p
  let gF : F[X] := ∏ p ∈ Sg, p
  let J : Ideal (DualNumber F)[X] := Ideal.span ({X ^ n - 1} : Set (DualNumber F)[X])
  set I₁ : Ideal ((DualNumber F)[X] ⧸ J) := Ideal.span
    ({Ideal.Quotient.mk J (inlPoly fF * inlPoly hF),
      Ideal.Quotient.mk J (Polynomial.C DualNumber.eps * inlPoly fF * inlPoly gF)} :
      Set ((DualNumber F)[X] ⧸ J))
  set eCRT := cyclicCRTEquiv (F := F) hn
  set M := I₀.map eCRT.toRingHom
  set M₁ := I₁.map eCRT.toRingHom
  let L : ∀ p : cyclicFactorsFinset (F := F) hn, Ideal (cyclicCRTComp F hn p) :=
    fun p ↦ M.map (Pi.evalRingHom (cyclicCRTComp F hn) p)
  have hM_eq : M = M₁ := by
    ext x
    rw [ideal_pi_eq_iff M x, ideal_pi_eq_iff M₁ x]
    refine forall_congr' fun p ↦ ?_
    obtain ⟨hNontriv, hinv⟩ := ideal_quotient_poly_field_props (hS_irred p.1 p.2)
    have _ := hNontriv
    have hgen :
        M₁.map (Pi.evalRingHom (cyclicCRTComp F hn) p) =
          Ideal.span
            ({TrivSqZeroExt.inl (Ideal.Quotient.mk (Ideal.span ({p.1} : Set F[X])) (fF * hF)),
              DualNumber.eps *
                TrivSqZeroExt.inl
                  (Ideal.Quotient.mk (Ideal.span ({p.1} : Set F[X])) (fF * gF))} :
              Set (cyclicCRTComp F hn p)) := by
      simp only [M₁, I₁, eCRT, J, Ideal.map_span, Set.image_insert_eq, Set.image_singleton,
        Pi.evalRingHom_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, map_mul,
        Pi.mul_apply, cyclicCRTEquiv_apply_mk, cyclicCRTEquiv_apply_eps]
      rw [mul_assoc (DualNumber.eps : DualNumber _), ← TrivSqZeroExt.inl_mul,
        ← TrivSqZeroExt.inl_mul, ← map_mul, ← map_mul]
    have hL₁_eq : M₁.map (Pi.evalRingHom (cyclicCRTComp F hn) p) = L p := by
      rw [hgen]
      rcases hpart p with ⟨hpf, _, _⟩ | ⟨_, hph, _⟩ | ⟨_, _, hpg⟩
      · have hLp : L p = ⊥ := (hmem_L p.1 p.2).1.mp hpf
        rw [hLp]
        have hp_dvd : p.1 ∣ fF := Finset.dvd_prod_of_mem _ hpf
        have h0_1 : Ideal.Quotient.mk (Ideal.span ({p.1} : Set F[X])) (fF * hF) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr
            (Ideal.mem_span_singleton.mpr (dvd_mul_of_dvd_left hp_dvd hF))
        have h0_2 : Ideal.Quotient.mk (Ideal.span ({p.1} : Set F[X])) (fF * gF) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr
            (Ideal.mem_span_singleton.mpr (dvd_mul_of_dvd_left hp_dvd gF))
        simp [h0_1, h0_2]
      · have hLp : L p = Ideal.span {DualNumber.eps} := (hmem_L p.1 p.2).2.1.mp hph
        rw [hLp]
        have hp_dvd : p.1 ∣ hF := Finset.dvd_prod_of_mem _ hph
        have h0_1 : Ideal.Quotient.mk (Ideal.span ({p.1} : Set F[X])) (fF * hF) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr
            (Ideal.mem_span_singleton.mpr (dvd_mul_of_dvd_right hp_dvd fF))
        have hcop_fg : IsCoprime p.1 (fF * gF) := IsCoprime.mul_right
          (IsCoprime.prod_right fun q hq ↦ hS_cop p.1 p.2 q (hSfS hq)
            (fun h ↦ Finset.disjoint_left.mp hdisj_fh hq (h ▸ hph)))
          (IsCoprime.prod_right fun q hq ↦ hS_cop p.1 p.2 q (hSgS hq)
            (fun h ↦ Finset.disjoint_left.mp hdisj_hg hph (h ▸ hq)))
        have hu_fg : IsUnit (Ideal.Quotient.mk (Ideal.span ({p.1} : Set F[X])) (fF * gF)) :=
          quotient_isUnit_of_isCoprime hcop_fg
        rw [h0_1, TrivSqZeroExt.inl_zero]
        refine le_antisymm (Ideal.span_le.mpr ?_) ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
        · rintro _ (rfl | rfl)
          · exact Submodule.zero_mem _
          · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
        · have hu_inv :
              ((hu_fg.unit⁻¹ : (F[X] ⧸ Ideal.span ({p.1} : Set F[X]))ˣ) :
                  F[X] ⧸ Ideal.span ({p.1} : Set F[X])) *
                Ideal.Quotient.mk (Ideal.span ({p.1} : Set F[X])) (fF * gF) = 1 :=
            Units.inv_mul_of_eq hu_fg.unit_spec
          let elem : cyclicCRTComp F hn p :=
            DualNumber.eps *
              TrivSqZeroExt.inl
                (Ideal.Quotient.mk (Ideal.span ({p.1} : Set F[X])) (fF * gF))
          have hinv_eq :
              (DualNumber.eps : cyclicCRTComp F hn p) =
                TrivSqZeroExt.inl
                    ((hu_fg.unit⁻¹ : (F[X] ⧸ Ideal.span ({p.1} : Set F[X]))ˣ) :
                      F[X] ⧸ Ideal.span ({p.1} : Set F[X])) * elem := by
            rw [TrivSqZeroExt.ext_iff]
            simp only [elem, DualNumber.eps, TrivSqZeroExt.fst_inr, TrivSqZeroExt.fst_mul,
              TrivSqZeroExt.fst_inl, mul_zero, zero_mul, add_zero, TrivSqZeroExt.snd_inr,
              TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_inl, smul_zero, smul_eq_mul,
              MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, zero_add, one_mul]
            exact ⟨trivial, hu_inv.symm⟩
          have hmem_eps : elem ∈ Ideal.span ({0, elem} : Set (cyclicCRTComp F hn p)) :=
            Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
          change DualNumber.eps ∈ Ideal.span ({0, elem} : Set (cyclicCRTComp F hn p))
          exact hinv_eq ▸ Ideal.mul_mem_left _ _ hmem_eps
      · have hLp : L p = ⊤ := (hmem_L p.1 p.2).2.2.mp hpg
        rw [hLp]
        have hcop_fh : IsCoprime p.1 (fF * hF) := IsCoprime.mul_right
          (IsCoprime.prod_right fun q hq ↦ hS_cop p.1 p.2 q (hSfS hq)
            (fun h ↦ Finset.disjoint_left.mp hdisj_fg hq (h ▸ hpg)))
          (IsCoprime.prod_right fun q hq ↦ hS_cop p.1 p.2 q (hShS hq)
            (fun h ↦ Finset.disjoint_left.mp hdisj_hg hq (h ▸ hpg)))
        have hu_fh : IsUnit (Ideal.Quotient.mk (Ideal.span ({p.1} : Set F[X])) (fF * hF)) :=
          quotient_isUnit_of_isCoprime hcop_fh
        have hu_inl :
            IsUnit
              (TrivSqZeroExt.inl
                (Ideal.Quotient.mk (Ideal.span ({p.1} : Set F[X])) (fF * hF)) :
                DualNumber (F[X] ⧸ Ideal.span ({p.1} : Set F[X]))) := by
          rw [dualNumber_field_isUnit_iff hinv]; exact hu_fh.ne_zero
        exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_insert _ _)) hu_inl
    rw [hL₁_eq]
  exact ideal_eq_of_map_ringEquiv eCRT hM_eq

private lemma cyclic_ideal_card_of_partition {F : Type*} [Field F] [Fintype F]
    [CharP F 2] [DecidableEq F[X]] {m n : ℕ} (hm : Fintype.card F = 2 ^ m) (hn : Odd n)
    (I₀ : Ideal ((DualNumber F)[X] ⧸ Ideal.span ({X ^ n - 1} : Set (DualNumber F)[X])))
    {Sf Sh Sg : Finset F[X]}
    (hShS : Sh ⊆ cyclicFactorsFinset (F := F) hn)
    (hSgS : Sg ⊆ cyclicFactorsFinset (F := F) hn)
    (hdisj_fh : Disjoint Sf Sh) (hdisj_fg : Disjoint Sf Sg) (hdisj_hg : Disjoint Sh Sg)
    (hunion : Sf ∪ Sh ∪ Sg = cyclicFactorsFinset (F := F) hn)
    (hpart : ∀ p : cyclicFactorsFinset (F := F) hn,
      (p.1 ∈ Sf ∧ p.1 ∉ Sh ∧ p.1 ∉ Sg) ∨
      (p.1 ∉ Sf ∧ p.1 ∈ Sh ∧ p.1 ∉ Sg) ∨
      (p.1 ∉ Sf ∧ p.1 ∉ Sh ∧ p.1 ∈ Sg))
    (hmem_L : ∀ (p : F[X]) (hp : p ∈ cyclicFactorsFinset (F := F) hn),
      let L := (I₀.map (cyclicCRTEquiv (F := F) hn).toRingHom).map
        (Pi.evalRingHom (cyclicCRTComp F hn) ⟨p, hp⟩)
      (p ∈ Sf ↔ L = ⊥) ∧ (p ∈ Sh ↔ L = Ideal.span {DualNumber.eps}) ∧ (p ∈ Sg ↔ L = ⊤)) :
    Nat.card I₀ = 2 ^ (m * (2 * (inlPoly (∏ p ∈ Sg, p)).natDegree +
      (inlPoly (∏ p ∈ Sh, p)).natDegree)) := by
  obtain ⟨_, hS_irred, hS_monic, _⟩ := cyclicFactorsFinset_props (F := F) hn
  set S := cyclicFactorsFinset (F := F) hn
  set eCRT := cyclicCRTEquiv (F := F) hn
  set M := I₀.map eCRT.toRingHom
  let L : ∀ p : S, Ideal (cyclicCRTComp F hn p) :=
    fun p ↦ M.map (Pi.evalRingHom (cyclicCRTComp F hn) p)
  set gF : F[X] := ∏ p ∈ Sg, p
  set hF : F[X] := ∏ p ∈ Sh, p
  rw [natCard_ideal_map_ringEquiv eCRT I₀, Nat.card_congr (idealPiEquiv M), Nat.card_pi]
  have hlocal_card : ∀ p : S,
      Nat.card (M.map (Pi.evalRingHom (cyclicCRTComp F hn) p)) =
        if p.1 ∈ Sg then 2 ^ (m * (2 * p.1.natDegree))
        else if p.1 ∈ Sh then 2 ^ (m * p.1.natDegree)
        else 1 := fun p ↦ by
    change Nat.card (L p) = _
    have _ := (ideal_quotient_poly_field_props (hS_irred p.1 p.2)).1
    have hcard_K : Nat.card (F[X] ⧸ Ideal.span ({p.1} : Set F[X])) =
        2 ^ (m * p.1.natDegree) :=
      natCard_quotient_poly_field hm (hS_monic p.1 p.2)
    rcases hpart p with ⟨hpf, hnot_h, hnot_g⟩ | ⟨_, hph, hnot_g⟩ | ⟨_, _, hpg⟩
    · have hLp : L p = ⊥ := (hmem_L p.1 p.2).1.mp hpf
      simp [hLp, hnot_g, hnot_h]
    · have hLp : L p = Ideal.span {DualNumber.eps} := (hmem_L p.1 p.2).2.1.mp hph
      simp [hnot_g, hph, hLp, natCard_dualNumber_span_eps, hcard_K]
    · have hLp : L p = ⊤ := (hmem_L p.1 p.2).2.2.mp hpg
      rw [hLp, ite_eq_left_iff.mpr (fun hn' ↦ absurd hpg hn'), natCard_dualNumber_top,
        hcard_K, ← pow_mul]
      congr 1; ring
  simp_rw [hlocal_card]
  have hprod_finset :
      (∏ x : S, if (x : F[X]) ∈ Sg then 2 ^ (m * (2 * (x : F[X]).natDegree))
        else if (x : F[X]) ∈ Sh then 2 ^ (m * (x : F[X]).natDegree) else 1) =
      ∏ p ∈ S, if p ∈ Sg then 2 ^ (m * (2 * p.natDegree))
        else if p ∈ Sh then 2 ^ (m * p.natDegree) else 1 :=
    Finset.prod_coe_sort S fun p ↦ if p ∈ Sg then 2 ^ (m * (2 * p.natDegree))
      else if p ∈ Sh then 2 ^ (m * p.natDegree) else 1
  rw [show (∏ x : cyclicFactorsFinset (F := F) hn, _) = _ from hprod_finset, ← hunion,
    Finset.prod_union (Finset.disjoint_union_left.mpr ⟨hdisj_fg, hdisj_hg⟩),
    Finset.prod_union hdisj_fh]
  have hSf_one :
      (∏ p ∈ Sf, if p ∈ Sg then 2 ^ (m * (2 * p.natDegree))
        else if p ∈ Sh then 2 ^ (m * p.natDegree) else 1) = 1 :=
    Finset.prod_eq_one fun p hp ↦ by
      simp [show p ∉ Sg from fun hg ↦ Finset.disjoint_left.mp hdisj_fg hp hg,
        show p ∉ Sh from fun hh ↦ Finset.disjoint_left.mp hdisj_fh hp hh]
  have hSh_prod :
      (∏ p ∈ Sh, if p ∈ Sg then 2 ^ (m * (2 * p.natDegree))
        else if p ∈ Sh then 2 ^ (m * p.natDegree) else 1) =
      ∏ p ∈ Sh, 2 ^ (m * p.natDegree) :=
    Finset.prod_congr rfl fun p hp ↦ by
      simp [show p ∉ Sg from fun hg ↦ Finset.disjoint_left.mp hdisj_hg hp hg, hp]
  have hSg_prod :
      (∏ p ∈ Sg, if p ∈ Sg then 2 ^ (m * (2 * p.natDegree))
        else if p ∈ Sh then 2 ^ (m * p.natDegree) else 1) =
      ∏ p ∈ Sg, 2 ^ (m * (2 * p.natDegree)) :=
    Finset.prod_congr rfl fun p hp ↦ by simp [hp]
  rw [hSf_one, hSh_prod, hSg_prod, one_mul, Finset.prod_pow_eq_pow_sum,
    Finset.prod_pow_eq_pow_sum, ← pow_add]
  have hg0_deg : (inlPoly gF).natDegree = ∑ p ∈ Sg, p.natDegree := by
    rw [show (inlPoly gF).natDegree = gF.natDegree from
      Polynomial.natDegree_map_eq_of_injective TrivSqZeroExt.inl_injective gF,
      Polynomial.natDegree_prod _ _ fun p hp ↦ (hS_monic p (hSgS hp)).ne_zero]
  have hh0_deg : (inlPoly hF).natDegree = ∑ p ∈ Sh, p.natDegree := by
    rw [show (inlPoly hF).natDegree = hF.natDegree from
      Polynomial.natDegree_map_eq_of_injective TrivSqZeroExt.inl_injective hF,
      Polynomial.natDegree_prod _ _ fun p hp ↦ (hS_monic p (hShS hp)).ne_zero]
  rw [hg0_deg, hh0_deg]
  congr 1
  simp only [← Finset.mul_sum]
  ring

private lemma cyclic_ideal_partition_and_card {F : Type*} [Field F] [Fintype F]
    [CharP F 2] {m n : ℕ} (hm : Fintype.card F = 2 ^ m) (hn : Odd n)
    (I₀ : Ideal ((DualNumber F)[X] ⧸ Ideal.span ({X ^ n - 1} : Set (DualNumber F)[X]))) :
    ∃ (Sf Sh Sg : Finset F[X]),
      Sf ⊆ cyclicFactorsFinset (F := F) hn ∧
      Sh ⊆ cyclicFactorsFinset (F := F) hn ∧
      Sg ⊆ cyclicFactorsFinset (F := F) hn ∧
      Disjoint Sf Sh ∧ Disjoint Sf Sg ∧ Disjoint Sh Sg ∧
      let fF := ∏ p ∈ Sf, p
      let gF := ∏ p ∈ Sg, p
      let hF := ∏ p ∈ Sh, p
      fF.Monic ∧ gF.Monic ∧ hF.Monic ∧
      IsCoprime fF gF ∧ IsCoprime fF hF ∧ IsCoprime gF hF ∧
      fF * gF * hF = (X ^ n - 1 : F[X]) ∧
      I₀ = Ideal.span
        ({Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (DualNumber F)[X]))
            (inlPoly fF * inlPoly hF),
          Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (DualNumber F)[X]))
            (Polynomial.C DualNumber.eps * inlPoly fF * inlPoly gF)} :
          Set ((DualNumber F)[X] ⧸ Ideal.span ({X ^ n - 1} : Set (DualNumber F)[X]))) ∧
      Nat.card I₀ = 2 ^ (m * (2 * (inlPoly gF).natDegree + (inlPoly hF).natDegree)) ∧
      (∀ (p : F[X]) (hp : p ∈ cyclicFactorsFinset (F := F) hn),
        let L := (I₀.map (cyclicCRTEquiv (F := F) hn).toRingHom).map
          (Pi.evalRingHom (cyclicCRTComp F hn) ⟨p, hp⟩)
        (p ∈ Sf ↔ L = ⊥) ∧ (p ∈ Sh ↔ L = Ideal.span {DualNumber.eps}) ∧ (p ∈ Sg ↔ L = ⊤)) := by
  classical
  obtain ⟨hS_prod, hS_irred, hS_monic, hS_cop⟩ := cyclicFactorsFinset_props (F := F) hn
  set S := cyclicFactorsFinset (F := F) hn
  set eCRT := cyclicCRTEquiv (F := F) hn
  set M := I₀.map eCRT.toRingHom
  let L : ∀ p : S, Ideal (cyclicCRTComp F hn p) :=
    fun p ↦ M.map (Pi.evalRingHom (cyclicCRTComp F hn) p)
  let Sf : Finset F[X] := S.filter fun p ↦ if hp : p ∈ S then L ⟨p, hp⟩ = ⊥ else False
  let Sh : Finset F[X] := S.filter fun p ↦
    if hp : p ∈ S then L ⟨p, hp⟩ = Ideal.span {DualNumber.eps} else False
  let Sg : Finset F[X] := S.filter fun p ↦ if hp : p ∈ S then L ⟨p, hp⟩ = ⊤ else False
  have hmem_L : ∀ (p : F[X]) (hp : p ∈ S),
      (p ∈ Sf ↔ L ⟨p, hp⟩ = ⊥) ∧
      (p ∈ Sh ↔ L ⟨p, hp⟩ = Ideal.span {DualNumber.eps}) ∧
      (p ∈ Sg ↔ L ⟨p, hp⟩ = ⊤) := fun p hp ↦ by
    simp [Sf, Sh, Sg, hp]
  have hpart : ∀ p : S,
      (p.1 ∈ Sf ∧ p.1 ∉ Sh ∧ p.1 ∉ Sg) ∨
      (p.1 ∉ Sf ∧ p.1 ∈ Sh ∧ p.1 ∉ Sg) ∨
      (p.1 ∉ Sf ∧ p.1 ∉ Sh ∧ p.1 ∈ Sg) := fun p ↦ by
    obtain ⟨hNontriv, hinv⟩ := ideal_quotient_poly_field_props (hS_irred p.1 p.2)
    have _ := hNontriv
    obtain ⟨hne1, hne2, hne3⟩ :=
      dualNumber_ideals_ne (K := F[X] ⧸ Ideal.span ({p.1} : Set F[X]))
    rcases ideal_dualNumber_field_trichotomy hinv (L p) with htop | heps | hbot
    · exact Or.inr (Or.inr (by simp [Sf, Sh, Sg, p.2, htop, hne1, hne2]))
    · exact Or.inr (Or.inl (by simp [Sf, Sh, Sg, p.2, heps, hne1.symm, hne3]))
    · exact Or.inl (by simp [Sf, Sh, Sg, p.2, hbot, hne2.symm, hne3.symm])
  have hdisj_fh : Disjoint Sf Sh := Finset.disjoint_left.mpr fun p hpf _ ↦ by
    rcases hpart ⟨p, (Finset.mem_filter.mp hpf).1⟩ with ⟨_, hnot, _⟩ | ⟨hnot, _, _⟩ | ⟨hnot, _, _⟩
      <;> contradiction
  have hdisj_fg : Disjoint Sf Sg := Finset.disjoint_left.mpr fun p hpf _ ↦ by
    rcases hpart ⟨p, (Finset.mem_filter.mp hpf).1⟩ with ⟨_, _, hnot⟩ | ⟨hnot, _, _⟩ | ⟨hnot, _, _⟩
      <;> contradiction
  have hdisj_hg : Disjoint Sh Sg := Finset.disjoint_left.mpr fun p hph _ ↦ by
    rcases hpart ⟨p, (Finset.mem_filter.mp hph).1⟩ with ⟨_, hnot, _⟩ | ⟨_, _, hnot⟩ | ⟨_, hnot, _⟩
      <;> contradiction
  have hunion : Sf ∪ Sh ∪ Sg = S := by
    ext p; simp only [Finset.mem_union]
    refine ⟨?_, fun hpS ↦ ?_⟩
    · rintro ((h | h) | h) <;> exact (Finset.mem_filter.mp h).1
    · rcases hpart ⟨p, hpS⟩ with ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h⟩
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
  set fF : F[X] := ∏ p ∈ Sf, p
  set hF : F[X] := ∏ p ∈ Sh, p
  set gF : F[X] := ∏ p ∈ Sg, p
  have hfF_monic : fF.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun p hp ↦ hS_monic p (Finset.mem_filter.mp hp).1
  have hhF_monic : hF.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun p hp ↦ hS_monic p (Finset.mem_filter.mp hp).1
  have hgF_monic : gF.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun p hp ↦ hS_monic p (Finset.mem_filter.mp hp).1
  have hF_cop_fg : IsCoprime fF gF :=
    IsCoprime.prod_left fun p hp ↦ IsCoprime.prod_right fun q hq ↦
      hS_cop p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1
        (fun h ↦ Finset.disjoint_left.mp hdisj_fg hp (h ▸ hq))
  have hF_cop_fh : IsCoprime fF hF :=
    IsCoprime.prod_left fun p hp ↦ IsCoprime.prod_right fun q hq ↦
      hS_cop p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1
        (fun h ↦ Finset.disjoint_left.mp hdisj_fh hp (h ▸ hq))
  have hF_cop_gh : IsCoprime gF hF :=
    IsCoprime.prod_left fun p hp ↦ IsCoprime.prod_right fun q hq ↦
      hS_cop p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1
        (fun h ↦ Finset.disjoint_left.mp hdisj_hg hq (h ▸ hp))
  have hfghF : fF * gF * hF = X ^ n - 1 := by
    calc fF * gF * hF = (fF * hF) * gF := by ring
      _ = (∏ p ∈ Sf ∪ Sh, p) * (∏ p ∈ Sg, p) := by rw [Finset.prod_union hdisj_fh]
      _ = ∏ p ∈ Sf ∪ Sh ∪ Sg, p := by
        rw [Finset.prod_union (Finset.disjoint_union_left.mpr ⟨hdisj_fg, hdisj_hg⟩)]
      _ = X ^ n - 1 := by rw [hunion, hS_prod]
  have hI₀_eq := cyclic_ideal_eq_span_of_partition hn I₀
    (Finset.filter_subset _ _) (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    hdisj_fh hdisj_fg hdisj_hg hpart hmem_L
  have hcard_I₀ := cyclic_ideal_card_of_partition hm hn I₀
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    hdisj_fh hdisj_fg hdisj_hg hunion hpart hmem_L
  exact ⟨Sf, Sh, Sg, Finset.filter_subset _ _, Finset.filter_subset _ _, Finset.filter_subset _ _,
    hdisj_fh, hdisj_fg, hdisj_hg, hfF_monic, hgF_monic, hhF_monic, hF_cop_fg, hF_cop_fh,
    hF_cop_gh, hfghF, hI₀_eq, hcard_I₀, fun p hp ↦ hmem_L p hp⟩

private lemma eq_zero_of_mul_mul_eq_zero_of_isUnit {A : Type*} [CommRing A]
    {a b c : A} (h : a * b * c = 0) (hb : IsUnit b) (hc : IsUnit c) : a = 0 := by
  let ub : Aˣ := hb.unit
  let uc : Aˣ := hc.unit
  have hbu : b * (ub⁻¹ : Aˣ) = 1 := by rw [← hb.unit_spec]; exact Units.mul_inv ub
  have hcu : c * (uc⁻¹ : Aˣ) = 1 := by rw [← hc.unit_spec]; exact Units.mul_inv uc
  calc a = a * (b * (ub⁻¹ : Aˣ)) * (c * (uc⁻¹ : Aˣ)) := by rw [hbu, mul_one, hcu, mul_one]
    _ = (a * b * c) * ((ub⁻¹ : Aˣ) * (uc⁻¹ : Aˣ)) := by ring
    _ = 0 := by rw [h, zero_mul]

private lemma ideal_map_span_pair_eq_bot {A K : Type*} [CommRing A] [CommRing K]
    (φ : A →+* DualNumber K) {I₀ : Ideal A} {xf xg xh xeps : A}
    (hI : I₀ = Ideal.span ({xf * xh, xeps * xf * xg} : Set A))
    (hprod : xf * xg * xh = 0) (hg : IsUnit (φ xg)) (hh : IsUnit (φ xh)) :
    I₀.map φ = ⊥ := by
  have hprod' : φ xf * φ xg * φ xh = 0 := by
    rw [← map_mul, ← map_mul, hprod, map_zero]
  have hxf0 : φ xf = 0 := eq_zero_of_mul_mul_eq_zero_of_isUnit hprod' hg hh
  rw [hI, Ideal.map_span, Set.image_insert_eq, Set.image_singleton,
    map_mul, map_mul, map_mul, hxf0, zero_mul, mul_zero, zero_mul]
  simp

private lemma ideal_map_span_pair_eq_top {A K : Type*} [CommRing A] [CommRing K]
    (φ : A →+* DualNumber K) {I₀ : Ideal A} {xf xg xh xeps : A}
    (hI : I₀ = Ideal.span ({xf * xh, xeps * xf * xg} : Set A))
    (hf : IsUnit (φ xf)) (hh : IsUnit (φ xh)) :
    I₀.map φ = ⊤ := by
  have hmem : φ (xf * xh) ∈ I₀.map φ :=
    Ideal.mem_map_of_mem _ (by rw [hI]; exact Ideal.subset_span (Set.mem_insert _ _))
  rw [map_mul] at hmem
  exact Ideal.eq_top_of_isUnit_mem _ hmem (hf.mul hh)

private lemma ideal_map_span_pair_eq_span_eps {A K : Type*} [CommRing A] [CommRing K]
    (φ : A →+* DualNumber K) {I₀ : Ideal A} {xf xg xh xeps : A}
    (hI : I₀ = Ideal.span ({xf * xh, xeps * xf * xg} : Set A))
    (hprod : xf * xg * xh = 0) (heps : φ xeps = DualNumber.eps)
    (hf : IsUnit (φ xf)) (hg : IsUnit (φ xg)) :
    I₀.map φ = Ideal.span ({DualNumber.eps} : Set (DualNumber K)) := by
  have hprod' : φ xh * φ xf * φ xg = 0 := by
    calc φ xh * φ xf * φ xg = φ (xf * xg * xh) := by simp only [map_mul]; ring
      _ = 0 := by rw [hprod, map_zero]
  have hxh0 : φ xh = 0 := eq_zero_of_mul_mul_eq_zero_of_isUnit hprod' hf hg
  have hu : IsUnit (φ xf * φ xg) := hf.mul hg
  rw [hI, Ideal.map_span, Set.image_insert_eq, Set.image_singleton,
    map_mul, hxh0, mul_zero, map_mul, map_mul, heps, mul_assoc]
  refine le_antisymm (Ideal.span_le.mpr ?_) ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
  · rintro _ (rfl | rfl)
    · exact Submodule.zero_mem _
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
  · have hmem : DualNumber.eps * (φ xf * φ xg) ∈
        Ideal.span ({(0 : DualNumber K), DualNumber.eps * (φ xf * φ xg)} : Set (DualNumber K)) :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have hu_inv : (φ xf * φ xg) * ((hu.unit⁻¹ : (DualNumber K)ˣ) : DualNumber K) = 1 :=
      Units.mul_inv_of_eq hu.unit_spec
    have heq : (DualNumber.eps : DualNumber K) =
        (DualNumber.eps * (φ xf * φ xg)) * ((hu.unit⁻¹ : (DualNumber K)ˣ) : DualNumber K) := by
      rw [mul_assoc, hu_inv, mul_one]
    have hmem' : (DualNumber.eps * (φ xf * φ xg)) * ((hu.unit⁻¹ : (DualNumber K)ˣ) : DualNumber K) ∈
        Ideal.span ({(0 : DualNumber K), DualNumber.eps * (φ xf * φ xg)} : Set (DualNumber K)) :=
      Ideal.mul_mem_right _ _ hmem
    rwa [← heq] at hmem'

private lemma poly_eq_one_of_monic_of_isUnit {F : Type*} [Field F] {q : F[X]}
    (hm : q.Monic) (hu : IsUnit q) : q = 1 := by
  obtain ⟨u, hu_eq⟩ := hu
  have h1 : q * (u⁻¹ : F[X]ˣ) = 1 := Units.mul_inv_of_eq hu_eq
  have hq0 : q ≠ 0 := hm.ne_zero
  have huinv0 : ((u⁻¹ : F[X]ˣ) : F[X]) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at h1; exact zero_ne_one h1
  have hdeg : q.natDegree = 0 := by
    have hmul : q.natDegree + ((u⁻¹ : F[X]ˣ) : F[X]).natDegree = 0 := by
      rw [← Polynomial.natDegree_mul hq0 huinv0, h1, Polynomial.natDegree_one]
    omega
  rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg,
    show q.coeff 0 = q.leadingCoeff from by rw [Polynomial.leadingCoeff, hdeg], hm.leadingCoeff,
    map_one]

private lemma cyclic_genPolys_fst_unique {F : Type*} [Field F] [CharP F 2] {n : ℕ}
    (hn : Odd n)
    (I₀ : Ideal ((DualNumber F)[X] ⧸ Ideal.span ({X ^ n - 1} : Set (DualNumber F)[X])))
    {Sf Sh Sg : Finset F[X]}
    (hSfS : Sf ⊆ cyclicFactorsFinset (F := F) hn)
    (hShS : Sh ⊆ cyclicFactorsFinset (F := F) hn)
    (hSgS : Sg ⊆ cyclicFactorsFinset (F := F) hn)
    (hdisj_fh : Disjoint Sf Sh) (hdisj_fg : Disjoint Sf Sg) (hdisj_hg : Disjoint Sh Sg)
    (hfF : (∏ p ∈ Sf, p).Monic) (hgF : (∏ p ∈ Sg, p).Monic) (hhF : (∏ p ∈ Sh, p).Monic)
    (hfghF : (∏ p ∈ Sf, p) * (∏ p ∈ Sg, p) * (∏ p ∈ Sh, p) = (X ^ n - 1 : F[X]))
    (hchar : ∀ (p : F[X]) (hp : p ∈ cyclicFactorsFinset (F := F) hn),
      let L := (I₀.map (cyclicCRTEquiv (F := F) hn).toRingHom).map
        (Pi.evalRingHom (cyclicCRTComp F hn) ⟨p, hp⟩)
      (p ∈ Sf ↔ L = ⊥) ∧ (p ∈ Sh ↔ L = Ideal.span {DualNumber.eps}) ∧ (p ∈ Sg ↔ L = ⊤))
    {f₁ g₁ h₁ : (DualNumber F)[X]} (hmf₁ : f₁.Monic) (hmg₁ : g₁.Monic) (hmh₁ : h₁.Monic)
    (hcop_fg₁ : IsCoprime f₁ g₁) (hcop_fh₁ : IsCoprime f₁ h₁) (hcop_gh₁ : IsCoprime g₁ h₁)
    (hfgh₁ : f₁ * g₁ * h₁ = X ^ n - 1)
    (hI₁ : I₀ = Ideal.span
      ({Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (DualNumber F)[X])) (f₁ * h₁),
        Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (DualNumber F)[X]))
          (Polynomial.C DualNumber.eps * f₁ * g₁)} :
        Set ((DualNumber F)[X] ⧸ Ideal.span ({X ^ n - 1} : Set (DualNumber F)[X])))) :
    fstPoly f₁ = ∏ p ∈ Sf, p ∧ fstPoly g₁ = ∏ p ∈ Sg, p ∧ fstPoly h₁ = ∏ p ∈ Sh, p := by
  obtain ⟨hS_prod, hS_irred, _, hS_cop⟩ := cyclicFactorsFinset_props (F := F) hn
  set S := cyclicFactorsFinset (F := F) hn
  set eCRT := cyclicCRTEquiv (F := F) hn
  let J : Ideal (DualNumber F)[X] := Ideal.span ({X ^ n - 1} : Set (DualNumber F)[X])
  let xf : (DualNumber F)[X] ⧸ J := Ideal.Quotient.mk J f₁
  let xg : (DualNumber F)[X] ⧸ J := Ideal.Quotient.mk J g₁
  let xh : (DualNumber F)[X] ⧸ J := Ideal.Quotient.mk J h₁
  let xeps : (DualNumber F)[X] ⧸ J := Ideal.Quotient.mk J (Polynomial.C DualNumber.eps)
  have hprod : xf * xg * xh = 0 := by
    change Ideal.Quotient.mk J f₁ * Ideal.Quotient.mk J g₁ * Ideal.Quotient.mk J h₁ = 0
    rw [← map_mul, ← map_mul, hfgh₁]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hI₁' : I₀ = Ideal.span ({xf * xh, xeps * xf * xg} : Set ((DualNumber F)[X] ⧸ J)) := by
    change I₀ = Ideal.span
      ({Ideal.Quotient.mk J (f₁ * h₁),
        Ideal.Quotient.mk J (Polynomial.C DualNumber.eps * f₁ * g₁)} :
        Set ((DualNumber F)[X] ⧸ J)) at hI₁
    dsimp only [xf, xg, xh, xeps]
    simpa only [← map_mul] using hI₁
  have hfst_prod₁ : fstPoly f₁ * fstPoly g₁ * fstPoly h₁ = X ^ n - 1 := by
    rw [← map_mul, ← map_mul, hfgh₁]; simp
  have hcop_not_dvd : ∀ {p : F[X]} {a b : (DualNumber F)[X]},
      p ∈ S → IsCoprime a b → p ∣ fstPoly a → ¬ p ∣ fstPoly b := by
    intro p a b hpS hcop hpa hpb
    obtain ⟨u, v, huv⟩ := hcop.map fstPoly
    have hdiv : p ∣ u * fstPoly a + v * fstPoly b :=
      dvd_add (dvd_mul_of_dvd_right hpa u) (dvd_mul_of_dvd_right hpb v)
    rw [huv] at hdiv
    exact (hS_irred p hpS).not_isUnit (isUnit_of_dvd_one hdiv)
  have hdvd_cases : ∀ p ∈ S,
      (p ∣ fstPoly f₁ ∧ p ∈ Sf) ∨ (p ∣ fstPoly h₁ ∧ p ∈ Sh) ∨ (p ∣ fstPoly g₁ ∧ p ∈ Sg) := by
    intro p hpS
    obtain ⟨hNontriv, hinv⟩ := ideal_quotient_poly_field_props (hS_irred p hpS)
    have _ := hNontriv
    let φ : ((DualNumber F)[X] ⧸ J) →+* cyclicCRTComp F hn ⟨p, hpS⟩ :=
      (Pi.evalRingHom (cyclicCRTComp F hn) ⟨p, hpS⟩).comp eCRT.toRingHom
    have hL_map : (I₀.map eCRT.toRingHom).map
        (Pi.evalRingHom (cyclicCRTComp F hn) ⟨p, hpS⟩) = I₀.map φ := by
      rw [Ideal.map_map]
    have hφ_eps : φ xeps = DualNumber.eps := cyclicCRTEquiv_apply_eps hn ⟨p, hpS⟩
    have hunit : ∀ {q : (DualNumber F)[X]},
        ¬ p ∣ fstPoly q → IsUnit (φ (Ideal.Quotient.mk J q)) := by
      intro q hnd
      change IsUnit (eCRT (Ideal.Quotient.mk J q) ⟨p, hpS⟩)
      rw [cyclicCRTEquiv_eval_poly, dualNumber_field_isUnit_iff hinv]
      simp only [DualNumber.eps, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inr, zero_mul, add_zero]
      exact fun h0 ↦ hnd (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0))
    have hpr : Prime p := (UniqueFactorizationMonoid.irreducible_iff_prime).mp (hS_irred p hpS)
    have hp_dvd_prod : p ∣ fstPoly f₁ * fstPoly g₁ * fstPoly h₁ := by
      rw [hfst_prod₁, ← hS_prod]; exact Finset.dvd_prod_of_mem _ hpS
    rcases hpr.dvd_or_dvd hp_dvd_prod with hfg | hh
    · rcases hpr.dvd_or_dvd hfg with hf | hg
      · left
        refine ⟨hf, (hchar p hpS).1.mpr ?_⟩
        rw [hL_map]
        exact ideal_map_span_pair_eq_bot φ hI₁' hprod
          (hunit (hcop_not_dvd hpS hcop_fg₁ hf))
          (hunit (hcop_not_dvd hpS hcop_fh₁ hf))
      · right; right
        refine ⟨hg, (hchar p hpS).2.2.mpr ?_⟩
        rw [hL_map]
        exact ideal_map_span_pair_eq_top φ hI₁'
          (hunit (hcop_not_dvd hpS hcop_fg₁.symm hg))
          (hunit (hcop_not_dvd hpS hcop_gh₁ hg))
    · right; left
      refine ⟨hh, (hchar p hpS).2.1.mpr ?_⟩
      rw [hL_map]
      exact ideal_map_span_pair_eq_span_eps φ hI₁' hprod hφ_eps
        (hunit (hcop_not_dvd hpS hcop_fh₁.symm hh))
        (hunit (hcop_not_dvd hpS hcop_gh₁.symm hh))
  have hSf_dvd : (∏ p ∈ Sf, p) ∣ fstPoly f₁ :=
    Finset.prod_dvd_of_coprime
      (fun p hp q hq hpq ↦ hS_cop p (hSfS hp) q (hSfS hq) hpq)
      fun p hp ↦ by
        rcases hdvd_cases p (hSfS hp) with ⟨hf, _⟩ | ⟨_, hph⟩ | ⟨_, hpg⟩
        · exact hf
        · exact absurd hph (Finset.disjoint_left.mp hdisj_fh hp)
        · exact absurd hpg (Finset.disjoint_left.mp hdisj_fg hp)
  have hSh_dvd : (∏ p ∈ Sh, p) ∣ fstPoly h₁ :=
    Finset.prod_dvd_of_coprime
      (fun p hp q hq hpq ↦ hS_cop p (hShS hp) q (hShS hq) hpq)
      fun p hp ↦ by
        rcases hdvd_cases p (hShS hp) with ⟨_, hpf⟩ | ⟨hh, _⟩ | ⟨_, hpg⟩
        · exact absurd hpf (Finset.disjoint_right.mp hdisj_fh hp)
        · exact hh
        · exact absurd hpg (Finset.disjoint_left.mp hdisj_hg hp)
  have hSg_dvd : (∏ p ∈ Sg, p) ∣ fstPoly g₁ :=
    Finset.prod_dvd_of_coprime
      (fun p hp q hq hpq ↦ hS_cop p (hSgS hp) q (hSgS hq) hpq)
      fun p hp ↦ by
        rcases hdvd_cases p (hSgS hp) with ⟨_, hpf⟩ | ⟨_, hph⟩ | ⟨hg, _⟩
        · exact absurd hpf (Finset.disjoint_right.mp hdisj_fg hp)
        · exact absurd hph (Finset.disjoint_right.mp hdisj_hg hp)
        · exact hg
  obtain ⟨qf, hqf⟩ := hSf_dvd
  obtain ⟨qg, hqg⟩ := hSg_dvd
  obtain ⟨qh, hqh⟩ := hSh_dvd
  set fF := ∏ p ∈ Sf, p
  set gF := ∏ p ∈ Sg, p
  set hF := ∏ p ∈ Sh, p
  have hq_prod : qf * qg * qh = 1 := by
    have h1 : (fF * gF * hF) * (qf * qg * qh) = (fF * gF * hF) * 1 := by
      calc (fF * gF * hF) * (qf * qg * qh) = (fF * qf) * (gF * qg) * (hF * qh) := by ring
        _ = fstPoly f₁ * fstPoly g₁ * fstPoly h₁ := by rw [← hqf, ← hqg, ← hqh]
        _ = X ^ n - 1 := hfst_prod₁
        _ = (fF * gF * hF) * 1 := by rw [hfghF, mul_one]
    exact mul_left_cancel₀ (hfF.mul hgF |>.mul hhF).ne_zero h1
  have hqf1 : qf = 1 := poly_eq_one_of_monic_of_isUnit
    (monic_quotient_of_dvd hfF (fstPoly_monic hmf₁) hqf)
    (IsUnit.of_mul_eq_one (qg * qh) (by linear_combination hq_prod))
  have hqg1 : qg = 1 := poly_eq_one_of_monic_of_isUnit
    (monic_quotient_of_dvd hgF (fstPoly_monic hmg₁) hqg)
    (IsUnit.of_mul_eq_one (qf * qh) (by linear_combination hq_prod))
  have hqh1 : qh = 1 := poly_eq_one_of_monic_of_isUnit
    (monic_quotient_of_dvd hhF (fstPoly_monic hmh₁) hqh)
    (IsUnit.of_mul_eq_one (qf * qg) (by linear_combination hq_prod))
  exact ⟨by rw [hqf, hqf1, mul_one], by rw [hqg, hqg1, mul_one], by rw [hqh, hqh1, mul_one]⟩

/-- Any monic pairwise coprime triple `(f₁, g₁, h₁)` with `f₁ * g₁ * h₁ = X^n - 1` generating
`I₀` determines `Nat.card I₀ = 2 ^ (m * (2 * g₁.natDegree + h₁.natDegree))`. -/
theorem cyclic_genPolys_card_eq {F : Type*} [Field F] [Fintype F]
    [CharP F 2] {m n : ℕ} (hm : Fintype.card F = 2 ^ m) (hn : Odd n)
    (I₀ : Ideal ((DualNumber F)[X] ⧸ Ideal.span ({X ^ n - 1} : Set (DualNumber F)[X])))
    {f₁ g₁ h₁ : (DualNumber F)[X]} (hmf₁ : f₁.Monic) (hmg₁ : g₁.Monic) (hmh₁ : h₁.Monic)
    (hcop_fg₁ : IsCoprime f₁ g₁) (hcop_fh₁ : IsCoprime f₁ h₁) (hcop_gh₁ : IsCoprime g₁ h₁)
    (hfgh₁ : f₁ * g₁ * h₁ = X ^ n - 1)
    (hI₁ : I₀ = Ideal.span
      ({Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (DualNumber F)[X])) (f₁ * h₁),
        Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (DualNumber F)[X]))
          (Polynomial.C DualNumber.eps * f₁ * g₁)} :
        Set ((DualNumber F)[X] ⧸ Ideal.span ({X ^ n - 1} : Set (DualNumber F)[X])))) :
    Nat.card I₀ = 2 ^ (m * (2 * g₁.natDegree + h₁.natDegree)) := by
  obtain ⟨Sf, Sh, Sg, hSfS, hShS, hSgS, hdisj_fh, hdisj_fg, hdisj_hg,
    hfF_monic, hgF_monic, hhF_monic, hF_cop_fg, hF_cop_fh, hF_cop_gh, hfghF,
    _, hcard_I₀, hchar⟩ := cyclic_ideal_partition_and_card hm hn I₀
  let fF := ∏ p ∈ Sf, p
  let gF := ∏ p ∈ Sg, p
  let hF := ∏ p ∈ Sh, p
  let f₀ : (DualNumber F)[X] := inlPoly fF
  let g₀ : (DualNumber F)[X] := inlPoly gF
  let h₀ : (DualNumber F)[X] := inlPoly hF
  have hinl_monic : ∀ q : F[X], q.Monic → (inlPoly q).Monic := fun q hq ↦ by
    simpa only [inlPoly_def, Polynomial.coe_mapRingHom] using hq.map (TrivSqZeroExt.inlHom F F)
  have hfgh₀ : f₀ * g₀ * h₀ = X ^ n - 1 := by
    dsimp only [f₀, g₀, h₀]
    rw [← map_mul, ← map_mul, hfghF, map_sub, map_pow, map_one, inlPoly_def,
      Polynomial.coe_mapRingHom, Polynomial.map_X]
  have h_eq_fst := cyclic_genPolys_fst_unique hn I₀ hSfS hShS hSgS hdisj_fh hdisj_fg hdisj_hg
    hfF_monic hgF_monic hhF_monic hfghF hchar hmf₁ hmg₁ hmh₁ hcop_fg₁ hcop_fh₁ hcop_gh₁
    hfgh₁ hI₁
  have hprod_eq : f₁ * (g₁ * h₁) = f₀ * (g₀ * h₀) := by
    rw [← mul_assoc, hfgh₁, ← mul_assoc, hfgh₀]
  obtain ⟨_, hgh_eq⟩ := hensel_unique_monic_factor hmf₁ (hinl_monic fF hfF_monic)
    hprod_eq (by rw [h_eq_fst.1, fstPoly_inlPoly])
    (by rw [map_mul, h_eq_fst.2.1, h_eq_fst.2.2, map_mul, fstPoly_inlPoly, fstPoly_inlPoly])
    (by rw [h_eq_fst.1, map_mul, h_eq_fst.2.1, h_eq_fst.2.2]; exact hF_cop_fg.mul_right hF_cop_fh)
  obtain ⟨hg_eq, hh_eq⟩ := hensel_unique_monic_factor hmg₁ (hinl_monic gF hgF_monic)
    hgh_eq (by rw [h_eq_fst.2.1, fstPoly_inlPoly]) (by rw [h_eq_fst.2.2, fstPoly_inlPoly])
    (by rw [h_eq_fst.2.1, h_eq_fst.2.2]; exact hF_cop_gh)
  rwa [hg_eq, hh_eq]

/-- For an odd-length cyclic ideal `I₀ ⊆ (DualNumber F)[X] ⧸ ⟨X^n - 1⟩` over `F` of cardinality
`2^m` and characteristic `2`, there exists a unique triple of monic pairwise coprime polynomials
`(f₀, g₀, h₀)` with `f₀ * g₀ * h₀ = X^n - 1`, `I₀ = ⟨f₀ h₀, u f₀ g₀⟩`, and
`|I₀| = 2^{m(2 deg g₀ + deg h₀)}`. -/
theorem existsUnique_cyclic_genPolys_and_card {F : Type*} [Field F] [Fintype F]
    [CharP F 2] {m n : ℕ} (hm : Fintype.card F = 2 ^ m) (hn : Odd n)
    (I₀ : Ideal ((DualNumber F)[X] ⧸ Ideal.span ({X ^ n - 1} : Set (DualNumber F)[X]))) :
    ∃! t : (DualNumber F)[X] × (DualNumber F)[X] × (DualNumber F)[X],
      let f₀ := t.1
      let g₀ := t.2.1
      let h₀ := t.2.2
      f₀.Monic ∧ g₀.Monic ∧ h₀.Monic ∧
      IsCoprime f₀ g₀ ∧ IsCoprime f₀ h₀ ∧ IsCoprime g₀ h₀ ∧
      f₀ * g₀ * h₀ = X ^ n - 1 ∧
      I₀ = Ideal.span
        ({Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (DualNumber F)[X])) (f₀ * h₀),
          Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (DualNumber F)[X]))
            (Polynomial.C DualNumber.eps * f₀ * g₀)} :
          Set ((DualNumber F)[X] ⧸ Ideal.span ({X ^ n - 1} : Set (DualNumber F)[X]))) ∧
      Nat.card I₀ = 2 ^ (m * (2 * g₀.natDegree + h₀.natDegree)) := by
  obtain ⟨Sf, Sh, Sg, hSfS, hShS, hSgS, hdisj_fh, hdisj_fg, hdisj_hg,
    hfF_monic, hgF_monic, hhF_monic, hF_cop_fg, hF_cop_fh, hF_cop_gh, hfghF,
    hI₀_eq, hcard_I₀, hchar⟩ := cyclic_ideal_partition_and_card hm hn I₀
  let fF := ∏ p ∈ Sf, p
  let gF := ∏ p ∈ Sg, p
  let hF := ∏ p ∈ Sh, p
  let f₀ : (DualNumber F)[X] := inlPoly fF
  let g₀ : (DualNumber F)[X] := inlPoly gF
  let h₀ : (DualNumber F)[X] := inlPoly hF
  have hinl_monic : ∀ q : F[X], q.Monic → (inlPoly q).Monic := fun q hq ↦ by
    simpa only [inlPoly_def, Polynomial.coe_mapRingHom] using hq.map (TrivSqZeroExt.inlHom F F)
  have hfgh₀ : f₀ * g₀ * h₀ = X ^ n - 1 := by
    dsimp only [f₀, g₀, h₀]
    rw [← map_mul, ← map_mul, hfghF, map_sub, map_pow, map_one, inlPoly_def,
      Polynomial.coe_mapRingHom, Polynomial.map_X]
  refine ⟨(f₀, g₀, h₀),
    ⟨hinl_monic fF hfF_monic, hinl_monic gF hgF_monic, hinl_monic hF hhF_monic,
      hF_cop_fg.map inlPoly, hF_cop_fh.map inlPoly, hF_cop_gh.map inlPoly,
      hfgh₀, hI₀_eq, hcard_I₀⟩, ?_⟩
  rintro ⟨f₁, g₁, h₁⟩ ⟨hmf₁, hmg₁, hmh₁, hcop_fg₁, hcop_fh₁, hcop_gh₁, hfgh₁, hI₁, _⟩
  have h_eq_fst := cyclic_genPolys_fst_unique hn I₀ hSfS hShS hSgS hdisj_fh hdisj_fg hdisj_hg
    hfF_monic hgF_monic hhF_monic hfghF hchar hmf₁ hmg₁ hmh₁ hcop_fg₁ hcop_fh₁ hcop_gh₁
    hfgh₁ hI₁
  have hprod_eq : f₁ * (g₁ * h₁) = f₀ * (g₀ * h₀) := by
    rw [← mul_assoc, hfgh₁, ← mul_assoc, hfgh₀]
  obtain ⟨hf_eq, hgh_eq⟩ := hensel_unique_monic_factor hmf₁ (hinl_monic fF hfF_monic)
    hprod_eq (by rw [h_eq_fst.1, fstPoly_inlPoly])
    (by rw [map_mul, h_eq_fst.2.1, h_eq_fst.2.2, map_mul, fstPoly_inlPoly, fstPoly_inlPoly])
    (by rw [h_eq_fst.1, map_mul, h_eq_fst.2.1, h_eq_fst.2.2]; exact hF_cop_fg.mul_right hF_cop_fh)
  obtain ⟨hg_eq, hh_eq⟩ := hensel_unique_monic_factor hmg₁ (hinl_monic gF hgF_monic)
    hgh_eq (by rw [h_eq_fst.2.1, fstPoly_inlPoly]) (by rw [h_eq_fst.2.2, fstPoly_inlPoly])
    (by rw [h_eq_fst.2.1, h_eq_fst.2.2]; exact hF_cop_gh)
  exact Prod.ext hf_eq (Prod.ext hg_eq hh_eq)

end CyclicTriples

end Papers.arxiv_1712_02081
