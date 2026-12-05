module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. J. Nikmehr, S. M. Hosseini, "More on the
   Annihilator-Ideal Graph of a Commutative Ring", arXiv:1707.04697v1,
   https://arxiv.org/abs/1707.04697. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Data.Rat.Init
public import Papers.arxiv_1707_04697.Defs
public import Papers.arxiv_1707_04697.ReducedGirth
public import Papers.arxiv_1707_04697.ReducedIdentical

import Papers.arxiv_1707_04697.GirthFour

/-!
# Infinite Girth, Star Graphs, and Identical-Graph Dichotomy for Reduced Rings

This module formalizes the infinite-girth (star graph) characterization and the identical-graph
girth dichotomy for reduced rings in Section 3 of Nikmehr and Hosseini, *More on the
Annihilator-Ideal Graph of a Commutative Ring* (`arXiv:1707.04697v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1707_04697.st123_finite_star_counterexample`:
  witness on $\mathbb{Q} \times \mathbb{Z}$ showing that $\mathrm{gr}(A_I(R)) = \infty$ includes
  infinite star graphs $K_{1, \infty}$.
- `Papers.arxiv_1707_04697.annihilatorIdealGraph_egirth_eq_top_tfae_of_isReduced`:
  six-way equivalence for $\mathrm{gr}(A_I(R)) = \infty$ in reduced rings ($R \cong F \times D$).
- `Papers.arxiv_1707_04697.annihilatorIdealGraph_isStarTwoOrInf_of_isStarGraph`:
  dichotomy showing that when $A_I(R)$ is a star graph for reduced $R$, it is either
  $K_{1, 1}$ or $K_{1, \infty}$.
- `Papers.arxiv_1707_04697.annihilatorIdealGraph_eq_iff_egirth_eq_four_or_top_of_isReduced`:
  equivalence of $A_I(R) = \mathbb{AG}(R)$ with $\mathrm{gr}(A_I(R)) = \mathrm{gr}(\mathbb{AG}(R))
  \in \{4, \infty\}$ for reduced rings.

## Source correspondence

- Section 3 (`arXiv:1707.04697v1`, Theorem 19 and Corollary 20): infinite-girth characterization,
  star-graph dichotomy, and girth dichotomy for $A_I(R) = \mathbb{AG}(R)$ in reduced rings.
  Conditions `(4)` and `(6)` of Theorem 19 write $K_{1, n}$ ($n \geq 1$) without allowing
  $K_{1, \infty}$ (which occurs for $R = \mathbb{Q} \times \mathbb{Z}$); the repaired equivalence
  uses `IsStarGraph` (and proves the `IsStarTwoGraph ∨ IsStarInfGraph` dichotomy).
-/

@[expose] public section

universe u

namespace Papers.arxiv_1707_04697

section ReducedInfiniteGirth

private lemma pow_eq_zero' {M : Type*} [MonoidWithZero M] [NoZeroDivisors M] [Nontrivial M]
    {x : M} {n : ℕ} (h : x ^ n = 0) : x = 0 := by
  induction n with
  | zero => rw [pow_zero] at h; exact absurd h one_ne_zero
  | succ k ih =>
    rw [pow_succ] at h
    exact (mul_eq_zero.mp h).elim ih id

private lemma annihilator_prod_ideal {R S : Type*} [CommRing R] [CommRing S] (I : Ideal R)
    (J : Ideal S) :
    (Ideal.prod I J).annihilator = Ideal.prod I.annihilator J.annihilator := by
  ext ⟨x, y⟩
  simp only [Submodule.mem_annihilator, Ideal.mem_prod, smul_eq_mul, Prod.forall, Prod.mk_mul_mk,
    Prod.mk_eq_zero]
  exact ⟨fun h ↦ ⟨fun a ha ↦ (h a 0 ⟨ha, J.zero_mem⟩).1, fun b hb ↦ (h 0 b ⟨I.zero_mem, hb⟩).2⟩,
    fun ⟨hx, hy⟩ a b ⟨ha, hb⟩ ↦ ⟨hx a ha, hy b hb⟩⟩

private lemma field_ideal_cases {F : Type*} [CommRing F] (hF : IsField F) (J : Ideal F) :
    J = ⊥ ∨ J = ⊤ :=
  @Ideal.eq_bot_or_top F hF.toField.toDivisionRing.toDivisionSemiring J

private lemma prod_field_domain_equiv_of_card_eq_two {R : Type u} [CommRing R] [IsReduced R]
    (h2 : ENat.card (minimalPrimes R) = 2) (hstar : IsStarGraph (annihilatingIdealGraph R)) :
    ∃ (F D : Type u) (_instF : CommRing F) (_instD : CommRing D),
      IsField F ∧ IsDomain D ∧ Nonempty (R ≃+* F × D) := by
  obtain ⟨p₁, p₂, hp₁, hp₂, _, _, hinf, hann12, hann21, hp1_0, hp2_0⟩ :=
    minimalPrimes_pair_structure h2
  obtain ⟨V₁, V₂, hv1, hv2, ⟨e⟩⟩ := completeBipartite_of_card_minimalPrimes_eq_two h2
  have hstar' : IsStarGraph (completeBipartiteGraph V₁ V₂) := by
    obtain ⟨L, ⟨e'⟩⟩ := (isStarGraph_iff_exists_iso_completeBipartiteGraph _).mp hstar
    exact (isStarGraph_iff_exists_iso_completeBipartiteGraph _).mpr ⟨L, ⟨e.symm.trans e'⟩⟩
  suffices hmin : ∀ (p q : Ideal R), p ∈ minimalPrimes R → q ∈ minimalPrimes R →
      p ⊓ q = ⊥ → p.annihilator = q → p ≠ ⊥ →
      (∀ K : Ideal R, K ≤ p → K = ⊥ ∨ K = p) →
      ∃ (F D : Type u) (_instF : CommRing F) (_instD : CommRing D),
        IsField F ∧ IsDomain D ∧ Nonempty (R ≃+* F × D) by
    have hadj_pair : ∀ (p q : Ideal R) (hp : p ∈ minimalPrimes R) (hq : q ∈ minimalPrimes R)
        (hpq : p ⊓ q = ⊥) (hann : p.annihilator = q) (hp0 : p ≠ ⊥) (hq0 : q ≠ ⊥)
        {w : AnnihilatingIdealVertex R} (hw : w.1 ≤ q) (hnw : ¬ w.1 ≤ p)
        (hinj : ∀ u v : AnnihilatingIdealVertex R,
          (annihilatingIdealGraph R).Adj u w → (annihilatingIdealGraph R).Adj v w → u = v),
        ∃ (F D : Type u) (_instF : CommRing F) (_instD : CommRing D),
          IsField F ∧ IsDomain D ∧ Nonempty (R ≃+* F × D) := by
      intro p q hp hq hpq hann hp0 hq0 w hw hnw hinj
      refine hmin p q hp hq hpq hann hp0 fun K hKp ↦ ?_
      by_cases hK0 : K = ⊥
      · exact Or.inl hK0
      · right
        have hKann : K.annihilator ≠ ⊥ := fun h ↦ hq0 (eq_bot_iff.mpr (by
          rw [← h, ← hann]
          exact Submodule.annihilator_mono hKp))
        let Kv : AnnihilatingIdealVertex R := ⟨K, hK0, hKann⟩
        let Pv : AnnihilatingIdealVertex R := ⟨p, hp0, by rw [hann]; exact hq0⟩
        have hadj_w : ∀ u : AnnihilatingIdealVertex R,
            u.1 ≤ p → (annihilatingIdealGraph R).Adj u w := fun u hu ↦
          annihilatingIdealGraph_adj.mpr
            ⟨fun heq ↦ hnw ((congrArg Subtype.val heq) ▸ hu),
              eq_bot_iff.mpr (Ideal.mul_le_inf.trans (hpq ▸ inf_le_inf hu hw))⟩
        exact congrArg Subtype.val (hinj Kv Pv (hadj_w Kv hKp) (hadj_w Pv le_rfl))
    rcases subsingleton_of_isStarGraph_completeBipartite hv1 hv2 hstar' with hs1 | hs2
    · obtain ⟨w₂⟩ := hv2
      let w : AnnihilatingIdealVertex R := e.symm (Sum.inr w₂)
      have hinj : ∀ u v : AnnihilatingIdealVertex R,
          (annihilatingIdealGraph R).Adj u w → (annihilatingIdealGraph R).Adj v w → u = v := by
        intro u v hu hv'
        have hu' : (completeBipartiteGraph V₁ V₂).Adj (e u) (Sum.inr w₂) := by
          have := e.map_rel_iff.mpr hu
          simpa [w] using this
        have hv'' : (completeBipartiteGraph V₁ V₂).Adj (e v) (Sum.inr w₂) := by
          have := e.map_rel_iff.mpr hv'
          simpa [w] using this
        rcases hu_eq : e u with u₁ | u₂
        · rcases hv_eq : e v with v₁ | v₂
          · exact e.injective (hu_eq.trans
              ((congrArg Sum.inl (Subsingleton.elim u₁ v₁)).trans hv_eq.symm))
          · rw [hv_eq] at hv''; simp at hv''
        · rw [hu_eq] at hu'; simp at hu'
      rcases vertex_trichotomy_of_pair hp₁ hp₂ hinf hann12 hann21 w with
        ⟨hw1, hnw2, _⟩ | ⟨hw2, hnw1, _⟩
      · exact hadj_pair p₂ p₁ hp₂ hp₁ (inf_comm p₁ p₂ ▸ hinf) hann21 hp2_0 hp1_0 hw1 hnw2 hinj
      · exact hadj_pair p₁ p₂ hp₁ hp₂ hinf hann12 hp1_0 hp2_0 hw2 hnw1 hinj
    · obtain ⟨w₁⟩ := hv1
      let w : AnnihilatingIdealVertex R := e.symm (Sum.inl w₁)
      have hinj : ∀ u v : AnnihilatingIdealVertex R,
          (annihilatingIdealGraph R).Adj u w → (annihilatingIdealGraph R).Adj v w → u = v := by
        intro u v hu hv'
        have hu' : (completeBipartiteGraph V₁ V₂).Adj (e u) (Sum.inl w₁) := by
          have := e.map_rel_iff.mpr hu
          simpa [w] using this
        have hv'' : (completeBipartiteGraph V₁ V₂).Adj (e v) (Sum.inl w₁) := by
          have := e.map_rel_iff.mpr hv'
          simpa [w] using this
        rcases hu_eq : e u with u₁ | u₂
        · rw [hu_eq] at hu'; simp at hu'
        · rcases hv_eq : e v with v₁ | v₂
          · rw [hv_eq] at hv''; simp at hv''
          · exact e.injective (hu_eq.trans
              ((congrArg Sum.inr (Subsingleton.elim u₂ v₂)).trans hv_eq.symm))
      rcases vertex_trichotomy_of_pair hp₁ hp₂ hinf hann12 hann21 w with
        ⟨hw1, hnw2, _⟩ | ⟨hw2, hnw1, _⟩
      · exact hadj_pair p₂ p₁ hp₂ hp₁ (inf_comm p₁ p₂ ▸ hinf) hann21 hp2_0 hp1_0 hw1 hnw2 hinj
      · exact hadj_pair p₁ p₂ hp₁ hp₂ hinf hann12 hp1_0 hp2_0 hw2 hnw1 hinj
  intro p q hp _ _ _ hp0 hp_min
  have hpp : p * p = p :=
    (hp_min (p * p) Ideal.mul_le_left).resolve_left (mul_self_ne_bot_of_isReduced hp0)
  obtain ⟨a₀, ha₀, ha₀0⟩ := (Submodule.ne_bot_iff _).mp hp0
  have ha₀_span : Ideal.span {a₀} = p :=
    (hp_min (Ideal.span {a₀}) (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha₀))).resolve_left
      (by simpa using ha₀0)
  have ha₀_sq : a₀ ∈ Ideal.span {a₀ * a₀} := by
    rw [← Ideal.span_singleton_mul_span_singleton, ha₀_span, hpp, ← ha₀_span]
    exact Ideal.mem_span_singleton_self a₀
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp ha₀_sq
  let e_idem : R := r * a₀
  have he : IsIdempotentElem e_idem := by
    rw [IsIdempotentElem]
    calc (r * a₀) * (r * a₀) = r * (a₀ * a₀ * r) := by ring
      _ = r * a₀ := by rw [← hr]
  have he_span : Ideal.span {e_idem} = p := by
    rw [← ha₀_span]
    exact le_antisymm
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_span_singleton.mpr
        ⟨r, mul_comm r a₀⟩)))
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_span_singleton.mpr
        ⟨a₀, by calc a₀ = a₀ * a₀ * r := hr
          _ = (r * a₀) * a₀ := by ring⟩)))
  have he0 : e_idem ≠ 0 := fun h ↦ hp0 (by rw [← he_span, h, Ideal.span_singleton_zero])
  let F := R ⧸ Ideal.span {1 - e_idem}
  let D := R ⧸ Ideal.span {e_idem}
  let e_ring : R ≃+* F × D := ringEquivProdOfIsIdempotentElem he
  have hmap_inj : ∀ P Q : Ideal (F × D),
      P.map (e_ring.symm : F × D →+* R) = Q.map (e_ring.symm : F × D →+* R) → P = Q :=
    fun P Q h ↦ by simpa [Ideal.map_map] using congrArg (Ideal.map (e_ring : R →+* F × D)) h
  have he_img : (e_ring : R →+* F × D) e_idem = (1, 0) := by
    apply Prod.ext
    · change Ideal.Quotient.mk (Ideal.span {1 - e_idem}) e_idem = 1
      rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk (Ideal.span {1 - e_idem})), ← map_sub,
        Ideal.Quotient.eq_zero_iff_mem, ← neg_mem_iff, neg_sub]
      exact Ideal.mem_span_singleton_self (1 - e_idem)
    · change Ideal.Quotient.mk (Ideal.span {e_idem}) e_idem = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton_self e_idem
  have hp_map : p.map (e_ring : R →+* F × D) = Ideal.prod (⊤ : Ideal F) (⊥ : Ideal D) := by
    rw [← he_span, Ideal.map_span, Set.image_singleton, he_img]
    apply le_antisymm
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact (Ideal.mem_prod (I := (⊤ : Ideal F)) (J := (⊥ : Ideal D))).mpr
        ⟨Submodule.mem_top, Ideal.zero_mem ⊥⟩
    · rintro ⟨x, y⟩ hxy
      rw [Ideal.mem_prod, Ideal.mem_bot] at hxy
      rcases hxy with ⟨_, rfl⟩
      exact Ideal.mem_span_singleton.mpr ⟨(x, 0), by ext <;> simp⟩
  have hntF : Nontrivial F := quotient_span_one_sub_nontrivial_of_isIdempotentElem he he0
  let _ : Nontrivial F := hntF
  have hF : IsField F := by
    refine isField_of_no_nonzero_proper_ideals fun L ↦ ?_
    let L' : Ideal R := (Ideal.prod L (⊥ : Ideal D)).map (e_ring.symm : F × D →+* R)
    have hL'p : L' ≤ p := by
      calc L' ≤ (Ideal.prod (⊤ : Ideal F) (⊥ : Ideal D)).map (e_ring.symm : F × D →+* R) :=
          Ideal.map_mono (Ideal.prod_mono_left le_top)
        _ = p := by rw [← hp_map, Ideal.map_map]; simp
    rcases hp_min L' hL'p with hbot | htop
    · exact Or.inl (Ideal.prod_eq_bot_iff.mp (hmap_inj _ ⊥ (by simpa [L'] using hbot))).1
    · exact Or.inr (Ideal.prod_inj.mp (hmap_inj _ (Ideal.prod ⊤ ⊥)
        (by simpa [L', ← hp_map, Ideal.map_map] using htop))).1
  have hp_prime' : (Ideal.span {e_idem}).IsPrime := he_span ▸ hp.isPrime
  let _ : (Ideal.span {e_idem}).IsPrime := hp_prime'
  have hD : IsDomain D := Ideal.Quotient.isDomain (Ideal.span {e_idem})
  exact ⟨F, D, inferInstance, inferInstance, hF, hD, ⟨e_ring⟩⟩

/-- Counterexample showing that conditions `(4)` and `(6)` of Theorem 19 (`arXiv:1707.04697v1`)
omit infinite star graphs `K_{1, ∞}`: for `R = ℚ × ℤ`,
`R` is a reduced commutative ring that is not an integral domain with `gr(A_I(R)) = gr(𝔸𝔾(R)) =
⊤`, `A_I(R) = 𝔸𝔾(R)`, and `R ≅ F × D`, yet `𝔸(R)*` is infinite, so neither graph is isomorphic
to `K_{1, n}` for any finite `n : ℕ`. -/
theorem st123_finite_star_counterexample :
    Nontrivial (ℚ × ℤ) ∧ ¬ IsDomain (ℚ × ℤ) ∧ IsReduced (ℚ × ℤ) ∧
      (annihilatorIdealGraph (ℚ × ℤ)).egirth = ⊤ ∧
      annihilatorIdealGraph (ℚ × ℤ) = annihilatingIdealGraph (ℚ × ℤ) ∧
      Infinite (AnnihilatingIdealVertex (ℚ × ℤ)) ∧
      (¬ ∃ n : ℕ, 1 ≤ n ∧
        Nonempty (annihilatingIdealGraph (ℚ × ℤ) ≃g completeBipartiteGraph Unit (Fin n))) ∧
      (¬ ∃ n : ℕ, 1 ≤ n ∧
        Nonempty (annihilatorIdealGraph (ℚ × ℤ) ≃g completeBipartiteGraph Unit (Fin n))) := by
  have hnd : ¬ IsDomain (ℚ × ℤ) := fun h ↦ by
    have hmul : ((1 : ℚ), (0 : ℤ)) * ((0 : ℚ), (1 : ℤ)) = 0 := by simp
    rcases mul_eq_zero.mp hmul with h1 | h2
    · exact one_ne_zero (congrArg Prod.fst h1)
    · exact one_ne_zero (congrArg Prod.snd h2)
  have hred : IsReduced (ℚ × ℤ) := ⟨fun ⟨a, b⟩ ⟨n, hn⟩ ↦ by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp at hn
    · exact Prod.ext (pow_eq_zero' (congrArg Prod.fst hn))
        (pow_eq_zero' (congrArg Prod.snd hn))⟩
  have h2 : ENat.card (minimalPrimes (ℚ × ℤ)) = 2 := minimalPrimes_prod_card_eq_two
  have heq_g : annihilatorIdealGraph (ℚ × ℤ) = annihilatingIdealGraph (ℚ × ℤ) :=
    (annihilatorIdealGraph_eq_annihilatingIdealGraph_iff_card_minimalPrimes_eq_two hnd).mpr h2
  have hstar_ag : IsStarGraph (annihilatingIdealGraph (ℚ × ℤ)) :=
    prod_field_domain_isStarGraph (Field.toIsField ℚ)
  have htop : (annihilatorIdealGraph (ℚ × ℤ)).egirth = ⊤ := by
    rw [heq_g]
    exact isStarGraph_egirth_eq_top hstar_ag
  have hinf : Infinite (AnnihilatingIdealVertex (ℚ × ℤ)) := by
    refine Infinite.of_injective (fun n : ℕ ↦
      ⟨Ideal.prod (⊥ : Ideal ℚ) (Ideal.span {((n + 1 : ℕ) : ℤ)}),
        fun h ↦ by
          have hmem : ((0 : ℚ), ((n + 1 : ℕ) : ℤ)) ∈ (⊥ : Ideal (ℚ × ℤ)) := h ▸ (by
            rw [Ideal.mem_prod]; exact ⟨Ideal.zero_mem _, Ideal.mem_span_singleton_self _⟩)
          have h0 : ((n + 1 : ℕ) : ℤ) = 0 := congrArg Prod.snd (Ideal.mem_bot.mp hmem)
          omega,
        fun h ↦ one_ne_zero (by
          have hmem : ((1 : ℚ), (0 : ℤ)) ∈ (⊥ : Ideal (ℚ × ℤ)) := h ▸ (by
            rw [annihilator_prod_ideal, Ideal.mem_prod, Submodule.annihilator_bot]
            exact ⟨Submodule.mem_top, Ideal.zero_mem _⟩)
          exact congrArg Prod.fst (Ideal.mem_bot.mp hmem))⟩) ?_
    intro m n hmn
    have hsp : Ideal.span {((m + 1 : ℕ) : ℤ)} = Ideal.span {((n + 1 : ℕ) : ℤ)} := by
      have hval : Ideal.prod (⊥ : Ideal ℚ) (Ideal.span {((m + 1 : ℕ) : ℤ)}) =
          Ideal.prod (⊥ : Ideal ℚ) (Ideal.span {((n + 1 : ℕ) : ℤ)}) :=
        congrArg Subtype.val hmn
      have hm : Ideal.span {((m + 1 : ℕ) : ℤ)} =
          (Ideal.prod (⊥ : Ideal ℚ) (Ideal.span {((m + 1 : ℕ) : ℤ)})).map (RingHom.snd ℚ ℤ) :=
        (Ideal.map_snd_prod _ _).symm
      have hn : Ideal.span {((n + 1 : ℕ) : ℤ)} =
          (Ideal.prod (⊥ : Ideal ℚ) (Ideal.span {((n + 1 : ℕ) : ℤ)})).map (RingHom.snd ℚ ℤ) :=
        (Ideal.map_snd_prod _ _).symm
      rw [hm, hn, hval]
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp (hsp ▸ Ideal.mem_span_singleton_self _)
    obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp (hsp.symm ▸ Ideal.mem_span_singleton_self _)
    have hdiv1 : ((n + 1 : ℕ) : ℤ) ∣ ((m + 1 : ℕ) : ℤ) := ⟨u, hu⟩
    have hdiv2 : ((m + 1 : ℕ) : ℤ) ∣ ((n + 1 : ℕ) : ℤ) := ⟨v, hv⟩
    have hassoc : Associated ((m + 1 : ℕ) : ℤ) ((n + 1 : ℕ) : ℤ) :=
      associated_of_dvd_dvd hdiv2 hdiv1
    rcases Int.associated_iff.mp hassoc with h | h
    · omega
    · omega
  have hno_fin : ∀ (G : SimpleGraph (AnnihilatingIdealVertex (ℚ × ℤ))),
      ¬ ∃ n : ℕ, 1 ≤ n ∧ Nonempty (G ≃g completeBipartiteGraph Unit (Fin n)) := by
    rintro G ⟨n, _, ⟨e⟩⟩
    have hfin : Finite (AnnihilatingIdealVertex (ℚ × ℤ)) :=
      Finite.of_equiv (Unit ⊕ Fin n) e.toEquiv.symm
    exact not_finite (AnnihilatingIdealVertex (ℚ × ℤ))
  exact ⟨inferInstance, hnd, hred, htop, heq_g, hinf,
    hno_fin (annihilatingIdealGraph (ℚ × ℤ)), hno_fin (annihilatorIdealGraph (ℚ × ℤ))⟩

/-- Repaired infinite-girth (star graph) characterization for reduced rings: for a reduced ring
`R` that is not an integral domain, six equivalent conditions characterize `gr(A_I(R)) = ⊤`,
including `R ≅ F × D` for a field `F` and an integral domain `D` and
`IsStarGraph (annihilatorIdealGraph R)` (covering both finite `K_{1, n}` and
infinite `K_{1, ∞}`). -/
theorem annihilatorIdealGraph_egirth_eq_top_tfae_of_isReduced
    {R : Type u} [CommRing R] [Nontrivial R] (hnd : ¬ IsDomain R) [IsReduced R] :
    List.TFAE [
      (annihilatorIdealGraph R).egirth = ⊤,
      annihilatorIdealGraph R = annihilatingIdealGraph R ∧ (annihilatingIdealGraph R).egirth = ⊤,
      (annihilatingIdealGraph R).egirth = ⊤,
      ENat.card (minimalPrimes R) = 2 ∧ IsStarGraph (annihilatingIdealGraph R),
      ∃ (F D : Type u) (_instF : CommRing F) (_instD : CommRing D),
        IsField F ∧ IsDomain D ∧ Nonempty (R ≃+* F × D),
      IsStarGraph (annihilatorIdealGraph R)
    ] := by
  tfae_have 1 → 2 := by
    intro hgtop
    have heq : annihilatorIdealGraph R = annihilatingIdealGraph R := by
      by_contra hne
      have h3 := (annihilatorIdealGraph_egirth_eq_three_of_isReduced hne).1
      rw [hgtop] at h3
      exact absurd h3 (by decide)
    exact ⟨heq, heq ▸ hgtop⟩
  tfae_have 2 → 3 := fun h ↦ h.2
  tfae_have 3 → 4 := by
    intro hgtop
    have h2 : ENat.card (minimalPrimes R) = 2 :=
      card_minimalPrimes_eq_two_of_egirth_ne_three hnd (by rw [hgtop]; decide)
    refine ⟨h2, ?_⟩
    by_contra hnstar
    have htfae4 :=
      (annihilatorIdealGraph_egirth_eq_four_tfae_of_isReduced hnd (R := R)).out 3 4
    have hg4 : (annihilatingIdealGraph R).egirth = 4 := htfae4.mpr ⟨h2, hnstar⟩
    rw [hgtop] at hg4
    exact absurd hg4 (by decide)
  tfae_have 4 → 5 := by
    rintro ⟨h2, hstar⟩
    exact prod_field_domain_equiv_of_card_eq_two h2 hstar
  tfae_have 5 → 6 := by
    rintro ⟨F, D, _, _, hF, hD, ⟨e⟩⟩
    have hdomF : IsDomain F := hF.isDomain
    let _ : IsDomain F := hdomF
    have h2 : ENat.card (minimalPrimes (F × D)) = 2 := minimalPrimes_prod_card_eq_two
    have hnd' : ¬ IsDomain (F × D) := fun h ↦ by
      have hmul : ((1 : F), (0 : D)) * ((0 : F), (1 : D)) = 0 := by simp
      rcases mul_eq_zero.mp hmul with h1 | h2
      · exact one_ne_zero (congrArg Prod.fst h1)
      · exact one_ne_zero (congrArg Prod.snd h2)
    have hred' : IsReduced (F × D) := ⟨fun x ⟨n, hn⟩ ↦
      e.symm.injective ((IsReduced.eq_zero (e.symm x)
        ⟨n, by rw [← map_pow, hn, map_zero]⟩).trans (map_zero e.symm).symm)⟩
    have heq_g : annihilatorIdealGraph (F × D) = annihilatingIdealGraph (F × D) :=
      (annihilatorIdealGraph_eq_annihilatingIdealGraph_iff_card_minimalPrimes_eq_two hnd').mpr h2
    have hstar_fd : IsStarGraph (annihilatorIdealGraph (F × D)) := by
      rw [heq_g]
      exact prod_field_domain_isStarGraph hF
    obtain ⟨L, ⟨e_star⟩⟩ :=
      (isStarGraph_iff_exists_iso_completeBipartiteGraph _).mp hstar_fd
    rw [isStarGraph_iff_exists_iso_completeBipartiteGraph]
    exact ⟨L, ⟨(ringEquivAnnihilatorIdealGraphIso e).trans e_star⟩⟩
  tfae_have 6 → 1 := isStarGraph_egirth_eq_top
  tfae_finish

/-- When `A_I(R)` is a star graph for a reduced ring `R`, it is either `K_{1, 1}` (`IsStarTwoGraph`)
or `K_{1, ∞}` (`IsStarInfGraph`). -/
theorem annihilatorIdealGraph_isStarTwoOrInf_of_isStarGraph
    {R : Type u} [CommRing R] [Nontrivial R] (hnd : ¬ IsDomain R) [IsReduced R]
    (hstar : IsStarGraph (annihilatorIdealGraph R)) :
    IsStarTwoGraph (annihilatorIdealGraph R) ∨ IsStarInfGraph (annihilatorIdealGraph R) := by
  have h64 := (annihilatorIdealGraph_egirth_eq_top_tfae_of_isReduced hnd (R := R)).out 6 4
  have h65 := (annihilatorIdealGraph_egirth_eq_top_tfae_of_isReduced hnd (R := R)).out 6 5
  obtain ⟨F, D, _, _, hF, hD, ⟨e⟩⟩ := h65.mp hstar
  have hntF : Nontrivial F := let ⟨x, y, hxy⟩ := hF.exists_pair_ne; ⟨⟨x, y, hxy⟩⟩
  let _ : Nontrivial F := hntF
  by_cases hfieldD : IsField D
  · left
    have htop : annihilatingIdealGraph R = ⊤ :=
      (annihilatingIdealGraph_eq_top_iff_exists_ringEquiv_prod_fields hnd).mpr
        ⟨F, D, inferInstance, inferInstance, hF, hfieldD, ⟨e⟩⟩
    have h2 : ENat.card (minimalPrimes R) = 2 := (h64.mp hstar).1
    have heq_g : annihilatorIdealGraph R = annihilatingIdealGraph R :=
      (annihilatorIdealGraph_eq_annihilatingIdealGraph_iff_card_minimalPrimes_eq_two hnd).mpr h2
    have huniv : ∀ K : AnnihilatingIdealVertex (F × D),
        K.1 = Ideal.prod (⊤ : Ideal F) (⊥ : Ideal D) ∨
        K.1 = Ideal.prod (⊥ : Ideal F) (⊤ : Ideal D) := by
      intro K
      have hK_prod := Ideal.ideal_prod_eq K.1
      rcases field_ideal_cases hF (K.1.map (RingHom.fst F D)) with hA | hA <;>
        rcases field_ideal_cases hfieldD (K.1.map (RingHom.snd F D)) with hB | hB
      · exact absurd (by rw [hK_prod, hA, hB, Ideal.prod_bot_bot]) K.2.1
      · exact Or.inr (by rw [hK_prod, hA, hB])
      · exact Or.inl (by rw [hK_prod, hA, hB])
      · exact absurd (by rw [hK_prod, hA, hB, Ideal.prod_top_top])
          (ne_top_of_mem_nonzeroAnnihilatingIdeals K.2)
    have hle2 : ENat.card (AnnihilatingIdealVertex R) ≤ 2 := by
      have hle_fd : ENat.card (AnnihilatingIdealVertex (F × D)) ≤ 2 := by
        classical
        let f : AnnihilatingIdealVertex (F × D) → Bool := fun K ↦
          decide (K.1 = Ideal.prod (⊤ : Ideal F) (⊥ : Ideal D))
        have hf : Function.Injective f := fun K₁ K₂ h ↦ by
          rcases huniv K₁ with h1 | h1 <;> rcases huniv K₂ with h2' | h2'
          · exact Subtype.ext (h1.trans h2'.symm)
          · simp [f, h1, h2'] at h
          · simp [f, h1, h2'] at h
          · exact Subtype.ext (h1.trans h2'.symm)
        have h2' : ENat.card Bool = 2 := by rw [ENat.card_eq_coe_fintype_card]; rfl
        exact (ENat.card_le_card_of_injective hf).trans_eq h2'
      exact (ENat.card_congr (ringEquivAnnihilatorIdealGraphIso e).toEquiv).trans_le hle_fd
    have hge2 : 2 ≤ ENat.card (AnnihilatingIdealVertex R) := by
      obtain ⟨p₁, p₂, _, _, hpne, _, _, hann12, hann21, hp1_0, hp2_0⟩ :=
        minimalPrimes_pair_structure h2
      let u₁ : AnnihilatingIdealVertex R := ⟨p₁, hp1_0, hann12.symm ▸ hp2_0⟩
      let u₂ : AnnihilatingIdealVertex R := ⟨p₂, hp2_0, hann21.symm ▸ hp1_0⟩
      have hu_ne : u₁ ≠ u₂ := fun h ↦ hpne (congrArg Subtype.val h)
      let f : Bool → AnnihilatingIdealVertex R := fun b ↦ if b then u₁ else u₂
      have hf : Function.Injective f := by rintro ⟨⟩ ⟨⟩ h <;> simp [f, hu_ne, hu_ne.symm] at h ⊢
      have h2' : ENat.card Bool = 2 := by rw [ENat.card_eq_coe_fintype_card]; rfl
      exact h2'.symm.trans_le (ENat.card_le_card_of_injective hf)
    exact (isStarTwoGraph_iff _).mpr ⟨le_antisymm hle2 hge2, heq_g.trans htop⟩
  · right
    have hntD : Nontrivial D := hD.toNontrivial
    let _ : Nontrivial D := hntD
    have hnot_unit : ∃ d : D, d ≠ 0 ∧ ¬ IsUnit d := by
      by_contra! hall
      exact hfieldD ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {d} hd ↦ by
        obtain ⟨u, rfl⟩ := hall d hd
        exact ⟨↑u⁻¹, Units.mul_inv u⟩⟩
    obtain ⟨d, hd0, hd_nu⟩ := hnot_unit
    have hpow_inj : Function.Injective (fun n : ℕ ↦ Ideal.span {d ^ (n + 1)}) := by
      intro m n hmn
      wlog hle : m ≤ n generalizing m n
      · exact (this hmn.symm (le_of_not_ge hle)).symm
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
      by_cases hk : k = 0
      · simp [hk]
      · exfalso
        have hmem : d ^ (m + 1) ∈ Ideal.span {d ^ (m + k + 1)} := by
          have hsp : Ideal.span {d ^ (m + 1)} = Ideal.span {d ^ (m + k + 1)} := hmn
          exact hsp ▸ Ideal.mem_span_singleton_self _
        obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hmem
        have hpow_eq : d ^ (m + 1) * 1 = d ^ (m + 1) * (d ^ k * r) := by
          calc d ^ (m + 1) * 1 = d ^ (m + 1) := mul_one _
            _ = d ^ (m + k + 1) * r := hr
            _ = d ^ (m + 1) * (d ^ k * r) := by ring
        have h1 : (1 : D) = d ^ k * r := mul_left_cancel₀ (pow_ne_zero (m + 1) hd0) hpow_eq
        obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk
        have hunit : IsUnit d := isUnit_iff_exists_inv.mpr ⟨d ^ k' * r, by
          calc d * (d ^ k' * r) = d ^ (k' + 1) * r := by ring
            _ = d ^ k * r := by rw [hk', Nat.succ_eq_add_one]
            _ = 1 := h1.symm⟩
        exact hd_nu hunit
    have hinf_fd : Infinite (AnnihilatingIdealVertex (F × D)) := by
      refine Infinite.of_injective (fun n : ℕ ↦
        ⟨Ideal.prod (⊥ : Ideal F) (Ideal.span {d ^ (n + 1)}),
          fun h ↦ pow_ne_zero (n + 1) hd0 (by
            have hmem : ((0 : F), d ^ (n + 1)) ∈ (⊥ : Ideal (F × D)) := h ▸ (by
              rw [Ideal.mem_prod]; exact ⟨Ideal.zero_mem _, Ideal.mem_span_singleton_self _⟩)
            exact congrArg Prod.snd (Ideal.mem_bot.mp hmem)),
          fun h ↦ one_ne_zero (by
            have hmem : ((1 : F), (0 : D)) ∈ (⊥ : Ideal (F × D)) := h ▸ (by
              rw [annihilator_prod_ideal, Ideal.mem_prod, Submodule.annihilator_bot]
              exact ⟨Submodule.mem_top, Ideal.zero_mem _⟩)
            exact congrArg Prod.fst (Ideal.mem_bot.mp hmem))⟩) ?_
      intro m n hmn
      apply hpow_inj
      have hval : Ideal.prod (⊥ : Ideal F) (Ideal.span {d ^ (m + 1)}) =
          Ideal.prod (⊥ : Ideal F) (Ideal.span {d ^ (n + 1)}) :=
        congrArg Subtype.val hmn
      have hm : Ideal.span {d ^ (m + 1)} =
          (Ideal.prod (⊥ : Ideal F) (Ideal.span {d ^ (m + 1)})).map (RingHom.snd F D) :=
        (Ideal.map_snd_prod _ _).symm
      have hn : Ideal.span {d ^ (n + 1)} =
          (Ideal.prod (⊥ : Ideal F) (Ideal.span {d ^ (n + 1)})).map (RingHom.snd F D) :=
        (Ideal.map_snd_prod _ _).symm
      exact hm.trans ((congrArg (Ideal.map (RingHom.snd F D)) hval).trans hn.symm)
    exact (isStarInfGraph_iff _).mpr
      ⟨(Equiv.infinite_iff (ringEquivAnnihilatorIdealGraphIso e).toEquiv).mpr hinf_fd, hstar⟩

end ReducedInfiniteGirth

section ReducedIdenticalDichotomy

/-- For a reduced ring `R` that is not an integral domain, `A_I(R) = 𝔸𝔾(R)` if and only if
`gr(A_I(R)) = gr(𝔸𝔾(R)) ∈ {4, ∞}`. -/
theorem annihilatorIdealGraph_eq_iff_egirth_eq_four_or_top_of_isReduced
    {R : Type u} [CommRing R] [Nontrivial R] (hnd : ¬ IsDomain R) [IsReduced R] :
    annihilatorIdealGraph R = annihilatingIdealGraph R ↔
      ((annihilatorIdealGraph R).egirth = 4 ∨ (annihilatorIdealGraph R).egirth = ⊤) ∧
      (annihilatorIdealGraph R).egirth = (annihilatingIdealGraph R).egirth := by
  have htop4 := (annihilatorIdealGraph_egirth_eq_top_tfae_of_isReduced hnd (R := R)).out 4 1
  have hg44 := (annihilatorIdealGraph_egirth_eq_four_tfae_of_isReduced hnd (R := R)).out 4 1
  constructor
  · intro heq
    have h2 : ENat.card (minimalPrimes R) = 2 :=
      (annihilatorIdealGraph_eq_annihilatingIdealGraph_iff_card_minimalPrimes_eq_two hnd).mp heq
    refine ⟨?_, by rw [heq]⟩
    by_cases hstar : IsStarGraph (annihilatingIdealGraph R)
    · exact Or.inr (htop4.mp ⟨h2, hstar⟩)
    · exact Or.inl (hg44.mp ⟨h2, hstar⟩)
  · rintro ⟨h4top, _⟩
    by_contra hne
    have h3 : (annihilatorIdealGraph R).egirth = 3 :=
      (annihilatorIdealGraph_egirth_eq_three_of_isReduced hne).1
    rcases h4top with h4 | htop
    · rw [h3] at h4; exact absurd h4 (by decide)
    · rw [h3] at htop; exact absurd htop (by decide)

end ReducedIdenticalDichotomy

end Papers.arxiv_1707_04697
