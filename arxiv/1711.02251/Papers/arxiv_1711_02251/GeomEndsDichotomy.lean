module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongle Jiang, "Continuous cocycle
   superrigidity for coinduced actions and relative ends", arXiv:1711.02251v3,
   https://arxiv.org/abs/1711.02251. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1711_02251.Defs
public import Papers.arxiv_1711_02251.RelativeEnds
public import Papers.arxiv_1711_02251.EndsDichotomy

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.SetTheory.Cardinal.Basic

/-!
# Three-Point Dichotomy for Geometric Relative Ends

Formalization under standard Lean axioms of Proposition 2.5 (6) of Yongle Jiang's
*Continuous cocycle superrigidity for coinduced actions and relative ends* (`arXiv:1711.02251v3`),
for arbitrary groups $G$ and subgroups $K \le G$:

* **Proposition 2.5 (6)** (`geomEndCount_mem_of_infiniteIndex_normalizer`): if
  $[ N_G(K) : K ] = \infty$, then $e(G, K) \in \{1, 2, \infty\}$.

## Source correspondence

* Section 2, Proposition 2.5 (`arXiv:1711.02251v3`, L178):
  * Part (6): `geomEndCount_mem_of_infiniteIndex_normalizer` (Houghton, 1974, Theorem 3.7;
    Geoghegan, GTM 243, Theorem 13.5.21).
-/

public section

namespace Papers.arxiv_1711_02251

open Function Set
open scoped Cardinal Pointwise symmDiff

/-! ### Proposition 2.5 (6): Geometric Relative Ends and the Normalizer -/

section NormalizerDichotomy

private def rightMulCoset {G : Type*} [Group G] (K : Subgroup G)
    (n : Subgroup.normalizer (K : Set G)) : G ⧸ K ≃ G ⧸ K where
  toFun := Quotient.map' (· * (n : G)) fun a b hab ↦ by
    change QuotientGroup.leftRel K a b at hab
    rw [QuotientGroup.leftRel_apply] at hab ⊢
    have hmul : (a * (n : G))⁻¹ * (b * (n : G)) = (n : G)⁻¹ * (a⁻¹ * b) * (n : G) := by group
    rw [hmul]
    exact (Subgroup.mem_normalizer_iff''.mp n.2 (a⁻¹ * b)).mp hab
  invFun := Quotient.map' (· * ((n⁻¹ : Subgroup.normalizer (K : Set G)) : G)) fun a b hab ↦ by
    change QuotientGroup.leftRel K a b at hab
    rw [QuotientGroup.leftRel_apply] at hab ⊢
    have hmul :
        (a * ((n⁻¹ : Subgroup.normalizer (K : Set G)) : G))⁻¹ *
          (b * ((n⁻¹ : Subgroup.normalizer (K : Set G)) : G)) =
        ((n⁻¹ : Subgroup.normalizer (K : Set G)) : G)⁻¹ * (a⁻¹ * b) *
          ((n⁻¹ : Subgroup.normalizer (K : Set G)) : G) := by group
    rw [hmul]
    exact (Subgroup.mem_normalizer_iff''.mp (Subgroup.inv_mem _ n.2) (a⁻¹ * b)).mp hab
  left_inv q := Quotient.inductionOn q fun g ↦ by
    change (((g * (n : G)) * (n : G)⁻¹ : G) : G ⧸ K) = (g : G ⧸ K)
    rw [mul_inv_cancel_right]
  right_inv q := Quotient.inductionOn q fun g ↦ by
    change (((g * (n : G)⁻¹) * (n : G) : G) : G ⧸ K) = (g : G ⧸ K)
    rw [inv_mul_cancel_right]

private lemma rightMulCoset_mk {G : Type*} [Group G] (K : Subgroup G)
    (n : Subgroup.normalizer (K : Set G)) (g : G) :
    rightMulCoset K n (g : G ⧸ K) = ((g * (n : G) : G) : G ⧸ K) := rfl

private lemma rightMulCoset_one {G : Type*} [Group G] (K : Subgroup G) (q : G ⧸ K) :
    rightMulCoset K 1 q = q :=
  Quotient.inductionOn q fun g ↦ by
    change (((g * (1 : G) : G) : G ⧸ K)) = (g : G ⧸ K)
    rw [mul_one]

private lemma rightMulCoset_mul {G : Type*} [Group G] (K : Subgroup G)
    (n₁ n₂ : Subgroup.normalizer (K : Set G)) (q : G ⧸ K) :
    rightMulCoset K (n₁ * n₂) q = rightMulCoset K n₂ (rightMulCoset K n₁ q) :=
  Quotient.inductionOn q fun g ↦ by
    change (((g * ((n₁ : G) * (n₂ : G)) : G) : G ⧸ K)) =
      (((g * (n₁ : G)) * (n₂ : G) : G) : G ⧸ K)
    rw [mul_assoc]

private lemma rightMulCoset_smul {G : Type*} [Group G] (K : Subgroup G)
    (n : Subgroup.normalizer (K : Set G)) (g : G) (q : G ⧸ K) :
    rightMulCoset K n (g • q) = g • rightMulCoset K n q :=
  Quotient.inductionOn q fun a ↦ by
    change (((g * a * (n : G) : G) : G ⧸ K)) = ((g * (a * (n : G)) : G) : G ⧸ K)
    rw [mul_assoc]

private def rightCosetMulMap {G : Type*} [Group G] (K : Subgroup G)
    (n : Subgroup.normalizer (K : Set G)) :
    (G ⧸ K → ZMod 2) →ₗ[ZMod 2] (G ⧸ K → ZMod 2) where
  toFun f q := f (rightMulCoset K n q)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma rightCosetMulMap_mem_cosetFiniteSubmodule {G : Type*} [Group G] (K : Subgroup G)
    (n : Subgroup.normalizer (K : Set G)) {f : G ⧸ K → ZMod 2}
    (hf : f ∈ cosetFiniteSubmodule G K) :
    rightCosetMulMap K n f ∈ cosetFiniteSubmodule G K := by
  rw [mem_cosetFiniteSubmodule_iff] at hf ⊢
  have hsup : Function.support (rightCosetMulMap K n f) =
      (rightMulCoset K n) ⁻¹' Function.support f := by
    ext q
    simp [rightCosetMulMap]
  rw [hsup]
  exact hf.preimage (rightMulCoset K n).injective.injOn

private noncomputable def normalizerInvariantsAction {G : Type*} [Group G] (K : Subgroup G) :
    Subgroup.normalizer (K : Set G) →*
      Equiv.Perm (quotCosetFiniteRepresentation G K).invariants where
  toFun n :=
    let mapQ (d : Subgroup.normalizer (K : Set G)) :
        ((G ⧸ K → ZMod 2) ⧸ cosetFiniteSubmodule G K) →ₗ[ZMod 2]
          ((G ⧸ K → ZMod 2) ⧸ cosetFiniteSubmodule G K) :=
      (cosetFiniteSubmodule G K).mapQ (cosetFiniteSubmodule G K) (rightCosetMulMap K d)
        fun _ hf ↦ rightCosetMulMap_mem_cosetFiniteSubmodule K d hf
    have mapQ_comm (d : Subgroup.normalizer (K : Set G)) (g : G)
        (q : (G ⧸ K → ZMod 2) ⧸ cosetFiniteSubmodule G K) :
        mapQ d (quotCosetFiniteRepresentation G K g q) =
          quotCosetFiniteRepresentation G K g (mapQ d q) := by
      refine Quotient.inductionOn q fun f ↦ ?_
      change Submodule.Quotient.mk (rightCosetMulMap K d (cosetMulRepresentation G K g f)) =
        Submodule.Quotient.mk (cosetMulRepresentation G K g (rightCosetMulMap K d f))
      congr 1
      ext a
      simp [rightCosetMulMap, cosetMulRepresentation_apply, rightMulCoset_smul]
    have mapQ_one (q : (G ⧸ K → ZMod 2) ⧸ cosetFiniteSubmodule G K) : mapQ 1 q = q := by
      refine Quotient.inductionOn q fun f ↦ ?_
      change Submodule.Quotient.mk (rightCosetMulMap K 1 f) = Submodule.Quotient.mk f
      congr 1
      ext a
      simp [rightCosetMulMap, rightMulCoset_one]
    have mapQ_mul (d₁ d₂ : Subgroup.normalizer (K : Set G))
        (q : (G ⧸ K → ZMod 2) ⧸ cosetFiniteSubmodule G K) :
        mapQ d₁ (mapQ d₂ q) = mapQ (d₁ * d₂) q := by
      refine Quotient.inductionOn q fun f ↦ ?_
      change Submodule.Quotient.mk (rightCosetMulMap K d₁ (rightCosetMulMap K d₂ f)) =
        Submodule.Quotient.mk (rightCosetMulMap K (d₁ * d₂) f)
      congr 1
      ext a
      simp [rightCosetMulMap, rightMulCoset_mul]
    let act (d : Subgroup.normalizer (K : Set G))
        (v : (quotCosetFiniteRepresentation G K).invariants) :
        (quotCosetFiniteRepresentation G K).invariants :=
      ⟨mapQ d v.1, fun g ↦ by rw [← mapQ_comm d g v.1, v.2 g]⟩
    { toFun := act n
      invFun := act n⁻¹
      left_inv := fun v ↦ Subtype.ext (by
        change mapQ n⁻¹ (mapQ n v.1) = v.1
        rw [mapQ_mul, inv_mul_cancel, mapQ_one])
      right_inv := fun v ↦ Subtype.ext (by
        change mapQ n (mapQ n⁻¹ v.1) = v.1
        rw [mapQ_mul, mul_inv_cancel, mapQ_one]) }
  map_one' := by
    ext v
    obtain ⟨f, hf⟩ := (cosetFiniteSubmodule G K).mkQ_surjective v.1
    change (((cosetFiniteSubmodule G K).mapQ (cosetFiniteSubmodule G K) (rightCosetMulMap K 1)
      fun _ h ↦ rightCosetMulMap_mem_cosetFiniteSubmodule K 1 h) v.1) = v.1
    rw [← hf]
    change Submodule.Quotient.mk (rightCosetMulMap K 1 f) = Submodule.Quotient.mk f
    congr 1
    ext a
    simp [rightCosetMulMap, rightMulCoset_one]
  map_mul' n₁ n₂ := by
    ext v
    obtain ⟨f, hf⟩ := (cosetFiniteSubmodule G K).mkQ_surjective v.1
    change (((cosetFiniteSubmodule G K).mapQ (cosetFiniteSubmodule G K)
      (rightCosetMulMap K (n₁ * n₂))
      fun _ h ↦ rightCosetMulMap_mem_cosetFiniteSubmodule K (n₁ * n₂) h) v.1) =
      (((cosetFiniteSubmodule G K).mapQ (cosetFiniteSubmodule G K) (rightCosetMulMap K n₁)
        fun _ h ↦ rightCosetMulMap_mem_cosetFiniteSubmodule K n₁ h)
        (((cosetFiniteSubmodule G K).mapQ (cosetFiniteSubmodule G K) (rightCosetMulMap K n₂)
          fun _ h ↦ rightCosetMulMap_mem_cosetFiniteSubmodule K n₂ h) v.1))
    rw [← hf]
    change Submodule.Quotient.mk (rightCosetMulMap K (n₁ * n₂) f) =
      Submodule.Quotient.mk (rightCosetMulMap K n₁ (rightCosetMulMap K n₂ f))
    congr 1
    ext a
    simp [rightCosetMulMap, rightMulCoset_mul]

private lemma normalizerInvariantsAction_apply_mk {G : Type*} [Group G] (K : Subgroup G)
    (n : Subgroup.normalizer (K : Set G)) (f : G ⧸ K → ZMod 2)
    (hf : Submodule.Quotient.mk f ∈ (quotCosetFiniteRepresentation G K).invariants) :
    (normalizerInvariantsAction K n ⟨Submodule.Quotient.mk f, hf⟩).1 =
      Submodule.Quotient.mk (rightCosetMulMap K n f) := rfl

private lemma false_of_pairwiseDisjoint_infinite_invariants {G : Type*} [Group G]
    (K : Subgroup G) {e : ℕ}
    (hdim : dimZ2 (quotCosetFiniteRepresentation G K).invariants = e)
    (A : Fin (e + 1) → Set (G ⧸ K))
    (hdisj : Pairwise fun i j ↦ Disjoint (A i) (A j))
    (hinf : ∀ i, (A i).Infinite)
    (hleft : ∀ (g : G) (i : Fin (e + 1)), ((g • A i) ∆ A i).Finite) : False := by
  let V := (quotCosetFiniteRepresentation G K).invariants
  have hw_inv (i : Fin (e + 1)) :
      Submodule.Quotient.mk (setInd (A i)) ∈ V := by
    rw [Representation.mem_invariants]
    intro g
    change Submodule.Quotient.mk (cosetMulRepresentation G K g (setInd (A i))) =
      Submodule.Quotient.mk (setInd (A i))
    have hsmul : cosetMulRepresentation G K g (setInd (A i)) = setInd (g • A i) := by
      ext q
      by_cases hq : q ∈ g • A i
      · rw [cosetMulRepresentation_apply, setInd_of_mem hq,
          setInd_of_mem (Set.mem_smul_set_iff_inv_smul_mem.mp hq)]
      · rw [cosetMulRepresentation_apply, setInd_of_notMem hq,
          setInd_of_notMem (fun h ↦ hq (Set.mem_smul_set_iff_inv_smul_mem.mpr h))]
    rw [hsmul, Submodule.Quotient.eq, setInd_sub_setInd, mem_cosetFiniteSubmodule_iff]
    convert hleft g i using 1
    ext q
    exact Function.mem_support.trans setInd_ne_zero_iff
  let w : Fin (e + 1) → V := fun i ↦ ⟨Submodule.Quotient.mk (setInd (A i)), hw_inv i⟩
  have hw_ind : LinearIndependent (ZMod 2) w := by
    rw [linearIndependent_iff']
    intro s c hc i hi
    by_contra hci
    have hz : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    have hci1 : c i = 1 := (hz (c i)).resolve_left hci
    let s' := s.filter fun j ↦ c j = 1
    have hi' : i ∈ s' := Finset.mem_filter.mpr ⟨hi, hci1⟩
    have hsum_eq : ∑ j ∈ s, c j • setInd (A j) = setInd (⋃ j ∈ s', A j) := by
      have hterm : ∀ j ∈ s, c j • setInd (A j) =
          if j ∈ s' then setInd (A j) else 0 := fun j hj ↦ by
        rcases hz (c j) with hj0 | hj1
        · have hj' : j ∉ s' := fun h ↦ absurd ((Finset.mem_filter.mp h).2 ▸ hj0) (by decide)
          simp [hj0, hj']
        · have hj' : j ∈ s' := Finset.mem_filter.mpr ⟨hj, hj1⟩
          simp [hj1, hj']
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      have hs'_eq : s.filter (· ∈ s') = s' := by
        ext j
        simp only [Finset.mem_filter, s', and_iff_right_iff_imp]
        exact fun h ↦ h.1
      rw [hs'_eq, setInd_biUnion_of_pairwiseDisjoint s' A (hdisj.set_pairwise _)]
    have hmk_zero : (Submodule.Quotient.mk (setInd (⋃ j ∈ s', A j)) :
        (G ⧸ K → ZMod 2) ⧸ cosetFiniteSubmodule G K) = 0 := by
      rw [← hsum_eq]
      have hval := congrArg V.subtype hc
      simp only [map_sum, map_smul, map_zero, Submodule.coe_subtype, w] at hval
      change (cosetFiniteSubmodule G K).mkQ (∑ j ∈ s, c j • setInd (A j)) = 0
      rw [map_sum]
      simp only [map_smul, Submodule.mkQ_apply]
      exact hval
    rw [Submodule.Quotient.mk_eq_zero, mem_cosetFiniteSubmodule_iff] at hmk_zero
    have hsup_eq : Function.support (setInd (⋃ j ∈ s', A j)) = ⋃ j ∈ s', A j := by
      ext q
      exact Function.mem_support.trans setInd_ne_zero_iff
    rw [hsup_eq] at hmk_zero
    exact hinf i (hmk_zero.subset fun x hx ↦ Set.mem_biUnion hi' hx)
  have hle : ((e + 1 : ℕ) : Cardinal) ≤ Module.rank (ZMod 2) V :=
    Module.le_rank_iff.mpr ⟨w, hw_ind⟩
  rw [dimZ2_def, Cardinal.toENat_eq_natCast] at hdim
  have hle' : ((e + 1 : ℕ) : Cardinal) ≤ (e : Cardinal) := hdim ▸ hle
  have hnat : e + 1 ≤ e := Nat.cast_le.mp hle'
  omega

private lemma exists_pairwiseDisjoint_infinite_subsets (S : Set ℕ) (hS : S.Infinite)
    (n : ℕ) (hn : 0 < n) :
    ∃ I : Fin n → Set ℕ, (Pairwise fun a b ↦ Disjoint (I a) (I b)) ∧
      (∀ a, (I a).Infinite) ∧ (∀ a, I a ⊆ S) := by
  have hex (k : ℕ) : ∃ m ∈ S, k < m := hS.exists_gt k
  let seq : ℕ → ℕ := Nat.rec (hex 0).choose fun _ prev ↦ (hex prev).choose
  have hseq_mem (k : ℕ) : seq k ∈ S := by
    cases k with
    | zero => exact (hex 0).choose_spec.1
    | succ k => exact (hex (seq k)).choose_spec.1
  have hseq_lt (k : ℕ) : seq k < seq (k + 1) := (hex (seq k)).choose_spec.2
  have hseq_inj : Function.Injective seq := (strictMono_nat_of_lt_succ hseq_lt).injective
  let I : Fin n → Set ℕ := fun a ↦ Set.range fun k : ℕ ↦ seq (k * n + a.1)
  refine ⟨I, ?_, ?_, ?_⟩
  · intro a b hab
    rw [Set.disjoint_left]
    rintro _ ⟨k₁, rfl⟩ ⟨k₂, heq⟩
    have hidx := hseq_inj heq
    have hmod := congrArg (· % n) hidx
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at hmod
    exact hab (Fin.ext hmod.symm)
  · intro a
    refine Set.infinite_range_of_injective fun k₁ k₂ h ↦ ?_
    have hidx := hseq_inj h
    exact Nat.eq_of_mul_eq_mul_right hn (Nat.add_right_cancel hidx)
  · rintro a _ ⟨k, rfl⟩
    exact hseq_mem _

private lemma false_of_fg_infinite_biAlmostInvariant_partition
    {H : Type*} [Group H] [Group.FG H] [Infinite H] {m : ℕ} (hm : 3 ≤ m)
    (C : Fin m → Set H)
    (hdisj : Pairwise fun i j ↦ Disjoint (C i) (C j))
    (huniv : ⋃ i, C i = Set.univ)
    (hinf : ∀ i, (C i).Infinite)
    (hleft : ∀ (h : H) (i : Fin m), ((h • C i) ∆ C i).Finite)
    (hright : ∀ (h : H) (i : Fin m), (({ x : H | x * h⁻¹ ∈ C i }) ∆ C i).Finite) :
    False := by
  classical
  obtain ⟨S₀, hS₀_gen, hS₀_fin⟩ := Group.fg_iff.mp ‹Group.FG H›
  let S : Finset H := hS₀_fin.toFinset ∪ hS₀_fin.toFinset.image (·⁻¹)
  have hS_gen : Subgroup.closure (S : Set H) = ⊤ := by
    rw [eq_top_iff, ← hS₀_gen]
    exact Subgroup.closure_mono fun s hs ↦
      Finset.mem_coe.mpr (Finset.mem_union_left _ (hS₀_fin.mem_toFinset.mpr hs))
  have hS_symm : ∀ s ∈ S, s⁻¹ ∈ S := fun s hs ↦ by
    rcases Finset.mem_union.mp hs with hs0 | hs1
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs0)
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs1
      rw [inv_inv]
      exact Finset.mem_union_left _ ha
  let E₀ : Finset H :=
    insert 1 (S.biUnion fun s ↦ Finset.univ.biUnion fun j : Fin m ↦ (hleft s⁻¹ j).toFinset)
  have hE₀_one : (1 : H) ∈ E₀ := Finset.mem_insert_self _ _
  have hE₀_step (s : H) (hs : s ∈ S) (j : Fin m) (x : H) (hxnot : x ∉ E₀) :
      s * x ∈ C j ↔ x ∈ C j := by
    have hnot : x ∉ (s⁻¹ • C j) ∆ C j := fun hmem ↦ hxnot (Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
        (hleft s⁻¹ j).mem_toFinset.mpr hmem⟩⟩))
    have hiff : x ∈ s⁻¹ • C j ↔ x ∈ C j := by
      by_contra hne; apply hnot; rw [mem_symmDiff]; tauto
    simpa [Set.mem_smul_set_iff_inv_smul_mem] using hiff
  let E_bad_1 : Finset H :=
    E₀.biUnion fun q ↦ Finset.univ.biUnion fun j : Fin m ↦ (hleft q⁻¹ j).toFinset
  let E_bad : Finset H := E_bad_1 ∪ E_bad_1.image (·⁻¹)
  obtain ⟨n, hn⟩ := (Set.infinite_univ.sdiff E_bad.finite_toSet).nonempty
  have hn_not : n ∉ E_bad_1 := fun h ↦ hn.2 (Finset.mem_union_left _ h)
  have hninv_not : n⁻¹ ∉ E_bad_1 := fun h ↦
    hn.2 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨n⁻¹, h, inv_inv n⟩))
  have hpart (x : H) : ∃ j : Fin m, x ∈ C j :=
    Set.mem_iUnion.mp (huniv.symm ▸ Set.mem_univ x)
  obtain ⟨i₀, hi₀⟩ := hpart n
  obtain ⟨j₀, hj₀⟩ := hpart n⁻¹
  have hE₀_mul (d : H) (hd : d ∉ E_bad_1) (p₀ : Fin m) (hdp₀ : d ∈ C p₀) :
      ∀ q ∈ E₀, q * d ∈ C p₀ := by
    intro q hq
    have hnot : d ∉ (q⁻¹ • C p₀) ∆ C p₀ := fun hmem ↦ hd (Finset.mem_biUnion.mpr
      ⟨q, hq, Finset.mem_biUnion.mpr ⟨p₀, Finset.mem_univ p₀,
        (hleft q⁻¹ p₀).mem_toFinset.mpr hmem⟩⟩)
    have hiff : d ∈ q⁻¹ • C p₀ ↔ d ∈ C p₀ := by
      by_contra hne; apply hnot; rw [mem_symmDiff]; tauto
    simpa [Set.mem_smul_set_iff_inv_smul_mem] using hiff.mpr hdp₀
  have hE₀_n : ∀ q ∈ E₀, q * n ∈ C i₀ := hE₀_mul n hn_not i₀ hi₀
  have hE₀_ninv : ∀ q ∈ E₀, q * n⁻¹ ∈ C j₀ := hE₀_mul n⁻¹ hninv_not j₀ hj₀
  have hdisj_walk (k ℓ : Fin m) (hk : k ≠ i₀) (hℓ : ℓ ≠ j₀) :
      ∀ x : H, ¬ (x ∈ C k ∧ x * n⁻¹ ∈ C ℓ) := by
    intro x hx
    have hstep (s : H) (hs : s ∈ S) (y : H) (hy : y ∈ C k ∧ y * n⁻¹ ∈ C ℓ) :
        s * y ∈ C k ∧ (s * y) * n⁻¹ ∈ C ℓ := by
      have hy_not : y ∉ E₀ := fun h ↦
        Set.disjoint_left.mp (hdisj hℓ) hy.2 (hE₀_ninv y h)
      have hyninv_not : y * n⁻¹ ∉ E₀ := fun h ↦ by
        have hmem := hE₀_n (y * n⁻¹) h
        rw [mul_assoc, inv_mul_cancel, mul_one] at hmem
        exact Set.disjoint_left.mp (hdisj hk) hy.1 hmem
      refine ⟨(hE₀_step s hs k y hy_not).mpr hy.1, ?_⟩
      rw [mul_assoc]
      exact (hE₀_step s hs ℓ (y * n⁻¹) hyninv_not).mpr hy.2
    have hall : ∀ g ∈ Subgroup.closure (S : Set H), g * x ∈ C k ∧ (g * x) * n⁻¹ ∈ C ℓ := by
      intro g hg
      refine Subgroup.closure_induction_left
        (p := fun g _ ↦ g * x ∈ C k ∧ (g * x) * n⁻¹ ∈ C ℓ)
        (by simpa using hx) ?_ ?_ hg
      · intro s hs y _ hy; simpa [mul_assoc] using hstep s hs (y * x) hy
      · intro s hs y _ hy; simpa [mul_assoc] using hstep s⁻¹ (hS_symm s hs) (y * x) hy
    have h1 := hall x⁻¹ (hS_gen.symm ▸ Subgroup.mem_top x⁻¹)
    rw [inv_mul_cancel, one_mul] at h1
    have h1_mem := hE₀_ninv 1 hE₀_one
    rw [one_mul] at h1_mem
    exact Set.disjoint_left.mp (hdisj hℓ) h1.2 h1_mem
  have hCk_sub (k : Fin m) (hk : k ≠ i₀) : ∀ x ∈ C k, x * n⁻¹ ∈ C j₀ := by
    intro x hx
    obtain ⟨ℓ, hℓ⟩ := hpart (x * n⁻¹)
    by_contra hne
    exact hdisj_walk k ℓ hk (fun heq ↦ hne (heq ▸ hℓ)) x ⟨hx, hℓ⟩
  have hcard : ({i₀, j₀} : Finset (Fin m)).card < Fintype.card (Fin m) := by
    calc ({i₀, j₀} : Finset (Fin m)).card ≤ 2 := Finset.card_le_two
      _ < m := by omega
      _ = Fintype.card (Fin m) := (Fintype.card_fin m).symm
  obtain ⟨k₁, hk₁⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk₁
  have hk₁_diff : C k₁ ⊆ ({ x : H | x * n⁻¹ ∈ C k₁ }) ∆ C k₁ := fun x hx ↦ by
    have hxj : x * n⁻¹ ∈ C j₀ := hCk_sub k₁ hk₁.2.1 x hx
    exact Or.inr ⟨hx, fun h ↦ Set.disjoint_left.mp (hdisj hk₁.2.2) h hxj⟩
  exact hinf k₁ ((hright n k₁).subset hk₁_diff)

private lemma infinite_rightOrbit_inter_of_rightInv {G : Type*} [Group G]
    (K : Subgroup G) {Nbar : Type*} [Group Nbar]
    (ract : G ⧸ K → Nbar → G ⧸ K)
    (hact_one : ∀ q, ract q 1 = q)
    (hact_mul : ∀ q a b, ract q (a * b) = ract (ract q a) b)
    (hact_smul : ∀ (g : G) q a, g • ract q a = ract (g • q) a)
    (hact_inj : ∀ q, Injective (ract q))
    (M : Subgroup Nbar) [Infinite M]
    {e : ℕ} (hdim : dimZ2 (quotCosetFiniteRepresentation G K).invariants = e)
    (B : Set (G ⧸ K)) (hB_inf : B.Infinite)
    (hB_left : ∀ g : G, ((g • B) ∆ B).Finite)
    (hB_right : ∀ a : Nbar, ({ q : G ⧸ K | ract q a⁻¹ ∈ B } ∆ B).Finite) :
    (Set.range (fun a : M ↦ ract ((1 : G) : G ⧸ K) a) ∩ B).Infinite := by
  classical
  by_contra hnot
  rw [Set.not_infinite] at hnot
  let orb (q : G ⧸ K) : Set (G ⧸ K) := Set.range (fun a : M ↦ ract q a) ∩ B
  have horb_fin (q : G ⧸ K) : (orb q).Finite := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have hsub : orb (g • ((1 : G) : G ⧸ K)) ⊆
        (g • (Set.range (fun a : M ↦ ract ((1 : G) : G ⧸ K) a) ∩ B)) ∪ ((g • B) ∆ B) := by
      rintro x ⟨⟨a, rfl⟩, hxB⟩
      have hga : ract (g • ((1 : G) : G ⧸ K)) (a : Nbar) = g • ract ((1 : G) : G ⧸ K) a :=
        (hact_smul g _ _).symm
      dsimp only at hxB ⊢
      rw [hga] at hxB ⊢
      by_cases hmem : ract ((1 : G) : G ⧸ K) a ∈ B
      · exact Or.inl (Set.mem_smul_set.mpr ⟨_, ⟨⟨a, rfl⟩, hmem⟩, rfl⟩)
      · exact Or.inr (Or.inr ⟨hxB, fun hsm ↦
          hmem (by simpa using Set.mem_smul_set_iff_inv_smul_mem.mp hsm)⟩)
    have hqg : (g : G ⧸ K) = g • ((1 : G) : G ⧸ K) := by
      change (g : G ⧸ K) = ((g * 1 : G) : G ⧸ K)
      rw [mul_one]
    rw [hqg]
    exact ((hnot.image (g • ·)).union (hB_left g)).subset hsub
  have horb_eq (q : G ⧸ K) (a : M) : orb (ract q a) = orb q := by
    ext x
    simp only [orb, Set.mem_inter_iff, Set.mem_range]
    constructor
    · rintro ⟨⟨b, rfl⟩, hxB⟩
      exact ⟨⟨a * b, by rw [Subgroup.coe_mul, hact_mul]⟩, hxB⟩
    · rintro ⟨⟨b, rfl⟩, hxB⟩
      exact ⟨⟨a⁻¹ * b, by rw [Subgroup.coe_mul, Subgroup.coe_inv,
        ← hact_mul, mul_inv_cancel_left]⟩, hxB⟩
  let f : G ⧸ K → ℕ := fun q ↦ (orb q).ncard
  have hf_diff_fin (g : G) : ({ q ∈ B | f (g⁻¹ • q) ≠ f q }).Finite := by
    let E : Finset (G ⧸ K) := (hB_left g⁻¹).toFinset
    have hsub : { q ∈ B | f (g⁻¹ • q) ≠ f q } ⊆
        ⋃ y ∈ E, orb (g • y) := by
      intro q ⟨hqB, hne⟩
      have hne_set : g⁻¹ • orb q ≠ orb (g⁻¹ • q) := by
        intro heq
        apply hne
        change (orb (g⁻¹ • q)).ncard = (orb q).ncard
        rw [← heq, ← Set.image_smul, Set.ncard_image_of_injective _ (MulAction.injective g⁻¹)]
      have hex_symm : ∃ y, y ∈ (g⁻¹ • orb q) ∆ (orb (g⁻¹ • q)) := by
        by_contra hemp
        push Not at hemp
        apply hne_set
        ext y
        by_contra hiff
        exact hemp y (by rw [mem_symmDiff]; tauto)
      obtain ⟨y, hy⟩ := hex_symm
      have hy_range : ∃ a : M, ract (g⁻¹ • q) a = y := by
        rcases hy with ⟨h1, _⟩ | ⟨h1, _⟩
        · obtain ⟨_, ⟨⟨a, rfl⟩, _⟩, rfl⟩ := Set.mem_smul_set.mp h1
          exact ⟨a, (hact_smul g⁻¹ q a).symm⟩
        · exact h1.1
      have hy_diff : y ∈ (g⁻¹ • B) ∆ B := by
        rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · obtain ⟨z, ⟨hzr, hzB⟩, rfl⟩ := Set.mem_smul_set.mp h1
          have hzr' : g⁻¹ • z ∈ Set.range (fun a : M ↦ ract (g⁻¹ • q) a) := by
            obtain ⟨a, rfl⟩ := hzr
            exact ⟨a, (hact_smul g⁻¹ q a).symm⟩
          refine Or.inl ⟨Set.mem_smul_set.mpr ⟨z, hzB, rfl⟩, fun hmem ↦ h2 ⟨hzr', hmem⟩⟩
        · refine Or.inr ⟨h1.2, fun hmem ↦ h2 ?_⟩
          obtain ⟨w, hwB, hw_eq⟩ := Set.mem_smul_set.mp hmem
          obtain ⟨a, ha⟩ := h1.1
          have ha' : ract (g⁻¹ • q) (a : Nbar) = y := ha
          have hwr : w ∈ Set.range (fun a : M ↦ ract q a) :=
            ⟨a, MulAction.injective g⁻¹ (by dsimp only; rw [hact_smul g⁻¹ q a, ha', ← hw_eq])⟩
          exact Set.mem_smul_set.mpr ⟨w, ⟨hwr, hwB⟩, hw_eq⟩
      obtain ⟨a, ha⟩ := hy_range
      refine Set.mem_iUnion₂.mpr ⟨y, (hB_left g⁻¹).mem_toFinset.mpr hy_diff, ⟨a⁻¹, ?_⟩, hqB⟩
      dsimp only
      rw [Subgroup.coe_inv, ← ha, hact_smul g (g⁻¹ • q) a, smul_inv_smul, ← hact_mul,
        mul_inv_cancel]
      exact hact_one q
    exact (E.finite_toSet.biUnion fun y _ ↦ horb_fin (g • y)).subset hsub
  by_cases hrange_inf : (Set.range f ∩ Set.Ioi 0).Infinite
  · obtain ⟨I, hI_disj, hI_inf, hI_sub⟩ :=
      exists_pairwiseDisjoint_infinite_subsets _ hrange_inf (e + 1) (Nat.succ_pos e)
    let A : Fin (e + 1) → Set (G ⧸ K) := fun t ↦ { q ∈ B | f q ∈ I t }
    refine false_of_pairwiseDisjoint_infinite_invariants K hdim A ?_ ?_ ?_
    · intro a b hab
      rw [Set.disjoint_left]
      intro q hqa hqb
      exact Set.disjoint_left.mp (hI_disj hab) hqa.2 hqb.2
    · intro t
      by_contra hfin
      rw [Set.not_infinite] at hfin
      exact (hI_inf t) ((hfin.image f).subset fun c hc ↦ by
        obtain ⟨q, rfl⟩ := (hI_sub t hc).1
        have hpos : 0 < (orb q).ncard := (hI_sub t hc).2
        obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero hpos.ne'
        have hx_f : f x = f q := by
          obtain ⟨⟨a, rfl⟩, hxB⟩ := hx
          exact congrArg Set.ncard (horb_eq q a)
        exact ⟨x, ⟨hx.2, hx_f ▸ hc⟩, hx_f⟩)
    · intro g t
      have hsub : (g • A t) ∆ A t ⊆
          ((g • B) ∆ B) ∪ { q ∈ B | f (g⁻¹ • q) ≠ f q } := by
        intro q hq
        rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · obtain ⟨x, ⟨hxB, hxf⟩, rfl⟩ := Set.mem_smul_set.mp h1
          by_cases hqB : g • x ∈ B
          · refine Or.inr ⟨hqB, fun heq ↦ h2 ⟨hqB, ?_⟩⟩
            exact (by simpa using heq) ▸ hxf
          · exact Or.inl (Or.inl ⟨Set.mem_smul_set.mpr ⟨x, hxB, rfl⟩, hqB⟩)
        · by_cases hsm : g⁻¹ • q ∈ B
          · refine Or.inr ⟨h1.1, fun heq ↦ h2 (Set.mem_smul_set.mpr ⟨g⁻¹ • q,
              ⟨hsm, heq.symm ▸ h1.2⟩, smul_inv_smul g q⟩)⟩
          · exact Or.inl (Or.inr ⟨h1.1, fun hmem ↦ hsm (Set.mem_smul_set_iff_inv_smul_mem.mp hmem)⟩)
      exact ((hB_left g).union (hf_diff_fin g)).subset hsub
  · rw [Set.not_infinite] at hrange_inf
    let M_bd : ℕ := hrange_inf.toFinset.sup id
    have hf_le (q : G ⧸ K) : f q ≤ M_bd := by
      by_cases h0 : f q = 0
      · simp [h0]
      · exact Finset.le_sup (f := id)
          (hrange_inf.mem_toFinset.mpr ⟨⟨q, rfl⟩, Nat.pos_of_ne_zero h0⟩)
    let a_inj : ℕ ↪ M := Infinite.natEmbedding M
    let a : Fin (M_bd + 1) → M := fun i ↦ a_inj i.1
    have ha_fin : (⋃ i : Fin (M_bd + 1), { q : G ⧸ K | ract q (a i : Nbar)⁻¹ ∈ B } ∆ B).Finite :=
      Set.finite_iUnion fun i ↦ hB_right (a i)
    obtain ⟨q, hqB, hqnot⟩ := (hB_inf.sdiff ha_fin).nonempty
    have hmem (i : Fin (M_bd + 1)) : ract q (a i : Nbar)⁻¹ ∈ orb q := by
      refine ⟨⟨(a i)⁻¹, rfl⟩, ?_⟩
      by_contra hnot_mem
      exact hqnot (Set.mem_iUnion.mpr ⟨i, Or.inr ⟨hqB, hnot_mem⟩⟩)
    let φ : Fin (M_bd + 1) → orb q := fun i ↦ ⟨ract q (a i : Nbar)⁻¹, hmem i⟩
    have hφ_inj : Injective φ := fun i j hij ↦ by
      have h1 := hact_inj q (congrArg Subtype.val hij)
      exact Fin.ext (a_inj.injective (Subtype.ext (inv_injective h1)))
    have hcard_le : M_bd + 1 ≤ (orb q).ncard := by
      rw [Set.ncard_eq_toFinset_card _ (horb_fin q)]
      have := Fintype.card_le_of_injective
        (fun i : Fin (M_bd + 1) ↦ (⟨(φ i).1, (horb_fin q).mem_toFinset.mpr (φ i).2⟩ :
          (horb_fin q).toFinset))
        (fun i j h ↦ hφ_inj (Subtype.ext
          (congrArg (Subtype.val : (horb_fin q).toFinset → G ⧸ K) h)))
      simpa using this
    have hbad := hcard_le.trans (hf_le q)
    omega

private lemma false_of_countable_locallyFinite_normalizer {G : Type*} [Group G]
    (K : Subgroup G) {Nbar : Type*} [Group Nbar] [Countable Nbar] [Nonempty Nbar]
    (hLF : ∀ H : Subgroup Nbar, Group.FG H → Finite H)
    (ract : G ⧸ K → Nbar → G ⧸ K)
    (hact_mul : ∀ q a b, ract q (a * b) = ract (ract q a) b)
    (hact_smul : ∀ (g : G) q a, g • ract q a = ract (g • q) a)
    {e : ℕ} (hdim : dimZ2 (quotCosetFiniteRepresentation G K).invariants = e)
    (B₀ B₁ : Set (G ⧸ K)) (hdisj : Disjoint B₀ B₁) (hB₀_inf : B₀.Infinite)
    (hB₀_left : ∀ g : G, ((g • B₀) ∆ B₀).Finite)
    (hB₁_left : ∀ g : G, ((g • B₁) ∆ B₁).Finite)
    (hB₁_right : ∀ a : Nbar, ({ q : G ⧸ K | ract q a⁻¹ ∈ B₁ } ∆ B₁).Finite)
    (horb : ∀ q : G ⧸ K, (Set.range (ract q) ∩ B₁).Infinite) : False := by
  classical
  obtain ⟨seq, hseq⟩ := exists_surjective_nat Nbar
  let F : ℕ → Subgroup Nbar := fun r ↦ Subgroup.closure (seq '' Set.Iic r)
  have hF_fin (r : ℕ) : Finite (F r) :=
    hLF (F r) ((Group.fg_iff_subgroup_fg (F r)).mpr
      ((Subgroup.fg_iff (F r)).mpr ⟨_, rfl, (Set.finite_Iic r).image seq⟩))
  have hF_mono {r s : ℕ} (hrs : r ≤ s) : F r ≤ F s :=
    Subgroup.closure_mono (Set.image_mono (Set.Iic_subset_Iic.mpr hrs))
  have hF_cov (a : Nbar) : ∃ r : ℕ, a ∈ F r := by
    obtain ⟨r, rfl⟩ := hseq a
    exact ⟨r, Subgroup.subset_closure ⟨r, Set.mem_Iic.mpr le_rfl, rfl⟩⟩
  have hρ_ex (q : G ⧸ K) : ∃ r : ℕ, ∃ a ∈ F r, ract q a ∈ B₁ := by
    obtain ⟨_, ⟨a, rfl⟩, haB⟩ := (horb q).nonempty
    obtain ⟨r, hr⟩ := hF_cov a
    exact ⟨r, a, hr, haB⟩
  let ρ : G ⧸ K → ℕ := fun q ↦ Nat.find (hρ_ex q)
  have hρ_spec (q : G ⧸ K) : ∃ a ∈ F (ρ q), ract q a ∈ B₁ := Nat.find_spec (hρ_ex q)
  have hρ_min (q : G ⧸ K) {r : ℕ} (hr : r < ρ q) : ∀ a ∈ F r, ract q a ∉ B₁ :=
    fun a ha hB ↦ Nat.find_min (hρ_ex q) hr ⟨a, ha, hB⟩
  have hle_fin (R : ℕ) : ({ q ∈ B₀ | ρ q ≤ R }).Finite := by
    have : Finite (F R) := hF_fin R
    have hsub : { q ∈ B₀ | ρ q ≤ R } ⊆
        ⋃ a : F R, ({ q : G ⧸ K | ract q ((a : Nbar)⁻¹)⁻¹ ∈ B₁ } ∆ B₁) := by
      intro q ⟨hqB₀, hqR⟩
      obtain ⟨a, ha, haB₁⟩ := hρ_spec q
      refine Set.mem_iUnion.mpr ⟨⟨a, hF_mono hqR ha⟩, Or.inl ⟨?_, fun h ↦
        Set.disjoint_left.mp hdisj hqB₀ h⟩⟩
      simpa [inv_inv] using haB₁
    exact (Set.finite_iUnion fun a : F R ↦ hB₁_right (a : Nbar)⁻¹).subset hsub
  have hrange_inf : (ρ '' B₀).Infinite := by
    by_contra hfin
    rw [Set.not_infinite] at hfin
    let R : ℕ := hfin.toFinset.sup id
    exact hB₀_inf ((hle_fin R).subset fun q hq ↦
      ⟨hq, Finset.le_sup (f := id) (hfin.mem_toFinset.mpr ⟨q, hq, rfl⟩)⟩)
  have hdiff_fin (g : G) : ({ q ∈ B₀ | g • q ∈ B₀ ∧ ρ (g • q) ≠ ρ q }).Finite := by
    have hlt_fin (g' : G) : ({ q ∈ B₀ | g' • q ∈ B₀ ∧ ρ q < ρ (g' • q) }).Finite := by
      let E₁ : Finset (G ⧸ K) := ((hB₁_left g'⁻¹).inter_of_left B₁).toFinset
      have hw (z : E₁) : ∃ w : G ⧸ K,
          w ∈ Set.range (ract z.1) ∩ B₁ ∧ g' • w ∈ B₁ := by
        have hinf' := (horb z.1).sdiff (hB₁_left g'⁻¹)
        obtain ⟨w, hw1, hw2⟩ := hinf'.nonempty
        refine ⟨w, hw1, ?_⟩
        by_contra hnot
        exact hw2 (Or.inr ⟨hw1.2, fun hsm ↦
          hnot (by simpa using Set.mem_smul_set_iff_inv_smul_mem.mp hsm)⟩)
      let R_g : ℕ := E₁.attach.sup fun z ↦ (hF_cov ((hw z).choose_spec.1.1).choose).choose
      refine (hle_fin R_g).subset fun q ⟨hqB₀, hgqB₀, hlt⟩ ↦ ⟨hqB₀, ?_⟩
      by_contra hgt
      have hle : R_g ≤ ρ q := Nat.le_of_not_le hgt
      obtain ⟨a, ha, haB₁⟩ := hρ_spec q
      have hgz_not : g' • ract q a ∉ B₁ := by
        intro hmem
        rw [hact_smul] at hmem
        exact hρ_min (g' • q) hlt a ha hmem
      have hzE₁ : ract q a ∈ E₁ := by
        rw [Set.Finite.mem_toFinset]
        exact ⟨Or.inr ⟨haB₁, fun hmem ↦
          hgz_not (by simpa using Set.mem_smul_set_iff_inv_smul_mem.mp hmem)⟩, haB₁⟩
      let z : E₁ := ⟨ract q a, hzE₁⟩
      let m_z := ((hw z).choose_spec.1.1).choose
      have hm_spec : ract z.1 m_z = (hw z).choose := ((hw z).choose_spec.1.1).choose_spec
      have hm_R : m_z ∈ F (R_g) := hF_mono (Finset.le_sup (f := fun z : E₁ ↦
        (hF_cov ((hw z).choose_spec.1.1).choose).choose) (Finset.mem_attach E₁ z))
        (hF_cov m_z).choose_spec
      have ham : a * m_z ∈ F (ρ q) := Subgroup.mul_mem _ ha (hF_mono hle hm_R)
      have hbad : ract (g' • q) (a * m_z) ∈ B₁ := by
        rw [hact_mul, ← hact_smul, ← hact_smul]
        change g' • ract z.1 m_z ∈ B₁
        rw [hm_spec]
        exact (hw z).choose_spec.2
      exact hρ_min (g' • q) hlt (a * m_z) ham hbad
    have hsub : { q ∈ B₀ | g • q ∈ B₀ ∧ ρ (g • q) ≠ ρ q } ⊆
        { q ∈ B₀ | g • q ∈ B₀ ∧ ρ q < ρ (g • q) } ∪
          (g⁻¹ • { q ∈ B₀ | g⁻¹ • q ∈ B₀ ∧ ρ q < ρ (g⁻¹ • q) }) := by
      intro q ⟨hq, hgq, hne⟩
      rcases lt_or_gt_of_ne hne with h1 | h2
      · exact Or.inr (Set.mem_smul_set.mpr ⟨g • q, ⟨hgq, by simpa using hq,
          by simpa using h1⟩, inv_smul_smul g q⟩)
      · exact Or.inl ⟨hq, hgq, h2⟩
    exact ((hlt_fin g).union ((hlt_fin g⁻¹).image (g⁻¹ • ·))).subset hsub
  obtain ⟨I, hI_disj, hI_inf, hI_sub⟩ :=
    exists_pairwiseDisjoint_infinite_subsets _ hrange_inf (e + 1) (Nat.succ_pos e)
  let A : Fin (e + 1) → Set (G ⧸ K) := fun t ↦ { q ∈ B₀ | ρ q ∈ I t }
  refine false_of_pairwiseDisjoint_infinite_invariants K hdim A ?_ ?_ ?_
  · intro a b hab
    rw [Set.disjoint_left]
    intro q hqa hqb
    exact Set.disjoint_left.mp (hI_disj hab) hqa.2 hqb.2
  · intro t
    by_contra hfin
    rw [Set.not_infinite] at hfin
    exact (hI_inf t) ((hfin.image ρ).subset fun c hc ↦ by
      obtain ⟨q, hqB₀, rfl⟩ := hI_sub t hc
      exact ⟨q, ⟨hqB₀, hc⟩, rfl⟩)
  · intro g t
    have hsub : (g • A t) ∆ A t ⊆ ((g • B₀) ∆ B₀) ∪
        (g • { q ∈ B₀ | g • q ∈ B₀ ∧ ρ (g • q) ≠ ρ q }) := by
      intro q hq
      rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨x, ⟨hxB, hxI⟩, rfl⟩ := Set.mem_smul_set.mp h1
        by_cases hgxB : g • x ∈ B₀
        · refine Or.inr (Set.mem_smul_set.mpr ⟨x, ⟨hxB, hgxB, fun heq ↦
            h2 ⟨hgxB, heq ▸ hxI⟩⟩, rfl⟩)
        · exact Or.inl (Or.inl ⟨Set.mem_smul_set.mpr ⟨x, hxB, rfl⟩, hgxB⟩)
      · by_cases hsm : g⁻¹ • q ∈ B₀
        · refine Or.inr (Set.mem_smul_set.mpr ⟨g⁻¹ • q, ⟨hsm, by simpa using h1.1,
            fun heq ↦ h2 (Set.mem_smul_set.mpr ⟨g⁻¹ • q,
              ⟨hsm, by rw [smul_inv_smul] at heq; exact heq ▸ h1.2⟩,
              smul_inv_smul g q⟩)⟩, smul_inv_smul g q⟩)
        · exact Or.inl (Or.inr ⟨h1.1, fun hmem ↦ hsm (Set.mem_smul_set_iff_inv_smul_mem.mp hmem)⟩)
    exact ((hB₀_left g).union ((hdiff_fin g).image (g • ·))).subset hsub

/-- **Proposition 2.5 (6)** (Houghton, 1974, Theorem 3.7; Geoghegan, GTM 243, Theorem 13.5.21):
for arbitrary groups $K \le G$ with $[ N_G(K) : K ] = \infty$, $e(G, K) \in \{1, 2, \infty\}$. -/
theorem geomEndCount_mem_of_infiniteIndex_normalizer {G : Type*} [Group G]
    (K : Subgroup G)
    (hinf : ¬ (K.subgroupOf (Subgroup.normalizer (K : Set G))).FiniteIndex) :
    geomEndCount G K ∈ ({1, 2, ⊤} : Set ℕ∞) := by
  classical
  let N := Subgroup.normalizer (K : Set G)
  have hK_notFin : ¬ K.FiniteIndex := not_finiteIndex_of_not_finiteIndex_subgroupOf K N hinf
  have hne0 : geomEndCount G K ≠ 0 := fun h0 ↦
    hK_notFin ((geomEndCount_eq_zero_iff_finiteIndex K).mp h0)
  by_contra hnot
  obtain ⟨e, he, hdim⟩ := exists_nat_ge_three_of_dimZ2_not_mem hne0 hnot
  obtain ⟨hfinV, v, hv⟩ := finite_and_linearIndependent_of_dimZ2_eq_nat hdim
  have hinfQuot : Infinite (G ⧸ K) := by
    by_contra hnotInf
    have _ : Finite (G ⧸ K) := not_infinite_iff_finite.mp hnotInf
    exact hK_notFin Subgroup.finiteIndex_of_finite_quotient
  have hconst : setInd (Set.univ : Set (G ⧸ K)) ∉ cosetFiniteSubmodule G K := by
    rw [setInd_univ, mem_cosetFiniteSubmodule_iff]
    intro hfin
    have hsup : Function.support (fun _ : G ⧸ K ↦ (1 : ZMod 2)) = Set.univ := by
      ext q; simp
    rw [hsup] at hfin
    exact hinfQuot.not_finite (Set.finite_univ_iff.mp hfin)
  have hmono : ∀ X Y : Set (G ⧸ K), X ⊆ Y →
      setInd Y ∈ cosetFiniteSubmodule G K → setInd X ∈ cosetFiniteSubmodule G K := by
    intro X Y hXY hY
    rw [mem_cosetFiniteSubmodule_iff] at hY ⊢
    have hsup : ∀ Z : Set (G ⧸ K), Function.support (setInd Z) = Z := fun Z ↦ by
      ext q; exact Function.mem_support.trans setInd_ne_zero_iff
    rw [hsup] at hY ⊢
    exact hY.subset hXY
  obtain ⟨m, B, hm, hB_disj, hB_univ, hB_notMem, hB_inv⟩ :=
    exists_boolean_partition (cosetFiniteSubmodule G K) hmono hconst
      (quotCosetFiniteRepresentation G K) (fun _ _ ↦ rfl) he v hv
  have hB_inf (j : Fin m) : (B j).Infinite := by
    intro hfin
    apply hB_notMem j
    rw [mem_cosetFiniteSubmodule_iff]
    convert hfin using 1
    ext q; exact Function.mem_support.trans setInd_ne_zero_iff
  have hB_fin (g : G) (j : Fin m) : ((g • B j) ∆ B j).Finite := by
    have hinv := hB_inv j
    rw [Representation.mem_invariants] at hinv
    specialize hinv g
    change Submodule.Quotient.mk (cosetMulRepresentation G K g (setInd (B j))) =
      Submodule.Quotient.mk (setInd (B j)) at hinv
    have hsmul : cosetMulRepresentation G K g (setInd (B j)) = setInd (g • B j) := by
      ext q
      by_cases hq : q ∈ g • B j
      · rw [cosetMulRepresentation_apply, setInd_of_mem hq,
          setInd_of_mem (Set.mem_smul_set_iff_inv_smul_mem.mp hq)]
      · rw [cosetMulRepresentation_apply, setInd_of_notMem hq,
          setInd_of_notMem (fun h ↦ hq (Set.mem_smul_set_iff_inv_smul_mem.mpr h))]
    rw [hsmul, Submodule.Quotient.eq, setInd_sub_setInd, mem_cosetFiniteSubmodule_iff] at hinv
    convert hinv using 1
    ext q; exact (Function.mem_support.trans setInd_ne_zero_iff).symm
  let act := normalizerInvariantsAction K
  let _ : Finite (quotCosetFiniteRepresentation G K).invariants := hfinV
  have : Finite (Equiv.Perm (quotCosetFiniteRepresentation G K).invariants) := inferInstance
  have : Finite act.range := Subtype.finite
  let N₀ : Subgroup N := act.ker
  have : N₀.FiniteIndex := Subgroup.finiteIndex_ker act
  have hN₀_inf : ¬ ((K.subgroupOf N).subgroupOf N₀).FiniteIndex :=
    not_finiteIndex_subgroupOf_of_finiteIndex K N N₀ hinf
  let H_sub : Subgroup N₀ := (K.subgroupOf N).subgroupOf N₀
  have : H_sub.Normal := ⟨fun {x} hx y ↦ by
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf] at hx ⊢
    change ((y.1.1 : G) * (x.1.1 : G) * (y.1.1 : G)⁻¹) ∈ K
    have hyinv : (y.1.1 : G)⁻¹ ∈ N := (Subgroup.inv_mem _ y.1.2)
    simpa [mul_assoc] using (Subgroup.mem_normalizer_iff''.mp hyinv (x.1.1 : G)).mp hx⟩
  let Nbar := N₀ ⧸ H_sub
  have hNbar_inf : Infinite Nbar := by
    by_contra hfin
    have _ : Finite Nbar := not_infinite_iff_finite.mp hfin
    exact hN₀_inf Subgroup.finiteIndex_of_finite_quotient
  have : Infinite Nbar := hNbar_inf
  have : Infinite (⊤ : Subgroup Nbar) :=
    (Subgroup.topEquiv (G := Nbar)).toEquiv.infinite_iff.mpr hNbar_inf
  let ract : G ⧸ K → Nbar → G ⧸ K := fun q a ↦
    Quotient.liftOn a (fun x : N₀ ↦ rightMulCoset K x.1 q) fun x y hxy ↦ by
      change QuotientGroup.leftRel H_sub x y at hxy
      rw [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf] at hxy
      refine Quotient.inductionOn q fun g ↦ ?_
      rw [rightMulCoset_mk, rightMulCoset_mk, QuotientGroup.eq]
      change (g * (x.1 : G))⁻¹ * (g * (y.1 : G)) ∈ K
      simpa [mul_inv_rev, mul_assoc] using hxy
  have hact_one (q : G ⧸ K) : ract q 1 = q := rightMulCoset_one K q
  have hact_mul (q : G ⧸ K) (a b : Nbar) : ract q (a * b) = ract (ract q a) b :=
    Quotient.inductionOn₂ a b fun x y ↦ rightMulCoset_mul K x.1 y.1 q
  have hact_smul (g : G) (q : G ⧸ K) (a : Nbar) : g • ract q a = ract (g • q) a :=
    Quotient.inductionOn a fun x ↦ (rightMulCoset_smul K x.1 g q).symm
  have hact_inj (q : G ⧸ K) : Injective (ract q) := fun a b hab ↦
    Quotient.inductionOn₂ a b (fun x y hab ↦ Quotient.inductionOn q (fun g hab ↦ by
      rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf]
      have hk : (g * (x.1 : G))⁻¹ * (g * (y.1 : G)) ∈ K := QuotientGroup.eq.mp hab
      simpa [mul_inv_rev, mul_assoc] using hk) hab) hab
  have hact_mk (x : N₀) :
      ract ((1 : G) : G ⧸ K) (QuotientGroup.mk x) = ((x.1 : G) : G ⧸ K) := by
    change rightMulCoset K x.1 ((1 : G) : G ⧸ K) = _
    rw [rightMulCoset_mk, one_mul]
  have hB_right (a : Nbar) (j : Fin m) :
      ({ q : G ⧸ K | ract q a⁻¹ ∈ B j } ∆ B j).Finite := by
    refine Quotient.inductionOn a (fun x ↦ ?_)
    have hker : x.1⁻¹ ∈ act.ker := Subgroup.inv_mem _ x.2
    rw [MonoidHom.mem_ker] at hker
    have hfix := congrArg (fun p : Equiv.Perm (quotCosetFiniteRepresentation G K).invariants ↦
      (p ⟨Submodule.Quotient.mk (setInd (B j)), hB_inv j⟩).1) hker
    have hfix' : (Submodule.Quotient.mk (rightCosetMulMap K x.1⁻¹ (setInd (B j))) :
        (G ⧸ K → ZMod 2) ⧸ cosetFiniteSubmodule G K) =
        Submodule.Quotient.mk (setInd (B j)) := by
      rw [← normalizerInvariantsAction_apply_mk K x.1⁻¹ (setInd (B j)) (hB_inv j)]
      exact hfix
    have hrmul : rightCosetMulMap K x.1⁻¹ (setInd (B j)) =
        setInd { q : G ⧸ K | ract q (QuotientGroup.mk x)⁻¹ ∈ B j } := by
      ext q
      change setInd (B j) (rightMulCoset K x.1⁻¹ q) =
        setInd { q : G ⧸ K | ract q (QuotientGroup.mk x)⁻¹ ∈ B j } q
      have hr : ract q (QuotientGroup.mk x)⁻¹ = rightMulCoset K x.1⁻¹ q := rfl
      by_cases hq : ract q (QuotientGroup.mk x)⁻¹ ∈ B j
      · rw [← hr, setInd_of_mem hq,
          setInd_of_mem (A := { q : G ⧸ K | ract q (QuotientGroup.mk x)⁻¹ ∈ B j }) hq]
      · rw [← hr, setInd_of_notMem hq,
          setInd_of_notMem (A := { q : G ⧸ K | ract q (QuotientGroup.mk x)⁻¹ ∈ B j }) hq]
    rw [hrmul, Submodule.Quotient.eq, setInd_sub_setInd, mem_cosetFiniteSubmodule_iff] at hfix'
    convert hfix' using 1
    ext q; exact (Function.mem_support.trans setInd_ne_zero_iff).symm
  have hsmul_mk (x : N₀) (a : Nbar) :
      (x.1 : G) • ract ((1 : G) : G ⧸ K) a =
        ract ((1 : G) : G ⧸ K) (QuotientGroup.mk x * a) :=
    Quotient.inductionOn a fun y ↦ by
      rw [hact_mk y, ← QuotientGroup.mk_mul, hact_mk (x * y)]
      rfl
  have h01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)
  by_cases hunc : ¬ Countable Nbar
  · let q₀ : G ⧸ K := ((1 : G) : G ⧸ K)
    let B₀ : Set (G ⧸ K) := B ⟨0, by omega⟩
    let C₀ : Set Nbar := { a : Nbar | ract q₀ a ∈ B₀ }
    have hC₀_inf : C₀.Infinite := by
      have h := infinite_rightOrbit_inter_of_rightInv K ract hact_one hact_mul hact_smul hact_inj
        (⊤ : Subgroup Nbar) hdim B₀ (hB_inf ⟨0, by omega⟩)
        (fun g ↦ hB_fin g ⟨0, by omega⟩) (fun a ↦ hB_right a ⟨0, by omega⟩)
      by_contra hfin
      rw [Set.not_infinite] at hfin
      exact h ((hfin.image (fun a : Nbar ↦ ract q₀ a)).subset fun q hq ↦ by
        obtain ⟨⟨a, rfl⟩, haB⟩ := hq
        exact ⟨a.1, haB, rfl⟩)
    have hC₀c_inf : C₀ᶜ.Infinite := by
      have h := infinite_rightOrbit_inter_of_rightInv K ract hact_one hact_mul hact_smul hact_inj
        (⊤ : Subgroup Nbar) hdim (B ⟨1, by omega⟩) (hB_inf ⟨1, by omega⟩)
        (fun g ↦ hB_fin g ⟨1, by omega⟩) (fun a ↦ hB_right a ⟨1, by omega⟩)
      by_contra hfin
      rw [Set.not_infinite] at hfin
      have hsub : Set.range (fun a : (⊤ : Subgroup Nbar) ↦ ract q₀ a) ∩ B ⟨1, by omega⟩ ⊆
          (fun a : Nbar ↦ ract q₀ a) '' C₀ᶜ := by
        rintro _ ⟨⟨a, rfl⟩, haB₁⟩
        exact ⟨a.1, fun haB₀ ↦ Set.disjoint_left.mp (hB_disj h01) haB₀ haB₁, rfl⟩
      exact h ((hfin.image (fun a : Nbar ↦ ract q₀ a)).subset hsub)
    have hunc_set (S : Set Nbar) (hS_inf : S.Infinite)
        (hS_left : ∀ x : N₀, (((x.1 : G) • (ract q₀ '' S)) ∆ (ract q₀ '' S)).Finite) :
        ¬ S.Countable := by
      intro hSc
      have hmul_c : (Set.image2 (· * ·⁻¹) S S).Countable := by
        rw [← Set.image_prod]
        exact (hSc.prod hSc).image fun p : Nbar × Nbar ↦ p.1 * p.2⁻¹
      have hne_u : (Set.univ \ Set.image2 (· * ·⁻¹) S S).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
        exact hunc (Set.countable_univ_iff.mp (hmul_c.mono hemp))
      obtain ⟨a, -, ha⟩ := hne_u
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
      have hdisj_tr : Disjoint ((x.1 : G) • (ract q₀ '' S)) (ract q₀ '' S) := by
        rw [Set.disjoint_left]
        rintro _ ⟨_, ⟨b, hbS, rfl⟩, rfl⟩ ⟨c, hcS, heq⟩
        have heq' : ract q₀ (QuotientGroup.mk x * b) = ract q₀ c := by
          rw [← hsmul_mk x b]
          exact heq.symm
        have hmul : QuotientGroup.mk x * b = c := hact_inj q₀ heq'
        exact ha ⟨c, hcS, b, hbS, by rw [← hmul]; group⟩
      have hinf_tr : ((x.1 : G) • (ract q₀ '' S)).Infinite :=
        (hS_inf.image (hact_inj q₀).injOn).image (MulAction.injective (x.1 : G)).injOn
      exact hinf_tr ((hS_left x).subset fun z hz ↦
        Or.inl ⟨hz, fun h ↦ Set.disjoint_left.mp hdisj_tr hz h⟩)
    have hpull_left (T : Set (G ⧸ K)) (hT_fin : ∀ g : G, ((g • T) ∆ T).Finite) (x : N₀) :
        (((x.1 : G) • (ract q₀ '' { a : Nbar | ract q₀ a ∈ T })) ∆
          (ract q₀ '' { a : Nbar | ract q₀ a ∈ T })).Finite := by
      refine (hT_fin (x.1 : G)).subset fun q hq ↦ ?_
      rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨_, ⟨a, haT, rfl⟩, rfl⟩ := Set.mem_smul_set.mp h1
        refine Or.inl ⟨Set.mem_smul_set.mpr ⟨ract q₀ a, haT, rfl⟩, fun hqT ↦ h2 ?_⟩
        refine ⟨QuotientGroup.mk x * a, ?_, (hsmul_mk x a).symm⟩
        change ract q₀ (QuotientGroup.mk x * a) ∈ T
        rwa [← hsmul_mk x a]
      · obtain ⟨a, haT, rfl⟩ := h1
        refine Or.inr ⟨haT, fun hmem ↦ h2 ?_⟩
        obtain ⟨w, hwT, hw⟩ := Set.mem_smul_set.mp hmem
        have hwinv : w = ((x⁻¹).1 : G) • ract q₀ a := by
          change w = (x.1 : G)⁻¹ • ract q₀ a
          rw [← hw, inv_smul_smul]
        have hwinv' : w = ract q₀ (QuotientGroup.mk x⁻¹ * a) := by
          rw [hwinv]
          exact hsmul_mk x⁻¹ a
        refine Set.mem_smul_set.mpr ⟨w, ⟨QuotientGroup.mk x⁻¹ * a, ?_, hwinv'.symm⟩, hw⟩
        change ract q₀ (QuotientGroup.mk x⁻¹ * a) ∈ T
        rwa [← hwinv']
    have hC₀_unc : ¬ C₀.Countable :=
      hunc_set C₀ hC₀_inf (hpull_left B₀ fun g ↦ hB_fin g ⟨0, by omega⟩)
    have hC₀c_unc : ¬ C₀ᶜ.Countable := by
      refine hunc_set C₀ᶜ hC₀c_inf (hpull_left B₀ᶜ fun g ↦ ?_)
      have heq : (g • B₀ᶜ) ∆ B₀ᶜ = (g • B₀) ∆ B₀ := by
        ext q
        simp only [mem_symmDiff, Set.mem_smul_set_iff_inv_smul_mem, Set.mem_compl_iff]
        tauto
      rw [heq]
      exact hB_fin g ⟨0, by omega⟩
    let ι : ℕ ↪ Nbar := Infinite.natEmbedding Nbar
    let S_bad : ℕ → Set Nbar :=
      fun r ↦ { a : Nbar | ract q₀ (a * ι r) ∈ B₀ ↔ ract q₀ a ∉ B₀ }
    have hS_fin (r : ℕ) : (S_bad r).Finite := by
      refine ((hB_right (ι r)⁻¹ ⟨0, by omega⟩).preimage (hact_inj q₀).injOn).subset ?_
      intro a ha
      change ract q₀ (a * ι r) ∈ B₀ ↔ ract q₀ a ∉ B₀ at ha
      rw [hact_mul q₀ a (ι r)] at ha
      change ract q₀ a ∈ { q : G ⧸ K | ract q (ι r)⁻¹⁻¹ ∈ B₀ } ∆ B₀
      rw [inv_inv, mem_symmDiff, Set.mem_ofPred_eq]
      tauto
    let E_bad : Set Nbar := ⋃ r : ℕ, S_bad r
    have hE_c : E_bad.Countable := Set.countable_iUnion fun r ↦ (hS_fin r).countable
    have hex_good (S : Set Nbar) (hS_unc : ¬ S.Countable) : ∃ a ∈ S, a ∉ E_bad := by
      by_contra hnone
      push Not at hnone
      exact hS_unc (hE_c.mono hnone)
    obtain ⟨a, haC₀, ha_good⟩ := hex_good C₀ hC₀_unc
    obtain ⟨b, hbC₀c, hb_good⟩ := hex_good C₀ᶜ hC₀c_unc
    obtain ⟨xa, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨xb, rfl⟩ := QuotientGroup.mk_surjective b
    let g : G := (xb.1 : G) * ((xa⁻¹).1 : G)
    have h_step (r : ℕ) :
        ract q₀ (QuotientGroup.mk xb * ι r) = g • ract q₀ (QuotientGroup.mk xa * ι r) := by
      dsimp only [g]
      rw [mul_smul, hsmul_mk xa⁻¹ (QuotientGroup.mk xa * ι r), QuotientGroup.mk_inv,
        ← mul_assoc, inv_mul_cancel, one_mul, hsmul_mk xb (ι r)]
    have h_in (r : ℕ) : ract q₀ (QuotientGroup.mk xb * ι r) ∈ (g • B₀) ∆ B₀ := by
      have ha_in : ract q₀ (QuotientGroup.mk xa * ι r) ∈ B₀ := by
        have hnot : QuotientGroup.mk xa ∉ S_bad r :=
          fun h ↦ ha_good (Set.mem_iUnion.mpr ⟨r, h⟩)
        change ¬ (ract q₀ (QuotientGroup.mk xa * ι r) ∈ B₀ ↔
          ract q₀ (QuotientGroup.mk xa) ∉ B₀) at hnot
        have ha₀ : ract q₀ (QuotientGroup.mk xa) ∈ B₀ := haC₀
        tauto
      have hb_out : ract q₀ (QuotientGroup.mk xb * ι r) ∉ B₀ := by
        have hnot : QuotientGroup.mk xb ∉ S_bad r :=
          fun h ↦ hb_good (Set.mem_iUnion.mpr ⟨r, h⟩)
        change ¬ (ract q₀ (QuotientGroup.mk xb * ι r) ∈ B₀ ↔
          ract q₀ (QuotientGroup.mk xb) ∉ B₀) at hnot
        have hb₀ : ract q₀ (QuotientGroup.mk xb) ∉ B₀ := hbC₀c
        tauto
      exact Or.inl ⟨Set.mem_smul_set.mpr ⟨_, ha_in, (h_step r).symm⟩, hb_out⟩
    have hinj_r : Injective fun r : ℕ ↦ ract q₀ (QuotientGroup.mk xb * ι r) := by
      intro r₁ r₂ heq
      exact ι.injective (mul_left_cancel (hact_inj q₀ heq))
    have hrange_inf : (Set.range fun r : ℕ ↦ ract q₀ (QuotientGroup.mk xb * ι r)).Infinite :=
      Set.infinite_range_of_injective hinj_r
    exact hrange_inf ((hB_fin g ⟨0, by omega⟩).subset (by rintro _ ⟨r, rfl⟩; exact h_in r))
  · push Not at hunc
    have : Countable Nbar := hunc
    by_cases hfg : ∃ H : Subgroup Nbar, Group.FG H ∧ Infinite H
    · obtain ⟨H, hH_fg, hH_inf⟩ := hfg
      have : Group.FG H := hH_fg
      have : Infinite H := hH_inf
      have horb_inf (j : Fin m) :
          (Set.range (fun a : H ↦ ract ((1 : G) : G ⧸ K) a) ∩ B j).Infinite :=
        infinite_rightOrbit_inter_of_rightInv K ract hact_one hact_mul hact_smul hact_inj H hdim
          (B j) (hB_inf j) (fun g ↦ hB_fin g j) (fun a ↦ hB_right a j)
      let C : Fin m → Set H := fun j ↦ { h : H | ract ((1 : G) : G ⧸ K) (h : Nbar) ∈ B j }
      refine false_of_fg_infinite_biAlmostInvariant_partition hm C ?_ ?_ ?_ ?_ ?_
      · intro i j hij
        rw [Set.disjoint_left]
        intro h hi hj
        exact Set.disjoint_left.mp (hB_disj hij) hi hj
      · refine Set.eq_univ_iff_forall.mpr fun h ↦ ?_
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp
          (hB_univ.symm ▸ Set.mem_univ (ract ((1 : G) : G ⧸ K) (h : Nbar)))
        exact Set.mem_iUnion.mpr ⟨j, hj⟩
      · intro j
        by_contra hfin
        rw [Set.not_infinite] at hfin
        exact (horb_inf j) ((hfin.image (fun h : H ↦ ract ((1 : G) : G ⧸ K) h)).subset
          (by rintro _ ⟨⟨h, rfl⟩, hB⟩; exact ⟨h, hB, rfl⟩))
      · intro h₀ j
        obtain ⟨x₀, hx₀⟩ := QuotientGroup.mk_surjective (h₀ : Nbar)
        have hact_sm (h : H) : ract ((1 : G) : G ⧸ K) ((h₀⁻¹ * h : H) : Nbar) =
            (x₀.1 : G)⁻¹ • ract ((1 : G) : G ⧸ K) (h : Nbar) := by
          obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (h : Nbar)
          have heq : ((h₀⁻¹ * h : H) : Nbar) = QuotientGroup.mk (x₀⁻¹ * y) := by
            simp only [Subgroup.coe_mul, Subgroup.coe_inv, ← hx₀, ← hy, QuotientGroup.mk_mul,
              QuotientGroup.mk_inv]
          rw [heq, hact_mk (x₀⁻¹ * y), ← hy, hact_mk y]
          change (((x₀.1 : G)⁻¹ * (y.1 : G) : G) : G ⧸ K) =
            ((x₀.1 : G)⁻¹ • ((y.1 : G) : G ⧸ K))
          rfl
        have hinj : Injective (fun h : H ↦ ract ((1 : G) : G ⧸ K) (h : Nbar)) := fun a b hab ↦
          Subtype.ext (hact_inj ((1 : G) : G ⧸ K) hab)
        refine ((hB_fin (x₀.1 : G) j).preimage hinj.injOn).subset fun h hh ↦ ?_
        rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · obtain ⟨h', hh', heq⟩ := Set.mem_smul_set.mp h1
          have hh_eq : h' = h₀⁻¹ * h := by rw [← heq, smul_eq_mul, inv_mul_cancel_left]
          rw [hh_eq] at hh'
          change ract ((1 : G) : G ⧸ K) ((h₀⁻¹ * h : H) : Nbar) ∈ B j at hh'
          rw [hact_sm h] at hh'
          exact Or.inl ⟨Set.mem_smul_set_iff_inv_smul_mem.mpr hh', h2⟩
        · refine Or.inr ⟨h1, fun hmem ↦ h2 ?_⟩
          refine Set.mem_smul_set.mpr ⟨h₀⁻¹ * h, ?_, by simp [smul_eq_mul]⟩
          change ract ((1 : G) : G ⧸ K) ((h₀⁻¹ * h : H) : Nbar) ∈ B j
          rw [hact_sm h]
          exact Set.mem_smul_set_iff_inv_smul_mem.mp hmem
      · intro h₀ j
        have hinj : Injective (fun h : H ↦ ract ((1 : G) : G ⧸ K) (h : Nbar)) := fun a b hab ↦
          Subtype.ext (hact_inj ((1 : G) : G ⧸ K) hab)
        refine ((hB_right (h₀ : Nbar) j).preimage hinj.injOn).subset fun h hh ↦ ?_
        rw [Set.mem_preimage, mem_symmDiff]
        rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨by simpa [C, Subgroup.coe_mul, Subgroup.coe_inv, hact_mul] using h1, h2⟩
        · exact Or.inr ⟨h1, by simpa [C, Subgroup.coe_mul, Subgroup.coe_inv, hact_mul] using h2⟩
    · push Not at hfg
      have horb_all (q : G ⧸ K) :
          (Set.range (ract q) ∩ B ⟨1, by omega⟩).Infinite := by
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
        have h0 := infinite_rightOrbit_inter_of_rightInv K ract hact_one hact_mul hact_smul
          hact_inj (⊤ : Subgroup Nbar) hdim (B ⟨1, by omega⟩) (hB_inf ⟨1, by omega⟩)
          (fun g' ↦ hB_fin g' ⟨1, by omega⟩) (fun a ↦ hB_right a ⟨1, by omega⟩)
        have hqg : (g : G ⧸ K) = g • ((1 : G) : G ⧸ K) := by
          change (g : G ⧸ K) = ((g * 1 : G) : G ⧸ K)
          rw [mul_one]
        have hsub : ((fun x : G ⧸ K ↦ g • x) '' (Set.range (fun a : (⊤ : Subgroup Nbar) ↦
            ract ((1 : G) : G ⧸ K) a) ∩ B ⟨1, by omega⟩)) \
            ((g • B ⟨1, by omega⟩) ∆ B ⟨1, by omega⟩) ⊆
            Set.range (ract (g : G ⧸ K)) ∩ B ⟨1, by omega⟩ := by
          rintro x ⟨⟨y, ⟨⟨a, rfl⟩, hyB⟩, rfl⟩, hnot_diff⟩
          refine ⟨⟨a.1, ?_⟩, ?_⟩
          · rw [hqg]
            exact (hact_smul g ((1 : G) : G ⧸ K) a).symm
          · by_contra hnotB
            exact hnot_diff (Or.inl ⟨Set.mem_smul_set.mpr ⟨_, hyB, rfl⟩, hnotB⟩)
        exact ((h0.image (MulAction.injective g).injOn).sdiff
          (hB_fin g ⟨1, by omega⟩)).mono hsub
      exact false_of_countable_locallyFinite_normalizer K hfg ract hact_mul hact_smul
        hdim (B ⟨0, by omega⟩) (B ⟨1, by omega⟩) (hB_disj h01)
        (hB_inf ⟨0, by omega⟩) (fun g ↦ hB_fin g ⟨0, by omega⟩)
        (fun g ↦ hB_fin g ⟨1, by omega⟩) (fun a ↦ hB_right a ⟨1, by omega⟩) horb_all

end NormalizerDichotomy

end Papers.arxiv_1711_02251

end
