module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anjan Kumar Bhuniya, Kalyan Hansda, "On
   completely regular and Clifford ordered semigroups", arXiv:1701.01282,
   https://arxiv.org/abs/1701.01282. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1701_01282.GroupLike
public import Papers.arxiv_1701_01282.CompletelyRegularStructure

/-!
# Clifford Ordered Semigroups

This module formalizes Section 5.1 ("Clifford ordered semigroups") of Bhuniya and Hansda,
*On completely regular and Clifford ordered semigroups* (`arXiv:1701.01282v1`):

- Every group-like ordered semigroup is Clifford
  (`isCliffordOrderedSemigroup_of_isGroupLikeOrderedSemigroup`).
- **Theorem 5.2** (`thm_5_2`, `greenL_eq_greenR_of_isClifford`,
  `greenL_iff_greenR_of_isClifford`, `downClosure_mul_eq_of_isClifford`): Equivalent
  characterizations of Clifford ordered semigroups among regular ordered semigroups via
  $\mathcal{L} = \mathcal{R}$ and $(a S] = (S a]$ (for all $a \in S$ or all $e \in E_\leq(S)$).
- **Theorem 5.3** (`thm_5_3`): A regular ordered semigroup is Clifford if and only if it is
  $\mathcal{H}$-commutative.
- Every Clifford ordered semigroup is completely regular
  (`isCompletelyRegularOrderedSemigroup_of_isCliffordOrderedSemigroup`), while the converse fails
  in general (`exists_completelyRegular_not_isClifford`).
- **Theorem 5.4** (`thm_5_4`): An ordered semigroup is Clifford if and only if it is completely
  regular and $e S f \subseteq (f S e]$ for all $e, f \in E_\leq(S)$.
- **Theorem 5.5** (`thm_5_5`): An ordered semigroup is Clifford if and only if it is both
  completely regular and inverse.
- **Theorem 5.6** (`greenJ_iff_greenH_of_isClifford`, `greenJ_eq_greenH_of_isClifford`,
  `thm_5_6`): An ordered semigroup is Clifford if and only if it is a complete semilattice of
  group-like ordered semigroups.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1701_01282

open PaperLib PaperLib.OrderedSemigroup

section CliffordCharacterizations

variable {S : Type*} [Semigroup S] [PartialOrder S] [MulLeftMono S] [MulRightMono S]

/-- Every group-like ordered semigroup is a Clifford ordered semigroup. -/
theorem isCliffordOrderedSemigroup_of_isGroupLikeOrderedSemigroup
    [IsGroupLikeOrderedSemigroup S] :
    IsCliffordOrderedSemigroup S := by
  refine
    { toIsRegularOrderedSemigroup :=
        isRegularOrderedSemigroup_of_isGroupLikeOrderedSemigroup S
      clifford := fun a e _ ↦ ?_ }
  obtain ⟨t, _, hta, _⟩ := IsGroupLikeOrderedSemigroup.exists_le_mul (a * e) a
  obtain ⟨_, u, _, htu⟩ := IsGroupLikeOrderedSemigroup.exists_le_mul t e
  obtain ⟨s, _, hse, _⟩ := IsGroupLikeOrderedSemigroup.exists_le_mul (e * a) e
  obtain ⟨_, v, _, hsv⟩ := IsGroupLikeOrderedSemigroup.exists_le_mul s a
  refine ⟨u, v, ?_, ?_⟩
  · calc
      a * e ≤ t * a := hta
      _ ≤ (e * u) * a := mul_le_mul_left htu a
  · calc
      e * a ≤ s * e := hse
      _ ≤ (a * v) * e := mul_le_mul_left hsv e

private theorem exists_le_mul_right_of_le_mul_left [IsCliffordOrderedSemigroup S]
    {a b x : S} (hax : a ≤ x * b) :
    ∃ y : S, a ≤ b * y := by
  obtain ⟨w, hbw⟩ := IsRegularOrderedSemigroup.orderedRegular b
  have hbw_idem : b * w ∈ orderedIdempotents S :=
    mul_mem_orderedIdempotents_of_le_mul_mul hbw
  obtain ⟨u, _, hu, _⟩ := IsCliffordOrderedSemigroup.clifford x (b * w) hbw_idem
  refine ⟨w * u * x * b, ?_⟩
  calc
    a ≤ x * b := hax
    _ ≤ x * (b * w * b) := mul_le_mul_right hbw x
    _ = (x * (b * w)) * b := by simp only [mul_assoc]
    _ ≤ ((b * w) * u * x) * b := mul_le_mul_left hu b
    _ = b * (w * u * x * b) := by simp only [mul_assoc]

private theorem exists_le_mul_left_of_le_mul_right [IsCliffordOrderedSemigroup S]
    {a b x : S} (hax : a ≤ b * x) :
    ∃ y : S, a ≤ y * b := by
  obtain ⟨w, hbw⟩ := IsRegularOrderedSemigroup.orderedRegular b
  have hwb_idem : w * b ∈ orderedIdempotents S :=
    mul_mem_orderedIdempotents_right_of_le_mul_mul hbw
  obtain ⟨_, v, _, hv⟩ := IsCliffordOrderedSemigroup.clifford x (w * b) hwb_idem
  refine ⟨b * x * v * w, ?_⟩
  calc
    a ≤ b * x := hax
    _ ≤ (b * w * b) * x := mul_le_mul_left hbw x
    _ = b * ((w * b) * x) := by simp only [mul_assoc]
    _ ≤ b * (x * v * (w * b)) := mul_le_mul_right hv b
    _ = (b * x * v * w) * b := by simp only [mul_assoc]

/-- **Theorem 5.2**: In a regular ordered semigroup $S$, the following conditions are equivalent:
1. $S$ is a Clifford ordered semigroup;
2. Green's relations $\mathcal{L}$ and $\mathcal{R}$ coincide ($\mathcal{L} = \mathcal{R}$);
3. $(a S] = (S a]$ for every $a \in S$;
4. $(e S] = (S e]$ for every ordered idempotent $e \in E_\leq(S)$. -/
theorem thm_5_2 [IsRegularOrderedSemigroup S] :
    List.TFAE
      [ IsCliffordOrderedSemigroup S,
        greenL (S := S) = greenR (S := S),
        ∀ a : S,
          downClosure {z : S | ∃ s : S, z = a * s} =
            downClosure {z : S | ∃ s : S, z = s * a},
        ∀ e ∈ orderedIdempotents S,
          downClosure {z : S | ∃ s : S, z = e * s} =
            downClosure {z : S | ∃ s : S, z = s * e} ] := by
  tfae_have 1 → 2 := by
    intro hC
    funext a b
    apply propext
    rw [greenL_iff_exists_le, greenR_iff_exists_le]
    constructor
    · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
      exact ⟨exists_le_mul_right_of_le_mul_left hx, exists_le_mul_right_of_le_mul_left hy⟩
    · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
      exact ⟨exists_le_mul_left_of_le_mul_right hx, exists_le_mul_left_of_le_mul_right hy⟩
  tfae_have 2 → 3 := by
    intro hLR a
    ext b
    simp only [mem_downClosure_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨s, rfl⟩, hbs⟩
      obtain ⟨t, ht⟩ := IsRegularOrderedSemigroup.orderedRegular (a * s)
      let x₁ : S := a * s * t * a * s * t * a
      have has_le : a * s ≤ x₁ * s := by
        calc
          a * s ≤ (a * s) * t * (a * s) := ht
          _ ≤ ((a * s) * t * (a * s)) * t * (a * s) :=
            mul_le_mul_left (mul_le_mul_left ht t) (a * s)
          _ = x₁ * s := by simp only [x₁, mul_assoc]
      have hR : greenR (a * s) x₁ := by
        rw [greenR_iff_exists_le]
        refine ⟨⟨s, has_le⟩, ⟨t * a * s * t * a, ?_⟩⟩
        simp only [x₁, mul_assoc, le_rfl]
      have hL : greenL (a * s) x₁ := by
        rw [hLR]
        exact hR
      obtain ⟨⟨z, hz⟩, _⟩ := (greenL_iff_exists_le (a * s) x₁).mp hL
      refine ⟨(z * a * s * t * a * s * t) * a, ⟨z * a * s * t * a * s * t, rfl⟩, ?_⟩
      calc
        b ≤ a * s := hbs
        _ ≤ z * x₁ := hz
        _ = (z * a * s * t * a * s * t) * a := by simp only [x₁, mul_assoc]
    · rintro ⟨_, ⟨s, rfl⟩, hbs⟩
      obtain ⟨t, ht⟩ := IsRegularOrderedSemigroup.orderedRegular (s * a)
      let x₂ : S := a * t * s * a * t * s * a
      have hsa_le : s * a ≤ s * x₂ := by
        calc
          s * a ≤ (s * a) * t * (s * a) := ht
          _ ≤ (s * a) * t * ((s * a) * t * (s * a)) := mul_le_mul_right ht ((s * a) * t)
          _ = s * x₂ := by simp only [x₂, mul_assoc]
      have hL : greenL (s * a) x₂ := by
        rw [greenL_iff_exists_le]
        refine ⟨⟨s, hsa_le⟩, ⟨a * t * s * a * t, ?_⟩⟩
        simp only [x₂, mul_assoc, le_rfl]
      have hR : greenR (s * a) x₂ := by
        rw [← hLR]
        exact hL
      obtain ⟨⟨z, hz⟩, _⟩ := (greenR_iff_exists_le (s * a) x₂).mp hR
      refine ⟨a * (t * s * a * t * s * a * z), ⟨t * s * a * t * s * a * z, rfl⟩, ?_⟩
      calc
        b ≤ s * a := hbs
        _ ≤ x₂ * z := hz
        _ = a * (t * s * a * t * s * a * z) := by simp only [x₂, mul_assoc]
  tfae_have 3 → 4 := fun h e _ ↦ h e
  tfae_have 4 → 3 := by
    intro h4 a
    obtain ⟨x, hx⟩ := IsRegularOrderedSemigroup.orderedRegular a
    have hxa_idem : x * a ∈ orderedIdempotents S :=
      mul_mem_orderedIdempotents_right_of_le_mul_mul hx
    have hax_idem : a * x ∈ orderedIdempotents S :=
      mul_mem_orderedIdempotents_of_le_mul_mul hx
    ext z
    simp only [mem_downClosure_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, hzt⟩
      have hmem : (x * a) * t ∈ downClosure {w : S | ∃ s : S, w = (x * a) * s} :=
        ⟨(x * a) * t, ⟨t, rfl⟩, le_rfl⟩
      rw [h4 (x * a) hxa_idem] at hmem
      rcases hmem with ⟨_, ⟨s, rfl⟩, hs⟩
      refine ⟨(a * s * x) * a, ⟨a * s * x, rfl⟩, ?_⟩
      calc
        z ≤ a * t := hzt
        _ ≤ (a * x * a) * t := mul_le_mul_left hx t
        _ = a * ((x * a) * t) := by simp only [mul_assoc]
        _ ≤ a * (s * (x * a)) := mul_le_mul_right hs a
        _ = (a * s * x) * a := by simp only [mul_assoc]
    · rintro ⟨_, ⟨t, rfl⟩, hzt⟩
      have hmem : t * (a * x) ∈ downClosure {w : S | ∃ s : S, w = s * (a * x)} :=
        ⟨t * (a * x), ⟨t, rfl⟩, le_rfl⟩
      rw [← h4 (a * x) hax_idem] at hmem
      rcases hmem with ⟨_, ⟨s, rfl⟩, hs⟩
      refine ⟨a * (x * s * a), ⟨x * s * a, rfl⟩, ?_⟩
      calc
        z ≤ t * a := hzt
        _ ≤ t * (a * x * a) := mul_le_mul_right hx t
        _ = (t * (a * x)) * a := by simp only [mul_assoc]
        _ ≤ ((a * x) * s) * a := mul_le_mul_left hs a
        _ = a * (x * s * a) := by simp only [mul_assoc]
  tfae_have 4 → 1 := by
    intro h4
    refine { toIsRegularOrderedSemigroup := inferInstance, clifford := fun a e he ↦ ?_ }
    have he' : e ≤ e * e := he
    obtain ⟨x, hx⟩ := orderedInverses_nonempty (a * e)
    rw [mem_orderedInverses_iff, isOrderedInverse_iff] at hx
    rcases hx with ⟨haex, hxae⟩
    have hae_mem : a * e ∈ downClosure {z : S | ∃ s : S, z = s * e} :=
      ⟨a * e, ⟨a, rfl⟩, le_rfl⟩
    rw [← h4 e he] at hae_mem
    rcases hae_mem with ⟨_, ⟨t, rfl⟩, ht⟩
    have hexa_idem : e * x * a ∈ orderedIdempotents S := by
      rw [mem_orderedIdempotents_iff, isOrderedIdempotent_iff]
      calc
        e * x * a ≤ e * (x * (a * e) * x) * a := mul_le_mul_left (mul_le_mul_right hxae e) a
        _ = (e * x * a) * (e * x * a) := by simp only [mul_assoc]
    have hexae_mem : (e * x * a) * e ∈ downClosure {z : S | ∃ s : S, z = (e * x * a) * s} :=
      ⟨(e * x * a) * e, ⟨e, rfl⟩, le_rfl⟩
    rw [h4 (e * x * a) hexa_idem] at hexae_mem
    rcases hexae_mem with ⟨_, ⟨s, rfl⟩, hs⟩
    obtain ⟨y, hy⟩ := orderedInverses_nonempty (e * a)
    rw [mem_orderedInverses_iff, isOrderedInverse_iff] at hy
    rcases hy with ⟨heay, hyea⟩
    have hea_mem : e * a ∈ downClosure {z : S | ∃ s : S, z = e * s} :=
      ⟨e * a, ⟨a, rfl⟩, le_rfl⟩
    rw [h4 e he] at hea_mem
    rcases hea_mem with ⟨_, ⟨t', rfl⟩, ht'⟩
    have haye_idem : a * y * e ∈ orderedIdempotents S := by
      rw [mem_orderedIdempotents_iff, isOrderedIdempotent_iff]
      calc
        a * y * e ≤ a * (y * (e * a) * y) * e := mul_le_mul_left (mul_le_mul_right hyea a) e
        _ = (a * y * e) * (a * y * e) := by simp only [mul_assoc]
    have heaye_mem : e * (a * y * e) ∈ downClosure {z : S | ∃ s : S, z = s * (a * y * e)} :=
      ⟨e * (a * y * e), ⟨e, rfl⟩, le_rfl⟩
    rw [← h4 (a * y * e) haye_idem] at heaye_mem
    rcases heaye_mem with ⟨_, ⟨s', rfl⟩, hs'⟩
    refine ⟨t * s * e * x, y * e * s' * t', ?_, ?_⟩
    · calc
        a * e ≤ (a * e) * x * (a * e) := haex
        _ ≤ (a * (e * e)) * x * (a * e) :=
          mul_le_mul_left (mul_le_mul_left (mul_le_mul_right he' a) x) (a * e)
        _ = (a * e) * ((e * x * a) * e) := by simp only [mul_assoc]
        _ ≤ (e * t) * (s * (e * x * a)) := mul_le_mul' ht hs
        _ = e * (t * s * e * x) * a := by simp only [mul_assoc]
    · calc
        e * a ≤ (e * a) * y * (e * a) := heay
        _ ≤ (e * a) * y * ((e * e) * a) :=
          mul_le_mul_right (mul_le_mul_left he' a) ((e * a) * y)
        _ = (e * (a * y * e)) * (e * a) := by simp only [mul_assoc]
        _ ≤ ((a * y * e) * s') * (t' * e) := mul_le_mul' hs' ht'
        _ = a * (y * e * s' * t') * e := by simp only [mul_assoc]
  tfae_finish

/-- In a Clifford ordered semigroup, Green's relations $\mathcal{L}$ and $\mathcal{R}$ coincide. -/
theorem greenL_eq_greenR_of_isClifford [IsCliffordOrderedSemigroup S] :
    greenL (S := S) = greenR (S := S) :=
  ((thm_5_2 (S := S)).out 1 2).mp (inferInstance : IsCliffordOrderedSemigroup S)

/-- Pointwise form of `greenL_eq_greenR_of_isClifford`: in a Clifford ordered semigroup,
$a \mathcal{L} b \iff a \mathcal{R} b$. -/
theorem greenL_iff_greenR_of_isClifford [IsCliffordOrderedSemigroup S] {a b : S} :
    greenL a b ↔ greenR a b := by
  rw [greenL_eq_greenR_of_isClifford]

/-- In a Clifford ordered semigroup, $(a S] = (S a]$ for every $a \in S$. -/
theorem downClosure_mul_eq_of_isClifford [IsCliffordOrderedSemigroup S] (a : S) :
    downClosure {z : S | ∃ s : S, z = a * s} = downClosure {z : S | ∃ s : S, z = s * a} := by
  have h : ∀ x : S,
      downClosure {z : S | ∃ s : S, z = x * s} = downClosure {z : S | ∃ s : S, z = s * x} :=
    ((thm_5_2 (S := S)).out 1 3).mp (inferInstance : IsCliffordOrderedSemigroup S)
  exact h a

/-- **Theorem 5.3**: A regular ordered semigroup $S$ is a Clifford ordered semigroup if and only
if $S$ is $\mathcal{H}$-commutative. -/
theorem thm_5_3 [IsRegularOrderedSemigroup S] :
    IsCliffordOrderedSemigroup S ↔ IsHCommutativeOrderedSemigroup S := by
  constructor
  · intro hC
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨x, hx⟩ := IsRegularOrderedSemigroup.orderedRegular a
    obtain ⟨y, hy⟩ := IsRegularOrderedSemigroup.orderedRegular b
    obtain ⟨z, hz⟩ := IsRegularOrderedSemigroup.orderedRegular (a * b)
    have hby_idem : b * y ∈ orderedIdempotents S :=
      mul_mem_orderedIdempotents_of_le_mul_mul hy
    have hxa_idem : x * a ∈ orderedIdempotents S :=
      mul_mem_orderedIdempotents_right_of_le_mul_mul hx
    obtain ⟨u, _, hu, _⟩ := hC.clifford a (b * y) hby_idem
    obtain ⟨_, v, _, hv⟩ := hC.clifford b (x * a) hxa_idem
    refine ⟨y * u * a * b * z * a * b * v * x, ?_⟩
    calc
      a * b ≤ (a * b) * z * (a * b) := hz
      _ ≤ (a * (b * y * b)) * z * ((a * x * a) * b) :=
        mul_le_mul' (mul_le_mul_left (mul_le_mul_right hy a) z) (mul_le_mul_left hx b)
      _ = (a * (b * y)) * (b * z * a) * ((x * a) * b) := by simp only [mul_assoc]
      _ ≤ ((b * y) * u * a) * (b * z * a) * (b * v * (x * a)) :=
        mul_le_mul' (mul_le_mul_left hu (b * z * a)) hv
      _ = b * (y * u * a * b * z * a * b * v * x) * a := by simp only [mul_assoc]
  · intro hH
    refine { toIsRegularOrderedSemigroup := inferInstance, clifford := fun a e _ ↦ ?_ }
    obtain ⟨u, hu⟩ := hH.hComm a e
    obtain ⟨v, hv⟩ := hH.hComm e a
    exact ⟨u, v, hu, hv⟩

/-- Every Clifford ordered semigroup is a completely regular ordered semigroup. -/
theorem isCompletelyRegularOrderedSemigroup_of_isCliffordOrderedSemigroup
    [IsCliffordOrderedSemigroup S] :
    IsCompletelyRegularOrderedSemigroup S := by
  have : IsHCommutativeOrderedSemigroup S := (thm_5_3 (S := S)).mp inferInstance
  exact (thm_4_2 (S := S)).mp inferInstance

/-- The converse of `isCompletelyRegularOrderedSemigroup_of_isCliffordOrderedSemigroup` fails in
general: the two-element left-zero semigroup on `Bool` is completely regular but not Clifford. -/
theorem exists_completelyRegular_not_isClifford :
    ∃ (T : Type) (_ : Semigroup T) (_ : PartialOrder T)
      (_ : MulLeftMono T) (_ : MulRightMono T),
      IsCompletelyRegularOrderedSemigroup T ∧ ¬ IsCliffordOrderedSemigroup T := by
  let instSemi : Semigroup Bool :=
    { mul := fun a _ ↦ a
      mul_assoc := fun _ _ _ ↦ rfl }
  let instOrd : PartialOrder Bool := inferInstance
  let instLeft : @MulLeftMono Bool instSemi.toMul instOrd.toLE :=
    { elim := fun _ _ _ _ ↦ le_rfl }
  let instRight : @MulRightMono Bool instSemi.toMul instOrd.toLE :=
    { elim := fun _ _ _ h ↦ h }
  refine ⟨Bool, instSemi, instOrd, instLeft, instRight, ?_, ?_⟩
  · exact { completelyRegular := fun a ↦ ⟨a, le_rfl⟩ }
  · intro hC
    have hfalse_idem : false ∈ @orderedIdempotents Bool instSemi.toMul instOrd.toLE :=
      (@mem_orderedIdempotents_iff Bool instSemi.toMul instOrd.toLE false).mpr
        ((@isOrderedIdempotent_iff Bool instSemi.toMul instOrd.toLE false).mpr le_rfl)
    obtain ⟨u, _, hu, _⟩ := hC.clifford true false hfalse_idem
    have htf : true ≤ false := hu
    exact absurd htf (by decide)

/-- **Theorem 5.4**: An ordered semigroup $S$ is a Clifford ordered semigroup if and only if $S$
is completely regular and $e S f \subseteq (f S e]$ for all ordered idempotents
$e, f \in E_\leq(S)$. -/
theorem thm_5_4 :
    IsCliffordOrderedSemigroup S ↔
      IsCompletelyRegularOrderedSemigroup S ∧
        ∀ e ∈ orderedIdempotents S, ∀ f ∈ orderedIdempotents S, ∀ s : S,
          e * s * f ∈ downClosure {z : S | ∃ t : S, z = f * t * e} := by
  constructor
  · intro hC
    refine ⟨isCompletelyRegularOrderedSemigroup_of_isCliffordOrderedSemigroup,
      fun e he f hf s ↦ ?_⟩
    obtain ⟨_, u, _, hu⟩ := hC.clifford (s * f) e he
    obtain ⟨v, _, hv, _⟩ := hC.clifford s f hf
    refine ⟨f * (v * s * u) * e, ⟨v * s * u, rfl⟩, ?_⟩
    calc
      e * s * f = e * (s * f) := mul_assoc e s f
      _ ≤ (s * f) * u * e := hu
      _ ≤ (f * v * s) * u * e := mul_le_mul_left (mul_le_mul_left hv u) e
      _ = f * (v * s * u) * e := by simp only [mul_assoc]
  · rintro ⟨hCR, hcond⟩
    have hReg : IsRegularOrderedSemigroup S :=
      IsCompletelyRegularOrderedSemigroup.toIsRegularOrderedSemigroup S
    refine { toIsRegularOrderedSemigroup := hReg, clifford := fun a e he ↦ ?_ }
    obtain ⟨x, hx₁, hx₂⟩ := lemma_4_4 a
    have hxa2_idem : x * (a * a) ∈ orderedIdempotents S := by
      rw [mem_orderedIdempotents_iff, isOrderedIdempotent_iff]
      calc
        x * (a * a) = x * a * a := (mul_assoc x a a).symm
        _ ≤ x * ((a * a) * x * a) * a := mul_le_mul_left (mul_le_mul_right hx₂ x) a
        _ = (x * (a * a)) * (x * (a * a)) := by simp only [mul_assoc]
    have ha2x_idem : (a * a) * x ∈ orderedIdempotents S := by
      rw [mem_orderedIdempotents_iff, isOrderedIdempotent_iff]
      calc
        (a * a) * x = a * (a * x) := mul_assoc a a x
        _ ≤ a * ((a * x * (a * a)) * x) := mul_le_mul_right (mul_le_mul_left hx₁ x) a
        _ = ((a * a) * x) * ((a * a) * x) := by simp only [mul_assoc]
    have h1 := hcond (x * (a * a)) hxa2_idem e he (x * (a * a))
    rcases h1 with ⟨_, ⟨s₁, rfl⟩, hs₁⟩
    have hxa2e : (x * (a * a)) * e ≤ e * s₁ * (x * (a * a)) := by
      calc
        (x * (a * a)) * e ≤ ((x * (a * a)) * (x * (a * a))) * e :=
          mul_le_mul_left hxa2_idem e
        _ ≤ e * s₁ * (x * (a * a)) := hs₁
    have h2 := hcond ((a * a) * x) ha2x_idem e he a
    rcases h2 with ⟨_, ⟨s₂, rfl⟩, hs₂⟩
    have h3 := hcond e he ((a * a) * x) ha2x_idem ((a * a) * x)
    rcases h3 with ⟨_, ⟨t₁, rfl⟩, ht₁⟩
    have hea2x : e * ((a * a) * x) ≤ ((a * a) * x) * t₁ * e := by
      calc
        e * ((a * a) * x) ≤ e * (((a * a) * x) * ((a * a) * x)) :=
          mul_le_mul_right ha2x_idem e
        _ = e * ((a * a) * x) * ((a * a) * x) := (mul_assoc _ _ _).symm
        _ ≤ ((a * a) * x) * t₁ * e := ht₁
    have h4 := hcond e he (x * (a * a)) hxa2_idem a
    rcases h4 with ⟨_, ⟨t₂, rfl⟩, ht₂⟩
    refine ⟨s₂ * a * a * x * s₁ * x * a, a * x * t₁ * x * a * a * t₂, ?_, ?_⟩
    · calc
        a * e ≤ (a * x * (a * a)) * e := mul_le_mul_left hx₁ e
        _ = a * ((x * (a * a)) * e) := by simp only [mul_assoc]
        _ ≤ a * (e * s₁ * (x * (a * a))) := mul_le_mul_right hxa2e a
        _ ≤ ((a * a) * x * a) * (e * s₁ * (x * (a * a))) := mul_le_mul_left hx₂ _
        _ = (((a * a) * x) * a * e) * (s₁ * (x * (a * a))) := by simp only [mul_assoc]
        _ ≤ (e * s₂ * ((a * a) * x)) * (s₁ * (x * (a * a))) := mul_le_mul_left hs₂ _
        _ = e * (s₂ * a * a * x * s₁ * x * a) * a := by simp only [mul_assoc]
    · calc
        e * a ≤ e * ((a * a) * x * a) := mul_le_mul_right hx₂ e
        _ = (e * ((a * a) * x)) * a := by simp only [mul_assoc]
        _ ≤ (((a * a) * x) * t₁ * e) * a := mul_le_mul_left hea2x a
        _ ≤ (((a * a) * x) * t₁ * e) * (a * x * (a * a)) := mul_le_mul_right hx₁ _
        _ = (((a * a) * x) * t₁) * (e * a * (x * (a * a))) := by simp only [mul_assoc]
        _ ≤ (((a * a) * x) * t₁) * ((x * (a * a)) * t₂ * e) := mul_le_mul_right ht₂ _
        _ = a * (a * x * t₁ * x * a * a * t₂) * e := by simp only [mul_assoc]

/-- **Theorem 5.5**: An ordered semigroup $S$ is a Clifford ordered semigroup if and only if it is
both completely regular and inverse. -/
theorem thm_5_5 :
    IsCliffordOrderedSemigroup S ↔
      IsCompletelyRegularOrderedSemigroup S ∧ IsInverseOrderedSemigroup S := by
  constructor
  · intro hC
    have ⟨hCR, hcond⟩ := (thm_5_4 (S := S)).mp hC
    refine ⟨hCR, (isInverseOrderedSemigroup_iff_orderedIdempotents_hComm (S := S)).mpr ?_⟩
    intro e he f hf
    rcases hcond e he f hf e with ⟨_, ⟨t, rfl⟩, ht⟩
    have he' : e ≤ e * e := he
    exact ⟨t, (mul_le_mul_left he' f).trans ht⟩
  · rintro ⟨hCR, hInv⟩
    refine (thm_5_4 (S := S)).mpr ⟨hCR, fun e he f hf x ↦ ?_⟩
    have he' : e ≤ e * e := he
    have hf' : f ≤ f * f := hf
    let w : S := e * x * f
    obtain ⟨z, hz_inv, _, hwz, hw_l, hw_r⟩ := exists_orderedInverse_greenH_of_completelyRegular w
    have hzw : z ≤ z * w * z := (isOrderedInverse_iff.mp (mem_orderedInverses_iff.mp hz_inv)).2
    have hfze_inv : f * z * e ∈ orderedInverses w := by
      rw [mem_orderedInverses_iff, isOrderedInverse_iff]
      constructor
      · calc
          w ≤ w * z * w := hwz
          _ = (e * x * f) * z * (e * x * f) := rfl
          _ ≤ (e * x * (f * f)) * z * ((e * e) * x * f) :=
            mul_le_mul' (mul_le_mul_left (mul_le_mul_right hf' (e * x)) z)
              (mul_le_mul_left (mul_le_mul_left he' x) f)
          _ = w * (f * z * e) * w := by simp only [w, mul_assoc]
      · calc
          f * z * e ≤ f * (z * w * z) * e := mul_le_mul_left (mul_le_mul_right hzw f) e
          _ = f * z * (e * x * f) * z * e := by simp only [w, mul_assoc]
          _ ≤ f * z * ((e * e) * x * (f * f)) * z * e :=
            mul_le_mul_left
              (mul_le_mul_left
                (mul_le_mul_right (mul_le_mul' (mul_le_mul_left he' x) hf') (f * z)) z) e
          _ = (f * z * e) * w * (f * z * e) := by simp only [w, mul_assoc]
    have hwz2_inv : w * (z * z) ∈ orderedInverses w := by
      rw [mem_orderedInverses_iff, isOrderedInverse_iff]
      constructor
      · calc
          w ≤ w * z * w := hwz
          _ ≤ ((w * w) * z) * z * w := mul_le_mul_left (mul_le_mul_left hw_l z) w
          _ = w * (w * (z * z)) * w := by simp only [mul_assoc]
      · calc
          w * (z * z) ≤ (w * z * w) * (z * z) := mul_le_mul_left hwz (z * z)
          _ ≤ (w * z * (z * (w * w))) * (z * z) :=
            mul_le_mul_left (mul_le_mul_right hw_r (w * z)) (z * z)
          _ = (w * (z * z)) * w * (w * (z * z)) := by simp only [mul_assoc]
    have hz2w_inv : (z * z) * w ∈ orderedInverses w := by
      rw [mem_orderedInverses_iff, isOrderedInverse_iff]
      constructor
      · calc
          w ≤ w * z * w := hwz
          _ ≤ w * z * (z * (w * w)) := mul_le_mul_right hw_r (w * z)
          _ = w * ((z * z) * w) * w := by simp only [mul_assoc]
      · calc
          (z * z) * w ≤ (z * z) * (w * z * w) := mul_le_mul_right hwz (z * z)
          _ ≤ (z * z) * (((w * w) * z) * z * w) :=
            mul_le_mul_right (mul_le_mul_left (mul_le_mul_left hw_l z) w) (z * z)
          _ = ((z * z) * w) * w * ((z * z) * w) := by simp only [mul_assoc]
    have hH₁ : greenH (w * (z * z)) (f * z * e) :=
      hInv.greenH_of_mem_orderedInverses hwz2_inv hfze_inv
    have hH₂ : greenH ((z * z) * w) (f * z * e) :=
      hInv.greenH_of_mem_orderedInverses hz2w_inv hfze_inv
    obtain ⟨⟨t, ht⟩, _⟩ := (greenR_iff_exists_le (w * (z * z)) (f * z * e)).mp hH₁.2
    obtain ⟨⟨u, hu⟩, _⟩ := (greenL_iff_exists_le ((z * z) * w) (f * z * e)).mp hH₂.1
    have hw_left_f : w ≤ f * (z * e * t * (w * w)) := by
      calc
        w ≤ w * z * w := hwz
        _ ≤ w * z * (z * (w * w)) := mul_le_mul_right hw_r (w * z)
        _ = (w * (z * z)) * (w * w) := by simp only [mul_assoc]
        _ ≤ ((f * z * e) * t) * (w * w) := mul_le_mul_left ht (w * w)
        _ = f * (z * e * t * (w * w)) := by simp only [mul_assoc]
    have hw_right_e : w ≤ ((w * w) * u * f * z) * e := by
      calc
        w ≤ w * z * w := hwz
        _ ≤ ((w * w) * z) * z * w := mul_le_mul_left (mul_le_mul_left hw_l z) w
        _ = (w * w) * ((z * z) * w) := by simp only [mul_assoc]
        _ ≤ (w * w) * (u * (f * z * e)) := mul_le_mul_right hu (w * w)
        _ = ((w * w) * u * f * z) * e := by simp only [mul_assoc]
    refine ⟨f * (z * e * t * (w * w) * z * (w * w) * u * f * z) * e,
      ⟨z * e * t * (w * w) * z * (w * w) * u * f * z, rfl⟩, ?_⟩
    calc
      e * x * f = w := rfl
      _ ≤ w * z * w := hwz
      _ ≤ (f * (z * e * t * (w * w))) * z * (((w * w) * u * f * z) * e) :=
        mul_le_mul' (mul_le_mul_left hw_left_f z) hw_right_e
      _ = f * (z * e * t * (w * w) * z * (w * w) * u * f * z) * e := by simp only [mul_assoc]

end CliffordCharacterizations

section CompleteSemilatticeOfGroupLike

variable {S : Type*} [Semigroup S] [PartialOrder S] [MulLeftMono S] [MulRightMono S]

/-- Pointwise coincidence of Green's relations $\mathcal{J}$ and $\mathcal{H}$ in a Clifford
ordered semigroup. -/
theorem greenJ_iff_greenH_of_isClifford [IsCliffordOrderedSemigroup S] {a b : S} :
    greenJ a b ↔ greenH a b := by
  constructor
  · intro hJ
    obtain ⟨⟨u, v, huv⟩, ⟨x, y, hxy⟩⟩ := (greenJ_iff_exists_le a b).mp hJ
    have hbv : b * v ∈ downClosure {z : S | ∃ s : S, z = b * s} := ⟨b * v, ⟨v, rfl⟩, le_rfl⟩
    rw [downClosure_mul_eq_of_isClifford b] at hbv
    rcases hbv with ⟨_, ⟨s, rfl⟩, hs⟩
    have hay : a * y ∈ downClosure {z : S | ∃ s : S, z = a * s} := ⟨a * y, ⟨y, rfl⟩, le_rfl⟩
    rw [downClosure_mul_eq_of_isClifford a] at hay
    rcases hay with ⟨_, ⟨t, rfl⟩, ht⟩
    have hL : greenL a b := by
      rw [greenL_iff_exists_le]
      refine ⟨⟨u * s, ?_⟩, ⟨x * t, ?_⟩⟩
      · calc
          a ≤ u * b * v := huv
          _ = u * (b * v) := mul_assoc u b v
          _ ≤ u * (s * b) := mul_le_mul_right hs u
          _ = (u * s) * b := (mul_assoc u s b).symm
      · calc
          b ≤ x * a * y := hxy
          _ = x * (a * y) := mul_assoc x a y
          _ ≤ x * (t * a) := mul_le_mul_right ht x
          _ = (x * t) * a := (mul_assoc x t a).symm
    exact ⟨hL, greenL_iff_greenR_of_isClifford.mp hL⟩
  · intro hH
    exact greenL_le_greenJ hH.1

/-- In a Clifford ordered semigroup, Green's relations $\mathcal{J}$ and $\mathcal{H}$ coincide. -/
theorem greenJ_eq_greenH_of_isClifford [IsCliffordOrderedSemigroup S] :
    greenJ (S := S) = greenH (S := S) := by
  funext a b
  exact propext greenJ_iff_greenH_of_isClifford

/-- **Theorem 5.6**: An ordered semigroup $S$ is a Clifford ordered semigroup if and only if it is
a complete semilattice of group-like ordered semigroups. -/
theorem thm_5_6 :
    IsCliffordOrderedSemigroup S ↔
      IsCompleteSemilatticeOf (S := S) IsGroupLikeSubsemigroup := by
  constructor
  · intro hC
    have : IsCompletelyRegularOrderedSemigroup S :=
      isCompletelyRegularOrderedSemigroup_of_isCliffordOrderedSemigroup
    refine ⟨greenJ, isCompleteSemilatticeCongruence_greenJ, fun c ↦ ?_⟩
    have hrel : relClass (greenJ (S := S)) c = relClass (greenH (S := S)) c := by
      rw [greenJ_eq_greenH_of_isClifford]
    rw [hrel]
    have hG := isGroupLikeSubsemigroup_greenHClass (S := S) c
    exact ⟨hG.2.1, hG⟩
  · rintro ⟨r, hr, hP⟩
    have hReg : IsRegularOrderedSemigroup S := by
      refine ⟨fun a ↦ ?_⟩
      have ha : a ∈ relClass r a := hr.isCongruence.refl a
      have hgl := (hP a).2.2.2
      obtain ⟨_, ⟨t, ht, hat⟩⟩ := hgl ha ha
      obtain ⟨⟨x, _, htx⟩, _⟩ := hgl ht ha
      refine ⟨x, ?_⟩
      calc
        a ≤ a * t := hat
        _ ≤ a * (x * a) := mul_le_mul_right htx a
        _ = a * x * a := (mul_assoc a x a).symm
    have hH : IsHCommutativeOrderedSemigroup S := by
      refine ⟨fun a b ↦ ?_⟩
      have hab : a * b ∈ relClass r (a * b) := hr.isCongruence.refl (a * b)
      have hba : b * a ∈ relClass r (a * b) := hr.isSemilatticeCongruence.comm a b
      have hgl := (hP (a * b)).2.2.2
      obtain ⟨⟨x, _, hx⟩, ⟨y, _, hy⟩⟩ := hgl hab hba
      obtain ⟨_, ⟨t, ht, hat⟩⟩ := hgl hab hab
      obtain ⟨⟨z, _, htz⟩, _⟩ := hgl ht hab
      have hab_reg : a * b ≤ (a * b) * z * (a * b) := by
        calc
          a * b ≤ (a * b) * t := hat
          _ ≤ (a * b) * (z * (a * b)) := mul_le_mul_right htz (a * b)
          _ = (a * b) * z * (a * b) := (mul_assoc (a * b) z (a * b)).symm
      refine ⟨a * y * z * x * b, ?_⟩
      calc
        a * b ≤ (a * b) * z * (a * b) := hab_reg
        _ ≤ ((b * a) * y) * z * (x * (b * a)) := mul_le_mul' (mul_le_mul_left hy z) hx
        _ = b * (a * y * z * x * b) * a := by simp only [mul_assoc]
    exact (thm_5_3 (S := S)).mpr hH

end CompleteSemilatticeOfGroupLike

end Papers.arxiv_1701_01282
