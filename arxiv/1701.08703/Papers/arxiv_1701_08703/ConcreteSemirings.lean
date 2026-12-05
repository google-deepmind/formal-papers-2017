module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manfred Droste, Werner Kuich, "Weighted
   omega-Restricted One Counter Automata", arXiv:1701.08703, https://arxiv.org/abs/1701.08703,
   DOI: https://doi.org/10.23638/LMCS-14(1:21)2018. Original paper copyright (c) 2017 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.ENat.Monoid
public import Mathlib.Data.Set.Card
public import Papers.arxiv_1701_08703.CompleteSemiring

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!
# Concrete Complete Star-Omega Semirings `𝔹` and `ℕ∞`

This module formalizes the concrete complete star-omega semirings `𝔹` (`BoolSemiring`) and `ℕ∞`
(`ENat`) from Section 4 (`main.tex:951-955`) of Manfred Droste and Werner Kuich, *Weighted
omega-Restricted One Counter Automata* (`arXiv:1701.08703`, LMCS 14(1:21), 2018).

## Main definitions

- `BoolSemiring`: the Boolean semiring `𝔹 = ({0, 1}, ∨, ∧, *, 0, 1)`.
- `enatInfProd`: the infinite product on `ℕ∞`.

## Main results

- `instCompleteStarOmegaSemiringBoolSemiring`, `instContinuousSemiringBoolSemiring`,
  `kstar_boolSemiring`.
- `instCompleteStarOmegaSemiringENat`, `instContinuousSemiringENat`, `kstar_enat_ne_zero`,
  `csum_const_one_enat`, `csum_indicator_one_enat`.
-/

public section

namespace Papers.arxiv_1701_08703

universe u v w

/-! ### The Boolean complete star-omega semiring `𝔹` -/

/-- The Boolean semiring `𝔹 = ({0, 1}, ∨, ∧, *, 0, 1)` (`main.tex:952-953`). -/
@[ext]
structure BoolSemiring where
  /-- Underlying Boolean value (`false = 0`, `true = 1`). -/
  val : Bool
deriving DecidableEq

/-- Canonical equivalence `BoolSemiring ≃ Bool`. -/
def boolSemiringEquivBool : BoolSemiring ≃ Bool where
  toFun := BoolSemiring.val
  invFun := BoolSemiring.mk
  left_inv := fun _ ↦ rfl
  right_inv := fun _ ↦ rfl

instance : CommSemiring BoolSemiring where
  add a b := ⟨a.val || b.val⟩
  zero := ⟨false⟩
  nsmul k a := ⟨k ≠ 0 ∧ a.val⟩
  mul a b := ⟨a.val && b.val⟩
  one := ⟨true⟩
  npow k a := ⟨k = 0 ∨ a.val⟩
  natCast k := ⟨k ≠ 0⟩
  add_assoc a b c := by
    cases a with | mk a => cases b with | mk b => cases c with | mk c =>
    cases a <;> cases b <;> cases c <;> rfl
  zero_add a := by cases a with | mk a => cases a <;> rfl
  add_zero a := by cases a with | mk a => cases a <;> rfl
  nsmul_zero a := by cases a with | mk a => cases a <;> rfl
  nsmul_succ k a := by
    cases a with | mk a => cases k <;> cases a <;> rfl
  add_comm a b := by
    cases a with | mk a => cases b with | mk b => cases a <;> cases b <;> rfl
  left_distrib a b c := by
    cases a with | mk a => cases b with | mk b => cases c with | mk c =>
    cases a <;> cases b <;> cases c <;> rfl
  right_distrib a b c := by
    cases a with | mk a => cases b with | mk b => cases c with | mk c =>
    cases a <;> cases b <;> cases c <;> rfl
  zero_mul a := by cases a with | mk a => cases a <;> rfl
  mul_zero a := by cases a with | mk a => cases a <;> rfl
  mul_assoc a b c := by
    cases a with | mk a => cases b with | mk b => cases c with | mk c =>
    cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a with | mk a => cases a <;> rfl
  mul_one a := by cases a with | mk a => cases a <;> rfl
  mul_comm a b := by
    cases a with | mk a => cases b with | mk b => cases a <;> cases b <;> rfl
  npow_zero a := by cases a with | mk a => cases a <;> rfl
  npow_succ k a := by
    cases a with | mk a => cases k <;> cases a <;> rfl
  natCast_zero := rfl
  natCast_succ k := by cases k <;> rfl

@[simp]
theorem BoolSemiring.zero_val : (0 : BoolSemiring).val = false := by rfl

@[simp]
theorem BoolSemiring.one_val : (1 : BoolSemiring).val = true := by rfl

@[simp]
theorem BoolSemiring.add_val (a b : BoolSemiring) : (a + b).val = (a.val || b.val) := by rfl

@[simp]
theorem BoolSemiring.mul_val (a b : BoolSemiring) : (a * b).val = (a.val && b.val) := by rfl

/-- `a = 1` iff `a.val = true`. -/
theorem BoolSemiring.eq_one_iff (a : BoolSemiring) : a = 1 ↔ a.val = true := by
  cases a with | mk b => cases b <;> simp [BoolSemiring.ext_iff]

/-- `a ≠ 0` iff `a.val = true`. -/
theorem BoolSemiring.ne_zero_iff (a : BoolSemiring) : a ≠ 0 ↔ a.val = true := by
  cases a with | mk b => cases b <;> simp [BoolSemiring.ext_iff]

private theorem boolSemiring_listProdRange_val (s : ℕ → BoolSemiring) (a b : ℕ) :
    (listProdRange s a b).val = true ↔ ∀ t, a ≤ t → t < b → (s t).val = true := by
  induction b with
  | zero =>
    rw [listProdRange_of_le s (Nat.zero_le a)]
    simp
  | succ b ih =>
    by_cases hab : a ≤ b
    · rw [listProdRange_succ_right s hab, BoolSemiring.mul_val, Bool.and_eq_true, ih]
      constructor
      · rintro ⟨h1, h2⟩ t hat htb
        by_cases ht : t = b
        · subst ht; exact h2
        · exact h1 t hat (by omega)
      · intro h
        exact ⟨fun t hat htb ↦ h t hat (by omega), h b hab (Nat.lt_succ_self b)⟩
    · rw [listProdRange_of_le s (by omega)]
      simp only [BoolSemiring.one_val, true_iff]
      intro t hat htb; omega

/-- Arbitrary disjunction sum in `BoolSemiring`. -/
noncomputable def boolInfSum {ι : Type u} (f : ι → BoolSemiring) : BoolSemiring := by
  classical
  exact ⟨decide (∃ i, (f i).val = true)⟩

/-- Characterization of `boolInfSum`. -/
theorem boolInfSum_val {ι : Type u} (f : ι → BoolSemiring) :
    (boolInfSum f).val = true ↔ ∃ i, (f i).val = true := by
  classical
  unfold boolInfSum
  simp

noncomputable instance instCompleteAddCommMonoidBoolSemiring :
    CompleteAddCommMonoid.{u} BoolSemiring where
  infSum := boolInfSum
  infSum_empty f := by
    apply BoolSemiring.ext
    rw [Bool.eq_iff_iff, boolInfSum_val, BoolSemiring.zero_val]
    simp
  infSum_punit f := by
    apply BoolSemiring.ext
    rw [Bool.eq_iff_iff, boolInfSum_val]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨PUnit.unit, h⟩⟩
  infSum_bool f := by
    apply BoolSemiring.ext
    rw [Bool.eq_iff_iff, boolInfSum_val, BoolSemiring.add_val, Bool.or_eq_true]
    constructor
    · rintro ⟨⟨b⟩, hb⟩; cases b with
      | false => exact Or.inl hb
      | true => exact Or.inr hb
    · rintro (h | h)
      · exact ⟨⟨false⟩, h⟩
      · exact ⟨⟨true⟩, h⟩
  infSum_sigma_equiv e f := by
    apply BoolSemiring.ext
    rw [Bool.eq_iff_iff, boolInfSum_val, boolInfSum_val]
    simp_rw [boolInfSum_val]
    constructor
    · rintro ⟨j, i, hi⟩; exact ⟨e ⟨j, i⟩, hi⟩
    · rintro ⟨x, hx⟩
      refine ⟨(e.symm x).1, (e.symm x).2, ?_⟩
      simpa using hx

/-- Evaluation of `csum` in `BoolSemiring`. -/
theorem csum_boolSemiring_val {ι : Type v} [Small.{u} ι] (f : ι → BoolSemiring) :
    (csum.{u} f).val = true ↔ ∃ i, (f i).val = true := by
  rw [csum_eq_infSum_shrink]
  change (boolInfSum _).val = true ↔ _
  rw [boolInfSum_val]
  constructor
  · rintro ⟨x, hx⟩; exact ⟨(equivShrink ι).symm x, hx⟩
  · rintro ⟨i, hi⟩; exact ⟨equivShrink ι i, by simpa using hi⟩

noncomputable instance instCompleteSemiringBoolSemiring :
    CompleteSemiring.{u} BoolSemiring where
  mul_infSum c f := by
    apply BoolSemiring.ext
    rw [Bool.eq_iff_iff, BoolSemiring.mul_val, Bool.and_eq_true]
    change (c.val = true ∧ (boolInfSum f).val = true) ↔
      (boolInfSum (fun i ↦ c * f i)).val = true
    rw [boolInfSum_val, boolInfSum_val]
    simp_rw [BoolSemiring.mul_val, Bool.and_eq_true]
    exact ⟨fun ⟨hc, i, hi⟩ ↦ ⟨i, hc, hi⟩, fun ⟨i, hc, hi⟩ ↦ ⟨hc, i, hi⟩⟩
  infSum_mul f c := by
    apply BoolSemiring.ext
    rw [Bool.eq_iff_iff, BoolSemiring.mul_val, Bool.and_eq_true]
    change ((boolInfSum f).val = true ∧ c.val = true) ↔
      (boolInfSum (fun i ↦ f i * c)).val = true
    rw [boolInfSum_val, boolInfSum_val]
    simp_rw [BoolSemiring.mul_val, Bool.and_eq_true]
    exact ⟨fun ⟨⟨i, hi⟩, hc⟩ ↦ ⟨i, hi, hc⟩, fun ⟨i, hi, hc⟩ ↦ ⟨⟨i, hi⟩, hc⟩⟩

noncomputable instance instContinuousSemiringBoolSemiring :
    ContinuousSemiring.{u} BoolSemiring where
  natLE_antisymm {a b} hab hba := by
    rw [natLE_iff] at hab hba
    rcases hab with ⟨c₁, hc₁⟩
    rcases hba with ⟨c₂, hc₂⟩
    have h1 := congrArg BoolSemiring.val hc₁
    have h2 := congrArg BoolSemiring.val hc₂
    simp only [BoolSemiring.add_val] at h1 h2
    cases a with | mk a =>
    cases b with | mk b =>
    cases c₁ with | mk c₁ =>
    cases c₂ with | mk c₂ =>
    cases a <;> cases b <;> cases c₁ <;> cases c₂ <;> simp_all
  infSum_natLE_of_finset f c h := by
    rw [natLE_iff]
    refine ⟨c, ?_⟩
    apply BoolSemiring.ext
    rw [Bool.eq_iff_iff, BoolSemiring.add_val, Bool.or_eq_true]
    change ((boolInfSum f).val = true ∨ c.val = true) ↔ c.val = true
    rw [boolInfSum_val]
    constructor
    · rintro (⟨i, hi⟩ | hc)
      · have h1 := (natLE_iff.mp (h {i}))
        rcases h1 with ⟨d, hd⟩
        have hdval := congrArg BoolSemiring.val hd
        simp only [Finset.sum_singleton, BoolSemiring.add_val, hi, Bool.true_or] at hdval
        exact hdval.symm
      · exact hc
    · exact Or.inr

/-- Countable conjunction infinite product in `BoolSemiring`. -/
noncomputable def boolInfProd (s : ℕ → BoolSemiring) : BoolSemiring := by
  classical
  exact ⟨decide (∀ t, (s t).val = true)⟩

/-- Characterization of `boolInfProd`. -/
theorem boolInfProd_val (s : ℕ → BoolSemiring) :
    (boolInfProd s).val = true ↔ ∀ t, (s t).val = true := by
  classical
  unfold boolInfProd
  simp

noncomputable instance instCompleteStarOmegaSemiringBoolSemiring :
    CompleteStarOmegaSemiring.{u} BoolSemiring where
  smul_infSum c f := CompleteSemiring.mul_infSum c f
  infSum_smul f c := CompleteSemiring.infSum_mul f c
  infProd := boolInfProd
  infProd_group s b hb0 hb_mono hb_unb := by
    classical
    apply BoolSemiring.ext
    rw [Bool.eq_iff_iff, boolInfProd_val, boolInfProd_val]
    constructor
    · intro h t
      rcases hb_unb (t + 1) with ⟨R, hR⟩
      have hlt : ∃ r, t < b (r + 1) := by
        cases R with
        | zero => omega
        | succ R' => exact ⟨R', by omega⟩
      let r := Nat.find hlt
      have h2 : t < b (r + 1) := Nat.find_spec hlt
      have h1 : b r ≤ t := by
        cases hr : r with
        | zero => rw [hb0]; exact Nat.zero_le t
        | succ r' =>
          have hmin := Nat.find_min hlt (m := r') (by omega)
          omega
      exact (boolSemiring_listProdRange_val s (b r) (b (r + 1))).mp (h r) t h1 h2
    · intro h r
      exact (boolSemiring_listProdRange_val s (b r) (b (r + 1))).mpr (fun t _ _ ↦ h t)
  infProd_shift s := by
    apply BoolSemiring.ext
    rw [Bool.eq_iff_iff]
    change ((s 0).val && (boolInfProd (fun t ↦ s (t + 1))).val) = true ↔ (boolInfProd s).val = true
    rw [Bool.and_eq_true, boolInfProd_val, boolInfProd_val]
    constructor
    · rintro ⟨h0, htail⟩ t
      cases t with
      | zero => exact h0
      | succ t' => exact htail t'
    · intro h
      exact ⟨h 0, fun t ↦ h (t + 1)⟩
  infProd_infSum {I} f := by
    apply BoolSemiring.ext
    rw [Bool.eq_iff_iff]
    change (boolInfProd (fun j ↦ boolInfSum (f j))).val = true ↔
      (boolInfSum (fun g : (∀ j, I j) ↦ boolInfProd (fun j ↦ f j (g j)))).val = true
    rw [boolInfProd_val, boolInfSum_val]
    simp_rw [boolInfSum_val, boolInfProd_val]
    exact ⟨fun h ↦ Classical.axiomOfChoice h, fun ⟨g, hg⟩ j ↦ ⟨g j, hg j⟩⟩

/-- Evaluation of `infProd` in `BoolSemiring`. -/
theorem infProd_boolSemiring_val (s : ℕ → BoolSemiring) :
    (CompleteSemiringSemimodulePair.infProd.{u} (S := BoolSemiring) (V := BoolSemiring) s).val =
      true ↔ ∀ t, (s t).val = true :=
  boolInfProd_val s

/-- In `𝔹`, `0^* = 1^* = 1` (`main.tex:953`). -/
@[simp]
theorem kstar_boolSemiring (a : BoolSemiring) : kstar.{u} a = 1 := by
  apply BoolSemiring.ext
  rw [kstar_eq_csum, BoolSemiring.one_val, csum_boolSemiring_val]
  exact ⟨0, by simp⟩

/-! ### The extended natural numbers complete star-omega semiring `ℕ∞` -/

private theorem enat_finset_sum_iSup_le {J : Type u} {I : J → Type u} {κ : Type u}
    (e : (Σ j, I j) ≃ κ) (f : κ → ℕ∞) (F : Finset J) :
    ∑ j ∈ F, (⨆ G : Finset (I j), ∑ i ∈ G, f (e ⟨j, i⟩)) ≤
      ⨆ H : Finset κ, ∑ x ∈ H, f x := by
  classical
  have hbase : ∀ (t₁ : Finset J) (H₀ : Finset κ),
      (∀ j ∈ t₁, ∀ i : I j, e ⟨j, i⟩ ∉ H₀) →
      (∑ x ∈ H₀, f x) + ∑ j ∈ t₁, (⨆ G : Finset (I j), ∑ i ∈ G, f (e ⟨j, i⟩)) ≤
        ⨆ H : Finset κ, ∑ x ∈ H, f x := by
    intro t₁
    induction t₁ using Finset.induction_on with
    | empty =>
      intro H₀ _
      simp only [Finset.sum_empty, add_zero]
      exact le_iSup (fun H : Finset κ ↦ ∑ x ∈ H, f x) H₀
    | @insert c t₂ hc ih₂ =>
      intro H₀ hdisj
      rw [Finset.sum_insert hc, ← add_assoc, ENat.add_iSup, ENat.iSup_add]
      refine iSup_le (fun Gc ↦ ?_)
      let emb : I c ↪ κ :=
        ⟨fun i ↦ e ⟨c, i⟩, fun i₁ i₂ h ↦ eq_of_heq (Sigma.mk.inj (e.injective h)).2⟩
      have hdisj' : Disjoint H₀ (Gc.map emb) := by
        rw [Finset.disjoint_right]
        intro x hx
        rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩
        exact hdisj c (Finset.mem_insert_self c t₂) i
      have hsum_union : (∑ x ∈ H₀, f x) + ∑ i ∈ Gc, f (e ⟨c, i⟩) =
          ∑ x ∈ H₀ ∪ Gc.map emb, f x := by
        rw [Finset.sum_union hdisj', Finset.sum_map]
        rfl
      rw [hsum_union]
      apply ih₂ (H₀ ∪ Gc.map emb)
      intro j hj i hmem
      rcases Finset.mem_union.mp hmem with hH | hG
      · exact hdisj j (Finset.mem_insert_of_mem hj) i hH
      · rcases Finset.mem_map.mp hG with ⟨i', _, heq⟩
        have hcj : c = j := congrArg Sigma.fst (e.injective heq)
        exact hc (hcj ▸ hj)
  simpa using hbase F ∅ (by simp)

noncomputable instance instCompleteAddCommMonoidENat :
    CompleteAddCommMonoid.{u} ℕ∞ where
  infSum f := ⨆ F : Finset _, ∑ i ∈ F, f i
  infSum_empty f := by
    apply le_antisymm
    · refine iSup_le (fun F ↦ ?_)
      have hF : F = ∅ := Finset.eq_empty_of_isEmpty F
      simp [hF]
    · exact bot_le
  infSum_punit f := by
    apply le_antisymm
    · refine iSup_le (fun F ↦ ?_)
      have hsub : F ⊆ {PUnit.unit} := fun x _ ↦ by simp
      calc
        ∑ i ∈ F, f i ≤ ∑ i ∈ ({PUnit.unit} : Finset PUnit.{u + 1}), f i :=
          Finset.sum_le_sum_of_subset hsub
        _ = f PUnit.unit := Finset.sum_singleton _ _
    · simpa using le_iSup (fun F : Finset PUnit.{u + 1} ↦ ∑ i ∈ F, f i) {PUnit.unit}
  infSum_bool f := by
    apply le_antisymm
    · refine iSup_le (fun F ↦ ?_)
      have hsub : F ⊆ ({⟨false⟩, ⟨true⟩} : Finset (ULift.{u} Bool)) := by
        rintro ⟨b⟩ _; cases b <;> simp
      calc
        ∑ i ∈ F, f i ≤ ∑ i ∈ ({⟨false⟩, ⟨true⟩} : Finset (ULift.{u} Bool)), f i :=
          Finset.sum_le_sum_of_subset hsub
        _ = f ⟨false⟩ + f ⟨true⟩ := by
          rw [Finset.sum_pair (by decide : (⟨false⟩ : ULift.{u} Bool) ≠ ⟨true⟩)]
    · have hpair : ∑ i ∈ ({⟨false⟩, ⟨true⟩} : Finset (ULift.{u} Bool)), f i =
          f ⟨false⟩ + f ⟨true⟩ :=
        Finset.sum_pair (by decide : (⟨false⟩ : ULift.{u} Bool) ≠ ⟨true⟩)
      rw [← hpair]
      exact le_iSup (fun F : Finset (ULift.{u} Bool) ↦ ∑ i ∈ F, f i) {⟨false⟩, ⟨true⟩}
  infSum_sigma_equiv {J I κ} e f := by
    classical
    apply le_antisymm
    · refine iSup_le (fun F ↦ enat_finset_sum_iSup_le e f F)
    · refine iSup_le (fun H ↦ ?_)
      let H' : Finset (Σ j, I j) := H.map e.symm.toEmbedding
      let F : Finset J := H'.image Sigma.fst
      let G : (j : J) → Finset (I j) := fun j ↦
        (H'.filter (fun x ↦ x.1 = j)).attach.image
          (fun x ↦ cast (congrArg I ((Finset.mem_filter (s := H')).mp x.2).2) x.1.2)
      have hsum : ∑ x ∈ H, f x ≤ ∑ j ∈ F, ∑ i ∈ G j, f (e ⟨j, i⟩) := by
        have h1 : ∑ x ∈ H, f x = ∑ p ∈ H', f (e p) := by
          simp [H', Finset.sum_map]
        rw [h1]
        have h2 : ∑ j ∈ F, ∑ i ∈ G j, f (e ⟨j, i⟩) =
            ∑ p ∈ F.sigma G, f (e p) := (Finset.sum_sigma F G (fun p ↦ f (e p))).symm
        rw [h2]
        refine Finset.sum_le_sum_of_subset (fun p hp ↦ ?_)
        rw [Finset.mem_sigma]
        refine ⟨Finset.mem_image_of_mem Sigma.fst hp, ?_⟩
        rw [Finset.mem_image]
        refine ⟨⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩, Finset.mem_attach _ _, rfl⟩
      calc
        ∑ x ∈ H, f x ≤ ∑ j ∈ F, ∑ i ∈ G j, f (e ⟨j, i⟩) := hsum
        _ ≤ ∑ j ∈ F, ⨆ G' : Finset (I j), ∑ i ∈ G', f (e ⟨j, i⟩) :=
          Finset.sum_le_sum (fun j _ ↦
            le_iSup (fun G' : Finset (I j) ↦ ∑ i ∈ G', f (e ⟨j, i⟩)) (G j))
        _ ≤ ⨆ F' : Finset J, ∑ j ∈ F', ⨆ G' : Finset (I j), ∑ i ∈ G', f (e ⟨j, i⟩) :=
          le_iSup (fun F' : Finset J ↦
            ∑ j ∈ F', ⨆ G' : Finset (I j), ∑ i ∈ G', f (e ⟨j, i⟩)) F

/-- Evaluation of `csum` on `ℕ∞` as the supremum of all finite subsums. -/
theorem csum_enat_eq_iSup {ι : Type v} [Small.{u} ι] (f : ι → ℕ∞) :
    csum.{u} f = ⨆ F : Finset ι, ∑ i ∈ F, f i := by
  classical
  rw [csum_eq_infSum_shrink]
  change ⨆ F : Finset (Shrink.{u} ι), ∑ x ∈ F, f ((equivShrink ι).symm x) = _
  apply le_antisymm
  · refine iSup_le (fun F ↦ ?_)
    let emb := (equivShrink.{u} ι).symm.toEmbedding
    have h : ∑ x ∈ F, f ((equivShrink ι).symm x) = ∑ i ∈ F.map emb, f i := by
      rw [Finset.sum_map]; rfl
    rw [h]
    exact le_iSup (fun F' : Finset ι ↦ ∑ i ∈ F', f i) (F.map emb)
  · refine iSup_le (fun F ↦ ?_)
    let emb := (equivShrink.{u} ι).toEmbedding
    have h : ∑ i ∈ F, f i = ∑ x ∈ F.map emb, f ((equivShrink ι).symm x) := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      simp [emb]
    rw [h]
    exact le_iSup (fun F' : Finset (Shrink.{u} ι) ↦ ∑ x ∈ F', f ((equivShrink ι).symm x))
      (F.map emb)

noncomputable instance instCompleteSemiringENat :
    CompleteSemiring.{u} ℕ∞ where
  mul_infSum c f := by
    change c * ⨆ F : Finset _, ∑ i ∈ F, f i = ⨆ F : Finset _, ∑ i ∈ F, c * f i
    rw [ENat.mul_iSup]
    simp_rw [Finset.mul_sum]
  infSum_mul f c := by
    change (⨆ F : Finset _, ∑ i ∈ F, f i) * c = ⨆ F : Finset _, ∑ i ∈ F, f i * c
    rw [ENat.iSup_mul]
    simp_rw [Finset.sum_mul]

/-- In `ℕ∞`, `NatLE a b` coincides with `a ≤ b`. -/
theorem natLE_enat_iff (a b : ℕ∞) : NatLE a b ↔ a ≤ b := by
  rw [natLE_iff]
  constructor
  · rintro ⟨c, rfl⟩; exact le_self_add
  · intro h; rcases exists_add_of_le h with ⟨c, hc⟩; exact ⟨c, hc.symm⟩

noncomputable instance instContinuousSemiringENat :
    ContinuousSemiring.{u} ℕ∞ where
  natLE_antisymm h₁ h₂ := le_antisymm ((natLE_enat_iff _ _).mp h₁) ((natLE_enat_iff _ _).mp h₂)
  infSum_natLE_of_finset f c h := by
    rw [natLE_enat_iff]
    exact iSup_le (fun F ↦ (natLE_enat_iff _ _).mp (h F))

/-- Infinite product on `ℕ∞`: `0` if any factor is `0`, otherwise `⨆ N, ∏_{t < N} s t`. -/
noncomputable def enatInfProd (s : ℕ → ℕ∞) : ℕ∞ := by
  classical
  exact if ∃ t, s t = 0 then 0 else ⨆ N : ℕ, ∏ t ∈ Finset.range N, s t

private theorem enat_listProdRange_eq_finset_prod (s : ℕ → ℕ∞) (a b : ℕ) (hab : a ≤ b) :
    listProdRange s a b = ∏ k ∈ Finset.range (b - a), s (a + k) := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; simp
  | succ b ih =>
    by_cases h : a ≤ b
    · rw [listProdRange_succ_right s h, ih h, show b + 1 - a = (b - a) + 1 by omega,
        Finset.prod_range_succ, show a + (b - a) = b by omega]
    · have ha : a = b + 1 := by omega
      subst ha; simp

private theorem enat_prod_range_mono {s : ℕ → ℕ∞} (hs : ∀ t, s t ≠ 0) :
    Monotone (fun N : ℕ ↦ ∏ t ∈ Finset.range N, s t) := by
  refine monotone_nat_of_le_succ (fun N ↦ ?_)
  rw [Finset.prod_range_succ]
  exact ENat.self_le_mul_right _ (hs N)

private theorem enat_exists_prefix_inj {I : ℕ → Type u} (G : Finset (∀ j, I j)) :
    ∃ N₀ : ℕ, ∀ g₁ ∈ G, ∀ g₂ ∈ G, (∀ j < N₀, g₁ j = g₂ j) → g₁ = g₂ := by
  classical
  induction G using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    rcases ih with ⟨N₁, hN₁⟩
    have hdiff : ∀ b ∈ s, ∃ j, a j ≠ b j := by
      intro b hb
      by_contra hall
      push Not at hall
      exact ha ((funext hall).symm ▸ hb)
    let Ns : Finset ℕ := s.attach.image (fun b ↦ Classical.choose (hdiff b.1 b.2) + 1)
    refine ⟨max N₁ (Ns.sup id), ?_⟩
    intro g₁ hg₁ g₂ hg₂ heq
    rcases Finset.mem_insert.mp hg₁ with rfl | h1 <;>
    rcases Finset.mem_insert.mp hg₂ with rfl | h2
    · rfl
    · exfalso
      let j := Classical.choose (hdiff g₂ h2)
      have hj_lt : j < max N₁ (Ns.sup id) := by
        have hmem : j + 1 ∈ Ns := Finset.mem_image.mpr ⟨⟨g₂, h2⟩, Finset.mem_attach _ _, rfl⟩
        have hle : j + 1 ≤ Ns.sup id := Finset.le_sup (f := id) hmem
        omega
      exact Classical.choose_spec (hdiff g₂ h2) (heq j hj_lt)
    · exfalso
      let j := Classical.choose (hdiff g₁ h1)
      have hj_lt : j < max N₁ (Ns.sup id) := by
        have hmem : j + 1 ∈ Ns := Finset.mem_image.mpr ⟨⟨g₁, h1⟩, Finset.mem_attach _ _, rfl⟩
        have hle : j + 1 ≤ Ns.sup id := Finset.le_sup (f := id) hmem
        omega
      exact Classical.choose_spec (hdiff g₁ h1) (heq j hj_lt).symm
    · exact hN₁ g₁ h1 g₂ h2 (fun j hj ↦ heq j (lt_of_lt_of_le hj (le_max_left _ _)))

private theorem enat_prod_iSup_le {I : ℕ → Type u} (f : (j : ℕ) → I j → ℕ∞) (c : ℕ∞) :
    ∀ (m : ℕ) (a : ℕ∞),
      (∀ F : (j : ℕ) → Finset (I j), (∏ j ∈ Finset.range m, ∑ i ∈ F j, f j i) * a ≤ c) →
      (∏ j ∈ Finset.range m, ⨆ F : Finset (I j), ∑ i ∈ F, f j i) * a ≤ c := by
  classical
  intro m
  induction m with
  | zero =>
    intro a ha
    simpa using ha (fun _ ↦ ∅)
  | succ k ihk =>
    intro a ha
    rw [Finset.prod_range_succ, mul_assoc]
    refine ihk ((⨆ Fk : Finset (I k), ∑ i ∈ Fk, f k i) * a) (fun F ↦ ?_)
    rw [ENat.iSup_mul, ENat.mul_iSup]
    refine iSup_le (fun Fk ↦ ?_)
    have hspec := ha (fun j ↦ if hj : j = k then cast (by rw [hj]) Fk else F j)
    rw [Finset.prod_range_succ] at hspec
    have hleft : (∏ j ∈ Finset.range k,
        ∑ i ∈ (if hj : j = k then cast (by rw [hj]) Fk else F j), f j i) =
        ∏ j ∈ Finset.range k, ∑ i ∈ F j, f j i := by
      refine Finset.prod_congr rfl (fun j hj ↦ ?_)
      have hne : j ≠ k := ne_of_lt (Finset.mem_range.mp hj)
      simp [hne]
    rw [hleft] at hspec
    simpa [mul_assoc] using hspec

noncomputable instance instCompleteStarOmegaSemiringENat :
    CompleteStarOmegaSemiring.{u} ℕ∞ where
  smul_infSum c f := CompleteSemiring.mul_infSum c f
  infSum_smul f c := CompleteSemiring.infSum_mul f c
  infProd := enatInfProd
  infProd_group s b hb0 hb_mono hb_unb := by
    classical
    unfold enatInfProd
    have hzero_iff : (∃ r, listProdRange s (b r) (b (r + 1)) = 0) ↔ ∃ t, s t = 0 := by
      constructor
      · rintro ⟨r, hr⟩
        rw [enat_listProdRange_eq_finset_prod s (b r) (b (r + 1)) (hb_mono (Nat.le_succ r))] at hr
        rw [Finset.prod_eq_zero_iff] at hr
        rcases hr with ⟨k, _, hk⟩
        exact ⟨b r + k, hk⟩
      · rintro ⟨t, ht⟩
        rcases hb_unb (t + 1) with ⟨R, hR⟩
        have hlt : ∃ r, t < b (r + 1) := by
          cases R with
          | zero => omega
          | succ R' => exact ⟨R', by omega⟩
        let r := Nat.find hlt
        have h2 : t < b (r + 1) := Nat.find_spec hlt
        have h1 : b r ≤ t := by
          cases hr : r with
          | zero => rw [hb0]; exact Nat.zero_le t
          | succ r' =>
            have hmin := Nat.find_min hlt (m := r') (by omega)
            omega
        exact ⟨r, listProdRange_eq_zero_of_exists ⟨t, h1, h2, ht⟩⟩
    by_cases hz : ∃ t, s t = 0
    · have hz' := hzero_iff.mpr hz
      simp [hz, hz']
    · have hz' : ¬ ∃ r, listProdRange s (b r) (b (r + 1)) = 0 := fun h ↦ hz (hzero_iff.mp h)
      simp only [hz, hz', ↓reduceIte]
      have hs_ne : ∀ t, s t ≠ 0 := fun t ht ↦ hz ⟨t, ht⟩
      have hprod_eq : ∀ M : ℕ,
          ∏ r ∈ Finset.range M, listProdRange s (b r) (b (r + 1)) =
            ∏ t ∈ Finset.range (b M), s t := by
        intro M
        induction M with
        | zero => simp [hb0]
        | succ M ih =>
          rw [Finset.prod_range_succ, ih, ← listProdRange_zero_comm s (b M),
            listProdRange_mul_listProdRange s (Nat.zero_le _) (hb_mono (Nat.le_succ M)),
            listProdRange_zero_comm s (b (M + 1))]
      simp_rw [hprod_eq]
      apply le_antisymm
      · exact iSup_le (fun M ↦ le_iSup (fun N ↦ ∏ t ∈ Finset.range N, s t) (b M))
      · refine iSup_le (fun N ↦ ?_)
        rcases hb_unb N with ⟨M, hM⟩
        exact le_trans (enat_prod_range_mono hs_ne hM)
          (le_iSup (fun M ↦ ∏ t ∈ Finset.range (b M), s t) M)
  infProd_shift s := by
    classical
    unfold enatInfProd
    by_cases h0 : s 0 = 0
    · have hex : ∃ t, s t = 0 := ⟨0, h0⟩
      simp [h0, hex]
    · by_cases htail : ∃ t, s (t + 1) = 0
      · rcases htail with ⟨t, ht⟩
        have hex : ∃ t', s t' = 0 := ⟨t + 1, ht⟩
        simp [hex, show ∃ t, s (t + 1) = 0 from ⟨t, ht⟩]
      · have hnot : ¬ ∃ t, s t = 0 := by
          rintro ⟨t, ht⟩
          cases t with
          | zero => exact h0 ht
          | succ t' => exact htail ⟨t', ht⟩
        simp only [htail, hnot, ↓reduceIte]
        change s 0 * (⨆ N : ℕ, ∏ t ∈ Finset.range N, s (t + 1)) = _
        rw [ENat.mul_iSup]
        apply le_antisymm
        · refine iSup_le (fun N ↦ ?_)
          rw [mul_comm, ← Finset.prod_range_succ']
          exact le_iSup (fun M ↦ ∏ t ∈ Finset.range M, s t) (N + 1)
        · refine iSup_le (fun N ↦ ?_)
          cases N with
          | zero =>
            calc
              (∏ t ∈ Finset.range 0, s t) = 1 := by simp
              _ ≤ s 0 * ∏ t ∈ Finset.range 0, s (t + 1) := by
                simp only [Finset.prod_range_zero, mul_one]
                exact Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr h0)
              _ ≤ ⨆ M, s 0 * ∏ t ∈ Finset.range M, s (t + 1) :=
                le_iSup (fun M ↦ s 0 * ∏ t ∈ Finset.range M, s (t + 1)) 0
          | succ N' =>
            rw [Finset.prod_range_succ', mul_comm]
            exact le_iSup (fun M ↦ s 0 * ∏ t ∈ Finset.range M, s (t + 1)) N'
  infProd_infSum {I} f := by
    classical
    change enatInfProd (fun j ↦ ⨆ F : Finset (I j), ∑ i ∈ F, f j i) =
      ⨆ G : Finset (∀ j, I j), ∑ g ∈ G, enatInfProd (fun j ↦ f j (g j))
    by_cases hz : ∃ j, (⨆ F : Finset (I j), ∑ i ∈ F, f j i) = 0
    · rcases hz with ⟨j₀, hj₀⟩
      have hLHS : enatInfProd (fun j ↦ ⨆ F : Finset (I j), ∑ i ∈ F, f j i) = 0 := by
        unfold enatInfProd
        have hex : ∃ j, (⨆ F : Finset (I j), ∑ i ∈ F, f j i) = 0 := ⟨j₀, hj₀⟩
        simp only [hex, ↓reduceIte]
      rw [hLHS]
      symm
      apply le_antisymm _ bot_le
      refine iSup_le (fun G ↦ ?_)
      have h0 : ∀ g ∈ G, enatInfProd (fun j ↦ f j (g j)) = 0 := by
        intro g _
        have hfg : f j₀ (g j₀) = 0 := by
          have hle : f j₀ (g j₀) ≤ ⨆ F : Finset (I j₀), ∑ i ∈ F, f j₀ i := by
            simpa using le_iSup (fun F : Finset (I j₀) ↦ ∑ i ∈ F, f j₀ i) {g j₀}
          rw [hj₀] at hle
          exact nonpos_iff_eq_zero.mp hle
        unfold enatInfProd
        have hex : ∃ j, f j (g j) = 0 := ⟨j₀, hfg⟩
        simp only [hex, ↓reduceIte]
      rw [Finset.sum_eq_zero h0]
      exact le_refl 0
    · have hpos : ∀ j, ∃ i : I j, f j i ≠ 0 := by
        intro j
        by_contra hall
        push Not at hall
        apply hz
        refine ⟨j, le_antisymm (iSup_le (fun F ↦ ?_)) bot_le⟩
        simp [hall]
      have hLHS : enatInfProd (fun j ↦ ⨆ F : Finset (I j), ∑ i ∈ F, f j i) =
          ⨆ N : ℕ, ∏ j ∈ Finset.range N, ⨆ F : Finset (I j), ∑ i ∈ F, f j i := by
        unfold enatInfProd
        simp only [hz, ↓reduceIte]
      rw [hLHS]
      apply le_antisymm
      · refine iSup_le (fun M ↦ ?_)
        have hfin : ∀ (F : (j : ℕ) → Finset (I j)),
            ∏ j ∈ Finset.range M, (∑ i ∈ F j, f j i) ≤
              ⨆ G : Finset (∀ j, I j), ∑ g ∈ G, enatInfProd (fun j ↦ f j (g j)) := by
          intro F
          let tail : ∀ j, I j := fun j ↦ Classical.choose (hpos j)
          have htail : ∀ j, f j (tail j) ≠ 0 := fun j ↦ Classical.choose_spec (hpos j)
          let PiF : Finset ((j : Fin M) → I j.1) :=
            Fintype.piFinset (fun j : Fin M ↦ F j.1)
          have hexpand : ∏ j ∈ Finset.range M, (∑ i ∈ F j, f j i) =
              ∑ h ∈ PiF, ∏ j : Fin M, f j.1 (h j) := by
            rw [← Fin.prod_univ_eq_prod_range (fun j ↦ ∑ i ∈ F j, f j i) M]
            exact Finset.prod_univ_sum (t := fun j : Fin M ↦ F j.1) (f := fun j i ↦ f j.1 i)
          rw [hexpand]
          let extFn : ((j : Fin M) → I j.1) → (∀ j : ℕ, I j) := fun h j ↦
            if hj : j < M then h ⟨j, hj⟩ else tail j
          have hext_inj : Function.Injective extFn := by
            intro h₁ h₂ heq
            funext ⟨j, hj⟩
            have := congrFun heq j
            simpa [extFn, hj] using this
          let G : Finset (∀ j, I j) := PiF.map ⟨extFn, hext_inj⟩
          refine le_trans ?_ (le_iSup (fun G' : Finset (∀ j, I j) ↦
            ∑ g ∈ G', enatInfProd (fun j ↦ f j (g j))) G)
          rw [Finset.sum_map]
          refine Finset.sum_le_sum (fun h _ ↦ ?_)
          dsimp only [Function.Embedding.coeFn_mk]
          by_cases hz_h : ∃ j : Fin M, f j.1 (h j) = 0
          · rcases hz_h with ⟨j₀, hj₀⟩
            rw [Finset.prod_eq_zero (Finset.mem_univ j₀) hj₀]
            exact bot_le
          · have hne : ∀ j : ℕ, f j (extFn h j) ≠ 0 := by
              intro j
              by_cases hj : j < M
              · simp only [extFn, hj, ↓reduceDIte]
                intro heq; exact hz_h ⟨⟨j, hj⟩, heq⟩
              · simp only [extFn, hj, ↓reduceDIte]; exact htail j
            have hprod_eq : (∏ j : Fin M, f j.1 (h j)) =
                ∏ j ∈ Finset.range M, f j (extFn h j) := by
              rw [← Fin.prod_univ_eq_prod_range (fun j ↦ f j (extFn h j)) M]
              refine Finset.prod_congr rfl (fun j _ ↦ ?_)
              simp [extFn, j.2]
            rw [hprod_eq]
            unfold enatInfProd
            have hnot_z : ¬ ∃ j, f j (extFn h j) = 0 := by push Not; exact hne
            simp only [hnot_z, ↓reduceIte]
            exact le_iSup (fun K ↦ ∏ j ∈ Finset.range K, f j (extFn h j)) M
        simpa [mul_one] using enat_prod_iSup_le f _ M 1 (fun F ↦ by simpa [mul_one] using hfin F)
      · refine iSup_le (fun G ↦ ?_)
        rcases enat_exists_prefix_inj G with ⟨N₀, hN₀⟩
        let term : (∀ j, I j) → ℕ → ℕ∞ := fun g N ↦
          if ∃ j, f j (g j) = 0 then 0 else ∏ j ∈ Finset.range N, f j (g j)
        have hterm_mono : ∀ g, Monotone (term g) := by
          intro g
          by_cases hzg : ∃ j, f j (g j) = 0
          · intro a b _; simp [term, hzg]
          · intro a b hab
            simp only [term, hzg, ↓reduceIte]
            exact enat_prod_range_mono (fun j hj ↦ hzg ⟨j, hj⟩) hab
        have hterm_sup : ∀ g, enatInfProd (fun j ↦ f j (g j)) = ⨆ N : ℕ, term g N := by
          intro g
          unfold enatInfProd term
          by_cases hzg : ∃ j, f j (g j) = 0 <;> simp [hzg]
        have hsum_sup : ∑ g ∈ G, enatInfProd (fun j ↦ f j (g j)) =
            ⨆ N : ℕ, ∑ g ∈ G, term g N := by
          simp_rw [hterm_sup]
          clear hN₀
          induction G using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.sum_insert ha, ih]
            have hs_mono : Monotone (fun N ↦ ∑ g ∈ s, term g N) :=
              fun x y hxy ↦ Finset.sum_le_sum (fun g _ ↦ hterm_mono g hxy)
            rw [ENat.iSup_add_iSup_of_monotone (hterm_mono a) hs_mono]
            simp_rw [Finset.sum_insert ha]
        rw [hsum_sup]
        refine iSup_le (fun N ↦ ?_)
        let M := max N N₀
        have hleM : ∑ g ∈ G, term g N ≤ ∑ g ∈ G, term g M :=
          Finset.sum_le_sum (fun g _ ↦ hterm_mono g (le_max_left N N₀))
        have hM_bound : ∑ g ∈ G, term g M ≤
            ∏ j ∈ Finset.range M, ⨆ F : Finset (I j), ∑ i ∈ F, f j i := by
          let F : (j : ℕ) → Finset (I j) := fun j ↦ G.image (fun g ↦ g j)
          let PiF : Finset ((j : Fin M) → I j.1) := Fintype.piFinset (fun j : Fin M ↦ F j.1)
          have hterm_le : ∑ g ∈ G, term g M ≤ ∑ g ∈ G, ∏ j : Fin M, f j.1 (g j.1) := by
            refine Finset.sum_le_sum (fun g _ ↦ ?_)
            dsimp only [term]
            split_ifs
            · exact bot_le
            · rw [← Fin.prod_univ_eq_prod_range (fun j ↦ f j (g j)) M]
          have hinj : Set.InjOn (fun (g : ∀ j, I j) (j : Fin M) ↦ g j.1) G := by
            intro g₁ hg₁ g₂ hg₂ heq
            apply hN₀ g₁ hg₁ g₂ hg₂
            intro j hj
            exact congrFun heq ⟨j, lt_of_lt_of_le hj (le_max_right N N₀)⟩
          have hsub : G.image (fun (g : ∀ j, I j) (j : Fin M) ↦ g j.1) ⊆ PiF := by
            intro h hh
            rcases Finset.mem_image.mp hh with ⟨g, hg, rfl⟩
            rw [Fintype.mem_piFinset]
            intro j
            exact Finset.mem_image_of_mem (fun g ↦ g j.1) hg
          have himg := Finset.sum_image
            (f := fun h : (j : Fin M) → I j.1 ↦ ∏ j : Fin M, f j.1 (h j)) hinj
          calc
            ∑ g ∈ G, term g M ≤ ∑ g ∈ G, ∏ j : Fin M, f j.1 (g j.1) := hterm_le
            _ = ∑ h ∈ G.image (fun (g : ∀ j, I j) (j : Fin M) ↦ g j.1),
                  ∏ j : Fin M, f j.1 (h j) := himg.symm
            _ ≤ ∑ h ∈ PiF, ∏ j : Fin M, f j.1 (h j) := Finset.sum_le_sum_of_subset hsub
            _ = ∏ j : Fin M, ∑ i ∈ F j.1, f j.1 i :=
              (Finset.prod_univ_sum (t := fun j : Fin M ↦ F j.1)
                (f := fun j i ↦ f j.1 i)).symm
            _ = ∏ j ∈ Finset.range M, ∑ i ∈ F j, f j i :=
              Fin.prod_univ_eq_prod_range (fun j ↦ ∑ i ∈ F j, f j i) M
            _ ≤ ∏ j ∈ Finset.range M, ⨆ F' : Finset (I j), ∑ i ∈ F', f j i :=
              Finset.prod_le_prod (fun j _ ↦
                le_iSup (fun F' : Finset (I j) ↦ ∑ i ∈ F', f j i) (F j))
        exact le_trans hleM (le_trans hM_bound
          (le_iSup (fun K ↦ ∏ j ∈ Finset.range K, ⨆ F' : Finset (I j), ∑ i ∈ F', f j i) M))

/-- In `ℕ∞`, `a^* = ⊤` for every `a ≠ 0` (`main.tex:954`, where `a ≠ 0` is intended). -/
theorem kstar_enat_ne_zero {a : ℕ∞} (ha : a ≠ 0) : kstar.{u} a = ⊤ := by
  rw [kstar_eq_csum, csum_enat_eq_iSup, eq_top_iff]
  have h1 : (1 : ℕ∞) ≤ a := Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr ha)
  have hpow : ∀ j : ℕ, (1 : ℕ∞) ≤ a ^ j := fun j ↦ one_le_pow₀ h1
  rw [← ENat.iSup_natCast]
  refine iSup_le (fun k ↦ ?_)
  calc
    (k : ℕ∞) = ∑ _j ∈ Finset.range k, (1 : ℕ∞) := by simp
    _ ≤ ∑ j ∈ Finset.range k, a ^ j := Finset.sum_le_sum (fun j _ ↦ hpow j)
    _ ≤ ⨆ F : Finset ℕ, ∑ j ∈ F, a ^ j :=
      le_iSup (fun F : Finset ℕ ↦ ∑ j ∈ F, a ^ j) (Finset.range k)

/-- Summing `1` over any `Small.{u}` type `α` in `ℕ∞` yields `Set.encard (Set.univ : Set α)`. -/
theorem csum_const_one_enat {α : Type v} [Small.{u} α] :
    csum.{u} (fun _ : α ↦ (1 : ℕ∞)) = (Set.univ : Set α).encard := by
  rw [csum_enat_eq_iSup]
  by_cases hfin : (Set.univ : Set α).Finite
  · rw [hfin.encard_eq_coe_toFinset_card]
    apply le_antisymm
    · refine iSup_le (fun F ↦ ?_)
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_le]
      exact Finset.card_le_card (fun x _ ↦ hfin.mem_toFinset.mpr trivial)
    · have hle := le_iSup (fun F : Finset α ↦ ∑ _i ∈ F, (1 : ℕ∞)) hfin.toFinset
      simpa using hle
  · have hinf : (Set.univ : Set α).Infinite := hfin
    rw [hinf.encard_eq, eq_top_iff, ← ENat.iSup_natCast]
    refine iSup_le (fun k ↦ ?_)
    rcases hinf.exists_subset_card_eq k with ⟨F, _, hcard⟩
    have hle := le_iSup (fun F' : Finset α ↦ ∑ _i ∈ F', (1 : ℕ∞)) F
    simpa [hcard] using hle

/-- Summing an indicator `if p x then 1 else 0` in `ℕ∞` yields `{x | p x}.encard`. -/
theorem csum_indicator_one_enat {α : Type v} [Small.{u} α] (p : α → Prop) [DecidablePred p] :
    csum.{u} (fun x : α ↦ if p x then (1 : ℕ∞) else 0) = {x : α | p x}.encard := by
  rw [← csum_subtype_eq_of_support p _ (fun x hx ↦ by simp [hx])]
  have h1 : (fun x : {x : α // p x} ↦ if p x.1 then (1 : ℕ∞) else 0) =
      (fun _ : {x : α // p x} ↦ (1 : ℕ∞)) := by
    funext x; simp [x.2]
  rw [h1, csum_const_one_enat]
  have heq : (Subtype.val '' (Set.univ : Set {x : α // p x})) = {x : α | p x} := by
    ext x; simp
  rw [← heq, Function.Injective.encard_image Subtype.val_injective]

/-- Infinite product in `ℕ∞` of a `{0, 1}`-valued sequence equals `1` if all factors are nonzero
and `0` otherwise. -/
theorem infProd_enat_eq_ite_of_zero_or_one (s : ℕ → ℕ∞) (h01 : ∀ t, s t = 0 ∨ s t = 1)
    [Decidable (∀ t, s t ≠ 0)] :
    CompleteSemiringSemimodulePair.infProd.{u} (S := ℕ∞) (V := ℕ∞) s =
      if ∀ t, s t ≠ 0 then 1 else 0 := by
  classical
  change enatInfProd s = _
  unfold enatInfProd
  split_ifs with h1 h2 h2
  · exfalso; rcases h1 with ⟨t, ht⟩; exact h2 t ht
  · rfl
  · have hones : ∀ t, s t = 1 := fun t ↦ (h01 t).resolve_left (h2 t)
    have hprod : ∀ N : ℕ, ∏ t ∈ Finset.range N, s t = 1 := fun N ↦ by simp [hones]
    simp_rw [hprod]
    exact iSup_const
  · exfalso; apply h2; intro t ht; exact h1 ⟨t, ht⟩

end Papers.arxiv_1701_08703
