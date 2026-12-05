module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Joó, "On partitioning the edges of
   an infinite digraph into directed cycles", arXiv:1704.08830 (v5),
   https://arxiv.org/abs/1704.08830. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.InnerModel.LevyReflection
public import Mathlib.ModelTheory.ElementarySubstructures
public import Papers.arxiv_1704_08830.CountablePartition
public import Papers.arxiv_1704_08830.EdgeConnectivity

import Mathlib.ModelTheory.Skolem
import Mathlib.SetTheory.ZFC.Ordinal

/-!
# Elementary Submodels and ZFC Graph Coding

This module formalizes the set-theoretic elementary submodel machinery from Section 3 of
Attila Joó's paper (`arXiv:1704.08830v5`, *Advances in Combinatorics*, 2021, No. 2,
`doi:10.19086/aic.18702`) together with canonical ZFC encodings of small multigraphs and oriented
multigraphs in `ZFSet.{w}`:

* $\Sigma$-elementary submodels (`IsSigmaElementary`), Levy's Reflection Theorem, the Downward
  Löwenheim–Skolem–Tarski Theorem and its set-theory cardinality corollary, Proposition 3, and
  directed-union preservation (`isSigmaElementary_iUnion_of_directed`).
* Isomorphic transfer of arbitrary multigraphs `G : Graph α β` and orientations `o : G.Orientation`
  to small multigraphs on `ZFSet.{max u v}` (`IsSmallGraph`, `exists_iso_zfGraph`,
  `exists_iso_zfDigraph`) and explicit ZFC set encodings (`encodeGraph`, `encodeDigraph`).

## Main declarations

* `Papers.arxiv_1704_08830.IsSigmaElementary`: finite-formula-list elementarity between `(M, ∈)`
  and the set universe `(ZFSet.{u}, ∈)`.
* `Papers.arxiv_1704_08830.levy_reflection`: Levy's Reflection Theorem.
* `Papers.arxiv_1704_08830.card_formula_nat`,
  `Papers.arxiv_1704_08830.card_formula_set`,
  `Papers.arxiv_1704_08830.downward_lowenheim_skolem_formula`,
  `Papers.arxiv_1704_08830.downward_lowenheim_skolem`,
  `Papers.arxiv_1704_08830.downward_lowenheim_skolem_set`: formula cardinality and Downward
  Löwenheim–Skolem–Tarski Theorem.
* `Papers.arxiv_1704_08830.exists_sigmaElementary_card_eq`: Proposition 3 — existence of
  $\Sigma$-elementary submodels `M ⊇ B` of cardinality `M.card = B.card` for infinite `B`.
* `Papers.arxiv_1704_08830.isSigmaElementary_iUnion_of_directed`: directed unions of
  $\Sigma$-elementary submodels remain $\Sigma$-elementary.
* `Papers.arxiv_1704_08830.IsSmallGraph`, `Papers.arxiv_1704_08830.encodeGraph`,
  `Papers.arxiv_1704_08830.encodeDigraph`, `Papers.arxiv_1704_08830.exists_iso_zfGraph`,
  `Papers.arxiv_1704_08830.exists_iso_zfDigraph`: small ZFC multigraphs, orientations, and
  explicit `ZFSet` encodings.

## Source correspondence

Source file: `Dicycle_Partition.tex` (`arXiv:1704.08830v5`):

* Section 3, Proposition 3 (lines 186--203): `IsSigmaElementary`, `levy_reflection`,
  `card_formula_nat`, `card_formula_set`, `downward_lowenheim_skolem_formula`,
  `downward_lowenheim_skolem`, `downward_lowenheim_skolem_set`, `exists_sigmaElementary_card_eq`.
* Section 4 (lines 342--345, 400--411): `isSigmaElementary_iUnion_of_directed`,
  `exists_iso_zfGraph`, `exists_iso_zfDigraph`, `encodeGraph`, `encodeDigraph`.
-/

public section

namespace Papers.arxiv_1704_08830

open Cardinal FirstOrder FirstOrder.Language Set
open scoped Graph ZFSet

universe u v w u₁ v₁ w'

/-! ### Section 1: Sigma-Elementary Submodels, Reflection, and Löwenheim–Skolem -/

section ElementarySubmodels

/-- A set `M : ZFSet.{u}` is a $\Sigma$-elementary submodel of the set universe if `M`
hereditarily reflects every formula in the finite list `Φ` in `FirstOrder.Language.set`. -/
def IsSigmaElementary (Φ : List (Σ n : ℕ, Language.set.BoundedFormula Empty n))
    (M : ZFSet.{u}) : Prop :=
  ZFClass.ReflectsFormulas Φ (Set.subset_univ (M : ZFClass.{u}))

/-- Definitional unfolding for `IsSigmaElementary`. -/
theorem isSigmaElementary_def (Φ : List (Σ n : ℕ, Language.set.BoundedFormula Empty n))
    (M : ZFSet.{u}) :
    IsSigmaElementary Φ M ↔
      ZFClass.ReflectsFormulas Φ (Set.subset_univ (M : ZFClass.{u})) := by
  exact Iff.rfl

@[simp, grind =]
theorem isSigmaElementary_iff {Φ : List (Σ n : ℕ, Language.set.BoundedFormula Empty n)}
    {M : ZFSet.{u}} :
    IsSigmaElementary Φ M ↔
      ZFClass.ReflectsFormulas Φ (Set.subset_univ (M : ZFClass.{u})) := by
  rw [isSigmaElementary_def]

/-- Inclusion monotonicity of `IsSigmaElementary` in the formula list `Φ`. -/
theorem IsSigmaElementary.mono
    {Φ₁ Φ₂ : List (Σ n : ℕ, Language.set.BoundedFormula Empty n)} {M : ZFSet.{u}}
    (hsub : ∀ p ∈ Φ₁, p ∈ Φ₂) (hM : IsSigmaElementary Φ₂ M) :
    IsSigmaElementary Φ₁ M :=
  isSigmaElementary_iff.mpr fun p hp ↦ isSigmaElementary_iff.mp hM p (hsub p hp)

/-- Concatenation splitting for `IsSigmaElementary`. -/
theorem isSigmaElementary_append
    {Φ₁ Φ₂ : List (Σ n : ℕ, Language.set.BoundedFormula Empty n)} {M : ZFSet.{u}} :
    IsSigmaElementary (Φ₁ ++ Φ₂) M ↔ IsSigmaElementary Φ₁ M ∧ IsSigmaElementary Φ₂ M := by
  simp only [isSigmaElementary_iff, ZFClass.reflectsFormulas_append]

/-- Every formula in `Φ` reflects between `(M, ∈)` and `(ZFSet.{u}, ∈)` when
`IsSigmaElementary Φ M`. -/
theorem IsSigmaElementary.realize_iff
    {Φ : List (Σ n : ℕ, Language.set.BoundedFormula Empty n)} {M : ZFSet.{u}}
    (hM : IsSigmaElementary Φ M) {n : ℕ} (φ : Language.set.BoundedFormula Empty n)
    (hφ : ⟨n, φ⟩ ∈ Φ) (xs : Fin n → (M : ZFClass.{u})) :
    φ.Realize default xs ↔ φ.Realize default (fun i ↦ (xs i).1) := by
  have hrefl := (isSigmaElementary_iff.mp hM ⟨n, φ⟩ hφ).reflectsFormula xs
  rw [← ZFClass.realize_boundedFormula_univ_iff φ default (Set.inclusion _ ∘ xs)] at hrefl
  have hdef : (Subtype.val ∘ (default : Empty → (Set.univ : ZFClass.{u}))) = default :=
    Subsingleton.elim _ _
  have hxs : (Subtype.val ∘ Set.inclusion (Set.subset_univ (M : ZFClass.{u})) ∘ xs) =
      fun i ↦ (xs i).1 := rfl
  rwa [hdef, hxs] at hrefl

/-- **Tarski–Vaught witness extraction** for existential formulas in `Φ`: whenever an existential
subformula or member `ψ.ex` belongs to `Φ` (or `ψ` belongs to a formula whose subformulas appear
in `Φ`) and `ZFSet.{u}` witnesses `ψ` on parameters in `M`, `M` contains a witness `a ∈ M`
satisfying `ψ` in `ZFSet.{u}`. -/
theorem IsSigmaElementary.exists_witness
    {Φ : List (Σ n : ℕ, Language.set.BoundedFormula Empty n)} {M : ZFSet.{u}}
    (hM : IsSigmaElementary Φ M) {n : ℕ} (ψ : Language.set.BoundedFormula Empty (n + 1))
    (hψ : ⟨n, ψ.ex⟩ ∈ Φ) (xs : Fin n → (M : ZFClass.{u}))
    (hex : ∃ a : ZFSet.{u}, ψ.Realize Empty.elim (Fin.snoc (fun i ↦ (xs i).1) a)) :
    ∃ a : ZFSet.{u}, a ∈ M ∧ ψ.Realize Empty.elim (Fin.snoc (fun i ↦ (xs i).1) a) := by
  have hher : ZFClass.HereditarilyReflects ψ.ex (Set.subset_univ (M : ZFClass.{u})) :=
    isSigmaElementary_iff.mp hM ⟨n, ψ.ex⟩ hψ
  have hdef0 : (default : Empty → ZFSet.{u}) = Empty.elim := Subsingleton.elim _ _
  have hexM : ψ.ex.Realize default (fun i ↦ (xs i).1) :=
    BoundedFormula.realize_ex.mpr (hdef0 ▸ hex)
  have hsub : (Subtype.val ∘ (default : Empty → (Set.univ : ZFClass.{u}))) = default :=
    Subsingleton.elim _ _
  have hxs0 : (Subtype.val ∘ Set.inclusion (Set.subset_univ (M : ZFClass.{u})) ∘ xs) =
      fun i ↦ (xs i).1 := rfl
  have hrefl := ((isSigmaElementary_iff.mp hM ⟨n, ψ.ex⟩ hψ).reflectsFormula xs).mpr <| by
    rw [← ZFClass.realize_boundedFormula_univ_iff ψ.ex default (Set.inclusion _ ∘ xs), hsub, hxs0]
    exact hexM
  obtain ⟨a, ha⟩ := BoundedFormula.realize_ex.mp hrefl
  have hψ_her : ZFClass.HereditarilyReflects ψ (Set.subset_univ (M : ZFClass.{u})) := by
    have h1 : ZFClass.HereditarilyReflects ψ.not.all (Set.subset_univ (M : ZFClass.{u})) :=
      (ZFClass.hereditarilyReflects_imp_iff.mp hher).1
    exact (ZFClass.hereditarilyReflects_imp_iff.mp h1.2).1
  have ha' := (hψ_her.reflectsFormula (Fin.snoc xs a)).mp ha
  rw [← ZFClass.realize_boundedFormula_univ_iff ψ default] at ha'
  have hfin : (Subtype.val ∘ Set.inclusion (Set.subset_univ (M : ZFClass.{u})) ∘ Fin.snoc xs a) =
      Fin.snoc (fun i ↦ (xs i).1) a.1 :=
    funext (Fin.lastCases (by simp) fun j ↦ by simp)
  have hsub_elim : (Subtype.val ∘ (default : Empty → (Set.univ : ZFClass.{u}))) = Empty.elim :=
    Subsingleton.elim _ _
  rw [hfin, hsub_elim] at ha'
  exact ⟨a.1, a.2, ha'⟩

/-- **Levy's Reflection Theorem**: for any finite list of formulas `Φ` and any
ordinal `α`, there exists an ordinal `β ≥ α` such that `V_ β` is a $\Sigma$-elementary submodel. -/
theorem levy_reflection (Φ : List (Σ n : ℕ, Language.set.BoundedFormula Empty n))
    (α : Ordinal.{u}) :
    ∃ β : Ordinal.{u}, α ≤ β ∧ IsSigmaElementary Φ (V_ β) := by
  obtain ⟨β, hlt, _, hrefl⟩ := ZFClass.exists_isSuccLimit_gt_reflectsFormulas_vonNeumann Φ α
  exact ⟨β, hlt.le, isSigmaElementary_iff.mpr hrefl⟩

/-- The set `L.Formula ℕ` of first-order `L`-formulas in countably many variables has cardinality
`max ℵ₀ L.card`. -/
theorem card_formula_nat (L : FirstOrder.Language.{u₁, v₁}) :
    #(L.Formula ℕ) = max ℵ₀ L.card := by
  apply le_antisymm
  · have hinj : Function.Injective
        (fun φ : L.Formula ℕ ↦ (⟨0, φ⟩ : (n : ℕ) × L.BoundedFormula ℕ n)) :=
      fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2
    refine (Cardinal.mk_le_of_injective hinj).trans (BoundedFormula.card_le.trans ?_)
    rw [Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.lift_uzero]
    exact max_le (le_max_left _ _)
      (Cardinal.add_le_of_le (le_max_left _ _) (le_max_left _ _) (le_max_right _ _))
  · refine max_le ?_ ?_
    · have hinj_nat : Function.Injective (fun k : ULift.{max u₁ v₁} ℕ ↦
          ((Term.var (Sum.inl k.down) : L.Term (ℕ ⊕ Fin 0)).bdEqual (Term.var (Sum.inl 0)) :
            L.Formula ℕ)) := by
        intro a b h
        injection h with _ h₁ _
        injection h₁ with h₂
        exact ULift.ext (Sum.inl.inj h₂)
      simpa only [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0] using
        Cardinal.mk_le_of_injective hinj_nat
    · have hcard : L.card =
          #(((n : ℕ) × ULift.{v₁} (L.Functions n)) ⊕ ((n : ℕ) × ULift.{u₁} (L.Relations n))) := by
        simp [L.card_eq_card_functions_add_card_relations, Cardinal.mk_sum, Cardinal.mk_sigma,
          Cardinal.mk_uLift]
      rw [hcard]
      refine Cardinal.mk_le_of_injective (f := fun s :
          ((n : ℕ) × ULift.{v₁} (L.Functions n)) ⊕ ((n : ℕ) × ULift.{u₁} (L.Relations n)) ↦
        match s with
        | .inl ⟨n, ⟨f⟩⟩ =>
          BoundedFormula.equal (Term.func f fun i : Fin n ↦ Term.var (Sum.inl i.1))
            (Term.var (Sum.inl 0))
        | .inr ⟨n, ⟨R⟩⟩ =>
          BoundedFormula.rel R fun i : Fin n ↦ Term.var (Sum.inl i.1)) ?_
      rintro (⟨n₁, ⟨f₁⟩⟩ | ⟨n₁, ⟨R₁⟩⟩) (⟨n₂, ⟨f₂⟩⟩ | ⟨n₂, ⟨R₂⟩⟩) h
      · injection h with _ h₁ _
        injection h₁ with hn hf _
        subst hn
        exact congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (congrArg ULift.up (eq_of_heq hf))))
      · cases h
      · cases h
      · injection h with _ hn hR _
        subst hn
        exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (congrArg ULift.up (eq_of_heq hR))))

/-- In the language of set theory, `Language.set.Formula ℕ` is countably infinite (`ℵ₀`). -/
theorem card_formula_set : #(Language.set.Formula ℕ) = ℵ₀ := by
  rw [card_formula_nat, Language.set.card_eq_one]
  exact max_eq_left one_le_aleph0

/-- **Downward Löwenheim–Skolem–Tarski Theorem**: for any first-order
language `L`, `L`-structure `A` with `#(L.Formula ℕ) ≤ #A`, and subset `B ⊆ A`, there exists an
elementary substructure `C` of `A` containing `B` with `#C = #(L.Formula ℕ) + #B`. -/
theorem downward_lowenheim_skolem_formula (L : FirstOrder.Language.{u₁, v₁})
    {A : Type w} [L.Structure A]
    (hA : Cardinal.lift.{w} #(L.Formula ℕ) ≤ Cardinal.lift.{max u₁ v₁} #A)
    (B : Set A) :
    ∃ C : L.ElementarySubstructure A,
      B ⊆ C ∧
      Cardinal.lift.{max u₁ v₁} #C =
        Cardinal.lift.{w} #(L.Formula ℕ) + Cardinal.lift.{max u₁ v₁} #B := by
  let κ : Cardinal.{max (max u₁ v₁) w} :=
    Cardinal.lift.{w} #(L.Formula ℕ) + Cardinal.lift.{max u₁ v₁} #B
  have hF_inf : ℵ₀ ≤ Cardinal.lift.{w} #(L.Formula ℕ) := by
    rw [card_formula_nat, Cardinal.lift_max, Cardinal.lift_aleph0]
    exact le_max_left _ _
  have hκ_inf : ℵ₀ ≤ κ := hF_inf.trans (self_le_add_right _ _)
  have hB_le : Cardinal.lift.{max (max u₁ v₁) w} #B ≤ Cardinal.lift.{w} κ := by
    rw [Cardinal.lift_id'.{w, max (max u₁ v₁) w}, Cardinal.lift_umax.{w, max u₁ v₁}]
    exact le_add_self
  have hL_le : Cardinal.lift.{max (max u₁ v₁) w} L.card ≤ Cardinal.lift.{max u₁ v₁} κ := by
    rw [Cardinal.lift_id'.{max u₁ v₁, max (max u₁ v₁) w}]
    refine le_trans ?_ (self_le_add_right _ _)
    rw [card_formula_nat, Cardinal.lift_max, Cardinal.lift_umax.{max u₁ v₁, w}]
    exact le_max_right _ _
  have hκ_le_A : Cardinal.lift.{w} κ ≤ Cardinal.lift.{max (max u₁ v₁) w} #A := by
    rw [Cardinal.lift_id'.{w, max (max u₁ v₁) w}, Cardinal.lift_umax.{w, max u₁ v₁}]
    have hA_inf : ℵ₀ ≤ Cardinal.lift.{max u₁ v₁} #A := hF_inf.trans hA
    exact Cardinal.add_le_of_le hA_inf hA (Cardinal.lift_le.mpr (Cardinal.mk_set_le B))
  obtain ⟨C, hBC, hC⟩ := L.exists_elementarySubstructure_card_eq B κ hκ_inf hB_le hL_le hκ_le_A
  rw [Cardinal.lift_umax.{w, max u₁ v₁}, Cardinal.lift_id'.{w, max (max u₁ v₁) w}] at hC
  exact ⟨C, hBC, hC⟩

/-- Cardinal-parameterized **Downward Löwenheim–Skolem–Tarski Theorem**: for
any first-order language `L`, `L`-structure `A`, subset `s ⊆ A`, and cardinal `κ` with
`max (#s, L.card) ≤ κ ≤ #A` and `ℵ₀ ≤ κ`, there exists an elementary substructure `E` of `A`
containing `s` with `#E = κ`. -/
theorem downward_lowenheim_skolem (L : FirstOrder.Language.{u₁, v₁})
    {A : Type w} [L.Structure A] (s : Set A) (κ : Cardinal.{w'})
    (hκ : ℵ₀ ≤ κ)
    (hs : Cardinal.lift.{w'} #s ≤ Cardinal.lift.{w} κ)
    (hL : Cardinal.lift.{w'} L.card ≤ Cardinal.lift.{max u₁ v₁} κ)
    (hA : Cardinal.lift.{w} κ ≤ Cardinal.lift.{w'} #A) :
    ∃ E : L.ElementarySubstructure A, s ⊆ E ∧ Cardinal.lift.{w'} #E = Cardinal.lift.{w} κ :=
  L.exists_elementarySubstructure_card_eq s κ hκ hs hL hA

/-- Set-theoretic specialization of Downward Löwenheim–Skolem: since
`Language.set.card = 1 ≤ ℵ₀`, any infinite subset `s` of a `Language.set`-structure `A` admits
an elementary substructure `E ⊇ s` of cardinality `#E = #s`. -/
theorem downward_lowenheim_skolem_set {A : Type w} [Language.set.Structure A]
    (s : Set A) (hs : ℵ₀ ≤ #s) :
    ∃ E : Language.set.ElementarySubstructure A, s ⊆ E ∧ #E = #s := by
  have hL : Cardinal.lift.{w} Language.set.card ≤ Cardinal.lift.{0} #s := by
    simpa [Language.set.card_eq_one] using one_le_aleph0.trans hs
  obtain ⟨E, hsE, hcard⟩ :=
    Language.set.exists_elementarySubstructure_card_eq s #s hs le_rfl hL
      (Cardinal.lift_le.mpr (Cardinal.mk_set_le s))
  rw [Cardinal.lift_id, Cardinal.lift_id] at hcard
  exact ⟨E, hsE, hcard⟩

private theorem reflectsFormula_trans {n : ℕ} {φ : Language.set.BoundedFormula Empty n}
    {W₁ W₂ W₃ : ZFClass.{u}} {h₁₂ : W₁ ⊆ W₂} {h₂₃ : W₂ ⊆ W₃}
    (hr₁₂ : ZFClass.ReflectsFormula φ h₁₂) (hr₂₃ : ZFClass.ReflectsFormula φ h₂₃) :
    ZFClass.ReflectsFormula φ (h₁₂.trans h₂₃) := fun xs ↦ by
  refine (hr₁₂ xs).trans ?_
  simpa [Function.comp_def] using hr₂₃ (Set.inclusion h₁₂ ∘ xs)

private theorem hereditarilyReflects_trans :
    ∀ {n : ℕ} (φ : Language.set.BoundedFormula Empty n)
      {W₁ W₂ W₃ : ZFClass.{u}} {h₁₂ : W₁ ⊆ W₂} {h₂₃ : W₂ ⊆ W₃},
      ZFClass.HereditarilyReflects φ h₁₂ → ZFClass.HereditarilyReflects φ h₂₃ →
        ZFClass.HereditarilyReflects φ (h₁₂.trans h₂₃)
  | _, .falsum, _, _, _, _, _, _, _ => ZFClass.hereditarilyReflects_falsum _
  | _, .equal _ _, _, _, _, _, _, _, _ => ZFClass.hereditarilyReflects_equal _ _ _
  | _, .rel _ _, _, _, _, _, _, _, _ => ZFClass.hereditarilyReflects_rel _ _ _
  | _, .imp φ₁ φ₂, _, _, _, _, _, h₁, h₂ => by
    rw [ZFClass.hereditarilyReflects_imp_iff] at h₁ h₂ ⊢
    exact ⟨hereditarilyReflects_trans φ₁ h₁.1 h₂.1, hereditarilyReflects_trans φ₂ h₁.2 h₂.2⟩
  | _, .all ψ, _, _, _, _, _, h₁, h₂ => by
    rw [ZFClass.hereditarilyReflects_all_iff] at h₁ h₂ ⊢
    exact ⟨reflectsFormula_trans h₁.1 h₂.1, hereditarilyReflects_trans ψ h₁.2 h₂.2⟩

private theorem hereditarilyReflects_of_forall_reflectsFormula :
    ∀ {n : ℕ} (φ : Language.set.BoundedFormula Empty n) {W₁ W₂ : ZFClass.{u}} {h₁₂ : W₁ ⊆ W₂},
      (∀ {m : ℕ} (ψ : Language.set.BoundedFormula Empty m), ZFClass.ReflectsFormula ψ h₁₂) →
        ZFClass.HereditarilyReflects φ h₁₂
  | _, .falsum, _, _, _, _ => ZFClass.hereditarilyReflects_falsum _
  | _, .equal _ _, _, _, _, _ => ZFClass.hereditarilyReflects_equal _ _ _
  | _, .rel _ _, _, _, _, _ => ZFClass.hereditarilyReflects_rel _ _ _
  | _, .imp φ₁ φ₂, _, _, _, H =>
    ZFClass.hereditarilyReflects_imp_iff.mpr
      ⟨hereditarilyReflects_of_forall_reflectsFormula φ₁ H,
        hereditarilyReflects_of_forall_reflectsFormula φ₂ H⟩
  | _, .all ψ, _, _, _, H =>
    ⟨H ψ.all, hereditarilyReflects_of_forall_reflectsFormula ψ H⟩

/-- **Proposition 3**: for every finite formula list `Φ` and every
infinite set `B : ZFSet.{u}`, there exists a $\Sigma$-elementary submodel `M : ZFSet.{u}` with
`B ⊆ M` and `M.card = B.card`. -/
theorem exists_sigmaElementary_card_eq
    (Φ : List (Σ n : ℕ, Language.set.BoundedFormula Empty n))
    {B : ZFSet.{u}} (hB : ℵ₀ ≤ B.card) :
    ∃ M : ZFSet.{u}, B ⊆ M ∧ M.card = B.card ∧ IsSigmaElementary Φ M := by
  obtain ⟨β, hβ_le, hVβ⟩ := levy_reflection Φ B.rank
  have hBVβ : B ⊆ V_ β :=
    (ZFSet.subset_vonNeumann_self B).trans (ZFSet.vonNeumann_subset_of_le hβ_le)
  let A : ZFClass.{u} := (V_ β : ZFClass.{u})
  let s : Set A := {x : A | x.1 ∈ B}
  let eqv_sB : s ≃ ↥B :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, hBVβ y.2⟩, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hs_card : #s = Cardinal.lift.{u + 1, u} B.card :=
    (Cardinal.mk_congr eqv_sB).trans ZFSet.cardinalMk_coe_sort
  obtain ⟨E, hsE, hEcard⟩ :=
    downward_lowenheim_skolem_set s (hs_card ▸ Cardinal.aleph0_le_lift.mpr hB)
  let M : ZFSet.{u} := (V_ β).sep fun x ↦ ∃ hx : x ∈ V_ β, (⟨x, hx⟩ : A) ∈ E
  have hBM : B ⊆ M := fun x hxB ↦
    ZFSet.mem_sep.mpr ⟨hBVβ hxB, ⟨hBVβ hxB, hsE (show (⟨x, hBVβ hxB⟩ : A) ∈ s from hxB)⟩⟩
  let eqv_ME : ↥M ≃ ↥E :=
    { toFun := fun x ↦
        ⟨⟨x.1, (ZFSet.mem_sep.mp x.2).1⟩, by
          obtain ⟨hx, ha⟩ := (ZFSet.mem_sep.mp x.2).2
          exact ha⟩
      invFun := fun y ↦ ⟨y.1.1, ZFSet.mem_sep.mpr ⟨y.1.2, ⟨y.1.2, y.2⟩⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hMcard : M.card = B.card := by
    apply Cardinal.lift_inj.{u, u + 1}.mp
    rw [← ZFSet.cardinalMk_coe_sort, Cardinal.mk_congr eqv_ME, hEcard, hs_card]
  have hMA : (M : ZFClass.{u}) ⊆ A := fun _ hx ↦ (ZFSet.mem_sep.mp hx).1
  let eME : (M : ZFClass.{u}) ≃[Language.set] E :=
    { toEquiv := eqv_ME
      map_fun' := @fun _ f _ ↦ isEmptyElim f
      map_rel' := @fun _ R _ ↦ by cases R; rfl }
  have hRefl_MA : ∀ {m : ℕ} (ψ : Language.set.BoundedFormula Empty m),
      ZFClass.ReflectsFormula ψ hMA := by
    intro m ψ xs
    have h1 : ψ.Realize default xs ↔ ψ.Realize default (eME ∘ xs) := by
      have h' := (StrongHomClass.realize_boundedFormula eME ψ (v := default) (xs := xs)).symm
      rwa [Subsingleton.elim (eME ∘ default) default] at h'
    have h2 : ψ.Realize default (eME ∘ xs) ↔
        ψ.Realize (default : Empty → A) (E.subtype ∘ (eME ∘ xs)) := by
      have h' := (E.subtype.map_boundedFormula ψ Empty.elim (eME ∘ xs)).symm
      rw [Subsingleton.elim (Empty.elim : Empty → E) default,
        Subsingleton.elim (E.subtype ∘ (default : Empty → E)) default] at h'
      exact h'
    refine h1.trans (h2.trans ?_)
    have hcomp : E.subtype ∘ (eME ∘ xs) = Set.inclusion hMA ∘ xs := by ext i; rfl
    rw [hcomp]
  have hM_elem : IsSigmaElementary Φ M := by
    rw [isSigmaElementary_iff]; intro p hp
    have hHer1 : ZFClass.HereditarilyReflects p.2 hMA :=
      hereditarilyReflects_of_forall_reflectsFormula p.2 hRefl_MA
    have hHer2 : ZFClass.HereditarilyReflects p.2 (Set.subset_univ A) :=
      isSigmaElementary_iff.mp hVβ p hp
    exact hereditarilyReflects_trans p.2 hHer1 hHer2
  exact ⟨M, hBM, hMcard, hM_elem⟩

private theorem exists_upper_bound_fin_of_directed {ι : Type*} [Nonempty ι]
    {M : ι → ZFSet.{u}} (hdir : ∀ i j : ι, ∃ k : ι, M i ⊆ M k ∧ M j ⊆ M k)
    {U : ZFSet.{u}} (hU : ∀ x ∈ U, ∃ i : ι, x ∈ M i) :
    ∀ {n : ℕ} (xs : Fin n → (U : ZFClass.{u})), ∃ i : ι, ∀ k : Fin n, (xs k).1 ∈ M i
  | 0, _ => let ⟨i₀⟩ := ‹Nonempty ι›; ⟨i₀, fun k ↦ k.elim0⟩
  | n + 1, xs => by
    obtain ⟨i₁, hi₁⟩ := exists_upper_bound_fin_of_directed hdir hU (xs ∘ Fin.castSucc)
    obtain ⟨i₂, hi₂⟩ := hU (xs (Fin.last n)).1 (xs (Fin.last n)).2
    obtain ⟨k, hik₁, hik₂⟩ := hdir i₁ i₂
    exact ⟨k, Fin.lastCases (hik₂ hi₂) fun j ↦ hik₁ (hi₁ j)⟩

/-- Directed unions of $\Sigma$-elementary submodels remain $\Sigma$-elementary. -/
theorem isSigmaElementary_iUnion_of_directed
    (Φ : List (Σ n : ℕ, Language.set.BoundedFormula Empty n))
    {ι : Type*} [Nonempty ι] {M : ι → ZFSet.{u}}
    (hdir : ∀ i j : ι, ∃ k : ι, M i ⊆ M k ∧ M j ⊆ M k)
    (hM : ∀ i : ι, IsSigmaElementary Φ (M i))
    {U : ZFSet.{u}} (hUM : ∀ i : ι, M i ⊆ U) (hU : ∀ x ∈ U, ∃ i : ι, x ∈ M i) :
    IsSigmaElementary Φ U := by
  rw [isSigmaElementary_iff, ZFClass.reflectsFormulas_iff_forall_allSubformulas]
  intro p hp q hq xs ⟨b, hb⟩
  obtain ⟨i, hi⟩ := exists_upper_bound_fin_of_directed hdir hU xs
  let xs_i : Fin q.1 → (M i : ZFClass.{u}) := fun k ↦ ⟨(xs k).1, hi k⟩
  have hxs_eq : Set.inclusion (Set.subset_univ (M i : ZFClass.{u})) ∘ xs_i =
      Set.inclusion (Set.subset_univ (U : ZFClass.{u})) ∘ xs := rfl
  have htv := (ZFClass.reflectsFormulas_iff_forall_allSubformulas.mp
    (isSigmaElementary_iff.mp (hM i))) p hp q hq xs_i ⟨b, hxs_eq ▸ hb⟩
  obtain ⟨a, ha⟩ := htv
  refine ⟨⟨a.1, hUM i a.2⟩, ?_⟩
  simpa [hxs_eq] using ha

end ElementarySubmodels

/-! ### Section 2: Small Multigraphs on `ZFSet` and Explicit ZFC Encodings -/

section ZFSetGraphCoding

/-- A multigraph `H : Graph ZFSet.{w} ZFSet.{w}` is `w`-small when both its vertex set and edge
set are `Small.{w}`. -/
def IsSmallGraph (H : Graph ZFSet.{w} ZFSet.{w}) : Prop := Small.{w} V(H) ∧ Small.{w} E(H)

/-- Definitional unfolding for `IsSmallGraph`. -/
theorem isSmallGraph_def (H : Graph ZFSet.{w} ZFSet.{w}) :
    IsSmallGraph H ↔ Small.{w} V(H) ∧ Small.{w} E(H) := by
  exact Iff.rfl

@[simp, grind =]
theorem isSmallGraph_iff {H : Graph ZFSet.{w} ZFSet.{w}} :
    IsSmallGraph H ↔ Small.{w} V(H) ∧ Small.{w} E(H) := by
  rw [isSmallGraph_def]

/-- Deleting an arbitrary edge set preserves `IsSmallGraph`. -/
theorem IsSmallGraph.deleteEdges {H : Graph ZFSet.{w} ZFSet.{w}} (hH : IsSmallGraph H)
    (F : Set ZFSet.{w}) : IsSmallGraph (H.deleteEdges F) := by
  have hV : Small.{w} V(H) := (isSmallGraph_iff.mp hH).1
  have hE : Small.{w} E(H) := (isSmallGraph_iff.mp hH).2
  refine isSmallGraph_iff.mpr ⟨by simpa using hV, ?_⟩
  exact small_of_injective (f := fun e : E(H.deleteEdges F) ↦
    (⟨e.1, H.deleteEdges_le.edgeSet_mono e.2⟩ : E(H))) fun e₁ e₂ h ↦
    Subtype.ext (congrArg (Subtype.val : E(H) → ZFSet.{w}) h)

/-- Canonical `ZFSet.{w}` encoding the vertex set `V(H)` of a small multigraph `H`. -/
noncomputable def encodeVertexSet (H : Graph ZFSet.{w} ZFSet.{w}) (hH : IsSmallGraph H) :
    ZFSet.{w} :=
  have _ : Small.{w} V(H) := (isSmallGraph_iff.mp hH).1
  ZFSet.range fun x : Shrink.{w} V(H) ↦ ((equivShrink V(H)).symm x).1

/-- Membership in `encodeVertexSet H hH` coincides with membership in `V(H)`. -/
@[simp, grind =]
theorem mem_encodeVertexSet_iff {H : Graph ZFSet.{w} ZFSet.{w}} {hH : IsSmallGraph H}
    {x : ZFSet.{w}} :
    x ∈ encodeVertexSet H hH ↔ x ∈ V(H) := by
  have _ : Small.{w} V(H) := (isSmallGraph_iff.mp hH).1
  simp only [encodeVertexSet, ZFSet.mem_range]
  exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ ((equivShrink V(H)).symm k).2,
    fun hx ↦ ⟨equivShrink V(H) ⟨x, hx⟩, by simp⟩⟩

/-- Canonical `ZFSet.{w}` encoding the edge set `E(H)` of a small multigraph `H`. -/
noncomputable def encodeEdgeSet (H : Graph ZFSet.{w} ZFSet.{w}) (hH : IsSmallGraph H) :
    ZFSet.{w} :=
  have _ : Small.{w} E(H) := (isSmallGraph_iff.mp hH).2
  ZFSet.range fun e : Shrink.{w} E(H) ↦ ((equivShrink E(H)).symm e).1

/-- Membership in `encodeEdgeSet H hH` coincides with membership in `E(H)`. -/
@[simp, grind =]
theorem mem_encodeEdgeSet_iff {H : Graph ZFSet.{w} ZFSet.{w}} {hH : IsSmallGraph H}
    {e : ZFSet.{w}} :
    e ∈ encodeEdgeSet H hH ↔ e ∈ E(H) := by
  have _ : Small.{w} E(H) := (isSmallGraph_iff.mp hH).2
  simp only [encodeEdgeSet, ZFSet.mem_range]
  exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ ((equivShrink E(H)).symm k).2,
    fun he ↦ ⟨equivShrink E(H) ⟨e, he⟩, by simp⟩⟩

/-- Canonical `ZFSet.{w}` encoding all incidence triples `(e, (x, y))` of `H`. -/
noncomputable def encodeLinkSet (H : Graph ZFSet.{w} ZFSet.{w}) (hH : IsSmallGraph H) :
    ZFSet.{w} :=
  (ZFSet.prod (encodeEdgeSet H hH)
    (ZFSet.prod (encodeVertexSet H hH) (encodeVertexSet H hH))).sep
    fun p ↦ ∃ e x y, p = ZFSet.pair e (ZFSet.pair x y) ∧ H.IsLink e x y

/-- Pair membership in `encodeLinkSet H hH` characterizes `H.IsLink`. -/
@[simp, grind =]
theorem pair_mem_encodeLinkSet_iff {H : Graph ZFSet.{w} ZFSet.{w}} {hH : IsSmallGraph H}
    {e x y : ZFSet.{w}} :
    ZFSet.pair e (ZFSet.pair x y) ∈ encodeLinkSet H hH ↔ H.IsLink e x y := by
  simp only [encodeLinkSet, ZFSet.mem_sep, ZFSet.pair_mem_prod, mem_encodeEdgeSet_iff,
    mem_encodeVertexSet_iff, ZFSet.pair_inj]
  refine ⟨fun ⟨_, e', x', y', ⟨he, hx, hy⟩, hl⟩ ↦ by subst he hx hy; exact hl,
    fun hl ↦ ⟨⟨hl.edge_mem, hl.left_mem, hl.right_mem⟩, e, x, y, ⟨rfl, rfl, rfl⟩, hl⟩⟩

/-- Every element of `encodeLinkSet H hH` is of the form `ZFSet.pair e (ZFSet.pair x y)` with
`H.IsLink e x y`. -/
theorem exists_of_mem_encodeLinkSet {H : Graph ZFSet.{w} ZFSet.{w}} {hH : IsSmallGraph H}
    {p : ZFSet.{w}} (hp : p ∈ encodeLinkSet H hH) :
    ∃ e x y : ZFSet.{w}, p = ZFSet.pair e (ZFSet.pair x y) ∧ H.IsLink e x y :=
  (ZFSet.mem_sep.mp hp).2

/-- Canonical `ZFSet.{w}` encoding of a small undirected multigraph `H`:
`ZFSet.pair (encodeVertexSet H hH) (encodeLinkSet H hH)`. -/
noncomputable def encodeGraph (H : Graph ZFSet.{w} ZFSet.{w}) (hH : IsSmallGraph H) : ZFSet.{w} :=
  ZFSet.pair (encodeVertexSet H hH) (encodeLinkSet H hH)

/-- Definitional unfolding for `encodeGraph`. -/
theorem encodeGraph_def (H : Graph ZFSet.{w} ZFSet.{w}) (hH : IsSmallGraph H) :
    encodeGraph H hH = ZFSet.pair (encodeVertexSet H hH) (encodeLinkSet H hH) := by
  rfl

/-- Canonical `ZFSet.{w}` encoding of all directed arc triples `(e, (tail e, head e))` of `o`. -/
noncomputable def encodeArcSet {H : Graph ZFSet.{w} ZFSet.{w}} (o : H.Orientation)
    (hH : IsSmallGraph H) : ZFSet.{w} :=
  have _ : Small.{w} E(H) := (isSmallGraph_iff.mp hH).2
  ZFSet.range fun e : Shrink.{w} E(H) ↦
    let e' := (equivShrink E(H)).symm e
    ZFSet.pair e'.1 (ZFSet.pair (o.tail e').1 (o.head e').1)

/-- Pair membership in `encodeArcSet o hH` characterizes oriented arcs of `o`. -/
@[simp, grind =]
theorem pair_mem_encodeArcSet_iff {H : Graph ZFSet.{w} ZFSet.{w}} {o : H.Orientation}
    {hH : IsSmallGraph H} {e x y : ZFSet.{w}} :
    ZFSet.pair e (ZFSet.pair x y) ∈ encodeArcSet o hH ↔
      ∃ he : e ∈ E(H), (o.tail ⟨e, he⟩ : ZFSet.{w}) = x ∧
        (o.head ⟨e, he⟩ : ZFSet.{w}) = y := by
  have _ : Small.{w} E(H) := (isSmallGraph_iff.mp hH).2
  simp only [encodeArcSet, ZFSet.mem_range, ZFSet.pair_inj]
  constructor
  · rintro ⟨k, hk, hx, hy⟩
    have he : e ∈ E(H) := hk ▸ ((equivShrink E(H)).symm k).2
    have heq : (equivShrink E(H)).symm k = ⟨e, he⟩ := Subtype.ext hk
    exact ⟨he, heq ▸ hx, heq ▸ hy⟩
  · rintro ⟨he, rfl, rfl⟩
    refine ⟨equivShrink E(H) ⟨e, he⟩, ?_⟩
    simp

/-- Every element of `encodeArcSet o hH` is a triple `ZFSet.pair e (ZFSet.pair x y)` encoding an
oriented edge `e` from `x` to `y`. -/
theorem exists_of_mem_encodeArcSet {H : Graph ZFSet.{w} ZFSet.{w}} {o : H.Orientation}
    {hH : IsSmallGraph H} {p : ZFSet.{w}} (hp : p ∈ encodeArcSet o hH) :
    ∃ (e x y : ZFSet.{w}) (he : e ∈ E(H)),
      p = ZFSet.pair e (ZFSet.pair x y) ∧
        (o.tail ⟨e, he⟩ : ZFSet.{w}) = x ∧ (o.head ⟨e, he⟩ : ZFSet.{w}) = y := by
  have _ : Small.{w} E(H) := (isSmallGraph_iff.mp hH).2
  obtain ⟨k, rfl⟩ := ZFSet.mem_range.mp hp
  let e' := (equivShrink E(H)).symm k
  exact ⟨e'.1, (o.tail e').1, (o.head e').1, e'.2, rfl, rfl, rfl⟩

/-- Canonical `ZFSet.{w}` encoding of a small oriented multigraph `(H, o)`:
`ZFSet.pair (encodeGraph H hH) (encodeArcSet o hH)`. -/
noncomputable def encodeDigraph {H : Graph ZFSet.{w} ZFSet.{w}} (o : H.Orientation)
    (hH : IsSmallGraph H) : ZFSet.{w} :=
  ZFSet.pair (encodeGraph H hH) (encodeArcSet o hH)

/-- Definitional unfolding for `encodeDigraph`. -/
theorem encodeDigraph_def {H : Graph ZFSet.{w} ZFSet.{w}} (o : H.Orientation)
    (hH : IsSmallGraph H) :
    encodeDigraph o hH = ZFSet.pair (encodeGraph H hH) (encodeArcSet o hH) := by
  rfl

/-- Every multigraph `G : Graph α β` (`α : Type u`, `β : Type v`) is isomorphic to a small
multigraph `G' : Graph ZFSet.{max u v} ZFSet.{max u v}`. -/
theorem exists_iso_zfGraph {α : Type u} {β : Type v} (G : Graph α β) :
    ∃ (G' : Graph ZFSet.{max u v} ZFSet.{max u v}),
      Nonempty (G.Iso G') ∧ IsSmallGraph G' := by
  let S : Type (max u v) := ULift.{max u v, u} V(G) ⊕ ULift.{max u v, v} E(G)
  let emb : S ↪ ZFSet.{max u v} :=
    { toFun := fun s ↦ (Ordinal.typein (WellOrderingRel (α := S)) s).toZFSet
      inj' := fun s₁ s₂ h ↦
        Ordinal.typein_injective WellOrderingRel (Ordinal.toZFSet_injective h) }
  let vEmb : V(G) ↪ ZFSet.{max u v} :=
    ⟨fun x ↦ emb (.inl ⟨x⟩), fun _ _ h ↦ by
      have h1 := emb.injective h; cases h1; rfl⟩
  let eEmb : E(G) ↪ ZFSet.{max u v} :=
    ⟨fun e ↦ emb (.inr ⟨e⟩), fun _ _ h ↦ by
      have h1 := emb.injective h; cases h1; rfl⟩
  let G' : Graph ZFSet.{max u v} ZFSet.{max u v} :=
    { vertexSet := Set.range vEmb
      edgeSet := Set.range eEmb
      IsLink := fun e x y ↦
        ∃ (eG : E(G)) (xG yG : V(G)),
          e = eEmb eG ∧ x = vEmb xG ∧ y = vEmb yG ∧ G.IsLink eG.1 xG.1 yG.1
      isLink_symm := fun _ _ ↦ ⟨fun _ _ ⟨eG, xG, yG, he, hx, hy, hl⟩ ↦
        ⟨eG, yG, xG, he, hy, hx, hl.symm⟩⟩
      eq_or_eq_of_isLink_of_isLink := fun _ _ _ _ _ ⟨e₁, x₁, y₁, he₁, hx₁, hy₁, hl₁⟩
          ⟨e₂, x₂, y₂, he₂, hx₂, hy₂, hl₂⟩ ↦ by
        have heq : e₁ = e₂ := eEmb.injective (he₁.symm.trans he₂)
        subst heq
        rcases hl₁.left_eq_or_eq hl₂ with h1 | h1
        · exact .inl (hx₁.trans (congrArg vEmb (Subtype.ext h1) |>.trans hx₂.symm))
        · exact .inr (hx₁.trans (congrArg vEmb (Subtype.ext h1) |>.trans hy₂.symm))
      edge_mem_iff_exists_isLink := fun e ↦
        ⟨fun ⟨eG, he⟩ ↦ by
          subst he
          obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet eG.2
          exact ⟨vEmb ⟨x, hxy.left_mem⟩, vEmb ⟨y, hxy.right_mem⟩, eG, ⟨x, hxy.left_mem⟩,
            ⟨y, hxy.right_mem⟩, rfl, rfl, rfl, hxy⟩,
         fun ⟨_, _, eG, _, _, he, _⟩ ↦ ⟨eG, he.symm⟩⟩
      left_mem_of_isLink := fun _ _ _ ⟨_, xG, _, _, hx, _, _⟩ ↦ ⟨xG, hx.symm⟩ }
  let vEquiv : V(G) ≃ V(G') := Equiv.ofInjective vEmb vEmb.injective
  let eEquiv : E(G) ≃ E(G') := Equiv.ofInjective eEmb eEmb.injective
  let Φ : G.Iso G' :=
    { vertexEquiv := vEquiv
      edgeEquiv := eEquiv
      map_isLink_iff := fun e x y ↦ by
        constructor
        · rintro ⟨e', x', y', he', hx', hy', hl'⟩
          have heq : e = e' := eEmb.injective he'
          have hxq : x = x' := vEmb.injective hx'
          have hyq : y = y' := vEmb.injective hy'
          subst heq hxq hyq
          exact hl'
        · intro hl
          exact ⟨e, x, y, rfl, rfl, rfl, hl⟩ }
  have hSmallV : Small.{max u v} V(G') := by
    refine small_of_injective (f := fun x : V(G') ↦ ULift.up.{max u v, u} (vEquiv.symm x)) ?_
    intro x₁ x₂ h
    exact vEquiv.symm.injective (congrArg ULift.down h)
  have hSmallE : Small.{max u v} E(G') := by
    refine small_of_injective (f := fun e : E(G') ↦ ULift.up.{max u v, v} (eEquiv.symm e)) ?_
    intro e₁ e₂ h
    exact eEquiv.symm.injective (congrArg ULift.down h)
  exact ⟨G', ⟨Φ⟩, isSmallGraph_iff.mpr ⟨hSmallV, hSmallE⟩⟩

/-- Every oriented multigraph `(G, o)` (`α : Type u`, `β : Type v`) admits an orientation-preserving
isomorphism `Φ : G.Iso G'` to a small oriented multigraph `(G', o')` on `ZFSet.{max u v}`. -/
theorem exists_iso_zfDigraph {α : Type u} {β : Type v} {G : Graph α β} (o : G.Orientation) :
    ∃ (G' : Graph ZFSet.{max u v} ZFSet.{max u v}) (o' : G'.Orientation) (Φ : G.Iso G'),
      IsSmallGraph G' ∧ ∀ e : E(G), Φ.vertexEquiv (o.tail e) = o'.tail (Φ.edgeEquiv e) := by
  obtain ⟨G', ⟨Φ⟩, hSmall⟩ := exists_iso_zfGraph G
  let o' : G'.Orientation :=
    { tail := fun e' ↦ Φ.vertexEquiv (o.tail (Φ.edgeEquiv.symm e'))
      head := fun e' ↦ Φ.vertexEquiv (o.head (Φ.edgeEquiv.symm e'))
      isLink := fun e' ↦ by
        have hl := (Φ.map_isLink_iff (Φ.edgeEquiv.symm e')
          (o.tail (Φ.edgeEquiv.symm e')) (o.head (Φ.edgeEquiv.symm e'))).mpr
          (o.isLink (Φ.edgeEquiv.symm e'))
        simpa using hl }
  exact ⟨G', o', Φ, hSmall, fun e ↦ by simp [o']⟩

end ZFSetGraphCoding

end Papers.arxiv_1704_08830
