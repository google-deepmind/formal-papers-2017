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

public import Cslib.Computability.Languages.OmegaLanguage
public import Cslib.Foundations.Data.OmegaSequence.Defs
public import Mathlib.Computability.Language
public import Papers.arxiv_1701_08703.ConcreteSemirings

import Cslib.Foundations.Data.OmegaSequence.Init
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Formal Power Series `(S ≪ α^* ≫, S ≪ α^ω ≫)` and Language Isomorphisms

This module formalizes the complete semiring-semimodule pair `(S ≪ α^* ≫, S ≪ α^ω ≫)` of formal
power series over finite and infinite words (Ésik–Kuich [MAT, Thm. 5.5.5], `main.tex:827-829`),
the polynomial subsets `S ⟨α ∪ {ε}⟩` and `{0, 1} ⟨α ∪ {ε}⟩`, and the canonical Boolean language
isomorphisms (`main.tex:1046-1048`).

## Main definitions

- `FormalPowerSeries`: formal power series `S ≪ α^* ≫` over `List α`.
- `OmegaPowerSeries`: formal `ω`-power series `S ≪ α^ω ≫` over `Cslib.ωSequence α`.
- `IsOmegaFactorization`: factorization `u_0 u_1 ... = w` of an `ω`-word `w ∈ α^ω` into finite
  words with infinitely many nonempty factors.
- `ShortSeries`: polynomial subset `S ⟨α ∪ {ε}⟩` of finitely supported series of word length `≤ 1`.
- `ZeroOneShortSeries`: `{0, 1} ⟨α ∪ {ε}⟩ ⊆ ℕ∞ ≪ α^* ≫`.
- `boolSeriesEquivLanguage` and `boolOmegaSeriesEquivOmegaLanguage`: canonical isomorphisms
  `𝔹 ≪ α^* ≫ ≃ Language α` and `𝔹 ≪ α^ω ≫ ≃ Cslib.ωLanguage α`.

## Main results

- `instCompleteSemiringSemimodulePairPowerSeries`: `(S ≪ α^* ≫, S ≪ α^ω ≫)` is a complete
  semiring-semimodule pair whenever `S` is a complete star-omega semiring.
-/

public section

namespace Papers.arxiv_1701_08703

universe u v w

/-- Formal power series `S ≪ α^* ≫` over finite words `List α` (`main.tex:827-829`). -/
@[ext]
structure FormalPowerSeries (S : Type w) (α : Type u) where
  /-- Coefficient `(r, w) ∈ S` of the word `w ∈ α^*`. -/
  coeff : List α → S

instance {S : Type w} {α : Type u} : FunLike (FormalPowerSeries S α) (List α) S where
  coe := FormalPowerSeries.coeff
  coe_injective _ _ h := FormalPowerSeries.ext h

@[simp]
theorem FormalPowerSeries.mk_apply {S : Type w} {α : Type u} (f : List α → S) (w : List α) :
    (FormalPowerSeries.mk f) w = f w := by rfl

/-- Formal `ω`-power series `S ≪ α^ω ≫` over infinite words `Cslib.ωSequence α`
(`main.tex:827-829`). -/
@[ext]
structure OmegaPowerSeries (S : Type w) (α : Type u) where
  /-- Coefficient `(v, w) ∈ S` of the infinite word `w ∈ α^ω`. -/
  coeff : Cslib.ωSequence α → S

instance {S : Type w} {α : Type u} : FunLike (OmegaPowerSeries S α) (Cslib.ωSequence α) S where
  coe := OmegaPowerSeries.coeff
  coe_injective _ _ h := OmegaPowerSeries.ext h

@[simp]
theorem OmegaPowerSeries.mk_apply {S : Type w} {α : Type u}
    (f : Cslib.ωSequence α → S) (w : Cslib.ωSequence α) :
    (OmegaPowerSeries.mk f) w = f w := by rfl

section FormalPowerSeriesAlgebra

variable {S : Type w} {α : Type u}

instance [AddCommMonoid S] : AddCommMonoid (FormalPowerSeries S α) where
  add r₁ r₂ := ⟨fun w ↦ r₁ w + r₂ w⟩
  zero := ⟨fun _ ↦ 0⟩
  nsmul k r := ⟨fun w ↦ k • r w⟩
  add_assoc a b c := by ext w; exact add_assoc _ _ _
  zero_add a := by ext w; exact zero_add _
  add_zero a := by ext w; exact add_zero _
  nsmul_zero a := by ext w; exact zero_nsmul _
  nsmul_succ k a := by ext w; exact succ_nsmul _ _
  add_comm a b := by ext w; exact add_comm _ _

@[simp]
theorem FormalPowerSeries.zero_apply [AddCommMonoid S] (w : List α) :
    (0 : FormalPowerSeries S α) w = 0 := by rfl

@[simp]
theorem FormalPowerSeries.add_apply [AddCommMonoid S] (r₁ r₂ : FormalPowerSeries S α)
    (w : List α) : (r₁ + r₂) w = r₁ w + r₂ w := by rfl

instance [AddCommMonoid S] : AddCommMonoid (OmegaPowerSeries S α) where
  add v₁ v₂ := ⟨fun w ↦ v₁ w + v₂ w⟩
  zero := ⟨fun _ ↦ 0⟩
  nsmul k v := ⟨fun w ↦ k • v w⟩
  add_assoc a b c := by ext w; exact add_assoc _ _ _
  zero_add a := by ext w; exact zero_add _
  add_zero a := by ext w; exact add_zero _
  nsmul_zero a := by ext w; exact zero_nsmul _
  nsmul_succ k a := by ext w; exact succ_nsmul _ _
  add_comm a b := by ext w; exact add_comm _ _

@[simp]
theorem OmegaPowerSeries.zero_apply [AddCommMonoid S] (w : Cslib.ωSequence α) :
    (0 : OmegaPowerSeries S α) w = 0 := by rfl

@[simp]
theorem OmegaPowerSeries.add_apply [AddCommMonoid S] (v₁ v₂ : OmegaPowerSeries S α)
    (w : Cslib.ωSequence α) : (v₁ + v₂) w = v₁ w + v₂ w := by rfl

private def splitWordEquiv (w : List α) :
    Fin (w.length + 1) ≃ {p : List α × List α // p.1 ++ p.2 = w} where
  toFun k := ⟨(w.take k.1, w.drop k.1), List.take_append_drop k.1 w⟩
  invFun p := ⟨p.1.1.length, by
    have := congrArg List.length p.2
    rw [List.length_append] at this; omega⟩
  left_inv k := by
    apply Fin.ext
    dsimp only
    rw [List.length_take]
    omega
  right_inv p := by
    apply Subtype.ext
    rcases p with ⟨⟨u, v⟩, huv⟩
    dsimp only
    ext
    · rw [← huv, List.take_left]
    · rw [← huv, List.drop_left]

instance [Semiring S] : Semiring (FormalPowerSeries S α) where
  mul r₁ r₂ := ⟨fun w ↦ ∑ k : Fin (w.length + 1), r₁ (w.take k.1) * r₂ (w.drop k.1)⟩
  one := ⟨fun w ↦ if w = [] then 1 else 0⟩
  left_distrib a b c := by
    ext w
    change ∑ k : Fin (w.length + 1), a (w.take k.1) * (b (w.drop k.1) + c (w.drop k.1)) =
      (∑ k : Fin (w.length + 1), a (w.take k.1) * b (w.drop k.1)) +
        ∑ k : Fin (w.length + 1), a (w.take k.1) * c (w.drop k.1)
    simp [mul_add, Finset.sum_add_distrib]
  right_distrib a b c := by
    ext w
    change ∑ k : Fin (w.length + 1), (a (w.take k.1) + b (w.take k.1)) * c (w.drop k.1) =
      (∑ k : Fin (w.length + 1), a (w.take k.1) * c (w.drop k.1)) +
        ∑ k : Fin (w.length + 1), b (w.take k.1) * c (w.drop k.1)
    simp [add_mul, Finset.sum_add_distrib]
  zero_mul a := by
    ext w
    change ∑ k : Fin (w.length + 1), (0 : S) * a (w.drop k.1) = 0
    simp
  mul_zero a := by
    ext w
    change ∑ k : Fin (w.length + 1), a (w.take k.1) * (0 : S) = 0
    simp
  one_mul a := by
    ext w
    change ∑ k : Fin (w.length + 1), (if w.take k.1 = [] then (1 : S) else 0) * a (w.drop k.1) = a w
    rw [Finset.sum_eq_single (0 : Fin (w.length + 1))]
    · simp
    · intro k _ hk
      have hkpos : 0 < k.1 := Nat.pos_of_ne_zero (fun h ↦ hk (Fin.ext h))
      have hne : w.take k.1 ≠ [] := by
        intro hnil
        have hlen := congrArg List.length hnil
        rw [List.length_take, List.length_nil] at hlen
        have hw : k.1 ≤ w.length := Nat.lt_succ_iff.mp k.2
        omega
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  mul_one a := by
    ext w
    change ∑ k : Fin (w.length + 1), a (w.take k.1) * (if w.drop k.1 = [] then (1 : S) else 0) = a w
    rw [Finset.sum_eq_single (⟨w.length, Nat.lt_succ_self w.length⟩ : Fin (w.length + 1))]
    · simp
    · intro k _ hk
      have hklt : k.1 < w.length := lt_of_le_of_ne (Nat.lt_succ_iff.mp k.2)
        (fun h ↦ hk (Fin.ext h))
      have hne : w.drop k.1 ≠ [] := by
        intro hnil
        have hlen := congrArg List.length hnil
        rw [List.length_drop, List.length_nil] at hlen
        omega
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  mul_assoc a b c := by
    ext w
    change ∑ k : Fin (w.length + 1),
        (∑ j : Fin ((w.take k.1).length + 1),
          a ((w.take k.1).take j.1) * b ((w.take k.1).drop j.1)) * c (w.drop k.1) =
      ∑ j : Fin (w.length + 1), a (w.take j.1) *
        ∑ d : Fin ((w.drop j.1).length + 1),
          b ((w.drop j.1).take d.1) * c ((w.drop j.1).drop d.1)
    simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [← Fintype.sum_sigma (f := fun p : Σ k : Fin (w.length + 1),
          Fin ((w.take k.1).length + 1) ↦
        a ((w.take p.1.1).take p.2.1) * (b ((w.take p.1.1).drop p.2.1) * c (w.drop p.1.1))),
      ← Fintype.sum_sigma (f := fun q : Σ j : Fin (w.length + 1),
          Fin ((w.drop j.1).length + 1) ↦
        a (w.take q.1.1) * (b ((w.drop q.1.1).take q.2.1) * c ((w.drop q.1.1).drop q.2.1)))]
    refine Finset.sum_bij
      (fun p _ ↦
        ⟨⟨p.2.1, by
           have h1 := p.1.2; have h2 := p.2.2; have hlen := List.length_take (i := p.1.1) (l := w)
           omega⟩,
         ⟨p.1.1 - p.2.1, by
           have h1 := p.1.2; have h2 := p.2.2
           have hlen1 := List.length_take (i := p.1.1) (l := w)
           have hlen2 := List.length_drop (i := p.2.1) (l := w)
           dsimp only; omega⟩⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun p₁ _ p₂ _ heq ↦ by
        have h1 : p₁.2.1 = p₂.2.1 := congrArg (fun x ↦ x.1.1) heq
        have h2 : p₁.1.1 - p₁.2.1 = p₂.1.1 - p₂.2.1 := congrArg (fun x ↦ x.2.1) heq
        have hp1 : p₁.2.1 ≤ p₁.1.1 := by
          have := p₁.2.2; have := List.length_take (i := p₁.1.1) (l := w); omega
        have hp2 : p₂.2.1 ≤ p₂.1.1 := by
          have := p₂.2.2; have := List.length_take (i := p₂.1.1) (l := w); omega
        have hk : p₁.1 = p₂.1 := Fin.ext (by omega)
        refine Sigma.ext hk ?_
        cases p₁; cases p₂
        dsimp only at hk h1
        subst hk
        exact heq_of_eq (Fin.ext h1))
      (fun q _ ↦ by
        have hsum : q.1.1 + q.2.1 < w.length + 1 := by
          have := q.1.2; have := q.2.2; have := List.length_drop (i := q.1.1) (l := w); omega
        refine ⟨⟨⟨q.1.1 + q.2.1, hsum⟩,
          ⟨q.1.1, by
            have hlen := List.length_take (i := q.1.1 + q.2.1) (l := w)
            dsimp only; omega⟩⟩, Finset.mem_univ _, ?_⟩
        refine Sigma.ext (Fin.ext rfl) ?_
        exact heq_of_eq (Fin.ext (Nat.add_sub_cancel_left q.1.1 q.2.1)))
      (fun p _ ↦ by
        have hjk : p.2.1 ≤ p.1.1 := by
          have := p.2.2; have := List.length_take (i := p.1.1) (l := w); omega
        have htake : (w.take p.1.1).take p.2.1 = w.take p.2.1 := by
          rw [List.take_take, Nat.min_eq_left hjk]
        have hmid : (w.take p.1.1).drop p.2.1 = (w.drop p.2.1).take (p.1.1 - p.2.1) := by
          rw [List.drop_take]
        have hdrop : w.drop p.1.1 = (w.drop p.2.1).drop (p.1.1 - p.2.1) := by
          rw [List.drop_drop, show p.2.1 + (p.1.1 - p.2.1) = p.1.1 by omega]
        rw [htake, hmid, hdrop])

@[simp]
theorem FormalPowerSeries.one_apply [Semiring S] (w : List α) :
    (1 : FormalPowerSeries S α) w = if w = [] then 1 else 0 := by rfl

/-- Coefficient of a Cauchy product of formal power series. -/
theorem FormalPowerSeries.mul_apply [Semiring S] (r₁ r₂ : FormalPowerSeries S α) (w : List α) :
    (r₁ * r₂) w = ∑ k : Fin (w.length + 1), r₁ (w.take k.1) * r₂ (w.drop k.1) := by rfl

instance [AddCommMonoid S] [CompleteAddCommMonoid.{u} S] :
    CompleteAddCommMonoid.{u} (FormalPowerSeries S α) where
  infSum f := ⟨fun w ↦ CompleteAddCommMonoid.infSum (fun i ↦ f i w)⟩
  infSum_empty f := by ext w; exact CompleteAddCommMonoid.infSum_empty (fun i ↦ f i w)
  infSum_punit f := by ext w; exact CompleteAddCommMonoid.infSum_punit (fun i ↦ f i w)
  infSum_bool f := by ext w; exact CompleteAddCommMonoid.infSum_bool (fun i ↦ f i w)
  infSum_sigma_equiv e f := by
    ext w
    exact CompleteAddCommMonoid.infSum_sigma_equiv e (fun i ↦ f i w)

/-- Pointwise evaluation of `csum` for `FormalPowerSeries`. -/
theorem FormalPowerSeries.csum_apply [AddCommMonoid S] [CompleteAddCommMonoid.{u} S]
    {ι : Type v} [Small.{u} ι] (f : ι → FormalPowerSeries S α) (w : List α) :
    (csum.{u} f) w = csum.{u} (fun i ↦ f i w) := by
  rw [csum_eq_infSum_shrink, csum_eq_infSum_shrink]
  rfl

instance [AddCommMonoid S] [CompleteAddCommMonoid.{u} S] :
    CompleteAddCommMonoid.{u} (OmegaPowerSeries S α) where
  infSum f := ⟨fun w ↦ CompleteAddCommMonoid.infSum (fun i ↦ f i w)⟩
  infSum_empty f := by ext w; exact CompleteAddCommMonoid.infSum_empty (fun i ↦ f i w)
  infSum_punit f := by ext w; exact CompleteAddCommMonoid.infSum_punit (fun i ↦ f i w)
  infSum_bool f := by ext w; exact CompleteAddCommMonoid.infSum_bool (fun i ↦ f i w)
  infSum_sigma_equiv e f := by
    ext w
    exact CompleteAddCommMonoid.infSum_sigma_equiv e (fun i ↦ f i w)

/-- Pointwise evaluation of `csum` for `OmegaPowerSeries`. -/
theorem OmegaPowerSeries.csum_apply [AddCommMonoid S] [CompleteAddCommMonoid.{u} S]
    {ι : Type v} [Small.{u} ι] (f : ι → OmegaPowerSeries S α) (w : Cslib.ωSequence α) :
    (csum.{u} f) w = csum.{u} (fun i ↦ f i w) := by
  rw [csum_eq_infSum_shrink, csum_eq_infSum_shrink]
  rfl

/-- Cauchy product written as a `csum` over all splittings `u₁ ++ u₂ = w`. -/
theorem FormalPowerSeries.mul_apply_eq_csum [Semiring S] [CompleteSemiring.{u} S]
    (r₁ r₂ : FormalPowerSeries S α) (w : List α) :
    (r₁ * r₂) w =
      csum.{u} (fun p : {p : List α × List α // p.1 ++ p.2 = w} ↦ r₁ p.1.1 * r₂ p.1.2) := by
  rw [FormalPowerSeries.mul_apply, ← csum_fintype.{u}, ← csum_equiv.{u} (splitWordEquiv w)]
  rfl

instance [Semiring S] [CompleteSemiring.{u} S] :
    CompleteSemiring.{u} (FormalPowerSeries S α) where
  mul_infSum c f := by
    ext w
    change ∑ k : Fin (w.length + 1),
        c (w.take k.1) * CompleteAddCommMonoid.infSum (fun i ↦ f i (w.drop k.1)) =
      CompleteAddCommMonoid.infSum (fun i ↦
        ∑ k : Fin (w.length + 1), c (w.take k.1) * f i (w.drop k.1))
    rw [← csum_fintype.{u}, ← csum_eq_infSum]
    simp_rw [← csum_eq_infSum, mul_csum, ← csum_fintype.{u}]
    exact csum_comm _
  infSum_mul f c := by
    ext w
    change ∑ k : Fin (w.length + 1),
        CompleteAddCommMonoid.infSum (fun i ↦ f i (w.take k.1)) * c (w.drop k.1) =
      CompleteAddCommMonoid.infSum (fun i ↦
        ∑ k : Fin (w.length + 1), f i (w.take k.1) * c (w.drop k.1))
    rw [← csum_fintype.{u}, ← csum_eq_infSum]
    simp_rw [← csum_eq_infSum, csum_mul, ← csum_fintype.{u}]
    exact csum_comm _

/-- Pointwise characterization of `NatLE` on formal power series. -/
theorem FormalPowerSeries.natLE_iff_forall [AddCommMonoid S] {r₁ r₂ : FormalPowerSeries S α} :
    NatLE r₁ r₂ ↔ ∀ w, NatLE (r₁ w) (r₂ w) := by
  simp_rw [natLE_iff]
  constructor
  · rintro ⟨c, rfl⟩ w; exact ⟨c w, rfl⟩
  · intro h
    refine ⟨⟨fun w ↦ (h w).choose⟩, ?_⟩
    ext w
    exact (h w).choose_spec

private theorem fps_finset_sum_apply [AddCommMonoid S] {ι : Type*} (F : Finset ι)
    (f : ι → FormalPowerSeries S α) (w : List α) :
    (∑ a ∈ F, f a) w = ∑ a ∈ F, f a w := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

instance [Semiring S] [ContinuousSemiring.{u} S] :
    ContinuousSemiring.{u} (FormalPowerSeries S α) where
  natLE_antisymm h₁ h₂ := by
    ext w
    exact ContinuousSemiring.natLE_antisymm
      (FormalPowerSeries.natLE_iff_forall.mp h₁ w) (FormalPowerSeries.natLE_iff_forall.mp h₂ w)
  infSum_natLE_of_finset f c h := by
    rw [FormalPowerSeries.natLE_iff_forall]
    intro w
    apply ContinuousSemiring.infSum_natLE_of_finset
    intro F
    have hF := FormalPowerSeries.natLE_iff_forall.mp (h F) w
    rwa [fps_finset_sum_apply] at hF

private theorem omegaSeq_take_take (w : Cslib.ωSequence α) (j k : ℕ) (hjk : j ≤ k) :
    (w.take k).take j = w.take j := by
  rw [Cslib.ωSequence.take_take, Nat.min_eq_right hjk]

private theorem omegaSeq_drop_take (w : Cslib.ωSequence α) (j k : ℕ) (hjk : j ≤ k) :
    (w.take k).drop j = (w.drop j).take (k - j) := by
  rw [Cslib.ωSequence.take_drop, show j + (k - j) = k by omega]

/-- Left `FormalPowerSeries S α`-semimodule structure on `OmegaPowerSeries S α`. -/
noncomputable instance instModuleFormalPowerSeriesOmega [Semiring S] [CompleteSemiring.{u} S] :
    Module (FormalPowerSeries S α) (OmegaPowerSeries S α) where
  smul r v := ⟨fun w ↦ csum.{u} (fun k : ℕ ↦ r (w.take k) * v (w.drop k))⟩
  one_smul v := by
    ext w
    change csum.{u} (fun k : ℕ ↦ (if w.take k = [] then (1 : S) else 0) * v (w.drop k)) = v w
    have h : (fun k : ℕ ↦ (if w.take k = [] then (1 : S) else 0) * v (w.drop k)) =
        (fun k : ℕ ↦ if k = 0 then v w else 0) := by
      funext k
      cases k with
      | zero => simp
      | succ k' =>
        have hne : w.take (k' + 1) ≠ [] := by
          intro hnil
          have := congrArg List.length hnil
          simp at this
        simp [hne]
    rw [h, csum_ite_eq]
  mul_smul r₁ r₂ v := by
    ext w
    change csum.{u} (fun k : ℕ ↦
        (∑ j : Fin ((w.take k).length + 1),
          r₁ ((w.take k).take j.1) * r₂ ((w.take k).drop j.1)) * v (w.drop k)) =
      csum.{u} (fun j : ℕ ↦ r₁ (w.take j) *
        csum.{u} (fun d : ℕ ↦ r₂ ((w.drop j).take d) * v ((w.drop j).drop d)))
    simp_rw [← csum_fintype.{u}, csum_mul, mul_csum, mul_assoc]
    rw [csum_sigma (fun p : Σ k : ℕ, Fin ((w.take k).length + 1) ↦
        r₁ ((w.take p.1).take p.2.1) * (r₂ ((w.take p.1).drop p.2.1) * v (w.drop p.1))),
      ← csum_prod (fun p : ℕ × ℕ ↦
        r₁ (w.take p.1) * (r₂ ((w.drop p.1).take p.2) * v ((w.drop p.1).drop p.2)))]
    let e : (ℕ × ℕ) ≃ Σ k : ℕ, Fin ((w.take k).length + 1) :=
      { toFun := fun ⟨j, d⟩ ↦ ⟨j + d, ⟨j, by rw [Cslib.ωSequence.length_take]; omega⟩⟩
        invFun := fun ⟨k, j⟩ ↦ (j.1, k - j.1)
        left_inv := fun ⟨j, d⟩ ↦ by simp
        right_inv := fun ⟨k, j⟩ ↦ by
          have hjk : j.1 ≤ k := by
            have := j.2; have := Cslib.ωSequence.length_take k w; omega
          have hk : j.1 + (k - j.1) = k := by omega
          refine Sigma.ext hk ?_
          have hfin : ∀ (m₁ m₂ : ℕ) (_ : m₁ = m₂) (a : Fin m₁) (b : Fin m₂),
              a.1 = b.1 → HEq a b := by
            rintro m₁ _ rfl a b h; exact heq_of_eq (Fin.ext h)
          exact hfin _ _ (by dsimp only; rw [hk]) _ _ rfl }
    rw [← csum_equiv.{u} e]
    refine csum_congr (fun ⟨j, d⟩ ↦ ?_)
    dsimp only [e, Equiv.coe_fn_mk]
    rw [omegaSeq_take_take w j (j + d) (Nat.le_add_right j d),
      omegaSeq_drop_take w j (j + d) (Nat.le_add_right j d),
      Nat.add_sub_cancel_left, Cslib.ωSequence.drop_drop]
  smul_zero r := by
    ext w
    change csum.{u} (fun k : ℕ ↦ r (w.take k) * (0 : S)) = 0
    simp
  smul_add r v₁ v₂ := by
    ext w
    change csum.{u} (fun k : ℕ ↦ r (w.take k) * (v₁ (w.drop k) + v₂ (w.drop k))) =
      csum.{u} (fun k : ℕ ↦ r (w.take k) * v₁ (w.drop k)) +
        csum.{u} (fun k : ℕ ↦ r (w.take k) * v₂ (w.drop k))
    simp_rw [mul_add]
    exact csum_add _ _
  add_smul r₁ r₂ v := by
    ext w
    change csum.{u} (fun k : ℕ ↦ (r₁ (w.take k) + r₂ (w.take k)) * v (w.drop k)) =
      csum.{u} (fun k : ℕ ↦ r₁ (w.take k) * v (w.drop k)) +
        csum.{u} (fun k : ℕ ↦ r₂ (w.take k) * v (w.drop k))
    simp_rw [add_mul]
    exact csum_add _ _
  zero_smul v := by
    ext w
    change csum.{u} (fun k : ℕ ↦ (0 : S) * v (w.drop k)) = 0
    simp

/-- Coefficient formula for scalar multiplication `r • v` on `OmegaPowerSeries`. -/
theorem OmegaPowerSeries.smul_apply [Semiring S] [CompleteSemiring.{u} S]
    (r : FormalPowerSeries S α) (v : OmegaPowerSeries S α) (w : Cslib.ωSequence α) :
    (r • v) w = csum.{u} (fun k : ℕ ↦ r (w.take k) * v (w.drop k)) := by rfl

/-- Cumulative length `∑_{j < m} (u j).length` of an infinite sequence of finite words. -/
def cumLen (u : ℕ → List α) : ℕ → ℕ
  | 0 => 0
  | m + 1 => cumLen u m + (u m).length

@[simp]
theorem cumLen_zero (u : ℕ → List α) : cumLen u 0 = 0 := by rfl

@[simp]
theorem cumLen_succ (u : ℕ → List α) (m : ℕ) : cumLen u (m + 1) = cumLen u m + (u m).length := by
  rfl

/-- `cumLen u` is monotone. -/
theorem cumLen_mono (u : ℕ → List α) : Monotone (cumLen u) :=
  monotone_nat_of_le_succ (fun _ ↦ Nat.le_add_right _ _)

/-- Predicate that an infinite sequence of finite words `u : ℕ → List α` is an `ω`-factorization
of `w : Cslib.ωSequence α`: infinitely many `u m` are nonempty (so `cumLen u m → ∞`) and each
factor matches the corresponding slice `w.extract (cumLen u m) (cumLen u (m + 1))`. -/
def IsOmegaFactorization (u : ℕ → List α) (w : Cslib.ωSequence α) : Prop :=
  (∀ N : ℕ, ∃ m, N ≤ cumLen u m) ∧
  (∀ m : ℕ, w.extract (cumLen u m) (cumLen u (m + 1)) = u m)

/-- Characterization of `IsOmegaFactorization u w`. -/
theorem isOmegaFactorization_iff (u : ℕ → List α) (w : Cslib.ωSequence α) :
    IsOmegaFactorization u w ↔
      (∀ N : ℕ, ∃ m, N ≤ cumLen u m) ∧
      (∀ m : ℕ, w.extract (cumLen u m) (cumLen u (m + 1)) = u m) := by rfl

/-- Coefficient expansion of a finite product `listProdRange r a b` of formal power series. -/
theorem fps_listProdRange_apply [Semiring S] [CompleteSemiring.{u} S]
    (r : ℕ → FormalPowerSeries S α) (a b : ℕ) (hab : a ≤ b) (v : List α) :
    listProdRange r a b v =
      csum.{u} (fun seg : {s : Fin (b - a) → List α // (List.ofFn s).flatten = v} ↦
        listProdRange (fun k ↦
          if hk : k < b - a then r (a + k) (seg.1 ⟨k, hk⟩) else 1) 0 (b - a)) := by
  have hd : ∀ d : ℕ, ∀ v : List α,
      listProdRange r a (a + d) v =
        csum.{u} (fun seg : {s : Fin d → List α // (List.ofFn s).flatten = v} ↦
          listProdRange (fun k ↦
            if hk : k < d then r (a + k) (seg.1 ⟨k, hk⟩) else 1) 0 d) := by
    intro d
    induction d with
    | zero =>
      intro v
      simp only [Nat.add_zero, listProdRange_self, FormalPowerSeries.one_apply]
      by_cases hv : v = []
      · subst hv
        let _ : Unique {s : Fin 0 → List α // (List.ofFn s).flatten = []} :=
          { default := ⟨Fin.elim0, rfl⟩
            uniq := fun ⟨s, _⟩ ↦ Subtype.ext (funext (fun x ↦ x.elim0)) }
        rw [csum_unique]; simp
      · have : IsEmpty {s : Fin 0 → List α // (List.ofFn s).flatten = v} :=
          ⟨fun ⟨_, hs⟩ ↦ hv hs.symm⟩
        rw [csum_of_isEmpty]; simp [hv]
    | succ d ih =>
      intro v
      rw [show a + (d + 1) = (a + d) + 1 by omega, listProdRange_succ_right r (by omega),
        FormalPowerSeries.mul_apply_eq_csum]
      simp_rw [ih, csum_mul]
      rw [csum_sigma.{u} (fun x : Σ (p : {p : List α × List α // p.1 ++ p.2 = v}),
          {s : Fin d → List α // (List.ofFn s).flatten = p.1.1} ↦
        listProdRange (fun k ↦
          if hk : k < d then r (a + k) (x.2.1 ⟨k, hk⟩) else 1) 0 d * r (a + d) x.1.1.2)]
      let e : (Σ (p : {p : List α × List α // p.1 ++ p.2 = v}),
            {s : Fin d → List α // (List.ofFn s).flatten = p.1.1}) ≃
          {s : Fin (d + 1) → List α // (List.ofFn s).flatten = v} :=
        { toFun := fun ⟨⟨⟨v₁, v₂⟩, hv⟩, ⟨s, hs⟩⟩ ↦
            ⟨Fin.snoc (α := fun _ ↦ List α) s v₂, by
              rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append,
                List.flatten_singleton]
              simp [Fin.snoc_castSucc, Fin.snoc_last, hs, hv]⟩
          invFun := fun ⟨s, hs⟩ ↦
            ⟨⟨((List.ofFn (fun i : Fin d ↦ s i.castSucc)).flatten, s (Fin.last d)),
              by
                rw [← hs, List.ofFn_succ', List.concat_eq_append, List.flatten_append,
                  List.flatten_singleton]⟩,
             ⟨fun i : Fin d ↦ s i.castSucc, rfl⟩⟩
          left_inv := by
            rintro ⟨⟨⟨v₁, v₂⟩, hv⟩, ⟨s, hs⟩⟩
            dsimp only
            have hfst : (⟨((List.ofFn (fun i : Fin d ↦
                  Fin.snoc (α := fun _ ↦ List α) s v₂ i.castSucc)).flatten,
                Fin.snoc (α := fun _ ↦ List α) s v₂ (Fin.last d)),
                  by simp [Fin.snoc_castSucc, Fin.snoc_last, hs, hv]⟩ :
                  {p : List α × List α // p.1 ++ p.2 = v}) =
                ⟨(v₁, v₂), hv⟩ := by
              apply Subtype.ext
              ext
              · simp [Fin.snoc_castSucc, hs]
              · simp [Fin.snoc_last]
            refine Sigma.ext hfst ?_
            refine (Subtype.heq_iff_coe_eq (fun _ ↦ by
              dsimp only; simp [Fin.snoc_castSucc, hs])).mpr ?_
            funext i
            simp [Fin.snoc_castSucc]
          right_inv := by
            rintro ⟨s, hs⟩
            apply Subtype.ext
            funext i
            cases i using Fin.lastCases with
            | last => simp [Fin.snoc_last]
            | cast j => simp [Fin.snoc_castSucc] }
      rw [← csum_equiv e]
      refine csum_congr (fun ⟨⟨⟨v₁, v₂⟩, hv⟩, ⟨s, hs⟩⟩ ↦ ?_)
      dsimp only [e, Equiv.coe_fn_mk]
      rw [listProdRange_succ_right _ (Nat.zero_le d)]
      simp only [Nat.lt_succ_self, ↓reduceDIte]
      have hlast : (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1)) = Fin.last d := rfl
      rw [hlast, Fin.snoc_last]
      congr 1
      refine listProdRange_congr (fun k _ hkd ↦ ?_)
      have hk1 : k < d + 1 := by omega
      simp only [hkd, hk1, ↓reduceDIte]
      have hcast : (⟨k, hk1⟩ : Fin (d + 1)) = (⟨k, hkd⟩ : Fin d).castSucc := rfl
      rw [hcast, Fin.snoc_castSucc]
  have hba : a + (b - a) = b := by omega
  simpa [hba] using hd (b - a) v

private theorem extract_eq_of_flatten_ofFn (w : Cslib.ωSequence α) (a : ℕ) {d : ℕ}
    (s : Fin d → List α) :
    (∀ k : Fin d,
      w.extract (a + (List.ofFn (fun j : Fin k.1 ↦ s ⟨j.1, by omega⟩)).flatten.length)
        (a + (List.ofFn (fun j : Fin k.1 ↦ s ⟨j.1, by omega⟩)).flatten.length + (s k).length) =
        s k) →
    w.extract a (a + (List.ofFn s).flatten.length) = (List.ofFn s).flatten := by
  induction d with
  | zero =>
    intro _
    simp
  | succ d ih =>
    intro hs
    rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_singleton,
      List.length_append]
    have hpre := ih (fun k : Fin d ↦ s k.castSucc) (fun k ↦ hs k.castSucc)
    have hlast := hs (Fin.last d)
    have hlen_le : a ≤ a + (List.ofFn (fun k : Fin d ↦ s k.castSucc)).flatten.length :=
      Nat.le_add_right _ _
    have hlen_le2 : a + (List.ofFn (fun k : Fin d ↦ s k.castSucc)).flatten.length ≤
        a + ((List.ofFn (fun k : Fin d ↦ s k.castSucc)).flatten.length + (s (Fin.last d)).length) :=
      by omega
    rw [← Cslib.ωSequence.append_extract_extract hlen_le hlen_le2, hpre]
    rw [show a + ((List.ofFn (fun k : Fin d ↦ s k.castSucc)).flatten.length +
      (s (Fin.last d)).length) =
      a + (List.ofFn (fun k : Fin d ↦ s k.castSucc)).flatten.length + (s (Fin.last d)).length by
      omega]
    exact congrArg _ hlast

private theorem extract_sub_of_extract_flatten (w : Cslib.ωSequence α) (a : ℕ) {d : ℕ}
    (s : Fin d → List α)
    (heq : w.extract a (a + (List.ofFn s).flatten.length) = (List.ofFn s).flatten)
    (k : Fin d) :
    w.extract (a + (List.ofFn (fun j : Fin k.1 ↦ s ⟨j.1, by omega⟩)).flatten.length)
      (a + (List.ofFn (fun j : Fin k.1 ↦ s ⟨j.1, by omega⟩)).flatten.length + (s k).length) =
      s k := by
  induction d with
  | zero => exact k.elim0
  | succ d ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_singleton,
      List.length_append] at heq
    set hpre_len := (List.ofFn (fun j : Fin d ↦ s j.castSucc)).flatten.length
    have hsplit := Cslib.ωSequence.append_extract_extract (xs := w)
      (Nat.le_add_right a hpre_len) (show a + hpre_len ≤ a + (hpre_len + (s (Fin.last d)).length)
        by omega)
    rw [← hsplit] at heq
    have hlen_eq : (w.extract a (a + hpre_len)).length = hpre_len := by
      simp
    have hparts := List.append_inj heq hlen_eq
    cases k using Fin.lastCases with
    | last =>
      have hfun : (fun j : Fin d ↦ s j.castSucc) = (fun j : Fin d ↦ s ⟨j.1, by omega⟩) := rfl
      simpa [hpre_len, hfun, Nat.add_assoc] using hparts.2
    | cast j =>
      exact ih (fun t : Fin d ↦ s t.castSucc) hparts.1 j

private theorem cumLen_add_eq (u : ℕ → List α) (a d : ℕ) :
    cumLen u (a + d) = cumLen u a + (List.ofFn (fun k : Fin d ↦ u (a + k.1))).flatten.length := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show a + (d + 1) = (a + d) + 1 by omega, cumLen_succ, ih, List.ofFn_succ',
      List.concat_eq_append, List.flatten_append, List.flatten_singleton, List.length_append,
      Nat.add_assoc]
    rfl

private theorem ps_exists_lt_block {b : ℕ → ℕ} (hb0 : b 0 = 0)
    (hb_unb : ∀ m, ∃ r, m ≤ b r) (t : ℕ) : ∃ r, t < b (r + 1) := by
  rcases hb_unb (t + 1) with ⟨r, hr⟩
  cases r with
  | zero => omega
  | succ r => exact ⟨r, by omega⟩

private noncomputable def psBlockIdx (b : ℕ → ℕ) (hb0 : b 0 = 0)
    (hb_unb : ∀ m, ∃ r, m ≤ b r) (t : ℕ) : ℕ := by
  classical
  exact Nat.find (ps_exists_lt_block hb0 hb_unb t)

private theorem psBlockIdx_lt {b : ℕ → ℕ} (hb0 : b 0 = 0)
    (hb_unb : ∀ m, ∃ r, m ≤ b r) (t : ℕ) :
    t < b (psBlockIdx b hb0 hb_unb t + 1) := by
  classical
  unfold psBlockIdx
  exact Nat.find_spec (ps_exists_lt_block hb0 hb_unb t)

private theorem psBlockIdx_le {b : ℕ → ℕ} (hb0 : b 0 = 0)
    (hb_unb : ∀ m, ∃ r, m ≤ b r) (t : ℕ) :
    b (psBlockIdx b hb0 hb_unb t) ≤ t := by
  classical
  unfold psBlockIdx
  cases hr : Nat.find (ps_exists_lt_block hb0 hb_unb t) with
  | zero => rw [hb0]; exact Nat.zero_le t
  | succ r' =>
    have hmin := Nat.find_min (ps_exists_lt_block hb0 hb_unb t) (m := r') (by omega)
    omega

private theorem psBlockIdx_unique {b : ℕ → ℕ} (hb0 : b 0 = 0) (hb_mono : Monotone b)
    (hb_unb : ∀ m, ∃ r, m ≤ b r) {t r : ℕ} (h1 : b r ≤ t) (h2 : t < b (r + 1)) :
    psBlockIdx b hb0 hb_unb t = r := by
  have hlt := psBlockIdx_lt hb0 hb_unb t
  have hle := psBlockIdx_le hb0 hb_unb t
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have : b (psBlockIdx b hb0 hb_unb t + 1) ≤ b r := hb_mono (by omega)
    omega
  · have : b (r + 1) ≤ b (psBlockIdx b hb0 hb_unb t) := hb_mono (by omega)
    omega

/-- **Theorem 5.5.5 of Ésik–Kuich [MAT]** (`main.tex:827-829`): for any complete star-omega
semiring `S` and alphabet `α`, `(S ≪ α^* ≫, S ≪ α^ω ≫)` is a complete semiring-semimodule pair. -/
noncomputable instance instCompleteSemiringSemimodulePairPowerSeries
    [Semiring S] [CompleteSemiring.{u} S] [CompleteStarOmegaSemiring.{u} S] :
    CompleteSemiringSemimodulePair.{u} (FormalPowerSeries S α) (OmegaPowerSeries S α) where
  smul_infSum r f := by
    ext w
    change csum.{u} (fun k : ℕ ↦
        r (w.take k) * CompleteAddCommMonoid.infSum (fun i ↦ f i (w.drop k))) =
      CompleteAddCommMonoid.infSum (fun i ↦
        csum.{u} (fun k : ℕ ↦ r (w.take k) * f i (w.drop k)))
    rw [← csum_eq_infSum]
    simp_rw [← csum_eq_infSum, mul_csum]
    exact csum_comm _
  infSum_smul f v := by
    ext w
    change csum.{u} (fun k : ℕ ↦
        CompleteAddCommMonoid.infSum (fun i ↦ f i (w.take k)) * v (w.drop k)) =
      CompleteAddCommMonoid.infSum (fun i ↦
        csum.{u} (fun k : ℕ ↦ f i (w.take k) * v (w.drop k)))
    rw [← csum_eq_infSum]
    simp_rw [← csum_eq_infSum, csum_mul]
    exact csum_comm _
  infProd r := ⟨fun w ↦
    csum.{u} (fun u : {u : ℕ → List α // IsOmegaFactorization u w} ↦
      CompleteSemiringSemimodulePair.infProd (S := S) (V := S) (fun m ↦ r m (u.1 m)))⟩
  infProd_group r b hb0 hb_mono hb_unb := by
    classical
    ext w
    change csum.{u} (fun v : {v : ℕ → List α // IsOmegaFactorization v w} ↦
        CompleteSemiringSemimodulePair.infProd (S := S) (V := S)
          (fun i ↦ listProdRange r (b i) (b (i + 1)) (v.1 i))) =
      csum.{u} (fun u : {u : ℕ → List α // IsOmegaFactorization u w} ↦
        CompleteSemiringSemimodulePair.infProd (S := S) (V := S) (fun t ↦ r t (u.1 t)))
    have hstep : (fun v : {v : ℕ → List α // IsOmegaFactorization v w} ↦
        CompleteSemiringSemimodulePair.infProd (S := S) (V := S)
          (fun i ↦ listProdRange r (b i) (b (i + 1)) (v.1 i))) =
        (fun v : {v : ℕ → List α // IsOmegaFactorization v w} ↦
          csum.{u} (fun seg : (i : ℕ) →
              {s : Fin (b (i + 1) - b i) → List α // (List.ofFn s).flatten = v.1 i} ↦
            CompleteSemiringSemimodulePair.infProd (S := S) (V := S) (fun i ↦
              listProdRange (fun k ↦
                if hk : k < b (i + 1) - b i then r (b i + k) ((seg i).1 ⟨k, hk⟩) else 1)
                0 (b (i + 1) - b i)))) := by
      funext v
      have hbl : (fun i ↦ listProdRange r (b i) (b (i + 1)) (v.1 i)) =
          (fun i ↦ csum.{u} (fun s :
              {s : Fin (b (i + 1) - b i) → List α // (List.ofFn s).flatten = v.1 i} ↦
            listProdRange (fun k ↦
              if hk : k < b (i + 1) - b i then r (b i + k) (s.1 ⟨k, hk⟩) else 1)
              0 (b (i + 1) - b i))) := by
        funext i
        exact fps_listProdRange_apply r (b i) (b (i + 1)) (hb_mono (Nat.le_succ i)) (v.1 i)
      rw [hbl]
      exact infProd_csum _
    rw [hstep, csum_sigma.{u} (fun x : Σ v : {v : ℕ → List α // IsOmegaFactorization v w},
        (i : ℕ) → {s : Fin (b (i + 1) - b i) → List α // (List.ofFn s).flatten = v.1 i} ↦
      CompleteSemiringSemimodulePair.infProd (S := S) (V := S) (fun i ↦
        listProdRange (fun k ↦
          if hk : k < b (i + 1) - b i then r (b i + k) ((x.2 i).1 ⟨k, hk⟩) else 1)
          0 (b (i + 1) - b i)))]
    let fwd : (Σ v : {v : ℕ → List α // IsOmegaFactorization v w},
        (i : ℕ) → {s : Fin (b (i + 1) - b i) → List α // (List.ofFn s).flatten = v.1 i}) →
        (ℕ → List α) :=
      fun ⟨_, seg⟩ t ↦
        let i := psBlockIdx b hb0 hb_unb t
        have h1 : b i ≤ t := psBlockIdx_le hb0 hb_unb t
        have h2 : t < b (i + 1) := psBlockIdx_lt hb0 hb_unb t
        (seg i).1 ⟨t - b i, by omega⟩
    have hfwd_block : ∀ (x : Σ v : {v : ℕ → List α // IsOmegaFactorization v w},
        (i : ℕ) → {s : Fin (b (i + 1) - b i) → List α // (List.ofFn s).flatten = v.1 i})
        (i k : ℕ) (hk : k < b (i + 1) - b i),
        fwd x (b i + k) = (x.2 i).1 ⟨k, hk⟩ := by
      rintro ⟨v, seg⟩ i k hk
      dsimp only [fwd]
      have hidx : psBlockIdx b hb0 hb_unb (b i + k) = i :=
        psBlockIdx_unique hb0 hb_mono hb_unb (Nat.le_add_right _ _) (by omega)
      have hseg_eq : ∀ (r₁ r₂ : ℕ) (_ : r₁ = r₂) (a₁ a₂ : ℕ) (ha₁ ha₂), a₁ = a₂ →
          (seg r₁).1 ⟨a₁, ha₁⟩ = (seg r₂).1 ⟨a₂, ha₂⟩ := by
        rintro r₁ _ rfl a₁ _ _ _ rfl; rfl
      exact hseg_eq _ _ hidx _ _ _ _ (by simp only [hidx]; omega)
    have hcum_fwd : ∀ (x : Σ v : {v : ℕ → List α // IsOmegaFactorization v w},
        (i : ℕ) → {s : Fin (b (i + 1) - b i) → List α // (List.ofFn s).flatten = v.1 i})
        (i : ℕ), cumLen (fwd x) (b i) = cumLen x.1.1 i := by
      intro x i
      induction i with
      | zero => simp [hb0]
      | succ i ih =>
        have hle : b i ≤ b (i + 1) := hb_mono (Nat.le_succ i)
        have heq : b (i + 1) = b i + (b (i + 1) - b i) := by omega
        rw [heq, cumLen_add_eq, ih, cumLen_succ]
        congr 1
        have hfun : (fun k : Fin (b (i + 1) - b i) ↦ fwd x (b i + k.1)) = (x.2 i).1 := by
          funext k; exact hfwd_block x i k.1 k.2
        rw [hfun, (x.2 i).2]
    let e : (Σ v : {v : ℕ → List α // IsOmegaFactorization v w},
          (i : ℕ) → {s : Fin (b (i + 1) - b i) → List α // (List.ofFn s).flatten = v.1 i}) ≃
        {u : ℕ → List α // IsOmegaFactorization u w} :=
      { toFun := fun x ↦
          ⟨fwd x,
           ⟨fun N ↦ by
              rcases x.1.2.1 N with ⟨i, hi⟩
              exact ⟨b i, by rwa [hcum_fwd x i]⟩,
            fun t ↦ by
              set i := psBlockIdx b hb0 hb_unb t
              have h1 : b i ≤ t := psBlockIdx_le hb0 hb_unb t
              have h2 : t < b (i + 1) := psBlockIdx_lt hb0 hb_unb t
              have hkt : t - b i < b (i + 1) - b i := by omega
              have hteq : t = b i + (t - b i) := by omega
              have hv_ext := x.1.2.2 i
              rw [cumLen_succ, ← (x.2 i).2, ← hcum_fwd x i] at hv_ext
              have hsub := extract_sub_of_extract_flatten w (cumLen (fwd x) (b i)) (x.2 i).1
                hv_ext ⟨t - b i, hkt⟩
              have hfun_pre : (fun j : Fin (t - b i) ↦ (x.2 i).1 ⟨j.1, by omega⟩) =
                  (fun j : Fin (t - b i) ↦ fwd x (b i + j.1)) := by
                funext j; exact (hfwd_block x i j.1 (by omega)).symm
              rw [hfun_pre, ← cumLen_add_eq, ← hteq] at hsub
              rw [← hfwd_block x i (t - b i) hkt, ← hteq] at hsub
              simpa [cumLen_succ] using hsub⟩⟩
        invFun := fun ⟨u, hu⟩ ↦
          ⟨⟨fun i ↦ (List.ofFn (fun k : Fin (b (i + 1) - b i) ↦ u (b i + k.1))).flatten,
            by
              have hcum_inv : ∀ i, cumLen (fun i ↦
                  (List.ofFn (fun k : Fin (b (i + 1) - b i) ↦ u (b i + k.1))).flatten) i =
                  cumLen u (b i) := by
                intro i
                induction i with
                | zero => simp [hb0]
                | succ i ih =>
                  have hle : b i ≤ b (i + 1) := hb_mono (Nat.le_succ i)
                  rw [cumLen_succ, ih, ← cumLen_add_eq]
                  congr 1; omega
              constructor
              · intro N
                rcases hu.1 N with ⟨m, hm⟩
                rcases hb_unb m with ⟨i, hi⟩
                refine ⟨i, ?_⟩
                rw [hcum_inv i]
                exact le_trans hm (cumLen_mono u hi)
              · intro i
                rw [cumLen_succ, hcum_inv i]
                apply extract_eq_of_flatten_ofFn w (cumLen u (b i))
                intro k
                rw [← cumLen_add_eq]
                simpa [cumLen_succ] using hu.2 (b i + k.1)⟩,
           fun i ↦ ⟨fun k : Fin (b (i + 1) - b i) ↦ u (b i + k.1), rfl⟩⟩
        left_inv := by
          rintro ⟨⟨v, hv⟩, seg⟩
          have hv_eq : (fun i ↦
              (List.ofFn (fun k : Fin (b (i + 1) - b i) ↦
                fwd ⟨⟨v, hv⟩, seg⟩ (b i + k.1))).flatten) = v := by
            funext i
            have hfun : (fun k : Fin (b (i + 1) - b i) ↦ fwd ⟨⟨v, hv⟩, seg⟩ (b i + k.1)) =
                (seg i).1 := by
              funext k; exact hfwd_block ⟨⟨v, hv⟩, seg⟩ i k.1 k.2
            rw [hfun, (seg i).2]
          refine Sigma.ext (Subtype.ext hv_eq) ?_
          refine Function.hfunext rfl (fun i i' hi ↦ ?_)
          subst hi
          refine (Subtype.heq_iff_coe_eq (fun _ ↦ by
            dsimp only; rw [congrFun hv_eq i])).mpr ?_
          funext k
          exact hfwd_block ⟨⟨v, hv⟩, seg⟩ i k.1 k.2
        right_inv := by
          rintro ⟨u, hu⟩
          apply Subtype.ext
          funext t
          dsimp only [fwd]
          have h1 : b (psBlockIdx b hb0 hb_unb t) ≤ t := psBlockIdx_le hb0 hb_unb t
          exact congrArg u (by omega) }
    rw [← csum_equiv e]
    refine csum_congr (fun x ↦ ?_)
    have hgr := CompleteSemiringSemimodulePair.infProd_group (S := S) (V := S)
      (fun t ↦ r t ((e x).1 t)) b hb0 hb_mono hb_unb
    rw [← hgr]
    congr 1
    funext i
    have hsh := listProdRange_shift (fun t ↦ r t ((e x).1 t)) 0 (b (i + 1) - b i) (b i)
    rw [Nat.zero_add,
      show b (i + 1) - b i + b i = b (i + 1) by
        have := hb_mono (show i ≤ i + 1 by omega); omega] at hsh
    rw [hsh]
    refine listProdRange_congr (fun k _ hk ↦ ?_)
    have hcomm : k + b i = b i + k := Nat.add_comm k (b i)
    simp only [hk, ↓reduceDIte, hcomm]
    dsimp only [e, Equiv.coe_fn_mk]
    rw [hfwd_block x i k hk]
  infProd_shift r := by
    ext w
    change (r 0 • (OmegaPowerSeries.mk fun w' ↦ csum.{u}
        (fun u' : {u' : ℕ → List α // IsOmegaFactorization u' w'} ↦
          CompleteSemiringSemimodulePair.infProd (S := S) (V := S)
            (fun m ↦ r (m + 1) (u'.1 m))))) w = _
    rw [OmegaPowerSeries.smul_apply]
    change csum.{u} (fun k : ℕ ↦ r 0 (w.take k) *
        csum.{u} (fun u' : {u' : ℕ → List α // IsOmegaFactorization u' (w.drop k)} ↦
          CompleteSemiringSemimodulePair.infProd (S := S) (V := S)
            (fun m ↦ r (m + 1) (u'.1 m)))) =
      csum.{u} (fun u : {u : ℕ → List α // IsOmegaFactorization u w} ↦
        CompleteSemiringSemimodulePair.infProd (S := S) (V := S) (fun m ↦ r m (u.1 m)))
    simp_rw [mul_csum]
    rw [csum_sigma (fun p : Σ k : ℕ, {u' : ℕ → List α // IsOmegaFactorization u' (w.drop k)} ↦
        r 0 (w.take p.1) *
          CompleteSemiringSemimodulePair.infProd (S := S) (V := S)
            (fun m ↦ r (m + 1) (p.2.1 m)))]
    have hcum_cons : ∀ (v : List α) (u' : ℕ → List α) (m : ℕ),
        cumLen (seqCons v u') (m + 1) = v.length + cumLen u' m := by
      intro v u' m
      induction m with
      | zero => simp [cumLen, seqCons_zero]
      | succ m ih => rw [cumLen_succ, ih, cumLen_succ, seqCons_succ, Nat.add_assoc]
    let e : (Σ k : ℕ, {u' : ℕ → List α // IsOmegaFactorization u' (w.drop k)}) ≃
        {u : ℕ → List α // IsOmegaFactorization u w} :=
      { toFun := fun ⟨k, ⟨u', hu'⟩⟩ ↦
          ⟨seqCons (w.take k) u',
           ⟨fun N ↦ by
              rcases hu'.1 N with ⟨m, hm⟩
              refine ⟨m + 1, ?_⟩
              rw [hcum_cons]; omega,
            fun m ↦ by
              cases m with
              | zero =>
                simp [cumLen, seqCons_zero, Cslib.ωSequence.extract_eq_take]
              | succ m' =>
                rw [hcum_cons, hcum_cons, Cslib.ωSequence.length_take,
                  ← Cslib.ωSequence.extract_drop, seqCons_succ]
                exact hu'.2 m'⟩⟩
        invFun := fun ⟨u, hu⟩ ↦
          ⟨(u 0).length,
           ⟨fun m ↦ u (m + 1),
            ⟨fun N ↦ by
               rcases hu.1 ((u 0).length + N) with ⟨m, hm⟩
               cases m with
               | zero =>
                 have h0 : N = 0 := by simp [cumLen] at hm; omega
                 subst h0; exact ⟨0, Nat.zero_le _⟩
               | succ m' =>
                 have hceq : cumLen u (m' + 1) = (u 0).length + cumLen (fun t ↦ u (t + 1)) m' := by
                   have := hcum_cons (u 0) (fun t ↦ u (t + 1)) m'
                   have hseq : seqCons (u 0) (fun t ↦ u (t + 1)) = u := by
                     funext t; cases t with
                     | zero => exact seqCons_zero _ _
                     | succ t' => exact seqCons_succ _ _ t'
                   rwa [hseq] at this
                 rw [hceq] at hm
                 exact ⟨m', by omega⟩,
             fun m ↦ by
               have hseq : seqCons (u 0) (fun t ↦ u (t + 1)) = u := by
                 funext t; cases t with
                 | zero => exact seqCons_zero _ _
                 | succ t' => exact seqCons_succ _ _ t'
               have hc1 : cumLen u (m + 1) = (u 0).length + cumLen (fun t ↦ u (t + 1)) m := by
                 simpa [hseq] using hcum_cons (u 0) (fun t ↦ u (t + 1)) m
               have hc2 : cumLen u (m + 2) = (u 0).length + cumLen (fun t ↦ u (t + 1)) (m + 1) := by
                 simpa [hseq] using hcum_cons (u 0) (fun t ↦ u (t + 1)) (m + 1)
               rw [Cslib.ωSequence.extract_drop, ← hc1, ← hc2]
               exact hu.2 (m + 1)⟩⟩⟩
        left_inv := by
          rintro ⟨k, ⟨u', hu'⟩⟩
          have hk : (seqCons (w.take k) u' 0).length = k := by
            simp [seqCons_zero]
          refine Sigma.ext hk ?_
          refine (Subtype.heq_iff_coe_eq (fun _ ↦ by dsimp only; rw [hk])).mpr ?_
          funext m; exact seqCons_succ _ _ m
        right_inv := by
          rintro ⟨u, hu⟩
          apply Subtype.ext
          funext m
          dsimp only
          cases m with
          | zero =>
            have h0 := hu.2 0
            rw [seqCons_zero]
            simpa [cumLen, Cslib.ωSequence.extract_eq_take] using h0
          | succ m' => exact seqCons_succ _ _ m' }
    rw [← csum_equiv e]
    refine csum_congr (fun ⟨k, ⟨u', hu'⟩⟩ ↦ ?_)
    dsimp only [e, Equiv.coe_fn_mk]
    have hshift := CompleteSemiringSemimodulePair.infProd_shift (S := S) (V := S)
      (fun m ↦ r m (seqCons (w.take k) u' m))
    simpa [seqCons_zero, seqCons_succ] using hshift
  infProd_infSum {I} f := by
    ext w
    change csum.{u} (fun u : {u : ℕ → List α // IsOmegaFactorization u w} ↦
        CompleteSemiringSemimodulePair.infProd (S := S) (V := S)
          (fun j ↦ CompleteAddCommMonoid.infSum (fun i ↦ f j i (u.1 j)))) =
      CompleteAddCommMonoid.infSum (fun g : (∀ j, I j) ↦
        csum.{u} (fun u : {u : ℕ → List α // IsOmegaFactorization u w} ↦
          CompleteSemiringSemimodulePair.infProd (S := S) (V := S) (fun j ↦ f j (g j) (u.1 j))))
    rw [← csum_eq_infSum]
    simp_rw [CompleteSemiringSemimodulePair.infProd_infSum, ← csum_eq_infSum]
    exact csum_comm _

/-- Coordinate formula for `infProd` on `(FormalPowerSeries S α, OmegaPowerSeries S α)`. -/
theorem OmegaPowerSeries.infProd_apply [Semiring S] [CompleteSemiring.{u} S]
    [CompleteStarOmegaSemiring.{u} S]
    (r : ℕ → FormalPowerSeries S α) (w : Cslib.ωSequence α) :
    (CompleteSemiringSemimodulePair.infProd.{u}
      (S := FormalPowerSeries S α) (V := OmegaPowerSeries S α) r) w =
      csum.{u} (fun u : {u : ℕ → List α // IsOmegaFactorization u w} ↦
        CompleteSemiringSemimodulePair.infProd (S := S) (V := S) (fun m ↦ r m (u.1 m))) := by rfl

/-! ### Polynomial subsets `S ⟨α ∪ {ε}⟩` and `{0, 1} ⟨α ∪ {ε}⟩`, and Boolean isomorphism -/

/-- The subset `S ⟨α ∪ {ε}⟩ ⊆ S ≪ α^* ≫` of finitely supported formal power series supported on
words of length at most `1` (`main.tex:831-832`). -/
def ShortSeries (S : Type w) [Zero S] (α : Type u) : Set (FormalPowerSeries S α) :=
  {r | (Function.support (fun w ↦ r w)).Finite ∧ ∀ w, r w ≠ 0 → w.length ≤ 1}

/-- Characterization of membership in `ShortSeries S α`. -/
theorem mem_shortSeries_iff [Zero S] {r : FormalPowerSeries S α} :
    r ∈ ShortSeries S α ↔
      (Function.support (fun w ↦ r w)).Finite ∧ ∀ w, r w ≠ 0 → w.length ≤ 1 := by rfl

/-- Every series in `ShortSeries S α` has finite support. -/
theorem ShortSeries.finite_support [Zero S] {r : FormalPowerSeries S α}
    (hr : r ∈ ShortSeries S α) : (Function.support (fun w ↦ r w)).Finite :=
  hr.1

/-- Every word in the support of a `ShortSeries S α` has length at most `1`. -/
theorem ShortSeries.length_le_one [Zero S] {r : FormalPowerSeries S α}
    (hr : r ∈ ShortSeries S α) {w : List α} (hw : r w ≠ 0) : w.length ≤ 1 :=
  hr.2 w hw

/-- `0 ∈ S ⟨α ∪ {ε}⟩`. -/
theorem zero_mem_shortSeries [AddCommMonoid S] :
    (0 : FormalPowerSeries S α) ∈ ShortSeries S α := by
  refine ⟨by simp [Function.support], fun w hw ↦ absurd rfl hw⟩

/-- `1 ∈ S ⟨α ∪ {ε}⟩`. -/
theorem one_mem_shortSeries [Semiring S] :
    (1 : FormalPowerSeries S α) ∈ ShortSeries S α := by
  refine ⟨(Set.finite_singleton ([] : List α)).subset (fun w hw ↦ ?_), fun w hw ↦ ?_⟩
  · simp only [Function.mem_support, FormalPowerSeries.one_apply] at hw
    by_contra hne
    rw [Set.mem_singleton_iff] at hne
    exact hw (by simp [hne])
  · simp only [FormalPowerSeries.one_apply] at hw
    by_cases hnil : w = []
    · simp [hnil]
    · simp [hnil] at hw

/-- The subset `{0, 1} ⟨α ∪ {ε}⟩ ⊆ ℕ∞ ≪ α^* ≫` (`main.tex:1108`). -/
def ZeroOneShortSeries (α : Type u) : Set (FormalPowerSeries ℕ∞ α) :=
  {r | r ∈ ShortSeries ℕ∞ α ∧ ∀ w, r w = 0 ∨ r w = 1}

/-- Characterization of membership in `ZeroOneShortSeries α`. -/
theorem mem_zeroOneShortSeries_iff {r : FormalPowerSeries ℕ∞ α} :
    r ∈ ZeroOneShortSeries α ↔ r ∈ ShortSeries ℕ∞ α ∧ ∀ w, r w = 0 ∨ r w = 1 := by rfl

/-- Every series in `ZeroOneShortSeries α` lies in `ShortSeries ℕ∞ α`. -/
theorem ZeroOneShortSeries.mem_shortSeries {r : FormalPowerSeries ℕ∞ α}
    (hr : r ∈ ZeroOneShortSeries α) : r ∈ ShortSeries ℕ∞ α :=
  hr.1

/-- Every coefficient of a series in `ZeroOneShortSeries α` is `0` or `1`. -/
theorem ZeroOneShortSeries.eq_zero_or_one {r : FormalPowerSeries ℕ∞ α}
    (hr : r ∈ ZeroOneShortSeries α) (w : List α) : r w = 0 ∨ r w = 1 :=
  hr.2 w

/-- Inclusion `{0, 1} ⟨α ∪ {ε}⟩ ⊆ ℕ∞ ⟨α ∪ {ε}⟩`. -/
theorem zeroOneShortSeries_subset_shortSeries :
    ZeroOneShortSeries α ⊆ ShortSeries ℕ∞ α :=
  fun _ hr ↦ hr.1

/-- `0 ∈ {0, 1} ⟨α ∪ {ε}⟩`. -/
theorem zero_mem_zeroOneShortSeries :
    (0 : FormalPowerSeries ℕ∞ α) ∈ ZeroOneShortSeries α :=
  ⟨zero_mem_shortSeries, fun _ ↦ Or.inl rfl⟩

/-- `1 ∈ {0, 1} ⟨α ∪ {ε}⟩`. -/
theorem one_mem_zeroOneShortSeries :
    (1 : FormalPowerSeries ℕ∞ α) ∈ ZeroOneShortSeries α :=
  ⟨one_mem_shortSeries, fun w ↦ by by_cases h : w = [] <;> simp [h]⟩

/-- Canonical isomorphism `𝔹 ≪ α^* ≫ ≃ Language α` (`main.tex:1046-1048`). -/
noncomputable def boolSeriesEquivLanguage (α : Type u) :
    FormalPowerSeries BoolSemiring α ≃ Language α where
  toFun r := {w : List α | (r w).val = true}
  invFun L := by
    classical
    exact ⟨fun w ↦ ⟨decide (w ∈ L)⟩⟩
  left_inv r := by
    classical
    ext w
    dsimp only [FormalPowerSeries.mk_apply]
    rw [Bool.eq_iff_iff]
    exact decide_eq_true_iff
  right_inv L := by
    classical
    ext w
    exact decide_eq_true_iff

/-- Membership characterization for `boolSeriesEquivLanguage`. -/
theorem mem_boolSeriesEquivLanguage_iff (r : FormalPowerSeries BoolSemiring α) (w : List α) :
    w ∈ boolSeriesEquivLanguage α r ↔ (r w).val = true := by rfl

/-- Canonical isomorphism `𝔹 ≪ α^ω ≫ ≃ Cslib.ωLanguage α` (`main.tex:1046-1048`). -/
noncomputable def boolOmegaSeriesEquivOmegaLanguage (α : Type u) :
    OmegaPowerSeries BoolSemiring α ≃ Cslib.ωLanguage α where
  toFun v := Cslib.ωLanguage.ofSet {w : Cslib.ωSequence α | (v w).val = true}
  invFun L := by
    classical
    exact ⟨fun w ↦ ⟨decide (w ∈ L)⟩⟩
  left_inv v := by
    classical
    ext w
    dsimp only [OmegaPowerSeries.mk_apply]
    simp [Cslib.ωLanguage.mem_def]
    rfl
  right_inv L := by
    classical
    apply Cslib.ωLanguage.mem_ext
    intro w
    simp [Cslib.ωLanguage.mem_def]

/-- Membership characterization for `boolOmegaSeriesEquivOmegaLanguage`. -/
theorem mem_boolOmegaSeriesEquivOmegaLanguage_iff (v : OmegaPowerSeries BoolSemiring α)
    (w : Cslib.ωSequence α) :
    w ∈ boolOmegaSeriesEquivOmegaLanguage α v ↔ (v w).val = true := by rfl

end FormalPowerSeriesAlgebra

end Papers.arxiv_1701_08703
