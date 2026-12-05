module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongsheng Zhao, Luoshan Xu, "Uniqueness of
   directed complete posets based on Scott closed set lattices", arXiv:1709.03700v4,
   https://arxiv.org/abs/1709.03700, DOI: https://doi.org/10.23638/LMCS-14(2:10)2018. Original
   paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_1709_03700.Quasicontinuous

import Mathlib.Tactic.Linarith

/-!
# Kou's Non-Sober $C_\sigma$-Unique Dcpo (Example 3.11, `arXiv:1709.03700v4`)

This module formalizes Example 3.11 (`lmc-zhao-xu_version_3.tex:388-408`) and the remark at
`lmc-zhao-xu_version_3.tex:472` of Dongsheng Zhao and Luoshan Xu, *Uniqueness of directed complete
posets based on Scott closed set lattices* (`arXiv:1709.03700v4`, LMCS 14(2:10) 2018), using
standard Lean axioms:

- `KouDcpo`: Kou's non-sober dcpo `X ∪ P_0`, where `X = (0, 1]` (`KouTop`) and
  `P_0 = {(k, a, b) : 0 < k < 1, 0 < b ≤ a ≤ 1}` (`KouBase`);
- `kou_isDirectedComplete`: `KouDcpo` is a dcpo;
- `kou_not_quasiSober`: `WithScott KouDcpo` is not sober;
- `kou_downLinear_base` and `kou_top_isLUB_downLinear`: every element is a directed supremum of
  down-linear elements;
- `kou_isBoundedSober`: `WithScott KouDcpo` is bounded-sober;
- `kou_isCσUnique`: `KouDcpo` is $C_\sigma$-unique (via Corollary 3.10);
- `kou_not_hasPropertyM`: `KouDcpo` does not satisfy property `M`.
-/

public section

namespace Papers.arxiv_1709_03700

open Set Topology TopologicalSpace Order

universe u

/-! ### Definition and partial order of Kou's dcpo -/

/-- The top layer `X = {x ∈ ℝ : 0 < x ≤ 1}` of Kou's dcpo (`lmc-zhao-xu_version_3.tex:391`). -/
abbrev KouTop : Type :=
  {x : ℝ // 0 < x ∧ x ≤ 1}

/-- The base layer `P_0 = {(k, a, b) ∈ ℝ³ : 0 < k < 1, 0 < b ≤ a ≤ 1}` of Kou's dcpo
(`lmc-zhao-xu_version_3.tex:391`). -/
abbrev KouBase : Type :=
  {t : ℝ × ℝ × ℝ // 0 < t.1 ∧ t.1 < 1 ∧ 0 < t.2.2 ∧ t.2.2 ≤ t.2.1 ∧ t.2.1 ≤ 1}

/-- Kou's dcpo `P = X ∪ P_0` (`lmc-zhao-xu_version_3.tex:391-400`). -/
inductive KouDcpo : Type where
  | top (x : KouTop) : KouDcpo
  | base (t : KouBase) : KouDcpo

/-- The partial order relation on `KouDcpo` defined by (i)–(iii) of
`lmc-zhao-xu_version_3.tex:394-400`. -/
def KouDcpo.le : KouDcpo → KouDcpo → Prop
  | .top x₁, .top x₂ => x₁ = x₂
  | .base t₁, .base t₂ => t₁.1.1 ≤ t₂.1.1 ∧ t₁.1.2.1 = t₂.1.2.1 ∧ t₁.1.2.2 = t₂.1.2.2
  | .base t, .top x => t.1.2.1 = x.1 ∨ (t.1.1 * t.1.2.2 ≤ x.1 ∧ x.1 < t.1.2.2)
  | .top _, .base _ => False

instance KouDcpo.instPartialOrder : PartialOrder KouDcpo where
  le := KouDcpo.le
  le_refl := fun u ↦ by
    cases u with
    | top _ => rfl
    | base _ => exact ⟨le_rfl, rfl, rfl⟩
  le_trans := fun u v w huv hvw ↦ by
    cases u with
    | top x =>
      cases v with
      | top y =>
        cases w with
        | top z => exact huv.trans hvw
        | base _ => exact False.elim hvw
      | base _ => exact False.elim huv
    | base t₁ =>
      cases v with
      | top x =>
        cases w with
        | top y => exact hvw ▸ huv
        | base _ => exact False.elim hvw
      | base t₂ =>
        cases w with
        | base t₃ =>
          exact ⟨huv.1.trans hvw.1, huv.2.1.trans hvw.2.1, huv.2.2.trans hvw.2.2⟩
        | top x =>
          rcases hvw with ha | ⟨hkb, hxb⟩
          · exact Or.inl (huv.2.1.trans ha)
          · refine Or.inr ⟨?_, huv.2.2 ▸ hxb⟩
            have hmul : t₁.1.1 * t₁.1.2.2 ≤ t₂.1.1 * t₂.1.2.2 := by
              rw [huv.2.2]
              exact mul_le_mul_of_nonneg_right huv.1 t₂.2.2.2.1.le
            exact hmul.trans hkb
  le_antisymm := fun u v huv hvu ↦ by
    cases u with
    | top x =>
      cases v with
      | top y => exact congrArg KouDcpo.top huv
      | base _ => exact False.elim huv
    | base t₁ =>
      cases v with
      | top _ => exact False.elim hvu
      | base t₂ =>
        refine congrArg KouDcpo.base (Subtype.ext ?_)
        exact Prod.ext (le_antisymm huv.1 hvu.1) (Prod.ext huv.2.1 huv.2.2)

@[simp]
theorem KouDcpo.top_le_top_iff {x₁ x₂ : KouTop} :
    KouDcpo.top x₁ ≤ KouDcpo.top x₂ ↔ x₁ = x₂ := by
  rfl

@[simp]
theorem KouDcpo.base_le_base_iff {t₁ t₂ : KouBase} :
    KouDcpo.base t₁ ≤ KouDcpo.base t₂ ↔
      t₁.1.1 ≤ t₂.1.1 ∧ t₁.1.2.1 = t₂.1.2.1 ∧ t₁.1.2.2 = t₂.1.2.2 := by
  rfl

@[simp]
theorem KouDcpo.base_le_top_iff {t : KouBase} {x : KouTop} :
    KouDcpo.base t ≤ KouDcpo.top x ↔
      t.1.2.1 = x.1 ∨ (t.1.1 * t.1.2.2 ≤ x.1 ∧ x.1 < t.1.2.2) := by
  rfl

@[simp]
theorem KouDcpo.not_top_le_base {x : KouTop} {t : KouBase} :
    ¬ KouDcpo.top x ≤ KouDcpo.base t := by
  exact id

/-! ### Private ray and supremum helpers -/

section KouHelpers

private def kouRay (a b : ℝ) (hb : 0 < b) (hba : b ≤ a) (ha : a ≤ 1) : Set KouDcpo :=
  {u : KouDcpo | ∃ (k : ℝ) (hk0 : 0 < k) (hk1 : k < 1),
    u = KouDcpo.base ⟨(k, a, b), hk0, hk1, hb, hba, ha⟩}

private theorem kouRay_nonempty {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) (ha : a ≤ 1) :
    (kouRay a b hb hba ha).Nonempty :=
  ⟨KouDcpo.base ⟨(1 / 2, a, b), by norm_num, by norm_num, hb, hba, ha⟩,
    1 / 2, by norm_num, by norm_num, rfl⟩

private theorem kouRay_directed {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) (ha : a ≤ 1) :
    DirectedOn (· ≤ ·) (kouRay a b hb hba ha) := by
  rintro _ ⟨k₁, hk₁0, hk₁1, rfl⟩ _ ⟨k₂, hk₂0, hk₂1, rfl⟩
  refine ⟨KouDcpo.base ⟨(max k₁ k₂, a, b), lt_max_of_lt_left hk₁0, max_lt hk₁1 hk₂1, hb, hba, ha⟩,
    ⟨max k₁ k₂, lt_max_of_lt_left hk₁0, max_lt hk₁1 hk₂1, rfl⟩, ?_, ?_⟩
  · exact ⟨le_max_left k₁ k₂, rfl, rfl⟩
  · exact ⟨le_max_right k₁ k₂, rfl, rfl⟩

private theorem kouRay_isLUB {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) (ha : a ≤ 1) :
    IsLUB (kouRay a b hb hba ha) (KouDcpo.top ⟨a, hb.trans_le hba, ha⟩) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨k, hk0, hk1, rfl⟩
    exact Or.inl rfl
  · intro w hw
    cases w with
    | base t_w =>
      let k : ℝ := (t_w.1.1 + 1) / 2
      have hk0 : 0 < k := by change 0 < (t_w.1.1 + 1) / 2; linarith [t_w.2.1]
      have hk1 : k < 1 := by change (t_w.1.1 + 1) / 2 < 1; linarith [t_w.2.2.1]
      have hle : KouDcpo.base ⟨(k, a, b), hk0, hk1, hb, hba, ha⟩ ≤ KouDcpo.base t_w :=
        hw ⟨k, hk0, hk1, rfl⟩
      have hkle : (t_w.1.1 + 1) / 2 ≤ t_w.1.1 := hle.1
      linarith [t_w.2.2.1]
    | top y =>
      rw [KouDcpo.top_le_top_iff]
      apply Subtype.ext
      by_contra hne
      have hhalf : KouDcpo.base ⟨(1 / 2, a, b), by norm_num, by norm_num, hb, hba, ha⟩ ≤
          KouDcpo.top y := hw ⟨1 / 2, by norm_num, by norm_num, rfl⟩
      rcases hhalf with ha_eq | ⟨_, hyb⟩
      · exact hne ha_eq
      · let k : ℝ := (y.1 / b + 1) / 2
        have hydiv_pos : 0 < y.1 / b := div_pos y.2.1 hb
        have hydiv_lt : y.1 / b < 1 := (div_lt_one hb).mpr hyb
        have hk0 : 0 < k := by change 0 < (y.1 / b + 1) / 2; linarith
        have hk1 : k < 1 := by change (y.1 / b + 1) / 2 < 1; linarith
        have hle : KouDcpo.base ⟨(k, a, b), hk0, hk1, hb, hba, ha⟩ ≤ KouDcpo.top y :=
          hw ⟨k, hk0, hk1, rfl⟩
        rcases hle with ha_eq | ⟨hkb, _⟩
        · exact hne ha_eq
        · have hlt : y.1 / b < k := by change y.1 / b < (y.1 / b + 1) / 2; linarith
          have hlt' : y.1 < k * b := (div_lt_iff₀ hb).mp hlt
          linarith

private theorem isLUB_same_ab {S : Set KouDcpo} {a b m : ℝ}
    (hb : 0 < b) (hba : b ≤ a) (ha : a ≤ 1)
    (hS : ∀ u ∈ S, ∃ t : KouBase, u = KouDcpo.base t ∧ t.1.2.1 = a ∧ t.1.2.2 = b)
    (hSne : S.Nonempty)
    (hK : IsLUB {k : ℝ | ∃ t : KouBase, KouDcpo.base t ∈ S ∧ t.1.1 = k} m)
    (hm0 : 0 < m) (hm1 : m < 1) :
    IsLUB S (KouDcpo.base ⟨(m, a, b), hm0, hm1, hb, hba, ha⟩) := by
  refine ⟨?_, ?_⟩
  · intro u hu
    obtain ⟨t, rfl, hta, htb⟩ := hS u hu
    exact ⟨hK.1 ⟨t, hu, rfl⟩, hta, htb⟩
  · intro w hw
    obtain ⟨u₀, hu₀⟩ := hSne
    obtain ⟨t₀, rfl, ht₀a, ht₀b⟩ := hS u₀ hu₀
    cases w with
    | base t_w =>
      have h0 := hw hu₀
      have htw_a : a = t_w.1.2.1 := ht₀a.symm.trans h0.2.1
      have htw_b : b = t_w.1.2.2 := ht₀b.symm.trans h0.2.2
      refine ⟨hK.2 ?_, htw_a, htw_b⟩
      rintro k ⟨t, htS, rfl⟩
      exact (hw htS).1
    | top y =>
      by_cases hay : a = y.1
      · exact Or.inl hay
      · refine Or.inr ⟨?_, ?_⟩
        · have hub : ∀ k ∈ {k : ℝ | ∃ t : KouBase, KouDcpo.base t ∈ S ∧ t.1.1 = k},
              k ≤ y.1 / b := by
            rintro k ⟨t, htS, rfl⟩
            obtain ⟨t', heq, ht'a, ht'b⟩ := hS _ htS
            have hteq : t = t' := by cases heq; rfl
            subst hteq
            rcases hw htS with ha_eq | ⟨hkb, _⟩
            · exact (hay (ht'a.symm.trans ha_eq)).elim
            · rw [le_div_iff₀ hb]
              rwa [← ht'b]
          exact (le_div_iff₀ hb).mp (hK.2 hub)
        · rcases hw hu₀ with ha_eq | ⟨_, hyb⟩
          · exact (hay (ht₀a.symm.trans ha_eq)).elim
          · exact ht₀b ▸ hyb

private theorem isLUB_same_ab_top {S : Set KouDcpo} {a b : ℝ}
    (hb : 0 < b) (hba : b ≤ a) (ha : a ≤ 1)
    (hS : ∀ u ∈ S, ∃ t : KouBase, u = KouDcpo.base t ∧ t.1.2.1 = a ∧ t.1.2.2 = b)
    (hSne : S.Nonempty)
    (hK : IsLUB {k : ℝ | ∃ t : KouBase, KouDcpo.base t ∈ S ∧ t.1.1 = k} 1) :
    IsLUB S (KouDcpo.top ⟨a, hb.trans_le hba, ha⟩) := by
  refine ⟨?_, ?_⟩
  · intro u hu
    obtain ⟨t, rfl, hta, _⟩ := hS u hu
    exact Or.inl hta
  · intro w hw
    obtain ⟨u₀, hu₀⟩ := hSne
    obtain ⟨t₀, rfl, ht₀a, ht₀b⟩ := hS u₀ hu₀
    cases w with
    | base t_w =>
      have h1 : (1 : ℝ) ≤ t_w.1.1 := hK.2 fun k ⟨t, htS, hk⟩ ↦ hk ▸ (hw htS).1
      linarith [t_w.2.2.1]
    | top y =>
      rw [KouDcpo.top_le_top_iff]
      apply Subtype.ext
      by_contra hne
      rcases hw hu₀ with ha_eq | ⟨_, hyb⟩
      · exact hne (ht₀a.symm.trans ha_eq)
      · rw [ht₀b] at hyb
        have hlt1 : y.1 / b < 1 := (div_lt_one hb).mpr hyb
        have hnotub : ¬ (y.1 / b) ∈
            upperBounds {k : ℝ | ∃ t : KouBase, KouDcpo.base t ∈ S ∧ t.1.1 = k} := fun hub ↦
          hlt1.not_ge (hK.2 hub)
        rw [mem_upperBounds] at hnotub
        push Not at hnotub
        obtain ⟨k, ⟨t, htS, rfl⟩, hkgt⟩ := hnotub
        obtain ⟨t', heq, ht'a, ht'b⟩ := hS _ htS
        have hteq : t = t' := by cases heq; rfl
        subst hteq
        rcases hw htS with ha_eq | ⟨hkb, _⟩
        · exact hne (ht'a.symm.trans ha_eq)
        · have hlt : y.1 < t.1.1 * b := (div_lt_iff₀ hb).mp hkgt
          rw [ht'b] at hkb
          linarith

end KouHelpers

/-! ### Main properties of Kou's dcpo -/

/-- Kou's poset `KouDcpo` is directed complete (`lmc-zhao-xu_version_3.tex:389-400`). -/
instance kou_isDirectedComplete : Order.IsDirectedComplete KouDcpo := by
  refine ⟨fun D hDne hDdir ↦ ?_⟩
  by_cases htop : ∃ x : KouTop, KouDcpo.top x ∈ D
  · obtain ⟨x, hxD⟩ := htop
    refine ⟨KouDcpo.top x, fun d hd ↦ ?_, fun w hw ↦ hw hxD⟩
    obtain ⟨c, _, hdc, hxc⟩ := hDdir d hd (KouDcpo.top x) hxD
    cases c with
    | top y =>
      have hxy : x = y := hxc
      exact hxy ▸ hdc
    | base _ => exact False.elim hxc
  · push Not at htop
    obtain ⟨u₀, hu₀⟩ := hDne
    cases u₀ with
    | top x => exact (htop x hu₀).elim
    | base t₀ =>
      let a₀ := t₀.1.2.1
      let b₀ := t₀.1.2.2
      have hDab : ∀ u ∈ D, ∃ t : KouBase, u = KouDcpo.base t ∧ t.1.2.1 = a₀ ∧ t.1.2.2 = b₀ := by
        intro u hu
        cases u with
        | top x => exact (htop x hu).elim
        | base t =>
          obtain ⟨c, hcD, htc, ht₀c⟩ := hDdir (KouDcpo.base t) hu (KouDcpo.base t₀) hu₀
          cases c with
          | top x => exact (htop x hcD).elim
          | base t' =>
            exact ⟨t, rfl, htc.2.1.trans ht₀c.2.1.symm, htc.2.2.trans ht₀c.2.2.symm⟩
      let K : Set ℝ := {k : ℝ | ∃ t : KouBase, KouDcpo.base t ∈ D ∧ t.1.1 = k}
      have hKne : K.Nonempty := ⟨t₀.1.1, t₀, hu₀, rfl⟩
      have hKbdd : BddAbove K := ⟨1, by rintro _ ⟨t, _, rfl⟩; exact t.2.2.1.le⟩
      have hKlub : IsLUB K (sSup K) := isLUB_csSup hKne hKbdd
      have hm0 : 0 < sSup K := lt_of_lt_of_le t₀.2.1 (hKlub.1 ⟨t₀, hu₀, rfl⟩)
      have hm_le : sSup K ≤ 1 := hKlub.2 (by rintro _ ⟨t, _, rfl⟩; exact t.2.2.1.le)
      rcases lt_or_eq_of_le hm_le with hm1 | hm1
      · exact ⟨KouDcpo.base ⟨(sSup K, a₀, b₀), hm0, hm1, t₀.2.2.2.1, t₀.2.2.2.2.1, t₀.2.2.2.2.2⟩,
          isLUB_same_ab t₀.2.2.2.1 t₀.2.2.2.2.1 t₀.2.2.2.2.2 hDab ⟨_, hu₀⟩ hKlub hm0 hm1⟩
      · exact ⟨KouDcpo.top ⟨a₀, t₀.2.2.2.1.trans_le t₀.2.2.2.2.1, t₀.2.2.2.2.2⟩,
          isLUB_same_ab_top t₀.2.2.2.1 t₀.2.2.2.2.1 t₀.2.2.2.2.2 hDab ⟨_, hu₀⟩
            (by rwa [hm1] at hKlub)⟩

/-- The Scott space `WithScott KouDcpo` is not sober (`lmc-zhao-xu_version_3.tex:389`). -/
theorem kou_not_quasiSober : ¬ QuasiSober (WithScott KouDcpo) := by
  have hirr : IsIrreducible (Set.univ : Set (WithScott KouDcpo)) := by
    refine ⟨⟨WithScott.toScott (KouDcpo.top ⟨1, by norm_num, le_rfl⟩), trivial⟩, ?_⟩
    intro U V hU hV ⟨u₁, _, hu₁U⟩ ⟨u₂, _, hu₂V⟩
    have hUord : IsUpperSet (WithScott.toScott ⁻¹' U) ∧
        ∀ D : Set KouDcpo, D.Nonempty → DirectedOn (· ≤ ·) D → ∀ u : KouDcpo, IsLUB D u →
          u ∈ WithScott.toScott ⁻¹' U → (D ∩ (WithScott.toScott ⁻¹' U)).Nonempty := by
      have hcl := Topology.IsScott.isClosed_iff_isLowerSet_and_dirSupClosed.mp hU.isClosed_compl
      refine ⟨fun x y hxy hx ↦ ?_, fun D hDne hDdir u hu huU ↦ ?_⟩
      · by_contra hy
        exact hcl.1 hxy hy hx
      · by_contra hemp
        rw [not_nonempty_iff_eq_empty] at hemp
        have hsub : WithScott.toScott '' D ⊆ Uᶜ := by
          rintro _ ⟨d, hdD, rfl⟩ hdU
          have : d ∈ D ∩ (WithScott.toScott ⁻¹' U) := ⟨hdD, hdU⟩
          rw [hemp] at this; exact this
        have hdir' : DirectedOn (· ≤ ·) (WithScott.toScott '' D) := by
          rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
          obtain ⟨c, hc, hac, hbc⟩ := hDdir a ha b hb
          exact ⟨WithScott.toScott c, mem_image_of_mem _ hc, hac, hbc⟩
        have hlub' : IsLUB (WithScott.toScott '' D) (WithScott.toScott u) :=
          ⟨by rintro _ ⟨a, ha, rfl⟩; exact hu.1 ha,
            fun w hw ↦ hu.2 fun a ha ↦ hw (mem_image_of_mem _ ha)⟩
        exact hcl.2 hsub (hDne.image _) hdir' hlub' huU
    have hVord : IsUpperSet (WithScott.toScott ⁻¹' V) ∧
        ∀ D : Set KouDcpo, D.Nonempty → DirectedOn (· ≤ ·) D → ∀ u : KouDcpo, IsLUB D u →
          u ∈ WithScott.toScott ⁻¹' V → (D ∩ (WithScott.toScott ⁻¹' V)).Nonempty := by
      have hcl := Topology.IsScott.isClosed_iff_isLowerSet_and_dirSupClosed.mp hV.isClosed_compl
      refine ⟨fun x y hxy hx ↦ ?_, fun D hDne hDdir u hu huV ↦ ?_⟩
      · by_contra hy
        exact hcl.1 hxy hy hx
      · by_contra hemp
        rw [not_nonempty_iff_eq_empty] at hemp
        have hsub : WithScott.toScott '' D ⊆ Vᶜ := by
          rintro _ ⟨d, hdD, rfl⟩ hdV
          have : d ∈ D ∩ (WithScott.toScott ⁻¹' V) := ⟨hdD, hdV⟩
          rw [hemp] at this; exact this
        have hdir' : DirectedOn (· ≤ ·) (WithScott.toScott '' D) := by
          rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
          obtain ⟨c, hc, hac, hbc⟩ := hDdir a ha b hb
          exact ⟨WithScott.toScott c, mem_image_of_mem _ hc, hac, hbc⟩
        have hlub' : IsLUB (WithScott.toScott '' D) (WithScott.toScott u) :=
          ⟨by rintro _ ⟨a, ha, rfl⟩; exact hu.1 ha,
            fun w hw ↦ hu.2 fun a ha ↦ hw (mem_image_of_mem _ ha)⟩
        exact hcl.2 hsub (hDne.image _) hdir' hlub' huV
    have hexTop : ∀ {W : Set (WithScott KouDcpo)}, IsUpperSet (WithScott.toScott ⁻¹' W) →
        ∀ u ∈ W, ∃ x : KouTop, WithScott.toScott (KouDcpo.top x) ∈ W := by
      intro W hWup u huW
      cases h : WithScott.ofScott u with
      | top x =>
        refine ⟨x, ?_⟩
        rwa [← h, WithScott.toScott_ofScott]
      | base t =>
        let x : KouTop := ⟨t.1.2.1, t.2.2.2.1.trans_le t.2.2.2.2.1, t.2.2.2.2.2⟩
        have hmem : KouDcpo.base t ∈ WithScott.toScott ⁻¹' W := by
          change WithScott.toScott (KouDcpo.base t) ∈ W
          rwa [← h, WithScott.toScott_ofScott]
        exact ⟨x, hWup (Or.inl rfl : KouDcpo.base t ≤ KouDcpo.top x) hmem⟩
    obtain ⟨x₁, hx₁U⟩ := hexTop hUord.1 u₁ hu₁U
    obtain ⟨x₂, hx₂V⟩ := hexTop hVord.1 u₂ hu₂V
    let b : ℝ := min x₁.1 x₂.1
    have hb0 : 0 < b := lt_min x₁.2.1 x₂.2.1
    have hbx₁ : b ≤ x₁.1 := min_le_left _ _
    have hbx₂ : b ≤ x₂.1 := min_le_right _ _
    have htop₁ : KouDcpo.top ⟨x₁.1, hb0.trans_le hbx₁, x₁.2.2⟩ = KouDcpo.top x₁ := rfl
    have htop₂ : KouDcpo.top ⟨x₂.1, hb0.trans_le hbx₂, x₂.2.2⟩ = KouDcpo.top x₂ := rfl
    obtain ⟨_, ⟨k₁, hk₁0, hk₁1, rfl⟩, hk₁U⟩ :=
      hUord.2 _ (kouRay_nonempty hb0 hbx₁ x₁.2.2) (kouRay_directed hb0 hbx₁ x₁.2.2) _
        (kouRay_isLUB hb0 hbx₁ x₁.2.2) (htop₁ ▸ hx₁U)
    obtain ⟨_, ⟨k₂, hk₂0, hk₂1, rfl⟩, hk₂V⟩ :=
      hVord.2 _ (kouRay_nonempty hb0 hbx₂ x₂.2.2) (kouRay_directed hb0 hbx₂ x₂.2.2) _
        (kouRay_isLUB hb0 hbx₂ x₂.2.2) (htop₂ ▸ hx₂V)
    let k : ℝ := max k₁ k₂
    have hk0 : 0 < k := lt_max_of_lt_left hk₁0
    have hk1 : k < 1 := max_lt hk₁1 hk₂1
    let xval : ℝ := ((k + 1) / 2) * b
    have hx0 : 0 < xval := mul_pos (by linarith) hb0
    have hxb : xval < b := by change ((k + 1) / 2) * b < b; nlinarith
    have hx1 : xval ≤ 1 := hxb.le.trans (hbx₁.trans x₁.2.2)
    let x : KouTop := ⟨xval, hx0, hx1⟩
    have hle₁ : KouDcpo.base ⟨(k₁, x₁.1, b), hk₁0, hk₁1, hb0, hbx₁, x₁.2.2⟩ ≤ KouDcpo.top x :=
      Or.inr ⟨by change k₁ * b ≤ ((k + 1) / 2) * b; nlinarith [le_max_left k₁ k₂], hxb⟩
    have hle₂ : KouDcpo.base ⟨(k₂, x₂.1, b), hk₂0, hk₂1, hb0, hbx₂, x₂.2.2⟩ ≤ KouDcpo.top x :=
      Or.inr ⟨by change k₂ * b ≤ ((k + 1) / 2) * b; nlinarith [le_max_right k₁ k₂], hxb⟩
    exact ⟨WithScott.toScott (KouDcpo.top x), trivial, hUord.1 hle₁ hk₁U, hVord.1 hle₂ hk₂V⟩
  intro hSob
  obtain ⟨d, hd⟩ := hSob.sober hirr isClosed_univ
  have hall : ∀ u : KouDcpo, u ≤ WithScott.ofScott d := fun u ↦ by
    have hmem : WithScott.toScott u ∈ closure ({d} : Set (WithScott KouDcpo)) := by
      rw [hd]; trivial
    rw [Topology.IsScott.closure_singleton, mem_Iic] at hmem
    exact hmem
  have h1 := hall (KouDcpo.top ⟨1 / 2, by norm_num, by norm_num⟩)
  have h2 := hall (KouDcpo.top ⟨1, by norm_num, le_rfl⟩)
  cases hd₀ : WithScott.ofScott d with
  | base _ =>
    rw [hd₀] at h1
    exact KouDcpo.not_top_le_base h1
  | top y =>
    rw [hd₀, KouDcpo.top_le_top_iff] at h1 h2
    have heq : (1 / 2 : ℝ) = 1 := congrArg Subtype.val (h1.trans h2.symm)
    norm_num at heq

/-- Every element of the base layer `P_0` of Kou's dcpo is down-linear
(`lmc-zhao-xu_version_3.tex:401`). -/
theorem kou_downLinear_base (t : KouBase) : IsDownLinear (KouDcpo.base t) := by
  rw [isDownLinear_iff]
  intro u₁ hu₁ u₂ hu₂ _
  cases u₁ with
  | top _ => exact False.elim (KouDcpo.not_top_le_base (mem_Iic.mp hu₁))
  | base t₁ =>
    cases u₂ with
    | top _ => exact False.elim (KouDcpo.not_top_le_base (mem_Iic.mp hu₂))
    | base t₂ =>
      rcases le_total t₁.1.1 t₂.1.1 with hle | hle
      · exact Or.inl ⟨hle, hu₁.2.1.trans hu₂.2.1.symm, hu₁.2.2.trans hu₂.2.2.symm⟩
      · exact Or.inr ⟨hle, hu₂.2.1.trans hu₁.2.1.symm, hu₂.2.2.trans hu₁.2.2.symm⟩

/-- Every element `top x` of Kou's dcpo is the supremum of the nonempty directed set
`{base (k, x, x) | 0 < k < 1}` of down-linear elements (`lmc-zhao-xu_version_3.tex:401`). -/
theorem kou_top_isLUB_downLinear (x : KouTop) :
    ∃ D : Set KouDcpo, D.Nonempty ∧ DirectedOn (· ≤ ·) D ∧
      (∀ d ∈ D, IsDownLinear d) ∧ IsLUB D (KouDcpo.top x) := by
  refine ⟨kouRay x.1 x.1 x.2.1 le_rfl x.2.2,
    kouRay_nonempty x.2.1 le_rfl x.2.2,
    kouRay_directed x.2.1 le_rfl x.2.2, ?_, ?_⟩
  · rintro _ ⟨k, hk0, hk1, rfl⟩
    exact kou_downLinear_base _
  · exact kouRay_isLUB x.2.1 le_rfl x.2.2

/-- The Scott space `WithScott KouDcpo` is bounded-sober (`lmc-zhao-xu_version_3.tex:404-407`). -/
theorem kou_isBoundedSober : IsBoundedSober (WithScott KouDcpo) := by
  rw [isBoundedSober_iff]
  refine ⟨t0Space_withScott KouDcpo, fun F ⟨v, hv⟩ ↦ ?_⟩
  let F₀ : Set KouDcpo := WithScott.toScott ⁻¹' (F : Set (WithScott KouDcpo))
  have hFord : IsLowerSet F₀ ∧ DirSupClosed F₀ := by
    have hcl := Topology.IsScott.isClosed_iff_isLowerSet_and_dirSupClosed.mp F.isClosed
    refine ⟨fun a b hba ha ↦ hcl.1 hba ha, fun D hDsub hDne hDdir u hu ↦ ?_⟩
    have hdir' : DirectedOn (· ≤ ·) (WithScott.toScott '' D) := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      obtain ⟨c, hc, hac, hbc⟩ := hDdir a ha b hb
      exact ⟨WithScott.toScott c, mem_image_of_mem _ hc, hac, hbc⟩
    have hlub' : IsLUB (WithScott.toScott '' D) (WithScott.toScott u) :=
      ⟨by rintro _ ⟨a, ha, rfl⟩; exact hu.1 ha,
        fun w hw ↦ hu.2 fun a ha ↦ hw (mem_image_of_mem _ ha)⟩
    exact hcl.2 (image_subset_iff.mpr hDsub) (hDne.image _) hdir' hlub'
  have hF₀ne : F₀.Nonempty := by
    obtain ⟨z, hz⟩ := F.isIrreducible.nonempty
    exact ⟨WithScott.ofScott z, by
      change WithScott.toScott (WithScott.ofScott z) ∈ (F : Set (WithScott KouDcpo))
      rwa [WithScott.toScott_ofScott]⟩
  have hF₀sub : ∀ u ∈ F₀, u ≤ WithScott.ofScott v := fun u hu ↦ by
    have hmem : WithScott.toScott u ∈ closure ({v} : Set (WithScott KouDcpo)) := hv hu
    rw [Topology.IsScott.closure_singleton, mem_Iic] at hmem
    exact hmem
  by_cases hbase : ∃ t_v : KouBase, ∀ u ∈ F₀, u ≤ KouDcpo.base t_v
  · obtain ⟨t_v, htv⟩ := hbase
    let a := t_v.1.2.1
    let b := t_v.1.2.2
    have hF₀ab : ∀ u ∈ F₀, ∃ t : KouBase, u = KouDcpo.base t ∧ t.1.2.1 = a ∧ t.1.2.2 = b := by
      intro u hu
      have hle := htv u hu
      cases u with
      | top _ => exact False.elim (KouDcpo.not_top_le_base hle)
      | base t => exact ⟨t, rfl, hle.2.1, hle.2.2⟩
    let K : Set ℝ := {k : ℝ | ∃ t : KouBase, KouDcpo.base t ∈ F₀ ∧ t.1.1 = k}
    obtain ⟨u₀, hu₀⟩ := hF₀ne
    obtain ⟨t₀, rfl, _, _⟩ := hF₀ab u₀ hu₀
    have hKne : K.Nonempty := ⟨t₀.1.1, t₀, hu₀, rfl⟩
    have hKbdd : BddAbove K := ⟨t_v.1.1, by rintro _ ⟨t, htF, rfl⟩; exact (htv _ htF).1⟩
    have hKlub : IsLUB K (sSup K) := isLUB_csSup hKne hKbdd
    have hm0 : 0 < sSup K := lt_of_lt_of_le t₀.2.1 (hKlub.1 ⟨t₀, hu₀, rfl⟩)
    have hm1 : sSup K < 1 := lt_of_le_of_lt
      (hKlub.2 (by rintro _ ⟨t, htF, rfl⟩; exact (htv _ htF).1)) t_v.2.2.1
    let t_m : KouBase := ⟨(sSup K, a, b), hm0, hm1, t_v.2.2.2.1, t_v.2.2.2.2.1, t_v.2.2.2.2.2⟩
    have hF₀dir : DirectedOn (· ≤ ·) F₀ := fun u₁ hu₁ u₂ hu₂ ↦ by
      obtain ⟨t₁, rfl, ha₁, hb₁⟩ := hF₀ab u₁ hu₁
      obtain ⟨t₂, rfl, ha₂, hb₂⟩ := hF₀ab u₂ hu₂
      rcases le_total t₁.1.1 t₂.1.1 with hle | hle
      · exact ⟨KouDcpo.base t₂, hu₂, ⟨hle, ha₁.trans ha₂.symm, hb₁.trans hb₂.symm⟩, le_rfl⟩
      · exact ⟨KouDcpo.base t₁, hu₁, le_rfl, ⟨hle, ha₂.trans ha₁.symm, hb₂.trans hb₁.symm⟩⟩
    have hF₀lub : IsLUB F₀ (KouDcpo.base t_m) :=
      isLUB_same_ab t_v.2.2.2.1 t_v.2.2.2.2.1 t_v.2.2.2.2.2 hF₀ab ⟨_, hu₀⟩ hKlub hm0 hm1
    have htmF : KouDcpo.base t_m ∈ F₀ := hFord.2 Subset.rfl ⟨_, hu₀⟩ hF₀dir hF₀lub
    refine ⟨WithScott.toScott (KouDcpo.base t_m), ?_⟩
    rw [Topology.IsScott.closure_singleton]
    ext z
    constructor
    · intro hzF
      have hzF₀ : WithScott.ofScott z ∈ F₀ := by
        change WithScott.toScott (WithScott.ofScott z) ∈ (F : Set (WithScott KouDcpo))
        rwa [WithScott.toScott_ofScott]
      exact (WithScott.toScott_ofScott z).symm ▸ hF₀lub.1 hzF₀
    · intro hle
      have hmem : WithScott.ofScott z ∈ F₀ := hFord.1 hle htmF
      change WithScott.toScott (WithScott.ofScott z) ∈ (F : Set (WithScott KouDcpo)) at hmem
      simpa using hmem
  · push Not at hbase
    cases hv₀ : WithScott.ofScott v with
    | base t_v =>
      obtain ⟨u, huF, hnu⟩ := hbase t_v
      exact (hnu (hv₀ ▸ hF₀sub u huF)).elim
    | top x =>
      by_cases hxF : KouDcpo.top x ∈ F₀
      · refine ⟨v, ?_⟩
        rw [Topology.IsScott.closure_singleton]
        ext z
        constructor
        · intro hzF
          have hzF₀ : WithScott.ofScott z ∈ F₀ := by
            change WithScott.toScott (WithScott.ofScott z) ∈ (F : Set (WithScott KouDcpo))
            rwa [WithScott.toScott_ofScott]
          exact (WithScott.toScott_ofScott z).symm ▸ (WithScott.toScott_ofScott v).symm ▸
            hF₀sub _ hzF₀
        · intro hle
          have hle' : WithScott.ofScott z ≤ KouDcpo.top x := hv₀ ▸ hle
          have hmem : WithScott.ofScott z ∈ F₀ := hFord.1 hle' hxF
          change WithScott.toScott (WithScott.ofScott z) ∈ (F : Set (WithScott KouDcpo)) at hmem
          simpa using hmem
      · exfalso
        have hnoTop : ∀ y : KouTop, KouDcpo.top y ∉ F₀ := fun y hyF ↦ by
          have hle : KouDcpo.top y ≤ KouDcpo.top x := hv₀ ▸ hF₀sub _ hyF
          have hyx : y = x := hle
          exact hxF (hyx ▸ hyF)
        obtain ⟨u₀, hu₀⟩ := hF₀ne
        cases u₀ with
        | top y => exact (hnoTop y hu₀).elim
        | base t₀ =>
          let a₀ := t₀.1.2.1
          let b₀ := t₀.1.2.2
          let S : Set KouDcpo :=
            {u | ∃ t : KouBase, u = KouDcpo.base t ∧ t.1.2.1 = a₀ ∧ t.1.2.2 = b₀}
          let A₁ : Set KouDcpo := F₀ ∩ S
          let A₂ : Set KouDcpo := F₀ \ S
          have hcl_of_ord : ∀ A : Set KouDcpo, IsLowerSet A → DirSupClosed A →
              IsClosed (WithScott.toScott '' A) := fun A hAlow hAdir ↦ by
            rw [Topology.IsScott.isClosed_iff_isLowerSet_and_dirSupClosed]
            refine ⟨by rintro _ z hzy ⟨w, hwA, rfl⟩
                       exact ⟨WithScott.ofScott z, hAlow hzy hwA, WithScott.toScott_ofScott z⟩,
              fun D hDsub hDne hDdir u hu ↦ ?_⟩
            have hDsub' : WithScott.ofScott '' D ⊆ A := by
              rintro _ ⟨z, hzD, rfl⟩
              obtain ⟨w, hwA, hzw⟩ := hDsub hzD
              rwa [← hzw, WithScott.ofScott_toScott]
            have hDdir' : DirectedOn (· ≤ ·) (WithScott.ofScott '' D) := by
              rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩
              obtain ⟨z₃, hz₃, h₁₃, h₂₃⟩ := hDdir z₁ hz₁ z₂ hz₂
              exact ⟨WithScott.ofScott z₃, mem_image_of_mem _ hz₃, h₁₃, h₂₃⟩
            have hDlub' : IsLUB (WithScott.ofScott '' D) (WithScott.ofScott u) :=
              ⟨by rintro _ ⟨z, hz, rfl⟩; exact hu.1 hz,
                fun w hw ↦ hu.2 fun z hz ↦ hw (mem_image_of_mem _ hz)⟩
            exact ⟨WithScott.ofScott u, hAdir hDsub' (hDne.image _) hDdir' hDlub',
              WithScott.toScott_ofScott u⟩
          have hA₁cl : IsClosed (WithScott.toScott '' A₁) := by
            apply hcl_of_ord
            · rintro w u huw ⟨hwF, t, rfl, hta, htb⟩
              cases u with
              | top y => exact False.elim (KouDcpo.not_top_le_base huw)
              | base t' =>
                exact ⟨hFord.1 huw hwF, t', rfl, huw.2.1.trans hta, huw.2.2.trans htb⟩
            · intro D hDsub hDne hDdir u hu
              have huF : u ∈ F₀ := hFord.2 (hDsub.trans inter_subset_left) hDne hDdir hu
              cases u with
              | top y => exact (hnoTop y huF).elim
              | base t_u =>
                obtain ⟨d, hdD⟩ := hDne
                obtain ⟨_, t_d, rfl, hta, htb⟩ := hDsub hdD
                have hdu : KouDcpo.base t_d ≤ KouDcpo.base t_u := hu.1 hdD
                exact ⟨huF, t_u, rfl, hdu.2.1.symm.trans hta, hdu.2.2.symm.trans htb⟩
          have hA₂cl : IsClosed (WithScott.toScott '' A₂) := by
            apply hcl_of_ord
            · rintro w u huw ⟨hwF, hwS⟩
              refine ⟨hFord.1 huw hwF, fun huS ↦ hwS ?_⟩
              obtain ⟨t_u, rfl, hta, htb⟩ := huS
              cases w with
              | top y => exact (hnoTop y hwF).elim
              | base t_w =>
                exact ⟨t_w, rfl, huw.2.1.symm.trans hta, huw.2.2.symm.trans htb⟩
            · intro D hDsub hDne hDdir u hu
              have huF : u ∈ F₀ := hFord.2 (hDsub.trans sdiff_subset) hDne hDdir hu
              refine ⟨huF, fun huS ↦ ?_⟩
              obtain ⟨t_u, rfl, hta, htb⟩ := huS
              obtain ⟨d, hdD⟩ := hDne
              obtain ⟨hdF, hdS⟩ := hDsub hdD
              cases d with
              | top y => exact (hnoTop y hdF).elim
              | base t_d =>
                have hdu : KouDcpo.base t_d ≤ KouDcpo.base t_u := hu.1 hdD
                exact hdS ⟨t_d, rfl, hdu.2.1.trans hta, hdu.2.2.trans htb⟩
          let C₁ : Closeds (WithScott KouDcpo) := ⟨WithScott.toScott '' A₁, hA₁cl⟩
          let C₂ : Closeds (WithScott KouDcpo) := ⟨WithScott.toScott '' A₂, hA₂cl⟩
          have hsub : irrToCloseds F ≤ C₁ ⊔ C₂ := by
            intro z hzF
            change z ∈ (irrToCloseds F : Set (WithScott KouDcpo)) at hzF
            rw [coe_irrToCloseds] at hzF
            have hzF₀ : WithScott.ofScott z ∈ F₀ := by
              change WithScott.toScott (WithScott.ofScott z) ∈ (F : Set (WithScott KouDcpo))
              rwa [WithScott.toScott_ofScott]
            by_cases hzS : WithScott.ofScott z ∈ S
            · exact Or.inl ⟨WithScott.ofScott z, ⟨hzF₀, hzS⟩, WithScott.toScott_ofScott z⟩
            · exact Or.inr ⟨WithScott.ofScott z, ⟨hzF₀, hzS⟩, WithScott.toScott_ofScott z⟩
          have hIrrF : IsIrreducible (irrToCloseds F : Set (WithScott KouDcpo)) := by
            rw [coe_irrToCloseds]; exact F.isIrreducible
          have hjoin := ((isIrreducible_iff_closeds_joinIrreducible (irrToCloseds F)).mp
            hIrrF).2 C₁ C₂ hsub
          have hF₀S : ∀ u ∈ F₀, ∃ t : KouBase, u = KouDcpo.base t ∧ t.1.2.1 = a₀ ∧ t.1.2.2 = b₀ :=
            by
              rcases hjoin with hF₁ | hF₂
              · intro u huF
                have huF' : WithScott.toScott u ∈ (irrToCloseds F : Set (WithScott KouDcpo)) := by
                  rw [coe_irrToCloseds]; exact huF
                obtain ⟨w, ⟨_, hwS⟩, hwu⟩ := hF₁ huF'
                rw [WithScott.toScott_inj.mp hwu] at hwS
                exact hwS
              · exfalso
                have hu₀' : WithScott.toScott (KouDcpo.base t₀) ∈
                    (irrToCloseds F : Set (WithScott KouDcpo)) := by
                  rw [coe_irrToCloseds]; exact hu₀
                obtain ⟨w, ⟨_, hwS⟩, hwu⟩ := hF₂ hu₀'
                rw [WithScott.toScott_inj.mp hwu] at hwS
                exact hwS ⟨t₀, rfl, rfl, rfl⟩
          let K : Set ℝ := {k : ℝ | ∃ t : KouBase, KouDcpo.base t ∈ F₀ ∧ t.1.1 = k}
          have hKne : K.Nonempty := ⟨t₀.1.1, t₀, hu₀, rfl⟩
          have hKbdd : BddAbove K := ⟨1, by rintro _ ⟨t, _, rfl⟩; exact t.2.2.1.le⟩
          have hKlub : IsLUB K (sSup K) := isLUB_csSup hKne hKbdd
          have hm0 : 0 < sSup K := lt_of_lt_of_le t₀.2.1 (hKlub.1 ⟨t₀, hu₀, rfl⟩)
          have hm_le : sSup K ≤ 1 := hKlub.2 (by rintro _ ⟨t, _, rfl⟩; exact t.2.2.1.le)
          rcases lt_or_eq_of_le hm_le with hm1 | hm1
          · let t_m : KouBase :=
              ⟨(sSup K, a₀, b₀), hm0, hm1, t₀.2.2.2.1, t₀.2.2.2.2.1, t₀.2.2.2.2.2⟩
            obtain ⟨u, huF, hnu⟩ := hbase t_m
            obtain ⟨t, rfl, hta, htb⟩ := hF₀S u huF
            exact hnu ⟨hKlub.1 ⟨t, huF, rfl⟩, hta, htb⟩
          · have hF₀dir : DirectedOn (· ≤ ·) F₀ := fun u₁ hu₁ u₂ hu₂ ↦ by
              obtain ⟨t₁, rfl, ha₁, hb₁⟩ := hF₀S u₁ hu₁
              obtain ⟨t₂, rfl, ha₂, hb₂⟩ := hF₀S u₂ hu₂
              rcases le_total t₁.1.1 t₂.1.1 with hle | hle
              · exact ⟨KouDcpo.base t₂, hu₂, ⟨hle, ha₁.trans ha₂.symm, hb₁.trans hb₂.symm⟩, le_rfl⟩
              · exact ⟨KouDcpo.base t₁, hu₁, le_rfl, ⟨hle, ha₂.trans ha₁.symm, hb₂.trans hb₁.symm⟩⟩
            have htop_mem : KouDcpo.top ⟨a₀, t₀.2.2.2.1.trans_le t₀.2.2.2.2.1, t₀.2.2.2.2.2⟩ ∈ F₀ :=
              hFord.2 Subset.rfl ⟨_, hu₀⟩ hF₀dir
                (isLUB_same_ab_top t₀.2.2.2.1 t₀.2.2.2.2.1 t₀.2.2.2.2.2 hF₀S ⟨_, hu₀⟩
                  (by rwa [hm1] at hKlub))
            exact hnoTop _ htop_mem

/-- Example 3.11 (`lmc-zhao-xu_version_3.tex:388-408`): Kou's non-sober dcpo is
$C_\sigma$-unique. -/
theorem kou_isCσUnique : IsCσUnique.{0, u} KouDcpo :=
  corollary_3_10_isCσUnique_of_boundedSober_downLinear kou_isBoundedSober fun a ↦ by
    cases a with
    | base t =>
      exact ⟨{KouDcpo.base t}, singleton_nonempty _, directedOn_singleton _,
        fun _ hd ↦ (mem_singleton_iff.mp hd) ▸ kou_downLinear_base t, isLUB_singleton⟩
    | top x =>
      exact kou_top_isLUB_downLinear x

/-- Remark at `lmc-zhao-xu_version_3.tex:472`: Kou's non-sober dcpo does not satisfy property `M`
(in fact `mub(∅) = ∅`, so `mub(∅)` is not complete). -/
theorem kou_not_hasPropertyM : ¬ HasPropertyM KouDcpo := by
  intro hM
  have hcomp : IsMubComplete (∅ : Set KouDcpo) :=
    (hasPropertyLittleM_iff.mp (hasPropertyM_iff.mp hM).1) ∅ finite_empty
  obtain ⟨y, hy, _⟩ := (isMubComplete_iff.mp hcomp)
    (KouDcpo.top ⟨1, by norm_num, le_rfl⟩) (fun _ h ↦ False.elim h)
  have hmin : Minimal (· ∈ upperBounds (∅ : Set KouDcpo)) y := mem_mubSet_iff.mp hy
  cases y with
  | top x =>
    let b : KouBase := ⟨(1 / 2, x.1, x.1), by norm_num, by norm_num, x.2.1, le_rfl, x.2.2⟩
    have hle : KouDcpo.base b ≤ KouDcpo.top x := Or.inl rfl
    have hge : KouDcpo.top x ≤ KouDcpo.base b := hmin.2 (fun _ h ↦ False.elim h) hle
    exact KouDcpo.not_top_le_base hge
  | base t =>
    let t' : KouBase :=
      ⟨(t.1.1 / 2, t.1.2.1, t.1.2.2), half_pos t.2.1, by linarith [t.2.2.1],
        t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2⟩
    have hle : KouDcpo.base t' ≤ KouDcpo.base t :=
      ⟨by change t.1.1 / 2 ≤ t.1.1; linarith [t.2.1], rfl, rfl⟩
    have hge : KouDcpo.base t ≤ KouDcpo.base t' := hmin.2 (fun _ h ↦ False.elim h) hle
    have hge1 : t.1.1 ≤ t.1.1 / 2 := hge.1
    linarith [t.2.1]

end Papers.arxiv_1709_03700
