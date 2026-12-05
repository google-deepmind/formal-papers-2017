module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Pachl, Pedro Sánchez Terraf,
   "Semipullbacks of labelled Markov processes", arXiv:1706.02801v4,
   https://arxiv.org/abs/1706.02801v4, DOI: https://doi.org/10.23638/LMCS-17(2:3)2021. Original
   paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Constructions.CoanalyticSet
public import PaperLib.MeasureTheory.MeasurableSpace.UniversallyMeasurable
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Papers.arxiv_1706_02801.Defs

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Kernel.Basic
import Papers.arxiv_1706_02801.MainTheorem
import Papers.arxiv_1706_02801.RadonPreliminaries
import TauCeti.MeasureTheory.Constructions.Polish.Analytic

/-!
# Semipullbacks of Labelled Markov Processes and Bisimulation

This module formalizes the labelled Markov process semipullback theorems and bisimulation
applications of Jan Pachl and Pedro Sánchez Terraf, *"Semipullbacks of labelled Markov processes"*
(`arXiv:1706.02801v4`), under standard Lean axioms.

Building on the Radon subprobability kernel semipullback theorem for separable metric Borel spaces,
we establish semipullback existence and equivalence of cospans with bisimilarity spans across four
categories of labelled Markov processes (for any label type `L`, including empty label types):

1. **Labelled Markov processes with Radon transition measures on separable metric spaces**:
   every cospan of zigzag morphisms admits a semipullback supported on the set-theoretic pullback
   `cospanPullbackSet h₁ h₂`, which is a measurable subset of `S₁ × S₂`.
2. **Labelled Markov processes over separable universally measurable spaces**:
   defining measurable spaces measurably isomorphic to universally measurable subsets of Polish
   Borel spaces, proving universe invariance and closure under binary products and measurable
   subsets, and deducing categorical semipullbacks via automatic Radon regularity of finite Borel
   measures on universally measurable subsets of Polish spaces.
3. **Labelled Markov processes over coanalytic measurable spaces**:
   defining coanalytic metric spaces and coanalytic measurable spaces, proving equivalence with
   `MeasureTheory.IsCoanalyticSpace` and with coanalytic subsets of Polish Borel spaces, proving
   closure under products and measurable subsets, and deducing categorical semipullbacks and that
   cospans of zigzag morphisms between coanalytic labelled Markov processes yield bisimilarity
   spans (affirmatively resolving the question of Sánchez Terraf, *Inf. Comput.* 209 (2011),
   1048–1056).
4. **Labelled Markov processes over analytic measurable spaces**:
   recovering Edalat's semipullback theorem (*Math. Structures Comput. Sci.* 9 (1999), 523–543) as
   an immediate corollary.
5. **Diffuse continuous-state non-vacuity witness on `[0, 1]`**:
   constructing an explicit cospan of non-atomic strict subprobability labelled Markov processes on
   `[0, 1]`, `[0, 1] × Bool`, and `[0, 1] × Fin 3` with non-injective surjective projections that
   simultaneously inhabits all four categories and produces a non-atomic semipullback.

## Main declarations

- `Papers.arxiv_1706_02801.RadonSepMetricLMPObj`, `RadonSepMetricLMPHom`,
  `exists_radonSepMetricLMP_semipullback`, `hasSemipullbacks_radonSepMetricLMPObj`,
  `equivalence_hasSpan_radonSepMetricLMPObj`, `areBisimilar_of_hasCospan_radonSepMetricLMPObj`.
- `Papers.arxiv_1706_02801.IsSeparableUniversallyMeasurableSpace`, `SepUnivMeasLMPObj`,
  `exists_sepUnivMeasLMP_semipullback`, `hasSemipullbacks_sepUnivMeasLMPObj`,
  `equivalence_hasSpan_sepUnivMeasLMPObj`, `areBisimilar_of_hasCospan_sepUnivMeasLMPObj`.
- `Papers.arxiv_1706_02801.IsCoanalyticMetricSpace`, `IsCoanalyticMeasurableSpace`,
  `isCoanalyticMetricSpace_iff_isCoanalyticSpace`, `CoanalyticLMPObj`,
  `exists_coanalyticLMP_semipullback`, `hasSemipullbacks_coanalyticLMPObj`,
  `equivalence_hasSpan_coanalyticLMPObj`, `areBisimilar_of_hasCospan_coanalyticLMPObj`.
- `Papers.arxiv_1706_02801.IsAnalyticMeasurableSpace`, `AnalyticLMPObj`,
  `exists_analyticLMP_semipullback`, `hasSemipullbacks_analyticLMPObj`,
  `equivalence_hasSpan_analyticLMPObj`, `areBisimilar_of_hasCospan_analyticLMPObj`.
- `Papers.arxiv_1706_02801.exists_diffuse_unitInterval_lmp_semipullback`.

## Source correspondence

Source file: `Semipullback_LMCS.tex`

- Section 5.1, Theorem 5.1 (`\label{sec:markov-kernels}`, `\label{th:Markov}`, lines 828–892):
  `RadonSepMetricLMPObj`, `exists_radonSepMetricLMP_semipullback`,
  `exists_cospanPullback_semipullback_radonSepMetricLMPObj`,
  `hasSemipullbacks_radonSepMetricLMPObj`.
- Section 5.2, Definition 5.2 and Theorem 5.3 (`\label{sec:univ-meas-label-mark-proc}`,
  `\label{th:lmp-over-unvers-semipullb}`, lines 894–977):
  `IsSeparableUniversallyMeasurableSpace`, `SepUnivMeasLMPObj`,
  `exists_sepUnivMeasLMP_semipullback`, `hasSemipullbacks_sepUnivMeasLMPObj`.
- Section 5.2, Corollary 5.4 (lines 986–995):
  `IsCoanalyticMetricSpace`, `IsCoanalyticMeasurableSpace`, `CoanalyticLMPObj`,
  `exists_coanalyticLMP_semipullback`, `hasSemipullbacks_coanalyticLMPObj`,
  `areBisimilar_of_hasCospan_coanalyticLMPObj`.
- Section 5.2, Edalat's analytic corollary (lines 997–1000):
  `IsAnalyticMeasurableSpace`, `AnalyticLMPObj`, `exists_analyticLMP_semipullback`,
  `hasSemipullbacks_analyticLMPObj`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Function MeasurableSpace MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal Topology

namespace Papers.arxiv_1706_02801

/-! ### Section 5.1: Labelled Markov processes with Radon transition measures -/

section RadonSepMetricLMP

universe w v v₀ v₁ v₂

/-- An object of the category of labelled Markov processes with label type `L` over separable
metric Borel state spaces whose transition kernels are Radon kernels. -/
structure RadonSepMetricLMPObj (L : Type w) : Type (max w (v + 1)) where
  /-- The underlying separable metric state space. -/
  carrier : Type v
  /-- The metric space structure on `carrier`. -/
  [metricSpace : MetricSpace carrier]
  /-- Separability of the metric space `carrier`. -/
  [separableSpace : SeparableSpace carrier]
  /-- The σ-algebra on `carrier`. -/
  [measurableSpace : MeasurableSpace carrier]
  /-- Compatibility of `measurableSpace` with the Borel σ-algebra of `metricSpace`. -/
  [borelSpace : BorelSpace carrier]
  /-- The labelled Markov process structure on `carrier`. -/
  lmp : LMP L carrier
  /-- Radon Borel regularity of every transition kernel `lmp.τ a`. -/
  isRadon : ∀ a : L, IsRadonKernel (lmp.τ a)

instance instMetricSpaceRadonSepMetricLMPObj {L : Type w} (M : RadonSepMetricLMPObj.{w, v} L) :
    MetricSpace M.carrier :=
  M.metricSpace

instance instSeparableSpaceRadonSepMetricLMPObj {L : Type w} (M : RadonSepMetricLMPObj.{w, v} L) :
    SeparableSpace M.carrier :=
  M.separableSpace

instance instMeasurableSpaceRadonSepMetricLMPObj {L : Type w} (M : RadonSepMetricLMPObj.{w, v} L) :
    MeasurableSpace M.carrier :=
  M.measurableSpace

instance instBorelSpaceRadonSepMetricLMPObj {L : Type w} (M : RadonSepMetricLMPObj.{w, v} L) :
    BorelSpace M.carrier :=
  M.borelSpace

/-- Forgetful conversion from `RadonSepMetricLMPObj L` to `LMPObj L`. -/
def RadonSepMetricLMPObj.toLMPObj {L : Type w} (M : RadonSepMetricLMPObj.{w, v} L) :
    LMPObj.{w, v} L := ⟨M.carrier, M.lmp⟩

lemma RadonSepMetricLMPObj.toLMPObj_def {L : Type w} (M : RadonSepMetricLMPObj.{w, v} L) :
    M.toLMPObj = ⟨M.carrier, M.lmp⟩ := rfl

@[simp, grind =] lemma RadonSepMetricLMPObj.toLMPObj_carrier {L : Type w}
    (M : RadonSepMetricLMPObj.{w, v} L) : M.toLMPObj.carrier = M.carrier := rfl

@[simp, grind =] lemma RadonSepMetricLMPObj.toLMPObj_lmp {L : Type w}
    (M : RadonSepMetricLMPObj.{w, v} L) : M.toLMPObj.lmp = M.lmp := rfl

/-- A bundled zigzag morphism between objects of `RadonSepMetricLMPObj L`. -/
@[ext]
structure RadonSepMetricLMPHom {L : Type w} (M M' : RadonSepMetricLMPObj.{w, v} L) : Type v where
  /-- The underlying map between separable metric state spaces. -/
  toFun : M.carrier → M'.carrier
  /-- Proof that `toFun` is a zigzag morphism from `M.lmp` to `M'.lmp`. -/
  isZigzag : IsZigzagMorphism M.lmp M'.lmp toFun

/-- Coercion of `RadonSepMetricLMPHom` to functions. -/
instance instFunLikeRadonSepMetricLMPHom {L : Type w} (M M' : RadonSepMetricLMPObj.{w, v} L) :
    FunLike (RadonSepMetricLMPHom M M') M.carrier M'.carrier where
  coe := RadonSepMetricLMPHom.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp] lemma RadonSepMetricLMPHom.coe_mk {L : Type w} {M M' : RadonSepMetricLMPObj.{w, v} L}
    (f : M.carrier → M'.carrier) (hf : IsZigzagMorphism M.lmp M'.lmp f) :
    ((⟨f, hf⟩ : RadonSepMetricLMPHom M M') : M.carrier → M'.carrier) = f := rfl

/-- Forgetful conversion of a `RadonSepMetricLMPHom` to a `ZigzagHom` on underlying `LMPObj`s. -/
def RadonSepMetricLMPHom.toZigzagHom {L : Type w} {M M' : RadonSepMetricLMPObj.{w, v} L}
    (f : RadonSepMetricLMPHom M M') : ZigzagHom M.toLMPObj M'.toLMPObj := ⟨f.toFun, f.isZigzag⟩

lemma RadonSepMetricLMPHom.toZigzagHom_def {L : Type w} {M M' : RadonSepMetricLMPObj.{w, v} L}
    (f : RadonSepMetricLMPHom M M') : f.toZigzagHom = ⟨f.toFun, f.isZigzag⟩ := rfl

@[simp, grind =] lemma RadonSepMetricLMPHom.toZigzagHom_toFun {L : Type w}
    {M M' : RadonSepMetricLMPObj.{w, v} L} (f : RadonSepMetricLMPHom M M') :
    f.toZigzagHom.toFun = f.toFun := rfl

/-- Category structure on `RadonSepMetricLMPObj L` with zigzag morphisms. -/
instance instCategoryRadonSepMetricLMPObj (L : Type w) :
    Category.{v} (RadonSepMetricLMPObj.{w, v} L) where
  Hom := RadonSepMetricLMPHom
  id M := ⟨_root_.id, IsZigzagMorphism.id M.lmp⟩
  comp f g := ⟨g.toFun ∘ f.toFun, g.isZigzag.comp f.isZigzag⟩

@[simp] lemma RadonSepMetricLMPObj.id_toFun {L : Type w} (M : RadonSepMetricLMPObj.{w, v} L) :
    (𝟙 M : M ⟶ M).toFun = _root_.id := rfl

@[simp] lemma RadonSepMetricLMPObj.comp_toFun {L : Type w}
    {M₁ M₂ M₃ : RadonSepMetricLMPObj.{w, v} L} (f : M₁ ⟶ M₂) (g : M₂ ⟶ M₃) :
    (f ≫ g).toFun = g.toFun ∘ f.toFun := rfl

/-- **Semipullback theorem for labelled Markov processes with Radon transition measures**: for any
label type `L`, separable metric Borel spaces `S₀, S₁, S₂`, labelled Markov processes `M₀, M₁, M₂`
with Radon transition kernels, and zigzag morphisms `h₁ : S₁ → S₀`, `h₂ : S₂ → S₀`, the pullback
`cospanPullbackSet h₁ h₂` is a measurable subset of `S₁ × S₂` and carries a labelled Markov process
`M₃` with Radon transition kernels making `cospanPullbackFst h₁ h₂` and `cospanPullbackSnd h₁ h₂`
zigzag morphisms completing a commutative square. -/
theorem exists_radonSepMetricLMP_semipullback
    {L : Type w} {S₀ : Type v₀} {S₁ : Type v₁} {S₂ : Type v₂}
    [MetricSpace S₀] [SeparableSpace S₀] [MeasurableSpace S₀] [BorelSpace S₀]
    [MetricSpace S₁] [SeparableSpace S₁] [MeasurableSpace S₁] [BorelSpace S₁]
    [MetricSpace S₂] [SeparableSpace S₂] [MeasurableSpace S₂] [BorelSpace S₂]
    {M₀ : LMP L S₀} {M₁ : LMP L S₁} {M₂ : LMP L S₂}
    (hM₀ : ∀ a : L, IsRadonKernel (M₀.τ a)) (hM₁ : ∀ a : L, IsRadonKernel (M₁.τ a))
    (hM₂ : ∀ a : L, IsRadonKernel (M₂.τ a)) {h₁ : S₁ → S₀} {h₂ : S₂ → S₀}
    (hh₁ : IsZigzagMorphism M₁ M₀ h₁) (hh₂ : IsZigzagMorphism M₂ M₀ h₂) :
    MeasurableSet (cospanPullbackSet h₁ h₂) ∧
      ∃ M₃ : LMP L (cospanPullbackSet h₁ h₂),
        (∀ a : L, IsRadonKernel (M₃.τ a)) ∧
        IsZigzagMorphism M₃ M₁ (cospanPullbackFst h₁ h₂) ∧
        IsZigzagMorphism M₃ M₂ (cospanPullbackSnd h₁ h₂) ∧
        h₁ ∘ cospanPullbackFst h₁ h₂ = h₂ ∘ cospanPullbackSnd h₁ h₂ := by
  refine ⟨measurableSet_cospanPullbackSet hh₁.measurable hh₂.measurable, ?_⟩
  let S₃ := cospanPullbackSet h₁ h₂
  let k₁ : S₃ → S₁ := cospanPullbackFst h₁ h₂
  let k₂ : S₃ → S₂ := cospanPullbackSnd h₁ h₂
  have hk₁_meas : Measurable k₁ := measurable_cospanPullbackFst h₁ h₂
  have hk₂_meas : Measurable k₂ := measurable_cospanPullbackSnd h₁ h₂
  have : SeparableSpace S₃ := separableSpace_cospanPullbackSet h₁ h₂
  have : BorelSpace S₃ := borelSpace_cospanPullbackSet h₁ h₂
  have hτ₃_ex : ∀ a : L, ∃ τ₃ : Kernel S₃ S₃, IsRadonSubprobabilityKernel τ₃ ∧
      IsKernelMorphism τ₃ (Kernel.comap (M₁.τ a) k₁ hk₁_meas) k₁ ∧
      IsKernelMorphism τ₃ (Kernel.comap (M₂.τ a) k₂ hk₂_meas) k₂ := fun a ↦ by
    let μ₁ : Kernel S₃ S₁ := Kernel.comap (M₁.τ a) k₁ hk₁_meas
    let μ₂ : Kernel S₃ S₂ := Kernel.comap (M₂.τ a) k₂ hk₂_meas
    let μ₀ : Kernel S₃ S₀ := Kernel.comap (M₀.τ a) (h₁ ∘ k₁) (hh₁.measurable.comp hk₁_meas)
    have hμ₀_eq : Kernel.comap (M₀.τ a) (h₂ ∘ k₂) (hh₂.measurable.comp hk₂_meas) = μ₀ := by
      ext p : 1; simp only [μ₀, Kernel.comap_apply, Function.comp_apply]
      rw [cospanPullback_comm_apply h₁ h₂ p]
    have hμ₀_rad : IsRadonSubprobabilityKernel μ₀ := isRadonSubprobabilityKernel_iff.mpr
      ⟨M₀.isSubprobabilityKernel_comap a (hh₁.measurable.comp hk₁_meas),
        (hM₀ a).comap (hh₁.measurable.comp hk₁_meas)⟩
    have hμ₁_rad : IsRadonSubprobabilityKernel μ₁ := isRadonSubprobabilityKernel_iff.mpr
      ⟨M₁.isSubprobabilityKernel_comap a hk₁_meas, (hM₁ a).comap hk₁_meas⟩
    have hμ₂_rad : IsRadonSubprobabilityKernel μ₂ := isRadonSubprobabilityKernel_iff.mpr
      ⟨M₂.isSubprobabilityKernel_comap a hk₂_meas, (hM₂ a).comap hk₂_meas⟩
    have hkm₂ : IsKernelMorphism μ₂ μ₀ h₂ := by
      simpa only [hμ₀_eq] using hh₂.isKernelMorphism_comap hk₂_meas a
    obtain ⟨-, τ₃, hτ₃_rad, hτ₃_k₁, hτ₃_k₂, -⟩ := exists_radonSubprobabilityKernel_semipullback
      hμ₀_rad hμ₁_rad hμ₂_rad (hh₁.isKernelMorphism_comap hk₁_meas a) hkm₂
    exact ⟨τ₃, hτ₃_rad, hτ₃_k₁, hτ₃_k₂⟩
  choose τ₃ hτ₃_subprob hτ₃_km₁ hτ₃_km₂ using hτ₃_ex
  refine ⟨⟨τ₃, fun a ↦ (isRadonSubprobabilityKernel_iff.mp (hτ₃_subprob a)).1⟩,
    fun a ↦ (isRadonSubprobabilityKernel_iff.mp (hτ₃_subprob a)).2,
    isZigzagMorphism_of_isKernelMorphism_comap hk₁_meas hτ₃_km₁
      (Or.inr (surjective_cospanPullbackFst hh₂.surjective)),
    isZigzagMorphism_of_isKernelMorphism_comap hk₂_meas hτ₃_km₂
      (Or.inr (surjective_cospanPullbackSnd hh₁.surjective)),
    cospanPullback_comm h₁ h₂⟩

/-- Bundled `RadonSepMetricLMPObj` supported on `cospanPullbackSet h₁.toFun h₂.toFun`. -/
def RadonSepMetricLMPObj.cospanPullbackObj {L : Type w}
    {M₁ M₀ M₂ : RadonSepMetricLMPObj.{w, v} L} (h₁ : M₁ ⟶ M₀) (h₂ : M₂ ⟶ M₀)
    (M₃ : LMP L (cospanPullbackSet h₁.toFun h₂.toFun)) (hrad : ∀ a : L, IsRadonKernel (M₃.τ a)) :
    RadonSepMetricLMPObj.{w, v} L :=
  @RadonSepMetricLMPObj.mk L (cospanPullbackSet h₁.toFun h₂.toFun)
    inferInstance (by exact separableSpace_cospanPullbackSet h₁.toFun h₂.toFun)
    inferInstance (by exact borelSpace_cospanPullbackSet h₁.toFun h₂.toFun) M₃ hrad

lemma RadonSepMetricLMPObj.cospanPullbackObj_def {L : Type w}
    {M₁ M₀ M₂ : RadonSepMetricLMPObj.{w, v} L} (h₁ : M₁ ⟶ M₀) (h₂ : M₂ ⟶ M₀)
    (M₃ : LMP L (cospanPullbackSet h₁.toFun h₂.toFun)) (hrad : ∀ a : L, IsRadonKernel (M₃.τ a)) :
    RadonSepMetricLMPObj.cospanPullbackObj h₁ h₂ M₃ hrad =
      @RadonSepMetricLMPObj.mk L (cospanPullbackSet h₁.toFun h₂.toFun)
        inferInstance (separableSpace_cospanPullbackSet h₁.toFun h₂.toFun)
        inferInstance (borelSpace_cospanPullbackSet h₁.toFun h₂.toFun) M₃ hrad := rfl

@[simp, grind =] lemma RadonSepMetricLMPObj.cospanPullbackObj_carrier {L : Type w}
    {M₁ M₀ M₂ : RadonSepMetricLMPObj.{w, v} L} (h₁ : M₁ ⟶ M₀) (h₂ : M₂ ⟶ M₀)
    (M₃ : LMP L (cospanPullbackSet h₁.toFun h₂.toFun)) (hrad : ∀ a : L, IsRadonKernel (M₃.τ a)) :
    (RadonSepMetricLMPObj.cospanPullbackObj h₁ h₂ M₃ hrad).carrier =
      cospanPullbackSet h₁.toFun h₂.toFun := rfl

@[simp, grind =] lemma RadonSepMetricLMPObj.cospanPullbackObj_lmp {L : Type w}
    {M₁ M₀ M₂ : RadonSepMetricLMPObj.{w, v} L} (h₁ : M₁ ⟶ M₀) (h₂ : M₂ ⟶ M₀)
    (M₃ : LMP L (cospanPullbackSet h₁.toFun h₂.toFun)) (hrad : ∀ a : L, IsRadonKernel (M₃.τ a)) :
    (RadonSepMetricLMPObj.cospanPullbackObj h₁ h₂ M₃ hrad).lmp = M₃ := rfl

/-- Categorical cospan semipullback theorem for `RadonSepMetricLMPObj`. -/
theorem exists_cospanPullback_semipullback_radonSepMetricLMPObj {L : Type w}
    {M₁ M₀ M₂ : RadonSepMetricLMPObj.{w, v} L} (h₁ : M₁ ⟶ M₀) (h₂ : M₂ ⟶ M₀) :
    MeasurableSet (cospanPullbackSet h₁.toFun h₂.toFun) ∧
      ∃ (M₃ : LMP L (cospanPullbackSet h₁.toFun h₂.toFun))
        (hrad : ∀ a : L, IsRadonKernel (M₃.τ a))
        (hk₁ : IsZigzagMorphism M₃ M₁.lmp (cospanPullbackFst h₁.toFun h₂.toFun))
        (hk₂ : IsZigzagMorphism M₃ M₂.lmp (cospanPullbackSnd h₁.toFun h₂.toFun)),
        IsSemipullback h₁ h₂
          (⟨cospanPullbackFst h₁.toFun h₂.toFun, hk₁⟩ :
            RadonSepMetricLMPObj.cospanPullbackObj h₁ h₂ M₃ hrad ⟶ M₁)
          (⟨cospanPullbackSnd h₁.toFun h₂.toFun, hk₂⟩ :
            RadonSepMetricLMPObj.cospanPullbackObj h₁ h₂ M₃ hrad ⟶ M₂) := by
  obtain ⟨hmeas, M₃, hrad, hk₁, hk₂, -⟩ :=
    exists_radonSepMetricLMP_semipullback M₀.isRadon M₁.isRadon M₂.isRadon h₁.isZigzag h₂.isZigzag
  exact ⟨hmeas, M₃, hrad, hk₁, hk₂,
    isSemipullback_iff.mpr (RadonSepMetricLMPHom.ext (cospanPullback_comm h₁.toFun h₂.toFun))⟩

/-- The category `RadonSepMetricLMPObj.{w, v} L` has semipullbacks. -/
theorem hasSemipullbacks_radonSepMetricLMPObj {L : Type w} :
    HasSemipullbacks (RadonSepMetricLMPObj.{w, v} L) := by
  rw [hasSemipullbacks_iff]; intro M₁ M₀ M₂ h₁ h₂; rw [hasSemipullback_iff]
  obtain ⟨-, M₃, hrad, hk₁, hk₂, hsemi⟩ :=
    exists_cospanPullback_semipullback_radonSepMetricLMPObj h₁ h₂
  exact ⟨RadonSepMetricLMPObj.cospanPullbackObj h₁ h₂ M₃ hrad,
    ⟨cospanPullbackFst h₁.toFun h₂.toFun, hk₁⟩,
    ⟨cospanPullbackSnd h₁.toFun h₂.toFun, hk₂⟩, hsemi⟩

/-- In `RadonSepMetricLMPObj.{w, v} L`, every cospan yields a connecting span. -/
theorem hasSpan_of_hasCospan_radonSepMetricLMPObj {L : Type w}
    {M₁ M₂ : RadonSepMetricLMPObj.{w, v} L} (h : HasCospan M₁ M₂) : HasSpan M₁ M₂ :=
  hasSemipullbacks_radonSepMetricLMPObj.hasSpan_of_hasCospan h

/-- The span relation `HasSpan` is an equivalence relation on `RadonSepMetricLMPObj.{w, v} L`. -/
theorem equivalence_hasSpan_radonSepMetricLMPObj {L : Type w} :
    Equivalence (HasSpan (C := RadonSepMetricLMPObj.{w, v} L)) :=
  hasSemipullbacks_radonSepMetricLMPObj.equivalence_hasSpan

/-- Objects of `RadonSepMetricLMPObj.{w, v} L` connected by a cospan are bisimilar. -/
theorem areBisimilar_of_hasCospan_radonSepMetricLMPObj {L : Type w}
    {M₁ M₂ : RadonSepMetricLMPObj.{w, v} L} (h : HasCospan M₁ M₂) :
    AreBisimilar M₁.toLMPObj M₂.toLMPObj := by
  rcases hasSpan_of_hasCospan_radonSepMetricLMPObj h with ⟨P, k₁, k₂, -⟩
  exact (areBisimilar_def _ _).mpr (hasSpan_iff.mpr ⟨P.toLMPObj, k₁.toZigzagHom, k₂.toZigzagHom,
    trivial⟩)

end RadonSepMetricLMP

/-! ### Private universe-transfer and subtype measurable-equivalence helpers -/

section PolishAndSubtypeHelpers

/-- Every Polish space `Y : Type u` is homeomorphic to a Polish space `Y' : Type v` in any target
universe `v`, obtained by injecting `Y` into `ULift.{v} (ℕ → ℕ)` via a section of Baire space when
`Y` is nonempty (and vacuously when `Y` is empty). -/
private lemma exists_polishSpace_homeomorph_type.{u, v} (Y : Type u)
    [TopologicalSpace Y] [PolishSpace Y] :
    ∃ (Y' : Type v) (tY' : TopologicalSpace Y'),
      @PolishSpace Y' tY' ∧ Nonempty (@Homeomorph Y Y' _ tY') := by
  have hinj_ex : ∃ f : Y → ULift.{v} (ℕ → ℕ), Function.Injective f := by
    rcases isEmpty_or_nonempty Y with _ | _
    · exact ⟨fun y ↦ isEmptyElim y, fun y ↦ isEmptyElim y⟩
    · obtain ⟨g, -, hsurj⟩ := PolishSpace.exists_nat_nat_continuous_surjective Y
      choose s hs using hsurj
      exact ⟨fun y ↦ ULift.up (s y),
        ULift.up_injective.comp (Function.RightInverse.injective hs)⟩
  obtain ⟨f, hf⟩ := hinj_ex
  let Y' : Type v := Set.range f
  let e : Y ≃ Y' := Equiv.ofInjective f hf
  let tY' : TopologicalSpace Y' := TopologicalSpace.induced e.symm inferInstance
  have hpol : @PolishSpace Y' tY' := e.symm.polishSpace_induced
  let _ : TopologicalSpace Y' := tY'
  exact ⟨Y', tY', hpol, ⟨(e.symm.toHomeomorphOfIsInducing ⟨rfl⟩).symm⟩⟩

private def measurableEquivSetCongr {α : Type*} [MeasurableSpace α] {s t : Set α} (h : s = t) :
    s ≃ᵐ t := by subst h; exact MeasurableEquiv.refl s

/-- Restricting `e : α ≃ᵐ β` to `s : Set α` yields `s ≃ᵐ (e.symm ⁻¹' s : Set β)`. -/
private def measurableEquivSubtypeImage {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (s : Set α) : s ≃ᵐ (e.symm ⁻¹' s : Set β) where
  toFun x := ⟨e x.1, by simp⟩
  invFun y := ⟨e.symm y.1, y.2⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  measurable_toFun := (e.measurable.comp measurable_subtype_coe).subtype_mk
  measurable_invFun := (e.symm.measurable.comp measurable_subtype_coe).subtype_mk

/-- Transitivity of trace σ-algebras: `{x : X | x.1 ∈ B} ≃ᵐ (X ∩ B : Set Y)`. -/
private def measurableEquivNestedSubtypeInter {Y : Type*} [MeasurableSpace Y] (X B : Set Y) :
    ((Subtype.val : X → Y) ⁻¹' B : Set X) ≃ᵐ (X ∩ B : Set Y) where
  toFun z := ⟨z.1.1, z.1.2, z.2⟩
  invFun w := ⟨⟨w.1, w.2.1⟩, w.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := (measurable_subtype_coe.comp measurable_subtype_coe).subtype_mk
  measurable_invFun := (measurable_subtype_coe.subtype_mk).subtype_mk

/-- Given `e : S ≃ᵐ X` with `X : Set Y` and `MeasurableSet E`, `E` is measurably isomorphic to
`X ∩ B` for some measurable `B : Set Y`. -/
private lemma exists_measurableSet_inter_equiv {S Y : Type*} [MeasurableSpace S]
    [MeasurableSpace Y] {X : Set Y} (e : S ≃ᵐ X) {E : Set S} (hE : MeasurableSet E) :
    ∃ B : Set Y, MeasurableSet B ∧ Nonempty (E ≃ᵐ (X ∩ B : Set Y)) := by
  obtain ⟨B, hB_meas, hB_pre⟩ :
      ∃ B : Set Y, MeasurableSet B ∧ (Subtype.val : X → Y) ⁻¹' B = e.symm ⁻¹' E := by
    simpa [MeasurableSpace.measurableSet_comap] using e.symm.measurable hE
  exact ⟨B, hB_meas, ⟨(measurableEquivSubtypeImage e E).trans
    ((measurableEquivSetCongr hB_pre.symm).trans (measurableEquivNestedSubtypeInter X B))⟩⟩

/-- Product of subtypes `X₁ × X₂` is measurably equivalent to `(X₁ ×ˢ X₂ : Set (Y₁ × Y₂))`. -/
private def measurableEquivSubtypeProd {Y₁ Y₂ : Type*} [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    (X₁ : Set Y₁) (X₂ : Set Y₂) : (X₁ × X₂) ≃ᵐ (X₁ ×ˢ X₂ : Set (Y₁ × Y₂)) where
  toFun p := ⟨(p.1.1, p.2.1), p.1.2, p.2.2⟩
  invFun q := (⟨q.1.1, q.2.1⟩, ⟨q.1.2, q.2.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := ((measurable_subtype_coe.comp measurable_fst).prodMk
    (measurable_subtype_coe.comp measurable_snd)).subtype_mk
  measurable_invFun := ((measurable_fst.comp measurable_subtype_coe).subtype_mk).prodMk
    ((measurable_snd.comp measurable_subtype_coe).subtype_mk)

end PolishAndSubtypeHelpers

/-! ### Section 5.2: Separable universally measurable spaces and labelled Markov processes -/

section SeparableUniversallyMeasurableLMP

universe u w v v₀ v₁ v₂

/-- A measurable space `S` is a *separable universally measurable space* if it is measurably
isomorphic to a universally measurable subset `X` of a Polish Borel space `Y` equipped with the
trace of the Borel σ-algebra. -/
def IsSeparableUniversallyMeasurableSpace (S : Type v) [MeasurableSpace S] : Prop :=
  ∃ (Y : Type v) (_ : TopologicalSpace Y) (_ : PolishSpace Y)
    (_ : MeasurableSpace Y) (_ : BorelSpace Y) (X : Set Y),
    UniversallyMeasurableSet X ∧ Nonempty (S ≃ᵐ X)

lemma isSeparableUniversallyMeasurableSpace_def (S : Type v) [MeasurableSpace S] :
    IsSeparableUniversallyMeasurableSpace S ↔
      ∃ (Y : Type v) (_ : TopologicalSpace Y) (_ : PolishSpace Y)
        (_ : MeasurableSpace Y) (_ : BorelSpace Y) (X : Set Y),
        UniversallyMeasurableSet X ∧ Nonempty (S ≃ᵐ X) := Iff.rfl

@[simp, grind =]
theorem isSeparableUniversallyMeasurableSpace_iff {S : Type v} [MeasurableSpace S] :
    IsSeparableUniversallyMeasurableSpace S ↔
      ∃ (Y : Type v) (_ : TopologicalSpace Y) (_ : PolishSpace Y)
        (_ : MeasurableSpace Y) (_ : BorelSpace Y) (X : Set Y),
        UniversallyMeasurableSet X ∧ Nonempty (S ≃ᵐ X) := Iff.rfl

/-- Universe-polymorphic constructor for `IsSeparableUniversallyMeasurableSpace`: if `S : Type v`
is measurably isomorphic to a universally measurable subset `X` of a Polish Borel space
`Y : Type u` in any universe `u`, then `S` is a separable universally measurable space. -/
theorem IsSeparableUniversallyMeasurableSpace.of_polish_subset {S : Type v} [MeasurableSpace S]
    {Y : Type u} [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {X : Set Y} (hX : UniversallyMeasurableSet X) (e : S ≃ᵐ X) :
    IsSeparableUniversallyMeasurableSpace S := by
  obtain ⟨Y', tY', hpol', ⟨h⟩⟩ := exists_polishSpace_homeomorph_type.{u, v} Y
  let _ : TopologicalSpace Y' := tY'
  let mY' : MeasurableSpace Y' := borel Y'
  have hBorel' : BorelSpace Y' := ⟨rfl⟩
  let eY : Y ≃ᵐ Y' := h.toMeasurableEquiv
  exact ⟨Y', tY', hpol', mY', hBorel', eY.symm ⁻¹' X, hX.preimage eY.symm.measurable,
    ⟨e.trans (measurableEquivSubtypeImage eY X)⟩⟩

/-- Every Polish Borel space is a separable universally measurable space. -/
theorem IsSeparableUniversallyMeasurableSpace.of_polishSpace
    (Y : Type v) [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y] :
    IsSeparableUniversallyMeasurableSpace Y :=
  ⟨Y, inferInstance, inferInstance, inferInstance, inferInstance, Set.univ,
    UniversallyMeasurableSet.univ, ⟨(MeasurableEquiv.Set.univ Y).symm⟩⟩

/-- Separable universally measurable spaces are invariant under measurable isomorphism across
arbitrary universes. -/
theorem IsSeparableUniversallyMeasurableSpace.of_measurableEquiv
    {S : Type u} {S' : Type v} [MeasurableSpace S] [MeasurableSpace S']
    (hS : IsSeparableUniversallyMeasurableSpace S) (e : S' ≃ᵐ S) :
    IsSeparableUniversallyMeasurableSpace S' := by
  rcases hS with ⟨Y, tY, hPol, mY, hBor, X, hX, ⟨eSX⟩⟩
  let _ := tY; let _ := hPol; let _ := mY; let _ := hBor
  exact IsSeparableUniversallyMeasurableSpace.of_polish_subset hX (e.trans eSX)

/-- Every measurable subset `E` of a separable universally measurable space `S` (with the trace
σ-algebra) is a separable universally measurable space. -/
theorem IsSeparableUniversallyMeasurableSpace.subtype_of_measurableSet
    {S : Type v} [MeasurableSpace S] (hS : IsSeparableUniversallyMeasurableSpace S)
    {E : Set S} (hE : MeasurableSet E) : IsSeparableUniversallyMeasurableSpace E := by
  rcases hS with ⟨Y, tY, hPol, mY, hBor, X, hX, ⟨e⟩⟩
  let _ := tY; let _ := mY
  obtain ⟨B, hB_meas, hEquiv⟩ := exists_measurableSet_inter_equiv e hE
  exact ⟨Y, tY, hPol, mY, hBor, X ∩ B, hX.inter hB_meas.universallyMeasurableSet, hEquiv⟩

/-- Binary products of separable universally measurable spaces are separable universally measurable
spaces. -/
theorem IsSeparableUniversallyMeasurableSpace.prod
    {S₁ : Type v₁} {S₂ : Type v₂} [MeasurableSpace S₁] [MeasurableSpace S₂]
    (hS₁ : IsSeparableUniversallyMeasurableSpace S₁)
    (hS₂ : IsSeparableUniversallyMeasurableSpace S₂) :
    IsSeparableUniversallyMeasurableSpace (S₁ × S₂) := by
  rcases hS₁ with ⟨Y₁, tY₁, hPol₁, mY₁, hBor₁, X₁, hX₁, ⟨e₁⟩⟩
  rcases hS₂ with ⟨Y₂, tY₂, hPol₂, mY₂, hBor₂, X₂, hX₂, ⟨e₂⟩⟩
  let _ := tY₁; let _ := hPol₁; let _ := mY₁; let _ := hBor₁
  let _ := tY₂; let _ := hPol₂; let _ := mY₂; let _ := hBor₂
  have hprod_univ : UniversallyMeasurableSet (X₁ ×ˢ X₂) := by
    rw [Set.prod_eq]; exact (hX₁.preimage measurable_fst).inter (hX₂.preimage measurable_snd)
  exact IsSeparableUniversallyMeasurableSpace.of_polish_subset hprod_univ
    ((e₁.prodCongr e₂).trans (measurableEquivSubtypeProd X₁ X₂))

/-- Every separable universally measurable space `(S, mS)` admits a separable metric structure
whose Borel σ-algebra equals `mS` and under which every finite measure on `S` is a Radon Borel
measure. -/
private lemma exists_radon_separableMetric_borel_of_sepUnivMeas
    (S : Type v) [mS : MeasurableSpace S] (hS : IsSeparableUniversallyMeasurableSpace S) :
    ∃ (ms : MetricSpace S),
      @SeparableSpace S ms.toUniformSpace.toTopologicalSpace ∧
      @BorelSpace S ms.toUniformSpace.toTopologicalSpace mS ∧
      ∀ (ν : Measure S) [IsFiniteMeasure ν],
        @IsRadonBorelMeasure S mS ms.toUniformSpace.toTopologicalSpace ν := by
  rcases hS with ⟨Y, tY, hPol, mY, hBor, X, hX, ⟨e⟩⟩
  let _ := tY; let _ := hPol; let _ := mY; let _ := hBor
  let _ : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
  let msX : MetricSpace X := inferInstance
  let msS : MetricSpace S := MetricSpace.induced e e.injective msX
  let _ : MetricSpace S := msS
  let hHomeo : S ≃ₜ X := e.toEquiv.toHomeomorphOfIsInducing ⟨rfl⟩
  have hSC_X : SecondCountableTopology X := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have hSepS : SeparableSpace S := by
    have : SecondCountableTopology S := hHomeo.isEmbedding.secondCountableTopology
    infer_instance
  have hBorelS : BorelSpace S := ⟨by
    calc mS = MeasurableSpace.comap e Subtype.instMeasurableSpace :=
          e.measurableEmbedding.comap_eq.symm
      _ = MeasurableSpace.comap e (borel X) :=
          congr_arg (MeasurableSpace.comap e) (BorelSpace.measurable_eq (α := X))
      _ = borel S := borel_comap.symm⟩
  refine ⟨msS, hSepS, hBorelS, fun ν hν_fin ↦ ?_⟩
  let νX : Measure X := ν.map e
  have hνX_fin : IsFiniteMeasure νX := Measure.isFiniteMeasure_map ν e
  have hνX_ir : νX.InnerRegular :=
    (isRadonBorelMeasure_of_universallyMeasurableSet_polish hX νX).innerRegular
  refine isRadonBorelMeasure_iff.mpr ⟨hBorelS, inferInstance, ⟨fun A hA r hr ↦ ?_⟩⟩
  have hAX_meas : MeasurableSet (e.symm ⁻¹' A) := e.symm.measurable hA
  have hνX_AX : νX (e.symm ⁻¹' A) = ν A := by
    rw [Measure.map_apply e.measurable hAX_meas]; congr 1; ext s; simp
  rw [← hνX_AX] at hr
  obtain ⟨KX, hKX_sub, hKX_comp, hrKX⟩ := hνX_ir.innerRegular hAX_meas r hr
  have hK_eq_img : e ⁻¹' KX = hHomeo.symm '' KX := by
    ext s; simp only [mem_preimage, mem_image]
    refine ⟨fun hs ↦ ⟨e s, hs, hHomeo.symm_apply_apply s⟩, ?_⟩
    rintro ⟨x, hx, rfl⟩
    change e (e.symm x) ∈ KX
    rwa [e.apply_symm_apply]
  refine ⟨e ⁻¹' KX, fun s hs ↦ by simpa using hKX_sub hs,
    hK_eq_img ▸ hKX_comp.image hHomeo.symm.continuous, ?_⟩
  rwa [(Measure.map_apply e.measurable hKX_comp.isClosed.measurableSet).symm]

/-- Whenever `S₀` is a separable universally measurable space and `h₁ : S₁ → S₀`, `h₂ : S₂ → S₀`
are measurable, `cospanPullbackSet h₁ h₂` is a measurable subset of `S₁ × S₂`. -/
theorem measurableSet_cospanPullbackSet_of_isSeparableUniversallyMeasurableSpace
    {S₁ : Type v₁} {S₀ : Type v₀} {S₂ : Type v₂}
    [MeasurableSpace S₁] [MeasurableSpace S₀] [MeasurableSpace S₂]
    (hS₀ : IsSeparableUniversallyMeasurableSpace S₀)
    {h₁ : S₁ → S₀} {h₂ : S₂ → S₀} (hh₁ : Measurable h₁) (hh₂ : Measurable h₂) :
    MeasurableSet (cospanPullbackSet h₁ h₂) := by
  obtain ⟨ms₀, hSep₀, hBor₀, -⟩ := exists_radon_separableMetric_borel_of_sepUnivMeas S₀ hS₀
  exact @measurableSet_cospanPullbackSet S₁ S₀ S₂ _ _ ms₀ hSep₀ _ hBor₀ h₁ h₂ hh₁ hh₂

/-- The cospan pullback `cospanPullbackSet h₁ h₂` of measurable maps between separable universally
measurable spaces is a separable universally measurable space. -/
theorem isSeparableUniversallyMeasurableSpace_cospanPullbackSet
    {S₁ : Type v₁} {S₀ : Type v₀} {S₂ : Type v₂}
    [MeasurableSpace S₁] [MeasurableSpace S₀] [MeasurableSpace S₂]
    (hS₀ : IsSeparableUniversallyMeasurableSpace S₀)
    (hS₁ : IsSeparableUniversallyMeasurableSpace S₁)
    (hS₂ : IsSeparableUniversallyMeasurableSpace S₂)
    {h₁ : S₁ → S₀} {h₂ : S₂ → S₀} (hh₁ : Measurable h₁) (hh₂ : Measurable h₂) :
    IsSeparableUniversallyMeasurableSpace (cospanPullbackSet h₁ h₂) :=
  (hS₁.prod hS₂).subtype_of_measurableSet
    (measurableSet_cospanPullbackSet_of_isSeparableUniversallyMeasurableSpace hS₀ hh₁ hh₂)

/-- An object of the category of labelled Markov processes with label type `L` over separable
universally measurable state spaces. -/
structure SepUnivMeasLMPObj (L : Type w) : Type (max w (v + 1)) where
  /-- The underlying state space. -/
  carrier : Type v
  /-- The σ-algebra on `carrier`. -/
  [measurableSpace : MeasurableSpace carrier]
  /-- Proof that `carrier` is a separable universally measurable space. -/
  isSepUnivMeas : IsSeparableUniversallyMeasurableSpace carrier
  /-- The labelled Markov process structure on `carrier`. -/
  lmp : LMP L carrier

instance instMeasurableSpaceSepUnivMeasLMPObj {L : Type w} (M : SepUnivMeasLMPObj.{w, v} L) :
    MeasurableSpace M.carrier :=
  M.measurableSpace

/-- Forgetful conversion from `SepUnivMeasLMPObj L` to `LMPObj L`. -/
def SepUnivMeasLMPObj.toLMPObj {L : Type w} (M : SepUnivMeasLMPObj.{w, v} L) : LMPObj.{w, v} L :=
  ⟨M.carrier, M.lmp⟩

lemma SepUnivMeasLMPObj.toLMPObj_def {L : Type w} (M : SepUnivMeasLMPObj.{w, v} L) :
    M.toLMPObj = ⟨M.carrier, M.lmp⟩ := rfl

@[simp, grind =] lemma SepUnivMeasLMPObj.toLMPObj_carrier {L : Type w}
    (M : SepUnivMeasLMPObj.{w, v} L) : M.toLMPObj.carrier = M.carrier := rfl

@[simp, grind =] lemma SepUnivMeasLMPObj.toLMPObj_lmp {L : Type w}
    (M : SepUnivMeasLMPObj.{w, v} L) : M.toLMPObj.lmp = M.lmp := rfl

/-- Category structure on `SepUnivMeasLMPObj L` with `ZigzagHom` morphisms. -/
instance instCategorySepUnivMeasLMPObj (L : Type w) :
    Category.{v} (SepUnivMeasLMPObj.{w, v} L) where
  Hom M M' := ZigzagHom M.toLMPObj M'.toLMPObj
  id M := ⟨_root_.id, IsZigzagMorphism.id M.lmp⟩
  comp f g := ⟨g.toFun ∘ f.toFun, g.isZigzag.comp f.isZigzag⟩

@[simp] lemma SepUnivMeasLMPObj.id_toFun {L : Type w} (M : SepUnivMeasLMPObj.{w, v} L) :
    ZigzagHom.toFun (𝟙 M : M ⟶ M) = _root_.id := rfl

@[simp] lemma SepUnivMeasLMPObj.comp_toFun {L : Type w}
    {M₁ M₂ M₃ : SepUnivMeasLMPObj.{w, v} L} (f : M₁ ⟶ M₂) (g : M₂ ⟶ M₃) :
    ZigzagHom.toFun (f ≫ g) = ZigzagHom.toFun g ∘ ZigzagHom.toFun f := rfl

/-- **Semipullback theorem for labelled Markov processes over separable universally measurable
spaces**: for any label type `L`, separable universally measurable spaces `S₀, S₁, S₂`, labelled
Markov processes `M₀, M₁, M₂`, and zigzag morphisms `h₁ : S₁ → S₀`, `h₂ : S₂ → S₀`, the
set-theoretic pullback `cospanPullbackSet h₁ h₂` is a measurable subset of `S₁ × S₂`, is itself a
separable universally measurable space, and carries a labelled Markov process `M₃` for which
`cospanPullbackFst h₁ h₂` and `cospanPullbackSnd h₁ h₂` are zigzag morphisms completing a
commutative square. -/
theorem exists_sepUnivMeasLMP_semipullback
    {L : Type w} {S₀ : Type v₀} {S₁ : Type v₁} {S₂ : Type v₂}
    [MeasurableSpace S₀] [MeasurableSpace S₁] [MeasurableSpace S₂]
    (hS₀ : IsSeparableUniversallyMeasurableSpace S₀)
    (hS₁ : IsSeparableUniversallyMeasurableSpace S₁)
    (hS₂ : IsSeparableUniversallyMeasurableSpace S₂)
    {M₀ : LMP L S₀} {M₁ : LMP L S₁} {M₂ : LMP L S₂} {h₁ : S₁ → S₀} {h₂ : S₂ → S₀}
    (hh₁ : IsZigzagMorphism M₁ M₀ h₁) (hh₂ : IsZigzagMorphism M₂ M₀ h₂) :
    MeasurableSet (cospanPullbackSet h₁ h₂) ∧
      IsSeparableUniversallyMeasurableSpace (cospanPullbackSet h₁ h₂) ∧
      ∃ M₃ : LMP L (cospanPullbackSet h₁ h₂),
        IsZigzagMorphism M₃ M₁ (cospanPullbackFst h₁ h₂) ∧
        IsZigzagMorphism M₃ M₂ (cospanPullbackSnd h₁ h₂) ∧
        h₁ ∘ cospanPullbackFst h₁ h₂ = h₂ ∘ cospanPullbackSnd h₁ h₂ := by
  obtain ⟨ms₀, hSep₀, hBor₀, hRad₀⟩ := exists_radon_separableMetric_borel_of_sepUnivMeas S₀ hS₀
  obtain ⟨ms₁, hSep₁, hBor₁, hRad₁⟩ := exists_radon_separableMetric_borel_of_sepUnivMeas S₁ hS₁
  obtain ⟨ms₂, hSep₂, hBor₂, hRad₂⟩ := exists_radon_separableMetric_borel_of_sepUnivMeas S₂ hS₂
  have hM₀_rad :
      ∀ a : L, @IsRadonKernel S₀ S₀ _ ms₀.toUniformSpace.toTopologicalSpace _ (M₀.τ a) :=
    fun a ↦ isRadonKernel_iff.mpr
      ⟨hBor₀, fun s ↦ @hRad₀ (M₀.τ a s) ((M₀.isSubprob a).isFiniteMeasure s)⟩
  have hM₁_rad :
      ∀ a : L, @IsRadonKernel S₁ S₁ _ ms₁.toUniformSpace.toTopologicalSpace _ (M₁.τ a) :=
    fun a ↦ isRadonKernel_iff.mpr
      ⟨hBor₁, fun s ↦ @hRad₁ (M₁.τ a s) ((M₁.isSubprob a).isFiniteMeasure s)⟩
  have hM₂_rad :
      ∀ a : L, @IsRadonKernel S₂ S₂ _ ms₂.toUniformSpace.toTopologicalSpace _ (M₂.τ a) :=
    fun a ↦ isRadonKernel_iff.mpr
      ⟨hBor₂, fun s ↦ @hRad₂ (M₂.τ a s) ((M₂.isSubprob a).isFiniteMeasure s)⟩
  obtain ⟨hmeas, M₃, -, hk₁, hk₂, hcomm⟩ :=
    @exists_radonSepMetricLMP_semipullback L S₀ S₁ S₂
      ms₀ hSep₀ _ hBor₀ ms₁ hSep₁ _ hBor₁ ms₂ hSep₂ _ hBor₂
      M₀ M₁ M₂ hM₀_rad hM₁_rad hM₂_rad h₁ h₂ hh₁ hh₂
  exact ⟨hmeas, (hS₁.prod hS₂).subtype_of_measurableSet hmeas, M₃, hk₁, hk₂, hcomm⟩

/-- Bundled `SepUnivMeasLMPObj` supported on `cospanPullbackSet h₁.toFun h₂.toFun`. -/
def SepUnivMeasLMPObj.cospanPullbackObj {L : Type w}
    {M₁ M₀ M₂ : SepUnivMeasLMPObj.{w, v} L} (h₁ : M₁ ⟶ M₀) (h₂ : M₂ ⟶ M₀)
    (M₃ : LMP L (cospanPullbackSet (ZigzagHom.toFun h₁) (ZigzagHom.toFun h₂))) :
    SepUnivMeasLMPObj.{w, v} L :=
  ⟨cospanPullbackSet (ZigzagHom.toFun h₁) (ZigzagHom.toFun h₂),
    isSeparableUniversallyMeasurableSpace_cospanPullbackSet M₀.isSepUnivMeas M₁.isSepUnivMeas
      M₂.isSepUnivMeas (ZigzagHom.isZigzag h₁).measurable (ZigzagHom.isZigzag h₂).measurable,
    M₃⟩

lemma SepUnivMeasLMPObj.cospanPullbackObj_def {L : Type w}
    {M₁ M₀ M₂ : SepUnivMeasLMPObj.{w, v} L} (h₁ : M₁ ⟶ M₀) (h₂ : M₂ ⟶ M₀)
    (M₃ : LMP L (cospanPullbackSet (ZigzagHom.toFun h₁) (ZigzagHom.toFun h₂))) :
    SepUnivMeasLMPObj.cospanPullbackObj h₁ h₂ M₃ =
      ⟨cospanPullbackSet (ZigzagHom.toFun h₁) (ZigzagHom.toFun h₂),
        isSeparableUniversallyMeasurableSpace_cospanPullbackSet M₀.isSepUnivMeas M₁.isSepUnivMeas
          M₂.isSepUnivMeas (ZigzagHom.isZigzag h₁).measurable (ZigzagHom.isZigzag h₂).measurable,
        M₃⟩ := rfl

@[simp, grind =] lemma SepUnivMeasLMPObj.cospanPullbackObj_carrier {L : Type w}
    {M₁ M₀ M₂ : SepUnivMeasLMPObj.{w, v} L} (h₁ : M₁ ⟶ M₀) (h₂ : M₂ ⟶ M₀)
    (M₃ : LMP L (cospanPullbackSet (ZigzagHom.toFun h₁) (ZigzagHom.toFun h₂))) :
    (SepUnivMeasLMPObj.cospanPullbackObj h₁ h₂ M₃).carrier =
      cospanPullbackSet (ZigzagHom.toFun h₁) (ZigzagHom.toFun h₂) := rfl

@[simp, grind =] lemma SepUnivMeasLMPObj.cospanPullbackObj_lmp {L : Type w}
    {M₁ M₀ M₂ : SepUnivMeasLMPObj.{w, v} L} (h₁ : M₁ ⟶ M₀) (h₂ : M₂ ⟶ M₀)
    (M₃ : LMP L (cospanPullbackSet (ZigzagHom.toFun h₁) (ZigzagHom.toFun h₂))) :
    (SepUnivMeasLMPObj.cospanPullbackObj h₁ h₂ M₃).lmp = M₃ := rfl

/-- Categorical cospan semipullback theorem for `SepUnivMeasLMPObj`. -/
theorem exists_cospanPullback_semipullback_sepUnivMeasLMPObj {L : Type w}
    {M₁ M₀ M₂ : SepUnivMeasLMPObj.{w, v} L} (h₁ : M₁ ⟶ M₀) (h₂ : M₂ ⟶ M₀) :
    MeasurableSet (cospanPullbackSet (ZigzagHom.toFun h₁) (ZigzagHom.toFun h₂)) ∧
      ∃ (M₃ : LMP L (cospanPullbackSet (ZigzagHom.toFun h₁) (ZigzagHom.toFun h₂)))
        (hk₁ : IsZigzagMorphism M₃ M₁.lmp
          (cospanPullbackFst (ZigzagHom.toFun h₁) (ZigzagHom.toFun h₂)))
        (hk₂ : IsZigzagMorphism M₃ M₂.lmp
          (cospanPullbackSnd (ZigzagHom.toFun h₁) (ZigzagHom.toFun h₂))),
        IsSemipullback h₁ h₂
          (ZigzagHom.mk (cospanPullbackFst (ZigzagHom.toFun h₁) (ZigzagHom.toFun h₂)) hk₁ :
            SepUnivMeasLMPObj.cospanPullbackObj h₁ h₂ M₃ ⟶ M₁)
          (ZigzagHom.mk (cospanPullbackSnd (ZigzagHom.toFun h₁) (ZigzagHom.toFun h₂)) hk₂ :
            SepUnivMeasLMPObj.cospanPullbackObj h₁ h₂ M₃ ⟶ M₂) := by
  obtain ⟨hmeas, -, M₃, hk₁, hk₂, -⟩ :=
    exists_sepUnivMeasLMP_semipullback M₀.isSepUnivMeas M₁.isSepUnivMeas M₂.isSepUnivMeas
      (ZigzagHom.isZigzag h₁) (ZigzagHom.isZigzag h₂)
  exact ⟨hmeas, M₃, hk₁, hk₂,
    isSemipullback_iff.mpr (ZigzagHom.ext
      (cospanPullback_comm (ZigzagHom.toFun h₁) (ZigzagHom.toFun h₂)))⟩

/-- The category `SepUnivMeasLMPObj.{w, v} L` of labelled Markov processes over separable
universally measurable spaces has semipullbacks. -/
theorem hasSemipullbacks_sepUnivMeasLMPObj {L : Type w} :
    HasSemipullbacks (SepUnivMeasLMPObj.{w, v} L) := by
  rw [hasSemipullbacks_iff]; intro M₁ M₀ M₂ h₁ h₂; rw [hasSemipullback_iff]
  obtain ⟨-, M₃, hk₁, hk₂, hsemi⟩ := exists_cospanPullback_semipullback_sepUnivMeasLMPObj h₁ h₂
  exact ⟨SepUnivMeasLMPObj.cospanPullbackObj h₁ h₂ M₃,
    ZigzagHom.mk (cospanPullbackFst (ZigzagHom.toFun h₁) (ZigzagHom.toFun h₂)) hk₁,
    ZigzagHom.mk (cospanPullbackSnd (ZigzagHom.toFun h₁) (ZigzagHom.toFun h₂)) hk₂, hsemi⟩

/-- In `SepUnivMeasLMPObj.{w, v} L`, every cospan yields a connecting span. -/
theorem hasSpan_of_hasCospan_sepUnivMeasLMPObj {L : Type w}
    {M₁ M₂ : SepUnivMeasLMPObj.{w, v} L} (h : HasCospan M₁ M₂) : HasSpan M₁ M₂ :=
  hasSemipullbacks_sepUnivMeasLMPObj.hasSpan_of_hasCospan h

/-- The span relation `HasSpan` is an equivalence relation on `SepUnivMeasLMPObj.{w, v} L`. -/
theorem equivalence_hasSpan_sepUnivMeasLMPObj {L : Type w} :
    Equivalence (HasSpan (C := SepUnivMeasLMPObj.{w, v} L)) :=
  hasSemipullbacks_sepUnivMeasLMPObj.equivalence_hasSpan

/-- Any two objects of `SepUnivMeasLMPObj.{w, v} L` connected by a cospan in that category are
bisimilar as labelled Markov processes. -/
theorem areBisimilar_of_hasCospan_sepUnivMeasLMPObj {L : Type w}
    {M₁ M₂ : SepUnivMeasLMPObj.{w, v} L} (h : HasCospan M₁ M₂) :
    AreBisimilar M₁.toLMPObj M₂.toLMPObj := by
  rcases hasSpan_of_hasCospan_sepUnivMeasLMPObj h with ⟨P, k₁, k₂, -⟩
  exact areBisimilar_def _ _ |>.mpr (hasSpan_iff.mpr ⟨P.toLMPObj, k₁, k₂, trivial⟩)

end SeparableUniversallyMeasurableLMP

/-! ### Coanalytic metric spaces, coanalytic measurable spaces, and bisimulation -/

section CoanalyticLMP

universe u w v v₀ v₁ v₂

/-- A metric space `M` is a *coanalytic metric space* if it is homeomorphic to the complement
`(Aᶜ : Set P)` of an analytic subset `A` of a Polish space `P`. -/
def IsCoanalyticMetricSpace (M : Type v) [MetricSpace M] : Prop :=
  ∃ (P : Type v) (_ : TopologicalSpace P) (_ : PolishSpace P) (A : Set P),
    AnalyticSet A ∧ Nonempty (M ≃ₜ (Aᶜ : Set P))

lemma isCoanalyticMetricSpace_def (M : Type v) [MetricSpace M] :
    IsCoanalyticMetricSpace M ↔
      ∃ (P : Type v) (_ : TopologicalSpace P) (_ : PolishSpace P) (A : Set P),
        AnalyticSet A ∧ Nonempty (M ≃ₜ (Aᶜ : Set P)) := Iff.rfl

@[simp, grind =]
theorem isCoanalyticMetricSpace_iff {M : Type v} [MetricSpace M] :
    IsCoanalyticMetricSpace M ↔
      ∃ (P : Type v) (_ : TopologicalSpace P) (_ : PolishSpace P) (A : Set P),
        AnalyticSet A ∧ Nonempty (M ≃ₜ (Aᶜ : Set P)) := Iff.rfl

/-- A metric space `M` satisfies `IsCoanalyticMetricSpace M` if and only if its underlying
topological space satisfies `MeasureTheory.IsCoanalyticSpace M`. -/
theorem isCoanalyticMetricSpace_iff_isCoanalyticSpace {M : Type v} [MetricSpace M] :
    IsCoanalyticMetricSpace M ↔ IsCoanalyticSpace M := by
  rw [isCoanalyticMetricSpace_iff, isCoanalyticSpace_iff]
  constructor
  · rintro ⟨P, tP, hPol, A, hA, ⟨h⟩⟩
    let _ := tP; let _ := hPol
    obtain ⟨P₀, tP₀, hPol₀, ⟨hP⟩⟩ := exists_polishSpace_homeomorph_type.{v, 0} P
    let _ := tP₀; let _ := hPol₀
    let f : M → P₀ := fun m ↦ hP (h m).1
    have hf_emb : Topology.IsEmbedding f :=
      hP.isEmbedding.comp (Topology.IsEmbedding.subtypeVal.comp h.isEmbedding)
    have hrange : Set.range f = (hP '' A)ᶜ := by
      ext y; simp only [f, mem_range, mem_compl_iff, mem_image]
      refine ⟨?_, fun hy ↦ ?_⟩
      · rintro ⟨m, rfl⟩ ⟨x, hxA, hx_eq⟩; exact (h m).2 (hP.injective hx_eq ▸ hxA)
      · have hy_not : hP.symm y ∉ A := fun hxA ↦ hy ⟨hP.symm y, hxA, hP.apply_symm_apply y⟩
        exact ⟨h.symm ⟨hP.symm y, hy_not⟩, by simp⟩
    refine ⟨P₀, tP₀, hPol₀, f, hf_emb, ?_⟩
    rw [hrange]; exact isCoanalyticSet_compl_of_analyticSet (hA.image_of_continuous hP.continuous)
  · rintro ⟨P₀, tP₀, hPol₀, f, hf_emb, hC⟩
    let _ := tP₀; let _ := hPol₀
    obtain ⟨P, tP, hPol, ⟨hP⟩⟩ := exists_polishSpace_homeomorph_type.{0, v} P₀
    let _ := tP; let _ := hPol
    let A : Set P := hP '' (Set.range f)ᶜ
    have hA : AnalyticSet A := hC.analyticSet_compl.image_of_continuous hP.continuous
    have hAc_eq : Set.range (hP ∘ f) = Aᶜ := by
      ext y; constructor
      · rintro ⟨m, rfl⟩ ⟨x, hx, hxy⟩; exact hx ⟨m, hP.injective hxy.symm⟩
      · intro hy; by_contra hnot
        have hx : hP.symm y ∈ (Set.range f)ᶜ := fun ⟨m, hm⟩ ↦
          hnot ⟨m, by rw [Function.comp_apply, hm, hP.apply_symm_apply]⟩
        exact hy ⟨hP.symm y, hx, hP.apply_symm_apply y⟩
    let hEmb : Topology.IsEmbedding (hP ∘ f) := hP.isEmbedding.comp hf_emb
    exact ⟨P, tP, hPol, A, hA, ⟨hEmb.toHomeomorph.trans (Homeomorph.setCongr hAc_eq)⟩⟩

/-- Every Polish metric space is a coanalytic metric space. -/
theorem IsCoanalyticMetricSpace.of_polishSpace (M : Type v) [MetricSpace M] [PolishSpace M] :
    IsCoanalyticMetricSpace M :=
  isCoanalyticMetricSpace_iff_isCoanalyticSpace.mpr inferInstance

/-- A measurable space `S` is a *coanalytic measurable space* if it is measurably isomorphic to the
Borel space of a coanalytic metric space `M`. -/
def IsCoanalyticMeasurableSpace (S : Type v) [MeasurableSpace S] : Prop :=
  ∃ (M : Type v) (_ : MetricSpace M) (_ : MeasurableSpace M) (_ : BorelSpace M),
    IsCoanalyticMetricSpace M ∧ Nonempty (S ≃ᵐ M)

lemma isCoanalyticMeasurableSpace_def (S : Type v) [MeasurableSpace S] :
    IsCoanalyticMeasurableSpace S ↔
      ∃ (M : Type v) (_ : MetricSpace M) (_ : MeasurableSpace M) (_ : BorelSpace M),
        IsCoanalyticMetricSpace M ∧ Nonempty (S ≃ᵐ M) := Iff.rfl

@[simp, grind =]
theorem isCoanalyticMeasurableSpace_iff {S : Type v} [MeasurableSpace S] :
    IsCoanalyticMeasurableSpace S ↔
      ∃ (M : Type v) (_ : MetricSpace M) (_ : MeasurableSpace M) (_ : BorelSpace M),
        IsCoanalyticMetricSpace M ∧ Nonempty (S ≃ᵐ M) := Iff.rfl

/-- A measurable space `S` is a coanalytic measurable space if and only if it is measurably
isomorphic to a coanalytic subset `C` of a Polish Borel space `P` with the trace Borel
σ-algebra. -/
theorem isCoanalyticMeasurableSpace_iff_exists_isCoanalyticSet_polish
    {S : Type v} [MeasurableSpace S] :
    IsCoanalyticMeasurableSpace S ↔
      ∃ (P : Type v) (_ : TopologicalSpace P) (_ : PolishSpace P)
        (_ : MeasurableSpace P) (_ : BorelSpace P) (C : Set P),
        IsCoanalyticSet C ∧ Nonempty (S ≃ᵐ C) := by
  rw [isCoanalyticMeasurableSpace_iff]; constructor
  · rintro ⟨M, msM, mM, hBorM, hCoanM, ⟨eSM⟩⟩
    let _ := msM; let _ := mM; let _ := hBorM
    rcases isCoanalyticMetricSpace_iff.mp hCoanM with ⟨P, tP, hPolP, A, hA, ⟨hMAc⟩⟩
    let _ := tP; let _ := hPolP
    let mP : MeasurableSpace P := borel P
    have hBorP : BorelSpace P := ⟨rfl⟩
    exact ⟨P, tP, hPolP, mP, hBorP, Aᶜ, isCoanalyticSet_compl_of_analyticSet hA,
      ⟨eSM.trans hMAc.toMeasurableEquiv⟩⟩
  · rintro ⟨P, tP, hPolP, mP, hBorP, C, hC, ⟨eSC⟩⟩
    let _ := tP; let _ := hPolP; let _ := mP; let _ := hBorP
    let _ : MetricSpace P := TopologicalSpace.metrizableSpaceMetric P
    let msC : MetricSpace C := inferInstance
    have hCoanC : @IsCoanalyticMetricSpace C msC :=
      ⟨P, tP, hPolP, Cᶜ, hC.analyticSet_compl, ⟨Homeomorph.setCongr (compl_compl C).symm⟩⟩
    exact ⟨C, msC, Subtype.instMeasurableSpace, inferInstance, hCoanC, ⟨eSC⟩⟩

/-- Universe-polymorphic constructor for `IsCoanalyticMeasurableSpace`: if `S : Type v` is
measurably isomorphic to a coanalytic subset `C` of a Polish Borel space `P : Type u` in any
universe `u`, then `S` is a coanalytic measurable space. -/
theorem IsCoanalyticMeasurableSpace.of_polish_coanalyticSet {S : Type v} [MeasurableSpace S]
    {P : Type u} [TopologicalSpace P] [PolishSpace P] [MeasurableSpace P] [BorelSpace P]
    {C : Set P} (hC : IsCoanalyticSet C) (e : S ≃ᵐ C) : IsCoanalyticMeasurableSpace S := by
  obtain ⟨P', tP', hPol', ⟨h⟩⟩ := exists_polishSpace_homeomorph_type.{u, v} P
  let _ := tP'; let _ := hPol'
  let mP' : MeasurableSpace P' := borel P'
  have hBor' : BorelSpace P' := ⟨rfl⟩
  let eP : P ≃ᵐ P' := h.toMeasurableEquiv
  exact isCoanalyticMeasurableSpace_iff_exists_isCoanalyticSet_polish.mpr
    ⟨P', tP', hPol', mP', hBor', eP.symm ⁻¹' C, hC.preimage_of_continuous h.symm.continuous,
      ⟨e.trans (measurableEquivSubtypeImage eP C)⟩⟩

/-- Every Polish Borel space is a coanalytic measurable space. -/
theorem IsCoanalyticMeasurableSpace.of_polishSpace
    (P : Type v) [TopologicalSpace P] [PolishSpace P] [MeasurableSpace P] [BorelSpace P] :
    IsCoanalyticMeasurableSpace P :=
  isCoanalyticMeasurableSpace_iff_exists_isCoanalyticSet_polish.mpr
    ⟨P, inferInstance, inferInstance, inferInstance, inferInstance, Set.univ,
      isCoanalyticSet_univ, ⟨(MeasurableEquiv.Set.univ P).symm⟩⟩

/-- Coanalytic measurable spaces are invariant under measurable isomorphism across universes. -/
theorem IsCoanalyticMeasurableSpace.of_measurableEquiv
    {S : Type u} {S' : Type v} [MeasurableSpace S] [MeasurableSpace S']
    (hS : IsCoanalyticMeasurableSpace S) (e : S' ≃ᵐ S) : IsCoanalyticMeasurableSpace S' := by
  rcases isCoanalyticMeasurableSpace_iff_exists_isCoanalyticSet_polish.mp hS with
    ⟨P, tP, hPol, mP, hBor, C, hC, ⟨eSC⟩⟩
  let _ := tP; let _ := hPol; let _ := mP; let _ := hBor
  exact IsCoanalyticMeasurableSpace.of_polish_coanalyticSet hC (e.trans eSC)

/-- Every coanalytic measurable space is a separable universally measurable space. -/
theorem IsCoanalyticMeasurableSpace.isSeparableUniversallyMeasurableSpace
    {S : Type v} [MeasurableSpace S] (hS : IsCoanalyticMeasurableSpace S) :
    IsSeparableUniversallyMeasurableSpace S := by
  rcases isCoanalyticMeasurableSpace_iff_exists_isCoanalyticSet_polish.mp hS with
    ⟨P, tP, hPol, mP, hBor, C, hC, ⟨eSC⟩⟩
  let _ := tP; let _ := hPol; let _ := mP; let _ := hBor
  exact ⟨P, tP, hPol, mP, hBor, C, hC.universallyMeasurableSet, ⟨eSC⟩⟩

/-- Binary products of coanalytic measurable spaces are coanalytic measurable spaces. -/
theorem IsCoanalyticMeasurableSpace.prod
    {S₁ : Type v₁} {S₂ : Type v₂} [MeasurableSpace S₁] [MeasurableSpace S₂]
    (hS₁ : IsCoanalyticMeasurableSpace S₁) (hS₂ : IsCoanalyticMeasurableSpace S₂) :
    IsCoanalyticMeasurableSpace (S₁ × S₂) := by
  rcases isCoanalyticMeasurableSpace_iff_exists_isCoanalyticSet_polish.mp hS₁ with
    ⟨P₁, tP₁, hPol₁, mP₁, hBor₁, C₁, hC₁, ⟨e₁⟩⟩
  rcases isCoanalyticMeasurableSpace_iff_exists_isCoanalyticSet_polish.mp hS₂ with
    ⟨P₂, tP₂, hPol₂, mP₂, hBor₂, C₂, hC₂, ⟨e₂⟩⟩
  let _ := tP₁; let _ := hPol₁; let _ := mP₁; let _ := hBor₁
  let _ := tP₂; let _ := hPol₂; let _ := mP₂; let _ := hBor₂
  have hprod_coan : IsCoanalyticSet (C₁ ×ˢ C₂) := by
    rw [Set.prod_eq]
    exact (hC₁.preimage_of_continuous continuous_fst).inter
      (hC₂.preimage_of_continuous continuous_snd)
  exact IsCoanalyticMeasurableSpace.of_polish_coanalyticSet hprod_coan
    ((e₁.prodCongr e₂).trans (measurableEquivSubtypeProd C₁ C₂))

/-- Every measurable subset `E` of a coanalytic measurable space `S` is coanalytic. -/
theorem IsCoanalyticMeasurableSpace.subtype_of_measurableSet
    {S : Type v} [MeasurableSpace S] (hS : IsCoanalyticMeasurableSpace S)
    {E : Set S} (hE : MeasurableSet E) : IsCoanalyticMeasurableSpace E := by
  rcases isCoanalyticMeasurableSpace_iff_exists_isCoanalyticSet_polish.mp hS with
    ⟨P, tP, hPol, mP, hBor, C, hC, ⟨e⟩⟩
  let _ := tP; let _ := hPol; let _ := mP; let _ := hBor
  obtain ⟨B, hB_meas, hEquiv⟩ := exists_measurableSet_inter_equiv e hE
  exact isCoanalyticMeasurableSpace_iff_exists_isCoanalyticSet_polish.mpr
    ⟨P, tP, hPol, mP, hBor, C ∩ B, hC.inter (isCoanalyticSet_of_measurableSet hB_meas), hEquiv⟩

/-- The cospan pullback `cospanPullbackSet h₁ h₂` of measurable maps between coanalytic measurable
spaces is a coanalytic measurable space. -/
theorem isCoanalyticMeasurableSpace_cospanPullbackSet
    {S₁ : Type v₁} {S₀ : Type v₀} {S₂ : Type v₂}
    [MeasurableSpace S₁] [MeasurableSpace S₀] [MeasurableSpace S₂]
    (hS₀ : IsCoanalyticMeasurableSpace S₀) (hS₁ : IsCoanalyticMeasurableSpace S₁)
    (hS₂ : IsCoanalyticMeasurableSpace S₂) {h₁ : S₁ → S₀} {h₂ : S₂ → S₀}
    (hh₁ : Measurable h₁) (hh₂ : Measurable h₂) :
    IsCoanalyticMeasurableSpace (cospanPullbackSet h₁ h₂) :=
  (hS₁.prod hS₂).subtype_of_measurableSet
    (measurableSet_cospanPullbackSet_of_isSeparableUniversallyMeasurableSpace
      hS₀.isSeparableUniversallyMeasurableSpace hh₁ hh₂)

/-- An object of the category of labelled Markov processes with label type `L` over coanalytic
measurable state spaces. -/
structure CoanalyticLMPObj (L : Type w) : Type (max w (v + 1)) where
  /-- The underlying state space. -/
  carrier : Type v
  /-- The σ-algebra on `carrier`. -/
  [measurableSpace : MeasurableSpace carrier]
  /-- Proof that `carrier` is a coanalytic measurable space. -/
  isCoanalytic : IsCoanalyticMeasurableSpace carrier
  /-- The labelled Markov process structure on `carrier`. -/
  lmp : LMP L carrier

instance instMeasurableSpaceCoanalyticLMPObj {L : Type w} (M : CoanalyticLMPObj.{w, v} L) :
    MeasurableSpace M.carrier :=
  M.measurableSpace

/-- Forgetful conversion from `CoanalyticLMPObj L` to `SepUnivMeasLMPObj L`. -/
def CoanalyticLMPObj.toSepUnivMeasLMPObj {L : Type w}
    (M : CoanalyticLMPObj.{w, v} L) : SepUnivMeasLMPObj.{w, v} L :=
  ⟨M.carrier, (by exact M.isCoanalytic.isSeparableUniversallyMeasurableSpace), M.lmp⟩

/-- Forgetful conversion from `CoanalyticLMPObj L` to `LMPObj L`. -/
def CoanalyticLMPObj.toLMPObj {L : Type w} (M : CoanalyticLMPObj.{w, v} L) : LMPObj.{w, v} L :=
  ⟨M.carrier, M.lmp⟩

lemma CoanalyticLMPObj.toLMPObj_def {L : Type w} (M : CoanalyticLMPObj.{w, v} L) :
    M.toLMPObj = ⟨M.carrier, M.lmp⟩ := rfl

@[simp, grind =] lemma CoanalyticLMPObj.toLMPObj_carrier {L : Type w}
    (M : CoanalyticLMPObj.{w, v} L) : M.toLMPObj.carrier = M.carrier := rfl

@[simp, grind =] lemma CoanalyticLMPObj.toLMPObj_lmp {L : Type w}
    (M : CoanalyticLMPObj.{w, v} L) : M.toLMPObj.lmp = M.lmp := rfl

/-- Category structure on `CoanalyticLMPObj L` with `ZigzagHom` morphisms. -/
instance instCategoryCoanalyticLMPObj (L : Type w) :
    Category.{v} (CoanalyticLMPObj.{w, v} L) where
  Hom M M' := ZigzagHom M.toLMPObj M'.toLMPObj
  id M := ⟨_root_.id, IsZigzagMorphism.id M.lmp⟩
  comp f g := ⟨g.toFun ∘ f.toFun, g.isZigzag.comp f.isZigzag⟩

@[simp] lemma CoanalyticLMPObj.id_toFun {L : Type w} (M : CoanalyticLMPObj.{w, v} L) :
    ZigzagHom.toFun (𝟙 M : M ⟶ M) = _root_.id := rfl

@[simp] lemma CoanalyticLMPObj.comp_toFun {L : Type w}
    {M₁ M₂ M₃ : CoanalyticLMPObj.{w, v} L} (f : M₁ ⟶ M₂) (g : M₂ ⟶ M₃) :
    ZigzagHom.toFun (f ≫ g) = ZigzagHom.toFun g ∘ ZigzagHom.toFun f := rfl

/-- **Semipullback theorem for labelled Markov processes over coanalytic measurable spaces**: every
cospan of zigzag morphisms between labelled Markov processes over coanalytic measurable spaces
admits a semipullback on `cospanPullbackSet h₁ h₂`, which is a measurable subset of `S₁ × S₂` and a
coanalytic measurable space. -/
theorem exists_coanalyticLMP_semipullback
    {L : Type w} {S₀ : Type v₀} {S₁ : Type v₁} {S₂ : Type v₂}
    [MeasurableSpace S₀] [MeasurableSpace S₁] [MeasurableSpace S₂]
    (hS₀ : IsCoanalyticMeasurableSpace S₀) (hS₁ : IsCoanalyticMeasurableSpace S₁)
    (hS₂ : IsCoanalyticMeasurableSpace S₂)
    {M₀ : LMP L S₀} {M₁ : LMP L S₁} {M₂ : LMP L S₂} {h₁ : S₁ → S₀} {h₂ : S₂ → S₀}
    (hh₁ : IsZigzagMorphism M₁ M₀ h₁) (hh₂ : IsZigzagMorphism M₂ M₀ h₂) :
    MeasurableSet (cospanPullbackSet h₁ h₂) ∧
      IsCoanalyticMeasurableSpace (cospanPullbackSet h₁ h₂) ∧
      ∃ M₃ : LMP L (cospanPullbackSet h₁ h₂),
        IsZigzagMorphism M₃ M₁ (cospanPullbackFst h₁ h₂) ∧
        IsZigzagMorphism M₃ M₂ (cospanPullbackSnd h₁ h₂) ∧
        h₁ ∘ cospanPullbackFst h₁ h₂ = h₂ ∘ cospanPullbackSnd h₁ h₂ := by
  obtain ⟨hmeas, -, M₃, hk₁, hk₂, hcomm⟩ :=
    exists_sepUnivMeasLMP_semipullback hS₀.isSeparableUniversallyMeasurableSpace
      hS₁.isSeparableUniversallyMeasurableSpace hS₂.isSeparableUniversallyMeasurableSpace hh₁ hh₂
  exact ⟨hmeas, (hS₁.prod hS₂).subtype_of_measurableSet hmeas, M₃, hk₁, hk₂, hcomm⟩

/-- Bundled `CoanalyticLMPObj` supported on `cospanPullbackSet h₁.toFun h₂.toFun`. -/
def CoanalyticLMPObj.cospanPullbackObj {L : Type w}
    {M₁ M₀ M₂ : CoanalyticLMPObj.{w, v} L} (h₁ : M₁ ⟶ M₀) (h₂ : M₂ ⟶ M₀)
    (M₃ : LMP L (cospanPullbackSet (ZigzagHom.toFun h₁) (ZigzagHom.toFun h₂))) :
    CoanalyticLMPObj.{w, v} L :=
  ⟨cospanPullbackSet (ZigzagHom.toFun h₁) (ZigzagHom.toFun h₂),
    isCoanalyticMeasurableSpace_cospanPullbackSet M₀.isCoanalytic M₁.isCoanalytic
      M₂.isCoanalytic (ZigzagHom.isZigzag h₁).measurable (ZigzagHom.isZigzag h₂).measurable,
    M₃⟩

lemma CoanalyticLMPObj.cospanPullbackObj_def {L : Type w}
    {M₁ M₀ M₂ : CoanalyticLMPObj.{w, v} L} (h₁ : M₁ ⟶ M₀) (h₂ : M₂ ⟶ M₀)
    (M₃ : LMP L (cospanPullbackSet (ZigzagHom.toFun h₁) (ZigzagHom.toFun h₂))) :
    CoanalyticLMPObj.cospanPullbackObj h₁ h₂ M₃ =
      ⟨cospanPullbackSet (ZigzagHom.toFun h₁) (ZigzagHom.toFun h₂),
        isCoanalyticMeasurableSpace_cospanPullbackSet M₀.isCoanalytic M₁.isCoanalytic
          M₂.isCoanalytic (ZigzagHom.isZigzag h₁).measurable (ZigzagHom.isZigzag h₂).measurable,
        M₃⟩ := rfl

@[simp, grind =] lemma CoanalyticLMPObj.cospanPullbackObj_carrier {L : Type w}
    {M₁ M₀ M₂ : CoanalyticLMPObj.{w, v} L} (h₁ : M₁ ⟶ M₀) (h₂ : M₂ ⟶ M₀)
    (M₃ : LMP L (cospanPullbackSet (ZigzagHom.toFun h₁) (ZigzagHom.toFun h₂))) :
    (CoanalyticLMPObj.cospanPullbackObj h₁ h₂ M₃).carrier =
      cospanPullbackSet (ZigzagHom.toFun h₁) (ZigzagHom.toFun h₂) := rfl

@[simp, grind =] lemma CoanalyticLMPObj.cospanPullbackObj_lmp {L : Type w}
    {M₁ M₀ M₂ : CoanalyticLMPObj.{w, v} L} (h₁ : M₁ ⟶ M₀) (h₂ : M₂ ⟶ M₀)
    (M₃ : LMP L (cospanPullbackSet (ZigzagHom.toFun h₁) (ZigzagHom.toFun h₂))) :
    (CoanalyticLMPObj.cospanPullbackObj h₁ h₂ M₃).lmp = M₃ := rfl

/-- Categorical cospan semipullback theorem for `CoanalyticLMPObj`. -/
theorem exists_cospanPullback_semipullback_coanalyticLMPObj {L : Type w}
    {M₁ M₀ M₂ : CoanalyticLMPObj.{w, v} L} (h₁ : M₁ ⟶ M₀) (h₂ : M₂ ⟶ M₀) :
    MeasurableSet (cospanPullbackSet (ZigzagHom.toFun h₁) (ZigzagHom.toFun h₂)) ∧
      ∃ (M₃ : LMP L (cospanPullbackSet (ZigzagHom.toFun h₁) (ZigzagHom.toFun h₂)))
        (hk₁ : IsZigzagMorphism M₃ M₁.lmp
          (cospanPullbackFst (ZigzagHom.toFun h₁) (ZigzagHom.toFun h₂)))
        (hk₂ : IsZigzagMorphism M₃ M₂.lmp
          (cospanPullbackSnd (ZigzagHom.toFun h₁) (ZigzagHom.toFun h₂))),
        IsSemipullback h₁ h₂
          (ZigzagHom.mk (cospanPullbackFst (ZigzagHom.toFun h₁) (ZigzagHom.toFun h₂)) hk₁ :
            CoanalyticLMPObj.cospanPullbackObj h₁ h₂ M₃ ⟶ M₁)
          (ZigzagHom.mk (cospanPullbackSnd (ZigzagHom.toFun h₁) (ZigzagHom.toFun h₂)) hk₂ :
            CoanalyticLMPObj.cospanPullbackObj h₁ h₂ M₃ ⟶ M₂) := by
  obtain ⟨hmeas, -, M₃, hk₁, hk₂, -⟩ :=
    exists_coanalyticLMP_semipullback M₀.isCoanalytic M₁.isCoanalytic M₂.isCoanalytic
      (ZigzagHom.isZigzag h₁) (ZigzagHom.isZigzag h₂)
  exact ⟨hmeas, M₃, hk₁, hk₂,
    isSemipullback_iff.mpr (ZigzagHom.ext
      (cospanPullback_comm (ZigzagHom.toFun h₁) (ZigzagHom.toFun h₂)))⟩

/-- **Semipullbacks in the category of coanalytic labelled Markov processes**: the category
`CoanalyticLMPObj.{w, v} L` has semipullbacks. -/
theorem hasSemipullbacks_coanalyticLMPObj {L : Type w} :
    HasSemipullbacks (CoanalyticLMPObj.{w, v} L) := by
  rw [hasSemipullbacks_iff]; intro M₁ M₀ M₂ h₁ h₂; rw [hasSemipullback_iff]
  obtain ⟨-, M₃, hk₁, hk₂, hsemi⟩ := exists_cospanPullback_semipullback_coanalyticLMPObj h₁ h₂
  exact ⟨CoanalyticLMPObj.cospanPullbackObj h₁ h₂ M₃,
    ZigzagHom.mk (cospanPullbackFst (ZigzagHom.toFun h₁) (ZigzagHom.toFun h₂)) hk₁,
    ZigzagHom.mk (cospanPullbackSnd (ZigzagHom.toFun h₁) (ZigzagHom.toFun h₂)) hk₂, hsemi⟩

/-- In `CoanalyticLMPObj.{w, v} L`, every cospan yields a connecting span. -/
theorem hasSpan_of_hasCospan_coanalyticLMPObj {L : Type w}
    {M₁ M₂ : CoanalyticLMPObj.{w, v} L} (h : HasCospan M₁ M₂) : HasSpan M₁ M₂ :=
  hasSemipullbacks_coanalyticLMPObj.hasSpan_of_hasCospan h

/-- The span relation `HasSpan` is an equivalence relation on `CoanalyticLMPObj.{w, v} L`. -/
theorem equivalence_hasSpan_coanalyticLMPObj {L : Type w} :
    Equivalence (HasSpan (C := CoanalyticLMPObj.{w, v} L)) :=
  hasSemipullbacks_coanalyticLMPObj.equivalence_hasSpan

/-- Any two coanalytic labelled Markov processes connected by a cospan in
`CoanalyticLMPObj.{w, v} L` are bisimilar, affirmatively answering the question of Sánchez Terraf
(*Inf. Comput.* 209 (2011), 1048–1056). -/
theorem areBisimilar_of_hasCospan_coanalyticLMPObj {L : Type w}
    {M₁ M₂ : CoanalyticLMPObj.{w, v} L} (h : HasCospan M₁ M₂) :
    AreBisimilar M₁.toLMPObj M₂.toLMPObj := by
  rcases hasSpan_of_hasCospan_coanalyticLMPObj h with ⟨P, k₁, k₂, -⟩
  exact (areBisimilar_def _ _).mpr (hasSpan_iff.mpr ⟨P.toLMPObj, k₁, k₂, trivial⟩)

end CoanalyticLMP

/-! ### Analytic measurable spaces and Edalat's corollary -/

section AnalyticLMP

universe u w v v₀ v₁ v₂

/-- A measurable space `S` is an *analytic measurable space* if it is measurably isomorphic to an
analytic subset `A` of a Polish Borel space `P` equipped with the trace of the Borel σ-algebra. -/
def IsAnalyticMeasurableSpace (S : Type v) [MeasurableSpace S] : Prop :=
  ∃ (P : Type v) (_ : TopologicalSpace P) (_ : PolishSpace P)
    (_ : MeasurableSpace P) (_ : BorelSpace P) (A : Set P),
    AnalyticSet A ∧ Nonempty (S ≃ᵐ A)

lemma isAnalyticMeasurableSpace_def (S : Type v) [MeasurableSpace S] :
    IsAnalyticMeasurableSpace S ↔
      ∃ (P : Type v) (_ : TopologicalSpace P) (_ : PolishSpace P)
        (_ : MeasurableSpace P) (_ : BorelSpace P) (A : Set P),
        AnalyticSet A ∧ Nonempty (S ≃ᵐ A) := Iff.rfl

@[simp, grind =]
theorem isAnalyticMeasurableSpace_iff {S : Type v} [MeasurableSpace S] :
    IsAnalyticMeasurableSpace S ↔
      ∃ (P : Type v) (_ : TopologicalSpace P) (_ : PolishSpace P)
        (_ : MeasurableSpace P) (_ : BorelSpace P) (A : Set P),
        AnalyticSet A ∧ Nonempty (S ≃ᵐ A) := Iff.rfl

/-- Universe-polymorphic constructor for `IsAnalyticMeasurableSpace`: if `S : Type v` is
measurably isomorphic to an analytic subset `A` of a Polish Borel space `P : Type u` in any
universe `u`, then `S` is an analytic measurable space. -/
theorem IsAnalyticMeasurableSpace.of_polish_analyticSet {S : Type v} [MeasurableSpace S]
    {P : Type u} [TopologicalSpace P] [PolishSpace P] [MeasurableSpace P] [BorelSpace P]
    {A : Set P} (hA : AnalyticSet A) (e : S ≃ᵐ A) : IsAnalyticMeasurableSpace S := by
  obtain ⟨P', tP', hPol', ⟨h⟩⟩ := exists_polishSpace_homeomorph_type.{u, v} P
  let _ := tP'; let _ := hPol'
  let mP' : MeasurableSpace P' := borel P'
  have hBor' : BorelSpace P' := ⟨rfl⟩
  let eP : P ≃ᵐ P' := h.toMeasurableEquiv
  exact ⟨P', tP', hPol', mP', hBor', eP.symm ⁻¹' A, hA.preimage h.symm.continuous,
    ⟨e.trans (measurableEquivSubtypeImage eP A)⟩⟩

/-- Every Polish Borel space is an analytic measurable space. -/
theorem IsAnalyticMeasurableSpace.of_polishSpace
    (P : Type v) [TopologicalSpace P] [PolishSpace P] [MeasurableSpace P] [BorelSpace P] :
    IsAnalyticMeasurableSpace P :=
  ⟨P, inferInstance, inferInstance, inferInstance, inferInstance, Set.univ,
    isClosed_univ.analyticSet, ⟨(MeasurableEquiv.Set.univ P).symm⟩⟩

/-- Analytic measurable spaces are invariant under measurable isomorphism across universes. -/
theorem IsAnalyticMeasurableSpace.of_measurableEquiv
    {S : Type u} {S' : Type v} [MeasurableSpace S] [MeasurableSpace S']
    (hS : IsAnalyticMeasurableSpace S) (e : S' ≃ᵐ S) : IsAnalyticMeasurableSpace S' := by
  rcases hS with ⟨P, tP, hPol, mP, hBor, A, hA, ⟨eSA⟩⟩
  let _ := tP; let _ := hPol; let _ := mP; let _ := hBor
  exact IsAnalyticMeasurableSpace.of_polish_analyticSet hA (e.trans eSA)

/-- Every analytic measurable space is a separable universally measurable space. -/
theorem IsAnalyticMeasurableSpace.isSeparableUniversallyMeasurableSpace
    {S : Type v} [MeasurableSpace S] (hS : IsAnalyticMeasurableSpace S) :
    IsSeparableUniversallyMeasurableSpace S := by
  rcases hS with ⟨P, tP, hPol, mP, hBor, A, hA, ⟨eSA⟩⟩
  let _ := tP; let _ := hPol; let _ := mP; let _ := hBor
  exact ⟨P, tP, hPol, mP, hBor, A, hA.universallyMeasurableSet, ⟨eSA⟩⟩

/-- Binary products of analytic measurable spaces are analytic measurable spaces. -/
theorem IsAnalyticMeasurableSpace.prod
    {S₁ : Type v₁} {S₂ : Type v₂} [MeasurableSpace S₁] [MeasurableSpace S₂]
    (hS₁ : IsAnalyticMeasurableSpace S₁) (hS₂ : IsAnalyticMeasurableSpace S₂) :
    IsAnalyticMeasurableSpace (S₁ × S₂) := by
  rcases hS₁ with ⟨P₁, tP₁, hPol₁, mP₁, hBor₁, A₁, hA₁, ⟨e₁⟩⟩
  rcases hS₂ with ⟨P₂, tP₂, hPol₂, mP₂, hBor₂, A₂, hA₂, ⟨e₂⟩⟩
  let _ := tP₁; let _ := hPol₁; let _ := mP₁; let _ := hBor₁
  let _ := tP₂; let _ := hPol₂; let _ := mP₂; let _ := hBor₂
  exact IsAnalyticMeasurableSpace.of_polish_analyticSet (hA₁.prod hA₂)
    ((e₁.prodCongr e₂).trans (measurableEquivSubtypeProd A₁ A₂))

/-- Every measurable subset `E` of an analytic measurable space `S` is analytic. -/
theorem IsAnalyticMeasurableSpace.subtype_of_measurableSet
    {S : Type v} [MeasurableSpace S] (hS : IsAnalyticMeasurableSpace S)
    {E : Set S} (hE : MeasurableSet E) : IsAnalyticMeasurableSpace E := by
  rcases hS with ⟨P, tP, hPol, mP, hBor, A, hA, ⟨e⟩⟩
  let _ := tP; let _ := hPol; let _ := mP; let _ := hBor
  obtain ⟨B, hB_meas, hEquiv⟩ := exists_measurableSet_inter_equiv e hE
  exact ⟨P, tP, hPol, mP, hBor, A ∩ B, hA.inter_measurableSet hB_meas, hEquiv⟩

/-- The cospan pullback `cospanPullbackSet h₁ h₂` of measurable maps between analytic measurable
spaces is an analytic measurable space. -/
theorem isAnalyticMeasurableSpace_cospanPullbackSet
    {S₁ : Type v₁} {S₀ : Type v₀} {S₂ : Type v₂}
    [MeasurableSpace S₁] [MeasurableSpace S₀] [MeasurableSpace S₂]
    (hS₀ : IsAnalyticMeasurableSpace S₀) (hS₁ : IsAnalyticMeasurableSpace S₁)
    (hS₂ : IsAnalyticMeasurableSpace S₂) {h₁ : S₁ → S₀} {h₂ : S₂ → S₀}
    (hh₁ : Measurable h₁) (hh₂ : Measurable h₂) :
    IsAnalyticMeasurableSpace (cospanPullbackSet h₁ h₂) :=
  (hS₁.prod hS₂).subtype_of_measurableSet
    (measurableSet_cospanPullbackSet_of_isSeparableUniversallyMeasurableSpace
      hS₀.isSeparableUniversallyMeasurableSpace hh₁ hh₂)

/-- An object of the category of labelled Markov processes with label type `L` over analytic
measurable state spaces. -/
structure AnalyticLMPObj (L : Type w) : Type (max w (v + 1)) where
  /-- The underlying state space. -/
  carrier : Type v
  /-- The σ-algebra on `carrier`. -/
  [measurableSpace : MeasurableSpace carrier]
  /-- Proof that `carrier` is an analytic measurable space. -/
  isAnalytic : IsAnalyticMeasurableSpace carrier
  /-- The labelled Markov process structure on `carrier`. -/
  lmp : LMP L carrier

instance instMeasurableSpaceAnalyticLMPObj {L : Type w} (M : AnalyticLMPObj.{w, v} L) :
    MeasurableSpace M.carrier :=
  M.measurableSpace

/-- Forgetful conversion from `AnalyticLMPObj L` to `SepUnivMeasLMPObj L`. -/
def AnalyticLMPObj.toSepUnivMeasLMPObj {L : Type w}
    (M : AnalyticLMPObj.{w, v} L) : SepUnivMeasLMPObj.{w, v} L :=
  ⟨M.carrier, (by exact M.isAnalytic.isSeparableUniversallyMeasurableSpace), M.lmp⟩

/-- Forgetful conversion from `AnalyticLMPObj L` to `LMPObj L`. -/
def AnalyticLMPObj.toLMPObj {L : Type w} (M : AnalyticLMPObj.{w, v} L) : LMPObj.{w, v} L :=
  ⟨M.carrier, M.lmp⟩

lemma AnalyticLMPObj.toLMPObj_def {L : Type w} (M : AnalyticLMPObj.{w, v} L) :
    M.toLMPObj = ⟨M.carrier, M.lmp⟩ := rfl

@[simp, grind =] lemma AnalyticLMPObj.toLMPObj_carrier {L : Type w}
    (M : AnalyticLMPObj.{w, v} L) : M.toLMPObj.carrier = M.carrier := rfl

@[simp, grind =] lemma AnalyticLMPObj.toLMPObj_lmp {L : Type w}
    (M : AnalyticLMPObj.{w, v} L) : M.toLMPObj.lmp = M.lmp := rfl

/-- Category structure on `AnalyticLMPObj L` with `ZigzagHom` morphisms. -/
instance instCategoryAnalyticLMPObj (L : Type w) :
    Category.{v} (AnalyticLMPObj.{w, v} L) where
  Hom M M' := ZigzagHom M.toLMPObj M'.toLMPObj
  id M := ⟨_root_.id, IsZigzagMorphism.id M.lmp⟩
  comp f g := ⟨g.toFun ∘ f.toFun, g.isZigzag.comp f.isZigzag⟩

@[simp] lemma AnalyticLMPObj.id_toFun {L : Type w} (M : AnalyticLMPObj.{w, v} L) :
    ZigzagHom.toFun (𝟙 M : M ⟶ M) = _root_.id := rfl

@[simp] lemma AnalyticLMPObj.comp_toFun {L : Type w}
    {M₁ M₂ M₃ : AnalyticLMPObj.{w, v} L} (f : M₁ ⟶ M₂) (g : M₂ ⟶ M₃) :
    ZigzagHom.toFun (f ≫ g) = ZigzagHom.toFun g ∘ ZigzagHom.toFun f := rfl

/-- **Edalat's semipullback theorem for labelled Markov processes over analytic measurable spaces**:
every cospan of zigzag morphisms between labelled Markov processes over analytic measurable spaces
admits a semipullback on `cospanPullbackSet h₁ h₂`, which is a measurable subset of `S₁ × S₂` and
an analytic measurable space. -/
theorem exists_analyticLMP_semipullback
    {L : Type w} {S₀ : Type v₀} {S₁ : Type v₁} {S₂ : Type v₂}
    [MeasurableSpace S₀] [MeasurableSpace S₁] [MeasurableSpace S₂]
    (hS₀ : IsAnalyticMeasurableSpace S₀) (hS₁ : IsAnalyticMeasurableSpace S₁)
    (hS₂ : IsAnalyticMeasurableSpace S₂)
    {M₀ : LMP L S₀} {M₁ : LMP L S₁} {M₂ : LMP L S₂} {h₁ : S₁ → S₀} {h₂ : S₂ → S₀}
    (hh₁ : IsZigzagMorphism M₁ M₀ h₁) (hh₂ : IsZigzagMorphism M₂ M₀ h₂) :
    MeasurableSet (cospanPullbackSet h₁ h₂) ∧
      IsAnalyticMeasurableSpace (cospanPullbackSet h₁ h₂) ∧
      ∃ M₃ : LMP L (cospanPullbackSet h₁ h₂),
        IsZigzagMorphism M₃ M₁ (cospanPullbackFst h₁ h₂) ∧
        IsZigzagMorphism M₃ M₂ (cospanPullbackSnd h₁ h₂) ∧
        h₁ ∘ cospanPullbackFst h₁ h₂ = h₂ ∘ cospanPullbackSnd h₁ h₂ := by
  obtain ⟨hmeas, -, M₃, hk₁, hk₂, hcomm⟩ :=
    exists_sepUnivMeasLMP_semipullback hS₀.isSeparableUniversallyMeasurableSpace
      hS₁.isSeparableUniversallyMeasurableSpace hS₂.isSeparableUniversallyMeasurableSpace hh₁ hh₂
  exact ⟨hmeas, (hS₁.prod hS₂).subtype_of_measurableSet hmeas, M₃, hk₁, hk₂, hcomm⟩

/-- Bundled `AnalyticLMPObj` supported on `cospanPullbackSet h₁.toFun h₂.toFun`. -/
def AnalyticLMPObj.cospanPullbackObj {L : Type w}
    {M₁ M₀ M₂ : AnalyticLMPObj.{w, v} L} (h₁ : M₁ ⟶ M₀) (h₂ : M₂ ⟶ M₀)
    (M₃ : LMP L (cospanPullbackSet (ZigzagHom.toFun h₁) (ZigzagHom.toFun h₂))) :
    AnalyticLMPObj.{w, v} L :=
  ⟨cospanPullbackSet (ZigzagHom.toFun h₁) (ZigzagHom.toFun h₂),
    isAnalyticMeasurableSpace_cospanPullbackSet M₀.isAnalytic M₁.isAnalytic M₂.isAnalytic
      (ZigzagHom.isZigzag h₁).measurable (ZigzagHom.isZigzag h₂).measurable,
    M₃⟩

lemma AnalyticLMPObj.cospanPullbackObj_def {L : Type w}
    {M₁ M₀ M₂ : AnalyticLMPObj.{w, v} L} (h₁ : M₁ ⟶ M₀) (h₂ : M₂ ⟶ M₀)
    (M₃ : LMP L (cospanPullbackSet (ZigzagHom.toFun h₁) (ZigzagHom.toFun h₂))) :
    AnalyticLMPObj.cospanPullbackObj h₁ h₂ M₃ =
      ⟨cospanPullbackSet (ZigzagHom.toFun h₁) (ZigzagHom.toFun h₂),
        isAnalyticMeasurableSpace_cospanPullbackSet M₀.isAnalytic M₁.isAnalytic M₂.isAnalytic
          (ZigzagHom.isZigzag h₁).measurable (ZigzagHom.isZigzag h₂).measurable,
        M₃⟩ := rfl

@[simp, grind =] lemma AnalyticLMPObj.cospanPullbackObj_carrier {L : Type w}
    {M₁ M₀ M₂ : AnalyticLMPObj.{w, v} L} (h₁ : M₁ ⟶ M₀) (h₂ : M₂ ⟶ M₀)
    (M₃ : LMP L (cospanPullbackSet (ZigzagHom.toFun h₁) (ZigzagHom.toFun h₂))) :
    (AnalyticLMPObj.cospanPullbackObj h₁ h₂ M₃).carrier =
      cospanPullbackSet (ZigzagHom.toFun h₁) (ZigzagHom.toFun h₂) := rfl

@[simp, grind =] lemma AnalyticLMPObj.cospanPullbackObj_lmp {L : Type w}
    {M₁ M₀ M₂ : AnalyticLMPObj.{w, v} L} (h₁ : M₁ ⟶ M₀) (h₂ : M₂ ⟶ M₀)
    (M₃ : LMP L (cospanPullbackSet (ZigzagHom.toFun h₁) (ZigzagHom.toFun h₂))) :
    (AnalyticLMPObj.cospanPullbackObj h₁ h₂ M₃).lmp = M₃ := rfl

/-- Categorical cospan semipullback theorem for `AnalyticLMPObj`. -/
theorem exists_cospanPullback_semipullback_analyticLMPObj {L : Type w}
    {M₁ M₀ M₂ : AnalyticLMPObj.{w, v} L} (h₁ : M₁ ⟶ M₀) (h₂ : M₂ ⟶ M₀) :
    MeasurableSet (cospanPullbackSet (ZigzagHom.toFun h₁) (ZigzagHom.toFun h₂)) ∧
      ∃ (M₃ : LMP L (cospanPullbackSet (ZigzagHom.toFun h₁) (ZigzagHom.toFun h₂)))
        (hk₁ : IsZigzagMorphism M₃ M₁.lmp
          (cospanPullbackFst (ZigzagHom.toFun h₁) (ZigzagHom.toFun h₂)))
        (hk₂ : IsZigzagMorphism M₃ M₂.lmp
          (cospanPullbackSnd (ZigzagHom.toFun h₁) (ZigzagHom.toFun h₂))),
        IsSemipullback h₁ h₂
          (ZigzagHom.mk (cospanPullbackFst (ZigzagHom.toFun h₁) (ZigzagHom.toFun h₂)) hk₁ :
            AnalyticLMPObj.cospanPullbackObj h₁ h₂ M₃ ⟶ M₁)
          (ZigzagHom.mk (cospanPullbackSnd (ZigzagHom.toFun h₁) (ZigzagHom.toFun h₂)) hk₂ :
            AnalyticLMPObj.cospanPullbackObj h₁ h₂ M₃ ⟶ M₂) := by
  obtain ⟨hmeas, -, M₃, hk₁, hk₂, -⟩ :=
    exists_analyticLMP_semipullback M₀.isAnalytic M₁.isAnalytic M₂.isAnalytic
      (ZigzagHom.isZigzag h₁) (ZigzagHom.isZigzag h₂)
  exact ⟨hmeas, M₃, hk₁, hk₂, isSemipullback_iff.mpr
    (ZigzagHom.ext (cospanPullback_comm (ZigzagHom.toFun h₁) (ZigzagHom.toFun h₂)))⟩

/-- **Edalat's corollary**: the category `AnalyticLMPObj.{w, v} L` has semipullbacks. -/
theorem hasSemipullbacks_analyticLMPObj {L : Type w} :
    HasSemipullbacks (AnalyticLMPObj.{w, v} L) := by
  rw [hasSemipullbacks_iff]; intro M₁ M₀ M₂ h₁ h₂; rw [hasSemipullback_iff]
  obtain ⟨-, M₃, hk₁, hk₂, hsemi⟩ := exists_cospanPullback_semipullback_analyticLMPObj h₁ h₂
  exact ⟨AnalyticLMPObj.cospanPullbackObj h₁ h₂ M₃,
    ZigzagHom.mk (cospanPullbackFst (ZigzagHom.toFun h₁) (ZigzagHom.toFun h₂)) hk₁,
    ZigzagHom.mk (cospanPullbackSnd (ZigzagHom.toFun h₁) (ZigzagHom.toFun h₂)) hk₂, hsemi⟩

/-- In `AnalyticLMPObj.{w, v} L`, every cospan yields a connecting span. -/
theorem hasSpan_of_hasCospan_analyticLMPObj {L : Type w}
    {M₁ M₂ : AnalyticLMPObj.{w, v} L} (h : HasCospan M₁ M₂) : HasSpan M₁ M₂ :=
  hasSemipullbacks_analyticLMPObj.hasSpan_of_hasCospan h

/-- The span relation `HasSpan` is an equivalence relation on `AnalyticLMPObj.{w, v} L`. -/
theorem equivalence_hasSpan_analyticLMPObj {L : Type w} :
    Equivalence (HasSpan (C := AnalyticLMPObj.{w, v} L)) :=
  hasSemipullbacks_analyticLMPObj.equivalence_hasSpan

/-- Objects of `AnalyticLMPObj.{w, v} L` connected by a cospan are bisimilar. -/
theorem areBisimilar_of_hasCospan_analyticLMPObj {L : Type w}
    {M₁ M₂ : AnalyticLMPObj.{w, v} L} (h : HasCospan M₁ M₂) :
    AreBisimilar M₁.toLMPObj M₂.toLMPObj := by
  rcases hasSpan_of_hasCospan_analyticLMPObj h with ⟨P, k₁, k₂, -⟩
  exact (areBisimilar_def _ _).mpr (hasSpan_iff.mpr ⟨P.toLMPObj, k₁, k₂, trivial⟩)

end AnalyticLMP

/-! ### Diffuse continuous-state non-vacuity witness on `[0, 1]` -/

section DiffuseUnitIntervalWitness

/-- Uniform Lebesgue probability measure on `[0, 1] ⊆ ℝ`. -/
private def unitIntervalLebesgue : Measure (Set.Icc (0 : ℝ) 1) :=
  (volume : Measure ℝ).comap Subtype.val

private lemma measurableEmbedding_unitIntervalVal :
    MeasurableEmbedding (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) :=
  MeasurableEmbedding.subtype_coe isClosed_Icc.measurableSet

private instance instIsProbabilityMeasureUnitIntervalLebesgue :
    IsProbabilityMeasure unitIntervalLebesgue := ⟨by
  rw [unitIntervalLebesgue, measurableEmbedding_unitIntervalVal.comap_apply,
    image_univ, Subtype.range_coe, Real.volume_Icc]; norm_num⟩

private lemma unitIntervalLebesgue_singleton (x : Set.Icc (0 : ℝ) 1) :
    unitIntervalLebesgue {x} = 0 := by
  rw [unitIntervalLebesgue, measurableEmbedding_unitIntervalVal.comap_apply, image_singleton,
    Real.volume_singleton]

private def boolUniform : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

private instance instIsProbabilityMeasureBoolUniform : IsProbabilityMeasure boolUniform := ⟨by
  simp only [boolUniform, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, mul_one]
  exact ENNReal.add_halves 1⟩

private def fin3Uniform : Measure (Fin 3) :=
  (1 / 3 : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1 + Measure.dirac 2)

private instance instIsProbabilityMeasureFin3Uniform : IsProbabilityMeasure fin3Uniform := ⟨by
  simp only [fin3Uniform, smul_apply, add_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply]
  rw [show (1 : ℝ≥0∞) + 1 + 1 = 3 by norm_num]
  exact ENNReal.div_mul_cancel (by norm_num) (by norm_num)⟩

private def witnessWeight (a : Bool) : ℝ≥0∞ := if a then 1 / 4 else 1 / 2

private lemma witnessWeight_le_one (a : Bool) : witnessWeight a ≤ 1 := by
  cases a <;> norm_num [witnessWeight]

/-- Explicit diffuse continuous-state non-vacuity witness on uncountable state spaces
`S₀ = Set.Icc (0 : ℝ) 1`, `S₁ = Set.Icc (0 : ℝ) 1 × Bool`, and `S₂ = Set.Icc (0 : ℝ) 1 × Fin 3`:
there exist non-atomic strict subprobability labelled Markov processes `M₀, M₁, M₂` (with label
type `Bool`, fiberwise masses `1 / 2` and `1 / 4`, and zero singleton measures) for which the
non-injective surjective projections `Prod.fst : S₁ → S₀` and `Prod.fst : S₂ → S₀` form a cospan of
zigzag morphisms simultaneously satisfying the Radon separable metric, separable universally
measurable, coanalytic, and analytic semipullback theorems, yielding a non-atomic strict
subprobability semipullback `M₃` on `cospanPullbackSet Prod.fst Prod.fst` and establishing
bisimilarity of `M₁` and `M₂`. -/
theorem exists_diffuse_unitInterval_lmp_semipullback :
    let S₀ := Set.Icc (0 : ℝ) 1
    let S₁ := Set.Icc (0 : ℝ) 1 × Bool
    let S₂ := Set.Icc (0 : ℝ) 1 × Fin 3
    let h₁ : S₁ → S₀ := Prod.fst
    let h₂ : S₂ → S₀ := Prod.fst
    ¬ Function.Injective h₁ ∧ ¬ Function.Injective h₂ ∧
    IsAnalyticMeasurableSpace S₀ ∧ IsAnalyticMeasurableSpace S₁ ∧ IsAnalyticMeasurableSpace S₂ ∧
    IsCoanalyticMeasurableSpace S₀ ∧ IsCoanalyticMeasurableSpace S₁ ∧
    IsCoanalyticMeasurableSpace S₂ ∧
    IsSeparableUniversallyMeasurableSpace S₀ ∧ IsSeparableUniversallyMeasurableSpace S₁ ∧
    IsSeparableUniversallyMeasurableSpace S₂ ∧
    ∃ (ms₁ : MetricSpace S₁) (ms₂ : MetricSpace S₂)
      (M₀ : LMP Bool S₀) (M₁ : LMP Bool S₁) (M₂ : LMP Bool S₂)
      (M₃ : LMP Bool (cospanPullbackSet h₁ h₂)),
      ms₁.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace S₁) ∧
      ms₂.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace S₂) ∧
      @SeparableSpace S₁ ms₁.toUniformSpace.toTopologicalSpace ∧
      @SeparableSpace S₂ ms₂.toUniformSpace.toTopologicalSpace ∧
      @BorelSpace S₁ ms₁.toUniformSpace.toTopologicalSpace inferInstance ∧
      @BorelSpace S₂ ms₂.toUniformSpace.toTopologicalSpace inferInstance ∧
      (∀ a : Bool, IsRadonKernel (M₀.τ a)) ∧
      (∀ a : Bool, @IsRadonKernel S₁ S₁ _ ms₁.toUniformSpace.toTopologicalSpace _ (M₁.τ a)) ∧
      (∀ a : Bool, @IsRadonKernel S₂ S₂ _ ms₂.toUniformSpace.toTopologicalSpace _ (M₂.τ a)) ∧
      (∀ (a : Bool) (x y : S₀), M₀.τ a x {y} = 0) ∧
      (∀ (a : Bool) (x y : S₁), M₁.τ a x {y} = 0) ∧
      (∀ (a : Bool) (x y : S₂), M₂.τ a x {y} = 0) ∧
      (∀ x : S₀, M₀.τ false x Set.univ = 1 / 2 ∧ M₀.τ true x Set.univ = 1 / 4) ∧
      IsZigzagMorphism M₁ M₀ h₁ ∧ IsZigzagMorphism M₂ M₀ h₂ ∧
      IsZigzagMorphism M₃ M₁ (cospanPullbackFst h₁ h₂) ∧
      IsZigzagMorphism M₃ M₂ (cospanPullbackSnd h₁ h₂) ∧
      (∀ (a : Bool) (p q : cospanPullbackSet h₁ h₂), M₃.τ a p {q} = 0) ∧
      (∀ p : cospanPullbackSet h₁ h₂,
        M₃.τ false p Set.univ = 1 / 2 ∧ M₃.τ true p Set.univ = 1 / 4) ∧
      AreBisimilar ⟨S₁, M₁⟩ ⟨S₂, M₂⟩ := by
  intro S₀ S₁ S₂ h₁ h₂
  let x₀ : S₀ := ⟨0, le_rfl, zero_le_one⟩
  have hnot_inj₁ : ¬ Function.Injective h₁ := fun hinj ↦
    Bool.false_ne_true (congr_arg Prod.snd (hinj rfl : ((x₀, false) : S₁) = (x₀, true)))
  have hnot_inj₂ : ¬ Function.Injective h₂ := fun hinj ↦
    Fin.zero_ne_one (congr_arg Prod.snd (hinj rfl : ((x₀, (0 : Fin 3)) : S₂) = (x₀, 1)))
  have hPol₀ : PolishSpace S₀ := isClosed_Icc.polishSpace
  have hAna₀ : IsAnalyticMeasurableSpace S₀ := IsAnalyticMeasurableSpace.of_polishSpace S₀
  have hAna₁ : IsAnalyticMeasurableSpace S₁ := IsAnalyticMeasurableSpace.of_polishSpace S₁
  have hAna₂ : IsAnalyticMeasurableSpace S₂ := IsAnalyticMeasurableSpace.of_polishSpace S₂
  have hCoan₀ : IsCoanalyticMeasurableSpace S₀ := IsCoanalyticMeasurableSpace.of_polishSpace S₀
  have hCoan₁ : IsCoanalyticMeasurableSpace S₁ := IsCoanalyticMeasurableSpace.of_polishSpace S₁
  have hCoan₂ : IsCoanalyticMeasurableSpace S₂ := IsCoanalyticMeasurableSpace.of_polishSpace S₂
  let _ : MetricSpace Bool := TopologicalSpace.metrizableSpaceMetric Bool
  let _ : MetricSpace (Fin 3) := TopologicalSpace.metrizableSpaceMetric (Fin 3)
  let ms₁ : MetricSpace S₁ := inferInstance
  let ms₂ : MetricSpace S₂ := inferInstance
  let μ₀ : Measure S₀ := unitIntervalLebesgue
  let μ₁ : Measure S₁ := μ₀.prod boolUniform
  let μ₂ : Measure S₂ := μ₀.prod fin3Uniform
  let M₀ : LMP Bool S₀ := ⟨fun a ↦ Kernel.const S₀ (witnessWeight a • μ₀),
    fun a ↦ isSubprobabilityKernel_iff.mpr fun _ ↦ by simp [μ₀, witnessWeight_le_one a]⟩
  let M₁ : LMP Bool S₁ := ⟨fun a ↦ Kernel.const S₁ (witnessWeight a • μ₁),
    fun a ↦ isSubprobabilityKernel_iff.mpr fun _ ↦ by simp [μ₁, witnessWeight_le_one a]⟩
  let M₂ : LMP Bool S₂ := ⟨fun a ↦ Kernel.const S₂ (witnessWeight a • μ₂),
    fun a ↦ isSubprobabilityKernel_iff.mpr fun _ ↦ by simp [μ₂, witnessWeight_le_one a]⟩
  have hM₀_rad : ∀ a : Bool, IsRadonKernel (M₀.τ a) := fun a ↦ isRadonKernel_iff.mpr
    ⟨inferInstance, fun x ↦ have := (M₀.isSubprob a).isFiniteMeasure x
      ⟨inferInstance, inferInstance, inferInstance⟩⟩
  have hM₁_rad : ∀ a : Bool, IsRadonKernel (M₁.τ a) := fun a ↦ isRadonKernel_iff.mpr
    ⟨inferInstance, fun x ↦ have := (M₁.isSubprob a).isFiniteMeasure x
      ⟨inferInstance, inferInstance, inferInstance⟩⟩
  have hM₂_rad : ∀ a : Bool, IsRadonKernel (M₂.τ a) := fun a ↦ isRadonKernel_iff.mpr
    ⟨inferInstance, fun x ↦ have := (M₂.isSubprob a).isFiniteMeasure x
      ⟨inferInstance, inferInstance, inferInstance⟩⟩
  have hM₀_atom : ∀ (a : Bool) (x y : S₀), M₀.τ a x {y} = 0 := fun a _ y ↦ by
    change (witnessWeight a • μ₀) {y} = 0
    rw [smul_apply, unitIntervalLebesgue_singleton, smul_zero]
  have hM₁_atom : ∀ (a : Bool) (x y : S₁), M₁.τ a x {y} = 0 := fun a _ ⟨y, b⟩ ↦ by
    change (witnessWeight a • μ₁) {(y, b)} = 0
    rw [← singleton_prod_singleton, smul_apply, Measure.prod_prod,
      unitIntervalLebesgue_singleton, zero_mul, smul_zero]
  have hM₂_atom : ∀ (a : Bool) (x y : S₂), M₂.τ a x {y} = 0 := fun a _ ⟨y, i⟩ ↦ by
    change (witnessWeight a • μ₂) {(y, i)} = 0
    rw [← singleton_prod_singleton, smul_apply, Measure.prod_prod,
      unitIntervalLebesgue_singleton, zero_mul, smul_zero]
  have hh₁_zig : IsZigzagMorphism M₁ M₀ h₁ := isZigzagMorphism_iff.mpr
    ⟨measurable_fst, fun y ↦ ⟨(y, false), rfl⟩, fun a _ Q _ ↦ by
      change (witnessWeight a • μ₁) (Prod.fst ⁻¹' Q) = (witnessWeight a • μ₀) Q
      rw [← prod_univ, smul_apply, smul_apply, Measure.prod_prod, measure_univ, mul_one]⟩
  have hh₂_zig : IsZigzagMorphism M₂ M₀ h₂ := isZigzagMorphism_iff.mpr
    ⟨measurable_fst, fun y ↦ ⟨(y, 0), rfl⟩, fun a _ Q _ ↦ by
      change (witnessWeight a • μ₂) (Prod.fst ⁻¹' Q) = (witnessWeight a • μ₀) Q
      rw [← prod_univ, smul_apply, smul_apply, Measure.prod_prod, measure_univ, mul_one]⟩
  have hcospan : HasCospan (⟨S₁, hCoan₁, M₁⟩ : CoanalyticLMPObj Bool) ⟨S₂, hCoan₂, M₂⟩ :=
    ⟨⟨S₀, hCoan₀, M₀⟩, ZigzagHom.mk h₁ hh₁_zig, ZigzagHom.mk h₂ hh₂_zig, trivial⟩
  have hbisim : AreBisimilar ⟨S₁, M₁⟩ ⟨S₂, M₂⟩ :=
    areBisimilar_of_hasCospan_coanalyticLMPObj hcospan
  obtain ⟨-, M₃, -, hk₁, hk₂, -⟩ :=
    exists_radonSepMetricLMP_semipullback hM₀_rad hM₁_rad hM₂_rad hh₁_zig hh₂_zig
  have hM₃_atom : ∀ (a : Bool) (p q : cospanPullbackSet h₁ h₂), M₃.τ a p {q} = 0 :=
    fun a p q ↦ by
      have hsub : ({q} : Set (cospanPullbackSet h₁ h₂)) ⊆
          cospanPullbackFst h₁ h₂ ⁻¹' {cospanPullbackFst h₁ h₂ q} := fun r hr ↦ by
        rw [mem_singleton_iff.mp hr]; exact mem_singleton _
      rw [← nonpos_iff_eq_zero]
      calc M₃.τ a p {q}
          ≤ M₃.τ a p (cospanPullbackFst h₁ h₂ ⁻¹' {cospanPullbackFst h₁ h₂ q}) :=
            measure_mono hsub
        _ = M₁.τ a (cospanPullbackFst h₁ h₂ p) {cospanPullbackFst h₁ h₂ q} :=
            hk₁.measure_preimage a p _ (MeasurableSet.singleton _)
        _ = 0 := hM₁_atom a _ _
  have hM₃_mass : ∀ p : cospanPullbackSet h₁ h₂,
      M₃.τ false p Set.univ = 1 / 2 ∧ M₃.τ true p Set.univ = 1 / 4 := fun p ↦ by
    have huniv : ∀ a : Bool, M₃.τ a p Set.univ = M₁.τ a (cospanPullbackFst h₁ h₂ p) Set.univ :=
      fun a ↦ by simpa using hk₁.measure_preimage a p Set.univ MeasurableSet.univ
    rw [huniv false, huniv true]; simp [M₁, μ₁, witnessWeight]
  exact ⟨hnot_inj₁, hnot_inj₂, hAna₀, hAna₁, hAna₂, hCoan₀, hCoan₁, hCoan₂,
    hCoan₀.isSeparableUniversallyMeasurableSpace, hCoan₁.isSeparableUniversallyMeasurableSpace,
    hCoan₂.isSeparableUniversallyMeasurableSpace, ms₁, ms₂, M₀, M₁, M₂, M₃,
    rfl, rfl, inferInstance, inferInstance, inferInstance, inferInstance,
    hM₀_rad, hM₁_rad, hM₂_rad, hM₀_atom, hM₁_atom, hM₂_atom,
    fun x ↦ by simp [M₀, μ₀, witnessWeight],
    hh₁_zig, hh₂_zig, hk₁, hk₂, hM₃_atom, hM₃_mass, hbisim⟩

end DiffuseUnitIntervalWitness

end Papers.arxiv_1706_02801
