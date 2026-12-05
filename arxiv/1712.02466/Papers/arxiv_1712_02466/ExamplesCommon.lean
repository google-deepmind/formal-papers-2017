module

public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_1712_02466.Defs

import Mathlib.Logic.Equiv.Fintype
import Papers.arxiv_1712_02466.CapacityConverse

/-!
# Common MDS Generators and Permutation-Query Framework for Examples

Explicit $[3, 2]$ and $[5, 2]$ MDS generator matrices over $\mathbb{F}_2$ and $\mathbb{F}_5$,
$2 \times 2$ Cramer decoding helpers, and the permutation-query `PermQueryTable` framework used to
instantiate and verify the explicit coded PIR schemes in `Section 5.1` and boundary-case
counterexamples.

## Main declarations

- `example32MDSGenerator`, `isMDSGeneratorMatrix_example32`: explicit $[3, 2]$ MDS generator
  matrix over $\mathbb{F}_2$.
- `example52MDSGenerator`, `isMDSGeneratorMatrix_example52`: explicit $[5, 2]$ MDS generator
  matrix over $\mathbb{F}_5$.
- `dotCol`, `dotCol_add`, `mdsDecodeTwo`, `mdsDecodeTwo_eq`, `mdsDecodeTwo_sub_eq`,
  `reconstructCols`, `reconstructCols_eq`: $2 \times 2$ MDS decoding and permuted column
  reconstruction helpers.
- `condEntropyBaseQ_comp_injective_left`, `uniform_map_linearMap`,
  `condEntropyBaseQ_of_fiber_uniform`: finite linear entropy helpers.
- `codedBlock`, `permQueryMat`, `permQueryLin`, `permQueryMat_mul_eq`, `permQueryMat_mul_dotCol`,
  `permQueryLin_apply_zero`, `PermQueryTable`, `PermQueryTable.toLinearCodedPIRScheme`,
  `PermQueryTable.entropyBaseQ_A_eq`, `PermQueryTable.downloadSize_eq`,
  `PermQueryTable.condEntropyBaseQ_A_empty_eq_of_surjective`, `PermQueryTable.accessNumber_eq`,
  `decode_via_colPerm`: permutation-query linear coded PIR construction framework.

## Source correspondence

In `SCIS_coded_Scheme.tex` (`arXiv:1712.02466v1`):
- Section 5.1: infrastructure for `Example 1` (Figure 1), `Example 2` (Figure 2), and
  `Example 3` (Figure 3).
-/

public section

open scoped BigOperators ENNReal Matrix Papers.arxiv_1712_02466
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_1712_02466

/-- Scoped primality witness for `5`, supplying `Field (ZMod 5)` in examples. -/
scoped instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Scoped discrete measurable space instance on finite permutations. -/
scoped instance instMeasurableSpacePerm (n : ℕ) : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤

/-- Scoped measurable singleton class on finite permutations. -/
scoped instance instMeasurableSingletonClassPerm (n : ℕ) :
    MeasurableSingletonClass (Equiv.Perm (Fin n)) :=
  ⟨fun _ ↦ trivial⟩

/-! ### Explicit MDS generator matrices and $2 \times 2$ MDS decoding -/

section MDSGenerators

private lemma isMDSGeneratorMatrix_fin_two {F : Type*} [Field F] [DecidableEq F] {N : ℕ}
    (G : Matrix (Fin 2) (Fin N) F)
    (hrow : ∀ a b : F, a • G.row 0 + b • G.row 1 = 0 → a = 0 ∧ b = 0)
    (hdet : ∀ i j : Fin N, i ≠ j → G 0 i * G 1 j - G 1 i * G 0 j ≠ 0) :
    IsMDSGeneratorMatrix G := by
  classical
  refine (isMDSGeneratorMatrix_iff_linearIndepOn_col (by decide : 1 ≤ 2) G).mpr ⟨?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc k
    rcases hrow (c 0) (c 1) (by simpa [Fin.sum_univ_two] using hc) with ⟨h0, h1⟩
    fin_cases k <;> assumption
  · intro s hs
    have hcard : s.toFinset.card = 2 := by
      rw [← Set.ncard_coe_finset, Set.coe_toFinset]; exact hs
    rcases Finset.card_eq_two.mp hcard with ⟨i, j, hij, hs_eq⟩
    have hs_set : s = ({i, j} : Set (Fin N)) := by
      ext x; simpa using Finset.ext_iff.mp hs_eq x
    rw [hs_set, linearIndepOn_iff]
    intro f hf hcomb
    have hsupp : f.support ⊆ {i, j} := fun x hx ↦ by
      simpa [Finset.mem_insert, Finset.mem_singleton] using hf (Finset.mem_coe.mpr hx)
    have hlin : f i • G.col i + f j • G.col j = 0 := by
      have hsum : Finsupp.linearCombination F G.col f =
          ∑ x ∈ ({i, j} : Finset (Fin N)), f x • G.col x := by
        rw [Finsupp.linearCombination_apply]
        exact Finsupp.sum_of_support_subset f hsupp _ (fun _ _ ↦ zero_smul F _)
      rwa [hsum, Finset.sum_pair hij] at hcomb
    have hr0 : f i * G 0 i + f j * G 0 j = 0 := by
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using congrFun hlin 0
    have hr1 : f i * G 1 i + f j * G 1 j = 0 := by
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using congrFun hlin 1
    have hd := hdet i j hij
    have hfi : f i = 0 := (mul_eq_zero.mp (calc
      (G 0 i * G 1 j - G 1 i * G 0 j) * f i
          = G 1 j * (f i * G 0 i + f j * G 0 j) - G 0 j * (f i * G 1 i + f j * G 1 j) := by ring
      _ = 0 := by rw [hr0, hr1]; ring)).resolve_left hd
    have hfj : f j = 0 := (mul_eq_zero.mp (calc
      (G 0 i * G 1 j - G 1 i * G 0 j) * f j
          = G 0 i * (f i * G 1 i + f j * G 1 j) - G 1 i * (f i * G 0 i + f j * G 0 j) := by ring
      _ = 0 := by rw [hr0, hr1]; ring)).resolve_left hd
    ext x
    by_cases hx : x ∈ f.support
    · rcases Finset.mem_insert.mp (hsupp hx) with rfl | hxj
      · simp [hfi]
      · rw [Finset.mem_singleton.mp hxj]; simp [hfj]
    · simp [Finsupp.notMem_support_iff.mp hx]

/-- Explicit $[3, 2]$ MDS generator matrix $\begin{pmatrix} 1 & 0 & 1 \\ 0 & 1 & 1 \end{pmatrix}$
over $\mathbb{F}_2$. -/
def example32MDSGenerator : Matrix (Fin 2) (Fin 3) (ZMod 2) :=
  Matrix.of fun r c ↦ if r = 0 then ![1, 0, 1] c else ![0, 1, 1] c

/-- Entrywise evaluation of `example32MDSGenerator`. -/
@[simp] lemma example32MDSGenerator_apply (r : Fin 2) (c : Fin 3) :
    example32MDSGenerator r c = if r = 0 then ![1, 0, 1] c else ![0, 1, 1] c := (rfl)

/-- Every $2 \times 2$ minor of `example32MDSGenerator` is nonzero. -/
lemma example32_det_ne_zero :
    ∀ i₁ i₂ : Fin 3, i₁ ≠ i₂ →
      example32MDSGenerator 0 i₁ * example32MDSGenerator 1 i₂ -
        example32MDSGenerator 1 i₁ * example32MDSGenerator 0 i₂ ≠ 0 := by decide

/-- `example32MDSGenerator` is a full-row-rank $[3, 2]$ MDS generator matrix over $\mathbb{F}_2$. -/
theorem isMDSGeneratorMatrix_example32 : IsMDSGeneratorMatrix example32MDSGenerator := by
  refine isMDSGeneratorMatrix_fin_two example32MDSGenerator ?_ example32_det_ne_zero
  intro a b hab
  exact ⟨by simpa using congrFun hab 0, by simpa using congrFun hab 1⟩

/-- Explicit $[5, 2]$ Vandermonde MDS generator matrix
$\begin{pmatrix} 1 & 1 & 1 & 1 & 1 \\ 0 & 1 & 2 & 3 & 4 \end{pmatrix}$ over $\mathbb{F}_5$. -/
def example52MDSGenerator : Matrix (Fin 2) (Fin 5) (ZMod 5) :=
  Matrix.of fun r c ↦ if r = 0 then (1 : ZMod 5) else (c.1 : ZMod 5)

/-- Entrywise evaluation of `example52MDSGenerator`. -/
@[simp] lemma example52MDSGenerator_apply (r : Fin 2) (c : Fin 5) :
    example52MDSGenerator r c = if r = 0 then (1 : ZMod 5) else (c.1 : ZMod 5) := (rfl)

/-- Every $2 \times 2$ minor of `example52MDSGenerator` is nonzero. -/
lemma example52_det_ne_zero :
    ∀ i₁ i₂ : Fin 5, i₁ ≠ i₂ →
      example52MDSGenerator 0 i₁ * example52MDSGenerator 1 i₂ -
        example52MDSGenerator 1 i₁ * example52MDSGenerator 0 i₂ ≠ 0 := by decide

/-- `example52MDSGenerator` is a full-row-rank $[5, 2]$ MDS generator matrix over $\mathbb{F}_5$. -/
theorem isMDSGeneratorMatrix_example52 : IsMDSGeneratorMatrix example52MDSGenerator := by
  refine isMDSGeneratorMatrix_fin_two example52MDSGenerator ?_ example52_det_ne_zero
  intro a b hab
  have h0 : a = 0 := by simpa using congrFun hab 0
  exact ⟨h0, by simpa [h0] using congrFun hab 1⟩

/-- Inner product of column `i` of a $2 \times N$ matrix `G` with vector `v`. -/
def dotCol {F : Type*} [Field F] {N : ℕ}
    (G : Matrix (Fin 2) (Fin N) F) (i : Fin N) (v : Fin 2 → F) : F :=
  ∑ k : Fin 2, G k i * v k

/-- Additivity of `dotCol` in the vector argument. -/
lemma dotCol_add {F : Type*} [Field F] {N : ℕ}
    (G : Matrix (Fin 2) (Fin N) F) (i : Fin N) (u v : Fin 2 → F) :
    dotCol G i (fun k ↦ u k + v k) = dotCol G i u + dotCol G i v := by
  simp only [dotCol, mul_add, Finset.sum_add_distrib]

/-- Explicit $2 \times 2$ Cramer decoder for two server symbols `(y₁, y₂)` from servers `(i₁, i₂)`.
-/
def mdsDecodeTwo {F : Type*} [Field F] {N : ℕ}
    (G : Matrix (Fin 2) (Fin N) F) (i₁ i₂ : Fin N) (y₁ y₂ : F) : Fin 2 → F :=
  let d := G 0 i₁ * G 1 i₂ - G 1 i₁ * G 0 i₂
  ![(G 1 i₂ * y₁ - G 1 i₁ * y₂) / d, (G 0 i₁ * y₂ - G 0 i₂ * y₁) / d]

/-- Correctness of `mdsDecodeTwo` when the $2 \times 2$ submatrix at `(i₁, i₂)` is nonsingular. -/
lemma mdsDecodeTwo_eq {F : Type*} [Field F] {N : ℕ}
    {G : Matrix (Fin 2) (Fin N) F} {i₁ i₂ : Fin N}
    (hd : G 0 i₁ * G 1 i₂ - G 1 i₁ * G 0 i₂ ≠ 0) (v : Fin 2 → F) {y₁ y₂ : F}
    (hy₁ : y₁ = dotCol G i₁ v) (hy₂ : y₂ = dotCol G i₂ v) :
    mdsDecodeTwo G i₁ i₂ y₁ y₂ = v := by
  ext k; fin_cases k
  · change (G 1 i₂ * y₁ - G 1 i₁ * y₂) / (G 0 i₁ * G 1 i₂ - G 1 i₁ * G 0 i₂) = v 0
    rw [div_eq_iff hd, hy₁, hy₂, dotCol, dotCol, Fin.sum_univ_two, Fin.sum_univ_two]; ring
  · change (G 0 i₁ * y₂ - G 0 i₂ * y₁) / (G 0 i₁ * G 1 i₂ - G 1 i₁ * G 0 i₂) = v 1
    rw [div_eq_iff hd, hy₁, hy₂, dotCol, dotCol, Fin.sum_univ_two, Fin.sum_univ_two]; ring

/-- Interference-cancelled variant of `mdsDecodeTwo_eq`. -/
lemma mdsDecodeTwo_sub_eq {F : Type*} [Field F] {N : ℕ}
    {G : Matrix (Fin 2) (Fin N) F} {i₁ i₂ : Fin N}
    (hd : G 0 i₁ * G 1 i₂ - G 1 i₁ * G 0 i₂ ≠ 0) (v t₁ t₂ : Fin 2 → F) {y₁ y₂ : F}
    (hy₁ : y₁ = dotCol G i₁ v + dotCol G i₁ t₁)
    (hy₂ : y₂ = dotCol G i₂ v + dotCol G i₂ t₂) :
    mdsDecodeTwo G i₁ i₂ (y₁ - dotCol G i₁ t₁) (y₂ - dotCol G i₂ t₂) = v :=
  mdsDecodeTwo_eq hd v (by simp [hy₁]) (by simp [hy₂])

/-- Reassemble a $K \times \tilde{L}$ matrix from permuted column vectors `cols` under `π`. -/
def reconstructCols {F : Type*} {K Ltilde : ℕ}
    (cols : Fin Ltilde → Fin K → F) (π : Equiv.Perm (Fin Ltilde)) :
    Matrix (Fin K) (Fin Ltilde) F :=
  Matrix.of fun k c ↦ cols (π.symm c) k

/-- Correctness of `reconstructCols` when each `cols idx` equals column `π idx` of `w`. -/
lemma reconstructCols_eq {F : Type*} {K Ltilde : ℕ}
    {w : Matrix (Fin K) (Fin Ltilde) F} {π : Equiv.Perm (Fin Ltilde)}
    {cols : Fin Ltilde → Fin K → F}
    (hcols : ∀ idx : Fin Ltilde, cols idx = fun k ↦ w k (π idx)) :
    reconstructCols cols π = w := by
  ext k c; simp [reconstructCols, hcols (π.symm c)]

end MDSGenerators

/-! ### Permutation-query linear coded PIR framework -/

section PermQueryFramework

/-- Base-$q$ conditional entropy is invariant under left post-composition by an injection. -/
lemma condEntropyBaseQ_comp_injective_left {F Ω X Y Z : Type*} [Fintype F]
    [MeasurableSpace Ω] [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {f : X → Z} (hf : Function.Injective f) {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    condEntropyBaseQ F (f ∘ U) V P = condEntropyBaseQ F U V P := by
  classical
  rw [condEntropyBaseQ_def, condEntropyBaseQ_def]
  congr 1
  rw [InformationTheory.condEntropyRVReal_def, InformationTheory.condEntropyRVReal_def,
    InformationTheory.condEntropyReal_def, InformationTheory.condEntropyReal_def,
    Measure.snd_map_prodMk₀ (Measurable.of_discrete.comp_aemeasurable hU) hV,
    Measure.snd_map_prodMk₀ hU hV]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hzero : ∀ z ∈ (Finset.univ : Finset Z), z ∉ Finset.univ.image f →
      (P.map fun ω ↦ ((f ∘ U) ω, V ω)).real {(z, y)} *
        Real.log ((P.map V).real {y} /
          (P.map fun ω ↦ ((f ∘ U) ω, V ω)).real {(z, y)}) = 0 := by
    intro z _ hz
    have hpre : (fun ω ↦ ((f ∘ U) ω, V ω)) ⁻¹' ({(z, y)} : Set (Z × Y)) = ∅ := by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq,
        Function.comp_apply, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, _⟩; exact hz (Finset.mem_image.mpr ⟨U ω, Finset.mem_univ _, h1⟩)
    have hr : (P.map fun ω ↦ ((f ∘ U) ω, V ω)).real {(z, y)} = 0 := by
      rw [Measure.real, Measure.map_apply_of_aemeasurable
        ((Measurable.of_discrete.comp_aemeasurable hU).prodMk hV) (measurableSet_singleton _),
        hpre, measure_empty, ENNReal.toReal_zero]
    change (P.map fun ω ↦ ((f ∘ U) ω, V ω)).real {(z, y)} * _ = 0
    rw [hr, zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) hzero,
    Finset.sum_image (fun a _ b _ h ↦ hf h)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hsing : (P.map fun ω ↦ ((f ∘ U) ω, V ω)).real {(f x, y)} =
      (P.map fun ω ↦ (U ω, V ω)).real {(x, y)} := by
    have hpre : (fun ω ↦ ((f ∘ U) ω, V ω)) ⁻¹' ({(f x, y)} : Set (Z × Y)) =
        (fun ω ↦ (U ω, V ω)) ⁻¹' ({(x, y)} : Set (X × Y)) := by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq,
        Function.comp_apply]
      exact and_congr_left (fun _ ↦ ⟨fun h ↦ hf h, fun h ↦ congrArg f h⟩)
    rw [Measure.real, Measure.real,
      Measure.map_apply_of_aemeasurable
        ((Measurable.of_discrete.comp_aemeasurable hU).prodMk hV) (measurableSet_singleton _),
      Measure.map_apply_of_aemeasurable (hU.prodMk hV) (measurableSet_singleton _), hpre]
  rw [hsing]

private lemma entropyBaseQ_comp_injective {F Ω X Y : Type*} [Fintype F]
    [MeasurableSpace Ω] [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {f : X → Y} (hf : Function.Injective f) {U : Ω → X} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) :
    entropyBaseQ F (f ∘ U) P = entropyBaseQ F U P := by
  rw [← condEntropyBaseQ_const_right F () (Measurable.of_discrete.comp_aemeasurable hU),
    ← condEntropyBaseQ_const_right F () hU]
  exact condEntropyBaseQ_comp_injective_left hf hU aemeasurable_const

/-- Pushforward of the uniform PMF under a surjective `F`-linear map is uniform. -/
lemma uniform_map_linearMap {F V W : Type*} [Field F]
    [AddCommGroup V] [Module F V] [Fintype V] [Nonempty V]
    [AddCommGroup W] [Module F W] [Fintype W] [Nonempty W]
    (φ : V →ₗ[F] W) (hsurj : Function.Surjective φ) :
    (PMF.uniformFintype V).map φ = PMF.uniformFintype W := by
  classical
  let k := (Finset.univ.filter fun v : V ↦ φ v = 0).card
  have hk_pos : 0 < k :=
    Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, map_zero φ⟩⟩
  have hfib : ∀ y : W, (Finset.univ.filter fun v : V ↦ φ v = y).card = k := by
    intro y
    obtain ⟨v₀, hv₀⟩ := hsurj y
    refine Finset.card_bij (fun v _ ↦ v - v₀) ?_ (fun _ _ _ _ h ↦ sub_left_inj.mp h) ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rw [map_sub, hv, hv₀, sub_self]
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact ⟨v + v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [map_add, hv, hv₀, zero_add]⟩, add_sub_cancel_right v v₀⟩
  have hcard : Fintype.card V = Fintype.card W * k := calc
    Fintype.card V = ∑ y : W, (Finset.univ.filter fun v : V ↦ φ v = y).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _)
    _ = ∑ _ : W, k := Finset.sum_congr rfl fun y _ ↦ hfib y
    _ = Fintype.card W * k := by simp
  ext y
  rw [PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformFintype_apply]
  have hsum : (∑ a : V, if y = φ a then (Fintype.card V : ℝ≥0∞)⁻¹ else 0) =
      (k : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ := by
    have hitem : ∀ a : V, (if y = φ a then (Fintype.card V : ℝ≥0∞)⁻¹ else 0) =
        if φ a = y then (Fintype.card V : ℝ≥0∞)⁻¹ else 0 := fun a ↦ by simp [eq_comm]
    simp_rw [hitem, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hfib y]
  rw [hsum, hcard, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _)), mul_left_comm,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hk_pos.ne') (ENNReal.natCast_ne_top _), mul_one]

/-- Conditional base-$q$ entropy of a function that is fiberwise uniform over `W_all` equals `m`.
-/
lemma condEntropyBaseQ_of_fiber_uniform {F W_all Seed Y Z : Type*}
    [Fintype F] [Fintype W_all] [Nonempty W_all] [Finite Seed]
    [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    [MeasurableSpace W_all] [MeasurableSingletonClass W_all]
    [MeasurableSpace Seed] [MeasurableSingletonClass Seed]
    (hF : 2 ≤ Fintype.card F) (pS : PMF Seed)
    (g : Seed → W_all → Y) (h : Seed → Z)
    (hgunif : ∀ s : Seed, (PMF.uniformFintype W_all).map (g s) = PMF.uniformFintype Y)
    {m : ℕ} (hcard : Fintype.card Y = Fintype.card F ^ m) :
    condEntropyBaseQ F (fun ω : W_all × Seed ↦ g ω.2 ω.1) (fun ω : W_all × Seed ↦ h ω.2)
      ((PMF.uniformFintype W_all).prod pS).toMeasure = m := by
  classical
  let _ : Fintype Seed := Fintype.ofFinite Seed
  let P : Measure (W_all × Seed) := ((PMF.uniformFintype W_all).prod pS).toMeasure
  let U : W_all × Seed → Y := fun ω ↦ g ω.2 ω.1
  let V : W_all × Seed → Z := fun ω ↦ h ω.2
  have hprod : P.map (fun ω ↦ (U ω, V ω)) =
      (PMF.uniformFintype Y).toMeasure.prod (P.map V) := by
    have hpmf : ((PMF.uniformFintype W_all).prod pS).map (fun ω ↦ (g ω.2 ω.1, h ω.2)) =
        (PMF.uniformFintype Y).prod (pS.map h) := by
      ext ⟨y, z⟩
      rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type_right, PMF.prod_apply, PMF.map_apply,
        tsum_fintype, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hsz : z = h s
      · subst hsz
        have hgs := congrFun (congrArg DFunLike.coe (hgunif s)) y
        rw [PMF.map_apply, tsum_fintype] at hgs
        simp only [PMF.prod_apply, Prod.mk.injEq, and_true, ↓reduceIte]
        rw [← hgs, Finset.sum_mul]
        refine Finset.sum_congr rfl fun w _ ↦ by split_ifs <;> simp
      · simp [hsz]
    have hmapV : P.map V = (pS.map h).toMeasure := by
      refine Measure.ext_of_singleton fun z ↦ ?_
      rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton z),
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton z), PMF.map_apply, tsum_fintype]
      have hpre : V ⁻¹' ({z} : Set Z) =
          (((Finset.univ ×ˢ Finset.univ.filter fun s : Seed ↦ h s = z :
            Finset (W_all × Seed))) : Set (W_all × Seed)) := by
        ext ⟨w, s⟩; simp [V]
      rw [hpre, ← sum_measure_singleton, Finset.sum_product_right]
      have hws : ∀ s : Seed, ∑ w : W_all, P {(w, s)} = pS s := fun s ↦ by
        simp_rw [P, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.prod_apply,
          ← Finset.sum_mul]
        have h1 : ∑ w : W_all, PMF.uniformFintype W_all w = 1 := by
          simpa using (PMF.uniformFintype W_all).tsum_coe
        rw [h1, one_mul]
      simp_rw [hws, Finset.sum_filter]
      exact Finset.sum_congr rfl fun s _ ↦ by by_cases hs : z = h s <;> simp [hs, eq_comm]
    rw [PMF.toMeasure_map _ _ Measurable.of_discrete, hpmf, hmapV]
    refine Measure.ext_of_singleton fun ⟨y, z⟩ ↦ ?_
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.prod_apply,
      ← Set.singleton_prod_singleton, Measure.prod_prod,
      (PMF.uniformFintype Y).toMeasure_apply_singleton _ (measurableSet_singleton _),
      (pS.map h).toMeasure_apply_singleton _ (measurableSet_singleton _)]
  have hmapU : P.map U = (PMF.uniformFintype Y).toMeasure := by
    have hfst := congrArg Measure.fst hprod
    rwa [Measure.fst_map_prodMk₀ Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable, Measure.fst_prod] at hfst
  have hind : U ⟂ᵢ[P] V := by
    rw [indepFun_iff_map_prod_eq_prod_map_map Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable, hprod, hmapU]
  rw [condEntropyBaseQ_eq_entropyBaseQ_of_indepFun F Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable hind]
  exact entropyBaseQ_eq_nat_of_map_uniformFintype F hF hcard hmapU

private lemma exists_perm_of_inj_on {α β : Type*} [Finite α]
    (f g : α → Option β) (hsupp : ∀ a, (f a).isSome = (g a).isSome)
    (hf : ∀ a₁ a₂ b, f a₁ = some b → f a₂ = some b → a₁ = a₂)
    (hg : ∀ a₁ a₂ b, g a₁ = some b → g a₂ = some b → a₁ = a₂) :
    ∃ τ : Equiv.Perm β, ∀ a, Option.map τ (f a) = g a := by
  classical
  let S := {a : α // (f a).isSome}
  let fS : S → β := fun a ↦ (f a.1).get a.2
  let gS : S → β := fun a ↦ (g a.1).get ((hsupp a.1) ▸ a.2)
  have hfS : Function.Injective fS := fun a₁ a₂ h ↦ Subtype.ext <|
    hf a₁.1 a₂.1 (fS a₁) (Option.some_get a₁.2).symm (h ▸ (Option.some_get a₂.2).symm)
  have hgS : Function.Injective gS := fun a₁ a₂ h ↦ Subtype.ext <|
    hg a₁.1 a₂.1 (gS a₁) (Option.some_get _).symm (h ▸ (Option.some_get _).symm)
  obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_extending_pair fS gS hfS hgS
  refine ⟨τ, fun a ↦ ?_⟩
  by_cases ha : (f a).isSome
  · have hga : (g a).isSome := (hsupp a) ▸ ha
    rw [(Option.some_get ha).symm, (Option.some_get hga).symm, Option.map_some, hτ ⟨a, ha⟩]
  · have hfa : f a = none := Option.not_isSome_iff_eq_none.mp ha
    have hga : g a = none := Option.not_isSome_iff_eq_none.mp (by rw [← hsupp a]; exact ha)
    rw [hfa, hga, Option.map_none]

/-- Coded packet $C_j^{(i)} = \mathbf{g}_i^\top W_j \in F^{1 \times \tilde{L}}$ stored at server
`i` for record `j`. -/
def codedBlock {F : Type} [Field F] {M N K Ltilde : ℕ}
    (G : Matrix (Fin K) (Fin N) F) (w : Fin M → Matrix (Fin K) (Fin Ltilde) F)
    (i : Fin N) (j : Fin M) : Matrix (Fin 1) (Fin Ltilde) F :=
  Matrix.of fun (_ : Fin 1) (c : Fin Ltilde) ↦ ∑ r : Fin K, G r i * w j r c

/-- Permutation-slot query matrix $Q_{\theta, j}^{(i)}(\mathbf{s})$ determined by a slot table
`slot`. -/
def permQueryMat {F : Type} [Field F]
    {M N Ltilde : ℕ} {γ : Fin N → ℕ}
    (slot : Fin M → ∀ i : Fin N, Fin (γ i) → Fin M → Option (Fin Ltilde))
    (θ : Fin M) (s : Fin M → Equiv.Perm (Fin Ltilde))
    (i : Fin N) (j : Fin M) : Matrix (Fin Ltilde) (Fin (γ i)) F :=
  Matrix.of fun r c ↦ if Option.map (s j) (slot θ i c j) = some r then 1 else 0

/-- Linear answer map $w \mapsto \sum_j C_j^{(i)}(w) Q_{\theta, j}^{(i)}(\mathbf{s})$ on server
`i`. -/
def permQueryLin {F : Type} [Field F] {M N K Ltilde : ℕ}
    {γ : Fin N → ℕ} (G : Matrix (Fin K) (Fin N) F)
    (slot : Fin M → ∀ i : Fin N, Fin (γ i) → Fin M → Option (Fin Ltilde))
    (θ : Fin M) (s : Fin M → Equiv.Perm (Fin Ltilde)) (i : Fin N) :
    (Fin M → Matrix (Fin K) (Fin Ltilde) F) →ₗ[F] Matrix (Fin 1) (Fin (γ i)) F where
  toFun w := ∑ j : Fin M, codedBlock G w i j * permQueryMat slot θ s i j
  map_add' w₁ w₂ := by
    ext r c
    simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.mul_apply, codedBlock,
      Matrix.of_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_mul]
  map_smul' a w := by
    ext r c
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      codedBlock, Matrix.of_apply, Pi.smul_apply, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Pointwise evaluation of a permutation-slot linear answer symbol. -/
lemma permQueryMat_mul_eq {F : Type} [Field F]
    {M N K Ltilde : ℕ} {γ : Fin N → ℕ} (G : Matrix (Fin K) (Fin N) F)
    (slot : Fin M → ∀ i : Fin N, Fin (γ i) → Fin M → Option (Fin Ltilde))
    (θ : Fin M) (s : Fin M → Equiv.Perm (Fin Ltilde))
    (w : Fin M → Matrix (Fin K) (Fin Ltilde) F) (i : Fin N) (c : Fin (γ i)) :
    (∑ j : Fin M, (codedBlock G w i j * permQueryMat slot θ s i j :
        Matrix (Fin 1) (Fin (γ i)) F)) 0 c =
      ∑ j : Fin M, (slot θ i c j).elim 0 fun idx ↦ ∑ k : Fin K, G k i * w j k (s j idx) := by
  have hsum : (∑ j : Fin M, (codedBlock G w i j * permQueryMat (F := F) slot θ s i j :
      Matrix (Fin 1) (Fin (γ i)) F)) 0 c =
      ∑ j : Fin M, (codedBlock G w i j * permQueryMat (F := F) slot θ s i j :
        Matrix (Fin 1) (Fin (γ i)) F) 0 c := by
    simp only [Matrix.sum_apply]
  rw [hsum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_apply]
  cases hslot : slot θ i c j with
  | none => exact Finset.sum_eq_zero fun r _ ↦ by simp [permQueryMat, hslot]
  | some idx =>
    rw [Finset.sum_eq_single (s j idx)]
    · simp [codedBlock, permQueryMat, hslot]
    · intro r _ hr; simp [permQueryMat, hslot, Ne.symm hr]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- `dotCol` form of `permQueryMat_mul_eq` when $K = 2$. -/
lemma permQueryMat_mul_dotCol {F : Type} [Field F]
    {M N Ltilde : ℕ} {γ : Fin N → ℕ} (G : Matrix (Fin 2) (Fin N) F)
    (slot : Fin M → ∀ i : Fin N, Fin (γ i) → Fin M → Option (Fin Ltilde))
    (θ : Fin M) (s : Fin M → Equiv.Perm (Fin Ltilde))
    (w : Fin M → Matrix (Fin 2) (Fin Ltilde) F) (i : Fin N) (c : Fin (γ i)) :
    (∑ j : Fin M, (codedBlock G w i j * permQueryMat slot θ s i j :
        Matrix (Fin 1) (Fin (γ i)) F)) 0 c =
      ∑ j : Fin M, (slot θ i c j).elim 0 fun idx ↦ dotCol G i (fun k ↦ w j k (s j idx)) :=
  permQueryMat_mul_eq G slot θ s w i c

/-- Pointwise `(0, c)` entry of the linear answer map `permQueryLin`. -/
lemma permQueryLin_apply_zero {F : Type} [Field F]
    {M N K Ltilde : ℕ} {γ : Fin N → ℕ} (G : Matrix (Fin K) (Fin N) F)
    (slot : Fin M → ∀ i : Fin N, Fin (γ i) → Fin M → Option (Fin Ltilde))
    (θ : Fin M) (s : Fin M → Equiv.Perm (Fin Ltilde))
    (w : Fin M → Matrix (Fin K) (Fin Ltilde) F) (i : Fin N) (c : Fin (γ i)) :
    (permQueryLin G slot θ s i w) 0 c =
      ∑ j : Fin M, (slot θ i c j).elim 0 fun idx ↦ ∑ k : Fin K, G k i * w j k (s j idx) :=
  permQueryMat_mul_eq G slot θ s w i c

/-- Table bundle for a permutation-query linear coded PIR scheme built from a slot table
`slot` and an explicit decoder `decode`. -/
structure PermQueryTable (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (M N K Ltilde : ℕ) where
  /-- $[N, K]$ MDS generator matrix. -/
  G : Matrix (Fin K) (Fin N) F
  /-- MDS witness for `G`. -/
  hMDS : IsMDSGeneratorMatrix G
  /-- Number of answer symbols $\gamma_i$ returned by server `i`. -/
  γ : Fin N → ℕ
  /-- Query slot table giving the permuted column index queried from record `j` in server `i`'s
  answer coordinate `c` when retrieving record `θ`. -/
  slot : Fin M → ∀ i : Fin N, Fin (γ i) → Fin M → Option (Fin Ltilde)
  /-- Each column index of record `j` appears at most once per server `i` (Eq. (6)). -/
  slot_inj : ∀ θ i j c₁ c₂ r, slot θ i c₁ j = some r → slot θ i c₂ j = some r → c₁ = c₂
  /-- Support pattern of `slot θ i c j` is independent of the desired index `θ`. -/
  slot_supp : ∀ θ θ' i c j, (slot θ i c j).isSome = (slot θ' i c j).isSome
  /-- Every answer symbol queries at least one record column. -/
  slot_nonempty : ∀ θ i c, ∃ j : Fin M, (slot θ i c j).isSome
  /-- Explicit decoder recovering record $W_\theta$ from server answers and seed permutations. -/
  decode : Fin M → (∀ i : Fin N, Matrix (Fin 1) (Fin (γ i)) F) →
    (Fin M → Equiv.Perm (Fin Ltilde)) → Matrix (Fin K) (Fin Ltilde) F
  /-- Correctness of `decode`. -/
  decode_correct : ∀ (θ : Fin M) (w : Fin M → Matrix (Fin K) (Fin Ltilde) F)
    (s : Fin M → Equiv.Perm (Fin Ltilde)),
    decode θ (fun i ↦ ∑ j : Fin M, codedBlock G w i j * permQueryMat slot θ s i j) s = w θ

/-- Construct a `LinearCodedPIRScheme` from a `PermQueryTable`. -/
noncomputable def PermQueryTable.toLinearCodedPIRScheme {F : Type} [Field F] [Fintype F]
    [DecidableEq F] [MeasurableSpace F] [MeasurableSingletonClass F] {M N K Ltilde : ℕ}
    (table : PermQueryTable F M N K Ltilde) : LinearCodedPIRScheme F M N K Ltilde where
  Ω := (Fin M → Matrix (Fin K) (Fin Ltilde) F) × (Fin M → Equiv.Perm (Fin Ltilde))
  P := ((PMF.uniformFintype (Fin M → Matrix (Fin K) (Fin Ltilde) F)).prod
    (PMF.uniformFintype (Fin M → Equiv.Perm (Fin Ltilde)))).toMeasure
  Seed := Fin M → Equiv.Perm (Fin Ltilde)
  Query := ∀ i : Fin N, Fin M → Matrix (Fin Ltilde) (Fin (table.γ i)) F
  Answer := ∀ i : Fin N, Matrix (Fin 1) (Fin (table.γ i)) F
  G := table.G
  hMDS := table.hMDS
  W := fun j ω ↦ ω.1 j
  S := fun ω ↦ ω.2
  pS := PMF.uniformFintype (Fin M → Equiv.Perm (Fin Ltilde))
  law_W_S := Measure.map_id
  que := fun θ s i ↦
    Function.update (0 : ∀ k : Fin N, Fin M → Matrix (Fin Ltilde) (Fin (table.γ k)) F) i
      (permQueryMat table.slot θ s i)
  ans := fun i q C_i ↦
    Function.update (0 : ∀ k : Fin N, Matrix (Fin 1) (Fin (table.γ k)) F) i
      (∑ j : Fin M, C_i j * q i j)
  correctness := by
    intro θ
    let zQ : ∀ k : Fin N, Fin M → Matrix (Fin Ltilde) (Fin (table.γ k)) F := 0
    let zA : ∀ k : Fin N, Matrix (Fin 1) (Fin (table.γ k)) F := 0
    let g : ((Fin N → (∀ i : Fin N, Matrix (Fin 1) (Fin (table.γ i)) F)) ×
        (Fin N → (∀ i : Fin N, Fin M → Matrix (Fin Ltilde) (Fin (table.γ i)) F)) ×
        (Fin M → Equiv.Perm (Fin Ltilde))) → Matrix (Fin K) (Fin Ltilde) F :=
      fun p ↦ table.decode θ (fun i ↦ p.1 i i) p.2.2
    refine condEntropyBaseQ_eq_zero_of_eq_comp (F := F)
      Measurable.of_discrete.aemeasurable (g := g) fun ⟨w, s⟩ ↦ ?_
    dsimp [g]
    have harg : (fun i : Fin N ↦
        (Function.update zA i (∑ j : Fin M, codedBlock table.G w i j *
          (Function.update zQ i (permQueryMat table.slot θ s i)) i j)) i) =
        fun i : Fin N ↦
          ∑ j : Fin M, codedBlock table.G w i j * permQueryMat table.slot θ s i j := by
      funext i; rw [Function.update_self, Function.update_self]
    exact (congrArg (fun a ↦ table.decode θ a s) harg |>.trans (table.decode_correct θ w s)).symm
  privacy := by
    intro i θ θ'
    have hτ : ∀ j : Fin M, ∃ τ_j : Equiv.Perm (Fin Ltilde),
        ∀ c, Option.map τ_j (table.slot θ i c j) = table.slot θ' i c j := fun j ↦
      exists_perm_of_inj_on (fun c ↦ table.slot θ i c j) (fun c ↦ table.slot θ' i c j)
        (fun c ↦ table.slot_supp θ θ' i c j) (fun c₁ c₂ r ↦ table.slot_inj θ i j c₁ c₂ r)
        (fun c₁ c₂ r ↦ table.slot_inj θ' i j c₁ c₂ r)
    choose τ hτ_eq using hτ
    let eS : (Fin M → Equiv.Perm (Fin Ltilde)) ≃ (Fin M → Equiv.Perm (Fin Ltilde)) :=
      { toFun := fun s j ↦ s j * τ j
        invFun := fun s j ↦ s j * (τ j)⁻¹
        left_inv := fun s ↦ funext fun j ↦ by simp
        right_inv := fun s ↦ funext fun j ↦ by simp }
    let eΩ : ((Fin M → Matrix (Fin K) (Fin Ltilde) F) × (Fin M → Equiv.Perm (Fin Ltilde))) ≃
        ((Fin M → Matrix (Fin K) (Fin Ltilde) F) × (Fin M → Equiv.Perm (Fin Ltilde))) :=
      (Equiv.refl _).prodCongr eS
    let P := ((PMF.uniformFintype (Fin M → Matrix (Fin K) (Fin Ltilde) F)).prod
      (PMF.uniformFintype (Fin M → Equiv.Perm (Fin Ltilde)))).toMeasure
    have hmapΩ : P.map eΩ = P := by
      refine Measure.ext_of_singleton fun ⟨w, s⟩ ↦ ?_
      rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton (w, s)),
        show (eΩ ⁻¹' ({(w, s)} : Set _)) = {(w, eS.symm s)} by
          ext ⟨w', s'⟩; simp [eΩ, ← Equiv.eq_symm_apply]]
      simp [P, PMF.prod_apply, PMF.uniformFintype_apply]
    let zQ : ∀ k : Fin N, Fin M → Matrix (Fin Ltilde) (Fin (table.γ k)) F := 0
    let zA : ∀ k : Fin N, Matrix (Fin 1) (Fin (table.γ k)) F := 0
    let obs : Fin M → ((Fin M → Matrix (Fin K) (Fin Ltilde) F) ×
        (Fin M → Equiv.Perm (Fin Ltilde))) →
        (∀ k : Fin N, Fin M → Matrix (Fin Ltilde) (Fin (table.γ k)) F) ×
        (∀ k : Fin N, Matrix (Fin 1) (Fin (table.γ k)) F) ×
        (Fin M → Matrix (Fin 1) (Fin Ltilde) F) :=
      fun μ ω ↦ (Function.update zQ i (permQueryMat (F := F) table.slot μ ω.2 i),
        Function.update zA i (∑ j : Fin M, codedBlock table.G ω.1 i j *
          (Function.update zQ i (permQueryMat (F := F) table.slot μ ω.2 i)) i j),
        fun j ↦ codedBlock table.G ω.1 i j)
    have hcomp : obs θ ∘ eΩ = obs θ' := by
      ext ⟨w, s⟩ : 1
      have hq : permQueryMat (F := F) table.slot θ (eS s) i =
          permQueryMat (F := F) table.slot θ' s i := by
        funext j; ext r c
        have hopt : Option.map (eS s j) (table.slot θ i c j) =
            Option.map (s j) (table.slot θ' i c j) := by
          change Option.map (s j * τ j) (table.slot θ i c j) = _
          rw [← hτ_eq j c, Option.map_map]; rfl
        simp only [permQueryMat, Matrix.of_apply, hopt]
      change (Function.update zQ i (permQueryMat (F := F) table.slot θ (eS s) i),
        Function.update zA i (∑ j : Fin M, codedBlock table.G w i j *
          (Function.update zQ i (permQueryMat (F := F) table.slot θ (eS s) i)) i j),
        fun j ↦ codedBlock table.G w i j) = obs θ' (w, s)
      rw [hq]
    calc
      P.map (obs θ) = (P.map eΩ).map (obs θ) := by rw [hmapΩ]
      _ = P.map (obs θ ∘ eΩ) := Measure.map_map Measurable.of_discrete Measurable.of_discrete
      _ = P.map (obs θ') := by rw [hcomp]
  γ := table.γ
  queryMat := fun θ s i j ↦ permQueryMat table.slot θ s i j
  que_eq := fun i ↦
    ⟨⟨Function.update (0 : ∀ k : Fin N, Fin M → Matrix (Fin Ltilde) (Fin (table.γ k)) F) i,
      Function.update_injective _ i⟩, fun _ _ ↦ rfl⟩
  ans_linear := fun i ↦
    ⟨⟨Function.update (0 : ∀ k : Fin N, Matrix (Fin 1) (Fin (table.γ k)) F) i,
      Function.update_injective _ i⟩, fun θ s C_i ↦ by
      simp only [Function.Embedding.coeFn_mk]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Function.update_self]⟩

/-- Generator matrix of `table.toLinearCodedPIRScheme`. -/
@[simp] lemma PermQueryTable.toLinearCodedPIRScheme_G {F : Type} [Field F] [Fintype F]
    [DecidableEq F] [MeasurableSpace F] [MeasurableSingletonClass F] {M N K Ltilde : ℕ}
    (table : PermQueryTable F M N K Ltilde) :
    table.toLinearCodedPIRScheme.G = table.G := by
  rfl

/-- Answer-dimension function of `table.toLinearCodedPIRScheme`. -/
@[simp] lemma PermQueryTable.toLinearCodedPIRScheme_γ {F : Type} [Field F] [Fintype F]
    [DecidableEq F] [MeasurableSpace F] [MeasurableSingletonClass F] {M N K Ltilde : ℕ}
    (table : PermQueryTable F M N K Ltilde) :
    table.toLinearCodedPIRScheme.γ = table.γ := by
  rfl

/-- When `Fin Ltilde` is subsingleton, `table.toLinearCodedPIRScheme.Seed` is subsingleton. -/
lemma PermQueryTable.subsingleton_seed {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [MeasurableSpace F] [MeasurableSingletonClass F] {M N K Ltilde : ℕ}
    (table : PermQueryTable F M N K Ltilde) [Subsingleton (Fin Ltilde)] :
    Subsingleton table.toLinearCodedPIRScheme.Seed := by
  change Subsingleton (Fin M → Equiv.Perm (Fin Ltilde))
  infer_instance

/-- Every seed in `table.toLinearCodedPIRScheme` has nonzero probability. -/
lemma PermQueryTable.toLinearCodedPIRScheme_pS_ne_zero {F : Type} [Field F] [Fintype F]
    [DecidableEq F] [MeasurableSpace F] [MeasurableSingletonClass F] {M N K Ltilde : ℕ}
    (table : PermQueryTable F M N K Ltilde) (s : table.toLinearCodedPIRScheme.Seed) :
    table.toLinearCodedPIRScheme.pS s ≠ 0 := by
  let s' : Fin M → Equiv.Perm (Fin Ltilde) := s
  change PMF.uniformFintype (Fin M → Equiv.Perm (Fin Ltilde)) s' ≠ 0
  rw [PMF.uniformFintype_apply, ne_eq, ENNReal.inv_eq_zero]
  exact ENNReal.natCast_ne_top _

/-- Entrywise evaluation of `table.toLinearCodedPIRScheme.queryMat` when `Fin Ltilde` is
subsingleton. -/
lemma PermQueryTable.toLinearCodedPIRScheme_queryMat_apply_of_subsingleton
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [MeasurableSpace F] [MeasurableSingletonClass F] {M N K Ltilde : ℕ}
    [Subsingleton (Fin Ltilde)] (table : PermQueryTable F M N K Ltilde)
    (θ : Fin M) (s : table.toLinearCodedPIRScheme.Seed) (i : Fin N) (j : Fin M)
    (r : Fin Ltilde) (c : Fin (table.toLinearCodedPIRScheme.γ i)) (c' : Fin (table.γ i))
    (hc : c.1 = c'.1) :
    table.toLinearCodedPIRScheme.queryMat θ s i j r c =
      if (table.slot θ i c' j).isSome then 1 else 0 := by
  let s' : Fin M → Equiv.Perm (Fin Ltilde) := s
  let c₀ : Fin (table.γ i) := ⟨c.1, hc ▸ c'.2⟩
  have hc₀ : c₀ = c' := Fin.ext hc
  have hsj : s' j = 1 := Subsingleton.elim (s' j) 1
  change permQueryMat table.slot θ s' i j r c₀ = _
  rw [permQueryMat, Matrix.of_apply, hc₀, hsj]
  cases hopt : table.slot θ i c' j with
  | none => simp
  | some idx => simp [Subsingleton.elim idx r]

/-- Single-server answer entropy $H_q(\mathcal{A}_\theta^{(i)}) = \gamma_i$ for a
`PermQueryTable`. -/
lemma PermQueryTable.entropyBaseQ_A_eq {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [MeasurableSpace F] [MeasurableSingletonClass F] {M N K Ltilde : ℕ}
    (table : PermQueryTable F M N K Ltilde) (hK : 1 ≤ K) (θ : Fin M) (i : Fin N) :
    entropyBaseQ F (table.toLinearCodedPIRScheme.A_rv θ i) table.toLinearCodedPIRScheme.P =
      (table.γ i : ℝ) := by
  have hF : 2 ≤ Fintype.card F := Fintype.one_lt_card
  let zA : ∀ k : Fin N, Matrix (Fin 1) (Fin (table.γ k)) F := 0
  let f : Matrix (Fin 1) (Fin (table.γ i)) F →
      (∀ k : Fin N, Matrix (Fin 1) (Fin (table.γ k)) F) := Function.update zA i
  have hf : Function.Injective f := Function.update_injective zA i
  let g : (Fin M → Equiv.Perm (Fin Ltilde)) →
      (Fin M → Matrix (Fin K) (Fin Ltilde) F) → Matrix (Fin 1) (Fin (table.γ i)) F :=
    fun s w ↦ permQueryLin table.G table.slot θ s i w
  let eA : table.toLinearCodedPIRScheme.Answer ≃ᵐ
      (∀ k : Fin N, Matrix (Fin 1) (Fin (table.γ k)) F) :=
    ⟨Equiv.refl _, Measurable.of_discrete, Measurable.of_discrete⟩
  let P' : Measure ((Fin M → Matrix (Fin K) (Fin Ltilde) F) ×
      (Fin M → Equiv.Perm (Fin Ltilde))) :=
    ((PMF.uniformFintype _).prod (PMF.uniformFintype _)).toMeasure
  have hmap : table.toLinearCodedPIRScheme.P.map
        (eA ∘ table.toLinearCodedPIRScheme.A_rv θ i) =
      P'.map (f ∘ fun ω ↦ g ω.2 ω.1) := by
    change P'.map (fun ω : (Fin M → Matrix (Fin K) (Fin Ltilde) F) ×
        (Fin M → Equiv.Perm (Fin Ltilde)) ↦
      Function.update zA i (∑ j : Fin M, codedBlock table.G ω.1 i j *
        (Function.update (0 : ∀ k : Fin N, Fin M → Matrix (Fin Ltilde) (Fin (table.γ k)) F)
          i (permQueryMat table.slot θ ω.2 i)) i j)) = P'.map (f ∘ fun ω ↦ g ω.2 ω.1)
    congr 1; funext ⟨w, s⟩
    rw [Function.update_self]
    rfl
  have htrans : entropyBaseQ F (eA ∘ table.toLinearCodedPIRScheme.A_rv θ i)
      table.toLinearCodedPIRScheme.P = entropyBaseQ F (f ∘ fun ω ↦ g ω.2 ω.1) P' := by
    rw [entropyBaseQ_def, entropyBaseQ_def, InformationTheory.shannonEntropyRVReal_def,
      InformationTheory.shannonEntropyRVReal_def, hmap]
  rw [← entropyBaseQ_comp_equiv F eA Measurable.of_discrete.aemeasurable, htrans,
    entropyBaseQ_comp_injective hf Measurable.of_discrete.aemeasurable,
    ← condEntropyBaseQ_const_right F () Measurable.of_discrete.aemeasurable]
  refine condEntropyBaseQ_of_fiber_uniform hF
    (PMF.uniformFintype (Fin M → Equiv.Perm (Fin Ltilde))) g (fun _ ↦ ()) (fun s ↦ ?_) ?_
  · refine uniform_map_linearMap (permQueryLin table.G table.slot θ s i) fun y ↦ ?_
    have hcol := table.hMDS.col_ne_zero hK i
    obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin K, table.G k₀ i ≠ 0 := by
      by_contra h; push Not at h; exact hcol (funext h)
    have hslot_ex : ∀ c : Fin (table.γ i),
        ∃ p : Fin M × Fin Ltilde, table.slot θ i c p.1 = some p.2 := fun c ↦ by
      obtain ⟨j, hj⟩ := table.slot_nonempty θ i c
      exact ⟨(j, (table.slot θ i c j).get hj), (Option.some_get hj).symm⟩
    choose jc hjc using hslot_ex
    let w : Fin M → Matrix (Fin K) (Fin Ltilde) F := fun j ↦ Matrix.of fun k r ↦
      if k = k₀ then ∑ c : Fin (table.γ i),
        if (jc c).1 = j ∧ s j (jc c).2 = r then (table.G k₀ i)⁻¹ * y 0 c else 0
      else 0
    refine ⟨w, ?_⟩
    ext r0 c'; fin_cases r0
    change (∑ j : Fin M, (codedBlock table.G w i j * permQueryMat table.slot θ s i j :
        Matrix (Fin 1) (Fin (table.γ i)) F)) 0 c' = y 0 c'
    rw [permQueryMat_mul_eq]
    have hterm : ∀ j : Fin M,
        ((table.slot θ i c' j).elim 0 fun idx ↦ ∑ k : Fin K, table.G k i * w j k (s j idx)) =
        ∑ c : Fin (table.γ i),
          if (jc c).1 = j ∧ table.slot θ i c' j = some (jc c).2 then y 0 c else 0 := by
      intro j
      cases hslot : table.slot θ i c' j with
      | none =>
        rw [Option.elim_none]
        exact (Finset.sum_eq_zero fun c _ ↦ by simp).symm
      | some idx =>
        rw [Option.elim_some]
        have hsum_k : (∑ k : Fin K, table.G k i * w j k (s j idx)) =
            ∑ c : Fin (table.γ i),
              if (jc c).1 = j ∧ s j (jc c).2 = s j idx then y 0 c else 0 := by
          rw [Finset.sum_eq_single k₀]
          · simp only [w, Matrix.of_apply, ↓reduceIte, Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            split_ifs with hcond
            · rw [← mul_assoc, mul_inv_cancel₀ hk₀, one_mul]
            · rw [mul_zero]
          · intro k _ hk; simp [w, hk]
          · intro hmem; exact absurd (Finset.mem_univ k₀) hmem
        rw [hsum_k]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        simp [(s j).injective.eq_iff, eq_comm]
    simp_rw [hterm]
    rw [Finset.sum_comm, Finset.sum_eq_single c']
    · rw [Finset.sum_eq_single (jc c').1]
      · simp [hjc c']
      · intro j _ hj; simp [Ne.symm hj]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro c _ hc
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      split_ifs with hcond
      · exact absurd (table.slot_inj θ i (jc c).1 c' c (jc c).2 (hcond.1 ▸ hcond.2) (hjc c))
          (Ne.symm hc)
      · rfl
    · intro hmem; exact absurd (Finset.mem_univ c') hmem
  · change Fintype.card (Fin 1 → Fin (table.γ i) → F) = Fintype.card F ^ table.γ i
    simp [Fintype.card_pi]

/-- Total download size $D(\theta) = \sum_i \gamma_i$ for a `PermQueryTable`. -/
lemma PermQueryTable.downloadSize_eq {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [MeasurableSpace F] [MeasurableSingletonClass F] {M N K Ltilde : ℕ}
    (table : PermQueryTable F M N K Ltilde) (hK : 1 ≤ K) (θ : Fin M) :
    table.toLinearCodedPIRScheme.downloadSize θ = ∑ i : Fin N, (table.γ i : ℝ) := by
  rw [CodedPIRScheme.downloadSize_def]
  exact Finset.sum_congr rfl fun i _ ↦ table.entropyBaseQ_A_eq hK θ i

/-- Base-$q$ conditional answer entropy on server subset `Γ` given `(W_∅, Q_all)` equals `m`
whenever the joint server answer linear map on `Γ` is surjective for every seed `s` and the
answer alphabet on `Γ` has cardinality `|F| ^ m`. -/
lemma PermQueryTable.condEntropyBaseQ_A_empty_eq_of_surjective
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [MeasurableSpace F] [MeasurableSingletonClass F] {M N K Ltilde : ℕ}
    (table : PermQueryTable F M N K Ltilde) (θ : Fin M) (Γ : Finset (Fin N))
    (hsurj : ∀ s : Fin M → Equiv.Perm (Fin Ltilde),
      Function.Surjective fun (w : Fin M → Matrix (Fin K) (Fin Ltilde) F) (i : ↥Γ) ↦
        permQueryLin table.G table.slot θ s i.1 w)
    {m : ℕ}
    (hcard : Fintype.card (∀ i : ↥Γ, Matrix (Fin 1) (Fin (table.γ i.1)) F) =
      Fintype.card F ^ m) :
    condEntropyBaseQ F
      (fun ω (i : ↥Γ) ↦ table.toLinearCodedPIRScheme.A_rv θ i.1 ω)
      (fun ω ↦ (fun j : ↥(∅ : Finset (Fin M)) ↦ table.toLinearCodedPIRScheme.W j.1 ω,
        table.toLinearCodedPIRScheme.Q_all ω))
      table.toLinearCodedPIRScheme.P = m := by
  have hF : 2 ≤ Fintype.card F := Fintype.one_lt_card
  let U : table.toLinearCodedPIRScheme.Ω → (↥Γ → table.toLinearCodedPIRScheme.Answer) :=
    fun ω i ↦ table.toLinearCodedPIRScheme.A_rv θ i.1 ω
  let V : table.toLinearCodedPIRScheme.Ω →
      (↥(∅ : Finset (Fin M)) → Matrix (Fin K) (Fin Ltilde) F) ×
        ((Fin M × Fin N → table.toLinearCodedPIRScheme.Query) ×
          table.toLinearCodedPIRScheme.Seed) :=
    fun ω ↦ (fun j ↦ table.toLinearCodedPIRScheme.W j.1 ω,
      table.toLinearCodedPIRScheme.Q_all ω)
  let hSeed : table.toLinearCodedPIRScheme.Seed →
      (↥(∅ : Finset (Fin M)) → Matrix (Fin K) (Fin Ltilde) F) ×
        ((Fin M × Fin N → table.toLinearCodedPIRScheme.Query) ×
          table.toLinearCodedPIRScheme.Seed) :=
    fun s ↦ (fun j ↦ False.elim (Finset.notMem_empty j.1 j.2),
      (fun p ↦ table.toLinearCodedPIRScheme.que p.1 s p.2, s))
  let proj : (↥(∅ : Finset (Fin M)) → Matrix (Fin K) (Fin Ltilde) F) ×
      ((Fin M × Fin N → table.toLinearCodedPIRScheme.Query) ×
        table.toLinearCodedPIRScheme.Seed) → table.toLinearCodedPIRScheme.Seed :=
    fun x ↦ x.2.2
  have hV_eq : V = hSeed ∘ table.toLinearCodedPIRScheme.S :=
    funext fun ω ↦ Prod.ext (funext fun j ↦ False.elim (Finset.notMem_empty j.1 j.2)) rfl
  have hS_eq : table.toLinearCodedPIRScheme.S = proj ∘ V := rfl
  have hle1 : condEntropyBaseQ F U V table.toLinearCodedPIRScheme.P ≤
      condEntropyBaseQ F U table.toLinearCodedPIRScheme.S table.toLinearCodedPIRScheme.P := by
    rw [hS_eq]
    exact condEntropyBaseQ_le_comp_right F hF Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable (measurable_snd.comp measurable_snd)
  have hle2 : condEntropyBaseQ F U table.toLinearCodedPIRScheme.S table.toLinearCodedPIRScheme.P ≤
      condEntropyBaseQ F U V table.toLinearCodedPIRScheme.P := by
    rw [hV_eq]
    exact condEntropyBaseQ_le_comp_right F hF Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable Measurable.of_discrete
  have hdrop : condEntropyBaseQ F U V table.toLinearCodedPIRScheme.P =
      condEntropyBaseQ F U table.toLinearCodedPIRScheme.S table.toLinearCodedPIRScheme.P :=
    le_antisymm hle1 hle2
  let eA : (↥Γ → table.toLinearCodedPIRScheme.Answer) ≃ᵐ
      (↥Γ → ∀ k : Fin N, Matrix (Fin 1) (Fin (table.γ k)) F) :=
    ⟨Equiv.refl _, Measurable.of_discrete, Measurable.of_discrete⟩
  let eS : table.toLinearCodedPIRScheme.Seed ≃ᵐ (Fin M → Equiv.Perm (Fin Ltilde)) :=
    ⟨Equiv.refl _, Measurable.of_discrete, Measurable.of_discrete⟩
  let zA : ∀ k : Fin N, Matrix (Fin 1) (Fin (table.γ k)) F := 0
  let fInj : (∀ i : ↥Γ, Matrix (Fin 1) (Fin (table.γ i.1)) F) →
      (↥Γ → ∀ k : Fin N, Matrix (Fin 1) (Fin (table.γ k)) F) :=
    fun p i ↦ Function.update zA i.1 (p i)
  have hfInj : Function.Injective fInj := fun p q hpq ↦ funext fun i ↦
    Function.update_injective zA i.1 (congrFun hpq i)
  let P' : Measure ((Fin M → Matrix (Fin K) (Fin Ltilde) F) ×
      (Fin M → Equiv.Perm (Fin Ltilde))) :=
    ((PMF.uniformFintype _).prod (PMF.uniformFintype _)).toMeasure
  let g : (Fin M → Equiv.Perm (Fin Ltilde)) →
      (Fin M → Matrix (Fin K) (Fin Ltilde) F) →
      (∀ i : ↥Γ, Matrix (Fin 1) (Fin (table.γ i.1)) F) :=
    fun s w i ↦ permQueryLin table.G table.slot θ s i.1 w
  have hmap : table.toLinearCodedPIRScheme.P.map
        (fun ω ↦ (eA (U ω), eS (table.toLinearCodedPIRScheme.S ω))) =
      P'.map (fun ω ↦ (fInj (g ω.2 ω.1), ω.2)) := by
    change P'.map _ = P'.map _
    congr 1; funext ⟨w, s⟩
    refine Prod.ext (funext fun i ↦ ?_) rfl
    change Function.update zA i.1 (∑ j : Fin M, codedBlock table.G w i.1 j *
      (Function.update (0 : ∀ k : Fin N, Fin M → Matrix (Fin Ltilde) (Fin (table.γ k)) F)
        i.1 (permQueryMat table.slot θ s i.1)) i.1 j) = fInj (g s w) i
    rw [Function.update_self]; rfl
  have htrans : condEntropyBaseQ F (eA ∘ U) (eS ∘ table.toLinearCodedPIRScheme.S)
        table.toLinearCodedPIRScheme.P =
      condEntropyBaseQ F (fInj ∘ fun ω ↦ g ω.2 ω.1) (fun ω ↦ ω.2) P' := by
    rw [condEntropyBaseQ_def, condEntropyBaseQ_def, InformationTheory.condEntropyRVReal_def,
      InformationTheory.condEntropyRVReal_def]
    dsimp only [Function.comp_apply]; rw [hmap]
  rw [hdrop, ← condEntropyBaseQ_comp_equiv_left F eA
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable,
    ← condEntropyBaseQ_comp_equiv_right F eS
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable,
    htrans, condEntropyBaseQ_comp_injective_left hfInj Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable]
  refine condEntropyBaseQ_of_fiber_uniform hF
    (PMF.uniformFintype (Fin M → Equiv.Perm (Fin Ltilde))) g id (fun s ↦ ?_) hcard
  exact uniform_map_linearMap
    (LinearMap.pi fun (i : ↥Γ) ↦ permQueryLin table.G table.slot θ s i.1) (hsurj s)

/-- Exact access number $\omega = \sum_{i,j} \#\{c : \mathrm{slot}(0, i, c, j).\mathrm{isSome}\}$
for a `PermQueryTable`. -/
lemma PermQueryTable.accessNumber_eq {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [MeasurableSpace F] [MeasurableSingletonClass F] {M N K Ltilde : ℕ}
    (table : PermQueryTable F M N K Ltilde) (hM : 0 < M) :
    table.toLinearCodedPIRScheme.accessNumber =
      ∑ i : Fin N, ∑ j : Fin M,
        (Finset.univ.filter fun c : Fin (table.γ i) ↦ (table.slot ⟨0, hM⟩ i c j).isSome).card := by
  have hnz : ∀ (θ : Fin M) (s : Fin M → Equiv.Perm (Fin Ltilde)) (i : Fin N) (j : Fin M),
      nonzeroRows (F := F) (permQueryMat table.slot θ s i j) =
        (Finset.univ.filter fun c : Fin (table.γ i) ↦
          (table.slot ⟨0, hM⟩ i c j).isSome).card := by
    intro θ s i j
    rw [nonzeroRows_def]
    let S := Finset.univ.filter fun c : Fin (table.γ i) ↦ (table.slot θ i c j).isSome
    have hS_eq : S.card =
        (Finset.univ.filter fun c : Fin (table.γ i) ↦
          (table.slot ⟨0, hM⟩ i c j).isSome).card := by
      congr 1; ext c; dsimp only [S]
      simp [table.slot_supp θ ⟨0, hM⟩ i c j]
    rw [← hS_eq]
    symm
    refine Finset.card_bij (fun c hc ↦
        s j ((table.slot θ i c j).get (Finset.mem_filter.mp hc).2)) ?_ ?_ ?_
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro hrow
      have hent : permQueryMat (F := F) table.slot θ s i j
          (s j ((table.slot θ i c j).get (Finset.mem_filter.mp hc).2)) c = 0 := by
        simpa using congrFun hrow c
      have h1 : permQueryMat (F := F) table.slot θ s i j
          (s j ((table.slot θ i c j).get (Finset.mem_filter.mp hc).2)) c = 1 := by
        simp [permQueryMat, Option.some_get]
      exact one_ne_zero (h1.symm.trans hent)
    · intro c₁ hc₁ c₂ hc₂ heq
      have hget : (table.slot θ i c₁ j).get (Finset.mem_filter.mp hc₁).2 =
          (table.slot θ i c₂ j).get (Finset.mem_filter.mp hc₂).2 := (s j).injective heq
      exact table.slot_inj θ i j c₁ c₂ _
        (Option.some_get (Finset.mem_filter.mp hc₁).2).symm
        (hget ▸ (Option.some_get (Finset.mem_filter.mp hc₂).2).symm)
    · intro r hr
      have hrow := (Finset.mem_filter.mp hr).2
      obtain ⟨c, hc⟩ : ∃ c : Fin (table.γ i),
          permQueryMat (F := F) table.slot θ s i j r c ≠ 0 := by
        by_contra h; push Not at h; exact hrow (funext h)
      have hmap : Option.map (s j) (table.slot θ i c j) = some r := by
        by_contra hne; apply hc
        simp only [permQueryMat, Matrix.of_apply]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
      have hsome : (table.slot θ i c j).isSome := by
        cases hopt : table.slot θ i c j <;> simp_all
      refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hsome⟩, ?_⟩
      have hget := hmap
      rw [← Option.some_get hsome, Option.map_some, Option.some.injEq] at hget
      exact hget
  rw [LinearCodedPIRScheme.accessNumber_def]
  let C := ∑ i : Fin N, ∑ j : Fin M,
    (Finset.univ.filter fun c : Fin (table.γ i) ↦ (table.slot ⟨0, hM⟩ i c j).isSome).card
  have hinner : ∀ θ : Fin M,
      (Finset.univ.sup fun s : table.toLinearCodedPIRScheme.Seed ↦
        if table.toLinearCodedPIRScheme.pS s ≠ 0 then
          ∑ i : Fin N, ∑ j : Fin M, nonzeroRows (table.toLinearCodedPIRScheme.queryMat θ s i j)
        else 0) = C := fun θ ↦ by
    have hconst : ∀ s : table.toLinearCodedPIRScheme.Seed,
        (if table.toLinearCodedPIRScheme.pS s ≠ 0 then
          ∑ i : Fin N, ∑ j : Fin M, nonzeroRows (table.toLinearCodedPIRScheme.queryMat θ s i j)
        else 0) = C := fun s ↦ by
      let s' : Fin M → Equiv.Perm (Fin Ltilde) := s
      have hp : table.toLinearCodedPIRScheme.pS s ≠ 0 := by
        change PMF.uniformFintype (Fin M → Equiv.Perm (Fin Ltilde)) s' ≠ 0
        rw [PMF.uniformFintype_apply, ne_eq, ENNReal.inv_eq_zero]
        exact ENNReal.natCast_ne_top _
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp h)]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hnz θ s' i j
    simp_rw [hconst]
    exact Finset.sup_const ⟨(fun _ ↦ 1 : Fin M → Equiv.Perm (Fin Ltilde)), Finset.mem_univ _⟩ C
  simp_rw [hinner]; exact Finset.sup_const ⟨⟨0, hM⟩, Finset.mem_univ _⟩ C

/-- Lift a record-$0$ decoder `decode₀` across arbitrary desired record indices `θ` via record
swapping `Equiv.swap 0 θ` and server-answer column permutation `colPerm θ i`. -/
lemma decode_via_colPerm {F : Type} [Field F] {M N K Ltilde : ℕ}
    (hM : 0 < M) (G : Matrix (Fin K) (Fin N) F) {γ : Fin N → ℕ}
    (slot₀ : ∀ i : Fin N, Fin (γ i) → Fin M → Option (Fin Ltilde))
    (colPerm : Fin M → ∀ i : Fin N, Equiv.Perm (Fin (γ i)))
    (decode₀ : (∀ i : Fin N, Matrix (Fin 1) (Fin (γ i)) F) →
      (Fin M → Equiv.Perm (Fin Ltilde)) → Matrix (Fin K) (Fin Ltilde) F)
    (hdec₀ : ∀ (w' : Fin M → Matrix (Fin K) (Fin Ltilde) F)
      (s' : Fin M → Equiv.Perm (Fin Ltilde)),
      decode₀ (fun i ↦ ∑ j : Fin M, codedBlock G w' i j *
        permQueryMat (M := M) (fun _ ↦ slot₀) ⟨0, hM⟩ s' i j) s' = w' ⟨0, hM⟩)
    (θ : Fin M) (w : Fin M → Matrix (Fin K) (Fin Ltilde) F)
    (s : Fin M → Equiv.Perm (Fin Ltilde)) :
    decode₀
      (fun i ↦ Matrix.of fun (_ : Fin 1) (c : Fin (γ i)) ↦
        (∑ j : Fin M, (codedBlock G w i j *
          permQueryMat (M := M)
            (fun θ' i c' j ↦ slot₀ i (colPerm θ' i c') (Equiv.swap ⟨0, hM⟩ θ' j))
            θ s i j : Matrix (Fin 1) (Fin (γ i)) F)) 0 ((colPerm θ i).symm c))
      (fun j ↦ s (Equiv.swap ⟨0, hM⟩ θ j)) = w θ := by
  let σ : Equiv.Perm (Fin M) := Equiv.swap ⟨0, hM⟩ θ
  let w' : Fin M → Matrix (Fin K) (Fin Ltilde) F := fun j ↦ w (σ j)
  let s' : Fin M → Equiv.Perm (Fin Ltilde) := fun j ↦ s (σ j)
  have harg : (fun i : Fin N ↦ Matrix.of fun (_ : Fin 1) (c : Fin (γ i)) ↦
      (∑ j : Fin M, (codedBlock G w i j *
        permQueryMat (M := M)
          (fun θ' i c' j ↦ slot₀ i (colPerm θ' i c') (Equiv.swap ⟨0, hM⟩ θ' j))
          θ s i j : Matrix (Fin 1) (Fin (γ i)) F)) 0 ((colPerm θ i).symm c)) =
      (fun i : Fin N ↦ ∑ j : Fin M, codedBlock G w' i j *
        permQueryMat (M := M) (fun _ ↦ slot₀) ⟨0, hM⟩ s' i j) := by
    funext i; ext r0 c; fin_cases r0; simp only [Matrix.of_apply]
    change (∑ j : Fin M, (codedBlock G w i j * permQueryMat (M := M)
          (fun θ' i c' j ↦ slot₀ i (colPerm θ' i c') (Equiv.swap ⟨0, hM⟩ θ' j))
          θ s i j : Matrix (Fin 1) (Fin (γ i)) F)) 0 ((colPerm θ i).symm c) =
      (∑ j : Fin M, (codedBlock G w' i j *
        permQueryMat (M := M) (fun _ ↦ slot₀) ⟨0, hM⟩ s' i j :
        Matrix (Fin 1) (Fin (γ i)) F)) 0 c
    rw [permQueryMat_mul_eq, permQueryMat_mul_eq]; symm
    refine Fintype.sum_equiv σ _ _ fun j ↦ ?_
    simp [σ, Equiv.apply_symm_apply, w', s']
  rw [harg]
  exact (hdec₀ w' s').trans (by simp [w', σ])

end PermQueryFramework

end Papers.arxiv_1712_02466
