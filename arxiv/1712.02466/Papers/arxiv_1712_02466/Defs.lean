module

public import PaperLib.InformationTheory.Coding.SingletonBound
public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.Polymatroid
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Foundations and Definitions for Coded Private Information Retrieval

Base-$q$ Shannon entropy calculus, MDS generator matrix characterizations, the information-theoretic
model of coded private information retrieval (PIR) over $[N, K]$ MDS coded non-colluding servers,
linear coded PIR schemes, sub-packetization, access number, and row-wise matrix vectorization.

## Main declarations

- `entropyBaseQ`, `condEntropyBaseQ`, `subsetEntropyBaseQ`: base-$q$ discrete Shannon entropy,
  conditional entropy, and subset joint entropy over a finite field `F`.
- `IsMDSGeneratorMatrix`: predicate characterizing full-row-rank generator matrices of $[N, K]$
  MDS linear codes via `TauCeti.IsMDS`.
- `CodedPIRScheme`, `CodedPIRScheme.downloadSize`, `CodedPIRScheme.pirRate`, `codedPIRCapacity`,
  `CodedPIRScheme.IsCapacityAchieving`: information-theoretic coded PIR model and capacity
  (`Definition 1`).
- `LinearCodedPIRScheme`, `nonzeroRows`, `LinearCodedPIRScheme.accessNumber`,
  `LinearCodedPIRScheme.IsSubQueryRankInvariant`: linear coded PIR model, sub-packetization
  $L = K\tilde{L}$, and access number $\omega$ (`Definition 2`, Eqs. (7)–(8)).
- `vecRow`, `subQueryMatrix`: row-major matrix vectorization and sub-query Kronecker block
  matrices (`Section 3.2`, Eq. (23)).

## Source correspondence

In `SCIS_coded_Scheme.tex` (`arXiv:1712.02466v1`):
- Section 2.1: `entropyBaseQ`, `condEntropyBaseQ`, `IsMDSGeneratorMatrix`,
  `CodedPIRScheme`, `CodedPIRScheme.storedData`, `CodedPIRScheme.Q_rv`, `CodedPIRScheme.Q_all`,
  `CodedPIRScheme.A_rv` (Eqs. (1)–(6)).
- Definition 1: `CodedPIRScheme.downloadSize`, `CodedPIRScheme.pirRate`,
  `codedPIRCapacity`, `CodedPIRScheme.IsCapacityAchieving`.
- Definition 2 (Eqs. (7)–(8)): `LinearCodedPIRScheme`, `nonzeroRows`,
  `LinearCodedPIRScheme.accessNumber`.
- Section 3.2 (Eq. (23)): `vecRow`, `subQueryMatrix`.
-/

@[expose] public section

open scoped BigOperators ENNReal Matrix Kronecker
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_1712_02466

open scoped Papers.arxiv_1712_02466

/-- Scoped measurable space instance on matrices, induced from function spaces. -/
scoped instance instMeasurableSpaceMatrix {m n α : Type*} [MeasurableSpace α] :
    MeasurableSpace (Matrix m n α) :=
  inferInstanceAs (MeasurableSpace (m → n → α))

/-- Scoped measurable singleton class on finite-indexed matrices. -/
scoped instance instMeasurableSingletonClassMatrix {m n α : Type*} [Finite m] [Finite n]
    [MeasurableSpace α] [MeasurableSingletonClass α] :
    MeasurableSingletonClass (Matrix m n α) :=
  inferInstanceAs (MeasurableSingletonClass (m → n → α))

/-! ### Base-$q$ Shannon entropy and conditional entropy -/

section BaseQEntropy

variable (F : Type*) [Fintype F]
variable {Ω X Y Z I : Type*} [MeasurableSpace Ω]
  [Fintype X] [MeasurableSpace X]
  [Fintype Y] [MeasurableSpace Y]
  [Fintype Z] [MeasurableSpace Z]

/-- Base-$q$ discrete Shannon entropy $H_q(U) = H_{\mathbb{R}}(U) / \log |F|$ of a random
variable `U : Ω → X` under `P`. -/
noncomputable def entropyBaseQ (U : Ω → X) (P : Measure Ω) : ℝ :=
  InformationTheory.shannonEntropyRVReal U P / Real.log (Fintype.card F)

/-- Definitional unfolding of `entropyBaseQ`. -/
lemma entropyBaseQ_def (U : Ω → X) (P : Measure Ω) :
    entropyBaseQ F U P =
      InformationTheory.shannonEntropyRVReal U P / Real.log (Fintype.card F) := rfl

/-- Base-$q$ conditional Shannon entropy $H_q(U \mid V) = H_{\mathbb{R}}(U \mid V) / \log |F|$. -/
noncomputable def condEntropyBaseQ (U : Ω → X) (V : Ω → Y) (P : Measure Ω) : ℝ :=
  InformationTheory.condEntropyRVReal U V P / Real.log (Fintype.card F)

/-- Definitional unfolding of `condEntropyBaseQ`. -/
lemma condEntropyBaseQ_def (U : Ω → X) (V : Ω → Y) (P : Measure Ω) :
    condEntropyBaseQ F U V P =
      InformationTheory.condEntropyRVReal U V P / Real.log (Fintype.card F) := rfl

/-- Base-$q$ subset joint Shannon entropy $H_q((U_i)_{i \in S})$ of an indexed tuple of random
variables. -/
noncomputable def subsetEntropyBaseQ {E : I → Type*} [∀ i, Fintype (E i)]
    [∀ i, MeasurableSpace (E i)] (U : ∀ i : I, Ω → E i) (P : Measure Ω) (S : Finset I) : ℝ :=
  InformationTheory.subsetEntropyRVReal U P S / Real.log (Fintype.card F)

/-- Definitional unfolding of `subsetEntropyBaseQ`. -/
lemma subsetEntropyBaseQ_def {E : I → Type*} [∀ i, Fintype (E i)]
    [∀ i, MeasurableSpace (E i)] (U : ∀ i : I, Ω → E i) (P : Measure Ω) (S : Finset I) :
    subsetEntropyBaseQ F U P S =
      InformationTheory.subsetEntropyRVReal U P S / Real.log (Fintype.card F) := rfl

/-- Positivity of `Real.log (Fintype.card F)` when `2 ≤ Fintype.card F`. -/
private lemma log_card_pos (hF : 2 ≤ Fintype.card F) : 0 < Real.log (Fintype.card F) :=
  Real.log_pos (by exact_mod_cast (by omega : 1 < Fintype.card F))

/-- Base-$q$ Shannon entropy is nonnegative. -/
lemma entropyBaseQ_nonneg (hF : 2 ≤ Fintype.card F) (U : Ω → X) (P : Measure Ω)
    [IsProbabilityMeasure P] : 0 ≤ entropyBaseQ F U P :=
  div_nonneg (InformationTheory.shannonEntropyReal_nonneg _) (log_card_pos F hF).le

/-- Base-$q$ conditional Shannon entropy is nonnegative. -/
lemma condEntropyBaseQ_nonneg (hF : 2 ≤ Fintype.card F)
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (U : Ω → X) (V : Ω → Y) (P : Measure Ω)
    [IsProbabilityMeasure P] : 0 ≤ condEntropyBaseQ F U V P :=
  div_nonneg (InformationTheory.condEntropyRVReal_nonneg U V P) (log_card_pos F hF).le

/-- Deterministic function of the conditioning variable has zero base-$q$ conditional entropy. -/
@[simp] lemma condEntropyBaseQ_comp_self [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    {g : Y → X} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hg : Measurable g) (hV : AEMeasurable V P) :
    condEntropyBaseQ F (g ∘ V) V P = 0 := by
  rw [condEntropyBaseQ_def, InformationTheory.condEntropyRVReal_comp_self hg hV, zero_div]

/-- Base-$q$ conditional entropy of a constant random variable vanishes. -/
@[simp] lemma condEntropyBaseQ_const_left [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (c : X) {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P] (hV : AEMeasurable V P) :
    condEntropyBaseQ F (fun _ : Ω ↦ c) V P = 0 := by
  rw [condEntropyBaseQ_def, InformationTheory.condEntropyRVReal_const_left c hV, zero_div]

/-- Conditioning a random variable on a constant leaves its base-$q$ entropy unchanged. -/
@[simp] lemma condEntropyBaseQ_const_right [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    {U : Ω → X} (c : Y) {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P) :
    condEntropyBaseQ F U (fun _ : Ω ↦ c) P = entropyBaseQ F U P := by
  rw [condEntropyBaseQ_def, InformationTheory.condEntropyRVReal_const_right c hU, entropyBaseQ_def]

/-- Binary chain rule for base-$q$ Shannon entropy. -/
lemma entropyBaseQ_prod_eq_right [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsFiniteMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    entropyBaseQ F (fun ω ↦ (U ω, V ω)) P =
      entropyBaseQ F V P + condEntropyBaseQ F U V P := by
  rw [entropyBaseQ_def, InformationTheory.shannonEntropyRVReal_prod_eq_right hU hV, add_div,
    entropyBaseQ_def, condEntropyBaseQ_def]

/-- Conditional chain rule for base-$q$ Shannon entropy. -/
lemma condEntropyBaseQ_prod_left [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    [MeasurableSingletonClass Z] {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω}
    [IsFiniteMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    condEntropyBaseQ F (fun ω ↦ (U ω, V ω)) W P =
      condEntropyBaseQ F V W P + condEntropyBaseQ F U (fun ω ↦ (V ω, W ω)) P := by
  rw [condEntropyBaseQ_def, InformationTheory.condEntropyRVReal_prod_left hU hV hW, add_div,
    condEntropyBaseQ_def, condEntropyBaseQ_def]

/-- Conditioning reduces base-$q$ Shannon entropy. -/
lemma condEntropyBaseQ_le_entropyBaseQ (hF : 2 ≤ Fintype.card F)
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    condEntropyBaseQ F U V P ≤ entropyBaseQ F U P :=
  div_le_div_of_nonneg_right (InformationTheory.condEntropyRVReal_le_shannonEntropyRVReal hU hV)
    (log_card_pos F hF).le

/-- Independent random variables satisfy $H_q(U \mid V) = H_q(U)$. -/
lemma condEntropyBaseQ_eq_entropyBaseQ_of_indepFun
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hind : U ⟂ᵢ[P] V) :
    condEntropyBaseQ F U V P = entropyBaseQ F U P := by
  rw [condEntropyBaseQ_def,
    (InformationTheory.condEntropyRVReal_eq_shannonEntropyRVReal_iff hU hV).mpr hind,
    entropyBaseQ_def]

/-- Adding an observation cannot increase base-$q$ conditional entropy. -/
lemma condEntropyBaseQ_prod_right_le (hF : 2 ≤ Fintype.card F)
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y] [MeasurableSingletonClass Z]
    {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    condEntropyBaseQ F U (fun ω ↦ (V ω, W ω)) P ≤ condEntropyBaseQ F U W P :=
  div_le_div_of_nonneg_right (InformationTheory.condEntropyRVReal_prod_right_le hU hV hW)
    (log_card_pos F hF).le

/-- Data processing on the conditioning variable for base-$q$ conditional entropy. -/
lemma condEntropyBaseQ_le_comp_right (hF : 2 ≤ Fintype.card F)
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y] [MeasurableSingletonClass Z]
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) {h : Y → Z} (hh : Measurable h) :
    condEntropyBaseQ F U V P ≤ condEntropyBaseQ F U (h ∘ V) P :=
  div_le_div_of_nonneg_right (InformationTheory.condEntropyRVReal_le_comp_right hU hV hh)
    (log_card_pos F hF).le

/-- Invariance of `entropyBaseQ` under measurable equivalences on the target alphabet. -/
lemma entropyBaseQ_comp_equiv [MeasurableSingletonClass Y]
    (e : X ≃ᵐ Y) {U : Ω → X} {P : Measure Ω} (hU : AEMeasurable U P) :
    entropyBaseQ F (e ∘ U) P = entropyBaseQ F U P := by
  rw [entropyBaseQ_def, InformationTheory.shannonEntropyRVReal_comp_equiv e hU, entropyBaseQ_def]

/-- Invariance of `condEntropyBaseQ` under measurable equivalences on the first variable. -/
lemma condEntropyBaseQ_comp_equiv_left [MeasurableSingletonClass Y]
    [MeasurableSingletonClass Z] (e : X ≃ᵐ Z) {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    condEntropyBaseQ F (e ∘ U) V P = condEntropyBaseQ F U V P := by
  rw [condEntropyBaseQ_def, InformationTheory.condEntropyRVReal_comp_equiv_left e hU hV,
    condEntropyBaseQ_def]

/-- Invariance of `condEntropyBaseQ` under measurable equivalences on the conditioning variable. -/
lemma condEntropyBaseQ_comp_equiv_right [MeasurableSingletonClass X]
    [MeasurableSingletonClass Z] (e : Y ≃ᵐ Z) {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    condEntropyBaseQ F U (e ∘ V) P = condEntropyBaseQ F U V P := by
  rw [condEntropyBaseQ_def, InformationTheory.condEntropyRVReal_comp_equiv_right e hU hV,
    condEntropyBaseQ_def]

/-- Base-$q$ entropy of a uniform random variable on a finite type of cardinality `|F| ^ m`
equals `m`. -/
lemma entropyBaseQ_eq_nat_of_map_uniformFintype (hF : 2 ≤ Fintype.card F)
    [MeasurableSingletonClass X] [Nonempty X] {m : ℕ} (hcard : Fintype.card X = Fintype.card F ^ m)
    {U : Ω → X} {P : Measure Ω} (hmap : P.map U = (PMF.uniformFintype X).toMeasure) :
    entropyBaseQ F U P = m := by
  have hlog : Real.log (Fintype.card F) ≠ 0 := (log_card_pos F hF).ne'
  rw [entropyBaseQ_def, InformationTheory.shannonEntropyRVReal_def, hmap,
    InformationTheory.shannonEntropyReal_toMeasure,
    (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype X)).mpr rfl,
    hcard, Nat.cast_pow, Real.log_pow, mul_div_cancel_right₀ _ hlog]

end BaseQEntropy

/-! ### MDS generator matrices -/

section MDSGenerator

variable {F : Type*} [Field F] [DecidableEq F] {K N : ℕ}

/-- A matrix `G : Matrix (Fin K) (Fin N) F` is a full-row-rank generator matrix of an $[N, K]$
MDS linear code over `F` if its rows are linearly independent and `G.generatedBy` satisfies
`TauCeti.IsMDS`. -/
def IsMDSGeneratorMatrix (G : Matrix (Fin K) (Fin N) F) : Prop :=
  LinearIndependent F G.row ∧ TauCeti.IsMDS G.generatedBy

/-- Definitional unfolding of `IsMDSGeneratorMatrix`. -/
lemma isMDSGeneratorMatrix_def (G : Matrix (Fin K) (Fin N) F) :
    IsMDSGeneratorMatrix G = (LinearIndependent F G.row ∧ TauCeti.IsMDS G.generatedBy) := rfl

/-- When `1 ≤ K`, `IsMDSGeneratorMatrix G` holds if and only if `G` has linearly independent rows
and every `K`-element subset of columns of `G` is linearly independent over `F`. -/
lemma isMDSGeneratorMatrix_iff_linearIndepOn_col (hK : 1 ≤ K) (G : Matrix (Fin K) (Fin N) F) :
    IsMDSGeneratorMatrix G ↔
      LinearIndependent F G.row ∧
        ∀ s : Set (Fin N), s.ncard = K → LinearIndepOn F G.col s := by
  constructor
  · rintro ⟨hli, hmds⟩
    refine ⟨hli, ?_⟩
    have hfinrk : Module.finrank F G.generatedBy = K := by
      have hcard := TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
        (Matrix.isGeneratorMatrix_generatedBy G) hli
      simpa using hcard.symm
    have hcol := (TauCeti.LinearCode.isMDS_iff_linearIndepOn_col_of_isGeneratorMatrix
      hmds.ne_bot (Matrix.isGeneratorMatrix_generatedBy G) hli).mp hmds
    intro s hs
    exact hcol s (hs.trans hfinrk.symm)
  · rintro ⟨hli, hcols⟩
    have hfinrk : Module.finrank F G.generatedBy = K := by
      have hcard := TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
        (Matrix.isGeneratorMatrix_generatedBy G) hli
      simpa using hcard.symm
    have hne : G.generatedBy ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hfinrk
      omega
    refine ⟨hli, (TauCeti.LinearCode.isMDS_iff_linearIndepOn_col_of_isGeneratorMatrix
      hne (Matrix.isGeneratorMatrix_generatedBy G) hli).mpr ?_⟩
    intro s hs
    exact hcols s (hs.trans hfinrk)

/-- For an $[N, K]$ MDS generator matrix with `1 ≤ K`, every $K$-element `Finset` of server
columns indexed by `e : Fin K ≃ Γ` induces an invertible `K × K` submatrix of `G`. -/
lemma IsMDSGeneratorMatrix.isUnit_submatrix {G : Matrix (Fin K) (Fin N) F}
    (hMDS : IsMDSGeneratorMatrix G) (hK : 1 ≤ K) {Γ : Finset (Fin N)} (e : Fin K ≃ Γ) :
    IsUnit (G.submatrix id (fun k : Fin K ↦ (e k).1)) := by
  have hΓ : Γ.card = K := by
    have := Fintype.card_congr e
    simpa using this.symm
  have hcols := ((isMDSGeneratorMatrix_iff_linearIndepOn_col hK G).mp hMDS).2
  have hli_set : LinearIndepOn F G.col (Γ : Set (Fin N)) :=
    hcols (Γ : Set (Fin N)) (by rwa [Set.ncard_coe_finset])
  have hli_fun : LinearIndependent F (fun k : Fin K ↦ G.col (e k).1) :=
    hli_set.linearIndependent.comp e e.injective
  have hdet : (G.submatrix id (fun k : Fin K ↦ (e k).1)).det ≠ 0 := by
    intro hdet0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    apply hv0
    ext k
    exact Fintype.linearIndependent_iff.mp hli_fun v (by
      ext r
      have hr := congrFun hv r
      simpa [Matrix.mulVec, dotProduct, mul_comm] using hr) k
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)

/-- Every column of an $[N, K]$ MDS generator matrix with `1 ≤ K` is nonzero. -/
lemma IsMDSGeneratorMatrix.col_ne_zero {G : Matrix (Fin K) (Fin N) F}
    (hMDS : IsMDSGeneratorMatrix G) (hK : 1 ≤ K) (i : Fin N) : G.col i ≠ 0 := by
  have hKN : K ≤ N := by
    have hle := hMDS.1.fintype_card_le_finrank
    simpa using hle
  obtain ⟨s, his, hs⟩ := Finset.exists_superset_card_eq (s := ({i} : Finset (Fin N))) (n := K)
    (by simp [hK]) (by simp [hKN])
  have hcols := ((isMDSGeneratorMatrix_iff_linearIndepOn_col hK G).mp hMDS).2
  exact (hcols (s : Set (Fin N)) (by rwa [Set.ncard_coe_finset])).ne_zero
    (Finset.mem_coe.mpr (Finset.singleton_subset_iff.mp his))

end MDSGenerator

/-! ### Coded PIR model and linear coded PIR schemes -/

section CodedPIRModel

/-- Information-theoretic model of a coded PIR scheme (`Section 2.1`) storing
`M` records of size `L = K * Ltilde` over a finite field `F` across `N` non-colluding servers
using an `[N, K]` MDS generator matrix `G`. -/
structure CodedPIRScheme (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    [MeasurableSpace F] [MeasurableSingletonClass F]
    (M N K Ltilde : ℕ) where
  /-- Underlying finite sample space. -/
  Ω : Type
  /-- Finite type instance on sample space `Ω`. -/
  [fintypeΩ : Fintype Ω]
  /-- Measurable space instance on sample space `Ω`. -/
  [measΩ : MeasurableSpace Ω]
  /-- Measurable singleton class on sample space `Ω`. -/
  [singΩ : MeasurableSingletonClass Ω]
  /-- Probability measure on `Ω`. -/
  P : Measure Ω
  /-- Probability measure instance for `P`. -/
  [isProbP : IsProbabilityMeasure P]
  /-- Finite alphabet of local user randomness $\mathcal{S}$. -/
  Seed : Type
  /-- Finite type instance on user randomness `Seed`. -/
  [fintypeSeed : Fintype Seed]
  /-- Measurable space instance on user randomness `Seed`. -/
  [measSeed : MeasurableSpace Seed]
  /-- Measurable singleton class on user randomness `Seed`. -/
  [singSeed : MeasurableSingletonClass Seed]
  /-- Finite alphabet of user queries $\mathcal{Q}_\theta^{(i)}$. -/
  Query : Type
  /-- Finite type instance on server query alphabet `Query`. -/
  [fintypeQuery : Fintype Query]
  /-- Measurable space instance on server query alphabet `Query`. -/
  [measQuery : MeasurableSpace Query]
  /-- Measurable singleton class on server query alphabet `Query`. -/
  [singQuery : MeasurableSingletonClass Query]
  /-- Finite alphabet of server answers $\mathcal{A}_\theta^{(i)}$. -/
  Answer : Type
  /-- Finite type instance on server answer alphabet `Answer`. -/
  [fintypeAnswer : Fintype Answer]
  /-- Measurable space instance on server answer alphabet `Answer`. -/
  [measAnswer : MeasurableSpace Answer]
  /-- Measurable singleton class on server answer alphabet `Answer`. -/
  [singAnswer : MeasurableSingletonClass Answer]
  /-- Generator matrix $G \in F^{K \times N}$ of the $[N, K]$ MDS storage code. -/
  G : Matrix (Fin K) (Fin N) F
  /-- `G` generates an $[N, K]$ MDS linear code. -/
  hMDS : IsMDSGeneratorMatrix G
  /-- The $M$ independent uniform records $\mathcal{W}_1, \dots, \mathcal{W}_M \in
  F^{K \times \tilde{L}}$. -/
  W : Fin M → Ω → Matrix (Fin K) (Fin Ltilde) F
  /-- The user's private random resource $\mathcal{S}$. -/
  S : Ω → Seed
  /-- Marginal distribution of the user's private randomness $\mathcal{S}$. -/
  pS : PMF Seed
  /-- Records $\mathcal{W}_{[M]}$ are uniformly distributed and independent of $\mathcal{S}$. -/
  law_W_S :
    P.map (fun ω ↦ (fun j : Fin M ↦ W j ω, S ω)) =
      ((PMF.uniformFintype (Fin M → Matrix (Fin K) (Fin Ltilde) F)).prod pS).toMeasure
  /-- Deterministic query function
  $\mathrm{Que}(\theta, s) = (Q_\theta^{(1)}, \dots, Q_\theta^{(N)})$. -/
  que : Fin M → Seed → Fin N → Query
  /-- Deterministic answer function $\mathrm{Ans}^{(i)}(q, C^{(i)})$ for server `i`. -/
  ans : Fin N → Query → (Fin M → Matrix (Fin 1) (Fin Ltilde) F) → Answer
  /-- Correctness (Eq. (4)):
  $H_q(\mathcal{W}_\theta \mid \mathcal{A}_\theta^{[N]},
  \mathcal{Q}_\theta^{[N]}, \mathcal{S}) = 0$. -/
  correctness :
    ∀ θ : Fin M,
      condEntropyBaseQ F (W θ)
        (fun ω ↦ (fun i : Fin N ↦ ans i (que θ (S ω) i)
          (fun j : Fin M ↦ Matrix.of fun (_ : Fin 1) (c : Fin Ltilde) ↦
            ∑ r : Fin K, G r i * W j ω r c),
          fun i : Fin N ↦ que θ (S ω) i, S ω)) P = 0
  /-- Privacy (Eq. (6)): for each server `i`, the distribution of
  $(\mathcal{Q}_\theta^{(i)}, \mathcal{A}_\theta^{(i)}, \mathcal{C}^{(i)})$ is independent of
  $\theta$. -/
  privacy :
    ∀ (i : Fin N) (θ θ' : Fin M),
      P.map (fun ω ↦ (que θ (S ω) i,
        ans i (que θ (S ω) i)
          (fun j : Fin M ↦ Matrix.of fun (_ : Fin 1) (c : Fin Ltilde) ↦
            ∑ r : Fin K, G r i * W j ω r c),
        fun j : Fin M ↦ Matrix.of fun (_ : Fin 1) (c : Fin Ltilde) ↦
          ∑ r : Fin K, G r i * W j ω r c)) =
      P.map (fun ω ↦ (que θ' (S ω) i,
        ans i (que θ' (S ω) i)
          (fun j : Fin M ↦ Matrix.of fun (_ : Fin 1) (c : Fin Ltilde) ↦
            ∑ r : Fin K, G r i * W j ω r c),
        fun j : Fin M ↦ Matrix.of fun (_ : Fin 1) (c : Fin Ltilde) ↦
          ∑ r : Fin K, G r i * W j ω r c))

attribute [scoped instance] CodedPIRScheme.fintypeΩ CodedPIRScheme.measΩ CodedPIRScheme.singΩ
  CodedPIRScheme.isProbP CodedPIRScheme.fintypeSeed CodedPIRScheme.measSeed
  CodedPIRScheme.singSeed CodedPIRScheme.fintypeQuery CodedPIRScheme.measQuery
  CodedPIRScheme.singQuery CodedPIRScheme.fintypeAnswer CodedPIRScheme.measAnswer
  CodedPIRScheme.singAnswer

namespace CodedPIRScheme

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
  [MeasurableSpace F] [MeasurableSingletonClass F] {M N K Ltilde : ℕ}
variable (P_sch : CodedPIRScheme F M N K Ltilde)

/-- Coded symbol block
$\mathcal{C}_j^{(i)} = \mathbf{g}_i^\top \mathcal{W}_j \in F^{1 \times \tilde{L}}$
stored at server `i` for record `j`. -/
def storedData (i : Fin N) (j : Fin M) (ω : P_sch.Ω) : Matrix (Fin 1) (Fin Ltilde) F :=
  Matrix.of fun (_ : Fin 1) (c : Fin Ltilde) ↦ ∑ r : Fin K, P_sch.G r i * P_sch.W j ω r c

/-- Evaluation of `storedData` at column `c`. -/
@[simp] lemma storedData_apply (i : Fin N) (j : Fin M) (ω : P_sch.Ω) (r : Fin 1) (c : Fin Ltilde) :
    P_sch.storedData i j ω r c = ∑ k : Fin K, P_sch.G k i * P_sch.W j ω k c := rfl

/-- Query random variable
$\mathcal{Q}_\theta^{(i)}(\omega) = \mathrm{Que}(\theta, \mathcal{S}(\omega))_i$. -/
def Q_rv (θ : Fin M) (i : Fin N) (ω : P_sch.Ω) : P_sch.Query :=
  P_sch.que θ (P_sch.S ω) i

/-- Evaluation of `Q_rv`. -/
@[simp] lemma Q_rv_apply (θ : Fin M) (i : Fin N) (ω : P_sch.Ω) :
    P_sch.Q_rv θ i ω = P_sch.que θ (P_sch.S ω) i := rfl

/-- Full query ensemble $\mathcal{Q} = ((\mathcal{Q}_\theta^{(i)})_{\theta, i}, \mathcal{S})$. -/
def Q_all (ω : P_sch.Ω) : (Fin M × Fin N → P_sch.Query) × P_sch.Seed :=
  (fun p ↦ P_sch.Q_rv p.1 p.2 ω, P_sch.S ω)

/-- Evaluation of `Q_all`. -/
@[simp] lemma Q_all_apply (ω : P_sch.Ω) :
    P_sch.Q_all ω = (fun p ↦ P_sch.Q_rv p.1 p.2 ω, P_sch.S ω) := rfl

/-- Answer random variable
$\mathcal{A}_\theta^{(i)}(\omega) =
\mathrm{Ans}^{(i)}(\mathcal{Q}_\theta^{(i)}(\omega), \mathcal{C}^{(i)}(\omega))$. -/
def A_rv (θ : Fin M) (i : Fin N) (ω : P_sch.Ω) : P_sch.Answer :=
  P_sch.ans i (P_sch.Q_rv θ i ω) (fun j ↦ P_sch.storedData i j ω)

/-- Evaluation of `A_rv`. -/
@[simp] lemma A_rv_apply (θ : Fin M) (i : Fin N) (ω : P_sch.Ω) :
    P_sch.A_rv θ i ω = P_sch.ans i (P_sch.Q_rv θ i ω) (fun j ↦ P_sch.storedData i j ω) := rfl

/-- Sub-packetization $L = K \tilde{L}$ of a coded PIR scheme. -/
def subpacketization (_P_sch : CodedPIRScheme F M N K Ltilde) : ℕ := K * Ltilde

/-- Definitional unfolding of `subpacketization`. -/
lemma subpacketization_def : P_sch.subpacketization = K * Ltilde := rfl

/-- Download size $D(\theta) = \sum_{i=1}^N H_q(\mathcal{A}_\theta^{(i)})$ (`Definition 1`). -/
noncomputable def downloadSize (θ : Fin M) : ℝ :=
  ∑ i : Fin N, entropyBaseQ F (P_sch.A_rv θ i) P_sch.P

/-- Definitional unfolding of `downloadSize`. -/
lemma downloadSize_def (θ : Fin M) :
    P_sch.downloadSize θ = ∑ i : Fin N, entropyBaseQ F (P_sch.A_rv θ i) P_sch.P := rfl

/-- Download size is independent of the desired record index $\theta$ by privacy. -/
lemma downloadSize_eq (θ θ' : Fin M) :
    P_sch.downloadSize θ = P_sch.downloadSize θ' := by
  rw [downloadSize_def, downloadSize_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpriv := P_sch.privacy i θ θ'
  have hmap : P_sch.P.map (P_sch.A_rv θ i) = P_sch.P.map (P_sch.A_rv θ' i) := by
    have h1 := congrArg (Measure.map (fun t : P_sch.Query × P_sch.Answer ×
      (Fin M → Matrix (Fin 1) (Fin Ltilde) F) ↦ t.2.1)) hpriv
    rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete] at h1
    exact h1
  rw [entropyBaseQ_def, entropyBaseQ_def, InformationTheory.shannonEntropyRVReal_def,
    InformationTheory.shannonEntropyRVReal_def, hmap]

/-- PIR rate $\mathcal{R}(\theta) = L / D(\theta)$ (`Definition 1`). -/
noncomputable def pirRate (θ : Fin M) : ℝ :=
  (P_sch.subpacketization : ℝ) / P_sch.downloadSize θ

/-- Definitional unfolding of `pirRate`. -/
lemma pirRate_def (θ : Fin M) :
    P_sch.pirRate θ = (P_sch.subpacketization : ℝ) / P_sch.downloadSize θ := rfl

end CodedPIRScheme

/-- Capacity $\mathcal{C}_{\mathrm{C-PIR}} = \left(\sum_{i=0}^{M-1} (K/N)^i\right)^{-1}$ of
$[N, K]$ MDS coded PIR with $M$ records (`Theorem 1`). -/
noncomputable def codedPIRCapacity (M N K : ℕ) : ℝ :=
  (∑ i ∈ Finset.range M, ((K : ℝ) / (N : ℝ)) ^ i)⁻¹

/-- Definitional unfolding of `codedPIRCapacity`. -/
lemma codedPIRCapacity_def (M N K : ℕ) :
    codedPIRCapacity M N K = (∑ i ∈ Finset.range M, ((K : ℝ) / (N : ℝ)) ^ i)⁻¹ := rfl

/-- Predicate stating that a coded PIR scheme achieves capacity for every record index $\theta$. -/
def CodedPIRScheme.IsCapacityAchieving {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [MeasurableSpace F] [MeasurableSingletonClass F]
    {M N K Ltilde : ℕ} (P_sch : CodedPIRScheme F M N K Ltilde) : Prop :=
  ∀ θ : Fin M, P_sch.pirRate θ = codedPIRCapacity M N K

/-! ### Row vectorization, Kronecker sub-query matrices, and linear coded PIR -/

section LinearCodedPIR

variable {F : Type*} [CommRing F]

/-- Row-major vectorization $\mathrm{Vec}(A) \in F^{1 \times (mn)}$ of a matrix
$A \in F^{m \times n}$ (`Section 3.2`). -/
def vecRow {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) : Matrix (Fin 1) (Fin m × Fin n) F :=
  Matrix.of fun (_ : Fin 1) (p : Fin m × Fin n) ↦ A p.1 p.2

omit [CommRing F] in
/-- Pointwise evaluation of `vecRow`. -/
@[simp] lemma vecRow_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) (r : Fin 1)
    (p : Fin m × Fin n) : vecRow A r p = A p.1 p.2 := rfl

/-- Number of nonzero rows $\mathrm{RN}(Q)$ of a matrix $Q \in F^{m \times n}$
(`Definition 2`, Eq. (8)). -/
def nonzeroRows {m n : ℕ} [DecidableEq F] (Q : Matrix (Fin m) (Fin n) F) : ℕ :=
  (Finset.univ.filter fun r : Fin m ↦ Q.row r ≠ 0).card

/-- Definitional unfolding of `nonzeroRows`. -/
lemma nonzeroRows_def {m n : ℕ} [DecidableEq F] (Q : Matrix (Fin m) (Fin n) F) :
    nonzeroRows Q = (Finset.univ.filter fun r : Fin m ↦ Q.row r ≠ 0).card := rfl

/-- Sub-query Kronecker block matrix $\tilde{Q}_{\theta, \Lambda}^\Gamma$ with row blocks
indexed by $j \in \Lambda$ and column blocks indexed by $i \in \Gamma$, whose $(j, i)$ block is
$\mathbf{g}_i \otimes Q_{\theta, j}^{(i)}$ (`Section 3.2`). -/
def subQueryMatrix {M N K Ltilde : ℕ} (G : Matrix (Fin K) (Fin N) F)
    (γ : Fin N → ℕ) (Q : ∀ i : Fin N, Fin M → Matrix (Fin Ltilde) (Fin (γ i)) F)
    (Λ : Finset (Fin M)) (Γ : Finset (Fin N)) :
    Matrix (Λ × (Fin K × Fin Ltilde)) (Σ i : Γ, Fin (γ i.1)) F :=
  Matrix.of fun row col ↦
    ((Matrix.replicateCol (Fin 1) (G.col col.1.1)) ⊗ₖ Q col.1.1 row.1.1)
      (row.2.1, row.2.2) (⟨0, Nat.zero_lt_one⟩, col.2)

/-- Pointwise evaluation of `subQueryMatrix`. -/
@[simp] lemma subQueryMatrix_apply {M N K Ltilde : ℕ} (G : Matrix (Fin K) (Fin N) F)
    (γ : Fin N → ℕ) (Q : ∀ i : Fin N, Fin M → Matrix (Fin Ltilde) (Fin (γ i)) F)
    (Λ : Finset (Fin M)) (Γ : Finset (Fin N))
    (row : Λ × (Fin K × Fin Ltilde)) (col : Σ i : Γ, Fin (γ i.1)) :
    subQueryMatrix G γ Q Λ Γ row col =
      G row.2.1 col.1.1 * Q col.1.1 row.1.1 row.2.2 col.2 := by
  simp [subQueryMatrix]

end LinearCodedPIR

/-- Linear coded PIR scheme (`Definition 2`, Eqs. (7)–(8)), where each server's answer
$A_\theta^{(i)} = \sum_{j=1}^M C_j^{(i)} Q_{\theta, j}^{(i)} \in F^{1 \times \gamma_i}$ is a linear
combination of its stored coded packets. -/
structure LinearCodedPIRScheme (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    [MeasurableSpace F] [MeasurableSingletonClass F]
    (M N K Ltilde : ℕ) extends CodedPIRScheme F M N K Ltilde where
  /-- Number of answer symbols $\gamma_i$ returned by server `i`. -/
  γ : Fin N → ℕ
  /-- Query matrices $Q_{\theta, j}^{(i)}(s) \in F^{\tilde{L} \times \gamma_i}$. -/
  queryMat : Fin M → Seed → ∀ i : Fin N, Fin M → Matrix (Fin Ltilde) (Fin (γ i)) F
  /-- Deterministic query function injects server `i`'s query matrix tuple
  $(Q_{\theta, j}^{(i)})_{j}$ into `Query`. -/
  que_eq :
    ∀ i : Fin N,
      ∃ encodeQ : (Fin M → Matrix (Fin Ltilde) (Fin (γ i)) F) ↪ Query,
        ∀ (θ : Fin M) (s : Seed), que θ s i = encodeQ (queryMat θ s i)
  /-- Linear answer rule (Eq. (7)):
  $A_\theta^{(i)} = \sum_{j=1}^M C_j^{(i)} Q_{\theta, j}^{(i)}$ up to fixed encoding of server `i`'s
  answer space. -/
  ans_linear :
    ∀ i : Fin N,
      ∃ encodeA : Matrix (Fin 1) (Fin (γ i)) F ↪ Answer,
        ∀ (θ : Fin M) (s : Seed) (C_i : Fin M → Matrix (Fin 1) (Fin Ltilde) F),
          ans i (que θ s i) C_i = encodeA (∑ j : Fin M, C_i j * queryMat θ s i j)

namespace LinearCodedPIRScheme

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
  [MeasurableSpace F] [MeasurableSingletonClass F] {M N K Ltilde : ℕ}
variable (L_sch : LinearCodedPIRScheme F M N K Ltilde)

/-- Predicate stating that the rank of every sub-query matrix
$\tilde{Q}_{\theta, \Lambda}^\Gamma(s)$ is invariant across seeds $s$ in the support of
$\mathcal{S}$ (`Lemma 6`). -/
def IsSubQueryRankInvariant : Prop :=
  ∀ (θ : Fin M) (Λ : Finset (Fin M)) (Γ : Finset (Fin N)) (s₁ s₂ : L_sch.Seed),
    L_sch.pS s₁ ≠ 0 → L_sch.pS s₂ ≠ 0 →
      (subQueryMatrix L_sch.G L_sch.γ (L_sch.queryMat θ s₁) Λ Γ).rank =
        (subQueryMatrix L_sch.G L_sch.γ (L_sch.queryMat θ s₂) Λ Γ).rank

/-- Access number
$\omega = \max_{\theta \in [M]} \sum_{i=1}^N \sum_{j=1}^M \mathrm{RN}(Q_{\theta, j}^{(i)})$
(`Definition 2`, Eq. (8)). -/
noncomputable def accessNumber : ℕ :=
  Finset.univ.sup fun θ : Fin M ↦
    Finset.univ.sup fun s : L_sch.Seed ↦
      if L_sch.pS s ≠ 0 then
        ∑ i : Fin N, ∑ j : Fin M, nonzeroRows (L_sch.queryMat θ s i j)
      else 0

/-- Definitional unfolding of `accessNumber`. -/
lemma accessNumber_def :
    L_sch.accessNumber =
      Finset.univ.sup fun θ : Fin M ↦
        Finset.univ.sup fun s : L_sch.Seed ↦
          if L_sch.pS s ≠ 0 then
            ∑ i : Fin N, ∑ j : Fin M, nonzeroRows (L_sch.queryMat θ s i j)
          else 0 := rfl

end LinearCodedPIRScheme

end CodedPIRModel

end Papers.arxiv_1712_02466
