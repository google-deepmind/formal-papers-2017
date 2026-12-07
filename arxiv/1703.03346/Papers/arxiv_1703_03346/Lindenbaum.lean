module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mikkel Hansen, Kim Guldstrand Larsen, Radu Mardare, and Mathias Ruggaard Pedersen,
"Reasoning About Bounds in Weighted Transition Systems", arXiv:1703.03346 (v6),
https://arxiv.org/abs/1703.03346 (Logical Methods in Computer Science 14(4:19), 2018,
DOI: 10.23638/LMCS-14(4:19)2018). Original paper copyright (c) 2017-2018 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_1703_03346.Hilbert
public import Mathlib.Order.BooleanSubalgebra
public import Mathlib.Order.PrimeIdeal
import Mathlib.Order.PrimeSeparator
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Order.BooleanAlgebra.Basic

/-!
# Bounded Languages, Finite Lindenbaum Algebras, and Ultrafilter Restriction

This module formalizes the syntactic and algebraic foundations of Section 4.2 of *Reasoning About
Bounds in Weighted Transition Systems* (Hansen, Larsen, Mardare, and Pedersen,
`arXiv:1703.03346v6`). For any formula `ρ`, it defines:

- the finite set of modal weight indices `modalWeights ρ : Finset NNRat` (`Q_ρ`), the finite set
  of atomic propositions `atomSet ρ : Finset AP` (`Σ_ρ`), the granularity `granularity ρ : ℕ`
  (`gr(ρ)`), and the finite rational weight grid `rangeSet ρ : Finset NNRat` (`R_ρ`),
- the depth- and vocabulary-bounded language `BoundFormula R A d` (`ℒ[ρ]`) and its
  provability-equivalence Lindenbaum–Tarski Boolean algebra `BoundLindenbaum R A d` (`ℒ_↔[ρ]`,
  specialized to `LindenbaumAlgebra ρ`),
- the finiteness theorem for `BoundLindenbaum R A d` and `LindenbaumAlgebra ρ` by induction on
  modal depth,
- characteristic formulae `charFormula` (`⟪Φ⟫`) and bounded disjunctions `disjBoundList`,
- the bounded lattice homomorphism `liftBoundedLatticeHom` across modal depth bounds and the
  surjectivity of ultrafilter restriction `restrictUltrafilter` on `BooleanUltrafilter`.

## Main declarations

- `WeightedModalFormula.modalWeights`, `WeightedModalFormula.atomSet`,
  `WeightedModalFormula.granularity`, `WeightedModalFormula.rangeSet`: syntactic parameters
  `Q_ρ`, `Σ_ρ`, `gr(ρ)`, and `R_ρ`.
- `WeightedModalFormula.inLanguage`, `WeightedModalFormula.BoundFormula`,
  `WeightedModalFormula.BoundLindenbaum`, `WeightedModalFormula.LindenbaumAlgebra`: bounded
  fragment `ℒ[ρ]` and its Lindenbaum Boolean algebra `ℒ_↔[ρ]`.
- `WeightedModalFormula.BoundLindenbaum.instBooleanAlgebra`,
  `WeightedModalFormula.BoundLindenbaum.instFinite`: Boolean algebra structure and finiteness of
  bounded Lindenbaum quotients.
- `WeightedModalFormula.ultrafilter_dichotomy`: ultrafilter dichotomy lemma on `ℒ_↔[ρ]`.
- `WeightedModalFormula.charFormula`, `WeightedModalFormula.disjBoundList`: characteristic
  conjunctions and bounded finite disjunctions.
- `WeightedModalFormula.liftQuot`, `WeightedModalFormula.restrictUltrafilter`,
  `WeightedModalFormula.restrictUltrafilter_surjective`: inclusion across modal depths and
  surjectivity of ultrafilter restriction.
- `WeightedModalFormula.charFormula_full_depth_witness`,
  `WeightedModalFormula.exists_rangeSet_subset_not_and_closed`: witnesses for full-depth
  characteristic formulae escaping `ℒ[ρ]` and non-closure of `R_φ ⊆ R_ρ` under conjunction.

## Source correspondence

- `paper.tex` (`arXiv:1703.03346v6`) (Section 4.2):
  - Definitions ($Q_\rho$, $\Sigma_\rho$, $gr(\rho)$, $R_\rho$, $md(\rho)$, $\mathcal{L}[\rho]$,
    $\mathcal{L}_{\leftrightarrow}[\rho]$): `modalWeights`, `atomSet`, `granularity`, `rangeSet`,
    `inLanguage`, `BoundLindenbaum`, `LindenbaumAlgebra`.
  - Proposition 4.3 ($\mathcal{L}_{\leftrightarrow}[\rho]$ is finite):
    `BoundLindenbaum.instFinite`.
  - Lemma 4.4 (ultrafilter dichotomy on $\mathcal{L}_{\leftrightarrow}[\rho]$):
    `ultrafilter_dichotomy`.
  - Characteristic formula $\llparenthesis \Phi \rrparenthesis$: `charFormula`.

## Formalization notes

- Weight-vocabulary condition in $\mathcal{L}[\rho]$: writing $R_\varphi \subseteq R_\rho$ rather
  than $Q_\varphi \subseteq R_\rho$ makes $\mathcal{L}[\rho]$ fail to be closed under $\land$
  (`exists_rangeSet_subset_not_and_closed`, e.g. for $\rho = L_2 p$, $\varphi_1 = L_0 p$, and
  $\varphi_2 = L_2 p$, since $1 \in R_{L_0 p \land L_2 p} \setminus R_{L_2 p}$); `inLanguage`
  uses `modalWeights φ ⊆ rangeSet ρ` ($Q_\varphi \subseteq R_\rho$).
- Characteristic formula modal depth: taking $\llparenthesis v \rrparenthesis$ over all classes in
  $\mathcal{L}_{\leftrightarrow}[\rho]$ produces a formula of modal depth $md(\rho)$, so applying
  $L_r$ or $M_s$ yields modal depth $md(\rho) + 1$ outside $\mathcal{L}[\rho]$. This module
  provides `liftQuot` and `restrictUltrafilter` (along with the depth witness
  `charFormula_full_depth_witness`) so the filtration model in `Completeness.lean` takes
  characteristic formulae at depth $\le md(\rho) - 1$.
-/

public section

namespace Papers.arxiv_1703_03346

namespace WeightedModalFormula

section SyntacticParameters

variable {AP : Type*}

/-- Finite set `Q_ρ ⊆ ℚ≥0` of rational weights appearing in `L_r` or `M_r` inside `ρ`. -/
@[expose] def modalWeights : WeightedModalFormula AP → Finset NNRat
  | .atom _ => ∅
  | .neg φ => modalWeights φ
  | .and φ ψ => modalWeights φ ∪ modalWeights ψ
  | .L r φ => insert r (modalWeights φ)
  | .M r φ => insert r (modalWeights φ)

@[simp, grind =] lemma modalWeights_atom (p : AP) : modalWeights (.atom p) = ∅ := rfl
@[simp, grind =] lemma modalWeights_neg (φ : WeightedModalFormula AP) :
    modalWeights (.neg φ) = modalWeights φ := rfl
@[simp, grind =] lemma modalWeights_and (φ ψ : WeightedModalFormula AP) :
    modalWeights (.and φ ψ) = modalWeights φ ∪ modalWeights ψ := rfl
@[simp, grind =] lemma modalWeights_L (r : NNRat) (φ : WeightedModalFormula AP) :
    modalWeights (.L r φ) = insert r (modalWeights φ) := rfl
@[simp, grind =] lemma modalWeights_M (r : NNRat) (φ : WeightedModalFormula AP) :
    modalWeights (.M r φ) = insert r (modalWeights φ) := rfl
@[simp, grind =] lemma modalWeights_or (φ ψ : WeightedModalFormula AP) :
    modalWeights (or φ ψ) = modalWeights φ ∪ modalWeights ψ := by
  rw [or_def]; rfl
@[simp, grind =] lemma modalWeights_imp (φ ψ : WeightedModalFormula AP) :
    modalWeights (imp φ ψ) = modalWeights φ ∪ modalWeights ψ := by
  rw [imp_def]; rfl
@[simp, grind =] lemma modalWeights_botOf (p₀ : AP) : modalWeights (botOf p₀) = ∅ := by
  rw [botOf_def]; simp
@[simp, grind =] lemma modalWeights_bot [Nonempty AP] :
    modalWeights (bot : WeightedModalFormula AP) = ∅ := by
  rw [bot_def]; simp
@[simp, grind =] lemma modalWeights_top [Nonempty AP] :
    modalWeights (top : WeightedModalFormula AP) = ∅ := by
  rw [top_def]; simp

/-- Finite set `Σ_ρ ⊆ AP` of atomic propositions appearing in `ρ`. -/
@[expose] def atomSet [DecidableEq AP] : WeightedModalFormula AP → Finset AP
  | .atom p => {p}
  | .neg φ => atomSet φ
  | .and φ ψ => atomSet φ ∪ atomSet ψ
  | .L _ φ => atomSet φ
  | .M _ φ => atomSet φ

@[simp, grind =] lemma atomSet_atom [DecidableEq AP] (p : AP) : atomSet (.atom p) = {p} := rfl
@[simp, grind =] lemma atomSet_neg [DecidableEq AP] (φ : WeightedModalFormula AP) :
    atomSet (.neg φ) = atomSet φ := rfl
@[simp, grind =] lemma atomSet_and [DecidableEq AP] (φ ψ : WeightedModalFormula AP) :
    atomSet (.and φ ψ) = atomSet φ ∪ atomSet ψ := rfl
@[simp, grind =] lemma atomSet_L [DecidableEq AP] (r : NNRat) (φ : WeightedModalFormula AP) :
    atomSet (.L r φ) = atomSet φ := rfl
@[simp, grind =] lemma atomSet_M [DecidableEq AP] (r : NNRat) (φ : WeightedModalFormula AP) :
    atomSet (.M r φ) = atomSet φ := rfl
@[simp, grind =] lemma atomSet_or [DecidableEq AP] (φ ψ : WeightedModalFormula AP) :
    atomSet (or φ ψ) = atomSet φ ∪ atomSet ψ := by
  rw [or_def]; rfl
@[simp, grind =] lemma atomSet_imp [DecidableEq AP] (φ ψ : WeightedModalFormula AP) :
    atomSet (imp φ ψ) = atomSet φ ∪ atomSet ψ := by
  rw [imp_def]; rfl
@[simp, grind =] lemma atomSet_botOf [DecidableEq AP] (p₀ : AP) :
    atomSet (botOf p₀) = {p₀} := by
  rw [botOf_def]; simp
@[simp, grind =] lemma atomSet_bot [DecidableEq AP] [Nonempty AP] :
    atomSet (bot : WeightedModalFormula AP) = {Classical.arbitrary AP} := by
  rw [bot_def]; simp
@[simp, grind =] lemma atomSet_top [DecidableEq AP] [Nonempty AP] :
    atomSet (top : WeightedModalFormula AP) = {Classical.arbitrary AP} := by
  rw [top_def]; simp

lemma atomSet_nonempty [DecidableEq AP] : ∀ ρ : WeightedModalFormula AP, (atomSet ρ).Nonempty
  | .atom p => Finset.singleton_nonempty p
  | .neg φ => atomSet_nonempty φ
  | .and φ _ => (atomSet_nonempty φ).mono Finset.subset_union_left
  | .L _ φ => atomSet_nonempty φ
  | .M _ φ => atomSet_nonempty φ

/-- Granularity `gr(ρ)` of `ρ`: least common multiple of the denominators of all elements in
`modalWeights ρ` (always positive, equal to `1` when `modalWeights ρ = ∅`). -/
@[expose] def granularity (ρ : WeightedModalFormula AP) : ℕ :=
  (modalWeights ρ).lcm (fun q ↦ (q : ℚ).den)

lemma granularity_def (ρ : WeightedModalFormula AP) :
    granularity ρ = (modalWeights ρ).lcm (fun q ↦ (q : ℚ).den) := rfl

lemma granularity_pos (ρ : WeightedModalFormula AP) : 0 < granularity ρ := by
  rw [granularity_def]
  refine Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun q _ ↦ ?_)
  exact (q : ℚ).den_nz

lemma granularity_ne_zero (ρ : WeightedModalFormula AP) : granularity ρ ≠ 0 :=
  (granularity_pos ρ).ne'

/-- Every rational weight `q ∈ modalWeights ρ` has the form `j / gr(ρ)` for some `j : ℕ`. -/
lemma exists_nat_div_granularity_of_mem {ρ : WeightedModalFormula AP} {q : NNRat}
    (hq : q ∈ modalWeights ρ) :
    ∃ j : ℕ, (q : ℚ) = (j : ℚ) / (granularity ρ : ℚ) := by
  have hdvd : (q : ℚ).den ∣ granularity ρ := Finset.dvd_lcm hq
  obtain ⟨k, hk⟩ := hdvd
  have hnum0 : (0 : ℤ) ≤ (q : ℚ).num := Rat.num_nonneg.mpr q.2
  refine ⟨(q : ℚ).num.toNat * k, ?_⟩
  have hden_ne : ((q : ℚ).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q : ℚ).den_nz
  have hk_q : (granularity ρ : ℚ) = ((q : ℚ).den : ℚ) * (k : ℚ) := by exact_mod_cast hk
  have hnum_eq : ((q : ℚ).num.toNat : ℚ) = ((q : ℚ).num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg hnum0
  have hqeq : (q : ℚ) = ((q : ℚ).num : ℚ) / ((q : ℚ).den : ℚ) := (Rat.num_div_den (q : ℚ)).symm
  have hk_ne : (k : ℚ) ≠ 0 := by
    intro hk0
    have hgr0 : (granularity ρ : ℚ) = 0 := by rw [hk_q, hk0, mul_zero]
    exact Nat.cast_ne_zero.mpr (granularity_ne_zero ρ) hgr0
  calc
    (q : ℚ) = ((q : ℚ).num : ℚ) / ((q : ℚ).den : ℚ) := hqeq
    _ = ((q : ℚ).num.toNat : ℚ) / ((q : ℚ).den : ℚ) := by rw [hnum_eq]
    _ = (((q : ℚ).num.toNat * k : ℕ) : ℚ) / (granularity ρ : ℚ) := by
      rw [Nat.cast_mul, hk_q]
      field_simp

/-- The finite range set `R_ρ ⊆ ℚ≥0`: `{0}` when `Q_ρ = ∅`, and `{0} ∪ {j / gr(ρ) | j / gr(ρ) ∈
[min Q_ρ, max Q_ρ]}` when `Q_ρ` is nonempty. Every element of `Q_ρ ∪ {0}` belongs to `R_ρ`. -/
@[expose] noncomputable def rangeSet (ρ : WeightedModalFormula AP) : Finset NNRat :=
  by
    classical
    exact if h : (modalWeights ρ).Nonempty then
      let m := (modalWeights ρ).min' h
      let M := (modalWeights ρ).max' h
      let g := granularity ρ
      let bound : ℕ := (Nat.ceil (M : ℚ) + 1) * g
      insert 0 (((Finset.range (bound + 1)).image fun j : ℕ ↦ (j : NNRat) / (g : NNRat)).filter
        fun q ↦ m ≤ q ∧ q ≤ M)
    else {0}

lemma zero_mem_rangeSet (ρ : WeightedModalFormula AP) : (0 : NNRat) ∈ rangeSet ρ := by
  classical
  unfold rangeSet
  split_ifs with h
  · exact Finset.mem_insert_self 0 _
  · exact Finset.mem_singleton_self 0

lemma rangeSet_nonempty (ρ : WeightedModalFormula AP) : (rangeSet ρ).Nonempty :=
  ⟨0, zero_mem_rangeSet ρ⟩

lemma modalWeights_subset_rangeSet (ρ : WeightedModalFormula AP) :
    modalWeights ρ ⊆ rangeSet ρ := by
  classical
  intro q hq
  have hne : (modalWeights ρ).Nonempty := ⟨q, hq⟩
  unfold rangeSet
  rw [dite_eq_left_of_eq_true (eq_true hne)]
  refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨?_,
    Finset.min'_le _ _ hq, Finset.le_max' _ _ hq⟩)
  obtain ⟨j, hj⟩ := exists_nat_div_granularity_of_mem hq
  refine Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr ?_, ?_⟩
  · have hqle : q ≤ (modalWeights ρ).max' hne := Finset.le_max' _ _ hq
    have hq_rat : (q : ℚ) ≤ ((modalWeights ρ).max' hne : ℚ) := hqle
    have hceil : ((modalWeights ρ).max' hne : ℚ) ≤ Nat.ceil ((modalWeights ρ).max' hne : ℚ) :=
      Nat.le_ceil _
    have hgpos : (0 : ℚ) < granularity ρ := Nat.cast_pos.mpr (granularity_pos ρ)
    have hj_le :
        (j : ℚ) ≤ ((Nat.ceil ((modalWeights ρ).max' hne : ℚ) + 1) * granularity ρ : ℕ) := by
      have h1 : (j : ℚ) = (q : ℚ) * (granularity ρ : ℚ) := by
        rw [hj, div_mul_cancel₀ _ hgpos.ne']
      rw [h1]
      push_cast
      nlinarith [hq_rat, hceil, hgpos]
    have hj_nat : j ≤ (Nat.ceil ((modalWeights ρ).max' hne : ℚ) + 1) * granularity ρ := by
      exact_mod_cast hj_le
    omega
  · ext
    simpa [NNRat.coe_div] using hj.symm

/-- Predicate `φ ∈ ℒ[ρ]`: all weights of `φ` lie in `rangeSet ρ`, its modal depth is at most
`modalDepth ρ`, and all its atoms lie in `atomSet ρ`. -/
@[expose] def inLanguage [DecidableEq AP] (ρ φ : WeightedModalFormula AP) : Prop :=
  modalWeights φ ⊆ rangeSet ρ ∧ modalDepth φ ≤ modalDepth ρ ∧ atomSet φ ⊆ atomSet ρ

lemma inLanguage_def [DecidableEq AP] (ρ φ : WeightedModalFormula AP) :
    inLanguage ρ φ ↔
      modalWeights φ ⊆ rangeSet ρ ∧ modalDepth φ ≤ modalDepth ρ ∧ atomSet φ ⊆ atomSet ρ :=
  Iff.rfl

lemma inLanguage_self [DecidableEq AP] (ρ : WeightedModalFormula AP) : inLanguage ρ ρ :=
  ⟨modalWeights_subset_rangeSet ρ, le_rfl, Finset.Subset.rfl⟩

end SyntacticParameters

/-! ### Bounded Language Quotient `ℒ_↔[ρ]` and Finiteness -/

section LindenbaumQuotient

variable {AP : Type*} [Nonempty AP]

/-- Nonempty atom set associated with `A`: equals `A` itself whenever `A` is nonempty (in
particular, `allowedAtoms (atomSet ρ) = atomSet ρ` for every formula `ρ`), and falls back to
`{Classical.arbitrary AP}` only when `A = ∅`. -/
@[expose] noncomputable def allowedAtoms (A : Finset AP) : Finset AP :=
  if A.Nonempty then A else {Classical.arbitrary AP}

lemma allowedAtoms_nonempty (A : Finset AP) : (allowedAtoms A).Nonempty := by
  rw [allowedAtoms]
  split_ifs with h
  · exact h
  · exact Finset.singleton_nonempty _

lemma allowedAtoms_eq_of_nonempty {A : Finset AP} (h : A.Nonempty) :
    allowedAtoms A = A := by
  simp [allowedAtoms, h]

/-- Canonical contradiction `p₀ ∧ ¬ p₀` built from an atom inside `allowedAtoms A`. -/
@[expose] noncomputable def botFor (A : Finset AP) : WeightedModalFormula AP :=
  botOf (Classical.choose (allowedAtoms_nonempty A))

/-- Canonical tautology `¬ (p₀ ∧ ¬ p₀)` built from an atom inside `allowedAtoms A`. -/
@[expose] noncomputable def topFor (A : Finset AP) : WeightedModalFormula AP :=
  .neg (botFor A)

@[simp, grind =] lemma propEval_botFor (val : WeightedModalFormula AP → Bool) (A : Finset AP) :
    propEval val (botFor A) = false :=
  propEval_botOf val _

@[simp, grind =] lemma propEval_topFor (val : WeightedModalFormula AP → Bool) (A : Finset AP) :
    propEval val (topFor A) = true := by
  rw [topFor, propEval_neg, propEval_botFor, Bool.not_false]

variable [DecidableEq AP]

@[simp, grind =] lemma allowedAtoms_atomSet (ρ : WeightedModalFormula AP) :
    allowedAtoms (atomSet ρ) = atomSet ρ :=
  allowedAtoms_eq_of_nonempty (atomSet_nonempty ρ)

lemma atomSet_botFor_subset (A : Finset AP) : atomSet (botFor A) ⊆ allowedAtoms A := by
  rw [botFor, atomSet_botOf, Finset.singleton_subset_iff]
  exact Classical.choose_spec (allowedAtoms_nonempty A)

lemma atomSet_topFor_subset (A : Finset AP) : atomSet (topFor A) ⊆ allowedAtoms A := by
  rw [topFor, atomSet_neg]
  exact atomSet_botFor_subset A

/-- Subtype of formulae with modal weights in `R`, modal depth at most `d`, and atoms in
`allowedAtoms A` (which equals `atomSet ρ` identically when `A = atomSet ρ`). -/
abbrev BoundFormula (R : Finset NNRat) (A : Finset AP) (d : ℕ) : Type _ :=
  {φ : WeightedModalFormula AP // modalWeights φ ⊆ R ∧ modalDepth φ ≤ d ∧
    atomSet φ ⊆ allowedAtoms A}

/-- Membership in `BoundFormula (rangeSet ρ) (atomSet ρ) (modalDepth ρ)` coincides identically
with `inLanguage ρ φ`. -/
lemma boundFormula_mem_iff_inLanguage (ρ φ : WeightedModalFormula AP) :
    (modalWeights φ ⊆ rangeSet ρ ∧ modalDepth φ ≤ modalDepth ρ ∧
      atomSet φ ⊆ allowedAtoms (atomSet ρ)) ↔ inLanguage ρ φ := by
  rw [allowedAtoms_atomSet, inLanguage_def]

/-- Equivalence relation on `BoundFormula R A d` given by provable equivalence `⊢ φ ↔ ψ`. -/
@[expose] def boundEquiv (R : Finset NNRat) (A : Finset AP) (d : ℕ) :
    BoundFormula R A d → BoundFormula R A d → Prop :=
  fun φ ψ ↦ Provable (iff φ.1 ψ.1)

lemma equivalence_boundEquiv (R : Finset NNRat) (A : Finset AP) (d : ℕ) :
    Equivalence (boundEquiv R A d) := by
  refine ⟨fun φ ↦ provable_of_propTaut (iff φ.1 φ.1) fun val ↦ by simp,
    fun h ↦ provable_of_propImp _ _ h fun val hv ↦ by
      simp only [propEval_iff, beq_iff_eq] at hv ⊢; exact hv.symm,
    fun h₁ h₂ ↦ provable_of_propImp2 _ _ _ h₁ h₂ fun val hv₁ hv₂ ↦ by
      simp only [propEval_iff, beq_iff_eq] at hv₁ hv₂ ⊢; exact hv₁.trans hv₂⟩

/-- Setoid of provable equivalence on `BoundFormula R A d`. -/
@[expose] def boundSetoid (R : Finset NNRat) (A : Finset AP) (d : ℕ) :
    Setoid (BoundFormula R A d) :=
  ⟨boundEquiv R A d, equivalence_boundEquiv R A d⟩

/-- The Lindenbaum quotient Boolean algebra `ℒ_↔(R, A, d)`. -/
@[expose] def BoundLindenbaum (R : Finset NNRat) (A : Finset AP) (d : ℕ) : Type _ :=
  Quotient (boundSetoid R A d)

/-- The canonical quotient map `h : BoundFormula R A d → BoundLindenbaum R A d`. -/
@[expose] def boundQuot {R : Finset NNRat} {A : Finset AP} {d : ℕ} (φ : BoundFormula R A d) :
    BoundLindenbaum R A d :=
  Quotient.mk (boundSetoid R A d) φ

/-- The Lindenbaum algebra `ℒ_↔[ρ]` of a formula `ρ`, over `rangeSet ρ`, `atomSet ρ`, and
depth bound `modalDepth ρ` (exact quotient of `{φ // inLanguage ρ φ}`). -/
abbrev LindenbaumAlgebra (ρ : WeightedModalFormula AP) : Type _ :=
  BoundLindenbaum (rangeSet ρ) (atomSet ρ) (modalDepth ρ)

/-- Any formula `φ` in `ℒ[ρ]` yields a `BoundFormula` element for `LindenbaumAlgebra ρ`. -/
@[expose] def toBoundFormula {ρ : WeightedModalFormula AP} (φ : WeightedModalFormula AP)
    (hφ : inLanguage ρ φ) : BoundFormula (rangeSet ρ) (atomSet ρ) (modalDepth ρ) :=
  ⟨φ, (boundFormula_mem_iff_inLanguage ρ φ).mpr hφ⟩

namespace BoundLindenbaum

section Algebra

variable {R : Finset NNRat} {A : Finset AP} {d : ℕ}

lemma bot_mem :
    modalWeights (botFor A) ⊆ R ∧
      modalDepth (botFor A) ≤ d ∧
      atomSet (botFor A) ⊆ allowedAtoms A :=
  ⟨by simp [botFor], by simp [botFor], atomSet_botFor_subset A⟩

lemma top_mem :
    modalWeights (topFor A) ⊆ R ∧
      modalDepth (topFor A) ≤ d ∧
      atomSet (topFor A) ⊆ allowedAtoms A :=
  ⟨by simp [topFor, botFor], by simp [topFor, botFor], atomSet_topFor_subset A⟩

lemma neg_mem {φ : BoundFormula R A d} :
    modalWeights (.neg φ.1) ⊆ R ∧ modalDepth (.neg φ.1) ≤ d ∧
      atomSet (.neg φ.1) ⊆ allowedAtoms A :=
  φ.2

lemma and_mem {φ ψ : BoundFormula R A d} :
    modalWeights (.and φ.1 ψ.1) ⊆ R ∧ modalDepth (.and φ.1 ψ.1) ≤ d ∧
      atomSet (.and φ.1 ψ.1) ⊆ allowedAtoms A :=
  ⟨Finset.union_subset φ.2.1 ψ.2.1, max_le φ.2.2.1 ψ.2.2.1, Finset.union_subset φ.2.2.2 ψ.2.2.2⟩

lemma or_mem {φ ψ : BoundFormula R A d} :
    modalWeights (or φ.1 ψ.1) ⊆ R ∧ modalDepth (or φ.1 ψ.1) ≤ d ∧
      atomSet (or φ.1 ψ.1) ⊆ allowedAtoms A :=
  ⟨Finset.union_subset φ.2.1 ψ.2.1, max_le φ.2.2.1 ψ.2.2.1, Finset.union_subset φ.2.2.2 ψ.2.2.2⟩

/-- Bottom element `[⊥]` in `BoundLindenbaum R A d`. -/
@[expose] noncomputable def botElem : BoundLindenbaum R A d :=
  boundQuot ⟨botFor A, bot_mem⟩

/-- Top element `[⊤]` in `BoundLindenbaum R A d`. -/
@[expose] noncomputable def topElem : BoundLindenbaum R A d :=
  boundQuot ⟨topFor A, top_mem⟩

/-- Complement `xᶜ` in `BoundLindenbaum R A d`. -/
@[expose] def complElem : BoundLindenbaum R A d → BoundLindenbaum R A d :=
  Quotient.map (fun φ ↦ ⟨.neg φ.1, neg_mem⟩) fun φ₁ φ₂ h ↦
    provable_of_propImp _ _ h fun val hv ↦ by
      simp only [propEval_iff, propEval_neg, beq_iff_eq] at hv ⊢
      rw [hv]

/-- Meet `x ⊓ y` in `BoundLindenbaum R A d`. -/
@[expose] def infElem : BoundLindenbaum R A d → BoundLindenbaum R A d → BoundLindenbaum R A d :=
  Quotient.map₂ (fun φ ψ ↦ ⟨.and φ.1 ψ.1, and_mem⟩) fun φ₁ φ₂ h₁ ψ₁ ψ₂ h₂ ↦
    provable_of_propImp2 _ _ _ h₁ h₂ fun val ha hb ↦ by
      simp only [propEval_iff, propEval_and, beq_iff_eq] at ha hb ⊢
      rw [ha, hb]

/-- Join `x ⊔ y` in `BoundLindenbaum R A d`. -/
@[expose] def supElem : BoundLindenbaum R A d → BoundLindenbaum R A d → BoundLindenbaum R A d :=
  Quotient.map₂ (fun φ ψ ↦ ⟨or φ.1 ψ.1, or_mem⟩) fun φ₁ φ₂ h₁ ψ₁ ψ₂ h₂ ↦
    provable_of_propImp2 _ _ _ h₁ h₂ fun val ha hb ↦ by
      simp only [propEval_iff, propEval_or, beq_iff_eq] at ha hb ⊢
      rw [ha, hb]

/-- Set difference `x \ y` in `BoundLindenbaum R A d`. -/
@[expose] def sdiffElem (x y : BoundLindenbaum R A d) : BoundLindenbaum R A d :=
  infElem x (complElem y)

/-- Partial order `x ≤ y` in `BoundLindenbaum R A d` given by `⊢ φ → ψ`. -/
@[expose] def lePred : BoundLindenbaum R A d → BoundLindenbaum R A d → Prop :=
  Quotient.lift₂ (fun φ ψ ↦ Provable (imp φ.1 ψ.1)) fun φ₁ ψ₁ φ₂ ψ₂ h₁ h₂ ↦ propext <| by
    have heq_iff : ∀ {C₁ C₂ D₁ D₂ : WeightedModalFormula AP},
        Provable (iff C₁ C₂) → Provable (iff D₁ D₂) → Provable (imp C₁ D₁) →
        Provable (imp C₂ D₂) := by
      intro C₁ C₂ D₁ D₂ hC hD himp
      have hCD : Provable (.and (iff C₁ C₂) (iff D₁ D₂)) :=
        Provable.mp (Provable.mp (Provable.propAndIntro _ _) hC) hD
      exact provable_of_propImp2 _ _ _ himp hCD fun val h1 h2 ↦ by
        simp only [propEval_imp, propEval_and, propEval_iff, Bool.or_eq_true, Bool.not_eq_true',
          Bool.and_eq_true, beq_iff_eq] at h1 h2 ⊢
        rcases h2 with ⟨hC', hD'⟩
        cases ha2 : propEval val C₂
        · exact Or.inl rfl
        · rw [ha2] at hC'
          rw [← hD']
          exact Or.inr (h1.resolve_left (by simp [hC']))
    have h₁' := (equivalence_boundEquiv R A d).symm h₁
    have h₂' := (equivalence_boundEquiv R A d).symm h₂
    exact ⟨heq_iff h₁ h₂, heq_iff h₁' h₂'⟩

/-- `BooleanAlgebra` structure on `BoundLindenbaum R A d`. -/
noncomputable instance instBooleanAlgebra : BooleanAlgebra (BoundLindenbaum R A d) where
  le := lePred
  le_refl x := Quotient.inductionOn x fun φ ↦
    provable_of_propTaut (imp φ.1 φ.1) fun val ↦ by simp
  le_trans x y z := Quotient.inductionOn₃ x y z fun φ ψ χ h₁ h₂ ↦
    provable_of_propImp2 _ _ _ h₁ h₂ fun val ha hb ↦ by
      simp only [propEval_imp, Bool.or_eq_true, Bool.not_eq_true'] at ha hb ⊢
      by_cases hφ : propEval val φ.1 = true
      · exact Or.inr (hb.resolve_left (by simp [ha.resolve_left (by simp [hφ])]))
      · exact Or.inl (Bool.eq_false_iff.mpr hφ)
  le_antisymm x y := Quotient.inductionOn₂ x y fun φ ψ h₁ h₂ ↦ Quotient.sound <|
    Provable.mp (Provable.mp (Provable.propAndIntro _ _) h₁) h₂
  sup := supElem
  le_sup_left x y := Quotient.inductionOn₂ x y fun φ ψ ↦
    provable_of_propTaut (imp φ.1 (or φ.1 ψ.1)) fun val ↦ by
      simp only [propEval_imp, propEval_or]
      cases propEval val φ.1 <;> cases propEval val ψ.1 <;> rfl
  le_sup_right x y := Quotient.inductionOn₂ x y fun φ ψ ↦
    provable_of_propTaut (imp ψ.1 (or φ.1 ψ.1)) fun val ↦ by
      simp only [propEval_imp, propEval_or]
      cases propEval val φ.1 <;> cases propEval val ψ.1 <;> rfl
  sup_le x y z := Quotient.inductionOn₃ x y z fun φ ψ χ h₁ h₂ ↦
    provable_of_propImp2 _ _ _ h₁ h₂ fun val ha hb ↦ by
      simp only [propEval_imp, propEval_or, Bool.or_eq_true, Bool.not_eq_true'] at ha hb ⊢
      cases hφ : propEval val φ.1 <;> cases hψ : propEval val ψ.1 <;> simp_all
  inf := infElem
  inf_le_left x y := Quotient.inductionOn₂ x y fun φ ψ ↦ Provable.propAndLeft φ.1 ψ.1
  inf_le_right x y := Quotient.inductionOn₂ x y fun φ ψ ↦ Provable.propAndRight φ.1 ψ.1
  le_inf x y z := Quotient.inductionOn₃ x y z fun φ ψ χ h₁ h₂ ↦
    provable_of_propImp2 _ _ _ h₁ h₂ fun val ha hb ↦ by
      simp only [propEval_imp, propEval_and, Bool.or_eq_true, Bool.not_eq_true'] at ha hb ⊢
      cases hφ : propEval val φ.1 <;> simp_all
  le_sup_inf x y z := Quotient.inductionOn₃ x y z fun φ ψ χ ↦
    provable_of_propTaut (imp (.and (or φ.1 ψ.1) (or φ.1 χ.1)) (or φ.1 (.and ψ.1 χ.1)))
      fun val ↦ by
        simp only [propEval_imp, propEval_and, propEval_or]
        cases propEval val φ.1 <;> cases propEval val ψ.1 <;> cases propEval val χ.1 <;> rfl
  top := topElem
  le_top x := Quotient.inductionOn x fun φ ↦
    provable_of_propTaut (imp φ.1 (topFor A)) fun val ↦ by simp
  bot := botElem
  bot_le x := Quotient.inductionOn x fun φ ↦
    provable_of_propTaut (imp (botFor A) φ.1) fun val ↦ by simp
  compl := complElem
  sdiff := sdiffElem
  himp x y := supElem y (complElem x)
  himp_eq _ _ := rfl
  inf_compl_le_bot x := Quotient.inductionOn x fun φ ↦
    provable_of_propTaut (imp (.and φ.1 (.neg φ.1)) (botFor A)) fun val ↦ by
      simp only [propEval_imp, propEval_and, propEval_neg, propEval_botFor]
      cases propEval val φ.1 <;> rfl
  top_le_sup_compl x := Quotient.inductionOn x fun φ ↦
    provable_of_propTaut (imp (topFor A) (or φ.1 (.neg φ.1))) fun val ↦ by
      simp only [propEval_imp, propEval_topFor, propEval_or, propEval_neg]
      cases propEval val φ.1 <;> rfl
  sdiff_eq _ _ := rfl

@[simp, grind =] lemma compl_boundQuot (φ : BoundFormula R A d) :
    (boundQuot φ)ᶜ = boundQuot ⟨.neg φ.1, neg_mem⟩ := by
  change complElem (boundQuot φ) = _
  rfl

@[simp, grind =] lemma inf_boundQuot (φ ψ : BoundFormula R A d) :
    boundQuot φ ⊓ boundQuot ψ = boundQuot ⟨.and φ.1 ψ.1, and_mem⟩ := by
  change infElem (boundQuot φ) (boundQuot ψ) = _
  rfl

@[simp, grind =] lemma sup_boundQuot (φ ψ : BoundFormula R A d) :
    boundQuot φ ⊔ boundQuot ψ = boundQuot ⟨or φ.1 ψ.1, or_mem⟩ := by
  change supElem (boundQuot φ) (boundQuot ψ) = _
  rfl

lemma bot_eq_boundQuot :
    (⊥ : BoundLindenbaum R A d) = boundQuot ⟨botFor A, bot_mem⟩ := by
  change botElem = _
  rfl

lemma top_eq_boundQuot :
    (⊤ : BoundLindenbaum R A d) = boundQuot ⟨topFor A, top_mem⟩ := by
  change topElem = _
  rfl

@[simp, grind =] lemma le_boundQuot_iff (φ ψ : BoundFormula R A d) :
    boundQuot φ ≤ boundQuot ψ ↔ Provable (imp φ.1 ψ.1) := by
  change lePred (boundQuot φ) (boundQuot ψ) ↔ _
  rfl

lemma boundQuot_eq_bot_iff (φ : BoundFormula R A d) :
    boundQuot φ = (⊥ : BoundLindenbaum R A d) ↔ Provable (.neg φ.1) := by
  rw [bot_eq_boundQuot]
  constructor
  · intro h
    have himp : Provable (imp φ.1 (botFor A)) := (le_boundQuot_iff _ _).mp h.le
    exact provable_of_propImp _ _ himp fun val hv ↦ by
      simp only [propEval_imp, propEval_botFor, Bool.or_false, propEval_neg] at hv ⊢
      exact hv
  · intro hn
    apply Quotient.sound
    exact provable_of_propImp _ _ hn fun val hv ↦ by
      simp only [propEval_neg, propEval_iff, propEval_botFor, beq_false] at hv ⊢
      exact hv

lemma nontrivial_of_isConsistent {ρ : WeightedModalFormula AP} (h : IsConsistent ρ) :
    Nontrivial (LindenbaumAlgebra ρ) := by
  refine ⟨⟨boundQuot (toBoundFormula ρ (inLanguage_self ρ)), ⊥, fun heq ↦ h ?_⟩⟩
  exact (boundQuot_eq_bot_iff _).mp heq

end Algebra

section Finiteness

variable {R : Finset NNRat} {A : Finset AP}

private def Gen (R : Finset NNRat) (A : Finset AP) : ℕ → Type _
  | 0 => {a : AP // a ∈ allowedAtoms A}
  | k + 1 =>
    {a : AP // a ∈ allowedAtoms A} ⊕
      ({r : NNRat // r ∈ R} × BoundLindenbaum R A k) ⊕
      ({r : NNRat // r ∈ R} × BoundLindenbaum R A k)

private noncomputable def genFormula : (d : ℕ) → Gen R A d → BoundFormula R A d
  | 0, p => ⟨.atom p.1, by simp [p.2]⟩
  | _ + 1, Sum.inl p => ⟨.atom p.1, by simp [p.2]⟩
  | _ + 1, Sum.inr (Sum.inl ⟨r, x⟩) =>
    ⟨.L r x.out.1,
      Finset.insert_subset_iff.mpr ⟨r.2, x.out.2.1⟩,
      by have := x.out.2.2.1; simp only [modalDepth_L]; omega,
      x.out.2.2.2⟩
  | _ + 1, Sum.inr (Sum.inr ⟨r, x⟩) =>
    ⟨.M r x.out.1,
      Finset.insert_subset_iff.mpr ⟨r.2, x.out.2.1⟩,
      by have := x.out.2.2.1; simp only [modalDepth_M]; omega,
      x.out.2.2.2⟩

private instance instFiniteGenSucc {k : ℕ} [Finite (BoundLindenbaum R A k)] :
    Finite (Gen R A (k + 1)) := by
  dsimp [Gen]
  infer_instance

private lemma finite_booleanSubalgebra_closure {B : Type*} [BooleanAlgebra B]
    {G : Set B} (hG : G.Finite) :
    (BooleanSubalgebra.closure G : Set B).Finite := by
  classical
  obtain ⟨s, rfl⟩ := hG.exists_finset_coe
  clear hG
  induction s using Finset.induction_on with
  | empty =>
    have hbot : BooleanSubalgebra.closure (∅ : Set B) = ⊥ :=
      le_antisymm (BooleanSubalgebra.closure_le.mpr (Set.empty_subset _)) bot_le
    rw [Finset.coe_empty, hbot, BooleanSubalgebra.coe_bot]
    exact (Set.finite_singleton (⊤ : B)).insert (⊥ : B)
  | @insert a s _ ih =>
    let L : BooleanSubalgebra B := BooleanSubalgebra.closure (s : Set B)
    let step : B × B → B := fun p ↦ (p.1 ⊓ a) ⊔ (p.2 ⊓ aᶜ)
    have hstep_inf : ∀ x₁ y₁ x₂ y₂ : B,
        step (x₁, y₁) ⊓ step (x₂, y₂) = step (x₁ ⊓ x₂, y₁ ⊓ y₂) := by
      intro x₁ y₁ x₂ y₂
      dsimp only [step]
      rw [inf_sup_left, inf_sup_right, inf_sup_right]
      have h1 : (x₁ ⊓ a) ⊓ (y₂ ⊓ aᶜ) = ⊥ := by
        rw [inf_inf_inf_comm, inf_compl_eq_bot, inf_bot_eq]
      have h2 : (y₁ ⊓ aᶜ) ⊓ (x₂ ⊓ a) = ⊥ := by
        rw [inf_inf_inf_comm, compl_inf_eq_bot, inf_bot_eq]
      rw [h1, h2, sup_bot_eq, bot_sup_eq]
      congr 1
      · rw [inf_inf_inf_comm, inf_idem]
      · rw [inf_inf_inf_comm, inf_idem]
    have hstep_sup : ∀ x₁ y₁ x₂ y₂ : B,
        step (x₁, y₁) ⊔ step (x₂, y₂) = step (x₁ ⊔ x₂, y₁ ⊔ y₂) := by
      intro x₁ y₁ x₂ y₂
      dsimp only [step]
      rw [inf_sup_right, inf_sup_right]
      ac_rfl
    let S : BooleanSubalgebra B :=
      { carrier := step '' ((L : Set B) ×ˢ (L : Set B))
        supClosed' := by
          rintro _ ⟨⟨x₁, y₁⟩, ⟨hx₁, hy₁⟩, rfl⟩ _ ⟨⟨x₂, y₂⟩, ⟨hx₂, hy₂⟩, rfl⟩
          exact ⟨⟨x₁ ⊔ x₂, y₁ ⊔ y₂⟩, ⟨L.sup_mem hx₁ hx₂, L.sup_mem hy₁ hy₂⟩,
            (hstep_sup x₁ y₁ x₂ y₂).symm⟩
        infClosed' := by
          rintro _ ⟨⟨x₁, y₁⟩, ⟨hx₁, hy₁⟩, rfl⟩ _ ⟨⟨x₂, y₂⟩, ⟨hx₂, hy₂⟩, rfl⟩
          exact ⟨⟨x₁ ⊓ x₂, y₁ ⊓ y₂⟩, ⟨L.inf_mem hx₁ hx₂, L.inf_mem hy₁ hy₂⟩,
            (hstep_inf x₁ y₁ x₂ y₂).symm⟩
        compl_mem' := by
          rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
          refine ⟨⟨xᶜ, yᶜ⟩, ⟨L.compl_mem hx, L.compl_mem hy⟩, ?_⟩
          have hc : IsCompl (step (x, y)) (step (xᶜ, yᶜ)) := by
            rw [isCompl_iff, disjoint_iff, codisjoint_iff, hstep_inf, hstep_sup]
            simp [step]
          exact hc.compl_eq.symm
        bot_mem' := ⟨⟨⊥, ⊥⟩, ⟨L.bot_mem, L.bot_mem⟩, by simp [step]⟩ }
    have hsub : BooleanSubalgebra.closure ((insert a s : Finset B) : Set B) ≤ S := by
      rw [BooleanSubalgebra.closure_le, Finset.coe_insert]
      rintro b (rfl | hb)
      · exact ⟨⟨⊤, ⊥⟩, ⟨L.top_mem, L.bot_mem⟩, by simp [step]⟩
      · refine ⟨⟨b, b⟩, ⟨BooleanSubalgebra.subset_closure hb,
          BooleanSubalgebra.subset_closure hb⟩, ?_⟩
        simp only [step, ← inf_sup_left, sup_compl_eq_top, inf_top_eq]
    exact ((ih.prod ih).image step).subset hsub

private theorem finite_boundLindenbaum : ∀ d : ℕ, Finite (BoundLindenbaum R A d) := by
  intro d
  induction d with
  | zero =>
    have hfinG : Finite (Gen R A 0) := by dsimp [Gen]; infer_instance
    let G : Set (BoundLindenbaum R A 0) :=
      Set.range (fun g : Gen R A 0 ↦ boundQuot (genFormula 0 g))
    have hGfin : G.Finite := @Set.finite_range _ _ _ hfinG
    have hclosFin : (BooleanSubalgebra.closure G : Set (BoundLindenbaum R A 0)).Finite :=
      finite_booleanSubalgebra_closure hGfin
    have hmem : ∀ (φ : WeightedModalFormula AP)
        (hφ : modalWeights φ ⊆ R ∧ modalDepth φ ≤ 0 ∧
          atomSet φ ⊆ allowedAtoms A),
        boundQuot ⟨φ, hφ⟩ ∈ BooleanSubalgebra.closure G := by
      intro φ
      induction φ with
      | atom p =>
        intro hφ
        have hp : p ∈ allowedAtoms A := hφ.2.2 (by simp)
        exact BooleanSubalgebra.subset_closure ⟨⟨p, hp⟩, rfl⟩
      | neg ψ ih =>
        intro hφ
        rw [← compl_boundQuot ⟨ψ, hφ⟩]
        exact (BooleanSubalgebra.closure G).compl_mem (ih hφ)
      | and ψ₁ ψ₂ ih₁ ih₂ =>
        intro hφ
        have h1 : modalWeights ψ₁ ⊆ R ∧ modalDepth ψ₁ ≤ 0 ∧
            atomSet ψ₁ ⊆ allowedAtoms A :=
          ⟨(Finset.union_subset_iff.mp hφ.1).1, (max_le_iff.mp hφ.2.1).1,
            (Finset.union_subset_iff.mp hφ.2.2).1⟩
        have h2 : modalWeights ψ₂ ⊆ R ∧ modalDepth ψ₂ ≤ 0 ∧
            atomSet ψ₂ ⊆ allowedAtoms A :=
          ⟨(Finset.union_subset_iff.mp hφ.1).2, (max_le_iff.mp hφ.2.1).2,
            (Finset.union_subset_iff.mp hφ.2.2).2⟩
        rw [← inf_boundQuot ⟨ψ₁, h1⟩ ⟨ψ₂, h2⟩]
        exact (BooleanSubalgebra.closure G).inf_mem (ih₁ h1) (ih₂ h2)
      | L r ψ =>
        intro hφ
        simp only [modalDepth_L] at hφ
        omega
      | M r ψ =>
        intro hφ
        simp only [modalDepth_M] at hφ
        omega
    refine Set.finite_univ_iff.mp (hclosFin.subset fun x _ ↦ ?_)
    induction x using Quotient.inductionOn with
    | h φ => exact hmem φ.1 φ.2
  | succ k ih_prev =>
    have hfinG : Finite (Gen R A (k + 1)) := @instFiniteGenSucc _ _ _ _ _ _ ih_prev
    let G : Set (BoundLindenbaum R A (k + 1)) :=
      Set.range (fun g : Gen R A (k + 1) ↦ boundQuot (genFormula (k + 1) g))
    have hGfin : G.Finite := @Set.finite_range _ _ _ hfinG
    have hclosFin : (BooleanSubalgebra.closure G : Set (BoundLindenbaum R A (k + 1))).Finite :=
      finite_booleanSubalgebra_closure hGfin
    have hmem : ∀ (φ : WeightedModalFormula AP)
        (hφ : modalWeights φ ⊆ R ∧ modalDepth φ ≤ k + 1 ∧
          atomSet φ ⊆ allowedAtoms A),
        boundQuot ⟨φ, hφ⟩ ∈ BooleanSubalgebra.closure G := by
      intro φ
      induction φ with
      | atom p =>
        intro hφ
        have hp : p ∈ allowedAtoms A := hφ.2.2 (by simp)
        exact BooleanSubalgebra.subset_closure ⟨Sum.inl ⟨p, hp⟩, rfl⟩
      | neg ψ ih =>
        intro hφ
        rw [← compl_boundQuot ⟨ψ, hφ⟩]
        exact (BooleanSubalgebra.closure G).compl_mem (ih hφ)
      | and ψ₁ ψ₂ ih₁ ih₂ =>
        intro hφ
        have h1 : modalWeights ψ₁ ⊆ R ∧ modalDepth ψ₁ ≤ k + 1 ∧
            atomSet ψ₁ ⊆ allowedAtoms A :=
          ⟨(Finset.union_subset_iff.mp hφ.1).1, (max_le_iff.mp hφ.2.1).1,
            (Finset.union_subset_iff.mp hφ.2.2).1⟩
        have h2 : modalWeights ψ₂ ⊆ R ∧ modalDepth ψ₂ ≤ k + 1 ∧
            atomSet ψ₂ ⊆ allowedAtoms A :=
          ⟨(Finset.union_subset_iff.mp hφ.1).2, (max_le_iff.mp hφ.2.1).2,
            (Finset.union_subset_iff.mp hφ.2.2).2⟩
        rw [← inf_boundQuot ⟨ψ₁, h1⟩ ⟨ψ₂, h2⟩]
        exact (BooleanSubalgebra.closure G).inf_mem (ih₁ h1) (ih₂ h2)
      | L r ψ =>
        intro hφ
        have hr : r ∈ R := (Finset.insert_subset_iff.mp hφ.1).1
        have hdepth : modalDepth ψ ≤ k := by
          have := hφ.2.1
          simp only [modalDepth_L] at this
          omega
        have hψ : modalWeights ψ ⊆ R ∧ modalDepth ψ ≤ k ∧
            atomSet ψ ⊆ allowedAtoms A :=
          ⟨(Finset.insert_subset_iff.mp hφ.1).2, hdepth, hφ.2.2⟩
        let x : BoundLindenbaum R A k := boundQuot ⟨ψ, hψ⟩
        have heq_quot : boundQuot ⟨.L r ψ, hφ⟩ =
            boundQuot (genFormula (k + 1) (Sum.inr (Sum.inl (⟨r, hr⟩, x)))) := by
          apply Quotient.sound
          have hx : Provable (iff ψ x.out.1) := Quotient.exact (Quotient.out_eq x).symm
          exact provable_T2 r hx
        rw [heq_quot]
        exact BooleanSubalgebra.subset_closure ⟨Sum.inr (Sum.inl (⟨r, hr⟩, x)), rfl⟩
      | M r ψ =>
        intro hφ
        have hr : r ∈ R := (Finset.insert_subset_iff.mp hφ.1).1
        have hdepth : modalDepth ψ ≤ k := by
          have := hφ.2.1
          simp only [modalDepth_M] at this
          omega
        have hψ : modalWeights ψ ⊆ R ∧ modalDepth ψ ≤ k ∧
            atomSet ψ ⊆ allowedAtoms A :=
          ⟨(Finset.insert_subset_iff.mp hφ.1).2, hdepth, hφ.2.2⟩
        let x : BoundLindenbaum R A k := boundQuot ⟨ψ, hψ⟩
        have heq_quot : boundQuot ⟨.M r ψ, hφ⟩ =
            boundQuot (genFormula (k + 1) (Sum.inr (Sum.inr (⟨r, hr⟩, x)))) := by
          apply Quotient.sound
          have hx : Provable (iff ψ x.out.1) := Quotient.exact (Quotient.out_eq x).symm
          exact provable_T2' r hx
        rw [heq_quot]
        exact BooleanSubalgebra.subset_closure ⟨Sum.inr (Sum.inr (⟨r, hr⟩, x)), rfl⟩
    refine Set.finite_univ_iff.mp (hclosFin.subset fun x _ ↦ ?_)
    induction x using Quotient.inductionOn with
    | h φ => exact hmem φ.1 φ.2

/-- For every finite weight set `R`, finite atom set `A`, and modal depth bound `d`,
`BoundLindenbaum R A d` (and hence `LindenbaumAlgebra ρ`) is finite. -/
noncomputable instance instFinite {d : ℕ} : Finite (BoundLindenbaum R A d) :=
  finite_boundLindenbaum d

end Finiteness

end BoundLindenbaum

/-- An ultrafilter (equivalently, prime order filter) on a Boolean algebra `B`. -/
structure BooleanUltrafilter (B : Type*) [BooleanAlgebra B] where
  /-- Underlying Mathlib order filter. -/
  toPFilter : Order.PFilter B
  /-- Primality of the filter (complement is an order ideal). -/
  isPrime : toPFilter.IsPrime

namespace BooleanUltrafilter

variable {B B₁ B₂ : Type*} [BooleanAlgebra B] [BooleanAlgebra B₁] [BooleanAlgebra B₂]

instance : SetLike (BooleanUltrafilter B) B where
  coe u := u.toPFilter
  coe_injective u v h := by
    cases u
    cases v
    congr
    exact SetLike.coe_injective h

lemma ext {u v : BooleanUltrafilter B} (h : ∀ x, x ∈ u ↔ x ∈ v) : u = v :=
  SetLike.ext h

lemma mem_of_le (u : BooleanUltrafilter B) {x y : B} (h : x ≤ y) (hx : x ∈ u) : y ∈ u :=
  u.toPFilter.mem_of_le h hx

lemma top_mem (u : BooleanUltrafilter B) : (⊤ : B) ∈ u := by
  obtain ⟨x, hx⟩ := u.toPFilter.nonempty
  exact u.mem_of_le le_top hx

lemma bot_notMem (u : BooleanUltrafilter B) : (⊥ : B) ∉ u := by
  intro hbot
  have hI : (⊥ : B) ∈ u.isPrime.toPrimePair.I := Order.Ideal.bot_mem _
  exact Set.disjoint_left.mp u.isPrime.toPrimePair.disjoint hI hbot

lemma inf_mem (u : BooleanUltrafilter B) {x y : B} (hx : x ∈ u) (hy : y ∈ u) : x ⊓ y ∈ u :=
  u.toPFilter.inf_mem hx hy

lemma inf_mem_iff (u : BooleanUltrafilter B) {x y : B} : x ⊓ y ∈ u ↔ x ∈ u ∧ y ∈ u :=
  ⟨fun h ↦ ⟨u.mem_of_le inf_le_left h, u.mem_of_le inf_le_right h⟩,
    fun ⟨hx, hy⟩ ↦ u.inf_mem hx hy⟩

lemma sup_mem_iff (u : BooleanUltrafilter B) {x y : B} : x ⊔ y ∈ u ↔ x ∈ u ∨ y ∈ u := by
  constructor
  · intro hxy
    by_contra h
    push Not at h
    have hcomp := u.isPrime.toPrimePair.compl_F_eq_I
    have hxI : x ∈ u.isPrime.toPrimePair.I := (Set.ext_iff.mp hcomp x).mp h.1
    have hyI : y ∈ u.isPrime.toPrimePair.I := (Set.ext_iff.mp hcomp y).mp h.2
    have hsupI : x ⊔ y ∈ u.isPrime.toPrimePair.I := Order.Ideal.sup_mem hxI hyI
    exact Set.disjoint_left.mp u.isPrime.toPrimePair.disjoint hsupI hxy
  · rintro (hx | hy)
    · exact u.mem_of_le le_sup_left hx
    · exact u.mem_of_le le_sup_right hy

lemma compl_mem_iff (u : BooleanUltrafilter B) {x : B} : xᶜ ∈ u ↔ x ∉ u := by
  constructor
  · intro hxc hx
    have hbot : (⊥ : B) ∈ u := by simpa [inf_compl_eq_bot] using u.inf_mem hx hxc
    exact u.bot_notMem hbot
  · intro hx
    have htop : x ⊔ xᶜ ∈ u := by simpa [sup_compl_eq_top] using u.top_mem
    exact (u.sup_mem_iff.mp htop).resolve_left hx

lemma mem_or_compl_mem (u : BooleanUltrafilter B) (x : B) : x ∈ u ∨ xᶜ ∈ u :=
  (em (x ∈ u)).imp_right u.compl_mem_iff.mpr

lemma eq_of_subset {u v : BooleanUltrafilter B} (h : ∀ x, x ∈ u → x ∈ v) : u = v := by
  apply ext
  intro x
  refine ⟨h x, fun hxv ↦ ?_⟩
  by_contra hxu
  exact (v.compl_mem_iff.mp (h xᶜ (u.compl_mem_iff.mpr hxu))) hxv

/-- Pullback of a `BooleanUltrafilter` along a `BoundedLatticeHom`. -/
@[expose] def comap (f : BoundedLatticeHom B₁ B₂) (u : BooleanUltrafilter B₂) :
    BooleanUltrafilter B₁ where
  toPFilter :=
    (Order.IsPFilter.of_def (F := f ⁻¹' (u : Set B₂))
      ⟨⊤, by simp [u.top_mem]⟩
      (fun x hx y hy ↦ ⟨x ⊓ y, by
        change f (x ⊓ y) ∈ u
        rw [map_inf]
        exact u.inf_mem hx hy, inf_le_left, inf_le_right⟩)
      (fun {_ _} hxy hx ↦ u.mem_of_le (OrderHomClass.mono f hxy) hx)).toPFilter
  isPrime := by
    refine ⟨⟨?_, ?_, ?_⟩⟩
    · intro x y hxy hx hy
      exact hx (u.mem_of_le (OrderHomClass.mono f hxy) hy)
    · refine ⟨⊥, ?_⟩
      change f ⊥ ∉ u
      rw [map_bot]
      exact u.bot_notMem
    · intro x hx y hy
      refine ⟨x ⊔ y, ?_, le_sup_left, le_sup_right⟩
      change f (x ⊔ y) ∉ u
      rw [map_sup, u.sup_mem_iff]
      exact not_or.mpr ⟨hx, hy⟩

lemma mem_comap {f : BoundedLatticeHom B₁ B₂} {u : BooleanUltrafilter B₂} {x : B₁} :
    x ∈ comap f u ↔ f x ∈ u :=
  Iff.rfl

private lemma exists_of_disjoint_filter_ideal (F : Order.PFilter B) (I : Order.Ideal B)
    (hFI : Disjoint (F : Set B) (I : Set B)) :
    ∃ u : BooleanUltrafilter B, (F : Set B) ⊆ u ∧ Disjoint (u : Set B) (I : Set B) := by
  obtain ⟨J, hJp, hIJ, hFJ⟩ := DistribLattice.prime_ideal_of_disjoint_filter_ideal hFI
  let u : BooleanUltrafilter B := ⟨hJp.toPrimePair.F, hJp.toPrimePair.F_isPrime⟩
  refine ⟨u, ?_, ?_⟩
  · intro x hxF
    have hxJ : x ∉ (J : Set B) := Set.disjoint_left.mp hFJ hxF
    exact hxJ
  · refine Set.disjoint_left.mpr fun x hxu hxI ↦ ?_
    exact hxu (hIJ hxI)

/-- Every nonzero element of a Boolean algebra belongs to some `BooleanUltrafilter`. -/
lemma exists_mem_of_ne_bot {a : B} (ha : a ≠ ⊥) : ∃ u : BooleanUltrafilter B, a ∈ u := by
  have hdisj : Disjoint (Order.PFilter.principal a : Set B)
      ((Order.Ideal.principal (⊥ : B) : Order.Ideal B) : Set B) := by
    refine Set.disjoint_left.mpr fun x hxa hx0 ↦ ha ?_
    exact le_bot_iff.mp (hxa.trans hx0)
  obtain ⟨u, hFu, -⟩ := exists_of_disjoint_filter_ideal (.principal a) (.principal ⊥) hdisj
  exact ⟨u, hFu (Order.PFilter.mem_principal.mpr le_rfl)⟩

/-- Any nontrivial Boolean algebra has at least one `BooleanUltrafilter`. -/
lemma nonempty_of_nontrivial [Nontrivial B] : Nonempty (BooleanUltrafilter B) := by
  obtain ⟨u, -⟩ := exists_mem_of_ne_bot (top_ne_bot (α := B))
  exact ⟨u⟩

/-- In any Boolean algebra `B`, `a ≤ b` iff every ultrafilter containing `a` contains `b`. -/
lemma le_iff_forall_mem (a b : B) : a ≤ b ↔ ∀ u : BooleanUltrafilter B, a ∈ u → b ∈ u := by
  refine ⟨fun hab u ha ↦ u.mem_of_le hab ha, fun hall ↦ ?_⟩
  by_contra hnot
  have hne : a \ b ≠ ⊥ := mt sdiff_eq_bot_iff.mp hnot
  obtain ⟨u, hu⟩ := exists_mem_of_ne_bot hne
  rw [sdiff_eq] at hu
  obtain ⟨ha, hbc⟩ := u.inf_mem_iff.mp hu
  exact (u.compl_mem_iff.mp hbc) (hall u ha)

/-- Pullback of ultrafilters along an injective `BoundedLatticeHom` is surjective. -/
lemma surjective_comap_of_injective (f : BoundedLatticeHom B₁ B₂) (hf : Function.Injective f) :
    Function.Surjective (comap f) := by
  intro w
  have hF : Order.IsPFilter {y : B₂ | ∃ x ∈ w, f x ≤ y} :=
    Order.IsPFilter.of_def
      ⟨⊤, ⊤, w.top_mem, le_top⟩
      (by
        rintro y₁ ⟨x₁, hx₁, hle₁⟩ y₂ ⟨x₂, hx₂, hle₂⟩
        exact ⟨y₁ ⊓ y₂, ⟨x₁ ⊓ x₂, w.inf_mem hx₁ hx₂, by
          rw [map_inf]; exact inf_le_inf hle₁ hle₂⟩, inf_le_left, inf_le_right⟩)
      (by
        rintro y₁ y₂ hle ⟨x, hx, hfx⟩
        exact ⟨x, hx, hfx.trans hle⟩)
  have hI : Order.IsIdeal {y : B₂ | ∃ x ∉ w, y ≤ f x} :=
    ⟨by
      rintro y₁ y₂ hle ⟨x, hx, hfx⟩
      exact ⟨x, hx, hle.trans hfx⟩,
      ⟨⊥, ⊥, w.bot_notMem, bot_le⟩,
      by
        rintro y₁ ⟨x₁, hx₁, hle₁⟩ y₂ ⟨x₂, hx₂, hle₂⟩
        exact ⟨y₁ ⊔ y₂, ⟨x₁ ⊔ x₂, mt w.sup_mem_iff.mp (not_or.mpr ⟨hx₁, hx₂⟩), by
          rw [map_sup]; exact sup_le_sup hle₁ hle₂⟩, le_sup_left, le_sup_right⟩⟩
  have hdisj : Disjoint (hF.toPFilter : Set B₂) (hI.toIdeal : Set B₂) := by
    refine Set.disjoint_left.mpr ?_
    rintro y ⟨x₁, hx₁, hle₁⟩ ⟨x₂, hx₂, hle₂⟩
    have hfx : f x₁ ≤ f x₂ := hle₁.trans hle₂
    have heq : f (x₁ ⊓ x₂) = f x₁ := by rw [map_inf, inf_eq_left.mpr hfx]
    have hle : x₁ ≤ x₂ := inf_eq_left.mp (hf heq)
    exact hx₂ (w.mem_of_le hle hx₁)
  obtain ⟨u, hFu, -⟩ := exists_of_disjoint_filter_ideal hF.toPFilter hI.toIdeal hdisj
  refine ⟨u, (eq_of_subset ?_).symm⟩
  intro x hxw
  exact hFu ⟨x, hxw, le_rfl⟩

end BooleanUltrafilter

/-- Ultrafilter dichotomy lemma: for any ultrafilter `F` on `LindenbaumAlgebra ρ` and any
`φ ∈ ℒ[ρ]`, `h(φ) ∈ F` xor `(h(φ))ᶜ ∈ F`. -/
theorem ultrafilter_dichotomy {ρ : WeightedModalFormula AP}
    (F : BooleanUltrafilter (LindenbaumAlgebra ρ)) (φ : WeightedModalFormula AP)
    (hφ : inLanguage ρ φ) :
    let x := boundQuot (toBoundFormula φ hφ)
    (x ∈ F ∧ xᶜ ∉ F) ∨ (xᶜ ∈ F ∧ x ∉ F) := by
  intro x
  rcases F.mem_or_compl_mem x with hx | hxc
  · exact Or.inl ⟨hx, F.compl_mem_iff.not.mpr (not_not.mpr hx)⟩
  · exact Or.inr ⟨hxc, F.compl_mem_iff.mp hxc⟩

end LindenbaumQuotient

/-! ### Characteristic Formulae and Ultrafilter Restriction -/

section CharacteristicAndRestriction

variable {AP : Type*} [Nonempty AP] [DecidableEq AP]

section GeneralDepth

variable {R : Finset NNRat} {A : Finset AP} {d : ℕ}

/-- Chosen representative formula `φ_x` for `x : BoundLindenbaum R A d`. -/
@[expose] noncomputable def repFormula (x : BoundLindenbaum R A d) : WeightedModalFormula AP :=
  (Quotient.out x).1

lemma repFormula_mem (x : BoundLindenbaum R A d) :
    modalWeights (repFormula x) ⊆ R ∧
      modalDepth (repFormula x) ≤ d ∧
      atomSet (repFormula x) ⊆ allowedAtoms A :=
  (Quotient.out x).2

lemma boundQuot_repFormula (x : BoundLindenbaum R A d) :
    boundQuot ⟨repFormula x, repFormula_mem x⟩ = x :=
  Quotient.out_eq x

/-- Characteristic formula `⟪L⟫` for a list `L : List (BoundLindenbaum R A d)`. -/
@[expose] noncomputable def charFormulaList : List (BoundLindenbaum R A d) → BoundFormula R A d
  | [] => ⟨topFor A, BoundLindenbaum.top_mem⟩
  | [x] => ⟨repFormula x, repFormula_mem x⟩
  | x :: y :: ys =>
    ⟨.and (repFormula x) (charFormulaList (y :: ys)).1,
      Finset.union_subset (repFormula_mem x).1 (charFormulaList (y :: ys)).2.1,
      max_le (repFormula_mem x).2.1 (charFormulaList (y :: ys)).2.2.1,
      Finset.union_subset (repFormula_mem x).2.2 (charFormulaList (y :: ys)).2.2.2⟩

lemma boundQuot_charFormulaList (L : List (BoundLindenbaum R A d)) :
    boundQuot (charFormulaList L) = L.foldr (· ⊓ ·) ⊤ := by
  induction L with
  | nil =>
    simp [charFormulaList, BoundLindenbaum.top_eq_boundQuot]
  | cons x xs ih =>
    cases xs with
    | nil =>
      change boundQuot ⟨repFormula x, repFormula_mem x⟩ = x ⊓ ⊤
      rw [boundQuot_repFormula, inf_top_eq]
    | cons y ys =>
      have hstep : boundQuot (charFormulaList (x :: y :: ys)) =
          boundQuot ⟨repFormula x, repFormula_mem x⟩ ⊓
            boundQuot (charFormulaList (y :: ys)) :=
        (BoundLindenbaum.inf_boundQuot ⟨repFormula x, repFormula_mem x⟩
          (charFormulaList (y :: ys))).symm
      rw [hstep, boundQuot_repFormula, ih]
      rfl

/-- Characteristic formula `⟪Φ⟫` of a subset `Φ : Set (BoundLindenbaum R A d)`. -/
@[expose] noncomputable def charFormula (Φ : Set (BoundLindenbaum R A d)) : BoundFormula R A d :=
  charFormulaList (Set.Finite.toFinset (Set.toFinite Φ)).toList

lemma foldr_inf_eq_finset_inf {B : Type*} [SemilatticeInf B] [OrderTop B] (s : Finset B) :
    s.toList.foldr (· ⊓ ·) ⊤ = s.inf id := by
  classical
  have hmem : ∀ l : List B, l.foldr (· ⊓ ·) ⊤ = l.toFinset.inf id := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.foldr_cons, List.toFinset_cons, Finset.inf_insert, id_eq, ih]
  rw [hmem s.toList, Finset.toList_toFinset]

lemma boundQuot_charFormula_eq_finsetInf (Φ : Set (BoundLindenbaum R A d)) :
    boundQuot (charFormula Φ) = (Set.Finite.toFinset (Set.toFinite Φ)).inf id := by
  unfold charFormula
  rw [boundQuot_charFormulaList, foldr_inf_eq_finset_inf]

/-- Disjunction of a finite list of `BoundFormula`e as a `BoundFormula`. -/
@[expose] noncomputable def disjBoundList : List (BoundFormula R A d) → BoundFormula R A d
  | [] => ⟨botFor A, BoundLindenbaum.bot_mem⟩
  | [x] => x
  | x :: y :: ys =>
    ⟨or x.1 (disjBoundList (y :: ys)).1,
      Finset.union_subset x.2.1 (disjBoundList (y :: ys)).2.1,
      max_le x.2.2.1 (disjBoundList (y :: ys)).2.2.1,
      Finset.union_subset x.2.2.2 (disjBoundList (y :: ys)).2.2.2⟩

@[simp, grind =] lemma val_disjBoundList_nil :
    (disjBoundList ([] : List (BoundFormula R A d))).1 = botFor A := rfl

@[simp, grind =] lemma val_disjBoundList_singleton (x : BoundFormula R A d) :
    (disjBoundList [x]).1 = x.1 := rfl

@[simp, grind =] lemma val_disjBoundList_cons_cons (x y : BoundFormula R A d)
    (ys : List (BoundFormula R A d)) :
    (disjBoundList (x :: y :: ys)).1 = or x.1 (disjBoundList (y :: ys)).1 := rfl

lemma boundQuot_disjBoundList (L : List (BoundFormula R A d)) :
    boundQuot (disjBoundList L) = L.foldr (fun x acc ↦ boundQuot x ⊔ acc) ⊥ := by
  induction L with
  | nil =>
    simp [disjBoundList, BoundLindenbaum.bot_eq_boundQuot]
  | cons x xs ih =>
    cases xs with
    | nil =>
      change boundQuot x = boundQuot x ⊔ ⊥
      rw [sup_bot_eq]
    | cons y ys =>
      have hstep : boundQuot (disjBoundList (x :: y :: ys)) =
          boundQuot x ⊔ boundQuot (disjBoundList (y :: ys)) :=
        (BoundLindenbaum.sup_boundQuot x (disjBoundList (y :: ys))).symm
      rw [hstep, ih]
      rfl

lemma foldr_sup_mem_ultrafilter_iff {B : Type*} [BooleanAlgebra B]
    (u : BooleanUltrafilter B) (L : List B) :
    L.foldr (· ⊔ ·) ⊥ ∈ u ↔ ∃ x ∈ L, x ∈ u := by
  induction L with
  | nil => simp [u.bot_notMem]
  | cons a l ih =>
    simp only [List.foldr_cons, u.sup_mem_iff, ih, List.mem_cons, exists_eq_or_imp]

lemma finset_inf_mem_ultrafilter {B : Type*} [BooleanAlgebra B]
    (u : BooleanUltrafilter B) (s : Finset B) :
    s.inf id ∈ u ↔ ∀ x ∈ s, x ∈ u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [u.top_mem]
  | insert a s _ ih =>
    simp only [Finset.inf_insert, id_eq, u.inf_mem_iff, ih, Finset.mem_insert,
      forall_eq_or_imp]

lemma charFormula_mem_ultrafilter (u : BooleanUltrafilter (BoundLindenbaum R A d)) :
    boundQuot (charFormula (u : Set (BoundLindenbaum R A d))) ∈ u := by
  rw [boundQuot_charFormula_eq_finsetInf]
  exact (finset_inf_mem_ultrafilter u _).mpr fun x hx ↦
    (Set.Finite.mem_toFinset _).mp hx

lemma boundQuot_charFormula_le_of_mem {u : BooleanUltrafilter (BoundLindenbaum R A d)}
    {x : BoundLindenbaum R A d} (hx : x ∈ u) :
    boundQuot (charFormula (u : Set (BoundLindenbaum R A d))) ≤ x := by
  rw [boundQuot_charFormula_eq_finsetInf]
  exact Finset.inf_le ((Set.Finite.mem_toFinset _).mpr hx)

end GeneralDepth

/-- Embedding of `BoundLindenbaum R A d₁` into `BoundLindenbaum R A d₂` for `d₁ ≤ d₂`. -/
@[expose] def liftQuot {R : Finset NNRat} {A : Finset AP} {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂) :
    BoundLindenbaum R A d₁ → BoundLindenbaum R A d₂ :=
  Quotient.map (fun φ ↦ ⟨φ.1, φ.2.1, φ.2.2.1.trans hle, φ.2.2.2⟩) fun _ _ h ↦ h

lemma liftQuot_boundQuot {R : Finset NNRat} {A : Finset AP} {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂)
    (φ : BoundFormula R A d₁) :
    liftQuot hle (boundQuot φ) = boundQuot ⟨φ.1, φ.2.1, φ.2.2.1.trans hle, φ.2.2.2⟩ := rfl

lemma liftQuot_injective {R : Finset NNRat} {A : Finset AP} {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂) :
    Function.Injective (liftQuot (R := R) (A := A) hle) := by
  intro x y hxy
  induction x using Quotient.inductionOn with
  | h φ =>
    induction y using Quotient.inductionOn with
    | h ψ =>
      exact Quotient.sound (@Quotient.exact _ (boundSetoid R A d₂)
        ⟨φ.1, φ.2.1, φ.2.2.1.trans hle, φ.2.2.2⟩
        ⟨ψ.1, ψ.2.1, ψ.2.2.1.trans hle, ψ.2.2.2⟩ hxy)

/-- `liftQuot hle` as a `BoundedLatticeHom`. -/
@[expose] noncomputable def liftBoundedLatticeHom {R : Finset NNRat} {A : Finset AP} {d₁ d₂ : ℕ}
    (hle : d₁ ≤ d₂) :
    BoundedLatticeHom (BoundLindenbaum R A d₁) (BoundLindenbaum R A d₂) where
  toFun := liftQuot hle
  map_sup' x y := Quotient.inductionOn₂ x y fun φ ψ ↦ by
    change liftQuot hle (boundQuot φ ⊔ boundQuot ψ) =
      liftQuot hle (boundQuot φ) ⊔ liftQuot hle (boundQuot ψ)
    rw [BoundLindenbaum.sup_boundQuot, liftQuot_boundQuot, liftQuot_boundQuot, liftQuot_boundQuot,
      BoundLindenbaum.sup_boundQuot]
  map_inf' x y := Quotient.inductionOn₂ x y fun φ ψ ↦ by
    change liftQuot hle (boundQuot φ ⊓ boundQuot ψ) =
      liftQuot hle (boundQuot φ) ⊓ liftQuot hle (boundQuot ψ)
    rw [BoundLindenbaum.inf_boundQuot, liftQuot_boundQuot, liftQuot_boundQuot, liftQuot_boundQuot,
      BoundLindenbaum.inf_boundQuot]
  map_top' := by
    rw [BoundLindenbaum.top_eq_boundQuot, BoundLindenbaum.top_eq_boundQuot, liftQuot_boundQuot]
  map_bot' := by
    rw [BoundLindenbaum.bot_eq_boundQuot, BoundLindenbaum.bot_eq_boundQuot, liftQuot_boundQuot]

@[simp, grind =] lemma liftBoundedLatticeHom_apply {R : Finset NNRat} {A : Finset AP}
    {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂) (x : BoundLindenbaum R A d₁) :
    liftBoundedLatticeHom hle x = liftQuot hle x := rfl

/-- Restriction of a `BooleanUltrafilter` along `liftBoundedLatticeHom hle`. -/
@[expose] noncomputable def restrictUltrafilter {R : Finset NNRat} {A : Finset AP} {d₁ d₂ : ℕ}
    (hle : d₁ ≤ d₂) :
    BooleanUltrafilter (BoundLindenbaum R A d₂) → BooleanUltrafilter (BoundLindenbaum R A d₁) :=
  BooleanUltrafilter.comap (liftBoundedLatticeHom hle)

@[simp, grind =] lemma mem_restrictUltrafilter_iff {R : Finset NNRat} {A : Finset AP}
    {d₁ d₂ : ℕ} {hle : d₁ ≤ d₂} {u : BooleanUltrafilter (BoundLindenbaum R A d₂)}
    {x : BoundLindenbaum R A d₁} :
    x ∈ restrictUltrafilter hle u ↔ liftQuot hle x ∈ u := by
  unfold restrictUltrafilter
  rw [BooleanUltrafilter.mem_comap, liftBoundedLatticeHom_apply]

/-- Surjectivity of `restrictUltrafilter`: every ultrafilter on `BoundLindenbaum R A d₁` extends
to an ultrafilter on `BoundLindenbaum R A d₂` for `d₁ ≤ d₂`. -/
theorem restrictUltrafilter_surjective {R : Finset NNRat} {A : Finset AP} {d₁ d₂ : ℕ}
    (hle : d₁ ≤ d₂) :
    Function.Surjective (restrictUltrafilter (R := R) (A := A) hle) :=
  BooleanUltrafilter.surjective_comap_of_injective (liftBoundedLatticeHom hle)
    (liftQuot_injective hle)

/-- In any Boolean algebra `B`, `a ≤ b` iff every ultrafilter containing `a` contains `b`. -/
lemma le_iff_forall_ultrafilter_mem {B : Type*} [BooleanAlgebra B]
    (a b : B) : a ≤ b ↔ ∀ u : BooleanUltrafilter B, a ∈ u → b ∈ u :=
  BooleanUltrafilter.le_iff_forall_mem a b

/-- In any Boolean algebra `B`, every nonzero element `a ≠ ⊥` belongs to some ultrafilter
`u : BooleanUltrafilter B`. -/
lemma exists_ultrafilter_mem_of_ne_bot {B : Type*} [BooleanAlgebra B]
    {a : B} (ha : a ≠ ⊥) : ∃ u : BooleanUltrafilter B, a ∈ u :=
  BooleanUltrafilter.exists_mem_of_ne_bot ha

end CharacteristicAndRestriction

/-! ### Counterexample Witness for Full-Depth Characteristic Formulae -/

section DepthErrataWitness

/-- For `ρ = L_1 p`, there exists an ultrafilter `v : BooleanUltrafilter (LindenbaumAlgebra ρ)`
such that the full-depth characteristic formula `charFormula v` has modal depth `1`, so applying
`L_1` to `charFormula v` produces modal depth `2 > modalDepth ρ` and lies outside `ℒ[ρ]`. -/
theorem charFormula_full_depth_witness :
    let ρ : WeightedModalFormula Bool := .L 1 (.atom true)
    ∃ v : BooleanUltrafilter (LindenbaumAlgebra ρ),
      ¬ inLanguage ρ (.L 1 (charFormula (v : Set (LindenbaumAlgebra ρ))).1) := by
  intro ρ
  let x : LindenbaumAlgebra ρ := boundQuot (toBoundFormula ρ (inLanguage_self ρ))
  have hx_ne : x ≠ ⊥ := by
    intro hbot
    have hneg : Provable (.neg ρ) := (BoundLindenbaum.boundQuot_eq_bot_iff _).mp hbot
    let M : WeightedTransitionSystem Bool Bool :=
      { nonempty := ⟨true⟩
        trans := fun _ w _ ↦ w = (1 : NNReal)
        label := fun _ ↦ {true} }
    have hval := soundness.{0} hneg Bool M true
    rw [satisfies_neg, satisfies_L_iff] at hval
    apply hval
    refine ⟨⟨(1 : NNReal), true, by simp [M], rfl⟩, fun w hw ↦ ?_⟩
    rcases hw with ⟨_, -, rfl⟩
    norm_num
  obtain ⟨v, hv⟩ := exists_ultrafilter_mem_of_ne_bot hx_ne
  refine ⟨v, fun hin ↦ ?_⟩
  let c : BoundFormula (rangeSet ρ) (atomSet ρ) (modalDepth ρ) :=
    charFormula (v : Set (LindenbaumAlgebra ρ))
  have hmd_le : modalDepth (.L 1 c.1) ≤ modalDepth ρ := hin.2.1
  have hmd_ρ : modalDepth ρ = 1 := rfl
  have hmd_zero : modalDepth c.1 = 0 := by
    rw [modalDepth_L] at hmd_le
    omega
  have hle_x : boundQuot c ≤ x := boundQuot_charFormula_le_of_mem hv
  have himp : Provable (imp c.1 ρ) :=
    (BoundLindenbaum.le_boundQuot_iff c (toBoundFormula ρ (inLanguage_self ρ))).mp hle_x
  have hc_ne : boundQuot c ≠ ⊥ := by
    intro hbot
    have hmem : boundQuot c ∈ v := charFormula_mem_ultrafilter v
    rw [hbot] at hmem
    exact v.bot_notMem hmem
  have hcons_c : IsConsistent c.1 :=
    fun hn ↦ hc_ne ((BoundLindenbaum.boundQuot_eq_bot_iff c).mpr hn)
  have hnot_taut : ¬ ∀ val : WeightedModalFormula Bool → Bool, propEval val (.neg c.1) = true :=
    fun ht ↦ hcons_c (provable_of_propTaut (.neg c.1) ht)
  push Not at hnot_taut
  obtain ⟨val, hval_ne⟩ := hnot_taut
  have hc_true : propEval val c.1 = true := by
    cases hcv : propEval val c.1
    · exfalso; apply hval_ne; simp [hcv]
    · rfl
  let M₀ : WeightedTransitionSystem Bool PUnit :=
    { nonempty := ⟨PUnit.unit⟩
      trans := fun _ _ _ ↦ False
      label := fun _ ↦ {b : Bool | val (.atom b) = true} }
  have hsat_eq : ∀ (φ : WeightedModalFormula Bool), modalDepth φ = 0 →
      (Satisfies M₀ PUnit.unit φ ↔ propEval val φ = true) := by
    intro φ h0
    induction φ with
    | atom b => simp [M₀]
    | neg ψ ih => rw [modalDepth_neg] at h0; simp [ih h0]
    | and ψ₁ ψ₂ ih₁ ih₂ =>
      rw [modalDepth_and, Nat.max_eq_zero_iff] at h0; simp [ih₁ h0.1, ih₂ h0.2]
    | L _ _ | M _ _ => simp at h0
  have hsat_c : Satisfies M₀ PUnit.unit c.1 := (hsat_eq c.1 hmd_zero).mpr hc_true
  have hvalid := soundness.{0} himp PUnit M₀ PUnit.unit
  rw [satisfies_imp] at hvalid
  obtain ⟨⟨_, _, -, htr⟩, -⟩ := satisfies_L_iff.mp (hvalid hsat_c)
  exact htr

/-- Defining the weight-vocabulary restriction of `ℒ[ρ]` by `rangeSet φ ⊆ rangeSet ρ`
(`R_φ ⊆ R_ρ`) rather than `modalWeights φ ⊆ rangeSet ρ` (`Q_φ ⊆ R_ρ`) fails to close `ℒ[ρ]`
under conjunction `∧`, even when `Q_ρ`, `Q_{φ₁}`, and `Q_{φ₂}` are all nonempty: for
`ρ = L_2 p`, `φ₁ = L_0 p`, and `φ₂ = L_2 p`, both `φ₁` and `φ₂` satisfy `rangeSet φᵢ ⊆ rangeSet ρ`,
`modalDepth φᵢ ≤ modalDepth ρ`, and `atomSet φᵢ ⊆ atomSet ρ`, while
`1 ∈ rangeSet (φ₁ ∧ φ₂) \ rangeSet ρ`. -/
theorem exists_rangeSet_subset_not_and_closed :
    ∃ ρ φ₁ φ₂ : WeightedModalFormula Bool,
      (modalWeights ρ).Nonempty ∧
      (modalWeights φ₁).Nonempty ∧
      (modalWeights φ₂).Nonempty ∧
      (rangeSet φ₁ ⊆ rangeSet ρ ∧ modalDepth φ₁ ≤ modalDepth ρ ∧ atomSet φ₁ ⊆ atomSet ρ) ∧
      (rangeSet φ₂ ⊆ rangeSet ρ ∧ modalDepth φ₂ ≤ modalDepth ρ ∧ atomSet φ₂ ⊆ atomSet ρ) ∧
      modalDepth (.and φ₁ φ₂) ≤ modalDepth ρ ∧
      atomSet (.and φ₁ φ₂) ⊆ atomSet ρ ∧
      ¬ rangeSet (.and φ₁ φ₂) ⊆ rangeSet ρ := by
  let ρ : WeightedModalFormula Bool := .L 2 (.atom true)
  let φ₁ : WeightedModalFormula Bool := .L 0 (.atom true)
  let φ₂ : WeightedModalFormula Bool := .L 2 (.atom true)
  refine ⟨ρ, φ₁, φ₂, ⟨2, by simp [ρ]⟩, ⟨0, by simp [φ₁]⟩, ⟨2, by simp [φ₂]⟩,
    ⟨?_, by simp [φ₁, ρ], by simp [φ₁, ρ]⟩,
    ⟨Finset.Subset.rfl, le_rfl, Finset.Subset.rfl⟩,
    by simp [φ₁, φ₂, ρ], by simp [φ₁, φ₂, ρ], ?_⟩
  · intro q hq
    unfold rangeSet at hq
    split_ifs at hq with hne
    · rcases Finset.mem_insert.mp hq with rfl | hflt
      · exact zero_mem_rangeSet ρ
      · have hle : q ≤ (modalWeights φ₁).max' hne := (Finset.mem_filter.mp hflt).2.2
        have hmax_mem : (modalWeights φ₁).max' hne ∈ (insert 0 ∅ : Finset NNRat) :=
          Finset.max'_mem _ hne
        simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hmax_mem
        rw [hmax_mem, nonpos_iff_eq_zero] at hle
        rw [hle]
        exact zero_mem_rangeSet ρ
    · simp only [Finset.mem_singleton] at hq
      rw [hq]
      exact zero_mem_rangeSet ρ
  · intro hsub
    have h1_mem : (1 : NNRat) ∈ rangeSet (.and φ₁ φ₂) := by
      have hne : (modalWeights (.and φ₁ φ₂)).Nonempty := ⟨0, by simp [φ₁, φ₂]⟩
      have hg : granularity (.and φ₁ φ₂) = 1 := by
        rw [granularity_def]
        simp [φ₁, φ₂]
      unfold rangeSet
      rw [dite_eq_left_of_eq_true (eq_true hne)]
      refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩)
      · refine Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr ?_, ?_⟩
        · rw [hg]; omega
        · rw [hg]; norm_num
      · exact (Finset.min'_le _ 0 (by simp [φ₁, φ₂])).trans (by norm_num)
      · exact (by norm_num : (1 : NNRat) ≤ 2).trans (Finset.le_max' _ 2 (by simp [φ₁, φ₂]))
    have h1_ρ : (1 : NNRat) ∈ rangeSet ρ := hsub h1_mem
    unfold rangeSet at h1_ρ
    split_ifs at h1_ρ with hne_ρ
    · rcases Finset.mem_insert.mp h1_ρ with h10 | hflt
      · norm_num at h10
      · have hmin_le : (modalWeights ρ).min' hne_ρ ≤ 1 := (Finset.mem_filter.mp hflt).2.1
        have hmin_mem : (modalWeights ρ).min' hne_ρ ∈ (insert 2 ∅ : Finset NNRat) :=
          Finset.min'_mem _ hne_ρ
        simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hmin_mem
        rw [hmin_mem] at hmin_le
        norm_num at hmin_le
    · simp at h1_ρ

end DepthErrataWitness

end WeightedModalFormula

end Papers.arxiv_1703_03346
