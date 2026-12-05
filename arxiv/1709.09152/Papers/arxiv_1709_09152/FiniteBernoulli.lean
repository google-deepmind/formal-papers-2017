module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Dreier, Philipp Kuinke, Ba Le Xuan,
   Peter Rossmanith, "Local Structure Theorems for Erdos Renyi Graphs and their Algorithmic
   Applications", arXiv:1709.09152v1, https://arxiv.org/abs/1709.09152v1. Original paper copyright
   (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1709_09152.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Real

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Finite Bernoulli-Cube Infrastructure for `G(V, p)` (`arXiv:1709.09152`)

Self-contained probabilistic primitives on the finite Erdős–Rényi random graph `G(V, p)`
used across Sections 3 and 4 of `arXiv:1709.09152`:

- Exact finite-sum representation of `G(V, p).real A` and `∫ G, f G ∂G(V, p)`.
- Exact edge-subset cylinder probabilities `p ^ S.card`.
- Monotonicity of increasing graph events in `p`.
- Elementary coordinate-duplication proof of the van den Berg–Kesten (BK) inequality for
  disjoint occurrence of finite families of increasing events on finite Boolean cubes.
- Exponential-moment (`t = 1`) upper-tail bound for vertex degrees in `G(V, p)`.

## Main results

- `binomialRandom_real_edgeSubset`, `binomialRandom_real_mono_p`, `binomialRandom_real_compl`.
- `binomialRandom_integral_eq_sum_bern`, `binomialRandom_real_degree_ge_le`.
- `bernProb_disjOccFamily_le`: multi-event BK inequality on finite Boolean cubes.
-/

public section

open MeasureTheory SimpleGraph
open scoped ENNReal NNReal

namespace Papers.arxiv_1709_09152

/-! ### 1. Finite Boolean-Cube Bridge -/

section BooleanCube

/-- Canonical equivalence between Boolean edge indicators on non-diagonal pairs and
`SimpleGraph V`. -/
noncomputable def graphEdgeEquiv (V : Type*) :
    ({e : Sym2 V // ¬ e.IsDiag} → Bool) ≃ SimpleGraph V where
  toFun ω :=
    { Adj := fun u v ↦ ∃ h : u ≠ v, ω ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩ = true
      symm := ⟨fun _ _ ⟨h, hw⟩ ↦ ⟨h.symm, by simpa only [Sym2.eq_swap] using hw⟩⟩
      loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩ }
  invFun G e := by classical exact decide (e.1 ∈ G.edgeSet)
  left_inv ω := by
    funext ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      classical
      have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp he
      by_cases hw : ω ⟨s(u, v), he⟩ = true
      · simp [hw, huv]
      · have hwf : ω ⟨s(u, v), he⟩ = false := Bool.eq_false_iff.mpr hw
        simp [hwf, huv]
  right_inv G := by
    ext u v
    classical
    simp only [SimpleGraph.mem_edgeSet, decide_eq_true_eq]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h.ne, h⟩⟩

/-- Adjacency characterization of `graphEdgeEquiv V ω`. -/
theorem graphEdgeEquiv_adj {V : Type*} (ω : {e : Sym2 V // ¬ e.IsDiag} → Bool) (u v : V) :
    (graphEdgeEquiv V ω).Adj u v ↔
      ∃ h : u ≠ v, ω ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩ = true :=
  Iff.rfl

/-- Edge-set membership characterization of `graphEdgeEquiv V ω`. -/
theorem graphEdgeEquiv_mem_edgeSet {V : Type*} (ω : {e : Sym2 V // ¬ e.IsDiag} → Bool)
    (e : {e : Sym2 V // ¬ e.IsDiag}) :
    e.1 ∈ (graphEdgeEquiv V ω).edgeSet ↔ ω e = true := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp he
    simp [graphEdgeEquiv, huv]

/-- Monotonicity of `graphEdgeEquiv V` in the coordinatewise Boolean order. -/
theorem graphEdgeEquiv_mono {V : Type*} {ω₁ ω₂ : {e : Sym2 V // ¬ e.IsDiag} → Bool}
    (h : ∀ e, ω₁ e = true → ω₂ e = true) :
    graphEdgeEquiv V ω₁ ≤ graphEdgeEquiv V ω₂ :=
  fun _ _ ⟨huv, hw⟩ ↦ ⟨huv, h _ hw⟩

/-- Product Bernoulli weight on a finite Boolean cube `ι → Bool`. -/
def bernWeight {ι : Type*} [Fintype ι] (p : ℝ) (ω : ι → Bool) : ℝ :=
  ∏ i : ι, if ω i then p else 1 - p

/-- Product Bernoulli probability of an event `A : Set (ι → Bool)` via finite summation. -/
noncomputable def bernProb {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ)
    (A : Set (ι → Bool)) : ℝ :=
  ∑ ω : ι → Bool, A.indicator (bernWeight p) ω

/-- Finite-sum formula for `bernProb p A`. -/
theorem bernProb_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) (A : Set (ι → Bool)) :
    bernProb p A = ∑ ω : ι → Bool, A.indicator (bernWeight p) ω := by
  rfl

/-- Nonnegativity of `bernWeight p ω` when `p ∈ [0, 1]`. -/
theorem bernWeight_nonneg {ι : Type*} [Fintype ι] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ω : ι → Bool) : 0 ≤ bernWeight p ω := by
  refine Finset.prod_nonneg fun i _ ↦ ?_
  cases ω i <;> simp <;> linarith

/-- Nonnegativity of `bernProb p A` when `p ∈ [0, 1]`. -/
theorem bernProb_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (A : Set (ι → Bool)) : 0 ≤ bernProb p A := by
  refine Finset.sum_nonneg fun ω _ ↦ ?_
  exact Set.indicator_nonneg (fun ω _ ↦ bernWeight_nonneg hp0 hp1 ω) ω

/-- Total mass of `bernWeight p` over `ι → Bool` is `1`. -/
theorem sum_bernWeight_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) :
    ∑ ω : ι → Bool, bernWeight p ω = 1 := by
  have h := Fintype.prod_sum (fun (_ : ι) (b : Bool) ↦ if b then p else 1 - p)
  simpa [bernWeight, Fintype.sum_bool] using h.symm

/-- Monotonicity of `bernProb p` under set inclusion. -/
theorem bernProb_mono_set {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) {A B : Set (ι → Bool)} (hAB : A ⊆ B) :
    bernProb p A ≤ bernProb p B := by
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  exact Set.indicator_le_indicator_of_subset hAB (fun x ↦ bernWeight_nonneg hp0 hp1 x) ω

/-- Reindexing invariance of `bernProb p` under a bijection `e : ι ≃ κ`. -/
theorem bernProb_equiv {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (p : ℝ) (A : Set (κ → Bool)) :
    bernProb p ((fun ω : ι → Bool ↦ ω ∘ e.symm) ⁻¹' A) = bernProb p A := by
  let φ : (ι → Bool) ≃ (κ → Bool) := Equiv.arrowCongr e (Equiv.refl Bool)
  have hφ : ∀ ω : ι → Bool, φ ω = ω ∘ e.symm := fun _ ↦ rfl
  simp only [bernProb]
  refine Fintype.sum_equiv φ _ _ fun ω ↦ ?_
  have hw : bernWeight p (ω ∘ e.symm) = bernWeight p ω := by
    simp only [bernWeight]
    exact Fintype.prod_equiv e.symm _ _ fun _ ↦ rfl
  by_cases hmem : ω ∘ e.symm ∈ A
  · simp [Set.indicator_of_mem, hmem, hφ, hw]
  · simp [Set.indicator_of_notMem, hmem, hφ]

/-- Cardinality of non-diagonal unordered pairs on a finite vertex type `V`. -/
theorem card_nonDiagSym2 (V : Type*) [Fintype V] [DecidableEq V] :
    Fintype.card {e : Sym2 V // ¬ e.IsDiag} = (Fintype.card V).choose 2 := by
  rw [Fintype.card_subtype]
  have heq : Finset.univ.filter (fun e : Sym2 V ↦ ¬ e.IsDiag) =
      (⊤ : SimpleGraph V).edgeFinset := by
    ext e
    simp
  rw [heq, SimpleGraph.card_edgeFinset_top_eq_card_choose_two]

/-- Exact singleton mass `G(V, p).real {graphEdgeEquiv V ω} = bernWeight (p : ℝ) ω`. -/
theorem binomialRandom_real_singleton_eq_bernWeight {V : Type*} [Fintype V] [DecidableEq V]
    (p : unitInterval) (ω : {e : Sym2 V // ¬ e.IsDiag} → Bool) :
    G(V, p).real {graphEdgeEquiv V ω} = bernWeight (p : ℝ) ω := by
  classical
  rw [MeasureTheory.measureReal_def, SimpleGraph.binomialRandom_singleton]
  have hncard : (graphEdgeEquiv V ω).edgeSet.ncard =
      (Finset.univ.filter (fun e : {e : Sym2 V // ¬ e.IsDiag} ↦ ω e = true)).card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    symm
    refine Finset.card_bij (fun e _ ↦ e.1) ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      rw [SimpleGraph.mem_edgeFinset, graphEdgeEquiv_mem_edgeSet]
      exact he
    · intro e₁ _ e₂ _ h; exact Subtype.ext h
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      have hnd : ¬ e.IsDiag := (graphEdgeEquiv V ω).not_isDiag_of_mem_edgeSet he
      exact ⟨⟨e, hnd⟩, by simp [← graphEdgeEquiv_mem_edgeSet, he], rfl⟩
  have hcardV : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
  have htot : Fintype.card {e : Sym2 V // ¬ e.IsDiag} = (Fintype.card V).choose 2 :=
    card_nonDiagSym2 V
  have hfalse : (Finset.univ.filter (fun e : {e : Sym2 V // ¬ e.IsDiag} ↦ ω e ≠ true)).card =
      (Fintype.card V).choose 2 - (graphEdgeEquiv V ω).edgeSet.ncard := by
    have hdisj : Disjoint
        (Finset.univ.filter (fun e : {e : Sym2 V // ¬ e.IsDiag} ↦ ω e = true))
        (Finset.univ.filter (fun e : {e : Sym2 V // ¬ e.IsDiag} ↦ ω e ≠ true)) := by
      rw [Finset.disjoint_filter]; intro _ _ h1 h2; exact h2 h1
    have hunion :
        Finset.univ.filter (fun e : {e : Sym2 V // ¬ e.IsDiag} ↦ ω e = true) ∪
        Finset.univ.filter (fun e : {e : Sym2 V // ¬ e.IsDiag} ↦ ω e ≠ true) = Finset.univ := by
      ext e; simp
    have hadd := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, htot, ← hncard] at hadd
    omega
  have hprod : bernWeight (p : ℝ) ω =
      (p : ℝ) ^ (graphEdgeEquiv V ω).edgeSet.ncard *
      (1 - (p : ℝ)) ^ ((Fintype.card V).choose 2 - (graphEdgeEquiv V ω).edgeSet.ncard) := by
    unfold bernWeight
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun e ↦ ω e = true)]
    have h1 : ∏ e ∈ Finset.univ.filter (fun e ↦ ω e = true),
        (if ω e then (p : ℝ) else 1 - (p : ℝ)) =
        (p : ℝ) ^ (graphEdgeEquiv V ω).edgeSet.ncard := by
      calc ∏ e ∈ Finset.univ.filter (fun e ↦ ω e = true),
            (if ω e then (p : ℝ) else 1 - (p : ℝ))
          = ∏ _e ∈ Finset.univ.filter (fun e ↦ ω e = true), (p : ℝ) :=
            Finset.prod_congr rfl fun e he ↦ by simp [(Finset.mem_filter.mp he).2]
        _ = (p : ℝ) ^ (graphEdgeEquiv V ω).edgeSet.ncard := by rw [Finset.prod_const, hncard]
    have h2 : ∏ e ∈ Finset.univ.filter (fun e ↦ ω e ≠ true),
        (if ω e then (p : ℝ) else 1 - (p : ℝ)) =
        (1 - (p : ℝ)) ^ ((Fintype.card V).choose 2 - (graphEdgeEquiv V ω).edgeSet.ncard) := by
      calc ∏ e ∈ Finset.univ.filter (fun e ↦ ω e ≠ true),
            (if ω e then (p : ℝ) else 1 - (p : ℝ))
          = ∏ _e ∈ Finset.univ.filter (fun e ↦ ω e ≠ true), (1 - (p : ℝ)) :=
            Finset.prod_congr rfl fun e he ↦ by
              have hf : ω e = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp he).2
              simp [hf]
        _ = (1 - (p : ℝ)) ^ ((Fintype.card V).choose 2 - (graphEdgeEquiv V ω).edgeSet.ncard) := by
            rw [Finset.prod_const, hfalse]
    rw [h1, h2]
  rw [hprod, hcardV, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow]
  simp [unitInterval.coe_symm_eq]

/-- Exact finite-sum bridge `G(V, p).real A = bernProb (p : ℝ) (graphEdgeEquiv V ⁻¹' A)`. -/
theorem binomialRandom_real_eq_bernProb {V : Type*} [Fintype V] [DecidableEq V] (p : unitInterval)
    (A : Set (SimpleGraph V)) :
    G(V, p).real A = bernProb (p : ℝ) ((graphEdgeEquiv V) ⁻¹' A) := by
  classical
  have : Fintype (SimpleGraph V) := Fintype.ofEquiv _ (graphEdgeEquiv V)
  have hfin : A.Finite := Set.toFinite A
  have hsum : G(V, p) A = ∑ G ∈ hfin.toFinset, G(V, p) {G} := by
    rw [← MeasureTheory.measure_biUnion_finset
      (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
      (fun _ _ ↦ measurableSet_singleton _)]
    congr 1; ext G; simp
  rw [MeasureTheory.measureReal_def, hsum, ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
  have hsum_univ : ∑ G ∈ hfin.toFinset, (G(V, p) {G}).toReal =
      ∑ G : SimpleGraph V, A.indicator (fun G ↦ G(V, p).real {G}) G := by
    have hfilt : hfin.toFinset = Finset.univ.filter (fun G : SimpleGraph V ↦ G ∈ A) := by
      ext G; simp
    rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun G _ ↦ ?_
    by_cases hG : G ∈ A <;> simp [Set.indicator, hG, MeasureTheory.measureReal_def]
  rw [hsum_univ]
  simp only [bernProb]
  symm
  refine Fintype.sum_equiv (graphEdgeEquiv V) _ _ fun ω ↦ ?_
  by_cases hmem : graphEdgeEquiv V ω ∈ A
  · simp only [Set.indicator_of_mem (show ω ∈ graphEdgeEquiv V ⁻¹' A from hmem),
      Set.indicator_of_mem hmem, binomialRandom_real_singleton_eq_bernWeight]
  · simp only [Set.indicator_of_notMem (show ω ∉ graphEdgeEquiv V ⁻¹' A from hmem),
      Set.indicator_of_notMem hmem]

/-- Complement rule for `G(V, p).real` on any finite vertex type. -/
theorem binomialRandom_real_compl {V : Type*} [Finite V] (p : unitInterval)
    (A : Set (SimpleGraph V)) :
    G(V, p).real Aᶜ = 1 - G(V, p).real A := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [binomialRandom_real_eq_bernProb, binomialRandom_real_eq_bernProb]
  simp only [bernProb, Set.preimage_compl]
  have hadd :
      (∑ ω : {e : Sym2 V // ¬ e.IsDiag} → Bool,
        (graphEdgeEquiv V ⁻¹' A)ᶜ.indicator (bernWeight (p : ℝ)) ω) +
      (∑ ω : {e : Sym2 V // ¬ e.IsDiag} → Bool,
        (graphEdgeEquiv V ⁻¹' A).indicator (bernWeight (p : ℝ)) ω) = 1 := by
    rw [← Finset.sum_add_distrib,
      ← sum_bernWeight_eq_one (ι := {e : Sym2 V // ¬ e.IsDiag}) (p : ℝ)]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases h : ω ∈ graphEdgeEquiv V ⁻¹' A
    · simp [Set.indicator_of_mem, Set.indicator_of_notMem, h]
    · simp [Set.indicator_of_mem, Set.indicator_of_notMem, h]
  linarith

/-- Upper bound `G(V, p).real A ≤ 1`. -/
theorem binomialRandom_real_le_one {V : Type*} [Finite V] (p : unitInterval)
    (A : Set (SimpleGraph V)) : G(V, p).real A ≤ 1 := by
  have h := binomialRandom_real_compl p A
  have hnn : 0 ≤ G(V, p).real Aᶜ := measureReal_nonneg
  linarith

/-- Exact finite-sum formula for expectation under `G(V, p)` indexed by Boolean edge cubes. -/
theorem binomialRandom_integral_eq_sum_bern {V : Type*} [Fintype V] [DecidableEq V]
    (p : unitInterval) (f : SimpleGraph V → ℝ) :
    ∫ G, f G ∂G(V, p) =
      ∑ ω : {e : Sym2 V // ¬ e.IsDiag} → Bool, bernWeight (p : ℝ) ω * f (graphEdgeEquiv V ω) := by
  classical
  have : Fintype (SimpleGraph V) := Fintype.ofEquiv _ (graphEdgeEquiv V)
  have hmeas : ∀ G : SimpleGraph V, MeasurableSet ({G} : Set (SimpleGraph V)) :=
    fun G ↦ measurableSet_singleton G
  have hint : ∀ G : SimpleGraph V, IntegrableOn f {G} G(V, p) := fun G ↦
    integrableOn_singleton (f := f) (x := G) (μ := G(V, p)) (hx := measure_lt_top _ _)
  have hunion : (Set.univ : Set (SimpleGraph V)) =
      ⋃ G ∈ (Finset.univ : Finset (SimpleGraph V)), {G} := by
    ext G; simp
  rw [← setIntegral_univ, hunion,
    integral_biUnion_finset Finset.univ (fun G _ ↦ hmeas G)
      (fun G₁ _ G₂ _ hne ↦ Set.disjoint_singleton.mpr hne) (fun G _ ↦ hint G)]
  have h1 : ∑ G : SimpleGraph V, ∫ x in ({G} : Set (SimpleGraph V)), f x ∂G(V, p) =
      ∑ G : SimpleGraph V, G(V, p).real {G} * f G := by
    refine Finset.sum_congr rfl fun G _ ↦ ?_
    rw [integral_singleton, smul_eq_mul, MeasureTheory.measureReal_def]
  rw [h1]
  symm
  refine Fintype.sum_equiv (graphEdgeEquiv V) _ _ fun ω ↦ ?_
  rw [binomialRandom_real_singleton_eq_bernWeight]

/-- Exact cylinder probability on a finite Boolean cube. -/
theorem bernProb_cylinder {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) (S : Finset ι) :
    bernProb p {ω : ι → Bool | ∀ i ∈ S, ω i = true} = p ^ S.card := by
  let e : (ι → Bool) ≃ ((S → Bool) × (({i : ι // i ∉ S}) → Bool)) :=
    { toFun := fun ω ↦ (fun x ↦ ω x.1, fun x ↦ ω x.1)
      invFun := fun f i ↦ if hi : i ∈ S then f.1 ⟨i, hi⟩ else f.2 ⟨i, hi⟩
      left_inv := fun ω ↦ by funext i; by_cases hi : i ∈ S <;> simp [hi]
      right_inv := fun ⟨f₁, f₂⟩ ↦ by ext ⟨i, hi⟩ <;> simp [hi] }
  simp only [bernProb]
  have hsum_eq :
      (∑ ω : ι → Bool,
        ({ω : ι → Bool | ∀ i ∈ S, ω i = true}).indicator (bernWeight p) ω) =
      ∑ fg : (S → Bool) × (({i : ι // i ∉ S}) → Bool),
        if (∀ x : S, fg.1 x = true) then bernWeight p fg.1 * bernWeight p fg.2 else 0 := by
    refine Fintype.sum_equiv e _ _ fun ω ↦ ?_
    have hiff : (∀ i ∈ S, ω i = true) ↔ ∀ x : S, (e ω).1 x = true :=
      ⟨fun h x ↦ h x.1 x.2, fun h i hi ↦ h ⟨i, hi⟩⟩
    have hw : bernWeight p ω = bernWeight p (e ω).1 * bernWeight p (e ω).2 := by
      unfold bernWeight
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : ι ↦ i ∈ S)]
      congr 1
      · refine Finset.prod_bij (fun i hi ↦ ⟨i, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun x _ ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, rfl⟩)
          (fun _ _ ↦ rfl)
      · refine Finset.prod_bij (fun i hi ↦ ⟨i, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun x _ ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, rfl⟩)
          (fun _ _ ↦ rfl)
    by_cases h : ∀ i ∈ S, ω i = true
    · rw [Set.indicator_of_mem (show ω ∈ {ω | ∀ i ∈ S, ω i = true} from h), hw]
      have h1 : ∀ x : S, (e ω).1 x = true := hiff.mp h
      simp only [h1, implies_true, ↓reduceIte]
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | ∀ i ∈ S, ω i = true} from h)]
      have h1 : ¬ ∀ x : S, (e ω).1 x = true := mt hiff.mpr h
      simp only [h1, ↓reduceIte]
  rw [hsum_eq, Fintype.sum_prod_type]
  have hsum2 : ∑ g : ({i : ι // i ∉ S} → Bool), bernWeight p g = 1 := sum_bernWeight_eq_one p
  have h1 : ∀ f : S → Bool,
      (∑ g : ({i : ι // i ∉ S} → Bool),
        if (∀ x : S, f x = true) then bernWeight p f * bernWeight p g else 0) =
      if f = fun _ ↦ true then p ^ S.card else 0 := by
    intro f
    by_cases hf : ∀ x : S, f x = true
    · have hfeq : f = fun _ ↦ true := funext hf
      rw [hfeq]
      have hbf : bernWeight p (fun _ : S ↦ true) = p ^ S.card := by simp [bernWeight]
      simp only [implies_true, ↓reduceIte, hbf, ← Finset.mul_sum, hsum2, mul_one]
    · have hfne : f ≠ fun _ ↦ true := fun h ↦ hf (fun x ↦ congrFun h x)
      simp only [hfne, hf, ↓reduceIte, Finset.sum_const_zero]
  simp_rw [h1]
  simp

/-- Exact edge-subset probability in `G(V, p)`: for any finset `S` of non-diagonal pairs,
`G(V, p).real {G | ∀ e ∈ S, e.1 ∈ G.edgeSet} = (p : ℝ) ^ S.card`. -/
theorem binomialRandom_real_edgeSubset {V : Type*} [Finite V] (p : unitInterval)
    (S : Finset {e : Sym2 V // ¬ e.IsDiag}) :
    G(V, p).real {G : SimpleGraph V | ∀ e ∈ S, e.1 ∈ G.edgeSet} = (p : ℝ) ^ S.card := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [binomialRandom_real_eq_bernProb]
  have hpre : (graphEdgeEquiv V) ⁻¹' {G : SimpleGraph V | ∀ e ∈ S, e.1 ∈ G.edgeSet} =
      {ω : {e : Sym2 V // ¬ e.IsDiag} → Bool | ∀ e ∈ S, ω e = true} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, graphEdgeEquiv_mem_edgeSet]
  rw [hpre, bernProb_cylinder]

end BooleanCube

/-! ### 2. Monotonicity in `p` and the van den Berg–Kesten (BK) Inequality -/

section MonotonicityAndBK

/-- Increasing (upward-closed) event on a Boolean cube `ι → Bool`. -/
def IsIncreasingEvent {ι : Type*} (A : Set (ι → Bool)) : Prop :=
  ∀ ⦃ω₁ ω₂ : ι → Bool⦄, (∀ i, ω₁ i = true → ω₂ i = true) → ω₁ ∈ A → ω₂ ∈ A

/-- Characterization of `IsIncreasingEvent A`. -/
theorem isIncreasingEvent_iff {ι : Type*} {A : Set (ι → Bool)} :
    IsIncreasingEvent A ↔
      ∀ ⦃ω₁ ω₂ : ι → Bool⦄, (∀ i, ω₁ i = true → ω₂ i = true) → ω₁ ∈ A → ω₂ ∈ A :=
  Iff.rfl

private lemma sum_bool_split_coord {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι)
    (F : (ι → Bool) → ℝ) :
    ∑ ω : ι → Bool, F ω =
      ∑ ω' : ({i : ι // i ≠ j} → Bool),
        (F (fun i ↦ if h : i = j then false else ω' ⟨i, h⟩) +
         F (fun i ↦ if h : i = j then true else ω' ⟨i, h⟩)) := by
  let e : (ι → Bool) ≃ (({i : ι // i ≠ j} → Bool) × Bool) :=
    { toFun := fun ω ↦ (fun x ↦ ω x.1, ω j)
      invFun := fun p i ↦ if h : i = j then p.2 else p.1 ⟨i, h⟩
      left_inv := fun ω ↦ by funext i; by_cases h : i = j <;> simp [h]
      right_inv := fun ⟨ω', b⟩ ↦ by
        ext x
        · simp [x.2]
        · simp }
  rw [← Fintype.sum_equiv e.symm _ F (fun _ ↦ rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ω' _ ↦ ?_
  rw [Fintype.sum_bool, add_comm]
  rfl

private lemma bernProb_mono_p_aux : ∀ (m : ℕ) {p₁ p₂ : ℝ} (_ : 0 ≤ p₁) (_ : p₁ ≤ p₂) (_ : p₂ ≤ 1)
    {A : Set (Fin m → Bool)} (_ : IsIncreasingEvent A),
    bernProb p₁ A ≤ bernProb p₂ A
  | 0, p₁, p₂, _, _, _, A, _ => by
    simp only [bernProb]
    exact Finset.sum_le_sum fun ω _ ↦ by
      by_cases h : ω ∈ A
      · simp [Set.indicator_of_mem h, bernWeight]
      · simp [Set.indicator_of_notMem h]
  | m + 1, p₁, p₂, hp1, hp12, hp2, A, hA => by
    classical
    let ext : (Fin m → Bool) → Bool → (Fin (m + 1) → Bool) := fun ω' b i ↦
      if h : i.val < m then ω' ⟨i.val, h⟩ else b
    let A₀ : Set (Fin m → Bool) := {ω' | ext ω' false ∈ A}
    let A₁ : Set (Fin m → Bool) := {ω' | ext ω' true ∈ A}
    have hA₀_inc : IsIncreasingEvent A₀ := by
      intro ω₁ ω₂ hle hmem
      refine hA (fun i hi ↦ ?_) hmem
      dsimp only [ext] at hi ⊢
      by_cases h : i.val < m
      · simp only [h, ↓reduceDIte] at hi ⊢
        exact hle ⟨i.val, h⟩ hi
      · simp [h] at hi
    have hA₁_inc : IsIncreasingEvent A₁ := by
      intro ω₁ ω₂ hle hmem
      refine hA (fun i hi ↦ ?_) hmem
      dsimp only [ext] at hi ⊢
      by_cases h : i.val < m
      · simp only [h, ↓reduceDIte] at hi ⊢
        exact hle ⟨i.val, h⟩ hi
      · simp [h]
    have hsub : A₀ ⊆ A₁ := by
      intro ω' hmem
      refine hA (fun i hi ↦ ?_) hmem
      dsimp only [ext] at hi ⊢
      by_cases h : i.val < m
      · simp only [h, ↓reduceDIte] at hi ⊢
        exact hi
      · simp [h]
    have hdecomp : ∀ p : ℝ, bernProb p A = p * bernProb p A₁ + (1 - p) * bernProb p A₀ := by
      intro p
      let e : (Fin (m + 1) → Bool) ≃ ((Fin m → Bool) × Bool) :=
        { toFun := fun ω ↦ (fun i ↦ ω i.castSucc, ω (Fin.last m))
          invFun := fun xb ↦ ext xb.1 xb.2
          left_inv := fun ω ↦ by
            funext i
            dsimp only [ext]
            by_cases hi : i.val < m
            · simp [hi]
            · have heq : i = Fin.last m := Fin.ext (by
                have hlt := i.isLt
                simp only [Fin.val_last]; omega)
              simp [heq]
          right_inv := fun ⟨ω', b⟩ ↦ by
            ext i
            · simp [ext]
            · simp [ext] }
      have hw : ∀ (ω' : Fin m → Bool) (b : Bool),
          bernWeight p (ext ω' b) = (if b then p else 1 - p) * bernWeight p ω' := by
        intro ω' b
        unfold bernWeight
        rw [Fin.prod_univ_castSucc, mul_comm]
        congr 1
        · simp [ext]
        · refine Finset.prod_congr rfl fun i _ ↦ ?_
          simp [ext]
      simp only [bernProb]
      have h1 : (∑ ω : Fin (m + 1) → Bool, A.indicator (bernWeight p) ω) =
          ∑ xb : (Fin m → Bool) × Bool,
            A.indicator (bernWeight p) (ext xb.1 xb.2) :=
        (Fintype.sum_equiv e.symm _ _ (fun _ ↦ rfl)).symm
      rw [h1, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool]
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun ω' _ ↦ ?_
        by_cases h1 : ω' ∈ A₁
        · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (show ext ω' true ∈ A from h1),
            hw ω' true]
          simp
        · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (show ext ω' true ∉ A from h1),
            mul_zero]
      · refine Finset.sum_congr rfl fun ω' _ ↦ ?_
        by_cases h0 : ω' ∈ A₀
        · rw [Set.indicator_of_mem h0, Set.indicator_of_mem (show ext ω' false ∈ A from h0),
            hw ω' false]
          simp
        · rw [Set.indicator_of_notMem h0, Set.indicator_of_notMem (show ext ω' false ∉ A from h0),
            mul_zero]
    rw [hdecomp p₁, hdecomp p₂]
    have ih₀ : bernProb p₁ A₀ ≤ bernProb p₂ A₀ := bernProb_mono_p_aux m hp1 hp12 hp2 hA₀_inc
    have ih₁ : bernProb p₁ A₁ ≤ bernProb p₂ A₁ := bernProb_mono_p_aux m hp1 hp12 hp2 hA₁_inc
    have h01 : bernProb p₁ A₀ ≤ bernProb p₁ A₁ := bernProb_mono_set hp1 (hp12.trans hp2) hsub
    nlinarith

/-- Monotonicity of `G(V, p)` in `p` for monotone increasing graph properties. -/
theorem binomialRandom_real_mono_p {V : Type*} [Finite V] {p₁ p₂ : unitInterval}
    (hp : (p₁ : ℝ) ≤ (p₂ : ℝ)) {A : Set (SimpleGraph V)}
    (hA : ∀ ⦃G₁ G₂ : SimpleGraph V⦄, G₁ ≤ G₂ → G₁ ∈ A → G₂ ∈ A) :
    G(V, p₁).real A ≤ G(V, p₂).real A := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [binomialRandom_real_eq_bernProb, binomialRandom_real_eq_bernProb]
  let e := Fintype.equivFin {e : Sym2 V // ¬ e.IsDiag}
  rw [← bernProb_equiv e.symm (p₁ : ℝ), ← bernProb_equiv e.symm (p₂ : ℝ)]
  refine bernProb_mono_p_aux _ p₁.2.1 hp p₂.2.2 ?_
  intro ω₁ ω₂ hle hmem
  exact hA (graphEdgeEquiv_mono fun i hi ↦ by simpa using hle (e i) hi) hmem

/-- Disjoint occurrence `A ◻ B` of two events on a Boolean cube `ι → Bool`. -/
def disjOcc {ι : Type*} [DecidableEq ι] (A B : Set (ι → Bool)) : Set (ι → Bool) :=
  {ω | ∃ S : Finset ι,
    (fun i ↦ ω i && decide (i ∈ S)) ∈ A ∧ (fun i ↦ ω i && decide (i ∉ S)) ∈ B}

/-- **van den Berg–Kesten (BK) inequality** on `Fin m → Bool` via coordinate duplication. -/
private theorem bernProb_disjOcc_le_fin {m : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {A B : Set (Fin m → Bool)} (hA : IsIncreasingEvent A) (hB : IsIncreasingEvent B) :
    bernProb p (disjOcc A B) ≤ bernProb p A * bernProb p B := by
  let mergeL : ℕ → Finset (Fin m) → (Fin m → Bool) → (Fin m → Bool) → (Fin m → Bool) :=
    fun k S ω₁ _ i ↦ if i.val < k then ω₁ i else ω₁ i && decide (i ∈ S)
  let mergeR : ℕ → Finset (Fin m) → (Fin m → Bool) → (Fin m → Bool) → (Fin m → Bool) :=
    fun k S ω₁ ω₂ i ↦ if i.val < k then ω₂ i else ω₁ i && decide (i ∉ S)
  let C : ℕ → Set ((Fin m → Bool) × (Fin m → Bool)) := fun k ↦
    {ωp | ∃ S : Finset (Fin m), mergeL k S ωp.1 ωp.2 ∈ A ∧ mergeR k S ωp.1 ωp.2 ∈ B}
  let P : ℕ → ℝ := fun k ↦
    ∑ ω₁ : Fin m → Bool, ∑ ω₂ : Fin m → Bool,
      (C k).indicator (fun q ↦ bernWeight p q.1 * bernWeight p q.2) (ω₁, ω₂)
  have hP0 : P 0 = bernProb p (disjOcc A B) := by
    simp only [P, bernProb]
    refine Finset.sum_congr rfl fun ω₁ _ ↦ ?_
    have hmem : ∀ ω₂, (ω₁, ω₂) ∈ C 0 ↔ ω₁ ∈ disjOcc A B := by
      intro ω₂; simp [C, mergeL, mergeR, disjOcc]
    by_cases h : ω₁ ∈ disjOcc A B
    · rw [Set.indicator_of_mem h]
      calc ∑ ω₂ : Fin m → Bool,
            (C 0).indicator (fun q ↦ bernWeight p q.1 * bernWeight p q.2) (ω₁, ω₂)
          = ∑ ω₂ : Fin m → Bool, bernWeight p ω₁ * bernWeight p ω₂ :=
            Finset.sum_congr rfl fun ω₂ _ ↦ Set.indicator_of_mem ((hmem ω₂).mpr h) _
        _ = bernWeight p ω₁ * ∑ ω₂ : Fin m → Bool, bernWeight p ω₂ := (Finset.mul_sum ..).symm
        _ = bernWeight p ω₁ := by rw [sum_bernWeight_eq_one, mul_one]
    · rw [Set.indicator_of_notMem h]
      refine Finset.sum_eq_zero fun ω₂ _ ↦ ?_
      exact Set.indicator_of_notMem (mt (hmem ω₂).mp h) _
  have hPm : P m = bernProb p A * bernProb p B := by
    have hCm : ∀ ω₁ ω₂ : Fin m → Bool, (ω₁, ω₂) ∈ C m ↔ ω₁ ∈ A ∧ ω₂ ∈ B := by
      intro ω₁ ω₂
      simp only [C, Set.mem_ofPred_eq, mergeL, mergeR, Fin.is_lt, ↓reduceIte]
      exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨∅, h1, h2⟩⟩
    simp only [P, bernProb]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ω₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω₂ _ ↦ ?_
    by_cases h1 : ω₁ ∈ A <;> by_cases h2 : ω₂ ∈ B
    · rw [Set.indicator_of_mem ((hCm ω₁ ω₂).mpr ⟨h1, h2⟩),
        Set.indicator_of_mem h1, Set.indicator_of_mem h2]
    · rw [Set.indicator_of_notMem (by rw [hCm]; tauto), Set.indicator_of_notMem h2, mul_zero]
    · rw [Set.indicator_of_notMem (by rw [hCm]; tauto), Set.indicator_of_notMem h1, zero_mul]
    · rw [Set.indicator_of_notMem (by rw [hCm]; tauto), Set.indicator_of_notMem h1, zero_mul]
  have hstep : ∀ k : ℕ, k < m → P k ≤ P (k + 1) := by
    intro k hk
    let j : Fin m := ⟨k, hk⟩
    have hsplit : ∀ F : (Fin m → Bool) → (Fin m → Bool) → ℝ,
        ∑ ω₁ : Fin m → Bool, ∑ ω₂ : Fin m → Bool, F ω₁ ω₂ =
        ∑ ω₁' : ({i : Fin m // i ≠ j} → Bool), ∑ ω₂' : ({i : Fin m // i ≠ j} → Bool),
          (F (fun i ↦ if h : i = j then false else ω₁' ⟨i, h⟩)
             (fun i ↦ if h : i = j then false else ω₂' ⟨i, h⟩) +
           F (fun i ↦ if h : i = j then false else ω₁' ⟨i, h⟩)
             (fun i ↦ if h : i = j then true else ω₂' ⟨i, h⟩) +
           F (fun i ↦ if h : i = j then true else ω₁' ⟨i, h⟩)
             (fun i ↦ if h : i = j then false else ω₂' ⟨i, h⟩) +
           F (fun i ↦ if h : i = j then true else ω₁' ⟨i, h⟩)
             (fun i ↦ if h : i = j then true else ω₂' ⟨i, h⟩)) := by
      intro F
      rw [sum_bool_split_coord j (fun ω₁ ↦ ∑ ω₂, F ω₁ ω₂)]
      refine Finset.sum_congr rfl fun ω₁' _ ↦ ?_
      rw [sum_bool_split_coord j (fun ω₂ ↦ F _ ω₂), sum_bool_split_coord j (fun ω₂ ↦ F _ ω₂),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω₂' _ ↦ by ring
    dsimp only [P]
    rw [hsplit, hsplit]
    refine Finset.sum_le_sum fun ω₁' _ ↦ Finset.sum_le_sum fun ω₂' _ ↦ ?_
    let mk₁ : Bool → (Fin m → Bool) := fun b i ↦ if h : i = j then b else ω₁' ⟨i, h⟩
    let mk₂ : Bool → (Fin m → Bool) := fun b i ↦ if h : i = j then b else ω₂' ⟨i, h⟩
    have hw_eq : ∀ (ω' : {i : Fin m // i ≠ j} → Bool) (b : Bool),
        bernWeight p (fun i ↦ if h : i = j then b else ω' ⟨i, h⟩) =
        (if b then p else 1 - p) *
          ∏ i : {i : Fin m // i ≠ j}, if ω' i then p else 1 - p := by
      intro ω' b
      unfold bernWeight
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      simp only [↓reduceDIte]
      congr 1
      refine Finset.prod_bij (fun i hi ↦ ⟨i, Finset.ne_of_mem_erase hi⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun x _ ↦ ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩, rfl⟩)
        (fun i hi ↦ by simp [Finset.ne_of_mem_erase hi])
    let R₁ : ℝ := ∏ i : {i : Fin m // i ≠ j}, if ω₁' i then p else 1 - p
    let R₂ : ℝ := ∏ i : {i : Fin m // i ≠ j}, if ω₂' i then p else 1 - p
    have hR_nn : 0 ≤ R₁ * R₂ :=
      mul_nonneg (Finset.prod_nonneg fun i _ ↦ by cases ω₁' i <;> simp <;> linarith)
        (Finset.prod_nonneg fun i _ ↦ by cases ω₂' i <;> simp <;> linarith)
    let f : Bool → Bool → Prop := fun u v ↦ (mk₁ u, mk₂ v) ∈ C (k + 1)
    have hf_mono : ∀ u₁ u₂ v₁ v₂ : Bool,
        (u₁ = true → u₂ = true) → (v₁ = true → v₂ = true) → f u₁ v₁ → f u₂ v₂ := by
      rintro u₁ u₂ v₁ v₂ hu hv ⟨S, h1, h2⟩
      refine ⟨S, hA (fun i hi ↦ ?_) h1, hB (fun i hi ↦ ?_) h2⟩
      · dsimp only [mergeL, mk₁] at hi ⊢
        by_cases hij : i = j
        · subst hij
          have hlt : j.val < k + 1 := Nat.lt_succ_self k
          simp only [hlt, ↓reduceIte, ↓reduceDIte] at hi ⊢
          exact hu hi
        · simp only [hij, ↓reduceDIte] at hi ⊢
          exact hi
      · dsimp only [mergeR, mk₁, mk₂] at hi ⊢
        by_cases hij : i = j
        · subst hij
          have hlt : j.val < k + 1 := Nat.lt_succ_self k
          simp only [hlt, ↓reduceIte, ↓reduceDIte] at hi ⊢
          exact hv hi
        · simp only [hij, ↓reduceDIte] at hi ⊢
          exact hi
    have hCk_false : ∀ v : Bool, (mk₁ false, mk₂ v) ∈ C k ↔ f false false := by
      intro v
      constructor
      · rintro ⟨S, h1, h2⟩
        refine ⟨S, ?_, ?_⟩
        · convert h1 using 1; funext i
          by_cases hij : i = j
          · subst hij; simp [mergeL, mk₁, j]
          · have hlt : i.val < k + 1 ↔ i.val < k := by
              have : i.val ≠ k := fun h ↦ hij (Fin.ext h)
              omega
            simp [mergeL, mk₁, hij, hlt]
        · convert h2 using 1; funext i
          by_cases hij : i = j
          · subst hij; simp [mergeR, mk₁, mk₂, j]
          · have hlt : i.val < k + 1 ↔ i.val < k := by
              have : i.val ≠ k := fun h ↦ hij (Fin.ext h)
              omega
            simp [mergeR, mk₁, mk₂, hij, hlt]
      · rintro ⟨S, h1, h2⟩
        refine ⟨S, ?_, ?_⟩
        · convert h1 using 1; funext i
          by_cases hij : i = j
          · subst hij; simp [mergeL, mk₁, j]
          · have hlt : i.val < k + 1 ↔ i.val < k := by
              have : i.val ≠ k := fun h ↦ hij (Fin.ext h)
              omega
            simp [mergeL, mk₁, hij, hlt]
        · convert h2 using 1; funext i
          by_cases hij : i = j
          · subst hij; simp [mergeR, mk₁, mk₂, j]
          · have hlt : i.val < k + 1 ↔ i.val < k := by
              have : i.val ≠ k := fun h ↦ hij (Fin.ext h)
              omega
            simp [mergeR, mk₁, mk₂, hij, hlt]
    have hCk_true : ∀ v : Bool, (mk₁ true, mk₂ v) ∈ C k ↔ f true false ∨ f false true := by
      intro v
      constructor
      · rintro ⟨S, h1, h2⟩
        by_cases hjS : j ∈ S
        · left
          refine ⟨S, ?_, ?_⟩
          · convert h1 using 1; funext i
            by_cases hij : i = j
            · subst hij; simp [mergeL, mk₁, j, hjS]
            · have hlt : i.val < k + 1 ↔ i.val < k := by
                have : i.val ≠ k := fun h ↦ hij (Fin.ext h)
                omega
              simp [mergeL, mk₁, hij, hlt]
          · convert h2 using 1; funext i
            by_cases hij : i = j
            · subst hij; simp [mergeR, mk₁, mk₂, j, hjS]
            · have hlt : i.val < k + 1 ↔ i.val < k := by
                have : i.val ≠ k := fun h ↦ hij (Fin.ext h)
                omega
              simp [mergeR, mk₁, mk₂, hij, hlt]
        · right
          refine ⟨S, ?_, ?_⟩
          · convert h1 using 1; funext i
            by_cases hij : i = j
            · subst hij; simp [mergeL, mk₁, j, hjS]
            · have hlt : i.val < k + 1 ↔ i.val < k := by
                have : i.val ≠ k := fun h ↦ hij (Fin.ext h)
                omega
              simp [mergeL, mk₁, hij, hlt]
          · convert h2 using 1; funext i
            by_cases hij : i = j
            · subst hij; simp [mergeR, mk₁, mk₂, j, hjS]
            · have hlt : i.val < k + 1 ↔ i.val < k := by
                have : i.val ≠ k := fun h ↦ hij (Fin.ext h)
                omega
              simp [mergeR, mk₁, mk₂, hij, hlt]
      · rintro (⟨S, h1, h2⟩ | ⟨S, h1, h2⟩)
        · refine ⟨insert j S, ?_, ?_⟩
          · convert h1 using 1; funext i
            by_cases hij : i = j
            · subst hij; simp [mergeL, mk₁, j]
            · have hlt : i.val < k + 1 ↔ i.val < k := by
                have : i.val ≠ k := fun h ↦ hij (Fin.ext h)
                omega
              simp [mergeL, mk₁, hij, hlt]
          · convert h2 using 1; funext i
            by_cases hij : i = j
            · subst hij; simp [mergeR, mk₁, mk₂, j]
            · have hlt : i.val < k + 1 ↔ i.val < k := by
                have : i.val ≠ k := fun h ↦ hij (Fin.ext h)
                omega
              simp [mergeR, mk₁, mk₂, hij, hlt]
        · refine ⟨S.erase j, ?_, ?_⟩
          · convert h1 using 1; funext i
            by_cases hij : i = j
            · subst hij; simp [mergeL, mk₁, j]
            · have hlt : i.val < k + 1 ↔ i.val < k := by
                have : i.val ≠ k := fun h ↦ hij (Fin.ext h)
                omega
              simp [mergeL, mk₁, hij, hlt]
          · convert h2 using 1; funext i
            by_cases hij : i = j
            · subst hij; simp [mergeR, mk₁, mk₂, j]
            · have hlt : i.val < k + 1 ↔ i.val < k := by
                have : i.val ≠ k := fun h ↦ hij (Fin.ext h)
                omega
              simp [mergeR, mk₁, mk₂, hij, hlt]
    have hw₁ : ∀ b : Bool, bernWeight p (mk₁ b) = (if b then p else 1 - p) * R₁ :=
      fun b ↦ hw_eq ω₁' b
    have hw₂ : ∀ b : Bool, bernWeight p (mk₂ b) = (if b then p else 1 - p) * R₂ :=
      fun b ↦ hw_eq ω₂' b
    let term : Prop → ℝ → ℝ := fun P x ↦ by classical exact if P then x else 0
    have hterm_eq : ∀ (S : Set ((Fin m → Bool) × (Fin m → Bool))) (u v : Bool),
        S.indicator (fun q ↦ bernWeight p q.1 * bernWeight p q.2) (mk₁ u, mk₂ v) =
        term ((mk₁ u, mk₂ v) ∈ S)
          (((if u then p else 1 - p) * R₁) * ((if v then p else 1 - p) * R₂)) := by
      intro S u v
      by_cases h : (mk₁ u, mk₂ v) ∈ S
      · simp [term, h, hw₁, hw₂]
      · simp [term, h]
    change (C k).indicator (fun q ↦ bernWeight p q.1 * bernWeight p q.2) (mk₁ false, mk₂ false) +
      (C k).indicator (fun q ↦ bernWeight p q.1 * bernWeight p q.2) (mk₁ false, mk₂ true) +
      (C k).indicator (fun q ↦ bernWeight p q.1 * bernWeight p q.2) (mk₁ true, mk₂ false) +
      (C k).indicator (fun q ↦ bernWeight p q.1 * bernWeight p q.2) (mk₁ true, mk₂ true) ≤
      (C (k + 1)).indicator (fun q ↦ bernWeight p q.1 * bernWeight p q.2) (mk₁ false, mk₂ false) +
      (C (k + 1)).indicator (fun q ↦ bernWeight p q.1 * bernWeight p q.2) (mk₁ false, mk₂ true) +
      (C (k + 1)).indicator (fun q ↦ bernWeight p q.1 * bernWeight p q.2) (mk₁ true, mk₂ false) +
      (C (k + 1)).indicator (fun q ↦ bernWeight p q.1 * bernWeight p q.2) (mk₁ true, mk₂ true)
    simp only [hterm_eq, hCk_false, hCk_true, Bool.false_eq_true, ↓reduceIte]
    change term (f false false) (((1 - p) * R₁) * ((1 - p) * R₂)) +
      term (f false false) (((1 - p) * R₁) * (p * R₂)) +
      term (f true false ∨ f false true) ((p * R₁) * ((1 - p) * R₂)) +
      term (f true false ∨ f false true) ((p * R₁) * (p * R₂)) ≤
      term (f false false) (((1 - p) * R₁) * ((1 - p) * R₂)) +
      term (f false true) (((1 - p) * R₁) * (p * R₂)) +
      term (f true false) ((p * R₁) * ((1 - p) * R₂)) +
      term (f true true) ((p * R₁) * (p * R₂))
    have hq01 : 0 ≤ (1 - p) * R₁ * (p * R₂) := by
      have : (1 - p) * R₁ * (p * R₂) = (1 - p) * p * (R₁ * R₂) := by ring
      rw [this]; exact mul_nonneg (mul_nonneg (by linarith) hp0) hR_nn
    have hq11 : 0 ≤ p * R₁ * (p * R₂) := by
      have : p * R₁ * (p * R₂) = p * p * (R₁ * R₂) := by ring
      rw [this]; exact mul_nonneg (mul_nonneg hp0 hp0) hR_nn
    by_cases h00 : f false false
    · have h01 : f false true := hf_mono _ _ _ _ id (fun _ ↦ rfl) h00
      have h10 : f true false := hf_mono _ _ _ _ (fun _ ↦ rfl) id h00
      have h11 : f true true := hf_mono _ _ _ _ (fun _ ↦ rfl) (fun _ ↦ rfl) h00
      simp only [term, h00, h01, h10, h11, or_self, ↓reduceIte]
      exact le_rfl
    · by_cases h10 : f true false
      · have h11 : f true true := hf_mono _ _ _ _ id (fun _ ↦ rfl) h10
        by_cases h01 : f false true
        · simp only [term, h00, h01, h10, h11, or_self, ↓reduceIte]
          linarith
        · simp only [term, h00, h01, h10, h11, true_or, ↓reduceIte]
          linarith
      · by_cases h01 : f false true
        · have h11 : f true true := hf_mono _ _ _ _ (fun _ ↦ rfl) id h01
          simp only [term, h00, h01, h10, h11, or_true, ↓reduceIte]
          linarith
        · by_cases h11 : f true true
          · simp only [term, h00, h01, h10, h11, or_self, ↓reduceIte]
            linarith
          · simp only [term, h00, h01, h10, h11, or_self, ↓reduceIte]
            exact le_rfl
  have hmono : ∀ k : ℕ, k ≤ m → P 0 ≤ P k := by
    intro k hk
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact (ih (Nat.le_of_succ_le hk)).trans (hstep k hk)
  rw [← hP0, ← hPm]
  exact hmono m le_rfl

/-- **van den Berg–Kesten (BK) inequality** on any finite Boolean cube `ι → Bool`. -/
theorem bernProb_disjOcc_le {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {A B : Set (ι → Bool)}
    (hA : IsIncreasingEvent A) (hB : IsIncreasingEvent B) :
    bernProb p (disjOcc A B) ≤ bernProb p A * bernProb p B := by
  classical
  let e := Fintype.equivFin ι
  rw [← bernProb_equiv e.symm p (disjOcc A B), ← bernProb_equiv e.symm p A,
    ← bernProb_equiv e.symm p B]
  simp only [Equiv.symm_symm]
  have hdisj_pre : ((fun ω : Fin (Fintype.card ι) → Bool ↦ ω ∘ e) ⁻¹' disjOcc A B) =
      disjOcc ((fun ω ↦ ω ∘ e) ⁻¹' A) ((fun ω ↦ ω ∘ e) ⁻¹' B) := by
    ext ω
    simp only [Set.mem_preimage, disjOcc, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨S, h1, h2⟩
      refine ⟨S.map e.toEmbedding, ?_, ?_⟩
      · convert h1 using 1; funext i; simp [Function.comp]
      · convert h2 using 1; funext i; simp [Function.comp]
    · rintro ⟨T, h1, h2⟩
      refine ⟨T.map e.symm.toEmbedding, ?_, ?_⟩
      · convert h1 using 1; funext i; simp [Function.comp]
      · convert h2 using 1; funext i; simp [Function.comp]
  rw [hdisj_pre]
  refine bernProb_disjOcc_le_fin hp0 hp1 ?_ ?_
  · intro ω₁ ω₂ hle hmem; exact hA (fun i hi ↦ hle (e i) hi) hmem
  · intro ω₁ ω₂ hle hmem; exact hB (fun i hi ↦ hle (e i) hi) hmem

/-- Multi-event disjoint occurrence of a finite indexed family of events on `ι → Bool`. -/
def disjOccFamily {ι α : Type*} [DecidableEq ι] (s : Finset α) (F : α → Set (ι → Bool)) :
    Set (ι → Bool) :=
  {ω | ∃ W : α → Finset ι,
    (∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (W a) (W b)) ∧
    ∀ a ∈ s, (fun i ↦ ω i && decide (i ∈ W a)) ∈ F a}

/-- Membership characterization of `disjOccFamily s F`. -/
theorem mem_disjOccFamily_iff {ι α : Type*} [DecidableEq ι] {s : Finset α}
    {F : α → Set (ι → Bool)} {ω : ι → Bool} :
    ω ∈ disjOccFamily s F ↔
      ∃ W : α → Finset ι,
        (∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (W a) (W b)) ∧
        ∀ a ∈ s, (fun i ↦ ω i && decide (i ∈ W a)) ∈ F a :=
  Iff.rfl

/-- **Multi-event BK inequality**: for any finite family of increasing events `F a`,
`bernProb p (disjOccFamily s F) ≤ ∏ a ∈ s, bernProb p (F a)`. -/
theorem bernProb_disjOccFamily_le {ι α : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s : Finset α) (F : α → Set (ι → Bool))
    (hF : ∀ a ∈ s, IsIncreasingEvent (F a)) :
    bernProb p (disjOccFamily s F) ≤ ∏ a ∈ s, bernProb p (F a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have huniv : disjOccFamily (∅ : Finset α) F = Set.univ := by
      ext ω; simp [disjOccFamily]
    rw [huniv, Finset.prod_empty]
    simp only [bernProb, Set.indicator_univ, sum_bernWeight_eq_one, le_refl]
  | @insert a s has ih =>
    have hsub : disjOccFamily (insert a s) F ⊆ disjOcc (F a) (disjOccFamily s F) := by
      rintro ω ⟨W, hdisj, hmem⟩
      refine ⟨W a, hmem a (Finset.mem_insert_self a s), W, ?_, ?_⟩
      · intro b hb c hc hbc
        exact hdisj b (Finset.mem_insert_of_mem hb) c (Finset.mem_insert_of_mem hc) hbc
      · intro b hb
        have hba : a ≠ b := fun h ↦ has (h ▸ hb)
        have hdisj_ab : Disjoint (W a) (W b) :=
          hdisj a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb) hba
        have hEq : (fun i ↦ (ω i && decide (i ∉ W a)) && decide (i ∈ W b)) =
            (fun i ↦ ω i && decide (i ∈ W b)) := by
          funext i
          by_cases hib : i ∈ W b
          · have hia : i ∉ W a := fun h ↦ Finset.disjoint_left.mp hdisj_ab h hib
            simp [hib, hia]
          · simp [hib]
        rw [hEq]
        exact hmem b (Finset.mem_insert_of_mem hb)
    have hF_rest : IsIncreasingEvent (disjOccFamily s F) := by
      rintro ω₁ ω₂ hle ⟨W, hdisj, hmem⟩
      refine ⟨W, hdisj, fun b hb ↦ hF b (Finset.mem_insert_of_mem hb) (fun i hi ↦ ?_) (hmem b hb)⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi ⊢
      exact ⟨hle i hi.1, hi.2⟩
    have hFa_nn : 0 ≤ bernProb p (F a) := bernProb_nonneg hp0 hp1 (F a)
    calc bernProb p (disjOccFamily (insert a s) F)
        ≤ bernProb p (disjOcc (F a) (disjOccFamily s F)) :=
          bernProb_mono_set hp0 hp1 hsub
      _ ≤ bernProb p (F a) * bernProb p (disjOccFamily s F) :=
          bernProb_disjOcc_le hp0 hp1 (hF a (Finset.mem_insert_self a s)) hF_rest
      _ ≤ bernProb p (F a) * ∏ b ∈ s, bernProb p (F b) :=
          mul_le_mul_of_nonneg_left (ih fun b hb ↦ hF b (Finset.mem_insert_of_mem hb)) hFa_nn
      _ = ∏ b ∈ insert a s, bernProb p (F b) := by rw [Finset.prod_insert has]

end MonotonicityAndBK

/-! ### 3. Exponential-Moment Upper-Tail Bound for Vertex Degrees -/

section DegreeTail

/-- Relation between `(G.neighborSet v).ncard` and `G.degree v` on a finite vertex type. -/
theorem ncard_neighborSet_eq_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    (G.neighborSet v).ncard = G.degree v := by
  calc (G.neighborSet v).ncard
      = ((G.neighborFinset v : Set V)).ncard := by rw [SimpleGraph.coe_neighborFinset]
    _ = (G.neighborFinset v).card := Set.ncard_coe_finset _
    _ = G.degree v := SimpleGraph.card_neighborFinset_eq_degree G v

/-- **Chernoff upper-tail bound (`t = 1` MGF) for vertex degrees in `G(V, p)`**:
`G(V, p).real {G | x ≤ (G.neighborSet v).ncard} ≤ exp (2 * ((Fintype.card V - 1 : ℕ) * p) - x)`. -/
theorem binomialRandom_real_degree_ge_le {V : Type*} [Fintype V]
    (p : unitInterval) (v : V) (x : ℝ) :
    G(V, p).real {G : SimpleGraph V | x ≤ ((G.neighborSet v).ncard : ℝ)} ≤
      Real.exp (2 * (((Fintype.card V - 1 : ℕ) : ℝ) * (p : ℝ)) - x) := by
  classical
  let E := {e : Sym2 V // ¬ e.IsDiag}
  let star : Finset E :=
    (Finset.univ.erase v).attach.image fun u ↦
      ⟨s(v, u.1), Sym2.mk_isDiag_iff.not.mpr (Ne.symm (Finset.mem_erase.mp u.2).1)⟩
  have hstar_card : star.card = Fintype.card V - 1 := by
    have hinj : Function.Injective (fun u : {u : V // u ∈ Finset.univ.erase v} ↦
        (⟨s(v, u.1), Sym2.mk_isDiag_iff.not.mpr (Ne.symm (Finset.mem_erase.mp u.2).1)⟩ : E)) := by
      intro u₁ u₂ h
      have hsym := Sym2.eq_iff.mp (congrArg Subtype.val h)
      rcases hsym with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Subtype.ext h2
      · exact absurd h1.symm (Finset.mem_erase.mp u₂.2).1
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach,
      Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  have hdeg_eq : ∀ ω : E → Bool,
      ((graphEdgeEquiv V ω).neighborSet v).ncard = (star.filter fun e ↦ ω e = true).card := by
    intro ω
    classical
    rw [ncard_neighborSet_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij
      (fun u hu ↦ ⟨s(v, u), Sym2.mk_isDiag_iff.not.mpr
        ((SimpleGraph.mem_neighborFinset _ _ _).mp hu).ne⟩) ?_ ?_ ?_
    · intro u hu
      have hadj : (graphEdgeEquiv V ω).Adj v u := (SimpleGraph.mem_neighborFinset _ _ _).mp hu
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
        ⟨⟨u, Finset.mem_erase.mpr ⟨hadj.ne.symm, Finset.mem_univ u⟩⟩, Finset.mem_attach _ _, rfl⟩,
        ?_⟩
      exact (graphEdgeEquiv_mem_edgeSet ω _).mp hadj
    · intro u₁ _ u₂ _ h
      rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, h2⟩ | ⟨h1, h2⟩
      · exact h2
      · exact h2.trans h1
    · intro e he
      obtain ⟨he_star, he_true⟩ := Finset.mem_filter.mp he
      obtain ⟨⟨u, hu⟩, _, rfl⟩ := Finset.mem_image.mp he_star
      refine ⟨u, ?_, rfl⟩
      rw [SimpleGraph.mem_neighborFinset]
      exact ⟨Ne.symm (Finset.mem_erase.mp hu).1, he_true⟩
  have hmgf : ∑ ω : E → Bool, bernWeight (p : ℝ) ω *
      Real.exp ((star.filter fun e ↦ ω e = true).card : ℝ) =
      (1 - (p : ℝ) + (p : ℝ) * Real.exp 1) ^ star.card := by
    have hterm : ∀ ω : E → Bool,
        bernWeight (p : ℝ) ω * Real.exp ((star.filter fun e ↦ ω e = true).card : ℝ) =
        ∏ e : E, if ω e then (p : ℝ) * (if e ∈ star then Real.exp 1 else 1) else 1 - (p : ℝ) := by
      intro ω
      have hexp : Real.exp ((star.filter fun e ↦ ω e = true).card : ℝ) =
          ∏ e : E, if ω e then (if e ∈ star then Real.exp 1 else 1) else 1 := by
        rw [← Finset.prod_filter (p := fun e ↦ ω e = true),
          ← Finset.prod_filter (p := fun e ↦ e ∈ star), Finset.filter_filter]
        have hfilt : Finset.univ.filter (fun e : E ↦ ω e = true ∧ e ∈ star) =
            star.filter (fun e ↦ ω e = true) := by
          ext e; simp [and_comm]
        rw [hfilt, Finset.prod_const, ← Real.exp_nat_mul, mul_one]
      rw [hexp, bernWeight, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun e _ ↦ ?_
      cases ω e <;> simp
    simp_rw [hterm]
    have hps := Fintype.prod_sum
      (fun (e : E) (b : Bool) ↦
        if b = true then (p : ℝ) * (if e ∈ star then Real.exp 1 else 1) else 1 - (p : ℝ))
    rw [← hps]
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun e : E ↦ e ∈ star)]
    have h1 : ∏ e ∈ Finset.univ.filter (fun e : E ↦ e ∈ star),
        ((p : ℝ) * (if e ∈ star then Real.exp 1 else 1) + (1 - (p : ℝ))) =
        (1 - (p : ℝ) + (p : ℝ) * Real.exp 1) ^ star.card := by
      have hfilt : Finset.univ.filter (fun e : E ↦ e ∈ star) = star := by ext e; simp
      rw [hfilt]
      calc ∏ e ∈ star, ((p : ℝ) * (if e ∈ star then Real.exp 1 else 1) + (1 - (p : ℝ)))
          = ∏ _e ∈ star, (1 - (p : ℝ) + (p : ℝ) * Real.exp 1) :=
            Finset.prod_congr rfl fun e he ↦ by simp [he]; ring
        _ = (1 - (p : ℝ) + (p : ℝ) * Real.exp 1) ^ star.card := Finset.prod_const _
    have h2 : ∏ e ∈ Finset.univ.filter (fun e : E ↦ e ∉ star),
        ((p : ℝ) * (if e ∈ star then Real.exp 1 else 1) + (1 - (p : ℝ))) = 1 := by
      refine Finset.prod_eq_one fun e he ↦ ?_
      have hnot : e ∉ star := (Finset.mem_filter.mp he).2
      simp [hnot]
    rw [h1, h2, mul_one]
  have hmarkov :
      Real.exp x * G(V, p).real {G : SimpleGraph V | x ≤ ((G.neighborSet v).ncard : ℝ)} ≤
        (1 - (p : ℝ) + (p : ℝ) * Real.exp 1) ^ star.card := by
    rw [binomialRandom_real_eq_bernProb, ← hmgf]
    simp only [bernProb, Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ ↦ ?_
    by_cases hmem : ω ∈ (graphEdgeEquiv V) ⁻¹'
        {G : SimpleGraph V | x ≤ ((G.neighborSet v).ncard : ℝ)}
    · rw [Set.indicator_of_mem hmem]
      have hx_le : x ≤ ((star.filter fun e ↦ ω e = true).card : ℝ) := by
        simpa only [Set.mem_preimage, Set.mem_ofPred_eq, hdeg_eq ω] using hmem
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx_le)
        (bernWeight_nonneg p.2.1 p.2.2 ω)
    · rw [Set.indicator_of_notMem hmem, mul_zero]
      exact mul_nonneg (bernWeight_nonneg p.2.1 p.2.2 ω) (Real.exp_pos _).le
  have hbase : 1 - (p : ℝ) + (p : ℝ) * Real.exp 1 ≤ Real.exp (2 * (p : ℝ)) := by
    have he2 : Real.exp 1 - 1 ≤ 2 := by
      have := Real.exp_one_lt_d9
      linarith
    have hlin : 1 - (p : ℝ) + (p : ℝ) * Real.exp 1 ≤ 1 + 2 * (p : ℝ) := by
      have hp0 : 0 ≤ (p : ℝ) := p.2.1
      nlinarith
    exact hlin.trans (by linarith [Real.add_one_le_exp (2 * (p : ℝ))])
  have hpow : (1 - (p : ℝ) + (p : ℝ) * Real.exp 1) ^ star.card ≤
      Real.exp (2 * (((Fintype.card V - 1 : ℕ) : ℝ) * (p : ℝ))) := by
    have hnn : 0 ≤ 1 - (p : ℝ) + (p : ℝ) * Real.exp 1 := by
      have hp0 : 0 ≤ (p : ℝ) := p.2.1
      have hp1 : (p : ℝ) ≤ 1 := p.2.2
      have he : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
      nlinarith
    calc (1 - (p : ℝ) + (p : ℝ) * Real.exp 1) ^ star.card
        ≤ (Real.exp (2 * (p : ℝ))) ^ star.card := pow_le_pow_left₀ hnn hbase star.card
      _ = Real.exp ((star.card : ℝ) * (2 * (p : ℝ))) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (2 * (((Fintype.card V - 1 : ℕ) : ℝ) * (p : ℝ))) := by
          rw [hstar_card]; ring_nf
  have hdiv : G(V, p).real {G : SimpleGraph V | x ≤ ((G.neighborSet v).ncard : ℝ)} ≤
      Real.exp (2 * (((Fintype.card V - 1 : ℕ) : ℝ) * (p : ℝ))) / Real.exp x := by
    rw [le_div_iff₀ (Real.exp_pos x), mul_comm]
    exact hmarkov.trans hpow
  rwa [← Real.exp_sub] at hdiv

end DegreeTail

end Papers.arxiv_1709_09152
