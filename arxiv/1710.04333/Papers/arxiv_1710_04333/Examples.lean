module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henning Koehler, "Modular decomposition of
   transitive graphs and transitively orienting their complements", arXiv:1710.04333 (v1),
   https://arxiv.org/abs/1710.04333. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1710_04333.ComplementOrientation
public import Papers.arxiv_1710_04333.Defs

import Mathlib.Tactic.FinCases

/-!
# Worked Examples, Sharpness Benchmarks, and Flow-Reduction Traces

Concrete finite digraph benchmarks, sharpness counterexamples, and flow-reduction traces across
Sections 1–4 of `arXiv:1710.04333v1` under standard Lean axioms.

## Source correspondence
- `md_transitive.tex`:
  - Examples 1–2 (`\label{E:modules}`, `120-234`): `example1Digraph`, `tcl_example1Digraph_adj`,
    `isPrimeDigraph_example1Digraph`, `nontrivial_isModule_tcl_example1_iff`,
    `nontrivial_isStrongModule_tcl_example1_iff`, `isOrderedModule_tcl_example1_ADG`,
    `isSeriesModule_tcl_example1_BC`, `isParallelModule_tcl_example1_EF`,
    `isPrimeModule_tcl_example1_univ`, `modularQuotient_tcl_example1Partition_adj`.
  - Example 3 (`\label{E:transitive-orientation}`, `249-348`): `example3Dag`,
    `isTransitivelyReduced_example3Dag`, `example3CompOrientation`,
    `inf_linearizations_example3Dag`.
  - Example 4 (`362-424`) and Example 5 (`\label{Ex:transitive-cyclic}`, `430-465`, named with
    stem `example4Cyclic*`): `example4NonTransDigraph`, `isStrongModule_example4NonTrans_DE`,
    `isWeakModule_ucl_example4NonTrans_DE`, `isStrongModule_ucl_example4NonTrans_AC`,
    `isStrongModule_ucl_example4NonTrans_ACDE`, `example4CyclicDigraph`,
    `isStrongModule_example4Cyclic_BC`, `isWeakModule_ucl_example4Cyclic_BC`.
  - Example 6 (`609-678`): `parStep_bot_example3Dag_BC`, `flow_reduction_chain_example3Dag`,
    `hasNormalForm_flowStep_example3Dag`.
  - Example 7 (`\label{E:forced}`, `773-820`, alt orientation stem `example6Alt*`) and Example 8
    (`\label{Ex:to-tcc}`, `878-926`, named with stem `example7*`):
    `forcedClosure_ucc_example3_EF_BD`, `forcedClosure_ucc_example3_EF_others`,
    `not_isPrimeDigraph_ucc_example3`, `not_forcedClosure_ucc_example3_EF_BC`,
    `not_forcedClosure_ucc_example3_EF_CB`, `not_isTransitivelyOrientable_ucmp_example7`,
    `isTransitivelyOrientable_ucc_example7`.
-/

public section
namespace Papers.arxiv_1710_04333
open Digraph Function Relation

private abbrev decAdj {V : Type*} {G : Digraph V} {P : V → V → Prop} [∀ u v, Decidable (P u v)]
    (h : ∀ u v, G.Adj u v ↔ P u v) : DecidableRel G.Adj := fun u v ↦ decidable_of_iff _ (h u v).symm
private instance instDecRelUcl {V : Type*} {G : Digraph V} [DecidableRel G.Adj] :
    DecidableRel (ucl G).Adj := decAdj (ucl_adj G)
private instance instDecRelUcmp {V : Type*} [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj] :
    DecidableRel (ucmp G).Adj := decAdj (ucmp_adj G)
private instance instDecRelUcc {V : Type*} [DecidableEq V] {G : Digraph V}
    [DecidableRel (tcl G).Adj] : DecidableRel (ucc G).Adj := decAdj (ucc_adj G)

private def splits {V : Type*} (G : Digraph V) (u v x : V) : Prop :=
  (G.Adj u x ∧ ¬ G.Adj v x) ∨ (G.Adj v x ∧ ¬ G.Adj u x) ∨
    (G.Adj x u ∧ ¬ G.Adj x v) ∨ (G.Adj x v ∧ ¬ G.Adj x u)
private instance instDecSplits {V : Type*} {G : Digraph V} [DecidableRel G.Adj] (u v x : V) :
    Decidable (splits G u v x) := by unfold splits; infer_instance
private lemma mem_splits {V : Type*} {G : Digraph V} {M : Set V} (hM : G.IsModule M) {u v x : V}
    (hu : u ∈ M) (hv : v ∈ M) (hs : splits G u v x) : x ∈ M := by
  by_contra hx; rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  exacts [h2 ((hM.adj_iff_left hx hu hv).mp h1), h2 ((hM.adj_iff_left hx hv hu).mp h1),
    h2 ((hM.adj_iff_right hx hu hv).mp h1), h2 ((hM.adj_iff_right hx hv hu).mp h1)]
private lemma modBool {n : ℕ} {G : Digraph (Fin n)} {M : Set (Fin n)} (m : Fin n → Bool)
    (hm : ∀ v, v ∈ M ↔ m v = true)
    (hdec : ∀ x : Fin n, m x = false → ∀ u v : Fin n, m u = true → m v = true →
      (G.Adj x u ↔ G.Adj x v) ∧ (G.Adj u x ↔ G.Adj v x)) : G.IsModule M :=
  isModule_iff.mpr fun x hx u v hu hv ↦
    hdec x (Bool.eq_false_iff.mpr (mt (hm x).mpr hx)) u v ((hm u).mp hu) ((hm v).mp hv)
private abbrev splitsChain {V : Type*} (G : Digraph V) (w₀ t₀ u z y : V) : Prop :=
  splits G u z y ∨ (splits G u z t₀ ∧ splits G u t₀ y) ∨
    (splits G u z w₀ ∧ (splits G z w₀ y ∨ (splits G u w₀ t₀ ∧ splits G u t₀ y)))
private lemma strongSplits {n : ℕ} {G : Digraph (Fin n)} {M : Set (Fin n)} (hne : M.Nonempty)
    (w₀ t₀ : Fin n) (m : Fin n → Bool) (hm : ∀ v, v ∈ M ↔ m v = true)
    (hmod : ∀ x : Fin n, m x = false → ∀ u v : Fin n, m u = true → m v = true →
      (G.Adj x u ↔ G.Adj x v) ∧ (G.Adj u x ↔ G.Adj v x))
    (hsc : ∀ u y z : Fin n, m u = true → m y = true → u ≠ y → m z = false →
      splitsChain G w₀ t₀ u z y) : G.IsStrongModule M := by
  refine isStrongModule_iff.mpr ⟨hne, modBool m hm hmod, fun N hN hov ↦ ?_⟩
  obtain ⟨⟨u, huM, huN⟩, hnMN, hnNM⟩ := modulesOverlap_iff.mp hov
  obtain ⟨y, hyM, hyN⟩ := Set.not_subset.mp hnMN; obtain ⟨z, hzN, hzM⟩ := Set.not_subset.mp hnNM
  rcases hsc u y z ((hm u).mp huM) ((hm y).mp hyM) (fun h ↦ hyN (h ▸ huN))
    (Bool.eq_false_iff.mpr (mt (hm z).mpr hzM)) with h | ⟨ht, hy⟩ | ⟨hw, h | ⟨ht, hy⟩⟩
  exacts [hyN (mem_splits hN huN hzN h), hyN (mem_splits hN huN (mem_splits hN huN hzN ht) hy),
    hyN (mem_splits hN hzN (mem_splits hN huN hzN hw) h),
    hyN (mem_splits hN huN (mem_splits hN huN (mem_splits hN huN hzN hw) ht) hy)]
private lemma weakOverlap {V : Type*} {G : Digraph V} {M N : Set V} (a b c : V) (hM : G.IsModule M)
    (hN : G.IsModule N) (ha : a ∈ M ∧ a ∈ N) (hb : b ∈ M ∧ b ∉ N) (hc : c ∈ N ∧ c ∉ M) :
    G.IsWeakModule M :=
  isWeakModule_iff_exists_overlap.mpr ⟨hM, N, hN, modulesOverlap_iff.mpr
    ⟨⟨a, ha.1, ha.2⟩, fun h ↦ hb.2 (h hb.1), fun h ↦ hc.2 (h hc.1)⟩⟩
private lemma isAcyclic_of_rank {V : Type*} {G : Digraph V} (r : V → ℕ)
    (hr : ∀ ⦃u v : V⦄, G.Adj u v → r u < r v) : G.IsAcyclic := by
  have htg : ∀ {u v : V}, TransGen G.Adj u v → r u < r v := fun h ↦ by
    induction h with | single hs => exact hr hs | tail _ hs ih => exact ih.trans (hr hs)
  exact Digraph.isAcyclic_iff.mpr fun v hvv ↦ Nat.lt_irrefl (r v) (htg hvv)
private lemma tcl_adj_of_sub {V : Type*} {G : Digraph V} (P : V → V → Prop)
    (hle : ∀ u v, G.Adj u v → P u v) (htr : ∀ a b c, P a b → P b c → a ≠ c → P a c)
    (hsub : ∀ u v, P u v → (tcl G).Adj u v) (u v : V) : (tcl G).Adj u v ↔ P u v :=
  ⟨fun h ↦ tcl_minimal (H := ⟨P⟩) hle (isSimpleTransitive_iff.mpr htr) h, hsub u v⟩
private lemma child_rep_ne {V : Type*} {G : Digraph V} {M : Set V} {c₁ c₂ : G.ChildModule M}
    (hne : c₁ ≠ c₂) {u v : V} (hu : u ∈ c₁.1) (hv : v ∈ c₂.1) : u ≠ v := fun heq ↦
  Set.disjoint_left.mp (c₁.2.disjoint_of_ne c₂.2 (Subtype.coe_ne_coe.mpr hne)) hu (heq ▸ hv)
private lemma parMod_of_no_adj {V : Type*} [Finite V] {G : Digraph V} {M : Set V}
    (hnt : M.Nontrivial) (hM : G.IsModule M) (hno : ∀ u ∈ M, ∀ v ∈ M, ¬ G.Adj u v) :
    IsParallelModule G M :=
  isParallelModule_iff.mpr ⟨hnt, hM, isParallelQuotient_iff.mpr ⟨nontrivial_childModule hnt,
    fun c₁ c₂ hadj ↦ let ⟨_, u, hu, v, hv, huv⟩ := childQuotient_adj_iff_exists.mp hadj
      hno u (c₁.2.subset hu) v (c₂.2.subset hv) huv⟩⟩
private lemma serMod_of_all_adj {V : Type*} [Finite V] {G : Digraph V} {M : Set V}
    (hnt : M.Nontrivial) (hM : G.IsModule M) (hall : ∀ u ∈ M, ∀ v ∈ M, u ≠ v → G.Adj u v) :
    IsSeriesModule G M :=
  isSeriesModule_iff.mpr ⟨hnt, hM, isSeriesQuotient_iff.mpr ⟨nontrivial_childModule hnt,
    fun c₁ c₂ hne ↦ let hu := c₁.2.nonempty.choose_spec; let hv := c₂.2.nonempty.choose_spec
      childQuotient_adj_iff_exists.mpr ⟨hne, _, hu, _, hv,
        hall _ (c₁.2.subset hu) _ (c₂.2.subset hv) (child_rep_ne hne hu hv)⟩⟩⟩
private lemma ordMod_of_lt {V : Type*} [Finite V] [LinearOrder V] {G : Digraph V} {M : Set V}
    (hnt : M.Nontrivial) (hM : G.IsModule M) (hlt : ∀ u ∈ M, ∀ v ∈ M, G.Adj u v ↔ u < v) :
    IsOrderedModule G M := by
  let rep (c : G.ChildModule M) : V := c.2.nonempty.choose
  have hmem (c : G.ChildModule M) : rep c ∈ c.1 := c.2.nonempty.choose_spec
  have hadj (c₁ c₂ : G.ChildModule M) : (G.childQuotient M).Adj c₁ c₂ ↔ rep c₁ < rep c₂ := by
    by_cases hne : c₁ = c₂
    · subst hne; exact iff_of_false (isLoopless_iff.mp (isLoopless_childQuotient G M) c₁)
        (lt_irrefl _)
    · exact ⟨fun h ↦ (hlt _ (c₁.2.subset (hmem c₁)) _ (c₂.2.subset (hmem c₂))).mp
        ((childQuotient_adj_iff_forall hne).mp h _ (hmem c₁) _ (hmem c₂)),
        fun h ↦ childQuotient_adj_iff_exists.mpr ⟨hne, _, hmem c₁, _, hmem c₂,
          (hlt _ (c₁.2.subset (hmem c₁)) _ (c₂.2.subset (hmem c₂))).mpr h⟩⟩
  refine isOrderedModule_iff.mpr ⟨hnt, hM, isOrderedQuotient_iff.mpr
    ⟨nontrivial_childModule hnt, isTournament_iff_isLoopless_and_forall_ne.mpr
      ⟨isLoopless_childQuotient G M, fun c₁ c₂ hne ↦ ?_⟩,
      isTransitive_iff.mpr fun c₁ c₂ c₃ h₁₂ h₂₃ ↦
        (hadj c₁ c₃).mpr (((hadj c₁ c₂).mp h₁₂).trans ((hadj c₂ c₃).mp h₂₃))⟩⟩
  rw [hadj c₁ c₂, hadj c₂ c₁]
  exact ⟨lt_asymm, (lt_or_gt_of_ne (child_rep_ne hne (hmem c₁) (hmem c₂))).resolve_right⟩
private lemma toGraph_ucc_of_checks {V : Type*} {G O : Digraph V}
    (hle : ∀ u v, O.Adj u v → u ≠ v ∧ ¬ (tcl G).Adj u v ∧ ¬ (tcl G).Adj v u)
    (hor : ∀ u v, O.Adj u v → ¬ O.Adj v u)
    (htot : ∀ u v, u ≠ v → ¬ (tcl G).Adj u v → ¬ (tcl G).Adj v u → ¬ O.Adj v u → O.Adj u v)
    (htr : ∀ a b c, O.Adj a b → O.Adj b c → a ≠ c → O.Adj a c) :
    IsTransitiveOrientationGraph O (ucc G) := by
  rw [isTransitiveOrientationGraph_def, isOrientationGraph_iff_forall, isSimpleTransitive_iff]
  exact ⟨⟨fun u v h ↦ (ucc_adj G u v).mpr (hle u v h), hor,
    fun u v hne huv ↦ by obtain ⟨_, h1, h2⟩ := (ucc_adj G u v).mp huv; exact htot u v hne h1 h2⟩,
    htr⟩
private lemma fclStep {V : Type*} {G : Digraph V} (hu : IsUndirected G) (e₁ e₂ : V × V)
    (h : G.Adj e₁.1 e₁.2 ∧ G.Adj e₂.1 e₂.2 ∧
      ((e₁.1 = e₂.1 ∧ ¬ G.Adj e₁.2 e₂.2) ∨ (e₁.2 = e₂.2 ∧ ¬ G.Adj e₁.1 e₂.1))) :
    ForcedClosure G e₁ e₂ := (hu.forced_iff.mpr h).forcedClosure

/-! ### 1. Eight-Vertex Prime Digraph and Transitive-Closure Modular Decomposition -/

/-- Eight-vertex prime digraph on `Fin 8` (`0 = A .. 7 = H`) with bidirected cycle `{1, 2}`. -/
def example1Digraph : Digraph (Fin 8) :=
  ⟨fun u v ↦ (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 3 ∧ v = 6) ∨
    (u = 4 ∧ v = 1) ∨ (u = 4 ∧ v = 7) ∨ (u = 5 ∧ v = 2) ∨ (u = 5 ∧ v = 7) ∨ (u = 6 ∧ v = 7)⟩
@[simp] theorem example1Digraph_adj (u v : Fin 8) :
    example1Digraph.Adj u v ↔ (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
      (u = 3 ∧ v = 6) ∨ (u = 4 ∧ v = 1) ∨ (u = 4 ∧ v = 7) ∨ (u = 5 ∧ v = 2) ∨
      (u = 5 ∧ v = 7) ∨ (u = 6 ∧ v = 7) := by rfl
private instance instDecEx1 : DecidableRel example1Digraph.Adj := decAdj example1Digraph_adj
/-- `example1Digraph` has no self-loops. -/
theorem isLoopless_example1Digraph : example1Digraph.IsLoopless :=
  Digraph.isLoopless_iff.mpr (by decide)
/-- `tcl example1Digraph` adds the five arcs `(0, 6)`, `(0, 7)`, `(3, 7)`, `(4, 2)`, `(5, 1)`. -/
theorem tcl_example1Digraph_adj (u v : Fin 8) :
    (tcl example1Digraph).Adj u v ↔ example1Digraph.Adj u v ∨ (u = 0 ∧ v = 6) ∨ (u = 0 ∧ v = 7) ∨
      (u = 3 ∧ v = 7) ∨ (u = 4 ∧ v = 2) ∨ (u = 5 ∧ v = 1) := by
  have htr := isSimpleTransitive_iff.mp (isSimpleTransitive_tcl example1Digraph)
  have h06 := htr (a := 0) (b := 3) (c := 6) (le_tcl _ (by simp)) (le_tcl _ (by simp)) (by decide)
  refine tcl_adj_of_sub (fun x y ↦ example1Digraph.Adj x y ∨ (x = 0 ∧ y = 6) ∨ (x = 0 ∧ y = 7) ∨
    (x = 3 ∧ y = 7) ∨ (x = 4 ∧ y = 2) ∨ (x = 5 ∧ y = 1)) (fun _ _ ↦ Or.inl)
    (fun a ↦ by fin_cases a <;> decide) ?_ u v
  rintro x y (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  exacts [le_tcl _ h, h06, htr (b := 6) h06 (le_tcl _ (by simp)) (by decide),
    htr (b := 6) (le_tcl _ (by simp)) (le_tcl _ (by simp)) (by decide),
    htr (b := 1) (le_tcl _ (by simp)) (le_tcl _ (by simp)) (by decide),
    htr (b := 2) (le_tcl _ (by simp)) (le_tcl _ (by simp)) (by decide)]
private instance instDecTclEx1 : DecidableRel (tcl example1Digraph).Adj :=
  decAdj tcl_example1Digraph_adj
/-- Unlike its transitive closure, `example1Digraph` itself is a prime digraph. -/
theorem isPrimeDigraph_example1Digraph : example1Digraph.IsPrimeDigraph := by
  rw [isPrimeDigraph_iff]; intro M hM
  rw [SimpleGraph.isTrivialModule_iff, or_iff_not_imp_right, Set.not_subsingleton_iff]
  rintro ⟨u, hu, v, hv, huv⟩; let pot : Fin 8 → ℕ := ![7, 0, 1, 6, 2, 3, 5, 4]
  have hstep : ∀ a b : Fin 8, a ≠ b → (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨
      (∃ x : Fin 8, x ≠ a ∧ splits example1Digraph a b x ∧ pot x < pot b) ∨
      (∃ x : Fin 8, x ≠ b ∧ splits example1Digraph a b x ∧ pot x < pot a) := by
    intro a b; fin_cases a <;> fin_cases b <;> decide
  have h12 : (1 : Fin 8) ∈ M → (2 : Fin 8) ∈ M → M = Set.univ := fun h1 h2 ↦ by
    let sp := @mem_splits _ _ M hM
    have h4 := sp h1 h2 (x := 4) (by decide); have h5 := sp h1 h2 (x := 5) (by decide)
    have h7 := sp h4 h1 (x := 7) (by decide); have h6 := sp h7 h1 (x := 6) (by decide)
    have h3 := sp h6 h1 (x := 3) (by decide); have h0 := sp h3 h1 (x := 0) (by decide)
    ext x; fin_cases x <;> simp [h0, h1, h2, h3, h4, h5, h6, h7]
  suffices ∀ n : ℕ, ∀ a b : Fin 8, a ∈ M → b ∈ M → a ≠ b → pot a + pot b ≤ n → M = Set.univ
    from this (pot u + pot v) u v hu hv huv le_rfl
  intro n; induction n with
  | zero =>
    intro a b _ _ hab h0; have : pot a = 0 ∧ pot b = 0 := by omega
    fin_cases a <;> fin_cases b <;> simp_all [pot]
  | succ k ih =>
    intro a b ha hb hab hle
    rcases hstep a b hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨x, hxa, hs, hlt⟩ | ⟨x, hxb, hs, hlt⟩
    exacts [h12 ha hb, h12 hb ha, ih a x ha (mem_splits hM ha hb hs) hxa.symm (by omega),
      ih x b (mem_splits hM ha hb hs) hb hxb (by omega)]
private lemma isMod_tcl_ex1_AD : (tcl example1Digraph).IsModule {0, 3} :=
  modBool ![true, false, false, true, false, false, false, false]
    (fun v ↦ by fin_cases v <;> decide) (fun x ↦ by fin_cases x <;> decide)
private lemma isMod_tcl_ex1_DG : (tcl example1Digraph).IsModule {3, 6} :=
  modBool ![false, false, false, true, false, false, true, false]
    (fun v ↦ by fin_cases v <;> decide) (fun x ↦ by fin_cases x <;> decide)
/-- `{0, 3}` (`AD`) is a weak module of `tcl example1Digraph`. -/
theorem isWeakModule_tcl_example1_AD : (tcl example1Digraph).IsWeakModule {0, 3} :=
  weakOverlap 3 0 6 isMod_tcl_ex1_AD isMod_tcl_ex1_DG
    ⟨by simp, by simp⟩ ⟨.inl rfl, by simp⟩ ⟨.inr rfl, by simp⟩
/-- `{3, 6}` (`DG`) is a weak module of `tcl example1Digraph`. -/
theorem isWeakModule_tcl_example1_DG : (tcl example1Digraph).IsWeakModule {3, 6} :=
  weakOverlap 3 6 0 isMod_tcl_ex1_DG isMod_tcl_ex1_AD
    ⟨by simp, by simp⟩ ⟨.inr rfl, by simp⟩ ⟨.inl rfl, by simp⟩
/-- `{0, 6}` (`AG`) is not a module of `tcl example1Digraph` (`0 → 3` while `¬ (6 → 3)`). -/
theorem not_isModule_tcl_example1_AG : ¬ (tcl example1Digraph).IsModule {0, 6} := fun hM ↦ by
  have h3 := mem_splits hM (.inl rfl) (.inr rfl) (x := 3) (by decide); simp at h3
private lemma eq_univ_cross_ex1 {M : Set (Fin 8)} (hM : (tcl example1Digraph).IsModule M)
    {u v : Fin 8} (hu : u ∈ M) (hv : v ∈ M)
    (hblk : (![0, 1, 1, 0, 2, 2, 0, 3] u : Fin 4) ≠ ![0, 1, 1, 0, 2, 2, 0, 3] v) :
    M = Set.univ := by
  let blk : Fin 8 → Fin 4 := ![0, 1, 1, 0, 2, 2, 0, 3]; let sp := @mem_splits _ _ M hM
  have hbase : (0 : Fin 8) ∈ M → (1 : Fin 8) ∈ M → M = Set.univ := fun h0 h1 ↦ by
    have h7 := sp h0 h1 (x := 7) (by decide); have h4 := sp h0 h1 (x := 4) (by decide)
    have h5 := sp h0 h1 (x := 5) (by decide); have h3 := sp h7 h4 (x := 3) (by decide)
    have h6 := sp h7 h4 (x := 6) (by decide); have h2 := sp h4 h0 (x := 2) (by decide)
    ext x; fin_cases x <;> simp [h0, h1, h2, h3, h4, h5, h6, h7]
  have h01 : ∀ {a b}, a ∈ M → b ∈ M → blk a = 0 → blk b = 1 → M = Set.univ := fun ha hb h1 h2 ↦ by
    have hs7 : ∀ p q, blk p = 0 → blk q = 1 → splits (tcl example1Digraph) p q 7 := by decide
    have hs4 : ∀ p q, blk p = 0 → blk q = 1 → splits (tcl example1Digraph) p q 4 := by decide
    have h7 := sp ha hb (hs7 _ _ h1 h2); have h4 := sp ha hb (hs4 _ _ h1 h2)
    have h0 := sp h7 h4 (x := 0) (by decide); exact hbase h0 (sp h4 h0 (x := 1) (by decide))
  have h02 : ∀ {a e}, a ∈ M → e ∈ M → blk a = 0 → blk e = 2 → M = Set.univ := fun ha he h1 h2 ↦ by
    have hs1 : ∀ p q, blk p = 0 → blk q = 2 → splits (tcl example1Digraph) p q 1 := by decide
    exact h01 ha (sp ha he (hs1 _ _ h1 h2)) h1 rfl
  have hstep : ∀ p q, blk p < blk q → (blk p = 0 ∧ blk q = 1) ∨ (blk p = 0 ∧ blk q = 2) ∨
      (blk p = 0 ∧ splits (tcl example1Digraph) p q 4) ∨
      (blk p = 1 ∧ splits (tcl example1Digraph) p q 7) ∨
      (blk q = 3 ∧ (blk p = 1 ∨ blk p = 2) ∧ splits (tcl example1Digraph) p q 0) := by decide
  have hsym : ∀ {p q}, p ∈ M → q ∈ M → blk p < blk q → M = Set.univ := fun {p q} hp hq hlt ↦ by
    rcases hstep p q hlt with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, hs⟩ | ⟨h1, hs⟩ | ⟨_, h12, hs⟩
    · exact h01 hp hq h1 h2
    · exact h02 hp hq h1 h2
    · exact h02 hp (sp hp hq hs) h1 rfl
    · have hs0 : ∀ b, blk b = 1 → splits (tcl example1Digraph) b 7 0 := by decide
      exact h01 (sp hp (sp hp hq hs) (hs0 p h1)) hp rfl h1
    · exact h12.elim (h01 (sp hp hq hs) hp rfl) (h02 (sp hp hq hs) hp rfl)
  exact (lt_or_gt_of_ne hblk).elim (hsym hu hv) (hsym hv hu)
private lemma strongBlkEx1 {M : Set (Fin 8)} (hne : M.Nonempty) (m : Fin 8 → Bool) (i : Fin 4)
    (hm : ∀ v : Fin 8, v ∈ M ↔ m v = true := by intro v; fin_cases v <;> decide)
    (hdec : ∀ x : Fin 8, m x = false → ∀ u v : Fin 8, m u = true → m v = true →
      ((tcl example1Digraph).Adj x u ↔ (tcl example1Digraph).Adj x v) ∧
        ((tcl example1Digraph).Adj u x ↔ (tcl example1Digraph).Adj v x) := by
      intro x; fin_cases x <;> decide)
    (hiff : ∀ v : Fin 8, v ∈ M ↔ ![0, 1, 1, 0, 2, 2, 0, 3] v = i := by
      intro v; fin_cases v <;> simp) :
    (tcl example1Digraph).IsStrongModule M := by
  refine isStrongModule_iff.mpr ⟨hne, modBool m hm hdec, fun N hN hov ↦ hov.ne_univ_right ?_⟩
  obtain ⟨⟨u, huM, huN⟩, _, hnNM⟩ := modulesOverlap_iff.mp hov
  obtain ⟨v, hvN, hvM⟩ := Set.not_subset.mp hnNM
  exact eq_univ_cross_ex1 hN huN hvN (by rw [(hiff u).mp huM]; exact Ne.symm ((hiff v).not.mp hvM))
/-- `{0, 3, 6}` (`ADG`) is a strong module of `tcl example1Digraph`. -/
theorem isStrongModule_tcl_example1_ADG : (tcl example1Digraph).IsStrongModule {0, 3, 6} :=
  strongBlkEx1 ⟨0, by simp⟩ ![true, false, false, true, false, false, true, false] 0
/-- `{1, 2}` (`BC`) is a strong module of `tcl example1Digraph`. -/
theorem isStrongModule_tcl_example1_BC : (tcl example1Digraph).IsStrongModule {1, 2} :=
  strongBlkEx1 ⟨1, by simp⟩ ![false, true, true, false, false, false, false, false] 1
/-- `{4, 5}` (`EF`) is a strong module of `tcl example1Digraph`. -/
theorem isStrongModule_tcl_example1_EF : (tcl example1Digraph).IsStrongModule {4, 5} :=
  strongBlkEx1 ⟨4, by simp⟩ ![false, false, false, false, true, true, false, false] 2
private lemma eq_pair {V : Type*} {M : Set V} {a b u v : V} (hsub : M ⊆ {a, b}) (hu : u ∈ M)
    (hv : v ∈ M) (huv : u ≠ v) : M = {a, b} := by
  ext x; refine ⟨fun hx ↦ hsub hx, ?_⟩
  rcases hsub hu with rfl | rfl <;> rcases hsub hv with rfl | rfl
  exacts [(huv rfl).elim, fun h ↦ h.elim (· ▸ hu) (· ▸ hv),
    fun h ↦ h.elim (· ▸ hv) (· ▸ hu), (huv rfl).elim]
private lemma nt_ex1 (a b : Fin 8) {S : Set (Fin 8)} {P : Prop} (hp : P) (ha : a ∈ S := by simp)
    (hb : b ∈ S := by simp) (hab : a ≠ b := by decide) (h7 : (7 : Fin 8) ∉ S := by simp) :
    S.Nontrivial ∧ S ≠ Set.univ ∧ P := ⟨⟨a, ha, b, hb, hab⟩, fun h ↦ h7 (h ▸ trivial), hp⟩
/-- The nontrivial proper modules of `tcl example1Digraph` are `{0, 3}`, `{3, 6}`, `{0, 3, 6}`,
`{1, 2}`, and `{4, 5}`. -/
theorem nontrivial_isModule_tcl_example1_iff (M : Set (Fin 8)) :
    M.Nontrivial ∧ M ≠ Set.univ ∧ (tcl example1Digraph).IsModule M ↔
      M = {0, 3} ∨ M = {3, 6} ∨ M = {0, 3, 6} ∨ M = {1, 2} ∨ M = {4, 5} := by
  refine ⟨fun ⟨⟨u, hu, v, hv, huv⟩, hneU, hM⟩ ↦ ?_, ?_⟩
  · have hsame : ∀ w ∈ M, (![0, 1, 1, 0, 2, 2, 0, 3] w : Fin 4) = ![0, 1, 1, 0, 2, 2, 0, 3] u :=
      fun w hw ↦ by_contra fun hne ↦ hneU (eq_univ_cross_ex1 hM hu hw (Ne.symm hne))
    have hmem : ∀ (b : Fin 4) (S : Set (Fin 8)),
        (∀ w : Fin 8, ![0, 1, 1, 0, 2, 2, 0, 3] w = b → w ∈ S) →
        ![0, 1, 1, 0, 2, 2, 0, 3] u = b → M ⊆ S :=
      fun b S hS hb w hw ↦ hS w ((hsame w hw).trans hb)
    generalize hb : (![0, 1, 1, 0, 2, 2, 0, 3] u : Fin 4) = b; fin_cases b
    · have hsub := hmem 0 {0, 3, 6} (fun w ↦ by fin_cases w <;> decide) hb
      by_cases h0 : (0 : Fin 8) ∈ M <;> by_cases h6 : (6 : Fin 8) ∈ M
      · have h3 := mem_splits hM h0 h6 (x := 3) (by decide)
        exact .inr (.inr (.inl (Set.Subset.antisymm hsub
          (by rintro x (rfl | rfl | rfl); exacts [h0, h3, h6]))))
      · refine .inl (eq_pair (fun w hw ↦ ?_) hu hv huv)
        rcases hsub hw with rfl | rfl | rfl; exacts [.inl rfl, .inr rfl, (h6 hw).elim]
      · refine .inr (.inl (eq_pair (fun w hw ↦ ?_) hu hv huv))
        rcases hsub hw with rfl | rfl | rfl; exacts [(h0 hw).elim, .inl rfl, .inr rfl]
      · have hsub3 : ∀ w ∈ M, w = (3 : Fin 8) := fun w hw ↦ by
          rcases hsub hw with rfl | rfl | rfl; exacts [(h0 hw).elim, rfl, (h6 hw).elim]
        exact (huv ((hsub3 u hu).trans (hsub3 v hv).symm)).elim
    · exact .inr (.inr (.inr (.inl (eq_pair
        (hmem 1 {1, 2} (fun w ↦ by fin_cases w <;> decide) hb) hu hv huv))))
    · exact .inr (.inr (.inr (.inr (eq_pair
        (hmem 2 {4, 5} (fun w ↦ by fin_cases w <;> decide) hb) hu hv huv))))
    · have hsub7 := hmem 3 {7} (fun w ↦ by fin_cases w <;> decide) hb
      exact (huv ((Set.mem_singleton_iff.mp (hsub7 hu)).trans
        (Set.mem_singleton_iff.mp (hsub7 hv)).symm)).elim
  · rintro (rfl | rfl | rfl | rfl | rfl)
    exacts [nt_ex1 0 3 isMod_tcl_ex1_AD, nt_ex1 3 6 isMod_tcl_ex1_DG,
      nt_ex1 0 3 isStrongModule_tcl_example1_ADG.isModule,
      nt_ex1 1 2 isStrongModule_tcl_example1_BC.isModule,
      nt_ex1 4 5 isStrongModule_tcl_example1_EF.isModule]

/-- The nontrivial proper strong modules of `tcl example1Digraph` are `{0, 3, 6}`, `{1, 2}`, and
`{4, 5}`. -/
theorem nontrivial_isStrongModule_tcl_example1_iff (M : Set (Fin 8)) :
    M.Nontrivial ∧ M ≠ Set.univ ∧ (tcl example1Digraph).IsStrongModule M ↔
      M = {0, 3, 6} ∨ M = {1, 2} ∨ M = {4, 5} := by
  have hnw : ∀ {S}, (tcl example1Digraph).IsStrongModule S →
      ¬ (tcl example1Digraph).IsWeakModule S := fun hS hW ↦ by
    obtain ⟨_, _, hN, hov⟩ := isWeakModule_iff_exists_overlap.mp hW
    exact (isStrongModule_iff.mp hS).2.2 hN hov
  refine ⟨fun ⟨hnt, hneU, hS⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases (nontrivial_isModule_tcl_example1_iff M).mp ⟨hnt, hneU, hS.isModule⟩ with rfl | rfl | h
    exacts [(hnw hS isWeakModule_tcl_example1_AD).elim,
      (hnw hS isWeakModule_tcl_example1_DG).elim, h]
  · obtain ⟨hnt, hneU, _⟩ := (nontrivial_isModule_tcl_example1_iff M).mpr (.inr (.inr h))
    rcases h with rfl | rfl | rfl
    exacts [⟨hnt, hneU, isStrongModule_tcl_example1_ADG⟩,
      ⟨hnt, hneU, isStrongModule_tcl_example1_BC⟩, ⟨hnt, hneU, isStrongModule_tcl_example1_EF⟩]

/-- `{0, 3, 6}` (`ADG`) is an ordered module (`0 < 3 < 6`) of `tcl example1Digraph`. -/
theorem isOrderedModule_tcl_example1_ADG : IsOrderedModule (tcl example1Digraph) {0, 3, 6} :=
  ordMod_of_lt ⟨0, by simp, 3, by simp, by decide⟩ isStrongModule_tcl_example1_ADG.isModule
    fun u hu v hv ↦ by rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> decide
/-- `{1, 2}` (`BC`) is a series module of `tcl example1Digraph`. -/
theorem isSeriesModule_tcl_example1_BC : IsSeriesModule (tcl example1Digraph) {1, 2} :=
  serMod_of_all_adj ⟨1, by simp, 2, by simp, by decide⟩ isStrongModule_tcl_example1_BC.isModule
    fun u hu v hv hne ↦ by rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> revert hne <;>
      decide
/-- `{4, 5}` (`EF`) is a parallel module of `tcl example1Digraph`. -/
theorem isParallelModule_tcl_example1_EF : IsParallelModule (tcl example1Digraph) {4, 5} :=
  parMod_of_no_adj ⟨4, by simp, 5, by simp, by decide⟩ isStrongModule_tcl_example1_EF.isModule
    fun u hu v hv ↦ by rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> decide
/-- The root module `Set.univ` of `tcl example1Digraph` is a prime module. -/
theorem isPrimeModule_tcl_example1_univ : IsPrimeModule (tcl example1Digraph) Set.univ := by
  have hnt : (Set.univ : Set (Fin 8)).Nontrivial := ⟨0, trivial, 1, trivial, by decide⟩
  have hstr := (tcl example1Digraph).isStrongModule_univ
  have hch : ∀ v : Fin 8, ∃ c : (tcl example1Digraph).ChildModule Set.univ, v ∈ c.1 := fun v ↦
    let ⟨C, ⟨hC, hv⟩, _⟩ := existsUnique_isChildModule_mem (D := tcl example1Digraph) hnt trivial
    ⟨⟨C, hC⟩, hv⟩
  obtain ⟨c₀, h0⟩ := hch 0; obtain ⟨c₁, h1⟩ := hch 1; obtain ⟨c₇, h7⟩ := hch 7
  have hc01 : c₀ ≠ c₁ := fun heq ↦ c₀.2.ssubset.ne
    (eq_univ_cross_ex1 c₀.2.isModule h0 (heq ▸ h1) (by decide))
  have hc07 : c₀ ≠ c₇ := fun heq ↦ c₀.2.ssubset.ne
    (eq_univ_cross_ex1 c₀.2.isModule h0 (heq ▸ h7) (by decide))
  have hn01 : ¬ ((tcl example1Digraph).childQuotient Set.univ).Adj c₀ c₁ := fun h ↦
    absurd ((childQuotient_adj_iff_forall hc01).mp h 0 h0 1 h1) (by decide)
  have hn10 : ¬ ((tcl example1Digraph).childQuotient Set.univ).Adj c₁ c₀ := fun h ↦
    absurd ((childQuotient_adj_iff_forall hc01.symm).mp h 1 h1 0 h0) (by decide)
  have hadj07 : ((tcl example1Digraph).childQuotient Set.univ).Adj c₀ c₇ :=
    childQuotient_adj_iff_exists.mpr ⟨hc07, 0, h0, 7, h7, by decide⟩
  refine isPrimeModule_iff.mpr ⟨hnt, hstr, ?_⟩
  rcases childQuotient_classification hstr hnt with hs | hp | ho | hpr
  exacts [(hn01 ((isSeriesQuotient_iff.mp hs).2 hc01)).elim,
    ((isParallelQuotient_iff.mp hp).2 hadj07).elim,
    ((((isOrderedQuotient_iff.mp ho).2.1).adj_or_adj hc01).elim hn01 hn10).elim, hpr]

/-- Five-block congruence partition `{ADG, BC, E, F, H}` of `tcl example1Digraph`. -/
def example1Partition : Fin 5 → Set (Fin 8)
  | 0 => {0, 3, 6} | 1 => {1, 2} | 2 => {4} | 3 => {5} | 4 => {7}
/-- `example1Partition` is a modular (congruence) partition of `tcl example1Digraph`. -/
theorem isModularPartition_tcl_example1Partition :
    (tcl example1Digraph).IsModularPartition example1Partition := by
  refine isModularPartition_iff.mpr ⟨fun i ↦ by fin_cases i <;> simp [example1Partition],
    fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [example1Partition, Set.disjoint_left],
    Set.eq_univ_of_forall fun v ↦ Set.mem_iUnion.mpr
      ⟨![0, 1, 1, 0, 2, 3, 0, 4] v, by fin_cases v <;> simp [example1Partition]⟩, fun i ↦ ?_⟩
  fin_cases i; exacts [isStrongModule_tcl_example1_ADG.isModule,
    isStrongModule_tcl_example1_BC.isModule,
    isModule_singleton _ 4, isModule_singleton _ 5, isModule_singleton _ 7]
/-- Exact quotient arcs of `(tcl example1Digraph).modularQuotient example1Partition`. -/
theorem modularQuotient_tcl_example1Partition_adj (i j : Fin 5) :
    ((tcl example1Digraph).modularQuotient example1Partition).Adj i j ↔
      (i = 0 ∧ j = 4) ∨ (i = 2 ∧ j = 1) ∨ (i = 2 ∧ j = 4) ∨ (i = 3 ∧ j = 1) ∨ (i = 3 ∧ j = 4) := by
  by_cases hij : i = j
  · subst hij; exact iff_of_false (isLoopless_modularQuotient _ _ i) (by fin_cases i <;> simp)
  · have hrep : ∀ k : Fin 5, (![0, 1, 4, 5, 7] k : Fin 8) ∈ example1Partition k :=
      fun k ↦ by fin_cases k <;> simp [example1Partition]
    rw [isModularPartition_tcl_example1Partition.modularQuotient_adj_iff_of_mem hij (hrep i)
      (hrep j)]
    revert hij; fin_cases i <;> fin_cases j <;> decide

/-! ### 2. Six-Vertex Acyclic Digraph and Complement Linearizations -/

/-- Six-vertex acyclic digraph on `Fin 6` (`A → B, C, D`, `B, C → E`, `D → F`). -/
def example3Dag : Digraph (Fin 6) :=
  ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 0 ∧ v = 3) ∨
    (u = 1 ∧ v = 4) ∨ (u = 2 ∧ v = 4) ∨ (u = 3 ∧ v = 5)⟩
@[simp] theorem example3Dag_adj (u v : Fin 6) :
    example3Dag.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 0 ∧ v = 3) ∨
      (u = 1 ∧ v = 4) ∨ (u = 2 ∧ v = 4) ∨ (u = 3 ∧ v = 5) := by rfl
private instance instDecEx3 : DecidableRel example3Dag.Adj := decAdj example3Dag_adj
/-- `example3Dag` is acyclic. -/
theorem isAcyclic_example3Dag : example3Dag.IsAcyclic :=
  isAcyclic_of_rank (fun v : Fin 6 ↦ v.1) (by decide)
/-- Transitive closure of `example3Dag` adds `(0, 4)` (`A → E`) and `(0, 5)` (`A → F`). -/
theorem tcl_example3Dag_adj (u v : Fin 6) :
    (tcl example3Dag).Adj u v ↔ example3Dag.Adj u v ∨ (u = 0 ∧ v = 4) ∨ (u = 0 ∧ v = 5) := by
  have htr := isSimpleTransitive_iff.mp (isSimpleTransitive_tcl example3Dag)
  refine tcl_adj_of_sub (fun x y ↦ example3Dag.Adj x y ∨ (x = 0 ∧ y = 4) ∨ (x = 0 ∧ y = 5))
    (fun _ _ ↦ Or.inl) (fun a ↦ by fin_cases a <;> decide) ?_ u v
  rintro x y (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  exacts [le_tcl _ h, htr (b := 1) (le_tcl _ (by simp)) (le_tcl _ (by simp)) (by decide),
    htr (b := 3) (le_tcl _ (by simp)) (le_tcl _ (by simp)) (by decide)]
private instance instDecTclEx3 : DecidableRel (tcl example3Dag).Adj := decAdj tcl_example3Dag_adj
/-- `example3Dag` is transitively reduced. -/
theorem isTransitivelyReduced_example3Dag : IsTransitivelyReduced example3Dag := by
  rw [isTransitivelyReduced_iff]; intro u v huv w ⟨huw, hwv⟩
  have huw' := (IsAcyclic.tcl_adj_iff isAcyclic_example3Dag u w).mpr huw
  have hwv' := (IsAcyclic.tcl_adj_iff isAcyclic_example3Dag w v).mpr hwv
  clear huw hwv; fin_cases u <;> revert v w huv huw' hwv' <;> decide

/-- Transitive orientation of `ucc example3Dag` (`B → C`, `C → D, F`, `E → D, F`, `B → F, D`). -/
def example3CompOrientation : Digraph (Fin 6) :=
  ⟨fun u v ↦ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 2 ∧ v = 5) ∨ (u = 4 ∧ v = 3) ∨
    (u = 4 ∧ v = 5) ∨ (u = 1 ∧ v = 5) ∨ (u = 1 ∧ v = 3)⟩
@[simp] theorem example3CompOrientation_adj (u v : Fin 6) :
    example3CompOrientation.Adj u v ↔ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 2 ∧ v = 5) ∨
      (u = 4 ∧ v = 3) ∨ (u = 4 ∧ v = 5) ∨ (u = 1 ∧ v = 5) ∨ (u = 1 ∧ v = 3) := by rfl
private instance instDecEx3Comp : DecidableRel example3CompOrientation.Adj :=
  decAdj example3CompOrientation_adj
/-- `example3CompOrientation` is a transitive orientation of `ucc example3Dag`. -/
theorem isTransitiveOrientationGraph_example3CompOrientation :
    IsTransitiveOrientationGraph example3CompOrientation (ucc example3Dag) :=
  toGraph_ucc_of_checks (by decide) (by decide) (by decide) (fun a ↦ by fin_cases a <;> decide)
/-- First linearization `tcl example3Dag ⊔ example3CompOrientation` gives order `ABCEDF`. -/
theorem first_linearization_example3Dag_adj (u v : Fin 6) :
    (tcl example3Dag ⊔ example3CompOrientation).Adj u v ↔
      (![0, 1, 2, 4, 3, 5] u : ℕ) < ![0, 1, 2, 4, 3, 5] v := by
  rw [Digraph.sup_adj]; revert u v; decide
/-- Second linearization `tcl example3Dag ⊔ invGraph example3CompOrientation` gives `ADFCBE`. -/
theorem second_linearization_example3Dag_adj (u v : Fin 6) :
    (tcl example3Dag ⊔ invGraph example3CompOrientation).Adj u v ↔
      (![0, 4, 3, 1, 5, 2] u : ℕ) < ![0, 4, 3, 1, 5, 2] v := by
  rw [Digraph.sup_adj, invGraph_adj]; revert u v; decide
/-- Intersecting the two complement linearizations of `example3Dag` recovers `tcl example3Dag`. -/
theorem inf_linearizations_example3Dag :
    (tcl example3Dag ⊔ example3CompOrientation) ⊓
      (tcl example3Dag ⊔ invGraph example3CompOrientation) = tcl example3Dag :=
  tcl_eq_inf_linearizations isTransitiveOrientationGraph_example3CompOrientation

/-! ### 3. Sharpness of Transitivity and Acyclicity on Undirected Closures -/

/-- Five-vertex non-transitive acyclic digraph on `Fin 5` (`A → B, C` and `B → C, D, E`). -/
def example4NonTransDigraph : Digraph (Fin 5) :=
  ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨
    (u = 1 ∧ v = 3) ∨ (u = 1 ∧ v = 4)⟩
@[simp] theorem example4NonTransDigraph_adj (u v : Fin 5) :
    example4NonTransDigraph.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨
      (u = 1 ∧ v = 3) ∨ (u = 1 ∧ v = 4) := by rfl
private instance instDecEx4NonTrans : DecidableRel example4NonTransDigraph.Adj :=
  decAdj example4NonTransDigraph_adj
/-- `example4NonTransDigraph` is acyclic. -/
theorem isAcyclic_example4NonTransDigraph : example4NonTransDigraph.IsAcyclic :=
  isAcyclic_of_rank (fun v : Fin 5 ↦ v.1) (by decide)
/-- `example4NonTransDigraph` is not off-diagonally transitive (`0 → 1 → 3` without `0 → 3`). -/
theorem not_isSimpleTransitive_example4NonTransDigraph :
    ¬ IsSimpleTransitive example4NonTransDigraph := by rw [isSimpleTransitive_iff]; decide
/-- `{3, 4}` (`DE`) is a strong module of `example4NonTransDigraph`. -/
theorem isStrongModule_example4NonTrans_DE : example4NonTransDigraph.IsStrongModule {3, 4} :=
  strongSplits ⟨3, by simp⟩ 0 1 ![false, false, false, true, true]
    (fun v ↦ by fin_cases v <;> decide) (by decide) (by decide)
/-- `{3, 4}` (`DE`) is a parallel module of `example4NonTransDigraph`. -/
theorem isParallelModule_example4NonTrans_DE : IsParallelModule example4NonTransDigraph {3, 4} :=
  parMod_of_no_adj ⟨3, by simp, 4, by simp, by decide⟩ isStrongModule_example4NonTrans_DE.isModule
    fun u hu v hv ↦ by rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> decide
private lemma isMod_ucl_ex4_ACD : (ucl example4NonTransDigraph).IsModule {0, 2, 3} :=
  modBool ![true, false, true, true, false] (fun v ↦ by fin_cases v <;> decide) (by decide)
private lemma isMod_ucl_ex4_ACE : (ucl example4NonTransDigraph).IsModule {0, 2, 4} :=
  modBool ![true, false, true, false, true] (fun v ↦ by fin_cases v <;> decide) (by decide)
/-- `{3, 4}` (`DE`) is only a weak module of `ucl example4NonTransDigraph`. -/
theorem isWeakModule_ucl_example4NonTrans_DE :
    (ucl example4NonTransDigraph).IsWeakModule {3, 4} :=
  weakOverlap 3 4 0
    (modBool ![false, false, false, true, true] (fun v ↦ by fin_cases v <;> decide) (by decide))
    isMod_ucl_ex4_ACD ⟨by simp, by simp⟩ ⟨.inr rfl, by simp⟩ ⟨.inl rfl, by simp⟩
/-- `{0, 2, 3}` (`ACD`) is a weak module of `ucl example4NonTransDigraph`. -/
theorem isWeakModule_ucl_example4NonTrans_ACD :
    (ucl example4NonTransDigraph).IsWeakModule {0, 2, 3} :=
  weakOverlap 0 3 4 isMod_ucl_ex4_ACD isMod_ucl_ex4_ACE
    ⟨by simp, by simp⟩ ⟨by simp, by simp⟩ ⟨by simp, by simp⟩
/-- `{0, 2, 4}` (`ACE`) is a weak module of `ucl example4NonTransDigraph`. -/
theorem isWeakModule_ucl_example4NonTrans_ACE :
    (ucl example4NonTransDigraph).IsWeakModule {0, 2, 4} :=
  weakOverlap 0 4 3 isMod_ucl_ex4_ACE isMod_ucl_ex4_ACD
    ⟨by simp, by simp⟩ ⟨by simp, by simp⟩ ⟨by simp, by simp⟩
/-- `{0, 2}` (`AC`) is a strong module of `ucl example4NonTransDigraph`. -/
theorem isStrongModule_ucl_example4NonTrans_AC :
    (ucl example4NonTransDigraph).IsStrongModule {0, 2} :=
  strongSplits ⟨0, by simp⟩ 3 3 ![true, false, true, false, false]
    (fun v ↦ by fin_cases v <;> decide) (by decide) (by decide)
/-- `{0, 2, 3, 4}` (`ACDE`) is a strong module of `ucl example4NonTransDigraph`. -/
theorem isStrongModule_ucl_example4NonTrans_ACDE :
    (ucl example4NonTransDigraph).IsStrongModule {0, 2, 3, 4} :=
  strongSplits ⟨0, by simp⟩ 3 3 ![true, false, true, true, true]
    (fun v ↦ by fin_cases v <;> decide) (by decide) (by decide)
/-- `{0, 2}` (`AC`) is not a module of `example4NonTransDigraph` (`0 → 1` while `¬ (2 → 1)`). -/
theorem not_isModule_example4NonTrans_AC : ¬ example4NonTransDigraph.IsModule {0, 2} := fun hM ↦ by
  have h1 := mem_splits hM (.inl rfl) (.inr rfl) (x := 1) (by decide); simp at h1
/-- `{0, 2, 3, 4}` (`ACDE`) is not a module of `example4NonTransDigraph`. -/
theorem not_isModule_example4NonTrans_ACDE :
    ¬ example4NonTransDigraph.IsModule {0, 2, 3, 4} := fun hM ↦ by
  have h1 := mem_splits hM (.inl rfl) (.inr (.inl rfl)) (x := 1) (by decide); simp at h1
/-- Three-vertex cyclic off-diagonally transitive digraph on `Fin 3` (`A → B, C` and `B ↔ C`). -/
def example4CyclicDigraph : Digraph (Fin 3) :=
  ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)⟩
@[simp] theorem example4CyclicDigraph_adj (u v : Fin 3) :
    example4CyclicDigraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) := by rfl
private instance instDecEx4Cyclic : DecidableRel example4CyclicDigraph.Adj :=
  decAdj example4CyclicDigraph_adj
/-- `example4CyclicDigraph` is loopless. -/
theorem isLoopless_example4CyclicDigraph : example4CyclicDigraph.IsLoopless :=
  Digraph.isLoopless_iff.mpr (by decide)
/-- `example4CyclicDigraph` is off-diagonally transitive. -/
theorem isSimpleTransitive_example4CyclicDigraph : IsSimpleTransitive example4CyclicDigraph := by
  rw [isSimpleTransitive_iff]; decide
/-- `example4CyclicDigraph` is not acyclic (`1 → 2 → 1`). -/
theorem not_isAcyclic_example4CyclicDigraph : ¬ example4CyclicDigraph.IsAcyclic :=
  Digraph.isAcyclic_iff.not.mpr fun h ↦ h 1 ((TransGen.single (b := 2) (by simp)).tail (by simp))
/-- `{1, 2}` (`{B, C}`) is a strong module of `example4CyclicDigraph`. -/
theorem isStrongModule_example4Cyclic_BC : example4CyclicDigraph.IsStrongModule {1, 2} :=
  strongSplits ⟨1, by simp⟩ 0 0 ![false, true, true]
    (fun v ↦ by fin_cases v <;> decide) (by decide) (by decide)
/-- `{1, 2}` (`{B, C}`) is a series module of `example4CyclicDigraph`. -/
theorem isSeriesModule_example4Cyclic_BC : IsSeriesModule example4CyclicDigraph {1, 2} :=
  serMod_of_all_adj ⟨1, by simp, 2, by simp, by decide⟩ isStrongModule_example4Cyclic_BC.isModule
    fun u hu v hv hne ↦ by fin_cases u <;> fin_cases v <;> simp_all
/-- `{1, 2}` (`{B, C}`) is only a weak module of `ucl example4CyclicDigraph`. -/
theorem isWeakModule_ucl_example4Cyclic_BC : (ucl example4CyclicDigraph).IsWeakModule {1, 2} :=
  weakOverlap 1 2 0 (modBool ![false, true, true] (fun v ↦ by fin_cases v <;> decide) (by decide))
    (N := {0, 1}) (modBool ![true, true, false] (fun v ↦ by fin_cases v <;> decide) (by decide))
    ⟨by simp, by simp⟩ ⟨.inr rfl, by simp⟩ ⟨.inl rfl, by simp⟩

/-! ### 4. Five-Step Flow Reduction of `example3Dag` to a Single Vertex -/

private abbrev kerAdj (G : Digraph (Fin 6)) (f : Fin 6 → ℕ) (x y : Fin 6) : Prop :=
  (∃ u v : Fin 6, f u = f x ∧ f v = f y ∧ G.Adj u v) ∧ f x ≠ f y
private abbrev kerMerge (f g : Fin 6 → ℕ) (a b : Fin 6) : Prop :=
  ∀ u v : Fin 6, g u = g v ↔ f u = f v ∨ (f u = f a ∧ f v = f b) ∨ (f u = f b ∧ f v = f a)
private lemma isNormalForm_flowStep_top {V : Type*} (G : Digraph V) :
    Relation.IsNormalForm (FlowStep G) (⊤ : Setoid V) := by
  rw [Relation.isNormalForm_iff]; intro s' hs; rcases flowStep_iff.mp hs with hseq | hpar
  · obtain ⟨x, y, hxy, -⟩ := seqStep_iff.mp hseq
    exact hxy.ne_of_isLoopless (isLoopless_reducedDigraph G ⊤)
      (Quotient.ind₂ (fun _ _ ↦ Quotient.sound trivial) x y)
  · obtain ⟨x, y, hxy, -⟩ := parStep_iff.mp hpar
    exact (parFlow_iff.mp hxy).1 (Quotient.ind₂ (fun _ _ ↦ Quotient.sound trivial) x y)
private lemma rAdj_ker {G : Digraph (Fin 6)} {f : Fin 6 → ℕ} (u v : Fin 6) :
    (reducedDigraph G (.ker f)).Adj (@Quotient.mk _ (.ker f) u) (@Quotient.mk _ (.ker f) v) ↔
      kerAdj G f u v := by simp [reducedDigraph_adj, Quotient.eq, Setoid.ker_def]
private lemma kerMerge_ext {f g : Fin 6 → ℕ} {a b : Fin 6} (hm : kerMerge f g a b) :
    Setoid.ker g = mergeClasses (.ker f) (@Quotient.mk _ (.ker f) a) (@Quotient.mk _ (.ker f) b) :=
  Setoid.ext fun u v ↦ by simp only [mergeClasses_rel, Quotient.eq, Setoid.ker_def]; exact hm u v
private lemma seqStep_ker {G : Digraph (Fin 6)} {f g : Fin 6 → ℕ} (a b : Fin 6)
    (hout : ∀ w, kerAdj G f a w ↔ f w = f b) (hin : ∀ w, kerAdj G f w b ↔ f w = f a)
    (hm : kerMerge f g a b) : SeqStep G (.ker f) (.ker g) :=
  seqStep_iff.mpr ⟨@Quotient.mk _ (.ker f) a, @Quotient.mk _ (.ker f) b, seqFlow_iff_forall.mpr
    ⟨Quotient.ind fun w ↦ by rw [rAdj_ker, hout, Quotient.eq, Setoid.ker_def],
     Quotient.ind fun w ↦ by rw [rAdj_ker, hin, Quotient.eq, Setoid.ker_def]⟩, kerMerge_ext hm⟩
private lemma parStep_ker {G : Digraph (Fin 6)} {f g : Fin 6 → ℕ} (a b : Fin 6) (hab : f a ≠ f b)
    (hin : ∀ w, kerAdj G f w a ↔ kerAdj G f w b) (hout : ∀ w, kerAdj G f a w ↔ kerAdj G f b w)
    (hm : kerMerge f g a b) : ParStep G (.ker f) (.ker g) :=
  parStep_iff.mpr ⟨@Quotient.mk _ (.ker f) a, @Quotient.mk _ (.ker f) b,
    parFlow_iff.mpr ⟨fun heq ↦ hab (Quotient.exact heq),
      Set.ext (Quotient.ind fun w ↦ ((rAdj_ker w a).trans (hin w)).trans (rAdj_ker w b).symm),
      Set.ext (Quotient.ind fun w ↦ ((rAdj_ker a w).trans (hout w)).trans (rAdj_ker b w).symm)⟩,
    kerMerge_ext hm⟩
private lemma bot_eq_ker_fin6 : (⊥ : Setoid (Fin 6)) = Setoid.ker ![0, 1, 2, 3, 4, 5] := by
  ext u v; simp only [Setoid.ker_def]; fin_cases u <;> fin_cases v <;> decide
/-- At `⊥`, `ParStep` merging `{1, 2}` (`B, C`) is also directly enabled on `example3Dag`. -/
theorem parStep_bot_example3Dag_BC : ParStep example3Dag ⊥ (Setoid.ker ![0, 1, 1, 3, 4, 5]) :=
  bot_eq_ker_fin6 ▸ parStep_ker 1 2 (by decide) (by decide) (by decide) (by decide)
/-- Explicit five-step reduction trace `seq(D, F) → par(B, C) → seq(BC, E) → par(BCE, DF) →
seq(A, B–F)` reducing `example3Dag` from `⊥` to `⊤`. -/
theorem flow_reduction_chain_example3Dag :
    SeqStep example3Dag ⊥ (Setoid.ker ![0, 1, 2, 3, 4, 3]) ∧
      ParStep example3Dag (Setoid.ker ![0, 1, 2, 3, 4, 3]) (Setoid.ker ![0, 1, 1, 3, 4, 3]) ∧
      SeqStep example3Dag (Setoid.ker ![0, 1, 1, 3, 4, 3]) (Setoid.ker ![0, 1, 1, 3, 1, 3]) ∧
      ParStep example3Dag (Setoid.ker ![0, 1, 1, 3, 1, 3]) (Setoid.ker ![0, 1, 1, 1, 1, 1]) ∧
      SeqStep example3Dag (Setoid.ker ![0, 1, 1, 1, 1, 1]) ⊤ := by
  have htop : (⊤ : Setoid (Fin 6)) = Setoid.ker ![0, 0, 0, 0, 0, 0] :=
    Setoid.ext fun u v ↦ ⟨fun _ ↦ by fin_cases u <;> fin_cases v <;> rfl, fun _ ↦ trivial⟩
  exact ⟨bot_eq_ker_fin6 ▸ seqStep_ker 3 5 (by decide) (by decide) (by decide),
    parStep_ker 1 2 (by decide) (by decide) (by decide) (by decide),
    seqStep_ker 1 4 (by decide) (by decide) (by decide),
    parStep_ker 1 3 (by decide) (by decide) (by decide) (by decide),
    htop ▸ seqStep_ker 0 1 (by decide) (by decide) (by decide)⟩
/-- `example3Dag` flow-reduces from discrete `⊥` to the single-vertex normal form `⊤`. -/
theorem hasNormalForm_flowStep_example3Dag :
    Relation.HasNormalForm (FlowStep example3Dag) ⊥ ⊤ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := flow_reduction_chain_example3Dag
  exact Relation.hasNormalForm_iff.mpr ⟨(((((ReflTransGen.single (flowStep_iff.mpr (.inl h1))).tail
    (flowStep_iff.mpr (.inr h2))).tail (flowStep_iff.mpr (.inl h3))).tail
    (flowStep_iff.mpr (.inr h4))).tail (flowStep_iff.mpr (.inl h5))),
    isNormalForm_flowStep_top example3Dag⟩

/-! ### 5. Edge Forcing and Non-Reversibility of Complement Orientability -/

/-- Direct forcing step `(4, 5) Γ (4, 3)` (`E → F` forces `E → D`) in `ucc example3Dag`. -/
theorem forced_ucc_example3_EF_ED : Forced (ucc example3Dag) (4, 5) (4, 3) :=
  (isUndirected_ucc example3Dag).forced_iff.mpr (by decide)
/-- Direct forcing step `(4, 3) Γ (1, 3)` (`E → D` forces `B → D`) in `ucc example3Dag`. -/
theorem forced_ucc_example3_ED_BD : Forced (ucc example3Dag) (4, 3) (1, 3) :=
  (isUndirected_ucc example3Dag).forced_iff.mpr (by decide)
/-- Indirect forcing `(4, 5) Γ* (1, 3)` (`E → F` indirectly forces `B → D`) in `ucc example3Dag`. -/
theorem forcedClosure_ucc_example3_EF_BD : ForcedClosure (ucc example3Dag) (4, 5) (1, 3) :=
  forced_ucc_example3_EF_ED.forcedClosure.trans forced_ucc_example3_ED_BD.forcedClosure
/-- Orienting `(4, 5)` (`E → F`) indirectly forces all `ucc` edges except `{1, 2}` (`B — C`). -/
theorem forcedClosure_ucc_example3_EF_others :
    ForcedClosure (ucc example3Dag) (4, 5) (4, 3) ∧
      ForcedClosure (ucc example3Dag) (4, 5) (1, 3) ∧
      ForcedClosure (ucc example3Dag) (4, 5) (2, 3) ∧
      ForcedClosure (ucc example3Dag) (4, 5) (1, 5) ∧
      ForcedClosure (ucc example3Dag) (4, 5) (2, 5) := by
  have hu := isUndirected_ucc example3Dag
  have hEC := forced_ucc_example3_EF_ED.forcedClosure.trans (fclStep hu (4, 3) (2, 3) (by decide))
  exact ⟨forced_ucc_example3_EF_ED.forcedClosure, forcedClosure_ucc_example3_EF_BD, hEC,
    forcedClosure_ucc_example3_EF_BD.trans (fclStep hu (1, 3) (1, 5) (by decide)),
    hEC.trans (fclStep hu (2, 3) (2, 5) (by decide))⟩
/-- `{1, 2, 4}` (`BCE`) is a nontrivial proper module of `ucc example3Dag`. -/
theorem isModule_ucc_example3_BCE : (ucc example3Dag).IsModule {1, 2, 4} :=
  modBool ![false, true, true, false, true, false] (fun v ↦ by fin_cases v <;> decide)
    (fun x ↦ by fin_cases x <;> decide)
/-- `ucc example3Dag` is not a prime digraph (`{1, 2, 4}` is a nontrivial proper module). -/
theorem not_isPrimeDigraph_ucc_example3 : ¬ (ucc example3Dag).IsPrimeDigraph := fun hpr ↦ by
  rcases SimpleGraph.isTrivialModule_iff.mp (isPrimeDigraph_iff.mp hpr isModule_ucc_example3_BCE)
    with heq | hss
  · exact absurd (heq ▸ trivial : (0 : Fin 6) ∈ ({1, 2, 4} : Set (Fin 6))) (by simp)
  · exact absurd (hss (by simp : (1 : Fin 6) ∈ ({1, 2, 4} : Set (Fin 6)))
      (by simp : (2 : Fin 6) ∈ ({1, 2, 4} : Set (Fin 6)))) (by decide)
/-- Second transitive orientation of `ucc example3Dag` reversing `{1, 2}` to `(2, 1)` (`C → B`). -/
def example6AltCompOrientation : Digraph (Fin 6) :=
  ⟨fun u v ↦ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 2 ∧ v = 5) ∨ (u = 4 ∧ v = 3) ∨
    (u = 4 ∧ v = 5) ∨ (u = 1 ∧ v = 5) ∨ (u = 1 ∧ v = 3)⟩
@[simp] theorem example6AltCompOrientation_adj (u v : Fin 6) :
    example6AltCompOrientation.Adj u v ↔ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 2 ∧ v = 5) ∨
      (u = 4 ∧ v = 3) ∨ (u = 4 ∧ v = 5) ∨ (u = 1 ∧ v = 5) ∨ (u = 1 ∧ v = 3) := by rfl
private instance instDecEx6Alt : DecidableRel example6AltCompOrientation.Adj :=
  decAdj example6AltCompOrientation_adj
/-- `example6AltCompOrientation` is a transitive orientation of `ucc example3Dag`. -/
theorem isTransitiveOrientationGraph_example6AltCompOrientation :
    IsTransitiveOrientationGraph example6AltCompOrientation (ucc example3Dag) :=
  toGraph_ucc_of_checks (by decide) (by decide) (by decide) (fun a ↦ by fin_cases a <;> decide)
/-- `(4, 5)` (`E → F`) does not force `(1, 2)` (`B → C`) in `ucc example3Dag`. -/
theorem not_forcedClosure_ucc_example3_EF_BC :
    ¬ ForcedClosure (ucc example3Dag) (4, 5) (1, 2) := fun hfc ↦
  absurd ((isTransitiveOrientationGraph_example6AltCompOrientation.adj_iff_of_forcedClosure
    (isLoopless_ucc _) (isUndirected_ucc _) hfc).mp (by decide)) (by decide)
/-- `(4, 5)` (`E → F`) does not force `(2, 1)` (`C → B`) in `ucc example3Dag`. -/
theorem not_forcedClosure_ucc_example3_EF_CB :
    ¬ ForcedClosure (ucc example3Dag) (4, 5) (2, 1) := fun hfc ↦
  absurd ((isTransitiveOrientationGraph_example3CompOrientation.adj_iff_of_forcedClosure
    (isLoopless_ucc _) (isUndirected_ucc _) hfc).mp (by decide)) (by decide)
/-- Five-vertex acyclic digraph on `Fin 5` (`A → D, E`, `B → C, E`, `D → C`). -/
def example7Digraph : Digraph (Fin 5) :=
  ⟨fun u v ↦ (u = 0 ∧ v = 3) ∨ (u = 0 ∧ v = 4) ∨ (u = 1 ∧ v = 2) ∨
    (u = 1 ∧ v = 4) ∨ (u = 3 ∧ v = 2)⟩
@[simp] theorem example7Digraph_adj (u v : Fin 5) :
    example7Digraph.Adj u v ↔ (u = 0 ∧ v = 3) ∨ (u = 0 ∧ v = 4) ∨ (u = 1 ∧ v = 2) ∨
      (u = 1 ∧ v = 4) ∨ (u = 3 ∧ v = 2) := by rfl
private instance instDecEx7 : DecidableRel example7Digraph.Adj := decAdj example7Digraph_adj
/-- `example7Digraph` is acyclic (topological order `A < B < D < C < E`). -/
theorem isAcyclic_example7Digraph : example7Digraph.IsAcyclic :=
  isAcyclic_of_rank ![0, 1, 3, 2, 4] (by decide)
/-- Transitive closure of `example7Digraph` adds the single transitive arc `(0, 2)` (`A → C`). -/
theorem tcl_example7Digraph_adj (u v : Fin 5) :
    (tcl example7Digraph).Adj u v ↔ example7Digraph.Adj u v ∨ (u = 0 ∧ v = 2) := by
  have htr := isSimpleTransitive_iff.mp (isSimpleTransitive_tcl example7Digraph)
  refine tcl_adj_of_sub (fun x y ↦ example7Digraph.Adj x y ∨ (x = 0 ∧ y = 2))
    (fun _ _ ↦ Or.inl) (by decide) ?_ u v
  rintro x y (h | ⟨rfl, rfl⟩)
  exacts [le_tcl _ h, htr (b := 3) (le_tcl _ (by simp)) (le_tcl _ (by simp)) (by decide)]
private instance instDecTclEx7 : DecidableRel (tcl example7Digraph).Adj :=
  decAdj tcl_example7Digraph_adj
/-- The undirected complement `ucmp example7Digraph` is the five-cycle `0 - 1 - 3 - 4 - 2 - 0` and
is not transitively orientable. -/
theorem not_isTransitivelyOrientable_ucmp_example7 :
    ¬ IsTransitivelyOrientable (ucmp example7Digraph) := by
  rw [isTransitivelyOrientable_def]; rintro ⟨O, hO⟩
  have hu := isUndirected_ucmp example7Digraph
  have hfc := ((((fclStep hu (0, 1) (3, 1) (by decide)).trans
    (fclStep hu (3, 1) (3, 4) (by decide))).trans (fclStep hu (3, 4) (2, 4) (by decide))).trans
    (fclStep hu (2, 4) (2, 0) (by decide))).trans (fclStep hu (2, 0) (1, 0) (by decide))
  have h01_iff_10 := hO.adj_iff_of_forcedClosure (isLoopless_ucmp _) hu hfc
  have hor := isOrientationGraph_iff_forall.mp hO.isOrientationGraph
  by_cases h01 : O.Adj 0 1
  · exact hO.isOriented.not_adj_symm h01 (h01_iff_10.mp h01)
  · exact h01 (h01_iff_10.mpr (hor.2.2 (by decide) (by decide) h01))
/-- Transitive orientation `(0, 1)`, `(3, 1)`, `(2, 4)`, `(3, 4)` of `ucc example7Digraph`. -/
def example7UccOrientation : Digraph (Fin 5) :=
  ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 3 ∧ v = 1) ∨ (u = 2 ∧ v = 4) ∨ (u = 3 ∧ v = 4)⟩
@[simp] theorem example7UccOrientation_adj (u v : Fin 5) :
    example7UccOrientation.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 3 ∧ v = 1) ∨ (u = 2 ∧ v = 4) ∨ (u = 3 ∧ v = 4) := by rfl
private instance instDecEx7Ucc : DecidableRel example7UccOrientation.Adj :=
  decAdj example7UccOrientation_adj
/-- `example7UccOrientation` is a transitive orientation of `ucc example7Digraph`. -/
theorem isTransitiveOrientationGraph_example7UccOrientation :
    IsTransitiveOrientationGraph example7UccOrientation (ucc example7Digraph) :=
  toGraph_ucc_of_checks (by decide) (by decide) (by decide) (by decide)
/-- Unlike `ucmp example7Digraph`, `ucc example7Digraph` is transitively orientable. -/
theorem isTransitivelyOrientable_ucc_example7 :
    IsTransitivelyOrientable (ucc example7Digraph) := by
  rw [isTransitivelyOrientable_def]
  exact ⟨example7UccOrientation, isTransitiveOrientationGraph_example7UccOrientation⟩

end Papers.arxiv_1710_04333
