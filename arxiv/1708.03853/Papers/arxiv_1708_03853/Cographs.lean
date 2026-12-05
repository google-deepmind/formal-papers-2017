module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neeldhara Misra, I. Vinod Reddy, "The
   Parameterized Complexity of Happy Colorings", arXiv:1708.03853v1,
   https://arxiv.org/abs/1708.03853v1. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.P
public import Papers.arxiv_1708_03853.Defs
public import Papers.arxiv_1708_03853.FPTFramework

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

/-!
# Polynomial-Time Algorithm for `MHV` on Cographs (Theorem 5)

This module proves Theorem 5 of Misra–Reddy (`arXiv:1708.03853`): `MaxHappyVertices` is solvable
in polynomial time on cographs (`P₄`-free graphs), for every palette size `ℓ ≥ 0`.

## Proof architecture

1. **Universal Join Optimality**: Whenever a graph `H` is a complete join `X ⋈ Y` (`¬ Hᶜ.Connected`
   with `X, Y ≠ ∅`), all happy vertices of `H` under any coloring `c` must receive the *same*
   color. By `SimpleGraph.isCograph_iff_forall_induce_not_connected_or_compl`, every connected
   component `C` of size `≥ 2` in a cograph has disconnected complement, so there is an optimal
   coloring on `C` that assigns a single color `a` to all uncolored vertices of `C`.
2. **Polynomial-Time Algorithm**: Recognizes cographs via `SimpleGraph.isCograph_iff_forall_four`,
   identifies canonical connected-component representatives using `bfsReachable`, evaluates the
   best candidate color (each color precolored in `C` plus one fresh color if available) per
   component, sums the maxima across components, and compares against `target`.

## Main results

* `Papers.arxiv_1708_03853.happy_color_eq_of_not_compl_connected`: Universal Join Optimality.
* `Papers.arxiv_1708_03853.cographMHVDecider_correct`: Promise correctness on cographs.
* `Papers.arxiv_1708_03853.maxHappyVerticesCograph_mem_P`: `MaxHappyVerticesCograph ∈ P`
  (Theorem 5).
-/

namespace Papers.arxiv_1708_03853

open Cslib.Complexity Turing.MultiTapeTM

public section

/-! ### Universal Join Optimality Theorem -/

section JoinOptimality

/-- **Universal Join Optimality**: if the complement `Gᶜ` is disconnected (so `G` is a complete
join of two nonempty sets `X` and `Y`), then any two happy vertices of `G` under any coloring `c`
must receive the exact same color. -/
theorem happy_color_eq_of_not_compl_connected {V α : Type*} {G : SimpleGraph V}
    (hdisc : ¬ Gᶜ.Connected) {c : V → α} {u v : V}
    (hu : IsHappyVertex G c u) (hv : IsHappyVertex G c v) :
    c u = c v := by
  by_cases hne : Nonempty V
  · have hnotpre : ¬ Gᶜ.Preconnected := fun hpre => hdisc ⟨hpre⟩
    unfold SimpleGraph.Preconnected at hnotpre
    push Not at hnotpre
    obtain ⟨a, b, hnab⟩ := hnotpre
    let X : Set V := {w | Gᶜ.Reachable a w}
    have haX : a ∈ X := SimpleGraph.Reachable.refl a
    have hbY : b ∉ X := hnab
    have hjoin : ∀ x ∈ X, ∀ y ∉ X, G.Adj x y := by
      intro x hx y hy
      have hne_xy : x ≠ y := fun heq => hy (heq ▸ hx)
      by_contra hnotadj
      have hcadj : Gᶜ.Adj x y := ⟨hne_xy, hnotadj⟩
      exact hy (hx.trans hcadj.reachable)
    by_cases huX : u ∈ X <;> by_cases hvX : v ∈ X
    · have h1 : c b = c u := hu b (hjoin u huX b hbY)
      have h2 : c b = c v := hv b (hjoin v hvX b hbY)
      exact h1.symm.trans h2
    · exact (hu v (hjoin u huX v hvX)).symm
    · exact (hu v (hjoin v hvX u huX).symm).symm
    · have h1 : c a = c u := hu a (hjoin a haX u huX).symm
      have h2 : c a = c v := hv a (hjoin a haX v hvX).symm
      exact h1.symm.trans h2
  · exact absurd ⟨u⟩ hne

end JoinOptimality

/-! ### Cograph recognition and component-based polynomial-time decider -/

section CographDecider

/-- Polynomial-time `P₄`-free recognition using `SimpleGraph.isCograph_iff_forall_four`. -/
def isCographBool (G : Graph) : Bool :=
  let V := G.distinctVertices
  V.all fun a => V.all fun b => V.all fun c => V.all fun d =>
    !(G.adjBool a b && G.adjBool b c && G.adjBool c d &&
      !G.adjBool a c && !G.adjBool a d && !G.adjBool b d)

theorem isCographBool_eq_true_iff (G : Graph) :
    isCographBool G = true ↔ G.induced.IsCograph := by
  rw [SimpleGraph.isCograph_iff_forall_four]
  unfold isCographBool
  simp only [List.all_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.not_eq_false',
    Graph.mem_distinctVertices, G.adjBool_eq_true_iff, G.adjBool_eq_false_iff]
  constructor
  · intro h a b c d ⟨hab, hbc, hcd, hnac, hnad, hnbd⟩
    have h4 := h a.1 a.2 b.1 b.2 c.1 c.2 d.1 d.2
    have hab' := Graph.induced_adj.mp hab
    have hbc' := Graph.induced_adj.mp hbc
    have hcd' := Graph.induced_adj.mp hcd
    have hnac' : ¬ G.toSimpleGraph.Adj a.1 c.1 := fun h => hnac (Graph.induced_adj.mpr h)
    have hnad' : ¬ G.toSimpleGraph.Adj a.1 d.1 := fun h => hnad (Graph.induced_adj.mpr h)
    have hnbd' : ¬ G.toSimpleGraph.Adj b.1 d.1 := fun h => hnbd (Graph.induced_adj.mpr h)
    tauto
  · intro h a ha b hb c hc d hd
    have h4 := h ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩
    simp only [Graph.induced_adj] at h4
    tauto

/-- Connected component of vertex `r` in `G`, computed by `bfsReachable G [r]`. -/
def compOf (G : Graph) (r : ℕ) : List ℕ :=
  bfsReachable G [r]

private theorem mem_compOf_iff {G : Graph} {r v : ℕ} (hr : r ∈ G.vertices) :
    v ∈ compOf G r ↔ ∃ hv : v ∈ G.vertices, G.induced.Reachable ⟨r, hr⟩ ⟨v, hv⟩ := by
  unfold compOf
  rw [mem_bfsReachable_iff]
  constructor
  · rintro ⟨hv, u, hu, hreach⟩
    have hru : u = ⟨r, hr⟩ := Subtype.ext (List.mem_singleton.mp hu)
    exact ⟨hv, hru ▸ hreach⟩
  · rintro ⟨hv, hreach⟩
    exact ⟨hv, ⟨r, hr⟩, List.mem_singleton_self r, hreach⟩

/-- Canonical connected-component representatives: vertices that are minimum in their own
connected component (`compOf G v`). -/
def compReps (G : Graph) : List ℕ :=
  G.distinctVertices.filter fun v => (compOf G v).all fun u => decide (v ≤ u)

/-- Check that `x` admits at least one coloring extending `x.precolorAt`: if `G` is nonempty then
`0 < x.numColors`, and every precolored vertex of `G` has color `< x.numColors`. -/
def validPrecolors (x : HappyColoringInstance) : Bool :=
  (x.graph.distinctVertices.isEmpty || decide (0 < x.numColors)) &&
    x.graph.distinctVertices.all fun v =>
      match x.precolorAt v with
      | none => true
      | some col => decide (col < x.numColors)

/-- Candidate colors for a component `C`: every precolor appearing in `C` plus one fresh color,
filtered to `< x.numColors`. -/
def compCands (x : HappyColoringInstance) (C : List ℕ) : List ℕ :=
  let used := C.filterMap x.precolorAt
  let fresh := firstFreshNat used
  (used ++ [fresh]).filter fun col => decide (col < x.numColors)

/-- Number of vertices in component `C` that become happy when every uncolored vertex in `C` is
assigned color `a` (and precolored vertices retain their precolor). -/
def compHappyWithColor (x : HappyColoringInstance) (C : List ℕ) (a : ℕ) : ℕ :=
  let colOf (u : ℕ) : ℕ := (x.precolorAt u).getD a
  (C.filter fun v =>
    C.all fun u => !x.graph.adjBool v u || decide (colOf u = colOf v)).length

/-- Maximum number of happy vertices achievable on the connected component of representative `r`. -/
def compMax (x : HappyColoringInstance) (r : ℕ) : ℕ :=
  let C := compOf x.graph r
  ((compCands x C).map (compHappyWithColor x C)).foldl max 0

/-- Polynomial-time decider for `MaxHappyVertices` on cographs (promise version). -/
def cographMHVDecider (x : HappyColoringInstance) : Bool :=
  validPrecolors x && decide (x.target ≤ ((compReps x.graph).map (compMax x)).sum)

/-- Polynomial-time decider for `MaxHappyVerticesCograph` (checks `IsCograph` and `MHV`). -/
def maxHappyVerticesCographDecider (x : HappyColoringInstance) : Bool :=
  isCographBool x.graph && cographMHVDecider x

/-! ### Correctness of `cographMHVDecider` on cographs -/

private theorem foldl_max_ge_init (l : List ℕ) (init : ℕ) : init ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons a t ih =>
    exact (le_max_left init a).trans (ih (max init a))

private theorem le_foldl_max_of_mem {l : List ℕ} {a init : ℕ} (ha : a ∈ l) :
    a ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => cases ha
  | cons b t ih =>
    rcases List.mem_cons.mp ha with rfl | ht
    · exact (le_max_right init a).trans (foldl_max_ge_init t _)
    · exact ih ht

private theorem foldl_max_eq_zero_or_mem (l : List ℕ) (init : ℕ) :
    l.foldl max init = init ∨ l.foldl max init ∈ l := by
  induction l generalizing init with
  | nil => exact Or.inl rfl
  | cons a t ih =>
    rw [List.foldl_cons]
    rcases ih (max init a) with heq | hmem
    · rcases max_choice init a with hm | hm
      · exact Or.inl (heq.trans hm)
      · exact Or.inr (by rw [heq, hm]; exact List.mem_cons_self)
    · exact Or.inr (List.mem_cons_of_mem a hmem)

private theorem sum_map_eq_sum_toFinset {α : Type*} [DecidableEq α] {l : List α}
    (hl : l.Nodup) (f : α → ℕ) : (l.map f).sum = ∑ a ∈ l.toFinset, f a := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.sum_cons, List.toFinset_cons,
      Finset.sum_insert (by simp [hl.1]), ih hl.2]

private theorem exists_compRep (G : Graph) {v : ℕ} (hv : v ∈ G.vertices) :
    ∃ r ∈ compReps G, v ∈ compOf G r := by
  let S : Finset ℕ := (compOf G v).toFinset
  have hvS : v ∈ S := List.mem_toFinset.mpr
    ((mem_compOf_iff hv).mpr ⟨hv, SimpleGraph.Reachable.refl _⟩)
  obtain ⟨r, hrS, hrmin⟩ := S.exists_min_image id ⟨v, hvS⟩
  have hrv : r ∈ compOf G v := List.mem_toFinset.mp hrS
  obtain ⟨hrV, hreach⟩ := (mem_compOf_iff hv).mp hrv
  have hrep : r ∈ compReps G := by
    rw [compReps, List.mem_filter]
    refine ⟨Graph.mem_distinctVertices.mpr hrV, List.all_eq_true.mpr fun u hu => ?_⟩
    obtain ⟨huV, hru⟩ := (mem_compOf_iff hrV).mp hu
    have huv : u ∈ S := List.mem_toFinset.mpr
      ((mem_compOf_iff hv).mpr ⟨huV, hreach.trans hru⟩)
    exact decide_eq_true (hrmin u huv)
  exact ⟨r, hrep, (mem_compOf_iff hrV).mpr ⟨hv, hreach.symm⟩⟩

private theorem compRep_unique (G : Graph) {r₁ r₂ v : ℕ}
    (hr₁ : r₁ ∈ compReps G) (hr₂ : r₂ ∈ compReps G)
    (hv₁ : v ∈ compOf G r₁) (hv₂ : v ∈ compOf G r₂) : r₁ = r₂ := by
  have hr₁' := List.mem_filter.mp hr₁
  have hr₂' := List.mem_filter.mp hr₂
  have hr₁V : r₁ ∈ G.vertices := Graph.mem_distinctVertices.mp hr₁'.1
  have hr₂V : r₂ ∈ G.vertices := Graph.mem_distinctVertices.mp hr₂'.1
  obtain ⟨hvV, h1⟩ := (mem_compOf_iff hr₁V).mp hv₁
  obtain ⟨_, h2⟩ := (mem_compOf_iff hr₂V).mp hv₂
  have hr₂_in_1 : r₂ ∈ compOf G r₁ :=
    (mem_compOf_iff hr₁V).mpr ⟨hr₂V, h1.trans h2.symm⟩
  have hr₁_in_2 : r₁ ∈ compOf G r₂ :=
    (mem_compOf_iff hr₂V).mpr ⟨hr₁V, h2.trans h1.symm⟩
  have hle1 : r₁ ≤ r₂ := of_decide_eq_true (List.all_eq_true.mp hr₁'.2 r₂ hr₂_in_1)
  have hle2 : r₂ ≤ r₁ := of_decide_eq_true (List.all_eq_true.mp hr₂'.2 r₁ hr₁_in_2)
  exact le_antisymm hle1 hle2

theorem validPrecolors_eq_true_iff (x : HappyColoringInstance) :
    validPrecolors x = true ↔
      (x.graph.vertices ≠ [] → 0 < x.numColors) ∧
        ∀ v ∈ x.graph.vertices, ∀ col, x.precolorAt v = some col → col < x.numColors := by
  unfold validPrecolors
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff, decide_eq_true_eq,
    List.all_eq_true, Graph.mem_distinctVertices]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun hne => ?_, fun v hv col hpc => ?_⟩
    · rcases h1 with hemp | hpos
      · exfalso
        cases hvs : x.graph.vertices with
        | nil => exact hne hvs
        | cons w _ =>
          have hw : w ∈ x.graph.distinctVertices :=
            Graph.mem_distinctVertices.mpr (hvs ▸ List.mem_cons_self)
          rw [hemp] at hw; cases hw
      · exact hpos
    · have hv' := h2 v hv
      rw [hpc] at hv'
      exact of_decide_eq_true hv'
  · rintro ⟨h1, h2⟩
    refine ⟨?_, fun v hv => ?_⟩
    · by_cases hemp : x.graph.distinctVertices = []
      · exact Or.inl hemp
      · right
        apply h1
        intro hnil
        apply hemp
        refine List.eq_nil_iff_forall_not_mem.mpr fun v hv => ?_
        have := Graph.mem_distinctVertices.mp hv
        rw [hnil] at this; cases this
    · cases hpc : x.precolorAt v with
      | none => rfl
      | some col => exact decide_eq_true (h2 v hv col hpc)

private theorem compHappyWithColor_eq_card_happy {x : HappyColoringInstance} {r a : ℕ}
    (hr : r ∈ x.graph.vertices) (c : {v // v ∈ x.graph.vertices} → Fin x.numColors)
    (hc : ∀ v : {v // v ∈ x.graph.vertices}, v.1 ∈ compOf x.graph r →
      (c v).1 = (x.precolorAt v.1).getD a) :
    compHappyWithColor x (compOf x.graph r) a =
      ((happyVertices x.graph.induced c).filter fun v => v.1 ∈ compOf x.graph r).card := by
  classical
  set C := compOf x.graph r
  have hnodup : C.Nodup := nodup_bfsReachable x.graph [r]
  unfold compHappyWithColor
  rw [← List.toFinset_card_of_nodup (hnodup.filter _)]
  refine Finset.card_bij
    (fun v hv =>
      ⟨v, ((mem_compOf_iff hr).mp
        (List.mem_filter.mp (List.mem_toFinset.mp hv)).1).1⟩) ?_ ?_ ?_
  · intro v hv
    have hfilt := List.mem_filter.mp (List.mem_toFinset.mp hv)
    have hvV := ((mem_compOf_iff hr).mp hfilt.1).1
    rw [Finset.mem_filter, mem_happyVertices]
    refine ⟨fun u hadj => ?_, hfilt.1⟩
    have huC : u.1 ∈ C := by
      have hrv := ((mem_compOf_iff hr).mp hfilt.1).2
      have hvu : x.graph.induced.Reachable ⟨v, hvV⟩ u := hadj.reachable
      exact (mem_compOf_iff hr).mpr ⟨u.2, hrv.trans hvu⟩
    have hall := List.all_eq_true.mp hfilt.2 u.1 huC
    have hadjB : x.graph.adjBool v u.1 = true :=
      (x.graph.adjBool_eq_true_iff v u.1).mpr (Graph.induced_adj.mp hadj)
    simp only [hadjB, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hall
    exact Fin.ext (by rw [hc u huC, hc ⟨v, hvV⟩ hfilt.1]; exact hall)
  · intro v₁ _ v₂ _ heq
    exact congrArg Subtype.val heq
  · intro v hv
    have hfilt := Finset.mem_filter.mp hv
    have hv_hap := mem_happyVertices.mp hfilt.1
    refine ⟨v.1, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hfilt.2, ?_⟩), Subtype.ext rfl⟩
    refine List.all_eq_true.mpr fun u hu => ?_
    cases hadj : x.graph.adjBool v.1 u with
    | false => simp
    | true =>
      have huV := ((mem_compOf_iff hr).mp hu).1
      have hadjG : x.graph.induced.Adj v ⟨u, huV⟩ :=
        Graph.induced_adj.mpr ((x.graph.adjBool_eq_true_iff v.1 u).mp hadj)
      have heq := congrArg Fin.val (hv_hap ⟨u, huV⟩ hadjG)
      rw [hc ⟨u, huV⟩ hu, hc v hfilt.2] at heq
      simp [heq]

private theorem compHappyWithColor_fresh_eq {x : HappyColoringInstance} {C : List ℕ} {a b : ℕ}
    (ha : a ∉ C.filterMap x.precolorAt) (hb : b ∉ C.filterMap x.precolorAt) :
    compHappyWithColor x C a = compHappyWithColor x C b := by
  unfold compHappyWithColor
  dsimp only
  congr 1
  refine List.filter_congr fun v hv => ?_
  have hall_eq : ∀ l : List ℕ, (∀ u ∈ l,
      (!x.graph.adjBool v u || decide ((x.precolorAt u).getD a = (x.precolorAt v).getD a)) =
      (!x.graph.adjBool v u || decide ((x.precolorAt u).getD b = (x.precolorAt v).getD b))) →
      l.all (fun u => !x.graph.adjBool v u ||
        decide ((x.precolorAt u).getD a = (x.precolorAt v).getD a)) =
      l.all (fun u => !x.graph.adjBool v u ||
        decide ((x.precolorAt u).getD b = (x.precolorAt v).getD b)) := by
    intro l hl
    induction l with
    | nil => rfl
    | cons u t ih =>
      simp only [List.all_cons]
      rw [hl u List.mem_cons_self, ih fun w hw => hl w (List.mem_cons_of_mem u hw)]
  refine hall_eq C fun u hu => ?_
  congr 1
  have hiff : ((x.precolorAt u).getD a = (x.precolorAt v).getD a) ↔
      ((x.precolorAt u).getD b = (x.precolorAt v).getD b) := by
    cases hpu : x.precolorAt u with
    | none =>
      cases hpv : x.precolorAt v with
      | none => simp
      | some cv =>
        have hcv : cv ∈ C.filterMap x.precolorAt := List.mem_filterMap.mpr ⟨v, hv, hpv⟩
        have hna : a ≠ cv := fun h => ha (h ▸ hcv)
        have hnb : b ≠ cv := fun h => hb (h ▸ hcv)
        simp [hna, hnb]
    | some cu =>
      cases hpv : x.precolorAt v with
      | none =>
        have hcu : cu ∈ C.filterMap x.precolorAt := List.mem_filterMap.mpr ⟨u, hu, hpu⟩
        have hna : cu ≠ a := fun h => ha (h ▸ hcu)
        have hnb : cu ≠ b := fun h => hb (h ▸ hcu)
        simp [hna, hnb]
      | some cv => simp
  simp [hiff]

/-- **Promise correctness of `cographMHVDecider` (Theorem 5)**: on every cograph instance `x`,
`cographMHVDecider x = true ↔ x ∈ MaxHappyVertices`. -/
theorem cographMHVDecider_correct {x : HappyColoringInstance} (hcog : x.graph.induced.IsCograph) :
    cographMHVDecider x = true ↔ x ∈ MaxHappyVertices := by
  classical
  set G := x.graph
  set reps := compReps G
  have hreps_nodup : reps.Nodup := G.nodup_distinctVertices.filter _
  have hreps_V : ∀ r ∈ reps, r ∈ G.vertices := fun r hr =>
    Graph.mem_distinctVertices.mp (List.mem_filter.mp hr).1
  unfold cographMHVDecider
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hval, hsum⟩
    obtain ⟨hpos_of_ne, hpre_lt⟩ := (validPrecolors_eq_true_iff x).mp hval
    by_cases hVempty : G.vertices = []
    · have hreps_empty : reps = [] := by
        refine List.eq_nil_iff_forall_not_mem.mpr fun r hr => ?_
        have := hreps_V r hr; rw [hVempty] at this; cases this
      change x.target ≤ (reps.map (compMax x)).sum at hsum
      rw [hreps_empty] at hsum
      simp only [List.map_nil, List.sum_nil] at hsum
      let c : {v // v ∈ G.vertices} → Fin x.numColors := fun v => by
        exfalso; rw [hVempty] at v; cases v.2
      refine ⟨c, ?_, by omega⟩
      intro v _ _
      exfalso; rw [hVempty] at v; cases v.2
    · have hpos : 0 < x.numColors := hpos_of_ne hVempty
      have hex_col : ∀ r ∈ reps, ∃ a < x.numColors,
          compHappyWithColor x (compOf G r) a = compMax x r := by
        intro r hr
        unfold compMax
        set C := compOf G r
        rcases foldl_max_eq_zero_or_mem ((compCands x C).map (compHappyWithColor x C)) 0 with
          hzero | hmem
        · rw [hzero]
          have hcand_ne : ∃ a, a ∈ compCands x C := by
            by_cases hall : (C.filterMap x.precolorAt) = []
            · refine ⟨0, List.mem_filter.mpr ⟨?_, decide_eq_true hpos⟩⟩
              simp [hall, firstFreshNat_nil]
            · cases hu : C.filterMap x.precolorAt with
              | nil => exact absurd hu hall
              | cons col _ =>
                have hcol_mem : col ∈ C.filterMap x.precolorAt := hu ▸ List.mem_cons_self
                obtain ⟨v, hvC, hpc⟩ := List.mem_filterMap.mp hcol_mem
                have hvV := ((mem_compOf_iff (hreps_V r hr)).mp hvC).1
                exact ⟨col, List.mem_filter.mpr ⟨List.mem_append_left _ hcol_mem,
                  decide_eq_true (hpre_lt v hvV col hpc)⟩⟩
          obtain ⟨a, ha⟩ := hcand_ne
          have ha_lt : a < x.numColors := of_decide_eq_true (List.mem_filter.mp ha).2
          have hle0 : compHappyWithColor x C a ≤ 0 := by
            rw [← hzero]
            exact le_foldl_max_of_mem (List.mem_map.mpr ⟨a, ha, rfl⟩)
          exact ⟨a, ha_lt, Nat.eq_zero_of_le_zero hle0⟩
        · obtain ⟨a, ha, heq⟩ := List.mem_map.mp hmem
          exact ⟨a, of_decide_eq_true (List.mem_filter.mp ha).2, heq⟩
      let repOf : {v // v ∈ G.vertices} → ℕ := fun v => (exists_compRep G v.2).choose
      have hrepOf_mem : ∀ v, repOf v ∈ reps := fun v => (exists_compRep G v.2).choose_spec.1
      have hrepOf_reach : ∀ v, v.1 ∈ compOf G (repOf v) := fun v =>
        (exists_compRep G v.2).choose_spec.2
      have hrepOf_eq : ∀ r ∈ reps, ∀ v : {v // v ∈ G.vertices},
          v.1 ∈ compOf G r → repOf v = r := fun r hr v hv =>
        compRep_unique G (hrepOf_mem v) hr (hrepOf_reach v) hv
      let bestColor : ℕ → Fin x.numColors := fun r =>
        if hr : r ∈ reps then ⟨(hex_col r hr).choose, (hex_col r hr).choose_spec.1⟩
        else ⟨0, hpos⟩
      let c : {v // v ∈ G.vertices} → Fin x.numColors := fun v =>
        match hpc : x.precolorAt v.1 with
        | some col => ⟨col, hpre_lt v.1 v.2 col hpc⟩
        | none => bestColor (repOf v)
      refine ⟨c, ?_, ?_⟩
      · intro v col hpc
        dsimp only [c]
        split
        · rename_i col' hpc'
          rw [hpc] at hpc'
          exact (Option.some.inj hpc').symm
        · rename_i hpc'
          rw [hpc] at hpc'; cases hpc'
      · have hpart : happyVertexCount G.induced c =
            ∑ r ∈ reps.toFinset,
              ((happyVertices G.induced c).filter fun v => v.1 ∈ compOf G r).card := by
          rw [← card_happyVertices, ← Finset.card_biUnion]
          · congr 1
            ext v
            simp only [Finset.mem_biUnion, List.mem_toFinset, Finset.mem_filter]
            exact ⟨fun hv => ⟨repOf v, hrepOf_mem v, hv, hrepOf_reach v⟩,
              fun ⟨_, _, hv, _⟩ => hv⟩
          · intro r₁ hr₁ r₂ hr₂ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro v hv₁ hv₂
            exact hne (compRep_unique G (List.mem_toFinset.mp hr₁) (List.mem_toFinset.mp hr₂)
              (Finset.mem_filter.mp hv₁).2 (Finset.mem_filter.mp hv₂).2)
        have hsum_eq : (reps.map (compMax x)).sum = ∑ r ∈ reps.toFinset, compMax x r :=
          sum_map_eq_sum_toFinset hreps_nodup (compMax x)
        rw [hpart]
        rw [hsum_eq] at hsum
        refine hsum.trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun r hr => ?_
        have hr' : r ∈ reps := List.mem_toFinset.mp hr
        rw [← (hex_col r hr').choose_spec.2]
        refine compHappyWithColor_eq_card_happy (hreps_V r hr') c fun v hv => ?_
        have hrv : repOf v = r := hrepOf_eq r hr' v hv
        dsimp only [c]
        split
        · rename_i col hpc; simp [hpc]
        · rename_i hpc; simp [hpc, hrv, bestColor, hr']
  · rintro ⟨c, hext, hcnt⟩
    refine ⟨?_, ?_⟩
    · rw [validPrecolors_eq_true_iff]
      refine ⟨fun hne => ?_, fun v hv col hpc => ?_⟩
      · cases hvs : G.vertices with
        | nil => exact absurd hvs hne
        | cons v _ =>
          exact Nat.pos_of_ne_zero fun h0 =>
            Fin.elim0 (h0 ▸ c ⟨v, hvs ▸ List.mem_cons_self⟩)
      · rw [← hext ⟨v, hv⟩ col hpc]
        exact (c ⟨v, hv⟩).2
    · have hpart : happyVertexCount G.induced c =
          ∑ r ∈ reps.toFinset,
            ((happyVertices G.induced c).filter fun v => v.1 ∈ compOf G r).card := by
        rw [← card_happyVertices, ← Finset.card_biUnion]
        · congr 1
          ext v
          simp only [Finset.mem_biUnion, List.mem_toFinset, Finset.mem_filter]
          refine ⟨fun hv => ?_, fun ⟨_, _, hv, _⟩ => hv⟩
          obtain ⟨r, hr, hvr⟩ := exists_compRep G v.2
          exact ⟨r, hr, hv, hvr⟩
        · intro r₁ hr₁ r₂ hr₂ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro v hv₁ hv₂
          exact hne (compRep_unique G (List.mem_toFinset.mp hr₁) (List.mem_toFinset.mp hr₂)
            (Finset.mem_filter.mp hv₁).2 (Finset.mem_filter.mp hv₂).2)
      have hsum_eq : (reps.map (compMax x)).sum = ∑ r ∈ reps.toFinset, compMax x r :=
        sum_map_eq_sum_toFinset hreps_nodup (compMax x)
      rw [hsum_eq]
      rw [hpart] at hcnt
      refine hcnt.trans (Finset.sum_le_sum fun r hr => ?_)
      have hr' : r ∈ reps := List.mem_toFinset.mp hr
      have hrV : r ∈ G.vertices := hreps_V r hr'
      set C := compOf G r
      set H_r := (happyVertices G.induced c).filter fun v => v.1 ∈ C
      by_cases hHr_empty : H_r = ∅
      · rw [hHr_empty]; simp
      · obtain ⟨v₀, hv₀⟩ := Finset.nonempty_iff_ne_empty.mpr hHr_empty
        have hv₀_hap : IsHappyVertex G.induced c v₀ :=
          mem_happyVertices.mp (Finset.mem_filter.mp hv₀).1
        have hv₀_C : v₀.1 ∈ C := (Finset.mem_filter.mp hv₀).2
        let a : Fin x.numColors := c v₀
        let S : Set {v // v ∈ G.vertices} := {v | v.1 ∈ C}
        have hS_conn : (G.induced.induce S).Connected := by
          have hnonempty : Nonempty S := ⟨⟨v₀, hv₀_C⟩⟩
          refine ⟨fun u w => ?_⟩
          have hu_r := ((mem_compOf_iff hrV).mp u.2).2
          have hw_r := ((mem_compOf_iff hrV).mp w.2).2
          have hreach : G.induced.Reachable u.1 w.1 := hu_r.symm.trans hw_r
          obtain ⟨p⟩ := hreach
          have hpS : ∀ z ∈ p.support, z ∈ S := by
            intro z hz
            have huz : G.induced.Reachable u.1 z := (p.takeUntil z hz).reachable
            have hrz : G.induced.Reachable ⟨r, hrV⟩ z := hu_r.trans huz
            exact (mem_compOf_iff hrV).mpr ⟨z.2, hrz⟩
          exact ⟨p.induce S hpS⟩
        have hmono : ∀ v ∈ H_r, c v = a := by
          intro v hv
          by_cases hveq : v = v₀
          · rw [hveq]
          · have hSnontriv : S.Nontrivial := ⟨v, (Finset.mem_filter.mp hv).2, v₀, hv₀_C, hveq⟩
            have hdisc : ¬ (G.induced.induce S)ᶜ.Connected :=
              ((SimpleGraph.isCograph_iff_forall_induce_not_connected_or_compl.mp hcog) S
                hSnontriv).resolve_left (not_not.mpr hS_conn)
            have hv_sub : IsHappyVertex (G.induced.induce S) (fun w : S => c w.1)
                ⟨v, (Finset.mem_filter.mp hv).2⟩ := fun u hadj =>
              mem_happyVertices.mp (Finset.mem_filter.mp hv).1 u.1 hadj
            have hv₀_sub : IsHappyVertex (G.induced.induce S) (fun w : S => c w.1)
                ⟨v₀, hv₀_C⟩ := fun u hadj => hv₀_hap u.1 hadj
            exact happy_color_eq_of_not_compl_connected hdisc hv_sub hv₀_sub
        let c' : {v // v ∈ G.vertices} → Fin x.numColors := fun v =>
          if v.1 ∈ C then
            if (x.precolorAt v.1).isSome then c v else a
          else c v
        have hc'_eq : ∀ v : {v // v ∈ G.vertices}, v.1 ∈ C →
            (c' v).1 = (x.precolorAt v.1).getD a.1 := by
          intro v hv
          simp only [c', hv, ↓reduceIte]
          cases hpc : x.precolorAt v.1 with
          | none => simp
          | some col =>
            simp only [Option.isSome_some, ↓reduceIte, Option.getD_some]
            exact hext v col hpc
        have hHr_sub : H_r ⊆ (happyVertices G.induced c').filter fun v => v.1 ∈ C := by
          intro v hv
          have hv_hap := mem_happyVertices.mp (Finset.mem_filter.mp hv).1
          have hv_C := (Finset.mem_filter.mp hv).2
          have hcv : c v = a := hmono v hv
          have hc'v : c' v = a := by
            simp only [c', hv_C, ↓reduceIte]
            split_ifs <;> [exact hcv; rfl]
          rw [Finset.mem_filter, mem_happyVertices]
          refine ⟨fun u hadj => ?_, hv_C⟩
          have hu_C : u.1 ∈ C := by
            have hrv := ((mem_compOf_iff hrV).mp hv_C).2
            exact (mem_compOf_iff hrV).mpr ⟨u.2, hrv.trans hadj.reachable⟩
          have hcu : c u = a := (hv_hap u hadj).trans hcv
          have hc'u : c' u = a := by
            simp only [c', hu_C, ↓reduceIte]
            split_ifs <;> [exact hcu; rfl]
          rw [hc'u, hc'v]
        have hcard_le : H_r.card ≤ compHappyWithColor x C a.1 := by
          rw [compHappyWithColor_eq_card_happy hrV c' hc'_eq]
          exact Finset.card_le_card hHr_sub
        have ha_le : compHappyWithColor x C a.1 ≤ compMax x r := by
          by_cases ha_used : a.1 ∈ C.filterMap x.precolorAt
          · have ha_cand : a.1 ∈ compCands x C :=
              List.mem_filter.mpr ⟨List.mem_append_left _ ha_used, decide_eq_true a.2⟩
            exact le_foldl_max_of_mem (List.mem_map.mpr ⟨a.1, ha_cand, rfl⟩)
          · let fresh := firstFreshNat (C.filterMap x.precolorAt)
            have hfresh_not : fresh ∉ C.filterMap x.precolorAt := firstFreshNat_not_mem _
            have hfresh_lt : fresh < x.numColors := by
              have hsub : ((C.filterMap x.precolorAt).toFinset.filter (· < x.numColors)) ⊂
                  Finset.range x.numColors := by
                rw [Finset.ssubset_iff_subset_ne]
                refine ⟨fun b hb => Finset.mem_range.mpr (Finset.mem_filter.mp hb).2, fun heq => ?_⟩
                have ha_in :
                    a.1 ∈ (C.filterMap x.precolorAt).toFinset.filter (· < x.numColors) := by
                  rw [heq]; exact Finset.mem_range.mpr a.2
                exact ha_used (List.mem_toFinset.mp (Finset.mem_filter.mp ha_in).1)
              have hlt := Finset.card_lt_card hsub
              rw [Finset.card_range] at hlt
              exact firstFreshNat_lt_of_card_lt hlt
            have hfresh_cand : fresh ∈ compCands x C :=
              List.mem_filter.mpr ⟨List.mem_append_right _ List.mem_cons_self,
                decide_eq_true hfresh_lt⟩
            rw [compHappyWithColor_fresh_eq ha_used hfresh_not]
            exact le_foldl_max_of_mem (List.mem_map.mpr ⟨fresh, hfresh_cand, rfl⟩)
        exact hcard_le.trans ha_le

/-! ### Polynomial-time computability of the cograph decider -/

private theorem computableInPolyTime_isCographBool :
    ComputableInPolyTime isCographBool encGraph encBool := by
  unfold isCographBool
  have hV := Graph.computableInPolyTime_distinctVertices
  refine ComputableInPolyTime.allWithInput hV ?_
  refine ComputableInPolyTime.allWithInput (hV.comp (ComputableInPolyTime.fst _ _)) ?_
  refine ComputableInPolyTime.allWithInput
    (hV.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))) ?_
  refine ComputableInPolyTime.allWithInput
    (hV.comp ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))) ?_
  let encQ := encPair (encPair (encPair (encPair encGraph encNat) encNat) encNat) encNat
  have hG : ComputableInPolyTime
      (fun q : (((Graph × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.1) encQ encGraph :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
  exact ComputableInPolyTime.bool_not.comp <|
    ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bool_and'
            (ComputableInPolyTime.bool_and'
              (Graph.computableInPolyTime_adjBool_comp hG
                ((ComputableInPolyTime.snd _ _).comp
                  ((ComputableInPolyTime.fst _ _).comp
                    ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))))
                ((ComputableInPolyTime.snd _ _).comp
                  ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))))
              (Graph.computableInPolyTime_adjBool_comp hG
                ((ComputableInPolyTime.snd _ _).comp
                  ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
                ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))))
            (Graph.computableInPolyTime_adjBool_comp hG
              ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
              (ComputableInPolyTime.snd _ _)))
          (ComputableInPolyTime.bool_not.comp
            (Graph.computableInPolyTime_adjBool_comp hG
              ((ComputableInPolyTime.snd _ _).comp
                ((ComputableInPolyTime.fst _ _).comp
                  ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))))
              ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))))
        (ComputableInPolyTime.bool_not.comp
          (Graph.computableInPolyTime_adjBool_comp hG
            ((ComputableInPolyTime.snd _ _).comp
              ((ComputableInPolyTime.fst _ _).comp
                ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))))
            (ComputableInPolyTime.snd _ _))))
      (ComputableInPolyTime.bool_not.comp
        (Graph.computableInPolyTime_adjBool_comp hG
          ((ComputableInPolyTime.snd _ _).comp
            ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
          (ComputableInPolyTime.snd _ _)))

private theorem computableInPolyTime_compOf :
    ComputableInPolyTime (fun p : Graph × ℕ => compOf p.1 p.2)
      (encPair encGraph encNat) (encList encNat) := by
  unfold compOf
  exact computableInPolyTime_bfsReachable.comp
    ((ComputableInPolyTime.fst _ _).prod
      (ComputableInPolyTime.cons' (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.const [])))

private theorem computableInPolyTime_compReps :
    ComputableInPolyTime compReps encGraph (encList encNat) := by
  unfold compReps
  refine ComputableInPolyTime.filterWithInput Graph.computableInPolyTime_distinctVertices ?_
  refine ComputableInPolyTime.allWithInput computableInPolyTime_compOf ?_
  exact ComputableInPolyTime.binary_le.comp
    (((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).prod
      (ComputableInPolyTime.snd _ _))

/-- `validPrecolors` is computable in polynomial time. -/
theorem computableInPolyTime_validPrecolors :
    ComputableInPolyTime validPrecolors encHappyColoringInstance encBool := by
  unfold validPrecolors
  have hV := Graph.computableInPolyTime_distinctVertices.comp computableInPolyTime_graph
  have hemp : ComputableInPolyTime
      (fun x : HappyColoringInstance => x.graph.distinctVertices.isEmpty)
      encHappyColoringInstance encBool :=
    (ComputableInPolyTime.listIsEmpty (encA := encNat) (encL := encList encNat)).comp hV
  have hpos : ComputableInPolyTime
      (fun x : HappyColoringInstance => decide (0 < x.numColors))
      encHappyColoringInstance encBool :=
    ComputableInPolyTime.binary_lt.comp
      ((ComputableInPolyTime.const 0).prod computableInPolyTime_numColors)
  have hall : ComputableInPolyTime
      (fun x : HappyColoringInstance =>
        x.graph.distinctVertices.all fun v =>
          match x.precolorAt v with
          | none => true
          | some col => decide (col < x.numColors))
      encHappyColoringInstance encBool := by
    refine ComputableInPolyTime.allWithInput hV ?_
    refine (ComputableInPolyTime.optionElimWithInput computableInPolyTime_precolorAt
      (ComputableInPolyTime.const true) ?_).of_enc_eq fun p => by
        cases p.1.precolorAt p.2 <;> rfl
    exact ComputableInPolyTime.binary_lt.comp
      ((ComputableInPolyTime.snd _ _).prod
        (computableInPolyTime_numColors.comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))))
  exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_or' hemp hpos) hall

private theorem computableInPolyTime_compCands :
    ComputableInPolyTime (fun p : HappyColoringInstance × List ℕ => compCands p.1 p.2)
      (encPair encHappyColoringInstance (encList encNat)) (encList encNat) := by
  unfold compCands
  let encP := encPair encHappyColoringInstance (encList encNat)
  have hused : ComputableInPolyTime
      (fun p : HappyColoringInstance × List ℕ => p.2.filterMap p.1.precolorAt)
      encP (encList encNat) := by
    have hflat : ComputableInPolyTime
        (fun p : HappyColoringInstance × List ℕ =>
          p.2.flatMap fun v => match p.1.precolorAt v with | none => [] | some c => [c])
        encP (encList encNat) := by
      refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.snd _ _) ?_
      have hpc : ComputableInPolyTime
          (fun q : (HappyColoringInstance × List ℕ) × ℕ => q.1.1.precolorAt q.2)
          (encPair encP encNat) (encOption encNat) :=
        computableInPolyTime_precolorAt.comp
          (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
            (ComputableInPolyTime.snd _ _))
      refine (ComputableInPolyTime.optionElimWithInput hpc (ComputableInPolyTime.const [])
        (ComputableInPolyTime.cons' (ComputableInPolyTime.snd _ _)
          (ComputableInPolyTime.const []))).of_enc_eq fun q => by
            cases q.1.1.precolorAt q.2 <;> rfl
    refine hflat.of_enc_eq fun p => congrArg (encList encNat) ?_
    induction p.2 with
    | nil => rfl
    | cons a t ih =>
      simp only [List.filterMap_cons, List.flatMap_cons]
      cases p.1.precolorAt a <;> simp [ih]
  have hfresh : ComputableInPolyTime
      (fun p : HappyColoringInstance × List ℕ => firstFreshNat (p.2.filterMap p.1.precolorAt))
      encP encNat :=
    computableInPolyTime_firstFreshNat.comp hused
  have hall : ComputableInPolyTime
      (fun p : HappyColoringInstance × List ℕ =>
        p.2.filterMap p.1.precolorAt ++ [firstFreshNat (p.2.filterMap p.1.precolorAt)])
      encP (encList encNat) :=
    ComputableInPolyTime.listAppend' hused
      (ComputableInPolyTime.cons' hfresh (ComputableInPolyTime.const []))
  refine ComputableInPolyTime.filterWithInput hall ?_
  exact ComputableInPolyTime.binary_lt.comp
    ((ComputableInPolyTime.snd _ _).prod
      (computableInPolyTime_numColors.comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))))

private theorem computableInPolyTime_compHappyWithColor :
    ComputableInPolyTime
      (fun p : (HappyColoringInstance × List ℕ) × ℕ => compHappyWithColor p.1.1 p.1.2 p.2)
      (encPair (encPair encHappyColoringInstance (encList encNat)) encNat) encUnary := by
  unfold compHappyWithColor
  let encP := encPair (encPair encHappyColoringInstance (encList encNat)) encNat
  have hC : ComputableInPolyTime
      (fun p : (HappyColoringInstance × List ℕ) × ℕ => p.1.2) encP (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  refine (ComputableInPolyTime.length_list encNat).comp
    (ComputableInPolyTime.filterWithInput hC ?_)
  refine ComputableInPolyTime.allWithInput (hC.comp (ComputableInPolyTime.fst _ _)) ?_
  let encR := encPair (encPair encP encNat) encNat
  have hx : ComputableInPolyTime
      (fun r : (((HappyColoringInstance × List ℕ) × ℕ) × ℕ) × ℕ => r.1.1.1.1)
      encR encHappyColoringInstance :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
  have ha : ComputableInPolyTime
      (fun r : (((HappyColoringInstance × List ℕ) × ℕ) × ℕ) × ℕ => r.1.1.2) encR encNat :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hv : ComputableInPolyTime
      (fun r : (((HappyColoringInstance × List ℕ) × ℕ) × ℕ) × ℕ => r.1.2) encR encNat :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hu : ComputableInPolyTime
      (fun r : (((HappyColoringInstance × List ℕ) × ℕ) × ℕ) × ℕ => r.2) encR encNat :=
    ComputableInPolyTime.snd _ _
  have hadj := Graph.computableInPolyTime_adjBool_comp
    (computableInPolyTime_graph.comp hx) hv hu
  have hcolU : ComputableInPolyTime
      (fun r : (((HappyColoringInstance × List ℕ) × ℕ) × ℕ) × ℕ =>
        (r.1.1.1.1.precolorAt r.2).getD r.1.1.2) encR encNat :=
    ComputableInPolyTime.optionGetDWithInput (computableInPolyTime_precolorAt.comp (hx.prod hu)) ha
  have hcolV : ComputableInPolyTime
      (fun r : (((HappyColoringInstance × List ℕ) × ℕ) × ℕ) × ℕ =>
        (r.1.1.1.1.precolorAt r.1.2).getD r.1.1.2) encR encNat :=
    ComputableInPolyTime.optionGetDWithInput (computableInPolyTime_precolorAt.comp (hx.prod hv)) ha
  exact ComputableInPolyTime.bool_or' (ComputableInPolyTime.bool_not.comp hadj)
    (ComputableInPolyTime.decide_eq' hcolU hcolV)

private theorem computableInPolyTime_compMax :
    ComputableInPolyTime (fun p : HappyColoringInstance × ℕ => compMax p.1 p.2)
      (encPair encHappyColoringInstance encNat) encNat := by
  unfold compMax
  let encP := encPair encHappyColoringInstance encNat
  have hx : ComputableInPolyTime (fun p : HappyColoringInstance × ℕ => p.1)
      encP encHappyColoringInstance := ComputableInPolyTime.fst _ _
  have hC : ComputableInPolyTime
      (fun p : HappyColoringInstance × ℕ => compOf p.1.graph p.2)
      encP (encList encNat) :=
    computableInPolyTime_compOf.comp
      ((computableInPolyTime_graph.comp hx).prod (ComputableInPolyTime.snd _ _))
  have hcands : ComputableInPolyTime
      (fun p : HappyColoringInstance × ℕ => compCands p.1 (compOf p.1.graph p.2))
      encP (encList encNat) :=
    computableInPolyTime_compCands.comp (hx.prod hC)
  have hvals : ComputableInPolyTime
      (fun p : HappyColoringInstance × ℕ =>
        (compCands p.1 (compOf p.1.graph p.2)).map
          (compHappyWithColor p.1 (compOf p.1.graph p.2)))
      encP (encList encUnary) := by
    refine ComputableInPolyTime.mapWithInput hcands ?_
    have harg : ComputableInPolyTime
        (fun q : (HappyColoringInstance × ℕ) × ℕ =>
          ((q.1.1, compOf q.1.1.graph q.1.2), q.2))
        (encPair encP encNat)
        (encPair (encPair encHappyColoringInstance (encList encNat)) encNat) :=
      ((hx.comp (ComputableInPolyTime.fst _ _)).prod
        (hC.comp (ComputableInPolyTime.fst _ _))).prod (ComputableInPolyTime.snd _ _)
    exact (computableInPolyTime_compHappyWithColor.comp harg).of_enc_eq fun _ => rfl
  exact ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.unary_foldl_max 0).comp hvals)

/-- **`cographMHVDecider` is computable in polynomial time.** -/
theorem computableInPolyTime_cographMHVDecider :
    ComputableInPolyTime cographMHVDecider encHappyColoringInstance encBool := by
  unfold cographMHVDecider
  have hreps : ComputableInPolyTime
      (fun x : HappyColoringInstance => compReps x.graph)
      encHappyColoringInstance (encList encNat) :=
    computableInPolyTime_compReps.comp computableInPolyTime_graph
  have hvals : ComputableInPolyTime
      (fun x : HappyColoringInstance => (compReps x.graph).map (compMax x))
      encHappyColoringInstance (encList encNat) :=
    ComputableInPolyTime.mapWithInput hreps computableInPolyTime_compMax
  have hsum : ComputableInPolyTime
      (fun x : HappyColoringInstance => ((compReps x.graph).map (compMax x)).sum)
      encHappyColoringInstance encNat :=
    ComputableInPolyTime.binary_sum.comp hvals
  have hle : ComputableInPolyTime
      (fun x : HappyColoringInstance =>
        decide (x.target ≤ ((compReps x.graph).map (compMax x)).sum))
      encHappyColoringInstance encBool :=
    ComputableInPolyTime.binary_le.comp (computableInPolyTime_target.prod hsum)
  exact ComputableInPolyTime.bool_and' computableInPolyTime_validPrecolors hle

/-- **Theorem 5 (Misra–Reddy `arXiv:1708.03853`)**: `MaxHappyVertices` on cographs is solvable in
polynomial time (`MaxHappyVerticesCograph ∈ P encHappyColoringInstance`). -/
theorem maxHappyVerticesCograph_mem_P :
    MaxHappyVerticesCograph ∈ P encHappyColoringInstance := by
  have hdec : ComputableInPolyTime maxHappyVerticesCographDecider
      encHappyColoringInstance encBool := by
    unfold maxHappyVerticesCographDecider
    exact ComputableInPolyTime.bool_and'
      (computableInPolyTime_isCographBool.comp computableInPolyTime_graph)
      computableInPolyTime_cographMHVDecider
  refine ⟨maxHappyVerticesCographDecider, hdec, fun x => ?_⟩
  unfold maxHappyVerticesCographDecider
  rw [Bool.and_eq_true, mem_maxHappyVerticesCograph_iff, isCographBool_eq_true_iff]
  exact ⟨fun ⟨hcog, hmhv⟩ => ⟨hcog, (cographMHVDecider_correct hcog).mpr hmhv⟩,
    fun ⟨hcog, hmhv⟩ => ⟨hcog, (cographMHVDecider_correct hcog).mp hmhv⟩⟩

end CographDecider

end

end Papers.arxiv_1708_03853
