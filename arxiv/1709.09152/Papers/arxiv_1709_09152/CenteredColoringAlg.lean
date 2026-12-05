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

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset

/-!
# Transitive Fraternal Augmentations and Algorithm 1 (`arXiv:1709.09152`, Section 5)

Formalizes the transitive fraternal augmentation heuristic and Algorithm 1
(`\label{alg:pcc}`, `main.tex:714-757`) of Jan Dreier, Philipp Kuinke, Ba Le Xuan, and
Peter Rossmanith, "Local Structure Theorems for Erdős–Rényi Graphs and their Algorithmic
Application" (`arXiv:1709.09152`).

## Main definitions

- `symGraph`: underlying loopless undirected simple graph of a digraph `D`.
- `lowDegreeOrient`: deterministic low-degree orientation (`main.tex:720-722`).
- `oneTFAStep`: computable 1-transitive fraternal augmentation step orienting fraternal
  edges by low-degree orientation (`main.tex:726-733`).
- `greedyColoring`: descending-degree greedy proper coloring (`main.tex:733-736`).
- `computePCenteredColoring`: computable Algorithm 1 (`\label{alg:pcc}`, `main.tex:740-757`).

## Main results

- `isCenteredColoring_of_closed_oneTFA`: any proper coloring of the underlying graph of a
  1-transitive-fraternal-closed finite digraph is a full centered (hence $p$-centered)
  coloring of every subgraph.
- `oneTFAStep_isOneTFA`: `oneTFAStep D` is a valid 1-transitive fraternal augmentation of `D`.
- `computePCenteredColoring_isPCenteredColoring`: Algorithm 1 terminates and returns a valid
  $p$-centered coloring of `G`.
-/

public section

open SimpleGraph

namespace Papers.arxiv_1709_09152

/-! ### 1. Underlying Symmetric Graph and Fixed-Point Centered Coloring Theorem -/

section FixedPointCentered

variable {V α : Type*}

/-- Underlying loopless undirected simple graph of a directed graph `D`. -/
def symGraph (D : Digraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (D.Adj u v ∨ D.Adj v u)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Computable decidability of adjacency in `symGraph D`. -/
instance instDecidableRelSymGraphAdj [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj] :
    DecidableRel (symGraph D).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ (D.Adj u v ∨ D.Adj v u)))

/-- Monotonicity of `symGraph` in the digraph order. -/
theorem symGraph_mono {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) : symGraph D₁ ≤ symGraph D₂ :=
  fun _ _ ⟨hne, hadj⟩ ↦ ⟨hne, hadj.imp (fun h1 ↦ h h1) (fun h2 ↦ h h2)⟩

private lemma exists_common_pre_of_walk {D : Digraph V}
    (htrans : ∀ x y z : V, x ≠ y → D.Adj x z → D.Adj z y → D.Adj x y)
    (hfrat : ∀ x y z : V, x ≠ y → D.Adj x z → D.Adj y z → D.Adj x y ∨ D.Adj y x)
    {S : Set V} {x y : V} (p : (symGraph D).Walk x y) (hp : ∀ v ∈ p.support, v ∈ S) :
    ∃ z ∈ S, (z = x ∨ D.Adj z x) ∧ (z = y ∨ D.Adj z y) := by
  have hpre_trans : ∀ a b c : V, (a = b ∨ D.Adj a b) → (b = c ∨ D.Adj b c) →
      (a = c ∨ D.Adj a c) := by
    intro a b c hab hbc
    rcases hab with rfl | hab
    · exact hbc
    · rcases hbc with rfl | hbc
      · exact Or.inr hab
      · by_cases hac : a = c
        · exact Or.inl hac
        · exact Or.inr (htrans a c b hac hab hbc)
  induction p with
  | nil =>
    rename_i u
    exact ⟨u, hp u (by simp), Or.inl rfl, Or.inl rfl⟩
  | @cons u v w huv p' ih =>
    have huS : u ∈ S := hp u (by simp)
    have hp' : ∀ z ∈ p'.support, z ∈ S := fun z hz ↦ hp z (by simp [hz])
    obtain ⟨z', hz'S, hz'v, hz'w⟩ := ih hp'
    rcases huv.2 with hduv | hdvu
    · rcases hz'v with rfl | hdz'v
      · exact ⟨u, huS, Or.inl rfl, hpre_trans u z' w (Or.inr hduv) hz'w⟩
      · by_cases huz' : u = z'
        · subst huz'; exact ⟨u, huS, Or.inl rfl, hz'w⟩
        · rcases hfrat u z' v huz' hduv hdz'v with hduz' | hdz'u
          · exact ⟨u, huS, Or.inl rfl, hpre_trans u z' w (Or.inr hduz') hz'w⟩
          · exact ⟨z', hz'S, Or.inr hdz'u, hz'w⟩
    · exact ⟨z', hz'S, hpre_trans z' v u hz'v (Or.inr hdvu), hz'w⟩

private lemma exists_preorder_minimal {r : V → V → Prop}
    (hrefl : ∀ x, r x x) (htrans : ∀ x y z, r x y → r y z → r x z)
    (s : Finset V) (hs : s.Nonempty) :
    ∃ v ∈ s, ∀ z ∈ s, r z v → r v z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a t hat ih =>
    by_cases ht : t.Nonempty
    · obtain ⟨v, hvt, hvmin⟩ := ih ht
      by_cases hav : r a v
      · refine ⟨a, Finset.mem_insert_self a t, fun z hz hza ↦ ?_⟩
        rcases Finset.mem_insert.mp hz with rfl | hzt
        · exact hrefl z
        · exact htrans a v z hav (hvmin z hzt (htrans z a v hza hav))
      · refine ⟨v, Finset.mem_insert_of_mem hvt, fun z hz hzv ↦ ?_⟩
        rcases Finset.mem_insert.mp hz with rfl | hzt
        · exact absurd hzv hav
        · exact hvmin z hzt hzv
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      refine ⟨a, Finset.mem_singleton_self a, fun z hz _ ↦ ?_⟩
      rw [Finset.mem_singleton.mp hz]
      exact hrefl a

/-- **Fixed-point centered coloring theorem**: if a finite digraph `D` is closed under
1-transitive fraternal augmentation (`IsOneTransitiveFraternalAugmentation D D`), then every
proper coloring `c` of `symGraph D` is a full centered coloring (and hence a $p$-centered
coloring for every `p`) of every subgraph `G ≤ symGraph D`. -/
theorem isCenteredColoring_of_closed_oneTFA [Finite V] {D : Digraph V}
    (hclosed : IsOneTransitiveFraternalAugmentation D D)
    {G : SimpleGraph V} (hGD : G ≤ symGraph D) {c : V → α}
    (hproper : ∀ u v : V, (symGraph D).Adj u v → c u ≠ c v) :
    IsCenteredColoring G c := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨_, htrans, hfrat⟩ := (isOneTransitiveFraternalAugmentation_iff D D).mp hclosed
  rw [isCenteredColoring_iff]
  intro H hH
  let pre : V → V → Prop := fun a b ↦ a = b ∨ D.Adj a b
  have hpre_refl : ∀ x, pre x x := fun _ ↦ Or.inl rfl
  have hpre_trans : ∀ x y z, pre x y → pre y z → pre x z := by
    intro x y z hxy hyz
    rcases hxy with rfl | hxy
    · exact hyz
    · rcases hyz with rfl | hyz
      · exact Or.inr hxy
      · by_cases hxz : x = z
        · exact Or.inl hxz
        · exact Or.inr (htrans x z y hxz hxy hyz)
  let s : Finset V := Finset.univ.filter (fun v ↦ v ∈ H.verts)
  have hs_ne : s.Nonempty := by
    obtain ⟨v₀, hv₀⟩ := hH.nonempty
    exact ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₀⟩⟩
  obtain ⟨v, hvs, hvmin⟩ := exists_preorder_minimal hpre_refl hpre_trans s hs_ne
  have hvH : v ∈ H.verts := (Finset.mem_filter.mp hvs).2
  refine ⟨v, hvH, fun w hwH hcw ↦ ?_⟩
  by_contra hwv
  obtain ⟨pH⟩ := hH.preconnected.coe ⟨v, hvH⟩ ⟨w, hwH⟩
  let pD : (symGraph D).Walk v w :=
    (pH.map H.hom).mapLe hGD
  have hpD_supp : ∀ x ∈ pD.support, x ∈ H.verts := by
    intro x hx
    change x ∈ ((pH.map H.hom).map (Hom.ofLE hGD)).support at hx
    rw [Walk.support_map, Walk.support_map, List.mem_map] at hx
    obtain ⟨_, hmem, rfl⟩ := hx
    rw [List.mem_map] at hmem
    obtain ⟨⟨y, hy⟩, _, rfl⟩ := hmem
    exact hy
  obtain ⟨z, hzH, hzv, hzw⟩ := exists_common_pre_of_walk htrans hfrat pD hpD_supp
  have hzs : z ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzH⟩
  have hvz : pre v z := hvmin z hzs hzv
  have hvw : pre v w := hpre_trans v z w hvz hzw
  have hDvw : D.Adj v w := hvw.resolve_left (Ne.symm hwv)
  have hadjD : (symGraph D).Adj v w := ⟨Ne.symm hwv, Or.inl hDvw⟩
  exact hproper v w hadjD hcw.symm

end FixedPointCentered

/-! ### 2. Computable Algorithm 1 (`\label{alg:pcc}`) -/

section AlgorithmOne

variable {n : ℕ}

/-- Low-degree orientation of a finite simple graph `G` (`main.tex:720-722`): each edge
`G.Adj u v` is oriented from `u` to `v` when `G.degree u > G.degree v`, breaking ties
deterministically by `u.val > v.val`. -/
def lowDegreeOrient (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Digraph (Fin n) where
  Adj u v := G.Adj u v ∧ (G.degree u > G.degree v ∨ (G.degree u = G.degree v ∧ u.val > v.val))

/-- Decidability of adjacency in `lowDegreeOrient G`. -/
instance instDecidableRelLowDegreeOrientAdj (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    DecidableRel (lowDegreeOrient G).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (G.Adj u v ∧
    (G.degree u > G.degree v ∨ (G.degree u = G.degree v ∧ u.val > v.val))))

/-- Every edge of `G` appears in the underlying undirected graph of `lowDegreeOrient G`. -/
theorem le_symGraph_lowDegreeOrient (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    G ≤ symGraph (lowDegreeOrient G) := by
  intro u v huv
  refine ⟨huv.ne, ?_⟩
  rcases lt_trichotomy (G.degree u) (G.degree v) with hlt | heq | hgt
  · exact Or.inr ⟨huv.symm, Or.inl hlt⟩
  · rcases lt_trichotomy u.val v.val with hult | hueq | hugt
    · exact Or.inr ⟨huv.symm, Or.inr ⟨heq.symm, hult⟩⟩
    · exact absurd (Fin.ext hueq) huv.ne
    · exact Or.inl ⟨huv, Or.inr ⟨heq, hugt⟩⟩
  · exact Or.inl ⟨huv, Or.inl hgt⟩

/-- The undirected graph of missing fraternal edges of `D` (`main.tex:728-729`). -/
def fraternalGraph (D : Digraph (Fin n)) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ ¬ D.Adj x y ∧ ¬ D.Adj y x ∧ ∃ z : Fin n, D.Adj x z ∧ D.Adj y z
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2.1, h.2.1, let ⟨z, h1, h2⟩ := h.2.2.2; ⟨z, h2, h1⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidability of adjacency in `fraternalGraph D`. -/
instance instDecidableRelFraternalGraphAdj (D : Digraph (Fin n)) [DecidableRel D.Adj] :
    DecidableRel (fraternalGraph D).Adj :=
  fun x y ↦ inferInstanceAs (Decidable
    (x ≠ y ∧ ¬ D.Adj x y ∧ ¬ D.Adj y x ∧ ∃ z : Fin n, D.Adj x z ∧ D.Adj y z))

/-- One computable 1-transitive fraternal augmentation step (`main.tex:726-733`, `\label{alg:pcc}`):
retains all arcs of `D`, adds all transitive arcs `x → y` (`x ≠ y`, `∃ z, x → z → y`), and
adds all fraternal arcs oriented by `lowDegreeOrient (fraternalGraph D)`. -/
def oneTFAStep (D : Digraph (Fin n)) [DecidableRel D.Adj] : Digraph (Fin n) where
  Adj x y :=
    D.Adj x y ∨
      (x ≠ y ∧ ∃ z : Fin n, D.Adj x z ∧ D.Adj z y) ∨
      (lowDegreeOrient (fraternalGraph D)).Adj x y

/-- Decidability of adjacency in `oneTFAStep D`. -/
instance instDecidableRelOneTFAStepAdj (D : Digraph (Fin n)) [DecidableRel D.Adj] :
    DecidableRel (oneTFAStep D).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (D.Adj x y ∨
    (x ≠ y ∧ ∃ z : Fin n, D.Adj x z ∧ D.Adj z y) ∨
    (lowDegreeOrient (fraternalGraph D)).Adj x y))

/-- `oneTFAStep D` is a valid 1-transitive fraternal augmentation of `D`. -/
theorem oneTFAStep_isOneTFA (D : Digraph (Fin n)) [DecidableRel D.Adj] :
    IsOneTransitiveFraternalAugmentation D (oneTFAStep D) := by
  rw [isOneTransitiveFraternalAugmentation_iff]
  refine ⟨fun _ _ h ↦ Or.inl h, fun x y z hxy hxz hzy ↦ Or.inr (Or.inl ⟨hxy, z, hxz, hzy⟩), ?_⟩
  intro x y z hxy hxz hyz
  by_cases h1 : D.Adj x y
  · exact Or.inl (Or.inl h1)
  · by_cases h2 : D.Adj y x
    · exact Or.inr (Or.inl h2)
    · have hf : (fraternalGraph D).Adj x y := ⟨hxy, h1, h2, z, hxz, hyz⟩
      rcases (le_symGraph_lowDegreeOrient (fraternalGraph D) hf).2 with hox | hoy
      · exact Or.inl (Or.inr (Or.inr hox))
      · exact Or.inr (Or.inr (Or.inr hoy))

/-- Least natural number color not used by any already-colored neighbor of `v`. -/
private def smallestFreeColor (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (assigned : List (Fin n × ℕ)) (v : Fin n) : ℕ :=
  let used : List ℕ := (assigned.filter (fun p ↦ decide (G.Adj v p.1))).map Prod.snd
  let rec go : ℕ → ℕ → ℕ
    | 0, c => c
    | fuel + 1, c => if c ∈ used then go fuel (c + 1) else c
  go (used.length + 1) 0

private lemma smallestFreeColor_go_not_mem (used : List ℕ) :
    ∀ (fuel c : ℕ), used.length < fuel + (Finset.range c |>.filter (· ∈ used)).card →
      smallestFreeColor.go used fuel c ∉ used := by
  intro fuel
  induction fuel with
  | zero =>
    intro c hc
    exfalso
    have hle : (Finset.range c |>.filter (· ∈ used)).card ≤ used.length := by
      calc (Finset.range c |>.filter (· ∈ used)).card
          ≤ used.toFinset.card :=
            Finset.card_le_card (fun x hx ↦ List.mem_toFinset.mpr (Finset.mem_filter.mp hx).2)
        _ ≤ used.length := List.toFinset_card_le used
    omega
  | succ fuel ih =>
    intro c hc
    dsimp only [smallestFreeColor.go]
    split_ifs with hmem
    · apply ih (c + 1)
      have hcard : (Finset.range (c + 1) |>.filter (· ∈ used)).card =
          (Finset.range c |>.filter (· ∈ used)).card + 1 := by
        rw [Finset.range_add_one, Finset.filter_insert, ite_eq_left hmem,
          Finset.card_insert_of_notMem]
        simp
      omega
    · exact hmem

private lemma smallestFreeColor_not_mem (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (assigned : List (Fin n × ℕ)) (v : Fin n) :
    ∀ p ∈ assigned, G.Adj v p.1 → smallestFreeColor G assigned v ≠ p.2 := by
  intro p hp hadj heq
  have hmem : p.2 ∈ (assigned.filter (fun q ↦ decide (G.Adj v q.1))).map Prod.snd :=
    List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, by simp [hadj]⟩, rfl⟩
  have hnot := smallestFreeColor_go_not_mem
    ((assigned.filter (fun q ↦ decide (G.Adj v q.1))).map Prod.snd)
    (((assigned.filter (fun q ↦ decide (G.Adj v q.1))).map Prod.snd).length + 1) 0 (by simp)
  change smallestFreeColor.go _ _ _ = p.2 at heq
  exact hnot (heq ▸ hmem)

/-- Greedy vertex coloring assigning colors along a vertex ordering `order`. -/
private def greedyAssign (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    List (Fin n) → List (Fin n × ℕ) → List (Fin n × ℕ)
  | [], acc => acc
  | v :: vs, acc => greedyAssign G vs ((v, smallestFreeColor G acc v) :: acc)

/-- Descending-degree greedy proper coloring of `G` (`main.tex:733-736`). -/
def greedyColoring (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Fin n → ℕ :=
  let order : List (Fin n) :=
    (List.finRange n).mergeSort (fun u v ↦ decide (G.degree v ≤ G.degree u))
  let table : List (Fin n × ℕ) := greedyAssign G order []
  fun v ↦ match table.find? (fun p ↦ decide (p.1 = v)) with
    | some p => p.2
    | none => 0

private lemma greedyAssign_invariant (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∀ (vs : List (Fin n)) (acc : List (Fin n × ℕ)),
      vs.Nodup →
      (∀ v ∈ vs, ∀ p ∈ acc, p.1 ≠ v) →
      (∀ p ∈ acc, ∀ q ∈ acc, G.Adj p.1 q.1 → p.2 ≠ q.2) →
      (acc.map Prod.fst).Nodup →
      (∀ p ∈ greedyAssign G vs acc, ∀ q ∈ greedyAssign G vs acc, G.Adj p.1 q.1 → p.2 ≠ q.2) ∧
      ((greedyAssign G vs acc).map Prod.fst).Nodup ∧
      (∀ v ∈ vs, ∃ c, (v, c) ∈ greedyAssign G vs acc) ∧
      (∀ p ∈ acc, p ∈ greedyAssign G vs acc) := by
  intro vs
  induction vs with
  | nil =>
    intro acc _ _ hprop hnod
    exact ⟨hprop, hnod, fun _ h ↦ by simp at h, fun _ h ↦ h⟩
  | cons v vs ih =>
    intro acc hnd hdisj hprop hnod
    rw [List.nodup_cons] at hnd
    let c := smallestFreeColor G acc v
    have hdisj' : ∀ w ∈ vs, ∀ p ∈ ((v, c) :: acc), p.1 ≠ w := by
      intro w hw p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · intro heq; exact hnd.1 (by rw [show v = w from heq]; exact hw)
      · exact hdisj w (List.mem_cons_of_mem v hw) p hp'
    have hprop' : ∀ p ∈ ((v, c) :: acc), ∀ q ∈ ((v, c) :: acc), G.Adj p.1 q.1 → p.2 ≠ q.2 := by
      intro p hp q hq hadj
      rcases List.mem_cons.mp hp with rfl | hp' <;> rcases List.mem_cons.mp hq with rfl | hq'
      · exact absurd hadj (G.loopless.irrefl _)
      · exact smallestFreeColor_not_mem G acc v q hq' hadj
      · exact (smallestFreeColor_not_mem G acc v p hp' hadj.symm).symm
      · exact hprop p hp' q hq' hadj
    have hnod' : (((v, c) :: acc).map Prod.fst).Nodup := by
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, hnod⟩
      intro hmem
      obtain ⟨p, hp, hpv⟩ := List.mem_map.mp hmem
      exact hdisj v (List.mem_cons_self ..) p hp hpv
    obtain ⟨h1, h2, h3, h4⟩ := ih ((v, c) :: acc) hnd.2 hdisj' hprop' hnod'
    refine ⟨h1, h2, ?_, fun p hp ↦ h4 p (List.mem_cons_of_mem _ hp)⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact ⟨c, h4 (w, c) (List.mem_cons_self ..)⟩
    · exact h3 w hw'

/-- `greedyColoring G` is always a proper coloring of `G`. -/
theorem greedyColoring_proper (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∀ u v : Fin n, G.Adj u v → greedyColoring G u ≠ greedyColoring G v := by
  let order : List (Fin n) :=
    (List.finRange n).mergeSort (fun u v ↦ decide (G.degree v ≤ G.degree u))
  have hperm : order.Perm (List.finRange n) := List.mergeSort_perm _ _
  have hnd : order.Nodup := hperm.nodup_iff.mpr (List.nodup_finRange n)
  let table := greedyAssign G order []
  obtain ⟨hprop, hnod, hmem, _⟩ := greedyAssign_invariant G order [] hnd
    (fun _ _ _ h ↦ by simp at h) (fun _ h ↦ by simp at h) List.nodup_nil
  have hlookup : ∀ x : Fin n, (x, greedyColoring G x) ∈ table := by
    intro x
    have hx_ord : x ∈ order := hperm.mem_iff.mpr (List.mem_finRange x)
    obtain ⟨c, hc⟩ := hmem x hx_ord
    have hfind : ∃ p, table.find? (fun p ↦ decide (p.1 = x)) = some p := by
      rw [← Option.isSome_iff_exists, List.find?_isSome]
      exact ⟨(x, c), hc, by simp⟩
    obtain ⟨p, hp⟩ := hfind
    have hp_mem : p ∈ table := List.mem_of_find?_eq_some hp
    have hp1 : p.1 = x := by
      have := List.find?_some hp
      simpa using this
    have hval : greedyColoring G x = p.2 := by
      dsimp only [greedyColoring]
      change (match table.find? (fun p ↦ decide (p.1 = x)) with | some p => p.2 | none => 0) = p.2
      rw [hp]
    rw [hval, ← hp1]
    exact hp_mem
  intro u v huv
  exact hprop (u, greedyColoring G u) (hlookup u) (v, greedyColoring G v) (hlookup v) huv

/-- Computable reachability check on a finset `S : Finset (Fin n)` via `|S|`-step BFS. -/
private def reachInFinset (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (v₀ : Fin n) : Finset (Fin n) :=
  let step (R : Finset (Fin n)) : Finset (Fin n) :=
    R ∪ S.filter (fun w ↦ ∃ u ∈ R, G.Adj u w)
  Nat.iterate step S.card {v₀}

private lemma reachInFinset_subset (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {S : Finset (Fin n)} {v₀ : Fin n} (hv₀ : v₀ ∈ S) :
    ∀ k : ℕ, Nat.iterate (fun R ↦ R ∪ S.filter (fun w ↦ ∃ u ∈ R, G.Adj u w)) k {v₀} ⊆ S := by
  intro k
  induction k with
  | zero => exact Finset.singleton_subset_iff.mpr hv₀
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact Finset.union_subset ih (Finset.filter_subset _ _)

private lemma reachInFinset_mono (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (v₀ : Fin n) :
    ∀ k : ℕ,
      Nat.iterate (fun R ↦ R ∪ S.filter (fun w ↦ ∃ u ∈ R, G.Adj u w)) k {v₀} ⊆
      Nat.iterate (fun R ↦ R ∪ S.filter (fun w ↦ ∃ u ∈ R, G.Adj u w)) (k + 1) {v₀} := by
  intro k
  rw [Function.iterate_succ_apply']
  exact Finset.subset_union_left

private lemma reachInFinset_iter_mono (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (v₀ : Fin n) {a b : ℕ} (hab : a ≤ b) :
    Nat.iterate (fun R ↦ R ∪ S.filter (fun w ↦ ∃ u ∈ R, G.Adj u w)) a {v₀} ⊆
      Nat.iterate (fun R ↦ R ∪ S.filter (fun w ↦ ∃ u ∈ R, G.Adj u w)) b {v₀} := by
  induction hab with
  | refl => exact Finset.Subset.rfl
  | @step m _ ih => exact ih.trans (reachInFinset_mono G S v₀ m)

private lemma mem_reachInFinset_iff (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {S : Finset (Fin n)} {v₀ w : Fin n} (hv₀ : v₀ ∈ S) (hw : w ∈ S) :
    w ∈ reachInFinset G S v₀ ↔ (G.induce (S : Set (Fin n))).Reachable ⟨v₀, hv₀⟩ ⟨w, hw⟩ := by
  let step (R : Finset (Fin n)) : Finset (Fin n) :=
    R ∪ S.filter (fun y ↦ ∃ u ∈ R, G.Adj u y)
  have hsound : ∀ k : ℕ, ∀ x ∈ Nat.iterate step k {v₀},
      ∃ hx : x ∈ S, (G.induce (S : Set (Fin n))).Reachable ⟨v₀, hv₀⟩ ⟨x, hx⟩ := by
    intro k
    induction k with
    | zero =>
      intro x hx
      rw [Function.iterate_zero_apply, Finset.mem_singleton] at hx
      subst hx; exact ⟨hv₀, Reachable.refl _⟩
    | succ k ih =>
      intro x hx
      rw [Function.iterate_succ_apply'] at hx
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · exact ih x hx1
      · obtain ⟨hxS, u, hu, hux⟩ := Finset.mem_filter.mp hx2
        obtain ⟨huS, hreach⟩ := ih u hu
        exact ⟨hxS, hreach.trans (Adj.reachable hux)⟩
  have hstep_walk : ∀ {a b : (S : Set (Fin n))} (p : (G.induce (S : Set (Fin n))).Walk a b)
      (k : ℕ), a.1 ∈ Nat.iterate step k {v₀} → b.1 ∈ Nat.iterate step (k + p.length) {v₀} := by
    intro a b p
    induction p with
    | nil => intro k hk; simpa using hk
    | @cons a c b hac p' ih =>
      intro k hk
      have hc : c.1 ∈ Nat.iterate step (k + 1) {v₀} := by
        rw [Function.iterate_succ_apply']
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨c.2, a.1, hk, hac⟩)
      have hres := ih (k + 1) hc
      simpa [Walk.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres
  constructor
  · intro hmem
    obtain ⟨_, hreach⟩ := hsound S.card w hmem
    exact hreach
  · intro hreach
    obtain ⟨p⟩ := hreach
    have hp := p.toPath
    have hlen : hp.1.length ≤ S.card := by
      have hnod := hp.2.support_nodup
      have hsub : hp.1.support.toFinset ⊆ (Finset.univ : Finset (S : Set (Fin n))) :=
        Finset.subset_univ _
      have hcard : hp.1.support.length ≤ S.card := by
        calc hp.1.support.length
            = hp.1.support.toFinset.card := (List.toFinset_card_of_nodup hnod).symm
          _ ≤ (Finset.univ : Finset (S : Set (Fin n))).card := Finset.card_le_card hsub
          _ = S.card := by simp
      rw [Walk.length_support] at hcard
      omega
    have hmem0 : v₀ ∈ Nat.iterate step 0 {v₀} := by simp
    have hmem_len : w ∈ Nat.iterate step (0 + hp.1.length) {v₀} := hstep_walk hp.1 0 hmem0
    rw [Nat.zero_add] at hmem_len
    exact reachInFinset_iter_mono G S v₀ hlen hmem_len

/-- Computable decision procedure for `IsPCenteredColoring G p c` on `Fin n`. -/
def isPCenteredColoringBool (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (p : ℕ) (c : Fin n → ℕ) : Bool :=
  decide (∀ S : Finset (Fin n), ∀ hS : S.Nonempty,
    reachInFinset G S (S.min' hS) = S → (S.image c).card ≤ p →
      ∃ v ∈ S, ∀ w ∈ S, c w = c v → w = v)

/-- Exact soundness and completeness of `isPCenteredColoringBool`. -/
theorem isPCenteredColoringBool_eq_true_iff (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (p : ℕ) (c : Fin n → ℕ) :
    isPCenteredColoringBool G p c = true ↔ IsPCenteredColoring G p c := by
  classical
  have hconn_iff : ∀ (S : Finset (Fin n)) (hS : S.Nonempty),
      reachInFinset G S (S.min' hS) = S ↔ (G.induce (S : Set (Fin n))).Connected := by
    intro S hS
    have hv₀ : S.min' hS ∈ S := Finset.min'_mem S hS
    constructor
    · intro heq
      have hne : Nonempty (S : Set (Fin n)) := ⟨⟨S.min' hS, hv₀⟩⟩
      refine ⟨fun x y ↦ ?_⟩
      have hxS : x.1 ∈ reachInFinset G S (S.min' hS) := by rw [heq]; exact x.2
      have hyS : y.1 ∈ reachInFinset G S (S.min' hS) := by rw [heq]; exact y.2
      have hx := (mem_reachInFinset_iff G hv₀ x.2).mp hxS
      have hy := (mem_reachInFinset_iff G hv₀ y.2).mp hyS
      exact hx.symm.trans hy
    · intro hconn
      apply Finset.Subset.antisymm (reachInFinset_subset G hv₀ S.card)
      intro w hw
      exact (mem_reachInFinset_iff G hv₀ hw).mpr (hconn ⟨S.min' hS, hv₀⟩ ⟨w, hw⟩)
  rw [isPCenteredColoringBool, decide_eq_true_eq, isPCenteredColoring_iff]
  constructor
  · intro hall H hH
    let S : Finset (Fin n) := Finset.univ.filter (fun v ↦ v ∈ H.verts)
    have hS_coe : (S : Set (Fin n)) = H.verts := by ext v; simp [S]
    have hS_ne : S.Nonempty := by
      obtain ⟨v, hv⟩ := hH.nonempty
      exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
    have hconn_ind : (G.induce (S : Set (Fin n))).Connected := by
      have hne : Nonempty (S : Set (Fin n)) := ⟨⟨hS_ne.choose, hS_ne.choose_spec⟩⟩
      refine ⟨fun x y ↦ ?_⟩
      have hx : x.1 ∈ H.verts := hS_coe ▸ x.2
      have hy : y.1 ∈ H.verts := hS_coe ▸ y.2
      let hom : H.coe →g G.induce (S : Set (Fin n)) :=
        { toFun := fun z ↦ ⟨z.1, hS_coe.symm ▸ z.2⟩
          map_rel' := fun hadj ↦ H.adj_sub hadj }
      exact (hH.preconnected.coe ⟨x.1, hx⟩ ⟨y.1, hy⟩).map hom
    have hreach : reachInFinset G S (S.min' hS_ne) = S := (hconn_iff S hS_ne).mpr hconn_ind
    by_cases hcard : (S.image c).card ≤ p
    · left
      obtain ⟨v, hvS, huniq⟩ := hall S hS_ne hreach hcard
      refine ⟨v, hS_coe ▸ (Finset.mem_coe.mpr hvS), fun w hw hcw ↦ ?_⟩
      exact huniq w (Finset.mem_coe.mp (hS_coe.symm ▸ hw)) hcw
    · right
      have himg : (c '' H.verts).encard = ((S.image c).card : ℕ∞) := by
        rw [← hS_coe, ← Finset.coe_image, Set.encard_coe_eq_coe_finsetCard]
      rw [himg]
      exact_mod_cast lt_of_not_ge hcard
  · intro hpc S hS hreach hcard
    have hconn : (G.induce (S : Set (Fin n))).Connected := (hconn_iff S hS).mp hreach
    let H : G.Subgraph := Subgraph.induce ⊤ (S : Set (Fin n))
    have hH_conn : H.Connected := by
      rw [Subgraph.connected_iff]
      refine ⟨?_, by obtain ⟨v, hv⟩ := hS; exact ⟨v, hv⟩⟩
      rw [Subgraph.preconnected_iff]
      intro u v
      let hom : G.induce (S : Set (Fin n)) →g H.coe :=
        { toFun := fun z ↦ ⟨z.1, z.2⟩
          map_rel' := fun {a b} hadj ↦ ⟨a.2, b.2, hadj⟩ }
      exact (hconn ⟨u.1, u.2⟩ ⟨v.1, v.2⟩).map hom
    rcases hpc H hH_conn with ⟨v, hv, huniq⟩ | hgt
    · exact ⟨v, hv, fun w hw hcw ↦ huniq w hw hcw⟩
    · exfalso
      have himg : (c '' H.verts).encard = ((S.image c).card : ℕ∞) := by
        change (c '' (S : Set (Fin n))).encard = _
        rw [← Finset.coe_image, Set.encard_coe_eq_coe_finsetCard]
      rw [himg] at hgt
      exact not_lt_of_ge (Nat.cast_le.mpr hcard) hgt

private def arcCount (D : Digraph (Fin n)) [DecidableRel D.Adj] : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n ↦ D.Adj p.1 p.2).card

private lemma arcCount_le (D : Digraph (Fin n)) [DecidableRel D.Adj] : arcCount D ≤ n * n := by
  calc arcCount D ≤ (Finset.univ : Finset (Fin n × Fin n)).card := Finset.card_filter_le _ _
    _ = n * n := by simp

private lemma arcCount_lt_of_ne_step (D : Digraph (Fin n)) [DecidableRel D.Adj]
    (hne : oneTFAStep D ≠ D) :
    arcCount D < arcCount (oneTFAStep D) := by
  have hle : D ≤ oneTFAStep D :=
    ((isOneTransitiveFraternalAugmentation_iff D (oneTFAStep D)).mp (oneTFAStep_isOneTFA D)).1
  refine Finset.card_lt_card ⟨fun p hp ↦ ?_, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hle hp
  · intro hsub
    apply hne
    ext u v
    constructor
    · intro h
      have hmem := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ (u, v), h⟩)
      exact (Finset.mem_filter.mp hmem).2
    · exact fun h ↦ hle h

/-- Computable loop for Algorithm 1 (`\label{alg:pcc}`, `main.tex:740-757`). -/
private def computePCenteredLoop (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (p : ℕ) : ℕ → (D : Digraph (Fin n)) → [DecidableRel D.Adj] → (Fin n → ℕ)
  | 0, D, _ => greedyColoring (symGraph D)
  | fuel + 1, D, _ =>
    let c := greedyColoring (symGraph D)
    if isPCenteredColoringBool G p c then c
    else computePCenteredLoop G p fuel (oneTFAStep D)

private lemma computePCenteredLoop_sound (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (p : ℕ) :
    ∀ (fuel : ℕ) (D : Digraph (Fin n)) [DecidableRel D.Adj],
      G ≤ symGraph D → n * n - arcCount D ≤ fuel →
      IsPCenteredColoring G p (computePCenteredLoop G p fuel D) := by
  intro fuel
  induction fuel with
  | zero =>
    intro D _ hGD hfuel
    have hmax : arcCount D = n * n := by
      have := arcCount_le D
      omega
    have hfixed : oneTFAStep D = D := by
      by_contra hne
      have hlt := arcCount_lt_of_ne_step D hne
      have hle := arcCount_le (oneTFAStep D)
      omega
    have hclosed : IsOneTransitiveFraternalAugmentation D D := by
      have h := oneTFAStep_isOneTFA D
      rwa [hfixed] at h
    exact (isCenteredColoring_of_closed_oneTFA hclosed hGD
      (greedyColoring_proper (symGraph D))).isPCenteredColoring p
  | succ fuel ih =>
    intro D _ hGD hfuel
    dsimp only [computePCenteredLoop]
    split_ifs with hok
    · exact (isPCenteredColoringBool_eq_true_iff G p _).mp hok
    · by_cases hfixed : oneTFAStep D = D
      · exfalso
        have hclosed : IsOneTransitiveFraternalAugmentation D D := by
          have h := oneTFAStep_isOneTFA D
          rwa [hfixed] at h
        have hpc := (isCenteredColoring_of_closed_oneTFA hclosed hGD
          (greedyColoring_proper (symGraph D))).isPCenteredColoring p
        exact hok ((isPCenteredColoringBool_eq_true_iff G p _).mpr hpc)
      · have hlt := arcCount_lt_of_ne_step D hfixed
        have hstep_le : D ≤ oneTFAStep D :=
          ((isOneTransitiveFraternalAugmentation_iff D (oneTFAStep D)).mp
            (oneTFAStep_isOneTFA D)).1
        have hGD' : G ≤ symGraph (oneTFAStep D) := hGD.trans (symGraph_mono hstep_le)
        exact ih (oneTFAStep D) hGD' (by omega)

/-- **Algorithm 1 (`\label{alg:pcc}`, `main.tex:740-757`)**: computes a $p$-centered coloring
of a finite simple graph `G` by starting from `lowDegreeOrient G` and iteratively applying
1-transitive fraternal augmentations until the descending-degree greedy coloring of the
underlying undirected graph is $p$-centered. -/
def computePCenteredColoring (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (p : ℕ) :
    Fin n → ℕ :=
  computePCenteredLoop G p (n * n + 1) (lowDegreeOrient G)

/-- **Soundness and termination of Algorithm 1 (`\label{alg:pcc}`, `main.tex:740-757`)**:
for every finite simple graph `G` on `Fin n` and every `p : ℕ`, `computePCenteredColoring G p`
terminates and returns a valid $p$-centered coloring of `G`. -/
theorem computePCenteredColoring_isPCenteredColoring (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (p : ℕ) :
    IsPCenteredColoring G p (computePCenteredColoring G p) :=
  computePCenteredLoop_sound G p (n * n + 1) (lowDegreeOrient G)
    (le_symGraph_lowDegreeOrient G) (by omega)

end AlgorithmOne

end Papers.arxiv_1709_09152
