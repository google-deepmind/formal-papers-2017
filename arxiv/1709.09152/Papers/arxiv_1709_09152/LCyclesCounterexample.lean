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

public import Papers.arxiv_1709_09152.LocalStructure

import Papers.arxiv_1709_09152.FiniteBernoulli
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Disproof of the Literal Lemma 3 Bound (`arXiv:1709.09152`, `main.tex:444-474`)

Proves a constructive Paley–Zygmund counterexample showing that the literal upper bound
`f(r, m) * d(n) ^ (2 * r) * (d(n) ^ (2 * r + 1) / n) ^ m` stated in Lemma 3 (`\label{lem:lcycles}`,
`main.tex:444-474`) fails at `r = 1, m = 1` under the standing assumptions (`d(n) = log n`,
satisfying `IsSubpolynomial d` and `2 ≤ d(n) ≤ n` eventually), for every function `f` independent
of `n`, under both exact equality `|E| = |V| + 1` and inequality `|E| ≥ |V| + 1`.

The discrepancy arises at `main.tex:460-462`, where the BFS path vertex count omits the root vertex
(`2r(m+1) + 1` vertices rather than `2r(m+1)`). A butterfly graph centered at `v` has `5` vertices
and `6` edges (`|V| = 2·1·2 + 1`), occurring in `G(n, d(n)/n)` with probability `Ω(d(n)^6 / n)`,
exceeding `f(1, 1) * d(n)^5 / n` as `d(n) → ∞`. See `LocalStructure.lemma_lcycles` for the sharp
repaired bound (`d(n)^{2r+1} * (d(n)^{2r+1} / n)^m`) and
`LocalStructure.thm_locally_bounded_treewidth_aas` showing that Theorem 2 holds unchanged.

## Main results

- `log_isSubpolynomial_and_valid`: verifies that `d(n) = log n` satisfies all standing
  assumptions (`IsSubpolynomial d` and eventually `2 ≤ d(n) ≤ n`).
- `lemma_lcycles_literal_eq_counterexample`: refutation of the literal Lemma 3 bound for
  `|E(G[N_1(v)])| = |V(G[N_1(v)])| + 1`.
- `lemma_lcycles_literal_counterexample`: refutation of the literal Lemma 3 bound for
  `|E(G[N_1(v)])| ≥ |V(G[N_1(v)])| + 1`.
-/

public section

open Filter MeasureTheory SimpleGraph

namespace Papers.arxiv_1709_09152

section ButterflyCounterexample

/-- The 6 edges of a butterfly graph on `Fin 5` centered at `0` (triangles `0-1-2` and `0-3-4`). -/
private def butterflyFin5 : Finset (Sym2 (Fin 5)) :=
  {s(0, 1), s(0, 2), s(1, 2), s(0, 3), s(0, 4), s(3, 4)}

private lemma butterflyFin5_card : butterflyFin5.card = 6 := by decide

private lemma butterflyFin5_not_isDiag : ∀ e ∈ butterflyFin5, ¬ e.IsDiag := by decide

/-- Key overlap property of the butterfly graph: every proper vertex subset `S ⊂ Fin 5`
induces at most `|S|` edges of the butterfly. -/
private lemma butterflyFin5_proper_subset_edges_le :
    ∀ S : Finset (Fin 5), S ≠ Finset.univ →
      (butterflyFin5.filter fun e ↦ ∀ i ∈ e, i ∈ S).card ≤ S.card := by
  decide

private lemma map_butterfly_not_isDiag {n : ℕ} (t : Fin 5 ↪ Fin n) {e : Sym2 (Fin 5)}
    (he : e ∈ butterflyFin5) : ¬ (Sym2.map t e).IsDiag := by
  have hnd := butterflyFin5_not_isDiag e he
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp hnd
    change ¬ (s(t a, t b)).IsDiag
    exact Sym2.mk_isDiag_iff.not.mpr fun h ↦ hab (t.injective h)

/-- The 6 non-diagonal edges of the butterfly embedded along `t : Fin 5 ↪ Fin n`. -/
private def butterflyEdges {n : ℕ} (t : Fin 5 ↪ Fin n) :
    Finset {e : Sym2 (Fin n) // ¬ e.IsDiag} :=
  butterflyFin5.attach.image fun e ↦ ⟨Sym2.map t e.1, map_butterfly_not_isDiag t e.2⟩

private lemma butterflyEdges_card {n : ℕ} (t : Fin 5 ↪ Fin n) :
    (butterflyEdges t).card = 6 := by
  have hinj : Function.Injective (fun e : {e : Sym2 (Fin 5) // e ∈ butterflyFin5} ↦
      (⟨Sym2.map t e.1, map_butterfly_not_isDiag t e.2⟩ :
        {e : Sym2 (Fin n) // ¬ e.IsDiag})) := by
    intro e₁ e₂ h
    exact Subtype.ext (Sym2.map.injective t.injective (congrArg Subtype.val h))
  rw [butterflyEdges, Finset.card_image_of_injective _ hinj, Finset.card_attach, butterflyFin5_card]

private lemma mem_butterflyEdges_iff {n : ℕ} (t : Fin 5 ↪ Fin n)
    (g : {e : Sym2 (Fin n) // ¬ e.IsDiag}) :
    g ∈ butterflyEdges t ↔ ∃ e ∈ butterflyFin5, Sym2.map t e = g.1 := by
  simp only [butterflyEdges, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨e, he, h⟩; exact ⟨e, he, congrArg Subtype.val h⟩
  · rintro ⟨e, he, h⟩; exact ⟨e, he, Subtype.ext h⟩

/-- A butterfly embedding `t : Fin 5 ↪ Fin n` in `G`. -/
private def IsButterflyTuple {n : ℕ} (t : Fin 5 ↪ Fin n) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ e ∈ butterflyEdges t, e.1 ∈ G.edgeSet

/-- A clean butterfly embedding `t` centered at `t 0` whose open neighborhood `N(t 0)` contains
no edges other than `{t 1, t 2}` and `{t 3, t 4}`. -/
private def IsCleanButterflyTuple {n : ℕ} (t : Fin 5 ↪ Fin n) (G : SimpleGraph (Fin n)) : Prop :=
  IsButterflyTuple t G ∧
    ∀ x y : Fin n, G.Adj (t 0) x → G.Adj (t 0) y → G.Adj x y →
      s(x, y) = s(t 1, t 2) ∨ s(x, y) = s(t 3, t 4)

private lemma clean_butterfly_gives_exact_excess {n : ℕ} {t : Fin 5 ↪ Fin n}
    {G : SimpleGraph (Fin n)} (hclean : IsCleanButterflyTuple t G) :
    neighborhoodEdgeCard G (t 0) 1 = (G.closedBallFinset (t 0) 1).card + 1 := by
  classical
  obtain ⟨hbut, hnoextra⟩ := hclean
  have hedge : ∀ a b : Fin 5, s(a, b) ∈ butterflyFin5 → G.Adj (t a) (t b) := by
    intro a b hab
    have hnd := butterflyFin5_not_isDiag _ hab
    have hne : t a ≠ t b := fun h ↦ Sym2.mk_isDiag_iff.not.mp hnd (t.injective h)
    have hmem : ⟨s(t a, t b), Sym2.mk_isDiag_iff.not.mpr hne⟩ ∈ butterflyEdges t :=
      (mem_butterflyEdges_iff t _).mpr ⟨s(a, b), hab, rfl⟩
    exact hbut _ hmem
  have h01 : G.Adj (t 0) (t 1) := hedge 0 1 (by decide)
  have h02 : G.Adj (t 0) (t 2) := hedge 0 2 (by decide)
  have h12 : G.Adj (t 1) (t 2) := hedge 1 2 (by decide)
  have h03 : G.Adj (t 0) (t 3) := hedge 0 3 (by decide)
  have h04 : G.Adj (t 0) (t 4) := hedge 0 4 (by decide)
  have h34 : G.Adj (t 3) (t 4) := hedge 3 4 (by decide)
  have hball : G.closedBallFinset (t 0) 1 = insert (t 0) (G.neighborFinset (t 0)) :=
    SimpleGraph.closedBallFinset_one_eq_insert_neighborFinset G (t 0)
  have hvcard : (G.closedBallFinset (t 0) 1).card = (G.neighborFinset (t 0)).card + 1 := by
    rw [hball, Finset.card_insert_of_notMem (by simp)]
  rw [hvcard, neighborhoodEdgeCard_eq, induced_edgeSet_ncard_eq_filter]
  let starE : Finset {e : Sym2 (Fin n) // ¬ e.IsDiag} :=
    (G.neighborFinset (t 0)).attach.image fun u ↦
      ⟨s(t 0, u.1), Sym2.mk_isDiag_iff.not.mpr
        ((SimpleGraph.mem_neighborFinset G (t 0) u.1).mp u.2).ne⟩
  let e12 : {e : Sym2 (Fin n) // ¬ e.IsDiag} := ⟨s(t 1, t 2), Sym2.mk_isDiag_iff.not.mpr h12.ne⟩
  let e34 : {e : Sym2 (Fin n) // ¬ e.IsDiag} := ⟨s(t 3, t 4), Sym2.mk_isDiag_iff.not.mpr h34.ne⟩
  let extraE : Finset {e : Sym2 (Fin n) // ¬ e.IsDiag} := {e12, e34}
  have hall_eq :
      (Finset.univ.filter fun e : {e : Sym2 (Fin n) // ¬ e.IsDiag} ↦
        (∀ u ∈ e.1, u ∈ G.closedBallFinset (t 0) 1) ∧ e.1 ∈ G.edgeSet) = starE ∪ extraE := by
    ext ⟨e, hnd⟩
    induction e using Sym2.ind with
    | _ x y =>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · rintro ⟨hmem, hadj⟩
        have hx : x ∈ G.closedBallFinset (t 0) 1 := hmem x (Sym2.mem_mk_left x y)
        have hy : y ∈ G.closedBallFinset (t 0) 1 := hmem y (Sym2.mem_mk_right x y)
        rw [hball, Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hx hy
        rcases hx with rfl | hx'
        · left
          refine Finset.mem_image.mpr
            ⟨⟨y, (SimpleGraph.mem_neighborFinset G (t 0) y).mpr hadj⟩, Finset.mem_attach _ _,
              Subtype.ext rfl⟩
        · rcases hy with rfl | hy'
          · left
            refine Finset.mem_image.mpr
              ⟨⟨x, (SimpleGraph.mem_neighborFinset G (t 0) x).mpr hadj.symm⟩, Finset.mem_attach _ _,
                Subtype.ext Sym2.eq_swap⟩
          · right
            rcases hnoextra x y hx' hy' hadj with h | h
            · exact Finset.mem_insert.mpr (Or.inl (Subtype.ext h))
            · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Subtype.ext h)))
      · rintro (hs | he)
        · obtain ⟨⟨u, hu⟩, _, heq⟩ := Finset.mem_image.mp hs
          have hval : s(t 0, u) = s(x, y) := congrArg Subtype.val heq
          have hadj : G.Adj (t 0) u := (SimpleGraph.mem_neighborFinset G (t 0) u).mp hu
          refine ⟨fun z hz ↦ ?_, by rw [← hval]; exact hadj⟩
          rw [← hval, Sym2.mem_iff] at hz
          rw [hball, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
          rcases hz with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr hadj
        · simp only [extraE, Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with heq | heq
          · have hval : s(x, y) = s(t 1, t 2) := congrArg Subtype.val heq
            refine ⟨fun z hz ↦ ?_, by rw [hval]; exact h12⟩
            rw [hval, Sym2.mem_iff] at hz
            rw [hball, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
            rcases hz with rfl | rfl
            · exact Or.inr h01
            · exact Or.inr h02
          · have hval : s(x, y) = s(t 3, t 4) := congrArg Subtype.val heq
            refine ⟨fun z hz ↦ ?_, by rw [hval]; exact h34⟩
            rw [hval, Sym2.mem_iff] at hz
            rw [hball, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
            rcases hz with rfl | rfl
            · exact Or.inr h03
            · exact Or.inr h04
  have hstar_card : starE.card = (G.neighborFinset (t 0)).card := by
    have hinj : Function.Injective (fun u : {u : Fin n // u ∈ G.neighborFinset (t 0)} ↦
        (⟨s(t 0, u.1), Sym2.mk_isDiag_iff.not.mpr
          ((SimpleGraph.mem_neighborFinset G (t 0) u.1).mp u.2).ne⟩ :
          {e : Sym2 (Fin n) // ¬ e.IsDiag})) := by
      intro u₁ u₂ h
      rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, h2⟩ | ⟨h1, h2⟩
      · exact Subtype.ext h2
      · exact Subtype.ext (h2.trans h1)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
  have hextra_card : extraE.card = 2 := by
    have hne : e12 ≠ e34 := by
      intro h
      rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact absurd (t.injective h1) (by decide)
      · exact absurd (t.injective h1) (by decide)
    exact Finset.card_pair hne
  have hdisj : Disjoint starE extraE := by
    rw [Finset.disjoint_left]
    intro e hs he
    obtain ⟨⟨u, _⟩, _, rfl⟩ := Finset.mem_image.mp hs
    simp only [extraE, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with heq | heq
    · rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact absurd (t.injective h1) (by decide)
      · exact absurd (t.injective h1) (by decide)
    · rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact absurd (t.injective h1) (by decide)
      · exact absurd (t.injective h1) (by decide)
  have hcard_eq : (Finset.univ.filter fun e : {e : Sym2 (Fin n) // ¬ e.IsDiag} ↦
      (∀ u ∈ e.1, u ∈ G.closedBallFinset (t 0) 1) ∧ e.1 ∈ G.edgeSet).card =
      (starE ∪ extraE).card := congrArg Finset.card hall_eq
  rw [Finset.card_union_of_disjoint hdisj, hstar_card, hextra_card] at hcard_eq
  convert hcard_eq using 1
  congr 1; ext x; simp

/-- Lower bound on the probability that a fixed `t : Fin 5 ↪ Fin n` forms a clean butterfly. -/
private lemma prob_clean_butterfly_ge {n : ℕ} {d : ℝ} (hn : 0 < n) (hd0 : 0 ≤ d) (hdn : d ≤ n)
    (t : Fin 5 ↪ Fin n) :
    (d / (n : ℝ)) ^ 6 * (1 - (4 * d + 4 * d ^ 2 + d ^ 3) / (n : ℝ)) ≤
      G(Fin n, edgeProb d n).real {G : SimpleGraph (Fin n) | IsCleanButterflyTuple t G} := by
  classical
  let p : ℝ := d / (n : ℝ)
  have hp_eq : (edgeProb d n : ℝ) = p := coe_edgeProb hd0 hdn
  have hp0 : 0 ≤ p := div_nonneg hd0 (Nat.cast_nonneg n)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let A : Set (SimpleGraph (Fin n)) := {G | IsButterflyTuple t G}
  let B : Set (SimpleGraph (Fin n)) := {G | IsCleanButterflyTuple t G}
  let bad1 : Finset (Fin 4 × Fin 4) := {(0, 2), (0, 3), (1, 2), (1, 3)}
  let idx (k : Fin 4) : Fin 5 := k.succ
  let ev1 (ab : Fin 4 × Fin 4) : Set (SimpleGraph (Fin n)) :=
    {G | IsButterflyTuple t G ∧ G.Adj (t (idx ab.1)) (t (idx ab.2))}
  let ev2 (iz : Fin 4 × Fin n) : Set (SimpleGraph (Fin n)) :=
    {G | IsButterflyTuple t G ∧ iz.2 ∉ Finset.univ.image t ∧
      G.Adj (t 0) iz.2 ∧ G.Adj (t (idx iz.1)) iz.2}
  let ev3 (xy : Fin n × Fin n) : Set (SimpleGraph (Fin n)) :=
    {G | IsButterflyTuple t G ∧ xy.1 ∉ Finset.univ.image t ∧ xy.2 ∉ Finset.univ.image t ∧
      G.Adj (t 0) xy.1 ∧ G.Adj (t 0) xy.2 ∧ G.Adj xy.1 xy.2}
  let badUnion : Set (SimpleGraph (Fin n)) :=
    (⋃ ab ∈ bad1, ev1 ab) ∪ (⋃ iz ∈ (Finset.univ : Finset (Fin 4 × Fin n)), ev2 iz) ∪
      (⋃ xy ∈ (Finset.univ : Finset (Fin n × Fin n)), ev3 xy)
  have hdiff_sub : A \ B ⊆ badUnion := by
    rintro G ⟨hbut, hnot⟩
    have hex : ∃ x y : Fin n, G.Adj (t 0) x ∧ G.Adj (t 0) y ∧ G.Adj x y ∧
        ¬ (s(x, y) = s(t 1, t 2) ∨ s(x, y) = s(t 3, t 4)) := by
      by_contra hall
      push Not at hall
      exact hnot ⟨hbut, hall⟩
    obtain ⟨x, y, h0x, h0y, hxy, hne1234⟩ := hex
    rw [not_or] at hne1234
    by_cases hx : x ∈ Finset.univ.image t
    · by_cases hy : y ∈ Finset.univ.image t
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
        have hi0 : i ≠ 0 := fun h ↦ by subst h; exact h0x.ne rfl
        have hj0 : j ≠ 0 := fun h ↦ by subst h; exact h0y.ne rfl
        have hij : i ≠ j := fun h ↦ by subst h; exact hxy.ne rfl
        left; left
        fin_cases i <;> fin_cases j
        all_goals
          first
          | exact absurd rfl hi0
          | exact absurd rfl hj0
          | exact absurd rfl hij
          | exact absurd rfl hne1234.1
          | exact absurd Sym2.eq_swap hne1234.1
          | exact absurd rfl hne1234.2
          | exact absurd Sym2.eq_swap hne1234.2
          | exact Set.mem_biUnion (x := (0, 2)) (by decide) ⟨hbut, hxy⟩
          | exact Set.mem_biUnion (x := (0, 2)) (by decide) ⟨hbut, hxy.symm⟩
          | exact Set.mem_biUnion (x := (0, 3)) (by decide) ⟨hbut, hxy⟩
          | exact Set.mem_biUnion (x := (0, 3)) (by decide) ⟨hbut, hxy.symm⟩
          | exact Set.mem_biUnion (x := (1, 2)) (by decide) ⟨hbut, hxy⟩
          | exact Set.mem_biUnion (x := (1, 2)) (by decide) ⟨hbut, hxy.symm⟩
          | exact Set.mem_biUnion (x := (1, 3)) (by decide) ⟨hbut, hxy⟩
          | exact Set.mem_biUnion (x := (1, 3)) (by decide) ⟨hbut, hxy.symm⟩
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        have hi0 : i ≠ 0 := fun h ↦ by subst h; exact h0x.ne rfl
        obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hi0
        left; right
        exact Set.mem_biUnion (x := (k, y)) (Finset.mem_univ _) ⟨hbut, hy, h0y, hxy⟩
    · by_cases hy : y ∈ Finset.univ.image t
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
        have hj0 : j ≠ 0 := fun h ↦ by subst h; exact h0y.ne rfl
        obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hj0
        left; right
        exact Set.mem_biUnion (x := (k, x)) (Finset.mem_univ _) ⟨hbut, hx, h0x, hxy.symm⟩
      · right
        exact Set.mem_biUnion (x := (x, y)) (Finset.mem_univ _) ⟨hbut, hx, hy, h0x, h0y, hxy⟩
  have hev1_le : ∀ ab ∈ bad1, G(Fin n, edgeProb d n).real (ev1 ab) ≤ p ^ 7 := by
    intro ab hab
    have hnotmem : s(idx ab.1, idx ab.2) ∉ butterflyFin5 := by
      fin_cases ab <;> simp_all [bad1, idx, butterflyFin5]
    have hne : idx ab.1 ≠ idx ab.2 := by
      fin_cases ab <;> simp_all [bad1, idx]
    let g : {e : Sym2 (Fin n) // ¬ e.IsDiag} :=
      ⟨s(t (idx ab.1), t (idx ab.2)), Sym2.mk_isDiag_iff.not.mpr (fun h ↦ hne (t.injective h))⟩
    have hg_not : g ∉ butterflyEdges t := by
      rw [mem_butterflyEdges_iff]
      rintro ⟨e, he, heq⟩
      have : e = s(idx ab.1, idx ab.2) := Sym2.map.injective t.injective heq
      exact hnotmem (this ▸ he)
    let S := insert g (butterflyEdges t)
    have hScard : S.card = 7 := by
      rw [Finset.card_insert_of_notMem hg_not, butterflyEdges_card]
    have hsub : ev1 ab ⊆ {G | ∀ e ∈ S, e.1 ∈ G.edgeSet} := by
      rintro G ⟨hbut, hadj⟩ e he
      rcases Finset.mem_insert.mp he with rfl | he'
      · exact hadj
      · exact hbut e he'
    calc G(Fin n, edgeProb d n).real (ev1 ab)
        ≤ G(Fin n, edgeProb d n).real {G | ∀ e ∈ S, e.1 ∈ G.edgeSet} :=
          measureReal_mono hsub (measure_ne_top _ _)
      _ = p ^ 7 := by rw [binomialRandom_real_edgeSubset, hScard, hp_eq]
  have hnot_but_of_not_img : ∀ z : Fin n, z ∉ Finset.univ.image t →
      ∀ g : {e : Sym2 (Fin n) // ¬ e.IsDiag}, z ∈ g.1 → g ∉ butterflyEdges t := by
    intro z hz g hzg hmem
    obtain ⟨e, _, heq⟩ := (mem_butterflyEdges_iff t g).mp hmem
    rw [← heq] at hzg
    induction e using Sym2.ind with
    | _ a b =>
      change z ∈ s(t a, t b) at hzg
      rcases Sym2.mem_iff.mp hzg with h | h
      · exact hz (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, h.symm⟩)
      · exact hz (Finset.mem_image.mpr ⟨b, Finset.mem_univ b, h.symm⟩)
  have hev2_le : ∀ iz : Fin 4 × Fin n, G(Fin n, edgeProb d n).real (ev2 iz) ≤ p ^ 8 := by
    intro ⟨i, z⟩
    by_cases hz : z ∈ Finset.univ.image t
    · have hempty : ev2 (i, z) = ∅ := by
        ext G; simp only [ev2, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, hnz, _, _⟩; exact hnz hz
      rw [hempty, measureReal_empty]; exact pow_nonneg hp0 8
    · have hz_ne : ∀ j : Fin 5, t j ≠ z := fun j h ↦
        hz (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, h⟩)
      let g₁ : {e : Sym2 (Fin n) // ¬ e.IsDiag} := ⟨s(t 0, z), Sym2.mk_isDiag_iff.not.mpr (hz_ne 0)⟩
      let g₂ : {e : Sym2 (Fin n) // ¬ e.IsDiag} :=
        ⟨s(t (idx i), z), Sym2.mk_isDiag_iff.not.mpr (hz_ne (idx i))⟩
      have hg1_not : g₁ ∉ butterflyEdges t := hnot_but_of_not_img z hz g₁ (Sym2.mem_mk_right _ _)
      have hg2_not : g₂ ∉ butterflyEdges t := hnot_but_of_not_img z hz g₂ (Sym2.mem_mk_right _ _)
      have hg12 : g₁ ≠ g₂ := by
        intro h
        rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd (t.injective h1) (Fin.succ_ne_zero i).symm
        · exact hz_ne 0 h1
      let S := insert g₁ (insert g₂ (butterflyEdges t))
      have hScard : S.card = 8 := by
        rw [Finset.card_insert_of_notMem (by simp [hg12, hg1_not]),
          Finset.card_insert_of_notMem hg2_not, butterflyEdges_card]
      have hsub : ev2 (i, z) ⊆ {G | ∀ e ∈ S, e.1 ∈ G.edgeSet} := by
        rintro G ⟨hbut, _, h1, h2⟩ e he
        rcases Finset.mem_insert.mp he with rfl | he'
        · exact h1
        · rcases Finset.mem_insert.mp he' with rfl | he''
          · exact h2
          · exact hbut e he''
      calc G(Fin n, edgeProb d n).real (ev2 (i, z))
          ≤ G(Fin n, edgeProb d n).real {G | ∀ e ∈ S, e.1 ∈ G.edgeSet} :=
            measureReal_mono hsub (measure_ne_top _ _)
        _ = p ^ 8 := by rw [binomialRandom_real_edgeSubset, hScard, hp_eq]
  have hev3_le : ∀ xy : Fin n × Fin n, G(Fin n, edgeProb d n).real (ev3 xy) ≤ p ^ 9 := by
    intro ⟨x, y⟩
    by_cases hcond : x ∉ Finset.univ.image t ∧ y ∉ Finset.univ.image t ∧ x ≠ y
    · obtain ⟨hx, hy, hxy⟩ := hcond
      have hx_ne : ∀ j : Fin 5, t j ≠ x := fun j h ↦
        hx (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, h⟩)
      have hy_ne : ∀ j : Fin 5, t j ≠ y := fun j h ↦
        hy (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, h⟩)
      let g₁ : {e : Sym2 (Fin n) // ¬ e.IsDiag} := ⟨s(t 0, x), Sym2.mk_isDiag_iff.not.mpr (hx_ne 0)⟩
      let g₂ : {e : Sym2 (Fin n) // ¬ e.IsDiag} := ⟨s(t 0, y), Sym2.mk_isDiag_iff.not.mpr (hy_ne 0)⟩
      let g₃ : {e : Sym2 (Fin n) // ¬ e.IsDiag} := ⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr hxy⟩
      have hg1_not : g₁ ∉ butterflyEdges t := hnot_but_of_not_img x hx g₁ (Sym2.mem_mk_right _ _)
      have hg2_not : g₂ ∉ butterflyEdges t := hnot_but_of_not_img y hy g₂ (Sym2.mem_mk_right _ _)
      have hg3_not : g₃ ∉ butterflyEdges t := hnot_but_of_not_img x hx g₃ (Sym2.mem_mk_left _ _)
      have hg12 : g₁ ≠ g₂ := fun h ↦ by
        rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hxy h2
        · exact hy_ne 0 h1
      have hg13 : g₁ ≠ g₃ := fun h ↦ by
        rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hx_ne 0 h1
        · exact hy_ne 0 h1
      have hg23 : g₂ ≠ g₃ := fun h ↦ by
        rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hx_ne 0 h1
        · exact hy_ne 0 h1
      let S := insert g₁ (insert g₂ (insert g₃ (butterflyEdges t)))
      have hScard : S.card = 9 := by
        rw [Finset.card_insert_of_notMem (by simp [hg12, hg13, hg1_not]),
          Finset.card_insert_of_notMem (by simp [hg23, hg2_not]),
          Finset.card_insert_of_notMem hg3_not, butterflyEdges_card]
      have hsub : ev3 (x, y) ⊆ {G | ∀ e ∈ S, e.1 ∈ G.edgeSet} := by
        rintro G ⟨hbut, _, _, h1, h2, h3⟩ e he
        rcases Finset.mem_insert.mp he with rfl | he'
        · exact h1
        · rcases Finset.mem_insert.mp he' with rfl | he''
          · exact h2
          · rcases Finset.mem_insert.mp he'' with rfl | he'''
            · exact h3
            · exact hbut e he'''
      calc G(Fin n, edgeProb d n).real (ev3 (x, y))
          ≤ G(Fin n, edgeProb d n).real {G | ∀ e ∈ S, e.1 ∈ G.edgeSet} :=
            measureReal_mono hsub (measure_ne_top _ _)
        _ = p ^ 9 := by rw [binomialRandom_real_edgeSubset, hScard, hp_eq]
    · have hempty : ev3 (x, y) = ∅ := by
        ext G; simp only [ev3, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, hx, hy, _, _, hxy⟩
        exact hcond ⟨hx, hy, hxy.ne⟩
      rw [hempty, measureReal_empty]; exact pow_nonneg hp0 9
  have hbad_le : G(Fin n, edgeProb d n).real badUnion ≤
      4 * p ^ 7 + 4 * (n : ℝ) * p ^ 8 + (n : ℝ) ^ 2 * p ^ 9 := by
    have h1 : G(Fin n, edgeProb d n).real (⋃ ab ∈ bad1, ev1 ab) ≤ 4 * p ^ 7 := by
      calc G(Fin n, edgeProb d n).real (⋃ ab ∈ bad1, ev1 ab)
          ≤ ∑ ab ∈ bad1, G(Fin n, edgeProb d n).real (ev1 ab) :=
            measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _ab ∈ bad1, p ^ 7 := Finset.sum_le_sum hev1_le
        _ = 4 * p ^ 7 := by
            rw [Finset.sum_const, nsmul_eq_mul, show bad1.card = 4 by decide]; norm_num
    have h2 : G(Fin n, edgeProb d n).real
        (⋃ iz ∈ (Finset.univ : Finset (Fin 4 × Fin n)), ev2 iz) ≤ 4 * (n : ℝ) * p ^ 8 := by
      calc G(Fin n, edgeProb d n).real
            (⋃ iz ∈ (Finset.univ : Finset (Fin 4 × Fin n)), ev2 iz)
          ≤ ∑ iz ∈ (Finset.univ : Finset (Fin 4 × Fin n)),
              G(Fin n, edgeProb d n).real (ev2 iz) := measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _iz ∈ (Finset.univ : Finset (Fin 4 × Fin n)), p ^ 8 :=
            Finset.sum_le_sum fun iz _ ↦ hev2_le iz
        _ = 4 * (n : ℝ) * p ^ 8 := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod,
              Fintype.card_fin, Fintype.card_fin]
            push_cast; ring
    have h3 : G(Fin n, edgeProb d n).real
        (⋃ xy ∈ (Finset.univ : Finset (Fin n × Fin n)), ev3 xy) ≤ (n : ℝ) ^ 2 * p ^ 9 := by
      calc G(Fin n, edgeProb d n).real
            (⋃ xy ∈ (Finset.univ : Finset (Fin n × Fin n)), ev3 xy)
          ≤ ∑ xy ∈ (Finset.univ : Finset (Fin n × Fin n)),
              G(Fin n, edgeProb d n).real (ev3 xy) := measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _xy ∈ (Finset.univ : Finset (Fin n × Fin n)), p ^ 9 :=
            Finset.sum_le_sum fun xy _ ↦ hev3_le xy
        _ = (n : ℝ) ^ 2 * p ^ 9 := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod,
              Fintype.card_fin]
            push_cast; ring
    have hu1 := measureReal_union_le (μ := G(Fin n, edgeProb d n))
      ((⋃ ab ∈ bad1, ev1 ab) ∪ (⋃ iz ∈ (Finset.univ : Finset (Fin 4 × Fin n)), ev2 iz))
      (⋃ xy ∈ (Finset.univ : Finset (Fin n × Fin n)), ev3 xy)
    have hu2 := measureReal_union_le (μ := G(Fin n, edgeProb d n))
      (⋃ ab ∈ bad1, ev1 ab)
      (⋃ iz ∈ (Finset.univ : Finset (Fin 4 × Fin n)), ev2 iz)
    linarith
  have hA_eq : G(Fin n, edgeProb d n).real A = p ^ 6 := by
    rw [show A = {G | ∀ e ∈ butterflyEdges t, e.1 ∈ G.edgeSet} from rfl,
      binomialRandom_real_edgeSubset, butterflyEdges_card, hp_eq]
  have hA_sub : A ⊆ B ∪ (A \ B) := fun G hG ↦ by
    by_cases hB : G ∈ B
    · exact Or.inl hB
    · exact Or.inr ⟨hG, hB⟩
  have hA_le : G(Fin n, edgeProb d n).real A ≤
      G(Fin n, edgeProb d n).real B + G(Fin n, edgeProb d n).real (A \ B) :=
    (measureReal_mono hA_sub (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  have hAB_le : G(Fin n, edgeProb d n).real (A \ B) ≤
      4 * p ^ 7 + 4 * (n : ℝ) * p ^ 8 + (n : ℝ) ^ 2 * p ^ 9 :=
    (measureReal_mono hdiff_sub (measure_ne_top _ _)).trans hbad_le
  have halg : p ^ 6 * (1 - (4 * d + 4 * d ^ 2 + d ^ 3) / (n : ℝ)) =
      p ^ 6 - (4 * p ^ 7 + 4 * (n : ℝ) * p ^ 8 + (n : ℝ) ^ 2 * p ^ 9) := by
    dsimp only [p]; field_simp [hn_ne]
  linarith

/-- Second-moment upper bound on the raw butterfly count `X` in `G(n, d/n)`. -/
private lemma butterfly_second_moment_le {n : ℕ} {d : ℝ} (hn : 0 < n) (hd1 : 1 ≤ d) (hdn : d ≤ n) :
    ∑ ω : {e : Sym2 (Fin n) // ¬ e.IsDiag} → Bool,
        bernWeight (edgeProb d n : ℝ) ω *
          ((Set.ncard {t : Fin 5 ↪ Fin n |
            IsButterflyTuple t (graphEdgeEquiv (Fin n) ω)} : ℝ) ^ 2) ≤
      3125 * d ^ 6 / (n : ℝ) + 19375 * d ^ 12 / (n : ℝ) ^ 2 := by
  classical
  let p : ℝ := d / (n : ℝ)
  have hd0 : 0 ≤ d := by linarith
  have hp_eq : (edgeProb d n : ℝ) = p := coe_edgeProb hd0 hdn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hexpand :
      (∑ ω : {e : Sym2 (Fin n) // ¬ e.IsDiag} → Bool,
        bernWeight (edgeProb d n : ℝ) ω *
          ((Set.ncard {t : Fin 5 ↪ Fin n |
            IsButterflyTuple t (graphEdgeEquiv (Fin n) ω)} : ℝ) ^ 2)) =
      ∑ t₁ : Fin 5 ↪ Fin n, ∑ t₂ : Fin 5 ↪ Fin n,
        p ^ (butterflyEdges t₁ ∪ butterflyEdges t₂).card := by
    have hsq : ∀ ω : {e : Sym2 (Fin n) // ¬ e.IsDiag} → Bool,
        ((Set.ncard {t : Fin 5 ↪ Fin n |
            IsButterflyTuple t (graphEdgeEquiv (Fin n) ω)} : ℝ) ^ 2) =
        ∑ t₁ : Fin 5 ↪ Fin n, ∑ t₂ : Fin 5 ↪ Fin n,
          ({ω' : {e : Sym2 (Fin n) // ¬ e.IsDiag} → Bool |
            ∀ e ∈ butterflyEdges t₁ ∪ butterflyEdges t₂, ω' e = true}).indicator
              (fun _ ↦ (1 : ℝ)) ω := by
      intro ω
      have hnc : Set.ncard {t : Fin 5 ↪ Fin n | IsButterflyTuple t (graphEdgeEquiv (Fin n) ω)} =
          (Finset.univ.filter fun t : Fin 5 ↪ Fin n ↦
            IsButterflyTuple t (graphEdgeEquiv (Fin n) ω)).card := by
        rw [← Set.ncard_coe_finset]
        congr 1; ext t; simp
      rw [hnc, sq, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t₂ _ ↦ ?_
      let C : Set ({e : Sym2 (Fin n) // ¬ e.IsDiag} → Bool) :=
        {ω' | ∀ e ∈ butterflyEdges t₁ ∪ butterflyEdges t₂, ω' e = true}
      have hiff : ω ∈ C ↔
          IsButterflyTuple t₁ (graphEdgeEquiv (Fin n) ω) ∧
          IsButterflyTuple t₂ (graphEdgeEquiv (Fin n) ω) := by
        simp only [C, Set.mem_ofPred_eq, Finset.mem_union, IsButterflyTuple,
          graphEdgeEquiv_mem_edgeSet]
        exact ⟨fun h ↦ ⟨fun e he ↦ h e (Or.inl he), fun e he ↦ h e (Or.inr he)⟩,
          fun ⟨h1, h2⟩ e he ↦ he.elim (h1 e) (h2 e)⟩
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      by_cases h1 : IsButterflyTuple t₁ (graphEdgeEquiv (Fin n) ω) <;>
        by_cases h2 : IsButterflyTuple t₂ (graphEdgeEquiv (Fin n) ω)
      · simp only [h1, h2, ↓reduceIte, mul_one]
        exact (Set.indicator_of_mem (s := C) (hiff.mpr ⟨h1, h2⟩) (fun _ ↦ (1 : ℝ))).symm
      · simp only [h1, h2, ↓reduceIte, mul_zero]
        exact (Set.indicator_of_notMem (s := C) (fun hm ↦ h2 (hiff.mp hm).2) (fun _ ↦ (1 : ℝ))).symm
      · simp only [h1, h2, ↓reduceIte, zero_mul]
        exact (Set.indicator_of_notMem (s := C) (fun hm ↦ h1 (hiff.mp hm).1) (fun _ ↦ (1 : ℝ))).symm
      · simp only [h1, h2, ↓reduceIte, zero_mul]
        exact (Set.indicator_of_notMem (s := C) (fun hm ↦ h1 (hiff.mp hm).1) (fun _ ↦ (1 : ℝ))).symm
    simp_rw [hsq, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t₂ _ ↦ ?_
    have hcyl := bernProb_cylinder (edgeProb d n : ℝ) (butterflyEdges t₁ ∪ butterflyEdges t₂)
    rw [hp_eq] at hcyl
    rw [← hcyl, bernProb_eq_sum]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    let C : Set ({e : Sym2 (Fin n) // ¬ e.IsDiag} → Bool) :=
      {ω' | ∀ e ∈ butterflyEdges t₁ ∪ butterflyEdges t₂, ω' e = true}
    by_cases h : ω ∈ C
    · rw [Set.indicator_of_mem h, mul_one, Set.indicator_of_mem h, hp_eq]
    · rw [Set.indicator_of_notMem h, mul_zero, Set.indicator_of_notMem h]
  rw [hexpand]
  have hinner : ∀ t₁ : Fin 5 ↪ Fin n,
      ∑ t₂ : Fin 5 ↪ Fin n, p ^ (butterflyEdges t₁ ∪ butterflyEdges t₂).card ≤
        3125 * d ^ 6 / (n : ℝ) ^ 6 + 19375 * d ^ 12 / (n : ℝ) ^ 7 := by
    intro t₁
    let ov (t₂ : Fin 5 ↪ Fin n) : Finset (Fin 5) :=
      Finset.univ.filter fun j : Fin 5 ↦ t₂ j ∈ Finset.univ.image t₁
    rw [← Finset.sum_fiberwise_of_maps_to (g := ov) (t := (Finset.univ : Finset (Finset (Fin 5))))
      (fun _ _ ↦ Finset.mem_univ _)]
    have hfiber_card : ∀ S : Finset (Fin 5),
        ((Finset.univ.filter fun t₂ : Fin 5 ↪ Fin n ↦ ov t₂ = S).card : ℝ) ≤
          (5 : ℝ) ^ S.card * (n : ℝ) ^ (5 - S.card) := by
      intro S
      let φ (t₂ : Fin 5 ↪ Fin n) : (S → Fin 5) × ({j : Fin 5 // j ∉ S} → Fin n) :=
        (fun j ↦ if h : t₂ j.1 ∈ Finset.univ.image t₁ then (Finset.mem_image.mp h).choose else 0,
         fun j ↦ t₂ j.1)
      have hinj : Set.InjOn φ (Finset.univ.filter fun t₂ : Fin 5 ↪ Fin n ↦ ov t₂ = S) := by
        intro t₂ ht₂ t₂' ht₂' heq
        have hS2 : ov t₂ = S := (Finset.mem_filter.mp ht₂).2
        have hS2' : ov t₂' = S := (Finset.mem_filter.mp ht₂').2
        ext j
        by_cases hj : j ∈ S
        · have hj2 : t₂ j ∈ Finset.univ.image t₁ := by
            have : j ∈ ov t₂ := hS2.symm ▸ hj
            exact (Finset.mem_filter.mp this).2
          have hj2' : t₂' j ∈ Finset.univ.image t₁ := by
            have : j ∈ ov t₂' := hS2'.symm ▸ hj
            exact (Finset.mem_filter.mp this).2
          have h1 := congrFun (congrArg Prod.fst heq) ⟨j, hj⟩
          simp only [φ, hj2, hj2', ↓reduceDIte] at h1
          have hs1 := (Finset.mem_image.mp hj2).choose_spec.2
          have hs2 := (Finset.mem_image.mp hj2').choose_spec.2
          rw [← hs1, ← hs2, h1]
        · exact congrArg Fin.val (congrFun (congrArg Prod.snd heq) ⟨j, hj⟩)
      have hcard_le : (Finset.univ.filter fun t₂ : Fin 5 ↪ Fin n ↦ ov t₂ = S).card ≤
          Fintype.card ((S → Fin 5) × ({j : Fin 5 // j ∉ S} → Fin n)) := by
        rw [← Finset.card_image_of_injOn hinj]
        exact Finset.card_le_univ _
      have hcard_rhs : Fintype.card ((S → Fin 5) × ({j : Fin 5 // j ∉ S} → Fin n)) =
          5 ^ S.card * n ^ (5 - S.card) := by
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, Fintype.card_coe]
        congr 2
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
      rw [hcard_rhs] at hcard_le
      exact_mod_cast hcard_le
    have hinter_le : ∀ (t₂ : Fin 5 ↪ Fin n),
        (butterflyEdges t₁ ∩ butterflyEdges t₂).card ≤
          (butterflyFin5.filter fun e ↦ ∀ j ∈ e, j ∈ ov t₂).card := by
      intro t₂
      let ψ : {e : Sym2 (Fin n) // ¬ e.IsDiag} → Sym2 (Fin 5) := fun g ↦
        if h : ∃ e ∈ butterflyFin5, Sym2.map t₂ e = g.1 then h.choose else s(0, 0)
      have hmaps : ∀ g ∈ butterflyEdges t₁ ∩ butterflyEdges t₂,
          ψ g ∈ butterflyFin5.filter fun e ↦ ∀ j ∈ e, j ∈ ov t₂ := by
        intro g hg
        obtain ⟨hg1, hg2⟩ := Finset.mem_inter.mp hg
        have hex2 := (mem_butterflyEdges_iff t₂ g).mp hg2
        have hspec := hex2.choose_spec
        have hψ : ψ g = hex2.choose := dite_eq_left hex2
        rw [hψ, Finset.mem_filter]
        refine ⟨hspec.1, fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩⟩
        obtain ⟨e₁, _, he₁⟩ := (mem_butterflyEdges_iff t₁ g).mp hg1
        have hmem_g : t₂ j ∈ g.1 := by
          rw [← hspec.2]
          exact Sym2.mem_map.mpr ⟨j, hj, rfl⟩
        rw [← he₁] at hmem_g
        induction e₁ using Sym2.ind with
        | _ a b =>
          change t₂ j ∈ s(t₁ a, t₁ b) at hmem_g
          rcases Sym2.mem_iff.mp hmem_g with h | h
          · exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, h.symm⟩
          · exact Finset.mem_image.mpr ⟨b, Finset.mem_univ b, h.symm⟩
      have hinj : Set.InjOn ψ ((butterflyEdges t₁ ∩ butterflyEdges t₂ : Finset _) : Set _) := by
        intro g₁ hg₁ g₂ hg₂ heq
        have hex1 := (mem_butterflyEdges_iff t₂ g₁).mp
          (Finset.mem_inter.mp (Finset.mem_coe.mp hg₁)).2
        have hex2 := (mem_butterflyEdges_iff t₂ g₂).mp
          (Finset.mem_inter.mp (Finset.mem_coe.mp hg₂)).2
        have h1 : ψ g₁ = hex1.choose := dite_eq_left hex1
        have h2 : ψ g₂ = hex2.choose := dite_eq_left hex2
        rw [h1, h2] at heq
        exact Subtype.ext (by rw [← hex1.choose_spec.2, ← hex2.choose_spec.2, heq])
      calc (butterflyEdges t₁ ∩ butterflyEdges t₂).card
          = ((butterflyEdges t₁ ∩ butterflyEdges t₂).image ψ).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (butterflyFin5.filter fun e ↦ ∀ j ∈ e, j ∈ ov t₂).card :=
            Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
    have hsplit_univ : (Finset.univ : Finset (Finset (Fin 5))) =
        insert Finset.univ (Finset.univ.erase Finset.univ) := by
      ext S; simp
    rw [hsplit_univ, Finset.sum_insert (Finset.notMem_erase _ _)]
    have hmain_term :
        ∑ t₂ ∈ Finset.univ.filter (fun t₂ : Fin 5 ↪ Fin n ↦ ov t₂ = Finset.univ),
          p ^ (butterflyEdges t₁ ∪ butterflyEdges t₂).card ≤
          3125 * d ^ 6 / (n : ℝ) ^ 6 := by
      have hp_le1 : p ≤ 1 := (div_le_one hn_pos).mpr hdn
      have hp0 : 0 ≤ p := div_nonneg hd0 hn_pos.le
      calc ∑ t₂ ∈ Finset.univ.filter (fun t₂ : Fin 5 ↪ Fin n ↦ ov t₂ = Finset.univ),
            p ^ (butterflyEdges t₁ ∪ butterflyEdges t₂).card
          ≤ ∑ _t₂ ∈ Finset.univ.filter (fun t₂ : Fin 5 ↪ Fin n ↦ ov t₂ = Finset.univ), p ^ 6 := by
            refine Finset.sum_le_sum fun t₂ _ ↦ pow_le_pow_of_le_one hp0 hp_le1 ?_
            calc 6 = (butterflyEdges t₁).card := (butterflyEdges_card t₁).symm
              _ ≤ (butterflyEdges t₁ ∪ butterflyEdges t₂).card :=
                Finset.card_le_card Finset.subset_union_left
        _ = ((Finset.univ.filter fun t₂ : Fin 5 ↪ Fin n ↦
              ov t₂ = Finset.univ).card : ℝ) * p ^ 6 := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((5 : ℝ) ^ (Finset.univ : Finset (Fin 5)).card *
              (n : ℝ) ^ (5 - (Finset.univ : Finset (Fin 5)).card)) * p ^ 6 :=
            mul_le_mul_of_nonneg_right (hfiber_card Finset.univ) (pow_nonneg hp0 6)
        _ = 3125 * d ^ 6 / (n : ℝ) ^ 6 := by
            simp only [Finset.card_univ, Fintype.card_fin, Nat.sub_self, pow_zero, mul_one, p,
              div_pow]
            norm_num; ring
    have hrest_term :
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin 5))).erase Finset.univ,
          ∑ t₂ ∈ Finset.univ.filter (fun t₂ : Fin 5 ↪ Fin n ↦ ov t₂ = S),
            p ^ (butterflyEdges t₁ ∪ butterflyEdges t₂).card ≤
          19375 * d ^ 12 / (n : ℝ) ^ 7 := by
      have hproper : ∀ S ∈ (Finset.univ : Finset (Finset (Fin 5))).erase Finset.univ,
          ∑ t₂ ∈ Finset.univ.filter (fun t₂ : Fin 5 ↪ Fin n ↦ ov t₂ = S),
            p ^ (butterflyEdges t₁ ∪ butterflyEdges t₂).card ≤
          625 * d ^ 12 / (n : ℝ) ^ 7 := by
        intro S hS
        have hSne : S ≠ Finset.univ := (Finset.mem_erase.mp hS).1
        have hb_le : (butterflyFin5.filter fun e ↦ ∀ j ∈ e, j ∈ S).card ≤ S.card :=
          butterflyFin5_proper_subset_edges_le S hSne
        have hScard_lt : S.card ≤ 4 := by
          have hlt : S.card < (Finset.univ : Finset (Fin 5)).card :=
            Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hSne)
          simp only [Finset.card_univ, Fintype.card_fin] at hlt; omega
        have hp_le1 : p ≤ 1 := (div_le_one hn_pos).mpr hdn
        have hp0 : 0 ≤ p := div_nonneg hd0 hn_pos.le
        have hterm_S : ∀ t₂ ∈ Finset.univ.filter (fun t₂ : Fin 5 ↪ Fin n ↦ ov t₂ = S),
            p ^ (butterflyEdges t₁ ∪ butterflyEdges t₂).card ≤ p ^ (12 - S.card) := by
          intro t₂ ht₂
          have hov : ov t₂ = S := (Finset.mem_filter.mp ht₂).2
          refine pow_le_pow_of_le_one hp0 hp_le1 ?_
          have hadd := Finset.card_union_add_card_inter (butterflyEdges t₁) (butterflyEdges t₂)
          rw [butterflyEdges_card t₁, butterflyEdges_card t₂] at hadd
          have hi := hinter_le t₂
          rw [hov] at hi
          omega
        calc ∑ t₂ ∈ Finset.univ.filter (fun t₂ : Fin 5 ↪ Fin n ↦ ov t₂ = S),
              p ^ (butterflyEdges t₁ ∪ butterflyEdges t₂).card
            ≤ ∑ _t₂ ∈ Finset.univ.filter (fun t₂ : Fin 5 ↪ Fin n ↦ ov t₂ = S),
                p ^ (12 - S.card) := Finset.sum_le_sum hterm_S
          _ = ((Finset.univ.filter fun t₂ : Fin 5 ↪ Fin n ↦ ov t₂ = S).card : ℝ) *
                p ^ (12 - S.card) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((5 : ℝ) ^ S.card * (n : ℝ) ^ (5 - S.card)) * p ^ (12 - S.card) :=
              mul_le_mul_of_nonneg_right (hfiber_card S) (pow_nonneg hp0 _)
          _ = (5 : ℝ) ^ S.card * d ^ (12 - S.card) / (n : ℝ) ^ 7 := by
              have hsplit_pow : 12 - S.card = (5 - S.card) + 7 := by omega
              dsimp only [p]
              rw [div_pow, hsplit_pow, pow_add (n : ℝ) (5 - S.card) 7]
              have hne : (n : ℝ) ^ (5 - S.card) ≠ 0 := pow_ne_zero _ hn_pos.ne'
              field_simp [hne, hn_pos.ne']
          _ ≤ 625 * d ^ 12 / (n : ℝ) ^ 7 := by
              refine div_le_div_of_nonneg_right ?_ (pow_nonneg hn_pos.le 7)
              have h5 : (5 : ℝ) ^ S.card ≤ 625 := by
                calc (5 : ℝ) ^ S.card ≤ (5 : ℝ) ^ 4 := pow_le_pow_right₀ (by norm_num) hScard_lt
                  _ = 625 := by norm_num
              have hd12 : d ^ (12 - S.card) ≤ d ^ 12 := pow_le_pow_right₀ hd1 (Nat.sub_le 12 _)
              exact mul_le_mul h5 hd12 (by positivity) (by norm_num)
      calc ∑ S ∈ (Finset.univ : Finset (Finset (Fin 5))).erase Finset.univ,
            ∑ t₂ ∈ Finset.univ.filter (fun t₂ : Fin 5 ↪ Fin n ↦ ov t₂ = S),
              p ^ (butterflyEdges t₁ ∪ butterflyEdges t₂).card
          ≤ ∑ _S ∈ (Finset.univ : Finset (Finset (Fin 5))).erase Finset.univ,
              625 * d ^ 12 / (n : ℝ) ^ 7 := Finset.sum_le_sum hproper
        _ = 19375 * d ^ 12 / (n : ℝ) ^ 7 := by
            rw [Finset.sum_const, nsmul_eq_mul,
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
              Fintype.card_finset, Fintype.card_fin]
            norm_num; ring
    exact add_le_add hmain_term hrest_term
  have hcard_emb : ((Fintype.card (Fin 5 ↪ Fin n) : ℕ) : ℝ) ≤ (n : ℝ) ^ 5 := by
    have h1 : Fintype.card (Fin 5 ↪ Fin n) ≤ Fintype.card (Fin 5 → Fin n) :=
      Fintype.card_le_of_injective DFunLike.coe DFunLike.coe_injective
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h1
    exact_mod_cast h1
  calc ∑ t₁ : Fin 5 ↪ Fin n, ∑ t₂ : Fin 5 ↪ Fin n,
        p ^ (butterflyEdges t₁ ∪ butterflyEdges t₂).card
      ≤ ∑ _t₁ : Fin 5 ↪ Fin n, (3125 * d ^ 6 / (n : ℝ) ^ 6 + 19375 * d ^ 12 / (n : ℝ) ^ 7) :=
        Finset.sum_le_sum fun t₁ _ ↦ hinner t₁
    _ = ((Fintype.card (Fin 5 ↪ Fin n) : ℕ) : ℝ) *
          (3125 * d ^ 6 / (n : ℝ) ^ 6 + 19375 * d ^ 12 / (n : ℝ) ^ 7) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (n : ℝ) ^ 5 * (3125 * d ^ 6 / (n : ℝ) ^ 6 + 19375 * d ^ 12 / (n : ℝ) ^ 7) :=
        mul_le_mul_of_nonneg_right hcard_emb (by positivity)
    _ = 3125 * d ^ 6 / (n : ℝ) + 19375 * d ^ 12 / (n : ℝ) ^ 2 := by
        field_simp [hn_pos.ne']

/-- Quantitative lower bound on exact-excess `1`-neighborhoods via clean butterflies and
Paley–Zygmund second moment. -/
private lemma prob_exact_excess_one_ge {n : ℕ} {d : ℝ} (hn40 : 40 ≤ n) (hd1 : 1 ≤ d)
    (hdn : d ≤ n) (hsmall1 : 9 * d ^ 3 ≤ (n : ℝ) / 2) (hsmall2 : 19375 * d ^ 6 ≤ (n : ℝ)) :
    d ^ 6 / (50016 * (n : ℝ)) ≤
      G(Fin n, edgeProb d n).real
        {G : SimpleGraph (Fin n) |
          ∃ v : Fin n, neighborhoodEdgeCard G v 1 = (G.closedBallFinset v 1).card + 1} := by
  classical
  have hn : 0 < n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hd0 : 0 ≤ d := by linarith
  let E := {e : Sym2 (Fin n) // ¬ e.IsDiag}
  let w : (E → Bool) → ℝ := bernWeight (edgeProb d n : ℝ)
  have hw_nn : ∀ ω, 0 ≤ w ω := bernWeight_nonneg (edgeProb d n).2.1 (edgeProb d n).2.2
  let Y (ω : E → Bool) : ℝ :=
    (Set.ncard {t : Fin 5 ↪ Fin n | IsCleanButterflyTuple t (graphEdgeEquiv (Fin n) ω)} : ℝ)
  let X (ω : E → Bool) : ℝ :=
    (Set.ncard {t : Fin 5 ↪ Fin n | IsButterflyTuple t (graphEdgeEquiv (Fin n) ω)} : ℝ)
  have hY_le_X : ∀ ω, Y ω ≤ X ω := fun ω ↦ by
    dsimp only [Y, X]
    exact_mod_cast Set.ncard_le_ncard
      (s := {t : Fin 5 ↪ Fin n | IsCleanButterflyTuple t (graphEdgeEquiv (Fin n) ω)})
      (t := {t : Fin 5 ↪ Fin n | IsButterflyTuple t (graphEdgeEquiv (Fin n) ω)})
      (fun t ht ↦ ht.1) (Set.toFinite _)
  have hY_nn : ∀ ω, 0 ≤ Y ω := fun _ ↦ Nat.cast_nonneg _
  let supp : Finset (E → Bool) := Finset.univ.filter fun ω ↦ 0 < Y ω
  have hEY_eq : ∑ ω : E → Bool, w ω * Y ω =
      ∑ t : Fin 5 ↪ Fin n,
        G(Fin n, edgeProb d n).real {G | IsCleanButterflyTuple t G} := by
    have h1 : ∀ ω : E → Bool, w ω * Y ω =
        ∑ t : Fin 5 ↪ Fin n,
          ((graphEdgeEquiv (Fin n)) ⁻¹' {G | IsCleanButterflyTuple t G}).indicator w ω := by
      intro ω
      have hnc : Set.ncard {t : Fin 5 ↪ Fin n |
            IsCleanButterflyTuple t (graphEdgeEquiv (Fin n) ω)} =
          (Finset.univ.filter fun t : Fin 5 ↪ Fin n ↦
            IsCleanButterflyTuple t (graphEdgeEquiv (Fin n) ω)).card := by
        rw [← Set.ncard_coe_finset]; congr 1; ext t; simp
      simp only [Y, hnc, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      let Ev : Set (SimpleGraph (Fin n)) := {G | IsCleanButterflyTuple t G}
      by_cases h : IsCleanButterflyTuple t (graphEdgeEquiv (Fin n) ω)
      · simp only [h, ↓reduceIte, Nat.cast_one, mul_one]
        exact (Set.indicator_of_mem (s := (graphEdgeEquiv (Fin n)) ⁻¹' Ev) h _).symm
      · simp only [h, ↓reduceIte, Nat.cast_zero, mul_zero]
        exact (Set.indicator_of_notMem (s := (graphEdgeEquiv (Fin n)) ⁻¹' Ev) h _).symm
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [binomialRandom_real_eq_bernProb, bernProb_eq_sum]
  have hcard_emb_ge : (n : ℝ) ^ 5 / 2 ≤ (Fintype.card (Fin 5 ↪ Fin n) : ℝ) := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
      Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
      Nat.descFactorial_succ, Nat.descFactorial_one]
    have hnat : n ^ 5 ≤ 2 * ((n - 4) * ((n - 3) * ((n - 2) * ((n - 1) * n)))) := by
      have h1 : 9 * n ≤ 10 * (n - 4) := by omega
      have h2 : 9 * n ≤ 10 * (n - 3) := by omega
      have h3 : 9 * n ≤ 10 * (n - 2) := by omega
      have h4 : 9 * n ≤ 10 * (n - 1) := by omega
      have hprod : (9 * n) * (9 * n) * (9 * n) * (9 * n) * n ≤
          (10 * (n - 4)) * (10 * (n - 3)) * (10 * (n - 2)) * (10 * (n - 1)) * n := by
        gcongr
      have h9 : 6561 * n ^ 5 ≤ 10000 * ((n - 4) * ((n - 3) * ((n - 2) * ((n - 1) * n)))) := by
        have hl : (9 * n) * (9 * n) * (9 * n) * (9 * n) * n = 6561 * n ^ 5 := by ring
        have hr : (10 * (n - 4)) * (10 * (n - 3)) * (10 * (n - 2)) * (10 * (n - 1)) * n =
            10000 * ((n - 4) * ((n - 3) * ((n - 2) * ((n - 1) * n)))) := by ring
        linarith
      omega
    have hcast : (n : ℝ) ^ 5 ≤
        2 * ((((n - 4) * ((n - 3) * ((n - 2) * ((n - 1) * n)))) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hEY_ge : d ^ 6 / (4 * (n : ℝ)) ≤ ∑ ω : E → Bool, w ω * Y ω := by
    rw [hEY_eq]
    have hclean_each : ∀ t : Fin 5 ↪ Fin n,
        (d / (n : ℝ)) ^ 6 / 2 ≤
          G(Fin n, edgeProb d n).real {G | IsCleanButterflyTuple t G} := by
      intro t
      have h1 := prob_clean_butterfly_ge hn hd0 hdn t
      have h44 : 4 * d + 4 * d ^ 2 + d ^ 3 ≤ 9 * d ^ 3 := by
        have hd2 : d ≤ d ^ 2 := by nlinarith
        have hd3 : d ^ 2 ≤ d ^ 3 := by nlinarith
        linarith
      have hfrac : (4 * d + 4 * d ^ 2 + d ^ 3) / (n : ℝ) ≤ 1 / 2 := by
        rw [div_le_iff₀ hn_pos]
        linarith
      calc (d / (n : ℝ)) ^ 6 / 2 = (d / (n : ℝ)) ^ 6 * (1 - 1 / 2) := by ring
        _ ≤ (d / (n : ℝ)) ^ 6 * (1 - (4 * d + 4 * d ^ 2 + d ^ 3) / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ G(Fin n, edgeProb d n).real {G | IsCleanButterflyTuple t G} := h1
    calc d ^ 6 / (4 * (n : ℝ))
        = ((n : ℝ) ^ 5 / 2) * ((d / (n : ℝ)) ^ 6 / 2) := by
            rw [div_pow]; field_simp [hn_pos.ne']; ring
      _ ≤ (Fintype.card (Fin 5 ↪ Fin n) : ℝ) * ((d / (n : ℝ)) ^ 6 / 2) :=
          mul_le_mul_of_nonneg_right hcard_emb_ge (by positivity)
      _ = ∑ _t : Fin 5 ↪ Fin n, (d / (n : ℝ)) ^ 6 / 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ t : Fin 5 ↪ Fin n, G(Fin n, edgeProb d n).real {G | IsCleanButterflyTuple t G} :=
          Finset.sum_le_sum fun t _ ↦ hclean_each t
  have hEY2_le : ∑ ω : E → Bool, w ω * Y ω ^ 2 ≤ 3126 * d ^ 6 / (n : ℝ) := by
    have hYX2 : ∑ ω : E → Bool, w ω * Y ω ^ 2 ≤ ∑ ω : E → Bool, w ω * X ω ^ 2 := by
      refine Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left ?_ (hw_nn ω)
      exact pow_le_pow_left₀ (hY_nn ω) (hY_le_X ω) 2
    have hX2 : ∑ ω : E → Bool, w ω * X ω ^ 2 ≤
        3125 * d ^ 6 / (n : ℝ) + 19375 * d ^ 12 / (n : ℝ) ^ 2 :=
      butterfly_second_moment_le hn hd1 hdn
    have hrem : 19375 * d ^ 12 / (n : ℝ) ^ 2 ≤ d ^ 6 / (n : ℝ) := by
      have hd6 : 0 ≤ d ^ 6 := pow_nonneg hd0 6
      have hmul : 19375 * d ^ 12 ≤ d ^ 6 * (n : ℝ) := by
        calc 19375 * d ^ 12 = d ^ 6 * (19375 * d ^ 6) := by ring
          _ ≤ d ^ 6 * (n : ℝ) := mul_le_mul_of_nonneg_left hsmall2 hd6
      rw [div_le_div_iff₀ (pow_pos hn_pos 2) hn_pos]
      have : 19375 * d ^ 12 * (n : ℝ) ≤ d ^ 6 * (n : ℝ) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hmul hn_pos.le
      linarith [sq (n : ℝ)]
    have hcomb : 3125 * d ^ 6 / (n : ℝ) + d ^ 6 / (n : ℝ) = 3126 * d ^ 6 / (n : ℝ) := by ring
    linarith
  have hcs : (∑ ω : E → Bool, w ω * Y ω) ^ 2 ≤
      (∑ ω ∈ supp, w ω) * (∑ ω : E → Bool, w ω * Y ω ^ 2) := by
    have hsum_supp : ∑ ω : E → Bool, w ω * Y ω = ∑ ω ∈ supp, w ω * Y ω := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun ω _ hnot ↦ ?_
      have hle0 : Y ω ≤ 0 := by
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
        exact hnot
      have h0 : Y ω = 0 := le_antisymm hle0 (hY_nn ω)
      simp [h0]
    rw [hsum_supp]
    have hfac : ∑ ω ∈ supp, w ω * Y ω =
        ∑ ω ∈ supp, Real.sqrt (w ω) * (Real.sqrt (w ω) * Y ω) := by
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hw_nn ω)]
    rw [hfac]
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq supp
      (fun ω ↦ Real.sqrt (w ω)) (fun ω ↦ Real.sqrt (w ω) * Y ω)
    have hL : ∑ ω ∈ supp, (Real.sqrt (w ω)) ^ 2 = ∑ ω ∈ supp, w ω :=
      Finset.sum_congr rfl fun ω _ ↦ Real.sq_sqrt (hw_nn ω)
    have hR : ∑ ω ∈ supp, (Real.sqrt (w ω) * Y ω) ^ 2 ≤ ∑ ω : E → Bool, w ω * Y ω ^ 2 := by
      have h1 : ∑ ω ∈ supp, (Real.sqrt (w ω) * Y ω) ^ 2 = ∑ ω ∈ supp, w ω * Y ω ^ 2 :=
        Finset.sum_congr rfl fun ω _ ↦ by rw [mul_pow, Real.sq_sqrt (hw_nn ω)]
      rw [h1]
      exact Finset.sum_le_univ_sum_of_nonneg fun ω ↦ mul_nonneg (hw_nn ω) (sq_nonneg _)
    rw [hL] at hsq
    exact hsq.trans (mul_le_mul_of_nonneg_left hR (Finset.sum_nonneg fun ω _ ↦ hw_nn ω))
  have hsupp_le_prob : ∑ ω ∈ supp, w ω ≤
      G(Fin n, edgeProb d n).real
        {G : SimpleGraph (Fin n) |
          ∃ v : Fin n, neighborhoodEdgeCard G v 1 = (G.closedBallFinset v 1).card + 1} := by
    rw [binomialRandom_real_eq_bernProb, bernProb_eq_sum]
    let EvExact : Set (SimpleGraph (Fin n)) :=
      {G : SimpleGraph (Fin n) |
        ∃ v : Fin n, neighborhoodEdgeCard G v 1 = (G.closedBallFinset v 1).card + 1}
    calc ∑ ω ∈ supp, w ω
        = ∑ ω ∈ supp, ((graphEdgeEquiv (Fin n)) ⁻¹' EvExact).indicator w ω := by
          refine Finset.sum_congr rfl fun ω hω ↦ ?_
          have hpos : 0 < Set.ncard {t : Fin 5 ↪ Fin n |
              IsCleanButterflyTuple t (graphEdgeEquiv (Fin n) ω)} := by
            have hlt : 0 < Y ω := (Finset.mem_filter.mp hω).2
            dsimp only [Y] at hlt
            exact_mod_cast hlt
          obtain ⟨t, ht⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
          symm
          exact Set.indicator_of_mem (s := (graphEdgeEquiv (Fin n)) ⁻¹' EvExact)
            ⟨t 0, clean_butterfly_gives_exact_excess ht⟩ _
      _ ≤ ∑ ω : E → Bool, ((graphEdgeEquiv (Fin n)) ⁻¹' EvExact).indicator w ω :=
          Finset.sum_le_univ_sum_of_nonneg fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ hw_nn _) ω
  have hEY2_pos : 0 < 3126 * d ^ 6 / (n : ℝ) := by positivity
  have hsq_ge : (d ^ 6 / (4 * (n : ℝ))) ^ 2 ≤ (∑ ω ∈ supp, w ω) * (3126 * d ^ 6 / (n : ℝ)) := by
    calc (d ^ 6 / (4 * (n : ℝ))) ^ 2
        ≤ (∑ ω : E → Bool, w ω * Y ω) ^ 2 := pow_le_pow_left₀ (by positivity) hEY_ge 2
      _ ≤ (∑ ω ∈ supp, w ω) * (∑ ω : E → Bool, w ω * Y ω ^ 2) := hcs
      _ ≤ (∑ ω ∈ supp, w ω) * (3126 * d ^ 6 / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hEY2_le (Finset.sum_nonneg fun ω _ ↦ hw_nn ω)
  have hdiv : d ^ 6 / (50016 * (n : ℝ)) ≤ ∑ ω ∈ supp, w ω := by
    rw [← mul_le_mul_iff_left₀ hEY2_pos]
    calc d ^ 6 / (50016 * (n : ℝ)) * (3126 * d ^ 6 / (n : ℝ))
        = (d ^ 6 / (4 * (n : ℝ))) ^ 2 := by field_simp [hn_pos.ne']; ring
      _ ≤ (∑ ω ∈ supp, w ω) * (3126 * d ^ 6 / (n : ℝ)) := hsq_ge
  exact hdiv.trans hsupp_le_prob

/-- Standing-hypothesis witness for the Lemma 3 counterexample: `d(n) = log n` satisfies
`IsSubpolynomial d` and eventually `2 ≤ d(n) ≤ n`. -/
theorem log_isSubpolynomial_and_valid :
    IsSubpolynomial (fun n : ℕ ↦ Real.log (n : ℝ)) ∧
      ∀ᶠ n : ℕ in atTop, 2 ≤ Real.log (n : ℝ) ∧ Real.log (n : ℝ) ≤ (n : ℝ) := by
  constructor
  · rw [isSubpolynomial_iff]
    refine ⟨fun n : ℕ ↦ 2 / Real.sqrt (Real.log (n : ℝ)), ?_, ?_⟩
    · have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
        Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
      have hsqrt_top : Tendsto (fun n : ℕ ↦ Real.sqrt (Real.log (n : ℝ))) atTop atTop := by
        rw [Filter.tendsto_atTop]
        intro b
        filter_upwards [hlog_top.eventually (Filter.eventually_ge_atTop ((max b 0) ^ 2))] with n hn
        calc b ≤ max b 0 := le_max_left b 0
          _ = Real.sqrt ((max b 0) ^ 2) := (Real.sqrt_sq (le_max_right b 0)).symm
          _ ≤ Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_le_sqrt hn
      exact tendsto_const_nhds.div_atTop hsqrt_top
    · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hn_gt1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
      let u : ℝ := Real.sqrt (Real.log (n : ℝ))
      have hu_pos : 0 < u := Real.sqrt_pos.mpr hlog_pos
      have hu_sq : u ^ 2 = Real.log (n : ℝ) := Real.sq_sqrt hlog_pos.le
      have hexp : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
      have hprod : 2 / u * Real.log (n : ℝ) = 2 * u := by
        rw [← hu_sq]; field_simp [hu_pos.ne']
      calc Real.log (n : ℝ) = u ^ 2 := hu_sq.symm
        _ ≤ (Real.exp u) ^ 2 := pow_le_pow_left₀ hu_pos.le hexp 2
        _ = Real.exp (2 * u) := by rw [← Real.exp_nat_mul]; norm_num
        _ = Real.exp (2 / u * Real.log (n : ℝ)) := by rw [hprod]
        _ = (n : ℝ) ^ (2 / u) := by
            rw [Real.rpow_def_of_pos hn_pos, mul_comm]
  · filter_upwards [Filter.eventually_ge_atTop 8] with n hn
    have h2 : (2 : ℝ) ≤ Real.log (n : ℝ) := by
      have he2 : Real.exp 2 < 8 := by
        have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        calc Real.exp 2 = Real.exp (1 + 1) := by norm_num
          _ = Real.exp 1 * Real.exp 1 := Real.exp_add 1 1
          _ < 2.72 * 2.72 := mul_lt_mul he he.le (Real.exp_pos 1) (by norm_num)
          _ < 8 := by norm_num
      have hle : Real.exp 2 ≤ (n : ℝ) := le_trans he2.le (by exact_mod_cast hn)
      calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
        _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 2) hle
    have hle_n : Real.log (n : ℝ) ≤ (n : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n by exact_mod_cast (by omega : 0 < n))
      linarith
    exact ⟨h2, hle_n⟩

/-- **Disproof of literal Lemma 3 (`main.tex:444-474`, exact-equality version)**:
Under `d(n) = log n` (which satisfies `IsSubpolynomial d` and `2 ≤ d(n) ≤ n` eventually), for
every function `f : ℕ → ℕ → ℝ` independent of `n`, there exists `n` with `2 ≤ d(n) ≤ n` where
the probability of a `1`-neighborhood with `|E| = |V| + 1` strictly exceeds the literal Lemma 3
bound `f(1, 1) * d(n)^2 * (d(n)^3 / n)`. -/
theorem lemma_lcycles_literal_eq_counterexample (f : ℕ → ℕ → ℝ) :
    ∃ n : ℕ, 2 ≤ Real.log (n : ℝ) ∧ Real.log (n : ℝ) ≤ (n : ℝ) ∧
      f 1 1 * (Real.log (n : ℝ)) ^ (2 * 1) * ((Real.log (n : ℝ)) ^ (2 * 1 + 1) / (n : ℝ)) ^ 1 <
        G(Fin n, edgeProb (Real.log (n : ℝ)) n).real
          {G : SimpleGraph (Fin n) |
            ∃ v : Fin n, neighborhoodEdgeCard G v 1 = (G.closedBallFinset v 1).card + 1} := by
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog6_div : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 6 / (n : ℝ)) atTop (nhds 0) := by
    have h1 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 6 by norm_num)).tendsto_div_nhds_zero
    have h2 : Tendsto (fun x : ℝ ↦ (Real.log x / x ^ ((1 : ℝ) / 6)) ^ 6) atTop (nhds 0) := by
      simpa using h1.pow 6
    have hnat := h2.comp tendsto_natCast_atTop_atTop
    refine hnat.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    simp only [Function.comp_apply, div_pow]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le,
      show (1 : ℝ) / 6 * (6 : ℕ) = 1 by norm_num, Real.rpow_one]
  have hev_valid := log_isSubpolynomial_and_valid.2
  have hev_big : ∀ᶠ n : ℕ in atTop, 50016 * max (f 1 1) 0 + 1 < Real.log (n : ℝ) :=
    hlog_top.eventually (Filter.eventually_gt_atTop _)
  have hev_small : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 6 / (n : ℝ) < 1 / 19375 :=
    hlog6_div.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 19375))
  have hev_all :=
    ((hev_valid.and hev_big).and hev_small).and (Filter.eventually_ge_atTop 40)
  obtain ⟨n, ⟨⟨⟨h2, hle_n⟩, hbig⟩, hsm⟩, hn40⟩ := hev_all.exists
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hd1 : 1 ≤ Real.log (n : ℝ) := by linarith
  have hsmall2 : 19375 * (Real.log (n : ℝ)) ^ 6 ≤ (n : ℝ) := by
    have := (div_lt_iff₀ hn_pos).mp hsm
    linarith
  have hsmall1 : 9 * (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) / 2 := by
    have hpow : (Real.log (n : ℝ)) ^ 3 ≤ (Real.log (n : ℝ)) ^ 6 :=
      pow_le_pow_right₀ hd1 (by omega)
    linarith
  have hge := prob_exact_excess_one_ge hn40 hd1 hle_n hsmall1 hsmall2
  refine ⟨n, h2, hle_n, lt_of_lt_of_le ?_ hge⟩
  have hpow5_pos : 0 < (Real.log (n : ℝ)) ^ 5 / (n : ℝ) := by positivity
  have hcoeff : f 1 1 < Real.log (n : ℝ) / 50016 := by
    have hle_max : f 1 1 ≤ max (f 1 1) 0 := le_max_left _ _
    linarith
  calc f 1 1 * (Real.log (n : ℝ)) ^ (2 * 1) * ((Real.log (n : ℝ)) ^ (2 * 1 + 1) / (n : ℝ)) ^ 1
      = f 1 1 * ((Real.log (n : ℝ)) ^ 5 / (n : ℝ)) := by ring
    _ < (Real.log (n : ℝ) / 50016) * ((Real.log (n : ℝ)) ^ 5 / (n : ℝ)) :=
        mul_lt_mul_of_pos_right hcoeff hpow5_pos
    _ = (Real.log (n : ℝ)) ^ 6 / (50016 * (n : ℝ)) := by ring

/-- **Disproof of literal Lemma 3 (`main.tex:444-474`, `≥` version)**:
Immediate corollary of `lemma_lcycles_literal_eq_counterexample` for neighborhoods with
at least `m = 1` more edge than vertices. -/
theorem lemma_lcycles_literal_counterexample (f : ℕ → ℕ → ℝ) :
    ∃ n : ℕ, 2 ≤ Real.log (n : ℝ) ∧ Real.log (n : ℝ) ≤ (n : ℝ) ∧
      f 1 1 * (Real.log (n : ℝ)) ^ (2 * 1) * ((Real.log (n : ℝ)) ^ (2 * 1 + 1) / (n : ℝ)) ^ 1 <
        G(Fin n, edgeProb (Real.log (n : ℝ)) n).real
          {G : SimpleGraph (Fin n) |
            ∃ v : Fin n, (G.closedBallFinset v 1).card + 1 ≤ neighborhoodEdgeCard G v 1} := by
  obtain ⟨n, h2, hle_n, hlt⟩ := lemma_lcycles_literal_eq_counterexample f
  refine ⟨n, h2, hle_n, lt_of_lt_of_le hlt (measureReal_mono ?_ (measure_ne_top _ _))⟩
  rintro G ⟨v, hv⟩
  exact ⟨v, hv.ge⟩

end ButterflyCounterexample

end Papers.arxiv_1709_09152
