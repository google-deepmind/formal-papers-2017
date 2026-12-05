module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Glencora Borradaile, Morgan Shirley,
   "Time-dependent shortest paths in bounded treewidth graphs", arXiv:1706.01508,
   https://arxiv.org/abs/1706.01508. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1706_01508.TDGraph

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Piecewise-Linear Arrival Functions and Breakpoint Bounds

This module formalizes continuous piecewise-linear arrival functions on `[0, ∞)` and proves
the core intrinsic knot, composition, and concave lower-envelope breakpoint bounds used to
establish the Foschini–Hershberger–Suri (2014) bounds and Theorem `thm:bounds` in Borradaile
and Shirley (`arXiv:1706.01508`, Section 3):

1. **Intrinsic knot theory**: `IsPLWithKnots f S` characterizes continuous functions on `[0, ∞)`
   that are affine between consecutive knots of `S`. We prove that the intrinsic breakpoint set
   `{t | IsBreakpoint f t}` is itself the unique minimal knot set (`IsPLOnIci.exists_exact_knots`).
2. **Closure & breakpoint bounds**:
   - Composition: `breakpointCount (g.comp f) ≤ breakpointCount f + breakpointCount g`.
   - Concave lower envelope: the pointwise minimum of `m` affine functions on an open interval
     has at most `m - 1` breakpoints (`breakpointCount_finset_inf_affine_on_Ioo_le`).
   - Finite minimum of PL functions: `m` piecewise-linear functions with at most `B` breakpoints
     each have minimum with at most `m * (m * B + 1)` linear pieces.

## Main definitions

* `Papers.arxiv_1706_01508.IsPLWithKnots`, `Papers.arxiv_1706_01508.IsPLOnIci`.
* `Papers.arxiv_1706_01508.ArrivalFn.IsPiecewiseLinear`,
  `Papers.arxiv_1706_01508.ArrivalFn.pieceCount`.

## Main results

* `Papers.arxiv_1706_01508.IsPLOnIci.exists_exact_knots`.
* `Papers.arxiv_1706_01508.breakpointCount_finset_inf_affine_on_Ioo_le`.
* `Papers.arxiv_1706_01508.ncard_le_of_partition_Ioi`.
* `Papers.arxiv_1706_01508.ArrivalFn.breakpointCount_comp_le`.
* `Papers.arxiv_1706_01508.ArrivalFn.isPiecewiseLinear_and_pieceCount_finsetInf_le`.
-/

public section

namespace Papers.arxiv_1706_01508

open scoped ENNReal

/-! ### Continuous Piecewise-Linear Functions on `[0, ∞)` -/

/-- `IsPLWithKnots f S` holds when `f : ℝ → ℝ` is continuous on `[0, ∞)`, every knot in `S` is
strictly positive, and `f` is affine on every open interval `(u, v) ⊆ (0, ∞)` disjoint from `S`. -/
def IsPLWithKnots (f : ℝ → ℝ) (S : Finset ℝ) : Prop :=
  ContinuousOn f (Set.Ici 0) ∧
  (∀ x ∈ S, 0 < x) ∧
  ∀ u v : ℝ, 0 ≤ u → u < v → (∀ x ∈ S, ¬ (u < x ∧ x < v)) →
    ∃ a b : ℝ, ∀ x : ℝ, u < x → x < v → f x = a * x + b

/-- `f : ℝ → ℝ` is continuous piecewise-linear on `[0, ∞)` if it admits some finite knot set. -/
def IsPLOnIci (f : ℝ → ℝ) : Prop :=
  ∃ S : Finset ℝ, IsPLWithKnots f S

/-- Constructor for `IsPLWithKnots`. -/
theorem IsPLWithKnots.mk_of {f : ℝ → ℝ} {S : Finset ℝ}
    (hc : ContinuousOn f (Set.Ici 0)) (hp : ∀ x ∈ S, 0 < x)
    (ha : ∀ u v : ℝ, 0 ≤ u → u < v → (∀ x ∈ S, ¬ (u < x ∧ x < v)) →
      ∃ a b : ℝ, ∀ x : ℝ, u < x → x < v → f x = a * x + b) :
    IsPLWithKnots f S := by
  exact ⟨hc, hp, ha⟩

/-- Continuity of `IsPLWithKnots`. -/
theorem IsPLWithKnots.continuousOn {f : ℝ → ℝ} {S : Finset ℝ} (h : IsPLWithKnots f S) :
    ContinuousOn f (Set.Ici 0) := by
  exact h.1

/-- Positivity of knots in `IsPLWithKnots`. -/
theorem IsPLWithKnots.knots_pos {f : ℝ → ℝ} {S : Finset ℝ} (h : IsPLWithKnots f S) :
    ∀ x ∈ S, 0 < x := by
  exact h.2.1

/-- Affine piece on an open interval disjoint from knots. -/
theorem IsPLWithKnots.affine_on_Ioo {f : ℝ → ℝ} {S : Finset ℝ} (h : IsPLWithKnots f S)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hdisj : ∀ x ∈ S, ¬ (u < x ∧ x < v)) :
    ∃ a b : ℝ, ∀ x : ℝ, u < x → x < v → f x = a * x + b := by
  exact h.2.2 u v hu huv hdisj

/-- Constructor for `IsPLOnIci` from a knot set witness. -/
theorem IsPLOnIci.of_knots {f : ℝ → ℝ} {S : Finset ℝ} (h : IsPLWithKnots f S) :
    IsPLOnIci f := by
  exact ⟨S, h⟩

/-- Eliminator for `IsPLOnIci`. -/
theorem IsPLOnIci.exists_knots {f : ℝ → ℝ} (h : IsPLOnIci f) :
    ∃ S : Finset ℝ, IsPLWithKnots f S := by
  exact h

/-- Every affine function on `[0, ∞)` is piecewise-linear with empty knot set. -/
theorem isPLWithKnots_affine (a b : ℝ) : IsPLWithKnots (fun t ↦ a * t + b) ∅ := by
  refine ⟨by fun_prop, fun _ hx ↦ (Finset.notMem_empty _ hx).elim, fun _ _ _ _ _ ↦ ⟨a, b, ?_⟩⟩
  intro _ _ _
  rfl

/-- `IsPLWithKnots` is preserved by enlarging the knot set. -/
theorem IsPLWithKnots.mono {f : ℝ → ℝ} {S₁ S₂ : Finset ℝ} (h : IsPLWithKnots f S₁)
    (hsub : S₁ ⊆ S₂) (hpos : ∀ x ∈ S₂, 0 < x) : IsPLWithKnots f S₂ :=
  ⟨h.1, hpos, fun u v hu huv hdisj ↦ h.2.2 u v hu huv fun x hx ↦ hdisj x (hsub hx)⟩

/-- `IsPLWithKnots` is preserved by functions agreeing on `[0, ∞)`. -/
theorem IsPLWithKnots.congr {f g : ℝ → ℝ} {S : Finset ℝ} (hf : IsPLWithKnots f S)
    (heq : ∀ t : ℝ, 0 ≤ t → f t = g t) : IsPLWithKnots g S := by
  refine ⟨hf.1.congr fun t ht ↦ (heq t ht).symm, hf.2.1, fun u v hu huv hdisj ↦ ?_⟩
  obtain ⟨a, b, hab⟩ := hf.2.2 u v hu huv hdisj
  exact ⟨a, b, fun x hux hxv ↦ (heq x (by linarith)).symm.trans (hab x hux hxv)⟩

/-- If `f` is continuous on `[0, ∞)` and affine `a * x + b` on `(u, v)` with `0 ≤ u < v`, then
`f` also equals `a * x + b` at the endpoints `u` and `v`. -/
theorem eq_affine_on_Icc_of_Ioo {f : ℝ → ℝ} {u v a b : ℝ} (hcont : ContinuousOn f (Set.Ici 0))
    (hu : 0 ≤ u) (huv : u < v) (haff : ∀ x : ℝ, u < x → x < v → f x = a * x + b) :
    ∀ x : ℝ, u ≤ x → x ≤ v → f x = a * x + b := by
  have hcont_aff : ContinuousOn (fun x ↦ a * x + b) (Set.Ici 0) := by fun_prop
  intro x hux hxv
  rcases lt_or_eq_of_le hux with hlt1 | hx_eq
  · rcases lt_or_eq_of_le hxv with hlt2 | hx_eq
    · exact haff x hlt1 hlt2
    · -- Right endpoint `v`: limit from the left along `(u, v)`
      subst x
      have hv_mem : v ∈ Set.Ici (0 : ℝ) := show 0 ≤ v by linarith
      have hne : (nhdsWithin v (Set.Ioo u v)).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (closure_Ioo huv.ne ▸ ⟨le_of_lt huv, le_rfl⟩)
      have hsub : Set.Ioo u v ⊆ Set.Ici 0 := fun y hy ↦ show 0 ≤ y by linarith [hy.1]
      have hf_lim : Filter.Tendsto f (nhdsWithin v (Set.Ioo u v)) (nhds (f v)) :=
        (hcont v hv_mem).mono_left (nhdsWithin_mono v hsub)
      have hg_lim : Filter.Tendsto (fun y ↦ a * y + b) (nhdsWithin v (Set.Ioo u v))
          (nhds (a * v + b)) :=
        (hcont_aff v hv_mem).mono_left (nhdsWithin_mono v hsub)
      have hev : f =ᶠ[nhdsWithin v (Set.Ioo u v)] fun y ↦ a * y + b :=
        eventually_nhdsWithin_of_forall fun y hy ↦ haff y hy.1 hy.2
      exact tendsto_nhds_unique hf_lim (hg_lim.congr' hev.symm)
  · -- Left endpoint `u`: limit from the right along `(u, v)`
    subst x
    have hu_mem : u ∈ Set.Ici (0 : ℝ) := hu
    have hne : (nhdsWithin u (Set.Ioo u v)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (closure_Ioo huv.ne ▸ ⟨le_rfl, le_of_lt huv⟩)
    have hsub : Set.Ioo u v ⊆ Set.Ici 0 := fun y hy ↦ show 0 ≤ y by linarith [hy.1]
    have hf_lim : Filter.Tendsto f (nhdsWithin u (Set.Ioo u v)) (nhds (f u)) :=
      (hcont u hu_mem).mono_left (nhdsWithin_mono u hsub)
    have hg_lim : Filter.Tendsto (fun y ↦ a * y + b) (nhdsWithin u (Set.Ioo u v))
        (nhds (a * u + b)) :=
      (hcont_aff u hu_mem).mono_left (nhdsWithin_mono u hsub)
    have hev : f =ᶠ[nhdsWithin u (Set.Ioo u v)] fun y ↦ a * y + b :=
      eventually_nhdsWithin_of_forall fun y hy ↦ haff y hy.1 hy.2
    exact tendsto_nhds_unique hf_lim (hg_lim.congr' hev.symm)

/-- On an unbounded ray `(u, ∞)` disjoint from `S`, a piecewise-linear function is affine. -/
theorem IsPLWithKnots.affine_on_Ioi {f : ℝ → ℝ} {S : Finset ℝ} (hf : IsPLWithKnots f S)
    {u : ℝ} (hu : 0 ≤ u) (hdisj : ∀ x ∈ S, ¬ u < x) :
    ∃ a b : ℝ, ∀ x : ℝ, u ≤ x → f x = a * x + b := by
  obtain ⟨a, b, hab⟩ := hf.2.2 u (u + 1) hu (by linarith) fun x hx h ↦ hdisj x hx h.1
  refine ⟨a, b, fun x hux ↦ ?_⟩
  let v : ℝ := max (u + 2) (x + 1)
  have huv1 : u + 1 < v := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hxv : x < v := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  obtain ⟨a', b', hab'⟩ := hf.2.2 u v hu (by linarith) fun y hy h ↦ hdisj y hy h.1
  have hm1 : f (u + 1 / 4) = a * (u + 1 / 4) + b := hab _ (by linarith) (by linarith)
  have hm2 : f (u + 3 / 4) = a * (u + 3 / 4) + b := hab _ (by linarith) (by linarith)
  have hm1' : f (u + 1 / 4) = a' * (u + 1 / 4) + b' := hab' _ (by linarith) (by linarith)
  have hm2' : f (u + 3 / 4) = a' * (u + 3 / 4) + b' := hab' _ (by linarith) (by linarith)
  have ha : a = a' := by linarith
  have hb : b = b' := by rw [ha] at hm1; linarith
  subst ha hb
  exact eq_affine_on_Icc_of_Ioo hf.1 hu (by linarith) hab' x hux (le_of_lt hxv)

/-- Every intrinsic breakpoint of a piecewise-linear function belongs to any valid knot set. -/
theorem IsPLWithKnots.breakpoint_mem {f : ℝ → ℝ} {S : Finset ℝ} (hf : IsPLWithKnots f S)
    {t : ℝ} (hbp : IsBreakpoint f t) : t ∈ S := by
  classical
  by_contra hnot
  have ht : 0 < t := hbp.pos
  -- Find a positive radius `δ` around `t` inside `(0, ∞)` avoiding `S`
  have hne_dist : ∀ x ∈ S, 0 < |x - t| := fun x hx ↦ abs_pos.mpr (sub_ne_zero.mpr fun h ↦
    hnot (h ▸ hx))
  let δ : ℝ := if hS : S.Nonempty then
      min (t / 2) ((S.inf' hS fun x ↦ |x - t|) / 2)
    else t / 2
  have hδ : 0 < δ := by
    dsimp only [δ]
    split_ifs with hS
    · refine lt_min (by linarith) ?_
      have hpos : 0 < S.inf' hS fun x ↦ |x - t| := (Finset.lt_inf'_iff hS).mpr hne_dist
      linarith
    · linarith
  have hδ_le_half : δ ≤ t / 2 := by
    dsimp only [δ]
    split_ifs with hS
    · exact min_le_left _ _
    · exact le_rfl
  have hdisj : ∀ x ∈ S, ¬ (t - δ < x ∧ x < t + δ) := by
    intro x hx ⟨h1, h2⟩
    have hS : S.Nonempty := ⟨x, hx⟩
    have hle : δ ≤ (S.inf' hS fun y ↦ |y - t|) / 2 := by
      simp only [δ, hS, ↓reduceDIte]
      exact min_le_right _ _
    have hinf : S.inf' hS (fun y ↦ |y - t|) ≤ |x - t| := Finset.inf'_le _ hx
    have habs : |x - t| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith [hne_dist x hx]
  obtain ⟨a, b, hab⟩ := hf.2.2 (t - δ) (t + δ) (by linarith) (by linarith) hdisj
  exact not_isBreakpoint_of_affineOn (u := t - δ) (v := t + δ) (by linarith) (by linarith) hab hbp

/-- The set of intrinsic breakpoints of `f` is contained in any valid knot set `S`. -/
theorem IsPLWithKnots.breakpointSet_subset {f : ℝ → ℝ} {S : Finset ℝ} (hf : IsPLWithKnots f S) :
    {t : ℝ | IsBreakpoint f t} ⊆ (S : Set ℝ) :=
  fun _ hbp ↦ hf.breakpoint_mem hbp

/-- The breakpoint set of any piecewise-linear function is finite. -/
theorem IsPLOnIci.finite_breakpoints {f : ℝ → ℝ} (hf : IsPLOnIci f) :
    {t : ℝ | IsBreakpoint f t}.Finite := by
  obtain ⟨S, hS⟩ := hf
  exact S.finite_toSet.subset hS.breakpointSet_subset

/-- If `IsPLWithKnots f S`, then `f` is also piecewise-linear with respect to its minimal knot
set `S.filter (IsBreakpoint f)` (containing ONLY genuine breakpoints). -/
private theorem IsPLWithKnots.filter_breakpoints {f : ℝ → ℝ} {S : Finset ℝ}
    [DecidablePred (IsBreakpoint f)] (hf : IsPLWithKnots f S) :
    IsPLWithKnots f (S.filter (IsBreakpoint f)) := by
  classical
  refine ⟨hf.1, fun x hx ↦ hf.2.1 x (Finset.mem_filter.mp hx).1, ?_⟩
  intro u v hu huv hdisj
  -- Induct on the number of non-breakpoint knots of `S` lying strictly inside `(u, v)`
  suffices ∀ (k : ℕ) (u' v' : ℝ), 0 ≤ u' → u' < v' →
      (∀ x ∈ S.filter (IsBreakpoint f), ¬ (u' < x ∧ x < v')) →
      (S.filter fun x ↦ u' < x ∧ x < v').card ≤ k →
      ∃ a b : ℝ, ∀ x : ℝ, u' < x → x < v' → f x = a * x + b by
    exact this (S.filter fun x ↦ u < x ∧ x < v).card u v hu huv hdisj le_rfl
  intro k
  induction k with
  | zero =>
    intro u' v' hu' huv' _ hcard
    rw [Nat.le_zero, Finset.card_eq_zero] at hcard
    refine hf.2.2 u' v' hu' huv' fun x hx hmem ↦ ?_
    have hxin : x ∈ S.filter fun y ↦ u' < y ∧ y < v' := Finset.mem_filter.mpr ⟨hx, hmem⟩
    rw [hcard] at hxin
    exact Finset.notMem_empty x hxin
  | succ k ih =>
    intro u' v' hu' huv' hdisj' hcard
    set T := S.filter fun x ↦ u' < x ∧ x < v'
    by_cases hT : T.Nonempty
    · let m := T.min' hT
      have hm_mem : m ∈ T := T.min'_mem hT
      have hmS : m ∈ S := (Finset.mem_filter.mp hm_mem).1
      have hmu : u' < m := (Finset.mem_filter.mp hm_mem).2.1
      have hmv : m < v' := (Finset.mem_filter.mp hm_mem).2.2
      have hleft_disj : ∀ x ∈ S, ¬ (u' < x ∧ x < m) := by
        intro x hx ⟨h1, h2⟩
        have hxT : x ∈ T := Finset.mem_filter.mpr ⟨hx, h1, h2.trans hmv⟩
        exact not_lt_of_ge (T.min'_le x hxT) h2
      obtain ⟨a₁, b₁, hleft⟩ := hf.2.2 u' m hu' hmu hleft_disj
      have hright_sub : (S.filter fun x ↦ m < x ∧ x < v') ⊆ T.erase m := by
        intro x hx
        obtain ⟨hxS, hxm, hxv⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_erase.mpr ⟨ne_of_gt hxm, Finset.mem_filter.mpr ⟨hxS, hmu.trans hxm, hxv⟩⟩
      have hright_card : (S.filter fun x ↦ m < x ∧ x < v').card ≤ k := by
        have h1 := Finset.card_le_card hright_sub
        rw [Finset.card_erase_of_mem hm_mem] at h1
        omega
      have hright_disj : ∀ x ∈ S.filter (IsBreakpoint f), ¬ (m < x ∧ x < v') :=
        fun x hx ⟨h1, h2⟩ ↦ hdisj' x hx ⟨hmu.trans h1, h2⟩
      obtain ⟨a₂, b₂, hright⟩ := ih m v' (by linarith) hmv hright_disj hright_card
      have hnotbp : ¬ IsBreakpoint f m := fun hbp ↦
        hdisj' m (Finset.mem_filter.mpr ⟨hmS, hbp⟩) ⟨hmu, hmv⟩
      have ha_eq : a₁ = a₂ := by
        by_contra hne
        exact hnotbp ((isBreakpoint_of_left_right_affine_iff (by linarith) hmu hmv
          hleft hright).mpr hne)
      have hfm1 : f m = a₁ * m + b₁ :=
        eq_affine_on_Icc_of_Ioo hf.1 hu' hmu hleft m (le_of_lt hmu) le_rfl
      have hfm2 : f m = a₂ * m + b₂ :=
        eq_affine_on_Icc_of_Ioo hf.1 (by linarith) hmv hright m le_rfl (le_of_lt hmv)
      have hb_eq : b₁ = b₂ := by nlinarith
      subst ha_eq hb_eq
      refine ⟨a₁, b₁, fun x hx1 hx2 ↦ ?_⟩
      rcases lt_trichotomy x m with hlt | rfl | hgt
      · exact hleft x hx1 hlt
      · exact hfm1
      · exact hright x hgt hx2
    · rw [Finset.not_nonempty_iff_eq_empty] at hT
      refine hf.2.2 u' v' hu' huv' fun x hx hmem ↦ ?_
      have hxin : x ∈ T := Finset.mem_filter.mpr ⟨hx, hmem⟩
      rw [hT] at hxin
      exact Finset.notMem_empty x hxin

/-- For any `IsPLOnIci f`, its exact intrinsic breakpoint finset is a valid knot set. -/
theorem IsPLOnIci.exists_exact_knots {f : ℝ → ℝ} (hf : IsPLOnIci f) :
    ∃ B : Finset ℝ, IsPLWithKnots f B ∧ (B : Set ℝ) = {t : ℝ | IsBreakpoint f t} := by
  classical
  obtain ⟨S, hS⟩ := hf
  refine ⟨S.filter (IsBreakpoint f), hS.filter_breakpoints, ?_⟩
  ext t
  simp only [Finset.coe_filter, Set.mem_ofPred_eq, and_iff_right_iff_imp]
  exact hS.breakpoint_mem

/-! ### Composition of Piecewise-Linear Functions -/

/-- Composition of two monotone piecewise-linear functions on `[0, ∞)` has at most the sum of
their knot counts. -/
theorem IsPLWithKnots.comp {f g : ℝ → ℝ} {S₁ S₂ : Finset ℝ}
    (hf : IsPLWithKnots f S₁) (hf_mono : MonotoneOn f (Set.Ici 0))
    (hf_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ f t) (hg : IsPLWithKnots g S₂) :
    ∃ S : Finset ℝ, IsPLWithKnots (g ∘ f) S ∧ S.card ≤ S₁.card + S₂.card := by
  classical
  let thresh : ℝ → ℝ := fun y ↦ sInf {t : ℝ | 0 ≤ t ∧ y ≤ f t}
  let S_pull : Finset ℝ := (S₂.image thresh).filter (0 < ·)
  let S : Finset ℝ := S₁ ∪ S_pull
  have hcard : S.card ≤ S₁.card + S₂.card := by
    calc
      S.card ≤ S₁.card + S_pull.card := Finset.card_union_le S₁ S_pull
      _ ≤ S₁.card + (S₂.image thresh).card := Nat.add_le_add_left (Finset.card_filter_le _ _) _
      _ ≤ S₁.card + S₂.card := Nat.add_le_add_left Finset.card_image_le _
  refine ⟨S, ⟨hg.1.comp hf.1 (fun t ht ↦ hf_nn t ht), ?_, ?_⟩, hcard⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · exact hf.2.1 x hx1
    · exact (Finset.mem_filter.mp hx2).2
  · intro u v hu huv hdisj
    have hdisj1 : ∀ x ∈ S₁, ¬ (u < x ∧ x < v) :=
      fun x hx ↦ hdisj x (Finset.mem_union_left _ hx)
    obtain ⟨a, b, hab⟩ := hf.2.2 u v hu huv hdisj1
    -- Since `f` is monotone on `[0, ∞)` and affine `a * x + b` on `(u, v)`, `0 ≤ a`
    have ha_nn : 0 ≤ a := by
      have hm1 := hab ((2 * u + v) / 3) (by linarith) (by linarith)
      have hm2 := hab ((u + 2 * v) / 3) (by linarith) (by linarith)
      have hle := hf_mono (show (0 : ℝ) ≤ (2 * u + v) / 3 by linarith)
        (show (0 : ℝ) ≤ (u + 2 * v) / 3 by linarith) (by linarith)
      nlinarith
    rcases eq_or_lt_of_le ha_nn with rfl | ha_pos
    · -- Constant piece `f x = b` on `(u, v)`: composition is constant
      refine ⟨0, g b, fun x hux hxv ↦ ?_⟩
      simp only [Function.comp_apply, hab x hux hxv, zero_mul, zero_add]
    · -- Strictly increasing piece: `(a * u + b, a * v + b)` is disjoint from `S₂`
      have hau_nn : 0 ≤ a * u + b := by
        have := eq_affine_on_Icc_of_Ioo hf.1 hu huv hab u le_rfl (le_of_lt huv)
        rw [← this]
        exact hf_nn u hu
      have hdisj2 : ∀ y ∈ S₂, ¬ (a * u + b < y ∧ y < a * v + b) := by
        intro y hy ⟨hy1, hy2⟩
        let t0 : ℝ := (y - b) / a
        have ht0_u : u < t0 := by
          dsimp only [t0]
          rw [lt_div_iff₀ ha_pos]
          linarith
        have ht0_v : t0 < v := by
          dsimp only [t0]
          rw [div_lt_iff₀ ha_pos]
          linarith
        have ht0_pos : 0 < t0 := by linarith
        have hft0 : f t0 = y := by
          rw [hab t0 ht0_u ht0_v]
          dsimp only [t0]
          field_simp [ne_of_gt ha_pos]
          ring
        -- Show `thresh y = t0`
        have hthresh_eq : thresh y = t0 := by
          apply le_antisymm
          · exact csInf_le ⟨0, fun t ht ↦ ht.1⟩ ⟨le_of_lt ht0_pos, le_of_eq hft0.symm⟩
          · refine le_csInf ⟨t0, le_of_lt ht0_pos, le_of_eq hft0.symm⟩ fun t ⟨ht0, hyt⟩ ↦ ?_
            by_contra hlt
            push Not at hlt
            -- Pick `t'` strictly between `max u t` and `t0`
            let t' : ℝ := (max u t + t0) / 2
            have ht'_def : t' = (max u t + t0) / 2 := rfl
            have hlt1 : u < t' := by
              have : u ≤ max u t := le_max_left u t
              linarith
            have hlt2 : t < t' := by
              have : t ≤ max u t := le_max_right u t
              linarith
            have hlt3 : t' < t0 := by
              have : max u t < t0 := max_lt ht0_u hlt
              linarith
            have hft' : f t' < y := by
              rw [hab t' hlt1 (hlt3.trans ht0_v), ← hft0, hab t0 ht0_u ht0_v]
              nlinarith
            have hmono_tt' : f t ≤ f t' := hf_mono ht0 (show 0 ≤ t' by linarith) (le_of_lt hlt2)
            linarith
        have hmem_S : t0 ∈ S := Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨y, hy, hthresh_eq⟩, ht0_pos⟩)
        exact hdisj t0 hmem_S ⟨ht0_u, ht0_v⟩
      obtain ⟨c, d, hcd⟩ := hg.2.2 (a * u + b) (a * v + b) hau_nn (by nlinarith) hdisj2
      refine ⟨c * a, c * b + d, fun x hux hxv ↦ ?_⟩
      simp only [Function.comp_apply, hab x hux hxv]
      rw [hcd (a * x + b) (by nlinarith) (by nlinarith)]
      ring

/-! ### Concave Lower Envelope of Affine Functions -/

/-- The pointwise minimum of a nonempty finite set of affine functions is piecewise-linear on
`[0, ∞)`. -/
theorem isPLOnIci_finset_inf_affine {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (a b : ι → ℝ) :
    IsPLOnIci (fun t ↦ s.inf' hs fun i ↦ a i * t + b i) := by
  classical
  let h : ℝ → ℝ := fun t ↦ s.inf' hs fun i ↦ a i * t + b i
  have hcont : ContinuousOn h (Set.Ici 0) := by
    refine Continuous.continuousOn ?_
    induction hs using Finset.Nonempty.cons_induction with
    | singleton i =>
      have : (fun x ↦ ({i} : Finset ι).inf' (Finset.singleton_nonempty i) fun j ↦ a j * x + b j) =
          fun x ↦ a i * x + b i := by
        ext x; exact Finset.inf'_singleton (f := fun j ↦ a j * x + b j)
      rw [show h = _ from this]
      fun_prop
    | cons i t hi ht ih =>
      have : (fun x ↦ (Finset.cons i t hi).inf' ⟨i, Finset.mem_cons_self i t⟩ fun j ↦
          a j * x + b j) =
          fun x ↦ min (a i * x + b i) (t.inf' ht fun j ↦ a j * x + b j) := by
        ext x; exact Finset.inf'_cons ht (fun j ↦ a j * x + b j)
      rw [show h = _ from this]
      exact Continuous.min (by fun_prop) ih
  let pairSet : Finset ℝ :=
    ((s ×ˢ s).image fun p ↦ (b p.2 - b p.1) / (a p.1 - a p.2)).filter (0 < ·)
  refine ⟨pairSet, hcont, fun x hx ↦ (Finset.mem_filter.mp hx).2, ?_⟩
  intro u v hu huv hdisj
  let m : ℝ := (u + v) / 2
  have hm_def : m = (u + v) / 2 := rfl
  have hmu : u < m := by linarith
  have hmv : m < v := by linarith
  obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image s (fun i ↦ a i * m + b i) hs
  refine ⟨a i₀, b i₀, fun x hux hxv ↦ ?_⟩
  apply le_antisymm
  · exact Finset.inf'_le (f := fun i ↦ a i * x + b i) hi₀
  · refine Finset.le_inf' hs _ fun j hj ↦ ?_
    by_contra hlt
    push Not at hlt
    have hdiff_m : 0 ≤ (a j * m + b j) - (a i₀ * m + b i₀) := sub_nonneg.mpr (hmin j hj)
    have hdiff_x : (a j * x + b j) - (a i₀ * x + b i₀) < 0 := sub_neg.mpr hlt
    have ha_ne : a i₀ ≠ a j := by
      intro heq
      rw [heq] at hdiff_m hdiff_x
      linarith
    have ha_sub_ne : a i₀ - a j ≠ 0 := sub_ne_zero.mpr ha_ne
    let t_int : ℝ := (b j - b i₀) / (a i₀ - a j)
    have ht_eq : a i₀ * t_int + b i₀ = a j * t_int + b j := by
      dsimp only [t_int]
      field_simp [ha_sub_ne]
      ring
    -- `t_int` lies strictly between `m` and `x`, hence in `(u, v)`
    have ht_between : (m ≤ t_int ∧ t_int < x) ∨ (x < t_int ∧ t_int ≤ m) := by
      have h1 : (a j - a i₀) * (m - t_int) ≥ 0 := by
        have : (a j - a i₀) * (m - t_int) = (a j * m + b j) - (a i₀ * m + b i₀) := by linarith
        linarith
      have h2 : (a j - a i₀) * (x - t_int) < 0 := by
        have : (a j - a i₀) * (x - t_int) = (a j * x + b j) - (a i₀ * x + b i₀) := by linarith
        linarith
      rcases lt_or_gt_of_ne ha_ne with hlt_a | hgt_a
      · right; exact ⟨by nlinarith, by nlinarith⟩
      · left; exact ⟨by nlinarith, by nlinarith⟩
    have ht_u : u < t_int := by rcases ht_between with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    have ht_v : t_int < v := by rcases ht_between with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
    have ht_pos : 0 < t_int := by linarith
    have ht_mem : t_int ∈ pairSet := Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨(i₀, j), Finset.mem_product.mpr ⟨hi₀, hj⟩, rfl⟩, ht_pos⟩
    exact hdisj t_int ht_mem ⟨ht_u, ht_v⟩

/-- **Concave Lower Envelope Bound**: on any open interval `(u, v) ⊆ (0, ∞)`, the pointwise
minimum of `s.card` affine functions has at most `s.card - 1` breakpoints. -/
theorem breakpointCount_finset_inf_affine_on_Ioo_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (a b : ι → ℝ) {u v : ℝ} (hu : 0 ≤ u) :
    ({t : ℝ | u < t ∧ t < v ∧ IsBreakpoint (fun x ↦ s.inf' hs fun i ↦ a i * x + b i) t}).ncard ≤
      s.card - 1 := by
  classical
  let h : ℝ → ℝ := fun x ↦ s.inf' hs fun i ↦ a i * x + b i
  obtain ⟨B_all, hB_pl, hB_eq⟩ := (isPLOnIci_finset_inf_affine s hs a b).exists_exact_knots
  let B : Finset ℝ := B_all.filter fun t ↦ u < t ∧ t < v
  have hB_coe : (B : Set ℝ) = {t : ℝ | u < t ∧ t < v ∧ IsBreakpoint h t} := by
    ext t
    simp only [B, Finset.coe_filter, Set.mem_ofPred_eq]
    have hmem : t ∈ B_all ↔ IsBreakpoint h t := by
      rw [← Finset.mem_coe, hB_eq]; rfl
    rw [hmem]
    tauto
  rw [← hB_coe, Set.ncard_coe_finset]
  -- Helper: on any open subinterval `(p, q)` with `0 ≤ p < q` where `h` is affine, it agrees with
  -- some `i ∈ s` at the midpoint and has slope `a i`
  have hpiece_exists : ∀ {p q : ℝ}, 0 ≤ p → p < q →
      (∀ x ∈ B_all, ¬ (p < x ∧ x < q)) →
      ∃ i ∈ s, ∀ x : ℝ, p ≤ x → x ≤ q → h x = a i * x + b i := by
    intro p q hp hpq hdisj
    obtain ⟨c, d, hcd⟩ := hB_pl.2.2 p q hp hpq hdisj
    -- Pick two points inside `(p, q)` where `h` is realized; by pigeonhole across `s`
    -- even simpler: `h` is attained on `s` at `s.card + 1` points in `(p, q)`, so some `i ∈ s`
    -- agrees with `c * x + d` at two distinct points, forcing `a i = c` and `b i = d`!
    let pts : Fin (s.card + 1) → ℝ := fun k ↦ p + ((k.1 + 1 : ℝ) / (s.card + 2 : ℝ)) * (q - p)
    have hpts_mem : ∀ k : Fin (s.card + 1), p < pts k ∧ pts k < q := by
      intro k
      have hpos : (0 : ℝ) < (s.card + 2 : ℝ) := by positivity
      have h1 : (0 : ℝ) < (k.1 + 1 : ℝ) / (s.card + 2 : ℝ) := by positivity
      have h2 : (k.1 + 1 : ℝ) / (s.card + 2 : ℝ) < 1 := by
        rw [div_lt_one hpos]
        have hk : k.1 < s.card + 1 := k.2
        exact_mod_cast (by omega : k.1 + 1 < s.card + 2)
      exact ⟨by nlinarith, by nlinarith⟩
    have hpts_inj : Function.Injective pts := by
      intro k₁ k₂ heq
      dsimp only [pts] at heq
      have hpos : (0 : ℝ) < (s.card + 2 : ℝ) := by positivity
      have hqp : q - p ≠ 0 := ne_of_gt (sub_pos.mpr hpq)
      have hdiv : ((k₁.1 + 1 : ℝ) / (s.card + 2 : ℝ)) = ((k₂.1 + 1 : ℝ) / (s.card + 2 : ℝ)) :=
        mul_right_cancel₀ hqp (add_left_cancel heq)
      have hnum : (k₁.1 + 1 : ℝ) = (k₂.1 + 1 : ℝ) :=
        (div_left_inj₀ (ne_of_gt hpos)).mp hdiv
      have hnat : k₁.1 = k₂.1 := by exact_mod_cast (add_right_cancel hnum)
      exact Fin.ext hnat
    have hchoose : ∀ k : Fin (s.card + 1), ∃ i ∈ s, h (pts k) = a i * pts k + b i := by
      intro k
      obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image s (fun j ↦ a j * pts k + b j) hs
      refine ⟨i, hi, le_antisymm (Finset.inf'_le _ hi) (Finset.le_inf' hs _ hmin)⟩
    choose idx hidx_mem hidx_eq using hchoose
    have hcard_lt : s.card < (Finset.univ : Finset (Fin (s.card + 1))).card := by
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨k₁, _, k₂, _, hkne, heq_idx⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt fun k _ ↦ hidx_mem k
    let i := idx k₁
    have hi : i ∈ s := hidx_mem k₁
    have heq1 : a i * pts k₁ + b i = c * pts k₁ + d :=
      (hidx_eq k₁).symm.trans (hcd _ (hpts_mem k₁).1 (hpts_mem k₁).2)
    have heq2 : a i * pts k₂ + b i = c * pts k₂ + d := by
      rw [show i = idx k₂ from heq_idx]
      exact (hidx_eq k₂).symm.trans (hcd _ (hpts_mem k₂).1 (hpts_mem k₂).2)
    have hpt_ne : pts k₁ ≠ pts k₂ := fun h' ↦ hkne (hpts_inj h')
    have hac : a i = c := by
      have hsub : (a i - c) * (pts k₁ - pts k₂) = 0 := by linarith
      rcases mul_eq_zero.mp hsub with h0 | h0
      · linarith
      · exact (hpt_ne (sub_eq_zero.mp h0)).elim
    have hbd : b i = d := by rw [hac] at heq1; linarith
    refine ⟨i, hi, fun x hpx hxq ↦ ?_⟩
    rw [hac, hbd]
    exact eq_affine_on_Icc_of_Ioo hB_pl.1 hp hpq hcd x hpx hxq
  -- For each breakpoint `t ∈ B`, find left and right realizing indices `iL t, iR t ∈ s`
  have hLR : ∀ t ∈ B, ∃ iL ∈ s, ∃ iR ∈ s,
      h t = a iL * t + b iL ∧ h t = a iR * t + b iR ∧ a iR < a iL := by
    intro t htB
    have ht_all : t ∈ B_all := (Finset.mem_filter.mp htB).1
    have htu : u < t := (Finset.mem_filter.mp htB).2.1
    have htv : t < v := (Finset.mem_filter.mp htB).2.2
    have ht_bp : IsBreakpoint h t := by
      have : t ∈ (B_all : Set ℝ) := ht_all
      rwa [hB_eq] at this
    -- Find an open neighborhood `(t - δ, t + δ) ⊆ (u, v)` containing no OTHER element of `B_all`
    let B' := B_all.erase t
    let δ : ℝ := if hB' : B'.Nonempty then
        min (min (t - u) (v - t)) (B'.inf' hB' fun x ↦ |x - t|) / 2
      else min (t - u) (v - t) / 2
    have hδ : 0 < δ := by
      dsimp only [δ]
      split_ifs with hB'
      · have h1 : 0 < min (t - u) (v - t) := lt_min (by linarith) (by linarith)
        have h2 : 0 < B'.inf' hB' fun x ↦ |x - t| :=
          (Finset.lt_inf'_iff hB').mpr fun x hx ↦
            abs_pos.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hx))
        have h3 := lt_min h1 h2
        linarith
      · have h1 : 0 < min (t - u) (v - t) := lt_min (by linarith) (by linarith)
        linarith
    have hδ_le : δ ≤ min (t - u) (v - t) / 2 := by
      dsimp only [δ]
      split_ifs with hB'
      · have := min_le_left (min (t - u) (v - t)) (B'.inf' hB' fun x ↦ |x - t|)
        linarith
      · exact le_rfl
    have htu' : 0 ≤ t - δ := by linarith [min_le_left (t - u) (v - t)]
    have hdisjL : ∀ x ∈ B_all, ¬ (t - δ < x ∧ x < t) := by
      intro x hx ⟨h1, h2⟩
      have hx' : x ∈ B' := Finset.mem_erase.mpr ⟨ne_of_lt h2, hx⟩
      have hB' : B'.Nonempty := ⟨x, hx'⟩
      have hle : δ ≤ (B'.inf' hB' fun y ↦ |y - t|) / 2 := by
        simp only [δ, hB', ↓reduceDIte]
        have := min_le_right (min (t - u) (v - t)) (B'.inf' hB' fun y ↦ |y - t|)
        linarith
      have hinf := Finset.inf'_le (f := fun y ↦ |y - t|) hx'
      have habs : |x - t| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
      have hpos : 0 < |x - t| := abs_pos.mpr (sub_ne_zero.mpr (ne_of_lt h2))
      linarith
    have hdisjR : ∀ x ∈ B_all, ¬ (t < x ∧ x < t + δ) := by
      intro x hx ⟨h1, h2⟩
      have hx' : x ∈ B' := Finset.mem_erase.mpr ⟨ne_of_gt h1, hx⟩
      have hB' : B'.Nonempty := ⟨x, hx'⟩
      have hle : δ ≤ (B'.inf' hB' fun y ↦ |y - t|) / 2 := by
        simp only [δ, hB', ↓reduceDIte]
        have := min_le_right (min (t - u) (v - t)) (B'.inf' hB' fun y ↦ |y - t|)
        linarith
      have hinf := Finset.inf'_le (f := fun y ↦ |y - t|) hx'
      have habs : |x - t| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
      have hpos : 0 < |x - t| := abs_pos.mpr (sub_ne_zero.mpr (ne_of_gt h1))
      linarith
    obtain ⟨iL, hiL, hL⟩ := hpiece_exists htu' (by linarith) hdisjL
    obtain ⟨iR, hiR, hR⟩ := hpiece_exists (by linarith) (by linarith) hdisjR
    have hne : a iL ≠ a iR :=
      (isBreakpoint_of_left_right_affine_iff (by linarith) (by linarith) (by linarith)
        (fun x hx1 hx2 ↦ hL x (le_of_lt hx1) (le_of_lt hx2))
        (fun x hx1 hx2 ↦ hR x (le_of_lt hx1) (le_of_lt hx2))).mp ht_bp
    have hle_slope : a iR ≤ a iL := by
      have h1 : h (t + δ) = a iR * (t + δ) + b iR := hR (t + δ) (by linarith) le_rfl
      have h2 : h (t + δ) ≤ a iL * (t + δ) + b iL := Finset.inf'_le _ hiL
      have h3 : h t = a iL * t + b iL := hL t (by linarith) le_rfl
      have h4 : h t = a iR * t + b iR := hR t le_rfl (by linarith)
      nlinarith
    exact ⟨iL, hiL, iR, hiR, hL t (by linarith) le_rfl, hR t le_rfl (by linarith),
      lt_of_le_of_ne hle_slope hne.symm⟩
  -- If `B` is empty, `0 ≤ s.card - 1` trivially; otherwise map `B` injectively into
  -- `(s.image a).erase (a iL_min)`!
  by_cases hBne : B.Nonempty
  · choose iL hiL iR hiR hL_eq hR_eq hslope_lt using hLR
    -- Strict antitone property of `t ↦ a (iR t)` on `B`
    have hanti : ∀ t₁ (ht₁ : t₁ ∈ B) t₂ (ht₂ : t₂ ∈ B), t₁ < t₂ →
        a (iR t₂ ht₂) < a (iR t₁ ht₁) := by
      intro t₁ ht₁ t₂ ht₂ hlt
      have h1 : h t₂ ≤ a (iR t₁ ht₁) * t₂ + b (iR t₁ ht₁) := Finset.inf'_le _ (hiR t₁ ht₁)
      have h2 : h t₁ ≤ a (iL t₂ ht₂) * t₁ + b (iL t₂ ht₂) := Finset.inf'_le _ (hiL t₂ ht₂)
      have h3 := hR_eq t₁ ht₁
      have h4 := hL_eq t₂ ht₂
      have hle_mid : a (iL t₂ ht₂) ≤ a (iR t₁ ht₁) := by nlinarith
      exact (hslope_lt t₂ ht₂).trans_le hle_mid
    let t₀ := B.min' hBne
    have ht₀ : t₀ ∈ B := B.min'_mem hBne
    let topSlope : ℝ := a (iL t₀ ht₀)
    have htop_mem : topSlope ∈ s.image a := Finset.mem_image.mpr ⟨iL t₀ ht₀, hiL t₀ ht₀, rfl⟩
    let φ : B → ℝ := fun t ↦ a (iR t.1 t.2)
    have hφ_inj : Function.Injective φ := by
      rintro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ heq
      rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
      · exact (ne_of_lt (hanti t₁ ht₁ t₂ ht₂ hlt) heq.symm).elim
      · rfl
      · exact (ne_of_lt (hanti t₂ ht₂ t₁ ht₁ hgt) heq).elim
    have hφ_mem : ∀ t : B, φ t ∈ (s.image a).erase topSlope := by
      intro ⟨t, ht⟩
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_image.mpr ⟨iR t ht, hiR t ht, rfl⟩⟩
      rcases eq_or_lt_of_le (B.min'_le t ht) with heq | hlt
      · have htt₀ : t = t₀ := heq.symm
        subst htt₀
        exact ne_of_lt (hslope_lt t₀ ht₀)
      · exact ne_of_lt ((hanti t₀ ht₀ t ht hlt).trans (hslope_lt t₀ ht₀))
    have hcard_le : B.card ≤ ((s.image a).erase topSlope).card := by
      refine Finset.card_le_card_of_injOn (fun t ↦ if ht : t ∈ B then φ ⟨t, ht⟩ else 0)
        (fun t ht ↦ ?_) (fun t₁ ht₁ t₂ ht₂ heq ↦ ?_)
      · have ht' : t ∈ B := Finset.mem_coe.mp ht
        simp only [ht', ↓reduceDIte]
        exact Finset.mem_coe.mpr (hφ_mem ⟨t, ht'⟩)
      · have ht₁' : t₁ ∈ B := Finset.mem_coe.mp ht₁
        have ht₂' : t₂ ∈ B := Finset.mem_coe.mp ht₂
        simp only [ht₁', ht₂', ↓reduceDIte] at heq
        exact congrArg Subtype.val (hφ_inj heq)
    rw [Finset.card_erase_of_mem htop_mem] at hcard_le
    have himg : (s.image a).card ≤ s.card := Finset.card_image_le
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hBne
    rw [hBne, Finset.card_empty]
    exact Nat.zero_le _

/-! ### Finite Minimum of Piecewise-Linear Functions -/

/-- Partitioning `(0, ∞)` by a finite set of positive points `U` splits `{t | P t}` into at most
`U.card` points in `U` plus `U.card + 1` open intervals disjoint from `U`. -/
theorem ncard_le_of_partition_Ioi (U : Finset ℝ) (hU_pos : ∀ x ∈ U, 0 < x)
    (P : ℝ → Prop) (hP_pos : ∀ t, P t → 0 < t)
    {M : ℕ}
    (hIoo : ∀ u v : ℝ, 0 ≤ u → u < v → (∀ x ∈ U, ¬ (u < x ∧ x < v)) →
      ({t : ℝ | u < t ∧ t < v ∧ P t}).Finite ∧ ({t : ℝ | u < t ∧ t < v ∧ P t}).ncard ≤ M)
    (hIoi : ∀ u : ℝ, 0 ≤ u → (∀ x ∈ U, ¬ u < x) →
      ({t : ℝ | u < t ∧ P t}).Finite ∧ ({t : ℝ | u < t ∧ P t}).ncard ≤ M) :
    {t : ℝ | P t}.Finite ∧ {t : ℝ | P t}.ncard ≤ U.card + (U.card + 1) * M := by
  classical
  -- Induct on `U.card` by peeling off the minimum element of `U` (starting at lower bound `a ≥ 0`)
  suffices ∀ (k : ℕ) (a : ℝ) (W : Finset ℝ), 0 ≤ a → (∀ x ∈ W, a < x) → W.card ≤ k →
      (∀ u v : ℝ, a ≤ u → u < v → (∀ x ∈ W, ¬ (u < x ∧ x < v)) →
        ({t : ℝ | u < t ∧ t < v ∧ P t}).Finite ∧ ({t : ℝ | u < t ∧ t < v ∧ P t}).ncard ≤ M) →
      (∀ u : ℝ, a ≤ u → (∀ x ∈ W, ¬ u < x) →
        ({t : ℝ | u < t ∧ P t}).Finite ∧ ({t : ℝ | u < t ∧ P t}).ncard ≤ M) →
      ({t : ℝ | a < t ∧ P t}).Finite ∧
        ({t : ℝ | a < t ∧ P t}).ncard ≤ W.card + (W.card + 1) * M by
    have h0 := this U.card 0 U le_rfl hU_pos le_rfl hIoo hIoi
    have heq : {t : ℝ | 0 < t ∧ P t} = {t : ℝ | P t} := by
      ext t; simp only [Set.mem_ofPred_eq, and_iff_right_iff_imp]; exact hP_pos t
    rwa [heq] at h0
  intro k
  induction k with
  | zero =>
    intro a W ha _ hcard _ hIoi'
    rw [Nat.le_zero, Finset.card_eq_zero] at hcard
    subst hcard
    have h := hIoi' a le_rfl fun _ hx ↦ (Finset.notMem_empty _ hx).elim
    simpa only [Finset.card_empty, zero_add, one_mul] using h
  | succ k ih =>
    intro a W ha hW hcard hIoo' hIoi'
    by_cases hWne : W.Nonempty
    · let m := W.min' hWne
      have hm : m ∈ W := W.min'_mem hWne
      have ham : a < m := hW m hm
      let W' := W.erase m
      have hW'_pos : ∀ x ∈ W', m < x := fun x hx ↦
        lt_of_le_of_ne (W.min'_le x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx).symm
      have hW'_card : W'.card ≤ k := by
        rw [Finset.card_erase_of_mem hm]; omega
      have hIoo_L : ({t : ℝ | a < t ∧ t < m ∧ P t}).Finite ∧
          ({t : ℝ | a < t ∧ t < m ∧ P t}).ncard ≤ M :=
        hIoo' a m le_rfl ham fun x hx ⟨_, hxm⟩ ↦ not_lt_of_ge (W.min'_le x hx) hxm
      have hrec := ih m W' (le_of_lt (ha.trans_lt ham)) hW'_pos hW'_card
        (fun u v hum huv hdisj ↦ hIoo' u v (le_of_lt (ham.trans_le hum)) huv fun x hx ⟨h1, h2⟩ ↦
          hdisj x (Finset.mem_erase.mpr ⟨ne_of_gt (lt_of_le_of_lt hum h1), hx⟩) ⟨h1, h2⟩)
        (fun u hum hdisj ↦ hIoi' u (le_of_lt (ham.trans_le hum)) fun x hx hux ↦
          hdisj x (Finset.mem_erase.mpr ⟨ne_of_gt (lt_of_le_of_lt hum hux), hx⟩) hux)
      have hsub : {t : ℝ | a < t ∧ P t} ⊆
          {t : ℝ | a < t ∧ t < m ∧ P t} ∪ ({m} ∪ {t : ℝ | m < t ∧ P t}) := by
        intro t ⟨hat, hPt⟩
        rcases lt_trichotomy t m with hlt | rfl | hgt
        · exact Or.inl ⟨hat, hlt, hPt⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨hgt, hPt⟩)
      have hfin_rhs : ({t : ℝ | a < t ∧ t < m ∧ P t} ∪ ({m} ∪ {t : ℝ | m < t ∧ P t})).Finite :=
        hIoo_L.1.union ((Set.finite_singleton m).union hrec.1)
      refine ⟨hfin_rhs.subset hsub, ?_⟩
      have h1 := Set.ncard_le_ncard hsub hfin_rhs
      have h2 := Set.ncard_union_le {t : ℝ | a < t ∧ t < m ∧ P t} ({m} ∪ {t : ℝ | m < t ∧ P t})
      have h3 := Set.ncard_union_le ({m} : Set ℝ) {t : ℝ | m < t ∧ P t}
      rw [Set.ncard_singleton] at h3
      have hcard_W : W.card = W'.card + 1 := by
        rw [Finset.card_erase_of_mem hm]
        have : 1 ≤ W.card := Finset.card_pos.mpr hWne
        omega
      calc
        {t : ℝ | a < t ∧ P t}.ncard
            ≤ {t : ℝ | a < t ∧ t < m ∧ P t}.ncard + (1 + {t : ℝ | m < t ∧ P t}.ncard) := by
              omega
        _ ≤ M + (1 + (W'.card + (W'.card + 1) * M)) := by omega
        _ = W.card + (W.card + 1) * M := by rw [hcard_W]; ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hWne
      subst hWne
      have h := hIoi' a le_rfl fun _ hx ↦ (Finset.notMem_empty _ hx).elim
      simpa only [Finset.card_empty, zero_add, one_mul] using h

/-- The pointwise minimum of `s.card` piecewise-linear functions with at most `B` breakpoints
each is piecewise-linear with at most `s.card * (s.card * B + 1) - 1` breakpoints
(i.e. at most `s.card * (s.card * B + 1)` pieces). -/
theorem isPLOnIci_and_breakpointCount_finset_inf_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (F : ι → ℝ → ℝ) (B : ℕ)
    (hF : ∀ i ∈ s, ∃ K : Finset ℝ, IsPLWithKnots (F i) K ∧ K.card ≤ B) :
    IsPLOnIci (fun t ↦ s.inf' hs fun i ↦ F i t) ∧
      ({t : ℝ | IsBreakpoint (fun x ↦ s.inf' hs fun i ↦ F i x) t}).ncard + 1 ≤
        s.card * (s.card * B + 1) := by
  classical
  let h : ℝ → ℝ := fun t ↦ s.inf' hs fun i ↦ F i t
  choose K hK_pl hK_card using fun i : s ↦ hF i.1 i.2
  let U : Finset ℝ := s.attach.biUnion K
  have hU_pos : ∀ x ∈ U, 0 < x := by
    intro x hx
    obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx
    exact (hK_pl i).2.1 x hxi
  have hU_card : U.card ≤ s.card * B := by
    calc
      U.card ≤ ∑ i ∈ s.attach, (K i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ s.attach, B := Finset.sum_le_sum fun i _ ↦ hK_card i
      _ = s.card * B := by rw [Finset.sum_const, Finset.card_attach, smul_eq_mul]
  -- Continuity of `h` on `[0, ∞)`
  have hcont : ContinuousOn h (Set.Ici 0) := by
    have hcont_i : ∀ i ∈ s, ContinuousOn (F i) (Set.Ici 0) := fun i hi ↦ (hK_pl ⟨i, hi⟩).1
    clear hK_pl hK_card K U hU_pos hU_card hF
    induction hs using Finset.Nonempty.cons_induction with
    | singleton i =>
      simpa only [h, Finset.inf'_singleton] using hcont_i i (Finset.mem_singleton_self i)
    | cons i t hi ht ih =>
      have heq : (fun x ↦ (Finset.cons i t hi).inf' ⟨i, Finset.mem_cons_self i t⟩ fun j ↦ F j x) =
          fun x ↦ min (F i x) (t.inf' ht fun j ↦ F j x) := by
        ext x; exact Finset.inf'_cons ht (fun j ↦ F j x)
      rw [show h = _ from heq]
      exact fun x hx ↦ (hcont_i i (Finset.mem_cons_self i t) x hx).min
        (ih (fun j hj ↦ hcont_i j (Finset.mem_cons_of_mem hj)) x hx)
  -- On any open interval `(u, v)` disjoint from `U`, `h` agrees with a min of `s.card` affine fns
  have hIoo_aff : ∀ u v : ℝ, 0 ≤ u → u < v → (∀ x ∈ U, ¬ (u < x ∧ x < v)) →
      ∃ a b : s → ℝ, ∀ x : ℝ, u < x → x < v →
        h x = s.attach.inf' (Finset.attach_nonempty_iff.mpr hs) fun i ↦ a i * x + b i := by
    intro u v hu huv hdisj
    have hall : ∀ i : s, ∃ a b : ℝ, ∀ x : ℝ, u < x → x < v → F i.1 x = a * x + b := fun i ↦
      (hK_pl i).2.2 u v hu huv fun x hx ↦
        hdisj x (Finset.mem_biUnion.mpr ⟨i, Finset.mem_attach _ _, hx⟩)
    choose a b hab using hall
    refine ⟨a, b, fun x hux hxv ↦ ?_⟩
    dsimp only [h]
    apply le_antisymm
    · refine Finset.le_inf' _ _ fun i _ ↦ ?_
      rw [← hab i x hux hxv]
      exact Finset.inf'_le (f := fun j ↦ F j x) i.2
    · refine Finset.le_inf' hs _ fun j hj ↦ ?_
      have hle := Finset.inf'_le (s := s.attach)
        (f := fun i : s ↦ a i * x + b i) (Finset.mem_attach _ ⟨j, hj⟩)
      rwa [← hab ⟨j, hj⟩ x hux hxv] at hle
  -- Same on `(u, ∞)` disjoint from `U`
  have hIoi_aff : ∀ u : ℝ, 0 ≤ u → (∀ x ∈ U, ¬ u < x) →
      ∃ a b : s → ℝ, ∀ x : ℝ, u < x →
        h x = s.attach.inf' (Finset.attach_nonempty_iff.mpr hs) fun i ↦ a i * x + b i := by
    intro u hu hdisj
    have hall : ∀ i : s, ∃ a b : ℝ, ∀ x : ℝ, u ≤ x → F i.1 x = a * x + b := fun i ↦
      (hK_pl i).affine_on_Ioi hu fun x hx ↦
        hdisj x (Finset.mem_biUnion.mpr ⟨i, Finset.mem_attach _ _, hx⟩)
    choose a b hab using hall
    refine ⟨a, b, fun x hux ↦ ?_⟩
    dsimp only [h]
    apply le_antisymm
    · refine Finset.le_inf' _ _ fun i _ ↦ ?_
      rw [← hab i x (le_of_lt hux)]
      exact Finset.inf'_le (f := fun j ↦ F j x) i.2
    · refine Finset.le_inf' hs _ fun j hj ↦ ?_
      have hle := Finset.inf'_le (s := s.attach)
        (f := fun i : s ↦ a i * x + b i) (Finset.mem_attach _ ⟨j, hj⟩)
      rwa [← hab ⟨j, hj⟩ x (le_of_lt hux)] at hle
  -- Bound breakpoints on every open interval `(u, v)` disjoint from `U` by `s.card - 1`
  have hIoo_bp : ∀ u v : ℝ, 0 ≤ u → u < v → (∀ x ∈ U, ¬ (u < x ∧ x < v)) →
      ({t : ℝ | u < t ∧ t < v ∧ IsBreakpoint h t}).Finite ∧
      ({t : ℝ | u < t ∧ t < v ∧ IsBreakpoint h t}).ncard ≤ s.card - 1 := by
    intro u v hu huv hdisj
    obtain ⟨a, b, hab⟩ := hIoo_aff u v hu huv hdisj
    let hs' := Finset.attach_nonempty_iff.mpr hs
    let g : ℝ → ℝ := fun x ↦ s.attach.inf' hs' fun i ↦ a i * x + b i
    have heq_set : {t : ℝ | u < t ∧ t < v ∧ IsBreakpoint h t} =
        {t : ℝ | u < t ∧ t < v ∧ IsBreakpoint g t} := by
      ext t
      simp only [Set.mem_ofPred_eq, and_congr_right_iff]
      intro hut htv
      exact isBreakpoint_congr_of_eventuallyEq (δ := min (t - u) (v - t))
        (lt_min (by linarith) (by linarith))
        fun x hx1 hx2 ↦ hab x (by linarith [min_le_left (t - u) (v - t)])
          (by linarith [min_le_right (t - u) (v - t)])
    rw [heq_set]
    have hfin : {t : ℝ | u < t ∧ t < v ∧ IsBreakpoint g t}.Finite :=
      (isPLOnIci_finset_inf_affine s.attach hs' a b).finite_breakpoints.subset fun _ ht ↦ ht.2.2
    have hnc := breakpointCount_finset_inf_affine_on_Ioo_le s.attach hs' a b hu (v := v)
    rw [Finset.card_attach] at hnc
    exact ⟨hfin, hnc⟩
  -- Bound breakpoints on `(u, ∞)` disjoint from `U` by `s.card - 1`
  have hIoi_bp : ∀ u : ℝ, 0 ≤ u → (∀ x ∈ U, ¬ u < x) →
      ({t : ℝ | u < t ∧ IsBreakpoint h t}).Finite ∧
      ({t : ℝ | u < t ∧ IsBreakpoint h t}).ncard ≤ s.card - 1 := by
    intro u hu hdisj
    obtain ⟨a, b, hab⟩ := hIoi_aff u hu hdisj
    let hs' := Finset.attach_nonempty_iff.mpr hs
    let g : ℝ → ℝ := fun x ↦ s.attach.inf' hs' fun i ↦ a i * x + b i
    have heq_set : {t : ℝ | u < t ∧ IsBreakpoint h t} = {t : ℝ | u < t ∧ IsBreakpoint g t} := by
      ext t
      simp only [Set.mem_ofPred_eq, and_congr_right_iff]
      intro hut
      exact isBreakpoint_congr_of_eventuallyEq (by linarith : 0 < t - u)
        fun x hx1 _ ↦ hab x (by linarith)
    rw [heq_set]
    have hfin : {t : ℝ | u < t ∧ IsBreakpoint g t}.Finite :=
      (isPLOnIci_finset_inf_affine s.attach hs' a b).finite_breakpoints.subset fun _ ht ↦ ht.2
    refine ⟨hfin, ?_⟩
    -- Pick `v` strictly above all breakpoints of `g` (which is finite)
    let V_fin := hfin.toFinset
    let v : ℝ := if hV : V_fin.Nonempty then V_fin.max' hV + 1 else u + 1
    have hsub : {t : ℝ | u < t ∧ IsBreakpoint g t} ⊆
        {t : ℝ | u < t ∧ t < v ∧ IsBreakpoint g t} := by
      intro t ht
      refine ⟨ht.1, ?_, ht.2⟩
      have htV : t ∈ V_fin := hfin.mem_toFinset.mpr ht
      have hV : V_fin.Nonempty := ⟨t, htV⟩
      simp only [v, hV, ↓reduceDIte]
      linarith [V_fin.le_max' t htV]
    have hfin_Ioo : {t : ℝ | u < t ∧ t < v ∧ IsBreakpoint g t}.Finite :=
      (isPLOnIci_finset_inf_affine s.attach hs' a b).finite_breakpoints.subset fun _ ht ↦ ht.2.2
    have hnc := (Set.ncard_le_ncard hsub hfin_Ioo).trans
      (breakpointCount_finset_inf_affine_on_Ioo_le s.attach hs' a b hu (v := v))
    rwa [Finset.card_attach] at hnc
  -- Combine via `ncard_le_of_partition_Ioi`
  have hpart := ncard_le_of_partition_Ioi U hU_pos (IsBreakpoint h) (fun _ hbp ↦ hbp.pos)
    hIoo_bp hIoi_bp
  -- Also construct a finite knot set for `h` to prove `IsPLOnIci h`
  have hPL : IsPLOnIci h := by
    let S_all : Finset ℝ := U ∪ hpart.1.toFinset
    refine ⟨S_all, hcont, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · exact hU_pos x hx1
      · exact (hpart.1.mem_toFinset.mp hx2).pos
    · intro u v hu huv hdisj
      have hdisjU : ∀ x ∈ U, ¬ (u < x ∧ x < v) :=
        fun x hx ↦ hdisj x (Finset.mem_union_left _ hx)
      obtain ⟨a, b, hab⟩ := hIoo_aff u v hu huv hdisjU
      let hs' := Finset.attach_nonempty_iff.mpr hs
      let g : ℝ → ℝ := fun x ↦ s.attach.inf' hs' fun i ↦ a i * x + b i
      obtain ⟨Bg, hBg_pl, hBg_eq⟩ :=
        (isPLOnIci_finset_inf_affine s.attach hs' a b).exists_exact_knots
      have hdisj_Bg : ∀ x ∈ Bg, ¬ (u < x ∧ x < v) := by
        intro x hx ⟨hx1, hx2⟩
        have hbp_g : IsBreakpoint g x := by
          have : x ∈ (Bg : Set ℝ) := hx; rwa [hBg_eq] at this
        have hbp_h : IsBreakpoint h x :=
          (isBreakpoint_congr_of_eventuallyEq (δ := min (x - u) (v - x))
            (lt_min (by linarith) (by linarith))
            fun y hy1 hy2 ↦ hab y (by linarith [min_le_left (x - u) (v - x)])
              (by linarith [min_le_right (x - u) (v - x)])).mpr hbp_g
        exact hdisj x (Finset.mem_union_right _ (hpart.1.mem_toFinset.mpr hbp_h)) ⟨hx1, hx2⟩
      obtain ⟨c, d, hcd⟩ := hBg_pl.2.2 u v hu huv hdisj_Bg
      exact ⟨c, d, fun x hx1 hx2 ↦ (hab x hx1 hx2).trans (hcd x hx1 hx2)⟩
  refine ⟨hPL, ?_⟩
  have hs_pos : 1 ≤ s.card := Finset.card_pos.mpr hs
  have hbound : {t : ℝ | IsBreakpoint h t}.ncard + 1 ≤ s.card * (U.card + 1) := by
    have h1 := hpart.2
    zify [hs_pos] at h1 ⊢
    nlinarith
  exact hbound.trans (Nat.mul_le_mul_left s.card (Nat.add_le_add_right hU_card 1))

/-! ### Piecewise-Linear `ArrivalFn` API -/

namespace ArrivalFn

/-- An arrival function is *piecewise-linear* (`arXiv:1706.01508`, Section 3) if it is either
identically `infty` or finite and continuous piecewise-linear on `[0, ∞)`. -/
def IsPiecewiseLinear (f : ArrivalFn) : Prop :=
  f = infty ∨ (f.IsFinite ∧ IsPLOnIci f.toRealFun)

/-- The number of linear pieces of an arrival function: `breakpointCount + 1`. -/
noncomputable def pieceCount (f : ArrivalFn) : ℕ :=
  f.breakpointCount + 1

/-- Characterization of `IsPiecewiseLinear`. -/
theorem isPiecewiseLinear_iff {f : ArrivalFn} :
    f.IsPiecewiseLinear ↔ f = infty ∨ (f.IsFinite ∧ IsPLOnIci f.toRealFun) := by
  rfl

/-- Characterization of `pieceCount`. -/
theorem pieceCount_eq (f : ArrivalFn) : f.pieceCount = f.breakpointCount + 1 := by
  rfl

/-- `infty` is piecewise-linear. -/
theorem isPiecewiseLinear_infty : infty.IsPiecewiseLinear := Or.inl rfl

/-- Every linear arrival function is piecewise-linear. -/
theorem IsLinear.isPiecewiseLinear {f : ArrivalFn} (hf : f.IsLinear) : f.IsPiecewiseLinear := by
  rcases isLinear_iff.mp hf with rfl | ⟨a, b, ha, hb, rfl⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨isFinite_affine a b ha hb, ⟨∅, ?_⟩⟩
    exact (isPLWithKnots_affine a b).congr fun t ht ↦ (toRealFun_affine a b ha hb ht).symm

/-- `id` is piecewise-linear. -/
theorem isPiecewiseLinear_id : id.IsPiecewiseLinear := isLinear_id.isPiecewiseLinear

/-- Composition of piecewise-linear arrival functions is piecewise-linear, and its breakpoint
count is at most the sum of their breakpoint counts. -/
theorem IsPiecewiseLinear.comp_and_breakpointCount_le {g f : ArrivalFn}
    (hg : g.IsPiecewiseLinear) (hf : f.IsPiecewiseLinear) :
    (g.comp f).IsPiecewiseLinear ∧
      (g.comp f).breakpointCount ≤ f.breakpointCount + g.breakpointCount := by
  rcases hf with rfl | ⟨hf_fin, hf_pl⟩
  · rw [comp_infty, breakpointCount_infty]
    exact ⟨Or.inl rfl, Nat.zero_le _⟩
  · rcases hg with rfl | ⟨hg_fin, hg_pl⟩
    · rw [infty_comp, breakpointCount_infty]
      exact ⟨Or.inl rfl, Nat.zero_le _⟩
    · obtain ⟨Bf, hBf_pl, hBf_eq⟩ := hf_pl.exists_exact_knots
      obtain ⟨Bg, hBg_pl, hBg_eq⟩ := hg_pl.exists_exact_knots
      obtain ⟨S, hS_pl, hS_card⟩ := hBf_pl.comp (monotoneOn_toRealFun hf_fin)
        (fun t ht ↦ ht.trans (le_toRealFun hf_fin ht)) hBg_pl
      have hS_comp : IsPLWithKnots (g.comp f).toRealFun S :=
        hS_pl.congr fun t ht ↦ (toRealFun_comp hf_fin ht).symm
      have hgf_fin : (g.comp f).IsFinite := hg_fin.comp hf_fin
      refine ⟨Or.inr ⟨hgf_fin, ⟨S, hS_comp⟩⟩, ?_⟩
      rw [breakpointCount_eq_ncard, breakpointSet_of_isFinite hgf_fin,
        breakpointCount_eq_ncard, breakpointSet_of_isFinite hf_fin,
        breakpointCount_eq_ncard, breakpointSet_of_isFinite hg_fin,
        ← hBf_eq, ← hBg_eq, Set.ncard_coe_finset, Set.ncard_coe_finset]
      exact (Set.ncard_le_ncard hS_comp.breakpointSet_subset S.finite_toSet).trans
        (by rwa [Set.ncard_coe_finset])

/-- Composition preserves `IsPiecewiseLinear`. -/
theorem IsPiecewiseLinear.comp {g f : ArrivalFn}
    (hg : g.IsPiecewiseLinear) (hf : f.IsPiecewiseLinear) : (g.comp f).IsPiecewiseLinear :=
  (hg.comp_and_breakpointCount_le hf).1

/-- Composition breakpoint bound: `b(g ∘ f) ≤ b(f) + b(g)`. -/
theorem breakpointCount_comp_le {g f : ArrivalFn}
    (hg : g.IsPiecewiseLinear) (hf : f.IsPiecewiseLinear) :
    (g.comp f).breakpointCount ≤ f.breakpointCount + g.breakpointCount :=
  (hg.comp_and_breakpointCount_le hf).2

/-- Finite infimum of piecewise-linear arrival functions is piecewise-linear, and if all
functions have at most `B` breakpoints then the infimum has at most `s.card * (s.card * B + 1)`
pieces (when `s` is nonempty). -/
theorem isPiecewiseLinear_and_pieceCount_finsetInf_le {ι : Type*} (s : Finset ι)
    (F : ι → ArrivalFn) (B : ℕ)
    (hPL : ∀ i ∈ s, (F i).IsPiecewiseLinear)
    (hB : ∀ i ∈ s, (F i).breakpointCount ≤ B) :
    (finsetInf s F).IsPiecewiseLinear ∧
      (s.Nonempty → (finsetInf s F).pieceCount ≤ s.card * (s.card * B + 1)) := by
  classical
  let s_fin := s.filter fun i ↦ (F i).IsFinite
  by_cases hne : s_fin.Nonempty
  · -- At least one `F i` is finite, so `finsetInf s F` is finite and equals `finsetInf s_fin F`
    have hfin_all : (finsetInf s F).IsFinite := by
      obtain ⟨i₀, hi₀⟩ := hne
      obtain ⟨hi₀s, hi₀fin⟩ := Finset.mem_filter.mp hi₀
      rw [isFinite_iff]
      intro t ht htop
      have hle : finsetInf s F (ENNReal.ofReal t) ≤ F i₀ (ENNReal.ofReal t) :=
        finsetInf_le hi₀s (ENNReal.ofReal t)
      rw [htop, top_le_iff] at hle
      exact hi₀fin.apply_ofReal_ne_top ht hle
    have hreal_eq : ∀ t : ℝ, 0 ≤ t →
        (finsetInf s F).toRealFun t = s_fin.inf' hne fun i ↦ (F i).toRealFun t := by
      intro t ht
      apply le_antisymm
      · refine Finset.le_inf' hne _ fun i hi ↦ ?_
        obtain ⟨his, hifin⟩ := Finset.mem_filter.mp hi
        rw [toRealFun_apply, toRealFun_apply]
        exact ENNReal.toReal_mono (hifin.apply_ofReal_ne_top ht)
          (finsetInf_le his (ENNReal.ofReal t))
      · have hsne : s.Nonempty := by
          obtain ⟨i₀, hi₀⟩ := hne; exact ⟨i₀, (Finset.mem_filter.mp hi₀).1⟩
        obtain ⟨i, his, hi_eq⟩ := exists_mem_eq_finsetInf hsne F (ENNReal.ofReal t)
        have hifin : (F i).IsFinite := by
          rcases hPL i his with hinf | ⟨hfin, _⟩
          · exfalso
            have htop : finsetInf s F (ENNReal.ofReal t) = ⊤ := by
              rw [← hi_eq, hinf, infty_apply]
            exact hfin_all.apply_ofReal_ne_top ht htop
          · exact hfin
        have hi_mem : i ∈ s_fin := Finset.mem_filter.mpr ⟨his, hifin⟩
        have hle := Finset.inf'_le (f := fun j ↦ (F j).toRealFun t) hi_mem
        simpa only [toRealFun_apply, hi_eq] using hle
    have hF_pl : ∀ i ∈ s_fin, ∃ K : Finset ℝ, IsPLWithKnots (F i).toRealFun K ∧ K.card ≤ B := by
      intro i hi
      obtain ⟨his, hifin⟩ := Finset.mem_filter.mp hi
      rcases hPL i his with hinf | ⟨_, hpl⟩
      · exact (not_isFinite_infty (hinf ▸ hifin)).elim
      · obtain ⟨K, hK_pl, hK_eq⟩ := hpl.exists_exact_knots
        refine ⟨K, hK_pl, ?_⟩
        have hbi := hB i his
        rw [breakpointCount_eq_ncard, breakpointSet_of_isFinite hifin,
          ← hK_eq, Set.ncard_coe_finset] at hbi
        exact hbi
    obtain ⟨hpl_inf, hbp_inf⟩ := isPLOnIci_and_breakpointCount_finset_inf_le s_fin hne
      (fun i ↦ (F i).toRealFun) B hF_pl
    obtain ⟨K_inf, hK_inf⟩ := hpl_inf
    have hpl_res : IsPLOnIci (finsetInf s F).toRealFun :=
      ⟨K_inf, hK_inf.congr fun t ht ↦ (hreal_eq t ht).symm⟩
    refine ⟨Or.inr ⟨hfin_all, hpl_res⟩, fun _ ↦ ?_⟩
    have hbp_eq : (finsetInf s F).breakpointSet =
        {t : ℝ | IsBreakpoint (fun x ↦ s_fin.inf' hne fun i ↦ (F i).toRealFun x) t} := by
      rw [breakpointSet_of_isFinite hfin_all]
      ext t
      simp only [Set.mem_ofPred_eq]
      constructor <;> intro hbp
      · exact (isBreakpoint_congr_of_eventuallyEq hbp.pos fun x hx1 _ ↦
          hreal_eq x (by linarith)).mp hbp
      · exact (isBreakpoint_congr_of_eventuallyEq hbp.pos fun x hx1 _ ↦
          hreal_eq x (by linarith)).mpr hbp
    rw [pieceCount, breakpointCount_eq_ncard, hbp_eq]
    have hcard_le : s_fin.card ≤ s.card := Finset.card_filter_le _ _
    exact hbp_inf.trans (Nat.mul_le_mul hcard_le
      (Nat.add_le_add_right (Nat.mul_le_mul_right B hcard_le) 1))
  · -- Every `F i` (`i ∈ s`) is `infty`, so `finsetInf s F = infty`
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hall_inf : ∀ i ∈ s, F i = infty := by
      intro i hi
      rcases hPL i hi with hinf | ⟨hfin, _⟩
      · exact hinf
      · have : i ∈ s_fin := Finset.mem_filter.mpr ⟨hi, hfin⟩
        rw [hne] at this
        exact (Finset.notMem_empty i this).elim
    have heq_inf : finsetInf s F = infty := by
      apply ext_apply
      intro t
      rw [finsetInf_apply, infty_apply, Finset.inf_eq_top_iff]
      intro i hi
      rw [hall_inf i hi, infty_apply]
    rw [heq_inf, pieceCount, breakpointCount_infty]
    refine ⟨Or.inl rfl, fun hsne ↦ ?_⟩
    have h1 : 1 ≤ s.card := Finset.card_pos.mpr hsne
    have h2 : 1 ≤ s.card * B + 1 := Nat.le_add_left 1 _
    nlinarith

/-- Pointwise minimum preserves `IsPiecewiseLinear`. -/
theorem IsPiecewiseLinear.pointMin {f g : ArrivalFn}
    (hf : f.IsPiecewiseLinear) (hg : g.IsPiecewiseLinear) : (f.pointMin g).IsPiecewiseLinear := by
  have heq : f.pointMin g = finsetInf (Finset.univ : Finset Bool) (fun b ↦ if b then f else g) := by
    apply ext_apply; intro t
    simp only [pointMin_apply, finsetInf_apply]
    rw [show (Finset.univ : Finset Bool) = {true, false} by decide]
    simp only [Finset.inf_insert, Finset.inf_singleton, ↓reduceIte, Bool.false_eq_true]
  rw [heq]
  exact (isPiecewiseLinear_and_pieceCount_finsetInf_le _ _ (max f.breakpointCount g.breakpointCount)
    (fun b _ ↦ by cases b <;> simpa using ‹_›)
    (fun b _ ↦ Bool.casesOn b (le_max_right _ _) (le_max_left _ _))).1

end ArrivalFn

end Papers.arxiv_1706_01508
