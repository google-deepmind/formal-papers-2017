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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_1706_01508.PiecewiseLinear

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Foschini–Hershberger–Suri Theorem 4.4 (`thm:n_to_the_log_n`) and Walk-Minimization

This module proves Theorem 4.4 of Foschini, Hershberger, and Suri (2014) cited in Section 3 of
Borradaile and Shirley (`arXiv:1706.01508`, `main.tex:185-187`) completely unconditionally under
standard Lean axioms, and builds the tight-path and threshold-partition machinery used in
`FHSLemma.lean` to prove Lemma 4.2 (`lem:k_times_more`):

1. **Monotone PL semiring & repeated squaring**: `MonotonePL` and `walkMinPowPL` with piece-count
   recurrence `pieceCount_walkMinPowPL_le`.
2. **Theorem 4.4 (`thm:n_to_the_log_n`, `main.tex:185-187`)**: any `n`-vertex graph with linear
   edge arrival functions has end-to-end arrival functions with at most
   `(2 * n ^ 2) ^ Nat.clog 2 n` pieces (`thm_n_to_the_log_n_pieces`) and at most
   `n ^ (10 * Real.log n)` breakpoints (`thm_n_to_the_log_n`).
3. **Tight simple paths & threshold pullbacks**: `exists_tight_isPath`,
   `endToEndArrival_eq_walkMinPowPL_on`, and `exists_threshold_finset_for_fn`.

## Main definitions

* `Papers.arxiv_1706_01508.MonotonePL`, `Papers.arxiv_1706_01508.walkMinPowPL`.
* `Papers.arxiv_1706_01508.TDGraph.IsLinearEdges`, `Papers.arxiv_1706_01508.TDGraph.IsPLEdges`,
  `Papers.arxiv_1706_01508.TDGraph.totalEdgeBreakpoints`,
  `Papers.arxiv_1706_01508.TDGraph.totalPieces`.
* `Papers.arxiv_1706_01508.IsTightWalk`.

## Main results

* `Papers.arxiv_1706_01508.pieceCount_walkMinPowPL_le`.
* `Papers.arxiv_1706_01508.thm_n_to_the_log_n_pieces`,
  `Papers.arxiv_1706_01508.thm_n_to_the_log_n`.
* `Papers.arxiv_1706_01508.exists_tight_isPath`,
  `Papers.arxiv_1706_01508.endToEndArrival_eq_walkMinPowPL_on`,
  `Papers.arxiv_1706_01508.exists_threshold_finset_for_fn`.
-/

public section

namespace Papers.arxiv_1706_01508

open scoped ENNReal NNReal

/-! ### General Monotone Piecewise-Linear Functions and Walk-Minimization -/

/-- Monotone piecewise-linear real functions (`none` for `∞`, or `some f` continuous, monotone on
`[0, ∞)` with `∀ t ≥ 0, 0 ≤ f t` and `IsPLOnIci f`). -/
structure MonotonePL where
  /-- `none` represents `∞`; `some f` represents a finite function `ℝ → ℝ` on `[0, ∞)`. -/
  fn : Option (ℝ → ℝ)
  /-- Continuity, monotonicity, nonnegativity, and piecewise-linearity when finite. -/
  valid : ∀ f, fn = some f →
    MonotoneOn f (Set.Ici 0) ∧ (∀ t : ℝ, 0 ≤ t → 0 ≤ f t) ∧ IsPLOnIci f

namespace MonotonePL

/-- Constant `∞`. -/
def infty : MonotonePL := ⟨none, fun _ h ↦ by cases h⟩

/-- Identity function `t ↦ t`. -/
def id : MonotonePL :=
  ⟨some _root_.id, fun _ h ↦ by
    cases h
    refine ⟨fun _ _ _ _ hab ↦ hab, fun _ ht ↦ ht, IsPLOnIci.of_knots (S := ∅) ?_⟩
    exact (isPLWithKnots_affine 1 0).congr fun t _ ↦ by simp only [id_eq]; ring⟩

/-- Clamped monotone affine function `t ↦ max 0 (c * t + d)` for `0 ≤ c`. It is always
nonnegative, monotone, continuous, piecewise-linear with at most 1 breakpoint, and agrees with
`c * t + d` wherever `0 ≤ c * t + d`. -/
noncomputable def ofAffineClamped (c d : ℝ) (hc : 0 ≤ c) : MonotonePL where
  fn := some fun t ↦ max 0 (c * t + d)
  valid f hf := by
    cases hf
    refine ⟨fun x _ y _ hxy ↦ max_le_max le_rfl (by nlinarith), fun _ _ ↦ le_max_left _ _, ?_⟩
    classical
    let S : Finset ℝ := if 0 < -d / c then {-d / c} else ∅
    refine IsPLOnIci.of_knots (S := S) (IsPLWithKnots.mk_of (by fun_prop) ?_ ?_)
    · intro x hx
      dsimp only [S] at hx
      split_ifs at hx with hpos
      · rw [Finset.mem_singleton.mp hx]; exact hpos
      · exact (Finset.notMem_empty x hx).elim
    · intro u v hu huv hdisj
      rcases eq_or_lt_of_le hc with rfl | hc_pos
      · refine ⟨0, max 0 d, fun x _ _ ↦ ?_⟩
        simp only [zero_mul, zero_add]
      · by_cases hroot : u < -d / c ∧ -d / c < v
        · exfalso
          have hpos : 0 < -d / c := by linarith
          have hmem : -d / c ∈ S := by simp only [S, hpos, ↓reduceIte, Finset.mem_singleton]
          exact hdisj (-d / c) hmem hroot
        · rcases le_or_gt (-d / c) u with hle | hgt
          · refine ⟨c, d, fun x hux _ ↦ max_eq_right ?_⟩
            have h1 : -d / c ≤ x := hle.trans (le_of_lt hux)
            have h2 := (div_le_iff₀ hc_pos).mp h1
            linarith
          · have hv_le : v ≤ -d / c := by
              by_contra hlt; push Not at hlt; exact hroot ⟨hgt, hlt⟩
            refine ⟨0, 0, fun x _ hxv ↦ ?_⟩
            rw [zero_mul, zero_add]
            refine max_eq_left ?_
            have h1 : x ≤ -d / c := (le_of_lt hxv).trans hv_le
            have h2 := (le_div_iff₀ hc_pos).mp h1
            linarith

/-- Breakpoint count of a `MonotonePL` (`0` for `infty`). -/
noncomputable def breakpointCount (f : MonotonePL) : ℕ :=
  match f.fn with
  | none => 0
  | some ff => ({t : ℝ | IsBreakpoint ff t}).ncard

/-- Piece count `breakpointCount + 1`. -/
noncomputable def pieceCount (f : MonotonePL) : ℕ :=
  f.breakpointCount + 1

/-- `ofAffineClamped` has at most 2 pieces (`breakpointCount ≤ 1`). -/
theorem pieceCount_ofAffineClamped_le (c d : ℝ) (hc : 0 ≤ c) :
    (ofAffineClamped c d hc).pieceCount ≤ 2 := by
  classical
  let S : Finset ℝ := if 0 < -d / c then {-d / c} else ∅
  have hS_pl : IsPLWithKnots (fun t ↦ max 0 (c * t + d)) S := by
    refine IsPLWithKnots.mk_of (by fun_prop) ?_ ?_
    · intro x hx
      dsimp only [S] at hx
      split_ifs at hx with hpos
      · rw [Finset.mem_singleton.mp hx]; exact hpos
      · exact (Finset.notMem_empty x hx).elim
    · intro u v hu huv hdisj
      rcases eq_or_lt_of_le hc with rfl | hc_pos
      · refine ⟨0, max 0 d, fun x _ _ ↦ ?_⟩
        simp only [zero_mul, zero_add]
      · by_cases hroot : u < -d / c ∧ -d / c < v
        · exfalso
          have hpos : 0 < -d / c := by linarith
          have hmem : -d / c ∈ S := by simp only [S, hpos, ↓reduceIte, Finset.mem_singleton]
          exact hdisj (-d / c) hmem hroot
        · rcases le_or_gt (-d / c) u with hle | hgt
          · refine ⟨c, d, fun x hux _ ↦ max_eq_right ?_⟩
            have h1 : -d / c ≤ x := hle.trans (le_of_lt hux)
            have h2 := (div_le_iff₀ hc_pos).mp h1
            linarith
          · have hv_le : v ≤ -d / c := by
              by_contra hlt; push Not at hlt; exact hroot ⟨hgt, hlt⟩
            refine ⟨0, 0, fun x _ hxv ↦ ?_⟩
            rw [zero_mul, zero_add]
            refine max_eq_left ?_
            have h1 : x ≤ -d / c := (le_of_lt hxv).trans hv_le
            have h2 := (le_div_iff₀ hc_pos).mp h1
            linarith
  have hS_card : S.card ≤ 1 := by
    dsimp only [S]; split_ifs <;> simp
  have hbp : (ofAffineClamped c d hc).breakpointCount ≤ 1 := by
    simp only [breakpointCount, ofAffineClamped]
    exact (Set.ncard_le_ncard hS_pl.breakpointSet_subset S.finite_toSet).trans
      (by rwa [Set.ncard_coe_finset])
  rw [pieceCount]
  omega

/-- Composition `g.comp f` of monotone piecewise-linear functions. -/
def comp (g f : MonotonePL) : MonotonePL where
  fn := match f.fn, g.fn with
    | some ff, some gg => some (gg ∘ ff)
    | _, _ => none
  valid h hh := by
    cases hf : f.fn with
    | none => simp only [hf] at hh; cases hh
    | some ff =>
      cases hg : g.fn with
      | none => simp only [hf, hg] at hh; cases hh
      | some gg =>
        simp only [hf, hg, Option.some.injEq] at hh
        subst hh
        obtain ⟨hf_mono, hf_nn, hf_pl⟩ := f.valid ff hf
        obtain ⟨hg_mono, hg_nn, hg_pl⟩ := g.valid gg hg
        obtain ⟨Sf, hSf⟩ := hf_pl.exists_knots
        obtain ⟨Sg, hSg⟩ := hg_pl.exists_knots
        obtain ⟨S, hS, _⟩ := hSf.comp hf_mono hf_nn hSg
        exact ⟨fun x hx y hy hxy ↦ hg_mono (hf_nn x hx) (hf_nn y hy) (hf_mono hx hy hxy),
          fun t ht ↦ hg_nn (ff t) (hf_nn t ht), IsPLOnIci.of_knots hS⟩

/-- Composition breakpoint bound for `MonotonePL`. -/
theorem breakpointCount_comp_le (g f : MonotonePL) :
    (g.comp f).breakpointCount ≤ f.breakpointCount + g.breakpointCount := by
  cases hf : f.fn with
  | none =>
    simp only [comp, breakpointCount, hf, Nat.zero_le]
  | some ff =>
    cases hg : g.fn with
    | none =>
      simp only [comp, breakpointCount, hf, hg, Nat.zero_le]
    | some gg =>
      obtain ⟨hf_mono, hf_nn, hf_pl⟩ := f.valid ff hf
      obtain ⟨_, _, hg_pl⟩ := g.valid gg hg
      obtain ⟨Bf, hBf_pl, hBf_eq⟩ := hf_pl.exists_exact_knots
      obtain ⟨Bg, hBg_pl, hBg_eq⟩ := hg_pl.exists_exact_knots
      obtain ⟨S, hS_pl, hS_card⟩ := hBf_pl.comp hf_mono hf_nn hBg_pl
      simp only [comp, breakpointCount, hf, hg]
      rw [← hBf_eq, ← hBg_eq, Set.ncard_coe_finset, Set.ncard_coe_finset]
      exact (Set.ncard_le_ncard hS_pl.breakpointSet_subset S.finite_toSet).trans
        (by rwa [Set.ncard_coe_finset])

/-- Finite infimum of `MonotonePL` functions (ignoring `none`, returning `none` if all `none`). -/
noncomputable def finsetInf {ι : Type*} (s : Finset ι) (F : ι → MonotonePL) : MonotonePL := by
  classical
  let s_fin := s.filter fun i ↦ (F i).fn.isSome
  refine ⟨if hne : s_fin.Nonempty then
      some fun t ↦ s_fin.inf' hne fun i ↦ ((F i).fn.getD (fun _ ↦ 0)) t
    else none, ?_⟩
  intro h hh
  split_ifs at hh with hne
  · cases hh
    have hF_valid : ∀ i ∈ s_fin,
        MonotoneOn ((F i).fn.getD (fun _ ↦ 0)) (Set.Ici 0) ∧
        (∀ t : ℝ, 0 ≤ t → 0 ≤ ((F i).fn.getD (fun _ ↦ 0)) t) ∧
        IsPLOnIci ((F i).fn.getD (fun _ ↦ 0)) := by
      intro i hi
      have hsome : (F i).fn.isSome = true := (Finset.mem_filter.mp hi).2
      cases hfi : (F i).fn with
      | none => rw [hfi] at hsome; exact Bool.noConfusion hsome
      | some ff =>
        simpa only [Option.getD_some] using (F i).valid ff hfi
    refine ⟨?_, ?_, ?_⟩
    · intro x hx y hy hxy
      refine Finset.le_inf' hne _ fun i hi ↦ ?_
      exact (Finset.inf'_le _ hi).trans ((hF_valid i hi).1 hx hy hxy)
    · intro t ht
      exact Finset.le_inf' hne _ fun i hi ↦ (hF_valid i hi).2.1 t ht
    · let B := s_fin.sup fun i ↦ (F i).breakpointCount
      refine (isPLOnIci_and_breakpointCount_finset_inf_le s_fin hne
        (fun i ↦ (F i).fn.getD (fun _ ↦ 0)) B ?_).1
      intro i hi
      obtain ⟨K, hK_pl, hK_eq⟩ := (hF_valid i hi).2.2.exists_exact_knots
      refine ⟨K, hK_pl, ?_⟩
      have hsome : (F i).fn.isSome = true := (Finset.mem_filter.mp hi).2
      cases hfi : (F i).fn with
      | none => rw [hfi] at hsome; exact Bool.noConfusion hsome
      | some ff =>
        have hle : (F i).breakpointCount ≤ B :=
          Finset.le_sup (f := fun j ↦ (F j).breakpointCount) hi
        simp only [breakpointCount, hfi] at hle
        rw [hfi, Option.getD_some] at hK_eq
        rwa [← Set.ncard_coe_finset, hK_eq]

/-- Piece-count bound for `MonotonePL.finsetInf`. -/
theorem pieceCount_finsetInf_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (F : ι → MonotonePL) (B : ℕ) (hB : ∀ i ∈ s, (F i).breakpointCount ≤ B) :
    (finsetInf s F).pieceCount ≤ s.card * (s.card * B + 1) := by
  classical
  let s_fin := s.filter fun i ↦ (F i).fn.isSome
  by_cases hne : s_fin.Nonempty
  · have hfn : (finsetInf s F).fn =
        some (fun t ↦ s_fin.inf' hne fun i ↦ ((F i).fn.getD (fun _ ↦ 0)) t) := by
      simp only [finsetInf]; split_ifs with h
      · rfl
      · exact absurd hne h
    have hF_pl : ∀ i ∈ s_fin,
        ∃ K : Finset ℝ, IsPLWithKnots ((F i).fn.getD (fun _ ↦ 0)) K ∧ K.card ≤ B := by
      intro i hi
      obtain ⟨his, hsome⟩ := Finset.mem_filter.mp hi
      cases hfi : (F i).fn with
      | none => rw [hfi] at hsome; exact Bool.noConfusion hsome
      | some ff =>
        obtain ⟨_, _, hpl⟩ := (F i).valid ff hfi
        obtain ⟨K, hK_pl, hK_eq⟩ := hpl.exists_exact_knots
        refine ⟨K, by simpa only [Option.getD_some] using hK_pl, ?_⟩
        have hle := hB i his
        simp only [breakpointCount, hfi] at hle
        rwa [← Set.ncard_coe_finset, hK_eq]
    have hbp := (isPLOnIci_and_breakpointCount_finset_inf_le s_fin hne
      (fun i ↦ (F i).fn.getD (fun _ ↦ 0)) B hF_pl).2
    have hcard_le : s_fin.card ≤ s.card := Finset.card_filter_le _ _
    simp only [pieceCount, breakpointCount, hfn]
    exact hbp.trans (Nat.mul_le_mul hcard_le
      (Nat.add_le_add_right (Nat.mul_le_mul_right B hcard_le) 1))
  · have hfn : (finsetInf s F).fn = none := by
      simp only [finsetInf]; split_ifs with h
      · exact absurd h hne
      · rfl
    simp only [pieceCount, breakpointCount, hfn]
    have h1 : 1 ≤ s.card := Finset.card_pos.mpr hs
    have h2 : 1 ≤ s.card * B + 1 := Nat.le_add_left 1 _
    nlinarith

/-- Binary pointwise minimum of `MonotonePL`. -/
noncomputable def pointMin (f g : MonotonePL) : MonotonePL :=
  finsetInf ({true, false} : Finset Bool) fun b ↦ if b then f else g

/-- Evaluate a `MonotonePL` into `ℝ≥0∞` (`none ↦ ⊤`, `some f ↦ ENNReal.ofReal (f t)`). -/
noncomputable def evalENN (f : MonotonePL) (t : ℝ) : ℝ≥0∞ :=
  match f.fn with
  | none => ⊤
  | some ff => ENNReal.ofReal (ff t)

/-- Monotonicity of `evalENN` on `[0, ∞)`. -/
theorem evalENN_mono (f : MonotonePL) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (hle : t₁ ≤ t₂) :
    f.evalENN t₁ ≤ f.evalENN t₂ := by
  cases hf : f.fn with
  | none => simp only [evalENN, hf, le_refl]
  | some ff =>
    simp only [evalENN, hf]
    exact ENNReal.ofReal_le_ofReal ((f.valid ff hf).1 ht₁ (ht₁.trans hle) hle)

/-- `evalENN` of `comp`. -/
theorem evalENN_comp (g f : MonotonePL) {t : ℝ} :
    (g.comp f).evalENN t =
      match f.fn with
      | none => ⊤
      | some ff => g.evalENN (ff t) := by
  cases hf : f.fn with
  | none => simp only [comp, evalENN, hf]
  | some ff =>
    cases hg : g.fn with
    | none => simp only [comp, evalENN, hf, hg]
    | some gg => simp only [comp, evalENN, hf, hg, Function.comp_apply]

/-- `evalENN` of `finsetInf`. -/
theorem evalENN_finsetInf {ι : Type*} (s : Finset ι) (F : ι → MonotonePL) {t : ℝ} :
    (finsetInf s F).evalENN t = s.inf fun i ↦ (F i).evalENN t := by
  classical
  let s_fin := s.filter fun i ↦ (F i).fn.isSome
  by_cases hne : s_fin.Nonempty
  · have hfn : (finsetInf s F).fn =
        some (fun x ↦ s_fin.inf' hne fun i ↦ ((F i).fn.getD (fun _ ↦ 0)) x) := by
      simp only [finsetInf]; split_ifs with h
      · rfl
      · exact absurd hne h
    simp only [evalENN, hfn]
    apply le_antisymm
    · refine Finset.le_inf fun i hi ↦ ?_
      cases hfi : (F i).fn with
      | none => exact le_top
      | some ff =>
        have hi_fin : i ∈ s_fin :=
          Finset.mem_filter.mpr ⟨hi, by simp only [hfi, Option.isSome_some]⟩
        apply ENNReal.ofReal_le_ofReal
        have hle := Finset.inf'_le (f := fun j ↦ ((F j).fn.getD (fun _ ↦ 0)) t) hi_fin
        simpa only [hfi, Option.getD_some] using hle
    · obtain ⟨i, hi_fin, hmin⟩ :=
        Finset.exists_min_image s_fin (fun j ↦ ((F j).fn.getD (fun _ ↦ 0)) t) hne
      have hinf_eq : (s_fin.inf' hne fun j ↦ ((F j).fn.getD (fun _ ↦ 0)) t) =
          ((F i).fn.getD (fun _ ↦ 0)) t :=
        le_antisymm (Finset.inf'_le _ hi_fin) (Finset.le_inf' hne _ hmin)
      rw [hinf_eq]
      obtain ⟨his, hsome⟩ := Finset.mem_filter.mp hi_fin
      cases hfi : (F i).fn with
      | none => rw [hfi] at hsome; exact Bool.noConfusion hsome
      | some ff =>
        have hle := Finset.inf_le (f := fun j ↦ (F j).evalENN t) his
        simpa only [evalENN, hfi, Option.getD_some] using hle
  · have hfn : (finsetInf s F).fn = none := by
      simp only [finsetInf]; split_ifs with h
      · exact absurd h hne
      · rfl
    rw [evalENN, hfn, eq_comm, Finset.inf_eq_top_iff]
    intro i hi
    cases hfi : (F i).fn with
    | none => simp only [evalENN, hfi]
    | some ff =>
      have : i ∈ s_fin := Finset.mem_filter.mpr ⟨hi, by simp only [hfi, Option.isSome_some]⟩
      rw [Finset.not_nonempty_iff_eq_empty.mp hne] at this
      exact (Finset.notMem_empty i this).elim

/-- `evalENN` of `pointMin`. -/
theorem evalENN_pointMin (f g : MonotonePL) (t : ℝ) :
    (f.pointMin g).evalENN t = min (f.evalENN t) (g.evalENN t) := by
  rw [pointMin, evalENN_finsetInf]
  simp only [Finset.inf_insert, Finset.inf_singleton, ↓reduceIte, Bool.false_eq_true]

/-- Piece-count bound for `pointMin` of two `MonotonePL` functions with `pieceCount ≤ 2`. -/
theorem pieceCount_pointMin_le_six {f g : MonotonePL}
    (hf : f.pieceCount ≤ 2) (hg : g.pieceCount ≤ 2) :
    (f.pointMin g).pieceCount ≤ 6 := by
  have h1 := pieceCount_finsetInf_le ({true, false} : Finset Bool)
    ⟨true, Finset.mem_insert_self _ _⟩ (fun b ↦ if b then f else g) 1 (fun b _ ↦ by
      rw [pieceCount] at hf hg
      cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega)
  have hcard : ({true, false} : Finset Bool).card = 2 := by decide
  rw [hcard] at h1
  exact h1

/-- Characterization of `MonotonePL.pieceCount`. -/
theorem pieceCount_eq (f : MonotonePL) : f.pieceCount = f.breakpointCount + 1 := by
  rfl

/-- `MonotonePL.infty` has piece count `1`. -/
theorem pieceCount_infty : infty.pieceCount = 1 := by
  rfl

/-- `evalENN` of `MonotonePL.infty` is `⊤`. -/
theorem evalENN_infty (t : ℝ) : infty.evalENN t = ⊤ := by
  rfl

/-- `evalENN` when `f.fn = none`. -/
theorem evalENN_of_none {f : MonotonePL} (hf : f.fn = none) (t : ℝ) : f.evalENN t = ⊤ := by
  simp only [evalENN, hf]

/-- `evalENN` when `f.fn = some ff`. -/
theorem evalENN_of_some {f : MonotonePL} {ff : ℝ → ℝ} (hf : f.fn = some ff) (t : ℝ) :
    f.evalENN t = ENNReal.ofReal (ff t) := by
  simp only [evalENN, hf]

/-- `breakpointCount` when `f.fn = some ff`. -/
theorem breakpointCount_of_some {f : MonotonePL} {ff : ℝ → ℝ} (hf : f.fn = some ff) :
    f.breakpointCount = ({t : ℝ | IsBreakpoint ff t}).ncard := by
  simp only [breakpointCount, hf]

/-- `evalENN` of `ofAffineClamped` where `0 ≤ c * t + d`. -/
theorem evalENN_ofAffineClamped_of_nonneg (c d : ℝ) (hc : 0 ≤ c) {t : ℝ} (hnn : 0 ≤ c * t + d) :
    (ofAffineClamped c d hc).evalENN t = ENNReal.ofReal (c * t + d) := by
  simp only [evalENN, ofAffineClamped, max_eq_right hnn]

end MonotonePL

/-- Repeated-squaring walk minimization on an arbitrary matrix `E : V → V → MonotonePL` of
monotone piecewise-linear functions. -/
noncomputable def walkMinPowPL {V : Type*} [Fintype V] [DecidableEq V]
    (E : V → V → MonotonePL) : ℕ → V → V → MonotonePL
  | 0, u, v => if u = v then MonotonePL.id else E u v
  | k + 1, u, v => MonotonePL.finsetInf Finset.univ fun w : V ↦
      (walkMinPowPL E k w v).comp (walkMinPowPL E k u w)

/-- Piece-count recurrence for `walkMinPowPL`: if every entry of `E` has piece count `≤ P₀`
(with `1 ≤ P₀`), then `walkMinPowPL E k u v` has piece count at most `(2 * n ^ 2) ^ k * P₀`. -/
theorem pieceCount_walkMinPowPL_le {V : Type*} [Fintype V] [DecidableEq V]
    (E : V → V → MonotonePL) {P₀ : ℕ} (hP₀ : 1 ≤ P₀)
    (hE : ∀ u v : V, (E u v).pieceCount ≤ P₀) :
    ∀ (k : ℕ) (u v : V),
      (walkMinPowPL E k u v).pieceCount ≤ (2 * Fintype.card V ^ 2) ^ k * P₀
  | 0, u, v => by
    simp only [walkMinPowPL, pow_zero, one_mul]
    split_ifs
    · have h0 : MonotonePL.id.breakpointCount = 0 := by
        simp only [MonotonePL.breakpointCount, MonotonePL.id]
        have hemp : {t : ℝ | IsBreakpoint (_root_.id : ℝ → ℝ) t} = ∅ := by
          ext t
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro hbp
          exact not_isBreakpoint_of_affineOn (u := 0) (v := t + 1) (a := 1) (b := 0)
            hbp.pos (by linarith) (fun x _ _ ↦ by simp only [id_eq]; ring) hbp
        rw [hemp, Set.ncard_empty]
      rw [MonotonePL.pieceCount, h0]
      exact hP₀
    · exact hE u v
  | k + 1, u, v => by
    have hne : (Finset.univ : Finset V).Nonempty := ⟨u, Finset.mem_univ u⟩
    set M := (2 * Fintype.card V ^ 2) ^ k * P₀
    have hcomp_B : ∀ w ∈ (Finset.univ : Finset V),
        ((walkMinPowPL E k w v).comp (walkMinPowPL E k u w)).breakpointCount ≤ 2 * (M - 1) := by
      intro w _
      have h1 := pieceCount_walkMinPowPL_le E hP₀ hE k u w
      have h2 := pieceCount_walkMinPowPL_le E hP₀ hE k w v
      have h3 := MonotonePL.breakpointCount_comp_le (walkMinPowPL E k w v) (walkMinPowPL E k u w)
      rw [MonotonePL.pieceCount] at h1 h2
      omega
    have hstep := MonotonePL.pieceCount_finsetInf_le Finset.univ hne
      (fun w : V ↦ (walkMinPowPL E k w v).comp (walkMinPowPL E k u w)) (2 * (M - 1)) hcomp_B
    rw [Finset.card_univ] at hstep
    have hM_pos : 1 ≤ M := by
      have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
      have hpow : 1 ≤ (2 * Fintype.card V ^ 2) ^ k := Nat.one_le_pow k _ (by nlinarith)
      exact Nat.mul_pos hpow hP₀
    have hcalc : Fintype.card V * (Fintype.card V * (2 * (M - 1)) + 1) ≤
        (2 * Fintype.card V ^ 2) ^ (k + 1) * P₀ := by
      have h2 : Fintype.card V * (2 * (M - 1)) + 1 ≤ 2 * Fintype.card V * M := by
        have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
        zify [hM_pos]
        nlinarith
      calc
        Fintype.card V * (Fintype.card V * (2 * (M - 1)) + 1)
            ≤ Fintype.card V * (2 * Fintype.card V * M) := Nat.mul_le_mul_left _ h2
        _ = (2 * Fintype.card V ^ 2) * ((2 * Fintype.card V ^ 2) ^ k * P₀) := by ring
        _ = (2 * Fintype.card V ^ 2) ^ (k + 1) * P₀ := by rw [pow_succ']; ring
    exact hstep.trans hcalc

/-! ### Graph-Level Linear & Piecewise-Linear Predicates -/

namespace TDGraph

variable {V : Type*}

/-- Every edge arrival function of `G` is linear (affine on `[0, ∞)` or `infty`). -/
def IsLinearEdges (G : TDGraph V) : Prop :=
  ∀ u v : V, (G.arrival u v).IsLinear

/-- Characterization of `IsLinearEdges`. -/
theorem isLinearEdges_iff {G : TDGraph V} :
    G.IsLinearEdges ↔ ∀ u v : V, (G.arrival u v).IsLinear := by
  rfl

/-- Eliminator for `IsLinearEdges`. -/
theorem IsLinearEdges.apply {G : TDGraph V} (h : G.IsLinearEdges) (u v : V) :
    (G.arrival u v).IsLinear := by
  exact h u v

/-- Every edge arrival function of `G` is piecewise-linear on `[0, ∞)` (or `infty`). -/
def IsPLEdges (G : TDGraph V) : Prop :=
  ∀ u v : V, (G.arrival u v).IsPiecewiseLinear

/-- Characterization of `IsPLEdges`. -/
theorem isPLEdges_iff {G : TDGraph V} :
    G.IsPLEdges ↔ ∀ u v : V, (G.arrival u v).IsPiecewiseLinear := by
  rfl

/-- Eliminator for `IsPLEdges`. -/
theorem IsPLEdges.apply {G : TDGraph V} (h : G.IsPLEdges) (u v : V) :
    (G.arrival u v).IsPiecewiseLinear := by
  exact h u v

/-- Linear edges are piecewise-linear. -/
theorem IsLinearEdges.isPLEdges {G : TDGraph V} (h : G.IsLinearEdges) : G.IsPLEdges :=
  fun u v ↦ (h u v).isPiecewiseLinear

/-- Total number of interior breakpoints summed across all directed edges of `G`. -/
noncomputable def totalEdgeBreakpoints [Fintype V] (G : TDGraph V) : ℕ :=
  ∑ u : V, ∑ v : V, (G.arrival u v).breakpointCount

/-- Sum formula for `totalEdgeBreakpoints`. -/
theorem totalEdgeBreakpoints_eq [Fintype V] (G : TDGraph V) :
    G.totalEdgeBreakpoints = ∑ u : V, ∑ v : V, (G.arrival u v).breakpointCount := by
  rfl

/-- Total number of linear pieces across all directed edges of `G`:
`totalEdgeBreakpoints G + #{(u, v) | G.graph.Adj u v}`. -/
noncomputable def totalPieces [Fintype V] (G : TDGraph V) : ℕ := by
  classical
  exact G.totalEdgeBreakpoints + (Finset.univ.filter fun p : V × V ↦ G.graph.Adj p.1 p.2).card

/-- Formula for `totalPieces`. -/
theorem totalPieces_eq [Fintype V] (G : TDGraph V) [DecidableRel G.graph.Adj] :
    G.totalPieces =
      G.totalEdgeBreakpoints + (Finset.univ.filter fun p : V × V ↦ G.graph.Adj p.1 p.2).card := by
  classical
  unfold totalPieces
  congr 1
  exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)

/-- `totalEdgeBreakpoints G ≤ totalPieces G`. -/
theorem totalEdgeBreakpoints_le_totalPieces [Fintype V] (G : TDGraph V) :
    G.totalEdgeBreakpoints ≤ G.totalPieces := by
  classical
  exact Nat.le_add_right _ _

/-- Whenever `G` has at least one edge, `totalEdgeBreakpoints G + 1 ≤ totalPieces G`. -/
theorem totalEdgeBreakpoints_add_one_le_totalPieces [Fintype V] (G : TDGraph V)
    {u v : V} (hadj : G.graph.Adj u v) :
    G.totalEdgeBreakpoints + 1 ≤ G.totalPieces := by
  classical
  unfold totalPieces
  have hmem : (u, v) ∈ Finset.univ.filter fun p : V × V ↦ G.graph.Adj p.1 p.2 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
  have hpos : 1 ≤ (Finset.univ.filter fun p : V × V ↦ G.graph.Adj p.1 p.2).card :=
    Finset.card_pos.mpr ⟨(u, v), hmem⟩
  omega

/-- Induced subgraph preserves `IsPLEdges`. -/
theorem IsPLEdges.induce {G : TDGraph V} (h : G.IsPLEdges) (S : Set V) :
    (G.induce S).IsPLEdges :=
  fun u v ↦ h u.1 v.1

/-- Induced subgraph preserves `IsLinearEdges`. -/
theorem IsLinearEdges.induce {G : TDGraph V} (h : G.IsLinearEdges) (S : Set V) :
    (G.induce S).IsLinearEdges :=
  fun u v ↦ h u.1 v.1

/-- Induced subgraph does not increase `totalPieces`. -/
theorem totalPieces_induce_le [Fintype V] (G : TDGraph V) (S : Set V) [Fintype S] :
    (G.induce S).totalPieces ≤ G.totalPieces := by
  classical
  unfold totalPieces totalEdgeBreakpoints
  refine Nat.add_le_add ?_ ?_
  · let f : S × S → V × V := fun p ↦ (p.1.1, p.2.1)
    have hfinj : Function.Injective f := fun ⟨⟨a₁, _⟩, ⟨b₁, _⟩⟩ ⟨⟨a₂, _⟩, ⟨b₂, _⟩⟩ h ↦ by
      cases h; rfl
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    calc
      ∑ p : S × S, ((G.induce S).arrival p.1 p.2).breakpointCount
          = ∑ p ∈ (Finset.univ : Finset (S × S)).image f,
              (G.arrival p.1 p.2).breakpointCount := by
            rw [Finset.sum_image (fun x _ y _ h ↦ hfinj h)]
            rfl
      _ ≤ ∑ p : V × V, (G.arrival p.1 p.2).breakpointCount :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  · let f : S × S → V × V := fun p ↦ (p.1.1, p.2.1)
    have hfinj : Function.Injective f := fun ⟨⟨a₁, _⟩, ⟨b₁, _⟩⟩ ⟨⟨a₂, _⟩, ⟨b₂, _⟩⟩ h ↦ by
      cases h; rfl
    refine Finset.card_le_card_of_injOn f (fun p hp ↦ ?_) (fun _ _ _ _ h ↦ hfinj h)
    have hp' := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp'.2⟩)

/-- Convert a piecewise-linear `ArrivalFn` into a `MonotonePL`. -/
noncomputable def arrivalToMonotonePL (f : ArrivalFn) (hf : f.IsPiecewiseLinear) : MonotonePL := by
  classical
  exact if hfin : f.IsFinite then
    ⟨some f.toRealFun, fun _ h ↦ by
      cases h
      rcases ArrivalFn.isPiecewiseLinear_iff.mp hf with hinf | ⟨_, hpl⟩
      · exact (ArrivalFn.not_isFinite_infty (hinf ▸ hfin)).elim
      · exact ⟨ArrivalFn.monotoneOn_toRealFun hfin,
          fun t ht ↦ ht.trans (ArrivalFn.le_toRealFun hfin ht), hpl⟩⟩
  else MonotonePL.infty

/-- `evalENN` of `arrivalToMonotonePL` matches evaluation of `f` on `[0, ∞)`. -/
theorem evalENN_arrivalToMonotonePL (f : ArrivalFn) (hf : f.IsPiecewiseLinear) {t : ℝ}
    (ht : 0 ≤ t) :
    (arrivalToMonotonePL f hf).evalENN t = f (ENNReal.ofReal t) := by
  classical
  unfold arrivalToMonotonePL
  split_ifs with hfin
  · simp only [MonotonePL.evalENN, ArrivalFn.ofReal_toRealFun hfin ht]
  · rcases ArrivalFn.isPiecewiseLinear_iff.mp hf with rfl | ⟨hfin', _⟩
    · simp only [MonotonePL.infty, MonotonePL.evalENN, ArrivalFn.infty_apply]
    · exact (hfin hfin').elim

/-- `breakpointCount` of `arrivalToMonotonePL` equals `f.breakpointCount`. -/
theorem breakpointCount_arrivalToMonotonePL (f : ArrivalFn) (hf : f.IsPiecewiseLinear) :
    (arrivalToMonotonePL f hf).breakpointCount = f.breakpointCount := by
  classical
  unfold arrivalToMonotonePL
  split_ifs with hfin
  · simp only [MonotonePL.breakpointCount, ArrivalFn.breakpointCount_eq_ncard,
      ArrivalFn.breakpointSet_of_isFinite hfin]
  · rcases ArrivalFn.isPiecewiseLinear_iff.mp hf with rfl | ⟨hfin', _⟩
    · simp only [MonotonePL.infty, MonotonePL.breakpointCount, ArrivalFn.breakpointCount_infty]
    · exact (hfin hfin').elim

/-- On a graph with `IsPLEdges`, `endToEndArrival` is piecewise-linear. -/
theorem isPiecewiseLinear_endToEndArrival [Finite V] (G : TDGraph V) (hPL : G.IsPLEdges)
    (s d : V) : (G.endToEndArrival s d).IsPiecewiseLinear := by
  classical
  let _ : Finite (G.graph.Path s d) := G.finite_path s d
  let _ : Fintype (G.graph.Path s d) := Fintype.ofFinite _
  rw [G.endToEndArrival_eq_finsetInf s d]
  have hwalk_all : ∀ {u v : V} (w : G.graph.Walk u v), (G.walkArrival w).IsPiecewiseLinear := by
    intro u v w
    induction w with
    | nil =>
      rw [TDGraph.walkArrival_nil]
      exact ArrivalFn.isPiecewiseLinear_id
    | cons _ _ ih =>
      rw [TDGraph.walkArrival_cons]
      exact ArrivalFn.IsPiecewiseLinear.comp ih (hPL _ _)
  let B := Finset.univ.sup fun p : G.graph.Path s d ↦ (G.walkArrival p.1).breakpointCount
  exact (ArrivalFn.isPiecewiseLinear_and_pieceCount_finsetInf_le Finset.univ
    (fun p : G.graph.Path s d ↦ G.walkArrival p.1) B (fun p _ ↦ hwalk_all p.1)
    (fun p _ ↦ Finset.le_sup (f := fun q : G.graph.Path s d ↦ (G.walkArrival q.1).breakpointCount)
      (Finset.mem_univ p))).1

end TDGraph

/-! ### Theorem 4.4 of Foschini–Hershberger–Suri (`thm:n_to_the_log_n`, `main.tex:185-187`) -/

/-- Agreement of `walkMinPow G k` and `walkMinPowPL` on `[0, ∞)`. -/
private theorem evalENN_walkMinPowPL_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : TDGraph V) (hPL : G.IsPLEdges) :
    ∀ (k : ℕ) (u v : V) {t : ℝ}, 0 ≤ t →
      (walkMinPowPL (fun a b ↦ TDGraph.arrivalToMonotonePL (G.arrival a b) (hPL a b))
        k u v).evalENN t =
        G.walkMinPow k u v (ENNReal.ofReal t)
  | 0, u, v, t, ht => by
    rw [walkMinPowPL, TDGraph.walkMinPow_zero]
    split_ifs
    · simp only [MonotonePL.id, MonotonePL.evalENN, id_eq, ArrivalFn.id_apply]
    · exact TDGraph.evalENN_arrivalToMonotonePL _ _ ht
  | k + 1, u, v, t, ht => by
    rw [walkMinPowPL, TDGraph.walkMinPow_succ, ArrivalFn.finsetInf_apply,
      MonotonePL.evalENN_finsetInf Finset.univ]
    refine Finset.inf_congr rfl fun w _ ↦ ?_
    rw [MonotonePL.evalENN_comp, ArrivalFn.comp_apply]
    have h1 := evalENN_walkMinPowPL_eq G hPL k u w ht
    cases hfn : (walkMinPowPL
        (fun a b ↦ TDGraph.arrivalToMonotonePL (G.arrival a b) (hPL a b)) k u w).fn with
    | none =>
      simp only [MonotonePL.evalENN, hfn] at h1
      rw [← h1, ArrivalFn.map_top]
    | some ff =>
      simp only [MonotonePL.evalENN, hfn] at h1
      have hff_nn : 0 ≤ ff t :=
        ((walkMinPowPL (fun a b ↦ TDGraph.arrivalToMonotonePL (G.arrival a b) (hPL a b))
          k u w).valid ff hfn).2.1 t ht
      rw [← h1]
      exact evalENN_walkMinPowPL_eq G hPL k w v hff_nn

/-- Explicit piece-count version of **Theorem 4.4 of Foschini–Hershberger–Suri**
(`thm:n_to_the_log_n`, `main.tex:185-187`): for any `n`-vertex graph with linear edge arrival
functions, every end-to-end arrival function has at most `(2 * n ^ 2) ^ Nat.clog 2 n` pieces. -/
theorem thm_n_to_the_log_n_pieces {V : Type*} [Fintype V] (G : TDGraph V)
    (hlin : G.IsLinearEdges) (s d : V) :
    (G.endToEndArrival s d).pieceCount ≤
      (2 * Fintype.card V ^ 2) ^ Nat.clog 2 (Fintype.card V) := by
  classical
  let k := Nat.clog 2 (Fintype.card V)
  have hk : Fintype.card V ≤ 2 ^ k + 1 := by
    have hle : Fintype.card V ≤ 2 ^ k := Nat.le_pow_clog (by norm_num) (Fintype.card V)
    omega
  let E : V → V → MonotonePL :=
    fun a b ↦ TDGraph.arrivalToMonotonePL (G.arrival a b) (hlin.isPLEdges a b)
  have hE : ∀ u v : V, (E u v).pieceCount ≤ 1 := by
    intro u v
    rw [MonotonePL.pieceCount, TDGraph.breakpointCount_arrivalToMonotonePL,
      ArrivalFn.breakpointCount_eq_zero_of_isLinear (hlin u v)]
  have hpl_bound := pieceCount_walkMinPowPL_le E le_rfl hE k s d
  rw [mul_one] at hpl_bound
  have heval : ∀ t : ℝ, 0 ≤ t → (walkMinPowPL E k s d).evalENN t =
      G.endToEndArrival s d (ENNReal.ofReal t) := by
    intro t ht
    rw [G.endToEndArrival_eq_walkMinPow hk s d]
    exact evalENN_walkMinPowPL_eq G hlin.isPLEdges k s d ht
  cases hfn : (walkMinPowPL E k s d).fn with
  | none =>
    have hinf : G.endToEndArrival s d = ArrivalFn.infty := by
      apply ArrivalFn.ext_apply
      intro t
      cases t with
      | top => simp only [ArrivalFn.map_top]
      | coe x =>
        have hx : ((x : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (x : ℝ) := ENNReal.ofReal_coe_nnreal.symm
        rw [hx, ← heval (x : ℝ) x.coe_nonneg]
        simp only [MonotonePL.evalENN, hfn, ArrivalFn.infty_apply]
    rw [hinf, ArrivalFn.pieceCount_eq, ArrivalFn.breakpointCount_infty]
    exact Nat.one_le_pow k _ (by
      have : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨s⟩
      nlinarith)
  | some ff =>
    have hfin : (G.endToEndArrival s d).IsFinite := by
      rw [ArrivalFn.isFinite_iff]
      intro t ht
      rw [← heval t ht]
      simp only [MonotonePL.evalENN, hfn, ne_eq, ENNReal.ofReal_ne_top, not_false_eq_true]
    have hreal : ∀ t : ℝ, 0 ≤ t → (G.endToEndArrival s d).toRealFun t = ff t := by
      intro t ht
      have hnn := ((walkMinPowPL E k s d).valid ff hfn).2.1 t ht
      rw [ArrivalFn.toRealFun_apply, ← heval t ht]
      simp only [MonotonePL.evalENN, hfn, ENNReal.toReal_ofReal hnn]
    have hbp_eq : (G.endToEndArrival s d).breakpointSet = {t : ℝ | IsBreakpoint ff t} := by
      rw [ArrivalFn.breakpointSet_of_isFinite hfin]
      ext t
      simp only [Set.mem_ofPred_eq]
      constructor <;> intro hbp
      · exact (isBreakpoint_congr_of_eventuallyEq hbp.pos fun x hx1 _ ↦
          hreal x (by linarith)).mp hbp
      · exact (isBreakpoint_congr_of_eventuallyEq hbp.pos fun x hx1 _ ↦
          hreal x (by linarith)).mpr hbp
    rw [ArrivalFn.pieceCount_eq, ArrivalFn.breakpointCount_eq_ncard, hbp_eq]
    simpa only [MonotonePL.pieceCount, MonotonePL.breakpointCount, hfn] using hpl_bound

/-- **Theorem 4.4 of Foschini–Hershberger–Suri** (`thm:n_to_the_log_n`, `main.tex:185-187`):
for any `n`-vertex graph with linear edge arrival functions, every end-to-end arrival function
has at most `n ^ (10 * Real.log n)` breakpoints (i.e. `b(n) = n ^ O(log n)`). -/
theorem thm_n_to_the_log_n {V : Type*} [Fintype V] (G : TDGraph V)
    (hlin : G.IsLinearEdges) (s d : V) :
    ((G.endToEndArrival s d).breakpointCount : ℝ) ≤
      (Fintype.card V : ℝ) ^ (10 * Real.log (Fintype.card V : ℝ)) := by
  set n := Fintype.card V
  have hn_pos : 1 ≤ n := Fintype.card_pos_iff.mpr ⟨s⟩
  by_cases hn1 : n = 1
  · have hsd : s = d := Fintype.card_le_one_iff.mp (by omega) s d
    subst hsd
    rw [TDGraph.endToEndArrival_self, ArrivalFn.breakpointCount_id, Nat.cast_zero]
    positivity
  · have hn2 : 2 ≤ n := by omega
    have hpc := thm_n_to_the_log_n_pieces G hlin s d
    have hbp_le : (G.endToEndArrival s d).breakpointCount ≤ (2 * n ^ 2) ^ Nat.clog 2 n := by
      rw [ArrivalFn.pieceCount_eq] at hpc
      change (G.endToEndArrival s d).breakpointCount + 1 ≤ (2 * n ^ 2) ^ Nat.clog 2 n at hpc
      omega
    have hreal_le : ((G.endToEndArrival s d).breakpointCount : ℝ) ≤
        ((2 * (n : ℝ) ^ 2) ^ (Nat.clog 2 n : ℕ)) := by
      exact_mod_cast hbp_le
    refine hreal_le.trans ?_
    have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have h2n2 : (2 * (n : ℝ) ^ 2) ≤ (n : ℝ) ^ (3 : ℕ) := by nlinarith
    have hpow1 : (2 * (n : ℝ) ^ 2) ^ (Nat.clog 2 n : ℕ) ≤
        ((n : ℝ) ^ (3 : ℕ)) ^ (Nat.clog 2 n : ℕ) :=
      pow_le_pow_left₀ (by positivity) h2n2 _
    rw [← pow_mul] at hpow1
    refine hpow1.trans ?_
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
    have hlog2 : (0.69 : ℝ) < Real.log 2 := by
      have h1 := Real.log_two_gt_d9
      linarith
    have hlogn_ge : Real.log 2 ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by norm_num) hn_r
    have hclog_pos : 1 ≤ Nat.clog 2 n := by
      by_contra h0
      have hz : Nat.clog 2 n = 0 := by omega
      have h1 := Nat.le_pow_clog (by norm_num : 1 < 2) n
      rw [hz, pow_zero] at h1
      omega
    have hlt_pow : (2 : ℕ) ^ (Nat.clog 2 n - 1) < n :=
      (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mp
        (show Nat.clog 2 n - 1 < Nat.clog 2 n by omega)
    have hlt_r : (2 : ℝ) ^ (Nat.clog 2 n - 1 : ℕ) < (n : ℝ) := by exact_mod_cast hlt_pow
    have hlog_lt : ((Nat.clog 2 n - 1 : ℕ) : ℝ) * Real.log 2 < Real.log (n : ℝ) := by
      rw [← Real.log_pow]
      exact Real.log_lt_log (by positivity) hlt_r
    have hsub_cast : ((Nat.clog 2 n - 1 : ℕ) : ℝ) = (Nat.clog 2 n : ℝ) - 1 := by
      rw [Nat.cast_sub hclog_pos, Nat.cast_one]
    rw [hsub_cast] at hlog_lt
    push_cast
    nlinarith

/-! ### Tight Walks, Threshold Partitions, and Lemma 4.2 (`lem:k_times_more`) -/

/-- A walk `p` from `u` to `v` is *tight* from source `s` at departure time `t` if every vertex
on `p` has a finite arrival function from `s` and every step achieves the exact optimal arrival
time from `s` at time `t`. -/
def IsTightWalk {V : Type*} (G : TDGraph V) (s : V) (t : ℝ) :
    ∀ {u v : V}, G.graph.Walk u v → Prop
  | u, _, .nil => (G.endToEndArrival s u).IsFinite
  | u, _, .cons (v := b) _ q =>
      (G.endToEndArrival s u).IsFinite ∧
      G.arrival u b (G.endToEndArrival s u (ENNReal.ofReal t)) =
        G.endToEndArrival s b (ENNReal.ofReal t) ∧
      IsTightWalk G s t q

/-- The starting vertex of any tight walk has finite end-to-end arrival from `s`. -/
theorem IsTightWalk.head_isFinite {V : Type*} {G : TDGraph V} {s : V} {t : ℝ}
    {u v : V} {p : G.graph.Walk u v} (hp : IsTightWalk G s t p) :
    (G.endToEndArrival s u).IsFinite := by
  cases p with
  | nil => exact hp
  | cons _ _ => exact hp.1

/-- First-step tightness of a nonempty tight walk. -/
theorem IsTightWalk.cons_step {V : Type*} {G : TDGraph V} {s : V} {t : ℝ}
    {u b v : V} {hadj : G.graph.Adj u b} {q : G.graph.Walk b v}
    (hp : IsTightWalk G s t (.cons hadj q)) :
    G.arrival u b (G.endToEndArrival s u (ENNReal.ofReal t)) =
      G.endToEndArrival s b (ENNReal.ofReal t) := by
  exact hp.2.1

/-- Tail of a nonempty tight walk is tight. -/
theorem IsTightWalk.cons_tail {V : Type*} {G : TDGraph V} {s : V} {t : ℝ}
    {u b v : V} {hadj : G.graph.Adj u b} {q : G.graph.Walk b v}
    (hp : IsTightWalk G s t (.cons hadj q)) :
    IsTightWalk G s t q := by
  exact hp.2.2

/-- Splitting a nonempty walk into its prefix and final edge. -/
private theorem exists_walk_split_last {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hlen : 1 ≤ p.length) :
    ∃ (w : V) (p₁ : G.Walk u w) (p₂ : G.Walk w v),
      p₁.length = p.length - 1 ∧
      (∃ (hwv : G.Adj w v), p₂ = .cons hwv .nil) ∧
      p₁.append p₂ = p := by
  induction p with
  | nil => simp only [SimpleGraph.Walk.length_nil] at hlen; omega
  | @cons a b c hab q ih =>
    cases q with
    | nil =>
      exact ⟨a, .nil, .cons hab .nil, rfl, ⟨hab, rfl⟩, rfl⟩
    | cons hbc r =>
      have hlen' : 1 ≤ (SimpleGraph.Walk.cons hbc r).length := by
        simp only [SimpleGraph.Walk.length_cons]; omega
      obtain ⟨w, q₁, q₂, hlen1, h2, happ⟩ := ih hlen'
      refine ⟨w, .cons hab q₁, q₂, ?_, h2, ?_⟩
      · simp only [SimpleGraph.Walk.length_cons] at hlen1 ⊢; omega
      · simp only [SimpleGraph.Walk.cons_append, happ]

/-- Splitting a walk at any index `m ≤ p.length` preserving `IsTightWalk`. -/
private theorem exists_tight_walk_split {V : Type*} {G : TDGraph V} {s : V} {t : ℝ} :
    ∀ {u v : V} (p : G.graph.Walk u v) (_htight : IsTightWalk G s t p)
      (m : ℕ) (_hm : m ≤ p.length),
      ∃ (w : V) (p₁ : G.graph.Walk u w) (p₂ : G.graph.Walk w v),
        p₁.length = m ∧ p₂.length = p.length - m ∧
        IsTightWalk G s t p₁ ∧ IsTightWalk G s t p₂
  | u, _, .nil, htight, 0, _ => ⟨u, .nil, .nil, rfl, rfl, htight, htight⟩
  | _, _, .nil, _, _ + 1, hm => by simp only [SimpleGraph.Walk.length_nil] at hm; omega
  | u, v, .cons hadj q, htight, 0, _ =>
      ⟨u, .nil, .cons hadj q, rfl, rfl, htight.1, htight⟩
  | u, v, .cons hadj q, htight, m + 1, hm => by
      simp only [SimpleGraph.Walk.length_cons] at hm
      obtain ⟨w, q₁, q₂, h1, h2, ht1, ht2⟩ :=
        exists_tight_walk_split q htight.2.2 m (by omega)
      refine ⟨w, .cons hadj q₁, q₂, by simp only [SimpleGraph.Walk.length_cons, h1], ?_,
        ⟨htight.1, htight.2.1, ht1⟩, ht2⟩
      simp only [SimpleGraph.Walk.length_cons]
      omega

/-- Appending two tight walks yields a tight walk. -/
private theorem IsTightWalk.append {V : Type*} {G : TDGraph V} {s : V} {t : ℝ}
    {u w v : V} {p₁ : G.graph.Walk u w} {p₂ : G.graph.Walk w v}
    (h1 : IsTightWalk G s t p₁) (h2 : IsTightWalk G s t p₂) :
    IsTightWalk G s t (p₁.append p₂) := by
  induction p₁ with
  | nil => exact h2
  | cons hadj q ih => exact ⟨h1.1, h1.2.1, ih h1.2.2 h2⟩

/-- Lexicographic shortest-path tree existence: for every reachable vertex `d` at time `t ≥ 0`,
there exists a tight simple path from `s` to `d`. -/
theorem exists_tight_isPath {V : Type*} [Finite V]
    (G : TDGraph V) (hPL : G.IsPLEdges) (s : V) {t : ℝ} (ht0 : 0 ≤ t) :
    ∀ v : V, (G.endToEndArrival s v).IsFinite →
      ∃ p : G.graph.Walk s v, p.IsPath ∧ IsTightWalk G s t p := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let minLen : V → ℕ := fun v ↦
    if hv : (G.endToEndArrival s v).IsFinite then
      Nat.find (show ∃ k : ℕ, ∃ p : G.graph.Walk s v, p.length = k ∧
        G.walkArrival p (ENNReal.ofReal t) = G.endToEndArrival s v (ENNReal.ofReal t) from by
        obtain ⟨p, _, hp⟩ := G.exists_isPath_eq_endToEndArrival (hv.apply_ofReal_ne_top ht0)
        exact ⟨p.length, p, rfl, hp⟩)
    else 0
  let lexLt : V → V → Prop := fun u v ↦
    (G.endToEndArrival s u).toRealFun t < (G.endToEndArrival s v).toRealFun t ∨
    ((G.endToEndArrival s u).toRealFun t = (G.endToEndArrival s v).toRealFun t ∧
      minLen u < minLen v)
  have hlex_trans : ∀ {a b c}, lexLt a b → lexLt b c → lexLt a c := by
    intro a b c h1 h2
    rcases h1 with h1 | ⟨h1e, h1l⟩ <;> rcases h2 with h2 | ⟨h2e, h2l⟩
    · exact Or.inl (h1.trans h2)
    · exact Or.inl (h2e ▸ h1)
    · exact Or.inl (h1e.symm ▸ h2)
    · exact Or.inr ⟨h1e.trans h2e, h1l.trans h2l⟩
  have hlex_irrefl : ∀ a, ¬ lexLt a a := fun a h ↦ by
    rcases h with h | ⟨_, h⟩
    · exact lt_irrefl _ h
    · exact lt_irrefl _ h
  have hstep_pred : ∀ (v : V) (hv : (G.endToEndArrival s v).IsFinite),
      v = s ∨ ∃ (u : V), ∃ (_huv : G.graph.Adj u v),
        (G.endToEndArrival s u).IsFinite ∧
        lexLt u v ∧
        G.arrival u v (G.endToEndArrival s u (ENNReal.ofReal t)) =
          G.endToEndArrival s v (ENNReal.ofReal t) := by
    intro v hv
    have hspec : ∃ p : G.graph.Walk s v, p.length = minLen v ∧
        G.walkArrival p (ENNReal.ofReal t) = G.endToEndArrival s v (ENNReal.ofReal t) := by
      simpa only [minLen, hv, ↓reduceDIte] using
        Nat.find_spec (show ∃ k : ℕ, ∃ p : G.graph.Walk s v, p.length = k ∧
          G.walkArrival p (ENNReal.ofReal t) = G.endToEndArrival s v (ENNReal.ofReal t) from by
          obtain ⟨p, _, hp⟩ := G.exists_isPath_eq_endToEndArrival (hv.apply_ofReal_ne_top ht0)
          exact ⟨p.length, p, rfl, hp⟩)
    obtain ⟨p, hplen, hpeq⟩ := hspec
    cases p with
    | nil => exact Or.inl rfl
    | @cons a' b' c' hadj q =>
      right
      let q' := SimpleGraph.Walk.cons hadj q
      have hq'_len : 1 ≤ q'.length := by simp only [q', SimpleGraph.Walk.length_cons]; omega
      obtain ⟨u, q_pre, q_last, _, ⟨huv_adj, hlast_eq⟩, happ⟩ :=
        exists_walk_split_last q' hq'_len
      have hpre_lt : q_pre.length < minLen v := by
        have hq'_eq : q'.length = minLen v := hplen
        have hlen_app : q_pre.length + 1 = q'.length := by
          rw [← happ, SimpleGraph.Walk.length_append, hlast_eq]; rfl
        omega
      have hwalk_eq : G.arrival u v (G.walkArrival q_pre (ENNReal.ofReal t)) =
          G.endToEndArrival s v (ENNReal.ofReal t) := by
        rw [← hpeq]
        change G.arrival u v (G.walkArrival q_pre (ENNReal.ofReal t)) =
          G.walkArrival q' (ENNReal.ofReal t)
        rw [← happ, TDGraph.walkArrival_append, hlast_eq, TDGraph.walkArrival_cons,
          TDGraph.walkArrival_nil, ArrivalFn.id_comp, ArrivalFn.comp_apply]
      have hu_le : G.endToEndArrival s u (ENNReal.ofReal t) ≤
          G.walkArrival q_pre (ENNReal.ofReal t) :=
        G.endToEndArrival_le_walkArrival q_pre (ENNReal.ofReal t)
      have hqpre_le_v : G.walkArrival q_pre (ENNReal.ofReal t) ≤
          G.endToEndArrival s v (ENNReal.ofReal t) := by
        rw [← hwalk_eq]; exact (G.arrival u v).le_apply _
      have hu_fin : (G.endToEndArrival s u).IsFinite := by
        rcases ArrivalFn.isPiecewiseLinear_iff.mp (G.isPiecewiseLinear_endToEndArrival hPL s u) with
          hinf | ⟨hfin, _⟩
        · exfalso
          have htop : G.endToEndArrival s u (ENNReal.ofReal t) = ⊤ := by
            rw [hinf, ArrivalFn.infty_apply]
          have h1 := (htop ▸ hu_le).trans hqpre_le_v
          rw [top_le_iff] at h1
          exact hv.apply_ofReal_ne_top ht0 h1
        · exact hfin
      have hu_lex : lexLt u v := by
        have hτ_le : (G.endToEndArrival s u).toRealFun t ≤
            (G.endToEndArrival s v).toRealFun t := by
          rw [ArrivalFn.toRealFun_apply, ArrivalFn.toRealFun_apply]
          exact ENNReal.toReal_mono (hv.apply_ofReal_ne_top ht0) (hu_le.trans hqpre_le_v)
        rcases lt_or_eq_of_le hτ_le with hlt | heq
        · exact Or.inl hlt
        · right
          refine ⟨heq, ?_⟩
          have hu_eq_v : G.endToEndArrival s u (ENNReal.ofReal t) =
              G.endToEndArrival s v (ENNReal.ofReal t) := by
            rw [← ArrivalFn.ofReal_toRealFun hu_fin ht0,
              ← ArrivalFn.ofReal_toRealFun hv ht0, heq]
          have hq_eq : G.walkArrival q_pre (ENNReal.ofReal t) =
              G.endToEndArrival s u (ENNReal.ofReal t) :=
            le_antisymm (hqpre_le_v.trans (le_of_eq hu_eq_v.symm)) hu_le
          have hmin_le : minLen u ≤ q_pre.length := by
            simp only [minLen, hu_fin, ↓reduceDIte]
            exact Nat.find_min' _ ⟨q_pre, rfl, hq_eq⟩
          exact lt_of_le_of_lt hmin_le hpre_lt
      have htight_uv : G.arrival u v (G.endToEndArrival s u (ENNReal.ofReal t)) =
          G.endToEndArrival s v (ENNReal.ofReal t) := by
        apply le_antisymm
        · exact ((G.arrival u v).mono hu_le).trans (le_of_eq hwalk_eq)
        · exact (G.endToEndArrival_triangle s u v (ENNReal.ofReal t)).trans
            (by rw [ArrivalFn.comp_apply]; exact G.endToEndArrival_le_arrival u v _)
      exact ⟨u, huv_adj, hu_fin, hu_lex, htight_uv⟩
  suffices ∀ (m : ℕ) (v : V), (G.endToEndArrival s v).IsFinite →
      (Finset.univ.filter fun u : V ↦ lexLt u v).card ≤ m →
      ∃ p : G.graph.Walk s v, p.IsPath ∧ IsTightWalk G s t p ∧
        (∀ x ∈ p.support, x = v ∨ lexLt x v) by
    intro v hv
    obtain ⟨p, hp1, hp2, _⟩ := this (Fintype.card V) v hv (Finset.card_le_univ _)
    exact ⟨p, hp1, hp2⟩
  intro m
  induction m with
  | zero =>
    intro v hv hcard
    rcases hstep_pred v hv with rfl | ⟨u, _, _, hu_lex, _⟩
    · exact ⟨.nil, SimpleGraph.Walk.IsPath.nil, hv, fun x hx ↦ Or.inl (List.mem_singleton.mp hx)⟩
    · exfalso
      have hmem : u ∈ Finset.univ.filter fun x : V ↦ lexLt x v :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_lex⟩
      have hpos := Finset.card_pos.mpr ⟨u, hmem⟩
      omega
  | succ m ih =>
    intro v hv hcard
    rcases hstep_pred v hv with rfl | ⟨u, huv_adj, hu_fin, hu_lex, htight_uv⟩
    · exact ⟨.nil, SimpleGraph.Walk.IsPath.nil, hv, fun x hx ↦ Or.inl (List.mem_singleton.mp hx)⟩
    · have hsub_u : (Finset.univ.filter fun x : V ↦ lexLt x u) ⊆
          (Finset.univ.filter fun x : V ↦ lexLt x v).erase u := by
        intro x hx
        have hxu : lexLt x u := (Finset.mem_filter.mp hx).2
        exact Finset.mem_erase.mpr
          ⟨fun h ↦ hlex_irrefl u (h ▸ hxu),
            Finset.mem_filter.mpr ⟨Finset.mem_univ x, hlex_trans hxu hu_lex⟩⟩
      have hu_card : (Finset.univ.filter fun x : V ↦ lexLt x u).card ≤ m := by
        have h1 := Finset.card_le_card hsub_u
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_lex⟩)] at h1
        omega
      obtain ⟨pu, hpu_path, hpu_tight, hpu_lex⟩ := ih u hu_fin hu_card
      have hv_not_pu : v ∉ pu.support := by
        intro hmem
        rcases hpu_lex v hmem with rfl | hvu
        · exact hlex_irrefl v hu_lex
        · exact hlex_irrefl v (hlex_trans hvu hu_lex)
      refine ⟨pu.concat huv_adj, hpu_path.concat hv_not_pu huv_adj, ?_, ?_⟩
      · rw [SimpleGraph.Walk.concat_eq_append]
        exact hpu_tight.append ⟨hu_fin, htight_uv, hv⟩
      · intro x hx
        rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · rcases hpu_lex x hx with rfl | hxu
          · exact Or.inr hu_lex
          · exact Or.inr (hlex_trans hxu hu_lex)
        · exact Or.inl rfl

/-- On an open interval `I` (contained in `(0, ∞)`) where every edge `(u, v)` agrees at `τ_u(t)`
with a `MonotonePL` matrix `E u v`, `walkMinPowPL E (Nat.clog 2 n) s d` matches
`G.endToEndArrival s d` pointwise on `I`. -/
theorem endToEndArrival_eq_walkMinPowPL_on {V : Type*} [Fintype V] [DecidableEq V]
    (G : TDGraph V) (s : V) (E : V → V → MonotonePL) (P : ℝ → Prop)
    (hP_pos : ∀ t, P t → 0 ≤ t)
    (hmatch : ∀ u v : V, (G.endToEndArrival s u).IsFinite → ∀ t : ℝ, P t →
      (E u v).evalENN ((G.endToEndArrival s u).toRealFun t) =
        G.arrival u v (G.endToEndArrival s u (ENNReal.ofReal t)))
    (hunreach : ∀ u v : V, ¬ (G.endToEndArrival s u).IsFinite → E u v = MonotonePL.infty)
    (hPL : G.IsPLEdges) :
    ∀ (d : V) (t : ℝ), P t →
      (walkMinPowPL E (Nat.clog 2 (Fintype.card V)) s d).evalENN t =
        G.endToEndArrival s d (ENNReal.ofReal t) := by
  classical
  have hlower : ∀ (k : ℕ) (u v : V) (t x : ℝ), P t → 0 ≤ x →
      G.endToEndArrival s u (ENNReal.ofReal t) ≤ ENNReal.ofReal x →
      G.endToEndArrival s v (ENNReal.ofReal t) ≤ (walkMinPowPL E k u v).evalENN x := by
    intro k
    induction k with
    | zero =>
      intro u v t x hPt hx hle
      simp only [walkMinPowPL]
      split_ifs with huv
      · subst huv; simpa only [MonotonePL.id, MonotonePL.evalENN, id_eq] using hle
      · by_cases hu_fin : (G.endToEndArrival s u).IsFinite
        · have hτ_le : (G.endToEndArrival s u).toRealFun t ≤ x := by
            have h1 := hle
            rw [← ArrivalFn.ofReal_toRealFun hu_fin (hP_pos t hPt),
              ENNReal.ofReal_le_ofReal_iff hx] at h1
            exact h1
          have hτ_nn : 0 ≤ (G.endToEndArrival s u).toRealFun t :=
            (hP_pos t hPt).trans (ArrivalFn.le_toRealFun hu_fin (hP_pos t hPt))
          have hmono := (E u v).evalENN_mono hτ_nn hτ_le
          rw [hmatch u v hu_fin t hPt] at hmono
          have htri : G.endToEndArrival s v (ENNReal.ofReal t) ≤
              G.arrival u v (G.endToEndArrival s u (ENNReal.ofReal t)) :=
            (G.endToEndArrival_triangle s u v (ENNReal.ofReal t)).trans
              (by rw [ArrivalFn.comp_apply]; exact G.endToEndArrival_le_arrival u v _)
          exact htri.trans hmono
        · rw [hunreach u v hu_fin, MonotonePL.evalENN_infty]; exact le_top
    | succ k ih =>
      intro u v t x hPt hx hle
      simp only [walkMinPowPL]
      rw [MonotonePL.evalENN_finsetInf Finset.univ]
      refine Finset.le_inf fun w _ ↦ ?_
      rw [MonotonePL.evalENN_comp]
      cases hfn : (walkMinPowPL E k u w).fn with
      | none => exact le_top
      | some ff =>
        have h1 := ih u w t x hPt hx hle
        simp only [MonotonePL.evalENN, hfn] at h1
        have hff_nn := ((walkMinPowPL E k u w).valid ff hfn).2.1 x hx
        exact ih w v t (ff x) hPt hff_nn h1
  have hwalk_upper : ∀ (k : ℕ) (u v : V) (t : ℝ), P t →
      ∀ (p : G.graph.Walk u v), p.length ≤ 2 ^ k → IsTightWalk G s t p →
      (walkMinPowPL E k u v).evalENN ((G.endToEndArrival s u).toRealFun t) ≤
        G.endToEndArrival s v (ENNReal.ofReal t) := by
    intro k
    induction k with
    | zero =>
      intro u v t hPt p hlen htight
      cases p with
      | nil =>
        simp only [walkMinPowPL, ↓reduceIte, MonotonePL.id, MonotonePL.evalENN, id_eq]
        rw [ArrivalFn.ofReal_toRealFun htight (hP_pos t hPt)]
      | cons hadj q =>
        cases q with
        | nil =>
          simp only [walkMinPowPL]
          split_ifs with hab
          · subst hab; exact (hadj.ne rfl).elim
          · rw [hmatch u v htight.1 t hPt]
            exact le_of_eq htight.2.1
        | cons _ _ =>
          simp only [SimpleGraph.Walk.length_cons] at hlen; omega
    | succ k ih =>
      intro u v t hPt p hlen htight
      let m := min p.length (2 ^ k)
      obtain ⟨w, p₁, p₂, hp₁_len, hp₂_len, ht₁, ht₂⟩ :=
        exists_tight_walk_split p htight m (min_le_left _ _)
      have h1 := ih u w t hPt p₁ (by rw [hp₁_len]; exact min_le_right _ _) ht₁
      have h2 := ih w v t hPt p₂ (by
        have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
        omega) ht₂
      have hu_nn : 0 ≤ (G.endToEndArrival s u).toRealFun t := by
        rw [ArrivalFn.toRealFun_apply]; exact ENNReal.toReal_nonneg
      simp only [walkMinPowPL]
      rw [MonotonePL.evalENN_finsetInf Finset.univ]
      refine (Finset.inf_le (Finset.mem_univ w)).trans ?_
      rw [MonotonePL.evalENN_comp]
      have hw_fin : (G.endToEndArrival s w).IsFinite := by
        cases p₂ with
        | nil => exact ht₂
        | cons _ _ => exact ht₂.1
      cases hfn : (walkMinPowPL E k u w).fn with
      | none =>
        simp only [MonotonePL.evalENN, hfn] at h1
        rw [top_le_iff] at h1
        exact (hw_fin.apply_ofReal_ne_top (hP_pos t hPt) h1).elim
      | some ff =>
        simp only [MonotonePL.evalENN, hfn] at h1
        have hff_le : ff ((G.endToEndArrival s u).toRealFun t) ≤
            (G.endToEndArrival s w).toRealFun t := by
          have hw_nn : 0 ≤ (G.endToEndArrival s w).toRealFun t := by
            rw [ArrivalFn.toRealFun_apply]; exact ENNReal.toReal_nonneg
          rw [← ArrivalFn.ofReal_toRealFun hw_fin (hP_pos t hPt),
            ENNReal.ofReal_le_ofReal_iff hw_nn] at h1
          exact h1
        have hff_nn := ((walkMinPowPL E k u w).valid ff hfn).2.1 _ hu_nn
        exact ((walkMinPowPL E k w v).evalENN_mono hff_nn hff_le).trans h2
  intro d t hPt
  have ht0 := hP_pos t hPt
  apply le_antisymm
  · by_cases hd_fin : (G.endToEndArrival s d).IsFinite
    · obtain ⟨p, hp_path, hp_tight⟩ := exists_tight_isPath G hPL s ht0 d hd_fin
      have hlen_le : p.length ≤ 2 ^ Nat.clog 2 (Fintype.card V) := by
        have h1 : p.length < Fintype.card V := hp_path.length_lt
        have h2 : Fintype.card V ≤ 2 ^ Nat.clog 2 (Fintype.card V) :=
          Nat.le_pow_clog (by norm_num) (Fintype.card V)
        omega
      have hup := hwalk_upper (Nat.clog 2 (Fintype.card V)) s d t hPt p hlen_le hp_tight
      have hs_self : (G.endToEndArrival s s).toRealFun t = t := by
        rw [TDGraph.endToEndArrival_self, ArrivalFn.toRealFun_apply, ArrivalFn.id_apply,
          ENNReal.toReal_ofReal ht0]
      rwa [hs_self] at hup
    · rcases ArrivalFn.isPiecewiseLinear_iff.mp (G.isPiecewiseLinear_endToEndArrival hPL s d) with
        hinf | ⟨hfin, _⟩
      · rw [hinf, ArrivalFn.infty_apply]; exact le_top
      · exact (hd_fin hfin).elim
  · exact hlower (Nat.clog 2 (Fintype.card V)) s d t t hPt ht0
      (by rw [TDGraph.endToEndArrival_self, ArrivalFn.id_apply])

/-- Threshold finset for pulling back the breakpoints of a piecewise-linear arrival function `f`
through a monotone arrival curve `τ`. On any open interval `(a, b)` or ray `(a, ∞)` disjoint from
this finset, `f.toRealFun (τ t)` equals a single monotone affine function `c * τ t + d` (`0 ≤ c`).
-/
theorem exists_threshold_finset_for_fn {τ : ℝ → ℝ}
    (hτ_mono : MonotoneOn τ (Set.Ici 0)) (hτ_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ τ t)
    (f : ArrivalFn) (hf_pl : f.IsPiecewiseLinear) :
    ∃ U : Finset ℝ, (∀ x ∈ U, 0 < x) ∧ U.card ≤ f.breakpointCount ∧
      (∀ (P : ℝ → Prop), (∃ t, P t) → (∀ t, P t → 0 < t) →
        (∀ x ∈ U, (∀ t, P t → t < x) ∨ (∀ t, P t → x < t)) →
        f = ArrivalFn.infty ∨
          (f.IsFinite ∧ ∃ c d : ℝ, 0 ≤ c ∧
            ∀ t : ℝ, P t → f.toRealFun (τ t) = c * τ t + d)) := by
  classical
  rcases ArrivalFn.isPiecewiseLinear_iff.mp hf_pl with rfl | ⟨hf_fin, hpl⟩
  · exact ⟨∅, fun _ h ↦ (Finset.notMem_empty _ h).elim, Nat.zero_le _,
      fun _ _ _ _ ↦ Or.inl rfl⟩
  · obtain ⟨B, hB_pl, hB_eq⟩ := hpl.exists_exact_knots
    let thresh : ℝ → ℝ := fun β ↦ sInf {t : ℝ | 0 ≤ t ∧ β ≤ τ t}
    let U : Finset ℝ := (B.image thresh).filter (0 < ·)
    have hU_card : U.card ≤ f.breakpointCount := by
      rw [ArrivalFn.breakpointCount_eq_ncard, ArrivalFn.breakpointSet_of_isFinite hf_fin,
        ← hB_eq, Set.ncard_coe_finset]
      exact (Finset.card_filter_le _ _).trans Finset.card_image_le
    refine ⟨U, fun x hx ↦ (Finset.mem_filter.mp hx).2, hU_card, ?_⟩
    intro P ⟨t₀, hPt₀⟩ hP_pos hP_disj
    have hP_nn : ∀ t, P t → 0 ≤ t := fun t ht ↦ le_of_lt (hP_pos t ht)
    right
    refine ⟨hf_fin, ?_⟩
    have hno_cross : ∀ β ∈ B, (∀ t, P t → τ t < β) ∨ (∀ t, P t → β ≤ τ t) := by
      intro β hβ
      by_contra hboth
      push Not at hboth
      obtain ⟨⟨t₁, hPt₁, hge₁⟩, ⟨t₂, hPt₂, hlt₂⟩⟩ := hboth
      let t_star := thresh β
      have hne_set : ({t : ℝ | 0 ≤ t ∧ β ≤ τ t}).Nonempty := ⟨t₁, hP_nn t₁ hPt₁, hge₁⟩
      have hbdd : BddBelow {t : ℝ | 0 ≤ t ∧ β ≤ τ t} := ⟨0, fun _ h ↦ h.1⟩
      have hstar_le : t_star ≤ t₁ := csInf_le hbdd ⟨hP_nn t₁ hPt₁, hge₁⟩
      have ht₂_le : t₂ ≤ t_star := by
        refine le_csInf hne_set fun t ⟨ht_nn, hβt⟩ ↦ ?_
        by_contra hlt
        push Not at hlt
        have := hτ_mono ht_nn (hP_nn t₂ hPt₂) (le_of_lt hlt)
        linarith
      have hstar_pos : 0 < t_star := lt_of_lt_of_le (hP_pos t₂ hPt₂) ht₂_le
      have hmem : t_star ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨β, hβ, rfl⟩, hstar_pos⟩
      rcases hP_disj t_star hmem with hlt | hgt
      · linarith [hlt t₁ hPt₁]
      · linarith [hgt t₂ hPt₂]
    let B_lo := B.filter fun β ↦ ∀ t, P t → β ≤ τ t
    let B_hi := B.filter fun β ↦ ∀ t, P t → τ t < β
    let L : ℝ := if hlo : B_lo.Nonempty then B_lo.max' hlo else 0
    have hL_nn : 0 ≤ L := by
      dsimp only [L]
      split_ifs with hlo
      · exact le_of_lt (hB_pl.knots_pos _ (Finset.mem_filter.mp (B_lo.max'_mem hlo)).1)
      · exact le_rfl
    have hL_le : ∀ t, P t → L ≤ τ t := by
      intro t hPt
      dsimp only [L]
      split_ifs with hlo
      · exact (Finset.mem_filter.mp (B_lo.max'_mem hlo)).2 t hPt
      · exact hτ_nn t (hP_nn t hPt)
    by_cases hhi : B_hi.Nonempty
    · let R := B_hi.min' hhi
      have hR_gt : ∀ t, P t → τ t < R := (Finset.mem_filter.mp (B_hi.min'_mem hhi)).2
      have hLR : L < R := lt_of_le_of_lt (hL_le t₀ hPt₀) (hR_gt t₀ hPt₀)
      have hdisj : ∀ β ∈ B, ¬ (L < β ∧ β < R) := by
        intro β hβ ⟨h1, h2⟩
        rcases hno_cross β hβ with hlt | hge
        · exact not_lt_of_ge (B_hi.min'_le β (Finset.mem_filter.mpr ⟨hβ, hlt⟩)) h2
        · have hβ_lo : β ∈ B_lo := Finset.mem_filter.mpr ⟨hβ, hge⟩
          have hlo_ne : B_lo.Nonempty := ⟨β, hβ_lo⟩
          have hβ_le : β ≤ L := by
            simp only [L, hlo_ne, ↓reduceDIte]; exact B_lo.le_max' β hβ_lo
          linarith
      obtain ⟨c, d, hcd⟩ := hB_pl.affine_on_Ioo hL_nn hLR hdisj
      have hc_nn : 0 ≤ c := by
        have h1 := hcd ((2 * L + R) / 3) (by linarith) (by linarith)
        have h2 := hcd ((L + 2 * R) / 3) (by linarith) (by linarith)
        have hm := ArrivalFn.monotoneOn_toRealFun hf_fin
          (show (0 : ℝ) ≤ (2 * L + R) / 3 by linarith)
          (show (0 : ℝ) ≤ (L + 2 * R) / 3 by linarith) (by linarith)
        nlinarith
      exact ⟨c, d, hc_nn, fun t hPt ↦
        eq_affine_on_Icc_of_Ioo hB_pl.continuousOn hL_nn hLR hcd (τ t)
          (hL_le t hPt) (le_of_lt (hR_gt t hPt))⟩
    · have hdisj : ∀ β ∈ B, ¬ L < β := by
        intro β hβ hLβ
        rcases hno_cross β hβ with hlt | hge
        · exact hhi ⟨β, Finset.mem_filter.mpr ⟨hβ, hlt⟩⟩
        · have hβ_lo : β ∈ B_lo := Finset.mem_filter.mpr ⟨hβ, hge⟩
          have hlo_ne : B_lo.Nonempty := ⟨β, hβ_lo⟩
          have hβ_le : β ≤ L := by
            simp only [L, hlo_ne, ↓reduceDIte]; exact B_lo.le_max' β hβ_lo
          linarith
      obtain ⟨c, d, hcd⟩ := hB_pl.affine_on_Ioi hL_nn hdisj
      have hc_nn : 0 ≤ c := by
        have h1 := hcd L le_rfl
        have h2 := hcd (L + 1) (by linarith)
        have hm := ArrivalFn.monotoneOn_toRealFun hf_fin hL_nn
          (show (0 : ℝ) ≤ L + 1 by linarith) (by linarith)
        nlinarith
      exact ⟨c, d, hc_nn, fun t hPt ↦ hcd (τ t) (hL_le t hPt)⟩


end Papers.arxiv_1706_01508
