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

public import Papers.arxiv_1706_01508.PiecewiseLinear

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Sorted Piece-List Carrier and Collinear Normalization (`PLPiece`, `PLFun`, `plNormalize`)

This module defines the concrete sorted piece-list representation of FIFO piecewise-linear arrival
functions used by the reduction algorithm in Section 4.2 of Borradaile and Shirley
(`arXiv:1706.01508`, `main.tex:340-347`), together with linear-time collinear normalization
(`plNormalize`) and canonical conversion from `ArrivalFn.IsPiecewiseLinear`
(`exists_plFun_of_isPiecewiseLinear`).

## Main definitions

* `Papers.arxiv_1706_01508.PLPiece`, `Papers.arxiv_1706_01508.PLPiece.eval`.
* `Papers.arxiv_1706_01508.PLFun`, `Papers.arxiv_1706_01508.PLFun.numPieces`,
  `Papers.arxiv_1706_01508.evalPieces`, `Papers.arxiv_1706_01508.ValidPiecesFrom`,
  `Papers.arxiv_1706_01508.PLFun.Valid`, `Papers.arxiv_1706_01508.PLFun.toArrivalFn`.
* `Papers.arxiv_1706_01508.plNormalizePieces`, `Papers.arxiv_1706_01508.plNormalize`.

## Main results

* `Papers.arxiv_1706_01508.plNormalize_spec`.
* `Papers.arxiv_1706_01508.exists_plFun_of_isPiecewiseLinear`.
-/

public section

namespace Papers.arxiv_1706_01508

open scoped ENNReal

/-! ### Piece-List Representation and Semantics -/

/-- A single linear segment `t ↦ slope * t + intercept` active starting from `start : ℝ`. -/
@[ext]
structure PLPiece where
  /-- Left endpoint of the piece (`0` for the initial piece). -/
  start : ℝ
  /-- Nonnegative slope `a ≥ 0` on this segment. -/
  slope : ℝ
  /-- Intercept `b` on this segment. -/
  intercept : ℝ

/-- Evaluate a single linear piece at `t : ℝ`. -/
@[expose]
def PLPiece.eval (p : PLPiece) (t : ℝ) : ℝ :=
  p.slope * t + p.intercept

/-- Equation lemma for `PLPiece.eval`. -/
theorem PLPiece.eval_eq (p : PLPiece) (t : ℝ) : p.eval t = p.slope * t + p.intercept := rfl

/-- Concrete representation of a piecewise-linear FIFO arrival function as either `∞` or a sorted
list of linear pieces. -/
inductive PLFun where
  /-- The constantly infinite arrival function `∞`. -/
  | infty
  /-- A finite piecewise-linear function given by a sorted list of linear segments. -/
  | pieces (ps : List PLPiece)

/-- Number of linear pieces stored in a `PLFun` (`1` for `∞`). -/
@[expose]
def PLFun.numPieces : PLFun → ℕ
  | .infty => 1
  | .pieces ps => ps.length

/-- Piece count of `PLFun.infty`. -/
theorem PLFun.numPieces_infty : PLFun.infty.numPieces = 1 := rfl

/-- Piece count of `PLFun.pieces`. -/
theorem PLFun.numPieces_pieces (ps : List PLPiece) : (PLFun.pieces ps).numPieces = ps.length := rfl

/-- Evaluate a nonempty sorted piece list on `ℝ`. -/
@[expose]
noncomputable def evalPieces : List PLPiece → ℝ → ℝ
  | [], _ => 0
  | [p], t => p.eval t
  | p :: q :: rest, t =>
      if t < q.start then p.eval t else evalPieces (q :: rest) t

/-- Evaluation of an empty piece list. -/
theorem evalPieces_nil (t : ℝ) : evalPieces [] t = 0 := rfl

/-- Evaluation of a singleton piece list. -/
theorem evalPieces_singleton (p : PLPiece) (t : ℝ) : evalPieces [p] t = p.eval t := rfl

/-- Evaluation of a piece list with at least two pieces. -/
theorem evalPieces_cons_cons (p q : PLPiece) (rest : List PLPiece) (t : ℝ) :
    evalPieces (p :: q :: rest) t = if t < q.start then p.eval t else evalPieces (q :: rest) t :=
  rfl

/-- Validity of a nonempty sorted piece list starting at `t₀ : ℝ`:
strictly increasing starts, nonnegative slopes, continuity across junctions, delay `≥ id` at `t₀`
and all junctions, and final slope `≥ 1`. -/
@[expose]
def ValidPiecesFrom : ℝ → List PLPiece → Prop
  | _, [] => False
  | t₀, [p] => p.start = t₀ ∧ 1 ≤ p.slope ∧ t₀ ≤ p.eval t₀
  | t₀, p :: q :: rest =>
      p.start = t₀ ∧
      0 ≤ p.slope ∧
      t₀ < q.start ∧
      t₀ ≤ p.eval t₀ ∧
      p.eval q.start = q.eval q.start ∧
      ValidPiecesFrom q.start (q :: rest)

/-- Validity of a `PLFun`. -/
@[expose]
def PLFun.Valid : PLFun → Prop
  | .infty => True
  | .pieces ps => ValidPiecesFrom 0 ps

/-- Validity of `PLFun.infty`. -/
theorem PLFun.valid_infty : PLFun.infty.Valid := trivial

/-- Two finite arrival functions agreeing on `[0, ∞)` in `toRealFun` are equal. -/
theorem arrivalFn_ext_of_isFinite {f g : ArrivalFn} (hf : f.IsFinite) (hg : g.IsFinite)
    (h : ∀ t : ℝ, 0 ≤ t → f.toRealFun t = g.toRealFun t) : f = g := by
  apply ArrivalFn.ext_apply
  intro x
  cases x with
  | top => rw [ArrivalFn.map_top, ArrivalFn.map_top]
  | coe r =>
    have hr : 0 ≤ (r : ℝ) := r.coe_nonneg
    have h1 : ENNReal.ofReal (r : ℝ) = (r : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
    rw [← h1]
    have hft := hf.apply_ofReal_ne_top hr
    have hgt := hg.apply_ofReal_ne_top hr
    rw [← ENNReal.ofReal_toReal hft, ← ENNReal.ofReal_toReal hgt]
    congr 1
    have := h (r : ℝ) hr
    rwa [ArrivalFn.toRealFun_apply, ArrivalFn.toRealFun_apply] at this

/-- Head evaluation value of a valid piece list at its start `t₀`. -/
theorem evalPieces_at_start {t₀ : ℝ} {p : PLPiece} {rest : List PLPiece}
    (hv : ValidPiecesFrom t₀ (p :: rest)) : evalPieces (p :: rest) t₀ = p.eval t₀ := by
  cases rest with
  | nil => rfl
  | cons q r =>
    simp only [evalPieces, hv.2.2.1, ↓reduceIte]

/-- At `t₀`, any valid piece list satisfies `t₀ ≤ evalPieces ps t₀`. -/
theorem ValidPiecesFrom.le_eval_at_start {t₀ : ℝ} {ps : List PLPiece}
    (hv : ValidPiecesFrom t₀ ps) : t₀ ≤ evalPieces ps t₀ := by
  cases ps with
  | nil => exact hv.elim
  | cons p rest =>
    rw [evalPieces_at_start hv]
    cases rest with
    | nil => exact hv.2.2
    | cons _ _ => exact hv.2.2.2.1

/-- On `[t₀, ∞)`, any valid piece list satisfies `t ≤ evalPieces ps t`. -/
theorem ValidPiecesFrom.le_eval {t₀ : ℝ} {ps : List PLPiece}
    (hv : ValidPiecesFrom t₀ ps) : ∀ {t : ℝ}, t₀ ≤ t → t ≤ evalPieces ps t := by
  induction ps generalizing t₀ with
  | nil => exact hv.elim
  | cons p rest ih =>
    cases rest with
    | nil =>
      intro t ht
      obtain ⟨_, h1, h0⟩ := hv
      dsimp only [evalPieces, PLPiece.eval] at h0 ⊢
      nlinarith
    | cons q r =>
      obtain ⟨_, _, hlt, h0, hcont, htail⟩ := hv
      intro t ht
      simp only [evalPieces]
      split_ifs with hq
      · have hq_le : q.start ≤ p.eval q.start := by
          rw [hcont, ← evalPieces_at_start htail]
          exact htail.le_eval_at_start
        dsimp only [PLPiece.eval] at h0 hq_le ⊢
        have h1 : (q.start - t) * (p.slope * t₀ + p.intercept - t₀) ≥ 0 := by nlinarith
        have h2 : (t - t₀) * (p.slope * q.start + p.intercept - q.start) ≥ 0 := by nlinarith
        nlinarith
      · exact ih htail (le_of_not_gt hq)

/-- Monotonicity of `evalPieces` on `[t₀, ∞)`. -/
theorem ValidPiecesFrom.monotoneOn {t₀ : ℝ} {ps : List PLPiece}
    (hv : ValidPiecesFrom t₀ ps) : MonotoneOn (evalPieces ps) (Set.Ici t₀) := by
  induction ps generalizing t₀ with
  | nil => exact hv.elim
  | cons p rest ih =>
    cases rest with
    | nil =>
      intro x _ y _ hxy
      obtain ⟨_, h1, _⟩ := hv
      dsimp only [evalPieces, PLPiece.eval]
      nlinarith
    | cons q r =>
      obtain ⟨_, hslope, hlt, _, hcont, htail⟩ := hv
      intro x hx y hy hxy
      simp only [evalPieces]
      by_cases hx' : x < q.start <;> by_cases hy' : y < q.start
      · simp only [hx', hy', ↓reduceIte, PLPiece.eval]; nlinarith
      · simp only [hx', hy', ↓reduceIte]
        have h1 : p.eval x ≤ p.eval q.start := by dsimp only [PLPiece.eval]; nlinarith
        have h2 : p.eval q.start = evalPieces (q :: r) q.start := by
          rw [hcont, evalPieces_at_start htail]
        exact (h1.trans_eq h2).trans (ih htail le_rfl (le_of_not_gt hy') (le_of_not_gt hy'))
      · linarith
      · simp only [hx', hy', ↓reduceIte]
        exact ih htail (le_of_not_gt hx') (le_of_not_gt hy') hxy

/-- Continuity of `evalPieces` on `[t₀, ∞)`. -/
theorem ValidPiecesFrom.continuousOn {t₀ : ℝ} {ps : List PLPiece}
    (hv : ValidPiecesFrom t₀ ps) : ContinuousOn (evalPieces ps) (Set.Ici t₀) := by
  induction ps generalizing t₀ with
  | nil => exact hv.elim
  | cons p rest ih =>
    cases rest with
    | nil =>
      exact ((continuous_const.mul continuous_id).add continuous_const).continuousOn
    | cons q r =>
      obtain ⟨_, _, hlt, _, hcont, htail⟩ := hv
      have hleft : ContinuousOn (evalPieces (p :: q :: r)) (Set.Icc t₀ q.start) := by
        have haff : ContinuousOn (fun t ↦ p.eval t) (Set.Icc t₀ q.start) :=
          ((continuous_const.mul continuous_id).add continuous_const).continuousOn
        refine haff.congr fun t ht ↦ ?_
        simp only [evalPieces]
        split_ifs with hlt'
        · rfl
        · have heq : t = q.start := le_antisymm ht.2 (le_of_not_gt hlt')
          rw [heq, evalPieces_at_start htail, hcont]
      have hright : ContinuousOn (evalPieces (p :: q :: r)) (Set.Ici q.start) := by
        refine (ih htail).congr fun t ht ↦ ?_
        have hnot : ¬ (t < q.start) := not_lt.mpr ht
        simp only [evalPieces, hnot, ↓reduceIte]
      have hunion : Set.Ici t₀ = Set.Icc t₀ q.start ∪ Set.Ici q.start := by
        ext t; simp only [Set.mem_Ici, Set.mem_union, Set.mem_Icc]
        constructor
        · intro ht
          by_cases hq : t ≤ q.start
          · exact Or.inl ⟨ht, hq⟩
          · exact Or.inr (le_of_not_ge hq)
        · rintro (⟨h1, _⟩ | h2)
          · exact h1
          · linarith
      rw [hunion]
      exact hleft.union_of_isClosed hright isClosed_Icc isClosed_Ici

/-- Trimming the head piece of a valid piece list from `t₀` to `t₁ ≥ t₀` (with `t₁ < q.start` when
a second piece `q` exists) preserves validity and agrees with `evalPieces` on `[t₁, ∞)`. -/
theorem ValidPiecesFrom.trimHead {t₀ t₁ : ℝ} {p : PLPiece} {rest : List PLPiece}
    (hv : ValidPiecesFrom t₀ (p :: rest)) (ht : t₀ ≤ t₁)
    (hnext : ∀ q r, rest = q :: r → t₁ < q.start) :
    ValidPiecesFrom t₁ (⟨t₁, p.slope, p.intercept⟩ :: rest) ∧
      ∀ t : ℝ, t₁ ≤ t → evalPieces (⟨t₁, p.slope, p.intercept⟩ :: rest) t =
        evalPieces (p :: rest) t := by
  have hle_t1 : t₁ ≤ p.eval t₁ := by
    have h1 := hv.le_eval ht
    cases rest with
    | nil => exact h1
    | cons q r =>
      have hlt := hnext q r rfl
      simpa only [evalPieces, hlt, ↓reduceIte] using h1
  cases rest with
  | nil =>
    refine ⟨⟨rfl, hv.2.1, hle_t1⟩, fun _ _ ↦ rfl⟩
  | cons q r =>
    have hlt := hnext q r rfl
    refine ⟨⟨rfl, hv.2.1, hlt, hle_t1, hv.2.2.2.2.1, hv.2.2.2.2.2⟩, fun t _ ↦ ?_⟩
    simp only [evalPieces, PLPiece.eval]

/-- Semantic conversion of a `PLFun` to an `ArrivalFn` (`ArrivalFn.infty` if invalid). -/
noncomputable def PLFun.toArrivalFn : PLFun → ArrivalFn
  | .infty => ArrivalFn.infty
  | .pieces ps => by
      classical
      exact if hv : ValidPiecesFrom 0 ps then
        ArrivalFn.ofReal (evalPieces ps) hv.monotoneOn (fun t ht ↦ hv.le_eval ht)
      else ArrivalFn.infty

/-- Evaluation of `PLFun.infty.toArrivalFn`. -/
theorem PLFun.toArrivalFn_infty : PLFun.infty.toArrivalFn = ArrivalFn.infty := by
  rfl

/-- `toRealFun` of a valid finite `PLFun.pieces ps` agrees with `evalPieces ps` on `[0, ∞)`. -/
theorem PLFun.toRealFun_pieces {ps : List PLPiece} (hv : ValidPiecesFrom 0 ps)
    {t : ℝ} (ht : 0 ≤ t) :
    (PLFun.pieces ps).toArrivalFn.toRealFun t = evalPieces ps t := by
  classical
  simp only [PLFun.toArrivalFn, hv, ↓reduceDIte]
  exact ArrivalFn.toRealFun_ofReal _ _ _ ht

/-- A valid finite `PLFun.pieces ps` represents a finite `ArrivalFn`. -/
theorem PLFun.isFinite_pieces {ps : List PLPiece} (hv : ValidPiecesFrom 0 ps) :
    (PLFun.pieces ps).toArrivalFn.IsFinite := by
  classical
  simp only [PLFun.toArrivalFn, hv, ↓reduceDIte]
  exact ArrivalFn.isFinite_ofReal _ _ _

/-- Internal knots of a valid piece list are strictly greater than `t₀`. -/
private theorem ValidPiecesFrom.knots_pos {t₀ : ℝ} {ps : List PLPiece}
    (hv : ValidPiecesFrom t₀ ps) : ∀ x ∈ ps.tail.map PLPiece.start, t₀ < x := by
  induction ps generalizing t₀ with
  | nil => exact hv.elim
  | cons p rest ih =>
    cases rest with
    | nil => intro x hx; simp at hx
    | cons q r =>
      obtain ⟨_, _, hlt, _, _, htail⟩ := hv
      intro x hx
      simp only [List.tail_cons, List.map_cons, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact hlt
      · exact hlt.trans (ih htail x hx')

/-- On any open interval `(u, v) ⊆ (t₀, ∞)` disjoint from `ps.tail.map PLPiece.start`,
`evalPieces ps` is affine. -/
private theorem ValidPiecesFrom.affine_on_Ioo {t₀ : ℝ} {ps : List PLPiece}
    (hv : ValidPiecesFrom t₀ ps) :
    ∀ u v : ℝ, t₀ ≤ u → u < v → (∀ x ∈ ps.tail.map PLPiece.start, ¬ (u < x ∧ x < v)) →
      ∃ a b : ℝ, ∀ t : ℝ, u < t → t < v → evalPieces ps t = a * t + b := by
  induction ps generalizing t₀ with
  | nil => exact hv.elim
  | cons p rest ih =>
    cases rest with
    | nil =>
      intro _ _ _ _ _
      exact ⟨p.slope, p.intercept, fun _ _ _ ↦ rfl⟩
    | cons q r =>
      obtain ⟨_, _, hlt, _, _, htail⟩ := hv
      intro u v hu huv hdisj
      have hnot_q : ¬ (u < q.start ∧ q.start < v) := hdisj q.start (by simp)
      by_cases hvq : v ≤ q.start
      · refine ⟨p.slope, p.intercept, fun t _ htv ↦ ?_⟩
        have htq : t < q.start := lt_of_lt_of_le htv hvq
        simp only [evalPieces, htq, ↓reduceIte, PLPiece.eval]
      · have hqu : q.start ≤ u := by
          by_contra hlt'; exact hnot_q ⟨lt_of_not_ge hlt', lt_of_not_ge hvq⟩
        obtain ⟨a, b, hab⟩ := ih htail u v hqu huv
          fun x hx ↦ hdisj x (List.mem_cons_of_mem _ hx)
        refine ⟨a, b, fun t hut htv ↦ ?_⟩
        have hnot : ¬ (t < q.start) := not_lt.mpr (le_of_lt (lt_of_le_of_lt hqu hut))
        simp only [evalPieces, hnot, ↓reduceIte]
        exact hab t hut htv

/-- Every valid finite `PLFun` satisfies `IsPLWithKnots` with its internal knot finset. -/
private theorem ValidPiecesFrom.isPLWithKnots {ps : List PLPiece} (hv : ValidPiecesFrom 0 ps) :
    ∃ K : Finset ℝ, (∀ x, x ∈ K ↔ x ∈ ps.tail.map PLPiece.start) ∧
      IsPLWithKnots (evalPieces ps) K := by
  classical
  refine ⟨(ps.tail.map PLPiece.start).toFinset, fun _ ↦ List.mem_toFinset,
    IsPLWithKnots.mk_of hv.continuousOn ?_ ?_⟩
  · intro x hx; exact hv.knots_pos x (List.mem_toFinset.mp hx)
  · intro u v hu huv hdisj
    exact hv.affine_on_Ioo u v hu huv fun x hx ↦ hdisj x (List.mem_toFinset.mpr hx)

/-- Every valid `PLFun` has `toArrivalFn.IsPiecewiseLinear`. -/
theorem PLFun.isPiecewiseLinear_of_valid {p : PLFun} (hv : p.Valid) :
    p.toArrivalFn.IsPiecewiseLinear := by
  cases p with
  | infty => rw [PLFun.toArrivalFn_infty]; exact ArrivalFn.isPiecewiseLinear_infty
  | pieces ps =>
    rw [ArrivalFn.isPiecewiseLinear_iff]
    right
    refine ⟨PLFun.isFinite_pieces hv, ?_⟩
    obtain ⟨K, _, hK⟩ := hv.isPLWithKnots
    exact IsPLOnIci.of_knots (hK.congr fun t ht ↦ (PLFun.toRealFun_pieces hv ht).symm)

/-- Strict-slope-change predicate on consecutive pieces: no two adjacent segments are collinear. -/
@[expose]
def DistinctAdjSlopes : List PLPiece → Prop
  | [] => True
  | [_] => True
  | p :: q :: rest => p.slope ≠ q.slope ∧ DistinctAdjSlopes (q :: rest)

/-- In a valid piece list with distinct adjacent slopes, the piece count equals the exact
intrinsic `ArrivalFn.pieceCount`. -/
theorem ValidPiecesFrom.distinctAdjSlopes_card_eq {ps : List PLPiece}
    (hv : ValidPiecesFrom 0 ps) (hdist : DistinctAdjSlopes ps) :
    ps.length = (PLFun.pieces ps).toArrivalFn.pieceCount := by
  classical
  have hfin := PLFun.isFinite_pieces hv
  obtain ⟨K, hK_mem, hK_pl⟩ := hv.isPLWithKnots
  have hK_arr : IsPLWithKnots (PLFun.pieces ps).toArrivalFn.toRealFun K :=
    hK_pl.congr fun t ht ↦ (PLFun.toRealFun_pieces hv ht).symm
  have hnodup : ∀ {t₀ : ℝ} {qs : List PLPiece}, ValidPiecesFrom t₀ qs →
      (qs.tail.map PLPiece.start).Nodup := by
    intro t₀ qs
    induction qs generalizing t₀ with
    | nil => intro h; exact h.elim
    | cons p rest ih =>
      intro h
      cases rest with
      | nil => simp
      | cons q r =>
        obtain ⟨_, _, _, _, _, htail⟩ := h
        simp only [List.tail_cons, List.map_cons, List.nodup_cons]
        refine ⟨fun hmem ↦ ?_, ih htail⟩
        exact lt_irrefl q.start (htail.knots_pos q.start hmem)
  have hK_card : K.card + 1 = ps.length := by
    have hK_eq : K = (ps.tail.map PLPiece.start).toFinset := by
      ext x; rw [hK_mem, List.mem_toFinset]
    rw [hK_eq, List.toFinset_card_of_nodup (hnodup hv), List.length_map, List.length_tail]
    cases ps with
    | nil => exact hv.elim
    | cons _ _ => simp
  have hall_bp : ∀ {t₀ : ℝ} {qs : List PLPiece}, 0 ≤ t₀ → ValidPiecesFrom t₀ qs →
      DistinctAdjSlopes qs →
      ∀ x ∈ qs.tail.map PLPiece.start, IsBreakpoint (evalPieces qs) x := by
    intro t₀ qs
    induction qs generalizing t₀ with
    | nil => intro _ h; exact h.elim
    | cons p rest ih =>
      intro ht₀ h hd x hx
      cases rest with
      | nil => simp at hx
      | cons q r =>
        obtain ⟨_, _, hlt, _, _, htail⟩ := h
        obtain ⟨hne_slope, hd_tail⟩ := hd
        simp only [List.tail_cons, List.map_cons, List.mem_cons] at hx
        rcases hx with rfl | hx'
        · have hpos_q : 0 < q.start := lt_of_le_of_lt ht₀ hlt
          obtain ⟨δ, hδ_pos, hright_aff⟩ : ∃ δ : ℝ, 0 < δ ∧
              ∀ t, q.start < t → t < q.start + δ → evalPieces (q :: r) t = q.eval t := by
            cases r with
            | nil => exact ⟨1, one_pos, fun _ _ _ ↦ rfl⟩
            | cons s r' =>
              refine ⟨s.start - q.start, by linarith [htail.2.2.1], fun t _ ht' ↦ ?_⟩
              have hts : t < s.start := by linarith
              simp only [evalPieces, hts, ↓reduceIte]
          refine (isBreakpoint_of_left_right_affine_iff (u := t₀) (v := q.start + δ)
            hpos_q hlt (by linarith)
            (a₁ := p.slope) (b₁ := p.intercept) (a₂ := q.slope) (b₂ := q.intercept)
            ?_ ?_).mpr hne_slope
          · intro t _ ht2
            simp only [evalPieces, ht2, ↓reduceIte, PLPiece.eval]
          · intro t ht1 ht2
            have hnot : ¬ (t < q.start) := not_lt.mpr (le_of_lt ht1)
            simp only [evalPieces, hnot, ↓reduceIte]
            exact hright_aff t ht1 ht2
        · have hx_gt : q.start < x := htail.knots_pos x hx'
          have hbp_tail : IsBreakpoint (evalPieces (q :: r)) x :=
            ih (le_of_lt (lt_of_le_of_lt ht₀ hlt)) htail hd_tail x hx'
          exact (isBreakpoint_congr_of_eventuallyEq (δ := x - q.start) (by linarith)
            fun t ht1 _ ↦ by
              have hnot : ¬ (t < q.start) := not_lt.mpr (by linarith)
              simp only [evalPieces, hnot, ↓reduceIte]).mpr hbp_tail
  have hbp_eq : (PLFun.pieces ps).toArrivalFn.breakpointSet = (K : Set ℝ) := by
    rw [ArrivalFn.breakpointSet_of_isFinite hfin]
    apply Set.Subset.antisymm
    · exact hK_arr.breakpointSet_subset
    · intro x hx
      have hx' : x ∈ ps.tail.map PLPiece.start := (hK_mem x).mp hx
      have hbp := hall_bp le_rfl hv hdist x hx'
      exact (isBreakpoint_congr_of_eventuallyEq (δ := x) hbp.pos fun t ht1 _ ↦
        PLFun.toRealFun_pieces hv (by linarith)).mpr hbp
  rw [ArrivalFn.pieceCount_eq, ArrivalFn.breakpointCount_eq_ncard, hbp_eq, Set.ncard_coe_finset]
  exact hK_card.symm

/-! ### Collinear Merging (`plNormalize`) -/

/-- Merge consecutive collinear (equal-slope) pieces in a single linear pass, returning the merged
list and exact step count. -/
noncomputable def plNormalizePieces : List PLPiece → List PLPiece × ℕ
  | [] => ([], 1)
  | [p] => ([p], 1)
  | p :: q :: rest =>
      let res := plNormalizePieces (q :: rest)
      match res.1 with
      | [] => ([p], res.2 + 1)
      | q' :: rest' =>
          if p.slope = q'.slope then
            (p :: rest', res.2 + 1)
          else
            (p :: q' :: rest', res.2 + 1)

/-- Correctness, distinct-slope guarantee, and linear step bound for `plNormalizePieces`. -/
theorem plNormalizePieces_spec :
    ∀ {t₀ : ℝ} {ps : List PLPiece}, ValidPiecesFrom t₀ ps →
      let out := (plNormalizePieces ps).1
      let cost := (plNormalizePieces ps).2
      ValidPiecesFrom t₀ out ∧
      DistinctAdjSlopes out ∧
      (∀ t : ℝ, t₀ ≤ t → evalPieces out t = evalPieces ps t) ∧
      out.length ≤ ps.length ∧
      cost = ps.length := by
  intro t₀ ps
  induction ps generalizing t₀ with
  | nil => intro hv; exact hv.elim
  | cons p rest ih =>
    cases rest with
    | nil =>
      intro hv
      refine ⟨hv, trivial, fun _ _ ↦ rfl, le_rfl, rfl⟩
    | cons q r =>
      intro hv
      obtain ⟨hp_st, hp_sl, hlt, hp_del, hcont, htail⟩ := hv
      obtain ⟨ht_val, ht_dist, ht_eval, ht_len, ht_cost⟩ := ih htail
      cases hres : (plNormalizePieces (q :: r)).1 with
      | nil => exact (hres ▸ ht_val).elim
      | cons q' rest' =>
        rw [hres] at ht_val ht_dist ht_eval ht_len
        have hq'_st : q'.start = q.start := by cases rest' <;> exact ht_val.1
        have hq'_eval_at : q'.eval q.start = q.eval q.start := by
          have h1 := ht_eval q.start le_rfl
          rw [evalPieces_at_start ht_val, evalPieces_at_start htail] at h1
          exact h1
        have hp_cont' : p.eval q'.start = q'.eval q'.start := by
          rw [hq'_st, hcont, hq'_eval_at]
        simp only [plNormalizePieces, hres]
        split_ifs with hsl
        · have hint_eq : p.intercept = q'.intercept := by
            dsimp only [PLPiece.eval] at hp_cont'
            rw [hsl] at hp_cont'; linarith
          have hp_eq_q' : ∀ t : ℝ, p.eval t = q'.eval t := fun t ↦ by
            dsimp only [PLPiece.eval]; rw [hsl, hint_eq]
          cases rest' with
          | nil =>
            refine ⟨⟨hp_st, hsl ▸ ht_val.2.1, hp_del⟩, trivial, fun t ht ↦ ?_,
              by simp, by simp [ht_cost]⟩
            simp only [evalPieces]
            split_ifs with hlt'
            · rfl
            · rw [← ht_eval t (le_of_not_gt hlt')]
              exact hp_eq_q' t
          | cons s r' =>
            obtain ⟨_, _, hq's, _, hq's_cont, hs_val⟩ := ht_val
            refine ⟨⟨hp_st, hp_sl, by linarith, hp_del, by rw [hp_eq_q', hq's_cont], hs_val⟩,
              ⟨hsl ▸ ht_dist.1, ht_dist.2⟩, fun t ht ↦ ?_,
              by simp only [List.length_cons] at ht_len ⊢; omega, by simp [ht_cost]⟩
            simp only [evalPieces]
            by_cases h1 : t < q.start
            · have h2 : t < s.start := lt_trans h1 (by linarith)
              simp only [h1, h2, ↓reduceIte]
            · have h2 := ht_eval t (le_of_not_gt h1)
              simp only [h1, ↓reduceIte]
              rw [← h2]
              simp only [evalPieces]
              split_ifs with hs'
              · exact hp_eq_q' t
              · rfl
        · refine ⟨⟨hp_st, hp_sl, by linarith, hp_del, hp_cont', hq'_st ▸ ht_val⟩,
            ⟨hsl, ht_dist⟩, fun t ht ↦ ?_,
            by simp only [List.length_cons] at ht_len ⊢; omega, by simp [ht_cost]⟩
          simp only [evalPieces, hq'_st]
          split_ifs with h1
          · rfl
          · exact ht_eval t (le_of_not_gt h1)

/-- Normalize a `PLFun` by merging adjacent collinear pieces so its length equals `pieceCount`. -/
noncomputable def plNormalize : PLFun → PLFun × ℕ
  | .infty => (.infty, 1)
  | .pieces ps =>
      let res := plNormalizePieces ps
      (.pieces res.1, res.2)

/-- Specification of `plNormalize`: preserves validity and semantics, achieves exact canonical size
`pieceCount`, and runs in `≤ p.numPieces + 1` steps. -/
theorem plNormalize_spec {p : PLFun} (hv : p.Valid) :
    let res := plNormalize p
    res.1.Valid ∧
    res.1.toArrivalFn = p.toArrivalFn ∧
    res.1.numPieces = p.toArrivalFn.pieceCount ∧
    res.2 ≤ p.numPieces + 1 := by
  cases p with
  | infty =>
    refine ⟨PLFun.valid_infty, rfl, ?_, by simp [plNormalize, PLFun.numPieces]⟩
    rw [plNormalize, PLFun.numPieces, PLFun.toArrivalFn_infty, ArrivalFn.pieceCount_eq,
      ArrivalFn.breakpointCount_infty]
  | pieces ps =>
    obtain ⟨hval, hdist, heval, _, hcost⟩ := plNormalizePieces_spec hv
    have hEq : (PLFun.pieces (plNormalizePieces ps).1).toArrivalFn =
        (PLFun.pieces ps).toArrivalFn := by
      apply arrivalFn_ext_of_isFinite (PLFun.isFinite_pieces hval) (PLFun.isFinite_pieces hv)
      intro t ht
      rw [PLFun.toRealFun_pieces hval ht, PLFun.toRealFun_pieces hv ht]
      exact heval t ht
    refine ⟨hval, hEq, ?_, by simp only [plNormalize, PLFun.numPieces]; omega⟩
    rw [← hEq]
    exact hval.distinctAdjSlopes_card_eq hdist

/-! ### Canonical `PLFun` Construction from `ArrivalFn.IsPiecewiseLinear` -/

/-- Build a valid piece list from a finite strictly increasing knot list and an `IsPLWithKnots`
function satisfying `t ≤ f t` and `MonotoneOn f [0, ∞)`. -/
private theorem exists_validPiecesFrom_of_sorted_knots {f : ℝ → ℝ} {S : Finset ℝ}
    (hpl : IsPLWithKnots f S)
    (hdel : ∀ t : ℝ, 0 ≤ t → t ≤ f t)
    (hmono : MonotoneOn f (Set.Ici 0)) :
    ∀ (ks : List ℝ) (t₀ : ℝ), 0 ≤ t₀ →
      ks.Pairwise (· < ·) →
      (∀ x ∈ ks, t₀ < x) →
      (∀ x ∈ S, t₀ < x → x ∈ ks) →
      ∃ ps : List PLPiece, ValidPiecesFrom t₀ ps ∧ ps.length = ks.length + 1 ∧
        ∀ t : ℝ, t₀ ≤ t → evalPieces ps t = f t := by
  intro ks
  induction ks with
  | nil =>
    intro t₀ ht₀ _ _ hcover
    have hdisj : ∀ x ∈ S, ¬ (t₀ < x) := fun x hx hlt ↦ by
      have := hcover x hx hlt; simp at this
    obtain ⟨a, b, hab⟩ : ∃ a b : ℝ, ∀ t : ℝ, t₀ ≤ t → f t = a * t + b := by
      obtain ⟨a, b, hab_open⟩ : ∃ a b : ℝ, ∀ t : ℝ, t₀ < t → f t = a * t + b := by
        obtain ⟨a, b, hab1⟩ := hpl.affine_on_Ioo (u := t₀) (v := t₀ + 1) ht₀ (by linarith)
          fun x hx ⟨h1, _⟩ ↦ hdisj x hx h1
        refine ⟨a, b, fun t ht ↦ ?_⟩
        obtain ⟨a', b', hab2⟩ := hpl.affine_on_Ioo (u := t₀) (v := max (t₀ + 1) (t + 1)) ht₀
          (lt_of_lt_of_le (by linarith) (le_max_left _ _))
          fun x hx ⟨h1, _⟩ ↦ hdisj x hx h1
        have h1 : a * (t₀ + 1 / 3) + b = a' * (t₀ + 1 / 3) + b' := by
          rw [← hab1 (t₀ + 1 / 3) (by linarith) (by linarith),
            hab2 (t₀ + 1 / 3) (by linarith) (lt_of_lt_of_le (by linarith) (le_max_left _ _))]
        have h2 : a * (t₀ + 2 / 3) + b = a' * (t₀ + 2 / 3) + b' := by
          rw [← hab1 (t₀ + 2 / 3) (by linarith) (by linarith),
            hab2 (t₀ + 2 / 3) (by linarith) (lt_of_lt_of_le (by linarith) (le_max_left _ _))]
        have ha : a = a' := by linarith
        have hb : b = b' := by rw [ha] at h1; linarith
        rw [hab2 t ht (lt_of_lt_of_le (by linarith) (le_max_right _ _)), ha, hb]
      have hcc := eq_affine_on_Icc_of_Ioo hpl.continuousOn ht₀ (by linarith : t₀ < t₀ + 1)
        fun x hx1 _ ↦ hab_open x hx1
      refine ⟨a, b, fun t ht ↦ ?_⟩
      rcases eq_or_lt_of_le ht with rfl | hlt
      · exact hcc t₀ le_rfl (by linarith)
      · exact hab_open t hlt
    have ha1 : 1 ≤ a := by
      by_contra hlt
      push Not at hlt
      have hpos : 0 < 1 - a := by linarith
      let T := max t₀ ((b + 1) / (1 - a))
      have hT0 : 0 ≤ T := ht₀.trans (le_max_left _ _)
      have hT_del := hdel T hT0
      have hT_eq := hab T (le_max_left _ _)
      have hT_big : (b + 1) / (1 - a) ≤ T := le_max_right _ _
      have hmul : b + 1 ≤ (1 - a) * T := by
        have := (div_le_iff₀ hpos).mp hT_big; linarith
      linarith
    refine ⟨[⟨t₀, a, b⟩], ⟨rfl, ha1, by rw [PLPiece.eval, ← hab t₀ le_rfl]; exact hdel t₀ ht₀⟩,
      rfl, fun t ht ↦ (hab t ht).symm⟩
  | cons k rest ih =>
    intro t₀ ht₀ hpair hgt hcover
    have hk_gt : t₀ < k := hgt k List.mem_cons_self
    have hk_nonneg : 0 ≤ k := le_of_lt (lt_of_le_of_lt ht₀ hk_gt)
    have hpair_rest : rest.Pairwise (· < ·) := (List.pairwise_cons.mp hpair).2
    have hgt_rest : ∀ x ∈ rest, k < x := (List.pairwise_cons.mp hpair).1
    have hcover_rest : ∀ x ∈ S, k < x → x ∈ rest := by
      intro x hx hkx
      have hmem := hcover x hx (hk_gt.trans hkx)
      rcases List.mem_cons.mp hmem with rfl | hr
      · exact (lt_irrefl x hkx).elim
      · exact hr
    obtain ⟨tail, htail_val, htail_len, htail_eval⟩ :=
      ih k hk_nonneg hpair_rest hgt_rest hcover_rest
    have hdisj_ik : ∀ x ∈ S, ¬ (t₀ < x ∧ x < k) := by
      intro x hx ⟨h1, h2⟩
      rcases List.mem_cons.mp (hcover x hx h1) with rfl | hr
      · exact lt_irrefl _ h2
      · exact lt_irrefl _ (h2.trans (hgt_rest x hr))
    obtain ⟨a, b, hab_open⟩ := hpl.affine_on_Ioo (u := t₀) (v := k) ht₀ hk_gt hdisj_ik
    have hab_cc := eq_affine_on_Icc_of_Ioo hpl.continuousOn ht₀ hk_gt hab_open
    have ha_nonneg : 0 ≤ a := by
      have h1 := hmono ht₀ hk_nonneg (le_of_lt hk_gt)
      rw [hab_cc t₀ le_rfl (le_of_lt hk_gt), hab_cc k (le_of_lt hk_gt) le_rfl] at h1
      nlinarith
    cases htail_eq : tail with
    | nil => exact (htail_eq ▸ htail_val).elim
    | cons q r =>
      rw [htail_eq] at htail_val htail_len htail_eval
      have hq_st : q.start = k := by cases r <;> exact htail_val.1
      have hcont : (PLPiece.mk t₀ a b).eval q.start = q.eval q.start := by
        rw [hq_st, ← evalPieces_at_start htail_val, htail_eval k le_rfl]
        exact (hab_cc k (le_of_lt hk_gt) le_rfl).symm
      refine ⟨⟨t₀, a, b⟩ :: q :: r,
        ⟨rfl, ha_nonneg, hq_st ▸ hk_gt,
          by rw [PLPiece.eval, ← hab_cc t₀ le_rfl (le_of_lt hk_gt)]; exact hdel t₀ ht₀,
          hcont, hq_st ▸ htail_val⟩,
        by simp [htail_len], fun t ht ↦ ?_⟩
      simp only [evalPieces, hq_st]
      split_ifs with htk
      · exact (hab_cc t ht (le_of_lt htk)).symm
      · exact htail_eval t (le_of_not_gt htk)

/-- Every piecewise-linear `ArrivalFn` admits a valid canonical `PLFun` representation whose
`numPieces` equals `f.pieceCount`. -/
theorem exists_plFun_of_isPiecewiseLinear {f : ArrivalFn} (hf : f.IsPiecewiseLinear) :
    ∃ p : PLFun, p.Valid ∧ p.toArrivalFn = f ∧ p.numPieces = f.pieceCount := by
  rw [ArrivalFn.isPiecewiseLinear_iff] at hf
  rcases hf with rfl | ⟨hfin, hpl⟩
  · exact ⟨.infty, PLFun.valid_infty, rfl, by
      rw [PLFun.numPieces, ArrivalFn.pieceCount_eq, ArrivalFn.breakpointCount_infty]⟩
  · obtain ⟨K, hK_pl, hK_eq⟩ := hpl.exists_exact_knots
    let ks : List ℝ := K.sort (· ≤ ·)
    have hpair : ks.Pairwise (· < ·) := by
      have haux : ∀ {l : List ℝ}, l.Pairwise (· ≤ ·) → l.Nodup → l.Pairwise (· < ·) := by
        intro l hl hn
        induction l with
        | nil => exact .nil
        | cons a l' ih =>
          rw [List.pairwise_cons] at hl ⊢
          rw [List.nodup_cons] at hn
          exact ⟨fun b hb ↦ lt_of_le_of_ne (hl.1 b hb) (fun h ↦ hn.1 (h ▸ hb)), ih hl.2 hn.2⟩
      exact haux (K.pairwise_sort (· ≤ ·)) (K.sort_nodup (· ≤ ·))
    obtain ⟨ps, hps_val, hps_len, hps_eval⟩ := exists_validPiecesFrom_of_sorted_knots hK_pl
      (fun t ht ↦ ArrivalFn.le_toRealFun hfin ht)
      (ArrivalFn.monotoneOn_toRealFun hfin)
      ks 0 le_rfl hpair
      (fun x hx ↦ hK_pl.knots_pos x ((K.mem_sort (· ≤ ·)).mp hx))
      (fun x hx _ ↦ (K.mem_sort (· ≤ ·)).mpr hx)
    have hEq : (PLFun.pieces ps).toArrivalFn = f := by
      apply arrivalFn_ext_of_isFinite (PLFun.isFinite_pieces hps_val) hfin
      intro t ht
      rw [PLFun.toRealFun_pieces hps_val ht]
      exact hps_eval t ht
    refine ⟨.pieces ps, hps_val, hEq, ?_⟩
    rw [PLFun.numPieces, hps_len, Finset.length_sort, ArrivalFn.pieceCount_eq,
      ArrivalFn.breakpointCount_eq_ncard, ArrivalFn.breakpointSet_of_isFinite hfin,
      ← hK_eq, Set.ncard_coe_finset]

end Papers.arxiv_1706_01508
