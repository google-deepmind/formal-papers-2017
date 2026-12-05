module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thom Castermans, Bettina Speckmann, Frank
   Staals, Kevin Verbeek, "Agglomerative Clustering of Growing Squares", arXiv:1706.10195,
   https://arxiv.org/abs/1706.10195. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_1706_10195.Geometry
public import Papers.arxiv_1706_10195.KineticDetection
public import Papers.arxiv_1706_10195.KineticUpdates
public import Papers.arxiv_1706_10195.LowerEnvelope

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kinetic Simulation, 8-View Data Structure, and Agglomerative Glyph Clustering

Formalizes Section 3.4–3.5 of Castermans, Speckmann, Staals, and Verbeek,
*Agglomerative Clustering of Growing Squares* (`arXiv:1706.10195`,
`main.tex`):

## Main definitions

- `Papers.«arxiv-1706.10195».leftEdgeSegment`, `negRightEdgeSegment`: affine trajectory segments
  `(p.bottomLeft t).1` and `-(p.topRight t).1` tracked by kinetic tournament nodes in `T^L`/`T^R`.
- `Papers.«arxiv-1706.10195».NodeTournamentHistory`: kinetic tournament lower-envelope event history
  for a single node under bounded simultaneous active depth `≤ nMax`.
- `Papers.«arxiv-1706.10195».FullGeneralPosition`, `allViews`, `applyViewOp`,
  `FullValidOpSequence`, `EightViewKineticStructure`: the 8-copy quadrant/swap data structure.
- `Papers.«arxiv-1706.10195».MergeStep`, `applyMergeOps`, `IsValidMergeTrace`: agglomerative square
  clustering trace.

## Main results

- `theorem_data_structure` (`thm:data_structure`, `main.tex:835-844`): single-direction (`D^+`)
  kinetic data structure with `O(n (log n log log n)^2)` space, `O(log^7 n)` amortized updates,
  `O(log^3 n)` queries, `O(m α(n) log^3 n)` events, and `O(m α(n) log^7 n)` total time.
- `theorem_main_datastructure` (`thm:main_datastructure`, `main.tex:882-890`): 8-view all-pairs
  kinetic data structure with the same asymptotic bounds.
- `theorem_agglomerative_glyph_clustering` (`thm:agglomerative_glyph_clustering`,
  `main.tex:895-900`): `O(n α(n) log^7 n)` time and `O(n (log n log log n)^2)` space agglomerative
  glyph clustering.
- `nonvacuity_agglomerative_clustering`: concrete non-degenerate 4-square → 3 → 2 → 1 joint witness.
-/

public section

namespace Papers.arxiv_1706_10195

/-! ### Kinetic Tournament Trajectories and Lower-Envelope Event Bounds -/

/-- Affine line segment tracing the left `x`-coordinate `(p.bottomLeft t).1` of a growing square `p`
over an active time interval `[tStart, tEnd]` (`main.tex:855-858`). -/
noncomputable def leftEdgeSegment (p : GrowingSquare) (tStart tEnd : ℝ) (hle : tStart ≤ tEnd) :
    AffineSegment where
  slope := -p.weight / 2
  intercept := p.x
  tStart := tStart
  tEnd := tEnd
  tStart_le_tEnd := hle

/-- Affine line segment tracing the negated right `x`-coordinate `-(p.topRight t).1` of a growing
square `p` over `[tStart, tEnd]`, reducing the upper envelope of right edges in `T^R` to a lower
envelope (`main.tex:873-874`). -/
noncomputable def negRightEdgeSegment (p : GrowingSquare) (tStart tEnd : ℝ) (hle : tStart ≤ tEnd) :
    AffineSegment where
  slope := -p.weight / 2
  intercept := -p.x
  tStart := tStart
  tEnd := tEnd
  tStart_le_tEnd := hle

theorem leftEdgeSegment_eval (p : GrowingSquare) (tStart tEnd : ℝ) (hle : tStart ≤ tEnd) (t : ℝ) :
    (leftEdgeSegment p tStart tEnd hle).eval t = (p.bottomLeft t).1 := by
  simp only [leftEdgeSegment, AffineSegment.eval_eq, GrowingSquare.bottomLeft_fst]
  ring

theorem negRightEdgeSegment_eval (p : GrowingSquare) (tStart tEnd : ℝ) (hle : tStart ≤ tEnd)
    (t : ℝ) : (negRightEdgeSegment p tStart tEnd hle).eval t = -(p.topRight t).1 := by
  simp only [negRightEdgeSegment, AffineSegment.eval_eq, GrowingSquare.topRight_fst]
  ring

/-- Kinetic tournament lower-envelope event history of a single node `w` in `T^L` or `T^R` whose
active point multiset `P*_w` has size `numEntries` and simultaneous active depth at most `nMax`
(`main.tex:855-862`). -/
structure NodeTournamentHistory (nMax : ℕ) where
  /-- Number `|P*_w|` of point-interval entries ever stored at this kinetic tournament node. -/
  numEntries : ℕ
  /-- Affine trajectories (`leftEdgeSegment` in `T^L`, `negRightEdgeSegment` in `T^R`). -/
  segs : Fin numEntries → AffineSegment
  /-- At most `nMax` entries are simultaneously active in `P_w` at any single time `t`. -/
  active_depth_le : ∀ (t : ℝ) (S : Finset (Fin numEntries)),
    (∀ i ∈ S, (segs i).activeAt t) → S.card ≤ nMax
  /-- Strictly increasing sequence of event times when the tournament winner changes. -/
  eventTimes : List ℝ
  /-- Sequence of distinct consecutive lower-envelope winners at `eventTimes`. -/
  eventWinners : List (Fin numEntries)
  /-- Equal lengths of event times and winner sequence. -/
  len_eq : eventTimes.length = eventWinners.length
  /-- Event times are strictly increasing. -/
  times_inc : eventTimes.Pairwise (· < ·)
  /-- Consecutive winners are distinct (every entry marks an actual tournament event). -/
  winners_noAdjEq : NoAdjEq eventWinners
  /-- Each recorded winner attains the minimum active value at its event time. -/
  winners_min : ∀ idx (h : idx < eventTimes.length),
    segWinnerAt segs (eventTimes[idx]) (eventWinners[idx]'(by omega))

/-- Lower-envelope event bound for a single kinetic tournament node: at most
`(12 * α(2 * nMax) + 720) * |P*_w|` events (`main.tex:857-862`). -/
theorem NodeTournamentHistory.events_le {nMax : ℕ} (hn : 1 ≤ nMax)
    (h : NodeTournamentHistory nMax) :
    h.eventWinners.length ≤ (12 * Nat.inverseAckermann (2 * nMax) + 720) * h.numEntries :=
  lowerEnvelope_events_le_depth hn h.segs h.active_depth_le h.len_eq h.times_inc h.winners_noAdjEq
    h.winners_min

/-- Summing `NodeTournamentHistory.events_le` over any finite family of kinetic tournament nodes
whose total point-node entries `∑ |P*_w|` are bounded by `totalEntries`. -/
theorem sum_tournament_events_le {ι : Type*} {nMax : ℕ} (hn : 1 ≤ nMax) (nodes : Finset ι)
    (hist : ι → NodeTournamentHistory nMax) {totalEntries : ℕ}
    (hsum : ∑ w ∈ nodes, (hist w).numEntries ≤ totalEntries) :
    ∑ w ∈ nodes, (hist w).eventWinners.length ≤
      (12 * Nat.inverseAckermann (2 * nMax) + 720) * totalEntries := by
  calc
    ∑ w ∈ nodes, (hist w).eventWinners.length
        ≤ ∑ w ∈ nodes, (12 * Nat.inverseAckermann (2 * nMax) + 720) * (hist w).numEntries :=
          Finset.sum_le_sum (fun w _ ↦ (hist w).events_le hn)
    _ = (12 * Nat.inverseAckermann (2 * nMax) + 720) * ∑ w ∈ nodes, (hist w).numEntries :=
          (Finset.mul_sum _ _ _).symm
    _ ≤ (12 * Nat.inverseAckermann (2 * nMax) + 720) * totalEntries :=
          Nat.mul_le_mul_left _ hsum

/-- Total number of initial `(node, square)` entries present in a valid 3D range tree storing `P`
is at most `27 * |P| * (logBound nMax)^3` (by Lemma 4, `lemma_locality`). -/
theorem initial_pointEntries_le {P : Finset GrowingSquare} {T : KineticRangeTree3D}
    (hT : T.IsValid) (hP : T.primary.toList.Perm P.toList) {nMax : ℕ} (hn : P.card ≤ nMax) :
    ∑ p ∈ P, (nodesContaining T p).card ≤ 27 * P.card * (logBound nMax) ^ 3 := by
  have hcard : T.primary.leafCount = P.card := by
    rw [← T.primary.toList_length, hP.length_eq, Finset.length_toList]
  have hloc := (lemma_locality hT hT rfl).2.2
  have hL : logBound T.primary.leafCount ≤ logBound nMax := logBound_mono (hcard ▸ hn)
  have hL3 : (logBound T.primary.leafCount) ^ 3 ≤ (logBound nMax) ^ 3 := Nat.pow_le_pow_left hL 3
  calc
    ∑ p ∈ P, (nodesContaining T p).card
        ≤ ∑ _p ∈ P, 27 * (logBound nMax) ^ 3 :=
          Finset.sum_le_sum (fun p _ ↦ le_trans (hloc p).1 (Nat.mul_le_mul_left 27 hL3))
    _ = P.card * (27 * (logBound nMax) ^ 3) := by rw [Finset.sum_const, smul_eq_mul]
    _ = 27 * P.card * (logBound nMax) ^ 3 := by ring

/-- Concrete total simulation work for a single `D^+` kinetic data structure:
dynamic update work (`lem:update`) plus, for every tournament event, updating the node's
`≤ 27 * (logBound nMax)^3` linking certificates (`lem:locality`) in `2 * logBound nMax + 1`
priority-queue time each (`main.tex:869-874`). -/
def simEventTime (nMax updateWork tournEvents : ℕ) : ℕ :=
  updateWork + tournEvents * (27 * (logBound nMax) ^ 3 * (2 * logBound nMax + 1))

/-! ### Theorem 10 (`thm:data_structure`, `main.tex:835-844`) -/

/-- **Theorem 10 (`thm:data_structure`, `main.tex:835-844`)**:
Fully dynamic kinetic data structure maintaining a set `P` of disjoint growing squares to detect
the first intersection `□_q ∩ □_p` with `p ∈ D^+(q)`:
1. **Space**: universal `C_space > 0` such that every valid paired state `(TL, TR)` on `n` squares
   uses at most `C_space * n * (logBound n * logLogBound n)^2` nodes and linking certificates.
2. **Detection**: at every valid paired state representing `P`, soundness and completeness hold
   for detecting the first intersection `(p, q)` with `p ∈ D^+(q)`
   (`lemma_detect_intersecting_squares`).
3. **Queries**: `D^+(q)` intersection queries are exact and inspect at most
   `27 * (logBound |P|)^3` nodes (`query_dplus_correct_and_time`).
4. **Amortized Updates & Simulation Bounds**: for any `nMax ≥ 1`, initial set `P₀` (`|P₀| ≤ nMax`)
   stored in zero-potential balanced trees `(TL₀, TR₀)`, and any valid sequence `ops` of insertions
   and deletions keeping size `≤ nMax` and `GeneralPosition`, letting `M = |P₀| + ops.length`
   (so `M = ops.length` when starting from `P₀ = ∅`) and `L = logBound nMax`:
   - `pr := runPairedOps nMax ops TL₀ TR₀` preserves validity/membership with `O(ops.length * L^7)`
     update work (`≤ 4390000 * ops.length * L^7`),
   - for any finite family of tournament histories bounded by the initial + dynamic point entries
     `54 * |P₀| * L^3 + pr.totalPointEntries` and any `numLinkEvents ≤ ops.length` linking failures,
     total events are `O(M * α(2 * nMax) * L^3)` and total simulation time is
     `O(M * α(2 * nMax) * L^7)`. -/
theorem theorem_data_structure.{u} :
    ∃ C_space : ℝ, 0 < C_space ∧
      (∀ (TL TR : KineticRangeTree3D),
        TL.IsValid → TR.IsValid → TL.primary.leafCount = TR.primary.leafCount →
        ((TL.allNodes.card + TR.allNodes.card + (linkingCerts TL TR).card : ℕ) : ℝ) ≤
          C_space * (TL.primary.leafCount : ℝ) *
            ((logBound TL.primary.leafCount : ℝ) *
             (logLogBound TL.primary.leafCount : ℝ)) ^ 2) ∧
      (∀ {P : Finset GrowingSquare} {TL TR : KineticRangeTree3D},
        TL.IsValid → TR.IsValid →
        TL.primary.toList.Perm P.toList → TR.primary.toList.Perm P.toList →
        ((∀ t, 0 ≤ t → PairwiseDisjointAt P t →
          ∀ w z, HasLinkingCert TL TR w z → ¬ linkingCertFails TL TR w z t) ∧
         (∀ {p q : GrowingSquare} {tStar : ℝ}, 0 ≤ tStar →
          q ∈ P → p ∈ dominatingPlus P q → p.squaresIntersect q tStar →
          (∀ t, 0 ≤ t → t < tStar → PairwiseDisjointAt P t) →
          ∃ w z, HasLinkingCert TL TR w z ∧ linkingCertFails TL TR w z tStar ∧
            ∀ t, 0 ≤ t → t < tStar → ¬ linkingCertFails TL TR w z t)) ∧
        (∀ (q : GrowingSquare),
          (∀ p ∈ P, p ≠ q → p.x ≠ q.x ∧ p.y ≠ q.y ∧ p.gammaCoord ≠ q.gammaCoord) →
          ∀ {t : ℝ}, 0 ≤ t →
          (queryDPlusIntersects TL q t ↔ ∃ p ∈ dominatingPlus P q, q.squaresIntersect p t) ∧
          (queryDPlusNodes TL q).card ≤ 27 * (logBound P.card) ^ 3)) ∧
      (∀ {nMax : ℕ} (_hn : 1 ≤ nMax) {P₀ : Finset GrowingSquare} {TL₀ TR₀ : Option Layer3Tree}
        (_hrepL : OptionTreeRepresents TL₀ P₀) (_hrepR : OptionTreeRepresents TR₀ P₀)
        (_hpotL : optionPotential3D nMax TL₀ = 0) (_hpotR : optionPotential3D nMax TR₀ = 0)
        {ops : List TreeOp} (_hvalid : ValidOpSequence nMax P₀ ops),
        let pr := runPairedOps nMax ops TL₀ TR₀
        let L := logBound nMax
        let M := P₀.card + ops.length
        OptionTreeRepresents pr.finalTL (applySetOps ops P₀) ∧
        OptionTreeRepresents pr.finalTR (applySetOps ops P₀) ∧
        pr.totalAffectedNodes ≤ 32502 * ops.length * L ^ 3 ∧
        pr.totalPointEntries ≤ 32502 * ops.length * L ^ 3 ∧
        pr.totalUpdateWork ≤ 4390000 * ops.length * L ^ 7 ∧
        ∀ {ι : Type u} (nodes : Finset ι) (hist : ι → NodeTournamentHistory nMax)
          (numLinkEvents : ℕ),
          (∑ w ∈ nodes, (hist w).numEntries ≤ 54 * P₀.card * L ^ 3 + pr.totalPointEntries) →
          numLinkEvents ≤ ops.length →
          let tournEvents := ∑ w ∈ nodes, (hist w).eventWinners.length
          tournEvents + numLinkEvents ≤
            (390024 * Nat.inverseAckermann (2 * nMax) + 23401441) * M * L ^ 3 ∧
          simEventTime nMax pr.totalUpdateWork tournEvents ≤
            (31591944 * Nat.inverseAckermann (2 * nMax) + 1899906640) * M * L ^ 7) := by
  obtain ⟨C_space, hC_pos, hSpace⟩ := kineticStructure_space_bound
  refine ⟨C_space, hC_pos, hSpace, ?_, ?_⟩
  · intro P TL TR hTL hTR hPL hPR
    exact ⟨lemma_detect_intersecting_squares hTL hTR hPL hPR,
      fun q hgpq t ht ↦ query_dplus_correct_and_time hTL hPL q hgpq ht⟩
  · intro nMax hn P₀ TL₀ TR₀ hrepL hrepR hpotL hpotR ops hvalid
    have hupd := lemma_update hrepL hrepR hpotL hpotR hvalid
    set pr := runPairedOps nMax ops TL₀ TR₀
    set L := logBound nMax
    set M := P₀.card + ops.length
    refine ⟨hupd.1, hupd.2.1, hupd.2.2.1, hupd.2.2.2.1, hupd.2.2.2.2, ?_⟩
    intro ι nodes hist numLinkEvents hEntSum hLinkLe
    set α := Nat.inverseAckermann (2 * nMax)
    set tournEvents := ∑ w ∈ nodes, (hist w).eventWinners.length
    have hL2 : 2 ≤ L := two_le_logBound nMax
    have hL3 : 8 ≤ L ^ 3 := Nat.pow_le_pow_left hL2 3
    have hTotEnt : ∑ w ∈ nodes, (hist w).numEntries ≤ 32502 * M * L ^ 3 := by
      have h1 : 54 * P₀.card * L ^ 3 ≤ 32502 * P₀.card * L ^ 3 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
      have h2 : 32502 * P₀.card * L ^ 3 + 32502 * ops.length * L ^ 3 = 32502 * M * L ^ 3 := by
        simp only [M]; ring
      have h3 := hupd.2.2.2.1
      omega
    have hTourn : tournEvents ≤ (12 * α + 720) * (32502 * M * L ^ 3) :=
      sum_tournament_events_le hn nodes hist hTotEnt
    have hTourn_eq : (12 * α + 720) * (32502 * M * L ^ 3) =
        (390024 * α + 23401440) * M * L ^ 3 := by ring
    have hLink_le_ML3 : numLinkEvents ≤ M * L ^ 3 := by
      have h1 : ops.length ≤ M := Nat.le_add_left _ _
      have h2 : M ≤ M * L ^ 3 := Nat.le_mul_of_pos_right M (by omega)
      omega
    have hEvents : tournEvents + numLinkEvents ≤ (390024 * α + 23401441) * M * L ^ 3 := by
      have hsum : (390024 * α + 23401440) * M * L ^ 3 + M * L ^ 3 =
          (390024 * α + 23401441) * M * L ^ 3 := by ring
      omega
    refine ⟨hEvents, ?_⟩
    unfold simEventTime
    have hfac : 27 * L ^ 3 * (2 * L + 1) ≤ 81 * L ^ 4 := by
      have h2L1 : 2 * L + 1 ≤ 3 * L := by omega
      calc
        27 * L ^ 3 * (2 * L + 1) ≤ 27 * L ^ 3 * (3 * L) := Nat.mul_le_mul_left _ h2L1
        _ = 81 * L ^ 4 := by ring
    have hTournWork : tournEvents * (27 * L ^ 3 * (2 * L + 1)) ≤
        (31591944 * α + 1895516640) * M * L ^ 7 := by
      calc
        tournEvents * (27 * L ^ 3 * (2 * L + 1))
            ≤ ((390024 * α + 23401440) * M * L ^ 3) * (81 * L ^ 4) :=
              Nat.mul_le_mul (hTourn_eq ▸ hTourn) hfac
        _ = (31591944 * α + 1895516640) * M * L ^ 7 := by ring
    have hUpdM : pr.totalUpdateWork ≤ 4390000 * M * L ^ 7 := by
      have h1 : ops.length ≤ M := Nat.le_add_left _ _
      exact le_trans hupd.2.2.2.2
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1))
    have hSum7 : (31591944 * α + 1895516640) * M * L ^ 7 + 4390000 * M * L ^ 7 =
        (31591944 * α + 1899906640) * M * L ^ 7 := by ring
    dsimp only [L, M, α] at hTournWork hUpdM hSum7 ⊢
    omega

/-! ### Eight-View Orientation Infrastructure and Theorem 11 (`thm:main_datastructure`) -/

/-- Full general position across all eight quadrant/swap views: no two distinct squares share an
`x`-coordinate, a `y`-coordinate, or a slope-`±1` diagonal (`main.tex:395-397, 877-880`). -/
def FullGeneralPosition (P : Finset GrowingSquare) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, p ≠ q → p.x ≠ q.x ∧ p.y ≠ q.y ∧ |p.x - q.x| ≠ |p.y - q.y|

/-- The finite set of all eight orientation views (`4` quadrants × `2` swap flags). -/
def allViews : Finset (Quadrant × Bool) :=
  {(.ne, false), (.ne, true), (.nw, false), (.nw, true),
   (.se, false), (.se, true), (.sw, false), (.sw, true)}

theorem allViews_card : allViews.card = 8 := by decide

theorem mem_allViews (v : Quadrant × Bool) : v ∈ allViews := by
  rcases v with ⟨q, b⟩
  cases q <;> cases b <;> decide

theorem fullGeneralPosition_mono {P Q : Finset GrowingSquare} (hsub : P ⊆ Q)
    (hgp : FullGeneralPosition Q) : FullGeneralPosition P :=
  fun p hp q hq hne ↦ hgp p (hsub hp) q (hsub hq) hne

theorem fullGeneralPosition_view {P : Finset GrowingSquare} (hgp : FullGeneralPosition P)
    (v : Quadrant × Bool) :
    GeneralPosition (by classical exact P.image (applyView v.1 v.2)) := by
  classical
  intro a ha b hb hne
  rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
  rcases Finset.mem_image.mp hb with ⟨q, hq, rfl⟩
  have hpq : p ≠ q := fun h ↦ hne (congrArg _ h)
  obtain ⟨hx, hy, hdiag⟩ := hgp p hp q hq hpq
  exact applyView_generalPosition_pair v.1 v.2 hx hy hdiag

/-- Transform a dynamic operation into view `v = (quad, swap)`. -/
def applyViewOp (v : Quadrant × Bool) : TreeOp → TreeOp
  | .insert p => .insert (applyView v.1 v.2 p)
  | .delete p => .delete (applyView v.1 v.2 p)

theorem applySetOp_image_applyView (v : Quadrant × Bool) (op : TreeOp)
    (P : Finset GrowingSquare) :
    applySetOp (applyViewOp v op) (by classical exact P.image (applyView v.1 v.2)) =
      (by classical exact (applySetOp op P).image (applyView v.1 v.2)) := by
  classical
  cases op with
  | insert p =>
    simp only [applyViewOp, applySetOp_insert]
    ext x; simp
  | delete p =>
    simp only [applyViewOp, applySetOp_delete]
    ext x
    simp only [Finset.mem_erase, Finset.mem_image]
    constructor
    · rintro ⟨hne, a, ha, rfl⟩
      exact ⟨a, ⟨fun h ↦ hne (congrArg _ h), ha⟩, rfl⟩
    · rintro ⟨a, ⟨hne, ha⟩, rfl⟩
      exact ⟨fun h ↦ hne (applyView_injective v.1 v.2 h), a, ha, rfl⟩

theorem applySetOps_image_applyView (v : Quadrant × Bool) (ops : List TreeOp)
    (P : Finset GrowingSquare) :
    applySetOps (ops.map (applyViewOp v)) (by classical exact P.image (applyView v.1 v.2)) =
      (by classical exact (applySetOps ops P).image (applyView v.1 v.2)) := by
  classical
  induction ops generalizing P with
  | nil => simp only [List.map_nil, applySetOps_nil]
  | cons op rest ih =>
    simp only [List.map_cons, applySetOps_cons]
    rw [applySetOp_image_applyView, ih]

/-- Valid sequence of dynamic operations maintaining `FullGeneralPosition` and size `≤ nMax`. -/
def FullValidOpSequence (nMax : ℕ) : Finset GrowingSquare → List TreeOp → Prop
  | P, [] => FullGeneralPosition P ∧ P.card ≤ nMax
  | P, op :: rest =>
    FullGeneralPosition P ∧ P.card ≤ nMax ∧ FullValidOpSequence nMax (applySetOp op P) rest

theorem fullValidOpSequence_view {nMax : ℕ} {P : Finset GrowingSquare} {ops : List TreeOp}
    (hv : FullValidOpSequence nMax P ops) (v : Quadrant × Bool) :
    ValidOpSequence nMax (by classical exact P.image (applyView v.1 v.2))
      (ops.map (applyViewOp v)) := by
  classical
  induction ops generalizing P with
  | nil =>
    rw [List.map_nil, validOpSequence_nil_iff]
    exact ⟨fullGeneralPosition_view hv.1 v, le_trans Finset.card_image_le hv.2⟩
  | cons op rest ih =>
    rw [List.map_cons, validOpSequence_cons_iff]
    refine ⟨fullGeneralPosition_view hv.1 v, le_trans Finset.card_image_le hv.2.1, ?_⟩
    rw [applySetOp_image_applyView]
    exact ih hv.2.2

/-- The 8-copy kinetic data structure maintaining a pair `(T^L_v, T^R_v)` for each of the eight
quadrant/swap orientations `v ∈ Quadrant × Bool` (`main.tex:877-880`). -/
structure EightViewKineticStructure where
  /-- Left-edge kinetic range tree in each orientation view `v`. -/
  TL : Quadrant × Bool → KineticRangeTree3D
  /-- Right-edge kinetic range tree in each orientation view `v`. -/
  TR : Quadrant × Bool → KineticRangeTree3D

/-- Validity of an `EightViewKineticStructure` storing the finite set `P`. -/
def EightViewKineticStructure.Represents (S : EightViewKineticStructure)
    (P : Finset GrowingSquare) : Prop :=
  ∀ v : Quadrant × Bool,
    (S.TL v).IsValid ∧ (S.TR v).IsValid ∧
    (S.TL v).primary.toList.Perm (by classical exact (P.image (applyView v.1 v.2)).toList) ∧
    (S.TR v).primary.toList.Perm (by classical exact (P.image (applyView v.1 v.2)).toList)

/-- Predicate stating that some linking certificate across the 8 copies fails at time `t`. -/
def EightViewKineticStructure.anyLinkingCertFails (S : EightViewKineticStructure) (t : ℝ) :
    Prop :=
  ∃ (v : Quadrant × Bool) (w z : KineticNode3D),
    HasLinkingCert (S.TL v) (S.TR v) w z ∧ linkingCertFails (S.TL v) (S.TR v) w z t

/-- Total space (tree nodes + linking certificates) across all 8 orientation copies. -/
noncomputable def EightViewKineticStructure.totalSpace (S : EightViewKineticStructure) : ℕ :=
  ∑ v ∈ allViews,
    ((S.TL v).allNodes.card + (S.TR v).allNodes.card + (linkingCerts (S.TL v) (S.TR v)).card)

/-- 8-view all-pairs intersection query predicate: tests `queryDPlusIntersects` in every view. -/
def EightViewKineticStructure.queryIntersects (S : EightViewKineticStructure) (q : GrowingSquare)
    (t : ℝ) : Prop :=
  ∃ v ∈ allViews, queryDPlusIntersects (S.TL v) (applyView v.1 v.2 q) t

/-- Total number of canonical-cover nodes inspected by an 8-view intersection query. -/
noncomputable def EightViewKineticStructure.queryCost (S : EightViewKineticStructure)
    (q : GrowingSquare) : ℕ :=
  ∑ v ∈ allViews, (queryDPlusNodes (S.TL v) (applyView v.1 v.2 q)).card

/-- All-pairs first-intersection detection across the 8 orientation views (`main.tex:877-886`). -/
theorem eightView_detect_first_intersection {P : Finset GrowingSquare}
    {S : EightViewKineticStructure} (hS : S.Represents P) :
    (∀ t, 0 ≤ t → PairwiseDisjointAt P t → ¬ S.anyLinkingCertFails t) ∧
    (FullGeneralPosition P → ∀ {p q : GrowingSquare} {tStar : ℝ}, 0 ≤ tStar →
      p ∈ P → q ∈ P → p ≠ q → p.squaresIntersect q tStar →
      (∀ t, 0 ≤ t → t < tStar → PairwiseDisjointAt P t) →
      ∃ (v : Quadrant × Bool) (w z : KineticNode3D),
        HasLinkingCert (S.TL v) (S.TR v) w z ∧
        linkingCertFails (S.TL v) (S.TR v) w z tStar ∧
        ∀ t, 0 ≤ t → t < tStar → ¬ linkingCertFails (S.TL v) (S.TR v) w z t) := by
  classical
  have hdisj_view : ∀ (v : Quadrant × Bool) {t : ℝ}, 0 ≤ t → PairwiseDisjointAt P t →
      PairwiseDisjointAt (P.image (applyView v.1 v.2)) t := by
    intro v t ht hdisj a ha b hb hne
    rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨q, hq, rfl⟩
    have hpq : p ≠ q := fun h ↦ hne (congrArg _ h)
    rw [squaresIntersect_applyView_iff v.1 v.2 ht]
    exact hdisj p hp q hq hpq
  constructor
  · intro t ht hdisj ⟨v, w, z, hlnk, hfail⟩
    obtain ⟨hTL, hTR, hPL, hPR⟩ := hS v
    exact (lemma_detect_intersecting_squares hTL hTR hPL hPR).1 t ht (hdisj_view v ht hdisj)
      w z hlnk hfail
  · intro hgp p q tStar htStar hpP hqP hne hinter hbefore
    obtain ⟨hx, hy, hdiag⟩ := hgp p hpP q hqP hne
    obtain ⟨quad, swap, hdom, hgam⟩ := exists_view_dominatingPlus hx hy hdiag
    let v : Quadrant × Bool := (quad, swap)
    obtain ⟨hTL, hTR, hPL, hPR⟩ := hS v
    have hq_img : applyView quad swap q ∈ P.image (applyView quad swap) :=
      Finset.mem_image_of_mem _ hqP
    have hp_img : applyView quad swap p ∈ P.image (applyView quad swap) :=
      Finset.mem_image_of_mem _ hpP
    have hp_dp : applyView quad swap p ∈
        dominatingPlus (P.image (applyView quad swap)) (applyView quad swap q) := by
      rw [mem_dominatingPlus_iff, mem_dominatingSet_iff]
      exact ⟨⟨hp_img, fun h ↦ hne (applyView_injective quad swap h), hdom⟩, hgam⟩
    have hinter_v : (applyView quad swap p).squaresIntersect (applyView quad swap q) tStar :=
      (squaresIntersect_applyView_iff quad swap htStar).mpr hinter
    obtain ⟨w, z, hlnk, hf, hval⟩ := (lemma_detect_intersecting_squares hTL hTR hPL hPR).2
      htStar hq_img hp_dp hinter_v (fun t ht hlt ↦ hdisj_view v ht (hbefore t ht hlt))
    exact ⟨v, w, z, hlnk, hf, hval⟩

/-- All-pairs `O(log^3 n)` intersection query across the 8 orientation views (`main.tex:887`). -/
theorem eightView_query_correct_and_time {P : Finset GrowingSquare}
    {S : EightViewKineticStructure} (hS : S.Represents P) (q : GrowingSquare)
    (hgpq : ∀ p ∈ P, p ≠ q → p.x ≠ q.x ∧ p.y ≠ q.y ∧ |p.x - q.x| ≠ |p.y - q.y|)
    {t : ℝ} (ht : 0 ≤ t) :
    (S.queryIntersects q t ↔ ∃ p ∈ P, p ≠ q ∧ q.squaresIntersect p t) ∧
    S.queryCost q ≤ 216 * (logBound P.card) ^ 3 := by
  classical
  have hgpq_v : ∀ v : Quadrant × Bool, ∀ a ∈ P.image (applyView v.1 v.2),
      a ≠ applyView v.1 v.2 q →
      a.x ≠ (applyView v.1 v.2 q).x ∧ a.y ≠ (applyView v.1 v.2 q).y ∧
      a.gammaCoord ≠ (applyView v.1 v.2 q).gammaCoord := by
    intro v a ha hne
    rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
    have hpq : p ≠ q := fun h ↦ hne (congrArg _ h)
    obtain ⟨hx, hy, hdiag⟩ := hgpq p hp hpq
    exact applyView_generalPosition_pair v.1 v.2 hx hy hdiag
  constructor
  · constructor
    · rintro ⟨v, _, hqV⟩
      obtain ⟨hTL, _, hPL, _⟩ := hS v
      obtain ⟨a, haDP, hinterV⟩ :=
        (query_dplus_correct_and_time hTL hPL (applyView v.1 v.2 q) (hgpq_v v) ht).1.mp hqV
      obtain ⟨haImg, hneA, _⟩ := mem_dominatingSet_iff.mp (mem_dominatingPlus_iff.mp haDP).1
      rcases Finset.mem_image.mp haImg with ⟨p, hp, rfl⟩
      have hpq : p ≠ q := fun h ↦ hneA (congrArg _ h)
      exact ⟨p, hp, hpq, (squaresIntersect_applyView_iff v.1 v.2 ht).mp hinterV⟩
    · rintro ⟨p, hp, hne, hinter⟩
      obtain ⟨hx, hy, hdiag⟩ := hgpq p hp hne
      obtain ⟨quad, swap, hdom, hgam⟩ := exists_view_dominatingPlus hx hy hdiag
      let v : Quadrant × Bool := (quad, swap)
      obtain ⟨hTL, _, hPL, _⟩ := hS v
      refine ⟨v, mem_allViews v, ?_⟩
      rw [(query_dplus_correct_and_time hTL hPL (applyView quad swap q) (hgpq_v v) ht).1]
      refine ⟨applyView quad swap p, ?_, (squaresIntersect_applyView_iff quad swap ht).mpr hinter⟩
      rw [mem_dominatingPlus_iff, mem_dominatingSet_iff]
      exact ⟨⟨Finset.mem_image_of_mem _ hp,
        fun h ↦ hne (applyView_injective quad swap h), hdom⟩, hgam⟩
  · unfold EightViewKineticStructure.queryCost
    calc
      ∑ v ∈ allViews, (queryDPlusNodes (S.TL v) (applyView v.1 v.2 q)).card
          ≤ ∑ _v ∈ allViews, 27 * (logBound P.card) ^ 3 := by
            refine Finset.sum_le_sum (fun v _ ↦ ?_)
            obtain ⟨hTL, _, hPL, _⟩ := hS v
            have hq := (query_dplus_correct_and_time hTL hPL (applyView v.1 v.2 q)
              (hgpq_v v) ht).2
            have hcard : (P.image (applyView v.1 v.2)).card = P.card :=
              Finset.card_image_of_injective P (applyView_injective v.1 v.2)
            rwa [hcard] at hq
      _ = allViews.card * (27 * (logBound P.card) ^ 3) := by rw [Finset.sum_const, smul_eq_mul]
      _ = 216 * (logBound P.card) ^ 3 := by rw [allViews_card]; ring

/-- **Theorem 11 (`thm:main_datastructure`, `main.tex:882-890`)**:
Maintaining eight orientation copies (`allViews`) of the kinetic data structure of Theorem 10 gives
a fully dynamic data structure detecting the first time ANY two squares in `P` intersect, with:
1. `O(n (log n log log n)^2)` space across all 8 copies (`≤ 8 * C_space * n * (L * LL)^2`),
2. exact all-pairs first-intersection detection (`eightView_detect_first_intersection`),
3. exact all-pairs `O(log^3 n)` intersection queries (`≤ 216 * L^3`),
4. `O(log^7 n)` amortized update time (`≤ 35120000 * ops.length * L^7` across all 8 copies),
5. `O(M * α(2 * nMax) * L^3)` total events in `O(M * α(2 * nMax) * L^7)` total simulation time
   (`M = |P₀| + ops.length`). -/
theorem theorem_main_datastructure.{u} :
    ∃ C_space : ℝ, 0 < C_space ∧
      (∀ {P : Finset GrowingSquare} {S : EightViewKineticStructure}, S.Represents P →
        ((S.totalSpace : ℕ) : ℝ) ≤
          C_space * (P.card : ℝ) * ((logBound P.card : ℝ) * (logLogBound P.card : ℝ)) ^ 2) ∧
      (∀ {P : Finset GrowingSquare} {S : EightViewKineticStructure}, S.Represents P →
        ((∀ t, 0 ≤ t → PairwiseDisjointAt P t → ¬ S.anyLinkingCertFails t) ∧
         (FullGeneralPosition P → ∀ {p q : GrowingSquare} {tStar : ℝ}, 0 ≤ tStar →
          p ∈ P → q ∈ P → p ≠ q → p.squaresIntersect q tStar →
          (∀ t, 0 ≤ t → t < tStar → PairwiseDisjointAt P t) →
          ∃ (v : Quadrant × Bool) (w z : KineticNode3D),
            HasLinkingCert (S.TL v) (S.TR v) w z ∧
            linkingCertFails (S.TL v) (S.TR v) w z tStar ∧
            ∀ t, 0 ≤ t → t < tStar → ¬ linkingCertFails (S.TL v) (S.TR v) w z t)) ∧
        (∀ (q : GrowingSquare),
          (∀ p ∈ P, p ≠ q → p.x ≠ q.x ∧ p.y ≠ q.y ∧ |p.x - q.x| ≠ |p.y - q.y|) →
          ∀ {t : ℝ}, 0 ≤ t →
          (S.queryIntersects q t ↔ ∃ p ∈ P, p ≠ q ∧ q.squaresIntersect p t) ∧
          S.queryCost q ≤ 216 * (logBound P.card) ^ 3)) ∧
      (∀ {nMax : ℕ} (_hn : 1 ≤ nMax) {P₀ : Finset GrowingSquare}
        {TL₀ TR₀ : Quadrant × Bool → Option Layer3Tree}
        (_hrepL : ∀ v,
          OptionTreeRepresents (TL₀ v) (by classical exact P₀.image (applyView v.1 v.2)))
        (_hrepR : ∀ v,
          OptionTreeRepresents (TR₀ v) (by classical exact P₀.image (applyView v.1 v.2)))
        (_hpotL : ∀ v, optionPotential3D nMax (TL₀ v) = 0)
        (_hpotR : ∀ v, optionPotential3D nMax (TR₀ v) = 0)
        {ops : List TreeOp} (_hvalid : FullValidOpSequence nMax P₀ ops),
        let pr (v : Quadrant × Bool) := runPairedOps nMax (ops.map (applyViewOp v)) (TL₀ v) (TR₀ v)
        let L := logBound nMax
        let M := P₀.card + ops.length
        (∀ v, OptionTreeRepresents (pr v).finalTL
            (by classical exact (applySetOps ops P₀).image (applyView v.1 v.2)) ∧
          OptionTreeRepresents (pr v).finalTR
            (by classical exact (applySetOps ops P₀).image (applyView v.1 v.2))) ∧
        (∑ v ∈ allViews, (pr v).totalUpdateWork) ≤ 35120000 * ops.length * L ^ 7 ∧
        ∀ {ι : Type u} (nodes : Quadrant × Bool → Finset ι)
          (hist : Quadrant × Bool → ι → NodeTournamentHistory nMax)
          (numLinkEvents : Quadrant × Bool → ℕ),
          (∀ v, ∑ w ∈ nodes v, (hist v w).numEntries ≤
            54 * P₀.card * L ^ 3 + (pr v).totalPointEntries) →
          (∀ v, numLinkEvents v ≤ ops.length) →
          (∑ v ∈ allViews,
              ((∑ w ∈ nodes v, (hist v w).eventWinners.length) + numLinkEvents v)) ≤
            (3120192 * Nat.inverseAckermann (2 * nMax) + 187211528) * M * L ^ 3 ∧
          (∑ v ∈ allViews,
              simEventTime nMax (pr v).totalUpdateWork
                (∑ w ∈ nodes v, (hist v w).eventWinners.length)) ≤
            (252735552 * Nat.inverseAckermann (2 * nMax) + 15199253120) * M * L ^ 7) := by
  classical
  obtain ⟨C1, hC1_pos, hSpace1, _, hDyn1⟩ := theorem_data_structure.{u}
  refine ⟨8 * C1, by positivity, ?_, ?_, ?_⟩
  · intro P S hS
    unfold EightViewKineticStructure.totalSpace
    have hview : ∀ v ∈ allViews,
        (((S.TL v).allNodes.card + (S.TR v).allNodes.card +
          (linkingCerts (S.TL v) (S.TR v)).card : ℕ) : ℝ) ≤
          C1 * (P.card : ℝ) * ((logBound P.card : ℝ) * (logLogBound P.card : ℝ)) ^ 2 := by
      intro v _
      obtain ⟨hTL, hTR, hPL, hPR⟩ := hS v
      have hcardL : (S.TL v).primary.leafCount = P.card := by
        rw [← (S.TL v).primary.toList_length, hPL.length_eq, Finset.length_toList,
          Finset.card_image_of_injective P (applyView_injective v.1 v.2)]
      have hcardR : (S.TR v).primary.leafCount = P.card := by
        rw [← (S.TR v).primary.toList_length, hPR.length_eq, Finset.length_toList,
          Finset.card_image_of_injective P (applyView_injective v.1 v.2)]
      have hb := hSpace1 (S.TL v) (S.TR v) hTL hTR (hcardL.trans hcardR.symm)
      rwa [hcardL] at hb
    rw [Nat.cast_sum]
    calc
      ∑ v ∈ allViews, (((S.TL v).allNodes.card + (S.TR v).allNodes.card +
          (linkingCerts (S.TL v) (S.TR v)).card : ℕ) : ℝ)
          ≤ ∑ _v ∈ allViews,
              C1 * (P.card : ℝ) * ((logBound P.card : ℝ) * (logLogBound P.card : ℝ)) ^ 2 :=
            Finset.sum_le_sum hview
      _ = (allViews.card : ℝ) *
            (C1 * (P.card : ℝ) * ((logBound P.card : ℝ) * (logLogBound P.card : ℝ)) ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = 8 * C1 * (P.card : ℝ) * ((logBound P.card : ℝ) * (logLogBound P.card : ℝ)) ^ 2 := by
            rw [allViews_card]; push_cast; ring
  · intro P S hS
    exact ⟨eightView_detect_first_intersection hS,
      fun q hgpq t ht ↦ eightView_query_correct_and_time hS q hgpq ht⟩
  · intro nMax hn P₀ TL₀ TR₀ hrepL hrepR hpotL hpotR ops hvalid
    set L := logBound nMax
    set M := P₀.card + ops.length
    have hview_dyn : ∀ v : Quadrant × Bool,
        let prV := runPairedOps nMax (ops.map (applyViewOp v)) (TL₀ v) (TR₀ v)
        OptionTreeRepresents prV.finalTL ((applySetOps ops P₀).image (applyView v.1 v.2)) ∧
        OptionTreeRepresents prV.finalTR ((applySetOps ops P₀).image (applyView v.1 v.2)) ∧
        prV.totalUpdateWork ≤ 4390000 * ops.length * L ^ 7 ∧
        ∀ {ι : Type u} (nodes : Finset ι) (hist : ι → NodeTournamentHistory nMax)
          (numLinkEvents : ℕ),
          (∑ w ∈ nodes, (hist w).numEntries ≤ 54 * P₀.card * L ^ 3 + prV.totalPointEntries) →
          numLinkEvents ≤ ops.length →
          (∑ w ∈ nodes, (hist w).eventWinners.length) + numLinkEvents ≤
            (390024 * Nat.inverseAckermann (2 * nMax) + 23401441) * M * L ^ 3 ∧
          simEventTime nMax prV.totalUpdateWork (∑ w ∈ nodes, (hist w).eventWinners.length) ≤
            (31591944 * Nat.inverseAckermann (2 * nMax) + 1899906640) * M * L ^ 7 := by
      intro v
      have hcardV : (P₀.image (applyView v.1 v.2)).card = P₀.card :=
        Finset.card_image_of_injective P₀ (applyView_injective v.1 v.2)
      have hlenV : (ops.map (applyViewOp v)).length = ops.length := List.length_map _
      have hv := hDyn1 hn (hrepL v) (hrepR v) (hpotL v) (hpotR v)
        (fullValidOpSequence_view hvalid v)
      rw [applySetOps_image_applyView, hcardV, hlenV] at hv
      exact ⟨hv.1, hv.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2⟩
    refine ⟨fun v ↦ ⟨(hview_dyn v).1, (hview_dyn v).2.1⟩, ?_, ?_⟩
    · calc
        ∑ v ∈ allViews,
            (runPairedOps nMax (ops.map (applyViewOp v)) (TL₀ v) (TR₀ v)).totalUpdateWork
            ≤ ∑ _v ∈ allViews, 4390000 * ops.length * L ^ 7 :=
              Finset.sum_le_sum (fun v _ ↦ (hview_dyn v).2.2.1)
        _ = allViews.card * (4390000 * ops.length * L ^ 7) := by rw [Finset.sum_const, smul_eq_mul]
        _ = 35120000 * ops.length * L ^ 7 := by rw [allViews_card]; ring
    · intro ι nodes hist numLinkEvents hEnt hLink
      constructor
      · calc
          ∑ v ∈ allViews,
              ((∑ w ∈ nodes v, (hist v w).eventWinners.length) + numLinkEvents v)
              ≤ ∑ _v ∈ allViews,
                  (390024 * Nat.inverseAckermann (2 * nMax) + 23401441) * M * L ^ 3 :=
                Finset.sum_le_sum (fun v _ ↦
                  ((hview_dyn v).2.2.2 (nodes v) (hist v) (numLinkEvents v) (hEnt v) (hLink v)).1)
          _ = allViews.card *
                ((390024 * Nat.inverseAckermann (2 * nMax) + 23401441) * M * L ^ 3) := by
                rw [Finset.sum_const, smul_eq_mul]
          _ = (3120192 * Nat.inverseAckermann (2 * nMax) + 187211528) * M * L ^ 3 := by
                rw [allViews_card]; ring
      · calc
          ∑ v ∈ allViews,
              simEventTime nMax
                (runPairedOps nMax (ops.map (applyViewOp v)) (TL₀ v) (TR₀ v)).totalUpdateWork
                (∑ w ∈ nodes v, (hist v w).eventWinners.length)
              ≤ ∑ _v ∈ allViews,
                  (31591944 * Nat.inverseAckermann (2 * nMax) + 1899906640) * M * L ^ 7 :=
                Finset.sum_le_sum (fun v _ ↦
                  ((hview_dyn v).2.2.2 (nodes v) (hist v) (numLinkEvents v) (hEnt v) (hLink v)).2)
          _ = allViews.card *
                ((31591944 * Nat.inverseAckermann (2 * nMax) + 1899906640) * M * L ^ 7) := by
                rw [Finset.sum_const, smul_eq_mul]
          _ = (252735552 * Nat.inverseAckermann (2 * nMax) + 15199253120) * M * L ^ 7 := by
                rw [allViews_card]; ring

/-! ### Agglomerative Glyph Clustering and Theorem 12 (`thm:agglomerative_glyph_clustering`) -/

/-- One merge step in agglomerative square clustering: two distinct intersecting squares `p, q`
at merge time `tMerge` are replaced by `p.mergeSquare q` (`main.tex:162-170`). -/
structure MergeStep where
  /-- First square being merged. -/
  p : GrowingSquare
  /-- Second square being merged. -/
  q : GrowingSquare
  /-- Non-decreasing timestamp at which `□_p(tMerge)` and `□_q(tMerge)` intersect. -/
  tMerge : ℝ

/-- The three dynamic operations implementing one merge step: delete `p`, delete `q`, insert
`p.mergeSquare q` (`main.tex:166-170, 895-900`). -/
noncomputable def applyMergeOps (s : MergeStep) : List TreeOp :=
  [.delete s.p, .delete s.q, .insert (s.p.mergeSquare s.q)]

/-- Exact cardinality drop of one valid merge step: `|P'| + 1 = |P|`. -/
theorem applySetOps_applyMergeOps_card {P : Finset GrowingSquare} {s : MergeStep}
    (hp : s.p ∈ P) (hq : s.q ∈ P) (hne : s.p ≠ s.q)
    (hfresh : s.p.mergeSquare s.q ∉ applySetOp (.delete s.q) (applySetOp (.delete s.p) P)) :
    (applySetOps (applyMergeOps s) P).card + 1 = P.card := by
  classical
  rw [applySetOp_delete, applySetOp_delete] at hfresh
  have h1 : (P.erase s.p).card + 1 = P.card := Finset.card_erase_add_one hp
  have hq' : s.q ∈ P.erase s.p := Finset.mem_erase.mpr ⟨hne.symm, hq⟩
  have h2 : ((P.erase s.p).erase s.q).card + 1 = (P.erase s.p).card :=
    Finset.card_erase_add_one hq'
  have h3 : applySetOps (applyMergeOps s) P =
      insert (s.p.mergeSquare s.q) ((P.erase s.p).erase s.q) := by
    simp only [applyMergeOps, applySetOps_cons, applySetOps_nil, applySetOp_delete,
      applySetOp_insert]
  rw [h3, Finset.card_insert_of_notMem hfresh]
  omega

/-- A valid agglomerative merge trace starting from active cluster set `P` at time `tCur`:
each step merges two distinct currently-active squares that intersect at `s.tMerge ≥ tCur`,
replacing them by `s.p.mergeSquare s.q` (`main.tex:162-170`). -/
def IsValidMergeTrace : Finset GrowingSquare → ℝ → List MergeStep → Prop
  | _, _, [] => True
  | P, tCur, s :: rest =>
    tCur ≤ s.tMerge ∧
    s.p ∈ P ∧ s.q ∈ P ∧ s.p ≠ s.q ∧
    s.p.squaresIntersect s.q s.tMerge ∧
    s.p.mergeSquare s.q ∉ applySetOp (.delete s.q) (applySetOp (.delete s.p) P) ∧
    IsValidMergeTrace (applySetOps (applyMergeOps s) P) s.tMerge rest

/-- Exact cluster-count conservation across any valid merge trace:
`steps.length + |P_final| = |P|`, hence at most `|P| - 1` merges occur for nonempty `P`. -/
theorem validMergeTrace_length_add_card {P : Finset GrowingSquare} {tCur : ℝ}
    {steps : List MergeStep} (h : IsValidMergeTrace P tCur steps) :
    steps.length + (applySetOps (steps.flatMap applyMergeOps) P).card = P.card := by
  induction steps generalizing P tCur with
  | nil => simp only [List.length_nil, List.flatMap_nil, applySetOps_nil, zero_add]
  | cons s rest ih =>
    rcases h with ⟨_, hp, hq, hne, _, hfresh, hrest⟩
    simp only [List.flatMap_cons, List.length_cons]
    rw [applySetOps_append (applyMergeOps s) (rest.flatMap applyMergeOps) P]
    have h1 := ih hrest
    have h2 := applySetOps_applyMergeOps_card hp hq hne hfresh
    omega

/-- The complete sequence of dynamic operations executed by agglomerative clustering starting from
an empty 8-view structure: insert all `n` initial squares from `P₀`, then execute `3` operations
per merge step (`main.tex:895-900`). -/
noncomputable def clusteringOps (P₀ : Finset GrowingSquare) (steps : List MergeStep) :
    List TreeOp :=
  P₀.toList.map TreeOp.insert ++ steps.flatMap applyMergeOps

theorem applySetOps_initInserts (ls : List GrowingSquare) (Q : Finset GrowingSquare) :
    applySetOps (ls.map TreeOp.insert) Q = (by classical exact ls.toFinset ∪ Q) := by
  classical
  induction ls generalizing Q with
  | nil => simp only [List.map_nil, applySetOps_nil, List.toFinset_nil, Finset.empty_union]
  | cons x xs ih =>
    simp only [List.map_cons, applySetOps_cons, applySetOp_insert]
    rw [ih]
    ext y; simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons, Finset.mem_insert]
    tauto

theorem applySetOps_clusteringOps (P₀ : Finset GrowingSquare) (steps : List MergeStep) :
    applySetOps (clusteringOps P₀ steps) ∅ =
      applySetOps (steps.flatMap applyMergeOps) P₀ := by
  classical
  have hto : P₀.toList.toFinset = P₀ := by ext x; simp
  rw [clusteringOps, applySetOps_append, applySetOps_initInserts, Finset.union_empty, hto]

theorem clusteringOps_length_le {P₀ : Finset GrowingSquare} {steps : List MergeStep}
    (htrace : IsValidMergeTrace P₀ 0 steps) :
    (clusteringOps P₀ steps).length ≤ 4 * P₀.card := by
  have hlen_flat : (steps.flatMap applyMergeOps).length = 3 * steps.length := by
    clear htrace
    induction steps with
    | nil => simp
    | cons s rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have h3 : (applyMergeOps s).length = 3 := rfl
      rw [ih, h3]
      omega
  have hsteps : steps.length ≤ P₀.card := by
    have := validMergeTrace_length_add_card htrace; omega
  simp only [clusteringOps, List.length_append, List.length_map, Finset.length_toList, hlen_flat]
  omega

/-- **Theorem 12 (`thm:agglomerative_glyph_clustering`, `main.tex:895-900`)**:
Given a set `P₀` of `n = |P₀| ≥ 1` initial growing square glyphs, agglomerative glyph clustering
using the 8-view kinetic data structure of Theorem 11 executes at most `n - 1` merges (`≤ 4n`
dynamic operations from empty), uses `O(n (log n log log n)^2)` space at every valid state, and
completes in total time `O(n α(2n) log^7 n)` (including all tree updates, tournament events,
linking-certificate updates, priority-queue operations, and post-merge `O(log^3 n)` intersection
queries). -/
theorem theorem_agglomerative_glyph_clustering.{u} :
    ∃ C_space : ℝ, 0 < C_space ∧
      (∀ {P : Finset GrowingSquare} {S : EightViewKineticStructure}, S.Represents P →
        ((S.totalSpace : ℕ) : ℝ) ≤
          C_space * (P.card : ℝ) * ((logBound P.card : ℝ) * (logLogBound P.card : ℝ)) ^ 2) ∧
      (∀ {P₀ : Finset GrowingSquare} {steps : List MergeStep}
        (_hn : 1 ≤ P₀.card)
        (_htrace : IsValidMergeTrace P₀ 0 steps)
        (_hfull : FullValidOpSequence P₀.card ∅ (clusteringOps P₀ steps)),
        let n := P₀.card
        let L := logBound n
        let ops := clusteringOps P₀ steps
        let pr (v : Quadrant × Bool) := runPairedOps n (ops.map (applyViewOp v)) none none
        let finalSet := applySetOps (steps.flatMap applyMergeOps) P₀
        steps.length + finalSet.card = n ∧
        ops.length ≤ 4 * n ∧
        (∀ v, OptionTreeRepresents (pr v).finalTL
            (by classical exact finalSet.image (applyView v.1 v.2)) ∧
          OptionTreeRepresents (pr v).finalTR
            (by classical exact finalSet.image (applyView v.1 v.2))) ∧
        ∀ {ι : Type u} (nodes : Quadrant × Bool → Finset ι)
          (hist : Quadrant × Bool → ι → NodeTournamentHistory n)
          (numLinkEvents : Quadrant × Bool → ℕ),
          (∀ v, ∑ w ∈ nodes v, (hist v w).numEntries ≤ (pr v).totalPointEntries) →
          (∀ v, numLinkEvents v ≤ ops.length) →
          let queryTime := steps.length * (216 * L ^ 3)
          let totalTime := queryTime +
            ∑ v ∈ allViews,
              simEventTime n (pr v).totalUpdateWork
                (∑ w ∈ nodes v, (hist v w).eventWinners.length)
          totalTime ≤
            (1010942208 * Nat.inverseAckermann (2 * n) + 60797012696) * n * L ^ 7) := by
  classical
  obtain ⟨C_space, hC_pos, hSpace, _, hMain⟩ := theorem_main_datastructure.{u}
  refine ⟨C_space, hC_pos, hSpace, ?_⟩
  intro P₀ steps hn htrace hfull
  set n := P₀.card
  set L := logBound n
  set ops := clusteringOps P₀ steps
  have hcons := validMergeTrace_length_add_card htrace
  have hops_le : ops.length ≤ 4 * n := clusteringOps_length_le htrace
  have hsteps_le : steps.length ≤ n := by omega
  have hdyn := hMain hn (P₀ := ∅) (TL₀ := fun _ ↦ none) (TR₀ := fun _ ↦ none)
    (fun v ↦ by rw [optionTreeRepresents_none_iff]; simp)
    (fun v ↦ by rw [optionTreeRepresents_none_iff]; simp)
    (fun v ↦ rfl) (fun v ↦ rfl) hfull
  refine ⟨hcons, hops_le, ?_, ?_⟩
  · intro v
    have h1 := hdyn.1 v
    rwa [applySetOps_clusteringOps] at h1
  · intro ι nodes hist numLinkEvents hEnt hLink
    have hEnt' : ∀ v, ∑ w ∈ nodes v, (hist v w).numEntries ≤
        54 * (∅ : Finset GrowingSquare).card * L ^ 3 +
          (runPairedOps n (ops.map (applyViewOp v)) none none).totalPointEntries := by
      intro v; simpa using hEnt v
    have hsim := (hdyn.2.2 nodes hist numLinkEvents hEnt' hLink).2
    simp only [Finset.card_empty, zero_add] at hsim
    have hL2 : 2 ≤ L := two_le_logBound n
    have hL4 : 1 ≤ L ^ 4 := one_le_pow₀ (by omega)
    have hq_le : steps.length * (216 * L ^ 3) ≤ 216 * n * L ^ 7 := by
      calc
        steps.length * (216 * L ^ 3) ≤ n * (216 * L ^ 3) := Nat.mul_le_mul_right _ hsteps_le
        _ = 216 * n * L ^ 3 * 1 := by ring
        _ ≤ 216 * n * L ^ 3 * L ^ 4 := Nat.mul_le_mul_left _ hL4
        _ = 216 * n * L ^ 7 := by ring
    have hsim4 : (252735552 * Nat.inverseAckermann (2 * n) + 15199253120) * ops.length * L ^ 7 ≤
        (1010942208 * Nat.inverseAckermann (2 * n) + 60797012480) * n * L ^ 7 := by
      calc
        (252735552 * Nat.inverseAckermann (2 * n) + 15199253120) * ops.length * L ^ 7
            ≤ (252735552 * Nat.inverseAckermann (2 * n) + 15199253120) * (4 * n) * L ^ 7 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hops_le)
        _ = (1010942208 * Nat.inverseAckermann (2 * n) + 60797012480) * n * L ^ 7 := by ring
    have htot : 216 * n * L ^ 7 +
        (1010942208 * Nat.inverseAckermann (2 * n) + 60797012480) * n * L ^ 7 =
        (1010942208 * Nat.inverseAckermann (2 * n) + 60797012696) * n * L ^ 7 := by ring
    dsimp only [L] at hq_le hsim4 htot ⊢
    omega

/-! ### Joint Non-Degenerate Non-Vacuity Witness -/

/-- **Joint Non-Degenerate Non-Vacuity Witness**:
Four concrete growing squares `s₁ = (0, 0, w=1)`, `s₂ = (3, 1, w=1)`, `s₃ = (10, 4, w=2)`,
`s₄ = (25, 11, w=1)` satisfy `FullGeneralPosition`, `PairwiseDisjointAt P₀ 0`, have a genuine
3-step agglomerative clustering trace `4 → 3 → 2 → 1` (`t = 3`, `17/4`, `77/10`) whose entire
13-operation dynamic sequence satisfies `FullValidOpSequence 4 ∅ (clusteringOps P₀ steps)`, AND
admit a concrete valid `EightViewKineticStructure` detecting the first intersection at `t = 3` —
jointly witnessing all main hypotheses of Theorems 10, 11, and 12 without degeneracy. -/
theorem nonvacuity_agglomerative_clustering :
    ∃ (P₀ : Finset GrowingSquare) (steps : List MergeStep) (S₀ : EightViewKineticStructure),
      P₀.card = 4 ∧
      FullGeneralPosition P₀ ∧
      PairwiseDisjointAt P₀ 0 ∧
      S₀.Represents P₀ ∧
      steps.length = 3 ∧
      IsValidMergeTrace P₀ 0 steps ∧
      (applySetOps (steps.flatMap applyMergeOps) P₀).card = 1 ∧
      FullValidOpSequence P₀.card ∅ (clusteringOps P₀ steps) ∧
      (∃ v w z, HasLinkingCert (S₀.TL v) (S₀.TR v) w z ∧
        linkingCertFails (S₀.TL v) (S₀.TR v) w z 3 ∧
        ∀ t, 0 ≤ t → t < 3 → ¬ linkingCertFails (S₀.TL v) (S₀.TR v) w z t) := by
  classical
  let s₁ : GrowingSquare := ⟨0, 0, 1, by norm_num⟩
  let s₂ : GrowingSquare := ⟨3, 1, 1, by norm_num⟩
  let s₃ : GrowingSquare := ⟨10, 4, 2, by norm_num⟩
  let s₄ : GrowingSquare := ⟨25, 11, 1, by norm_num⟩
  let m₁₂ : GrowingSquare := s₁.mergeSquare s₂
  let m₁₂₃ : GrowingSquare := m₁₂.mergeSquare s₃
  let m₁₂₃₄ : GrowingSquare := m₁₂₃.mergeSquare s₄
  have hm12_coords : m₁₂.x = 3 / 2 ∧ m₁₂.y = 1 / 2 ∧ m₁₂.weight = 2 := by
    simp only [m₁₂, GrowingSquare.mergeSquare_x, GrowingSquare.mergeSquare_y,
      GrowingSquare.mergeSquare_weight, s₁, s₂]; norm_num
  have hm123_coords : m₁₂₃.x = 23 / 4 ∧ m₁₂₃.y = 9 / 4 ∧ m₁₂₃.weight = 4 := by
    simp only [m₁₂₃, GrowingSquare.mergeSquare_x, GrowingSquare.mergeSquare_y,
      GrowingSquare.mergeSquare_weight, hm12_coords, s₃]; norm_num
  have hm1234_coords : m₁₂₃₄.x = 48 / 5 ∧ m₁₂₃₄.y = 4 ∧ m₁₂₃₄.weight = 5 := by
    simp only [m₁₂₃₄, GrowingSquare.mergeSquare_x, GrowingSquare.mergeSquare_y,
      GrowingSquare.mergeSquare_weight, hm123_coords, s₄]; norm_num
  have hpair_ok : ∀ (a b : GrowingSquare),
      a.x ≠ b.x → a.y ≠ b.y → |a.x - b.x| ≠ |a.y - b.y| →
      (a ≠ b ∧ b ≠ a ∧
       (a.x ≠ b.x ∧ a.y ≠ b.y ∧ |a.x - b.x| ≠ |a.y - b.y|) ∧
       (b.x ≠ a.x ∧ b.y ≠ a.y ∧ |b.x - a.x| ≠ |b.y - a.y|)) := by
    intro a b hx hy hd
    refine ⟨fun h ↦ hx (congrArg GrowingSquare.x h), fun h ↦ hx (congrArg GrowingSquare.x h).symm,
      ⟨hx, hy, hd⟩, ⟨hx.symm, hy.symm, by rwa [abs_sub_comm b.x, abs_sub_comm b.y]⟩⟩
  have h12 := hpair_ok s₁ s₂ (by norm_num [s₁, s₂]) (by norm_num [s₁, s₂]) (by norm_num [s₁, s₂])
  have h13 := hpair_ok s₁ s₃ (by norm_num [s₁, s₃]) (by norm_num [s₁, s₃]) (by norm_num [s₁, s₃])
  have h14 := hpair_ok s₁ s₄ (by norm_num [s₁, s₄]) (by norm_num [s₁, s₄]) (by norm_num [s₁, s₄])
  have h23 := hpair_ok s₂ s₃ (by norm_num [s₂, s₃]) (by norm_num [s₂, s₃]) (by norm_num [s₂, s₃])
  have h24 := hpair_ok s₂ s₄ (by norm_num [s₂, s₄]) (by norm_num [s₂, s₄]) (by norm_num [s₂, s₄])
  have h34 := hpair_ok s₃ s₄ (by norm_num [s₃, s₄]) (by norm_num [s₃, s₄]) (by norm_num [s₃, s₄])
  have hm12_3 := hpair_ok m₁₂ s₃ (by rw [hm12_coords.1]; norm_num [s₃])
    (by rw [hm12_coords.2.1]; norm_num [s₃]) (by rw [hm12_coords.1, hm12_coords.2.1]; norm_num [s₃])
  have hm12_4 := hpair_ok m₁₂ s₄ (by rw [hm12_coords.1]; norm_num [s₄])
    (by rw [hm12_coords.2.1]; norm_num [s₄]) (by rw [hm12_coords.1, hm12_coords.2.1]; norm_num [s₄])
  have hm123_4 := hpair_ok m₁₂₃ s₄ (by rw [hm123_coords.1]; norm_num [s₄])
    (by rw [hm123_coords.2.1]; norm_num [s₄])
    (by rw [hm123_coords.1, hm123_coords.2.1]; norm_num [s₄])
  let P₀ : Finset GrowingSquare := {s₁, s₂, s₃, s₄}
  let P₁ : Finset GrowingSquare := {m₁₂, s₃, s₄}
  let P₂ : Finset GrowingSquare := {m₁₂₃, s₄}
  let P₃ : Finset GrowingSquare := {m₁₂₃₄}
  have hP0_card : P₀.card = 4 := by
    simp [P₀, h12.1, h13.1, h14.1, h23.1, h24.1, h34.1]
  have hP1_card : P₁.card = 3 := by
    simp [P₁, hm12_3.1, hm12_4.1, h34.1]
  have hP2_card : P₂.card = 2 := by
    simp [P₂, hm123_4.1]
  have hP3_card : P₃.card = 1 := by simp [P₃]
  have hgp0 : FullGeneralPosition P₀ := by
    intro a ha b hb hne
    simp only [P₀, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
    all_goals first | exact absurd rfl hne | exact h12.2.2.1 | exact h12.2.2.2 |
      exact h13.2.2.1 | exact h13.2.2.2 | exact h14.2.2.1 | exact h14.2.2.2 |
      exact h23.2.2.1 | exact h23.2.2.2 | exact h24.2.2.1 | exact h24.2.2.2 |
      exact h34.2.2.1 | exact h34.2.2.2
  have hgp1 : FullGeneralPosition P₁ := by
    intro a ha b hb hne
    simp only [P₁, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    all_goals first | exact absurd rfl hne | exact hm12_3.2.2.1 | exact hm12_3.2.2.2 |
      exact hm12_4.2.2.1 | exact hm12_4.2.2.2 | exact h34.2.2.1 | exact h34.2.2.2
  have hgp2 : FullGeneralPosition P₂ := by
    intro a ha b hb hne
    simp only [P₂, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    all_goals first | exact absurd rfl hne | exact hm123_4.2.2.1 | exact hm123_4.2.2.2
  have hgp3 : FullGeneralPosition P₃ := by
    intro a ha b hb hne
    simp only [P₃, Finset.mem_singleton] at ha hb
    exact absurd (ha.trans hb.symm) hne
  -- Concrete valid `EightViewKineticStructure` built on `P₀` using `buildKineticRangeTree3D`!
  have hP0_ne : P₀.Nonempty := ⟨s₁, by simp [P₀]⟩
  have himg_ne : ∀ v : Quadrant × Bool, (P₀.image (applyView v.1 v.2)).toList ≠ [] := by
    intro v h
    have hlen := Finset.length_toList (P₀.image (applyView v.1 v.2))
    rw [h, List.length_nil] at hlen
    exact Finset.card_ne_zero.mpr (hP0_ne.image _) hlen.symm
  let mkView (v : Quadrant × Bool) : KineticRangeTree3D :=
    buildKineticRangeTree3D (P₀.image (applyView v.1 v.2)).toList (himg_ne v)
  let S₀ : EightViewKineticStructure := ⟨mkView, mkView⟩
  have hS0_rep : S₀.Represents P₀ := by
    intro v
    have hval := buildKineticRangeTree3D_isValid (himg_ne v) (List.Perm.refl _)
      (fullGeneralPosition_view hgp0 v)
    have hperm := buildKineticRangeTree3D_toList_perm (P₀.image (applyView v.1 v.2)).toList
      (himg_ne v)
    exact ⟨hval, hval, hperm, hperm⟩
  -- Pairwise disjointness before `t = 3` and exact intersection times!
  have hft12 : s₁.firstIntersectTime s₂ = 3 := by
    rw [GrowingSquare.firstIntersectTime_eq]; norm_num [s₁, s₂]
  have hft13 : s₁.firstIntersectTime s₃ = 20 / 3 := by
    rw [GrowingSquare.firstIntersectTime_eq]; norm_num [s₁, s₃]
  have hft14 : s₁.firstIntersectTime s₄ = 25 := by
    rw [GrowingSquare.firstIntersectTime_eq]; norm_num [s₁, s₄]
  have hft23 : s₂.firstIntersectTime s₃ = 14 / 3 := by
    rw [GrowingSquare.firstIntersectTime_eq]; norm_num [s₂, s₃]
  have hft24 : s₂.firstIntersectTime s₄ = 22 := by
    rw [GrowingSquare.firstIntersectTime_eq]; norm_num [s₂, s₄]
  have hft34 : s₃.firstIntersectTime s₄ = 10 := by
    rw [GrowingSquare.firstIntersectTime_eq]; norm_num [s₃, s₄]
  have hft_m12_3 : m₁₂.firstIntersectTime s₃ = 17 / 4 := by
    rw [GrowingSquare.firstIntersectTime_eq, hm12_coords.1, hm12_coords.2.1, hm12_coords.2.2]
    norm_num [s₃]
  have hft_m123_4 : m₁₂₃.firstIntersectTime s₄ = 77 / 10 := by
    rw [GrowingSquare.firstIntersectTime_eq, hm123_coords.1, hm123_coords.2.1, hm123_coords.2.2]
    norm_num [s₄]
  have hbefore3 : ∀ t, 0 ≤ t → t < 3 → PairwiseDisjointAt P₀ t := by
    intro t ht hlt a ha b hb hne
    rw [GrowingSquare.squaresIntersect_iff_firstIntersectTime_le ht]
    simp only [P₀, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hne
      | (rw [GrowingSquare.firstIntersectTime_symm];
          linarith [hft12, hft13, hft14, hft23, hft24, hft34])
      | linarith [hft12, hft13, hft14, hft23, hft24, hft34]
  have hdisj0 : PairwiseDisjointAt P₀ 0 := hbefore3 0 le_rfl (by norm_num)
  have hdet3 : ∃ v w z, HasLinkingCert (S₀.TL v) (S₀.TR v) w z ∧
      linkingCertFails (S₀.TL v) (S₀.TR v) w z 3 ∧
      ∀ t, 0 ≤ t → t < 3 → ¬ linkingCertFails (S₀.TL v) (S₀.TR v) w z t :=
    (eightView_detect_first_intersection hS0_rep).2 hgp0 (by norm_num)
      (by simp [P₀]) (by simp [P₀]) h12.1
      ((GrowingSquare.squaresIntersect_iff_firstIntersectTime_le (by norm_num)).mpr
        (by rw [hft12]))
      hbefore3
  -- Concrete 3-step merge trace `P₀ → P₁ → P₂ → P₃`.
  let st1 : MergeStep := ⟨s₁, s₂, 3⟩
  let st2 : MergeStep := ⟨m₁₂, s₃, 17 / 4⟩
  let st3 : MergeStep := ⟨m₁₂₃, s₄, 77 / 10⟩
  let steps : List MergeStep := [st1, st2, st3]
  have hstep1_eq : applySetOps (applyMergeOps st1) P₀ = P₁ := by
    ext x
    simp only [applyMergeOps, applySetOps_cons, applySetOps_nil, applySetOp_delete,
      applySetOp_insert, st1, P₀, P₁, m₁₂, Finset.mem_insert, Finset.mem_erase,
      Finset.mem_singleton]
    have hne1 := h12.1; have hne2 := h13.1; have hne3 := h14.1
    have hne4 := h23.1; have hne5 := h24.1
    constructor
    · rintro (rfl | ⟨h2, h1, rfl | rfl | rfl | rfl⟩)
      · exact Or.inl rfl
      · exact absurd rfl h1
      · exact absurd rfl h2
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr ⟨hne4.symm, hne2.symm, Or.inr (Or.inr (Or.inl rfl))⟩
      · exact Or.inr ⟨hne5.symm, hne3.symm, Or.inr (Or.inr (Or.inr rfl))⟩
  have hstep2_eq : applySetOps (applyMergeOps st2) P₁ = P₂ := by
    ext x
    simp only [applyMergeOps, applySetOps_cons, applySetOps_nil, applySetOp_delete,
      applySetOp_insert, st2, P₁, P₂, m₁₂₃, Finset.mem_insert, Finset.mem_erase,
      Finset.mem_singleton]
    have hne1 := hm12_3.1; have hne2 := hm12_4.1; have hne3 := h34.1
    constructor
    · rintro (rfl | ⟨h2, h1, rfl | rfl | rfl⟩)
      · exact Or.inl rfl
      · exact absurd rfl h1
      · exact absurd rfl h2
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr ⟨hne3.symm, hne2.symm, Or.inr (Or.inr rfl)⟩
  have hstep3_eq : applySetOps (applyMergeOps st3) P₂ = P₃ := by
    ext x
    simp only [applyMergeOps, applySetOps_cons, applySetOps_nil, applySetOp_delete,
      applySetOp_insert, st3, P₂, P₃, m₁₂₃₄, Finset.mem_insert, Finset.mem_erase,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | ⟨h2, h1, rfl | rfl⟩)
      · rfl
      · exact absurd rfl h1
      · exact absurd rfl h2
    · rintro rfl; exact Or.inl rfl
  have htrace : IsValidMergeTrace P₀ 0 steps := by
    refine ⟨by norm_num [st1], by simp [P₀, st1], by simp [P₀, st1], h12.1,
      (GrowingSquare.squaresIntersect_iff_firstIntersectTime_le (by norm_num)).mpr
        (by rw [hft12]), ?_, ?_⟩
    · simp only [applySetOp_delete, st1, P₀, Finset.mem_erase, Finset.mem_insert,
        Finset.mem_singleton]
      rintro ⟨h2, h1, h | h | h | h⟩
      · exact h1 h
      · exact h2 h
      · exact hm12_3.1 h
      · exact hm12_4.1 h
    rw [hstep1_eq]
    refine ⟨by norm_num [st1, st2], by simp [P₁, st2], by simp [P₁, st2], hm12_3.1,
      (GrowingSquare.squaresIntersect_iff_firstIntersectTime_le (by norm_num)).mpr
        (by rw [hft_m12_3]), ?_, ?_⟩
    · simp only [applySetOp_delete, st2, P₁, Finset.mem_erase, Finset.mem_insert,
        Finset.mem_singleton]
      rintro ⟨h2, h1, h | h | h⟩
      · exact h1 h
      · exact h2 h
      · exact hm123_4.1 h
    rw [hstep2_eq]
    refine ⟨by norm_num [st2, st3], by simp [P₂, st3], by simp [P₂, st3], hm123_4.1,
      (GrowingSquare.squaresIntersect_iff_firstIntersectTime_le (by norm_num)).mpr
        (by rw [hft_m123_4]), ?_, ?_⟩
    · simp only [applySetOp_delete, st3, P₂, Finset.mem_erase, Finset.mem_insert,
        Finset.mem_singleton]
      rintro ⟨h2, h1, h | h⟩
      · exact h1 h
      · exact h2 h
    rw [hstep3_eq]; trivial
  have hfinal_eq : applySetOps (steps.flatMap applyMergeOps) P₀ = P₃ := by
    simp only [steps, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [applySetOps_append, hstep1_eq, applySetOps_append, hstep2_eq, hstep3_eq]
  -- Prove `FullValidOpSequence 4 ∅ (clusteringOps P₀ steps)` across prefix + 9 merge ops!
  have hdel_step : ∀ {Q : Finset GrowingSquare} (p q : GrowingSquare) {ops' : List TreeOp},
      FullGeneralPosition Q → Q.card ≤ P₀.card →
      FullValidOpSequence P₀.card
        (applySetOp (.insert (p.mergeSquare q))
          (applySetOp (.delete q) (applySetOp (.delete p) Q))) ops' →
      FullValidOpSequence P₀.card Q
        (.delete p :: .delete q :: .insert (p.mergeSquare q) :: ops') := by
    intro Q p q ops' hgpQ hcardQ hrest
    have hsub1 : applySetOp (.delete p) Q ⊆ Q := by
      rw [applySetOp_delete]; exact Finset.erase_subset _ _
    have hsub2 : applySetOp (.delete q) (applySetOp (.delete p) Q) ⊆ Q := by
      rw [applySetOp_delete]; exact Finset.Subset.trans (Finset.erase_subset _ _) hsub1
    exact ⟨hgpQ, hcardQ, fullGeneralPosition_mono hsub1 hgpQ,
      le_trans (Finset.card_le_card hsub1) hcardQ, fullGeneralPosition_mono hsub2 hgpQ,
      le_trans (Finset.card_le_card hsub2) hcardQ, hrest⟩
  have hvalid_suffix : FullValidOpSequence P₀.card P₀ (steps.flatMap applyMergeOps) := by
    simp only [steps, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      applyMergeOps, List.cons_append, List.nil_append]
    have h1 : applySetOp (.insert (st1.p.mergeSquare st1.q))
        (applySetOp (.delete st1.q) (applySetOp (.delete st1.p) P₀)) = P₁ := by
      simpa only [applyMergeOps, applySetOps_cons, applySetOps_nil] using hstep1_eq
    have h2 : applySetOp (.insert (st2.p.mergeSquare st2.q))
        (applySetOp (.delete st2.q) (applySetOp (.delete st2.p) P₁)) = P₂ := by
      simpa only [applyMergeOps, applySetOps_cons, applySetOps_nil] using hstep2_eq
    have h3 : applySetOp (.insert (st3.p.mergeSquare st3.q))
        (applySetOp (.delete st3.q) (applySetOp (.delete st3.p) P₂)) = P₃ := by
      simpa only [applyMergeOps, applySetOps_cons, applySetOps_nil] using hstep3_eq
    apply hdel_step st1.p st1.q hgp0 le_rfl; rw [h1]
    apply hdel_step st2.p st2.q hgp1 (by omega); rw [h2]
    apply hdel_step st3.p st3.q hgp2 (by omega); rw [h3]
    exact ⟨hgp3, by omega⟩
  have hvalid_init : ∀ (ls : List GrowingSquare) (Q : Finset GrowingSquare),
      (∀ x ∈ ls, x ∈ P₀) → Q ⊆ P₀ → ls.toFinset ∪ Q = P₀ →
      FullValidOpSequence P₀.card Q (ls.map TreeOp.insert ++ steps.flatMap applyMergeOps) := by
    intro ls
    induction ls with
    | nil =>
      intro Q _ _ hEq
      simp only [List.toFinset_nil, Finset.empty_union] at hEq
      subst hEq
      exact hvalid_suffix
    | cons x xs ih =>
      intro Q hmem hsub hEq
      simp only [List.map_cons, List.cons_append]
      refine ⟨fullGeneralPosition_mono hsub hgp0, Finset.card_le_card hsub, ?_⟩
      rw [applySetOp_insert]
      apply ih (insert x Q) (fun y hy ↦ hmem y (List.mem_cons_of_mem _ hy))
      · exact Finset.insert_subset (hmem x List.mem_cons_self) hsub
      · rw [← hEq]; ext y; simp
  have hfull : FullValidOpSequence P₀.card ∅ (clusteringOps P₀ steps) :=
    hvalid_init P₀.toList ∅ (fun x hx ↦ Finset.mem_toList.mp hx) (Finset.empty_subset _)
      (by simp)
  exact ⟨P₀, steps, S₀, hP0_card, hgp0, hdisj0, hS0_rep, rfl, htrace,
    by rw [hfinal_eq, hP3_card], hfull, hdet3⟩

end Papers.arxiv_1706_10195
