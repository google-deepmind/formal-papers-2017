module

public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

/-!
# Unit-Capacity Bipartite Matching Definitions and BFS Primitives

Definitions, equivalence extraction, and alternating-BFS / augmenting-path primitives for
deterministic polynomial-time unit-capacity bipartite matching on `List Bool` adjacency matrices.

## Main declarations

- `Papers.arxiv_1704_08136.isValidBipMatch`,
  `Papers.arxiv_1704_08136.isPerfectBipMatch`: Boolean predicates testing edge containment and
  degree-one matching conditions on flat `N × N` Boolean matrices.
- `Papers.arxiv_1704_08136.bipMatchEquiv`,
  `Papers.arxiv_1704_08136.bipMatchEquiv_matched`,
  `Papers.arxiv_1704_08136.bipMatchEquiv_adj`: constructive extraction of a bijection
  `Fin N ≃ Fin N` respecting `adj` from any valid perfect matching list.
- `Papers.arxiv_1704_08136.bfsInit`, `Papers.arxiv_1704_08136.bfsRound`,
  `Papers.arxiv_1704_08136.bfsRun`, `Papers.arxiv_1704_08136.hasAugTarget`,
  `Papers.arxiv_1704_08136.findAugTarget`, `Papers.arxiv_1704_08136.augmentInit`,
  `Papers.arxiv_1704_08136.augmentStep`, `Papers.arxiv_1704_08136.extractAugMat`,
  `Papers.arxiv_1704_08136.bipAugmentOnce`, `Papers.arxiv_1704_08136.bipMaxMatch`,
  `Papers.arxiv_1704_08136.bipHasPerfectMatch`: alternating-BFS bipartite matching solver and
  perfect-matching predicate, together with `_def` and length lemmas.

## Source correspondence

Supports Section 4 of `arXiv:1704.08136v1` (*Sudoku Rectangle Completion* by Mohammad Mahdian and
Ebadollah S. Mahmoodian), defining the unit-capacity bipartite matching subroutine.
-/

@[expose] public section

namespace Papers.arxiv_1704_08136

open Computability

/-! ### Graph and matching predicates and witness extraction -/

/-- Decides whether `mat : List Bool` encodes a valid matching of length `N * N` in the bipartite
graph `adj` on `N` left and `N` right vertices (edge `(u, v)` present iff
`adj.getD (u * N + v) false = true`). -/
def isValidBipMatch (N : ℕ) (adj mat : List Bool) : Bool :=
  decide (mat.length = N * N) &&
    (List.range N).all (fun u ↦ (List.range N).all (fun v ↦
      !(mat.getD (u * N + v) false) || adj.getD (u * N + v) false)) &&
    (List.range N).all (fun u ↦ (List.range N).all (fun v₁ ↦ (List.range N).all (fun v₂ ↦
      !(mat.getD (u * N + v₁) false && mat.getD (u * N + v₂) false) || decide (v₁ = v₂)))) &&
    (List.range N).all (fun v ↦ (List.range N).all (fun u₁ ↦ (List.range N).all (fun u₂ ↦
      !(mat.getD (u₁ * N + v) false && mat.getD (u₂ * N + v) false) || decide (u₁ = u₂))))

lemma isValidBipMatch_def (N : ℕ) (adj mat : List Bool) :
    isValidBipMatch N adj mat =
      (decide (mat.length = N * N) &&
        (List.range N).all (fun u ↦ (List.range N).all (fun v ↦
          !(mat.getD (u * N + v) false) || adj.getD (u * N + v) false)) &&
        (List.range N).all (fun u ↦ (List.range N).all (fun v₁ ↦ (List.range N).all (fun v₂ ↦
          !(mat.getD (u * N + v₁) false && mat.getD (u * N + v₂) false) || decide (v₁ = v₂)))) &&
        (List.range N).all (fun v ↦ (List.range N).all (fun u₁ ↦ (List.range N).all (fun u₂ ↦
          !(mat.getD (u₁ * N + v) false && mat.getD (u₂ * N + v) false) ||
            decide (u₁ = u₂))))) := rfl

private lemma all_pair_uniq_iff (N : ℕ) (f : ℕ → ℕ → Bool) :
    ((List.range N).all fun x ↦ (List.range N).all fun y₁ ↦ (List.range N).all fun y₂ ↦
      !(f x y₁ && f x y₂) || decide (y₁ = y₂)) = true ↔
      ∀ x < N, ∀ y₁ < N, ∀ y₂ < N, f x y₁ = true → f x y₂ = true → y₁ = y₂ := by
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨fun h x hx y₁ hy₁ y₂ hy₂ h₁ h₂ ↦ (h x hx y₁ hy₁ y₂ hy₂).resolve_left fun hn ↦ hn ⟨h₁, h₂⟩,
    fun h x hx y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  by_cases h₁ : f x y₁ = true
  · by_cases h₂ : f x y₂ = true
    · exact Or.inr (h x hx y₁ hy₁ y₂ hy₂ h₁ h₂)
    · exact Or.inl fun hp ↦ h₂ hp.2
  · exact Or.inl fun hp ↦ h₁ hp.1

@[simp, grind =]
lemma isValidBipMatch_eq_true_iff (N : ℕ) (adj mat : List Bool) :
    isValidBipMatch N adj mat = true ↔
      mat.length = N * N ∧
      (∀ u < N, ∀ v < N,
        mat.getD (u * N + v) false = true → adj.getD (u * N + v) false = true) ∧
      (∀ u < N, ∀ v₁ < N, ∀ v₂ < N,
        mat.getD (u * N + v₁) false = true → mat.getD (u * N + v₂) false = true → v₁ = v₂) ∧
      (∀ v < N, ∀ u₁ < N, ∀ u₂ < N,
        mat.getD (u₁ * N + v) false = true → mat.getD (u₂ * N + v) false = true → u₁ = u₂) := by
  dsimp only [isValidBipMatch]; simp only [Bool.and_eq_true, decide_eq_true_eq]
  rw [all_pair_uniq_iff N (fun u v ↦ mat.getD (u * N + v) false),
    all_pair_uniq_iff N (fun v u ↦ mat.getD (u * N + v) false)]
  have hedge : ((List.range N).all fun u ↦ (List.range N).all fun v ↦
      !(mat.getD (u * N + v) false) || adj.getD (u * N + v) false) = true ↔
      ∀ u < N, ∀ v < N, mat.getD (u * N + v) false = true → adj.getD (u * N + v) false = true := by
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
      Bool.eq_false_iff, ne_eq]
    refine ⟨fun h u hu v hv hm ↦ (h u hu v hv).resolve_left fun hn ↦ hn hm, fun h u hu v hv ↦ ?_⟩
    by_cases hm : mat.getD (u * N + v) false = true
    · exact Or.inr (h u hu v hv hm)
    · exact Or.inl hm
  rw [hedge, and_assoc, and_assoc]

/-- Decides whether `mat : List Bool` encodes a perfect bipartite matching of length `N * N` on `N`
left and `N` right vertices. -/
def isPerfectBipMatch (N : ℕ) (mat : List Bool) : Bool :=
  decide (mat.length = N * N) &&
    (List.range N).all (fun u ↦ (List.range N).all (fun v₁ ↦ (List.range N).all (fun v₂ ↦
      !(mat.getD (u * N + v₁) false && mat.getD (u * N + v₂) false) || decide (v₁ = v₂)))) &&
    (List.range N).all (fun v ↦ (List.range N).all (fun u₁ ↦ (List.range N).all (fun u₂ ↦
      !(mat.getD (u₁ * N + v) false && mat.getD (u₂ * N + v) false) || decide (u₁ = u₂)))) &&
    (List.range N).all (fun u ↦ (List.range N).any (fun v ↦ mat.getD (u * N + v) false)) &&
    (List.range N).all (fun v ↦ (List.range N).any (fun u ↦ mat.getD (u * N + v) false))

lemma isPerfectBipMatch_def (N : ℕ) (mat : List Bool) :
    isPerfectBipMatch N mat =
      (decide (mat.length = N * N) &&
        (List.range N).all (fun u ↦ (List.range N).all (fun v₁ ↦ (List.range N).all (fun v₂ ↦
          !(mat.getD (u * N + v₁) false && mat.getD (u * N + v₂) false) || decide (v₁ = v₂)))) &&
        (List.range N).all (fun v ↦ (List.range N).all (fun u₁ ↦ (List.range N).all (fun u₂ ↦
          !(mat.getD (u₁ * N + v) false && mat.getD (u₂ * N + v) false) || decide (u₁ = u₂)))) &&
        (List.range N).all (fun u ↦ (List.range N).any (fun v ↦ mat.getD (u * N + v) false)) &&
        (List.range N).all (fun v ↦ (List.range N).any (fun u ↦ mat.getD (u * N + v) false))) :=
  rfl

@[simp, grind =]
lemma isPerfectBipMatch_eq_true_iff (N : ℕ) (mat : List Bool) :
    isPerfectBipMatch N mat = true ↔
      mat.length = N * N ∧
      (∀ u < N, ∀ v₁ < N, ∀ v₂ < N,
        mat.getD (u * N + v₁) false = true → mat.getD (u * N + v₂) false = true → v₁ = v₂) ∧
      (∀ v < N, ∀ u₁ < N, ∀ u₂ < N,
        mat.getD (u₁ * N + v) false = true → mat.getD (u₂ * N + v) false = true → u₁ = u₂) ∧
      (∀ u < N, ∃ v < N, mat.getD (u * N + v) false = true) ∧
      (∀ v < N, ∃ u < N, mat.getD (u * N + v) false = true) := by
  dsimp only [isPerfectBipMatch]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rw [all_pair_uniq_iff N (fun u v ↦ mat.getD (u * N + v) false),
    all_pair_uniq_iff N (fun v u ↦ mat.getD (u * N + v) false)]
  simp only [List.all_eq_true, List.any_eq_true, List.mem_range, and_assoc]

private lemma find?_range_spec {p : ℕ → Bool} {N : ℕ} (h : ∃ x < N, p x = true) :
    ∃ x, (List.range N).find? p = some x ∧ x < N ∧ p x = true := by
  rcases h with ⟨x₀, hx₀, hpx₀⟩
  cases hfind : (List.range N).find? p with
  | none =>
    have hnone := List.find?_eq_none.mp hfind x₀ (List.mem_range.mpr hx₀)
    rw [hpx₀] at hnone; exact absurd rfl hnone
  | some x => exact ⟨x, rfl, List.mem_range.mp (List.mem_of_find?_eq_some hfind),
      by simpa using List.find?_some hfind⟩

/-- Extracts a bijection `Fin N ≃ Fin N` from a list `mat : List Bool` satisfying
`isPerfectBipMatch N mat = true`. -/
def bipMatchEquiv (N : ℕ) (mat : List Bool) (hPerf : isPerfectBipMatch N mat = true) :
    Fin N ≃ Fin N :=
  let toFun : Fin N → Fin N := fun u ↦
    ⟨((List.range N).find? (fun v ↦ mat.getD (u.1 * N + v) false)).getD 0, by
      rcases find?_range_spec (((isPerfectBipMatch_eq_true_iff N mat).mp hPerf).2.2.2.1 u.1 u.2)
        with ⟨v, hv, hvN, _⟩; rw [hv]; exact hvN⟩
  let invFun : Fin N → Fin N := fun v ↦
    ⟨((List.range N).find? (fun u ↦ mat.getD (u * N + v.1) false)).getD 0, by
      rcases find?_range_spec (((isPerfectBipMatch_eq_true_iff N mat).mp hPerf).2.2.2.2 v.1 v.2)
        with ⟨u, hu, huN, _⟩; rw [hu]; exact huN⟩
  { toFun := toFun
    invFun := invFun
    left_inv := fun u ↦ by
      have hp := (isPerfectBipMatch_eq_true_iff N mat).mp hPerf
      rcases find?_range_spec (hp.2.2.2.1 u.1 u.2) with ⟨v, hv, hv_lt, hmv⟩
      rcases find?_range_spec (hp.2.2.2.2 v hv_lt) with ⟨u', hu', hu'_lt, hmu'⟩
      have h2 : toFun u = ⟨v, hv_lt⟩ := Fin.ext (by dsimp only [toFun]; rw [hv]; rfl)
      have h1 : invFun ⟨v, hv_lt⟩ = ⟨u', hu'_lt⟩ := Fin.ext (by dsimp only [invFun]; rw [hu']; rfl)
      change invFun (toFun u) = u; rw [h2, h1]
      exact Fin.ext (hp.2.2.1 v hv_lt u' hu'_lt u.1 u.2 hmu' hmv)
    right_inv := fun v ↦ by
      have hp := (isPerfectBipMatch_eq_true_iff N mat).mp hPerf
      rcases find?_range_spec (hp.2.2.2.2 v.1 v.2) with ⟨u, hu, hu_lt, hmu⟩
      rcases find?_range_spec (hp.2.2.2.1 u hu_lt) with ⟨v', hv', hv'_lt, hmv'⟩
      have h1 : invFun v = ⟨u, hu_lt⟩ := Fin.ext (by dsimp only [invFun]; rw [hu]; rfl)
      have h2 : toFun ⟨u, hu_lt⟩ = ⟨v', hv'_lt⟩ := Fin.ext (by dsimp only [toFun]; rw [hv']; rfl)
      change toFun (invFun v) = v; rw [h1, h2]
      exact Fin.ext (hp.2.1 u hu_lt v' hv'_lt v.1 v.2 hmv' hmu) }

/-- Every pair `(u, bipMatchEquiv N mat hPerf u)` is marked `true` in `mat`. -/
theorem bipMatchEquiv_matched (N : ℕ) (mat : List Bool)
    (hPerf : isPerfectBipMatch N mat = true) (u : Fin N) :
    mat.getD (u.1 * N + (bipMatchEquiv N mat hPerf u).1) false = true := by
  have hp := (isPerfectBipMatch_eq_true_iff N mat).mp hPerf
  rcases find?_range_spec (hp.2.2.2.1 u.1 u.2) with ⟨v, hv_eq, _, hmv⟩
  have hval : (bipMatchEquiv N mat hPerf u).1 = v := by
    dsimp only [bipMatchEquiv, Equiv.coe_fn_mk]; rw [hv_eq]; rfl
  rw [hval]; exact hmv

/-- For any valid perfect matching `mat` of `adj`, every pair `(u, bipMatchEquiv N mat hPerf u)` is
an edge of `adj`. -/
theorem bipMatchEquiv_adj (N : ℕ) (adj mat : List Bool)
    (hVal : isValidBipMatch N adj mat = true) (hPerf : isPerfectBipMatch N mat = true)
    (u : Fin N) :
    adj.getD (u.1 * N + (bipMatchEquiv N mat hPerf u).1) false = true :=
  ((isValidBipMatch_eq_true_iff N adj mat).mp hVal).2.1 u.1 u.2
    (bipMatchEquiv N mat hPerf u).1 (bipMatchEquiv N mat hPerf u).2
    (bipMatchEquiv_matched N mat hPerf u)

/-- Characterization of `bipMatchEquiv` equality via `mat`. -/
@[simp]
theorem bipMatchEquiv_apply_eq_iff (N : ℕ) (mat : List Bool)
    (hPerf : isPerfectBipMatch N mat = true) (u v : Fin N) :
    bipMatchEquiv N mat hPerf u = v ↔ mat.getD (u.1 * N + v.1) false = true := by
  constructor
  · rintro rfl; exact bipMatchEquiv_matched N mat hPerf u
  · intro hm
    have hp := (isPerfectBipMatch_eq_true_iff N mat).mp hPerf
    exact Fin.ext (hp.2.1 u.1 u.2 (bipMatchEquiv N mat hPerf u).1
      (bipMatchEquiv N mat hPerf u).2 v.1 v.2 (bipMatchEquiv_matched N mat hPerf u) hm)

/-! ### Polynomial-time augmenting-path algorithm primitives -/

/-- Initial BFS state `(visL, visR, predR)` of length `2 * N + N * N`. -/
def bfsInit (N : ℕ) (mat : List Bool) : List Bool :=
  (List.range N).map (fun u ↦ !((List.range N).any (fun v ↦ mat.getD (u * N + v) false))) ++
    (List.replicate N false ++ List.replicate (N * N) false)

lemma bfsInit_def (N : ℕ) (mat : List Bool) :
    bfsInit N mat =
      (List.range N).map (fun u ↦ !((List.range N).any (fun v ↦ mat.getD (u * N + v) false))) ++
        (List.replicate N false ++ List.replicate (N * N) false) := rfl

@[simp]
lemma length_bfsInit (N : ℕ) (mat : List Bool) :
    (bfsInit N mat).length = N + (N + N * N) := by
  simp [bfsInit]

/-- Updated right-side reachability vector `visR'` after one BFS step. -/
def bfsNextVisR (N : ℕ) (adj mat state : List Bool) : List Bool :=
  (List.range N).map fun v ↦ state.getD (N + v) false || (List.range N).any fun u ↦
    state.getD u false && adj.getD (u * N + v) false && !(mat.getD (u * N + v) false)

lemma bfsNextVisR_def (N : ℕ) (adj mat state : List Bool) :
    bfsNextVisR N adj mat state =
      (List.range N).map fun v ↦ state.getD (N + v) false || (List.range N).any fun u ↦
        state.getD u false && adj.getD (u * N + v) false && !(mat.getD (u * N + v) false) := rfl

@[simp]
lemma length_bfsNextVisR (N : ℕ) (adj mat state : List Bool) :
    (bfsNextVisR N adj mat state).length = N := by
  simp [bfsNextVisR]

/-- Updated parent matrix `predR'` selecting the smallest predecessor `u` for each newly reached
right vertex `v`. -/
def bfsNextPredR (N : ℕ) (adj mat state : List Bool) : List Bool :=
  (List.range (N * N)).map fun idx ↦
    let v := idx / N; let u := idx % N
    if state.getD (N + v) false then state.getD (2 * N + idx) false
    else state.getD u false && adj.getD (u * N + v) false && !(mat.getD (u * N + v) false) &&
      !((List.range u).any fun u' ↦
        state.getD u' false && adj.getD (u' * N + v) false && !(mat.getD (u' * N + v) false))

lemma bfsNextPredR_def (N : ℕ) (adj mat state : List Bool) :
    bfsNextPredR N adj mat state =
      (List.range (N * N)).map fun idx ↦
        let v := idx / N; let u := idx % N
        if state.getD (N + v) false then state.getD (2 * N + idx) false
        else state.getD u false && adj.getD (u * N + v) false && !(mat.getD (u * N + v) false) &&
          !((List.range u).any fun u' ↦
            state.getD u' false && adj.getD (u' * N + v) false &&
              !(mat.getD (u' * N + v) false)) := rfl

@[simp]
lemma length_bfsNextPredR (N : ℕ) (adj mat state : List Bool) :
    (bfsNextPredR N adj mat state).length = N * N := by
  simp [bfsNextPredR]

/-- Updated left-side reachability vector `visL'` after one BFS step using `nextVisR`. -/
def bfsNextVisL (N : ℕ) (mat state nextVisR : List Bool) : List Bool :=
  (List.range N).map fun u ↦ state.getD u false ||
    (List.range N).any fun v ↦ nextVisR.getD v false && mat.getD (u * N + v) false

lemma bfsNextVisL_def (N : ℕ) (mat state nextVisR : List Bool) :
    bfsNextVisL N mat state nextVisR =
      (List.range N).map fun u ↦ state.getD u false ||
        (List.range N).any fun v ↦ nextVisR.getD v false && mat.getD (u * N + v) false := rfl

@[simp]
lemma length_bfsNextVisL (N : ℕ) (mat state nextVisR : List Bool) :
    (bfsNextVisL N mat state nextVisR).length = N := by
  simp [bfsNextVisL]

/-- One alternating-BFS round updating `(visL, visR, predR)` of length `2 * N + N * N`. -/
def bfsRound (N : ℕ) (adj mat state : List Bool) : List Bool :=
  let nextVisR := bfsNextVisR N adj mat state
  bfsNextVisL N mat state nextVisR ++ (nextVisR ++ bfsNextPredR N adj mat state)

lemma bfsRound_def (N : ℕ) (adj mat state : List Bool) :
    bfsRound N adj mat state =
      let nextVisR := bfsNextVisR N adj mat state
      bfsNextVisL N mat state nextVisR ++ (nextVisR ++ bfsNextPredR N adj mat state) := rfl

@[simp]
lemma length_bfsRound (N : ℕ) (adj mat state : List Bool) :
    (bfsRound N adj mat state).length = N + (N + N * N) := by
  simp [bfsRound]

/-- Runs `N` rounds of alternating BFS from unmatched left vertices in `mat`. -/
def bfsRun (N : ℕ) (adj mat : List Bool) : List Bool :=
  iterUnary (fun p ↦ bfsRound p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.2)
    (fun p ↦ bfsInit p.1.1 p.2) ((N, adj), mat) N

lemma bfsRun_def (N : ℕ) (adj mat : List Bool) :
    bfsRun N adj mat = iterUnary (fun p ↦ bfsRound p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.2)
      (fun p ↦ bfsInit p.1.1 p.2) ((N, adj), mat) N := rfl

/-- Decides whether any unmatched right vertex `v < N` was reached (`visR[v] = true`). -/
def hasAugTarget (N : ℕ) (mat bfs : List Bool) : Bool :=
  (List.range N).any fun v ↦
    bfs.getD (N + v) false && !((List.range N).any fun u ↦ mat.getD (u * N + v) false)

lemma hasAugTarget_def (N : ℕ) (mat bfs : List Bool) :
    hasAugTarget N mat bfs = (List.range N).any fun v ↦
      bfs.getD (N + v) false && !((List.range N).any fun u ↦ mat.getD (u * N + v) false) := rfl

/-- Returns the smallest unmatched right vertex `v₀ < N` with `visR[v₀] = true` (or `N` if none). -/
def findAugTarget (N : ℕ) (mat bfs : List Bool) : ℕ :=
  ((List.range N).filter fun v ↦ !((List.range (v + 1)).any fun v' ↦
    bfs.getD (N + v') false && !((List.range N).any fun u ↦ mat.getD (u * N + v') false))).length

lemma findAugTarget_def (N : ℕ) (mat bfs : List Bool) :
    findAugTarget N mat bfs = ((List.range N).filter fun v ↦ !((List.range (v + 1)).any fun v' ↦
      bfs.getD (N + v') false &&
        !((List.range N).any fun u ↦ mat.getD (u * N + v') false))).length := rfl

/-- Initial state `(singleton v₀, origMat)` for backward augmentation. -/
def augmentInit (N v₀ : ℕ) (origMat : List Bool) : List Bool :=
  (List.range N).map (fun v ↦ decide (v = v₀)) ++ origMat

lemma augmentInit_def (N v₀ : ℕ) (origMat : List Bool) :
    augmentInit N v₀ origMat = (List.range N).map (fun v ↦ decide (v = v₀)) ++ origMat := rfl

@[simp]
lemma length_augmentInit (N v₀ : ℕ) (origMat : List Bool) :
    (augmentInit N v₀ origMat).length = N + origMat.length := by
  simp [augmentInit]

/-- One backward augmentation step on `(curR, mat)` along `predR` and `origMat`. -/
def augmentStep (N : ℕ) (origMat bfs augState : List Bool) : List Bool :=
  let nextCurR := (List.range N).map fun w ↦ (List.range N).any fun v ↦
    (List.range N).any fun u ↦
      augState.getD v false && bfs.getD (2 * N + (v * N + u)) false &&
        origMat.getD (u * N + w) false
  let nextMat := (List.range (N * N)).map fun idx ↦
    let a := idx / N; let b := idx % N
    (augState.getD b false && bfs.getD (2 * N + (b * N + a)) false) ||
      (augState.getD (N + idx) false && !((List.range N).any fun v ↦
        augState.getD v false && bfs.getD (2 * N + (v * N + a)) false))
  nextCurR ++ nextMat

lemma augmentStep_def (N : ℕ) (origMat bfs augState : List Bool) :
    augmentStep N origMat bfs augState =
      let nextCurR := (List.range N).map fun w ↦ (List.range N).any fun v ↦
        (List.range N).any fun u ↦
          augState.getD v false && bfs.getD (2 * N + (v * N + u)) false &&
            origMat.getD (u * N + w) false
      let nextMat := (List.range (N * N)).map fun idx ↦
        let a := idx / N; let b := idx % N
        (augState.getD b false && bfs.getD (2 * N + (b * N + a)) false) ||
          (augState.getD (N + idx) false && !((List.range N).any fun v ↦
            augState.getD v false && bfs.getD (2 * N + (v * N + a)) false))
      nextCurR ++ nextMat := rfl

@[simp]
lemma length_augmentStep (N : ℕ) (origMat bfs augState : List Bool) :
    (augmentStep N origMat bfs augState).length = N + N * N := by
  simp [augmentStep]

/-- Extracts the `N * N`-length matching matrix stored in `augState` at offset `N`. -/
def extractAugMat (N : ℕ) (augState : List Bool) : List Bool :=
  (List.range (N * N)).map fun idx ↦ augState.getD (N + idx) false

lemma extractAugMat_def (N : ℕ) (augState : List Bool) :
    extractAugMat N augState =
      (List.range (N * N)).map fun idx ↦ augState.getD (N + idx) false := rfl

@[simp]
lemma length_extractAugMat (N : ℕ) (augState : List Bool) :
    (extractAugMat N augState).length = N * N := by
  simp [extractAugMat]

/-- One augmenting-path phase on `mat` in the `N × N` bipartite graph `adj`. -/
def bipAugmentOnce (N : ℕ) (adj mat : List Bool) : List Bool :=
  let bfs := bfsRun N adj mat
  if hasAugTarget N mat bfs then
    extractAugMat N (iterUnary (fun p ↦ augmentStep p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.2)
      (fun p ↦ augmentInit p.1.1.1 p.2 p.1.1.2) (((N, mat), bfs), findAugTarget N mat bfs) N)
  else mat

lemma bipAugmentOnce_def (N : ℕ) (adj mat : List Bool) :
    bipAugmentOnce N adj mat =
      let bfs := bfsRun N adj mat
      if hasAugTarget N mat bfs then
        extractAugMat N (iterUnary (fun p ↦ augmentStep p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.2)
          (fun p ↦ augmentInit p.1.1.1 p.2 p.1.1.2)
          (((N, mat), bfs), findAugTarget N mat bfs) N)
      else mat := rfl

/-- Polynomial-time unit-capacity bipartite matching solver on an `N × N` Boolean adjacency list
`adj`, iterating `bipAugmentOnce` `N` times from the empty matching. -/
def bipMaxMatch (N : ℕ) (adj : List Bool) : List Bool :=
  iterUnary (fun p ↦ bipAugmentOnce p.1.1.1 p.1.1.2 p.2)
    (fun p ↦ List.replicate (p.1 * p.1) false) (N, adj) N

lemma bipMaxMatch_def (N : ℕ) (adj : List Bool) :
    bipMaxMatch N adj = iterUnary (fun p ↦ bipAugmentOnce p.1.1.1 p.1.1.2 p.2)
      (fun p ↦ List.replicate (p.1 * p.1) false) (N, adj) N := rfl

/-- Decides whether the `N × N` bipartite graph encoded by `adj` admits a perfect matching. -/
def bipHasPerfectMatch (N : ℕ) (adj : List Bool) : Bool :=
  isPerfectBipMatch N (bipMaxMatch N adj)

lemma bipHasPerfectMatch_def (N : ℕ) (adj : List Bool) :
    bipHasPerfectMatch N adj = isPerfectBipMatch N (bipMaxMatch N adj) := rfl

end Papers.arxiv_1704_08136
