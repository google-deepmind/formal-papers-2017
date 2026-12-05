module

public import Papers.arxiv_1704_08136.BipartiteMatchingDefs

/-!
# Alternating-BFS Invariants and Hall Obstruction Completeness

Invariant proofs for alternating-BFS alternating-tree search (`bfsStep`, `bfsRankR`,
`bfsRun_predR_spec`, `bfsRun_predR_rank_descent`) and Hall-obstruction completeness
(`isPerfectBipMatch_of_left_cov`, `hall_obstruction_of_not_hasAugTarget`) for the unit-capacity
bipartite matching subroutine.

## Main declarations

- `Papers.arxiv_1704_08136.bfsStep`, `Papers.arxiv_1704_08136.bfsRankR`: `k`-round BFS state
  and right-vertex alternating-tree arrival rank.
- `Papers.arxiv_1704_08136.bfsRankR_spec`, `Papers.arxiv_1704_08136.bfsRun_predR_spec`,
  `Papers.arxiv_1704_08136.bfsRun_predR_rank_descent`: unique predecessor and strict rank-descent
  lemmas along alternating augmenting paths.
- `Papers.arxiv_1704_08136.isPerfectBipMatch_of_left_cov`,
  `Papers.arxiv_1704_08136.hall_obstruction_of_not_hasAugTarget`: left-coverage criterion and
  Hall-obstruction completeness when no augmenting path exists.

## Source correspondence

Supports Section 4 of `arXiv:1704.08136v1` (*Sudoku Rectangle Completion* by Mohammad Mahdian and
Ebadollah S. Mahmoodian).
-/

@[expose] public section

namespace Papers.arxiv_1704_08136

open Computability

section AlternatingBFS

private lemma mul_add_lt_mul_self {N u v : ℕ} (hu : u < N) (hv : v < N) : u * N + v < N * N :=
  calc u * N + v < u * N + N := Nat.add_lt_add_left hv _
    _ = (u + 1) * N := (Nat.add_one_mul u N).symm
    _ ≤ N * N := Nat.mul_le_mul_right N hu

private lemma mul_add_div_eq {N v u : ℕ} (hu : u < N) : (v * N + u) / N = v := by
  rw [Nat.mul_comm, Nat.mul_add_div (Nat.lt_of_le_of_lt (Nat.zero_le _) hu),
    Nat.div_eq_of_lt hu, Nat.add_zero]

private lemma mul_add_mod_eq {N v u : ℕ} (hu : u < N) : (v * N + u) % N = u := by
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hu]

private lemma getD_append_left {L₁ L₂ : List Bool} {i : ℕ} (hi : i < L₁.length) :
    (L₁ ++ L₂).getD i false = L₁.getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma getD_append_right {L₁ L₂ : List Bool} {i : ℕ} (hi : L₁.length ≤ i) :
    (L₁ ++ L₂).getD i false = L₂.getD (i - L₁.length) false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

private lemma getD_map_range {f : ℕ → Bool} {N i : ℕ} (hi : i < N) :
    ((List.range N).map f).getD i false = f i := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, Option.getD_some]

private lemma getD_replicate_false (n i : ℕ) : (List.replicate n false).getD i false = false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split_ifs <;> rfl

private lemma any_range_congr {N : ℕ} {f g : ℕ → Bool} (h : ∀ i < N, f i = g i) :
    (List.range N).any f = (List.range N).any g := by
  by_cases h1 : (List.range N).any f = true
  · rw [h1]; symm; rw [List.any_eq_true]
    rcases List.any_eq_true.mp h1 with ⟨i, hi, hfi⟩
    exact ⟨i, hi, by rw [← h i (List.mem_range.mp hi), hfi]⟩
  · rw [Bool.eq_false_of_not_eq_true h1]; symm; rw [Bool.eq_false_iff, ne_eq, List.any_eq_true]
    rintro ⟨i, hi, hgi⟩; rw [← h i (List.mem_range.mp hi)] at hgi
    exact absurd (List.any_eq_true.mpr ⟨i, hi, hgi⟩) h1

private lemma any_range_eq_false {N : ℕ} {f : ℕ → Bool} (h : ∀ i < N, f i = false) :
    (List.range N).any f = false :=
  Bool.eq_false_iff.mpr fun ht ↦ by
    rcases List.any_eq_true.mp ht with ⟨i, hi, hfi⟩
    rw [h i (List.mem_range.mp hi)] at hfi; exact Bool.false_ne_true hfi

/-- Alternating BFS state after `k` rounds from initial unmatched left vertices. -/
def bfsStep (N : ℕ) (adj mat : List Bool) (k : ℕ) : List Bool :=
  iterUnary (fun p ↦ bfsRound p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.2)
    (fun p ↦ bfsInit p.1.1 p.2) ((N, adj), mat) k

lemma bfsStep_def (N : ℕ) (adj mat : List Bool) (k : ℕ) :
    bfsStep N adj mat k = iterUnary (fun p ↦ bfsRound p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.2)
      (fun p ↦ bfsInit p.1.1 p.2) ((N, adj), mat) k := rfl

lemma bfsRun_eq_bfsStep (N : ℕ) (adj mat : List Bool) :
    bfsRun N adj mat = bfsStep N adj mat N := by
  rw [bfsRun_def, bfsStep_def]

private lemma bfsStep_zero (N : ℕ) (adj mat : List Bool) :
    bfsStep N adj mat 0 = bfsInit N mat := iterUnary_zero _ _ _

private lemma bfsInit_visL {N u : ℕ} (mat : List Bool) (hu : u < N) :
    (bfsInit N mat).getD u false = !((List.range N).any fun v ↦ mat.getD (u * N + v) false) := by
  rw [bfsInit_def, getD_append_left (by simp [hu]), getD_map_range hu]

private lemma bfsInit_visR {N v : ℕ} (mat : List Bool) (hv : v < N) :
    (bfsInit N mat).getD (N + v) false = false := by
  rw [bfsInit_def, getD_append_right (by simp), getD_append_left (by simp [hv])]
  simp only [List.length_map, List.length_range, Nat.add_sub_cancel_left, getD_replicate_false]

private lemma bfsStep_visR_succ {N v : ℕ} (adj mat : List Bool) (k : ℕ) (hv : v < N) :
    (bfsStep N adj mat (k + 1)).getD (N + v) false = ((bfsStep N adj mat k).getD (N + v) false ||
      (List.range N).any fun u ↦ (bfsStep N adj mat k).getD u false &&
        adj.getD (u * N + v) false && !(mat.getD (u * N + v) false)) := by
  rw [bfsStep_def, iterUnary_succ, bfsRound_def, getD_append_right (by simp),
    getD_append_left (by simp [hv])]
  simp only [length_bfsNextVisL, Nat.add_sub_cancel_left]
  rw [bfsNextVisR_def, getD_map_range hv]; rfl

private lemma bfsStep_visL_succ {N u : ℕ} (adj mat : List Bool) (k : ℕ) (hu : u < N) :
    (bfsStep N adj mat (k + 1)).getD u false = ((bfsStep N adj mat k).getD u false ||
      (List.range N).any fun v ↦
        (bfsStep N adj mat (k + 1)).getD (N + v) false && mat.getD (u * N + v) false) := by
  have hleft : (bfsStep N adj mat (k + 1)).getD u false = ((bfsStep N adj mat k).getD u false ||
      (List.range N).any fun v ↦ (bfsNextVisR N adj mat (bfsStep N adj mat k)).getD v false &&
        mat.getD (u * N + v) false) := by
    rw [bfsStep_def, iterUnary_succ, bfsRound_def, getD_append_left (by simp [hu]),
      bfsNextVisL_def, getD_map_range hu]; rfl
  rw [hleft]; congr 1; refine any_range_congr fun v hv ↦ ?_
  rw [bfsStep_visR_succ adj mat k hv, bfsNextVisR_def, getD_map_range hv]

private lemma bfsStep_predR_succ {N v u : ℕ} (adj mat : List Bool) (k : ℕ)
    (hv : v < N) (hu : u < N) :
    (bfsStep N adj mat (k + 1)).getD (2 * N + (v * N + u)) false =
      if (bfsStep N adj mat k).getD (N + v) false then
        (bfsStep N adj mat k).getD (2 * N + (v * N + u)) false
      else (bfsStep N adj mat k).getD u false && adj.getD (u * N + v) false &&
        !(mat.getD (u * N + v) false) && !((List.range u).any fun u' ↦
          (bfsStep N adj mat k).getD u' false && adj.getD (u' * N + v) false &&
            !(mat.getD (u' * N + v) false)) := by
  rw [bfsStep_def, iterUnary_succ, bfsRound_def,
    getD_append_right (by simp; omega), getD_append_right (by simp; omega)]
  simp only [length_bfsNextVisL, length_bfsNextVisR]
  rw [show 2 * N + (v * N + u) - N - N = v * N + u by omega, bfsNextPredR_def,
    getD_map_range (mul_add_lt_mul_self hv hu), mul_add_div_eq hu, mul_add_mod_eq hu]; rfl

private lemma bfsStep_visL_mono {N : ℕ} (adj mat : List Bool) {k₁ k₂ u : ℕ} (hk : k₁ ≤ k₂)
    (hu : u < N) (h : (bfsStep N adj mat k₁).getD u false = true) :
    (bfsStep N adj mat k₂).getD u false = true := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk; induction d with
  | zero => simpa using h
  | succ d ih =>
    rw [← Nat.add_assoc, bfsStep_visL_succ adj mat _ hu, ih (Nat.le_add_right _ _), Bool.true_or]

private lemma bfsStep_visR_mono {N : ℕ} (adj mat : List Bool) {k₁ k₂ v : ℕ} (hk : k₁ ≤ k₂)
    (hv : v < N) (h : (bfsStep N adj mat k₁).getD (N + v) false = true) :
    (bfsStep N adj mat k₂).getD (N + v) false = true := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk; induction d with
  | zero => simpa using h
  | succ d ih =>
    rw [← Nat.add_assoc, bfsStep_visR_succ adj mat _ hv, ih (Nat.le_add_right _ _), Bool.true_or]

private lemma bfsStep_predR_stable {N : ℕ} (adj mat : List Bool) {k₁ k₂ v u : ℕ} (hk : k₁ ≤ k₂)
    (hv : v < N) (hu : u < N) (hvis : (bfsStep N adj mat k₁).getD (N + v) false = true) :
    (bfsStep N adj mat k₂).getD (2 * N + (v * N + u)) false =
      (bfsStep N adj mat k₁).getD (2 * N + (v * N + u)) false := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk; induction d with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc, bfsStep_predR_succ adj mat _ hv hu,
      bfsStep_visR_mono adj mat (Nat.le_add_right k₁ d) hv hvis]; simp only [↓reduceIte]
    exact ih (Nat.le_add_right _ _)

/-- Earliest BFS round at which right vertex `v` is visited (or `0` if unreached). -/
noncomputable def bfsRankR (N : ℕ) (adj mat : List Bool) (v : ℕ) : ℕ := by
  classical exact if h : ∃ k, (bfsStep N adj mat k).getD (N + v) false = true then Nat.find h else 0

/-- Arrival rank bounds and first-visit transition for any visited right vertex `v`. -/
lemma bfsRankR_spec {N v : ℕ} (adj mat : List Bool) (hv : v < N)
    (hvis : (bfsRun N adj mat).getD (N + v) false = true) :
    1 ≤ bfsRankR N adj mat v ∧ bfsRankR N adj mat v ≤ N ∧ ∃ r, r + 1 = bfsRankR N adj mat v ∧
      (bfsStep N adj mat r).getD (N + v) false = false ∧
      (bfsStep N adj mat (r + 1)).getD (N + v) false = true := by
  classical
  have hex : ∃ k, (bfsStep N adj mat k).getD (N + v) false = true :=
    ⟨N, (bfsRun_eq_bfsStep N adj mat) ▸ hvis⟩
  have hdef : bfsRankR N adj mat v = Nat.find hex := by dsimp only [bfsRankR]; split_ifs; rfl
  have hle : Nat.find hex ≤ N := Nat.find_le ((bfsRun_eq_bfsStep N adj mat) ▸ hvis)
  have htrue : (bfsStep N adj mat (Nat.find hex)).getD (N + v) false = true := Nat.find_spec hex
  have hpos : 0 < Nat.find hex := by
    by_contra h0; have hz : Nat.find hex = 0 := by omega
    rw [hz, bfsStep_zero, bfsInit_visR mat hv] at htrue; exact Bool.false_ne_true htrue
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_of_gt hpos)
  refine ⟨by omega, by omega, r, hr.symm.trans hdef.symm,
    Bool.eq_false_iff.mpr (Nat.find_min hex (by omega)), by rw [← hr]; exact htrue⟩

private lemma bfsStep_matched_pos {N u w : ℕ} (adj mat : List Bool) (hu : u < N) (hw : w < N)
    (hmat : mat.getD (u * N + w) false = true)
    (hexL : ∃ k, (bfsStep N adj mat k).getD u false = true) : 0 < Nat.find hexL := by
  classical
  by_contra h0; have hz : Nat.find hexL = 0 := by omega
  have htrue0 := Nat.find_spec hexL; rw [hz, bfsStep_zero, bfsInit_visL mat hu] at htrue0
  simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.any_eq_true,
    List.mem_range] at htrue0
  exact htrue0 ⟨w, hw, hmat⟩

/-- Every visited right vertex `v` has a unique recorded predecessor `u` in `bfsRun N adj mat`,
strictly preceding `v` in alternating-BFS arrival rank. -/
lemma bfsRun_predR_spec {N v : ℕ} (adj mat : List Bool) (hv : v < N)
    (hvis : (bfsRun N adj mat).getD (N + v) false = true) :
    ∃ u < N, (bfsRun N adj mat).getD (2 * N + (v * N + u)) false = true ∧
      (∀ u' < N, (bfsRun N adj mat).getD (2 * N + (v * N + u')) false = true → u' = u) ∧
      adj.getD (u * N + v) false = true ∧ mat.getD (u * N + v) false = false ∧
      (∃ k < bfsRankR N adj mat v, (bfsStep N adj mat k).getD u false = true) := by
  classical
  rcases bfsRankR_spec adj mat hv hvis with ⟨_, hleN, r, hr_eq, hr_false, hr1_true⟩
  have hr1_le : r + 1 ≤ N := by omega
  have hex : ∃ u < N, (bfsStep N adj mat r).getD u false = true ∧
      adj.getD (u * N + v) false = true ∧ mat.getD (u * N + v) false = false := by
    have hstep := hr1_true
    rw [bfsStep_visR_succ adj mat r hv, hr_false, Bool.false_or, List.any_eq_true] at hstep
    rcases hstep with ⟨u, hu_mem, hc⟩; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    exact ⟨u, List.mem_range.mp hu_mem, hc.1.1, hc.1.2, hc.2⟩
  let u := Nat.find hex; have hs := Nat.find_spec hex
  have hu_lt : u < N := hs.1; have hu_vis : (bfsStep N adj mat r).getD u false = true := hs.2.1
  have hu_adj : adj.getD (u * N + v) false = true := hs.2.2.1
  have hu_mat : mat.getD (u * N + v) false = false := hs.2.2.2
  have hpred_u : (bfsStep N adj mat (r + 1)).getD (2 * N + (v * N + u)) false = true := by
    rw [bfsStep_predR_succ adj mat r hv hu_lt, hr_false]
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
      Bool.eq_false_iff, ne_eq, List.any_eq_true, List.mem_range]
    refine ⟨⟨⟨hu_vis, hu_adj⟩, Bool.eq_false_iff.mp hu_mat⟩, fun ⟨u', hlt, hc⟩ ↦
      Nat.find_min hex hlt ⟨hlt.trans hu_lt, hc.1.1, hc.1.2, Bool.eq_false_iff.mpr hc.2⟩⟩
  have hpred_run : (bfsRun N adj mat).getD (2 * N + (v * N + u)) false = true := by
    rw [bfsRun_eq_bfsStep, bfsStep_predR_stable adj mat hr1_le hv hu_lt hr1_true, hpred_u]
  have huniq : ∀ u' < N,
      (bfsRun N adj mat).getD (2 * N + (v * N + u')) false = true → u' = u := by
    intro u' hu'_lt hpred_u'
    rw [bfsRun_eq_bfsStep, bfsStep_predR_stable adj mat hr1_le hv hu'_lt hr1_true,
      bfsStep_predR_succ adj mat r hv hu'_lt, hr_false] at hpred_u'
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hpred_u'
    have hle1 : u ≤ u' := Nat.find_min' hex ⟨hu'_lt, hpred_u'.1.1.1, hpred_u'.1.1.2, hpred_u'.1.2⟩
    by_contra hne; have hnone := hpred_u'.2
    rw [Bool.eq_false_iff, ne_eq, List.any_eq_true] at hnone
    refine hnone ⟨u, List.mem_range.mpr (Nat.lt_of_le_of_ne hle1 (Ne.symm hne)), ?_⟩
    rw [hu_vis, hu_adj, hu_mat]; rfl
  exact ⟨u, hu_lt, hpred_run, huniq, hu_adj, hu_mat, r, by omega, hu_vis⟩

/-- Following the predecessor `u` of `v` back along a matching edge `(u, w)` strictly decreases
`bfsRankR`. -/
lemma bfsRun_predR_rank_descent {N v u w : ℕ} (adj mat : List Bool)
    (hVal : isValidBipMatch N adj mat = true) (hv : v < N) (hu : u < N) (hw : w < N)
    (hvis : (bfsRun N adj mat).getD (N + v) false = true)
    (hpred : (bfsRun N adj mat).getD (2 * N + (v * N + u)) false = true)
    (hmat : mat.getD (u * N + w) false = true) :
    (bfsRun N adj mat).getD (N + w) false = true ∧ bfsRankR N adj mat w < bfsRankR N adj mat v := by
  classical
  rcases bfsRun_predR_spec adj mat hv hvis with ⟨u₀, _, _, huniq, _, _, k₀, hk₀_lt, hk₀_vis⟩
  obtain rfl : u = u₀ := huniq u hu hpred
  have hleN_v := (bfsRankR_spec adj mat hv hvis).2.1
  have hexL : ∃ k, (bfsStep N adj mat k).getD u false = true := ⟨k₀, hk₀_vis⟩
  have hle_k₀ : Nat.find hexL ≤ k₀ := Nat.find_le hk₀_vis
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_one_of_ne_zero
    (Nat.ne_of_gt (bfsStep_matched_pos adj mat hu hw hmat hexL))
  have hl_f : (bfsStep N adj mat l).getD u false = false :=
    Bool.eq_false_iff.mpr (Nat.find_min hexL (by omega))
  have hl1 : (bfsStep N adj mat (l + 1)).getD u false = true := by
    rw [← hl]; exact Nat.find_spec hexL
  rw [bfsStep_visL_succ adj mat l hu, hl_f, Bool.false_or, List.any_eq_true] at hl1
  rcases hl1 with ⟨w', hw'_mem, hc⟩; simp only [Bool.and_eq_true] at hc
  have hww' : w' = w := ((isValidBipMatch_eq_true_iff N adj mat).mp hVal).2.2.1
    u hu w' (List.mem_range.mp hw'_mem) w hw hc.2 hmat
  subst hww'; have hexW : ∃ k, (bfsStep N adj mat k).getD (N + w') false = true := ⟨l + 1, hc.1⟩
  have hrankW : bfsRankR N adj mat w' ≤ l + 1 := by
    dsimp only [bfsRankR]; split_ifs; exact Nat.find_le hc.1
  have hlt : bfsRankR N adj mat w' < bfsRankR N adj mat v := by omega
  rw [bfsRun_eq_bfsStep]
  exact ⟨bfsStep_visR_mono adj mat (by omega : l + 1 ≤ N) hw hc.1, hlt⟩

private lemma bfsRun_closed {N : ℕ} (adj mat : List Bool)
    (h0 : ∃ u < N, (bfsInit N mat).getD u false = true) :
    (∀ u < N, (bfsRun N adj mat).getD u false = true → ∀ v < N, adj.getD (u * N + v) false = true →
      mat.getD (u * N + v) false = false → (bfsRun N adj mat).getD (N + v) false = true) ∧
    (∀ v < N, (bfsRun N adj mat).getD (N + v) false = true → ∀ u < N,
      mat.getD (u * N + v) false = true → (bfsRun N adj mat).getD u false = true) := by
  classical
  let Lset : ℕ → Finset (Fin N) := fun k ↦
    Finset.univ.filter fun u : Fin N ↦ (bfsStep N adj mat k).getD u.1 false = true
  have hstep_closed : ∀ k, Lset (k + 1) = Lset k →
      (∀ u < N, (bfsStep N adj mat (k + 1)).getD u false = true → ∀ v < N,
        adj.getD (u * N + v) false = true → mat.getD (u * N + v) false = false →
        (bfsStep N adj mat (k + 1)).getD (N + v) false = true) ∧
      (∀ v < N, (bfsStep N adj mat (k + 1)).getD (N + v) false = true → ∀ u < N,
        mat.getD (u * N + v) false = true → (bfsStep N adj mat (k + 1)).getD u false = true) := by
    intro k hfix
    have hL : ∀ u < N, (bfsStep N adj mat (k + 1)).getD u false = true →
        (bfsStep N adj mat k).getD u false = true := fun u hu h1 ↦ by
      have hm : (⟨u, hu⟩ : Fin N) ∈ Lset (k + 1) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
      rw [hfix] at hm; exact (Finset.mem_filter.mp hm).2
    refine ⟨fun u hu h1 v hv ha hm ↦ ?_, fun v hv h1 u hu hm ↦ ?_⟩
    · rw [bfsStep_visR_succ adj mat k hv]; simp only [Bool.or_eq_true, List.any_eq_true,
        List.mem_range, Bool.and_eq_true, Bool.not_eq_true']
      exact Or.inr ⟨u, hu, ⟨hL u hu h1, ha⟩, hm⟩
    · rw [bfsStep_visL_succ adj mat k hu]; simp only [Bool.or_eq_true, List.any_eq_true,
        List.mem_range, Bool.and_eq_true]; exact Or.inr ⟨v, hv, h1, hm⟩
  have hstab : ∀ k d, Lset (k + 1) = Lset k →
      (∀ u < N, (bfsStep N adj mat (k + 1 + d)).getD u false =
        (bfsStep N adj mat (k + 1)).getD u false) ∧
      (∀ v < N, (bfsStep N adj mat (k + 1 + d)).getD (N + v) false =
        (bfsStep N adj mat (k + 1)).getD (N + v) false) := fun k d hfix ↦ by
    induction d with
    | zero => exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
    | succ d ih =>
      have hc := hstep_closed k hfix
      have hR : ∀ v < N, (bfsStep N adj mat (k + 1 + (d + 1))).getD (N + v) false =
          (bfsStep N adj mat (k + 1)).getD (N + v) false := fun v hv ↦ by
        rw [← Nat.add_assoc, bfsStep_visR_succ adj mat (k + 1 + d) hv, ih.2 v hv]
        cases hcur : (bfsStep N adj mat (k + 1)).getD (N + v) false
        · rw [Bool.false_or]; refine any_range_eq_false fun u hu ↦ Bool.eq_false_iff.mpr fun ht ↦ ?_
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at ht; rw [ih.1 u hu] at ht
          exact Bool.false_ne_true (hcur.symm.trans (hc.1 u hu ht.1.1 v hv ht.1.2 ht.2))
        · simp
      refine ⟨fun u hu ↦ ?_, hR⟩
      rw [← Nat.add_assoc, bfsStep_visL_succ adj mat (k + 1 + d) hu, ih.1 u hu]
      cases hcur : (bfsStep N adj mat (k + 1)).getD u false
      · rw [Bool.false_or]; refine any_range_eq_false fun v hv ↦ Bool.eq_false_iff.mpr fun ht ↦ ?_
        simp only [Bool.and_eq_true] at ht; rw [Nat.add_assoc, hR v hv] at ht
        exact Bool.false_ne_true (hcur.symm.trans (hc.2 v hv ht.1 u hu ht.2))
      · simp
  have hex_fix : ∃ k < N, Lset (k + 1) = Lset k := by
    by_contra hno; push Not at hno
    have hcard : ∀ k ≤ N, k + 1 ≤ (Lset k).card := fun k ↦ by
      induction k with
      | zero =>
        intro _; rcases h0 with ⟨u, hu, hut⟩
        exact Finset.card_pos.mpr ⟨⟨u, hu⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [bfsStep_zero]; exact hut⟩⟩
      | succ k ih =>
        intro hk; have hsub : Lset k ⊆ Lset (k + 1) := fun u hu ↦ by
          simp only [Lset, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
          exact bfsStep_visL_mono adj mat (Nat.le_succ k) u.2 hu
        have := Finset.card_lt_card (lt_of_le_of_ne hsub (Ne.symm (hno k (by omega))))
        have := ih (by omega); omega
    have := hcard N le_rfl; have := Finset.card_le_univ (Lset N); simp at this; omega
  rcases hex_fix with ⟨k, hk_lt, hfix⟩; have hc := hstep_closed k hfix
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (by omega : k + 1 ≤ N); have hst := hstab k d hfix
  have hrun : bfsRun N adj mat = bfsStep N adj mat (k + 1 + d) := by
    rw [bfsRun_eq_bfsStep, ← hd]
  refine ⟨fun u hu h1 v hv ha hm ↦ ?_, fun v hv h1 u hu hm ↦ ?_⟩
  · rw [hrun, hst.1 u hu] at h1; rw [hrun, hst.2 v hv]; exact hc.1 u hu h1 v hv ha hm
  · rw [hrun, hst.2 v hv] at h1; rw [hrun, hst.1 u hu]; exact hc.2 v hv h1 u hu hm

/-- A valid matching saturating every left vertex is automatically a perfect matching. -/
lemma isPerfectBipMatch_of_left_cov {N : ℕ} {adj mat : List Bool}
    (hVal : isValidBipMatch N adj mat = true)
    (hcov : ∀ u < N, ∃ v < N, mat.getD (u * N + v) false = true) :
    isPerfectBipMatch N mat = true := by
  classical
  have hval := (isValidBipMatch_eq_true_iff N adj mat).mp hVal
  let partner : Fin N → Fin N := fun u ↦
    ⟨Classical.choose (hcov u.1 u.2), (Classical.choose_spec (hcov u.1 u.2)).1⟩
  have hpartner : ∀ u : Fin N, mat.getD (u.1 * N + (partner u).1) false = true :=
    fun u ↦ (Classical.choose_spec (hcov u.1 u.2)).2
  have hinj : Function.Injective partner := fun u₁ u₂ heq ↦ by
    have hm1 := hpartner u₁; have hm2 := hpartner u₂; rw [heq] at hm1
    exact Fin.ext (hval.2.2.2 (partner u₂).1 (partner u₂).2 u₁.1 u₁.2 u₂.1 u₂.2 hm1 hm2)
  have hrcov : ∀ v < N, ∃ u < N, mat.getD (u * N + v) false = true := fun v hv ↦ by
    obtain ⟨u, hu⟩ := (Finite.injective_iff_bijective.mp hinj).2 ⟨v, hv⟩
    have hm := hpartner u; rw [hu] at hm; exact ⟨u.1, u.2, hm⟩
  exact (isPerfectBipMatch_eq_true_iff N mat).mpr ⟨hval.1, hval.2.2.1, hval.2.2.2, hcov, hrcov⟩

/-- Whenever `mat` is a valid non-perfect matching and alternating BFS finds no unmatched target,
`adj` admits no perfect matching `Fin N ≃ Fin N`. -/
lemma hall_obstruction_of_not_hasAugTarget {N : ℕ} (adj mat : List Bool)
    (hVal : isValidBipMatch N adj mat = true)
    (hNoAug : hasAugTarget N mat (bfsRun N adj mat) = false)
    (hNotPerf : isPerfectBipMatch N mat = false) :
    ¬ ∃ f : Fin N ≃ Fin N, ∀ u : Fin N, adj.getD (u.1 * N + (f u).1) false = true := by
  classical
  rintro ⟨f, hf⟩
  have hunm : ∃ u < N, ∀ v < N, mat.getD (u * N + v) false = false := by
    by_contra hall; push Not at hall
    rw [isPerfectBipMatch_of_left_cov hVal fun u hu ↦ by
      rcases hall u hu with ⟨v, hv, hn⟩; exact ⟨v, hv, Bool.eq_true_of_not_eq_false hn⟩] at hNotPerf
    exact Bool.false_ne_true hNotPerf.symm
  rcases hunm with ⟨u₀, hu₀_lt, hu₀_unm⟩
  have hval := (isValidBipMatch_eq_true_iff N adj mat).mp hVal
  have hu₀_init : (bfsInit N mat).getD u₀ false = true := by
    rw [bfsInit_visL mat hu₀_lt, any_range_eq_false fun v hv ↦ hu₀_unm v hv]; rfl
  have hclosed := bfsRun_closed adj mat ⟨u₀, hu₀_lt, hu₀_init⟩
  have hu₀_vis : (bfsRun N adj mat).getD u₀ false = true := by
    rw [bfsRun_eq_bfsStep]
    exact bfsStep_visL_mono adj mat (Nat.zero_le N) hu₀_lt (by rwa [bfsStep_zero])
  let S := Finset.univ.filter fun u : Fin N ↦ (bfsRun N adj mat).getD u.1 false = true
  let T := Finset.univ.filter fun v : Fin N ↦ (bfsRun N adj mat).getD (N + v.1) false = true
  have hS_to_T : ∀ u ∈ S, f u ∈ T := fun u huS ↦ by
    simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at huS ⊢
    by_cases hmat : mat.getD (u.1 * N + (f u).1) false = true
    · have hexL : ∃ k, (bfsStep N adj mat k).getD u.1 false = true :=
        ⟨N, (bfsRun_eq_bfsStep N adj mat) ▸ huS⟩
      obtain ⟨l, hl⟩ := Nat.exists_eq_add_one_of_ne_zero
        (Nat.ne_of_gt (bfsStep_matched_pos adj mat u.2 (f u).2 hmat hexL))
      have hl_f : (bfsStep N adj mat l).getD u.1 false = false :=
        Bool.eq_false_iff.mpr (Nat.find_min hexL (by omega))
      have hl1 : (bfsStep N adj mat (l + 1)).getD u.1 false = true := by
        rw [← hl]; exact Nat.find_spec hexL
      rw [bfsStep_visL_succ adj mat l u.2, hl_f, Bool.false_or, List.any_eq_true] at hl1
      rcases hl1 with ⟨v', hv'_mem, hv'_cond⟩; simp only [Bool.and_eq_true] at hv'_cond
      obtain rfl : v' = (f u).1 := hval.2.2.1 u.1 u.2 v' (List.mem_range.mp hv'_mem)
        (f u).1 (f u).2 hv'_cond.2 hmat
      have hle_N : Nat.find hexL ≤ N := Nat.find_le ((bfsRun_eq_bfsStep N adj mat) ▸ huS)
      rw [bfsRun_eq_bfsStep]
      exact bfsStep_visR_mono adj mat (by omega : l + 1 ≤ N) (f u).2 hv'_cond.1
    · exact hclosed.1 u.1 u.2 huS (f u).1 (f u).2 (hf u) (Bool.eq_false_of_not_eq_true hmat)
  have hS_le_T := Finset.card_le_card_of_injOn f hS_to_T fun _ _ _ _ h ↦ f.injective h
  have hT_matched : ∀ v ∈ T, ∃ u : Fin N, u ∈ S ∧ u ≠ ⟨u₀, hu₀_lt⟩ ∧
      mat.getD (u.1 * N + v.1) false = true := fun v hvT ↦ by
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hvT
    have hex_u : ∃ u < N, mat.getD (u * N + v.1) false = true := by
      by_contra hno_u
      have htrue : hasAugTarget N mat (bfsRun N adj mat) = true := by
        rw [hasAugTarget_def, List.any_eq_true]
        refine ⟨v.1, List.mem_range.mpr v.2, (Bool.and_eq_true _ _).mpr ⟨hvT, ?_⟩⟩
        rw [any_range_eq_false fun u hu ↦ Bool.eq_false_iff.mpr fun hm ↦ hno_u ⟨u, hu, hm⟩]; rfl
      rw [hNoAug] at htrue; exact Bool.false_ne_true htrue
    rcases hex_u with ⟨u, hu_lt, hmu⟩
    have hne : (⟨u, hu_lt⟩ : Fin N) ≠ ⟨u₀, hu₀_lt⟩ := fun heq ↦ by
      have : u = u₀ := congrArg Fin.val heq; subst this
      rw [hu₀_unm v.1 v.2] at hmu; exact Bool.false_ne_true hmu
    exact ⟨⟨u, hu_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hclosed.2 v.1 v.2 hvT u hu_lt hmu⟩,
      hne, hmu⟩
  let g : Fin N → Fin N := fun v ↦ if h : v ∈ T then Classical.choose (hT_matched v h) else v
  have hg_maps : ∀ v ∈ T, g v ∈ S.erase ⟨u₀, hu₀_lt⟩ := fun v hvT ↦ by
    have hspec := Classical.choose_spec (hT_matched v hvT); have hvT' : v ∈ T := hvT
    simp only [g, hvT', ↓reduceDIte, Finset.mem_erase]; exact ⟨hspec.2.1, hspec.1⟩
  have hg_inj : Set.InjOn g T := fun v₁ hv₁ v₂ hv₂ heq ↦ by
    have hs1 := Classical.choose_spec (hT_matched v₁ hv₁)
    have hs2 := Classical.choose_spec (hT_matched v₂ hv₂)
    have hv₁' : v₁ ∈ T := hv₁; have hv₂' : v₂ ∈ T := hv₂
    simp only [g, hv₁', hv₂', ↓reduceDIte] at heq
    have hm2 : mat.getD ((Classical.choose (hT_matched v₁ hv₁)).1 * N + v₂.1) false = true := by
      rw [heq]; exact hs2.2.2
    exact Fin.ext (hval.2.2.1 _ (Classical.choose (hT_matched v₁ hv₁)).2 v₁.1 v₁.2 v₂.1 v₂.2
      hs1.2.2 hm2)
  have hT_le := Finset.card_le_card_of_injOn g hg_maps hg_inj
  have herase_lt : (S.erase ⟨u₀, hu₀_lt⟩).card < S.card := Finset.card_erase_lt_of_mem
    (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨u₀, hu₀_lt⟩ : Fin N), hu₀_vis⟩ :
      (⟨u₀, hu₀_lt⟩ : Fin N) ∈ S)
  omega

end AlternatingBFS

end Papers.arxiv_1704_08136
