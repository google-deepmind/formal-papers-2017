module

public import Papers.arxiv_1704_08136.BipartiteMatchingBFS
public import Papers.arxiv_1704_08136.BipartiteMatchingComplexity

/-!
# Polynomial-Time Unit-Capacity Bipartite Matching Correctness and Witnesses

Full correctness, matching validity, cardinality-augmentation invariants, Hall-obstruction
completeness (`bipHasPerfectMatch_eq_true_iff`), and `N = 2` positive/negative execution witnesses
for the polynomial-time unit-capacity bipartite matching solver defined in
`Papers.arxiv_1704_08136.BipartiteMatchingDefs`.

## Main declarations

- `Papers.arxiv_1704_08136.bipMaxMatch_length`: output length invariant `(N * N)`.
- `Papers.arxiv_1704_08136.isValidBipMatch_bipMaxMatch`: validity of the matching computed by
  `bipMaxMatch`.
- `Papers.arxiv_1704_08136.bipHasPerfectMatch_eq_true_iff`: equivalence between
  `bipHasPerfectMatch N adj = true` and the existence of a bijection `Fin N ≃ Fin N` inside `adj`.
- `Papers.arxiv_1704_08136.bipHasPerfectMatch_two_identity`,
  `Papers.arxiv_1704_08136.bipHasPerfectMatch_two_rankOne`: concrete `N = 2` positive and
  negative witnesses.

## Source correspondence

Supports Section 4 of `arXiv:1704.08136v1` (*Sudoku Rectangle Completion* by Mohammad Mahdian and
Ebadollah S. Mahmoodian), providing the unit-capacity bipartite matching subroutine on
`Turing.FinTM2`.
-/

@[expose] public section

namespace Papers.arxiv_1704_08136

open Computability

section Correctness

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

private lemma length_filter_lt (n k : ℕ) (hkn : k ≤ n) :
    ((List.range n).filter (fun i ↦ decide (i < k))).length = k := by
  induction n with
  | zero => simp [show k = 0 by omega]
  | succ n ih =>
    by_cases h : k ≤ n
    · simp only [List.range_succ, List.filter_append, List.length_append, List.filter_cons,
        List.filter_nil, show decide (n < k) = false by simp; omega]; simpa using ih h
    · obtain rfl : k = n + 1 := by omega
      rw [List.filter_eq_self.mpr fun i hi ↦ by simp only [List.mem_range] at hi; simp [hi],
        List.length_range]

private lemma any_range_eq_false {N : ℕ} {f : ℕ → Bool} (h : ∀ i < N, f i = false) :
    (List.range N).any f = false :=
  Bool.eq_false_iff.mpr fun ht ↦ by
    rcases List.any_eq_true.mp ht with ⟨i, hi, hfi⟩
    rw [h i (List.mem_range.mp hi)] at hfi; exact Bool.false_ne_true hfi

private lemma mat_ext_getD {N : ℕ} {m₁ m₂ : List Bool} (hl₁ : m₁.length = N * N)
    (hl₂ : m₂.length = N * N) (h : ∀ a < N, ∀ b < N, m₁.getD (a * N + b) false =
      m₂.getD (a * N + b) false) : m₁ = m₂ := by
  refine List.ext_getElem (hl₁.trans hl₂.symm) fun i hi _ ↦ ?_; rw [hl₁] at hi
  by_cases hN0 : N = 0
  · subst hN0; simp at hi
  · have hget := h (i / N) (Nat.div_lt_of_lt_mul (by rwa [mul_comm]))
      (i % N) (Nat.mod_lt i (Nat.pos_of_ne_zero hN0))
    rw [show (i / N) * N + i % N = i by rw [mul_comm]; exact Nat.div_add_mod i N,
      List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (hl₁ ▸ hi), List.getElem?_eq_getElem (hl₂ ▸ hi)] at hget; exact hget

private noncomputable def matchCard (N : ℕ) (mat : List Bool) : ℕ := by
  classical exact (Finset.univ.filter fun u : Fin N ↦
    ∃ v < N, mat.getD (u.1 * N + v) false = true).card

private lemma matchCard_le (N : ℕ) (mat : List Bool) : matchCard N mat ≤ N := by
  classical
  simpa [matchCard] using Finset.card_le_univ
    (Finset.univ.filter fun u : Fin N ↦ ∃ v < N, mat.getD (u.1 * N + v) false = true)

private lemma isPerfectBipMatch_of_isValid_of_matchCard {N : ℕ} {adj mat : List Bool}
    (hVal : isValidBipMatch N adj mat = true) (hCard : matchCard N mat = N) :
    isPerfectBipMatch N mat = true := by
  classical
  let S := Finset.univ.filter fun u : Fin N ↦ ∃ v < N, mat.getD (u.1 * N + v) false = true
  have hS : S = Finset.univ := Finset.eq_univ_of_card S (by simpa [S, matchCard] using hCard)
  exact isPerfectBipMatch_of_left_cov hVal fun u hu ↦ by
    simpa [S] using (hS ▸ Finset.mem_univ (⟨u, hu⟩ : Fin N) : (⟨u, hu⟩ : Fin N) ∈ S)

private lemma hasAugTarget_spec {N : ℕ} (mat bfs : List Bool) (h : hasAugTarget N mat bfs = true) :
    findAugTarget N mat bfs < N ∧ bfs.getD (N + findAugTarget N mat bfs) false = true ∧
      ∀ u < N, mat.getD (u * N + findAugTarget N mat bfs) false = false := by
  classical
  let P : ℕ → Bool := fun v ↦
    bfs.getD (N + v) false && !((List.range N).any fun u ↦ mat.getD (u * N + v) false)
  have hex : ∃ v, v < N ∧ P v = true := by
    rw [hasAugTarget_def, List.any_eq_true] at h
    rcases h with ⟨v, hv_mem, hPv⟩; exact ⟨v, List.mem_range.mp hv_mem, hPv⟩
  let v₀ := Nat.find hex; have hv₀_spec := Nat.find_spec hex
  have hv₀_lt : v₀ < N := hv₀_spec.1
  have hv₀_P : P v₀ = true := hv₀_spec.2
  have hfind_eq : findAugTarget N mat bfs = v₀ := by
    rw [findAugTarget_def]
    have hfilt : (fun v ↦ !((List.range (v + 1)).any P)) = fun v ↦ decide (v < v₀) := by
      funext v; by_cases hv : v < v₀
      · rw [decide_eq_true hv, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.any_eq_true]
        rintro ⟨v', hv'_mem, hPv'⟩
        have hv'_lt : v' < v₀ := by have := List.mem_range.mp hv'_mem; omega
        exact Nat.find_min hex hv'_lt ⟨hv'_lt.trans hv₀_lt, hPv'⟩
      · rw [decide_eq_false hv, Bool.not_eq_false', List.any_eq_true]
        exact ⟨v₀, List.mem_range.mpr (by omega), hv₀_P⟩
    change ((List.range N).filter (fun v ↦ !((List.range (v + 1)).any P))).length = v₀
    rw [hfilt]; exact length_filter_lt N v₀ (by omega)
  rw [hfind_eq]; simp only [P, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    List.any_eq_true, List.mem_range] at hv₀_P
  exact ⟨hv₀_lt, hv₀_P.1, fun u hu ↦ Bool.eq_false_iff.mpr fun hm ↦ hv₀_P.2 ⟨u, hu, hm⟩⟩

private def augStepK (N : ℕ) (origMat bfs : List Bool) (v₀ k : ℕ) : List Bool :=
  iterUnary (fun p ↦ augmentStep p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.2)
    (fun p ↦ augmentInit p.1.1.1 p.2 p.1.1.2) (((N, origMat), bfs), v₀) k

private lemma extractAugMat_getD {N a b : ℕ} (augState : List Bool) (ha : a < N) (hb : b < N) :
    (extractAugMat N augState).getD (a * N + b) false = augState.getD (N + (a * N + b)) false := by
  rw [extractAugMat_def, getD_map_range (mul_add_lt_mul_self ha hb)]

private lemma augmentInit_curR {N v₀ w : ℕ} (origMat : List Bool) (hw : w < N) :
    (augmentInit N v₀ origMat).getD w false = decide (w = v₀) := by
  rw [augmentInit_def, getD_append_left (by simp [hw]), getD_map_range hw]

private lemma augmentInit_mat {N v₀ a b : ℕ} (origMat : List Bool) :
    (augmentInit N v₀ origMat).getD (N + (a * N + b)) false = origMat.getD (a * N + b) false := by
  rw [augmentInit_def, getD_append_right (by simp)]
  simp only [List.length_map, List.length_range, Nat.add_sub_cancel_left]

private lemma augmentStep_curR {N w : ℕ} (origMat bfs augState : List Bool) (hw : w < N) :
    (augmentStep N origMat bfs augState).getD w false = (List.range N).any fun v ↦
      (List.range N).any fun u ↦ augState.getD v false &&
        bfs.getD (2 * N + (v * N + u)) false && origMat.getD (u * N + w) false := by
  rw [augmentStep_def, getD_append_left (by simp [hw]), getD_map_range hw]

private lemma augmentStep_mat {N a b : ℕ} (origMat bfs augState : List Bool)
    (ha : a < N) (hb : b < N) :
    (augmentStep N origMat bfs augState).getD (N + (a * N + b)) false =
      ((augState.getD b false && bfs.getD (2 * N + (b * N + a)) false) ||
        (augState.getD (N + (a * N + b)) false && !((List.range N).any fun v ↦
          augState.getD v false && bfs.getD (2 * N + (v * N + a)) false))) := by
  rw [augmentStep_def, getD_append_right (by simp)]
  simp only [List.length_map, List.length_range, Nat.add_sub_cancel_left]
  rw [getD_map_range (mul_add_lt_mul_self ha hb), mul_add_div_eq hb, mul_add_mod_eq hb]

private lemma isValidBipMatch_replaceRow {N u₀ v : ℕ} {adj matK matK' : List Bool}
    (hValK : isValidBipMatch N adj matK = true) (hlen' : matK'.length = N * N)
    (hu₀ : u₀ < N) (hv : v < N) (hadj : adj.getD (u₀ * N + v) false = true)
    (hunm : ∀ a < N, matK.getD (a * N + v) false = false)
    (hrow_u₀ : ∀ b < N, matK'.getD (u₀ * N + b) false = decide (b = v))
    (hrow_ne : ∀ a < N, a ≠ u₀ → ∀ b < N,
      matK'.getD (a * N + b) false = matK.getD (a * N + b) false) :
    isValidBipMatch N adj matK' = true := by
  have hvalK := (isValidBipMatch_eq_true_iff N adj matK).mp hValK
  rw [isValidBipMatch_eq_true_iff]
  refine ⟨hlen', fun a ha b hb hm' ↦ ?_, fun a ha b₁ hb₁ b₂ hb₂ hm₁' hm₂' ↦ ?_,
    fun b hb a₁ ha₁ a₂ ha₂ hm₁' hm₂' ↦ ?_⟩
  · by_cases hau : a = u₀
    · subst hau; rw [hrow_u₀ b hb] at hm'; cases of_decide_eq_true hm'; exact hadj
    · rw [hrow_ne a ha hau b hb] at hm'; exact hvalK.2.1 a ha b hb hm'
  · by_cases hau : a = u₀
    · subst hau; rw [hrow_u₀ b₁ hb₁] at hm₁'; rw [hrow_u₀ b₂ hb₂] at hm₂'
      exact (of_decide_eq_true hm₁').trans (of_decide_eq_true hm₂').symm
    · rw [hrow_ne a ha hau b₁ hb₁] at hm₁'; rw [hrow_ne a ha hau b₂ hb₂] at hm₂'
      exact hvalK.2.2.1 a ha b₁ hb₁ b₂ hb₂ hm₁' hm₂'
  · by_cases ha₁u : a₁ = u₀ <;> by_cases ha₂u : a₂ = u₀
    · exact ha₁u.trans ha₂u.symm
    · subst ha₁u; rw [hrow_u₀ b hb] at hm₁'; obtain rfl : b = v := of_decide_eq_true hm₁'
      rw [hrow_ne a₂ ha₂ ha₂u b hb, hunm a₂ ha₂] at hm₂'; exact absurd hm₂' Bool.false_ne_true
    · subst ha₂u; rw [hrow_u₀ b hb] at hm₂'; obtain rfl : b = v := of_decide_eq_true hm₂'
      rw [hrow_ne a₁ ha₁ ha₁u b hb, hunm a₁ ha₁] at hm₁'; exact absurd hm₁' Bool.false_ne_true
    · rw [hrow_ne a₁ ha₁ ha₁u b hb] at hm₁'; rw [hrow_ne a₂ ha₂ ha₂u b hb] at hm₂'
      exact hvalK.2.2.2 b hb a₁ ha₁ a₂ ha₂ hm₁' hm₂'

private lemma augStepK_augment_spec {N : ℕ} (adj origMat : List Bool)
    (hVal : isValidBipMatch N adj origMat = true)
    (hAug : hasAugTarget N origMat (bfsRun N adj origMat) = true) :
    let v₀ := findAugTarget N origMat (bfsRun N adj origMat)
    let mat' := extractAugMat N (augStepK N origMat (bfsRun N adj origMat) v₀ N)
    mat'.length = N * N ∧ isValidBipMatch N adj mat' = true ∧
      matchCard N mat' = matchCard N origMat + 1 := by
  classical
  let bfs := bfsRun N adj origMat; let v₀ := findAugTarget N origMat bfs
  rcases hasAugTarget_spec origMat bfs hAug with ⟨hv₀_lt, hv₀_vis, hv₀_unm⟩
  have hval := (isValidBipMatch_eq_true_iff N adj origMat).mp hVal
  let Inv : ℕ → Prop := fun k ↦
    let st := augStepK N origMat bfs v₀ k; let matK := extractAugMat N st
    isValidBipMatch N adj matK = true ∧
      (((∀ v < N, st.getD v false = false) ∧ matchCard N matK = matchCard N origMat + 1) ∨
       (∃ v < N, (∀ w < N, st.getD w false = decide (w = v)) ∧ bfs.getD (N + v) false = true ∧
         bfsRankR N adj origMat v + k ≤ N ∧ matchCard N matK = matchCard N origMat ∧
         (∀ u < N, matK.getD (u * N + v) false = false) ∧
         (∀ a < N, ∀ w < N, origMat.getD (a * N + w) false = true →
           bfsRankR N adj origMat w < bfsRankR N adj origMat v →
             ∀ b < N, matK.getD (a * N + b) false = origMat.getD (a * N + b) false) ∧
         (∀ a < N, (∀ w < N, origMat.getD (a * N + w) false = false) →
           ∀ b < N, matK.getD (a * N + b) false = origMat.getD (a * N + b) false)))
  have hInv : ∀ k, k ≤ N → Inv k := fun k ↦ by
    induction k with
    | zero =>
      intro _
      have hst0 : augStepK N origMat bfs v₀ 0 = augmentInit N v₀ origMat := iterUnary_zero _ _ _
      have hmat0 : ∀ a < N, ∀ b < N, (extractAugMat N (augStepK N origMat bfs v₀ 0)).getD
          (a * N + b) false = origMat.getD (a * N + b) false := fun a ha b hb ↦ by
        rw [extractAugMat_getD _ ha hb, hst0, augmentInit_mat]
      have hmeq := mat_ext_getD (length_extractAugMat N _) hval.1 hmat0
      refine ⟨by rw [hmeq]; exact hVal, Or.inr ⟨v₀, hv₀_lt,
        fun w hw ↦ by rw [hst0]; exact augmentInit_curR origMat hw, hv₀_vis,
        (bfsRankR_spec adj origMat hv₀_lt hv₀_vis).2.1, by rw [hmeq],
        fun u hu ↦ by rw [hmat0 u hu v₀ hv₀_lt]; exact hv₀_unm u hu,
        fun a ha _ _ _ _ b hb ↦ hmat0 a ha b hb, fun a ha _ b hb ↦ hmat0 a ha b hb⟩⟩
    | succ k ih =>
      intro hkN; rcases ih (by omega) with ⟨hValK, ⟨hcur0, hcardK⟩ | hAct⟩
      · let st := augStepK N origMat bfs v₀ k; let st' := augStepK N origMat bfs v₀ (k + 1)
        have hst'_eq : st' = augmentStep N origMat bfs st := iterUnary_succ _ _ _ _
        have hcur' : ∀ w < N, st'.getD w false = false := fun w hw ↦ by
          rw [hst'_eq, augmentStep_curR origMat bfs st hw]
          exact any_range_eq_false fun v hv ↦ any_range_eq_false fun u _ ↦ by
            rw [hcur0 v hv, Bool.false_and, Bool.false_and]
        have hmat' : ∀ a < N, ∀ b < N, (extractAugMat N st').getD (a * N + b) false =
            (extractAugMat N st).getD (a * N + b) false := fun a ha b hb ↦ by
          rw [extractAugMat_getD st' ha hb, extractAugMat_getD st ha hb, hst'_eq,
            augmentStep_mat origMat bfs st ha hb, hcur0 b hb, Bool.false_and, Bool.false_or,
            any_range_eq_false fun v hv ↦ by rw [hcur0 v hv, Bool.false_and],
            Bool.not_false, Bool.and_true]
        have hmeq := mat_ext_getD (length_extractAugMat N st') (length_extractAugMat N st) hmat'
        exact ⟨by rw [hmeq]; exact hValK, Or.inl ⟨hcur', by rw [hmeq]; exact hcardK⟩⟩
      · rcases hAct with ⟨v, hv_lt, hcur, hvis, hrank_le, hcardK, hv_unm, hagree_m, hagree_u⟩
        let st := augStepK N origMat bfs v₀ k; let st' := augStepK N origMat bfs v₀ (k + 1)
        let matK := extractAugMat N st; let matK' := extractAugMat N st'
        have hst'_eq : st' = augmentStep N origMat bfs st := iterUnary_succ _ _ _ _
        rcases bfsRun_predR_spec adj origMat hv_lt hvis with
          ⟨u₀, hu₀_lt, hpred_u₀, huniq_u₀, hadj_u₀, _, _⟩
        have hvalK := (isValidBipMatch_eq_true_iff N adj matK).mp hValK
        have hmat'_row_u₀ : ∀ b < N, matK'.getD (u₀ * N + b) false = decide (b = v) := fun b hb ↦ by
          rw [extractAugMat_getD st' hu₀_lt hb, hst'_eq, augmentStep_mat origMat bfs st hu₀_lt hb]
          have hrem : ((List.range N).any fun v' ↦ st.getD v' false &&
              bfs.getD (2 * N + (v' * N + u₀)) false) = true := List.any_eq_true.mpr
            ⟨v, List.mem_range.mpr hv_lt,
              (Bool.and_eq_true _ _).mpr ⟨by rw [hcur v hv_lt]; simp, hpred_u₀⟩⟩
          rw [hrem, Bool.not_true, Bool.and_false, Bool.or_false, hcur b hb]
          by_cases hbv : b = v
          · subst hbv; have hpb : bfs.getD (2 * N + (b * N + u₀)) false = true := hpred_u₀
            simp only [decide_true, Bool.true_and]; exact hpb
          · simp [hbv]
        have hmat'_row_ne : ∀ a < N, a ≠ u₀ → ∀ b < N,
            matK'.getD (a * N + b) false = matK.getD (a * N + b) false := fun a ha hane b hb ↦ by
          rw [extractAugMat_getD st' ha hb, extractAugMat_getD st ha hb, hst'_eq,
            augmentStep_mat origMat bfs st ha hb]
          have h1 : (st.getD b false && bfs.getD (2 * N + (b * N + a)) false) = false :=
            Bool.eq_false_iff.mpr fun h ↦ by
              rcases (Bool.and_eq_true _ _).mp h with ⟨hcb, hp⟩; rw [hcur b hb] at hcb
              have hbv : b = v := of_decide_eq_true hcb; subst hbv; exact hane (huniq_u₀ a ha hp)
          have h2 : ((List.range N).any fun v' ↦
              st.getD v' false && bfs.getD (2 * N + (v' * N + a)) false) = false :=
            any_range_eq_false fun v' hv' ↦ Bool.eq_false_iff.mpr fun hc ↦ by
              rcases (Bool.and_eq_true _ _).mp hc with ⟨hcv, hp⟩; rw [hcur v' hv'] at hcv
              have hv'v : v' = v := of_decide_eq_true hcv; subst hv'v; exact hane (huniq_u₀ a ha hp)
          rw [h1, h2, Bool.false_or, Bool.not_false, Bool.and_true]
        have hcur'_iff : ∀ w < N,
            st'.getD w false = true ↔ origMat.getD (u₀ * N + w) false = true := fun w hw ↦ by
          rw [hst'_eq, augmentStep_curR origMat bfs st hw, List.any_eq_true]; constructor
          · rintro ⟨v', hvm, hin⟩; rcases List.any_eq_true.mp hin with ⟨u', hum, hc⟩
            simp only [Bool.and_eq_true] at hc; rw [hcur v' (List.mem_range.mp hvm)] at hc
            have hv'v : v' = v := of_decide_eq_true hc.1.1; subst hv'v
            have hu'u : u' = u₀ := huniq_u₀ u' (List.mem_range.mp hum) hc.1.2
            subst hu'u; exact hc.2
          · intro hm; refine ⟨v, List.mem_range.mpr hv_lt, List.any_eq_true.mpr ⟨u₀,
              List.mem_range.mpr hu₀_lt, ?_⟩⟩
            simp only [Bool.and_eq_true]; exact ⟨⟨by rw [hcur v hv_lt]; simp, hpred_u₀⟩, hm⟩
        have hValK' := isValidBipMatch_replaceRow hValK (length_extractAugMat N st') hu₀_lt hv_lt
          hadj_u₀ hv_unm hmat'_row_u₀ hmat'_row_ne
        by_cases hu₀_matched : ∃ w < N, origMat.getD (u₀ * N + w) false = true
        · rcases hu₀_matched with ⟨v₁, hv₁_lt, hv₁_orig⟩
          have hv₁_uniq : ∀ w < N, origMat.getD (u₀ * N + w) false = true → w = v₁ :=
            fun w hw hm ↦ hval.2.2.1 u₀ hu₀_lt w hw v₁ hv₁_lt hm hv₁_orig
          rcases bfsRun_predR_rank_descent adj origMat hVal hv_lt hu₀_lt hv₁_lt hvis hpred_u₀
            hv₁_orig with ⟨hv₁_vis, hv₁_rank⟩
          have hv₁_ne_v : v₁ ≠ v := fun h ↦ by rw [h] at hv₁_rank; exact Nat.lt_irrefl _ hv₁_rank
          have hu₀_matK := hagree_m u₀ hu₀_lt v₁ hv₁_lt hv₁_orig hv₁_rank
          have hcardK' : matchCard N matK' = matchCard N origMat := by
            have hs : (Finset.univ.filter fun u : Fin N ↦ ∃ b < N,
                matK'.getD (u.1 * N + b) false = true) = (Finset.univ.filter fun u : Fin N ↦
                  ∃ b < N, matK.getD (u.1 * N + b) false = true) := by
              ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases hu : u.1 = u₀
              · exact ⟨fun _ ↦ ⟨v₁, hv₁_lt, by rw [hu, hu₀_matK v₁ hv₁_lt]; exact hv₁_orig⟩,
                  fun _ ↦ ⟨v, hv_lt, by rw [hu, hmat'_row_u₀ v hv_lt]; simp⟩⟩
              · exact ⟨fun ⟨b, hb, hm⟩ ↦ ⟨b, hb, by rwa [← hmat'_row_ne u.1 u.2 hu b hb]⟩,
                  fun ⟨b, hb, hm⟩ ↦ ⟨b, hb, by rwa [hmat'_row_ne u.1 u.2 hu b hb]⟩⟩
            exact (congrArg Finset.card hs).trans hcardK
          refine ⟨hValK', Or.inr ⟨v₁, hv₁_lt, fun w hw ↦ ?_, hv₁_vis, by omega, hcardK',
            fun u hu ↦ ?_, fun a ha w hw hmw hrankw b hb ↦ ?_, fun a ha hno b hb ↦ ?_⟩⟩
          · by_cases hwv : w = v₁
            · rw [decide_eq_true hwv, (hcur'_iff w hw).mpr (hwv ▸ hv₁_orig)]
            · rw [decide_eq_false hwv, Bool.eq_false_iff]
              exact fun hm ↦ hwv (hv₁_uniq w hw ((hcur'_iff w hw).mp hm))
          · by_cases huu : u = u₀
            · subst huu; rw [hmat'_row_u₀ v₁ hv₁_lt]; exact decide_eq_false hv₁_ne_v
            · rw [hmat'_row_ne u hu huu v₁ hv₁_lt]; by_contra hne
              have hmK := Bool.eq_true_of_not_eq_false hne
              have hmK_u₀ : matK.getD (u₀ * N + v₁) false = true := by
                rw [hu₀_matK v₁ hv₁_lt]; exact hv₁_orig
              exact huu (hvalK.2.2.2 v₁ hv₁_lt u hu u₀ hu₀_lt hmK hmK_u₀)
          · have hau : a ≠ u₀ := fun h ↦ by
              subst h; rw [hv₁_uniq w hw hmw] at hrankw; exact Nat.lt_irrefl _ hrankw
            rw [hmat'_row_ne a ha hau b hb]
            exact hagree_m a ha w hw hmw (hrankw.trans hv₁_rank) b hb
          · have hau : a ≠ u₀ := fun h ↦ by
              subst h; rw [hno v₁ hv₁_lt] at hv₁_orig; exact Bool.false_ne_true hv₁_orig
            rw [hmat'_row_ne a ha hau b hb]; exact hagree_u a ha hno b hb
        · push Not at hu₀_matched
          have hu₀_unm_orig : ∀ w < N, origMat.getD (u₀ * N + w) false = false :=
            fun w hw ↦ Bool.eq_false_of_not_eq_true (hu₀_matched w hw)
          have hu₀_matK : ∀ b < N, matK.getD (u₀ * N + b) false = false := fun b hb ↦ by
            rw [hagree_u u₀ hu₀_lt hu₀_unm_orig b hb]; exact hu₀_unm_orig b hb
          have hcur' : ∀ w < N, st'.getD w false = false := fun w hw ↦
            Bool.eq_false_iff.mpr fun hwt ↦ by
              have hm := (hcur'_iff w hw).mp hwt; rw [hu₀_unm_orig w hw] at hm
              exact Bool.false_ne_true hm
          have hcardK' : matchCard N matK' = matchCard N origMat + 1 := by
            let SK := Finset.univ.filter fun u : Fin N ↦
              ∃ b < N, matK.getD (u.1 * N + b) false = true
            have hu₀_not : (⟨u₀, hu₀_lt⟩ : Fin N) ∉ SK := fun hm ↦ by
              rcases (Finset.mem_filter.mp hm).2 with ⟨b, hb, h⟩
              rw [hu₀_matK b hb] at h; exact Bool.false_ne_true h
            have hs : (Finset.univ.filter fun u : Fin N ↦ ∃ b < N,
                matK'.getD (u.1 * N + b) false = true) = insert ⟨u₀, hu₀_lt⟩ SK := by
              ext u; simp only [SK, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases hu : u.1 = u₀
              · exact ⟨fun _ ↦ Or.inl (Fin.ext hu),
                  fun _ ↦ ⟨v, hv_lt, by rw [hu, hmat'_row_u₀ v hv_lt]; simp⟩⟩
              · exact ⟨fun ⟨b, hb, hm⟩ ↦ Or.inr ⟨b, hb, by rwa [← hmat'_row_ne u.1 u.2 hu b hb]⟩,
                  fun h ↦ h.elim (fun heq ↦ absurd (congrArg Fin.val heq) hu)
                    fun ⟨b, hb, hm⟩ ↦ ⟨b, hb, by rwa [hmat'_row_ne u.1 u.2 hu b hb]⟩⟩
            change (Finset.univ.filter fun u : Fin N ↦
              ∃ b < N, matK'.getD (u.1 * N + b) false = true).card = matchCard N origMat + 1
            rw [hs, Finset.card_insert_of_notMem hu₀_not]; exact congrArg (· + 1) hcardK
          exact ⟨hValK', Or.inl ⟨hcur', hcardK'⟩⟩
  rcases hInv N le_rfl with ⟨hValN, hDone | hAct⟩
  · exact ⟨length_extractAugMat _ _, hValN, hDone.2⟩
  · rcases hAct with ⟨v, hv_lt, _, hvis, hrank_le, _⟩
    have hpos := (bfsRankR_spec adj origMat hv_lt hvis).1; omega

private def bipIter (N : ℕ) (adj : List Bool) (k : ℕ) : List Bool :=
  iterUnary (fun p ↦ bipAugmentOnce p.1.1.1 p.1.1.2 p.2)
    (fun p ↦ List.replicate (p.1 * p.1) false) (N, adj) k

/-- `bipMaxMatch N adj` always produces a Boolean list of length `N * N`. -/
theorem bipMaxMatch_length (N : ℕ) (adj : List Bool) : (bipMaxMatch N adj).length = N * N := by
  have hlen : ∀ k, (bipIter N adj k).length = N * N := fun k ↦ by
    induction k with
    | zero => simp [bipIter, iterUnary_zero]
    | succ k ih =>
      dsimp only [bipIter]; rw [iterUnary_succ, bipAugmentOnce_def]; dsimp only
      split_ifs <;> [exact length_extractAugMat _ _; exact ih]
  rw [bipMaxMatch_def]; exact hlen N

private lemma bipIter_isValid (N : ℕ) (adj : List Bool) (k : ℕ) :
    isValidBipMatch N adj (bipIter N adj k) = true := by
  induction k with
  | zero =>
    rw [isValidBipMatch_eq_true_iff]; refine ⟨by simp [bipIter, iterUnary_zero],
      fun _ _ _ _ hm ↦ by simp [bipIter, iterUnary_zero] at hm,
      fun _ _ _ _ _ _ hm _ ↦ by simp [bipIter, iterUnary_zero] at hm,
      fun _ _ _ _ _ _ hm _ ↦ by simp [bipIter, iterUnary_zero] at hm⟩
  | succ k ih =>
    dsimp only [bipIter]; rw [iterUnary_succ, bipAugmentOnce_def]; dsimp only
    split_ifs with haug
    · exact (augStepK_augment_spec adj (bipIter N adj k) ih haug).2.1
    · exact ih

/-- The output of `bipMaxMatch N adj` is always a valid matching in `adj`. -/
theorem isValidBipMatch_bipMaxMatch (N : ℕ) (adj : List Bool) :
    isValidBipMatch N adj (bipMaxMatch N adj) = true := by
  rw [bipMaxMatch_def]; exact bipIter_isValid N adj N

private lemma bipAugmentOnce_of_isPerfect {N : ℕ} {adj mat : List Bool}
    (hVal : isValidBipMatch N adj mat = true) (hPerf : isPerfectBipMatch N mat = true) :
    isPerfectBipMatch N (bipAugmentOnce N adj mat) = true := by
  rw [bipAugmentOnce_def]; dsimp only; split_ifs with haug
  · have hcardN : matchCard N mat = N := by
      classical
      have hall : (Finset.univ.filter fun u : Fin N ↦
          ∃ v < N, mat.getD (u.1 * N + v) false = true) = Finset.univ :=
        Finset.eq_univ_iff_forall.mpr fun u ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ u, ((isPerfectBipMatch_eq_true_iff N mat).mp hPerf).2.2.2.1 u.1 u.2⟩
      dsimp only [matchCard]; rw [hall]; simp
    have hleN := matchCard_le N (extractAugMat N (augStepK N mat (bfsRun N adj mat)
      (findAugTarget N mat (bfsRun N adj mat)) N))
    have hgt := (augStepK_augment_spec adj mat hVal haug).2.2
    change matchCard N (extractAugMat N (augStepK N mat (bfsRun N adj mat)
      (findAugTarget N mat (bfsRun N adj mat)) N)) = matchCard N mat + 1 at hgt; omega
  · exact hPerf

/-- `bipHasPerfectMatch N adj = true` if and only if the `N × N` bipartite graph encoded by
`adj` contains a perfect matching `f : Fin N ≃ Fin N`. -/
theorem bipHasPerfectMatch_eq_true_iff (N : ℕ) (adj : List Bool) :
    bipHasPerfectMatch N adj = true ↔
      ∃ f : Fin N ≃ Fin N, ∀ u : Fin N, adj.getD (u.1 * N + (f u).1) false = true := by
  constructor
  · exact fun hPerf ↦ ⟨bipMatchEquiv N (bipMaxMatch N adj) hPerf,
      bipMatchEquiv_adj N adj (bipMaxMatch N adj) (isValidBipMatch_bipMaxMatch N adj) hPerf⟩
  · intro hf
    have hprog : ∀ k ≤ N,
        isPerfectBipMatch N (bipIter N adj k) = true ∨ k ≤ matchCard N (bipIter N adj k) := by
      intro k; induction k with
      | zero => intro _; exact Or.inr (Nat.zero_le _)
      | succ k ih =>
        intro hkN; have hstep : bipIter N adj (k + 1) = bipAugmentOnce N adj (bipIter N adj k) :=
          iterUnary_succ _ _ _ _
        rw [hstep]; rcases ih (by omega) with hperf | _
        · exact Or.inl (bipAugmentOnce_of_isPerfect (bipIter_isValid N adj k) hperf)
        · have hvalK := bipIter_isValid N adj k
          cases hperfK : isPerfectBipMatch N (bipIter N adj k)
          · have haug :
                hasAugTarget N (bipIter N adj k) (bfsRun N adj (bipIter N adj k)) = true := by
              by_contra hno; exact absurd hf (hall_obstruction_of_not_hasAugTarget adj
                (bipIter N adj k) hvalK (Bool.eq_false_of_not_eq_true hno) hperfK)
            right; have hstep2 : bipAugmentOnce N adj (bipIter N adj k) = extractAugMat N
                (augStepK N (bipIter N adj k) (bfsRun N adj (bipIter N adj k))
                  (findAugTarget N (bipIter N adj k) (bfsRun N adj (bipIter N adj k))) N) := by
              rw [bipAugmentOnce_def]; dsimp only; rw [haug]; simp only [↓reduceIte]; rfl
            rw [hstep2, (augStepK_augment_spec adj (bipIter N adj k) hvalK haug).2.2]; omega
          · exact Or.inl (bipAugmentOnce_of_isPerfect hvalK hperfK)
    rcases hprog N le_rfl with hperf | hcard
    · exact hperf
    · have hmax : bipMaxMatch N adj = bipIter N adj N := by rw [bipMaxMatch_def]; rfl
      have hle := matchCard_le N (bipIter N adj N)
      rw [bipHasPerfectMatch_def, hmax]
      exact isPerfectBipMatch_of_isValid_of_matchCard (isValidBipMatch_bipMaxMatch N adj) (by omega)

end Correctness

section Witnesses

/-- Positive `N = 2` witness: `bipHasPerfectMatch` accepts the `2 × 2` identity graph `I_2`. -/
theorem bipHasPerfectMatch_two_identity :
    bipHasPerfectMatch 2 [true, false, false, true] = true := by
  rw [bipHasPerfectMatch_eq_true_iff]; refine ⟨Equiv.refl (Fin 2), fun ⟨i, hi⟩ ↦ ?_⟩
  match i, hi with | 0, _ => rfl | 1, _ => rfl

/-- Negative `N = 2` witness: `bipHasPerfectMatch` rejects the `2 × 2` rank-1 obstruction where
both left vertices connect only to the first right vertex. -/
theorem bipHasPerfectMatch_two_rankOne :
    bipHasPerfectMatch 2 [true, false, true, false] = false :=
  Bool.eq_false_iff.mpr fun htrue ↦ by
    rcases (bipHasPerfectMatch_eq_true_iff 2 [true, false, true, false]).mp htrue with ⟨f, hf⟩
    have h0 : f 0 = 0 := by
      match h : f 0 with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => have ha := hf 0; rw [h] at ha; simp at ha
    have h1 : f 1 = 0 := by
      match h : f 1 with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => have ha := hf 1; rw [h] at ha; simp at ha
    exact absurd (f.injective (h0.trans h1.symm)) (by decide)

end Witnesses

end Papers.arxiv_1704_08136
