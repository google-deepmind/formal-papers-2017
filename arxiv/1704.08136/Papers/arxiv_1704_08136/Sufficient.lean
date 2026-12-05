module

public import Papers.arxiv_1704_08136.StageTwoCompletion

import TauCeti.Combinatorics.Graph.Matching.Hall

/-!
# Sufficient Conditions for Sudoku Rectangle Completion

Formalization of Stage 1 assignment existence (via capacitated Hall matching,
`Graph.IsBipartition.exists_isCapacitatedMatching_saturating_iff`), combined two-stage row-block
extension, and the three sufficient conditions for completing an `m × n` (`n = k²`) Sudoku
rectangle to a Sudoku square from Sections 1 and 2 of Mohammad Mahdian and Ebadollah S. Mahmoodian,
*Sudoku Rectangle Completion* (`arXiv:1704.08136v1`).

## Main declarations

- `Papers.arxiv_1704_08136.exists_isRowBlockAssignment`,
  `Papers.arxiv_1704_08136.exists_isPartialSudokuRectangle_succ_block`: Stage 1 existence via
  capacitated Hall matching and combined two-stage row-block extension.
- `Papers.arxiv_1704_08136.isSudokuCompletable_of_isPartialSudokuRectangle_mul`: iterated
  row-block completion for full-block `(l * k, k², k²)`-Sudoku rectangles.
- `Papers.arxiv_1704_08136.isSudokuCompletable_of_sub_le`: Theorem A, completability when
  `k² - k ≤ m < k²`.
- `Papers.arxiv_1704_08136.isSudokuCompletable_of_eq_mul`: Theorem 1, completability when
  `m = l * k` with `l < k`.
- `Papers.arxiv_1704_08136.isSudokuCompletable_of_mul_add_le`: Theorem 2, completability when
  `m = l * k + r` with `l < k`, `r < k`, and `l * k ≤ (k - r) * (k - l)`.

## Source correspondence

Corresponds to Section 1 (Theorem A) and Section 2 of `main.tex` (`arXiv:1704.08136v1`):
- Theorem A: `Papers.arxiv_1704_08136.isSudokuCompletable_of_sub_le`.
- Theorem 1: `Papers.arxiv_1704_08136.isSudokuCompletable_of_eq_mul`.
- Theorem 2: `Papers.arxiv_1704_08136.isSudokuCompletable_of_mul_add_le`.
-/

@[expose] public section

namespace Papers.arxiv_1704_08136

open Matrix

section StageOneMatching

private def stageOneAvailBlock {k : ℕ} (l r : ℕ)
    (R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))))
    (b : Fin k) : Finset (Fin (k ^ 2)) :=
  Finset.univ.filter fun s : Fin (k ^ 2) ↦
    ∀ i : Fin (k ^ 2), l * k ≤ i.val → i.val < l * k + r →
      ∀ j₀ : Fin k, R i (sudokuBlockEquiv k (b, j₀)) ≠ some s

private lemma stageOneAvailBlock_card {k l r : ℕ}
    {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))}
    (hR : IsPartialSudokuRectangle (l * k + r) (k ^ 2) R)
    (hl : l < k) (hr : r < k) (b : Fin k) :
    (stageOneAvailBlock l r R b).card = k * (k - r) := by
  classical
  have hblk_row_lt : ∀ t : Fin r, l * k + t.val < l * k + r := fun t ↦
    Nat.add_lt_add_left t.isLt (l * k)
  let blockFilledSym : Fin r × Fin k → Fin (k ^ 2) := fun p ↦
    (R (sudokuBlockEquiv k (⟨l, hl⟩, ⟨p.1.val, Nat.lt_trans p.1.isLt hr⟩))
      (sudokuBlockEquiv k (b, p.2))).get
      ((hR.isSome_iff _ _).mpr ⟨by rw [sudokuBlockEquiv_apply_eq]; exact hblk_row_lt p.1,
        (sudokuBlockEquiv k (b, p.2)).isLt⟩)
  have hblockFilled_eq : ∀ p : Fin r × Fin k,
      R (sudokuBlockEquiv k (⟨l, hl⟩, ⟨p.1.val, Nat.lt_trans p.1.isLt hr⟩))
        (sudokuBlockEquiv k (b, p.2)) = some (blockFilledSym p) :=
    fun p ↦ (Option.some_get _).symm
  have hblockFilled_inj : Function.Injective blockFilledSym := fun p₁ p₂ h ↦ by
    have hp := hR.isPartialSudokuSquare.2 ⟨l, hl⟩ b
      (⟨p₁.1.val, Nat.lt_trans p₁.1.isLt hr⟩, p₁.2)
      (⟨p₂.1.val, Nat.lt_trans p₂.1.isLt hr⟩, p₂.2)
      (blockFilledSym p₁) (hblockFilled_eq p₁) ((hblockFilled_eq p₂).trans (congrArg some h).symm)
    exact Prod.ext (Fin.ext (Fin.mk.inj (congrArg (fun q : Fin k × Fin k ↦ q.1) hp)))
      (congrArg (fun q : Fin k × Fin k ↦ q.2) hp)
  have hcompl_eq : Finset.univ \ stageOneAvailBlock l r R b = Finset.univ.image blockFilledSym := by
    ext s
    simp only [stageOneAvailBlock, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter,
      not_forall, not_not, Finset.mem_image, Prod.exists]
    constructor
    · rintro ⟨i, hi1, hi2, j₀, hRi⟩
      let t : Fin r := ⟨i.val - l * k, by omega⟩
      have hi_eq : sudokuBlockEquiv k (⟨l, hl⟩, ⟨t.val, Nat.lt_trans t.isLt hr⟩) = i := by
        apply Fin.ext; rw [sudokuBlockEquiv_apply_eq]; dsimp only [t]; omega
      exact ⟨t, j₀, Option.some.inj ((hblockFilled_eq (t, j₀)).symm.trans (hi_eq.symm ▸ hRi))⟩
    · rintro ⟨t, j₀, rfl⟩
      refine ⟨sudokuBlockEquiv k (⟨l, hl⟩, ⟨t.val, Nat.lt_trans t.isLt hr⟩), ?_, ?_, j₀,
        hblockFilled_eq (t, j₀)⟩
      · rw [sudokuBlockEquiv_apply_eq]; exact Nat.le_add_right _ _
      · rw [sudokuBlockEquiv_apply_eq]; exact hblk_row_lt t
  have hcard_sdiff : (Finset.univ \ stageOneAvailBlock l r R b).card =
      k ^ 2 - (stageOneAvailBlock l r R b).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  rw [hcompl_eq, Finset.card_image_of_injective _ hblockFilled_inj, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hcard_sdiff
  have hcard_le : (stageOneAvailBlock l r R b).card ≤ k ^ 2 := by
    simpa using Finset.card_le_univ (stageOneAvailBlock l r R b)
  have hmul : k * (k - r) + r * k = k ^ 2 := by
    rw [mul_comm r k, ← Nat.mul_add, Nat.sub_add_cancel hr.le, sq]
  omega

private lemma stageOneHall_r_zero {k l : ℕ}
    {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))}
    (hR : IsPartialSudokuRectangle (l * k + 0) (k ^ 2) R)
    (hl : l < k) (b : Fin k) (S₀ : Finset (Fin k)) :
    k * S₀.card ≤
      ((stageOneAvailBlock l 0 R b).filter fun s ↦
        ∃ j ∈ S₀, ∀ i : Fin (k ^ 2), R i (sudokuBlockEquiv k (b, j)) ≠ some s).card := by
  classical
  let N₀ := (stageOneAvailBlock l 0 R b).filter fun s ↦
    ∃ j ∈ S₀, ∀ i : Fin (k ^ 2), R i (sudokuBlockEquiv k (b, j)) ≠ some s
  change k * S₀.card ≤ N₀.card
  have hR0 : IsPartialSudokuRectangle (l * k) (k ^ 2) R := by simpa using hR
  have hleft : ∑ j ∈ S₀, (N₀.filter fun s ↦
      ∀ i : Fin (k ^ 2), R i (sudokuBlockEquiv k (b, j)) ≠ some s).card =
      S₀.card * (k * (k - l)) := by
    have hterm : ∀ j ∈ S₀, (N₀.filter fun s ↦
        ∀ i : Fin (k ^ 2), R i (sudokuBlockEquiv k (b, j)) ≠ some s).card = k * (k - l) := by
      intro j hj
      let colSyms : Finset (Fin (k ^ 2)) :=
        Finset.univ.filter fun s ↦ ∃ i : Fin (k ^ 2), R i (sudokuBlockEquiv k (b, j)) = some s
      have hcolSyms_card : colSyms.card = l * k :=
        card_col_symbols_eq hR0 (sudokuBlockEquiv k (b, j))
      have hfilt_eq : N₀.filter (fun s ↦
          ∀ i : Fin (k ^ 2), R i (sudokuBlockEquiv k (b, j)) ≠ some s) =
          Finset.univ \ colSyms := by
        ext s
        simp only [N₀, stageOneAvailBlock, colSyms, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_sdiff, not_exists]
        exact ⟨fun ⟨⟨_, _⟩, h⟩ ↦ h, fun h ↦ ⟨⟨fun _ hi1 hi2 _ _ ↦ by omega, ⟨j, hj, h⟩⟩, h⟩⟩
      rw [hfilt_eq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        hcolSyms_card]
      have hmul : l * k + k * (k - l) = k ^ 2 := by
        rw [mul_comm l k, ← Nat.mul_add, Nat.add_sub_cancel' hl.le, sq]
      omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  have hswap :
      ∑ j ∈ S₀, (N₀.filter fun s ↦
        ∀ i : Fin (k ^ 2), R i (sudokuBlockEquiv k (b, j)) ≠ some s).card =
      ∑ s ∈ N₀, (S₀.filter fun j ↦
        ∀ i : Fin (k ^ 2), R i (sudokuBlockEquiv k (b, j)) ≠ some s).card := by
    simp_rw [Finset.card_filter]; exact Finset.sum_comm
  have hright :
      ∑ s ∈ N₀, (S₀.filter fun j ↦
        ∀ i : Fin (k ^ 2), R i (sudokuBlockEquiv k (b, j)) ≠ some s).card ≤
      N₀.card * (k - l) := by
    calc
      ∑ s ∈ N₀, (S₀.filter fun j ↦
          ∀ i : Fin (k ^ 2), R i (sudokuBlockEquiv k (b, j)) ≠ some s).card
        ≤ ∑ _s ∈ N₀, (k - l) := by
            refine Finset.sum_le_sum fun s _ ↦ ?_
            let aboveCols : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦
              ∃ i : Fin (k ^ 2), i.val < l * k ∧ R i (sudokuBlockEquiv k (b, j)) = some s
            have hsub_s : S₀.filter (fun j ↦
                ∀ i : Fin (k ^ 2), R i (sudokuBlockEquiv k (b, j)) ≠ some s) ⊆
                Finset.univ \ aboveCols := by
              intro j hj
              rw [Finset.mem_filter] at hj
              rw [Finset.mem_sdiff, Finset.mem_filter]
              exact ⟨Finset.mem_univ j, fun ⟨_, i, _, hi⟩ ↦ hj.2 i hi⟩
            exact (Finset.card_le_card hsub_s).trans_eq (card_sdiff_aboveCols_eq hR b s)
      _ = N₀.card * (k - l) := by rw [Finset.sum_const, smul_eq_mul]
  have hmul_le : S₀.card * k * (k - l) ≤ N₀.card * (k - l) := by
    rw [mul_assoc, ← hleft, hswap]; exact hright
  have hsk : S₀.card * k ≤ N₀.card := Nat.le_of_mul_le_mul_right hmul_le (Nat.sub_pos_of_lt hl)
  simpa [mul_comm] using hsk

private lemma stageOneHall_cond {k l r : ℕ}
    {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))}
    (hR : IsPartialSudokuRectangle (l * k + r) (k ^ 2) R)
    (hl : l < k) (hr : r < k) (hcond : l * k ≤ (k - r) * (k - l))
    (b : Fin k) (S₀ : Finset (Fin k)) :
    (k - r) * S₀.card ≤
      ((stageOneAvailBlock l r R b).filter fun s ↦
        ∃ j ∈ S₀, ∀ i : Fin (k ^ 2), R i (sudokuBlockEquiv k (b, j)) ≠ some s).card := by
  classical
  let availBlock := stageOneAvailBlock l r R b
  let N₀ := availBlock.filter fun s ↦
    ∃ j ∈ S₀, ∀ i : Fin (k ^ 2), R i (sudokuBlockEquiv k (b, j)) ≠ some s
  change (k - r) * S₀.card ≤ N₀.card
  have havail_card : availBlock.card = k * (k - r) := stageOneAvailBlock_card hR hl hr b
  by_cases hS_gt : l < S₀.card
  · have havail_sub : availBlock ⊆ N₀ := by
      intro s hsAvail
      rw [Finset.mem_filter]
      refine ⟨hsAvail, ?_⟩
      let aboveCols : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦
        ∃ i : Fin (k ^ 2), i.val < l * k ∧ R i (sudokuBlockEquiv k (b, j)) = some s
      have habove_card : aboveCols.card = l := hR.card_filter_col_block_above b s
      have hnot_sub : ¬ S₀ ⊆ aboveCols := fun hsub ↦ by
        have hle := Finset.card_le_card hsub; omega
      obtain ⟨j, hjS, hjNot⟩ := Finset.not_subset.mp hnot_sub
      refine ⟨j, hjS, fun i hRi ↦ ?_⟩
      have hilt : i.val < l * k + r := ((hR.isSome_iff i _).mp (by rw [hRi]; rfl)).1
      by_cases hi_lk : i.val < l * k
      · exact hjNot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, i, hi_lk, hRi⟩)
      · exact (Finset.mem_filter.mp hsAvail).2 i (by omega) hilt j hRi
    have hS_le_k : S₀.card ≤ k := by simpa using Finset.card_le_univ S₀
    calc
      (k - r) * S₀.card ≤ (k - r) * k := Nat.mul_le_mul_left (k - r) hS_le_k
      _ = availBlock.card := by rw [havail_card, mul_comm]
      _ ≤ N₀.card := Finset.card_le_card havail_sub
  · have hS_le : S₀.card ≤ l := Nat.le_of_not_lt hS_gt
    by_cases hS_empty : S₀ = ∅
    · simp [hS_empty]
    · obtain ⟨j, hjS⟩ := Finset.nonempty_iff_ne_empty.mpr hS_empty
      let aboveColSyms : Finset (Fin (k ^ 2)) := Finset.univ.filter fun s ↦
        ∃ i : Fin (k ^ 2), i.val < l * k ∧ R i (sudokuBlockEquiv k (b, j)) = some s
      have haboveCol_le : aboveColSyms.card ≤ l * k := by
        have hlk_le : l * k ≤ l * k + r := Nat.le_add_right _ _
        let filledAt : Fin (l * k) → Fin (k ^ 2) := fun i ↦
          (R ⟨i.val, lt_of_lt_of_le i.isLt (le_trans hlk_le hR.1)⟩
            (sudokuBlockEquiv k (b, j))).get
            ((hR.isSome_iff _ _).mpr ⟨lt_of_lt_of_le i.isLt hlk_le,
              (sudokuBlockEquiv k (b, j)).isLt⟩)
        have hsub : aboveColSyms ⊆ Finset.univ.image filledAt := by
          intro s hs
          obtain ⟨i, hi_lt, hi_eq⟩ := (Finset.mem_filter.mp hs).2
          refine Finset.mem_image.mpr ⟨⟨i.val, hi_lt⟩, Finset.mem_univ _, ?_⟩
          exact Option.some.inj ((Option.some_get _).trans hi_eq)
        exact (Finset.card_le_card hsub).trans
          (Finset.card_image_le.trans (by simp))
      have hsdiff_sub : availBlock \ aboveColSyms ⊆ N₀ := by
        intro s hs
        rw [Finset.mem_sdiff] at hs
        rw [Finset.mem_filter]
        refine ⟨hs.1, j, hjS, fun i hRi ↦ ?_⟩
        have hilt : i.val < l * k + r := ((hR.isSome_iff i _).mp (by rw [hRi]; rfl)).1
        by_cases hi_lk : i.val < l * k
        · exact hs.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ s, i, hi_lk, hRi⟩)
        · exact (Finset.mem_filter.mp hs.1).2 i (by omega) hilt j hRi
      have hcard_sdiff_add :=
        Finset.card_le_card_sdiff_add_card (s := availBlock) (t := aboveColSyms)
      have hN_add : availBlock.card ≤ N₀.card + l * k := by
        have h1 : (availBlock \ aboveColSyms).card ≤ N₀.card := Finset.card_le_card hsdiff_sub
        omega
      have hmul_id : k * (k - r) = (k - r) * (k - l) + (k - r) * l := by
        rw [mul_comm k (k - r), ← Nat.mul_add, Nat.sub_add_cancel hl.le]
      have hS_mul : (k - r) * S₀.card ≤ (k - r) * l := Nat.mul_le_mul_left (k - r) hS_le
      omega

private lemma block_assignment_of_matching {k r : ℕ}
    (E : Fin k → Fin (k ^ 2) → Prop) (availBlock : Finset (Fin (k ^ 2)))
    (cap : (bipartiteProdGraph E).vertexSet → ℕ)
    (hcap_eq : cap = fun v ↦ Sum.elim (fun _ ↦ k - r) (fun s ↦ if s ∈ availBlock then 1 else 0) v.1)
    [Fintype (bipartiteProdGraph E).edgeSet]
    (x : (bipartiteProdGraph E).edgeSet → ℕ)
    (hsat : ∀ v : (bipartiteProdGraph E).vertexSet,
      ∑ e ∈ (bipartiteProdGraph E).incidentEdges {v}, x e = cap v) :
    ∃ assign_b : Fin k → Finset (Fin (k ^ 2)),
      (∀ j : Fin k, (assign_b j).card = k - r) ∧
      (∀ j : Fin k, ∀ s ∈ assign_b j, E j s) ∧
      (∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → Disjoint (assign_b j₁) (assign_b j₂)) := by
  classical
  let G := bipartiteProdGraph E
  have hcap_inr_le : ∀ s : Fin (k ^ 2), cap ⟨Sum.inr s, Set.mem_univ _⟩ ≤ 1 := fun s ↦ by
    rw [hcap_eq]; simp only [Sum.elim_inr]; split_ifs <;> omega
  have hx_le_one : ∀ e : G.edgeSet, x e ≤ 1 := fun e ↦ by
    obtain ⟨u, v, huv⟩ := G.exists_isLink_of_mem_edgeSet e.2
    have hsat_v := hsat ⟨Sum.inr e.1.2, Set.mem_univ _⟩
    have he_inc : e ∈ G.incidentEdges {⟨Sum.inr e.1.2, Set.mem_univ _⟩} := by
      rcases huv.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (Graph.mem_incidentEdges G).mpr ⟨_, Finset.mem_singleton_self _, huv.inc_right⟩
      · exact (Graph.mem_incidentEdges G).mpr ⟨_, Finset.mem_singleton_self _, huv.inc_left⟩
    exact (Finset.single_le_sum (f := x) (fun _ _ ↦ Nat.zero_le _) he_inc).trans
      (hsat_v.le.trans (hcap_inr_le e.1.2))
  have hj_of_inc_inl : ∀ {j : Fin k} {e : G.edgeSet},
      e ∈ G.incidentEdges {⟨Sum.inl j, Set.mem_univ _⟩} → e.1.1 = j := by
    intro j e he
    obtain ⟨_, hw, _, huv⟩ := (Graph.mem_incidentEdges G).mp he
    rw [Finset.mem_singleton] at hw; subst hw
    rcases huv.2 with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact (Sum.inl.inj h1).symm
    · exact nomatch h1
  let assign_b : Fin k → Finset (Fin (k ^ 2)) := fun j ↦
    Finset.univ.filter fun s ↦ ∃ he : (j, s) ∈ G.edgeSet, x ⟨(j, s), he⟩ = 1
  refine ⟨assign_b, ?_, fun j s hs ↦ (Finset.mem_filter.mp hs).2.1, ?_⟩
  · intro j
    let incEdges := (G.incidentEdges {⟨Sum.inl j, Set.mem_univ _⟩}).filter fun e ↦ x e = 1
    have hcard_inc : incEdges.card = k - r := by
      have hsum_eq : ∑ e ∈ G.incidentEdges {⟨Sum.inl j, Set.mem_univ _⟩}, x e =
          ∑ e ∈ G.incidentEdges {⟨Sum.inl j, Set.mem_univ _⟩}, if x e = 1 then 1 else 0 :=
        Finset.sum_congr rfl fun e _ ↦ by have := hx_le_one e; split_ifs with h1 <;> omega
      rw [hsat ⟨Sum.inl j, Set.mem_univ _⟩, hcap_eq] at hsum_eq
      simp only [Sum.elim_inl] at hsum_eq
      rw [hsum_eq, Finset.sum_boole, Nat.cast_id]
    have hcard_eq : incEdges.card = (assign_b j).card := by
      refine Finset.card_bij (fun e _ ↦ e.1.2) (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ hs ↦ ?_)
        (fun s hs ↦ ?_)
      · obtain ⟨he_inc, hx1⟩ := Finset.mem_filter.mp he
        have hj' := hj_of_inc_inl he_inc
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj' ▸ e.2,
          by cases e; simp only at hj'; subst hj'; exact hx1⟩
      · have h1 := hj_of_inc_inl (Finset.mem_filter.mp he₁).1
        have h2 := hj_of_inc_inl (Finset.mem_filter.mp he₂).1
        exact Subtype.ext (Prod.ext (h1.trans h2.symm) hs)
      · obtain ⟨he, hx1⟩ := (Finset.mem_filter.mp hs).2
        exact ⟨⟨(j, s), he⟩, Finset.mem_filter.mpr ⟨(Graph.mem_incidentEdges G).mpr
          ⟨_, Finset.mem_singleton_self _, ⟨Sum.inr s, he, Or.inl ⟨rfl, rfl⟩⟩⟩, hx1⟩, rfl⟩
    omega
  · intro j₁ j₂ hjne
    rw [Finset.disjoint_left]
    intro s hs₁ hs₂
    obtain ⟨he₁, hx₁⟩ := (Finset.mem_filter.mp hs₁).2
    obtain ⟨he₂, hx₂⟩ := (Finset.mem_filter.mp hs₂).2
    let e₁ : G.edgeSet := ⟨(j₁, s), he₁⟩; let e₂ : G.edgeSet := ⟨(j₂, s), he₂⟩
    have hx1' : x e₁ = 1 := hx₁; have hx2' : x e₂ = 1 := hx₂
    have he_ne : e₁ ≠ e₂ := fun h ↦ hjne (congrArg Prod.fst (congrArg Subtype.val h))
    have he₁_inc : e₁ ∈ G.incidentEdges {⟨Sum.inr s, Set.mem_univ _⟩} :=
      (Graph.mem_incidentEdges G).mpr ⟨_, Finset.mem_singleton_self _,
        ⟨Sum.inl j₁, he₁, Or.inr ⟨rfl, rfl⟩⟩⟩
    have he₂_inc : e₂ ∈ G.incidentEdges {⟨Sum.inr s, Set.mem_univ _⟩} :=
      (Graph.mem_incidentEdges G).mpr ⟨_, Finset.mem_singleton_self _,
        ⟨Sum.inl j₂, he₂, Or.inr ⟨rfl, rfl⟩⟩⟩
    have hpair : x e₁ + x e₂ ≤ ∑ e ∈ G.incidentEdges {⟨Sum.inr s, Set.mem_univ _⟩}, x e := by
      rw [← Finset.sum_pair he_ne]
      exact Finset.sum_le_sum_of_subset
        (Finset.insert_subset_iff.mpr ⟨he₁_inc, Finset.singleton_subset_iff.mpr he₂_inc⟩)
    have hle1 : x e₁ + x e₂ ≤ 1 :=
      hpair.trans ((hsat ⟨Sum.inr s, Set.mem_univ _⟩).le.trans (hcap_inr_le s))
    omega

private lemma exists_block_assignment {k l r : ℕ}
    {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))}
    (hR : IsPartialSudokuRectangle (l * k + r) (k ^ 2) R)
    (hl : l < k) (hr : r < k) (hcond : r = 0 ∨ l * k ≤ (k - r) * (k - l)) (b : Fin k) :
    ∃ assign_b : Fin k → Finset (Fin (k ^ 2)),
      (∀ j : Fin k, (assign_b j).card = k - r) ∧
      (∀ j : Fin k, ∀ s ∈ assign_b j, ∀ i : Fin (k ^ 2),
        R i (sudokuBlockEquiv k (b, j)) ≠ some s) ∧
      (∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → Disjoint (assign_b j₁) (assign_b j₂)) ∧
      (∀ j₁ j₂ : Fin k, ∀ s ∈ assign_b j₁, ∀ i : Fin (k ^ 2),
        l * k ≤ i.val → i.val < l * k + r → R i (sudokuBlockEquiv k (b, j₂)) ≠ some s) := by
  classical
  let availBlock := stageOneAvailBlock l r R b
  have havail_card : availBlock.card = k * (k - r) := stageOneAvailBlock_card hR hl hr b
  let E : Fin k → Fin (k ^ 2) → Prop := fun j s ↦
    s ∈ availBlock ∧ ∀ i : Fin (k ^ 2), R i (sudokuBlockEquiv k (b, j)) ≠ some s
  let G := bipartiteProdGraph E
  let L := bipartiteLeftPart E
  let Rset := bipartiteRightPart E
  let cap : G.vertexSet → ℕ := fun v ↦
    Sum.elim (fun _ ↦ k - r) (fun s ↦ if s ∈ availBlock then 1 else 0) v.1
  have hLR_sum : ∑ v ∈ L, cap v = ∑ v ∈ Rset, cap v := by
    have hL : ∑ v ∈ L, cap v = k * (k - r) := by
      dsimp only [L]
      rw [sum_bipartiteLeftPart]
      change (∑ _j : Fin k, (k - r)) = k * (k - r); simp
    have hR_sum : ∑ v ∈ Rset, cap v = availBlock.card := by
      dsimp only [Rset]
      rw [sum_bipartiteRightPart]
      change (∑ s : Fin (k ^ 2), if s ∈ availBlock then 1 else 0) = availBlock.card; simp
    rw [hL, hR_sum, havail_card]
  have hHall : ∀ S ⊆ L, ∑ v ∈ S, cap v ≤ ∑ v ∈ G.neighborsIn S Rset, cap v := by
    intro S hSL
    let S₀ : Finset (Fin k) := Finset.univ.filter fun j ↦ ⟨Sum.inl j, Set.mem_univ _⟩ ∈ S
    have hS_img : S₀.image (fun j ↦ (⟨Sum.inl j, Set.mem_univ _⟩ : G.vertexSet)) = S := by
      ext v
      simp only [S₀, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨j, hj, hj_eq⟩ ↦ hj_eq ▸ hj, fun hv ↦ ?_⟩
      obtain ⟨j, hj⟩ := (mem_bipartiteLeftPart_iff E v).mp (hSL hv)
      exact ⟨j, hj ▸ hv, hj⟩
    have hS_inj :
        Function.Injective (fun j : Fin k ↦ (⟨Sum.inl j, Set.mem_univ _⟩ : G.vertexSet)) :=
      fun _ _ h ↦ Sum.inl.inj (congrArg Subtype.val h)
    have hS_sum : ∑ v ∈ S, cap v = (k - r) * S₀.card := by
      rw [← hS_img, Finset.sum_image (fun _ _ _ _ h ↦ hS_inj h)]; simp [cap, mul_comm]
    let N₀ : Finset (Fin (k ^ 2)) := availBlock.filter fun s ↦
      ∃ j ∈ S₀, ∀ i : Fin (k ^ 2), R i (sudokuBlockEquiv k (b, j)) ≠ some s
    have hN_sub : N₀.image (fun s ↦ (⟨Sum.inr s, Set.mem_univ _⟩ : G.vertexSet)) ⊆
        G.neighborsIn S Rset := by
      intro v hv
      obtain ⟨s, hsN, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨hsAvail, j, hjS₀, hRj⟩ := Finset.mem_filter.mp hsN
      exact Graph.mem_neighborsIn.mpr ⟨(mem_bipartiteRightPart_iff E _).mpr ⟨s, rfl⟩,
        ⟨Sum.inl j, Set.mem_univ _⟩, (Finset.mem_filter.mp hjS₀).2,
        (bipartiteProdGraph_adj_iff E j s).mpr ⟨hsAvail, hRj⟩⟩
    have hN_inj : Function.Injective
        (fun s : Fin (k ^ 2) ↦ (⟨Sum.inr s, Set.mem_univ _⟩ : G.vertexSet)) :=
      fun _ _ h ↦ Sum.inr.inj (congrArg Subtype.val h)
    have hN_sum : N₀.card ≤ ∑ v ∈ G.neighborsIn S Rset, cap v := by
      have h1 : N₀.card =
          ∑ v ∈ N₀.image (fun s ↦ (⟨Sum.inr s, Set.mem_univ _⟩ : G.vertexSet)), cap v := by
        rw [Finset.sum_image (fun _ _ _ _ h ↦ hN_inj h)]
        have hsum_eq : ∑ s ∈ N₀, cap ⟨Sum.inr s, Set.mem_univ _⟩ = ∑ _s ∈ N₀, 1 :=
          Finset.sum_congr rfl fun s hs ↦ by simp [cap, (Finset.mem_filter.mp hs).1]
        rw [hsum_eq, Finset.sum_const, smul_eq_mul, mul_one]
      exact h1 ▸ Finset.sum_le_sum_of_subset hN_sub
    have hcard_ineq : (k - r) * S₀.card ≤ N₀.card := by
      rcases hcond with rfl | hcond_le
      · simpa using stageOneHall_r_zero hR hl b S₀
      · exact stageOneHall_cond hR hl hr hcond_le b S₀
    exact hS_sum ▸ le_trans hcard_ineq hN_sum
  obtain ⟨x, _, hsat⟩ :=
    ((bipartiteProdGraph_isBipartition E).exists_isCapacitatedMatching_saturating_iff cap).mpr
      ⟨hLR_sum, hHall⟩
  obtain ⟨assign_b, hcard, hmem, hdisj⟩ :=
    block_assignment_of_matching E availBlock cap rfl x hsat
  exact ⟨assign_b, hcard, fun j s hs ↦ (hmem j s hs).2, hdisj,
    fun j₁ j₂ s hs i hi1 hi2 ↦ (Finset.mem_filter.mp (hmem j₁ s hs).1).2 i hi1 hi2 j₂⟩

/-- Under the Stage 1 numerical condition `r = 0 ∨ l * k ≤ (k - r) * (k - l)`, every
`(l * k + r, k², k²)`-Sudoku rectangle `R` (`l < k`, `r < k`) admits a valid Stage 1 assignment
on row block `l`. -/
theorem exists_isRowBlockAssignment {k l r : ℕ}
    {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))}
    (hR : IsPartialSudokuRectangle (l * k + r) (k ^ 2) R)
    (hl : l < k) (hr : r < k) (hcond : r = 0 ∨ l * k ≤ (k - r) * (k - l)) :
    ∃ assign : Fin (k ^ 2) → Finset (Fin (k ^ 2)), IsRowBlockAssignment l r R assign := by
  classical
  have hblk : ∀ b : Fin k, ∃ assign_b : Fin k → Finset (Fin (k ^ 2)),
      (∀ j : Fin k, (assign_b j).card = k - r) ∧
      (∀ j : Fin k, ∀ s ∈ assign_b j, ∀ i : Fin (k ^ 2),
        R i (sudokuBlockEquiv k (b, j)) ≠ some s) ∧
      (∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → Disjoint (assign_b j₁) (assign_b j₂)) ∧
      (∀ j₁ j₂ : Fin k, ∀ s ∈ assign_b j₁, ∀ i : Fin (k ^ 2),
        l * k ≤ i.val → i.val < l * k + r → R i (sudokuBlockEquiv k (b, j₂)) ≠ some s) :=
    fun b ↦ exists_block_assignment hR hl hr hcond b
  choose assign_b hcard hcol_disj hblk_disj hrow_disj using hblk
  let assign : Fin (k ^ 2) → Finset (Fin (k ^ 2)) := fun c ↦
    assign_b (sudokuBlockIdx k c) (sudokuCellOffset k c)
  have hassign_eq : ∀ b j : Fin k, assign (sudokuBlockEquiv k (b, j)) = assign_b b j := by
    intro b j; simp [assign]
  refine ⟨assign, (isRowBlockAssignment_iff).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · intro c; exact hcard (sudokuBlockIdx k c) (sudokuCellOffset k c)
  · intro c s hs i
    rw [← sudokuBlockEquiv_blockIdx_cellOffset k c]
    exact hcol_disj (sudokuBlockIdx k c) (sudokuCellOffset k c) s hs i
  · intro b j₁ j₂ hjne; rw [hassign_eq b j₁, hassign_eq b j₂]; exact hblk_disj b j₁ j₂ hjne
  · intro b j₁ j₂ s hs i hi1 hi2
    rw [hassign_eq b j₁] at hs; exact hrow_disj b j₁ j₂ s hs i hi1 hi2

/-- **Two-stage row-block extension**: every `(l * k + r, k², k²)`-Sudoku rectangle `R` (`l < k`,
`r < k`) satisfying `r = 0 ∨ l * k ≤ (k - r) * (k - l)` extends (`PartialRefines`) to an
`((l + 1) * k, k², k²)`-Sudoku rectangle `R'`. -/
theorem exists_isPartialSudokuRectangle_succ_block {k l r : ℕ}
    {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))}
    (hR : IsPartialSudokuRectangle (l * k + r) (k ^ 2) R)
    (hl : l < k) (hr : r < k) (hcond : r = 0 ∨ l * k ≤ (k - r) * (k - l)) :
    ∃ R' : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))),
      IsPartialSudokuRectangle ((l + 1) * k) (k ^ 2) R' ∧
        PartialRefines (fun i j ↦ R i j) (fun i j ↦ R' i j) := by
  obtain ⟨assign, hassign⟩ := exists_isRowBlockAssignment hR hl hr hcond
  exact extendRowBlockOfAssignment hR hl hr hassign

/-- Any `(l * k, k², k²)`-Sudoku rectangle (`l ≤ k`) can be extended row-block by row-block to a
full Sudoku square. -/
theorem isSudokuCompletable_of_isPartialSudokuRectangle_mul {k l : ℕ}
    {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))}
    (hR : IsPartialSudokuRectangle (l * k) (k ^ 2) R) (hl : l ≤ k) :
    IsSudokuCompletable R := by
  suffices ∀ d : ℕ, ∀ l' : ℕ, k - l' = d → l' ≤ k →
      ∀ R' : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2))),
        IsPartialSudokuRectangle (l' * k) (k ^ 2) R' → IsSudokuCompletable R' by
    exact this (k - l) l rfl hl R hR
  intro d
  induction d with
  | zero =>
    intro l' hd hl' R' hR'
    have hlk : l' = k := by omega
    rw [hlk, ← sq] at hR'
    exact hR'.isSudokuCompletable_sq
  | succ d ih =>
    intro l' hd hl' R' hR'
    have hlt : l' < k := by omega
    have hk_pos : 0 < k := lt_of_le_of_lt (Nat.zero_le l') hlt
    have hR'_add : IsPartialSudokuRectangle (l' * k + 0) (k ^ 2) R' := by simpa using hR'
    obtain ⟨R'', hR'', href⟩ :=
      exists_isPartialSudokuRectangle_succ_block hR'_add hlt hk_pos (Or.inl rfl)
    exact (ih (l' + 1) (by omega) hlt R'' hR'').of_partialRefines href

end StageOneMatching

section MainTheorems

/-- **Theorem A** (Kanaana--Ravikumar): if `R` is an `m × k²` Sudoku
rectangle with `k² - k ≤ m < k²`, then `R` can be completed to a Sudoku square. -/
theorem isSudokuCompletable_of_sub_le {k m : ℕ}
    {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))}
    (hR : IsSudokuRectangle m R) (hm : k ^ 2 - k ≤ m) : IsSudokuCompletable R := by
  classical
  have hm_lt : m < k ^ 2 := (isSudokuRectangle_iff.mp hR).1
  have hRp : IsPartialSudokuRectangle m (k ^ 2) R := hR.isPartialSudokuRectangle
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk_zero : k = 0 := by omega
    subst hk_zero; simp at hm_lt
  let l : ℕ := k - 1; let r : ℕ := m - l * k
  have hl : l < k := Nat.sub_lt hk_pos Nat.one_pos
  have hlk_eq : l * k = k ^ 2 - k := by dsimp only [l]; rw [Nat.sub_mul, one_mul, sq]
  have hr : r < k := by
    dsimp only [r]; rw [hlk_eq]
    have hk_le : k ≤ k ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left k hk_pos
    omega
  have hm_eq : l * k + r = m := by dsimp only [r]; rw [hlk_eq]; exact Nat.add_sub_of_le hm
  have hRp' : IsPartialSudokuRectangle (l * k + r) (k ^ 2) R := hm_eq.symm ▸ hRp
  let assign : Fin (k ^ 2) → Finset (Fin (k ^ 2)) := fun c ↦
    Finset.univ.filter fun s : Fin (k ^ 2) ↦ ∀ i : Fin (k ^ 2), R i c ≠ some s
  have hunique_miss : ∀ (b : Fin k) (s : Fin (k ^ 2)) (j₁ j₂ : Fin k),
      (∀ i : Fin (k ^ 2), i.val < l * k → R i (sudokuBlockEquiv k (b, j₁)) ≠ some s) →
      (∀ i : Fin (k ^ 2), i.val < l * k → R i (sudokuBlockEquiv k (b, j₂)) ≠ some s) →
      j₁ = j₂ := by
    intro b s j₁ j₂ hj₁ hj₂
    by_contra hjne
    let aboveCols : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦
      ∃ i : Fin (k ^ 2), i.val < l * k ∧ R i (sudokuBlockEquiv k (b, j)) = some s
    have hpair_sub : ({j₁, j₂} : Finset (Fin k)) ⊆ Finset.univ \ aboveCols := by
      intro j hj
      rw [Finset.mem_sdiff, Finset.mem_filter]
      refine ⟨Finset.mem_univ j, ?_⟩
      rintro ⟨_, i, hi_lt, hi⟩
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact hj₁ i hi_lt hi
      · exact hj₂ i hi_lt ((Finset.mem_singleton.mp hj') ▸ hi)
    have hcard_pair : ({j₁, j₂} : Finset (Fin k)).card = 2 := Finset.card_pair hjne
    have hcard_sdiff : (Finset.univ \ aboveCols).card = 1 := by
      rw [card_sdiff_aboveCols_eq hRp' b s]; dsimp only [l]; omega
    have hle := Finset.card_le_card hpair_sub; omega
  have hassign : IsRowBlockAssignment l r R assign := by
    rw [isRowBlockAssignment_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro c
      let colSyms : Finset (Fin (k ^ 2)) :=
        Finset.univ.filter fun s : Fin (k ^ 2) ↦ ∃ i : Fin (k ^ 2), R i c = some s
      have hassign_eq : assign c = Finset.univ \ colSyms := by ext s; simp [assign, colSyms]
      rw [hassign_eq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        card_col_symbols_eq hRp c]
      have hlk_k : (l + 1) * k = k ^ 2 := by dsimp only [l]; rw [Nat.sub_add_cancel hk_pos, sq]
      rw [← hm_eq, ← hlk_k, Nat.add_one_mul]; omega
    · intro c s hs i; exact (Finset.mem_filter.mp hs).2 i
    · intro b j₁ j₂ hjne
      rw [Finset.disjoint_left]
      intro s hs₁ hs₂
      exact hjne (hunique_miss b s j₁ j₂
        (fun i _ ↦ (Finset.mem_filter.mp hs₁).2 i) (fun i _ ↦ (Finset.mem_filter.mp hs₂).2 i))
    · intro b j₁ j₂ s hs i hi1 hi2 hRi
      have hj_eq : j₁ = j₂ := hunique_miss b s j₁ j₂
        (fun i' _ ↦ (Finset.mem_filter.mp hs).2 i')
        (fun i' hi'_lt hi' ↦ by
          have heq := hRp'.isPartialSudokuSquare.col_inj hi' hRi
          have hval := congrArg Fin.val heq; omega)
      subst hj_eq; exact (Finset.mem_filter.mp hs).2 i hRi
  obtain ⟨R', hR', href⟩ := extendRowBlockOfAssignment hRp' hl hr hassign
  have hlk_k : (l + 1) * k = k ^ 2 := by dsimp only [l]; rw [Nat.sub_add_cancel hk_pos, sq]
  exact ((hlk_k ▸ hR').isSudokuCompletable_sq).of_partialRefines href

/-- **Theorem 1**: if `R` is an `(l * k) × k²` Sudoku rectangle with
`l < k`, then `R` can be completed to a Sudoku square. -/
theorem isSudokuCompletable_of_eq_mul {k l : ℕ}
    {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))}
    (hR : IsSudokuRectangle (l * k) R) (hl : l < k) : IsSudokuCompletable R :=
  isSudokuCompletable_of_isPartialSudokuRectangle_mul hR.isPartialSudokuRectangle hl.le

/-- **Theorem 2**: if `R` is an `(l * k + r) × k²` Sudoku rectangle with
`l < k`, `r < k`, and `l * k ≤ (k - r) * (k - l)`, then `R` can be completed to a Sudoku square. -/
theorem isSudokuCompletable_of_mul_add_le {k l r : ℕ}
    {R : Matrix (Fin (k ^ 2)) (Fin (k ^ 2)) (Option (Fin (k ^ 2)))}
    (hR : IsSudokuRectangle (l * k + r) R) (hl : l < k) (hr : r < k)
    (hcond : l * k ≤ (k - r) * (k - l)) : IsSudokuCompletable R := by
  obtain ⟨R', hR', href⟩ :=
    exists_isPartialSudokuRectangle_succ_block hR.isPartialSudokuRectangle hl hr (Or.inr hcond)
  exact (isSudokuCompletable_of_isPartialSudokuRectangle_mul hR' hl).of_partialRefines href

end MainTheorems

end Papers.arxiv_1704_08136
