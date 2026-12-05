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

public import CslibFrontier.Foundations.Data.Nat.InverseAckermann
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_1706_10195.DavenportSchinzel

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Sublists
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unblocked `DS(n, 3)` Bound and Lower Envelopes of Affine Line Segments

Completes the Davenport–Schinzel order-3 bound `λ_3(n) = O(n α(n))` using `Nat.inverseAckermann`
from `CslibFrontier.Foundations.Data.Nat.InverseAckermann`, and applies it to bound the lower
envelope complexity of `k` affine line segments with at most `n` segments active at any single
time (`main.tex:854-868`).

## Main definitions

- `Papers.«arxiv-1706.10195».splitAtMarks`
- `Papers.«arxiv-1706.10195».AffineSegment`, `AffineSegment.eval`, `AffineSegment.activeAt`,
  `segWinnerAt`.

## Main results

- `ds3_to_blocked`, `ackermann_le_ackF`, `ds3_length_le_inverseAckermann`.
- `lowerEnvelope_isDS3`, `lowerEnvelope_events_le_depth`.
-/

public section

namespace Papers.arxiv_1706_10195

variable {α : Type*}

/-! ### Reduction from Unblocked `DS(n, 3)` to `2n + 1` Blocks -/

/-- Split a list of elements into contiguous runs between elements satisfying `isMark`. -/
def splitAtMarks {β : Type*} (isMark : β → Bool) : List β → List (List β)
  | [] => [[]]
  | x :: xs =>
    if isMark x then [] :: splitAtMarks isMark xs
    else
      match splitAtMarks isMark xs with
      | [] => [[x]]
      | r :: rs => (x :: r) :: rs

/-- Contiguous-run specification: the head run of `splitAtMarks` is always a prefix, and
every run is a contiguous sublist `l = p ++ r ++ q`. -/
private theorem splitAtMarks_runs {β : Type*} (isMark : β → Bool) (l : List β) :
    (splitAtMarks isMark l).length = (l.filter isMark).length + 1 ∧
    (splitAtMarks isMark l).flatten.length + (l.filter isMark).length = l.length ∧
    List.Sublist (splitAtMarks isMark l).flatten l ∧
    (∀ r ∈ splitAtMarks isMark l, ∀ x ∈ r, isMark x = false) ∧
    (∃ r₀ rs, splitAtMarks isMark l = r₀ :: rs ∧ r₀ <+: l) ∧
    (∀ r ∈ splitAtMarks isMark l, ∃ p q, l = p ++ r ++ q) := by
  induction l with
  | nil =>
    exact ⟨by simp [splitAtMarks], by simp [splitAtMarks], List.Sublist.slnil,
      by simp [splitAtMarks], ⟨[], [], rfl, List.nil_prefix⟩,
      fun r hr ↦ by
        simp only [splitAtMarks, List.mem_singleton] at hr
        subst hr
        exact ⟨[], [], rfl⟩⟩
  | cons x xs ih =>
    obtain ⟨hlen, hsum, hsub, hfalse, ⟨r₀, rs, hsp, hr₀_pref⟩, hcontig⟩ := ih
    unfold splitAtMarks
    cases hmx : isMark x with
    | true =>
      simp only [↓reduceIte, List.filter_cons, hmx, List.length_cons, List.flatten_cons,
        List.nil_append]
      refine ⟨by omega, by omega, List.Sublist.cons x hsub, ?_,
        ⟨[], splitAtMarks isMark xs, rfl, List.nil_prefix⟩, ?_⟩
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr'
        · intro y hy; cases hy
        · exact hfalse r hr'
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr'
        · exact ⟨[], x :: xs, rfl⟩
        · obtain ⟨p, q, hpq⟩ := hcontig r hr'
          exact ⟨x :: p, q, by simp [hpq]⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.filter_cons, hmx, hsp]
      rw [hsp] at hlen hsum hsub hfalse hcontig
      simp only [List.length_cons, List.flatten_cons, List.length_append] at hlen hsum hsub ⊢
      refine ⟨hlen, by omega, List.Sublist.cons_cons x hsub, ?_,
        ⟨x :: r₀, rs, rfl, List.cons_prefix_cons.mpr ⟨rfl, hr₀_pref⟩⟩, ?_⟩
      · intro r' hr' y hy
        rcases List.mem_cons.mp hr' with rfl | hr''
        · rcases List.mem_cons.mp hy with rfl | hy'
          · exact hmx
          · exact hfalse r₀ (by simp) y hy'
        · exact hfalse r' (by simp [hr'']) y hy
      · intro r' hr'
        rcases List.mem_cons.mp hr' with rfl | hr''
        · rcases hr₀_pref with ⟨q, hq⟩
          exact ⟨[], q, by simp [← hq]⟩
        · obtain ⟨p, q, hpq⟩ := hcontig r' (by simp [hr''])
          exact ⟨x :: p, q, by simp [hpq]⟩

/-- **10-line reduction from any unblocked `DS(n, 3)` sequence to at most `2n + 1` blocks**:
removing the first and last occurrence of every symbol splits `l` into at most `2n + 1` runs,
each of which is duplicate-free (`Nodup`). -/
theorem ds3_to_blocked [DecidableEq α] {l : List α} (hno : NoAdjEq l) (hds : IsDS3 l) :
    ∃ bs : List (List α),
      (∀ b ∈ bs, b.Nodup) ∧
      List.Sublist bs.flatten l ∧
      bs.length ≤ 2 * l.toFinset.card + 1 ∧
      l.length ≤ 2 * l.toFinset.card + bs.flatten.length := by
  let isMark (i : Fin l.length) : Bool :=
    decide ((∀ j : Fin l.length, l[j] = l[i] → i ≤ j) ∨
            (∀ j : Fin l.length, l[j] = l[i] → j ≤ i))
  let runs := splitAtMarks isMark (List.finRange l.length)
  obtain ⟨hlen, hsum, hsub_idx, hfalse, _, hcontig⟩ :=
    splitAtMarks_runs isMark (List.finRange l.length)
  -- Bound the number of marked positions by `2 * l.toFinset.card`!
  have hmark_le : ((List.finRange l.length).filter isMark).length ≤ 2 * l.toFinset.card := by
    let firstSet : Finset (Fin l.length) :=
      Finset.univ.filter (fun i ↦ ∀ j : Fin l.length, l[j] = l[i] → i ≤ j)
    let lastSet : Finset (Fin l.length) :=
      Finset.univ.filter (fun i ↦ ∀ j : Fin l.length, l[j] = l[i] → j ≤ i)
    have hfirst_le : firstSet.card ≤ l.toFinset.card := by
      have hinj : Set.InjOn (fun i : Fin l.length ↦ l[i]) (firstSet : Set (Fin l.length)) := by
        intro i hi j hj heq
        have h1 := (Finset.mem_filter.mp hi).2 j heq.symm
        have h2 := (Finset.mem_filter.mp hj).2 i heq
        exact le_antisymm h1 h2
      calc
        firstSet.card = (firstSet.image (fun i : Fin l.length ↦ l[i])).card :=
          (Finset.card_image_of_injOn hinj).symm
        _ ≤ l.toFinset.card := Finset.card_le_card (fun x hx ↦ by
            rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
            exact List.mem_toFinset.mpr (List.getElem_mem i.isLt))
    have hlast_le : lastSet.card ≤ l.toFinset.card := by
      have hinj : Set.InjOn (fun i : Fin l.length ↦ l[i]) (lastSet : Set (Fin l.length)) := by
        intro i hi j hj heq
        have h1 := (Finset.mem_filter.mp hi).2 j heq.symm
        have h2 := (Finset.mem_filter.mp hj).2 i heq
        exact le_antisymm h2 h1
      calc
        lastSet.card = (lastSet.image (fun i : Fin l.length ↦ l[i])).card :=
          (Finset.card_image_of_injOn hinj).symm
        _ ≤ l.toFinset.card := Finset.card_le_card (fun x hx ↦ by
            rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
            exact List.mem_toFinset.mpr (List.getElem_mem i.isLt))
    have hnd_filt : ((List.finRange l.length).filter isMark).Nodup :=
      (List.nodup_finRange l.length).filter _
    have hsub_u : ((List.finRange l.length).filter isMark).toFinset ⊆ firstSet ∪ lastSet := by
      intro i hi
      have h1 := (List.mem_filter.mp (List.mem_toFinset.mp hi)).2
      simp only [isMark, decide_eq_true_eq] at h1
      rw [Finset.mem_union]
      rcases h1 with hf | hl
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩)
    calc
      ((List.finRange l.length).filter isMark).length
          = ((List.finRange l.length).filter isMark).toFinset.card :=
            (List.toFinset_card_of_nodup hnd_filt).symm
      _ ≤ (firstSet ∪ lastSet).card := Finset.card_le_card hsub_u
      _ ≤ firstSet.card + lastSet.card := Finset.card_union_le _ _
      _ ≤ 2 * l.toFinset.card := by omega
  let bs := runs.map (fun r ↦ r.map (fun i : Fin l.length ↦ l[i]))
  have hbs_flat : bs.flatten = runs.flatten.map (fun i : Fin l.length ↦ l[i]) := by
    dsimp only [bs]
    induction runs with
    | nil => rfl
    | cons x xs _ => simp
  have hmap_finRange : (List.finRange l.length).map (fun i : Fin l.length ↦ l[i]) = l := by
    apply List.ext_getElem (by simp)
    intro i hi₁ hi₂
    simp
  refine ⟨bs, ?_, ?_, ?_, ?_⟩
  · -- Every run `r.map (l[·])` is `Nodup`!
    intro b hb
    rcases List.mem_map.mp hb with ⟨r, hr, rfl⟩
    obtain ⟨p, q, hpq⟩ := hcontig r hr
    have hr_val : ∀ (t : ℕ) (ht : t < r.length), (r[t]'ht).val = p.length + t := by
      intro t ht
      have hlen_all : p.length + r.length + q.length = l.length := by
        have := congrArg List.length hpq
        simp only [List.length_append, List.length_finRange] at this
        omega
      have h1 : (List.finRange l.length)[p.length + t]'(by rw [List.length_finRange]; omega) =
          r[t]'ht := by
        have hget : (p ++ r ++ q)[p.length + t]'(by simp only [List.length_append]; omega) =
            r[t]'ht := by
          rw [List.getElem_append_left (by simp only [List.length_append]; omega),
            List.getElem_append_right (by omega)]
          simp
        simpa [hpq] using hget
      have h2 :
          ((List.finRange l.length)[p.length + t]'(by rw [List.length_finRange]; omega)).val =
          p.length + t := by
        simp
      rw [← h1, h2]
    have hlt_absurd : ∀ (t₁ t₂ : Fin (r.map (fun i : Fin l.length ↦ l[i])).length),
        t₁ < t₂ → (r.map (fun i : Fin l.length ↦ l[i]))[t₁] =
          (r.map (fun i : Fin l.length ↦ l[i]))[t₂] → False := by
      intro t₁ t₂ hlt heq0
      have ht₁ : t₁.val < r.length := by simpa [List.length_map] using t₁.isLt
      have ht₂ : t₂.val < r.length := by simpa [List.length_map] using t₂.isLt
      have heq : l[r[t₁.val]'ht₁] = l[r[t₂.val]'ht₂] := by simpa using heq0
      have hval1 := hr_val t₁.val ht₁
      have hval2 := hr_val t₂.val ht₂
      have hstep : t₁.val + 1 < t₂.val := by
        by_contra hge
        have h2eq : t₂.val = t₁.val + 1 := by
          have : t₁.val < t₂.val := hlt; omega
        have hbad := hno (r[t₁.val]'ht₁).val (by omega)
        have hsame :
            l[(r[t₁.val]'ht₁).val + 1]'(by omega) =
            l[(r[t₂.val]'ht₂).val]'(r[t₂.val]'ht₂).isLt := by
          congr 1; omega
        exact hbad (heq.trans hsame.symm)
      let iMid := r[t₁.val + 1]'(by omega)
      have hmid_false : isMark iMid = false := hfalse r hr iMid (List.getElem_mem _)
      simp only [isMark, decide_eq_false_iff_not, not_or, not_forall, not_le] at hmid_false
      obtain ⟨⟨u, hu_eq, hu_lt⟩, ⟨v, hv_eq, hv_gt⟩⟩ := hmid_false
      have hmid_ne : l[r[t₁.val]'ht₁] ≠ l[iMid] := by
        have hbad := hno (r[t₁.val]'ht₁).val (by omega)
        have hsame : l[(r[t₁.val]'ht₁).val + 1]'(by omega) = l[iMid] := by
          congr 1; simp only [iMid]; rw [hr_val (t₁.val + 1) (by omega), hval1]; omega
        exact fun h ↦ hbad (h.trans hsame.symm)
      have hu_lt1 : u < r[t₁.val]'ht₁ := by
        have hvalM : iMid.val = (r[t₁.val]'ht₁).val + 1 := by
          simp only [iMid]; rw [hr_val (t₁.val + 1) (by omega), hval1]; omega
        have hne_u : u ≠ r[t₁.val]'ht₁ := fun h ↦ hmid_ne (h ▸ hu_eq)
        change u.val < (r[t₁.val]'ht₁).val
        have : u.val < iMid.val := hu_lt
        have : u.val ≠ (r[t₁.val]'ht₁).val := fun h ↦ hne_u (Fin.ext h)
        omega
      let occMid : Finset (Fin l.length) := Finset.univ.filter (fun j ↦ l[j] = l[iMid])
      have hocc_ne : occMid.Nonempty := ⟨iMid, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      let vMax := occMid.max' hocc_ne
      have hvMax_eq : l[vMax] = l[iMid] := (Finset.mem_filter.mp (Finset.max'_mem _ hocc_ne)).2
      have hvMax_mark : isMark vMax = true := by
        simp only [isMark, decide_eq_true_eq]
        right
        intro j hj
        exact Finset.le_max' occMid j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.trans hvMax_eq⟩)
      have hvMax_notin : vMax ∉ r := fun hmem ↦ by
        have := hfalse r hr vMax hmem; rw [hvMax_mark] at this; cases this
      have hvMax_gt_mid : iMid < vMax := lt_of_lt_of_le hv_gt
        (Finset.le_max' occMid v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_eq⟩))
      have hvMax_gt2 : r[t₂.val]'ht₂ < vMax := by
        by_contra hle
        push Not at hle
        have hvalM : iMid.val = p.length + (t₁.val + 1) := hr_val (t₁.val + 1) (by omega)
        have hge : p.length ≤ vMax.val := by
          have : iMid.val < vMax.val := hvMax_gt_mid; omega
        have hlt_r : vMax.val - p.length < r.length := by
          have : vMax.val ≤ (r[t₂.val]'ht₂).val := hle; omega
        have heq_r : r[vMax.val - p.length]'hlt_r = vMax := by
          apply Fin.ext
          rw [hr_val (vMax.val - p.length) hlt_r]; omega
        exact hvMax_notin (heq_r ▸ List.getElem_mem hlt_r)
      exact hds ⟨u, r[t₁.val]'ht₁, iMid, r[t₂.val]'ht₂, vMax, hu_lt1,
        by change (r[t₁.val]'ht₁).val < iMid.val; simp only [iMid]
           rw [hr_val (t₁.val + 1) (by omega), hval1]; omega,
        by change iMid.val < (r[t₂.val]'ht₂).val; simp only [iMid]
           rw [hr_val (t₁.val + 1) (by omega), hval2]; omega,
        hvMax_gt2, hu_eq, hvMax_eq.symm, heq, fun h ↦ hmid_ne (h.symm.trans hu_eq)⟩
    rw [List.nodup_iff_injective_getElem]
    intro t₁ t₂ heq
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · exact absurd heq (hlt_absurd t₁ t₂ hlt)
    · rfl
    · exact absurd heq.symm (hlt_absurd t₂ t₁ hgt)
  · rw [hbs_flat]
    simpa only [hmap_finRange] using hsub_idx.map (fun i : Fin l.length ↦ l[i])
  · simp only [bs, List.length_map, runs]; omega
  · rw [hbs_flat, List.length_map]
    dsimp only [runs]
    have hfr : (List.finRange l.length).length = l.length := List.length_finRange
    omega

/-! ### Comparison with `CslibFrontier`'s `Nat.ackermann` and `Nat.inverseAckermann` -/

/-- Scaled Ackermann block threshold `ackF k r = ackB (k + 1) r / 5`. -/
def ackF (k r : ℕ) : ℕ :=
  ackB (k + 1) r / 5

private theorem ackB_mono_right (k : ℕ) : Monotone (ackB k) := by
  intro r₁ r₂ hr
  induction k generalizing r₁ r₂ with
  | zero => simp only [ackB_zero, le_refl]
  | succ k ihk =>
    cases k with
    | zero =>
      simp only [show 0 + 1 = 1 from rfl, ackB_one]
      exact Nat.pow_le_pow_right (by norm_num) hr
    | succ k' =>
      have hstep : ∀ r, ackB (k' + 2) r ≤ ackB (k' + 2) (r + 1) := by
        intro r
        cases r with
        | zero =>
          rw [ackB_succ_succ_zero, show (0 + 1 : ℕ) = 1 from rfl, ackB_succ_succ_one]; omega
        | succ r' =>
          rw [ackB_succ_succ_succ_succ]
          exact Nat.le_mul_of_pos_right _ (ackB_pos _ _)
      exact monotone_nat_of_le_succ hstep hr

private theorem ackB_mono_left (r : ℕ) : ∀ {k₁ k₂}, 1 ≤ k₁ → k₁ ≤ k₂ → ackB k₁ r ≤ ackB k₂ r := by
  have hstep : ∀ k, 1 ≤ k → ∀ r, ackB k r ≤ ackB (k + 1) r := by
    intro k hk
    induction k with
    | zero => omega
    | succ k' ihk =>
      cases k' with
      | zero =>
        intro r
        induction r with
        | zero =>
          rw [show (0 + 1 : ℕ) = 1 from rfl, ackB_one, show (1 + 1 : ℕ) = 0 + 2 from rfl,
            ackB_succ_succ_zero]; simp
        | succ r' ihr =>
          cases r' with
          | zero =>
            rw [show (0 + 1 : ℕ) = 1 from rfl, ackB_one, show (1 + 1 : ℕ) = 0 + 2 from rfl,
              ackB_succ_succ_one]; norm_num
          | succ r'' =>
            rw [show (0 + 1 : ℕ) = 1 from rfl, ackB_one] at ihr ⊢
            rw [show (1 + 1 : ℕ) = 0 + 2 from rfl, ackB_succ_succ_succ_succ, ackB_one]
            have h10 : 10 ≤ ackB 2 (r'' + 1) := ten_le_ackB_succ_succ 0 (r'' + 1) (by omega)
            have h4 : 4 ≤ 2 ^ (ackB 2 (r'' + 1) / 5) := by
              have : 2 ≤ ackB 2 (r'' + 1) / 5 := by omega
              exact le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) this)
            have hpow : 2 ^ (r'' + 2) = 2 * 2 ^ (r'' + 1) := by rw [Nat.pow_succ]; ring
            rw [hpow]
            nlinarith
      | succ k'' =>
        intro r
        induction r with
        | zero =>
          rw [ackB_succ_succ_zero, show k'' + 1 + 1 + 1 = (k'' + 1) + 2 from rfl,
            ackB_succ_succ_zero]
        | succ r' ihr =>
          cases r' with
          | zero =>
            rw [ackB_succ_succ_one, show k'' + 1 + 1 + 1 = (k'' + 1) + 2 from rfl,
              ackB_succ_succ_one]
          | succ r'' =>
            rw [ackB_succ_succ_succ_succ, show k'' + 1 + 1 + 1 = (k'' + 1) + 2 from rfl,
              ackB_succ_succ_succ_succ]
            have h1 := ihk (by omega) (ackB (k'' + 2) (r'' + 1) / 5)
            have h2 := ackB_mono_right (k'' + 2) (Nat.div_le_div_right (c := 5) ihr)
            exact Nat.mul_le_mul ihr (le_trans h1 h2)
  intro k₁ k₂ h1 h12
  induction h12 with
  | refl => exact le_rfl
  | @step m hm ih => exact le_trans ih (hstep m (le_trans h1 hm) r)

private theorem ackF_mono_right (k : ℕ) : Monotone (ackF k) :=
  fun _ _ h ↦ Nat.div_le_div_right (ackB_mono_right (k + 1) h)

private theorem ackF_mono_left {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (r : ℕ) : ackF k₁ r ≤ ackF k₂ r :=
  Nat.div_le_div_right (ackB_mono_left r (by omega) (by omega))

private theorem ackF_step (k r : ℕ) (hr : 1 ≤ r) :
    ackF k (ackF (k + 1) r) ≤ ackF (k + 1) (r + 1) := by
  cases r with
  | zero => omega
  | succ r' =>
    simp only [ackF]
    rw [show k + 1 + 1 = k + 2 from rfl, ackB_succ_succ_succ_succ]
    set x := ackB (k + 2) (r' + 1)
    have hx : 10 ≤ x := ten_le_ackB_succ_succ k (r' + 1) (by omega)
    have hmul : 5 * (ackB (k + 1) (x / 5) / 5) ≤ x * ackB (k + 1) (x / 5) := by
      have h1 : 5 * (ackB (k + 1) (x / 5) / 5) ≤ ackB (k + 1) (x / 5) := Nat.mul_div_le _ 5
      nlinarith
    omega

private theorem ackF_iterate_le (k r m : ℕ) (hr : 1 ≤ r) :
    (ackF k)^[m] (ackF (k + 1) r) ≤ ackF (k + 1) (r + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact le_trans (ackF_mono_right k ih) (ackF_step k (r + m) (by omega))

private theorem ackF_zero_ge_linear (x : ℕ) (hx : 8 ≤ x) : 3 * x + 10 ≤ ackF 0 x := by
  simp only [ackF, show (0 + 1 : ℕ) = 1 from rfl, ackB_one]
  have haux : ∀ t, 5 * (3 * (t + 8) + 10) + 4 ≤ 2 ^ (t + 8) := by
    intro t
    induction t with
    | zero => norm_num
    | succ t ih =>
      rw [show t + 1 + 8 = (t + 8) + 1 by omega, Nat.pow_succ]
      omega
  have := haux (x - 8)
  rw [Nat.sub_add_cancel hx] at this
  omega

private theorem ackF_zero_ge_half (j : ℕ) : max 8 j ≤ ackF 0 (j / 2 + 6) := by
  simp only [ackF, show (0 + 1 : ℕ) = 1 from rfl, ackB_one]
  have haux : ∀ t, 5 * (2 * t + 8) + 4 ≤ 2 ^ (t + 6) := by
    intro t
    induction t with
    | zero => norm_num
    | succ t ih =>
      rw [show t + 1 + 6 = (t + 6) + 1 by omega, Nat.pow_succ]
      omega
  have := haux (j / 2)
  omega

/-- Direct comparison between `CslibFrontier`'s `Nat.ackermann` and `ackF`:
`Nat.ackermann (k + 1) j ≤ ackF k (3 * j + 10)` for all `k, j`. -/
theorem ackermann_le_ackF : ∀ k j, Nat.ackermann (k + 1) j ≤ ackF k (3 * j + 10) := by
  intro k
  induction k with
  | zero =>
    intro j
    rw [Nat.ackermann_one]
    have h1 := ackF_zero_ge_linear (3 * j + 10) (by omega)
    omega
  | succ k ih =>
    intro j
    rw [Nat.ackermann_succ]
    have hstep : ∀ x, 8 ≤ x → Nat.ackermann (k + 1) x ≤ (ackF k)^[2] x := by
      intro x hx
      calc
        Nat.ackermann (k + 1) x ≤ ackF k (3 * x + 10) := ih x
        _ ≤ ackF k (ackF 0 x) := ackF_mono_right k (ackF_zero_ge_linear x hx)
        _ ≤ ackF k (ackF k x) := ackF_mono_right k (ackF_mono_left (Nat.zero_le k) x)
        _ = (ackF k)^[2] x := rfl
    have hiter : ∀ m x, 8 ≤ x → (Nat.ackermann (k + 1))^[m] x ≤ (ackF k)^[2 * m] x := by
      intro m
      induction m with
      | zero => intro x _; simp
      | succ m ihm =>
        intro x hx
        have hx8 : 8 ≤ (Nat.ackermann (k + 1))^[m] x := by
          have hmono : ∀ t y, y ≤ (Nat.ackermann (k + 1))^[t] y := by
            intro t
            induction t with
            | zero => intro y; exact le_rfl
            | succ t iht =>
              intro y
              rw [Function.iterate_succ_apply']
              exact le_trans (iht y) (le_of_lt (Nat.lt_ackermann _ _))
          exact le_trans hx (hmono m x)
        rw [Function.iterate_succ_apply', show 2 * (m + 1) = 2 + 2 * m by omega,
          Function.iterate_add_apply]
        have h1 := hstep _ hx8
        have h2 :
            (ackF k)^[2] ((Nat.ackermann (k + 1))^[m] x) ≤ (ackF k)^[2] ((ackF k)^[2 * m] x) :=
          (ackF_mono_right k).iterate 2 (ihm x hx)
        exact le_trans h1 h2
    have hstart : max 8 j ≤ ackF (k + 1) (j / 2 + 6) :=
      le_trans (ackF_zero_ge_half j) (ackF_mono_left (Nat.zero_le _) _)
    have hmono_ack : Monotone ((Nat.ackermann (k + 1))^[j + 1]) :=
      (Nat.ackermann_monotone_right (k + 1)).iterate (j + 1)
    calc
      (Nat.ackermann (k + 1))^[j + 1] j
          ≤ (Nat.ackermann (k + 1))^[j + 1] (ackF (k + 1) (j / 2 + 6)) :=
            hmono_ack (le_trans (le_max_right 8 j) hstart)
      _ ≤ (ackF k)^[2 * (j + 1)] (ackF (k + 1) (j / 2 + 6)) :=
            hiter (j + 1) _ (le_trans (le_max_left 8 j) hstart)
      _ ≤ ackF (k + 1) ((j / 2 + 6) + 2 * (j + 1)) :=
            ackF_iterate_le k (j / 2 + 6) (2 * (j + 1)) (by omega)
      _ ≤ ackF (k + 1) (3 * j + 10) :=
            ackF_mono_right (k + 1) (by omega)

/-- **Davenport–Schinzel Order-3 Theorem (`λ_3(n) = O(n α(n))`)**:
Every `ababa`-free sequence `l` with no adjacent equal elements over at most `n` distinct symbols
has length at most `(4 * Nat.inverseAckermann n + 240) * n`. -/
theorem ds3_length_le_inverseAckermann [DecidableEq α] {l : List α} {n : ℕ}
    (hcard : l.toFinset.card ≤ n) (hno : NoAdjEq l) (hds : IsDS3 l) :
    l.length ≤ (4 * Nat.inverseAckermann n + 240) * n := by
  by_cases hn0 : n = 0
  · subst hn0
    cases l with
    | nil => simp
    | cons a rest =>
      have : 0 < (a :: rest).toFinset.card := Finset.card_pos.mpr ⟨a, by simp⟩
      omega
  obtain ⟨bs, hnd, hsub, hbs_len, hl_len⟩ := ds3_to_blocked hno hds
  set k := Nat.inverseAckermann n
  have hk1 : 1 ≤ k := Nat.one_le_inverseAckermann n
  have hlog : Nat.log 2 n + 1 < Nat.ackermann k 1 :=
    Nat.log_add_one_lt_ackermann_inverseAckermann n
  have hack_le : Nat.ackermann k 1 ≤ ackB k 13 / 5 := by
    obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [hk']
    simpa [ackF] using ackermann_le_ackF k' 1
  have h2n_le : bs.length ≤ ackB (k + 1) 15 := by
    have hpow : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have h1 : bs.length ≤ 2 ^ (Nat.log 2 n + 2) := by
      have : 2 * n + 1 ≤ 2 * 2 ^ (Nat.log 2 n + 1) := by omega
      rw [show 2 ^ (Nat.log 2 n + 2) = 2 * 2 ^ (Nat.log 2 n + 1) by rw [Nat.pow_succ]; ring]
      omega
    have h2 : Nat.log 2 n + 2 ≤ ackB k 13 / 5 := by omega
    have h3 : 2 ^ (Nat.log 2 n + 2) ≤ ackB 1 (ackB k 13 / 5) := by
      rw [ackB_one]
      exact Nat.pow_le_pow_right (by norm_num) h2
    have h4 : ackB 1 (ackB k 13 / 5) ≤ ackB k (ackB k 13 / 5) :=
      ackB_mono_left _ le_rfl hk1
    have h5 : ackB k (ackB k 13 / 5) ≤ ackB k (ackB (k + 1) 14 / 5) :=
      ackB_mono_right k (Nat.div_le_div_right
        (le_trans (ackB_mono_left 13 hk1 (Nat.le_succ k)) (ackB_mono_right (k + 1) (by omega))))
    have h6 : ackB k (ackB (k + 1) 14 / 5) ≤ ackB (k + 1) 15 := by
      obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [hk']
      conv_rhs => rw [show k' + 1 + 1 = k' + 2 from rfl, show (15 : ℕ) = 13 + 2 from rfl,
        ackB_succ_succ_succ_succ]
      exact Nat.le_mul_of_pos_left _ (ackB_pos _ _)
    exact le_trans h1 (le_trans h3 (le_trans h4 (le_trans h5 h6)))
  have hblk := ds3_blocked_length_le (k + 1) (by omega) 15 bs hnd (hds.sublist hsub) h2n_le
  have hbs_card : bs.flatten.toFinset.card ≤ n := by
    exact le_trans (Finset.card_le_card (fun x hx ↦
      List.mem_toFinset.mpr (hsub.subset (List.mem_toFinset.mp hx)))) hcard
  have h2n1 : bs.length ≤ 3 * n := by omega
  nlinarith

/-! ### Lower Envelopes of Affine Line Segments (`main.tex:854-868`) -/

/-- An affine function `t ↦ slope * t + intercept` active on a time interval `[tStart, tEnd]`,
modeling the `x`-coordinate of `ℓ_p(t)` (or `-r_q(t)`) during a point's lifetime in a kinetic
tournament subtree (`main.tex:856-860`). -/
@[ext]
structure AffineSegment where
  /-- Linear slope (e.g. `-p.weight / 2`). -/
  slope : ℝ
  /-- Intercept at `t = 0` (e.g. `p.x`). -/
  intercept : ℝ
  /-- Insertion time into the subtree. -/
  tStart : ℝ
  /-- Deletion / rebuild time from the subtree. -/
  tEnd : ℝ
  /-- Validity of the lifetime interval. -/
  tStart_le_tEnd : tStart ≤ tEnd

/-- Evaluation of an affine segment at time `t`. -/
@[expose] def AffineSegment.eval (s : AffineSegment) (t : ℝ) : ℝ :=
  s.slope * t + s.intercept

theorem AffineSegment.eval_eq (s : AffineSegment) (t : ℝ) :
    s.eval t = s.slope * t + s.intercept := by rfl

/-- Whether an affine segment is active at time `t`. -/
@[expose] def AffineSegment.activeAt (s : AffineSegment) (t : ℝ) : Prop :=
  s.tStart ≤ t ∧ t ≤ s.tEnd

/-- Tie-breaking strict order on active segments at time `t`: smaller value first, then smaller
index `i < j`. -/
@[expose] def segWinnerAt {k : ℕ} (segs : Fin k → AffineSegment) (t : ℝ) (i : Fin k) : Prop :=
  (segs i).activeAt t ∧
  ∀ j : Fin k, (segs j).activeAt t →
    (segs i).eval t < (segs j).eval t ∨ ((segs i).eval t = (segs j).eval t ∧ i ≤ j)

/-- **Geometric Bridge**: Along any strictly increasing sequence of sample times, the sequence of
lower-envelope winners of `k` affine line segments is `ababa`-free (`IsDS3`). -/
theorem lowerEnvelope_isDS3 {k : ℕ} (segs : Fin k → AffineSegment)
    {times : List ℝ} {winners : List (Fin k)}
    (hlen : times.length = winners.length)
    (hinc : times.Pairwise (· < ·))
    (hwin : ∀ idx (h : idx < times.length),
      segWinnerAt segs (times[idx]) (winners[idx]'(by omega))) :
    IsDS3 winners := by
  rintro ⟨i₁, i₂, i₃, i₄, i₅, h12, h23, h34, h45, h13, h35, h24, hne⟩
  set a := winners[i₁]
  set b := winners[i₂]
  have hpw := List.pairwise_iff_getElem.mp hinc
  have t12 : times[i₁.val]'(by omega) < times[i₂.val]'(by omega) :=
    hpw i₁.val i₂.val (by omega) (by omega) h12
  have t23 : times[i₂.val]'(by omega) < times[i₃.val]'(by omega) :=
    hpw i₂.val i₃.val (by omega) (by omega) h23
  have t34 : times[i₃.val]'(by omega) < times[i₄.val]'(by omega) :=
    hpw i₃.val i₄.val (by omega) (by omega) h34
  have t45 : times[i₄.val]'(by omega) < times[i₅.val]'(by omega) :=
    hpw i₄.val i₅.val (by omega) (by omega) h45
  have hw1 := hwin i₁.val (by omega)
  have hw2 := hwin i₂.val (by omega)
  have hw3 := hwin i₃.val (by omega)
  have hw4 := hwin i₄.val (by omega)
  have hw5 := hwin i₅.val (by omega)
  have ha1 : (segs a).activeAt (times[i₁.val]'(by omega)) := hw1.1
  have ha5 : (segs a).activeAt (times[i₅.val]'(by omega)) := by
    have : winners[i₅.val]'(i₅.isLt) = a := h35.symm.trans h13.symm
    simpa [this] using hw5.1
  have hb2 : (segs b).activeAt (times[i₂.val]'(by omega)) := hw2.1
  have hb4 : (segs b).activeAt (times[i₄.val]'(by omega)) := by
    have : winners[i₄.val]'(i₄.isLt) = b := h24.symm
    simpa [this] using hw4.1
  -- By convexity of intervals, `a` is active at `t₂, t₃, t₄` and `b` is active at `t₂, t₃, t₄`!
  have ha2 : (segs a).activeAt (times[i₂.val]'(by omega)) :=
    ⟨le_trans ha1.1 (le_of_lt t12), le_trans (le_of_lt (lt_trans t23 (lt_trans t34 t45))) ha5.2⟩
  have ha3 : (segs a).activeAt (times[i₃.val]'(by omega)) :=
    ⟨le_trans ha1.1 (le_of_lt (lt_trans t12 t23)), le_trans (le_of_lt (lt_trans t34 t45)) ha5.2⟩
  have ha4 : (segs a).activeAt (times[i₄.val]'(by omega)) :=
    ⟨le_trans ha1.1 (le_of_lt (lt_trans t12 (lt_trans t23 t34))), le_trans (le_of_lt t45) ha5.2⟩
  have hb3 : (segs b).activeAt (times[i₃.val]'(by omega)) :=
    ⟨le_trans hb2.1 (le_of_lt t23), le_trans (le_of_lt t34) hb4.2⟩
  -- Compare `g(t) = (segs a).eval t - (segs b).eval t` at `t₂ < t₃ < t₄`!
  set t2 := times[i₂.val]'(by omega)
  set t3 := times[i₃.val]'(by omega)
  set t4 := times[i₄.val]'(by omega)
  have h2_ba : (segs b).eval t2 < (segs a).eval t2 ∨
      ((segs b).eval t2 = (segs a).eval t2 ∧ b ≤ a) := hw2.2 a ha2
  have h3_ab : (segs a).eval t3 < (segs b).eval t3 ∨
      ((segs a).eval t3 = (segs b).eval t3 ∧ a ≤ b) := by
    have := hw3.2 b hb3
    rwa [show winners[i₃.val]'(i₃.isLt) = a from h13.symm] at this
  have h4_ba : (segs b).eval t4 < (segs a).eval t4 ∨
      ((segs b).eval t4 = (segs a).eval t4 ∧ b ≤ a) := by
    have := hw4.2 a ha4
    rwa [show winners[i₄.val]'(i₄.isLt) = b from h24.symm] at this
  -- Since `t₂ < t₃ < t₄`, `g(t) = (slope_a - slope_b) * t + (int_a - int_b)` is linear!
  -- By linearity, `(t₄ - t₂) * g(t₃) = (t₄ - t₃) * g(t₂) + (t₃ - t₂) * g(t₄)`.
  set ga2 := (segs a).eval t2 - (segs b).eval t2
  set ga3 := (segs a).eval t3 - (segs b).eval t3
  set ga4 := (segs a).eval t4 - (segs b).eval t4
  have hlin : (t4 - t2) * ga3 = (t4 - t3) * ga2 + (t3 - t2) * ga4 := by
    simp only [ga2, ga3, ga4, AffineSegment.eval]; ring
  have h2_ge : 0 ≤ ga2 := by
    simp only [ga2]; rcases h2_ba with h | ⟨h, _⟩ <;> linarith
  have h3_le : ga3 ≤ 0 := by
    simp only [ga3]; rcases h3_ab with h | ⟨h, _⟩ <;> linarith
  have h4_ge : 0 ≤ ga4 := by
    simp only [ga4]; rcases h4_ba with h | ⟨h, _⟩ <;> linarith
  have hpos1 : 0 < t4 - t3 := sub_pos.mpr t34
  have hpos2 : 0 < t3 - t2 := sub_pos.mpr t23
  have hpos3 : 0 < t4 - t2 := sub_pos.mpr (lt_trans t23 t34)
  -- Linearity forces `ga2 = ga3 = ga4 = 0`, contradicting `a ≠ b`.
  have hall0 : ga2 = 0 ∧ ga3 = 0 ∧ ga4 = 0 := by
    have hlhs : (t4 - t2) * ga3 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hpos3) h3_le
    have hrhs1 : 0 ≤ (t4 - t3) * ga2 := mul_nonneg (le_of_lt hpos1) h2_ge
    have hrhs2 : 0 ≤ (t3 - t2) * ga4 := mul_nonneg (le_of_lt hpos2) h4_ge
    have he1 : (t4 - t3) * ga2 = 0 := by linarith
    have he2 : (t3 - t2) * ga4 = 0 := by linarith
    have he3 : (t4 - t2) * ga3 = 0 := by linarith
    exact ⟨(mul_eq_zero.mp he1).resolve_left (ne_of_gt hpos1),
      (mul_eq_zero.mp he3).resolve_left (ne_of_gt hpos3),
      (mul_eq_zero.mp he2).resolve_left (ne_of_gt hpos2)⟩
  rcases h2_ba with h | ⟨_, hba⟩
  · linarith [hall0.1]
  · rcases h3_ab with h | ⟨_, hab⟩
    · linarith [hall0.2.1]
    · exact hne (le_antisymm hab hba)

/-- **Lower-Envelope Complexity Under Bounded Simultaneous Active Depth (`main.tex:856-862`)**:
If `k` affine segments have at most `n` segments simultaneously active at any single time `t`, then
any sequence of consecutive distinct lower-envelope winners has length at most
`(12 * Nat.inverseAckermann (2 * n) + 720) * k`. -/
theorem lowerEnvelope_events_le_depth {k n : ℕ} (hn : 1 ≤ n) (segs : Fin k → AffineSegment)
    (hdepth : ∀ (t : ℝ) (S : Finset (Fin k)), (∀ i ∈ S, (segs i).activeAt t) → S.card ≤ n)
    {times : List ℝ} {winners : List (Fin k)}
    (hlen : times.length = winners.length)
    (hinc : times.Pairwise (· < ·))
    (hno : NoAdjEq winners)
    (hwin : ∀ idx (h : idx < times.length),
      segWinnerAt segs (times[idx]) (winners[idx]'(by omega))) :
    winners.length ≤ (12 * Nat.inverseAckermann (2 * n) + 720) * k := by
  classical
  by_cases hkn : k ≤ 2 * n
  · -- Direct DS_3 bound on all `k` segments!
    have hds := lowerEnvelope_isDS3 segs hlen hinc hwin
    have hcard : winners.toFinset.card ≤ k :=
      le_trans (Finset.card_le_univ _) (by simp)
    have h1 := ds3_length_le_inverseAckermann hcard hno hds
    have hmono : Nat.inverseAckermann k ≤ Nat.inverseAckermann (2 * n) :=
      Nat.inverseAckermann_mono hkn
    nlinarith
  · -- Cut into epochs every `n` segment starts (`≤ 2 * n` active/starting segments per epoch).
    push Not at hkn
    -- Sort all `k` indices by non-decreasing `tStart`!
    let allIdxs : List (Fin k) :=
      (List.finRange k).mergeSort (fun i j ↦ decide ((segs i).tStart ≤ (segs j).tStart))
    have hall_perm : allIdxs.Perm (List.finRange k) := List.mergeSort_perm _ _
    have hall_len : allIdxs.length = k := hall_perm.length_eq.trans (List.length_finRange)
    have hall_sorted : allIdxs.Pairwise (fun i j ↦ (segs i).tStart ≤ (segs j).tStart) := by
      have hpw := List.pairwise_mergeSort
        (le := fun i j : Fin k ↦ decide ((segs i).tStart ≤ (segs j).tStart))
        (by intro a b c hab hbc; simp only [decide_eq_true_eq] at hab hbc ⊢; exact le_trans hab hbc)
        (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
        (List.finRange k)
      exact hpw.imp (by intro a b h; exact of_decide_eq_true h)
    -- Define `r = (k + n - 1) / n` epoch cut times `cutTime e = (segs (allIdxs[e * n])).tStart`.
    -- Partition `finRange times.length` by the largest `e < r` with `cutTime e ≤ times[idx]`.
    set r := (k + n - 1) / n
    have hr_pos : 1 ≤ r := by
      have : n ≤ k + n - 1 := by omega
      exact Nat.div_pos this (by omega)
    let cutIdx (e : ℕ) : ℕ := min (e * n) (k - 1)
    have hcutIdx_lt : ∀ e, cutIdx e < allIdxs.length := fun e ↦ by
      simp only [cutIdx]; rw [hall_len]; omega
    let cutTime (e : ℕ) : ℝ := (segs (allIdxs[cutIdx e]'(hcutIdx_lt e))).tStart
    have hget_eq : ∀ {i j : ℕ} (hi : i < allIdxs.length) (hj : j < allIdxs.length),
        i = j → (segs allIdxs[i]).tStart = (segs allIdxs[j]).tStart := fun _ _ h ↦ by
      subst h; rfl
    have hcut_mono : ∀ e₁ e₂, e₁ ≤ e₂ → cutTime e₁ ≤ cutTime e₂ := by
      intro e₁ e₂ h12
      have hle : cutIdx e₁ ≤ cutIdx e₂ := by
        simp only [cutIdx]; exact min_le_min (Nat.mul_le_mul_right n h12) le_rfl
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact le_of_eq (hget_eq (hcutIdx_lt e₁) (hcutIdx_lt e₂) heq)
      · exact (List.pairwise_iff_getElem.mp hall_sorted) _ _ (hcutIdx_lt e₁) (hcutIdx_lt e₂) hlt
    -- Assign each sample index `idx : Fin times.length` to epoch `e ∈ Fin r`!
    let epochSet (t : ℝ) : Finset (Fin r) :=
      (Finset.univ : Finset (Fin r)).filter (fun e ↦ cutTime e.val ≤ t)
    let epochOf (t : ℝ) : Fin r :=
      if h : (epochSet t).Nonempty then (epochSet t).max' h else ⟨0, hr_pos⟩
    have hepoch_spec : ∀ (t : ℝ),
        let e := epochOf t
        (e.val = 0 ∨ cutTime e.val ≤ t) ∧
        (e.val + 1 < r → t < cutTime (e.val + 1)) := by
      intro t
      dsimp only [epochOf]
      split_ifs with hne
      · set emax := (epochSet t).max' hne
        refine ⟨Or.inr (Finset.mem_filter.mp (Finset.max'_mem (epochSet t) hne)).2, fun hlt ↦ ?_⟩
        by_contra hge
        push Not at hge
        have hmem : (⟨emax.val + 1, hlt⟩ : Fin r) ∈ epochSet t :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
        have hle := Finset.le_max' (epochSet t) ⟨emax.val + 1, hlt⟩ hmem
        change emax.val + 1 ≤ emax.val at hle
        omega
      · refine ⟨Or.inl rfl, fun hlt ↦ ?_⟩
        by_contra hge
        push Not at hge
        exact hne ⟨⟨1, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩⟩
    -- Each epoch has at most `2 * n` distinct winner segments.
    let epochWinners (e : Fin r) : List (Fin k) :=
      ((List.finRange times.length).filter (fun idx ↦ decide (epochOf (times[idx]) = e))).map
        (fun idx ↦ winners[idx.val]'(by omega))
    have hepoch_card : ∀ e : Fin r, (epochWinners e).toFinset.card ≤ 2 * n := by
      intro e
      let aliveAtCut : Finset (Fin k) :=
        Finset.univ.filter (fun i ↦ (segs i).activeAt (cutTime e.val))
      let startedInEpoch : Finset (Fin k) :=
        ((allIdxs.drop (e.val * n)).take n).toFinset
      have hsub_u : (epochWinners e).toFinset ⊆ aliveAtCut ∪ startedInEpoch := by
        intro w hw
        rcases List.mem_map.mp (List.mem_toFinset.mp hw) with ⟨idx, hidx, hw_eq⟩
        have heq_e : epochOf (times[idx]) = e := of_decide_eq_true (List.mem_filter.mp hidx).2
        have hwin_idx := hwin idx.val idx.isLt
        rw [hw_eq] at hwin_idx
        have hact := hwin_idx.1
        obtain ⟨hlo, hhi⟩ := hepoch_spec (times[idx])
        rw [heq_e] at hlo hhi
        -- Find position `pos` of `w` in `allIdxs`!
        have hw_mem : w ∈ allIdxs := hall_perm.mem_iff.mpr (List.mem_finRange w)
        obtain ⟨pos, hpos, hpos_eq⟩ := List.mem_iff_getElem.mp hw_mem
        rw [Finset.mem_union]
        by_cases hpos_lt : pos < e.val * n
        · -- `w` started at or before `cutTime e.val`, and is active at `times[idx]`.
          left
          have he_pos : 0 < e.val := by
            by_contra he0; have : e.val = 0 := by omega
            simp [this] at hpos_lt
          have hlo' : cutTime e.val ≤ times[idx] := hlo.resolve_left (by omega)
          have hst_le : (segs w).tStart ≤ cutTime e.val := by
            rw [← hpos_eq]
            have hle_c : pos ≤ cutIdx e.val := by
              simp only [cutIdx]; rw [hall_len] at hpos; omega
            rcases eq_or_lt_of_le hle_c with heq | hlt
            · exact le_of_eq (hget_eq hpos (hcutIdx_lt e.val) heq)
            · exact (List.pairwise_iff_getElem.mp hall_sorted) pos (cutIdx e.val) hpos
                (hcutIdx_lt e.val) hlt
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst_le, le_trans hlo' hact.2⟩
        · -- `pos ≥ e.val * n`; show `pos < (e.val + 1) * n` so `w ∈ startedInEpoch`!
          right
          have hpos_upper : pos < e.val * n + n := by
            by_contra hge
            push Not at hge
            have hnext_lt : e.val + 1 < r := by
              rw [hall_len] at hpos
              have hle1 : (e.val + 1) * n ≤ pos := by nlinarith
              have hlt1 : (e.val + 1) * n < k := by omega
              have hmul : (e.val + 1) * n ≤ k + n - 1 := by omega
              have hdiv : e.val + 1 ≤ (k + n - 1) / n := (Nat.le_div_iff_mul_le (by omega)).mpr hmul
              by_contra hnot
              have heq_r : e.val + 1 = r := by omega
              have hrn1 : r * n < k := by rwa [← heq_r]
              have hdiv_bound : k + n - 1 < (r + 1) * n := by
                have := Nat.lt_mul_div_succ (k + n - 1) (by omega : 0 < n)
                rw [Nat.mul_comm] at this; exact this
              have hadd : (r + 1) * n = r * n + n := by ring
              omega
            have hcut_gt : times[idx] < cutTime (e.val + 1) := hhi hnext_lt
            have hcut_le_w : cutTime (e.val + 1) ≤ (segs w).tStart := by
              rw [← hpos_eq]
              have hle_c : cutIdx (e.val + 1) ≤ pos := by
                simp only [cutIdx]; rw [hall_len] at hpos
                have : (e.val + 1) * n ≤ pos := by nlinarith
                exact le_trans (min_le_left _ _) this
              rcases eq_or_lt_of_le hle_c with heq | hlt
              · exact le_of_eq (hget_eq (hcutIdx_lt (e.val + 1)) hpos heq)
              · exact (List.pairwise_iff_getElem.mp hall_sorted) (cutIdx (e.val + 1)) pos
                  (hcutIdx_lt (e.val + 1)) hpos hlt
            have hact1 : (segs w).tStart ≤ times[idx] := hact.1
            linarith
          rw [List.mem_toFinset]
          have hidx_take : pos - e.val * n < ((allIdxs.drop (e.val * n)).take n).length := by
            simp only [List.length_take, List.length_drop]; omega
          have heq_w : ((allIdxs.drop (e.val * n)).take n)[pos - e.val * n]'hidx_take = w := by
            rw [List.getElem_take, List.getElem_drop, ← hpos_eq]
            congr 1; omega
          rw [← heq_w]
          exact List.getElem_mem hidx_take
      have hcard1 : aliveAtCut.card ≤ n :=
        hdepth (cutTime e.val) aliveAtCut (fun i hi ↦ (Finset.mem_filter.mp hi).2)
      have hcard2 : startedInEpoch.card ≤ n := by
        calc
          startedInEpoch.card ≤ ((allIdxs.drop (e.val * n)).take n).length :=
            List.toFinset_card_le _
          _ ≤ n := List.length_take_le n _
      calc
        (epochWinners e).toFinset.card ≤ (aliveAtCut ∪ startedInEpoch).card :=
          Finset.card_le_card hsub_u
        _ ≤ aliveAtCut.card + startedInEpoch.card := Finset.card_union_le _ _
        _ ≤ 2 * n := by omega
    -- Each epoch's filtered indices are contiguous (since `epochOf` is monotone), giving `NoAdjEq`.
    have hepoch_mono : Monotone epochOf := by
      intro t₁ t₂ h12
      dsimp only [epochOf]
      split_ifs with h1 h2
      · apply Finset.max'_le
        intro e he
        have he2 : e ∈ epochSet t₂ :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans (Finset.mem_filter.mp he).2 h12⟩
        exact Finset.le_max' (epochSet t₂) e he2
      · exfalso
        obtain ⟨e, he⟩ := h1
        exact h2 ⟨e, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, le_trans (Finset.mem_filter.mp he).2 h12⟩⟩
      · exact Nat.zero_le _
      · exact le_rfl
    have hepoch_noAdj : ∀ e : Fin r, NoAdjEq (epochWinners e) := by
      intro e i hi
      let flt := (List.finRange times.length).filter (fun idx ↦ decide (epochOf (times[idx]) = e))
      have hi' : i + 1 < flt.length := by simpa [epochWinners, flt] using hi
      have hsub_f : List.Sublist flt (List.finRange times.length) := List.filter_sublist
      -- Show `flt[i + 1].val = flt[i].val + 1` (by monotonicity of `epochOf` on `times`)!
      have hlt_val : (flt[i]'(by omega)).val < (flt[i + 1]'hi').val := by
        have hpw_f : flt.Pairwise (· < ·) := (List.pairwise_lt_finRange times.length).sublist hsub_f
        exact (List.pairwise_iff_getElem.mp hpw_f) i (i + 1) (by omega) hi' (by omega)
      have heq_succ : (flt[i + 1]'hi').val = (flt[i]'(by omega)).val + 1 := by
        by_contra hne_s
        have hmid_lt : (flt[i]'(by omega)).val + 1 < (flt[i + 1]'hi').val := by omega
        let midIdx : Fin times.length := ⟨(flt[i]'(by omega)).val + 1, by omega⟩
        have hpw_t := List.pairwise_iff_getElem.mp hinc
        have ht1 : times[(flt[i]'(by omega)).val]'(flt[i]'(by omega)).isLt < times[midIdx] :=
          hpw_t _ _ _ _ (by simp [midIdx])
        have ht2 : times[midIdx] < times[(flt[i + 1]'hi').val]'(flt[i + 1]'hi').isLt :=
          hpw_t _ _ _ _ hmid_lt
        have hi0 : i < flt.length := by omega
        have he1 : epochOf (times[flt[i]'hi0]) = e :=
          of_decide_eq_true (List.mem_filter.mp (List.getElem_mem (l := flt) hi0)).2
        have he2 : epochOf (times[flt[i + 1]'hi']) = e :=
          of_decide_eq_true (List.mem_filter.mp (List.getElem_mem (l := flt) hi')).2
        have hmid_le : epochOf (times[midIdx]) ≤ e :=
          le_trans (hepoch_mono (le_of_lt ht2)) (le_of_eq he2)
        have hmid_ge : e ≤ epochOf (times[midIdx]) :=
          le_trans (le_of_eq he1.symm) (hepoch_mono (le_of_lt ht1))
        have hmid_e : epochOf (times[midIdx]) = e := le_antisymm hmid_le hmid_ge
        have hmid_mem : midIdx ∈ flt :=
          List.mem_filter.mpr ⟨List.mem_finRange midIdx, decide_eq_true hmid_e⟩
        obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hmid_mem
        have hpw_f : flt.Pairwise (· < ·) := (List.pairwise_lt_finRange times.length).sublist hsub_f
        have hget_lt : ∀ a b (ha : a < flt.length) (hb : b < flt.length),
            a < b → (flt[a]'ha).val < (flt[b]'hb).val :=
          fun a b ha hb hab ↦ (List.pairwise_iff_getElem.mp hpw_f) a b ha hb hab
        have hj_gt : i < j := by
          by_contra hle
          rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hlt
          · have : (flt[j]'hj).val = midIdx.val := congrArg Fin.val hj_eq
            simp only [midIdx] at this; omega
          · have := hget_lt j i hj (by omega) hlt
            rw [hj_eq] at this; simp only [midIdx] at this; omega
        have hj_lt : j < i + 1 := by
          by_contra hle
          rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hlt
          · have : (flt[i + 1]'hi').val = midIdx.val := congrArg Fin.val hj_eq
            simp only [midIdx] at this; omega
          · have := hget_lt (i + 1) j hi' hj hlt
            rw [hj_eq] at this; simp only [midIdx] at this; omega
        omega
      simp only [epochWinners, List.getElem_map]
      have hbad := hno (flt[i]'(by omega)).val (by omega)
      have hsame : winners[(flt[i]'(by omega)).val + 1]'(by omega) =
          winners[(flt[i + 1]'hi').val]'(by omega) := by congr 1; exact heq_succ.symm
      exact fun h ↦ hbad (h.trans hsame.symm)
    -- Every `epochWinners e` is a sublist of `winners`, hence `IsDS3`!
    have hds_all := lowerEnvelope_isDS3 segs hlen hinc hwin
    have hepoch_sub : ∀ e : Fin r, List.Sublist (epochWinners e) winners := by
      intro e
      have hmap :
          (List.finRange times.length).map (fun idx ↦ winners[idx.val]'(by omega)) = winners := by
        apply List.ext_getElem (by simp [hlen])
        intro i hi₁ hi₂
        simp
      rw [← hmap]
      exact List.filter_sublist.map _
    have hepoch_len : ∀ e : Fin r,
        (epochWinners e).length ≤ (4 * Nat.inverseAckermann (2 * n) + 240) * (2 * n) := fun e ↦
      ds3_length_le_inverseAckermann (hepoch_card e) (hepoch_noAdj e)
        (hds_all.sublist (hepoch_sub e))
    -- Sum lengths over all `e : Fin r`!
    have hsum_part : winners.length = ∑ e : Fin r, (epochWinners e).length := by
      have h1 : ∀ (ls : List (Fin times.length)),
          ls.length =
            ∑ e : Fin r, (ls.filter (fun idx ↦ decide (epochOf (times[idx]) = e))).length := by
        intro ls
        induction ls with
        | nil => simp
        | cons x xs ih =>
          rw [List.length_cons, ih]
          have hstep : ∑ e : Fin r,
              ((x :: xs).filter (fun idx ↦ decide (epochOf (times[idx]) = e))).length =
              (∑ e : Fin r,
                (xs.filter (fun idx ↦ decide (epochOf (times[idx]) = e))).length) + 1 := by
            have hite : ∀ e : Fin r,
                ((x :: xs).filter (fun idx ↦ decide (epochOf (times[idx]) = e))).length =
                (xs.filter (fun idx ↦ decide (epochOf (times[idx]) = e))).length +
                if e = epochOf (times[x]) then 1 else 0 := by
              intro e
              simp only [List.filter_cons]
              split_ifs with h1 h2 h2
              · simp
              · exact absurd (of_decide_eq_true h1).symm h2
              · exact absurd (decide_eq_true h2.symm) h1
              · simp
            simp_rw [hite, Finset.sum_add_distrib, Finset.sum_ite_eq']
            simp only [Finset.mem_univ, ↓reduceIte]
          omega
      rw [← hlen, ← List.length_finRange (n := times.length), h1]
      apply Finset.sum_congr rfl
      intro e _
      simp [epochWinners]
    have hsum_le : winners.length ≤ r * ((4 * Nat.inverseAckermann (2 * n) + 240) * (2 * n)) := by
      rw [hsum_part]
      calc
        ∑ e : Fin r, (epochWinners e).length
            ≤ ∑ _e : Fin r, (4 * Nat.inverseAckermann (2 * n) + 240) * (2 * n) :=
              Finset.sum_le_sum (fun e _ ↦ hepoch_len e)
        _ = r * ((4 * Nat.inverseAckermann (2 * n) + 240) * (2 * n)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hrn : r * n ≤ k + n - 1 := by
      rw [Nat.mul_comm]; exact Nat.mul_div_le (k + n - 1) n
    have h2rn : r * (2 * n) ≤ 3 * k := by
      have hmul : r * (2 * n) = 2 * (r * n) := by ring
      omega
    nlinarith

end Papers.arxiv_1706_10195
