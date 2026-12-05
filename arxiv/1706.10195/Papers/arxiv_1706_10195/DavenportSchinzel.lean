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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sublists
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Davenport–Schinzel Order-3 Bound and Lower Envelopes of Line Segments

Provides a self-contained proof under standard Lean axioms of the Hart–Sharir / Klazar / Nivasch
order-3 Davenport–Schinzel bound `λ_3(n) = O(n α(n))` using `Nat.inverseAckermann` from
`CslibFrontier.Foundations.Data.Nat.InverseAckermann`, together with the lower-envelope
complexity bound `O(k α(n))` for `k` affine line segments in `(t, x)`-space of maximum
simultaneous active depth `n` (`main.tex:854-868`, citing Agarwal et al. 2008).

## Main definitions

- `Papers.«arxiv-1706.10195».NoAdjEq`, `IsDS1`, `IsDS2`, `IsDS3`.
- `Papers.«arxiv-1706.10195».ackB`: Ackermann-scale block threshold sequence.
- `Papers.«arxiv-1706.10195».AffineSegment`, `AffineSegment.eval`, `AffineSegment.activeAt`.

## Main results

- `ds3_length_le_inverseAckermann`: every `DS(n, 3)` sequence has length
  `≤ (4 * Nat.inverseAckermann n + 240) * n`.
- `lowerEnvelope_isDS3`: any strictly increasing sequence of sample times on the lower envelope of
  affine line segments yields an `ababa`-free winner sequence.
- `lowerEnvelope_events_le_depth`: for `k` affine segments with at most `n` simultaneously active
  at any time, any sequence of distinct consecutive argmin winners has length
  `≤ C * k * Nat.inverseAckermann n`.
-/

public section

namespace Papers.arxiv_1706_10195

variable {α : Type*}

/-- Adjacent elements of a list are distinct (`a a` forbidden). -/
@[expose] def NoAdjEq (s : List α) : Prop :=
  ∀ (i : ℕ) (h : i + 1 < s.length), s[i] ≠ s[i + 1]

/-- A list is `aba`-free (order-1 Davenport–Schinzel alternation condition). -/
@[expose] def IsDS1 (s : List α) : Prop :=
  ¬ ∃ (i₁ i₂ i₃ : Fin s.length),
    i₁ < i₂ ∧ i₂ < i₃ ∧ s[i₁] = s[i₃] ∧ s[i₁] ≠ s[i₂]

/-- A list is `abab`-free (order-2 Davenport–Schinzel alternation condition). -/
@[expose] def IsDS2 (s : List α) : Prop :=
  ¬ ∃ (i₁ i₂ i₃ i₄ : Fin s.length),
    i₁ < i₂ ∧ i₂ < i₃ ∧ i₃ < i₄ ∧ s[i₁] = s[i₃] ∧ s[i₂] = s[i₄] ∧ s[i₁] ≠ s[i₂]

/-- A list is `ababa`-free (order-3 Davenport–Schinzel alternation condition). -/
@[expose] def IsDS3 (s : List α) : Prop :=
  ¬ ∃ (i₁ i₂ i₃ i₄ i₅ : Fin s.length),
    i₁ < i₂ ∧ i₂ < i₃ ∧ i₃ < i₄ ∧ i₄ < i₅ ∧
    s[i₁] = s[i₃] ∧ s[i₃] = s[i₅] ∧ s[i₂] = s[i₄] ∧ s[i₁] ≠ s[i₂]

/-- Every sublist `List.Sublist t s` admits a strictly increasing index embedding
`Fin t.length → Fin s.length` preserving entries. -/
theorem exists_sublist_emb {t s : List α} (h : List.Sublist t s) :
    ∃ f : Fin t.length → Fin s.length,
      StrictMono f ∧ ∀ i : Fin t.length, t[i] = s[f i] := by
  induction h with
  | slnil =>
    exact ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | cons a _ ih =>
    obtain ⟨f, hf, heq⟩ := ih
    refine ⟨fun i ↦ (f i).succ, fun i j hij ↦ Fin.succ_lt_succ_iff.mpr (hf hij), fun i ↦ ?_⟩
    simpa using heq i
  | cons_cons a _ ih =>
    obtain ⟨f, hf, heq⟩ := ih
    refine ⟨Fin.cases ⟨0, by simp⟩ (fun i ↦ (f i).succ), ?_, ?_⟩
    · intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact absurd hij (lt_irrefl _)
        | succ j' =>
          simp only [Fin.cases_zero, Fin.cases_succ]
          exact Fin.mk_lt_mk.mpr (Nat.zero_lt_succ _)
      | succ i' =>
        cases j using Fin.cases with
        | zero => exact absurd (Fin.mk_lt_mk.mp hij) (Nat.not_lt_zero _)
        | succ j' =>
          simp only [Fin.cases_succ, Fin.succ_lt_succ_iff] at hij ⊢
          exact hf hij
    · intro i
      cases i using Fin.cases with
      | zero => rfl
      | succ i' => simpa using heq i'

theorem IsDS1.sublist {t s : List α} (hsub : List.Sublist t s) (hs : IsDS1 s) : IsDS1 t := by
  obtain ⟨f, hf, heq⟩ := exists_sublist_emb hsub
  rintro ⟨i₁, i₂, i₃, h12, h23, h13, hne⟩
  exact hs ⟨f i₁, f i₂, f i₃, hf h12, hf h23, by rw [← heq, ← heq, h13],
    by rw [← heq, ← heq]; exact hne⟩

theorem IsDS2.sublist {t s : List α} (hsub : List.Sublist t s) (hs : IsDS2 s) : IsDS2 t := by
  obtain ⟨f, hf, heq⟩ := exists_sublist_emb hsub
  rintro ⟨i₁, i₂, i₃, i₄, h12, h23, h34, h13, h24, hne⟩
  exact hs ⟨f i₁, f i₂, f i₃, f i₄, hf h12, hf h23, hf h34,
    by rw [← heq, ← heq, h13], by rw [← heq, ← heq, h24], by rw [← heq, ← heq]; exact hne⟩

theorem IsDS3.sublist {t s : List α} (hsub : List.Sublist t s) (hs : IsDS3 s) : IsDS3 t := by
  obtain ⟨f, hf, heq⟩ := exists_sublist_emb hsub
  rintro ⟨i₁, i₂, i₃, i₄, i₅, h12, h23, h34, h45, h13, h35, h24, hne⟩
  exact hs ⟨f i₁, f i₂, f i₃, f i₄, f i₅, hf h12, hf h23, hf h34, hf h45,
    by rw [← heq, ← heq, h13], by rw [← heq, ← heq, h35], by rw [← heq, ← heq, h24],
    by rw [← heq, ← heq]; exact hne⟩

/-! ### Adjacent Deduplication and `DS_1`, `DS_2` Blocked Bounds -/

/-- Contract consecutive equal elements of a list. -/
def dedupAdj [DecidableEq α] : List α → List α
  | [] => []
  | [a] => [a]
  | a :: b :: rest => if a = b then dedupAdj (b :: rest) else a :: dedupAdj (b :: rest)

/-- Number of adjacent equal pairs `(s[i], s[i + 1])` in a list. -/
def adjEqCount [DecidableEq α] : List α → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (if a = b then 1 else 0) + adjEqCount (b :: rest)

theorem dedupAdj_sublist [DecidableEq α] (l : List α) : List.Sublist (dedupAdj l) l := by
  match l with
  | [] => exact List.Sublist.slnil
  | [a] => exact List.Sublist.refl _
  | a :: b :: rest =>
    unfold dedupAdj
    split_ifs
    · exact List.Sublist.cons a (dedupAdj_sublist (b :: rest))
    · exact List.Sublist.cons_cons a (dedupAdj_sublist (b :: rest))

theorem dedupAdj_head? [DecidableEq α] (l : List α) : (dedupAdj l).head? = l.head? := by
  match l with
  | [] => rfl
  | [a] => rfl
  | a :: b :: rest =>
    unfold dedupAdj
    split_ifs with hab
    · rw [dedupAdj_head?, hab]; rfl
    · rfl

theorem dedupAdj_noAdjEq [DecidableEq α] (l : List α) : NoAdjEq (dedupAdj l) := by
  match l with
  | [] => intro i h; simp [dedupAdj] at h
  | [a] => intro i h; simp [dedupAdj] at h
  | a :: b :: rest =>
    unfold dedupAdj
    split_ifs with hab
    · exact dedupAdj_noAdjEq (b :: rest)
    · have ih := dedupAdj_noAdjEq (b :: rest)
      intro i hi
      cases i with
      | zero =>
        have hhead : (dedupAdj (b :: rest)).head? = some b := dedupAdj_head? (b :: rest)
        obtain ⟨xs, hda⟩ := List.head?_eq_some_iff.mp hhead
        simpa [hda] using hab
      | succ j =>
        exact ih j (by simpa using hi)

theorem length_eq_dedupAdj_add_adjEqCount [DecidableEq α] (l : List α) :
    l.length = (dedupAdj l).length + adjEqCount l := by
  match l with
  | [] => rfl
  | [a] => rfl
  | a :: b :: rest =>
    have ih := length_eq_dedupAdj_add_adjEqCount (b :: rest)
    unfold dedupAdj adjEqCount
    split_ifs <;> simp only [List.length_cons] at ih ⊢ <;> omega

theorem adjEqCount_eq_zero_of_nodup [DecidableEq α] {l : List α} (h : l.Nodup) :
    adjEqCount l = 0 := by
  match l with
  | [] => rfl
  | [a] => rfl
  | a :: b :: rest =>
    rw [List.nodup_cons] at h
    have hab : a ≠ b := fun heq ↦ h.1 (by simp [heq])
    simp [adjEqCount, hab, adjEqCount_eq_zero_of_nodup h.2]

theorem adjEqCount_append_le [DecidableEq α] (l₁ l₂ : List α) :
    adjEqCount (l₁ ++ l₂) ≤ adjEqCount l₁ + 1 + adjEqCount l₂ := by
  induction l₁ with
  | nil => simp [adjEqCount]
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases l₂ with
      | nil => simp [adjEqCount]
      | cons b tl =>
        simp only [List.singleton_append, adjEqCount]
        split_ifs <;> omega
    | cons b tl =>
      simp only [List.cons_append, adjEqCount] at ih ⊢
      split_ifs <;> omega

theorem adjEqCount_flatten_le [DecidableEq α] {bs : List (List α)}
    (hnd : ∀ b ∈ bs, b.Nodup) : adjEqCount bs.flatten ≤ bs.length := by
  induction bs with
  | nil => simp [adjEqCount]
  | cons b rest ih =>
    simp only [List.flatten_cons, List.length_cons]
    have hb0 : adjEqCount b = 0 := adjEqCount_eq_zero_of_nodup (hnd b (by simp))
    have hrest : adjEqCount rest.flatten ≤ rest.length :=
      ih (fun x hx ↦ hnd x (by simp [hx]))
    have happ := adjEqCount_append_le b rest.flatten
    omega

private theorem adjEqCount_eq_zero_of_noAdjEq [DecidableEq α] :
    ∀ (xs : List α), NoAdjEq xs → adjEqCount xs = 0
  | [], _ => rfl
  | [_], _ => rfl
  | x :: y :: rest, hxs => by
    have hxy : x ≠ y := hxs 0 (by simp)
    have hrest : NoAdjEq (y :: rest) := fun i hi ↦ hxs (i + 1) (by simpa using hi)
    simp [adjEqCount, hxy, adjEqCount_eq_zero_of_noAdjEq (y :: rest) hrest]

/-- Any `aba`-free list with no adjacent equal elements has pairwise distinct elements. -/
theorem nodup_of_isDS1_noAdjEq {l : List α} (hno : NoAdjEq l) (hds : IsDS1 l) : l.Nodup := by
  have hlt_absurd : ∀ i j : Fin l.length, i < j → l[i] = l[j] → False := by
    intro i j hlt heq
    have hstep : i.val + 1 < j.val := by
      by_contra hge
      have heq1 : j.val = i.val + 1 := by
        have : i.val < j.val := hlt; omega
      have hbad := hno i.val (by omega)
      have hsame : l[i.val + 1]'(by omega) = l[j.val]'j.isLt := by congr 1; exact heq1.symm
      exact hbad (heq.trans hsame.symm)
    exact hds ⟨i, ⟨i.val + 1, by omega⟩, j, Fin.mk_lt_mk.mpr (by omega),
      Fin.mk_lt_mk.mpr hstep, heq, hno i.val (by omega)⟩
  rw [List.nodup_iff_injective_getElem]
  intro i j heq
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd heq (hlt_absurd i j hlt)
  · rfl
  · exact absurd heq.symm (hlt_absurd j i hgt)

/-- Any `aba`-free sequence partitioned into `Nodup` blocks has length at most `n + m`. -/
theorem ds1_blocked_length_le [DecidableEq α] {bs : List (List α)}
    (hnd : ∀ b ∈ bs, b.Nodup) (hds : IsDS1 bs.flatten) :
    bs.flatten.length ≤ bs.flatten.toFinset.card + bs.length := by
  have hsub := dedupAdj_sublist bs.flatten
  have hnd' : (dedupAdj bs.flatten).Nodup :=
    nodup_of_isDS1_noAdjEq (dedupAdj_noAdjEq bs.flatten) (hds.sublist hsub)
  have hlen1 : (dedupAdj bs.flatten).length ≤ bs.flatten.toFinset.card := by
    rw [← List.toFinset_card_of_nodup hnd']
    exact Finset.card_le_card (fun x hx ↦
      List.mem_toFinset.mpr (hsub.subset (List.mem_toFinset.mp hx)))
  have hlen2 := length_eq_dedupAdj_add_adjEqCount bs.flatten
  have hadj := adjEqCount_flatten_le hnd
  omega

/-- Every `abab`-free list with no adjacent equal elements has length at most `2 * n`. -/
theorem ds2_noAdjEq_length_le [DecidableEq α] :
    ∀ n (l : List α), l.toFinset.card ≤ n → NoAdjEq l → IsDS2 l → l.length ≤ 2 * n := by
  intro n
  induction n with
  | zero =>
    intro l hcard _ _
    cases l with
    | nil => simp
    | cons a rest =>
      have : a ∈ (a :: rest).toFinset := by simp
      have hpos : 0 < (a :: rest).toFinset.card := Finset.card_pos.mpr ⟨a, this⟩
      omega
  | succ n ih =>
    intro l hcard hno hds
    by_cases hnil : l = []
    · subst hnil; simp
    -- Pick a symbol `a` in `l` minimizing its span `last(a) - first(a)`!
    have hpos : 0 < l.length := List.length_pos_iff.mpr hnil
    let indicesOf (a : α) : Finset (Fin l.length) := Finset.univ.filter (fun i ↦ l[i] = a)
    have hne_idx : ∀ a ∈ l.toFinset, (indicesOf a).Nonempty := by
      intro a ha
      obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp ha)
      exact ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩⟩
    let span (a : α) : ℕ :=
      if h : (indicesOf a).Nonempty then
        ((indicesOf a).max' h : ℕ) - ((indicesOf a).min' h : ℕ)
      else 0
    have hne_fin : l.toFinset.Nonempty := by
      cases l with
      | nil => exact absurd rfl hnil
      | cons x _ => exact ⟨x, by simp⟩
    obtain ⟨a, ha_mem, ha_min⟩ := Finset.exists_min_image l.toFinset span hne_fin
    have ha_ne : (indicesOf a).Nonempty := hne_idx a ha_mem
    set iFirst := (indicesOf a).min' ha_ne
    set iLast := (indicesOf a).max' ha_ne
    have hfirst_eq : l[iFirst] = a := (Finset.mem_filter.mp (Finset.min'_mem _ ha_ne)).2
    have hlast_eq : l[iLast] = a := (Finset.mem_filter.mp (Finset.max'_mem _ ha_ne)).2
    -- Prove `iFirst = iLast` (so `a` appears uniquely in `l`)!
    have huniq : iFirst = iLast := by
      by_contra hne_fl
      have hfl_lt : (iFirst : ℕ) < (iLast : ℕ) :=
        lt_of_le_of_ne (Finset.min'_le _ _ (Finset.max'_mem _ ha_ne))
          (fun h ↦ hne_fl (Fin.ext h))
      have hmid_lt : (iFirst : ℕ) + 1 < (iLast : ℕ) := by
        by_contra hge
        have heq1 : (iLast : ℕ) = (iFirst : ℕ) + 1 := by omega
        have hbad := hno (iFirst : ℕ) (by omega)
        have h1 : l[(iFirst : ℕ)] = a := hfirst_eq
        have h2 : l[(iFirst : ℕ) + 1] = a := by
          simpa [heq1] using hlast_eq
        exact hbad (h1.trans h2.symm)
      let jMid : Fin l.length := ⟨(iFirst : ℕ) + 1, by omega⟩
      set b := l[jMid]
      have hba : a ≠ b := by
        rw [← hfirst_eq]
        exact hno (iFirst : ℕ) (by omega)
      have hb_mem : b ∈ l.toFinset := List.mem_toFinset.mpr (List.getElem_mem _)
      have hb_ne : (indicesOf b).Nonempty := hne_idx b hb_mem
      set jFirst := (indicesOf b).min' hb_ne
      set jLast := (indicesOf b).max' hb_ne
      have hjFirst_eq : l[jFirst] = b := (Finset.mem_filter.mp (Finset.min'_mem _ hb_ne)).2
      have hjLast_eq : l[jLast] = b := (Finset.mem_filter.mp (Finset.max'_mem _ hb_ne)).2
      have hj_gt : iFirst < jFirst := by
        by_contra hle
        push Not at hle
        have hlt' : jFirst < iFirst := lt_of_le_of_ne hle (fun h ↦
          hba (hfirst_eq.symm.trans
            ((congrArg (fun k : Fin l.length ↦ l[k]) h).symm.trans hjFirst_eq)))
        exact hds ⟨jFirst, iFirst, jMid, iLast, hlt',
          by change (iFirst : ℕ) < (jMid : ℕ); simp only [jMid]; omega,
          by change (jMid : ℕ) < (iLast : ℕ); simp only [jMid]; omega,
          hjFirst_eq, hfirst_eq.trans hlast_eq.symm,
          by rw [hjFirst_eq, hfirst_eq]; exact hba.symm⟩
      have hj_lt : jLast < iLast := by
        by_contra hle
        push Not at hle
        have hlt' : iLast < jLast := lt_of_le_of_ne hle (fun h ↦
          hba (hlast_eq.symm.trans
            ((congrArg (fun k : Fin l.length ↦ l[k]) h).trans hjLast_eq)))
        exact hds ⟨iFirst, jMid, iLast, jLast,
          by change (iFirst : ℕ) < (jMid : ℕ); simp only [jMid]; omega,
          by change (jMid : ℕ) < (iLast : ℕ); simp only [jMid]; omega,
          hlt', hfirst_eq.trans hlast_eq.symm,
          hjLast_eq.symm, by rw [hfirst_eq]; exact hba⟩
      have hspan_le := ha_min b hb_mem
      simp only [span, ha_ne, hb_ne, ↓reduceDIte] at hspan_le
      have h1 : (iFirst : ℕ) < (jFirst : ℕ) := hj_gt
      have h2 : (jLast : ℕ) < (iLast : ℕ) := hj_lt
      have h3 : (jFirst : ℕ) ≤ (jLast : ℕ) := Finset.min'_le _ _ (Finset.max'_mem _ hb_ne)
      omega
    -- Split `l = l₁ ++ [a] ++ l₂` where `a ∉ l₁` and `a ∉ l₂`!
    let l₁ := l.take (iFirst : ℕ)
    let l₂ := l.drop ((iFirst : ℕ) + 1)
    have hl_split : l = l₁ ++ a :: l₂ := by
      have h1 := List.take_append_drop (iFirst : ℕ) l
      have h2 : l.drop (iFirst : ℕ) = l[(iFirst : ℕ)] :: l.drop ((iFirst : ℕ) + 1) :=
        List.drop_eq_getElem_cons iFirst.isLt
      have hfeq : l[(iFirst : ℕ)]'iFirst.isLt = a := hfirst_eq
      rw [← h1, h2, hfeq]
    have ha_not_mem : a ∉ l₁ ++ l₂ := by
      intro hmem
      rcases List.mem_append.mp hmem with h1 | h2
      · obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp h1
        have hklt : k < (iFirst : ℕ) := by
          simp only [l₁, List.length_take] at hk; omega
        have hlk : l[k]'(by omega) = a := by
          simpa [l₁, List.getElem_take] using hkeq
        have hmem_idx : (⟨k, by omega⟩ : Fin l.length) ∈ indicesOf a :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlk⟩
        have hle := Finset.min'_le _ _ hmem_idx
        change (iFirst : ℕ) ≤ k at hle
        omega
      · obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp h2
        have hklt : (iFirst : ℕ) + 1 + k < l.length := by
          simp only [l₂, List.length_drop] at hk; omega
        have hlk : l[(iFirst : ℕ) + 1 + k]'hklt = a := by
          simpa [l₂, List.getElem_drop] using hkeq
        have hmem_idx : (⟨(iFirst : ℕ) + 1 + k, hklt⟩ : Fin l.length) ∈ indicesOf a :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlk⟩
        have hle := Finset.le_max' _ _ hmem_idx
        change (iFirst : ℕ) + 1 + k ≤ (iLast : ℕ) at hle
        rw [← huniq] at hle
        omega
    have hsub12 : List.Sublist (l₁ ++ l₂) l := by
      rw [hl_split]
      exact List.Sublist.append (List.Sublist.refl l₁) (List.Sublist.cons a (List.Sublist.refl l₂))
    let l' := dedupAdj (l₁ ++ l₂)
    have hsub' : List.Sublist l' l := (dedupAdj_sublist _).trans hsub12
    have hcard' : l'.toFinset.card ≤ n := by
      have hss : l'.toFinset ⊆ l.toFinset.erase a := by
        intro x hx
        rw [Finset.mem_erase]
        have hx12 : x ∈ l₁ ++ l₂ := (dedupAdj_sublist _).subset (List.mem_toFinset.mp hx)
        exact ⟨fun hxa ↦ ha_not_mem (hxa ▸ hx12), List.mem_toFinset.mpr (hsub12.subset hx12)⟩
      have herase : (l.toFinset.erase a).card = l.toFinset.card - 1 :=
        Finset.card_erase_of_mem ha_mem
      have hle := Finset.card_le_card hss
      have hpos_card : 1 ≤ l.toFinset.card := Finset.card_pos.mpr ⟨a, ha_mem⟩
      omega
    have hno₁ : adjEqCount l₁ = 0 := by
      apply adjEqCount_eq_zero_of_noAdjEq l₁
      intro i hi
      have hilt : i + 1 < l.length := by simp only [l₁, List.length_take] at hi; omega
      simpa [l₁, List.getElem_take] using hno i hilt
    have hno₂ : adjEqCount l₂ = 0 := by
      apply adjEqCount_eq_zero_of_noAdjEq l₂
      intro i hi
      have hilt : (iFirst : ℕ) + 1 + i + 1 < l.length := by
        simp only [l₂, List.length_drop] at hi; omega
      have h1 := hno ((iFirst : ℕ) + 1 + i) hilt
      simpa [l₂, List.getElem_drop, Nat.add_assoc] using h1
    have hadj12 : adjEqCount (l₁ ++ l₂) ≤ 1 := by
      have := adjEqCount_append_le l₁ l₂; omega
    have hlen_l' : (dedupAdj (l₁ ++ l₂)).length ≤ 2 * n :=
      ih l' hcard' (dedupAdj_noAdjEq _) (hds.sublist hsub')
    have hlen_eq := length_eq_dedupAdj_add_adjEqCount (l₁ ++ l₂)
    have hlen_split : l.length = (l₁ ++ l₂).length + 1 := by
      rw [hl_split]; simp; omega
    omega

/-- Any `abab`-free sequence partitioned into `Nodup` blocks has length at most `2 * n + m`. -/
theorem ds2_blocked_length_le [DecidableEq α] {bs : List (List α)}
    (hnd : ∀ b ∈ bs, b.Nodup) (hds : IsDS2 bs.flatten) :
    bs.flatten.length ≤ 2 * bs.flatten.toFinset.card + bs.length := by
  have hsub := dedupAdj_sublist bs.flatten
  have hcard : (dedupAdj bs.flatten).toFinset.card ≤ bs.flatten.toFinset.card :=
    Finset.card_le_card (fun x hx ↦
      List.mem_toFinset.mpr (hsub.subset (List.mem_toFinset.mp hx)))
  have hlen1 := ds2_noAdjEq_length_le _ _ hcard (dedupAdj_noAdjEq _) (hds.sublist hsub)
  have hlen2 := length_eq_dedupAdj_add_adjEqCount bs.flatten
  have hadj := adjEqCount_flatten_le hnd
  omega

/-! ### Blocked `DS_3` Ackermann Recursion -/

/-- Split a list into contiguous nonempty chunks of length at most `b`. -/
def chunkList {β : Type*} (b : ℕ) (hb : 0 < b) : List β → List (List β)
  | [] => []
  | x :: xs =>
    have _hlt : ((x :: xs).drop b).length < (x :: xs).length := by
      simp only [List.length_drop, List.length_cons]; omega
    (x :: xs).take b :: chunkList b hb ((x :: xs).drop b)
termination_by l => l.length

theorem chunkList_flatten {β : Type*} (b : ℕ) (hb : 0 < b) (l : List β) :
    (chunkList b hb l).flatten = l := by
  suffices ∀ n (xs : List β), xs.length = n → (chunkList b hb xs).flatten = xs from
    this l.length l rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro xs hlen
    cases xs with
    | nil => simp [chunkList]
    | cons x rest =>
      unfold chunkList
      have hlt : ((x :: rest).drop b).length < n := by
        simp only [List.length_drop, List.length_cons] at hlen ⊢; omega
      rw [List.flatten_cons, ih _ hlt _ rfl, List.take_append_drop]

theorem chunkList_mem_length_le {β : Type*} (b : ℕ) (hb : 0 < b) (l : List β) :
    ∀ g ∈ chunkList b hb l, g.length ≤ b := by
  suffices ∀ n (xs : List β), xs.length = n → ∀ g ∈ chunkList b hb xs, g.length ≤ b from
    this l.length l rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro xs hlen g hg
    cases xs with
    | nil => simp [chunkList] at hg
    | cons x rest =>
      unfold chunkList at hg
      rcases List.mem_cons.mp hg with rfl | hg'
      · exact List.length_take_le b (x :: rest)
      · have hlt : ((x :: rest).drop b).length < n := by
          simp only [List.length_drop, List.length_cons] at hlen ⊢; omega
        exact ih _ hlt _ rfl g hg'

theorem chunkList_length_le {β : Type*} (b : ℕ) (hb : 0 < b) (l : List β) :
    ∀ m, l.length ≤ b * m → (chunkList b hb l).length ≤ m := by
  suffices ∀ n (xs : List β), xs.length = n → ∀ m, xs.length ≤ b * m →
      (chunkList b hb xs).length ≤ m from this l.length l rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro xs hlen m hm
    cases xs with
    | nil => simp [chunkList]
    | cons x rest =>
      cases m with
      | zero => simp at hm
      | succ m' =>
        unfold chunkList
        rw [List.length_cons]
        have hlt : ((x :: rest).drop b).length < n := by
          simp only [List.length_drop, List.length_cons] at hlen ⊢; omega
        have hdrop : ((x :: rest).drop b).length ≤ b * m' := by
          simp only [List.length_drop, List.length_cons] at hm ⊢
          rw [Nat.mul_succ] at hm; omega
        exact Nat.succ_le_succ (ih _ hlt _ rfl m' hdrop)

theorem chunkList_mul_length_le {β : Type*} (b : ℕ) (hb : 0 < b) (l : List β) :
    b * (chunkList b hb l).length ≤ l.length + b := by
  suffices ∀ n (xs : List β), xs.length = n → b * (chunkList b hb xs).length ≤ xs.length + b from
    this l.length l rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro xs hlen
    cases xs with
    | nil => simp [chunkList]
    | cons x rest =>
      unfold chunkList
      rw [List.length_cons, Nat.mul_succ]
      by_cases hle : (x :: rest).length ≤ b
      · have hdrop : (x :: rest).drop b = [] := List.drop_eq_nil_of_le hle
        simp [hdrop, chunkList]
      · have hlt : ((x :: rest).drop b).length < n := by
          simp only [List.length_drop, List.length_cons] at hlen ⊢; omega
        have hih := ih _ hlt _ rfl
        simp only [List.length_drop] at hih
        omega

/-- Keep the first occurrence of every element in `l` not already in `seen`, preserving order. -/
def keepFirstAux [DecidableEq α] (seen : List α) : List α → List α
  | [] => []
  | a :: rest =>
    if a ∈ seen then keepFirstAux seen rest
    else a :: keepFirstAux (a :: seen) rest

/-- Deduplicate a list by retaining the first occurrence of each distinct element in order. -/
def keepFirst [DecidableEq α] (l : List α) : List α :=
  keepFirstAux [] l

theorem keepFirstAux_sublist [DecidableEq α] (seen l : List α) :
    List.Sublist (keepFirstAux seen l) l := by
  induction l generalizing seen with
  | nil => exact List.Sublist.slnil
  | cons a rest ih =>
    unfold keepFirstAux
    split_ifs
    · exact List.Sublist.cons a (ih seen)
    · exact List.Sublist.cons_cons a (ih (a :: seen))

theorem mem_keepFirstAux_iff [DecidableEq α] (seen l : List α) (x : α) :
    x ∈ keepFirstAux seen l ↔ x ∈ l ∧ x ∉ seen := by
  induction l generalizing seen with
  | nil => simp [keepFirstAux]
  | cons a rest ih =>
    unfold keepFirstAux
    split_ifs with ha
    · rw [ih seen]
      simp only [List.mem_cons]
      constructor
      · rintro ⟨hx, hns⟩; exact ⟨Or.inr hx, hns⟩
      · rintro ⟨rfl | hx, hns⟩
        · exact absurd ha hns
        · exact ⟨hx, hns⟩
    · simp only [List.mem_cons, ih (a :: seen), not_or]
      constructor
      · rintro (rfl | ⟨hx, _, hns⟩)
        · exact ⟨Or.inl rfl, ha⟩
        · exact ⟨Or.inr hx, hns⟩
      · rintro ⟨rfl | hx, hns⟩
        · exact Or.inl rfl
        · by_cases hxa : x = a
          · exact Or.inl hxa
          · exact Or.inr ⟨hx, hxa, hns⟩

theorem keepFirstAux_nodup [DecidableEq α] (seen l : List α) : (keepFirstAux seen l).Nodup := by
  induction l generalizing seen with
  | nil => simp [keepFirstAux]
  | cons a rest ih =>
    unfold keepFirstAux
    split_ifs
    · exact ih seen
    · rw [List.nodup_cons]
      refine ⟨?_, ih (a :: seen)⟩
      rw [mem_keepFirstAux_iff]
      simp

theorem keepFirst_sublist [DecidableEq α] (l : List α) : List.Sublist (keepFirst l) l :=
  keepFirstAux_sublist [] l

theorem keepFirst_nodup [DecidableEq α] (l : List α) : (keepFirst l).Nodup :=
  keepFirstAux_nodup [] l

theorem mem_keepFirst_iff [DecidableEq α] (l : List α) (x : α) :
    x ∈ keepFirst l ↔ x ∈ l := by
  simpa [keepFirst] using mem_keepFirstAux_iff [] l x

theorem keepFirst_length_eq_card [DecidableEq α] (l : List α) :
    (keepFirst l).length = l.toFinset.card := by
  rw [← List.toFinset_card_of_nodup (keepFirst_nodup l)]
  congr 1
  ext x
  simp [mem_keepFirst_iff]

/-- Ackermann-scale threshold function `ackB k r` governing the block count in the blocked `DS_3`
recursion (`ackB 1 r = 2^r`, `ackB (k + 2) (r + 2) = b * ackB (k + 1) (b / 5)`). -/
def ackB : ℕ → ℕ → ℕ
  | 0, _ => 1
  | 1, r => 2 ^ r
  | _ + 2, 0 => 1
  | _ + 2, 1 => 10
  | k + 2, r + 2 =>
    let b := ackB (k + 2) (r + 1)
    b * ackB (k + 1) (b / 5)

theorem ackB_zero (r : ℕ) : ackB 0 r = 1 := by simp [ackB]

theorem ackB_one (r : ℕ) : ackB 1 r = 2 ^ r := by simp [ackB]

theorem ackB_succ_succ_zero (k : ℕ) : ackB (k + 2) 0 = 1 := by simp [ackB]

theorem ackB_succ_succ_one (k : ℕ) : ackB (k + 2) 1 = 10 := by simp [ackB]

theorem ackB_succ_succ_succ_succ (k r : ℕ) :
    ackB (k + 2) (r + 2) = ackB (k + 2) (r + 1) * ackB (k + 1) (ackB (k + 2) (r + 1) / 5) := by
  simp [ackB]

private theorem getElem_append_mid_of_sublist {pre mid suf s : List α}
    (f : Fin s.length → Fin mid.length) (heq : ∀ i, mid[f i] = s[i]) (i : Fin s.length) :
    (pre ++ mid ++ suf)[pre.length + (f i).val]'(by
      simp only [List.length_append]; have := (f i).isLt; omega) = s[i] := by
  rw [List.getElem_append_left (by simp), List.getElem_append_right (by omega)]
  simpa [Nat.add_sub_cancel_left] using (heq i)

private theorem isDS2_of_isDS3_append_right {pre mid suf s : List α}
    (hsub : List.Sublist s mid) (hds : IsDS3 (pre ++ mid ++ suf))
    (hafter : ∀ x ∈ s, x ∈ suf) : IsDS2 s := by
  rintro ⟨i₁, i₂, i₃, i₄, h12, h23, h34, h13, h24, hne⟩
  obtain ⟨f, hf, heq⟩ := exists_sublist_emb hsub
  obtain ⟨k5, hk5, ha5⟩ := List.mem_iff_getElem.mp (hafter s[i₁] (List.getElem_mem i₁.isLt))
  let idx (i : Fin s.length) : Fin (pre ++ mid ++ suf).length :=
    ⟨pre.length + (f i).val, by simp only [List.length_append]; have := (f i).isLt; omega⟩
  let idx5 : Fin (pre ++ mid ++ suf).length :=
    ⟨pre.length + mid.length + k5, by simp only [List.length_append]; omega⟩
  have hmid : ∀ i : Fin s.length, (pre ++ mid ++ suf)[idx i] = s[i] :=
    fun i ↦ getElem_append_mid_of_sublist f (fun j ↦ (heq j).symm) i
  have hsuf : (pre ++ mid ++ suf)[idx5] = s[i₁] := by
    change (pre ++ mid ++ suf)[pre.length + mid.length + k5]'idx5.isLt = s[i₁]
    rw [List.getElem_append_right (by simp)]
    simpa [List.length_append, Nat.add_sub_cancel_left] using ha5
  exact hds ⟨idx i₁, idx i₂, idx i₃, idx i₄, idx5,
    Fin.mk_lt_mk.mpr (Nat.add_lt_add_left (hf h12) _),
    Fin.mk_lt_mk.mpr (Nat.add_lt_add_left (hf h23) _),
    Fin.mk_lt_mk.mpr (Nat.add_lt_add_left (hf h34) _),
    Fin.mk_lt_mk.mpr (by have := (f i₄).isLt; omega),
    by rw [hmid, hmid, h13], by rw [hmid, hsuf, h13], by rw [hmid, hmid, h24],
    by rw [hmid, hmid]; exact hne⟩

private theorem isDS2_of_isDS3_append_left {pre mid suf s : List α}
    (hsub : List.Sublist s mid) (hds : IsDS3 (pre ++ mid ++ suf))
    (hbefore : ∀ x ∈ s, x ∈ pre) : IsDS2 s := by
  rintro ⟨i₁, i₂, i₃, i₄, h12, h23, h34, h13, h24, hne⟩
  obtain ⟨f, hf, heq⟩ := exists_sublist_emb hsub
  obtain ⟨k0, hk0, hb0⟩ := List.mem_iff_getElem.mp (hbefore s[i₂] (List.getElem_mem i₂.isLt))
  let idx0 : Fin (pre ++ mid ++ suf).length :=
    ⟨k0, by simp only [List.length_append]; omega⟩
  let idx (i : Fin s.length) : Fin (pre ++ mid ++ suf).length :=
    ⟨pre.length + (f i).val, by simp only [List.length_append]; have := (f i).isLt; omega⟩
  have hpre : (pre ++ mid ++ suf)[idx0] = s[i₂] := by
    change (pre ++ mid ++ suf)[k0]'idx0.isLt = s[i₂]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hk0]
    exact hb0
  have hmid : ∀ i : Fin s.length, (pre ++ mid ++ suf)[idx i] = s[i] :=
    fun i ↦ getElem_append_mid_of_sublist f (fun j ↦ (heq j).symm) i
  exact hds ⟨idx0, idx i₁, idx i₂, idx i₃, idx i₄,
    Fin.mk_lt_mk.mpr (by omega),
    Fin.mk_lt_mk.mpr (Nat.add_lt_add_left (hf h12) _),
    Fin.mk_lt_mk.mpr (Nat.add_lt_add_left (hf h23) _),
    Fin.mk_lt_mk.mpr (Nat.add_lt_add_left (hf h34) _),
    by rw [hpre, hmid], by rw [hmid, hmid, h24], by rw [hmid, hmid, h13],
    by rw [hpre, hmid]; exact hne.symm⟩

private theorem isDS1_of_isDS3_append_both {pre mid suf s : List α}
    (hsub : List.Sublist s mid) (hds : IsDS3 (pre ++ mid ++ suf))
    (hbefore : ∀ x ∈ s, x ∈ pre) (hafter : ∀ x ∈ s, x ∈ suf) : IsDS1 s := by
  rintro ⟨i₁, i₂, i₃, h12, h23, h13, hne⟩
  obtain ⟨f, hf, heq⟩ := exists_sublist_emb hsub
  obtain ⟨k0, hk0, hb0⟩ := List.mem_iff_getElem.mp (hbefore s[i₂] (List.getElem_mem i₂.isLt))
  obtain ⟨k5, hk5, hb5⟩ := List.mem_iff_getElem.mp (hafter s[i₂] (List.getElem_mem i₂.isLt))
  let idx0 : Fin (pre ++ mid ++ suf).length := ⟨k0, by simp only [List.length_append]; omega⟩
  let idx (i : Fin s.length) : Fin (pre ++ mid ++ suf).length :=
    ⟨pre.length + (f i).val, by simp only [List.length_append]; have := (f i).isLt; omega⟩
  let idx5 : Fin (pre ++ mid ++ suf).length :=
    ⟨pre.length + mid.length + k5, by simp only [List.length_append]; omega⟩
  have hpre : (pre ++ mid ++ suf)[idx0] = s[i₂] := by
    change (pre ++ mid ++ suf)[k0]'idx0.isLt = s[i₂]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hk0]
    exact hb0
  have hmid : ∀ i : Fin s.length, (pre ++ mid ++ suf)[idx i] = s[i] :=
    fun i ↦ getElem_append_mid_of_sublist f (fun j ↦ (heq j).symm) i
  have hsuf : (pre ++ mid ++ suf)[idx5] = s[i₂] := by
    change (pre ++ mid ++ suf)[pre.length + mid.length + k5]'idx5.isLt = s[i₂]
    rw [List.getElem_append_right (by simp)]
    simpa [List.length_append, Nat.add_sub_cancel_left] using hb5
  exact hds ⟨idx0, idx i₁, idx i₂, idx i₃, idx5,
    Fin.mk_lt_mk.mpr (by omega),
    Fin.mk_lt_mk.mpr (Nat.add_lt_add_left (hf h12) _),
    Fin.mk_lt_mk.mpr (Nat.add_lt_add_left (hf h23) _),
    Fin.mk_lt_mk.mpr (by have := (f i₃).isLt; omega),
    by rw [hpre, hmid], by rw [hmid, hsuf], by rw [hmid, hmid, h13],
    by rw [hpre, hmid]; exact hne.symm⟩

private theorem list_flatten_length_eq_sum {β : Type*} (ls : List (List β)) :
    ls.flatten.length = ∑ j : Fin ls.length, (ls[j]).length := by
  induction ls with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatten_cons, List.length_append, List.length_cons, ih, Fin.sum_univ_succ]
    rfl

private theorem list_length_le_four_filters {β : Type*} (p₁ p₂ p₃ p₄ : β → Bool) :
    ∀ (b : List β), (∀ a ∈ b, p₁ a = true ∨ p₂ a = true ∨ p₃ a = true ∨ p₄ a = true) →
      b.length ≤ (b.filter p₁).length + (b.filter p₂).length +
        (b.filter p₃).length + (b.filter p₄).length
  | [], _ => by simp
  | x :: tl, hcov => by
    have h1 := list_length_le_four_filters p₁ p₂ p₃ p₄ tl (fun a ha ↦ hcov a (by simp [ha]))
    have hx := hcov x (by simp)
    have hf : ∀ p : β → Bool,
        (if p x = true then (tl.filter p).length + 1 else (tl.filter p).length) =
        (tl.filter p).length + if p x = true then 1 else 0 := fun p ↦ by split_ifs <;> omega
    simp only [List.filter_cons, List.length_cons]
    have hlen : ∀ p : β → Bool,
        ((if p x = true then x :: tl.filter p else tl.filter p)).length =
        (tl.filter p).length + if p x = true then 1 else 0 := fun p ↦ by
      split_ifs <;> simp
    rw [hlen p₁, hlen p₂, hlen p₃, hlen p₄]
    rcases hx with h | h | h | h <;> simp only [h, ↓reduceIte] <;> omega

theorem ackB_pos (k r : ℕ) : 0 < ackB k r := by
  induction k generalizing r with
  | zero => simp [ackB]
  | succ k ihk =>
    cases k with
    | zero => simp [ackB]
    | succ k' =>
      induction r with
      | zero => simp [ackB]
      | succ r' ihr =>
        cases r' with
        | zero => simp [ackB]
        | succ r'' =>
          unfold ackB
          exact Nat.mul_pos ihr (ihk _)

theorem ten_le_ackB_succ_succ (k r : ℕ) (hr : 1 ≤ r) : 10 ≤ ackB (k + 2) r := by
  induction r with
  | zero => omega
  | succ r' ih =>
    cases r' with
    | zero => simp [ackB]
    | succ r'' =>
      unfold ackB
      have h1 := ih (by omega)
      have h2 := ackB_pos (k + 1) (ackB (k + 2) (r'' + 1) / 5)
      nlinarith

/-- One decomposition step for a blocked `DS_3` sequence grouped into superblocks `gs`:
separates symbols into local (`loc j`), first-superblock (`F j`), last-superblock (`L j`), and
middle-superblock (`M j`) symbols, bounding `F j` and `L j` via `ds2_blocked_length_le`, `M j`
via `ds1_blocked_length_le`, and the top-level middle sequence via `keepFirst`. -/
theorem ds3_superblock_step [DecidableEq α] {gs : List (List (List α))}
    (hnd : ∀ g ∈ gs, ∀ b ∈ g, b.Nodup)
    (hds : IsDS3 (gs.flatten).flatten) :
    ∃ (locBlocks : Fin gs.length → List (List α))
      (topBlocks : List (List α))
      (nLoc : Fin gs.length → ℕ)
      (nGlob : ℕ),
      (∑ j : Fin gs.length, nLoc j) + nGlob = (gs.flatten).flatten.toFinset.card ∧
      (∀ j : Fin gs.length, (locBlocks j).length = (gs[j]).length ∧
        (∀ b ∈ locBlocks j, b.Nodup) ∧
        IsDS3 (locBlocks j).flatten ∧
        (locBlocks j).flatten.toFinset.card ≤ nLoc j) ∧
      topBlocks.length = gs.length ∧
      (∀ b ∈ topBlocks, b.Nodup) ∧
      IsDS3 topBlocks.flatten ∧
      topBlocks.flatten.toFinset.card ≤ nGlob ∧
      (gs.flatten).flatten.length ≤
        (∑ j : Fin gs.length, (locBlocks j).flatten.length) +
        topBlocks.flatten.length + 4 * nGlob + 3 * gs.flatten.length := by
  let allSyms : Finset α := (gs.flatten).flatten.toFinset
  let superSyms (j : Fin gs.length) : Finset α := (gs[j]).flatten.toFinset
  let appearsIn (a : α) : Finset (Fin gs.length) := Finset.univ.filter (fun j ↦ a ∈ superSyms j)
  let isGlob (a : α) : Prop := 2 ≤ (appearsIn a).card
  let globSyms : Finset α := allSyms.filter isGlob
  let locSyms (j : Fin gs.length) : Finset α :=
    (superSyms j).filter (fun a ↦ ¬ isGlob a)
  let firstSyms (j : Fin gs.length) : Finset α :=
    globSyms.filter (fun a ↦ a ∈ superSyms j ∧ ∀ j' : Fin gs.length, a ∈ superSyms j' → j ≤ j')
  let lastSyms (j : Fin gs.length) : Finset α :=
    globSyms.filter (fun a ↦ a ∈ superSyms j ∧ ∀ j' : Fin gs.length, a ∈ superSyms j' → j' ≤ j)
  let midSyms (j : Fin gs.length) : Finset α :=
    globSyms.filter (fun a ↦ a ∈ superSyms j ∧
      (∃ j₁ : Fin gs.length, j₁ < j ∧ a ∈ superSyms j₁) ∧
      (∃ j₂ : Fin gs.length, j < j₂ ∧ a ∈ superSyms j₂))
  let filterBlocks (S : Finset α) (g : List (List α)) : List (List α) :=
    g.map (fun b ↦ b.filter (fun a ↦ decide (a ∈ S)))
  let locBlocks (j : Fin gs.length) : List (List α) := filterBlocks (locSyms j) (gs[j])
  let firstBlocks (j : Fin gs.length) : List (List α) := filterBlocks (firstSyms j) (gs[j])
  let lastBlocks (j : Fin gs.length) : List (List α) := filterBlocks (lastSyms j) (gs[j])
  let midBlocks (j : Fin gs.length) : List (List α) := filterBlocks (midSyms j) (gs[j])
  let topBlocks : List (List α) :=
    (List.finRange gs.length).map (fun j ↦ keepFirst (midBlocks j).flatten)
  -- Helper: prefix/suffix concatenation of gs.flatten
  have hmem_superSyms_iff : ∀ (j : Fin gs.length) (a : α),
      a ∈ superSyms j ↔ a ∈ (gs[j]).flatten := fun j a ↦ List.mem_toFinset
  -- Helper: any symbol in superSyms j is in allSyms
  have hsub_all : ∀ j : Fin gs.length, superSyms j ⊆ allSyms := by
    intro j a ha
    rw [List.mem_toFinset] at ha ⊢
    rw [List.mem_flatten] at ha ⊢
    rcases ha with ⟨b, hb, hab⟩
    exact ⟨b, List.mem_flatten.mpr ⟨gs[j], List.getElem_mem j.isLt, hb⟩, hab⟩
  -- Helper: every a ∈ allSyms appears in at least one superblock
  have hex_app : ∀ a ∈ allSyms, (appearsIn a).Nonempty := by
    intro a ha
    rw [List.mem_toFinset, List.mem_flatten] at ha
    rcases ha with ⟨b, hb, hab⟩
    rcases List.mem_flatten.mp hb with ⟨g, hg, hbg⟩
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hg
    exact ⟨⟨idx, hidx⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨b, hbg, hab⟩)⟩⟩
  -- Local symbol sets are pairwise disjoint and disjoint from `globSyms`, partitioning `allSyms`.
  have hloc_disj : ∀ j₁ j₂ : Fin gs.length, j₁ ≠ j₂ → Disjoint (locSyms j₁) (locSyms j₂) := by
    intro j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro a h1 h2
    rcases Finset.mem_filter.mp h1 with ⟨ha1, hng⟩
    rcases Finset.mem_filter.mp h2 with ⟨ha2, _⟩
    apply hng
    have hsub2 : ({j₁, j₂} : Finset (Fin gs.length)) ⊆ appearsIn a := by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha1⟩
      · rw [Finset.mem_singleton.mp hj']
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha2⟩
    calc
      2 = ({j₁, j₂} : Finset (Fin gs.length)).card := (Finset.card_pair hne).symm
      _ ≤ (appearsIn a).card := Finset.card_le_card hsub2
  have hsum_loc_glob : (∑ j : Fin gs.length, (locSyms j).card) + globSyms.card = allSyms.card := by
    have hunion : Finset.univ.biUnion locSyms ∪ globSyms = allSyms := by
      ext a
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_filter, locSyms, globSyms]
      constructor
      · rintro (⟨j, haj, _⟩ | ⟨ha, _⟩)
        · exact hsub_all j haj
        · exact ha
      · intro ha
        by_cases hg : isGlob a
        · exact Or.inr ⟨ha, hg⟩
        · obtain ⟨j, hj⟩ := hex_app a ha
          exact Or.inl ⟨j, (Finset.mem_filter.mp hj).2, hg⟩
    have hdisj_lg : Disjoint (Finset.univ.biUnion locSyms) globSyms := by
      rw [Finset.disjoint_left]
      intro a h1 h2
      rcases Finset.mem_biUnion.mp h1 with ⟨j, _, hj⟩
      exact (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp h2).2
    rw [← hunion, Finset.card_union_of_disjoint hdisj_lg,
      Finset.card_biUnion (fun j₁ _ j₂ _ hne ↦ hloc_disj j₁ j₂ hne)]
  -- Helper: firstSyms j partition globSyms, and lastSyms j partition globSyms!
  have hsum_first : ∑ j : Fin gs.length, (firstSyms j).card = globSyms.card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext a
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, firstSyms, Finset.mem_filter]
      constructor
      · rintro ⟨_, ha, _, _⟩; exact ha
      · intro ha
        have hne := hex_app a (Finset.mem_filter.mp ha).1
        refine ⟨(appearsIn a).min' hne, ha, (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2,
          fun j' hj' ↦ Finset.min'_le (appearsIn a) j'
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩)⟩
    · intro j₁ _ j₂ _ hne
      change Disjoint (firstSyms j₁) (firstSyms j₂)
      rw [Finset.disjoint_left]
      intro a h1 h2
      have h12 := (Finset.mem_filter.mp h1).2.2 j₂ (Finset.mem_filter.mp h2).2.1
      have h21 := (Finset.mem_filter.mp h2).2.2 j₁ (Finset.mem_filter.mp h1).2.1
      exact hne (le_antisymm h12 h21)
  have hsum_last : ∑ j : Fin gs.length, (lastSyms j).card = globSyms.card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext a
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, lastSyms, Finset.mem_filter]
      constructor
      · rintro ⟨_, ha, _, _⟩; exact ha
      · intro ha
        have hne := hex_app a (Finset.mem_filter.mp ha).1
        refine ⟨(appearsIn a).max' hne, ha, (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2,
          fun j' hj' ↦ Finset.le_max' (appearsIn a) j'
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩)⟩
    · intro j₁ _ j₂ _ hne
      change Disjoint (lastSyms j₁) (lastSyms j₂)
      rw [Finset.disjoint_left]
      intro a h1 h2
      have h12 := (Finset.mem_filter.mp h1).2.2 j₂ (Finset.mem_filter.mp h2).2.1
      have h21 := (Finset.mem_filter.mp h2).2.2 j₁ (Finset.mem_filter.mp h1).2.1
      exact hne (le_antisymm h21 h12)
  -- Helper: sublist embedding of any single superblock j into (gs.flatten).flatten
  have hflat_eq : ∀ (xs : List (List (List α))),
      (xs.flatten).flatten = (xs.map List.flatten).flatten := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x rest ih => simp [ih]
  have hsub_super : ∀ j : Fin gs.length,
      List.Sublist (gs[j]).flatten (gs.flatten).flatten := by
    intro j
    rw [hflat_eq]
    have hmem : (gs[j]).flatten ∈ gs.map List.flatten :=
      List.mem_map.mpr ⟨gs[j], List.getElem_mem j.isLt, rfl⟩
    have hsub_of_mem : ∀ {ls : List (List α)} {x : List α}, x ∈ ls → List.Sublist x ls.flatten := by
      intro ls x hx
      induction ls with
      | nil => cases hx
      | cons hd tl ih =>
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.sublist_append_left x tl.flatten
        · exact (ih hx').trans (List.sublist_append_right hd tl.flatten)
    exact hsub_of_mem hmem
  -- Helper: sublist of filterBlocks
  have hfilter_sub : ∀ (S : Finset α) (g : List (List α)),
      List.Sublist (filterBlocks S g).flatten g.flatten := by
    intro S g
    induction g with
    | nil => exact List.Sublist.slnil
    | cons b rest ih =>
      simp only [filterBlocks, List.map_cons, List.flatten_cons]
      exact List.Sublist.append (List.filter_sublist) ih
  -- Helper: length partition of g[j] into loc, first, last, mid!
  have hlen_part_j : ∀ j : Fin gs.length,
      (gs[j]).flatten.length ≤
        (locBlocks j).flatten.length + (firstBlocks j).flatten.length +
        (lastBlocks j).flatten.length + (midBlocks j).flatten.length := by
    intro j
    have hcover : ∀ a ∈ (gs[j]).flatten,
        a ∈ locSyms j ∨ a ∈ firstSyms j ∨ a ∈ lastSyms j ∨ a ∈ midSyms j := by
      intro a ha
      have haS : a ∈ superSyms j := List.mem_toFinset.mpr ha
      by_cases hg : isGlob a
      · have haG : a ∈ globSyms := Finset.mem_filter.mpr ⟨hsub_all j haS, hg⟩
        by_cases h1 : ∃ j₁ : Fin gs.length, j₁ < j ∧ a ∈ superSyms j₁
        · by_cases h2 : ∃ j₂ : Fin gs.length, j < j₂ ∧ a ∈ superSyms j₂
          · exact Or.inr (Or.inr (Or.inr (Finset.mem_filter.mpr ⟨haG, haS, h1, h2⟩)))
          · push Not at h2
            exact Or.inr (Or.inr (Or.inl (Finset.mem_filter.mpr
              ⟨haG, haS, fun j' hj' ↦ le_of_not_gt (fun hgt ↦ h2 j' hgt hj')⟩)))
        · push Not at h1
          exact Or.inr (Or.inl (Finset.mem_filter.mpr
            ⟨haG, haS, fun j' hj' ↦ le_of_not_gt (fun hlt ↦ h1 j' hlt hj')⟩))
      · exact Or.inl (Finset.mem_filter.mpr ⟨haS, hg⟩)
    have haux : ∀ (g : List (List α)),
        (∀ a ∈ g.flatten, a ∈ locSyms j ∨ a ∈ firstSyms j ∨ a ∈ lastSyms j ∨ a ∈ midSyms j) →
        g.flatten.length ≤
          (filterBlocks (locSyms j) g).flatten.length +
          (filterBlocks (firstSyms j) g).flatten.length +
          (filterBlocks (lastSyms j) g).flatten.length +
          (filterBlocks (midSyms j) g).flatten.length := by
      intro g hcov
      induction g with
      | nil => simp [filterBlocks]
      | cons b rest ih =>
        have hih := ih (fun a ha ↦ hcov a (by simp [ha]))
        have hb := list_length_le_four_filters
          (fun a ↦ decide (a ∈ locSyms j)) (fun a ↦ decide (a ∈ firstSyms j))
          (fun a ↦ decide (a ∈ lastSyms j)) (fun a ↦ decide (a ∈ midSyms j)) b
          (fun a ha ↦ by
            rcases hcov a (by simp [ha]) with h | h | h | h
            · exact Or.inl (decide_eq_true h)
            · exact Or.inr (Or.inl (decide_eq_true h))
            · exact Or.inr (Or.inr (Or.inl (decide_eq_true h)))
            · exact Or.inr (Or.inr (Or.inr (decide_eq_true h))))
        simp only [filterBlocks, List.map_cons, List.flatten_cons, List.length_append] at hih ⊢
        omega
    exact haux (gs[j]) hcover
  -- Helper: split (gs.flatten).flatten around superblock j!
  have hsplit_j : ∀ j : Fin gs.length,
      (gs.flatten).flatten =
        ((gs.take j.val).flatten).flatten ++ (gs[j]).flatten ++
        ((gs.drop (j.val + 1)).flatten).flatten := by
    intro j
    have h1 : gs = gs.take j.val ++ gs[j.val] :: gs.drop (j.val + 1) := by
      rw [← List.drop_eq_getElem_cons j.isLt, List.take_append_drop]
    conv_lhs => rw [h1]
    simp only [List.flatten_append, List.flatten_cons, List.append_assoc]
    rfl
  -- Helper: any element appearing in superSyms j' with j' > j appears in the suffix after j!
  have hmem_after : ∀ {j j' : Fin gs.length} {a : α}, j < j' → a ∈ superSyms j' →
      a ∈ ((gs.drop (j.val + 1)).flatten).flatten := by
    intro j j' a hlt ha
    rw [List.mem_toFinset] at ha
    have hg : gs[j'] ∈ gs.drop (j.val + 1) := by
      have hk : j'.val - (j.val + 1) < (gs.drop (j.val + 1)).length := by
        simp only [List.length_drop]; have := j'.isLt; omega
      have heq : (gs.drop (j.val + 1))[j'.val - (j.val + 1)]'hk = gs[j'] := by
        rw [List.getElem_drop]; congr 1; omega
      rw [← heq]; exact List.getElem_mem hk
    rw [List.mem_flatten] at ha ⊢
    rcases ha with ⟨b, hb, hab⟩
    exact ⟨b, List.mem_flatten.mpr ⟨gs[j'], hg, hb⟩, hab⟩
  have hmem_before : ∀ {j j' : Fin gs.length} {a : α}, j' < j → a ∈ superSyms j' →
      a ∈ ((gs.take j.val).flatten).flatten := by
    intro j j' a hlt ha
    rw [List.mem_toFinset] at ha
    have hg : gs[j'] ∈ gs.take j.val := by
      have hk : j'.val < (gs.take j.val).length := by
        simp only [List.length_take]; have := j.isLt; omega
      have heq : (gs.take j.val)[j'.val]'hk = gs[j'] := by
        rw [List.getElem_take]; rfl
      rw [← heq]; exact List.getElem_mem hk
    rw [List.mem_flatten] at ha ⊢
    rcases ha with ⟨b, hb, hab⟩
    exact ⟨b, List.mem_flatten.mpr ⟨gs[j'], hg, hb⟩, hab⟩
  have hmem_filterBlocks : ∀ (S : Finset α) (j : Fin gs.length) (x : α),
      x ∈ (filterBlocks S (gs[j])).flatten → x ∈ S := by
    intro S j x hx
    rcases List.mem_flatten.mp hx with ⟨bf, hbf, hxbf⟩
    rcases List.mem_map.mp hbf with ⟨orig, _, rfl⟩
    exact of_decide_eq_true (List.mem_filter.mp hxbf).2
  -- Prove `IsDS2` for first/last blocks and `IsDS1` for middle blocks.
  have hfirst_ds2 : ∀ j : Fin gs.length, IsDS2 (firstBlocks j).flatten := by
    intro j
    refine isDS2_of_isDS3_append_right (hfilter_sub (firstSyms j) (gs[j])) (hsplit_j j ▸ hds) ?_
    intro a ha
    have ha_mem := hmem_filterBlocks (firstSyms j) j a ha
    rcases Finset.mem_filter.mp ha_mem with ⟨haG, _, hmin⟩
    have hcard2 : 2 ≤ (appearsIn a).card := (Finset.mem_filter.mp haG).2
    have hex2 : ∃ j₂ ∈ appearsIn a, j₂ ≠ j := by
      by_contra hall
      push Not at hall
      have hsub : appearsIn a ⊆ {j} := fun x hx ↦ Finset.mem_singleton.mpr (hall x hx)
      have := Finset.card_le_card hsub
      simp at this; omega
    rcases hex2 with ⟨j₂, hj₂, hjne⟩
    have hj₂S := (Finset.mem_filter.mp hj₂).2
    exact hmem_after (lt_of_le_of_ne (hmin j₂ hj₂S) hjne.symm) hj₂S
  have hlast_ds2 : ∀ j : Fin gs.length, IsDS2 (lastBlocks j).flatten := by
    intro j
    refine isDS2_of_isDS3_append_left (hfilter_sub (lastSyms j) (gs[j])) (hsplit_j j ▸ hds) ?_
    intro b hb
    have hb_mem := hmem_filterBlocks (lastSyms j) j b hb
    rcases Finset.mem_filter.mp hb_mem with ⟨hbG, _, hmax⟩
    have hcard2 : 2 ≤ (appearsIn b).card := (Finset.mem_filter.mp hbG).2
    have hex2 : ∃ j₁ ∈ appearsIn b, j₁ ≠ j := by
      by_contra hall
      push Not at hall
      have hsub : appearsIn b ⊆ {j} := fun x hx ↦ Finset.mem_singleton.mpr (hall x hx)
      have := Finset.card_le_card hsub
      simp at this; omega
    rcases hex2 with ⟨j₁, hj₁, hjne⟩
    have hj₁S := (Finset.mem_filter.mp hj₁).2
    exact hmem_before (lt_of_le_of_ne (hmax j₁ hj₁S) hjne) hj₁S
  have hmid_ds1 : ∀ j : Fin gs.length, IsDS1 (midBlocks j).flatten := by
    intro j
    refine isDS1_of_isDS3_append_both (hfilter_sub (midSyms j) (gs[j])) (hsplit_j j ▸ hds) ?_ ?_
    · intro b hb
      rcases Finset.mem_filter.mp (hmem_filterBlocks (midSyms j) j b hb) with
        ⟨_, _, ⟨j₁, hj₁, hb₁⟩, _⟩
      exact hmem_before hj₁ hb₁
    · intro b hb
      rcases Finset.mem_filter.mp (hmem_filterBlocks (midSyms j) j b hb) with
        ⟨_, _, _, ⟨j₂, hj₂, hb₂⟩⟩
      exact hmem_after hj₂ hb₂
  -- Prove List.Sublist topBlocks.flatten (gs.flatten).flatten!
  have htop_sub : List.Sublist topBlocks.flatten (gs.flatten).flatten := by
    rw [hflat_eq]
    have haux : ∀ (ls₁ ls₂ : List (List α)) (hlen : ls₁.length = ls₂.length),
        (∀ i (hi : i < ls₁.length), List.Sublist ls₁[i] (ls₂[i]'(by omega))) →
        List.Sublist ls₁.flatten ls₂.flatten := by
      intro ls₁
      induction ls₁ with
      | nil =>
        intro ls₂ hlen _
        cases ls₂ with
        | nil => exact List.Sublist.slnil
        | cons _ _ => simp at hlen
      | cons x xs ih =>
        intro ls₂ hlen hget
        cases ls₂ with
        | nil => simp at hlen
        | cons y ys =>
          simp only [List.flatten_cons]
          exact List.Sublist.append (hget 0 (by simp))
            (ih ys (by simpa using hlen) (fun i hi ↦ hget (i + 1) (by simpa using hi)))
    apply haux topBlocks (gs.map List.flatten) (by simp [topBlocks])
    intro i hi
    have hi' : i < gs.length := by simpa [topBlocks] using hi
    have h1 : topBlocks[i]'hi = keepFirst (midBlocks ⟨i, hi'⟩).flatten := by
      simp [topBlocks]
    have h2 : (gs.map List.flatten)[i]'(by simp only [List.length_map]; exact hi') =
        (gs[i]'hi').flatten := by
      simp
    rw [h1, h2]
    exact (keepFirst_sublist _).trans
      (hfilter_sub (midSyms ⟨i, hi'⟩) (gs[(⟨i, hi'⟩ : Fin gs.length)]))
  -- Sum up lengths across all j : Fin gs.length!
  have hfilter_nd : ∀ (S : Finset α) (j : Fin gs.length),
      ∀ b ∈ filterBlocks S (gs[j]), b.Nodup := by
    intro S j b hb
    rcases List.mem_map.mp hb with ⟨orig, horig, rfl⟩
    exact (hnd (gs[j]) (List.getElem_mem j.isLt) orig horig).filter _
  have hfilter_card : ∀ (S : Finset α) (j : Fin gs.length),
      (filterBlocks S (gs[j])).flatten.toFinset.card ≤ S.card := by
    intro S j
    apply Finset.card_le_card
    intro x hx
    rcases List.mem_flatten.mp (List.mem_toFinset.mp hx) with ⟨bf, hbf, hxbf⟩
    rcases List.mem_map.mp hbf with ⟨orig, _, rfl⟩
    exact of_decide_eq_true (List.mem_filter.mp hxbf).2
  have hgs_flat_len :
      (gs.flatten).flatten.length = ∑ j : Fin gs.length, (gs[j]).flatten.length := by
    rw [hflat_eq, list_flatten_length_eq_sum]
    refine Finset.sum_equiv (finCongr (List.length_map _)) (fun _ ↦ by simp) (fun i _ ↦ ?_)
    simp
  have hgs_len : gs.flatten.length = ∑ j : Fin gs.length, (gs[j]).length :=
    list_flatten_length_eq_sum gs
  have htop_len : topBlocks.flatten.length =
      ∑ j : Fin gs.length, (midBlocks j).flatten.toFinset.card := by
    rw [list_flatten_length_eq_sum]
    refine Finset.sum_equiv (finCongr (by simp [topBlocks])) (fun _ ↦ by simp) (fun i _ ↦ ?_)
    simp [topBlocks, keepFirst_length_eq_card]
    rfl
  refine ⟨locBlocks, topBlocks, fun j ↦ (locSyms j).card, globSyms.card,
    hsum_loc_glob, ?_, by simp [topBlocks], ?_, hds.sublist htop_sub, ?_, ?_⟩
  · intro j
    refine ⟨by simp [locBlocks, filterBlocks], hfilter_nd _ j,
      (hds.sublist (hsub_super j)).sublist (hfilter_sub _ _), hfilter_card _ j⟩
  · intro b hb
    rcases List.mem_map.mp hb with ⟨j, _, rfl⟩
    exact keepFirst_nodup _
  · apply Finset.card_le_card
    intro x hx
    rcases List.mem_flatten.mp (List.mem_toFinset.mp hx) with ⟨b, hb, hxb⟩
    rcases List.mem_map.mp hb with ⟨j, _, rfl⟩
    rw [mem_keepFirst_iff] at hxb
    rcases List.mem_flatten.mp hxb with ⟨bf, hbf, hxbf⟩
    rcases List.mem_map.mp hbf with ⟨orig, _, rfl⟩
    exact (Finset.mem_filter.mp (of_decide_eq_true (List.mem_filter.mp hxbf).2)).1
  · have hbound_j : ∀ j : Fin gs.length,
        (gs[j]).flatten.length ≤
          (locBlocks j).flatten.length + (midBlocks j).flatten.toFinset.card +
          2 * (firstSyms j).card + 2 * (lastSyms j).card + 3 * (gs[j]).length := by
      intro j
      have h0 := hlen_part_j j
      have hF := ds2_blocked_length_le (hfilter_nd (firstSyms j) j) (hfirst_ds2 j)
      have hFc := hfilter_card (firstSyms j) j
      have hL := ds2_blocked_length_le (hfilter_nd (lastSyms j) j) (hlast_ds2 j)
      have hLc := hfilter_card (lastSyms j) j
      have hM := ds1_blocked_length_le (hfilter_nd (midSyms j) j) (hmid_ds1 j)
      have hFlen : (firstBlocks j).length = (gs[j]).length := by simp [firstBlocks, filterBlocks]
      have hLlen : (lastBlocks j).length = (gs[j]).length := by simp [lastBlocks, filterBlocks]
      have hMlen : (midBlocks j).length = (gs[j]).length := by simp [midBlocks, filterBlocks]
      dsimp only [firstBlocks, lastBlocks, midBlocks] at h0 hF hL hM hFlen hLlen hMlen ⊢
      omega
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ hbound_j j)
    rw [← hgs_flat_len] at hsum
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    rw [← htop_len, hsum_first, hsum_last, ← hgs_len] at hsum
    omega

/-- **Blocked Davenport–Schinzel Order-3 Bound**:
For every `k ≥ 1`, `r : ℕ`, and any `ababa`-free sequence partitioned into `m ≤ ackB k r`
duplicate-free blocks over `n` distinct symbols, its total length is at most
`(4 * k + 2) * n + 5 * r * m`. -/
theorem ds3_blocked_length_le [DecidableEq α] :
    ∀ k, 1 ≤ k → ∀ (r : ℕ) (bs : List (List α)),
      (∀ b ∈ bs, b.Nodup) → IsDS3 bs.flatten → bs.length ≤ ackB k r →
      bs.flatten.length ≤ (4 * k + 2) * bs.flatten.toFinset.card + 5 * r * bs.length := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ihk =>
    cases k with
    | zero =>
      -- Base level k = 1: ackB 1 r = 2^r, bound ≤ 6 * n + 5 * r * m
      intro _ r
      induction r with
      | zero =>
        intro bs hnd _ hlen
        rw [show (0 + 1 : ℕ) = 1 from rfl, ackB_one, pow_zero] at hlen
        cases bs with
        | nil => simp
        | cons b rest =>
          cases rest with
          | nil =>
            have h1 := List.toFinset_card_of_nodup (hnd b (by simp))
            simp only [List.flatten_cons, List.flatten_nil, List.append_nil, mul_zero, zero_mul,
              add_zero]
            omega
          | cons _ _ => simp at hlen
      | succ r ihr =>
        intro bs hnd hds hlen
        by_cases hsmall : bs.length ≤ 2 ^ r
        · have hprev := ihr bs hnd hds
            (by rw [show (0 + 1 : ℕ) = 1 from rfl, ackB_one]; exact hsmall)
          have : 5 * r * bs.length ≤ 5 * (r + 1) * bs.length := by
            exact Nat.mul_le_mul_right _ (by omega)
          omega
        · -- Split into 2 superblocks of size ≤ 2^r using chunkList!
          have hbpos : 0 < 2 ^ r := Nat.pos_of_ne_zero (by positivity)
          let gs := chunkList (2 ^ r) hbpos bs
          have hgs_flat : gs.flatten = bs := chunkList_flatten _ _ bs
          have hgs_len : gs.length ≤ 2 := by
            apply chunkList_length_le _ _ bs 2
            rw [show (0 + 1 : ℕ) = 1 from rfl, ackB_one, Nat.pow_succ] at hlen
            omega
          have hgs_nd : ∀ g ∈ gs, ∀ b ∈ g, b.Nodup := fun g hg b hb ↦
            hnd b (hgs_flat ▸ List.mem_flatten.mpr ⟨g, hg, hb⟩)
          obtain ⟨locBlocks, topBlocks, nLoc, nGlob, hsumN, hloc, htopLen, htopNd, _, htopCard,
            hstep⟩ := ds3_superblock_step hgs_nd (hgs_flat ▸ hds)
          have htop_bound : topBlocks.flatten.length ≤ 2 * nGlob := by
            have haux : ∀ (ls : List (List α)), ls.length ≤ 2 → (∀ b ∈ ls, b.Nodup) →
                ls.flatten.length ≤ 2 * ls.flatten.toFinset.card := by
              intro ls hls hnd'
              cases ls with
              | nil => simp
              | cons b₁ rest =>
                cases rest with
                | nil =>
                  have := List.toFinset_card_of_nodup (hnd' b₁ (by simp))
                  simp only [List.flatten_cons, List.flatten_nil, List.append_nil]; omega
                | cons b₂ rest₂ =>
                  cases rest₂ with
                  | nil =>
                    have h1 := List.toFinset_card_of_nodup (hnd' b₁ (by simp))
                    have h2 := List.toFinset_card_of_nodup (hnd' b₂ (by simp))
                    have hs1 : b₁.toFinset ⊆ (b₁ ++ b₂).toFinset := fun x hx ↦
                      List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hx))
                    have hs2 : b₂.toFinset ⊆ (b₁ ++ b₂).toFinset := fun x hx ↦
                      List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_toFinset.mp hx))
                    have hc1 := Finset.card_le_card hs1
                    have hc2 := Finset.card_le_card hs2
                    simp only [List.flatten_cons, List.flatten_nil, List.append_nil,
                      List.length_append]
                    omega
                  | cons _ _ => simp at hls
            have h1 := haux topBlocks (by omega) htopNd
            omega
          have hloc_bound : ∀ j : Fin gs.length,
              (locBlocks j).flatten.length ≤ 6 * nLoc j + 5 * r * (gs[j]).length := by
            intro j
            obtain ⟨hl1, hl2, hl3, hl4⟩ := hloc j
            have hgj : (gs[j]).length ≤ 2 ^ r :=
              chunkList_mem_length_le _ _ bs _ (List.getElem_mem j.isLt)
            have hih := ihr (locBlocks j) hl2 hl3
              (by rw [show (0 + 1 : ℕ) = 1 from rfl, ackB_one]; omega)
            rw [hl1] at hih
            nlinarith
          have hsum_loc := Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ hloc_bound j)
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_loc
          have hsum_gs_len : ∑ j : Fin gs.length, (gs[j]).length = bs.length :=
            (list_flatten_length_eq_sum gs).symm.trans (congrArg List.length hgs_flat)
          rw [hsum_gs_len] at hsum_loc
          rw [hgs_flat] at hsumN hstep
          nlinarith
    | succ k' =>
      -- Level k' + 2: induct on r!
      intro _ r
      induction r with
      | zero =>
        intro bs hnd _ hlen
        rw [ackB_succ_succ_zero] at hlen
        cases bs with
        | nil => simp
        | cons b rest =>
          cases rest with
          | nil =>
            have h1 := List.toFinset_card_of_nodup (hnd b (by simp))
            simp only [List.flatten_cons, List.flatten_nil, List.append_nil, mul_zero, zero_mul,
              add_zero]
            nlinarith
          | cons _ _ => simp at hlen
      | succ r' ihr =>
        cases r' with
        | zero =>
          -- r = 1: bs.length ≤ 10, so bs.flatten.length ≤ 10 * n ≤ (4*(k'+2) + 2) * n!
          intro bs hnd _ hlen
          rw [show (k' + 1 + 1 : ℕ) = k' + 2 from rfl, show (0 + 1 : ℕ) = 1 from rfl,
            ackB_succ_succ_one] at hlen
          have htriv : bs.flatten.length ≤ bs.length * bs.flatten.toFinset.card := by
            have haux : ∀ (ls : List (List α)), (∀ b ∈ ls, b.Nodup) →
                ls.flatten.length ≤ ls.length * ls.flatten.toFinset.card := by
              intro ls hnd'
              induction ls with
              | nil => simp
              | cons b rest ih =>
                have h1 := List.toFinset_card_of_nodup (hnd' b (by simp))
                have h2 := ih (fun x hx ↦ hnd' x (by simp [hx]))
                have hs1 : b.toFinset ⊆ (b ++ rest.flatten).toFinset := fun x hx ↦
                  List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hx))
                have hs2 : rest.flatten.toFinset ⊆ (b ++ rest.flatten).toFinset := fun x hx ↦
                  List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_toFinset.mp hx))
                have hc1 := Finset.card_le_card hs1
                have hc2 := Finset.card_le_card hs2
                simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul]
                nlinarith
            exact haux bs hnd
          have h10 : 10 ≤ 4 * (k' + 2) + 2 := by omega
          nlinarith
        | succ r'' =>
          -- r = r'' + 2: b = ackB (k' + 2) (r'' + 1), m' ≤ ackB (k' + 1) (b / 5)!
          intro bs hnd hds hlen
          set b := ackB (k' + 2) (r'' + 1)
          by_cases hsmall : bs.length ≤ b
          · have hprev := ihr bs hnd hds hsmall
            nlinarith
          · have hbpos : 0 < b := ackB_pos _ _
            let gs := chunkList b hbpos bs
            have hgs_flat : gs.flatten = bs := chunkList_flatten b hbpos bs
            have hgs_len : gs.length ≤ ackB (k' + 1) (b / 5) := by
              apply chunkList_length_le b hbpos bs
              simpa only [ackB, b] using hlen
            have hbm : b * gs.length ≤ 2 * bs.length := by
              have h1 := chunkList_mul_length_le b hbpos bs
              dsimp only [gs]
              omega
            have hgs_nd : ∀ g ∈ gs, ∀ blk ∈ g, blk.Nodup := fun g hg blk hblk ↦
              hnd blk (hgs_flat ▸ List.mem_flatten.mpr ⟨g, hg, hblk⟩)
            obtain ⟨locBlocks, topBlocks, nLoc, nGlob, hsumN, hloc, htopLen, htopNd, htopDS,
              htopCard, hstep⟩ := ds3_superblock_step hgs_nd (hgs_flat ▸ hds)
            have htop_ih := ihk (by omega) (b / 5) topBlocks htopNd htopDS (by omega)
            have htop_bound : topBlocks.flatten.length ≤
                (4 * (k' + 1) + 2) * nGlob + 2 * bs.length := by
              have h5 : 5 * (b / 5) ≤ b := Nat.mul_div_le b 5
              have h5m : 5 * (b / 5) * topBlocks.length ≤ b * gs.length := by
                rw [htopLen]
                exact Nat.mul_le_mul_right _ h5
              nlinarith
            have hloc_bound : ∀ j : Fin gs.length,
                (locBlocks j).flatten.length ≤
                  (4 * (k' + 2) + 2) * nLoc j + 5 * (r'' + 1) * (gs[j]).length := by
              intro j
              obtain ⟨hl1, hl2, hl3, hl4⟩ := hloc j
              have hgj : (gs[j]).length ≤ b :=
                chunkList_mem_length_le b hbpos bs _ (List.getElem_mem j.isLt)
              have hih := ihr (locBlocks j) hl2 hl3 (by omega)
              rw [hl1] at hih
              nlinarith
            have hsum_loc := Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ hloc_bound j)
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_loc
            have hsum_gs_len : ∑ j : Fin gs.length, (gs[j]).length = bs.length :=
              (list_flatten_length_eq_sum gs).symm.trans (congrArg List.length hgs_flat)
            rw [hsum_gs_len] at hsum_loc
            rw [hgs_flat] at hsumN hstep
            nlinarith


end Papers.arxiv_1706_10195
