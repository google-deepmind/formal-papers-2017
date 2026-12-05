module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Pedroso Kowacs, "Studies on the Pea
   Pattern Sequence", arXiv:1708.06452v9, https://arxiv.org/abs/1708.06452. Original paper
   copyright (c) 2017–2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Dynamics.PeriodicPts.Defs
public import Papers.arxiv_1708_06452.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Count
import Mathlib.Data.List.Sort
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Papers.arxiv_1708_06452.Convergence
import Papers.arxiv_1708_06452.CycleBounds

/-!
# Pea Pattern Sequence: Base-2 Global Convergence and Cycle Dichotomy Across Bases

This module proves global convergence of the base-2 Pea Pattern dynamical system `𝒫₂` to `1001110`
for every nonempty initial word other than `111`, classifies all nontrivial cycles in
bases `2, 3, 4, 5, 6` (proving uniqueness of the base-3 three-cycle and base-6 two-cycle, and
nonexistence of nontrivial cycles for bases `2, 4, 5`), verifies the published base `7..10` 2-cycles
of Tables 6–7 (identifying one out-of-alphabet Table 6 entry `{192423224110, 192413423110}` in
`k = 8` and witnessing an omitted valid base-8 2-cycle), establishes the Table 9 universal 3-cycle
for every base `k ≥ 7`, and proves the sharp cycle dichotomy `exists_nontrivial_cycle_iff`. All
results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1708_06452.base2_eventually_eq_fixedPt`, `base2_no_nontrivial_cycle`,
  `base2_minimalPeriod_le_one`: base-2 convergence to `1001110` and absence of cycles (`p ≥ 2`).
- `Papers.arxiv_1708_06452.base3_cycle_three`, `base3_periodicPt_or_fixedPt`,
  `base3_no_two_cycle`, `base3_cycle_three_unique`: base-3 3-cycle uniqueness and Table 5 check.
- `Papers.arxiv_1708_06452.base4_no_nontrivial_cycle`, `base5_no_nontrivial_cycle`,
  `base4_eventually_fixed`, `base5_eventually_fixed`: no cycles (`p ≥ 2`) in bases `4` and `5`.
- `Papers.arxiv_1708_06452.base6_periodicPt_or_fixedPt`, `base6_no_three_cycle`,
  `base6_cycle_two_unique`, `base_ge_six_exists_cycle_two`: base-6 2-cycle uniqueness (`k = 6`)
  and universal 2-cycle for all `k ≥ 6`.
- `Papers.arxiv_1708_06452.table6Cycles7_all_valid`, `table6Cycles8Valid_all_valid`,
  `table6_base8_invalid_entry`, `base8_extra_cycle_two`, `table7Cycles9_all_valid`,
  `table7Cycles10_all_valid`: verification and discrepancies of Tables 6–7 (`k = 7..10`).
- `Papers.arxiv_1708_06452.base_ge_seven_exists_cycle_three` and
  `Papers.arxiv_1708_06452.exists_nontrivial_cycle_iff`: Table 9 universal 3-cycle (`k ≥ 7`) and
  sharp cycle dichotomy (`k = 3 ∨ 6 ≤ k`) across all bases `k ≥ 2`.

## Source correspondence

- `main.tex` (`arXiv:1708.06452v9`), Section 5, lines 404–490:
  - Tables 5 and 8 (lines 404–420 and 462–474): 2-cycles and 3-cycles for `k = 2..6`.
  - Tables 6 and 7 (lines 421–460): 2-cycles for `k = 7..10` (with Table 6 line 429 discrepancy).
  - Table 9 (lines 475–490): universal 3-cycle `16251413424110 → 16153413225110 → 16251423225110`
    for `k ≥ 7`.
-/

public section

namespace Papers.arxiv_1708_06452

/-! ### Generic periodic-point helpers -/

private lemma isFixedPt_of_isPeriodicPt_of_iterate_isFixedPt {α : Type*} {f : α → α}
    {p M : ℕ} {x : α} (hp : 0 < p) (hx : Function.IsPeriodicPt f p x)
    (hfix : Function.IsFixedPt f (f^[M] x)) :
    Function.IsFixedPt f x := by
  have hmul : ∀ q : ℕ, f^[q * p] x = x := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, Function.iterate_add_apply, hx.eq, ih]
  have hle : M ≤ M * p := Nat.le_mul_of_pos_right M hp
  have hstay : f^[M * p - M] (f^[M] x) = f^[M] x := hfix.iterate (M * p - M)
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle, hmul M] at hstay
  rwa [← hstay] at hfix

private lemma minimalPeriod_le_one_of_no_nontrivial_cycle {α : Type*} {f : α → α}
    (h : ∀ x p, 0 < p → Function.IsPeriodicPt f p x → Function.IsFixedPt f x) (x : α) :
    Function.minimalPeriod f x ≤ 1 := by
  by_cases h0 : Function.minimalPeriod f x = 0
  · omega
  · have hpos : 0 < Function.minimalPeriod f x := Nat.pos_of_ne_zero h0
    have hfix : Function.IsFixedPt f x := h x _ hpos (Function.isPeriodicPt_minimalPeriod f x)
    rw [Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hfix]

/-! ### Base-2 global convergence -/

/-- The binary word `111` is a fixed point of `𝒫₂`. -/
theorem isFixedPt_base2_111 :
    Function.IsFixedPt (peaPattern 2) ([1, 1, 1] : List (Fin 2)) := by
  decide

/-- The binary word `1001110` is a fixed point of `𝒫₂`. -/
theorem isFixedPt_base2_1001110 :
    Function.IsFixedPt (peaPattern 2) ([1, 0, 0, 1, 1, 1, 0] : List (Fin 2)) := by
  decide

private lemma eq_111_of_counts {x : List (Fin 2)} (h0 : x.count 0 = 0) (h1 : x.count 1 = 3) :
    x = [1, 1, 1] := by
  have hall : ∀ a ∈ x, a = 1 := by
    intro a ha
    fin_cases a
    · have hc : 0 < x.count (0 : Fin 2) := List.count_pos_iff.mpr ha
      omega
    · rfl
  have hlen : x.length = 3 := by
    have hsum := sum_count_eq_length x
    rw [Fin.sum_univ_two] at hsum
    omega
  rw [List.eq_replicate_iff.mpr ⟨hlen, hall⟩]
  rfl

/-- The binary word `111` has no preimage under `𝒫₂` other than itself. -/
theorem peaPattern_two_eq_111_iff {x : List (Fin 2)} :
    peaPattern 2 x = [1, 1, 1] ↔ x = [1, 1, 1] := by
  constructor
  · intro h
    have h0 : x.count 0 = 0 := by
      by_contra hc0
      have hmem : (0 : Fin 2) ∈ peaPattern 2 x :=
        mem_peaPattern_of_mem (List.count_pos_iff.mp (Nat.pos_of_ne_zero hc0))
      rw [h] at hmem
      simp at hmem
    have h1 : x.count 1 ≠ 0 := by
      intro hc1
      have hnil : peaPattern 2 x = [] := by
        rw [peaPattern_def, peaFromCounts_eq_nil_iff]
        intro b
        fin_cases b <;> assumption
      rw [hnil] at h
      cases h
    have hfin2 : (List.finRange 2).reverse = [1, 0] := by decide
    have hact : activeDigits 2 x = [1] := by
      rw [activeDigits_def, hfin2]
      simp [h0, h1]
    have hflat : peaPattern 2 x = baseDigits 2 (x.count 1) ++ [1] := by
      rw [peaPattern_eq_flatMap_activeDigits, hact]
      simp
    have hbd : baseDigits 2 (x.count 1) = [1, 1] := by
      rw [h] at hflat
      exact List.append_cancel_right (show baseDigits 2 (x.count 1) ++ [1] = [1, 1] ++ [1] from
        hflat.symm)
    have hc1_eq : x.count 1 = 3 := by
      have hof := ofDigits_reverse_baseDigits (k := 2) (n := x.count 1) (by omega)
      rw [hbd] at hof
      rw [← hof]
      decide
    exact eq_111_of_counts h0 hc1_eq
  · rintro rfl
    exact isFixedPt_base2_111.eq

/-- Any base-2 orbit starting outside `111` never visits `111`. -/
theorem iterate_two_ne_111 {x₀ : List (Fin 2)} (h : x₀ ≠ [1, 1, 1]) (n : ℕ) :
    (peaPattern 2)^[n] x₀ ≠ [1, 1, 1] := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact fun heq ↦ ih (peaPattern_two_eq_111_iff.mp heq)

/-- The binary Pea Pattern word generated by counts `(c₀, c₁)` of the digits `0` and `1`. -/
@[expose] def base2FromPair (c₀ c₁ : ℕ) : List (Fin 2) :=
  peaFromCounts 2 (fun b ↦ if b.val = 0 then c₀ else c₁)

/-- Definitional unfolding of `base2FromPair`. -/
lemma base2FromPair_def (c₀ c₁ : ℕ) :
    base2FromPair c₀ c₁ = peaFromCounts 2 (fun b ↦ if b.val = 0 then c₀ else c₁) :=
  rfl

private lemma peaPattern_two_eq_base2FromPair (y : List (Fin 2)) :
    peaPattern 2 y = base2FromPair (y.count 0) (y.count 1) := by
  rw [peaPattern_def, base2FromPair_def]
  congr 1
  funext b
  fin_cases b <;> rfl

private lemma base2FromPair_iterate_eight :
    ∀ c₀ c₁ : Fin 9, 1 ≤ c₀.val + c₁.val → c₀.val + c₁.val ≤ 8 →
      ¬(c₀.val = 0 ∧ c₁.val = 3) →
      (peaPattern 2)^[8] (base2FromPair c₀.val c₁.val) = [1, 0, 0, 1, 1, 1, 0] := by
  decide

/-- Every nonempty binary word other than `111` converges under `𝒫₂` to the fixed point
`1001110`. -/
theorem base2_eventually_eq_fixedPt {x₀ : List (Fin 2)} (hne : x₀ ≠ [])
    (h111 : x₀ ≠ [1, 1, 1]) :
    ∃ N, ∀ n ≥ N, (peaPattern 2)^[n] x₀ = [1, 0, 0, 1, 1, 1, 0] := by
  obtain ⟨N, hN⟩ := exists_iterate_length_le_lengthBoundFloor (k := 2) (by omega) x₀
  set y : List (Fin 2) := (peaPattern 2)^[N] x₀
  have hylen : y.length ≤ 8 := by
    have h := hN N le_rfl
    rwa [lengthBoundFloor_two] at h
  have hyne : y ≠ [] := peaPattern_iterate_ne_nil hne N
  have hy111 : y ≠ [1, 1, 1] := iterate_two_ne_111 h111 N
  have hsum : y.count 0 + y.count 1 = y.length := by
    have hs := sum_count_eq_length y
    rwa [Fin.sum_univ_two] at hs
  have hlen_pos : 1 ≤ y.length := List.length_pos_iff.mpr hyne
  have hnot03 : ¬(y.count 0 = 0 ∧ y.count 1 = 3) := by
    rintro ⟨h0, h1⟩
    exact hy111 (eq_111_of_counts h0 h1)
  have hhit : (peaPattern 2)^[N + 9] x₀ = [1, 0, 0, 1, 1, 1, 0] := by
    rw [add_comm, Function.iterate_add_apply]
    change (peaPattern 2)^[8 + 1] y = [1, 0, 0, 1, 1, 1, 0]
    rw [Function.iterate_succ_apply, peaPattern_two_eq_base2FromPair]
    exact base2FromPair_iterate_eight ⟨y.count 0, by omega⟩ ⟨y.count 1, by omega⟩
      (by dsimp; omega) (by dsimp; omega) hnot03
  refine ⟨N + 9, fun n hn ↦ ?_⟩
  have hsplit : n = (n - (N + 9)) + (N + 9) := by omega
  rw [hsplit, Function.iterate_add_apply, hhit]
  exact isFixedPt_base2_1001110.iterate (n - (N + 9))

/-- Every periodic point of `𝒫₂` is a fixed point (there are no base-2 cycles of period `≥ 2`). -/
theorem base2_no_nontrivial_cycle {x : List (Fin 2)} {p : ℕ} (hp : 0 < p)
    (hx : Function.IsPeriodicPt (peaPattern 2) p x) :
    Function.IsFixedPt (peaPattern 2) x := by
  by_cases hnil : x = []
  · subst hnil
    exact peaPattern_nil 2
  · by_cases h111 : x = [1, 1, 1]
    · subst h111
      exact isFixedPt_base2_111
    · obtain ⟨N, hN⟩ := base2_eventually_eq_fixedPt hnil h111
      have hfix : Function.IsFixedPt (peaPattern 2) ((peaPattern 2)^[N] x) := by
        rw [hN N le_rfl]
        exact isFixedPt_base2_1001110
      exact isFixedPt_of_isPeriodicPt_of_iterate_isFixedPt hp hx hfix

/-- Every binary word has minimal period at most `1` under `𝒫₂`. -/
theorem base2_minimalPeriod_le_one (x : List (Fin 2)) :
    Function.minimalPeriod (peaPattern 2) x ≤ 1 :=
  minimalPeriod_le_one_of_no_nontrivial_cycle
    (fun _ _ hp hx ↦ base2_no_nontrivial_cycle hp hx) x

/-! ### Explicit base-3 three-cycle -/

/-- The base-3 Pea Pattern transformation `𝒫₃` admits an explicit cycle of minimal period `3`:
`10210110 → 12111100 → 1212120 → 10210110`. -/
theorem base3_cycle_three :
    let w₀ : List (Fin 3) := [1, 0, 2, 1, 0, 1, 1, 0]
    let w₁ : List (Fin 3) := [1, 2, 1, 1, 1, 1, 0, 0]
    let w₂ : List (Fin 3) := [1, 2, 1, 2, 1, 2, 0]
    peaPattern 3 w₀ = w₁ ∧ peaPattern 3 w₁ = w₂ ∧ peaPattern 3 w₂ = w₀ ∧
      Function.minimalPeriod (peaPattern 3) w₀ = 3 := by
  intro w₀ w₁ w₂
  have h01 : peaPattern 3 w₀ = w₁ := by decide
  have h12 : peaPattern 3 w₁ = w₂ := by decide
  have h20 : peaPattern 3 w₂ = w₀ := by decide
  have hne : w₁ ≠ w₀ := by decide
  refine ⟨h01, h12, h20, ?_⟩
  have hper : Function.IsPeriodicPt (peaPattern 3) 3 w₀ := by
    change peaPattern 3 (peaPattern 3 (peaPattern 3 w₀)) = w₀
    rw [h01, h12, h20]
  have hdvd : Function.minimalPeriod (peaPattern 3) w₀ ∣ 3 := hper.minimalPeriod_dvd
  have hpos : 0 < Function.minimalPeriod (peaPattern 3) w₀ :=
    Function.minimalPeriod_pos_of_mem_periodicPts ⟨3, by omega, hper⟩
  have hne1 : Function.minimalPeriod (peaPattern 3) w₀ ≠ 1 := by
    intro h1
    have hfix : peaPattern 3 w₀ = w₀ := Function.minimalPeriod_eq_one_iff_isFixedPt.mp h1
    exact hne (h01.symm.trans hfix)
  obtain ⟨q, hq⟩ := hdvd
  have hle : Function.minimalPeriod (peaPattern 3) w₀ ≤ 3 :=
    Nat.le_of_dvd (by omega) ⟨q, hq⟩
  rcases h : Function.minimalPeriod (peaPattern 3) w₀ with _ | _ | _ | d
  · omega
  · exact absurd h hne1
  · rw [h] at hq; omega
  · omega

/-! ### Support-closed partition reduction and nonexistence of cycles in bases 4 and 5 -/

private def smallBaseDigits (k c : ℕ) : List (Fin k) :=
  if hk : 0 < k then
    if c = 0 then []
    else if h1 : c < k then [⟨c, h1⟩]
    else [⟨(c / k) % k, Nat.mod_lt _ hk⟩, ⟨c % k, Nat.mod_lt _ hk⟩]
  else []

private lemma smallBaseDigits_eq_baseDigits {k c : ℕ} (hk : 2 ≤ k) (hc : c < k * k) :
    smallBaseDigits k c = baseDigits k c := by
  have hk0 : 0 < k := by omega
  dsimp only [smallBaseDigits]
  simp only [hk0, ↓reduceDIte]
  split_ifs with hc0 h1
  · subst hc0; simp
  · exact (baseDigits_of_lt hk hc0 h1).symm
  · have hlo : k ≤ c := by omega
    have hdiv : c / k < k := (Nat.div_lt_iff_lt_mul hk0).mpr hc
    rw [baseDigits_two_digit hk hlo hc]
    simp [Nat.mod_eq_of_lt hdiv]

private def fastPeaBlock (k : ℕ) (b : Fin k) (c : ℕ) : List (Fin k) :=
  if c = 0 then [] else smallBaseDigits k c ++ [b]

private def fastPeaFromCounts (k : ℕ) (c : Fin k → ℕ) : List (Fin k) :=
  (List.finRange k).reverse.flatMap (fun b ↦ fastPeaBlock k b (c b))

private def fastPea (k : ℕ) (x : List (Fin k)) : List (Fin k) :=
  fastPeaFromCounts k (fun b ↦ x.count b)

private lemma fastPeaBlock_eq {k c : ℕ} (hk : 2 ≤ k) (b : Fin k) (hc : c < k * k) :
    fastPeaBlock k b c = peaBlock k b c := by
  rw [peaBlock_def]
  dsimp only [fastPeaBlock]
  split_ifs
  · rfl
  · rw [smallBaseDigits_eq_baseDigits hk hc]

private lemma fastPeaFromCounts_eq {k : ℕ} (hk : 2 ≤ k) {c : Fin k → ℕ}
    (hc : ∀ b : Fin k, c b < k * k) :
    fastPeaFromCounts k c = peaFromCounts k c := by
  rw [peaFromCounts_def]
  dsimp only [fastPeaFromCounts]
  exact List.flatMap_congr fun b _ ↦ fastPeaBlock_eq hk b (hc b)

private lemma fastPea_eq {k : ℕ} (hk : 2 ≤ k) {x : List (Fin k)} (hx : x.length < k * k) :
    fastPea k x = peaPattern k x := by
  rw [peaPattern_def]
  exact fastPeaFromCounts_eq hk fun b ↦ lt_of_le_of_lt List.count_le_length hx

private lemma fastPea_iterate_eq {k : ℕ} (hk : 2 ≤ k) (hB : lengthBoundFloor k < k * k)
    {x : List (Fin k)} (hx : x.length ≤ lengthBoundFloor k) (n : ℕ) :
    (fastPea k)^[n] x = (peaPattern k)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact fastPea_eq hk (lt_of_le_of_lt (length_iterate_le_lengthBoundFloor hk hx n) hB)

private def sublistsOfSize {α : Type*} : List α → ℕ → List (List α)
  | _, 0 => [[]]
  | [], _ + 1 => []
  | a :: xs, r + 1 => (sublistsOfSize xs r).map (a :: ·) ++ sublistsOfSize xs (r + 1)

private lemma filter_mem_sublistsOfSize {α : Type*} (l : List α) (p : α → Bool) :
    l.filter p ∈ sublistsOfSize l (l.filter p).length := by
  induction l with
  | nil => simp [sublistsOfSize]
  | cons a xs ih =>
    rw [List.filter_cons]
    cases hp : p a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hlen : (xs.filter p).length with
      | zero =>
        have hnil : xs.filter p = [] := List.eq_nil_of_length_eq_zero hlen
        simp [sublistsOfSize, hnil]
      | succ r =>
        rw [sublistsOfSize, List.mem_append]
        right
        rwa [hlen] at ih
    · simp only [↓reduceIte, List.length_cons, sublistsOfSize, List.mem_append, List.mem_map]
      left
      exact ⟨xs.filter p, ih, rfl⟩

private def posPartitionsStep (f : ℕ → ℕ → List (List ℕ)) (B : ℕ) : ℕ → List (List ℕ)
  | 0 => []
  | m + 1 =>
    (if m + 1 ≤ B then
      (f (B - (m + 1)) (min (m + 1) (B - (m + 1)))).map ((m + 1) :: ·)
    else []) ++ posPartitionsStep f B m

private def posPartitionsAux : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => [[]]
  | r + 1, B, m => posPartitionsStep (posPartitionsAux r) B m

private lemma mem_posPartitionsStep {f : ℕ → ℕ → List (List ℕ)} {B a m : ℕ} {Ps : List ℕ}
    (ha1 : 1 ≤ a) (ham : a ≤ m) (haB : a ≤ B) (hPs : Ps ∈ f (B - a) (min a (B - a))) :
    a :: Ps ∈ posPartitionsStep f B m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [posPartitionsStep, List.mem_append]
    by_cases h : a = m + 1
    · left
      subst h
      simp only [haB, ↓reduceIte, List.mem_map]
      exact ⟨Ps, hPs, rfl⟩
    · right
      exact ih (by omega)

private lemma mem_posPartitionsAux {r B m : ℕ} {P : List ℕ}
    (hlen : P.length = r) (hsum : P.sum ≤ B) (hpos : ∀ c ∈ P, 1 ≤ c)
    (hle : ∀ c ∈ P, c ≤ m) (hsort : P.Pairwise (· ≥ ·)) :
    P ∈ posPartitionsAux r B m := by
  induction r generalizing B m P with
  | zero =>
    have hnil : P = [] := List.eq_nil_of_length_eq_zero hlen
    simp [posPartitionsAux, hnil]
  | succ r ih =>
    cases P with
    | nil => simp at hlen
    | cons a Ps =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.sum_cons] at hsum
      rw [List.pairwise_cons] at hsort
      rw [posPartitionsAux]
      refine mem_posPartitionsStep (hpos a List.mem_cons_self) (hle a List.mem_cons_self)
        (by omega) ?_
      refine ih hlen (by omega)
        (fun c hc ↦ hpos c (List.mem_cons_of_mem a hc)) (fun c hc ↦ ?_) hsort.2
      exact le_min (hsort.1 c hc) (le_trans (List.le_sum_of_mem hc) (by omega))

private def isSupportClosed (k : ℕ) (S : List (Fin k)) (P : List ℕ) : Bool :=
  P.all (fun c ↦ (smallBaseDigits k c).all (fun d ↦ S.contains d))

private def closedPairs (k B r : ℕ) : List (List (Fin k) × List ℕ) :=
  ((sublistsOfSize (List.finRange k).reverse r).flatMap fun S ↦
    (posPartitionsAux r B B).map fun P ↦ (S, P)).filter fun sp ↦
      isSupportClosed k sp.1 sp.2

private def fastNextWord (k : ℕ) (S : List (Fin k)) (P : List ℕ) : List (Fin k) :=
  fastPeaFromCounts k (fun d ↦
    (if S.contains d then 1 else 0) + (P.map (fun c ↦ (smallBaseDigits k c).count d)).sum)

private lemma sum_map_activeDigits {k : ℕ} (x : List (Fin k)) (f : Fin k → ℕ) :
    ((activeDigits k x).map f).sum = ∑ b ∈ activeDigitSet x, f b := by
  rw [← activeDigits_toFinset, ← List.sum_toFinset _ (activeDigits_nodup k x)]

private def checkClosedPairs (k B r M : ℕ) : Bool :=
  (closedPairs k B r).all fun sp ↦
    let w := fastNextWord k sp.1 sp.2
    decide (fastPea k ((fastPea k)^[M] w) = (fastPea k)^[M] w)

private lemma periodicPt_support_partition {k B : ℕ} (hk : 2 ≤ k)
    {x : List (Fin k)} {p : ℕ} (hp : 0 < p) (hx : Function.IsPeriodicPt (peaPattern k) p x)
    (hnil : x ≠ []) (hxlen : x.length ≤ B)
    (hclt : ∀ b : Fin k, x.count b < k * k)
    (hpx_lt : ∀ d : Fin k, (peaPattern k x).count d < k * k) :
    let S := activeDigits k x
    let r := S.length
    let P := (S.map (fun b ↦ x.count b)).mergeSort (fun a b ↦ decide (b ≤ a))
    1 ≤ r ∧ r ≤ k ∧
      S ∈ sublistsOfSize (List.finRange k).reverse r ∧
      P ∈ posPartitionsAux r B B ∧
      isSupportClosed k S P = true ∧
      fastNextWord k S P = (peaPattern k)^[2] x := by
  set S : List (Fin k) := activeDigits k x
  set r : ℕ := S.length
  set raw : List ℕ := S.map (fun b ↦ x.count b)
  set P : List ℕ := raw.mergeSort (fun a b ↦ decide (b ≤ a))
  have hperm : P.Perm raw := List.mergeSort_perm raw _
  have hr_pos : 1 ≤ r := by
    have hne : (activeDigitSet x).Nonempty := activeDigitSet_nonempty_iff.mpr hnil
    have hcard := Finset.card_pos.mpr hne
    have hlen : r = (activeDigitSet x).card := length_activeDigits x
    omega
  have hr_le : r ≤ k := by
    rw [show r = (activeDigitSet x).card from length_activeDigits x]
    exact card_activeDigitSet_le x
  have hS_mem : S ∈ sublistsOfSize (List.finRange k).reverse r := by
    simpa [S, r, activeDigits_def] using
      filter_mem_sublistsOfSize (List.finRange k).reverse (fun b ↦ decide (x.count b ≠ 0))
  have hP_len : P.length = r := by rw [hperm.length_eq, List.length_map]
  have hP_sum : P.sum = x.length := by
    rw [hperm.sum_eq, sum_map_activeDigits, sum_count_activeDigitSet]
  have hP_pos : ∀ c ∈ P, 1 ≤ c := by
    intro c hc
    rw [hperm.mem_iff, List.mem_map] at hc
    obtain ⟨b, hb, rfl⟩ := hc
    have hne : x.count b ≠ 0 := mem_activeDigits.mp hb
    omega
  have hP_le : ∀ c ∈ P, c ≤ B := fun c hc ↦
    le_trans (List.le_sum_of_mem hc) (hP_sum ▸ hxlen)
  have hP_lt : ∀ c ∈ P, c < k * k := by
    intro c hc
    rw [hperm.mem_iff, List.mem_map] at hc
    obtain ⟨b, _, rfl⟩ := hc
    exact hclt b
  have hP_sort : P.Pairwise (· ≥ ·) := by
    have hpw : P.Pairwise (fun a b ↦ decide (b ≤ a) = true) :=
      List.pairwise_mergeSort
        (fun a b c h1 h2 ↦ by simp only [decide_eq_true_eq] at h1 h2 ⊢; omega)
        (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) raw
    exact hpw.imp (fun h ↦ by simpa [decide_eq_true_eq] using h)
  have hP_mem : P ∈ posPartitionsAux r B B :=
    mem_posPartitionsAux hP_len (hP_sum ▸ hxlen) hP_pos hP_le hP_sort
  have hclosed : isSupportClosed k S P = true := by
    simp only [isSupportClosed, List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq]
    intro c hc d hd
    rw [smallBaseDigits_eq_baseDigits hk (hP_lt c hc)] at hd
    rw [hperm.mem_iff, List.mem_map] at hc
    obtain ⟨b, hb, rfl⟩ := hc
    have hd_mem : d ∈ peaPattern k x := by
      rw [peaPattern_eq_flatMap_activeDigits, List.mem_flatMap]
      exact ⟨b, hb, List.mem_append_left [b] hd⟩
    have hd_set : d ∈ activeDigitSet ((peaPattern k)^[1] x) :=
      mem_activeDigitSet_iff_mem.mpr hd_mem
    rw [activeDigitSet_iterate_eq_of_isPeriodicPt hp hx 1] at hd_set
    exact mem_activeDigits.mpr (mem_activeDigitSet.mp hd_set)
  have hnext_eq : fastNextWord k S P = (peaPattern k)^[2] x := by
    have hcnt_eq : ∀ d : Fin k,
        (if S.contains d then 1 else 0) +
          (P.map (fun c ↦ (smallBaseDigits k c).count d)).sum = (peaPattern k x).count d := by
      intro d
      have h1 : (if S.contains d then 1 else 0) = (if x.count d = 0 then 0 else 1) := by
        by_cases hd : x.count d = 0
        · have hnot : d ∉ S := fun h ↦ (mem_activeDigits.mp h) hd
          simp [hd, List.contains_eq_mem, hnot]
        · have hmem : d ∈ S := mem_activeDigits.mpr hd
          simp [hd, List.contains_eq_mem, hmem]
      have h2 : (P.map (fun c ↦ (smallBaseDigits k c).count d)).sum =
          ∑ b ∈ activeDigitSet x, (baseDigits k (x.count b)).count d := by
        have hcongr : P.map (fun c ↦ (smallBaseDigits k c).count d) =
            P.map (fun c ↦ (baseDigits k c).count d) :=
          List.map_congr_left fun c hc ↦ by
            rw [smallBaseDigits_eq_baseDigits hk (hP_lt c hc)]
        rw [hcongr, (hperm.map _).sum_eq, List.map_map]
        simpa only [Function.comp_def] using
          sum_map_activeDigits x (fun b ↦ (baseDigits k (x.count b)).count d)
      rw [h1, h2, count_peaPattern]
    change fastPeaFromCounts k _ = peaPattern k (peaPattern k x)
    rw [peaPattern_def]
    have hfun : (fun d : Fin k ↦
        (if S.contains d then 1 else 0) +
          (P.map (fun c ↦ (smallBaseDigits k c).count d)).sum) =
        (fun d ↦ (peaPattern k x).count d) := funext hcnt_eq
    rw [hfun]
    exact fastPeaFromCounts_eq hk hpx_lt
  exact ⟨hr_pos, hr_le, hS_mem, hP_mem, hclosed, hnext_eq⟩

private lemma isFixedPt_of_closedPairs_all {k : ℕ} {M : ℕ → ℕ} (hk : 2 ≤ k)
    (hB : lengthBoundFloor k < k * k)
    (hcheck : ∀ r, 1 ≤ r → r ≤ k → checkClosedPairs k (lengthBoundFloor k) r (M r) = true)
    {x : List (Fin k)} {p : ℕ} (hp : 0 < p) (hx : Function.IsPeriodicPt (peaPattern k) p x) :
    Function.IsFixedPt (peaPattern k) x := by
  by_cases hnil : x = []
  · subst hnil
    exact peaPattern_nil k
  · set B : ℕ := lengthBoundFloor k
    set S : List (Fin k) := activeDigits k x
    set r : ℕ := S.length
    set P : List ℕ := (S.map (fun b ↦ x.count b)).mergeSort (fun a b ↦ decide (b ≤ a))
    have hxlen : x.length ≤ B := length_le_lengthBoundFloor_of_isPeriodicPt hk hp hx
    have hpx_len : (peaPattern k x).length ≤ B :=
      length_peaPattern_le_lengthBoundFloor hk hxlen
    obtain ⟨hr_pos, hr_le, hS_mem, hP_mem, hclosed, hnext_eq⟩ :=
      periodicPt_support_partition hk hp hx hnil hxlen
        (fun _ ↦ lt_of_le_of_lt List.count_le_length (lt_of_le_of_lt hxlen hB))
        (fun _ ↦ lt_of_le_of_lt List.count_le_length (lt_of_le_of_lt hpx_len hB))
    have hsp_mem : (S, P) ∈ closedPairs k B r := by
      simp only [closedPairs, List.mem_filter, List.mem_flatMap, List.mem_map]
      exact ⟨⟨S, hS_mem, P, hP_mem, rfl⟩, hclosed⟩
    have hcheck_r := hcheck r hr_pos hr_le
    dsimp only [checkClosedPairs] at hcheck_r
    have hcheck_sp := List.all_eq_true.mp hcheck_r (S, P) hsp_mem
    simp only [decide_eq_true_eq] at hcheck_sp
    have hwlen : ((peaPattern k)^[2] x).length ≤ B :=
      length_iterate_le_lengthBoundFloor hk hxlen 2
    rw [hnext_eq, fastPea_iterate_eq hk hB hwlen (M r)] at hcheck_sp
    have hfix_iter : Function.IsFixedPt (peaPattern k) ((peaPattern k)^[M r + 2] x) := by
      rw [Function.iterate_add_apply]
      have hlen_m : ((peaPattern k)^[M r] ((peaPattern k)^[2] x)).length < k * k :=
        lt_of_le_of_lt (length_iterate_le_lengthBoundFloor hk hwlen (M r)) hB
      rwa [fastPea_eq hk hlen_m] at hcheck_sp
    exact isFixedPt_of_isPeriodicPt_of_iterate_isFixedPt hp hx hfix_iter

private lemma base4_closedPairs_r1 : checkClosedPairs 4 10 1 10 = true := by decide
private lemma base4_closedPairs_r2 : checkClosedPairs 4 10 2 8 = true := by decide
private lemma base4_closedPairs_r3 : checkClosedPairs 4 10 3 8 = true := by decide
private lemma base4_closedPairs_r4 : checkClosedPairs 4 10 4 5 = true := by decide

/-- Every periodic point of `𝒫₄` is a fixed point (there are no base-4 cycles of period `≥ 2`). -/
theorem base4_no_nontrivial_cycle {x : List (Fin 4)} {p : ℕ} (hp : 0 < p)
    (hx : Function.IsPeriodicPt (peaPattern 4) p x) :
    Function.IsFixedPt (peaPattern 4) x := by
  let M : ℕ → ℕ := fun r ↦ match r with | 1 => 10 | 2 => 8 | 3 => 8 | _ => 5
  refine isFixedPt_of_closedPairs_all (k := 4) (M := M) (by omega)
    (by rw [lengthBoundFloor_four]; omega) ?_ hp hx
  intro r hr1 hr4
  rw [lengthBoundFloor_four]
  have hcases : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact base4_closedPairs_r1
  · exact base4_closedPairs_r2
  · exact base4_closedPairs_r3
  · exact base4_closedPairs_r4

/-- Every base-4 word has minimal period at most `1` under `𝒫₄`. -/
theorem base4_minimalPeriod_le_one (x : List (Fin 4)) :
    Function.minimalPeriod (peaPattern 4) x ≤ 1 :=
  minimalPeriod_le_one_of_no_nontrivial_cycle
    (fun _ _ hp hx ↦ base4_no_nontrivial_cycle hp hx) x

/-- Every orbit of `𝒫₄` eventually reaches a fixed point. -/
theorem base4_eventually_fixed (x₀ : List (Fin 4)) :
    ∃ N, Function.IsFixedPt (peaPattern 4) ((peaPattern 4)^[N] x₀) := by
  obtain ⟨N, p, hp, hper⟩ := peaPattern_eventually_periodic (k := 4) (by omega) x₀
  exact ⟨N, base4_no_nontrivial_cycle hp hper⟩

private lemma base5_closedPairs_r1 : checkClosedPairs 5 12 1 11 = true := by decide
private lemma base5_closedPairs_r2 : checkClosedPairs 5 12 2 10 = true := by decide
private lemma base5_closedPairs_r3 : checkClosedPairs 5 12 3 9 = true := by decide
private lemma base5_closedPairs_r4 : checkClosedPairs 5 12 4 8 = true := by decide
private lemma base5_closedPairs_r5 : checkClosedPairs 5 12 5 6 = true := by decide

/-- Every periodic point of `𝒫₅` is a fixed point (there are no base-5 cycles of period `≥ 2`). -/
theorem base5_no_nontrivial_cycle {x : List (Fin 5)} {p : ℕ} (hp : 0 < p)
    (hx : Function.IsPeriodicPt (peaPattern 5) p x) :
    Function.IsFixedPt (peaPattern 5) x := by
  let M : ℕ → ℕ := fun r ↦ match r with | 1 => 11 | 2 => 10 | 3 => 9 | 4 => 8 | _ => 6
  refine isFixedPt_of_closedPairs_all (k := 5) (M := M) (by omega)
    (by rw [lengthBoundFloor_five]; omega) ?_ hp hx
  intro r hr1 hr5
  rw [lengthBoundFloor_five]
  have hcases : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · exact base5_closedPairs_r1
  · exact base5_closedPairs_r2
  · exact base5_closedPairs_r3
  · exact base5_closedPairs_r4
  · exact base5_closedPairs_r5

/-- Every base-5 word has minimal period at most `1` under `𝒫₅`. -/
theorem base5_minimalPeriod_le_one (x : List (Fin 5)) :
    Function.minimalPeriod (peaPattern 5) x ≤ 1 :=
  minimalPeriod_le_one_of_no_nontrivial_cycle
    (fun _ _ hp hx ↦ base5_no_nontrivial_cycle hp hx) x

/-- Every orbit of `𝒫₅` eventually reaches a fixed point. -/
theorem base5_eventually_fixed (x₀ : List (Fin 5)) :
    ∃ N, Function.IsFixedPt (peaPattern 5) ((peaPattern 5)^[N] x₀) := by
  obtain ⟨N, p, hp, hper⟩ := peaPattern_eventually_periodic (k := 5) (by omega) x₀
  exact ⟨N, base5_no_nontrivial_cycle hp hper⟩

/-! ### Universal 2-cycle for every base `k ≥ 6` -/

/-- First word `152413423110` of the universal 2-cycle in every base `k ≥ 6`. -/
@[expose] def cycleTwoWordA (k : ℕ) (hk : 6 ≤ k) : List (Fin k) :=
  [⟨1, by omega⟩, ⟨5, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩,
   ⟨1, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨2, by omega⟩,
   ⟨3, by omega⟩, ⟨1, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩]

/-- Definitional unfolding of `cycleTwoWordA`. -/
lemma cycleTwoWordA_def (k : ℕ) (hk : 6 ≤ k) :
    cycleTwoWordA k hk =
      [⟨1, by omega⟩, ⟨5, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩,
       ⟨1, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨2, by omega⟩,
       ⟨3, by omega⟩, ⟨1, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩] :=
  rfl

/-- Second word `152423224110` of the universal 2-cycle in every base `k ≥ 6`. -/
@[expose] def cycleTwoWordB (k : ℕ) (hk : 6 ≤ k) : List (Fin k) :=
  [⟨1, by omega⟩, ⟨5, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩,
   ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨2, by omega⟩, ⟨2, by omega⟩,
   ⟨4, by omega⟩, ⟨1, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩]

/-- Definitional unfolding of `cycleTwoWordB`. -/
lemma cycleTwoWordB_def (k : ℕ) (hk : 6 ≤ k) :
    cycleTwoWordB k hk =
      [⟨1, by omega⟩, ⟨5, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩,
       ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨2, by omega⟩, ⟨2, by omega⟩,
       ⟨4, by omega⟩, ⟨1, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩] :=
  rfl

private lemma eq_of_pairwise_gt_of_mem_iff {α : Type*} [LinearOrder α] {l₁ l₂ : List α}
    (h₁ : l₁.Pairwise (· > ·)) (h₂ : l₂.Pairwise (· > ·))
    (hmem : ∀ a, a ∈ l₁ ↔ a ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b ys => exact absurd ((hmem b).mpr List.mem_cons_self) List.not_mem_nil
  | cons a xs ih =>
    cases l₂ with
    | nil => exact absurd ((hmem a).mp List.mem_cons_self) List.not_mem_nil
    | cons b ys =>
      rw [List.pairwise_cons] at h₁ h₂
      have hab : a = b := by
        rcases List.mem_cons.mp ((hmem a).mp List.mem_cons_self) with rfl | ha_ys
        · rfl
        · rcases List.mem_cons.mp ((hmem b).mpr List.mem_cons_self) with rfl | hb_xs
          · rfl
          · exact absurd (lt_trans (h₁.1 b hb_xs) (h₂.1 a ha_ys)) (lt_irrefl b)
      subst hab
      congr 1
      refine ih h₁.2 h₂.2 fun c ↦ ?_
      have hc := hmem c
      constructor
      · intro hcx
        have hne : c ≠ a := ne_of_lt (h₁.1 c hcx)
        rcases List.mem_cons.mp (hc.mp (List.mem_cons_of_mem a hcx)) with rfl | hcy
        · exact absurd rfl hne
        · exact hcy
      · intro hcy
        have hne : c ≠ a := ne_of_lt (h₂.1 c hcy)
        rcases List.mem_cons.mp (hc.mpr (List.mem_cons_of_mem a hcy)) with rfl | hcx
        · exact absurd rfl hne
        · exact hcx

private lemma activeDigits_eq_five_down_to_zero {k : ℕ} (hk : 6 ≤ k) {x : List (Fin k)}
    (hmem : ∀ b : Fin k, x.count b ≠ 0 ↔ b.val < 6) :
    activeDigits k x =
      [⟨5, by omega⟩, ⟨4, by omega⟩, ⟨3, by omega⟩,
       ⟨2, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩] := by
  refine eq_of_pairwise_gt_of_mem_iff (activeDigits_pairwise_gt k x) ?_ ?_
  · simp
  · intro b
    rw [mem_activeDigits, hmem b]
    simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff]
    omega

/-- In every base `k ≥ 6`, `𝒫_k` maps `152413423110` to `152423224110`. -/
theorem peaPattern_cycleTwoWordA {k : ℕ} (hk : 6 ≤ k) :
    peaPattern k (cycleTwoWordA k hk) = cycleTwoWordB k hk := by
  have hact : activeDigits k (cycleTwoWordA k hk) =
      [⟨5, by omega⟩, ⟨4, by omega⟩, ⟨3, by omega⟩,
       ⟨2, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩] := by
    refine activeDigits_eq_five_down_to_zero hk fun b ↦ ?_
    rw [ne_eq, List.count_eq_zero, not_not, cycleTwoWordA_def]
    simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff]
    omega
  set w := cycleTwoWordA k hk
  have hc5 : w.count ⟨5, by omega⟩ = 1 := by simp [w, cycleTwoWordA_def, Fin.ext_iff]
  have hc4 : w.count ⟨4, by omega⟩ = 2 := by simp [w, cycleTwoWordA_def, Fin.ext_iff]
  have hc3 : w.count ⟨3, by omega⟩ = 2 := by simp [w, cycleTwoWordA_def, Fin.ext_iff]
  have hc2 : w.count ⟨2, by omega⟩ = 2 := by simp [w, cycleTwoWordA_def, Fin.ext_iff]
  have hc1 : w.count ⟨1, by omega⟩ = 4 := by simp [w, cycleTwoWordA_def, Fin.ext_iff]
  have hc0 : w.count ⟨0, by omega⟩ = 1 := by simp [w, cycleTwoWordA_def, Fin.ext_iff]
  rw [peaPattern_eq_flatMap_activeDigits, hact]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
    hc5, hc4, hc3, hc2, hc1, hc0,
    baseDigits_of_lt (by omega : 2 ≤ k) (by omega : (1 : ℕ) ≠ 0) (by omega : 1 < k),
    baseDigits_of_lt (by omega : 2 ≤ k) (by omega : (2 : ℕ) ≠ 0) (by omega : 2 < k),
    baseDigits_of_lt (by omega : 2 ≤ k) (by omega : (4 : ℕ) ≠ 0) (by omega : 4 < k),
    cycleTwoWordB_def]
  rfl

/-- In every base `k ≥ 6`, `𝒫_k` maps `152423224110` back to `152413423110`. -/
theorem peaPattern_cycleTwoWordB {k : ℕ} (hk : 6 ≤ k) :
    peaPattern k (cycleTwoWordB k hk) = cycleTwoWordA k hk := by
  have hact : activeDigits k (cycleTwoWordB k hk) =
      [⟨5, by omega⟩, ⟨4, by omega⟩, ⟨3, by omega⟩,
       ⟨2, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩] := by
    refine activeDigits_eq_five_down_to_zero hk fun b ↦ ?_
    rw [ne_eq, List.count_eq_zero, not_not, cycleTwoWordB_def]
    simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff]
    omega
  set w := cycleTwoWordB k hk
  have hc5 : w.count ⟨5, by omega⟩ = 1 := by simp [w, cycleTwoWordB_def, Fin.ext_iff]
  have hc4 : w.count ⟨4, by omega⟩ = 2 := by simp [w, cycleTwoWordB_def, Fin.ext_iff]
  have hc3 : w.count ⟨3, by omega⟩ = 1 := by simp [w, cycleTwoWordB_def, Fin.ext_iff]
  have hc2 : w.count ⟨2, by omega⟩ = 4 := by simp [w, cycleTwoWordB_def, Fin.ext_iff]
  have hc1 : w.count ⟨1, by omega⟩ = 3 := by simp [w, cycleTwoWordB_def, Fin.ext_iff]
  have hc0 : w.count ⟨0, by omega⟩ = 1 := by simp [w, cycleTwoWordB_def, Fin.ext_iff]
  rw [peaPattern_eq_flatMap_activeDigits, hact]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
    hc5, hc4, hc3, hc2, hc1, hc0,
    baseDigits_of_lt (by omega : 2 ≤ k) (by omega : (1 : ℕ) ≠ 0) (by omega : 1 < k),
    baseDigits_of_lt (by omega : 2 ≤ k) (by omega : (2 : ℕ) ≠ 0) (by omega : 2 < k),
    baseDigits_of_lt (by omega : 2 ≤ k) (by omega : (3 : ℕ) ≠ 0) (by omega : 3 < k),
    baseDigits_of_lt (by omega : 2 ≤ k) (by omega : (4 : ℕ) ≠ 0) (by omega : 4 < k),
    cycleTwoWordA_def]
  rfl

/-- The two words `152413423110` and `152423224110` are distinct in every base `k ≥ 6`. -/
theorem cycleTwoWordA_ne_B {k : ℕ} (hk : 6 ≤ k) :
    cycleTwoWordA k hk ≠ cycleTwoWordB k hk := by
  intro h
  have h4 := congrArg (fun l : List (Fin k) ↦ l[4]?.map Fin.val) h
  simp [cycleTwoWordA_def, cycleTwoWordB_def] at h4

/-- Every base `k ≥ 6` admits a word of minimal period `2` under `𝒫_k`. -/
theorem base_ge_six_exists_cycle_two {k : ℕ} (hk : 6 ≤ k) :
    ∃ x : List (Fin k), Function.minimalPeriod (peaPattern k) x = 2 := by
  refine ⟨cycleTwoWordA k hk, ?_⟩
  have hper : Function.IsPeriodicPt (peaPattern k) 2 (cycleTwoWordA k hk) := by
    change peaPattern k (peaPattern k (cycleTwoWordA k hk)) = cycleTwoWordA k hk
    rw [peaPattern_cycleTwoWordA hk, peaPattern_cycleTwoWordB hk]
  have hdvd : Function.minimalPeriod (peaPattern k) (cycleTwoWordA k hk) ∣ 2 :=
    hper.minimalPeriod_dvd
  have hpos : 0 < Function.minimalPeriod (peaPattern k) (cycleTwoWordA k hk) :=
    Function.minimalPeriod_pos_of_mem_periodicPts ⟨2, by omega, hper⟩
  have hne1 : Function.minimalPeriod (peaPattern k) (cycleTwoWordA k hk) ≠ 1 := by
    intro h1
    have hfix : peaPattern k (cycleTwoWordA k hk) = cycleTwoWordA k hk :=
      Function.minimalPeriod_eq_one_iff_isFixedPt.mp h1
    exact cycleTwoWordA_ne_B hk ((peaPattern_cycleTwoWordA hk).symm.trans hfix).symm
  have hle : Function.minimalPeriod (peaPattern k) (cycleTwoWordA k hk) ≤ 2 :=
    Nat.le_of_dvd (by omega) hdvd
  omega

/-! ### Complete exact cycle dichotomy across all bases `k ≥ 2` -/

/-- Exact cycle dichotomy across all bases `k ≥ 2`: the Pea Pattern transformation `𝒫_k` has a
periodic orbit of minimal period at least `2` if and only if `k = 3` or `k ≥ 6`. -/
theorem exists_nontrivial_cycle_iff {k : ℕ} (hk : 2 ≤ k) :
    (∃ x : List (Fin k), 2 ≤ Function.minimalPeriod (peaPattern k) x) ↔ k = 3 ∨ 6 ≤ k := by
  constructor
  · rintro ⟨x, hx⟩
    by_cases hk2 : k = 2
    · subst hk2
      exact absurd hx (not_le.mpr (lt_of_le_of_lt (base2_minimalPeriod_le_one x) (by omega)))
    · by_cases hk4 : k = 4
      · subst hk4
        exact absurd hx (not_le.mpr (lt_of_le_of_lt (base4_minimalPeriod_le_one x) (by omega)))
      · by_cases hk5 : k = 5
        · subst hk5
          exact absurd hx (not_le.mpr (lt_of_le_of_lt (base5_minimalPeriod_le_one x) (by omega)))
        · omega
  · rintro (rfl | hk6)
    · refine ⟨[1, 0, 2, 1, 0, 1, 1, 0], ?_⟩
      have h := base3_cycle_three.2.2.2
      omega
    · obtain ⟨x, hx⟩ := base_ge_six_exists_cycle_two hk6
      exact ⟨x, by omega⟩

/-! ### Exact cycle classification for bases `3` and `6` (Tables 5 and 8) -/

private lemma minimalPeriod_eq_two_of_swap {α : Type*} {f : α → α} {a b : α}
    (hab : f a = b) (hba : f b = a) (hne : a ≠ b) :
    Function.minimalPeriod f a = 2 := by
  have hper : Function.IsPeriodicPt f 2 a := by
    change f (f a) = a
    rw [hab, hba]
  have hdvd : Function.minimalPeriod f a ∣ 2 := hper.minimalPeriod_dvd
  have hpos : 0 < Function.minimalPeriod f a :=
    Function.minimalPeriod_pos_of_mem_periodicPts ⟨2, by omega, hper⟩
  have hne1 : Function.minimalPeriod f a ≠ 1 := by
    intro h1
    have hfix : f a = a := Function.minimalPeriod_eq_one_iff_isFixedPt.mp h1
    exact hne (hfix.symm.trans hab)
  have hle : Function.minimalPeriod f a ≤ 2 := Nat.le_of_dvd (by omega) hdvd
  omega

private lemma minimalPeriod_eq_three_of_cycle3 {α : Type*} {f : α → α} {a b c : α}
    (hab : f a = b) (hbc : f b = c) (hca : f c = a) (hne : a ≠ b) :
    Function.minimalPeriod f a = 3 := by
  have hper : Function.IsPeriodicPt f 3 a := by
    change f (f (f a)) = a
    rw [hab, hbc, hca]
  have hdvd : Function.minimalPeriod f a ∣ 3 := hper.minimalPeriod_dvd
  have hpos : 0 < Function.minimalPeriod f a :=
    Function.minimalPeriod_pos_of_mem_periodicPts ⟨3, by omega, hper⟩
  have hne1 : Function.minimalPeriod f a ≠ 1 := by
    intro h1
    have hfix : f a = a := Function.minimalPeriod_eq_one_iff_isFixedPt.mp h1
    exact hne (hfix.symm.trans hab)
  obtain ⟨q, hq⟩ := hdvd
  have hle : Function.minimalPeriod f a ≤ 3 := Nat.le_of_dvd (by omega) ⟨q, hq⟩
  rcases h : Function.minimalPeriod f a with _ | _ | _ | d
  · omega
  · exact absurd h hne1
  · rw [h] at hq; omega
  · omega

private lemma mem_orbit_of_isPeriodicPt {α : Type*} {f : α → α} {p N : ℕ} {x : α}
    (hp : 0 < p) (hx : Function.IsPeriodicPt f p x) {C : List α}
    (hC : ∀ u ∈ C, f u ∈ C) (hN : f^[N] x ∈ C) : x ∈ C := by
  have hmul : ∀ q : ℕ, f^[q * p] x = x := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, Function.iterate_add_apply, hx.eq, ih]
  have hle : N ≤ N * p := Nat.le_mul_of_pos_right N hp
  have hstay : ∀ m, f^[m] (f^[N] x) ∈ C := by
    intro m
    induction m with
    | zero => exact hN
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact hC _ ih
  have hx' := hstay (N * p - N)
  rwa [← Function.iterate_add_apply, Nat.sub_add_cancel hle, hmul N] at hx'

/-- The `3` words forming the unique nontrivial base-`3` Pea Pattern cycle
`10210110 → 12111100 → 1212120`. -/
@[expose] def base3CycleWords : List (List (Fin 3)) :=
  [ [1, 0, 2, 1, 0, 1, 1, 0],
    [1, 2, 1, 1, 1, 1, 0, 0],
    [1, 2, 1, 2, 1, 2, 0] ]

private lemma peaPattern_base3_count_lt_nine {y : List (Fin 3)} (hy : y.length ≤ 9) (b : Fin 3) :
    (peaPattern 3 y).count b < 9 := by
  by_contra hnot
  have hge9 : 9 ≤ (peaPattern 3 y).count b := Nat.le_of_not_lt hnot
  have hpy_le9 : (peaPattern 3 y).length ≤ 9 := by
    have := length_peaPattern_le_lengthBoundFloor (k := 3) (by omega)
      (by rwa [lengthBoundFloor_three])
    rwa [lengthBoundFloor_three] at this
  have hcount_le : (peaPattern 3 y).count b ≤ (peaPattern 3 y).length := List.count_le_length
  have hpy_eq9 : (peaPattern 3 y).length = 9 := by omega
  have hbc9 : (peaPattern 3 y).count b = 9 := by omega
  have hpy_ne : peaPattern 3 y ≠ [] := by intro h; simp [h] at hpy_eq9
  have hy_ne : y ≠ [] := fun h ↦ hpy_ne (by simp [h])
  have hall_b : ∀ d ∈ peaPattern 3 y, d = b := by
    intro d hd
    by_contra hne
    have hpos : 0 < (peaPattern 3 y).count d := List.count_pos_iff.mpr hd
    have hdisj : (peaPattern 3 y).count d + (peaPattern 3 y).count b ≤ (peaPattern 3 y).length := by
      calc (peaPattern 3 y).count d + (peaPattern 3 y).count b
          = ∑ j ∈ ({d, b} : Finset (Fin 3)), (peaPattern 3 y).count j := by
            rw [Finset.sum_insert (Finset.notMem_singleton.mpr hne), Finset.sum_singleton]
        _ ≤ ∑ j : Fin 3, (peaPattern 3 y).count j :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        _ = (peaPattern 3 y).length := sum_count_eq_length _
    omega
  have hS_sub : activeDigitSet y ⊆ {b} := by
    intro d hd
    have hd_mem : d ∈ peaPattern 3 y := mem_peaPattern_of_mem (mem_activeDigitSet_iff_mem.mp hd)
    exact Finset.mem_singleton.mpr (hall_b d hd_mem)
  have hS_pos : 0 < (activeDigitSet y).card :=
    Finset.card_pos.mpr (activeDigitSet_nonempty_iff.mpr hy_ne)
  have hS_le1 : (activeDigitSet y).card ≤ 1 :=
    (Finset.card_le_card hS_sub).trans_eq (Finset.card_singleton b)
  have hS_eq1 : (activeDigitSet y).card = 1 := by omega
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hS_eq1
  have hsum_y : y.count a = y.length := by
    have hs := sum_count_activeDigitSet y
    rw [ha, Finset.sum_singleton] at hs
    exact hs
  have hlen_py := length_peaPattern (k := 3) (by omega) y
  rw [ha, Finset.sum_singleton, hsum_y] at hlen_py
  have hy_pos : 0 < y.length := List.length_pos_of_ne_nil hy_ne
  have hlog : Nat.log 3 y.length ≤ 2 := by
    refine Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) ?_)
    change y.length < 27
    omega
  omega

private def checkClosedPairsBase3 (r : ℕ) : Bool :=
  (closedPairs 3 9 r).all fun sp ↦
    let u := (fastPea 3)^[5] (fastNextWord 3 sp.1 sp.2)
    decide (fastPea 3 u = u ∨ u ∈ base3CycleWords)

private lemma base3_closedPairs_r1 : checkClosedPairsBase3 1 = true := by decide
private lemma base3_closedPairs_r2 : checkClosedPairsBase3 2 = true := by decide
private lemma base3_closedPairs_r3 : checkClosedPairsBase3 3 = true := by decide

/-- Every periodic point of `𝒫₃` is either a fixed point or one of the `3` words in
`base3CycleWords`. -/
theorem base3_periodicPt_or_fixedPt {x : List (Fin 3)} {p : ℕ} (hp : 0 < p)
    (hx : Function.IsPeriodicPt (peaPattern 3) p x) :
    Function.IsFixedPt (peaPattern 3) x ∨ x ∈ base3CycleWords := by
  by_cases hnil : x = []
  · left; subst hnil; exact peaPattern_nil 3
  · have hper_iter : ∀ n, Function.IsPeriodicPt (peaPattern 3) p ((peaPattern 3)^[n] x) := by
      intro n
      change (peaPattern 3)^[p] ((peaPattern 3)^[n] x) = (peaPattern 3)^[n] x
      rw [← Function.iterate_add_apply, add_comm p n, Function.iterate_add_apply, hx.eq]
    have hlen_iter : ∀ n, ((peaPattern 3)^[n] x).length ≤ 9 := fun n ↦ by
      have h := length_le_lengthBoundFloor_of_isPeriodicPt (k := 3) (by omega) hp (hper_iter n)
      rwa [lengthBoundFloor_three] at h
    have hcnt_lt : ∀ n (b : Fin 3), ((peaPattern 3)^[n] x).count b < 9 := by
      intro n b
      have hpred : (peaPattern 3)^[n] x =
          peaPattern 3 ((peaPattern 3)^[(p - 1) + n] x) := by
        rw [← Function.iterate_succ_apply' (peaPattern 3),
          show Nat.succ ((p - 1) + n) = p + n by omega, Function.iterate_add_apply,
          (hper_iter n).eq]
      rw [hpred]
      exact peaPattern_base3_count_lt_nine (hlen_iter _) b
    have hfast : ∀ n, fastPea 3 ((peaPattern 3)^[n] x) = (peaPattern 3)^[n + 1] x := by
      intro n
      rw [Function.iterate_succ_apply', peaPattern_def]
      exact fastPeaFromCounts_eq (by omega) fun b ↦ hcnt_lt n b
    have hfast_iter : ∀ n m, (fastPea 3)^[m] ((peaPattern 3)^[n] x) = (peaPattern 3)^[n + m] x := by
      intro n m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Function.iterate_succ_apply', ih, hfast, add_assoc]
    set S : List (Fin 3) := activeDigits 3 x
    set r : ℕ := S.length
    set P : List ℕ := (S.map (fun b ↦ x.count b)).mergeSort (fun a b ↦ decide (b ≤ a))
    have hxlen : x.length ≤ 9 := hlen_iter 0
    obtain ⟨hr_pos, hr_le, hS_mem, hP_mem, hclosed, hnext_eq⟩ :=
      periodicPt_support_partition (k := 3) (B := 9) (by omega) hp hx hnil hxlen
        (hcnt_lt 0) (hcnt_lt 1)
    have hsp_mem : (S, P) ∈ closedPairs 3 9 r := by
      simp only [closedPairs, List.mem_filter, List.mem_flatMap, List.mem_map]
      exact ⟨⟨S, hS_mem, P, hP_mem, rfl⟩, hclosed⟩
    have hcheck_r : checkClosedPairsBase3 r = true := by
      have hcases : r = 1 ∨ r = 2 ∨ r = 3 := by
        dsimp only [r, S] at hr_pos hr_le ⊢
        omega
      rcases hcases with hr | hr | hr <;> rw [hr]
      · exact base3_closedPairs_r1
      · exact base3_closedPairs_r2
      · exact base3_closedPairs_r3
    dsimp only [checkClosedPairsBase3] at hcheck_r
    have hcheck_sp := List.all_eq_true.mp hcheck_r (S, P) hsp_mem
    simp only [decide_eq_true_eq] at hcheck_sp
    rw [hnext_eq, hfast_iter 2 5, show 2 + 5 = 7 from rfl] at hcheck_sp
    rcases hcheck_sp with hfix | hcyc
    · left
      have hfix' : Function.IsFixedPt (peaPattern 3) ((peaPattern 3)^[7] x) := by
        rw [Function.IsFixedPt, ← Function.iterate_succ_apply' (peaPattern 3), ← hfast 7]
        exact hfix
      exact isFixedPt_of_isPeriodicPt_of_iterate_isFixedPt hp hx hfix'
    · right
      have hclosed_cyc : ∀ w ∈ base3CycleWords, peaPattern 3 w ∈ base3CycleWords := by decide
      exact mem_orbit_of_isPeriodicPt hp hx hclosed_cyc hcyc

private lemma base3CycleWords_minimalPeriod {w : List (Fin 3)} (hw : w ∈ base3CycleWords) :
    Function.minimalPeriod (peaPattern 3) w = 3 := by
  simp only [base3CycleWords, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact @minimalPeriod_eq_three_of_cycle3 _ _ _ [1, 2, 1, 1, 1, 1, 0, 0]
      [1, 2, 1, 2, 1, 2, 0] (by decide) (by decide) (by decide) (by decide)
  · exact @minimalPeriod_eq_three_of_cycle3 _ _ _ [1, 2, 1, 2, 1, 2, 0]
      [1, 0, 2, 1, 0, 1, 1, 0] (by decide) (by decide) (by decide) (by decide)
  · exact @minimalPeriod_eq_three_of_cycle3 _ _ _ [1, 0, 2, 1, 0, 1, 1, 0]
      [1, 2, 1, 1, 1, 1, 0, 0] (by decide) (by decide) (by decide) (by decide)

/-- Base `3` admits no cycle of minimal period `2` (`arXiv:1708.06452v9`, Table 5). -/
theorem base3_no_two_cycle (x : List (Fin 3)) :
    Function.minimalPeriod (peaPattern 3) x ≠ 2 := by
  intro h2
  have hper : Function.IsPeriodicPt (peaPattern 3) 2 x := by
    rw [← h2]; exact Function.isPeriodicPt_minimalPeriod (peaPattern 3) x
  rcases base3_periodicPt_or_fixedPt (by omega) hper with hfix | hmem
  · have := Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hfix
    omega
  · have := base3CycleWords_minimalPeriod hmem
    omega

/-- Complete classification of nontrivial cycles in base `3`: every word of minimal period `≥ 2`
belongs to `base3CycleWords` and has minimal period `3`. -/
theorem base3_cycle_three_unique {x : List (Fin 3)}
    (hx : 2 ≤ Function.minimalPeriod (peaPattern 3) x) :
    x ∈ base3CycleWords ∧ Function.minimalPeriod (peaPattern 3) x = 3 := by
  have hpos : 0 < Function.minimalPeriod (peaPattern 3) x := by omega
  have hper : Function.IsPeriodicPt (peaPattern 3) (Function.minimalPeriod (peaPattern 3) x) x :=
    Function.isPeriodicPt_minimalPeriod (peaPattern 3) x
  rcases base3_periodicPt_or_fixedPt hpos hper with hfix | hmem
  · have := Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hfix
    omega
  · exact ⟨hmem, base3CycleWords_minimalPeriod hmem⟩

/-- The `2` words forming the unique nontrivial base-`6` Pea Pattern cycle
`152413423110 ↔ 152423224110`. -/
@[expose] def base6CycleWords : List (List (Fin 6)) :=
  [cycleTwoWordA 6 (by decide), cycleTwoWordB 6 (by decide)]

private def base6CycLit : List (List (Fin 6)) :=
  [[1, 5, 2, 4, 1, 3, 4, 2, 3, 1, 1, 0], [1, 5, 2, 4, 2, 3, 2, 2, 4, 1, 1, 0]]

private lemma base6CycleWords_eq : base6CycleWords = base6CycLit := by decide

private def base6Steps (r : ℕ) : ℕ :=
  match r with | 1 => 11 | 2 => 9 | 3 => 9 | 4 => 9 | 5 => 7 | _ => 6

private def checkClosedPairBase6 (M : ℕ) (S : List (Fin 6)) (P : List ℕ) : Bool :=
  if isSupportClosed 6 S P then
    let u := (fastPea 6)^[M] (fastNextWord 6 S P)
    decide (fastPea 6 u = u ∨ u ∈ base6CycLit)
  else true

private def checkClosedPairsBase6 (r : ℕ) : Bool :=
  (sublistsOfSize (List.finRange 6).reverse r).all fun S ↦
    (posPartitionsAux r 14 14).all fun P ↦ checkClosedPairBase6 (base6Steps r) S P

private lemma base6_sub4_eq :
    sublistsOfSize (List.finRange 6).reverse 4 =
      (sublistsOfSize (List.finRange 6).reverse 4).take 3 ++
      ((sublistsOfSize (List.finRange 6).reverse 4).drop 3).take 3 ++
      ((sublistsOfSize (List.finRange 6).reverse 4).drop 6).take 3 ++
      ((sublistsOfSize (List.finRange 6).reverse 4).drop 9).take 3 ++
      (sublistsOfSize (List.finRange 6).reverse 4).drop 12 := by decide

private lemma base6_sub5_eq :
    sublistsOfSize (List.finRange 6).reverse 5 =
      (sublistsOfSize (List.finRange 6).reverse 5).take 2 ++
      ((sublistsOfSize (List.finRange 6).reverse 5).drop 2).take 2 ++
      (sublistsOfSize (List.finRange 6).reverse 5).drop 4 := by decide

private lemma base6_closedPairs_r1 : checkClosedPairsBase6 1 = true := by decide
private lemma base6_closedPairs_r2 : checkClosedPairsBase6 2 = true := by decide
private lemma base6_closedPairs_r3 : checkClosedPairsBase6 3 = true := by decide
private lemma base6_closedPairs_r4a :
    ((sublistsOfSize (List.finRange 6).reverse 4).take 3).all (fun S ↦
      (posPartitionsAux 4 14 14).all fun P ↦ checkClosedPairBase6 (base6Steps 4) S P) = true := by
  decide

private lemma base6_closedPairs_r4b :
    (((sublistsOfSize (List.finRange 6).reverse 4).drop 3).take 3).all (fun S ↦
      (posPartitionsAux 4 14 14).all fun P ↦ checkClosedPairBase6 (base6Steps 4) S P) = true := by
  decide

private lemma base6_closedPairs_r4c :
    (((sublistsOfSize (List.finRange 6).reverse 4).drop 6).take 3).all (fun S ↦
      (posPartitionsAux 4 14 14).all fun P ↦ checkClosedPairBase6 (base6Steps 4) S P) = true := by
  decide

private lemma base6_closedPairs_r4d :
    (((sublistsOfSize (List.finRange 6).reverse 4).drop 9).take 3).all (fun S ↦
      (posPartitionsAux 4 14 14).all fun P ↦ checkClosedPairBase6 (base6Steps 4) S P) = true := by
  decide

private lemma base6_closedPairs_r4e :
    ((sublistsOfSize (List.finRange 6).reverse 4).drop 12).all (fun S ↦
      (posPartitionsAux 4 14 14).all fun P ↦ checkClosedPairBase6 (base6Steps 4) S P) = true := by
  decide

private lemma base6_closedPairs_r4 : checkClosedPairsBase6 4 = true := by
  rw [checkClosedPairsBase6, base6_sub4_eq]
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨base6_closedPairs_r4a, base6_closedPairs_r4b⟩, base6_closedPairs_r4c⟩,
    base6_closedPairs_r4d⟩, base6_closedPairs_r4e⟩
private lemma base6_closedPairs_r5 : checkClosedPairsBase6 5 = true := by
  rw [checkClosedPairsBase6, base6_sub5_eq]
  simp only [List.all_append, Bool.and_eq_true]
  refine ⟨⟨by decide, by decide⟩, by decide⟩
private lemma base6_closedPairs_r6 : checkClosedPairsBase6 6 = true := by decide

/-- Every periodic point of `𝒫₆` is either a fixed point or one of the `2` words in
`base6CycleWords`. -/
theorem base6_periodicPt_or_fixedPt {x : List (Fin 6)} {p : ℕ} (hp : 0 < p)
    (hx : Function.IsPeriodicPt (peaPattern 6) p x) :
    Function.IsFixedPt (peaPattern 6) x ∨ x ∈ base6CycleWords := by
  by_cases hnil : x = []
  · left; subst hnil; exact peaPattern_nil 6
  · set B : ℕ := 14
    set S : List (Fin 6) := activeDigits 6 x
    set r : ℕ := S.length
    set P : List ℕ := (S.map (fun b ↦ x.count b)).mergeSort (fun a b ↦ decide (b ≤ a))
    have hB : lengthBoundFloor 6 = 14 := lengthBoundFloor_six
    have hxlen : x.length ≤ 14 := by
      have := length_le_lengthBoundFloor_of_isPeriodicPt (k := 6) (by omega) hp hx
      rwa [hB] at this
    have hpx_len : (peaPattern 6 x).length ≤ 14 := by
      have := length_peaPattern_le_lengthBoundFloor (k := 6) (by omega) (by rwa [hB])
      rwa [hB] at this
    obtain ⟨hr_pos, hr_le, hS_mem, hP_mem, hclosed, hnext_eq⟩ :=
      periodicPt_support_partition (k := 6) (B := 14) (by omega) hp hx hnil hxlen
        (fun _ ↦ lt_of_le_of_lt List.count_le_length (by omega))
        (fun _ ↦ lt_of_le_of_lt List.count_le_length (by omega))
    have hcheck_r : checkClosedPairsBase6 r = true := by
      have hcases : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by
        dsimp only [r, S] at hr_pos hr_le ⊢
        omega
      rcases hcases with hr | hr | hr | hr | hr | hr <;> rw [hr]
      · exact base6_closedPairs_r1
      · exact base6_closedPairs_r2
      · exact base6_closedPairs_r3
      · exact base6_closedPairs_r4
      · exact base6_closedPairs_r5
      · exact base6_closedPairs_r6
    dsimp only [checkClosedPairsBase6] at hcheck_r
    have hcheck_S := List.all_eq_true.mp hcheck_r S hS_mem
    have hcheck_P := List.all_eq_true.mp hcheck_S P hP_mem
    unfold checkClosedPairBase6 at hcheck_P
    split_ifs at hcheck_P with hsc
    swap
    · exact absurd hclosed hsc
    rw [decide_eq_true_eq, ← base6CycleWords_eq] at hcheck_P
    have hwlen : ((peaPattern 6)^[2] x).length ≤ lengthBoundFloor 6 :=
      length_iterate_le_lengthBoundFloor (by omega) (by rwa [hB]) 2
    rw [hnext_eq, fastPea_iterate_eq (by omega) (by rw [hB]; omega) hwlen (base6Steps r)]
      at hcheck_P
    rcases hcheck_P with hfix | hcyc
    · left
      have hlen_m : ((peaPattern 6)^[base6Steps r] ((peaPattern 6)^[2] x)).length < 6 * 6 :=
        lt_of_le_of_lt (length_iterate_le_lengthBoundFloor (by omega) hwlen (base6Steps r))
          (by rw [hB]; omega)
      rw [fastPea_eq (by omega) hlen_m] at hfix
      have hfix_iter :
          Function.IsFixedPt (peaPattern 6) ((peaPattern 6)^[base6Steps r + 2] x) := by
        change peaPattern 6 ((peaPattern 6)^[base6Steps r + 2] x) =
          (peaPattern 6)^[base6Steps r + 2] x
        rw [Function.iterate_add_apply]
        exact hfix
      exact isFixedPt_of_isPeriodicPt_of_iterate_isFixedPt hp hx hfix_iter
    · right
      have hclosed_cyc : ∀ w ∈ base6CycleWords, peaPattern 6 w ∈ base6CycleWords := by decide
      rw [← Function.iterate_add_apply (peaPattern 6)] at hcyc
      exact mem_orbit_of_isPeriodicPt hp hx hclosed_cyc hcyc

/-- Base `6` admits no cycle of minimal period `3` (`arXiv:1708.06452v9`, Table 8). -/
theorem base6_no_three_cycle (x : List (Fin 6)) :
    Function.minimalPeriod (peaPattern 6) x ≠ 3 := by
  intro h3
  have hper : Function.IsPeriodicPt (peaPattern 6) 3 x := by
    rw [← h3]; exact Function.isPeriodicPt_minimalPeriod (peaPattern 6) x
  rcases base6_periodicPt_or_fixedPt (by omega) hper with hfix | hmem
  · have := Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hfix
    omega
  · have h2 : ∀ w ∈ base6CycleWords, Function.minimalPeriod (peaPattern 6) w = 2 := by
      intro w hw
      simp only [base6CycleWords, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact minimalPeriod_eq_two_of_swap (peaPattern_cycleTwoWordA (by omega))
          (peaPattern_cycleTwoWordB (by omega)) (cycleTwoWordA_ne_B (by omega))
      · exact minimalPeriod_eq_two_of_swap (peaPattern_cycleTwoWordB (by omega))
          (peaPattern_cycleTwoWordA (by omega)) (cycleTwoWordA_ne_B (by omega)).symm
    have := h2 x hmem
    omega

/-- Complete classification of nontrivial cycles in base `6`: every word of minimal period `≥ 2`
belongs to `base6CycleWords` and has minimal period `2`. -/
theorem base6_cycle_two_unique {x : List (Fin 6)}
    (hx : 2 ≤ Function.minimalPeriod (peaPattern 6) x) :
    x ∈ base6CycleWords ∧ Function.minimalPeriod (peaPattern 6) x = 2 := by
  have hpos : 0 < Function.minimalPeriod (peaPattern 6) x := by omega
  have hper : Function.IsPeriodicPt (peaPattern 6) (Function.minimalPeriod (peaPattern 6) x) x :=
    Function.isPeriodicPt_minimalPeriod (peaPattern 6) x
  rcases base6_periodicPt_or_fixedPt hpos hper with hfix | hmem
  · have := Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hfix
    omega
  · refine ⟨hmem, ?_⟩
    simp only [base6CycleWords, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · exact minimalPeriod_eq_two_of_swap (peaPattern_cycleTwoWordA (by omega))
        (peaPattern_cycleTwoWordB (by omega)) (cycleTwoWordA_ne_B (by omega))
    · exact minimalPeriod_eq_two_of_swap (peaPattern_cycleTwoWordB (by omega))
        (peaPattern_cycleTwoWordA (by omega)) (cycleTwoWordA_ne_B (by omega)).symm

/-! ### Published 2-cycles for `k = 7..10` and universal 3-cycle for `k ≥ 7` (Tables 6, 7, 9) -/

private lemma valid_cycle2_pairs {k : ℕ} (ps : List (List (Fin k) × List (Fin k)))
    (h : ∀ q ∈ ps, peaPattern k q.1 = q.2 ∧ peaPattern k q.2 = q.1 ∧ q.1 ≠ q.2) :
    ∀ p ∈ ps, peaPattern k p.1 = p.2 ∧ peaPattern k p.2 = p.1 ∧ p.1 ≠ p.2 ∧
      Function.minimalPeriod (peaPattern k) p.1 = 2 := by
  intro p hp
  obtain ⟨h12, h21, hne⟩ := h p hp
  exact ⟨h12, h21, hne, minimalPeriod_eq_two_of_swap h12 h21 hne⟩

/-- The `3` period-2 cycles listed in Table 6 (`main.tex` lines 426–428) for `k = 7`. -/
@[expose] def table6Cycles7 : List (List (Fin 7) × List (Fin 7)) :=
  [ ([1, 5, 2, 4, 2, 3, 2, 2, 4, 1, 1, 0], [1, 5, 2, 4, 1, 3, 4, 2, 3, 1, 1, 0]),
    ([1, 6, 2, 4, 2, 3, 2, 2, 4, 1, 1, 0], [1, 6, 2, 4, 1, 3, 4, 2, 3, 1, 1, 0]),
    ([1, 6, 1, 5, 2, 4, 2, 3, 2, 2, 4, 1], [1, 6, 1, 5, 2, 4, 1, 3, 4, 2, 3, 1]) ]

/-- All `3` pairs in `table6Cycles7` are genuine minimal period-2 cycles of `𝒫₇`. -/
theorem table6Cycles7_all_valid :
    ∀ p ∈ table6Cycles7, peaPattern 7 p.1 = p.2 ∧ peaPattern 7 p.2 = p.1 ∧ p.1 ≠ p.2 ∧
      Function.minimalPeriod (peaPattern 7) p.1 = 2 :=
  valid_cycle2_pairs table6Cycles7 (by decide)

/-- The `6` valid base-`8` period-2 cycles listed in Table 6 (`main.tex` lines 426–432, excluding
the out-of-alphabet entry `{192423224110, 192413423110}` on line 429). -/
@[expose] def table6Cycles8Valid : List (List (Fin 8) × List (Fin 8)) :=
  [ ([1, 5, 2, 4, 2, 3, 2, 2, 4, 1, 1, 0], [1, 5, 2, 4, 1, 3, 4, 2, 3, 1, 1, 0]),
    ([1, 6, 2, 4, 2, 3, 2, 2, 4, 1, 1, 0], [1, 6, 2, 4, 1, 3, 4, 2, 3, 1, 1, 0]),
    ([1, 7, 2, 4, 2, 3, 2, 2, 4, 1, 1, 0], [1, 7, 2, 4, 1, 3, 4, 2, 3, 1, 1, 0]),
    ([1, 6, 1, 5, 2, 4, 2, 3, 2, 2, 4, 1], [1, 6, 1, 5, 2, 4, 1, 3, 4, 2, 3, 1]),
    ([1, 7, 1, 5, 2, 4, 2, 3, 2, 2, 4, 1], [1, 7, 1, 5, 2, 4, 1, 3, 4, 2, 3, 1]),
    ([1, 7, 1, 6, 2, 4, 2, 3, 2, 2, 4, 1], [1, 7, 1, 6, 2, 4, 1, 3, 4, 2, 3, 1]) ]

/-- All `6` base-`8` pairs in `table6Cycles8Valid` are genuine minimal period-2 cycles of `𝒫₈`. -/
theorem table6Cycles8Valid_all_valid :
    ∀ p ∈ table6Cycles8Valid, peaPattern 8 p.1 = p.2 ∧ peaPattern 8 p.2 = p.1 ∧ p.1 ≠ p.2 ∧
      Function.minimalPeriod (peaPattern 8) p.1 = 2 :=
  valid_cycle2_pairs table6Cycles8Valid (by decide)

/-- The word `192423224110` printed in the `k = 8` column of Table 6 (`main.tex` line 429),
represented over `Fin 10`. -/
@[expose] def table6InvalidEntry8 : List (Fin 10) := [1, 9, 2, 4, 2, 3, 2, 2, 4, 1, 1, 0]

/-- Witness showing `table6InvalidEntry8` (`192423224110`) contains digit `9 ∉ Σ₈`. -/
theorem table6_base8_invalid_entry : ∃ d ∈ table6InvalidEntry8, 8 ≤ d.val := by decide

/-- First word `1716252413226110` of a valid base-`8` 2-cycle omitted from Table 6. -/
@[expose] def base8ExtraCycleWordA : List (Fin 8) :=
  [1, 7, 1, 6, 2, 5, 2, 4, 1, 3, 2, 2, 6, 1, 1, 0]

/-- Second word `1726151413425110` of the valid base-`8` 2-cycle omitted from Table 6. -/
@[expose] def base8ExtraCycleWordB : List (Fin 8) :=
  [1, 7, 2, 6, 1, 5, 1, 4, 1, 3, 4, 2, 5, 1, 1, 0]

/-- Verification that `{1716252413226110, 1726151413425110}` is a genuine base-`8` cycle of minimal
period `2` not appearing in `table6Cycles8Valid`. -/
theorem base8_extra_cycle_two :
    peaPattern 8 base8ExtraCycleWordA = base8ExtraCycleWordB ∧
      peaPattern 8 base8ExtraCycleWordB = base8ExtraCycleWordA ∧
      base8ExtraCycleWordA ≠ base8ExtraCycleWordB ∧
      Function.minimalPeriod (peaPattern 8) base8ExtraCycleWordA = 2 ∧
      (base8ExtraCycleWordA, base8ExtraCycleWordB) ∉ table6Cycles8Valid := by
  have h12 : peaPattern 8 base8ExtraCycleWordA = base8ExtraCycleWordB := by decide
  have h21 : peaPattern 8 base8ExtraCycleWordB = base8ExtraCycleWordA := by decide
  have hne : base8ExtraCycleWordA ≠ base8ExtraCycleWordB := by decide
  have hnotin : (base8ExtraCycleWordA, base8ExtraCycleWordB) ∉ table6Cycles8Valid := by decide
  exact ⟨h12, h21, hne, minimalPeriod_eq_two_of_swap h12 h21 hne, hnotin⟩

/-- The `10` period-2 cycles listed in Table 7 (`main.tex` lines 446–455) for `k = 9`. -/
@[expose] def table7Cycles9 : List (List (Fin 9) × List (Fin 9)) :=
  [ ([1, 5, 2, 4, 2, 3, 2, 2, 4, 1, 1, 0], [1, 5, 2, 4, 1, 3, 4, 2, 3, 1, 1, 0]),
    ([1, 6, 2, 4, 2, 3, 2, 2, 4, 1, 1, 0], [1, 6, 2, 4, 1, 3, 4, 2, 3, 1, 1, 0]),
    ([1, 7, 2, 4, 2, 3, 2, 2, 4, 1, 1, 0], [1, 7, 2, 4, 1, 3, 4, 2, 3, 1, 1, 0]),
    ([1, 8, 2, 4, 2, 3, 2, 2, 4, 1, 1, 0], [1, 8, 2, 4, 1, 3, 4, 2, 3, 1, 1, 0]),
    ([1, 6, 1, 5, 2, 4, 2, 3, 2, 2, 4, 1], [1, 6, 1, 5, 2, 4, 1, 3, 4, 2, 3, 1]),
    ([1, 7, 1, 5, 2, 4, 2, 3, 2, 2, 4, 1], [1, 7, 1, 5, 2, 4, 1, 3, 4, 2, 3, 1]),
    ([1, 8, 1, 5, 2, 4, 2, 3, 2, 2, 4, 1], [1, 8, 1, 5, 2, 4, 1, 3, 4, 2, 3, 1]),
    ([1, 7, 1, 6, 2, 4, 2, 3, 2, 2, 4, 1], [1, 7, 1, 6, 2, 4, 1, 3, 4, 2, 3, 1]),
    ([1, 8, 1, 6, 2, 4, 2, 3, 2, 2, 4, 1], [1, 8, 1, 6, 2, 4, 1, 3, 4, 2, 3, 1]),
    ([1, 8, 1, 7, 2, 4, 2, 3, 2, 2, 4, 1], [1, 8, 1, 7, 2, 4, 1, 3, 4, 2, 3, 1]) ]

/-- All `10` pairs in `table7Cycles9` are genuine minimal period-2 cycles of `𝒫₉`. -/
theorem table7Cycles9_all_valid :
    ∀ p ∈ table7Cycles9, peaPattern 9 p.1 = p.2 ∧ peaPattern 9 p.2 = p.1 ∧ p.1 ≠ p.2 ∧
      Function.minimalPeriod (peaPattern 9) p.1 = 2 :=
  valid_cycle2_pairs table7Cycles9 (by decide)

/-- The `15` period-2 cycles listed in Table 7 (`main.tex` lines 446–460) for `k = 10`. -/
@[expose] def table7Cycles10 : List (List (Fin 10) × List (Fin 10)) :=
  [ ([1, 5, 2, 4, 2, 3, 2, 2, 4, 1, 1, 0], [1, 5, 2, 4, 1, 3, 4, 2, 3, 1, 1, 0]),
    ([1, 6, 2, 4, 2, 3, 2, 2, 4, 1, 1, 0], [1, 6, 2, 4, 1, 3, 4, 2, 3, 1, 1, 0]),
    ([1, 7, 2, 4, 2, 3, 2, 2, 4, 1, 1, 0], [1, 7, 2, 4, 1, 3, 4, 2, 3, 1, 1, 0]),
    ([1, 8, 2, 4, 2, 3, 2, 2, 4, 1, 1, 0], [1, 8, 2, 4, 1, 3, 4, 2, 3, 1, 1, 0]),
    ([1, 9, 2, 4, 2, 3, 2, 2, 4, 1, 1, 0], [1, 9, 2, 4, 1, 3, 4, 2, 3, 1, 1, 0]),
    ([1, 6, 1, 5, 2, 4, 2, 3, 2, 2, 4, 1], [1, 6, 1, 5, 2, 4, 1, 3, 4, 2, 3, 1]),
    ([1, 7, 1, 5, 2, 4, 2, 3, 2, 2, 4, 1], [1, 7, 1, 5, 2, 4, 1, 3, 4, 2, 3, 1]),
    ([1, 8, 1, 5, 2, 4, 2, 3, 2, 2, 4, 1], [1, 8, 1, 5, 2, 4, 1, 3, 4, 2, 3, 1]),
    ([1, 9, 1, 5, 2, 4, 2, 3, 2, 2, 4, 1], [1, 9, 1, 5, 2, 4, 1, 3, 4, 2, 3, 1]),
    ([1, 7, 1, 6, 2, 4, 2, 3, 2, 2, 4, 1], [1, 7, 1, 6, 2, 4, 1, 3, 4, 2, 3, 1]),
    ([1, 8, 1, 6, 2, 4, 2, 3, 2, 2, 4, 1], [1, 8, 1, 6, 2, 4, 1, 3, 4, 2, 3, 1]),
    ([1, 9, 1, 6, 2, 4, 2, 3, 2, 2, 4, 1], [1, 9, 1, 6, 2, 4, 1, 3, 4, 2, 3, 1]),
    ([1, 8, 1, 7, 2, 4, 2, 3, 2, 2, 4, 1], [1, 8, 1, 7, 2, 4, 1, 3, 4, 2, 3, 1]),
    ([1, 9, 1, 7, 2, 4, 2, 3, 2, 2, 4, 1], [1, 9, 1, 7, 2, 4, 1, 3, 4, 2, 3, 1]),
    ([1, 9, 1, 8, 2, 4, 2, 3, 2, 2, 4, 1], [1, 9, 1, 8, 2, 4, 1, 3, 4, 2, 3, 1]) ]

/-- All `15` pairs in `table7Cycles10` are genuine minimal period-2 cycles of `𝒫₁₀`. -/
theorem table7Cycles10_all_valid :
    ∀ p ∈ table7Cycles10, peaPattern 10 p.1 = p.2 ∧ peaPattern 10 p.2 = p.1 ∧ p.1 ≠ p.2 ∧
      Function.minimalPeriod (peaPattern 10) p.1 = 2 :=
  valid_cycle2_pairs table7Cycles10 (by decide)

/-- First word `16251413424110` of the Table 9 universal 3-cycle in every base `k ≥ 7`. -/
@[expose] def cycleThreeWordA (k : ℕ) (hk : 7 ≤ k) : List (Fin k) :=
  [⟨1, by omega⟩, ⟨6, by omega⟩, ⟨2, by omega⟩, ⟨5, by omega⟩, ⟨1, by omega⟩, ⟨4, by omega⟩,
   ⟨1, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨1, by omega⟩,
   ⟨1, by omega⟩, ⟨0, by omega⟩]

/-- Second word `16153413225110` of the Table 9 universal 3-cycle in every base `k ≥ 7`. -/
@[expose] def cycleThreeWordB (k : ℕ) (hk : 7 ≤ k) : List (Fin k) :=
  [⟨1, by omega⟩, ⟨6, by omega⟩, ⟨1, by omega⟩, ⟨5, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩,
   ⟨1, by omega⟩, ⟨3, by omega⟩, ⟨2, by omega⟩, ⟨2, by omega⟩, ⟨5, by omega⟩, ⟨1, by omega⟩,
   ⟨1, by omega⟩, ⟨0, by omega⟩]

/-- Third word `16251423225110` of the Table 9 universal 3-cycle in every base `k ≥ 7`. -/
@[expose] def cycleThreeWordC (k : ℕ) (hk : 7 ≤ k) : List (Fin k) :=
  [⟨1, by omega⟩, ⟨6, by omega⟩, ⟨2, by omega⟩, ⟨5, by omega⟩, ⟨1, by omega⟩, ⟨4, by omega⟩,
   ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨2, by omega⟩, ⟨2, by omega⟩, ⟨5, by omega⟩, ⟨1, by omega⟩,
   ⟨1, by omega⟩, ⟨0, by omega⟩]

private lemma activeDigits_eq_six_down_to_zero {k : ℕ} (hk : 7 ≤ k) {x : List (Fin k)}
    (hmem : ∀ b : Fin k, x.count b ≠ 0 ↔ b.val < 7) :
    activeDigits k x =
      [⟨6, by omega⟩, ⟨5, by omega⟩, ⟨4, by omega⟩, ⟨3, by omega⟩,
       ⟨2, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩] := by
  refine eq_of_pairwise_gt_of_mem_iff (activeDigits_pairwise_gt k x) (by simp) fun b ↦ ?_
  rw [mem_activeDigits, hmem b]
  simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff]; omega

private lemma peaPattern_cycleThree_aux {k : ℕ} (hk : 7 ≤ k) (w out : List (Fin k))
    (c6 c5 c4 c3 c2 c1 c0 : ℕ)
    (hact : ∀ b : Fin k, w.count b ≠ 0 ↔ b.val < 7)
    (hc6 : w.count ⟨6, by omega⟩ = c6) (hc5 : w.count ⟨5, by omega⟩ = c5)
    (hc4 : w.count ⟨4, by omega⟩ = c4) (hc3 : w.count ⟨3, by omega⟩ = c3)
    (hc2 : w.count ⟨2, by omega⟩ = c2) (hc1 : w.count ⟨1, by omega⟩ = c1)
    (hc0 : w.count ⟨0, by omega⟩ = c0)
    (hc6_ne : c6 ≠ 0) (hc6_lt : c6 < k) (hc5_ne : c5 ≠ 0) (hc5_lt : c5 < k)
    (hc4_ne : c4 ≠ 0) (hc4_lt : c4 < k) (hc3_ne : c3 ≠ 0) (hc3_lt : c3 < k)
    (hc2_ne : c2 ≠ 0) (hc2_lt : c2 < k) (hc1_ne : c1 ≠ 0) (hc1_lt : c1 < k)
    (hc0_ne : c0 ≠ 0) (hc0_lt : c0 < k)
    (hout : out = [⟨c6, hc6_lt⟩, ⟨6, by omega⟩, ⟨c5, hc5_lt⟩, ⟨5, by omega⟩,
      ⟨c4, hc4_lt⟩, ⟨4, by omega⟩, ⟨c3, hc3_lt⟩, ⟨3, by omega⟩,
      ⟨c2, hc2_lt⟩, ⟨2, by omega⟩, ⟨c1, hc1_lt⟩, ⟨1, by omega⟩,
      ⟨c0, hc0_lt⟩, ⟨0, by omega⟩]) :
    peaPattern k w = out := by
  rw [peaPattern_eq_flatMap_activeDigits, activeDigits_eq_six_down_to_zero hk hact]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
    hc6, hc5, hc4, hc3, hc2, hc1, hc0,
    baseDigits_of_lt (by omega : 2 ≤ k) hc6_ne hc6_lt,
    baseDigits_of_lt (by omega : 2 ≤ k) hc5_ne hc5_lt,
    baseDigits_of_lt (by omega : 2 ≤ k) hc4_ne hc4_lt,
    baseDigits_of_lt (by omega : 2 ≤ k) hc3_ne hc3_lt,
    baseDigits_of_lt (by omega : 2 ≤ k) hc2_ne hc2_lt,
    baseDigits_of_lt (by omega : 2 ≤ k) hc1_ne hc1_lt,
    baseDigits_of_lt (by omega : 2 ≤ k) hc0_ne hc0_lt, hout]
  rfl

/-- In every base `k ≥ 7`, `𝒫_k` maps `16251413424110` to `16153413225110`. -/
theorem peaPattern_cycleThreeWordA {k : ℕ} (hk : 7 ≤ k) :
    peaPattern k (cycleThreeWordA k hk) = cycleThreeWordB k hk := by
  refine peaPattern_cycleThree_aux hk (cycleThreeWordA k hk) (cycleThreeWordB k hk)
    1 1 3 1 2 5 1 (fun b ↦ ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) rfl
  · rw [ne_eq, List.count_eq_zero, not_not, cycleThreeWordA]
    simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff]; omega
  all_goals simp [cycleThreeWordA, Fin.ext_iff]

/-- In every base `k ≥ 7`, `𝒫_k` maps `16153413225110` to `16251423225110`. -/
theorem peaPattern_cycleThreeWordB {k : ℕ} (hk : 7 ≤ k) :
    peaPattern k (cycleThreeWordB k hk) = cycleThreeWordC k hk := by
  refine peaPattern_cycleThree_aux hk (cycleThreeWordB k hk) (cycleThreeWordC k hk)
    1 2 1 2 2 5 1 (fun b ↦ ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) rfl
  · rw [ne_eq, List.count_eq_zero, not_not, cycleThreeWordB]
    simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff]; omega
  all_goals simp [cycleThreeWordB, Fin.ext_iff]

/-- In every base `k ≥ 7`, `𝒫_k` maps `16251423225110` back to `16251413424110`. -/
theorem peaPattern_cycleThreeWordC {k : ℕ} (hk : 7 ≤ k) :
    peaPattern k (cycleThreeWordC k hk) = cycleThreeWordA k hk := by
  refine peaPattern_cycleThree_aux hk (cycleThreeWordC k hk) (cycleThreeWordA k hk)
    1 2 1 1 4 4 1 (fun b ↦ ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) rfl
  · rw [ne_eq, List.count_eq_zero, not_not, cycleThreeWordC]
    simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff]; omega
  all_goals simp [cycleThreeWordC, Fin.ext_iff]

/-- `16251413424110` and `16153413225110` are distinct in every base `k ≥ 7`. -/
theorem cycleThreeWordA_ne_B {k : ℕ} (hk : 7 ≤ k) :
    cycleThreeWordA k hk ≠ cycleThreeWordB k hk := by
  intro h
  have h2 := congrArg (fun l : List (Fin k) ↦ l[2]?.map Fin.val) h
  simp [cycleThreeWordA, cycleThreeWordB] at h2

/-- Every base `k ≥ 7` admits a word of minimal period `3` under `𝒫_k` (`arXiv:1708.06452v9`,
Table 9). -/
theorem base_ge_seven_exists_cycle_three {k : ℕ} (hk : 7 ≤ k) :
    ∃ x : List (Fin k), Function.minimalPeriod (peaPattern k) x = 3 :=
  ⟨cycleThreeWordA k hk, minimalPeriod_eq_three_of_cycle3
    (peaPattern_cycleThreeWordA hk) (peaPattern_cycleThreeWordB hk)
    (peaPattern_cycleThreeWordC hk) (cycleThreeWordA_ne_B hk)⟩

end Papers.arxiv_1708_06452
