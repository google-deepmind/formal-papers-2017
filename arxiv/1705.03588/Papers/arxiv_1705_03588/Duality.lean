module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuichi Hirahara, "A Duality Between
   Depth-Three Formulas and Approximation by Depth-Two", arXiv:1705.03588,
   https://arxiv.org/abs/1705.03588. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1705_03588.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of the Duality Theorem (Section 2)

Formalizes the duality between exact `OR ∘ 𝒞` formula complexity and one-sided-error correlation
per size (`Theorem \ref{thm:correlation}` and the general circuit-class duality from Section 1) of
Shuichi Hirahara, "A Duality Between Depth-Three Formulas and Approximation by Depth-Two"
(`arXiv:1705.03588`).

The proof reduces `OR ∘ 𝒞` to a finite weighted set cover instance over the distinct truth tables
realized by `𝒞.valid f`, establishes LP strong duality and exact dual attainment via Farkas' lemma
(`Matrix.exists_mulVec_le_iff`), and proves the `1 + ln |U| ≤ 1 + n ln 2` integrality gap via
Chvátal's harmonic dual-fitting analysis of the greedy set cover algorithm.
-/

public section

namespace Papers.arxiv_1705_03588

open Finset Cslib PaperLib.Circuit
open scoped Matrix

/-! ### Harmonic numbers and Chvátal's greedy set cover bound -/

/-- The `m`-th harmonic number `H_m = ∑_{k=0}^{m-1} 1 / (k + 1)`. -/
private noncomputable def harm (m : ℕ) : ℝ :=
  ∑ k ∈ range m, (1 : ℝ) / ((k + 1 : ℕ) : ℝ)

private theorem harm_zero : harm 0 = 0 := by simp [harm]

private theorem harm_succ (m : ℕ) : harm (m + 1) = harm m + 1 / ((m + 1 : ℕ) : ℝ) := by
  simp [harm, sum_range_succ]

private theorem harm_mono {a b : ℕ} (hab : a ≤ b) : harm a ≤ harm b := by
  refine sum_le_sum_of_subset_of_nonneg (range_mono hab) fun _ _ _ ↦ by positivity

private theorem harm_pos {m : ℕ} (hm : 1 ≤ m) : 0 < harm m := by
  have h1 : (1 : ℝ) ≤ harm 1 := by simp [harm]
  linarith [harm_mono hm]

private theorem harm_add_div_le {a b : ℕ} (hba : b ≤ a) (ha : 0 < a) :
    ((a - b : ℕ) : ℝ) / (a : ℝ) + harm b ≤ harm a := by
  induction a with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hba with rfl | hlt
    · simp
    · have hbm : b ≤ m := Nat.lt_succ_iff.mp hlt
      by_cases hm0 : m = 0
      · subst hm0
        have hb0 : b = 0 := by omega
        subst hb0
        simp [harm]
      · have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
        have hstep := ih hbm hmpos
        have hdiff : ((m + 1 - b : ℕ) : ℝ) = ((m - b : ℕ) : ℝ) + 1 := by
          have : m + 1 - b = (m - b) + 1 := by omega
          rw [this, Nat.cast_add, Nat.cast_one]
        have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hmpos
        have hm1R : (0 : ℝ) < (m + 1 : ℕ) := by positivity
        have hcmp : ((m - b : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ ((m - b : ℕ) : ℝ) / (m : ℝ) := by
          gcongr
          exact_mod_cast Nat.le_succ m
        rw [harm_succ, hdiff, add_div]
        linarith

private theorem harm_le_one_add_log {m : ℕ} (hm : 1 ≤ m) :
    harm m ≤ 1 + Real.log (m : ℝ) := by
  induction m with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · simp [harm]
    · have hk1 : 1 ≤ k + 1 := by omega
      have hih := ih hk1
      rw [harm_succ]
      have hkpos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hk2pos : (0 : ℝ) < (k + 2 : ℕ) := by positivity
      have hlog : Real.log (((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) ≤
          ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hkpos hk2pos)
      rw [Real.log_div hkpos.ne' hk2pos.ne'] at hlog
      have hsub : 1 - ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) = 1 / ((k + 2 : ℕ) : ℝ) := by
        have hne : ((k + 2 : ℕ) : ℝ) ≠ 0 := hk2pos.ne'
        field_simp
        push_cast
        ring
      linarith

/-- Chvátal's harmonic dual-fitting lemma on a remaining uncovered set `R`. -/
private theorem greedy_cover_ind {U I : Type*} [DecidableEq U] [Finite I]
    (sets : I → Finset U) (cost : I → ℝ)
    (hcost : ∀ i, 0 < cost i) (R : Finset U) (hR : ∀ u ∈ R, ∃ i, u ∈ sets i) :
    ∃ (chosen : List I) (p : U → ℝ),
      (∀ u, 0 ≤ p u) ∧
      (∀ u, u ∉ R → p u = 0) ∧
      (∀ u ∈ R, ∃ i ∈ chosen, u ∈ sets i) ∧
      (chosen.map cost).sum = ∑ u ∈ R, p u ∧
      (∀ j : I, ∑ u ∈ sets j ∩ R, p u ≤ cost j * harm #(sets j ∩ R)) := by
  classical
  have _ : Fintype I := Fintype.ofFinite I
  induction hn : #R using Nat.strong_induction_on generalizing R with
  | _ k ih =>
    rcases R.eq_empty_or_nonempty with rfl | hRne
    · refine ⟨[], fun _ ↦ 0, fun _ ↦ le_rfl, fun _ _ ↦ rfl, fun _ h ↦ (notMem_empty _ h).elim,
        by simp, fun j ↦ by simp [harm_zero]⟩
    · let A : Finset I := univ.filter fun i ↦ (sets i ∩ R).Nonempty
      have hAne : A.Nonempty := by
        obtain ⟨u, hu⟩ := hRne
        obtain ⟨i, hi⟩ := hR u hu
        exact ⟨i, mem_filter.mpr ⟨mem_univ _, u, mem_inter.mpr ⟨hi, hu⟩⟩⟩
      let ratio (i : I) : ℝ := cost i / (#(sets i ∩ R) : ℝ)
      obtain ⟨iStar, hiStar, hmin⟩ := A.exists_min_image ratio hAne
      set C : Finset U := sets iStar ∩ R
      have hCne : C.Nonempty := (mem_filter.mp hiStar).2
      have hCsub : C ⊆ R := inter_subset_right
      set R' : Finset U := R \ C
      have hR'lt : #R' < k := by
        rw [← hn]
        exact card_lt_card (sdiff_ssubset hCsub hCne)
      have hR'cov : ∀ u ∈ R', ∃ i, u ∈ sets i :=
        fun u hu ↦ hR u (mem_sdiff.mp hu).1
      obtain ⟨chosen', p', hp'nn, hp'out, hcov', hsum', hdual'⟩ := ih #R' hR'lt R' hR'cov rfl
      let p (u : U) : ℝ := if u ∈ C then cost iStar / (#C : ℝ) else p' u
      refine ⟨iStar :: chosen', p, ?_, ?_, ?_, ?_, ?_⟩
      · intro u
        dsimp only [p]
        split_ifs
        · exact div_nonneg (hcost iStar).le (Nat.cast_nonneg _)
        · exact hp'nn u
      · intro u hu
        have huC : u ∉ C := fun h ↦ hu (hCsub h)
        have huR' : u ∉ R' := fun h ↦ hu (mem_sdiff.mp h).1
        simp [p, huC, hp'out u huR']
      · intro u hu
        by_cases huC : u ∈ C
        · exact ⟨iStar, List.mem_cons_self, (mem_inter.mp huC).1⟩
        · obtain ⟨i, hi, hui⟩ := hcov' u (mem_sdiff.mpr ⟨hu, huC⟩)
          exact ⟨i, List.mem_cons_of_mem _ hi, hui⟩
      · have hsplit : ∑ u ∈ R, p u = ∑ u ∈ C, p u + ∑ u ∈ R', p u := by
          rw [← sum_union disjoint_sdiff, union_sdiff_of_subset hCsub]
        have hsumC : ∑ u ∈ C, p u = cost iStar := by
          have hCpos : (#C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hCne.card_pos.ne'
          calc ∑ u ∈ C, p u = ∑ _u ∈ C, cost iStar / (#C : ℝ) :=
                sum_congr rfl fun u hu ↦ by simp [p, hu]
            _ = (#C : ℝ) * (cost iStar / (#C : ℝ)) := by rw [sum_const, nsmul_eq_mul]
            _ = cost iStar := by field_simp
        have hsumR' : ∑ u ∈ R', p u = ∑ u ∈ R', p' u :=
          sum_congr rfl fun u hu ↦ by simp [p, (mem_sdiff.mp hu).2]
        rw [List.map_cons, List.sum_cons, hsplit, hsumC, hsumR', hsum']
      · intro j
        set S : Finset U := sets j ∩ R
        set S₁ : Finset U := sets j ∩ C
        set S₂ : Finset U := sets j ∩ R'
        have hdisj : Disjoint S₁ S₂ :=
          disjoint_left.mpr fun u h1 h2 ↦ (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
        have hunion : S₁ ∪ S₂ = S := by
          ext u
          simp only [S, S₁, S₂, R', mem_union, mem_inter, mem_sdiff]
          tauto
        have hsumS : ∑ u ∈ S, p u = ∑ u ∈ S₁, p u + ∑ u ∈ S₂, p u := by
          rw [← hunion, sum_union hdisj]
        have hsumS₂ : ∑ u ∈ S₂, p u = ∑ u ∈ S₂, p' u :=
          sum_congr rfl fun u hu ↦ by simp [p, (mem_sdiff.mp (mem_inter.mp hu).2).2]
        rcases S₁.eq_empty_or_nonempty with hS₁e | hS₁ne
        · have hSS₂ : S = S₂ := by rw [← hunion, hS₁e, empty_union]
          rw [hsumS, hS₁e, sum_empty, zero_add, hsumS₂, hSS₂]
          exact hdual' j
        · have hSne : S.Nonempty := hS₁ne.mono (by rw [← hunion]; exact subset_union_left)
          have hjA : j ∈ A := mem_filter.mpr ⟨mem_univ _, hSne⟩
          have hopt : cost iStar / (#C : ℝ) ≤ cost j / (#S : ℝ) := hmin j hjA
          have hsumS₁ : ∑ u ∈ S₁, p u = (#S₁ : ℝ) * (cost iStar / (#C : ℝ)) := by
            calc ∑ u ∈ S₁, p u = ∑ _u ∈ S₁, cost iStar / (#C : ℝ) :=
                  sum_congr rfl fun u hu ↦ by simp [p, (mem_inter.mp hu).2]
              _ = (#S₁ : ℝ) * (cost iStar / (#C : ℝ)) := by rw [sum_const, nsmul_eq_mul]
          have hcard : #S₁ + #S₂ = #S := by rw [← card_union_of_disjoint hdisj, hunion]
          have hS₂le : #S₂ ≤ #S := by omega
          have hS₁eq : #S₁ = #S - #S₂ := by omega
          calc ∑ u ∈ S, p u
              = (#S₁ : ℝ) * (cost iStar / (#C : ℝ)) + ∑ u ∈ S₂, p' u := by
                rw [hsumS, hsumS₁, hsumS₂]
            _ ≤ (#S₁ : ℝ) * (cost j / (#S : ℝ)) + cost j * harm #S₂ := by
                gcongr
                exact hdual' j
            _ = cost j * (((#S - #S₂ : ℕ) : ℝ) / (#S : ℝ) + harm #S₂) := by
                rw [hS₁eq]; ring
            _ ≤ cost j * harm #S := by
                gcongr
                · exact (hcost j).le
                · exact harm_add_div_le hS₂le hSne.card_pos

/-! ### Finite weighted set cover LP strong duality via Farkas' lemma -/

private theorem setCover_lp_duality {U I : Type*} [Fintype U] [Nonempty U]
    [Finite I] (sets : I → Finset U) (cost : I → ℝ)
    (hcost : ∀ i, 0 < cost i) (hcov : ∀ u : U, ∃ i : I, u ∈ sets i) :
    ∃ (y : U → ℝ),
      (∀ u, 0 ≤ y u) ∧
      (∀ i, ∑ u ∈ sets i, y u ≤ cost i) ∧
      0 < ∑ u, y u ∧
      (∀ y' : U → ℝ, (∀ u, 0 ≤ y' u) → (∀ i, ∑ u ∈ sets i, y' u ≤ cost i) →
        ∑ u, y' u ≤ ∑ u, y u) ∧
      (∃ chosen : List I, (∀ u : U, ∃ i ∈ chosen, u ∈ sets i) ∧
        (chosen.map cost).sum ≤ harm (Fintype.card U) * ∑ u, y u) := by
  classical
  have _ : Fintype I := Fintype.ofFinite I
  -- Step 1: Chvátal greedy cover gives a positive dual-feasible vector and an integral upper bound.
  obtain ⟨chosen, p, hpnn, _, hchosenCov, hchosenSum, hchosenDual⟩ :=
    greedy_cover_ind sets cost hcost univ (fun u _ ↦ hcov u)
  have hUpos : 1 ≤ Fintype.card U := Fintype.card_pos
  have hHpos : 0 < harm (Fintype.card U) := harm_pos hUpos
  let y₀ (u : U) : ℝ := p u / harm (Fintype.card U)
  have hy₀nn : ∀ u, 0 ≤ y₀ u := fun u ↦ div_nonneg (hpnn u) hHpos.le
  have hy₀feas : ∀ i, ∑ u ∈ sets i, y₀ u ≤ cost i := by
    intro i
    have h1 : ∑ u ∈ sets i, p u ≤ cost i * harm #(sets i) := by
      simpa using hchosenDual i
    have h2 : harm #(sets i) ≤ harm (Fintype.card U) := harm_mono (card_le_univ _)
    calc ∑ u ∈ sets i, y₀ u = (∑ u ∈ sets i, p u) / harm (Fintype.card U) := by
          simp only [y₀, sum_div]
      _ ≤ (cost i * harm #(sets i)) / harm (Fintype.card U) := by gcongr
      _ ≤ (cost i * harm (Fintype.card U)) / harm (Fintype.card U) := by
          gcongr
          exact (hcost i).le
      _ = cost i := by field_simp
  have hchosenPos : 0 < (chosen.map cost).sum := by
    obtain ⟨u₀⟩ := ‹Nonempty U›
    obtain ⟨i₀, hi₀, _⟩ := hchosenCov u₀ (mem_univ u₀)
    have hle : cost i₀ ≤ (chosen.map cost).sum :=
      List.single_le_sum (fun r hr ↦ by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
        exact (hcost i).le) _ (List.mem_map.mpr ⟨i₀, hi₀, rfl⟩)
    linarith [hcost i₀]
  have hy₀SumPos : 0 < ∑ u, y₀ u := by
    have hEq : ∑ u, y₀ u = (chosen.map cost).sum / harm (Fintype.card U) := by
      simp only [y₀, ← sum_div, hchosenSum]
    rw [hEq]
    exact div_pos hchosenPos hHpos
  -- Step 2: Define the incidence matrix A_{u, i} = 1_{u ∈ sets i} and the dual supremum `s*`.
  let A : Matrix U I ℝ := Matrix.of fun u i ↦ if u ∈ sets i then 1 else 0
  have hA_mulVec (x : I → ℝ) (u : U) :
      (A *ᵥ x) u = ∑ i : I, if u ∈ sets i then x i else 0 := by
    simp [A, Matrix.mulVec, dotProduct]
  have hvecMul_A (y : U → ℝ) (i : I) :
      (y ᵥ* A) i = ∑ u ∈ sets i, y u := by
    simp [A, Matrix.vecMul, dotProduct]
  let DualSet : Set ℝ :=
    {v : ℝ | ∃ y : U → ℝ, (∀ u, 0 ≤ y u) ∧ (∀ i, ∑ u ∈ sets i, y u ≤ cost i) ∧ ∑ u, y u = v}
  have hDualNe : DualSet.Nonempty := ⟨∑ u, y₀ u, y₀, hy₀nn, hy₀feas, rfl⟩
  have hDualBdd : BddAbove DualSet := by
    refine ⟨(chosen.map cost).sum, ?_⟩
    rintro v ⟨y, hynn, hyf, rfl⟩
    calc ∑ u : U, y u
        ≤ ∑ u : U, ∑ i ∈ chosen.toFinset, (if u ∈ sets i then y u else 0) := by
          refine sum_le_sum fun u _ ↦ ?_
          obtain ⟨i, hi, hui⟩ := hchosenCov u (mem_univ u)
          calc y u = (if u ∈ sets i then y u else 0) := by simp [hui]
            _ ≤ ∑ j ∈ chosen.toFinset, (if u ∈ sets j then y u else 0) :=
              single_le_sum (f := fun j ↦ if u ∈ sets j then y u else 0)
                (fun j _ ↦ by
                  split_ifs
                  · exact hynn u
                  · exact le_rfl)
                (List.mem_toFinset.mpr hi)
      _ = ∑ i ∈ chosen.toFinset, ∑ u ∈ sets i, y u := by
          rw [sum_comm]
          refine sum_congr rfl fun i _ ↦ ?_
          rw [← sum_filter, filter_mem_eq_inter, univ_inter]
      _ ≤ ∑ i ∈ chosen.toFinset, cost i := sum_le_sum fun i _ ↦ hyf i
      _ ≤ (chosen.map cost).sum := by
          clear hchosenCov hchosenSum hchosenDual hchosenPos hy₀SumPos hDualNe hynn hyf
          induction chosen with
          | nil => simp
          | cons a l ih =>
            simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
            by_cases ha : a ∈ l.toFinset
            · rw [insert_eq_of_mem ha]
              linarith [hcost a]
            · rw [sum_insert ha]
              linarith
  set sStar : ℝ := sSup DualSet
  have hsStarPos : 0 < sStar :=
    lt_of_lt_of_le hy₀SumPos (le_csSup hDualBdd ⟨y₀, hy₀nn, hy₀feas, rfl⟩)
  -- Step 3: Weak duality: any primal feasible x ≥ 0 with A x ≥ 1 satisfies sStar ≤ cost ⬝ᵥ x.
  have hWeak (x : I → ℝ) (hxnn : ∀ i, 0 ≤ x i) (hxA : ∀ u, 1 ≤ (A *ᵥ x) u) :
      sStar ≤ cost ⬝ᵥ x := by
    refine csSup_le hDualNe ?_
    rintro v ⟨y, hynn, hyf, rfl⟩
    calc ∑ u : U, y u
        ≤ ∑ u : U, y u * (A *ᵥ x) u :=
          sum_le_sum fun u _ ↦ le_mul_of_one_le_right (hynn u) (hxA u)
      _ = y ⬝ᵥ (A *ᵥ x) := rfl
      _ = (y ᵥ* A) ⬝ᵥ x := Matrix.dotProduct_mulVec y A x
      _ ≤ cost ⬝ᵥ x := sum_le_sum fun i _ ↦ by
          rw [hvecMul_A]
          exact mul_le_mul_of_nonneg_right (hyf i) (hxnn i)
  -- Step 4: Dual attainment via Farkas' lemma on the dual system `-y ≤ 0`, `Aᵀ y ≤ cost`, `-1 ⬝ᵥ y
  -- ≤ -sStar`.
  let M : Matrix ((U ⊕ I) ⊕ Unit) U ℝ :=
    Matrix.fromRows (Matrix.fromRows (-1) Aᵀ) (Matrix.of fun _ _ ↦ -1)
  let rhs : (U ⊕ I) ⊕ Unit → ℝ := Sum.elim (Sum.elim 0 cost) (fun _ ↦ -sStar)
  have hexDual : ∃ y : U → ℝ, M *ᵥ y ≤ rhs := by
    rw [Matrix.exists_mulVec_le_iff]
    intro w hwnn hwM
    let β : U → ℝ := fun u ↦ w (Sum.inl (Sum.inl u))
    let x : I → ℝ := fun i ↦ w (Sum.inl (Sum.inr i))
    let μ : ℝ := w (Sum.inr ())
    have hβnn : ∀ u, 0 ≤ β u := fun u ↦ hwnn _
    have hxnn : ∀ i, 0 ≤ x i := fun i ↦ hwnn _
    have hμnn : 0 ≤ μ := hwnn _
    have hrow : ∀ u : U, (A *ᵥ x) u = β u + μ := by
      intro u
      have hu := congr_fun hwM u
      simp only [M, Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Matrix.fromRows_apply_inl,
        Matrix.fromRows_apply_inr, Matrix.neg_apply, Matrix.one_apply, Matrix.transpose_apply,
        Matrix.of_apply, Fintype.sum_unique, Pi.zero_apply] at hu
      have h1 : (∑ a : U, w (Sum.inl (Sum.inl a)) * -(if a = u then (1 : ℝ) else 0)) = -β u := by
        simp [β]
      have h2 : (∑ i : I, w (Sum.inl (Sum.inr i)) * A u i) = (A *ᵥ x) u := by
        simp [x, Matrix.mulVec, dotProduct, mul_comm]
      have h3 : w (Sum.inr ()) * (-1 : ℝ) = -μ := by ring
      linarith
    have hdot : w ⬝ᵥ rhs = cost ⬝ᵥ x - μ * sStar := by
      simp only [dotProduct, rhs, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Pi.zero_apply, mul_zero, sum_const_zero, zero_add, Fintype.sum_unique, x, μ]
      have hcomm : ∑ i : I, w (Sum.inl (Sum.inr i)) * cost i =
          ∑ i : I, cost i * w (Sum.inl (Sum.inr i)) :=
        sum_congr rfl fun i _ ↦ mul_comm _ _
      have hu : (default : Unit) = () := rfl
      rw [hcomm, hu]
      ring
    rw [hdot]
    rcases eq_or_lt_of_le hμnn with hμ0 | hμpos
    · rw [← hμ0, zero_mul, sub_zero]
      exact sum_nonneg fun i _ ↦ mul_nonneg (hcost i).le (hxnn i)
    · let x' : I → ℝ := fun i ↦ x i / μ
      have hx'nn : ∀ i, 0 ≤ x' i := fun i ↦ div_nonneg (hxnn i) hμpos.le
      have hx'A : ∀ u, 1 ≤ (A *ᵥ x') u := by
        intro u
        have hsc : (A *ᵥ x') u = (A *ᵥ x) u / μ := by
          simp only [hA_mulVec, x', sum_div]
          refine sum_congr rfl fun i _ ↦ ?_
          split_ifs <;> simp
        rw [hsc, hrow u, le_div_iff₀ hμpos, one_mul]
        linarith [hβnn u]
      have hwk := hWeak x' hx'nn hx'A
      have hcostx' : cost ⬝ᵥ x' = (cost ⬝ᵥ x) / μ := by
        simp only [dotProduct, x', sum_div, mul_div_assoc]
      rw [hcostx', le_div_iff₀ hμpos] at hwk
      linarith
  obtain ⟨yStar, hyStarM⟩ := hexDual
  have hyStarnn : ∀ u, 0 ≤ yStar u := by
    intro u
    have hu := hyStarM (Sum.inl (Sum.inl u))
    simp only [M, rhs, Matrix.fromRows_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec,
      Sum.elim_inl, Pi.neg_apply, Pi.zero_apply, neg_nonpos] at hu
    exact hu
  have hyStarfeas : ∀ i, ∑ u ∈ sets i, yStar u ≤ cost i := by
    intro i
    have hi := hyStarM (Sum.inl (Sum.inr i))
    simp only [M, rhs, Matrix.fromRows_mulVec, Sum.elim_inl, Sum.elim_inr] at hi
    have hEq : (Aᵀ *ᵥ yStar) i = ∑ u ∈ sets i, yStar u := by
      rw [← hvecMul_A]
      simp [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
    linarith
  have hyStarge : sStar ≤ ∑ u, yStar u := by
    have h1 := hyStarM (Sum.inr ())
    change (Matrix.fromRows (Matrix.fromRows (-1) Aᵀ) (Matrix.of fun _ _ ↦ -1) *ᵥ yStar)
      (Sum.inr ()) ≤ -sStar at h1
    rw [Matrix.fromRows_mulVec] at h1
    simp only [Sum.elim_inr, Matrix.mulVec, dotProduct, Matrix.of_apply, neg_mul, one_mul,
      sum_neg_distrib, neg_le_neg_iff] at h1
    exact h1
  have hyStarle : ∑ u, yStar u ≤ sStar := le_csSup hDualBdd ⟨yStar, hyStarnn, hyStarfeas, rfl⟩
  have hyStareq : ∑ u, yStar u = sStar := le_antisymm hyStarle hyStarge
  refine ⟨yStar, hyStarnn, hyStarfeas, hyStareq ▸ hsStarPos, ?_, chosen,
    fun u ↦ hchosenCov u (mem_univ u), ?_⟩
  · intro y' hy'nn hy'f
    rw [hyStareq]
    exact le_csSup hDualBdd ⟨y', hy'nn, hy'f, rfl⟩
  · have hle : ∑ u, y₀ u ≤ ∑ u, yStar u := by
      rw [hyStareq]
      exact le_csSup hDualBdd ⟨y₀, hy₀nn, hy₀feas, rfl⟩
    have hEq : (chosen.map cost).sum = harm (Fintype.card U) * ∑ u, y₀ u := by
      have : ∑ u, y₀ u = (chosen.map cost).sum / harm (Fintype.card U) := by
        simp only [y₀, ← sum_div, hchosenSum]
      rw [this]
      field_simp
    rw [hEq]
    exact mul_le_mul_of_nonneg_left hle hHpos.le

/-! ### General Duality Theorem for `OR ∘ 𝒞` -/

namespace CircuitClass

variable {C : Type*} {n : ℕ}

/-- **Core LP Duality and Attainment for General Circuit Classes**:
For any admissible circuit class `𝒞` and Boolean function `f : {0,1}^n → {0,1}`,
1. there exists a hardest distribution `μStar` on `f⁻¹(1)` attaining `D_μ*(f) = D(f)`,
2. `0 < D(f)`, and
3. `(D(f))⁻¹ ≤ minOrSize 𝒞 f ≤ (1 + n ln 2) · (D(f))⁻¹`. -/
theorem duality_and_attainment {𝒞 : CircuitClass C n} {f : BooleanFunction n}
    (hadm : 𝒞.Admissible f) :
    (∃ μ : DistOn (ones f), 𝒞.corrAtDist f μ = 𝒞.maxOneSidedCorr f) ∧
    0 < 𝒞.maxOneSidedCorr f ∧
    (𝒞.maxOneSidedCorr f)⁻¹ ≤ (𝒞.minOrSize f : ℝ) ∧
    (𝒞.minOrSize f : ℝ) ≤ (1 + (n : ℝ) * Real.log 2) * (𝒞.maxOneSidedCorr f)⁻¹ := by
  classical
  -- Step 1: Compress `𝒞.valid f` to finitely many nonempty truth tables `I` with minimum size.
  let IFin : Finset (BooleanFunction n) :=
    univ.filter fun g ↦ (∃ φ ∈ 𝒞.valid f, 𝒞.eval φ = g) ∧ (∃ x, g x = true)
  let minSz (g : BooleanFunction n) : ℕ :=
    sInf {s : ℕ | ∃ φ ∈ 𝒞.valid f, 𝒞.eval φ = g ∧ 𝒞.size φ = s}
  have hexMin : ∀ g ∈ IFin, ∃ φ ∈ 𝒞.valid f, 𝒞.eval φ = g ∧ 𝒞.size φ = minSz g := by
    intro g hg
    obtain ⟨⟨φ₀, hφ₀, hev₀⟩, _⟩ := (mem_filter.mp hg).2
    exact Nat.sInf_mem
      (s := {s | ∃ φ ∈ 𝒞.valid f, 𝒞.eval φ = g ∧ 𝒞.size φ = s})
      ⟨𝒞.size φ₀, φ₀, hφ₀, hev₀, rfl⟩
  let U := {x : BitString n // x ∈ ones f}
  have _ : Nonempty U := hadm.ones_nonempty.to_subtype
  let I := {g : BooleanFunction n // g ∈ IFin}
  let sets : I → Finset U := fun g ↦ univ.filter fun u : U ↦ g.1 u.1 = true
  let cost : I → ℝ := fun g ↦ (minSz g.1 : ℝ)
  have hcost : ∀ g : I, 0 < cost g := by
    intro g
    obtain ⟨φ, hφ, hev, hsz⟩ := hexMin g.1 g.2
    have hacc : ∃ x, 𝒞.eval φ x = true := hev.symm ▸ (mem_filter.mp g.2).2.2
    have hpos : 0 < 𝒞.size φ := hadm.pos_size_of_accepts φ hφ hacc
    simpa [cost, hsz] using (Nat.cast_pos.mpr hpos : (0 : ℝ) < (𝒞.size φ : ℝ))
  have hcov : ∀ u : U, ∃ g : I, u ∈ sets g := by
    intro u
    obtain ⟨F, hmemF, hevF⟩ := hadm.computable
    have hfu : f u.1 = true := mem_ones.mp u.2
    obtain ⟨φ, hφF, hφu⟩ := List.any_eq_true.mp ((hevF u.1).trans hfu)
    have hvalid : φ ∈ 𝒞.valid f :=
      mem_valid_iff.mpr ⟨hmemF φ hφF, fun y hy ↦ (hevF y) ▸ List.any_eq_true.mpr ⟨φ, hφF, hy⟩⟩
    have hgMem : 𝒞.eval φ ∈ IFin :=
      mem_filter.mpr ⟨mem_univ _, ⟨φ, hvalid, rfl⟩, ⟨u.1, hφu⟩⟩
    exact ⟨⟨𝒞.eval φ, hgMem⟩, mem_filter.mpr ⟨mem_univ _, hφu⟩⟩
  -- Step 2: Apply finite set cover LP strong duality + Chvátal's greedy bound.
  obtain ⟨yStar, hyStarnn, hyStarfeas, hyStarpos, hyStarmax, chosen, hchosenCov, hchosenBound⟩ :=
    setCover_lp_duality sets cost hcost hcov
  set sStar : ℝ := ∑ u : U, yStar u
  -- Step 3: Build the hard distribution `μStar` on `ones f` from `yStar`.
  let μStar : DistOn (ones f) := {
    prob := fun x ↦ if hx : x ∈ ones f then yStar ⟨x, hx⟩ / sStar else 0
    nonneg := fun x ↦ by
      split_ifs with hx
      · exact div_nonneg (hyStarnn _) hyStarpos.le
      · exact le_rfl
    zero_of_notMem := fun x hx ↦ by simp [hx]
    sum_eq_one := by
      have h1 : ∑ x ∈ ones f, (if hx : x ∈ ones f then yStar ⟨x, hx⟩ / sStar else 0) =
          ∑ u : U, yStar u / sStar := by
        rw [← Finset.sum_attach (ones f)]
        refine sum_congr rfl fun u _ ↦ ?_
        simp [u.2]
      rw [h1, ← sum_div]
      exact div_self hyStarpos.ne'
  }
  -- Step 4: Show `corrAtDist 𝒞 f μStar ≤ sStar⁻¹` and `∀ μ, sStar⁻¹ ≤ corrAtDist 𝒞 f μ`.
  have hμStarle : 𝒞.corrAtDist f μStar ≤ sStar⁻¹ := by
    refine hadm.corrAtDist_le μStar fun φ hφ ↦ ?_
    by_cases hacc : ∃ x, 𝒞.eval φ x = true
    · have hgMem : 𝒞.eval φ ∈ IFin := mem_filter.mpr ⟨mem_univ _, ⟨φ, hφ, rfl⟩, hacc⟩
      let g : I := ⟨𝒞.eval φ, hgMem⟩
      have hszLe : cost g ≤ (𝒞.size φ : ℝ) := by
        change (minSz (𝒞.eval φ) : ℝ) ≤ (𝒞.size φ : ℝ)
        exact_mod_cast (Nat.sInf_le ⟨φ, hφ, rfl, rfl⟩ : minSz (𝒞.eval φ) ≤ 𝒞.size φ)
      have hprob : μStar.probEvent (𝒞.eval φ) = (∑ u ∈ sets g, yStar u) / sStar := by
        rw [DistOn.probEvent_eq_sum_filter, ← Finset.sum_attach (ones f |>.filter _)]
        have hbij : ∑ x ∈ (ones f |>.filter fun x ↦ 𝒞.eval φ x = true).attach, μStar.prob x.1 =
            ∑ u ∈ sets g, yStar u / sStar := by
          refine sum_nbij (fun x ↦ (⟨x.1, (mem_filter.mp x.2).1⟩ : U)) ?_ ?_ ?_ ?_
          · intro x _
            exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp x.2).2⟩
          · intro x₁ _ x₂ _ h
            exact Subtype.ext (congrArg (Subtype.val : U → BitString n) h)
          · intro u hu
            have hu1 : u.1 ∈ ones f := u.2
            have hu2 : 𝒞.eval φ u.1 = true := (mem_filter.mp hu).2
            exact ⟨⟨u.1, mem_filter.mpr ⟨hu1, hu2⟩⟩, mem_attach _ _, rfl⟩
          · intro x _
            have hx1 : x.1 ∈ ones f := (mem_filter.mp x.2).1
            simp [μStar, hx1]
        rw [hbij, sum_div]
      rw [corrPerSize_eq, hprob, div_div]
      have hnum : ∑ u ∈ sets g, yStar u ≤ cost g := hyStarfeas g
      have hcg : 0 < cost g := hcost g
      have hcs : 0 < (𝒞.size φ : ℝ) := lt_of_lt_of_le hcg hszLe
      rw [div_le_iff₀ (mul_pos hyStarpos hcs)]
      have h1 : sStar⁻¹ * (sStar * (𝒞.size φ : ℝ)) = (𝒞.size φ : ℝ) := by
        have hne : sStar ≠ 0 := hyStarpos.ne'
        field_simp
      linarith
    · push Not at hacc
      have hzero : μStar.probEvent (𝒞.eval φ) = 0 := by
        rw [μStar.probEvent_congr (q := fun _ ↦ false) (fun x _ ↦ Bool.eq_false_iff.mpr (hacc x)),
          DistOn.probEvent_const_false]
      rw [corrPerSize_eq, hzero, zero_div]
      exact inv_nonneg.mpr hyStarpos.le
  have hge_all : ∀ μ : DistOn (ones f), sStar⁻¹ ≤ 𝒞.corrAtDist f μ := by
    intro μ
    have hDpos : 0 < 𝒞.corrAtDist f μ := by
      -- Pick any cover `F` of `f`; at least one child has positive probability under `μ`.
      obtain ⟨F, hmemF, hevF⟩ := hadm.computable
      have hsum : 1 ≤ ∑ φ ∈ F.toFinset, μ.probEvent (𝒞.eval φ) := by
        rw [← μ.sum_eq_one]
        calc ∑ x ∈ ones f, μ.prob x
            ≤ ∑ x ∈ ones f, ∑ φ ∈ F.toFinset, if 𝒞.eval φ x = true then μ.prob x else 0 := by
              refine sum_le_sum fun x hx ↦ ?_
              obtain ⟨φ, hφF, hφx⟩ := List.any_eq_true.mp ((hevF x).trans (mem_ones.mp hx))
              calc μ.prob x = (if 𝒞.eval φ x = true then μ.prob x else 0) := by simp [hφx]
                _ ≤ ∑ ψ ∈ F.toFinset, if 𝒞.eval ψ x = true then μ.prob x else 0 :=
                  single_le_sum (f := fun ψ ↦ if 𝒞.eval ψ x = true then μ.prob x else 0)
                    (fun ψ _ ↦ by
                      split_ifs
                      · exact μ.nonneg x
                      · exact le_rfl)
                    (List.mem_toFinset.mpr hφF)
          _ = ∑ φ ∈ F.toFinset, μ.probEvent (𝒞.eval φ) := by
              rw [sum_comm]
              exact sum_congr rfl fun _ _ ↦ (DistOn.probEvent_eq_sum _ _).symm
      by_contra hle
      have hzero : 𝒞.corrAtDist f μ = 0 := le_antisymm (not_lt.mp hle) (hadm.corrAtDist_nonneg μ)
      have hall0 : ∀ φ ∈ F.toFinset, μ.probEvent (𝒞.eval φ) = 0 := by
        intro φ hφ
        have hφF : φ ∈ F := List.mem_toFinset.mp hφ
        have hval : φ ∈ 𝒞.valid f :=
          mem_valid_iff.mpr ⟨hmemF φ hφF, fun y hy ↦ (hevF y) ▸ List.any_eq_true.mpr ⟨φ, hφF, hy⟩⟩
        by_cases hacc : ∃ x, 𝒞.eval φ x = true
        · have hszPos : (0 : ℝ) < (𝒞.size φ : ℝ) :=
            Nat.cast_pos.mpr (hadm.pos_size_of_accepts φ hval hacc)
          have hle0 : μ.probEvent (𝒞.eval φ) / (𝒞.size φ : ℝ) ≤ 0 := by
            have := hadm.corrPerSize_le_corrAtDist μ hval
            rw [corrPerSize_eq, hzero] at this
            exact this
          have hprobLe : μ.probEvent (𝒞.eval φ) ≤ 0 := (div_nonpos_iff.mp hle0).elim
            (fun h ↦ absurd h.2 (not_le.mpr hszPos)) (fun h ↦ h.1)
          exact le_antisymm hprobLe (μ.probEvent_nonneg _)
        · push Not at hacc
          rw [μ.probEvent_congr (q := fun _ ↦ false) (fun x _ ↦ Bool.eq_false_iff.mpr (hacc x)),
            DistOn.probEvent_const_false]
      have hsum0 : ∑ φ ∈ F.toFinset, μ.probEvent (𝒞.eval φ) = 0 := sum_eq_zero hall0
      linarith
    -- Scale `μ` by `(D_μ(f))⁻¹` to obtain a dual-feasible vector.
    let y : U → ℝ := fun u ↦ μ.prob u.1 / 𝒞.corrAtDist f μ
    have hynn : ∀ u, 0 ≤ y u := fun u ↦ div_nonneg (μ.nonneg _) hDpos.le
    have hyfeas : ∀ g : I, ∑ u ∈ sets g, y u ≤ cost g := by
      intro g
      obtain ⟨φ, hφ, hev, hsz⟩ := hexMin g.1 g.2
      have hprob : ∑ u ∈ sets g, μ.prob u.1 = μ.probEvent (𝒞.eval φ) := by
        rw [DistOn.probEvent_eq_sum_filter, ← Finset.sum_attach (ones f |>.filter _)]
        refine (sum_nbij (fun x ↦ (⟨x.1, (mem_filter.mp x.2).1⟩ : U)) ?_ ?_ ?_ ?_).symm
        · intro x _
          have hx2 : 𝒞.eval φ x.1 = true := (mem_filter.mp x.2).2
          exact mem_filter.mpr ⟨mem_univ _, by rw [← hev]; exact hx2⟩
        · intro x₁ _ x₂ _ h
          exact Subtype.ext (congrArg (Subtype.val : U → BitString n) h)
        · intro u hu
          have hu2 : 𝒞.eval φ u.1 = true := by
            have := (mem_filter.mp hu).2
            rwa [← hev] at this
          exact ⟨⟨u.1, mem_filter.mpr ⟨u.2, hu2⟩⟩, mem_attach _ _, rfl⟩
        · intro _ _; rfl
      have hle := hadm.corrPerSize_le_corrAtDist μ hφ
      rw [corrPerSize_eq, hsz] at hle
      have hcg : 0 < cost g := hcost g
      change ∑ u ∈ sets g, μ.prob u.1 / 𝒞.corrAtDist f μ ≤ cost g
      rw [← sum_div, hprob, div_le_iff₀ hDpos]
      have hle' : μ.probEvent (𝒞.eval φ) ≤ 𝒞.corrAtDist f μ * cost g := by
        have := (div_le_iff₀ hcg).mp hle
        linarith
      linarith
    have hysum : ∑ u : U, y u = (𝒞.corrAtDist f μ)⁻¹ := by
      change ∑ u : U, μ.prob u.1 / 𝒞.corrAtDist f μ = _
      rw [← sum_div]
      have hsum1 : ∑ u : U, μ.prob u.1 = 1 := by
        rw [← μ.sum_eq_one, ← Finset.sum_attach (ones f)]
        rfl
      rw [hsum1, one_div]
    have hle : (𝒞.corrAtDist f μ)⁻¹ ≤ sStar := hysum ▸ hyStarmax y hynn hyfeas
    exact (inv_le_comm₀ hDpos hyStarpos).mp hle
  -- Step 5: Conclude `maxOneSidedCorr 𝒞 f = sStar⁻¹`, attainment at `μStar`, and both bounds!
  have hD_eq : 𝒞.maxOneSidedCorr f = sStar⁻¹ :=
    le_antisymm ((hadm.maxOneSidedCorr_le_corrAtDist μStar).trans hμStarle)
      (hadm.le_maxOneSidedCorr hge_all)
  have hμStareq : 𝒞.corrAtDist f μStar = 𝒞.maxOneSidedCorr f :=
    le_antisymm (hμStarle.trans_eq hD_eq.symm) (hD_eq ▸ hge_all μStar)
  have hDpos : 0 < 𝒞.maxOneSidedCorr f := hD_eq ▸ inv_pos.mpr hyStarpos
  -- Lower bound: `sStar ≤ minOrSize 𝒞 f`.
  have hlower : (𝒞.maxOneSidedCorr f)⁻¹ ≤ (𝒞.minOrSize f : ℝ) := by
    rw [hD_eq, inv_inv]
    obtain ⟨F, hmemF, hevF, hszF⟩ := hadm.exists_orFormula_of_minOrSize
    have hsum1 : (1 : ℝ) ≤ 𝒞.corrAtDist f μStar * (F.map 𝒞.size).sum := by
      rw [← μStar.sum_eq_one]
      calc ∑ x ∈ ones f, μStar.prob x
          ≤ ∑ x ∈ ones f, (F.map fun φ ↦ if 𝒞.eval φ x = true then μStar.prob x else 0).sum := by
            refine sum_le_sum fun x hx ↦ ?_
            obtain ⟨φ, hφF, hφx⟩ := List.any_eq_true.mp ((hevF x).trans (mem_ones.mp hx))
            calc μStar.prob x = (if 𝒞.eval φ x = true then μStar.prob x else 0) := by simp [hφx]
              _ ≤ (F.map fun ψ ↦ if 𝒞.eval ψ x = true then μStar.prob x else 0).sum :=
                List.single_le_sum (fun r hr ↦ by
                  obtain ⟨ψ, _, rfl⟩ := List.mem_map.mp hr
                  split_ifs
                  · exact μStar.nonneg x
                  · exact le_rfl) _
                  (List.mem_map.mpr ⟨φ, hφF, rfl⟩)
        _ = (F.map fun φ ↦ μStar.probEvent (𝒞.eval φ)).sum := by
            clear hevF hszF hmemF
            induction F with
            | nil => simp
            | cons φ Fs ih =>
              simp only [List.map_cons, List.sum_cons, sum_add_distrib, ih]
              rw [← DistOn.probEvent_eq_sum]
        _ ≤ (F.map fun φ ↦ 𝒞.corrAtDist f μStar * (𝒞.size φ : ℝ)).sum := by
            have hpoint : ∀ φ ∈ F, μStar.probEvent (𝒞.eval φ) ≤
                𝒞.corrAtDist f μStar * (𝒞.size φ : ℝ) := by
              intro φ hφF
              have hval : φ ∈ 𝒞.valid f :=
                mem_valid_iff.mpr ⟨hmemF φ hφF,
                  fun y hy ↦ (hevF y) ▸ List.any_eq_true.mpr ⟨φ, hφF, hy⟩⟩
              by_cases hacc : ∃ x, 𝒞.eval φ x = true
              · have hpos : (0 : ℝ) < (𝒞.size φ : ℝ) :=
                  Nat.cast_pos.mpr (hadm.pos_size_of_accepts φ hval hacc)
                have hle := hadm.corrPerSize_le_corrAtDist μStar hval
                rw [corrPerSize_eq] at hle
                exact (div_le_iff₀ hpos).mp hle
              · push Not at hacc
                have h0 : μStar.probEvent (𝒞.eval φ) = 0 := by
                  rw [μStar.probEvent_congr (q := fun _ ↦ false)
                    (fun x _ ↦ Bool.eq_false_iff.mpr (hacc x)), DistOn.probEvent_const_false]
                rw [h0]
                exact mul_nonneg (hadm.corrAtDist_nonneg μStar) (Nat.cast_nonneg _)
            clear hevF hszF hmemF
            induction F with
            | nil => simp
            | cons φ Fs ih =>
              simp only [List.map_cons, List.sum_cons]
              exact add_le_add (hpoint φ List.mem_cons_self)
                (ih fun ψ hψ ↦ hpoint ψ (List.mem_cons_of_mem _ hψ))
        _ = 𝒞.corrAtDist f μStar * ((F.map 𝒞.size).sum : ℝ) := by
            clear hevF hszF hmemF
            induction F with
            | nil => simp
            | cons φ Fs ih =>
              simp only [List.map_cons, List.sum_cons, Nat.cast_add]
              linarith
    rw [hszF, hμStareq, hD_eq] at hsum1
    have := mul_le_mul_of_nonneg_left hsum1 hyStarpos.le
    rw [mul_one, ← mul_assoc, mul_inv_cancel₀ hyStarpos.ne', one_mul] at this
    exact this
  -- Upper bound: build an `OR ∘ 𝒞` formula from `chosen` of size `≤ H_{|U|} · sStar ≤ (1 + n ln 2)
  -- · sStar`.
  have hupper : (𝒞.minOrSize f : ℝ) ≤
      (1 + (n : ℝ) * Real.log 2) * (𝒞.maxOneSidedCorr f)⁻¹ := by
    rw [hD_eq, inv_inv]
    let pick (g : I) : C := Classical.choose (hexMin g.1 g.2)
    have hpick (g : I) : pick g ∈ 𝒞.valid f ∧ 𝒞.eval (pick g) = g.1 ∧
        𝒞.size (pick g) = minSz g.1 := Classical.choose_spec (hexMin g.1 g.2)
    let F : List C := chosen.map pick
    have hFmem : ∀ φ ∈ F, φ ∈ 𝒞.mem := by
      intro φ hφ
      obtain ⟨g, _, rfl⟩ := List.mem_map.mp hφ
      exact (mem_valid_iff.mp (hpick g).1).1
    have hFev : ∀ x, (F.any fun φ ↦ 𝒞.eval φ x) = f x := by
      intro x
      rw [Bool.eq_iff_iff, List.any_eq_true]
      constructor
      · rintro ⟨φ, hφF, hφx⟩
        obtain ⟨g, _, rfl⟩ := List.mem_map.mp hφF
        exact (mem_valid_iff.mp (hpick g).1).2 x hφx
      · intro hfx
        obtain ⟨g, hg, hgx⟩ := hchosenCov ⟨x, mem_ones.mpr hfx⟩
        refine ⟨pick g, List.mem_map.mpr ⟨g, hg, rfl⟩, ?_⟩
        rw [(hpick g).2.1]
        exact (mem_filter.mp hgx).2
    have hFsz : ((F.map 𝒞.size).sum : ℝ) = (chosen.map cost).sum := by
      simp only [F, List.map_map]
      clear hchosenCov hchosenBound hFmem hFev
      induction chosen with
      | nil => simp
      | cons g gs ih =>
        simp only [List.map_cons, List.sum_cons, Nat.cast_add, Function.comp_apply]
        rw [(hpick g).2.2]
        simpa [cost] using congrArg ((minSz g.1 : ℝ) + ·) ih
    have hcardU : Fintype.card U ≤ 2 ^ n := by
      have h1 : Fintype.card U = (ones f).card := Fintype.card_coe (ones f)
      rw [h1]
      calc (ones f).card ≤ (univ : Finset (BitString n)).card := card_le_univ _
        _ = 2 ^ n := by simp
    have hharmLog : harm (Fintype.card U) ≤ 1 + (n : ℝ) * Real.log 2 := by
      have h1 : harm (Fintype.card U) ≤ 1 + Real.log (Fintype.card U : ℝ) :=
        harm_le_one_add_log Fintype.card_pos
      have h2 : Real.log (Fintype.card U : ℝ) ≤ Real.log ((2 ^ n : ℕ) : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr Fintype.card_pos) (by exact_mod_cast hcardU)
      have h3 : Real.log ((2 ^ n : ℕ) : ℝ) = (n : ℝ) * Real.log 2 := by
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      linarith
    calc (𝒞.minOrSize f : ℝ)
        ≤ ((F.map 𝒞.size).sum : ℝ) := by exact_mod_cast minOrSize_le hFmem hFev
      _ = (chosen.map cost).sum := hFsz
      _ ≤ harm (Fintype.card U) * sStar := hchosenBound
      _ ≤ (1 + (n : ℝ) * Real.log 2) * sStar :=
          mul_le_mul_of_nonneg_right hharmLog hyStarpos.le
  exact ⟨⟨μStar, hμStareq⟩, hDpos, hlower, hupper⟩

namespace Admissible

/-- Existence of a hardest distribution attaining `D^𝒞(f)` for any admissible class `𝒞`. -/
theorem exists_hardest_dist {𝒞 : CircuitClass C n} {f : BooleanFunction n}
    (hadm : 𝒞.Admissible f) :
    ∃ μ : DistOn (ones f), 𝒞.corrAtDist f μ = 𝒞.maxOneSidedCorr f :=
  (duality_and_attainment hadm).1

/-- Positivity of `D^𝒞(f)` for any admissible class `𝒞`. -/
theorem maxOneSidedCorr_pos {𝒞 : CircuitClass C n} {f : BooleanFunction n}
    (hadm : 𝒞.Admissible f) : 0 < 𝒞.maxOneSidedCorr f :=
  (duality_and_attainment hadm).2.1

/-- **General Duality Theorem** (Section 1 & Section 2): for any admissible circuit class `𝒞` and
Boolean function `f : {0,1}^n → {0,1}`,
`(D^𝒞(f))⁻¹ ≤ minOrSize 𝒞 f ≤ (1 + n ln 2) · (D^𝒞(f))⁻¹`. -/
theorem duality {𝒞 : CircuitClass C n} {f : BooleanFunction n} (hadm : 𝒞.Admissible f) :
    (𝒞.maxOneSidedCorr f)⁻¹ ≤ (𝒞.minOrSize f : ℝ) ∧
      (𝒞.minOrSize f : ℝ) ≤ (1 + (n : ℝ) * Real.log 2) * (𝒞.maxOneSidedCorr f)⁻¹ :=
  (duality_and_attainment hadm).2.2

end Admissible

/-- **General Duality Theorem** (namespace alias `CircuitClass.duality`). -/
theorem duality {𝒞 : CircuitClass C n} {f : BooleanFunction n} (hadm : 𝒞.Admissible f) :
    (𝒞.maxOneSidedCorr f)⁻¹ ≤ (𝒞.minOrSize f : ℝ) ∧
      (𝒞.minOrSize f : ℝ) ≤ (1 + (n : ℝ) * Real.log 2) * (𝒞.maxOneSidedCorr f)⁻¹ :=
  hadm.duality

end CircuitClass

/-! ### Theorem `thm:correlation` (CNF and monotone CNF duality) -/

/-- **Theorem 4 (`thm:correlation`)**: Let `f : {0,1}^n → {0,1}` satisfy `L₃(f) > 0`. Then
`(D(f))⁻¹ ≤ L₃(f) ≤ (1 + n ln 2) · (D(f))⁻¹`. -/
theorem duality_cnf {n : ℕ} {f : BooleanFunction n} (hpos : 0 < minDepthThreeSize f) :
    (cnfCorr f)⁻¹ ≤ (minDepthThreeSize f : ℝ) ∧
      (minDepthThreeSize f : ℝ) ≤ (1 + (n : ℝ) * Real.log 2) * (cnfCorr f)⁻¹ := by
  simpa only [minOrSize_cnfClass_eq] using (admissible_cnfClass hpos).duality

/-- Monotone counterpart of Theorem 4 (`thm:correlation`): for every monotone `f : {0,1}^n → {0,1}`
with `L₃⁺(f) > 0`, `(D⁺(f))⁻¹ ≤ L₃⁺(f) ≤ (1 + n ln 2) · (D⁺(f))⁻¹`. -/
theorem duality_monotone_cnf {n : ℕ} {f : BooleanFunction n} (hf : Monotone f)
    (hpos : 0 < minMonotoneDepthThreeSize f) :
    (monotoneCnfCorr f)⁻¹ ≤ (minMonotoneDepthThreeSize f : ℝ) ∧
      (minMonotoneDepthThreeSize f : ℝ) ≤
        (1 + (n : ℝ) * Real.log 2) * (monotoneCnfCorr f)⁻¹ := by
  simpa only [minOrSize_monotoneCnfClass_eq] using (admissible_monotoneCnfClass hf hpos).duality

end Papers.arxiv_1705_03588
