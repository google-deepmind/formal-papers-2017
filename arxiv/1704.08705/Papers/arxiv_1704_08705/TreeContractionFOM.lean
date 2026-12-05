module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moses Ganardi, Markus Lohrey, "A universal
   tree balancing theorem", arXiv:1704.08705, https://arxiv.org/abs/1704.08705. Original paper
   copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1704_08705.CPHierDef
import Mathlib.Tactic.Linarith

/-!
# FOM Computability of Tree Contraction and Binary Hierarchical Definitions

Completes the FOM-computability theorems of Section 4.1 of `arXiv:1704.08705`:

* Bit-level FOM helper formulas `div2EqFOM` (`x = y / 2`) and `divPow2FOM` (`2^k ∣ x`).
* FOM definitions of `leafRank`, `IsInternalLeaf`, `contractLeaves`, `inducedVerts`, `InducedChild`,
  `PrunedAt`, `contractRounds`, and `IsContractionPatternAt`.
* **Lemma 4.2 (`lem:tree-contract-seq`)**: `treeContract_fomComputable`.
* **Proposition 4.3 (`prop:hierarchical-def-binary`)**: `cpHierDef_fomComputable`.
-/

public section

namespace Papers.arxiv_1704_08705

open FirstOrder Language Structure

/-! ### Bit-level FO+BIT helpers (`x = y / 2`, `2^k ∣ x`) -/

section BitHelpers

variable {L : FirstOrder.Language} {α : Type}

/-- FO+BIT formula expressing `(env x).val = (env y).val / 2`. -/
@[expose] def div2EqFOM (x y : α) : FOMFormula L α :=
  FOMFormula.all (FOMFormula.iff
    (FOMFormula.bit (some x) none)
    (FOMFormula.ex (FOMFormula.and
      (FOMFormula.isSucc (some none) none)
      (FOMFormula.bit (some (some y)) none))))

/-- FO+BIT formula expressing `2 ^ (env k).val ∣ (env x).val`. -/
@[expose] def divPow2FOM (x k : α) : FOMFormula L α :=
  FOMFormula.all (FOMFormula.imp
    (FOMFormula.lt none (some k))
    (FOMFormula.not (FOMFormula.bit (some x) none)))

theorem realize_div2EqFOM {n : ℕ} [L.Structure (Fin n)] (x y : α) (env : α → Fin n) :
    (div2EqFOM (L := L) x y).Realize env ↔ (env x).val = (env y).val / 2 := by
  simp only [div2EqFOM, FOMFormula.realize_all, FOMFormula.realize_iff, FOMFormula.realize_bit,
    FOMFormula.realize_ex, FOMFormula.realize_and, FOMFormula.realize_isSucc,
    Option.elim_some, Option.elim_none]
  have hbit_iff : ∀ j : Fin n,
      (∃ j1 : Fin n, j.val + 1 = j1.val ∧ (env y).val.testBit j1.val = true) ↔
        ((env y).val / 2).testBit j.val = true := by
    intro j
    rw [Nat.testBit_div_two]
    by_cases hj : j.val + 1 < n
    · exact ⟨fun ⟨j1, hj1, hb⟩ => hj1 ▸ hb, fun hb => ⟨⟨j.val + 1, hj⟩, rfl, hb⟩⟩
    · have hfalse : (env y).val.testBit (j.val + 1) = false :=
        testBit_eq_false_of_lt (lt_of_lt_of_le (env y).isLt
          (le_trans (by omega : n ≤ j.val + 1) (le_of_lt Nat.lt_two_pow_self)))
      simp only [hfalse, Bool.false_eq_true, iff_false, not_exists, not_and]
      intro j1 hj1; have := j1.isLt; omega
  simp_rw [hbit_iff]
  constructor
  · intro h
    refine Nat.eq_of_testBit_eq fun b => ?_
    by_cases hb : b < n
    · exact Bool.eq_iff_iff.mpr (h ⟨b, hb⟩)
    · have h1 : (env x).val.testBit b = false :=
        testBit_eq_false_of_lt (lt_of_lt_of_le (env x).isLt
          (le_trans (by omega : n ≤ b) (le_of_lt Nat.lt_two_pow_self)))
      have h2 : ((env y).val / 2).testBit b = false :=
        testBit_eq_false_of_lt (lt_of_le_of_lt (Nat.div_le_self _ 2)
          (lt_of_lt_of_le (env y).isLt (le_trans (by omega : n ≤ b)
            (le_of_lt Nat.lt_two_pow_self))))
      rw [h1, h2]
  · intro h j; rw [h]

theorem testBit_log_two {k : ℕ} (hk : 0 < k) : k.testBit (Nat.log 2 k) = true := by
  have h1 : 2 ^ Nat.log 2 k ≤ k := Nat.pow_log_le_self 2 (by omega)
  have h2 : k < 2 ^ (Nat.log 2 k + 1) := Nat.lt_pow_succ_log_self (by decide) k
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hpos : 0 < 2 ^ Nat.log 2 k := Nat.two_pow_pos _
  have hge : 1 ≤ k / 2 ^ Nat.log 2 k := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
  have hlt : k / 2 ^ Nat.log 2 k < 2 :=
    (Nat.div_lt_iff_lt_mul hpos).mpr (by rw [pow_succ'] at h2; omega)
  have hdiv : k / 2 ^ Nat.log 2 k = 1 := by omega
  simp [hdiv]

theorem realize_divPow2FOM {n : ℕ} [L.Structure (Fin n)] (x k : α) (env : α → Fin n) :
    (divPow2FOM (L := L) x k).Realize env ↔ 2 ^ (env k).val ∣ (env x).val := by
  simp only [divPow2FOM, FOMFormula.realize_all, FOMFormula.realize_imp, FOMFormula.realize_lt,
    FOMFormula.realize_not, FOMFormula.realize_bit, Option.elim_some, Option.elim_none,
    Fin.lt_def, Bool.not_eq_true]
  rw [Nat.dvd_iff_mod_eq_zero]
  constructor
  · intro h
    refine Nat.eq_of_testBit_eq fun b => ?_
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
    by_cases hb : b < (env k).val
    · simp only [decide_eq_true_eq.mpr hb, Bool.true_and]
      exact h ⟨b, lt_trans hb (env k).isLt⟩ hb
    · simp [hb]
  · intro h j hj
    have htb := congrArg (fun m => m.testBit j.val) h
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit, decide_eq_true_eq.mpr hj, Bool.true_and] at htb
    exact htb

end BitHelpers

/-! ### FOM definability of tree contraction and `CP(T)` -/

section TreeContractFOM

variable {A : Type*}

/-- Attach a distinguished node mark `none` to a `k`-ordered tree (leaving original labels under
`some a`), used to pass a round index `i : Fin n` as input alongside `T` in Lemma 4.2. -/
@[expose] def KOrderedTree.withMarked {k n : ℕ} (T : KOrderedTree k A n) (v₀ : Fin n) :
    KOrderedTree k (Option A) n where
  toKOrderedGraph := T.toKOrderedGraph.withMarked v₀
  root := T.root
  acyclic := T.acyclic
  edge_disjoint := T.edge_disjoint
  root_no_parent := T.root_no_parent
  unique_parent := T.unique_parent

/-- FOM formula defining `T.leafRank l = r.val` in `treeAncLanguage 2 A`. -/
noncomputable def leafRankEqFOM {α : Type} (l r : α) : FOMFormula (treeAncLanguage 2 A) α :=
  FOMFormula.countEq1
    (FOMFormula.and (treeIsLeafFOM none) (treeDfsLtFOM none (some l)))
    r

theorem realize_leafRankEqFOM {n : ℕ} (T : KOrderedTree 2 A n) {α : Type} (l r : α)
    (env : α → Fin n) :
    (leafRankEqFOM (A := A) l r).Realize (inst := T.toAncStructure) env ↔
      T.leafRank (env l) = (env r).val := by
  let _ := T.toAncStructure
  classical
  unfold leafRankEqFOM
  rw [FOMFormula.realize_countEq1 T.size_pos, T.leafRank_eq_filter_card]
  have hset : (Finset.univ.filter fun z : Fin n =>
      (FOMFormula.and (treeIsLeafFOM (k := 2) (A := A) none)
        (treeDfsLtFOM none (some l))).Realize (fun x => Option.elim x z env)) =
      Finset.univ.filter fun z : Fin n => T.IsLeaf z ∧ T.DfsLt z (env l) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, FOMFormula.realize_and,
      realize_treeIsLeafFOM, realize_treeDfsLtFOM, Option.elim_some, Option.elim_none]
  rw [hset]
  convert Iff.rfl

/-- FOM formula expressing `T.IsInternalLeaf l`. -/
noncomputable def isInternalLeafFOM {α : Type} (l : α) : FOMFormula (treeAncLanguage 2 A) α :=
  FOMFormula.and (treeIsLeafFOM l)
    (FOMFormula.and
      (FOMFormula.ex (FOMFormula.and (treeIsLeafFOM none) (treeDfsLtFOM none (some l))))
      (FOMFormula.ex (FOMFormula.and (treeIsLeafFOM none) (treeDfsLtFOM (some l) none))))

theorem realize_isInternalLeafFOM {n : ℕ} (T : KOrderedTree 2 A n) {α : Type} (l : α)
    (env : α → Fin n) :
    (isInternalLeafFOM (A := A) l).Realize (inst := T.toAncStructure) env ↔
      T.IsInternalLeaf (env l) := by
  let _ := T.toAncStructure
  rw [T.isInternalLeaf_iff_between]
  simp only [isInternalLeafFOM, FOMFormula.realize_and, FOMFormula.realize_ex,
    realize_treeIsLeafFOM, realize_treeDfsLtFOM, Option.elim_some, Option.elim_none]

/-- FOM formula expressing `l ∈ T.contractLeavesEven r.val`. -/
noncomputable def inContractLeavesEvenFOM {α : Type} (r l : α) :
    FOMFormula (treeAncLanguage 2 A) α :=
  FOMFormula.and (treeIsLeafFOM l)
    (FOMFormula.or (FOMFormula.not (isInternalLeafFOM l))
      (FOMFormula.ex (FOMFormula.and
        (leafRankEqFOM (some l) none)
        (divPow2FOM none (some r)))))

theorem realize_inContractLeavesEvenFOM {n : ℕ} (T : KOrderedTree 2 A n) {α : Type} (r l : α)
    (env : α → Fin n) :
    (inContractLeavesEvenFOM (A := A) r l).Realize (inst := T.toAncStructure) env ↔
      env l ∈ T.contractLeavesEven (env r).val := by
  let _ := T.toAncStructure
  classical
  simp only [inContractLeavesEvenFOM, KOrderedTree.mem_contractLeavesEven,
    KOrderedTree.mem_leaves_iff, FOMFormula.realize_and, FOMFormula.realize_or,
    FOMFormula.realize_not, FOMFormula.realize_ex, realize_treeIsLeafFOM,
    realize_isInternalLeafFOM, realize_leafRankEqFOM, realize_divPow2FOM,
    Option.elim_some, Option.elim_none]
  refine ⟨fun ⟨hl, h⟩ => ⟨hl, h.imp id fun ⟨rk, hrk, hdvd⟩ => hrk ▸ hdvd⟩,
    fun ⟨hl, h⟩ => ⟨hl, h.imp id fun hdvd => ?_⟩⟩
  have hlt : T.leafRank (env l) < n :=
    lt_of_lt_of_le (T.leafRank_lt_card ((T.mem_leaves_iff _).mpr hl))
      ((Finset.card_le_univ _).trans (by simp [Fintype.card_fin]))
  exact ⟨⟨T.leafRank (env l), hlt⟩, rfl, hdvd⟩

/-- Generic FOM formula for `u ∈ T.inducedVerts L` given a formula `inL` defining membership in `L`
(with the tested node at `none : Option α` and context variables at `some a`). -/
noncomputable def inducedVertOfFOM {α : Type}
    (inL : FOMFormula (treeAncLanguage 2 A) (Option α)) (u : α) :
    FOMFormula (treeAncLanguage 2 A) α :=
  FOMFormula.or (inL.relabel (Option.elim · u id))
    (FOMFormula.ex (FOMFormula.ex (FOMFormula.and
      (treeEdgeFOM 0 (some (some u)) (some none))
      (FOMFormula.and (treeEdgeFOM 1 (some (some u)) none)
        (FOMFormula.and
          (FOMFormula.ex (FOMFormula.and
            (inL.relabel (Option.elim · none (fun a => some (some (some a)))))
            (treeAncFOM (some (some none)) none)))
          (FOMFormula.ex (FOMFormula.and
            (inL.relabel (Option.elim · none (fun a => some (some (some a)))))
            (treeAncFOM (some none) none))))))))

theorem realize_inducedVertOfFOM {n : ℕ} (T : KOrderedTree 2 A n) {α : Type}
    (inL : FOMFormula (treeAncLanguage 2 A) (Option α)) (L : Finset (Fin n)) (u : α)
    (env : α → Fin n)
    (hL : ∀ x : Fin n, (inL.Realize (inst := T.toAncStructure) (Option.elim · x env)) ↔ x ∈ L) :
    (inducedVertOfFOM inL u).Realize (inst := T.toAncStructure) env ↔ env u ∈ T.inducedVerts L := by
  let _ := T.toAncStructure
  rw [KOrderedTree.mem_inducedVerts]
  unfold inducedVertOfFOM
  simp only [FOMFormula.realize_or, FOMFormula.realize_relabel, FOMFormula.realize_ex,
    FOMFormula.realize_and, realize_treeEdgeFOM, realize_treeAncFOM,
    Option.elim_some, Option.elim_none]
  have h1 : (env ∘ fun s => Option.elim s u id) = (fun s => Option.elim s (env u) env) := by
    funext s; cases s <;> rfl
  rw [h1, hL (env u)]
  refine or_congr Iff.rfl (exists_congr fun c₀ => exists_congr fun c₁ =>
    and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ ?_)))
  · refine exists_congr fun l₀ => and_congr ?_ Iff.rfl
    have hc : ((fun s => Option.elim s l₀ (fun s => Option.elim s c₁
        (fun s => Option.elim s c₀ env))) ∘
        (fun s => Option.elim s none (fun a => some (some (some a))))) =
        (fun s => Option.elim s l₀ env) := by
      funext s; cases s <;> rfl
    rw [hc, hL l₀]
  · refine exists_congr fun l₁ => and_congr ?_ Iff.rfl
    have hc : ((fun s => Option.elim s l₁ (fun s => Option.elim s c₁
        (fun s => Option.elim s c₀ env))) ∘
        (fun s => Option.elim s none (fun a => some (some (some a))))) =
        (fun s => Option.elim s l₁ env) := by
      funext s; cases s <;> rfl
    rw [hc, hL l₁]

/-- Generic FOM formula for `T.InducedChild L u d v` given `inL`. -/
noncomputable def inducedChildOfFOM {α : Type}
    (inL : FOMFormula (treeAncLanguage 2 A) (Option α)) (d : Fin 2) (u v : α) :
    FOMFormula (treeAncLanguage 2 A) α :=
  FOMFormula.and (inducedVertOfFOM inL u)
    (FOMFormula.and (inducedVertOfFOM inL v)
      (FOMFormula.ex (FOMFormula.and (treeEdgeFOM d (some u) none)
        (FOMFormula.and (treeAncFOM none (some v))
          (FOMFormula.all (FOMFormula.imp
            (FOMFormula.and
              (inducedVertOfFOM (inL.relabel (Option.map fun a => some (some a))) none)
              (treeAncFOM (some none) none))
            (treeAncFOM (some (some v)) none)))))))

theorem realize_inducedChildOfFOM {n : ℕ} (T : KOrderedTree 2 A n) {α : Type}
    (inL : FOMFormula (treeAncLanguage 2 A) (Option α)) (L : Finset (Fin n))
    (d : Fin 2) (u v : α) (env : α → Fin n)
    (hL : ∀ x : Fin n, (inL.Realize (inst := T.toAncStructure) (Option.elim · x env)) ↔ x ∈ L) :
    (inducedChildOfFOM inL d u v).Realize (inst := T.toAncStructure) env ↔
      T.InducedChild L (env u) d (env v) := by
  let _ := T.toAncStructure
  unfold inducedChildOfFOM; rw [KOrderedTree.inducedChild_iff]
  simp only [FOMFormula.realize_and, realize_inducedVertOfFOM T inL L _ env hL,
    FOMFormula.realize_ex, realize_treeEdgeFOM, realize_treeAncFOM, FOMFormula.realize_all,
    FOMFormula.realize_imp, Option.elim_some, Option.elim_none]
  refine and_congr Iff.rfl (and_congr Iff.rfl (exists_congr fun c =>
    and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun x => ?_))))
  rw [and_imp]
  refine imp_congr ?_ Iff.rfl
  refine realize_inducedVertOfFOM T _ L none _ fun z => ?_
  rw [FOMFormula.realize_relabel]
  have hc : ((fun s => Option.elim s z (fun s => Option.elim s x (fun s => Option.elim s c env))) ∘
      Option.map fun a => some (some a)) = (fun s => Option.elim s z env) := by
    funext s; cases s <;> rfl
  rw [hc, hL z]

/-- Clean FOM formula expressing `T.PrunedAt i.val w` (splitting on parity `BIT(i, 0)`). -/
noncomputable def isPrunedAtFOM {α : Type} (i w : α) : FOMFormula (treeAncLanguage 2 A) α :=
  FOMFormula.ex (FOMFormula.and
    (div2EqFOM none (some i))
    (FOMFormula.and (isInternalLeafFOM (some w))
      (FOMFormula.and (inContractLeavesEvenFOM none (some w))
        (FOMFormula.and
          (FOMFormula.ex (FOMFormula.and (leafRankEqFOM (some (some w)) none)
            (FOMFormula.not (FOMFormula.ex (FOMFormula.and
              (FOMFormula.isSucc (some (some none)) none)
              (divPow2FOM (some none) none))))))
          (FOMFormula.ex (FOMFormula.and (FOMFormula.isZero none)
            (FOMFormula.or
              (FOMFormula.and (FOMFormula.not (FOMFormula.bit (some (some i)) none))
                (FOMFormula.ex (inducedChildOfFOM
                  (inContractLeavesEvenFOM (some (some (some none))) none) 0 none
                  (some (some (some w))))))
              (FOMFormula.and (FOMFormula.bit (some (some i)) none)
                (FOMFormula.ex (inducedChildOfFOM
                  (inContractLeavesEvenFOM (some (some (some none))) none) 1 none
                  (some (some (some w)))))))))))))

theorem realize_isPrunedAtFOM {n : ℕ} (T : KOrderedTree 2 A n) {α : Type} (i w : α)
    (env : α → Fin n) :
    (isPrunedAtFOM (A := A) i w).Realize (inst := T.toAncStructure) env ↔
      T.PrunedAt (env i).val (env w) := by
  let _ := T.toAncStructure
  unfold isPrunedAtFOM; rw [KOrderedTree.prunedAt_iff]
  simp only [FOMFormula.realize_ex, FOMFormula.realize_and, realize_div2EqFOM,
    realize_isInternalLeafFOM, realize_inContractLeavesEvenFOM, realize_leafRankEqFOM,
    FOMFormula.realize_not, FOMFormula.realize_isSucc, realize_divPow2FOM,
    FOMFormula.realize_isZero, FOMFormula.realize_or, FOMFormula.realize_bit,
    Option.elim_some, Option.elim_none]
  have hdiv_lt : (env i).val / 2 < n := lt_of_le_of_lt (Nat.div_le_self _ 2) (env i).isLt
  have hbit0 : (env i).val.testBit 0 = decide ((env i).val % 2 = 1) := by
    simp [Nat.testBit_zero]
  constructor
  · rintro ⟨r, hr, hint, hmem, ⟨rk, hrk, hnd⟩, ⟨z, hz, hdir⟩⟩
    have hreq : r.val = (env i).val / 2 := hr
    have hnd' : ¬ (2 ^ ((env i).val / 2 + 1) ∣ T.leafRank (env w)) := by
      intro hdvd
      by_cases hlt : r.val + 1 < n
      · refine hnd ⟨⟨r.val + 1, hlt⟩, rfl, ?_⟩
        dsimp only
        rw [← hrk, hreq]
        exact hdvd
      · have hle := Nat.le_of_dvd hint.2.1 hdvd
        have hlt_n : T.leafRank (env w) < n :=
          lt_of_lt_of_le (T.leafRank_lt_card ((T.mem_leaves_iff _).mpr hint.1))
            ((Finset.card_le_univ _).trans (by simp [Fintype.card_fin]))
        have hpow : n ≤ 2 ^ (r.val + 1) := le_trans (by omega) (le_of_lt Nat.lt_two_pow_self)
        omega
    refine ⟨hint, hreq ▸ hmem, hnd', ?_⟩
    rw [hz, hbit0] at hdir
    rcases hdir with ⟨heven, ⟨v, hv⟩⟩ | ⟨hodd, ⟨v, hv⟩⟩
    · have hm0 : (env i).val % 2 = 0 := by
        cases Nat.mod_two_eq_zero_or_one (env i).val <;> simp_all
      simp only [hm0, ↓reduceIte]
      refine ⟨v, (realize_inducedChildOfFOM T _ (T.contractLeavesEven ((env i).val / 2)) 0 _ _ _
        fun x => by
          simp only [realize_inContractLeavesEvenFOM, Option.elim_some, Option.elim_none, hreq]).mp
        hv⟩
    · have hne0 : (env i).val % 2 ≠ 0 := by
        have hm1 : (env i).val % 2 = 1 := by simpa using hodd
        omega
      simp only [hne0, ↓reduceIte]
      refine ⟨v, (realize_inducedChildOfFOM T _ (T.contractLeavesEven ((env i).val / 2)) 1 _ _ _
        fun x => by
          simp only [realize_inContractLeavesEvenFOM, Option.elim_some, Option.elim_none, hreq]).mp
        hv⟩
  · rintro ⟨hint, hmem, hnd, v, hv⟩
    have hrk_lt : T.leafRank (env w) < n :=
      lt_of_lt_of_le (T.leafRank_lt_card ((T.mem_leaves_iff _).mpr hint.1))
        ((Finset.card_le_univ _).trans (by simp [Fintype.card_fin]))
    refine ⟨⟨(env i).val / 2, hdiv_lt⟩, rfl, hint, hmem,
      ⟨⟨T.leafRank (env w), hrk_lt⟩, rfl, fun ⟨r1, hr1, hdvd⟩ => hnd (hr1 ▸ hdvd)⟩,
      ⟨⟨0, T.size_pos⟩, rfl, ?_⟩⟩
    rw [hbit0]
    rcases Nat.mod_two_eq_zero_or_one (env i).val with hm0 | hm1
    · left
      simp only [hm0, ↓reduceIte] at hv
      refine ⟨by simp [hm0], v,
        (realize_inducedChildOfFOM T _ (T.contractLeavesEven ((env i).val / 2)) 0 _ _ _
          fun x => by
            simp only [realize_inContractLeavesEvenFOM, Option.elim_some, Option.elim_none]).mpr hv⟩
    · right
      have hne0 : (env i).val % 2 ≠ 0 := by omega
      simp only [hne0, ↓reduceIte] at hv
      refine ⟨by simp [hm1], v,
        (realize_inducedChildOfFOM T _ (T.contractLeavesEven ((env i).val / 2)) 1 _ _ _
          fun x => by
            simp only [realize_inContractLeavesEvenFOM, Option.elim_some, Option.elim_none]).mpr hv⟩

/-- FOM formula expressing `l ∈ T.contractLeaves i.val`. -/
noncomputable def inContractLeavesFOM {α : Type} (i l : α) :
    FOMFormula (treeAncLanguage 2 A) α :=
  FOMFormula.ex (FOMFormula.and (div2EqFOM none (some i))
    (FOMFormula.and (inContractLeavesEvenFOM none (some l))
      (FOMFormula.ex (FOMFormula.and (FOMFormula.isZero none)
        (FOMFormula.imp (FOMFormula.bit (some (some i)) none)
          (FOMFormula.not (FOMFormula.ex (FOMFormula.and
            (FOMFormula.isSucc none (some (some (some i))))
            (isPrunedAtFOM none (some (some (some l))))))))))))

theorem realize_inContractLeavesFOM {n : ℕ} (T : KOrderedTree 2 A n) {α : Type} (i l : α)
    (env : α → Fin n) :
    (inContractLeavesFOM (A := A) i l).Realize (inst := T.toAncStructure) env ↔
      env l ∈ T.contractLeaves (env i).val := by
  let _ := T.toAncStructure
  classical
  unfold inContractLeavesFOM
  rw [KOrderedTree.mem_contractLeaves]
  simp only [FOMFormula.realize_ex, FOMFormula.realize_and, realize_div2EqFOM,
    realize_inContractLeavesEvenFOM, FOMFormula.realize_isZero, FOMFormula.realize_imp,
    FOMFormula.realize_bit, FOMFormula.realize_not, FOMFormula.realize_isSucc,
    realize_isPrunedAtFOM, Option.elim_some, Option.elim_none]
  have hdiv_lt : (env i).val / 2 < n := lt_of_le_of_lt (Nat.div_le_self _ 2) (env i).isLt
  have hbit0 : (env i).val.testBit 0 = decide ((env i).val % 2 = 1) := by
    simp [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one (env i).val with hm0 | hm1
  · simp only [hm0, ↓reduceIte]
    constructor
    · rintro ⟨r, hr, hmem, _⟩; exact hr ▸ hmem
    · intro hmem
      refine ⟨⟨(env i).val / 2, hdiv_lt⟩, rfl, hmem, ⟨0, T.size_pos⟩, rfl, fun hb => ?_⟩
      simp [hbit0, hm0] at hb
  · have hne0 : (env i).val % 2 ≠ 0 := by omega
    simp only [hne0, ↓reduceIte]
    have hpred : (env i).val - 1 = 2 * ((env i).val / 2) := by omega
    have hpos : 0 < (env i).val := by omega
    constructor
    · rintro ⟨r, hr, hmem, ⟨z, hz, himp⟩⟩
      refine ⟨hr ▸ hmem, fun hp => ?_⟩
      have hnot := himp (by simp [hz, hbit0, hm1])
      exact hnot ⟨⟨(env i).val - 1, by omega⟩, by dsimp; omega, by simpa [hpred] using hp⟩
    · rintro ⟨hmem, hnp⟩
      refine ⟨⟨(env i).val / 2, hdiv_lt⟩, rfl, hmem, ⟨0, T.size_pos⟩, rfl, fun _ ⟨i0, hi0,
        hp⟩ => ?_⟩
      have hi0_eq : i0.val = 2 * ((env i).val / 2) := by omega
      exact hnp (hi0_eq ▸ hp)

/-- FOM formula expressing `m.val = T.contractRounds` (on full binary trees). -/
noncomputable def contractRoundsEqFOM {α : Type} (m : α) : FOMFormula (treeAncLanguage 2 A) α :=
  let leTwoLeaves : FOMFormula (treeAncLanguage 2 A) α :=
    FOMFormula.all (FOMFormula.all (FOMFormula.all
      (FOMFormula.imp
        (FOMFormula.and (treeIsLeafFOM (some (some none)))
          (FOMFormula.and (treeIsLeafFOM (some none)) (treeIsLeafFOM none)))
        (FOMFormula.or (FOMFormula.eq (some (some none)) (some none))
          (FOMFormula.or (FOMFormula.eq (some (some none)) none)
            (FOMFormula.eq (some none) none))))))
  FOMFormula.or
    (FOMFormula.and leTwoLeaves (FOMFormula.isZero m))
    (FOMFormula.and (FOMFormula.not leTwoLeaves)
      (FOMFormula.ex (FOMFormula.and
        (FOMFormula.countEq1 (isInternalLeafFOM none) none)
        (FOMFormula.ex (FOMFormula.and
          (FOMFormula.bit (some none) none)
          (FOMFormula.and
            (FOMFormula.all (FOMFormula.imp (FOMFormula.lt (some none) none)
              (FOMFormula.not (FOMFormula.bit (some (some none)) none))))
            (FOMFormula.ex (FOMFormula.and
              (FOMFormula.isSucc (some none) none)
              (FOMFormula.and
                (FOMFormula.ex (FOMFormula.and (FOMFormula.isZero none)
                  (FOMFormula.not (FOMFormula.bit (some (some (some (some m)))) none))))
                (div2EqFOM none (some (some (some m)))))))))))))

theorem realize_contractRoundsEqFOM {n : ℕ} (T : KOrderedTree 2 A n) (hFB : T.IsFullBinary)
    {α : Type} (m : α) (env : α → Fin n) :
    (contractRoundsEqFOM (A := A) m).Realize (inst := T.toAncStructure) env ↔
      (env m).val = T.contractRounds := by
  let _ := T.toAncStructure
  classical
  have hle2_iff : (∀ a b c : Fin n, T.IsLeaf a ∧ T.IsLeaf b ∧ T.IsLeaf c →
      a = b ∨ a = c ∨ b = c) ↔ T.leaves.card ≤ 2 := by
    constructor
    · intro h
      by_contra hgt
      have hge3 : 3 ≤ T.leaves.card := by omega
      obtain ⟨l₀, hl0, hr0⟩ := T.exists_leaf_of_rank_lt (r := 0) (by omega)
      obtain ⟨l₁, hl1, hr1⟩ := T.exists_leaf_of_rank_lt (r := 1) (by omega)
      obtain ⟨l₂, hl2, hr2⟩ := T.exists_leaf_of_rank_lt (r := 2) (by omega)
      rcases h l₀ l₁ l₂ ⟨(T.mem_leaves_iff _).mp hl0, (T.mem_leaves_iff _).mp hl1,
          (T.mem_leaves_iff _).mp hl2⟩ with h01 | h02 | h12 <;> subst_vars <;> omega
    · intro hle a b c ⟨ha, hb, hc⟩
      by_contra h
      push Not at h
      have hsub : ({a, b, c} : Finset (Fin n)) ⊆ T.leaves := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> exact (T.mem_leaves_iff _).mpr (by assumption)
      have hcard3 : ({a, b, c} : Finset (Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair h.2.2]
        simp [h.1, h.2.1]
      have := Finset.card_le_card hsub; omega
  have hcnt_int : (Finset.univ.filter T.IsInternalLeaf).card = T.leaves.card - 2 := by
    by_cases hle : T.leaves.card ≤ 2
    · have hemp : Finset.univ.filter T.IsInternalLeaf = ∅ := by
        ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; intro hi; have := hi.2.1; have := hi.2.2; omega
      rw [hemp, Finset.card_empty]; omega
    · have hgt : 2 < T.leaves.card := by omega
      obtain ⟨l0, hl0, hr0⟩ := T.exists_leaf_of_rank_lt (r := 0) (by omega)
      obtain ⟨lmax, hlmax, hrmax⟩ := T.exists_leaf_of_rank_lt (r := T.leaves.card - 1) (by omega)
      have hne : l0 ≠ lmax := fun h => by rw [h] at hr0; omega
      have heq : Finset.univ.filter T.IsInternalLeaf = (T.leaves.erase l0).erase lmax := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
          KOrderedTree.mem_leaves_iff, KOrderedTree.isInternalLeaf_iff]
        constructor
        · rintro ⟨hl, hp, hlt⟩
          exact ⟨fun h => by rw [h, hrmax] at hlt; omega,
            fun h => by rw [h, hr0] at hp; omega, hl⟩
        · rintro ⟨hne1, hne0, hl⟩
          have hlm := (T.mem_leaves_iff l).mpr hl
          have hlt := T.leafRank_lt_card hlm
          have hr_ne0 : T.leafRank l ≠ 0 :=
            fun h => hne0 (T.leafRank_inj hlm hl0 (h.trans hr0.symm))
          have hr_nem : T.leafRank l ≠ T.leaves.card - 1 :=
            fun h => hne1 (T.leafRank_inj hlm hlmax (h.trans hrmax.symm))
          exact ⟨hl, by omega, by omega⟩
      rw [heq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hlmax⟩),
        Finset.card_erase_of_mem hl0]; omega
  unfold contractRoundsEqFOM
  rw [KOrderedTree.contractRounds_eq]
  simp only [FOMFormula.realize_or, FOMFormula.realize_and, FOMFormula.realize_not,
    FOMFormula.realize_all, FOMFormula.realize_imp, FOMFormula.realize_eq,
      FOMFormula.realize_isZero,
    FOMFormula.realize_ex, FOMFormula.realize_countEq1 T.size_pos, realize_treeIsLeafFOM,
    realize_isInternalLeafFOM, FOMFormula.realize_bit, FOMFormula.realize_lt,
    FOMFormula.realize_isSucc, realize_div2EqFOM, Option.elim_some, Option.elim_none,
    Fin.lt_def, hle2_iff, hcnt_int]
  split_ifs with hle
  · simp [hle]
  · simp only [hle, false_and, not_false_eq_true, true_and, false_or]
    have hgt : 2 < T.leaves.card := by omega
    have hnint_pos : 1 ≤ T.leaves.card - 2 := by omega
    have hsz := T.fullBinary_size_add_one hFB
    have hlog_eq : ∀ b : Fin n,
        ((T.leaves.card - 2).testBit b.val = true ∧
          ∀ j : Fin n, b.val < j.val → ¬ (T.leaves.card - 2).testBit j.val = true) ↔
        b.val = Nat.log 2 (T.leaves.card - 2) := by
      intro b
      set k := T.leaves.card - 2
      have hk_pos : 0 < k := by omega
      constructor
      · rintro ⟨hb, hmax⟩
        have h1 : 2 ^ b.val ≤ k := Nat.ge_two_pow_of_testBit hb
        have h2 : k < 2 ^ (b.val + 1) := by
          by_contra hge
          have hlog_ge : b.val + 1 ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by decide) (by omega)
          have hlog_lt : Nat.log 2 k < n := lt_trans (Nat.log_lt_self 2 (by omega)) (by omega)
          exact hmax ⟨Nat.log 2 k, hlog_lt⟩ (by dsimp; omega) (testBit_log_two hk_pos)
        exact (Nat.log_eq_iff (by omega)).mpr ⟨h1, h2⟩ |>.symm
      · intro hb
        refine ⟨hb ▸ testBit_log_two hk_pos, fun j hj htb => ?_⟩
        have h1 := Nat.ge_two_pow_of_testBit htb
        have h2 : k < 2 ^ (Nat.log 2 k + 1) := Nat.lt_pow_succ_log_self (by decide) k
        have h3 : 2 ^ (Nat.log 2 k + 1) ≤ 2 ^ j.val :=
          Nat.pow_le_pow_right (by decide) (by omega)
        omega
    constructor
    · rintro ⟨nint, hnint, b, hb, hmax, b1, hb1, ⟨z, hz, hm0⟩, hdiv⟩
      rw [← hnint] at hb hmax
      have hb_eq := (hlog_eq b).mp ⟨hb, hmax⟩
      have hbit0 : (env m).val.testBit 0 = false := by
        simpa [hz] using hm0
      have hmod0 : (env m).val % 2 = 0 := by
        rw [Nat.testBit_zero] at hbit0; cases Nat.mod_two_eq_zero_or_one (env m).val <;> simp_all
      omega
    · intro hm_eq
      have hcr_lt := T.contractRounds_lt hFB
      rw [KOrderedTree.contractRounds_eq] at hcr_lt
      simp only [hle, ↓reduceIte] at hcr_lt
      refine ⟨⟨T.leaves.card - 2, by omega⟩, rfl,
        ⟨Nat.log 2 (T.leaves.card - 2), by omega⟩,
        ((hlog_eq ⟨Nat.log 2 (T.leaves.card - 2), by omega⟩).mpr rfl).1,
        ((hlog_eq ⟨Nat.log 2 (T.leaves.card - 2), by omega⟩).mpr rfl).2,
        ⟨Nat.log 2 (T.leaves.card - 2) + 1, by omega⟩, rfl,
        ⟨⟨0, T.size_pos⟩, rfl, ?_⟩, ?_⟩
      · simp [Nat.testBit_zero, hm_eq]
      · dsimp; omega

/-! ### Lemma 4.2 (`lem:tree-contract-seq`) -/

/-- Lift any `treeAncLanguage 2 A` formula to `treeAncLanguage 2 (Option A)` by shifting label
symbols `a ↦ some a`. -/
private def liftOptLabelTerm {α : Type*} :
    (relOrderedLanguage (treeAncLanguage 2 A)).Term α →
      (relOrderedLanguage (treeAncLanguage 2 (Option A))).Term α
  | .var a => .var a
  | .func f _ => match f with | .inl f => f.elim | .inr f => f.elim

private def liftOptLabelBounded {α : Type*} :
    {m : ℕ} → (relOrderedLanguage (treeAncLanguage 2 A)).BoundedFormula α m →
      (relOrderedLanguage (treeAncLanguage 2 (Option A))).BoundedFormula α m
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (liftOptLabelTerm t₁) (liftOptLabelTerm t₂)
  | _, .rel R ts =>
      match R with
      | .inl (.edge d) => .rel (.inl (.edge d)) fun i => liftOptLabelTerm (ts i)
      | .inl (.label a) => .rel (.inl (.label (some a))) fun i => liftOptLabelTerm (ts i)
      | .inl .anc => .rel (.inl .anc) fun i => liftOptLabelTerm (ts i)
      | .inr r => .rel (.inr r) fun i => liftOptLabelTerm (ts i)
  | _, .imp φ ψ => .imp (liftOptLabelBounded φ) (liftOptLabelBounded ψ)
  | _, .all φ => .all (liftOptLabelBounded φ)

private def liftOptLabelAux :
    {Γ : List ℕ} → {α : Type} →
      Cslib.Logic.FO.Operator.Formula (relOrderedLanguage (treeAncLanguage 2 A)) majShape Γ α →
      Γ = [] → FOMFormula (treeAncLanguage 2 (Option A)) α
  | _, _, .ofFO φ, _ => .ofFO (liftOptLabelBounded φ)
  | _, _, .rel r _, hΓ => nomatch (hΓ ▸ r)
  | _, _, .neg φ, hΓ => .neg (liftOptLabelAux φ hΓ)
  | _, _, .conj φ ψ, hΓ => .conj (liftOptLabelAux φ hΓ) (liftOptLabelAux ψ hΓ)
  | _, _, .ex φ, hΓ => .ex (liftOptLabelAux φ hΓ)
  | _, _, .op m body _, hΓ =>
      .op m (fun i => liftOptLabelAux (body i) (by subst hΓ; rfl)) Fin.elim0

/-- Lift a `treeAncLanguage 2 A` FOM formula into `treeAncLanguage 2 (Option A)` on
`T.withMarked`. -/
def liftOptLabel {α : Type} (φ : FOMFormula (treeAncLanguage 2 A) α) :
    FOMFormula (treeAncLanguage 2 (Option A)) α :=
  liftOptLabelAux φ rfl

theorem realize_liftOptLabel {n : ℕ} (T : KOrderedTree 2 A n) (v₀ : Fin n) {α : Type}
    (φ : FOMFormula (treeAncLanguage 2 A) α) (env : α → Fin n) :
    ((liftOptLabel φ).Realize (inst := (T.withMarked v₀).toAncStructure) env) ↔
    (φ.Realize (inst := T.toAncStructure) env) := by
  have hterm : ∀ {β : Type} (v : β → Fin n)
      (t : (relOrderedLanguage (treeAncLanguage 2 A)).Term β),
      (let _ := (T.withMarked v₀).toAncStructure; (liftOptLabelTerm t).realize v) =
      (let _ := T.toAncStructure; t.realize v) := by
    intro β v t
    cases t with
    | var _ => rfl
    | func f _ => cases f with | inl f => exact f.elim | inr f => exact f.elim
  have hbd : ∀ {β : Type} {m : ℕ} (v : β → Fin n)
      (ψ : (relOrderedLanguage (treeAncLanguage 2 A)).BoundedFormula β m) (xs : Fin m → Fin n),
      (let _ := (T.withMarked v₀).toAncStructure; (liftOptLabelBounded ψ).Realize v xs) ↔
      (let _ := T.toAncStructure; ψ.Realize v xs) := by
    intro β m v ψ
    induction ψ with
    | falsum => intro _; exact Iff.rfl
    | equal t₁ t₂ =>
        intro xs
        exact iff_of_eq (congrArg₂ (· = ·)
          (hterm (Sum.elim v xs) t₁) (hterm (Sum.elim v xs) t₂))
    | rel R ts =>
        intro xs
        cases R with
        | inl r =>
            cases r with
            | edge d =>
                exact iff_of_eq (congrArg₂ (fun a b => T.succ a d = some b)
                  (hterm (Sum.elim v xs) (ts 0)) (hterm (Sum.elim v xs) (ts 1)))
            | label a =>
                exact iff_of_eq (congrArg (fun x => T.label x a)
                  (hterm (Sum.elim v xs) (ts 0)))
            | anc =>
                exact iff_of_eq (congrArg₂ T.Anc
                  (hterm (Sum.elim v xs) (ts 0)) (hterm (Sum.elim v xs) (ts 1)))
        | inr r =>
            exact iff_of_eq (congrArg (fun f => (relNumericStructure n).RelMap r f)
              (funext fun i => hterm (Sum.elim v xs) (ts i)))
    | imp φ₁ φ₂ ih1 ih2 =>
        intro xs
        simp only [liftOptLabelBounded, BoundedFormula.realize_imp, ih1 xs, ih2 xs]
    | all φ₁ ih =>
        intro xs
        simp only [liftOptLabelBounded, BoundedFormula.realize_all, Nat.succ_eq_add_one]
        exact forall_congr' fun a => ih _
  have haux : ∀ {Γ : List ℕ} {β : Type}
      (ψ : Cslib.Logic.FO.Operator.Formula (relOrderedLanguage (treeAncLanguage 2 A)) majShape Γ β)
      (hΓ : Γ = []) (w : β → Fin n),
      (let _ := (T.withMarked v₀).toAncStructure; (liftOptLabelAux ψ hΓ).Realize w) ↔
      (let _ := T.toAncStructure;
        FOMFormula.Realize (cast (congrArg (fun Γ' =>
          Cslib.Logic.FO.Operator.Formula (relOrderedLanguage (treeAncLanguage 2 A))
            majShape Γ' β) hΓ) ψ) w) := by
    intro Γ β ψ
    induction ψ with
    | ofFO f => intro hΓ w; subst hΓ; exact hbd w f Fin.elim0
    | rel r _ => intro hΓ _; exact nomatch (hΓ ▸ r)
    | neg _ ih => intro hΓ w; subst hΓ; exact not_congr (ih rfl w)
    | conj _ _ ih1 ih2 => intro hΓ w; subst hΓ; exact and_congr (ih1 rfl w) (ih2 rfl w)
    | ex _ ih => intro hΓ w; subst hΓ; exact exists_congr fun a => ih rfl _
    | op m body _ ih =>
        intro hΓ w; subst hΓ; classical
        change Fintype.card (Fin n) ^ m < 2 * (Finset.univ.filter fun xs : Fin m → Fin n =>
            let _ := (T.withMarked v₀).toAncStructure
            (liftOptLabelAux (body ⟨0, Nat.zero_lt_one⟩) rfl).Realize (Sum.elim w xs)).card ↔
          Fintype.card (Fin n) ^ m < 2 * (Finset.univ.filter fun xs : Fin m → Fin n =>
            let _ := T.toAncStructure
            FOMFormula.Realize (body ⟨0, Nat.zero_lt_one⟩) (Sum.elim w xs)).card
        refine iff_of_eq (congrArg (fun c => Fintype.card (Fin n) ^ m < 2 * c)
          (congrArg Finset.card ?_))
        ext xs; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ih ⟨0, Nat.zero_lt_one⟩ rfl (Sum.elim w xs)
  exact haux φ rfl env

/-- 1-dimensional FOM interpretation mapping `(T, i)` (with `i` marked by `none`) to the `i`-th
contracted tree `T_i = T.contractTree hFB i.val`. -/
noncomputable def treeContractInterp (A : Type*) :
    FOMInterp (treeAncLanguage 2 (Option A)) (treeAncLanguage 2 A) 1 where
  domain := FOMFormula.ex (FOMFormula.and
    (treeLabelFOM (k := 2) (A := Option A) none none)
    (liftOptLabel (inducedVertOfFOM (inContractLeavesFOM (some none) none) (some 0))))
  rel := fun {r} R => match r, R with
    | _, .edge d => FOMFormula.ex (FOMFormula.and
        (treeLabelFOM (k := 2) (A := Option A) none none)
        (liftOptLabel (inducedChildOfFOM (inContractLeavesFOM (some none) none) d
          (some (0, 0)) (some (1, 0)))))
    | _, .label a => treeLabelFOM (k := 2) (A := Option A) (some a) (0, 0)
    | _, .anc => treeAncFOM (k := 2) (A := Option A) (0, 0) (1, 0)

theorem treeContractInterp_map {n : ℕ} (T : KOrderedTree 2 A n) (hFB : T.IsFullBinary)
    (i : Fin n) :
    ∃ hpos : 0 < (treeContractInterp A).card (T.withMarked i).toAncOrderedStruct,
      (treeContractInterp A).mapOfPos (T.withMarked i).toAncOrderedStruct hpos =
        (T.contractTree hFB i.val).toAncOrderedStruct := by
  let M := (T.withMarked i).toAncOrderedStruct
  let _ : (treeAncLanguage 2 (Option A)).Structure (Fin n) := (T.withMarked i).toAncStructure
  have hdom_iff : ∀ u : Fin n,
      (treeContractInterp A).domain.Realize (fun _ : Fin 1 => u) ↔
        u ∈ T.inducedVerts (T.contractLeaves i.val) := by
    intro u
    simp only [treeContractInterp, FOMFormula.realize_ex, FOMFormula.realize_and,
      realize_treeLabelFOM, realize_liftOptLabel, Option.elim_none]
    constructor
    · rintro ⟨v, hv, hu⟩
      have hvi : v = i := hv; subst hvi
      exact (realize_inducedVertOfFOM T _ (T.contractLeaves v.val) (some 0) _
        (fun x => by simp [realize_inContractLeavesFOM])).mp hu
    · intro hu
      refine ⟨i, rfl, (realize_inducedVertOfFOM T _ (T.contractLeaves i.val) (some 0) _
        (fun x => by simp [realize_inContractLeavesFOM])).mpr hu⟩
  obtain ⟨hc, hunr⟩ := FOMInterp.unrank_eq_of_strictMono (I := treeContractInterp A) (M := M)
    (fun j _ => (T.inducedEmb (T.contractLeaves i.val) j : Fin M.size))
    (fun j => (hdom_iff _).mpr (T.inducedEmb_mem _ j))
    (fun x hx => by
      have hx' : x = fun _ => x 0 := funext fun j => congrArg x (Subsingleton.elim j 0)
      obtain ⟨j, hj⟩ := T.exists_inducedEmb_eq (T.contractLeaves i.val)
        ((hdom_iff (x 0)).mp (hx' ▸ hx))
      exact ⟨j, funext fun r => hj.trans (congrArg x (Subsingleton.elim 0 r))⟩)
    (fun a b hab => by
      change Cslib.Logic.FO.Ordered.lexRank (n := n)
          (fun _ : Fin 1 => T.inducedEmb (T.contractLeaves i.val) a) <
        Cslib.Logic.FO.Ordered.lexRank (n := n)
          (fun _ : Fin 1 => T.inducedEmb (T.contractLeaves i.val) b)
      rw [Cslib.Logic.FO.Ordered.lexRank_apply, Cslib.Logic.FO.Ordered.lexRank_apply]
      simp only [Fin.sum_univ_one, Fin.rev_zero, Fin.val_last, pow_zero, mul_one]
      exact (T.inducedEmb _).strictMono hab)
  have hpos : 0 < (treeContractInterp A).card M :=
    hc.symm ▸ (T.contractTree hFB i.val).size_pos
  refine ⟨hpos, OrderedStruct.ext hc fun {r} R x => ?_⟩
  let env : Fin r × Fin 1 → Fin n := fun p => (treeContractInterp A).unrank M (x p.1) p.2
  have hux : ∀ p : Fin r, env (p, 0) = T.inducedEmb (T.contractLeaves i.val) (Fin.cast hc (x p)) :=
    fun p => congrFun (hunr (x p)) 0
  cases R with
  | edge d =>
      change ((treeContractInterp A).rel (TreeAncRel.edge d)).Realize env ↔
        (T.contractTree hFB i.val).succ (Fin.cast hc (x 0)) d = some (Fin.cast hc (x 1))
      rw [KOrderedTree.contractTree_eq, T.inducedBinaryTree_succ_iff]
      simp only [treeContractInterp, FOMFormula.realize_ex, FOMFormula.realize_and,
        realize_treeLabelFOM, realize_liftOptLabel, Option.elim_none]
      constructor
      · rintro ⟨v, hv, hic⟩
        have hvi : v = i := hv; subst hvi
        have h := (realize_inducedChildOfFOM T _ (T.contractLeaves v.val) d _ _ _
          (fun z => by simp [realize_inContractLeavesFOM])).mp hic
        simp only [Option.elim_some, hux] at h
        convert h <;> rfl
      · intro hic
        refine ⟨i, rfl, (realize_inducedChildOfFOM T _ (T.contractLeaves i.val) d _ _ _
          (fun z => by simp [realize_inContractLeavesFOM])).mpr ?_⟩
        simp only [Option.elim_some, hux]
        convert hic <;> rfl
  | label a =>
      change ((treeContractInterp A).rel (TreeAncRel.label a)).Realize env ↔
        (T.contractTree hFB i.val).label (Fin.cast hc (x 0)) a
      rw [KOrderedTree.contractTree_eq, T.inducedBinaryTree_label]
      simp only [treeContractInterp, realize_treeLabelFOM, hux]
      rfl
  | anc =>
      change ((treeContractInterp A).rel TreeAncRel.anc).Realize env ↔
        (T.contractTree hFB i.val).Anc (Fin.cast hc (x 0)) (Fin.cast hc (x 1))
      rw [KOrderedTree.contractTree_eq, T.inducedBinaryTree_anc_iff]
      simp only [treeContractInterp, realize_treeAncFOM, hux]
      rfl

/-- **Lemma 4.2 (`lem:tree-contract-seq`)**: Mapping a full binary tree `T` together with a round
index `0 ≤ i ≤ m` (represented via `T.withMarked i`) to the `i`-th contracted binary tree `T_i`
(in ancestor representation) is FOM-computable. -/
theorem treeContract_fomComputable (A : Type*) :
    FOMComputableOn
      (fun M : OrderedStruct (treeAncLanguage 2 (Option A)) =>
        ∃ (T : KOrderedTree 2 A M.size) (_hFB : T.IsFullBinary) (i : Fin M.size),
          i.val ≤ T.contractRounds ∧ M = (T.withMarked i).toAncOrderedStruct)
      (fun _M hM =>
        let T := Classical.choose hM
        let hFB := Classical.choose (Classical.choose_spec hM)
        let i := Classical.choose (Classical.choose_spec (Classical.choose_spec hM))
        (T.contractTree hFB i.val).toAncOrderedStruct) := by
  refine FOMComputableOn.of_interp (treeContractInterp A)
    (fun M hM => by
      obtain ⟨_, hMeq⟩ := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hM))
      rw [hMeq]
      exact (treeContractInterp_map (Classical.choose hM)
        (Classical.choose (Classical.choose_spec hM))
        (Classical.choose (Classical.choose_spec (Classical.choose_spec hM)))).1)
    (fun M hM => by
      obtain ⟨_, hMeq⟩ := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hM))
      obtain ⟨hpos', hmap'⟩ := treeContractInterp_map _
        (Classical.choose (Classical.choose_spec hM))
        (Classical.choose (Classical.choose_spec (Classical.choose_spec hM)))
      have hcast : ∀ {M₁ M₂ : OrderedStruct (treeAncLanguage 2 (Option A))} (h : M₁ = M₂)
          (h1 : 0 < (treeContractInterp A).card M₁) (h2 : 0 < (treeContractInterp A).card M₂),
          (treeContractInterp A).mapOfPos M₁ h1 = (treeContractInterp A).mapOfPos M₂ h2 := by
        rintro _ _ rfl _ _; rfl
      exact (hcast hMeq _ hpos').trans hmap')

/-! ### Proposition 4.3 (`prop:hierarchical-def-binary`) -/

/-- FOM formula expressing `T.IsContractionPatternAt i.val (Pattern.context u' w')`. -/
noncomputable def isContractionPatternAtFOM {α : Type} (i u' w' : α) :
    FOMFormula (treeAncLanguage 2 A) α :=
  FOMFormula.ex (FOMFormula.ex (FOMFormula.ex (FOMFormula.and
    (isPrunedAtFOM (some (some (some i))) (some (some none)))
    (FOMFormula.and
      (FOMFormula.iOr fun d_u : Fin 2 =>
        FOMFormula.and
          (inducedChildOfFOM
            (inContractLeavesFOM (some (some (some (some i)))) none) d_u none (some none))
          (treeEdgeFOM d_u none (some (some (some u')))))
      (FOMFormula.ex (FOMFormula.and (FOMFormula.isZero none)
        (FOMFormula.or
          (FOMFormula.and (FOMFormula.not (FOMFormula.bit (some (some (some (some i)))) none))
            (FOMFormula.and
              (inducedChildOfFOM (inContractLeavesFOM (some (some (some (some (some i))))) none)
                0 (some (some none)) (some (some (some none))))
              (inducedChildOfFOM (inContractLeavesFOM (some (some (some (some (some i))))) none)
                1 (some (some none)) (some (some (some (some w')))))))
          (FOMFormula.and (FOMFormula.bit (some (some (some (some i)))) none)
            (FOMFormula.and
              (inducedChildOfFOM (inContractLeavesFOM (some (some (some (some (some i))))) none)
                1 (some (some none)) (some (some (some none))))
              (inducedChildOfFOM (inContractLeavesFOM (some (some (some (some (some i))))) none)
                0 (some (some none)) (some (some (some (some w'))))))))))))))

theorem realize_isContractionPatternAtFOM {n : ℕ} (T : KOrderedTree 2 A n) {α : Type}
    (i u' w' : α) (env : α → Fin n) :
    (isContractionPatternAtFOM (A := A) i u' w').Realize (inst := T.toAncStructure) env ↔
      T.IsContractionPatternAt (env i).val (Pattern.context (env u') (env w')) := by
  let _ := T.toAncStructure
  unfold isContractionPatternAtFOM; rw [KOrderedTree.isContractionPatternAt_iff]
  simp only [FOMFormula.realize_ex, FOMFormula.realize_and, realize_isPrunedAtFOM,
    FOMFormula.realize_iOr, realize_treeEdgeFOM, FOMFormula.realize_isZero,
    FOMFormula.realize_or, FOMFormula.realize_not, FOMFormula.realize_bit,
    Option.elim_some, Option.elim_none]
  have hbit0 : (env i).val.testBit 0 = decide ((env i).val % 2 = 1) := by
    simp [Nat.testBit_zero]
  constructor
  · rintro ⟨w, v, u, hpw, ⟨d_u, huv, huu'⟩, ⟨z, hz, hdir⟩⟩
    have huv' := (realize_inducedChildOfFOM T _ (T.contractLeaves (env i).val) d_u _ _ _
      (fun x => by simp [realize_inContractLeavesFOM])).mp huv
    rw [hz, hbit0] at hdir
    rcases hdir with ⟨heven, hvw, hvw'⟩ | ⟨hodd, hvw, hvw'⟩
    · have hm0 : (env i).val % 2 = 0 := by
        cases Nat.mod_two_eq_zero_or_one (env i).val <;> simp_all
      simp only [hm0, ↓reduceIte, KOrderedTree.otherDir_zero]
      exact ⟨w, v, u, d_u, env w', env u', hpw, huv',
        (realize_inducedChildOfFOM T _ (T.contractLeaves (env i).val) 0 _ _ _
          (fun x => by simp [realize_inContractLeavesFOM])).mp hvw,
        (realize_inducedChildOfFOM T _ (T.contractLeaves (env i).val) 1 _ _ _
          (fun x => by simp [realize_inContractLeavesFOM])).mp hvw', huu', rfl⟩
    · have hne0 : (env i).val % 2 ≠ 0 := by
        have hm1 : (env i).val % 2 = 1 := by simpa using hodd
        omega
      simp only [hne0, ↓reduceIte, KOrderedTree.otherDir_one]
      exact ⟨w, v, u, d_u, env w', env u', hpw, huv',
        (realize_inducedChildOfFOM T _ (T.contractLeaves (env i).val) 1 _ _ _
          (fun x => by simp [realize_inContractLeavesFOM])).mp hvw,
        (realize_inducedChildOfFOM T _ (T.contractLeaves (env i).val) 0 _ _ _
          (fun x => by simp [realize_inContractLeavesFOM])).mp hvw', huu', rfl⟩
  · rintro ⟨w, v, u, d_u, w1, u1, hpw, huv, hvw, hvw', huu', heq⟩
    injection heq with hu_eq hw_eq; subst hu_eq; subst hw_eq
    refine ⟨w, v, u, hpw,
      ⟨d_u, (realize_inducedChildOfFOM T _ (T.contractLeaves (env i).val) d_u _ _ _
        (fun x => by simp [realize_inContractLeavesFOM])).mpr huv, huu'⟩,
      ⟨0, T.size_pos⟩, rfl, ?_⟩
    rw [hbit0]
    rcases Nat.mod_two_eq_zero_or_one (env i).val with hm0 | hm1
    · left
      simp only [hm0, ↓reduceIte, KOrderedTree.otherDir_zero] at hvw hvw'
      exact ⟨by simp [hm0],
        (realize_inducedChildOfFOM T _ (T.contractLeaves (env i).val) 0 _ _ _
          (fun x => by simp [realize_inContractLeavesFOM])).mpr hvw,
        (realize_inducedChildOfFOM T _ (T.contractLeaves (env i).val) 1 _ _ _
          (fun x => by simp [realize_inContractLeavesFOM])).mpr hvw'⟩
    · right
      have hne0 : (env i).val % 2 ≠ 0 := by omega
      simp only [hne0, ↓reduceIte, KOrderedTree.otherDir_one] at hvw hvw'
      exact ⟨by simp [hm1],
        (realize_inducedChildOfFOM T _ (T.contractLeaves (env i).val) 1 _ _ _
          (fun x => by simp [realize_inContractLeavesFOM])).mpr hvw,
        (realize_inducedChildOfFOM T _ (T.contractLeaves (env i).val) 0 _ _ _
          (fun x => by simp [realize_inContractLeavesFOM])).mpr hvw'⟩

/-- 1-dimensional FOM interpretation mapping a full binary tree `T` to `(T, CP(T))`. -/
noncomputable def cpHierDefInterp (A : Type*) :
    FOMInterp (treeAncLanguage 2 A) (hierDefLanguage 2 A) 1 where
  domain := .top
  rel := fun {r} R => match r, R with
    | _, .edge d => treeEdgeFOM d (0, 0) (1, 0)
    | _, .label a => treeLabelFOM a (0, 0)
    | _, .anc => treeAncFOM (0, 0) (1, 0)
    | _, .subPat => treeIsRootFOM (0, 0)
    | _, .ctxPat => FOMFormula.ex (FOMFormula.and
        (contractRoundsEqFOM none)
        (FOMFormula.ex (FOMFormula.and
          (FOMFormula.lt none (some none))
          (isContractionPatternAtFOM none (some (some (0, 0))) (some (some (1, 0)))))))

theorem cpHierDefInterp_map {n : ℕ} (T : KOrderedTree 2 A n) (hFB : T.IsFullBinary) :
    ∃ hpos : 0 < (cpHierDefInterp A).card T.toAncOrderedStruct,
      (cpHierDefInterp A).mapOfPos T.toAncOrderedStruct hpos =
        (T.cpHierDef hFB).toOrderedStruct := by
  let _ : (treeAncLanguage 2 A).Structure (Fin n) := T.toAncStructure
  obtain ⟨hc, hunr⟩ := FOMInterp.unrank_eq_of_strictMono (I := cpHierDefInterp A)
    (M := T.toAncOrderedStruct)
    (fun i _ => i)
    (fun _ => by simp [cpHierDefInterp])
    (fun x _ => ⟨x 0, funext fun j => congrArg x (Subsingleton.elim 0 j)⟩)
    (fun _ _ h => by simpa [Cslib.Logic.FO.Ordered.lexRank_apply] using h)
  have hc' : (cpHierDefInterp A).card T.toAncOrderedStruct = n := hc
  refine ⟨hc'.symm ▸ T.size_pos, OrderedStruct.ext hc' fun {r} R x => ?_⟩
  let env : Fin r × Fin 1 → Fin n :=
    fun p => (cpHierDefInterp A).unrank T.toAncOrderedStruct (x p.1) p.2
  have hux : ∀ p : Fin r, env (p, 0) = Fin.cast hc' (x p) := fun p => congrFun (hunr (x p)) 0
  cases R with
  | edge d =>
      change ((cpHierDefInterp A).rel (HierDefRel.edge d)).Realize env ↔
        T.succ (Fin.cast hc' (x 0)) d = some (Fin.cast hc' (x 1))
      simp only [cpHierDefInterp, realize_treeEdgeFOM, hux]
  | label a =>
      change ((cpHierDefInterp A).rel (HierDefRel.label a)).Realize env ↔
        T.label (Fin.cast hc' (x 0)) a
      simp only [cpHierDefInterp, realize_treeLabelFOM, hux]
  | anc =>
      change ((cpHierDefInterp A).rel HierDefRel.anc).Realize env ↔
        T.Anc (Fin.cast hc' (x 0)) (Fin.cast hc' (x 1))
      simp only [cpHierDefInterp, realize_treeAncFOM, hux]
  | subPat =>
      change (treeIsRootFOM (k := 2) (A := A) (0, 0)).Realize env ↔
        Pattern.subtree (Fin.cast hc' (x 0)) ∈ (T.cpHierDef hFB).patterns
      rw [realize_treeIsRootFOM, hux, KOrderedTree.cpHierDef_patterns, Finset.mem_insert,
        Pattern.subtree.injEq]
      refine ⟨Or.inl, fun h => h.resolve_right fun hmem => ?_⟩
      rw [KOrderedTree.mem_cpPatternsUpTo] at hmem
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, heq⟩ := hmem
      cases heq
  | ctxPat =>
      change (FOMFormula.ex (FOMFormula.and
          (contractRoundsEqFOM (A := A) none)
          (FOMFormula.ex (FOMFormula.and
            (FOMFormula.lt none (some none))
            (isContractionPatternAtFOM (A := A) none (some (some (0, 0)))
              (some (some (1, 0)))))))).Realize env ↔
        Pattern.context (Fin.cast hc' (x 0)) (Fin.cast hc' (x 1)) ∈ (T.cpHierDef hFB).patterns
      rw [KOrderedTree.cpHierDef_patterns, Finset.mem_insert, KOrderedTree.mem_cpPatternsUpTo]
      simp only [FOMFormula.realize_ex, FOMFormula.realize_and,
        realize_contractRoundsEqFOM T hFB, FOMFormula.realize_lt,
        realize_isContractionPatternAtFOM, Option.elim_some, Option.elim_none, hux,
        Fin.lt_def, reduceCtorEq, false_or]
      constructor
      · rintro ⟨m, hm, i, hilt, hpat⟩
        exact ⟨i.val, hm ▸ hilt, hpat⟩
      · rintro ⟨i, hilt, hpat⟩
        have hcr_lt := T.contractRounds_lt hFB
        exact ⟨⟨T.contractRounds, hcr_lt⟩, rfl, ⟨i, lt_trans hilt hcr_lt⟩, hilt, hpat⟩

/-- **Proposition 4.3 (`prop:hierarchical-def-binary`)**: There is an FOM-computable function
mapping every full binary tree `T` of size `n` to its contraction-pattern hierarchical definition
`(T, CP(T))`, which has depth `≤ 2 (⌊log₂ n⌋ + 1)` (`O(log n)`) and width `≤ 5`. -/
theorem cpHierDef_fomComputable (A : Type*) :
    FOMComputableOn
      (fun M : OrderedStruct (treeAncLanguage 2 A) =>
        ∃ (T : KOrderedTree 2 A M.size) (_hFB : T.IsFullBinary), M = T.toAncOrderedStruct)
      (fun _M hM =>
        let T := Classical.choose hM
        let hFB := Classical.choose (Classical.choose_spec hM)
        (T.cpHierDef hFB).toOrderedStruct) ∧
    (∀ {n : ℕ} (T : KOrderedTree 2 A n) (hFB : T.IsFullBinary),
      (T.cpHierDef hFB).depth ≤ 2 * (Nat.log 2 n + 1) ∧ (T.cpHierDef hFB).width ≤ 5) := by
  refine ⟨FOMComputableOn.of_interp (cpHierDefInterp A)
    (fun M hM => by
      have hMeq := Classical.choose_spec (Classical.choose_spec hM)
      rw [hMeq]
      exact (cpHierDefInterp_map (Classical.choose hM)
        (Classical.choose (Classical.choose_spec hM))).1)
    (fun M hM => by
      have hMeq := Classical.choose_spec (Classical.choose_spec hM)
      obtain ⟨hpos', hmap'⟩ := cpHierDefInterp_map _ (Classical.choose (Classical.choose_spec hM))
      have hcast : ∀ {M₁ M₂ : OrderedStruct (treeAncLanguage 2 A)} (h : M₁ = M₂)
          (h1 : 0 < (cpHierDefInterp A).card M₁) (h2 : 0 < (cpHierDefInterp A).card M₂),
          (cpHierDefInterp A).mapOfPos M₁ h1 = (cpHierDefInterp A).mapOfPos M₂ h2 := by
        rintro _ _ rfl _ _; rfl
      exact (hcast hMeq _ hpos').trans hmap'),
    fun T hFB => ⟨T.cpHierDef_depth_le hFB, T.cpHierDef_width_le hFB⟩⟩

end TreeContractFOM

end Papers.arxiv_1704_08705
