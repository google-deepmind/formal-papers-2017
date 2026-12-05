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

public import Papers.arxiv_1704_08705.UniversalBalancing
public import Papers.arxiv_1704_08705.FOMToNC1
public import Papers.arxiv_1704_08705.TupleEnc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Helper Lemmas for DLOGTIME-Uniform `ℱ(𝒜)-NC¹` Expression Evaluation

Support definitions and lemmas for **Theorem 6.1 (`thm-kll`)** (`AlgEvalNC1`): ancestor-count path
characterization on `KOrderedTree`, generic bottom-up term-embedding evaluation, pure-`IsFO` short
address predicates, the degenerate all-rank-`0` alphabet case, and the `FOM` root-to-node path
operator oracle `wordPathHasSpecificOpFOM`.
-/

public section

namespace Papers.arxiv_1704_08705

open FirstOrder Language Structure
open Cslib.Logic.WordMSO (wordLanguage WordRel)
open Cslib.Logic.FO.Ordered (lexEquiv lexRank lexRank_apply lexRank_lt)

section AlgEvalNC1Helpers

/-! ### Basic arithmetic, color injectivity, and term-size lemmas -/

theorem colorTuple_injective {n c : ℕ} (hn2 : 2 ≤ n) {a b : Fin c}
    (h : colorTuple n (by omega) c a = colorTuple n (by omega) c b) : a = b :=
  (strictMono_lexRank_colorTuple (c := c) hn2).injective (congrArg lexRank h)

theorem exists_rank_zero_of_term {σ : RankedAlphabet} (t : Term σ) :
    ∃ f₀ : σ.Sym, σ.rank f₀ = 0 := by
  induction t with
  | node f args ih =>
      by_cases h0 : σ.rank f = 0
      · exact ⟨f, h0⟩
      · exact ih ⟨0, Nat.pos_of_ne_zero h0⟩

theorem log2_le_bitWidth {n : ℕ} (hn : 2 ≤ n) : Nat.log 2 n ≤ bitWidth n := by
  have h1 : ¬ n ≤ 1 := by omega
  simp only [bitWidth_eq, h1, ↓reduceIte]
  have hpow : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  by_cases heq : 2 ^ Nat.log 2 n = n
  · have hlog_pos : 1 ≤ Nat.log 2 n :=
      (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by simpa using hn)
    have hpred : 2 ^ (Nat.log 2 n - 1) ≤ n - 1 := by
      have hmul : 2 ^ (Nat.log 2 n - 1) * 2 = 2 ^ Nat.log 2 n := by
        rw [← pow_succ, Nat.sub_add_cancel hlog_pos]
      have hpos : 1 ≤ 2 ^ (Nat.log 2 n - 1) := Nat.one_le_pow _ _ (by decide); omega
    have hle : Nat.log 2 n - 1 ≤ Nat.log 2 (n - 1) :=
      (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hpred
    omega
  · have hlt : 2 ^ Nat.log 2 n ≤ n - 1 := by omega
    have hle : Nat.log 2 n ≤ Nat.log 2 (n - 1) :=
      (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hlt
    omega

theorem two_pow_addr_bound {n C_d K : ℕ} (hn : 2 ≤ n) :
    2 ^ ((C_d * bitWidth n + C_d + 1) * bitWidth K + 1) <
      n ^ (3 * C_d * bitWidth K + bitWidth K + 3) := by
  have hB : bitWidth n ≤ Nat.log 2 n + 1 := bitWidth_le_log_add_one n
  have hexp : (C_d * bitWidth n + C_d + 1) * bitWidth K + 1 ≤
      (C_d * bitWidth K) * Nat.log 2 n + ((2 * C_d + 1) * bitWidth K + 1) := by
    have h1 : C_d * bitWidth n ≤ C_d * (Nat.log 2 n + 1) := Nat.mul_le_mul_left C_d hB
    have h2 : C_d * bitWidth n + C_d + 1 ≤ C_d * Nat.log 2 n + (2 * C_d + 1) := by
      rw [Nat.mul_add, mul_one] at h1; omega
    have h3 := Nat.mul_le_mul_right (bitWidth K) h2
    calc (C_d * bitWidth n + C_d + 1) * bitWidth K + 1
        ≤ (C_d * Nat.log 2 n + (2 * C_d + 1)) * bitWidth K + 1 := by omega
      _ = (C_d * bitWidth K) * Nat.log 2 n + ((2 * C_d + 1) * bitWidth K + 1) := by ring
  set A := C_d * bitWidth K
  set B := (2 * C_d + 1) * bitWidth K + 1
  have hAB : A + B + 1 ≤ 3 * C_d * bitWidth K + bitWidth K + 3 := by
    dsimp only [A, B]; ring_nf; omega
  have hlog : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hpow1 : 2 ^ (A * Nat.log 2 n + B) ≤ n ^ (A + B) := by
    rw [pow_add 2 (A * Nat.log 2 n) B, mul_comm A, pow_mul, pow_add n A B]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hlog A) (Nat.pow_le_pow_left hn B)
  have hlt : n ^ (A + B) < n ^ (A + B + 1) := by
    rw [pow_succ]; have hpos : 0 < n ^ (A + B) := Nat.pow_pos (by omega); nlinarith
  have hmono : n ^ (A + B + 1) ≤ n ^ (3 * C_d * bitWidth K + bitWidth K + 3) :=
    Nat.pow_le_pow_right (by omega) hAB
  exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hexp)
    (lt_of_le_of_lt hpow1 (lt_of_lt_of_le hlt hmono))

theorem term_size_le_tokens_len {σ : RankedAlphabet} :
    ∀ t : Term σ, t.size ≤ t.toTokens.length := by
  intro t
  have h1 : ∀ {u : Unit} (s : SortedTerm σ.toSortedSignature u), s.size ≤ s.toTokens.length := by
    intro u s
    induction s with
    | app f args ih =>
        by_cases h0 : σ.toSortedSignature.arity f = 0
        · simp only [SortedTerm.size_app, SortedTerm.toTokens_app, h0, ↓reduceIte,
            List.length_singleton]
          have : (∑ i : Fin (σ.toSortedSignature.arity f), (args i).size) = 0 :=
            Finset.sum_eq_zero fun i _ => absurd i.isLt (by omega)
          omega
        · simp only [SortedTerm.size_app, SortedTerm.toTokens_app, h0, ↓reduceIte, List.length_cons,
            List.length_append]
          have hflat : (List.ofFn fun i => (args i).toTokens).flatten.length =
              ∑ i : Fin (σ.toSortedSignature.arity f), (args i).toTokens.length :=
            length_flatten_ofFn _
          have hsum : (∑ i : Fin (σ.toSortedSignature.arity f), (args i).size) ≤
              ∑ i : Fin (σ.toSortedSignature.arity f), (args i).toTokens.length :=
            Finset.sum_le_sum fun i _ => ih i
          omega
  rw [← t.toSortedTerm_size]; exact h1 t.toSortedTerm

/-! ### Exact ancestor-count characterization of root-to-node paths in `KOrderedTree` -/

/-- Number of proper ancestors of node `w` in a `k`-ordered tree `T`. -/
noncomputable def ancCount {k m : ℕ} {A : Type*} (T : KOrderedTree k A m) (w : Fin m) : ℕ := by
  classical
  exact (Finset.univ.filter fun z : Fin m => T.ProperAnc z w).card

theorem ancCount_root {k m : ℕ} {A : Type*} (T : KOrderedTree k A m) :
    ancCount T T.root = 0 := by
  classical
  unfold ancCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro z _ hpa
  cases hpa with
  | single e => rcases e with ⟨i, hi⟩; exact T.root_no_parent z i hi
  | tail _ e => rcases e with ⟨i, hi⟩; exact T.root_no_parent _ i hi

theorem ancCount_lt_size {k m : ℕ} {A : Type*} (T : KOrderedTree k A m) (w : Fin m) :
    ancCount T w < m := by
  classical
  unfold ancCount
  have hsub : (Finset.univ.filter fun z : Fin m => T.ProperAnc z w) ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
    have hw : w ∈ Finset.univ.filter fun z : Fin m => T.ProperAnc z w := by
      rw [heq]; exact Finset.mem_univ w
    exact T.properAnc_irrefl w (Finset.mem_filter.mp hw).2
  simpa using Finset.card_lt_card hsub

theorem ancCount_succ {k m : ℕ} {A : Type*} (T : KOrderedTree k A m)
    {u v : Fin m} {d : Fin k} (h : T.succ u d = some v) :
    ancCount T v = ancCount T u + 1 := by
  classical
  unfold ancCount
  have hset : (Finset.univ.filter fun z : Fin m => T.ProperAnc z v) =
      insert u (Finset.univ.filter fun z : Fin m => T.ProperAnc z u) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hzv
      cases hzv with
      | single hst =>
          have hvne : v ≠ T.root := fun hr => T.root_no_parent u d (hr ▸ h)
          obtain ⟨_, _, huniq⟩ := T.unique_parent v hvne
          exact Or.inl ((huniq z hst).trans (huniq u ⟨d, h⟩).symm)
      | tail hzp hpv =>
          rename_i p
          have hvne : v ≠ T.root := fun hr => T.root_no_parent u d (hr ▸ h)
          obtain ⟨_, _, huniq⟩ := T.unique_parent v hvne
          have hpu : p = u := (huniq p hpv).trans (huniq u ⟨d, h⟩).symm; exact Or.inr (hpu ▸ hzp)
    · rintro (rfl | hzu)
      · exact Relation.TransGen.single ⟨d, h⟩
      · exact Relation.TransGen.tail hzu ⟨d, h⟩
  have hnotmem : u ∉ Finset.univ.filter fun z : Fin m => T.ProperAnc z u := by
    simp [T.properAnc_irrefl u]
  rw [hset, Finset.card_insert_of_notMem hnotmem]

private theorem ancCount_lt_of_properAnc {k m : ℕ} {A : Type*} (T : KOrderedTree k A m)
    {u v : Fin m} (h : T.ProperAnc u v) : ancCount T u < ancCount T v := by
  induction h with
  | single e =>
      obtain ⟨d, hd⟩ := e
      rw [ancCount_succ T hd]; omega
  | tail _ e ih =>
      obtain ⟨d, hd⟩ := e
      rw [ancCount_succ T hd]; omega

private theorem anc_comparable_of_common_desc {k m : ℕ} {A : Type*} (T : KOrderedTree k A m)
    {a b w : Fin m} (ha : T.Anc a w) (hb : T.Anc b w) : T.Anc a b ∨ T.Anc b a := by
  induction ha with
  | refl => exact Or.inr hb
  | tail h1 e ih =>
      cases hb with
      | refl => exact Or.inl (Relation.ReflTransGen.tail h1 e)
      | tail hbp ep =>
          rename_i u v p
          have hvne : v ≠ T.root := by
            rcases e with ⟨d, hd⟩; exact fun hr => T.root_no_parent u d (hr ▸ hd)
          obtain ⟨_, _, huniq⟩ := T.unique_parent v hvne
          have hpu : p = u := (huniq p ep).trans (huniq u e).symm; exact ih (hpu ▸ hbp)

theorem anc_eq_of_ancCount_eq {k m : ℕ} {A : Type*} (T : KOrderedTree k A m)
    {a b w : Fin m} (ha : T.Anc a w) (hb : T.Anc b w) (hc : ancCount T a = ancCount T b) :
    a = b := by
  rcases anc_comparable_of_common_desc T ha hb with hab | hba
  · rcases Relation.reflTransGen_iff_eq_or_transGen.mp hab with rfl | hpa
    · rfl
    · exact absurd hc (Nat.ne_of_lt (ancCount_lt_of_properAnc T hpa))
  · rcases Relation.reflTransGen_iff_eq_or_transGen.mp hba with rfl | hpa
    · rfl
    · exact absurd hc.symm (Nat.ne_of_lt (ancCount_lt_of_properAnc T hpa))

private theorem follow_anc {k m : ℕ} {A : Type*} (T : KOrderedTree k A m) :
    ∀ {u v : Fin m} {ρ : List (Fin k)}, T.follow u ρ = some v → T.Anc u v
  | _, _, [], h => by
      simp only [KOrderedGraph.follow_nil, Option.some.injEq] at h
      rw [h]; exact Relation.ReflTransGen.refl
  | u, v, d :: ρ, h => by
      simp only [KOrderedGraph.follow] at h
      cases hs : T.succ u d with
      | none => simp [hs] at h
      | some w =>
          rw [hs] at h; exact Relation.ReflTransGen.head ⟨d, hs⟩ (follow_anc T h)

private theorem follow_ancCount {k m : ℕ} {A : Type*} (T : KOrderedTree k A m) :
    ∀ {u v : Fin m} {ρ : List (Fin k)}, T.follow u ρ = some v →
      ancCount T v = ancCount T u + ρ.length
  | _, _, [], h => by simp only [KOrderedGraph.follow_nil, Option.some.injEq] at h; simp [h]
  | u, v, d :: ρ, h => by
      simp only [KOrderedGraph.follow] at h
      cases hs : T.succ u d with
      | none => simp [hs] at h
      | some w =>
          rw [hs] at h; have ih := follow_ancCount T h; rw [ancCount_succ T hs] at ih
          simp only [List.length_cons]; omega

theorem follow_root_iff_ancCount {k m : ℕ} {A : Type*} (T : KOrderedTree k A m)
    (ρ : List (Fin k)) (w : Fin m) :
    T.follow T.root ρ = some w ↔
      ancCount T w = ρ.length ∧
      ∀ j : ℕ, (hj : j < ρ.length) →
        ∃ a c : Fin m, T.Anc a w ∧ T.Anc c w ∧ ancCount T a = j ∧
          T.succ a (ρ[j]'hj) = some c := by
  constructor
  · intro hfol
    refine ⟨by have h := follow_ancCount T hfol; rw [ancCount_root] at h; omega, fun j hj => ?_⟩
    have hsplit : ρ = ρ.take j ++ [ρ[j]'hj] ++ ρ.drop (j + 1) := by
      have h1 := (List.take_append_drop j ρ).symm
      rw [List.drop_eq_getElem_cons hj] at h1
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using h1
    rw [hsplit, KOrderedGraph.follow_append, KOrderedGraph.follow_append] at hfol
    cases h1 : T.follow T.root (ρ.take j) with
    | none => simp [h1] at hfol
    | some a =>
        rw [h1, Option.bind_some] at hfol
        simp only [KOrderedGraph.follow_cons, KOrderedGraph.follow_nil] at hfol
        cases h2 : T.succ a (ρ[j]'hj) with
        | none => simp [h2] at hfol
        | some c =>
            rw [h2, Option.bind_some] at hfol
            have hcw : T.Anc c w := follow_anc T hfol
            have haw : T.Anc a w := Relation.ReflTransGen.head ⟨_, h2⟩ hcw
            have hac := follow_ancCount T h1
            rw [ancCount_root, List.length_take, Nat.min_eq_left (Nat.le_of_lt hj)] at hac
            exact ⟨a, c, haw, hcw, by omega, h2⟩
  · rintro ⟨hlen, hstep⟩
    have hpref : ∀ t ≤ ρ.length, ∃ a : Fin m, T.follow T.root (ρ.take t) = some a ∧ T.Anc a w := by
      intro t
      induction t with
      | zero => intro _; exact ⟨T.root, by simp, T.root_anc w⟩
      | succ t ih =>
          intro ht
          obtain ⟨a, ha_fol, haw⟩ := ih (by omega)
          obtain ⟨a', c, ha'w, hcw, ha'c, hsucc⟩ := hstep t (by omega)
          have hac := follow_ancCount T ha_fol
          rw [ancCount_root, List.length_take, Nat.min_eq_left (by omega)] at hac
          have ha_eq : a = a' := anc_eq_of_ancCount_eq T haw ha'w (by omega)
          subst ha_eq
          refine ⟨c, ?_, hcw⟩
          have htk : ρ.take (t + 1) = ρ.take t ++ [ρ[t]'(by omega)] :=
            List.take_add_one.trans (by simp [show t < ρ.length by omega])
          rw [htk, KOrderedGraph.follow_append, ha_fol, Option.bind_some]
          simp [KOrderedGraph.follow_cons, hsucc]
    obtain ⟨a, ha_fol, haw⟩ := hpref ρ.length le_rfl
    rw [List.take_length] at ha_fol
    have hac := follow_ancCount T ha_fol
    rw [ancCount_root] at hac
    have ha_eq : a = w := anc_eq_of_ancCount_eq T haw (T.anc_refl w) (by omega)
    rwa [ha_eq] at ha_fol

/-! ### Generic bottom-up evaluation along a `SortedTerm` embedding into a tree -/

theorem eval_of_term_embed {S : Type*} [Fintype S] [DecidableEq S]
    {σ' : SortedSignature S} (𝒜 : SortedAlgebra σ')
    {m : ℕ} (T : KOrderedTree (max 1 σ'.maxRank) (CircuitLabel σ') m)
    (val : ∀ s : S, Fin m → 𝒜.Carrier s)
    (hval : ∀ (w : Fin m) (f : σ'.Op), T.label w (.op f) →
      ∀ (ch : Fin (σ'.arity f) → Fin m),
        (∀ i : Fin (σ'.arity f),
          T.succ w ⟨i.val, lt_of_lt_of_le i.isLt
            ((σ'.arity_le_maxRank f).trans (Nat.le_max_right 1 _))⟩ = some (ch i)) →
        val (σ'.outSort f) w = 𝒜.evalOp f fun i => val (σ'.argSort f i) (ch i)) :
    ∀ {s : S} (u : SortedTerm σ' s) (φ : Fin u.size → Fin m),
      (∀ z f, u.nodeOp z = f → T.label (φ z) (.op f)) →
      (∀ z (i : Fin σ'.maxRank) z', u.nodeSucc z i = some z' →
        T.succ (φ z) ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_max_right 1 _)⟩ = some (φ z')) →
      val s (φ ⟨0, u.size_pos⟩) = u.eval 𝒜
  | _, .app f args, φ, hlab, hsucc => by
      have hroot_lab : T.label (φ ⟨0, (SortedTerm.app f args).size_pos⟩) (.op f) :=
        hlab ⟨0, (SortedTerm.app f args).size_pos⟩ f (SortedTerm.nodeOp_root args)
      let ch : Fin (σ'.arity f) → Fin m := fun i =>
        φ (SortedTerm.childNode args i ⟨0, (args i).size_pos⟩)
      have hch : ∀ i : Fin (σ'.arity f),
          T.succ (φ ⟨0, (SortedTerm.app f args).size_pos⟩)
            ⟨i.val, lt_of_lt_of_le i.isLt
              ((σ'.arity_le_maxRank f).trans (Nat.le_max_right 1 _))⟩ = some (ch i) := by
        intro i
        have hi : i.val < σ'.maxRank := lt_of_lt_of_le i.isLt (σ'.arity_le_maxRank f)
        have hns : (SortedTerm.app f args).nodeSucc ⟨0, (SortedTerm.app f args).size_pos⟩
            ⟨i.val, hi⟩ =
            some (SortedTerm.childNode args i ⟨0, (args i).size_pos⟩) := by
          rw [SortedTerm.nodeSucc_root]
          simp only [i.isLt, ↓reduceDIte]
        exact hsucc ⟨0, (SortedTerm.app f args).size_pos⟩ ⟨i.val, hi⟩ _ hns
      rw [hval (φ ⟨0, (SortedTerm.app f args).size_pos⟩) f hroot_lab ch hch, SortedTerm.eval_app]
      congr 1; funext i
      exact eval_of_term_embed 𝒜 T val hval (args i) (fun z => φ (SortedTerm.childNode args i z))
        (fun z g hg => hlab (SortedTerm.childNode args i z) g
          (by rw [SortedTerm.nodeOp_childNode]; exact hg))
        (fun z j z' hj => hsucc (SortedTerm.childNode args i z) j
          (SortedTerm.childNode args i z')
          (by rw [SortedTerm.nodeSucc_childNode, hj]; rfl))

/-! ### Pure `IsFO` helpers for `D_max n` and short valid addresses -/

private noncomputable def isDMaxFOM {α : Type} (C_d H : ℕ) (dmax : Fin H → α) :
    FOMFormula emptyLanguage α :=
  FOMFormula.ex (FOMFormula.and (isBitWidthFOM.relabel fun _ => none)
    (FOMFormula.exs H (FOMFormula.and
      (tupleEmbedFinL H (.inl none) Sum.inr)
      (FOMFormula.exs H (FOMFormula.and
        (tupleMulConstL H C_d (fun i => .inl (.inr i)) Sum.inr)
        (tupleAddConstL H (C_d + 1) Sum.inr (fun i => .inl (.inl (some (dmax i))))))))))

private theorem isFO_isDMaxFOM {α : Type} (C_d H : ℕ) (dmax : Fin H → α) :
    FOMFormula.IsFO (isDMaxFOM C_d H dmax) :=
  ⟨FOMFormula.isFO_relabel _ _ isFO_isBitWidthFOM,
    FOMFormula.isFO_exs H _ ⟨isFO_tupleEmbedFinL H _ _,
      FOMFormula.isFO_exs H _ ⟨isFO_tupleMulConstL H _ _ _, isFO_tupleAddConstL H _ _ _⟩⟩⟩

private theorem realize_isDMaxFOM {n : ℕ} (hn2 : 2 ≤ n) (C_d H : ℕ) (hH : 0 < H)
    (hbd : C_d * bitWidth n + C_d + 1 < n ^ H) {α : Type} (dmax : Fin H → α) (env : α → Fin n) :
    (isDMaxFOM C_d H dmax).Realize env ↔
      lexRank (fun i => env (dmax i)) = C_d * bitWidth n + C_d + 1 := by
  have hn : 0 < n := by omega
  simp only [isDMaxFOM, FOMFormula.realize_ex, FOMFormula.realize_and, FOMFormula.realize_relabel,
    FOMFormula.realize_exs, realize_tupleEmbedFinL hn hH, realize_tupleMulConstL hn,
    realize_tupleAddConstL, Sum.elim_inl, Sum.elim_inr, Option.elim_none, Option.elim_some]
  constructor
  · rintro ⟨b, hb, bH, hbH, tmp, htmp, hadd⟩
    have hbval : b.val = bitWidth n := (realize_isBitWidthFOM hn2 (fun _ => b)).mp hb
    change lexRank bH = b.val at hbH
    change lexRank tmp = C_d * lexRank bH at htmp
    change lexRank (fun i => env (dmax i)) = lexRank tmp + (C_d + 1) at hadd
    rw [hadd, htmp, hbH, hbval]; omega
  · intro heq
    have hb_lt : bitWidth n < n := bitWidth_lt hn2
    let b : Fin n := ⟨bitWidth n, hb_lt⟩
    have hbH_lt : bitWidth n < n ^ H := lt_of_lt_of_le hb_lt (Nat.le_self_pow (by omega) n)
    let bH : Fin H → Fin n := lexEquiv.symm ⟨bitWidth n, hbH_lt⟩
    have hbH : lexRank bH = bitWidth n := congrArg Fin.val (lexEquiv.apply_symm_apply _)
    have htmp_lt : C_d * bitWidth n < n ^ H := by omega
    let tmp : Fin H → Fin n := lexEquiv.symm ⟨C_d * bitWidth n, htmp_lt⟩
    have htmp : lexRank tmp = C_d * bitWidth n := congrArg Fin.val (lexEquiv.apply_symm_apply _)
    refine ⟨b, (realize_isBitWidthFOM hn2 (fun _ => b)).mpr rfl, bH, hbH, tmp,
      by change lexRank tmp = C_d * lexRank bH; rw [htmp, hbH],
      by change lexRank (fun i => env (dmax i)) = lexRank tmp + (C_d + 1); rw [htmp, heq]; omega⟩

/-- Pure `IsFO` formula testing if `2 ≤ n` and `u : Fin H → α` encodes a valid address string
`ρ ∈ (Fin K)*` of length `< C_d * bitWidth n + C_d + 1`. -/
noncomputable def isShortAddrFOM {α : Type} (K C_d H : ℕ) (u : Fin H → α) :
    FOMFormula emptyLanguage α :=
  FOMFormula.and (FOMFormula.not FOMFormula.isSingleton)
    (FOMFormula.exs H (FOMFormula.exs H (FOMFormula.exs H (FOMFormula.and
      (isValidTupleAddrWithHighL K H (fun i => .inl (.inl (.inl (u i))))
        (fun i => .inl (.inl (.inr i))))
      (FOMFormula.and
        (tupleMulConstL H (bitWidth K) (fun i => .inl (.inr i)) (fun i => .inl (.inl (.inr i))))
        (FOMFormula.and
          (isDMaxFOM C_d H Sum.inr)
          (FOMFormula.tupleLt (fun i => .inl (.inr i)) Sum.inr)))))))

theorem isFO_isShortAddrFOM {α : Type} (K C_d H : ℕ) (u : Fin H → α) :
    FOMFormula.IsFO (isShortAddrFOM K C_d H u) :=
  ⟨FOMFormula.isFO_isSingleton,
    FOMFormula.isFO_exs H _ (FOMFormula.isFO_exs H _ (FOMFormula.isFO_exs H _
      ⟨isFO_isValidTupleAddrWithHighL K H _ _,
        ⟨isFO_tupleMulConstL H _ _ _,
          ⟨isFO_isDMaxFOM C_d H _, FOMFormula.isFO_tupleLt _ _⟩⟩⟩))⟩

theorem realize_isShortAddrFOM {n : ℕ} (hn : 0 < n) (K C_d H : ℕ) (hH : 0 < H)
    (hbd : 2 ≤ n → (C_d * bitWidth n + C_d + 1) * bitWidth K + 1 < n ^ H)
    {α : Type} (u : Fin H → α) (env : α → Fin n) :
    (isShortAddrFOM K C_d H u).Realize env ↔
      2 ≤ n ∧ ∃ ρ : List (Fin K), addrCode K ρ = lexRank (fun i => env (u i)) ∧
        ρ.length < C_d * bitWidth n + C_d + 1 := by
  have hbK := bitWidth_pos K
  simp only [isShortAddrFOM, FOMFormula.realize_and, FOMFormula.realize_not,
    FOMFormula.realize_isSingleton hn, FOMFormula.realize_exs, realize_isValidTupleAddrWithHighL hn,
    realize_tupleMulConstL hn, FOMFormula.realize_tupleLt, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨hne1, h, len, dmax, ⟨ρ, hcode, hh⟩, hmul, hdmax, hlt⟩
    have hn2 : 2 ≤ n := by omega
    have hdm_lt : C_d * bitWidth n + C_d + 1 < n ^ H := by
      have h1 := hbd hn2
      have h2 := Nat.le_mul_of_pos_right (C_d * bitWidth n + C_d + 1) hbK
      omega
    have hdm_eq := (realize_isDMaxFOM hn2 C_d H hH hdm_lt Sum.inr _).mp hdmax
    simp only [Sum.elim_inr] at hdm_eq
    change lexRank h = bitWidth K * lexRank len at hmul
    have hlen_eq : lexRank len = ρ.length := by
      apply Nat.eq_of_mul_eq_mul_left hbK; rw [← hmul, hh, mul_comm]
    change lexRank len < lexRank dmax at hlt
    exact ⟨hn2, ρ, hcode, by rw [← hlen_eq, ← hdm_eq]; exact hlt⟩
  · rintro ⟨hn2, ρ, hcode, hlen⟩
    have h1 := hbd hn2
    have hdm_lt : C_d * bitWidth n + C_d + 1 < n ^ H := by
      have h2 := Nat.le_mul_of_pos_right (C_d * bitWidth n + C_d + 1) hbK; omega
    have hh_lt : ρ.length * bitWidth K < n ^ H := by
      have := Nat.mul_le_mul_right (bitWidth K) (Nat.le_of_lt hlen); omega
    have hlen_lt : ρ.length < n ^ H := by omega
    let h : Fin H → Fin n := lexEquiv.symm ⟨ρ.length * bitWidth K, hh_lt⟩
    let len : Fin H → Fin n := lexEquiv.symm ⟨ρ.length, hlen_lt⟩
    let dmax : Fin H → Fin n := lexEquiv.symm ⟨C_d * bitWidth n + C_d + 1, hdm_lt⟩
    have hh : lexRank h = ρ.length * bitWidth K := congrArg Fin.val (lexEquiv.apply_symm_apply _)
    have hlr : lexRank len = ρ.length := congrArg Fin.val (lexEquiv.apply_symm_apply _)
    have hdm : lexRank dmax = C_d * bitWidth n + C_d + 1 :=
      congrArg Fin.val (lexEquiv.apply_symm_apply _)
    refine ⟨by omega, h, len, dmax, ⟨ρ, hcode, hh⟩,
      by change lexRank h = bitWidth K * lexRank len; rw [hh, hlr, mul_comm],
      (realize_isDMaxFOM hn2 C_d H hH hdm_lt Sum.inr _).mpr (by simpa using hdm),
      by change lexRank len < lexRank dmax; rw [hlr, hdm]; exact hlen⟩

/-! ### Case 1: All symbols in `Σ` have rank `0` -/

private inductive LeafTag (bTags m : ℕ) : Type where
  | boolGate (t : Fin bTags) : LeafTag bTags m
  | symConst (k : Fin m) : LeafTag bTags m
  | muxStep (k : Fin (m + 1)) : LeafTag bTags m
  deriving DecidableEq

private def leafTagEquiv (bTags m : ℕ) :
    LeafTag bTags m ≃ Fin bTags ⊕ Fin m ⊕ Fin (m + 1) where
  toFun := fun | .boolGate t => .inl t | .symConst k => .inr (.inl k) | .muxStep k => .inr (.inr k)
  invFun := fun | .inl t => .boolGate t | .inr (.inl k) => .symConst k
                | .inr (.inr k) => .muxStep k
  left_inv := fun | .boolGate _ => rfl | .symConst _ => rfl | .muxStep _ => rfl
  right_inv := fun | .inl _ => rfl | .inr (.inl _) => rfl | .inr (.inr _) => rfl

private instance (bTags m : ℕ) : Fintype (LeafTag bTags m) :=
  Fintype.ofEquiv _ (leafTagEquiv bTags m).symm

/-- Case 1 of Theorem 6.1: when every symbol in `Σ` has rank `0`, a single uniform `ℱ(𝒜)-NC¹`
circuit family evaluates every expression `t : Term σ` across all algebras `𝒜`. -/
theorem alg_eval_in_uniform_nc1_rank_zero (σ : RankedAlphabet) (f₀ : σ.Sym)
    (hall0 : ∀ f : σ.Sym, σ.rank f = 0) :
    ∃ F : UniformAlgNC1Family (tslpSignature σ) (some .term),
      ∀ (𝒜 : Algebra σ) (t : Term σ),
        let w := t.toTokens
        let hn : 0 < w.length * wordBitWidth (SortedTermToken σ.toSortedSignature) :=
          Nat.mul_pos t.toSortedTerm.toTokens_length_pos (wordBitWidth_pos _)
        (F.eval (linearFuncAlgebra 𝒜) hn
          (encodeWordBits (SortedTermToken σ.toSortedSignature) w) : 𝒜.Carrier) = t.eval 𝒜 := by
  let A := SortedTermToken σ.toSortedSignature
  let m := Fintype.card σ.Sym
  let eSym : σ.Sym ≃ Fin m := Fintype.equivFin σ.Sym
  let C_sym := bitWidth m
  let I_dec := decodeWordBitsInterp A
  let symWordFOM : σ.Sym → FOMFormula (wordLanguage Bool) (Fin C_sym) := fun f =>
    (I_dec.onFormula (FOMFormula.ex (FOMFormula.and (FOMFormula.isZero none)
      (FOMFormula.inputRel (L := wordLanguage A) (WordRel.letter (.op f)) fun _ => none)))).relabel
      (fun p : Fin 0 × Fin 1 => p.1.elim0)
  let matchFOM : FOMFormula (wordLanguage Bool) (Fin C_sym) :=
    FOMFormula.iOr fun f : σ.Sym =>
      FOMFormula.and (isColorTupleFOM m (eSym f) id) (symWordFOM f)
  let B₀ := UniformBoolNC1MultiFamily.ofFOMFormula matchFOM
  let dim := B₀.dim
  have hCdim : C_sym ≤ dim := B₀.dim_ge
  let eTag : LeafTag B₀.tags m ≃ Fin (Fintype.card (LeafTag B₀.tags m)) :=
    Fintype.equivFin (LeafTag B₀.tags m)
  let zTup : ∀ {n : ℕ}, 0 < n → Fin dim → Fin n := fun hn _ => ⟨0, hn⟩
  let colPad : ∀ {n : ℕ}, 0 < n → Fin m → Fin dim → Fin n := fun hn k =>
    padTuple (d := dim) hn (colorTuple _ hn m k)
  let mkCirc : ∀ (n : ℕ) (hn : 0 < n),
      AlgInputCircuit (tslpSignature σ)
        (Fin (Fintype.card (LeafTag B₀.tags m)) × (Fin dim → Fin n)) n := fun n hn =>
    let bC := B₀.circuit n hn
    let L0 := bC.depth + 1
    { depth := L0 + m + 1
      level := fun g => match eTag.symm g.1 with
        | .boolGate t => ⟨(bC.level (t, g.2)).val, by have := (bC.level (t, g.2)).isLt; omega⟩
        | .symConst _ => ⟨0, by omega⟩
        | .muxStep k => ⟨L0 + k.val, by have := k.isLt; omega⟩
      gateSort := fun g => match eTag.symm g.1 with
        | .boolGate _ => none
        | .symConst _ => some .term
        | .muxStep _ => some .term
      gateLabel := fun g => match eTag.symm g.1 with
        | .boolGate t => (bC.toAlgCircuit (tslpSignature σ)).gateLabel (t, g.2)
        | .symConst k => .inr (.algOp (.termOp (eSym.symm k)))
        | .muxStep _ => .inr (.mux .term)
      child := fun g p => match eTag.symm g.1 with
        | .boolGate t =>
            let c := (bC.toAlgCircuit (tslpSignature σ)).child (t, g.2) p
            (eTag (.boolGate c.1), c.2)
        | .symConst _ => (eTag (.symConst (eSym f₀)), zTup hn)
        | .muxStep k =>
            if hk : k.val = 0 then
              if p.val = 0 then (eTag (.boolGate B₀.outTag), zTup hn)
              else (eTag (.symConst (eSym f₀)), zTup hn)
            else
              let j : Fin m := ⟨k.val - 1, by have := k.isLt; omega⟩
              if p.val = 0 then
                if n = 1 then (eTag (.boolGate B₀.outTag), zTup hn)
                else (eTag (.boolGate B₀.outTag), colPad hn j)
              else if p.val = 1 then
                (eTag (.muxStep ⟨k.val - 1, by have := k.isLt; omega⟩), zTup hn)
              else (eTag (.symConst j), zTup hn)
      sort_ok := fun g => by
        dsimp only
        cases h : eTag.symm g.1 with
        | boolGate t => exact (bC.toAlgCircuit (tslpSignature σ)).sort_ok (t, g.2)
        | symConst _ => rfl
        | muxStep _ => rfl
      child_ok := fun g op hl i => by
        dsimp only at hl ⊢
        cases h : eTag.symm g.1 with
        | boolGate t =>
            rw [h] at hl
            have hok := (bC.toAlgCircuit (tslpSignature σ)).child_ok (t, g.2) op hl i
            refine ⟨?_, ?_⟩
            · simp only [Equiv.symm_apply_apply]
              exact Fin.lt_def.mpr hok.1
            · simp only [Equiv.symm_apply_apply]; exact hok.2
        | symConst k =>
            rw [h] at hl; injection hl with hop; subst hop
            have : (boolExtSignature (tslpSignature σ)).arity (.algOp (.termOp (eSym.symm k))) =
                0 := hall0 (eSym.symm k)
            exact absurd i.isLt (by omega)
        | muxStep k =>
            rw [h] at hl; injection hl with hop; subst hop
            by_cases hk : k.val = 0
            · simp only [hk, ↓reduceDIte]
              by_cases hp0 : i.val = 0
              · simp only [hp0, ↓reduceIte, Equiv.symm_apply_apply]
                exact ⟨Fin.mk_lt_mk.mpr (by
                    have := (bC.level (B₀.outTag, zTup hn)).isLt; dsimp only [L0]; omega),
                  by simp [boolExtSignature_argSort_mux, hp0]⟩
              · simp only [hp0, ↓reduceIte, Equiv.symm_apply_apply]
                exact ⟨Fin.mk_lt_mk.mpr (by dsimp only [L0]; omega),
                  by simp [boolExtSignature_argSort_mux, hp0]⟩
            · simp only [hk, ↓reduceDIte]
              by_cases hp0 : i.val = 0
              · simp only [hp0, ↓reduceIte]
                split_ifs <;>
                · simp only [Equiv.symm_apply_apply]
                  exact ⟨Fin.mk_lt_mk.mpr (lt_of_lt_of_le (Fin.isLt _) (by dsimp only [L0]; omega)),
                    by simp [boolExtSignature_argSort_mux, hp0]⟩
              · by_cases hp1 : i.val = 1
                · simp only [hp0, ↓reduceIte]
                  simp only [hp1, ↓reduceIte, Equiv.symm_apply_apply]
                  exact ⟨Fin.mk_lt_mk.mpr (by dsimp only [L0]; omega),
                    by simp [boolExtSignature_argSort_mux, hp0]⟩
                · simp only [hp0, ↓reduceIte]
                  simp only [hp1, ↓reduceIte, Equiv.symm_apply_apply]
                  exact ⟨Fin.mk_lt_mk.mpr (by dsimp only [L0]; omega),
                    by simp [boolExtSignature_argSort_mux, hp0]⟩ }
  let isColPadFOM : Fin m → FOMFormula emptyLanguage (Fin dim) := fun j =>
    FOMFormula.iAnd fun i : Fin dim =>
      if hi : i.val < C_sym then
        if j.val.testBit (C_sym - 1 - i.val) then isOneFOM i else FOMFormula.isZero i
      else FOMFormula.isZero i
  have hColPad_isFO : ∀ j, FOMFormula.IsFO (isColPadFOM j) := fun j =>
    FOMFormula.isFO_iAnd _ fun i => by
      split_ifs
      · exact isFO_isOneFOM _
      · exact FOMFormula.isFO_isZero _
      · exact FOMFormula.isFO_isZero _
  have hColPad_realize : ∀ {n : ℕ} (hn2 : 2 ≤ n) (j : Fin m) (u : Fin dim → Fin n),
      (isColPadFOM j).Realize u ↔ u = colPad (by omega) j := by
    intro n hn2 j u
    simp only [isColPadFOM, FOMFormula.realize_iAnd]
    constructor
    · intro hall; funext i
      have hi := hall i
      simp only [colPad, padTuple_apply, colorTuple_apply, C_sym] at hi ⊢
      by_cases h1 : i.val < bitWidth m
      · simp only [h1, ↓reduceDIte] at hi ⊢
        cases h2 : j.val.testBit (bitWidth m - 1 - i.val) with
        | false =>
            simp only [h2, Bool.false_eq_true, ↓reduceIte] at hi ⊢
            rw [FOMFormula.realize_isZero] at hi; exact Fin.ext hi
        | true =>
            simp only [h2, ↓reduceIte] at hi ⊢
            rw [realize_isOneFOM] at hi; exact Fin.ext (by dsimp; omega)
      · simp only [h1, ↓reduceDIte] at hi ⊢
        rw [FOMFormula.realize_isZero] at hi; exact Fin.ext hi
    · intro heq i; subst heq
      by_cases h1 : i.val < bitWidth m
      · simp only [colPad, C_sym, h1, ↓reduceDIte]
        cases h2 : j.val.testBit (bitWidth m - 1 - i.val) with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, FOMFormula.realize_isZero,
              padTuple_apply, colorTuple_apply, h1, ↓reduceDIte, h2]
        | true =>
            simp only [↓reduceIte, realize_isOneFOM, padTuple_apply, colorTuple_apply, h1,
              ↓reduceDIte, h2]
            omega
      · simp only [colPad, C_sym, h1, ↓reduceDIte, FOMFormula.realize_isZero, padTuple_apply]
  let zFOM : FOMFormula emptyLanguage (Fin dim) := tupleIsZeroFOM dim
  let F : UniformAlgNC1Family (tslpSignature σ) (some .term) :=
    { tags := Fintype.card (LeafTag B₀.tags m)
      dim := dim
      depthSlope := B₀.depthSlope
      depthConst := B₀.depthConst + m + 2
      circuit := mkCirc
      depth_le := fun n hn => by have := B₀.depth_le n hn; dsimp only [mkCirc]; omega
      outGate := fun _ hn => (eTag (.muxStep (Fin.last m)), zTup hn)
      out_sort := fun _ _ => by simp [mkCirc]
      sortFormula := fun tg s => match eTag.symm tg with
        | .boolGate _ => if s = none then .top else .bot
        | .symConst _ => if s = some .term then .top else .bot
        | .muxStep _ => if s = some .term then .top else .bot
      sort_isFO := fun tg s => by
        cases eTag.symm tg <;> dsimp only <;> split_ifs <;>
          first | exact FOMFormula.isFO_top | exact FOMFormula.isFO_bot
      sort_spec := fun n hn tg s u => by
        dsimp only [mkCirc]
        cases eTag.symm tg <;> cases s with
        | none => simp
        | some s' => cases s' <;> simp
      inputFormula := fun tg => match eTag.symm tg with
        | .boolGate t => FOMFormula.and ((B₀.kindFormula t .input).relabel Sum.inl)
            (B₀.inputFormula t)
        | .symConst _ => .bot
        | .muxStep _ => .bot
      input_isFO := fun tg => by
        cases eTag.symm tg with
        | boolGate t => exact ⟨FOMFormula.isFO_relabel _ _ (B₀.kind_isFO t .input),
            B₀.input_isFO t⟩
        | symConst _ | muxStep _ => exact FOMFormula.isFO_bot
      input_spec := fun n hn tg u i => by
        dsimp only [mkCirc]
        cases eTag.symm tg with
        | boolGate t =>
            simp only [BoolNC1Circuit.toAlgCircuit_gateLabel, FOMFormula.realize_and,
              FOMFormula.realize_relabel]
            have hcomp : ((Sum.elim u fun _ : Fin 1 => i) ∘ Sum.inl) = u := by funext j; rfl
            rw [hcomp, ← B₀.kind_spec n hn t .input u]
            cases hk : (B₀.circuit n hn).kind (t, u) with
            | input => simp only [Sum.inl.injEq, true_and]; exact B₀.input_spec n hn t u i hk
            | const _ | not | and | or => simp
        | symConst _ | muxStep _ => simp
      opFormula := fun tg op => match eTag.symm tg with
        | .boolGate t => match op with
            | .bConst b => B₀.kindFormula t (.const b)
            | .bNot => B₀.kindFormula t .not
            | .bAnd => B₀.kindFormula t .and
            | .bOr => B₀.kindFormula t .or
            | _ => .bot
        | .symConst k => if op = .algOp (.termOp (eSym.symm k)) then .top else .bot
        | .muxStep _ => if op = .mux .term then .top else .bot
      op_isFO := fun tg op => by
        cases eTag.symm tg with
        | boolGate t =>
            cases op with
            | bConst b => exact B₀.kind_isFO t (.const b)
            | bNot => exact B₀.kind_isFO t .not
            | bAnd => exact B₀.kind_isFO t .and
            | bOr => exact B₀.kind_isFO t .or
            | _ => exact FOMFormula.isFO_bot
        | symConst _ | muxStep _ =>
            dsimp only
            split_ifs <;> first | exact FOMFormula.isFO_top | exact FOMFormula.isFO_bot
      op_spec := fun n hn tg op u => by
        dsimp only [mkCirc]
        cases eTag.symm tg with
        | boolGate t =>
            simp only [BoolNC1Circuit.toAlgCircuit_gateLabel]
            cases op with
            | bConst b => rw [← B₀.kind_spec n hn t (.const b) u]
                          cases (B₀.circuit n hn).kind (t, u) <;> simp
            | bNot => rw [← B₀.kind_spec n hn t .not u]
                      cases (B₀.circuit n hn).kind (t, u) <;> simp
            | bAnd => rw [← B₀.kind_spec n hn t .and u]
                      cases (B₀.circuit n hn).kind (t, u) <;> simp
            | bOr => rw [← B₀.kind_spec n hn t .or u]
                     cases (B₀.circuit n hn).kind (t, u) <;> simp
            | algOp _ | mux _ => cases (B₀.circuit n hn).kind (t, u) <;> simp
        | symConst k =>
            by_cases h : op = .algOp (.termOp (eSym.symm k))
            · subst h; simp
            · simp [h, Ne.symm h]
        | muxStep _ =>
            by_cases h : op = .mux .term
            · subst h; simp
            · simp [h, Ne.symm h]
      childFormula := fun tg₁ tg₂ p => match eTag.symm tg₁ with
        | .boolGate t₁ => match eTag.symm tg₂ with
            | .boolGate t₂ =>
                if hp : p.val < 2 then B₀.childFormula t₁ t₂ ⟨p.val, hp⟩
                else B₀.childFormula t₁ t₂ 0
            | _ => .bot
        | .symConst _ =>
            if tg₂ = eTag (.symConst (eSym f₀)) then zFOM.relabel Sum.inr else .bot
        | .muxStep k =>
            if hk : k.val = 0 then
              if p.val = 0 then
                if tg₂ = eTag (.boolGate B₀.outTag) then zFOM.relabel Sum.inr else .bot
              else
                if tg₂ = eTag (.symConst (eSym f₀)) then zFOM.relabel Sum.inr else .bot
            else
              let j : Fin m := ⟨k.val - 1, by have := k.isLt; omega⟩
              if p.val = 0 then
                if tg₂ = eTag (.boolGate B₀.outTag) then
                  FOMFormula.or
                    (FOMFormula.and FOMFormula.isSingleton (zFOM.relabel Sum.inr))
                    (FOMFormula.and (FOMFormula.not FOMFormula.isSingleton)
                      ((isColPadFOM j).relabel Sum.inr))
                else .bot
              else if p.val = 1 then
                if tg₂ = eTag (.muxStep ⟨k.val - 1, by have := k.isLt; omega⟩) then
                  zFOM.relabel Sum.inr
                else .bot
              else
                if tg₂ = eTag (.symConst j) then zFOM.relabel Sum.inr else .bot
      child_isFO := fun tg₁ tg₂ p => by
        cases eTag.symm tg₁ with
        | boolGate t₁ =>
            cases eTag.symm tg₂ with
            | boolGate t₂ => split_ifs <;> exact B₀.child_isFO _ _ _
            | _ => exact FOMFormula.isFO_bot
        | symConst _ =>
            split_ifs <;>
              first | exact FOMFormula.isFO_relabel _ _ (isFO_tupleIsZeroFOM dim)
                    | exact FOMFormula.isFO_bot
        | muxStep k =>
            by_cases hk : k.val = 0
            · simp only [hk, ↓reduceDIte]
              split_ifs <;>
                first | exact FOMFormula.isFO_relabel _ _ (isFO_tupleIsZeroFOM dim)
                      | exact FOMFormula.isFO_bot
            · simp only [hk, ↓reduceDIte]
              split_ifs <;> first
                | exact FOMFormula.isFO_bot
                | exact FOMFormula.isFO_relabel _ _ (isFO_tupleIsZeroFOM dim)
                | exact ⟨⟨FOMFormula.isFO_isSingleton,
                      FOMFormula.isFO_relabel _ _ (isFO_tupleIsZeroFOM dim)⟩,
                    ⟨FOMFormula.isFO_isSingleton, FOMFormula.isFO_relabel _ _ (hColPad_isFO _)⟩⟩
      child_spec := fun n hn tg₁ tg₂ p u₁ u₂ => by
        have hz_iff : zFOM.Realize u₂ ↔ u₂ = zTup hn := by
          rw [realize_tupleIsZeroFOM hn dim u₂]
          refine ⟨fun h0 => funext fun i => ?_, fun h0 => by subst h0; simp [zTup, lexRank_apply]⟩
          rcases Nat.mul_eq_zero.mp ((Finset.sum_eq_zero_iff.mp
              (by rwa [lexRank_apply] at h0)) i (Finset.mem_univ i)) with h1 | h2
          · exact Fin.ext h1
          · exact absurd h2 (Nat.ne_of_gt (Nat.pow_pos hn))
        have htg_z : ∀ t0 : Fin (Fintype.card (LeafTag B₀.tags m)),
            ((t0, zTup hn) = (tg₂, u₂)) ↔
              FOMFormula.Realize
                (if tg₂ = t0 then zFOM.relabel Sum.inr else FOMFormula.bot)
                (Sum.elim u₁ u₂) := by
          intro t0; by_cases htg : tg₂ = t0
          · subst htg; simp only [↓reduceIte, Prod.mk.injEq, true_and, FOMFormula.realize_relabel]
            exact (hz_iff.trans eq_comm).symm
          · simp [htg, Ne.symm htg]
        dsimp only [mkCirc]
        cases h1 : eTag.symm tg₁ with
        | boolGate t₁ =>
            cases h2 : eTag.symm tg₂ with
            | boolGate t₂ =>
                have htg2 : tg₂ = eTag (.boolGate t₂) := by rw [← h2, Equiv.apply_symm_apply]
                simp only [BoolNC1Circuit.toAlgCircuit_child, htg2, Prod.mk.injEq,
                  EmbeddingLike.apply_eq_iff_eq, LeafTag.boolGate.injEq]
                by_cases hp : p.val < 2 <;> simp only [hp, ↓reduceDIte]
                · rw [← B₀.child_spec n hn t₁ t₂ ⟨p.val, hp⟩ u₁ u₂, Prod.mk.injEq]
                · rw [← B₀.child_spec n hn t₁ t₂ 0 u₁ u₂, Prod.mk.injEq]
            | symConst k₂ =>
                have htg2 : tg₂ = eTag (.symConst k₂) := by rw [← h2, Equiv.apply_symm_apply]
                simp [htg2]
            | muxStep k₂ =>
                have htg2 : tg₂ = eTag (.muxStep k₂) := by rw [← h2, Equiv.apply_symm_apply]
                simp [htg2]
        | symConst _ => exact htg_z _
        | muxStep k =>
            by_cases hk : k.val = 0
            · simp only [hk, ↓reduceDIte]
              by_cases hp0 : p.val = 0 <;> simp only [hp0, ↓reduceIte]
              · exact htg_z _
              · exact htg_z _
            · simp only [hk, ↓reduceDIte]
              by_cases hp0 : p.val = 0
              · simp only [hp0, ↓reduceIte]
                by_cases htg : tg₂ = eTag (.boolGate B₀.outTag)
                · subst htg
                  have hcomp : (Sum.elim u₁ u₂ ∘ Sum.inr) = u₂ := rfl
                  by_cases hn1 : n = 1
                  · simp only [hn1, ↓reduceIte, Prod.mk.injEq, true_and, FOMFormula.realize_or,
                      FOMFormula.realize_and, FOMFormula.realize_not,
                      FOMFormula.realize_isSingleton hn, FOMFormula.realize_relabel, hcomp,
                      not_true_eq_false, false_and, or_false]
                    exact (hz_iff.trans eq_comm).symm
                  · have hn2 : 2 ≤ n := by omega
                    simp only [hn1, ↓reduceIte, Prod.mk.injEq, true_and, FOMFormula.realize_or,
                      FOMFormula.realize_and, FOMFormula.realize_not,
                      FOMFormula.realize_isSingleton hn, FOMFormula.realize_relabel, hcomp,
                      not_false_eq_true, false_and, false_or]
                    exact ((hColPad_realize hn2 _ u₂).trans eq_comm).symm
                · by_cases hn1 : n = 1 <;> simp [hn1, htg, Ne.symm htg]
              · by_cases hp1 : p.val = 1
                · simp only [hp0, ↓reduceIte]
                  simp only [hp1, ↓reduceIte]
                  by_cases htg : tg₂ = eTag (.muxStep ⟨k.val - 1, by have := k.isLt; omega⟩)
                  · subst htg
                    simp only [↓reduceIte, Prod.mk.injEq, true_and, FOMFormula.realize_relabel]
                    exact (hz_iff.trans eq_comm).symm
                  · simp [htg, Ne.symm htg]
                · simp only [hp0, ↓reduceIte]
                  simp only [hp1, ↓reduceIte]
                  by_cases htg : tg₂ = eTag (.symConst ⟨k.val - 1, by have := k.isLt; omega⟩)
                  · subst htg
                    simp only [↓reduceIte, Prod.mk.injEq, true_and, FOMFormula.realize_relabel]
                    exact (hz_iff.trans eq_comm).symm
                  · simp [htg, Ne.symm htg]
      outFormula := fun tg =>
        if tg = eTag (.muxStep (Fin.last m)) then zFOM else .bot
      out_isFO := fun tg => by
        split_ifs <;> first | exact isFO_tupleIsZeroFOM dim | exact FOMFormula.isFO_bot
      out_spec := fun n hn tg u => by
        have hz_iff : zFOM.Realize u ↔ u = zTup hn := by
          rw [realize_tupleIsZeroFOM hn dim u]
          constructor
          · intro h0; funext i
            have := (Finset.sum_eq_zero_iff.mp (by rwa [lexRank_apply] at h0)) i (Finset.mem_univ i)
            rcases Nat.mul_eq_zero.mp this with h1 | h2
            · exact Fin.ext h1
            · exact absurd h2 (Nat.ne_of_gt (Nat.pow_pos hn))
          · intro h0; subst h0; simp [zTup, lexRank_apply]
        by_cases htg : tg = eTag (.muxStep (Fin.last m))
        · subst htg
          simp only [↓reduceIte, Prod.mk.injEq, true_and]
          exact (hz_iff.trans eq_comm).symm
        · simp [htg, Ne.symm htg] }
  refine ⟨F, fun 𝒜 t => ?_⟩
  cases t with
  | node f args =>
      let w := (Term.node f args).toTokens
      have hw_len : 0 < w.length := (Term.node f args).toSortedTerm.toTokens_length_pos
      have hn : 0 < w.length * wordBitWidth A := Nat.mul_pos hw_len (wordBitWidth_pos A)
      have hn2 : 2 ≤ w.length * wordBitWidth A := by
        have := two_le_wordBitWidth A; nlinarith
      let x := encodeWordBits A w
      let C := mkCirc (w.length * wordBitWidth A) hn
      have hcast_cancel : ∀ {s₁ s₂ s₃ : Option TslpSort} (h₁ : s₁ = s₂) (h₂ : s₃ = s₁)
          (v : (boolExtAlgebra (linearFuncAlgebra 𝒜)).Carrier s₃),
          SortedCircuit.castSort (boolExtAlgebra (linearFuncAlgebra 𝒜)) h₁
            (SortedCircuit.castSort (boolExtAlgebra (linearFuncAlgebra 𝒜)) h₂ v) =
          SortedCircuit.castSort (boolExtAlgebra (linearFuncAlgebra 𝒜)) (h₂.trans h₁) v := by
        rintro _ _ _ rfl rfl _; rfl
      have hcast_eq : ∀ {g₁ g₂ : Fin (Fintype.card (LeafTag B₀.tags m)) ×
            (Fin dim → Fin (w.length * wordBitWidth A))}
          {s : Option TslpSort} (hg : g₁ = g₂) (h1 : C.gateSort g₁ = s) (h2 : C.gateSort g₂ = s),
          SortedCircuit.castSort (boolExtAlgebra (linearFuncAlgebra 𝒜)) h1
            (C.evalGate (linearFuncAlgebra 𝒜) x g₁) =
          SortedCircuit.castSort (boolExtAlgebra (linearFuncAlgebra 𝒜)) h2
            (C.evalGate (linearFuncAlgebra 𝒜) x g₂) := by
        rintro _ _ _ rfl _ _; rfl
      let evalBool (t : Fin B₀.tags) (u : Fin dim → Fin (w.length * wordBitWidth A)) : Bool :=
        SortedCircuit.castSort (boolExtAlgebra (linearFuncAlgebra 𝒜))
          (by simp [C, mkCirc] : C.gateSort (eTag (.boolGate t), u) = none)
          (C.evalGate (linearFuncAlgebra 𝒜) x (eTag (.boolGate t), u))
      let evalSymConst (k : Fin m) : 𝒜.Carrier :=
        SortedCircuit.castSort (boolExtAlgebra (linearFuncAlgebra 𝒜))
          (by simp [C, mkCirc] : C.gateSort (eTag (.symConst k), zTup hn) = some .term)
          (C.evalGate (linearFuncAlgebra 𝒜) x (eTag (.symConst k), zTup hn))
      let evalMuxStep (k : Fin (m + 1)) : 𝒜.Carrier :=
        SortedCircuit.castSort (boolExtAlgebra (linearFuncAlgebra 𝒜))
          (by simp [C, mkCirc] : C.gateSort (eTag (.muxStep k), zTup hn) = some .term)
          (C.evalGate (linearFuncAlgebra 𝒜) x (eTag (.muxStep k), zTup hn))
      have hbool : ∀ (t : Fin B₀.tags) (u : Fin dim → Fin (w.length * wordBitWidth A)),
          evalBool t u = (B₀.circuit (w.length * wordBitWidth A) hn).evalGate x (t, u) := by
        let bC := B₀.circuit (w.length * wordBitWidth A) hn
        have hch_b : ∀ (t : Fin B₀.tags) (u : Fin dim → Fin (w.length * wordBitWidth A))
            (p : Fin 2), C.child (eTag (.boolGate t), u) ⟨p.val, by have := p.isLt; omega⟩ =
              (eTag (.boolGate (bC.child (t, u) p).1), (bC.child (t, u) p).2) := fun t u p => by
          have hp1 : p.val ≤ 1 := by have := p.isLt; omega
          simp [C, mkCirc, bC, BoolNC1Circuit.toAlgCircuit_child, hp1]
        have haux : ∀ (l : ℕ) (t : Fin B₀.tags) (u : Fin dim → Fin (w.length * wordBitWidth A)),
            (bC.level (t, u)).val = l → evalBool t u = bC.evalGate x (t, u) := by
          intro l; induction l using Nat.strong_induction_on with
          | ind l ih =>
              intro t u hl
              cases hk : bC.kind (t, u) with
        | input =>
            have h1 := C.evalGate_input (linearFuncAlgebra 𝒜) x (g := (eTag (.boolGate t), u))
              (i := bC.inputPos (t, u))
              (by simp [C, mkCirc, bC, BoolNC1Circuit.toAlgCircuit_gateLabel_input _ _ hk])
              (by simp [C, mkCirc])
            rw [bC.evalGate_input x hk]; dsimp only [evalBool]; rw [h1]
            exact hcast_cancel _ _ _
        | const b =>
            have h1 := C.evalGate_op (linearFuncAlgebra 𝒜) x (g := (eTag (.boolGate t), u))
              (op := .bConst b)
              (by simp [C, mkCirc, bC, BoolNC1Circuit.toAlgCircuit_gateLabel_const _ _ hk])
              (by simp [C, mkCirc, boolExtSignature_outSort_bConst])
            rw [bC.evalGate_const x hk]; dsimp only [evalBool]; rw [h1]
            exact hcast_cancel _ _ _
        | not =>
            have hlt := bC.level_lt_left (t, u) (Or.inl hk)
            have h1 := C.evalGate_op (linearFuncAlgebra 𝒜) x (g := (eTag (.boolGate t), u))
              (op := .bNot)
              (by simp [C, mkCirc, bC, BoolNC1Circuit.toAlgCircuit_gateLabel_not _ _ hk])
              (by simp [C, mkCirc, boolExtSignature_outSort_bNot])
            rw [bC.evalGate_not x hk]; dsimp only [evalBool]; rw [h1]
            exact (hcast_cancel _ _ _).trans <| congrArg (! ·) <|
              (hcast_eq (hch_b t u 0) _ _).trans <| ih _ (hl ▸ hlt) _ _ rfl
        | and =>
            have hlt0 := bC.level_lt_left (t, u) (Or.inr (Or.inl hk))
            have hlt1 := bC.level_lt_right (t, u) (Or.inl hk)
            have h1 := C.evalGate_op (linearFuncAlgebra 𝒜) x (g := (eTag (.boolGate t), u))
              (op := .bAnd)
              (by simp [C, mkCirc, bC, BoolNC1Circuit.toAlgCircuit_gateLabel_and _ _ hk])
              (by simp [C, mkCirc, boolExtSignature_outSort_bAnd])
            rw [bC.evalGate_and x hk]; dsimp only [evalBool]; rw [h1]
            exact (hcast_cancel _ _ _).trans <| congrArg₂ (· && ·)
              ((hcast_eq (hch_b t u 0) _ _).trans <| ih _ (hl ▸ hlt0) _ _ rfl)
              ((hcast_eq (hch_b t u 1) _ _).trans <| ih _ (hl ▸ hlt1) _ _ rfl)
        | or =>
            have hlt0 := bC.level_lt_left (t, u) (Or.inr (Or.inr hk))
            have hlt1 := bC.level_lt_right (t, u) (Or.inr hk)
            have h1 := C.evalGate_op (linearFuncAlgebra 𝒜) x (g := (eTag (.boolGate t), u))
              (op := .bOr)
              (by simp [C, mkCirc, bC, BoolNC1Circuit.toAlgCircuit_gateLabel_or _ _ hk])
              (by simp [C, mkCirc, boolExtSignature_outSort_bOr])
            rw [bC.evalGate_or x hk]; dsimp only [evalBool]; rw [h1]
            exact (hcast_cancel _ _ _).trans <| congrArg₂ (· || ·)
              ((hcast_eq (hch_b t u 0) _ _).trans <| ih _ (hl ▸ hlt0) _ _ rfl)
              ((hcast_eq (hch_b t u 1) _ _).trans <| ih _ (hl ▸ hlt1) _ _ rfl)
        exact fun t u => haux (bC.level (t, u)).val t u rfl
      have hsel : ∀ j : Fin m, evalBool B₀.outTag (colPad hn j) = decide (j = eSym f) := by
        intro j
        rw [hbool B₀.outTag (colPad hn j)]
        apply Bool.eq_iff_iff.mpr
        rw [decide_eq_true_iff, B₀.computes _ hn x (colorTuple _ hn m j)]
        let M := boolWordOrderedStruct hn x
        obtain ⟨hpos, hmap⟩ := decodeWordBitsInterp_map A w hw_len
        let _ : (wordLanguage Bool).Structure (Fin (w.length * wordBitWidth A)) :=
          wordStructOfFun _ x
        let _ : (wordLanguage Bool).Structure (Fin M.size) := M.input
        have hword_tok : w = [.op f] := by
          have hr0 : σ.toSortedSignature.arity f = 0 := hall0 f
          change (Term.node f args).toSortedTerm.toTokens = [.op f]
          rw [Term.toSortedTerm_node]
          exact (SortedTerm.toTokens_app (σ := σ.toSortedSignature) f _).trans
            (by simp only [hr0, ↓reduceIte])
        simp only [matchFOM, FOMFormula.realize_iOr, FOMFormula.realize_and,
          realize_isColorTupleFOM_of_ge_two hn2]
        constructor
        · rintro ⟨g, hcol, hsym⟩
          have hgj : eSym g = j := colorTuple_injective hn2 hcol.symm
          have hsym' : (let _ : (wordLanguage A).Structure (Fin (I_dec.card M)) :=
                I_dec.targetStructure M
              (FOMFormula.ex (FOMFormula.and (FOMFormula.isZero none)
                (FOMFormula.inputRel (L := wordLanguage A) (WordRel.letter (.op g))
                  fun _ => none))).Realize (n := I_dec.card M) Fin.elim0) := by
            have h1 := (I_dec.realize_onFormula M hpos
              (FOMFormula.ex (FOMFormula.and (FOMFormula.isZero none)
                (FOMFormula.inputRel (L := wordLanguage A) (WordRel.letter (.op g))
                  fun _ => none))) Fin.elim0).mp
            exact h1 (by
              have heq : (fun p : Fin 0 × Fin 1 => I_dec.unrank M (Fin.elim0 p.1) p.2) =
                  colorTuple _ hn m j ∘ fun p : Fin 0 × Fin 1 => p.1.elim0 :=
                funext fun p => p.1.elim0
              rw [heq]
              dsimp only [symWordFOM] at hsym
              rwa [FOMFormula.realize_relabel] at hsym)
          have hsz : I_dec.card M = w.length := congrArg OrderedStruct.size hmap
          obtain ⟨z, hz0, hrel⟩ := hsym'
          have hz0' : z.val = 0 := by
            let _ : (wordLanguage A).Structure (Fin (I_dec.card M)) := I_dec.targetStructure M
            exact (FOMFormula.realize_isZero (L := wordLanguage A) (n := I_dec.card M)
              (x := none) (v := fun x => Option.elim x z Fin.elim0)).mp hz0
          have hrel2 : @RelMap (wordLanguage A) (Fin w.length)
              (listWordOrderedStruct w hw_len).input 1 (WordRel.letter (.op g))
              (fun _ => Fin.cast hsz z) := by
            have h1 : ∀ {M₁ M₂ : OrderedStruct (wordLanguage A)} (he : M₁ = M₂) (p : Fin M₁.size),
                @RelMap (wordLanguage A) (Fin M₁.size) M₁.input 1 (WordRel.letter (.op g))
                  (fun _ => p) →
                @RelMap (wordLanguage A) (Fin M₂.size) M₂.input 1 (WordRel.letter (.op g))
                  (fun _ => Fin.cast (congrArg OrderedStruct.size he) p) := by
              rintro _ _ rfl _ h; exact h
            exact h1 hmap z hrel
          have hget := (Cslib.Logic.WordMSO.wordStructure.relMap_letterSymb w (.op g) _).mp hrel2
          have hfg : g = f := by
            have hz_eq : (Fin.cast hsz z : Fin w.length) = ⟨0, hw_len⟩ := Fin.ext hz0'
            have hget' : w[0]'hw_len = .op g := by rw [hz_eq] at hget; simpa using hget
            have h0 : w[0]? = some (.op g) := by rw [List.getElem?_eq_getElem hw_len, hget']
            rw [hword_tok] at h0; simp only [List.getElem?_cons_zero, Option.some.injEq] at h0
            injection h0 with hfg; exact hfg.symm
          rw [← hgj, hfg]
        · rintro rfl
          refine ⟨f, rfl, ?_⟩
          have h1 := (I_dec.realize_onFormula M hpos
            (FOMFormula.ex (FOMFormula.and (FOMFormula.isZero none)
              (FOMFormula.inputRel (L := wordLanguage A) (WordRel.letter (.op f))
                fun _ => none))) Fin.elim0).mpr
          have hcomp : (colorTuple _ hn m (eSym f) ∘ fun p : Fin 0 × Fin 1 => p.1.elim0) =
              fun p : Fin 0 × Fin 1 => I_dec.unrank M (Fin.elim0 p.1) p.2 :=
            funext fun p => p.1.elim0
          dsimp only [symWordFOM]
          rw [FOMFormula.realize_relabel, hcomp]
          apply h1
          let _ : (wordLanguage A).Structure (Fin (I_dec.card M)) := I_dec.targetStructure M
          have hsz : I_dec.card M = w.length := congrArg OrderedStruct.size hmap
          refine ⟨⟨0, hpos⟩, ?_, ?_⟩
          · exact (FOMFormula.realize_isZero (L := wordLanguage A) (n := I_dec.card M)
              (x := none) (v := fun x => Option.elim x ⟨0, hpos⟩ Fin.elim0)).mpr rfl
          have hget : @RelMap (wordLanguage A) (Fin w.length)
              (listWordOrderedStruct w hw_len).input 1 (WordRel.letter (.op f))
              (fun _ => Fin.cast hsz ⟨0, hpos⟩) := by
            refine (Cslib.Logic.WordMSO.wordStructure.relMap_letterSymb w (.op f) _).mpr ?_
            have : (Fin.cast hsz (⟨0, hpos⟩ : Fin (I_dec.card M))) = ⟨0, hw_len⟩ := Fin.ext rfl
            rw [this]; simp [hword_tok]
          have hback : ∀ {M₁ M₂ : OrderedStruct (wordLanguage A)} (he : M₁ = M₂) (p : Fin M₁.size),
              @RelMap (wordLanguage A) (Fin M₂.size) M₂.input 1 (WordRel.letter (.op f))
                (fun _ => Fin.cast (congrArg OrderedStruct.size he) p) →
              @RelMap (wordLanguage A) (Fin M₁.size) M₁.input 1 (WordRel.letter (.op f))
                (fun _ => p) := by rintro _ _ rfl _ h; exact h
          exact hback hmap ⟨0, hpos⟩ hget
      have hconst : ∀ k : Fin m, evalSymConst k = 𝒜.evalSym (eSym.symm k)
          (fun i => absurd i.isLt (by have := hall0 (eSym.symm k); omega)) := by
        intro k
        have h1 := C.evalGate_op (linearFuncAlgebra 𝒜) x (g := (eTag (.symConst k), zTup hn))
          (op := .algOp (.termOp (eSym.symm k))) (by simp [C, mkCirc])
          (by simp only [C, mkCirc, Equiv.symm_apply_apply]; rfl)
        dsimp only [evalSymConst]; rw [h1]
        refine (hcast_cancel _ _ _).trans ?_
        change 𝒜.evalSym (eSym.symm k) _ = _
        congr 1; funext i
        have hi : i.val < σ.rank (eSym.symm k) := i.isLt
        have := hall0 (eSym.symm k); omega
      have hmux : ∀ k : Fin (m + 1), (eSym f).val < k.val →
          evalMuxStep k = (Term.node f args).eval 𝒜 := by
        intro ⟨kv, hkv⟩
        induction kv with
        | zero => intro h; exact absurd h (Nat.not_lt_zero _)
        | succ kv ih =>
            intro hlt
            let opM : (boolExtSignature (tslpSignature σ)).Op := .mux .term
            have h1 := C.evalGate_op (linearFuncAlgebra 𝒜) x
              (g := (eTag (.muxStep ⟨kv + 1, hkv⟩), zTup hn)) (op := opM)
              (by simp [C, mkCirc, opM]) (by simp [C, mkCirc, boolExtSignature_outSort_mux, opM])
            have hne1 : w.length * wordBitWidth A ≠ 1 := by have := hn2; omega
            have hsel' := hsel ⟨kv, by omega⟩
            have hc0 : C.child (eTag (.muxStep ⟨kv + 1, hkv⟩), zTup hn) ⟨0, by omega⟩ =
                (eTag (.boolGate B₀.outTag), colPad hn ⟨kv, by omega⟩) := by simp [C, mkCirc, hne1]
            have hc1 : C.child (eTag (.muxStep ⟨kv + 1, hkv⟩), zTup hn) ⟨1, by omega⟩ =
                (eTag (.muxStep ⟨kv, by omega⟩), zTup hn) := by simp [C, mkCirc]
            have hc2 : C.child (eTag (.muxStep ⟨kv + 1, hkv⟩), zTup hn) ⟨2, by omega⟩ =
                (eTag (.symConst ⟨kv, by omega⟩), zTup hn) := by simp [C, mkCirc]
            dsimp only [evalMuxStep]; rw [h1]
            refine (hcast_cancel _ _ _).trans ?_
            have hcast_mux : ∀ (h : (boolExtSignature (tslpSignature σ)).outSort opM = some .term)
                (args : (i : Fin ((boolExtSignature (tslpSignature σ)).arity opM)) →
                  (boolExtAlgebra (linearFuncAlgebra 𝒜)).Carrier
                    ((boolExtSignature (tslpSignature σ)).argSort opM i)),
                SortedCircuit.castSort (boolExtAlgebra (linearFuncAlgebra 𝒜)) h
                  ((boolExtAlgebra (linearFuncAlgebra 𝒜)).evalOp opM args) =
                cond (args ⟨0, Nat.zero_lt_succ 2⟩) (args ⟨2, Nat.lt_succ_self 2⟩)
                  (args ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩) :=
              fun _ _ => rfl
            rw [hcast_mux,
              hcast_eq hc0 (by rw [hc0]; simp [C, mkCirc, boolExtSignature_argSort_mux, opM])
                (by simp [C, mkCirc, boolExtSignature_argSort_mux, opM]),
              hcast_eq hc2 (by rw [hc2]; simp [C, mkCirc, boolExtSignature_argSort_mux, opM])
                (by simp [C, mkCirc, boolExtSignature_argSort_mux, opM]),
              hcast_eq hc1 (by rw [hc1]; simp [C, mkCirc, boolExtSignature_argSort_mux, opM])
                (by simp [C, mkCirc, boolExtSignature_argSort_mux, opM])]
            change cond (evalBool B₀.outTag (colPad hn ⟨kv, by omega⟩))
              (evalSymConst ⟨kv, by omega⟩) (evalMuxStep ⟨kv, by omega⟩) = _
            rw [hsel']
            by_cases hfeq : (⟨kv, by omega⟩ : Fin m) = eSym f
            · simp only [hfeq, decide_true, Bool.cond_true, hconst]
              have hfs : eSym.symm (eSym f) = f := eSym.symm_apply_apply f
              have hev : ∀ (g : σ.Sym), g = f →
                  𝒜.evalSym g (fun i => absurd i.isLt (by have := hall0 g; omega)) =
                    (Term.node f args).eval 𝒜 := by
                intro g hg; subst hg; simp only [Term.eval_node]
                congr 1; funext i; exact absurd i.isLt (by have := hall0 g; omega)
              exact hev _ hfs
            · simp only [hfeq, decide_false, Bool.cond_false]
              refine ih (by omega) ?_
              have hne : kv ≠ (eSym f).val := fun h => hfeq (Fin.ext h)
              dsimp only at hlt ⊢; omega
      exact hmux (Fin.last m) (eSym f).isLt

/-! ### FOM root-to-node path operator oracle on interpreted TSLP trees -/

/-- FOM formula on the binary word encoding testing whether `u : Fin H → α` encodes a valid
address string `ρ ∈ (Fin K)*` from the root of the tree interpreted by `I_tree` to a node
labelled `.op op`. -/
noncomputable def wordPathHasSpecificOpFOM {σ : RankedAlphabet} {D_tree : ℕ}
    (I_tree : FOMInterp (wordLanguage Bool)
      (treeAncLanguage (max 1 (tslpSignature σ).maxRank) (CircuitLabel (tslpSignature σ))) D_tree)
    (H : ℕ) (op : TslpOp σ) :
    FOMFormula (wordLanguage Bool) (Fin H) :=
  let K := max 1 (tslpSignature σ).maxRank
  let Dp := max H D_tree
  let hHDp : H ≤ Dp := le_max_left _ _
  let hDDp : D_tree ≤ Dp := le_max_right _ _
  let ancCountBase : FOMFormula (wordLanguage Bool) (Fin D_tree ⊕ Fin D_tree) :=
    FOMFormula.countEq D_tree <|
      FOMFormula.and (I_tree.domain.relabel Sum.inr) <|
      FOMFormula.and
        ((I_tree.rel TreeAncRel.anc).relabel fun p => if p.1 = 0 then .inr p.2 else .inl p.2)
        (FOMFormula.not (tupleEqL D_tree Sum.inr Sum.inl))
  let ancCountEq {β : Type} (target cnt : Fin D_tree → β) : FOMFormula (wordLanguage Bool) β :=
    ancCountBase.relabel (Sum.elim target cnt)
  let Ty1 := ((((Fin H ⊕ Fin H) ⊕ Fin H) ⊕ Fin D_tree) ⊕ Fin D_tree) ⊕ Fin Dp
  let uVar : Fin H → Ty1 := fun i => .inl (.inl (.inl (.inl (.inl i))))
  let hVar : Fin H → Ty1 := fun i => .inl (.inl (.inl (.inl (.inr i))))
  let lenVar : Fin H → Ty1 := fun i => .inl (.inl (.inl (.inr i)))
  let wVar : Fin D_tree → Ty1 := fun i => .inl (.inl (.inr i))
  let cntWVar : Fin D_tree → Ty1 := fun i => .inl (.inr i)
  let pWVar : Fin Dp → Ty1 := Sum.inr
  let Ty2 := (((((Ty1 ⊕ Fin H) ⊕ Fin H) ⊕ Fin D_tree) ⊕ Fin D_tree) ⊕ Fin D_tree) ⊕ Fin Dp
  let lift5 : Ty1 ⊕ Fin H → Ty2 := fun x => .inl (.inl (.inl (.inl (.inl x))))
  let u' : Fin H → Ty2 := fun i => lift5 (.inl (uVar i))
  let w' : Fin D_tree → Ty2 := fun i => lift5 (.inl (wVar i))
  let j' : Fin H → Ty2 := fun i => lift5 (.inr i)
  let jb' : Fin H → Ty2 := fun i => .inl (.inl (.inl (.inl (.inr i))))
  let a' : Fin D_tree → Ty2 := fun i => .inl (.inl (.inl (.inr i)))
  let c' : Fin D_tree → Ty2 := fun i => .inl (.inl (.inr i))
  let cntA' : Fin D_tree → Ty2 := fun i => .inl (.inr i)
  let pA' : Fin Dp → Ty2 := Sum.inr
  let innerStep : FOMFormula (wordLanguage Bool) (Ty1 ⊕ Fin H) :=
    FOMFormula.exs H <| FOMFormula.exs D_tree <| FOMFormula.exs D_tree <|
      FOMFormula.exs D_tree <| FOMFormula.exs Dp <|
        FOMFormula.and (tupleMulConstL H (bitWidth K) j' jb') <|
        FOMFormula.and (I_tree.domain.relabel a') <|
        FOMFormula.and (I_tree.domain.relabel c') <|
        FOMFormula.and
          ((I_tree.rel TreeAncRel.anc).relabel fun p => if p.1 = 0 then a' p.2 else w' p.2) <|
        FOMFormula.and
          ((I_tree.rel TreeAncRel.anc).relabel fun p => if p.1 = 0 then c' p.2 else w' p.2) <|
        FOMFormula.and (ancCountEq a' cntA') <|
        FOMFormula.and (tuplePadEqL H Dp hHDp j' pA') <|
        FOMFormula.and (tuplePadEqL D_tree Dp hDDp cntA' pA') <|
        FOMFormula.iOr fun d : Fin K =>
          FOMFormula.and (tupleHasDigitAtL K H d u' jb')
            ((I_tree.rel (TreeAncRel.edge d)).relabel fun p => if p.1 = 0 then a' p.2 else c' p.2)
  FOMFormula.exs H <| FOMFormula.exs H <| FOMFormula.exs D_tree <|
    FOMFormula.exs D_tree <| FOMFormula.exs Dp <|
      FOMFormula.and (isValidTupleAddrWithHighL K H uVar hVar) <|
      FOMFormula.and (tupleMulConstL H (bitWidth K) lenVar hVar) <|
      FOMFormula.and (I_tree.domain.relabel wVar) <|
      FOMFormula.and ((I_tree.rel (TreeAncRel.label (.op op))).relabel fun p => wVar p.2) <|
      FOMFormula.and (ancCountEq wVar cntWVar) <|
      FOMFormula.and (tuplePadEqL H Dp hHDp lenVar pWVar) <|
      FOMFormula.and (tuplePadEqL D_tree Dp hDDp cntWVar pWVar) <|
      FOMFormula.alls H <| FOMFormula.imp
        (FOMFormula.tupleLt Sum.inr fun i => .inl (lenVar i)) innerStep

theorem realize_wordPathHasSpecificOpFOM {σ : RankedAlphabet} {D_tree : ℕ}
    (I_tree : FOMInterp (wordLanguage Bool)
      (treeAncLanguage (max 1 (tslpSignature σ).maxRank) (CircuitLabel (tslpSignature σ))) D_tree)
    (hI : I_tree.Admissible) (H : ℕ) (op : TslpOp σ)
    {n m : ℕ} (hn : 0 < n) (x : Fin n → Bool)
    (T : KOrderedTree (max 1 (tslpSignature σ).maxRank) (CircuitLabel (tslpSignature σ)) m)
    (hmap : I_tree.map hI (boolWordOrderedStruct hn x) = T.toAncOrderedStruct)
    (u : Fin H → Fin n) :
    ((wordPathHasSpecificOpFOM I_tree H op).Realize (inst := wordStructOfFun n x) u) ↔
      ∃ (ρ : List (Fin (max 1 (tslpSignature σ).maxRank))) (w : Fin m),
        addrCode (max 1 (tslpSignature σ).maxRank) ρ = lexRank u ∧
        T.follow T.root ρ = some w ∧ T.label w (.op op) := by
  let _ : (wordLanguage Bool).Structure (Fin n) := wordStructOfFun n x
  let _ : (wordLanguage Bool).Structure (Fin (boolWordOrderedStruct hn x).size) :=
    (boolWordOrderedStruct hn x).input
  let K := max 1 (tslpSignature σ).maxRank
  let Dp := max H D_tree
  have hbK : 0 < bitWidth K := bitWidth_pos K
  have hsz : I_tree.card (boolWordOrderedStruct hn x) = m := congrArg OrderedStruct.size hmap
  let unrk : Fin m → Fin D_tree → Fin n :=
    fun v i => I_tree.unrank (boolWordOrderedStruct hn x) (Fin.cast hsz.symm v) i
  have hunrk_dom : ∀ v : Fin m, I_tree.domain.Realize (unrk v) := fun v =>
    I_tree.realize_domain_unrank (M := boolWordOrderedStruct hn x) (Fin.cast hsz.symm v)
  have hdom_unrank : ∀ (z : Fin D_tree → Fin n), I_tree.domain.Realize z ↔
      ∃ v : Fin m, z = unrk v := by
    intro z
    constructor
    · intro hz
      obtain ⟨i, hi⟩ := I_tree.exists_unrank_eq (M := boolWordOrderedStruct hn x) hz
      refine ⟨Fin.cast hsz i, ?_⟩
      change z = I_tree.unrank (boolWordOrderedStruct hn x) (Fin.cast hsz.symm (Fin.cast hsz i))
      simp only [Fin.cast_cast, Fin.cast_eq_self]
      exact hi.symm
    · rintro ⟨v, rfl⟩; exact hunrk_dom v
  have hrel_map : ∀ {r : ℕ} (R : (treeAncLanguage K (CircuitLabel (tslpSignature σ))).Relations r)
      (vs : Fin r → Fin m),
      (I_tree.rel R).Realize (fun p : Fin r × Fin D_tree => unrk (vs p.1) p.2) ↔
        @RelMap (treeAncLanguage K _) _ T.toAncOrderedStruct.input r R vs := by
    intro r R vs
    have h1 : ∀ {M₁ M₂ : OrderedStruct (treeAncLanguage K (CircuitLabel (tslpSignature σ)))}
        (he : M₁ = M₂) (as : Fin r → Fin M₁.size),
        @RelMap (treeAncLanguage K _) _ M₁.input r R as ↔
        @RelMap (treeAncLanguage K _) _ M₂.input r R
          (fun j => Fin.cast (congrArg OrderedStruct.size he) (as j)) := by
      rintro _ _ rfl _; rfl
    have h2 := h1 hmap (fun j => Fin.cast hsz.symm (vs j))
    have hcast : (fun j => Fin.cast (congrArg OrderedStruct.size hmap) (Fin.cast hsz.symm (vs j))) =
        vs := funext fun j => Fin.ext rfl
    rw [hcast] at h2; exact h2
  have hrel_bin : ∀ (R : (treeAncLanguage K (CircuitLabel (tslpSignature σ))).Relations 2)
      (v₁ v₂ : Fin m),
      (I_tree.rel R).Realize
        (fun p : Fin 2 × Fin D_tree => if p.1 = 0 then unrk v₁ p.2 else unrk v₂ p.2) ↔
        @RelMap (treeAncLanguage K _) _ T.toAncOrderedStruct.input 2 R ![v₁, v₂] := fun R v₁ v₂ =>
    Iff.trans (iff_of_eq (congrArg _ (funext fun ⟨j, c⟩ => by fin_cases j <;> rfl)))
      (hrel_map R ![v₁, v₂])
  have hrel_anc : ∀ (v₁ v₂ : Fin m),
      (I_tree.rel (TreeAncRel.anc : (treeAncLanguage K _).Relations 2)).Realize
        (fun p : Fin 2 × Fin D_tree => if p.1 = 0 then unrk v₁ p.2 else unrk v₂ p.2) ↔
      T.Anc v₁ v₂ := hrel_bin TreeAncRel.anc
  have hrel_edge : ∀ (d : Fin K) (v₁ v₂ : Fin m),
      (I_tree.rel (TreeAncRel.edge d : (treeAncLanguage K _).Relations 2)).Realize
        (fun p : Fin 2 × Fin D_tree => if p.1 = 0 then unrk v₁ p.2 else unrk v₂ p.2) ↔
      T.succ v₁ d = some v₂ := fun d => hrel_bin (TreeAncRel.edge d)
  have hrel_lab : ∀ (v : Fin m),
      (I_tree.rel (TreeAncRel.label (CircuitLabel.op op) :
          (treeAncLanguage K _).Relations 1)).Realize
        (fun p : Fin 1 × Fin D_tree => unrk v p.2) ↔
      T.label v (.op op) := fun v =>
    Iff.trans (iff_of_eq (congrArg _ (funext fun ⟨j, c⟩ => by fin_cases j; rfl)))
      (hrel_map (TreeAncRel.label (CircuitLabel.op op)) ![v])
  let Ranc : (treeAncLanguage K (CircuitLabel (tslpSignature σ))).Relations 2 := TreeAncRel.anc
  have hcount : ∀ (v : Fin m) (cnt : Fin D_tree → Fin n),
      (FOMFormula.countEq D_tree
        (FOMFormula.and (I_tree.domain.relabel Sum.inr)
          (FOMFormula.and
            ((I_tree.rel Ranc).relabel fun p =>
              if p.1 = 0 then .inr p.2 else .inl p.2)
            (FOMFormula.not (tupleEqL D_tree Sum.inr Sum.inl))))).Realize
        (Sum.elim (unrk v) cnt) ↔ ancCount T v = lexRank cnt := by
    intro v cnt; classical
    rw [FOMFormula.realize_countEq hn]; unfold ancCount
    refine iff_of_eq (congrArg (· = lexRank cnt) ?_)
    have hmem_dom : ∀ z : Fin D_tree → Fin (boolWordOrderedStruct hn x).size,
        z ∈ Finset.univ.filter (fun z : Fin D_tree → Fin n =>
          (FOMFormula.and (I_tree.domain.relabel Sum.inr)
            (FOMFormula.and
              ((I_tree.rel Ranc).relabel fun p => if p.1 = 0 then .inr p.2 else .inl p.2)
              (FOMFormula.not (tupleEqL D_tree Sum.inr Sum.inl)))).Realize
            (Sum.elim (unrk v) z)) → I_tree.domain.Realize z := by
      intro z hz
      have h := (Finset.mem_filter.mp hz).2
      rw [FOMFormula.realize_and, FOMFormula.realize_relabel] at h
      exact h.1
    refine Finset.card_bij (fun z hz =>
        Fin.cast hsz (I_tree.rank (boolWordOrderedStruct hn x) z (hmem_dom z hz)))
      (fun z hz => ?_) (fun z₁ hz₁ z₂ hz₂ heq => ?_) (fun b hb => ?_)
    · let z' : Fin D_tree → Fin (boolWordOrderedStruct hn x).size := z
      have hz_dom' : @FOMFormula.Realize (wordLanguage Bool) (Fin D_tree)
          (boolWordOrderedStruct hn x).size (boolWordOrderedStruct hn x).input
          I_tree.domain z' := hmem_dom z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, FOMFormula.realize_and,
        FOMFormula.realize_relabel, FOMFormula.realize_not, realize_tupleEqL, Sum.elim_inl,
        Sum.elim_inr] at hz ⊢
      obtain ⟨_, hz_anc, hz_ne⟩ := hz
      set b : Fin m := Fin.cast hsz (I_tree.rank (boolWordOrderedStruct hn x) z' hz_dom')
      have hzb : z = unrk b := by
        have h1 : Fin.cast hsz.symm b = I_tree.rank (boolWordOrderedStruct hn x) z' hz_dom' :=
          Fin.ext rfl
        change z' = I_tree.unrank (boolWordOrderedStruct hn x) (Fin.cast hsz.symm b)
        rw [h1]
        exact (I_tree.unrank_rank (M := boolWordOrderedStruct hn x) (x := z') hz_dom').symm
      have hbv : T.Anc b v := (hrel_anc b v).mp (by
        have hc : (Sum.elim (unrk v) z ∘ fun p : Fin 2 × Fin D_tree =>
            if p.1 = 0 then .inr p.2 else .inl p.2) =
            fun p : Fin 2 × Fin D_tree => if p.1 = 0 then unrk b p.2 else unrk v p.2 := by
          funext ⟨j, c⟩; fin_cases j <;> simp [hzb]
        rwa [← hc])
      exact (Relation.reflTransGen_iff_eq_or_transGen.mp hbv).resolve_left
        fun heq => hz_ne (congrArg lexRank (by rw [hzb, heq]))
    · have h1 := hmem_dom z₁ hz₁; have h2 := hmem_dom z₂ hz₂
      have hr : I_tree.rank (boolWordOrderedStruct hn x) z₁ h1 =
          I_tree.rank (boolWordOrderedStruct hn x) z₂ h2 := (Fin.cast_inj hsz).mp heq
      rw [← I_tree.unrank_rank h1, ← I_tree.unrank_rank h2, hr]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      refine ⟨unrk b, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, FOMFormula.realize_and,
          FOMFormula.realize_relabel, FOMFormula.realize_not, realize_tupleEqL, Sum.elim_inl,
          Sum.elim_inr]
        refine ⟨hunrk_dom b, ?_, fun heq => ?_⟩
        · have hc : (Sum.elim (unrk v) (unrk b) ∘ fun p : Fin 2 × Fin D_tree =>
              if p.1 = 0 then .inr p.2 else .inl p.2) =
              fun p : Fin 2 × Fin D_tree => if p.1 = 0 then unrk b p.2 else unrk v p.2 := by
            funext ⟨j, c⟩; fin_cases j <;> rfl
          rw [hc]; exact (hrel_anc b v).mpr (Relation.TransGen.to_reflTransGen hb)
        · have hbv : b = v := (Fin.cast_inj hsz.symm).mp (I_tree.unrank_injective
            (M := boolWordOrderedStruct hn x) (lexEquiv.injective (Fin.ext heq)))
          exact T.properAnc_irrefl v (hbv ▸ hb)
      · have hr : I_tree.rank (boolWordOrderedStruct hn x)
            (I_tree.unrank (boolWordOrderedStruct hn x) (Fin.cast hsz.symm b))
            (hunrk_dom b) = Fin.cast hsz.symm b := I_tree.rank_unrank _
        exact Fin.ext (by
          change (I_tree.rank (boolWordOrderedStruct hn x) _ _).val = b.val; rw [hr]; rfl)
  have hrel2_rw : ∀ {α : Type}
      (R : (treeAncLanguage K (CircuitLabel (tslpSignature σ))).Relations 2)
      (env : α → Fin n) (f : Fin 2 × Fin D_tree → α) (v₁ v₂ : Fin m),
      (∀ c, env (f (0, c)) = unrk v₁ c) → (∀ c, env (f (1, c)) = unrk v₂ c) →
      ((I_tree.rel R).Realize (env ∘ f) ↔
        @RelMap (treeAncLanguage K _) _ T.toAncOrderedStruct.input 2 R ![v₁, v₂]) := by
    intro α R env f v₁ v₂ h0 h1
    have hcomp : env ∘ f = fun p : Fin 2 × Fin D_tree =>
        if p.1 = 0 then unrk v₁ p.2 else unrk v₂ p.2 := by
      funext ⟨q, r⟩; fin_cases q <;> [exact h0 r; exact h1 r]
    rw [hcomp]; exact hrel_bin R v₁ v₂
  unfold wordPathHasSpecificOpFOM
  simp only [FOMFormula.realize_exs, FOMFormula.realize_and, FOMFormula.realize_relabel,
    FOMFormula.realize_alls, FOMFormula.realize_imp, FOMFormula.realize_tupleLt,
    FOMFormula.realize_iOr, realize_isValidTupleAddrWithHighL hn, realize_tupleMulConstL hn,
    realize_tuplePadEqL hn, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨h, len, wT, cntW, pW, ⟨ρ, hcode, hh⟩, hmul, hw_dom, hw_lab, hw_cnt, hp1, hp2, hall⟩
    obtain ⟨w, rfl⟩ := (hdom_unrank wT).mp hw_dom
    refine ⟨ρ, w, hcode, ?_, (hrel_lab w).mp hw_lab⟩
    have hlen_eq : lexRank len = ρ.length := by
      apply Nat.eq_of_mul_eq_mul_left hbK
      change lexRank h = bitWidth K * lexRank len at hmul
      change lexRank h = ρ.length * bitWidth K at hh; rw [← hmul, hh, mul_comm]
    have hcnt_eq : ancCount T w = lexRank cntW := by
      refine (hcount w cntW).mp ?_
      have hc : (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim u h) len) (unrk w)) cntW) pW ∘
          Sum.elim (fun i => .inl (.inl (.inr i))) (fun i => .inl (.inr i))) =
          Sum.elim (unrk w) cntW := funext fun s => by cases s <;> rfl
      rwa [hc] at hw_cnt
    have hlen_cnt : lexRank len = lexRank cntW := by
      have h1 := congrArg lexRank hp1; have h2 := congrArg lexRank hp2
      rw [lexRank_padTupleLeft] at h1 h2; exact h1.symm.trans h2
    rw [follow_root_iff_ancCount]
    refine ⟨by omega, fun j hj => ?_⟩
    have hj_lt : j < n ^ H := lt_trans (by omega : j < lexRank len) (lexRank_lt len)
    let jT : Fin H → Fin n := lexEquiv.symm ⟨j, hj_lt⟩
    have hjT : lexRank jT = j := congrArg Fin.val (lexEquiv.apply_symm_apply _)
    obtain ⟨jb, aT, cT, cntA, pA, hmulj, ha_dom, hc_dom, haw, hcw, ha_cnt, hpa1, hpa2, d, hd_dig,
        h_edge⟩ := hall jT (by change lexRank jT < lexRank len; omega)
    obtain ⟨a, rfl⟩ := (hdom_unrank aT).mp ha_dom
    obtain ⟨c, rfl⟩ := (hdom_unrank cT).mp hc_dom
    have hjb_eq : lexRank jb = j * bitWidth K := by
      change lexRank jb = bitWidth K * lexRank jT at hmulj; rw [hmulj, hjT, mul_comm]
    have hjb_bd : lexRank jb + bitWidth K ≤ n ^ H := by
      have h1 : (j + 1) * bitWidth K ≤ ρ.length * bitWidth K := Nat.mul_le_mul_right _ hj
      rw [Nat.add_mul, one_mul] at h1
      have hlt_h : lexRank h < n ^ H := lexRank_lt h
      change lexRank h = ρ.length * bitWidth K at hh; rw [hh] at hlt_h; rw [hjb_eq]; omega
    let α11 := ((((((((((Fin H ⊕ Fin H) ⊕ Fin H) ⊕ Fin D_tree) ⊕ Fin D_tree) ⊕ Fin Dp) ⊕
      Fin H) ⊕ Fin H) ⊕ Fin D_tree) ⊕ Fin D_tree) ⊕ Fin D_tree) ⊕ Fin Dp
    let env11 : α11 → Fin n := Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim
      (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim u h) len) (unrk w)) cntW) pW) jT) jb)
      (unrk a)) (unrk c)) cntA) pA
    let fU : Fin H → α11 := fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
      (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl i))))))))))
    let fJb : Fin H → α11 := fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr i))))
    have hbits := (realize_tupleHasDigitAtL hn K H d fU fJb env11 hjb_bd).mp hd_dig
    have hd_eq : d = ρ[j]'hj := by
      apply Fin.ext; refine Nat.eq_of_testBit_eq fun b => ?_
      by_cases hb : b < bitWidth K
      · have hb1 := hbits b hb
        change (lexRank u).testBit (lexRank jb + b) = _ at hb1
        rw [hjb_eq, ← hcode, addrCode_testBit_lt (k := K) (ρ := ρ) ⟨j, hj⟩ hb] at hb1
        exact hb1.symm
      · have hle_bw : bitWidth (max 1 (tslpSignature σ).maxRank) ≤ b := by
          dsimp only [K] at hb; omega
        have h1 : d.val < 2 ^ b :=
          lt_of_lt_of_le (fin_lt_two_pow_bitWidth d) (Nat.pow_le_pow_right (by decide) hle_bw)
        have h2 : (ρ[j]'hj).val < 2 ^ b :=
          lt_of_lt_of_le (fin_lt_two_pow_bitWidth _) (Nat.pow_le_pow_right (by decide) hle_bw)
        rw [testBit_eq_false_of_lt h1, testBit_eq_false_of_lt h2]
    have ha_cnt_eq : ancCount T a = lexRank cntA := by
      refine (hcount a cntA).mp ?_
      have hc : (env11 ∘ Sum.elim (fun i => .inl (.inl (.inl (.inr i)))) (fun i => .inl (.inr i))) =
          Sum.elim (unrk a) cntA := funext fun s => by cases s <;> rfl
      rwa [hc] at ha_cnt
    have hj_cnt : lexRank jT = lexRank cntA := by
      have h1 := congrArg lexRank hpa1; have h2 := congrArg lexRank hpa2
      rw [lexRank_padTupleLeft] at h1 h2; exact h1.symm.trans h2
    refine ⟨a, c,
      (hrel2_rw TreeAncRel.anc _ _ a w (fun _ => rfl) (fun _ => rfl)).mp haw,
      (hrel2_rw TreeAncRel.anc _ _ c w (fun _ => rfl) (fun _ => rfl)).mp hcw,
      by omega, ?_⟩
    rw [← hd_eq]
    exact (hrel2_rw (TreeAncRel.edge d) _ _ a c (fun _ => rfl) (fun _ => rfl)).mp h_edge
  · rintro ⟨ρ, w, hcode, hfol, hlab⟩
    obtain ⟨hlen_w, hstep⟩ := (follow_root_iff_ancCount T ρ w).mp hfol
    have hh_lt : ρ.length * bitWidth K < n ^ H := by
      by_cases hρ : ρ = []
      · subst hρ; simp [Nat.pow_pos hn]
      · exact lt_trans Nat.lt_two_pow_self
          (lt_of_le_of_lt (addrCode_bounds hρ).1 (hcode ▸ lexRank_lt u))
    have hlen_lt : ρ.length < n ^ H := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hbK) hh_lt
    have hm_le : m ≤ n ^ D_tree := by
      rw [← hsz, ← I_tree.card_eq (boolWordOrderedStruct hn x)]
      change (I_tree.domainRanks (boolWordOrderedStruct hn x)).card ≤
        (boolWordOrderedStruct hn x).size ^ D_tree
      simpa using Finset.card_le_univ (I_tree.domainRanks (boolWordOrderedStruct hn x))
    have hcnt_lt : ancCount T w < n ^ D_tree := lt_of_lt_of_le (ancCount_lt_size T w) hm_le
    let hT : Fin H → Fin n := lexEquiv.symm ⟨ρ.length * bitWidth K, hh_lt⟩
    let lenT : Fin H → Fin n := lexEquiv.symm ⟨ρ.length, hlen_lt⟩
    let wT : Fin D_tree → Fin n := unrk w
    let cntWT : Fin D_tree → Fin n := lexEquiv.symm ⟨ancCount T w, hcnt_lt⟩
    let pWT : Fin Dp → Fin n := padTupleLeft hn H Dp (le_max_left _ _) lenT
    have hhT : lexRank hT = ρ.length * bitWidth K := congrArg Fin.val (lexEquiv.apply_symm_apply _)
    have hlenT : lexRank lenT = ρ.length := congrArg Fin.val (lexEquiv.apply_symm_apply _)
    have hcntWT : lexRank cntWT = ancCount T w := congrArg Fin.val (lexEquiv.apply_symm_apply _)
    refine ⟨hT, lenT, wT, cntWT, pWT, ⟨ρ, hcode, hhT⟩,
      by change lexRank hT = bitWidth K * lexRank lenT; rw [hhT, hlenT, mul_comm],
      hunrk_dom w, (hrel_lab w).mpr hlab, ?_, rfl, ?_, ?_⟩
    · have h1 := (hcount w cntWT).mpr hcntWT.symm
      have hc : (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim u hT) lenT) wT) cntWT) pWT ∘
          Sum.elim (fun i => .inl (.inl (.inr i))) (fun i => .inl (.inr i))) =
          Sum.elim wT cntWT := funext fun s => by cases s <;> rfl
      rwa [hc]
    · apply lexEquiv.injective; apply Fin.ext
      change lexRank pWT = lexRank (padTupleLeft hn D_tree Dp (le_max_right _ _) cntWT)
      rw [lexRank_padTupleLeft, lexRank_padTupleLeft, hlenT, hcntWT, hlen_w]
    · intro jT hj_lt
      change lexRank jT < lexRank lenT at hj_lt
      have hj : lexRank jT < ρ.length := by omega
      obtain ⟨a, c, haw, hcw, ha_cnt, hsucc⟩ := hstep (lexRank jT) hj
      have hjb_lt : lexRank jT * bitWidth K < n ^ H := by
        have : (lexRank jT + 1) * bitWidth K ≤ ρ.length * bitWidth K := Nat.mul_le_mul_right _ hj
        rw [Nat.add_mul, one_mul] at this; omega
      have ha_cnt_lt : ancCount T a < n ^ D_tree := lt_of_lt_of_le (ancCount_lt_size T a) hm_le
      let jbT : Fin H → Fin n := lexEquiv.symm ⟨lexRank jT * bitWidth K, hjb_lt⟩
      let aT : Fin D_tree → Fin n := unrk a
      let cT : Fin D_tree → Fin n := unrk c
      let cntAT : Fin D_tree → Fin n := lexEquiv.symm ⟨ancCount T a, ha_cnt_lt⟩
      let pAT : Fin Dp → Fin n := padTupleLeft hn H Dp (le_max_left _ _) jT
      have hjbT : lexRank jbT = lexRank jT * bitWidth K :=
        congrArg Fin.val (lexEquiv.apply_symm_apply _)
      have hcntAT : lexRank cntAT = ancCount T a := congrArg Fin.val (lexEquiv.apply_symm_apply _)
      have hjb_bd : lexRank jbT + bitWidth K ≤ n ^ H := by
        have : (lexRank jT + 1) * bitWidth K ≤ ρ.length * bitWidth K := Nat.mul_le_mul_right _ hj
        rw [Nat.add_mul, one_mul] at this; omega
      let α11 := ((((((((((Fin H ⊕ Fin H) ⊕ Fin H) ⊕ Fin D_tree) ⊕ Fin D_tree) ⊕ Fin Dp) ⊕
        Fin H) ⊕ Fin H) ⊕ Fin D_tree) ⊕ Fin D_tree) ⊕ Fin D_tree) ⊕ Fin Dp
      let env11 : α11 → Fin n := Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim
        (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim u hT) lenT) wT) cntWT) pWT) jT) jbT)
        aT) cT) cntAT) pAT
      refine ⟨jbT, aT, cT, cntAT, pAT,
        by change lexRank jbT = bitWidth K * lexRank jT; rw [hjbT, mul_comm],
        hunrk_dom a, hunrk_dom c,
        (hrel2_rw TreeAncRel.anc _ _ a w (fun _ => rfl) (fun _ => rfl)).mpr haw,
        (hrel2_rw TreeAncRel.anc _ _ c w (fun _ => rfl) (fun _ => rfl)).mpr hcw,
        ?_, rfl, ?_, ρ[lexRank jT]'hj, ?_, ?_⟩
      · have h1 := (hcount a cntAT).mpr hcntAT.symm
        have hc : (env11 ∘ Sum.elim (fun i => .inl (.inl (.inl (.inr i))))
            (fun i => .inl (.inr i))) =
            Sum.elim aT cntAT := funext fun s => by cases s <;> rfl
        rwa [hc]
      · apply lexEquiv.injective; apply Fin.ext
        change lexRank pAT = lexRank (padTupleLeft hn D_tree Dp (le_max_right _ _) cntAT)
        rw [lexRank_padTupleLeft, lexRank_padTupleLeft, hcntAT, ha_cnt]
      · let fU : Fin H → α11 := fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
          (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl i))))))))))
        let fJb : Fin H → α11 := fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr i))))
        refine (realize_tupleHasDigitAtL hn K H (ρ[lexRank jT]'hj) fU fJb env11 hjb_bd).mpr
          fun b hb => by
            change (lexRank u).testBit (lexRank jbT + b) = _
            rw [hjbT, ← hcode]
            exact addrCode_testBit_lt (k := K) (ρ := ρ) ⟨lexRank jT, hj⟩ hb
      · have hcomp : (env11 ∘ fun p : Fin 2 × Fin D_tree =>
            if p.1 = 0 then .inl (.inl (.inl (.inr p.2))) else .inl (.inl (.inr p.2))) =
            fun p : Fin 2 × Fin D_tree => if p.1 = 0 then unrk a p.2 else unrk c p.2 :=
          funext fun ⟨q, r⟩ => by fin_cases q <;> rfl
        rw [hcomp]; exact (hrel_edge (ρ[lexRank jT]'hj) a c).mpr hsucc

end AlgEvalNC1Helpers

end Papers.arxiv_1704_08705
