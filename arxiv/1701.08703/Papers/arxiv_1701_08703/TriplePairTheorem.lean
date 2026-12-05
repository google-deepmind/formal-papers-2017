module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manfred Droste, Werner Kuich, "Weighted
   omega-Restricted One Counter Automata", arXiv:1701.08703, https://arxiv.org/abs/1701.08703,
   DOI: https://doi.org/10.23638/LMCS-14(1:21)2018. Original paper copyright (c) 2017 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1701_08703.InfComputationBijection

import Mathlib.Data.ENat.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# The Triple-Pair Construction: Main Theorems of Section 4

This module formalizes the headline results of Section 4 (`main.tex:1046-1169`) of Manfred Droste
and Werner Kuich, *Weighted omega-Restricted One Counter Automata* (`arXiv:1701.08703`,
LMCS 14(1:21), 2018), connecting weighted `ω`-roc automata over `(𝔹 ≪ α^* ≫, 𝔹 ≪ α^ω ≫)` and
`(ℕ∞ ≪ α^* ≫, ℕ∞ ≪ α^ω ≫)` to their associated mixed context-free grammars `G_k`.

## Main definitions

- `OmegaRocAutomaton.widen`: widens an `S'`-`ω`-roc automaton along an inclusion `S' ⊆ S''`.
- `solOfOrderK`: the solution of order `k` `(σ_{x_0}, σ, τ_{z_0}, τ)` of `\eqref{sys:6}`
  (`main.tex:846-850, 922-927`).
- `finDerivCount`, `taggedInfDerivCount`, `setInfDerivCount`, `finCompCount`, `infCompCount`:
  `ℕ∞`-valued cardinalities of finite/infinite leftmost derivations and computations.
- `IsUnambiguousTagged`, `IsUnambiguousSet`, `IsUnambiguousBehavior`: unambiguity predicates for
  `G_k` and `‖𝒞‖` (`main.tex:1155-1162`).
- `counterexampleAutomaton`: explicit 1-state `{0, 1} ⟨Unit ∪ {ε}⟩`-`ω`-roc automaton witnessing
  that literal set-union `P_Z` (`main.tex:990-998`) collapses push-stay (Z2) and keep (Z4)
  productions when both are nonzero.
- `witnessAutomaton`: concrete non-degenerate 2-state, 2-letter intended-domain witness with all
  three transition kinds (`pushA`, `keepC`, `popB`) active and `DisjointPushKeep`.

## Main results

- `thm_4_1` (`\label{thm:4.1}`, `main.tex:1050-1058`): over `𝔹`, `L(G_k) = (σ_{x_0}, τ_{z_0})`
  unconditionally for literal `P_X` and literal set `P_Z`.
- `cor_4_2` (`\label{cor:4.2}`, `main.tex:1084-1093`): over `𝔹`, `L(G_k) = ‖𝒞‖`.
- `thm_4_3_finite`, `thm_4_3_tagged`, `thm_4_3_set_of_disjoint` (`main.tex:1101-1121`): over `ℕ∞`,
  exact multiplicity identity for `(σ_{x_0}, τ_{z_0})` unconditionally for finite leftmost
  derivations and tagged `P_Z`, and for literal set `P_Z` under `DisjointPushKeep 𝒞`.
- `cor_4_4_finite`, `cor_4_4_tagged`, `cor_4_4_set_of_disjoint` (`\label{cor:4.4}`,
  `main.tex:1141-1149`): exact equality of finite/infinite derivation counts and computation counts.
- `cor_4_5_tagged`, `cor_4_5_set_of_disjoint` (`main.tex:1164-1169`): unambiguity equivalence
  between `G_k` and `‖𝒞‖`.
- `counterexample_disproves_literal_set_thm_4_3`, `counterexample_disproves_literal_set_cor_4_4`,
  `counterexample_disproves_literal_set_cor_4_5`: disproofs showing the literal set-`P_Z`
  multiplicity claims require either tagged `P_Z` or `DisjointPushKeep 𝒞`.
- `witness_joint_nonvacuity`: joint non-vacuity witness on `witnessAutomaton`.
-/

public section

namespace Papers.arxiv_1701_08703

universe u w

/-! ### Widening and solution of order `k` -/

/-- Widen an `S'`-`ω`-roc automaton along an inclusion `S' ⊆ S''`. -/
def OmegaRocAutomaton.widen {S : Type w} [Semiring S] {S' S'' : Set S} {n : ℕ}
    (hsub : S' ⊆ S'') (𝒞 : OmegaRocAutomaton S S' n) : OmegaRocAutomaton S S'' n where
  hn := 𝒞.hn
  initVec := 𝒞.initVec
  trans := 𝒞.trans
  finalVec := 𝒞.finalVec
  repeatedCount := 𝒞.repeatedCount
  repeatedCount_le := 𝒞.repeatedCount_le
  init_mem i := hsub (𝒞.init_mem i)
  push_mem i j := hsub (𝒞.push_mem i j)
  keep_mem i j := hsub (𝒞.keep_mem i j)
  pop_mem i j := hsub (𝒞.pop_mem i j)
  final_mem i := hsub (𝒞.final_mem i)

/-- Widening preserves automaton behavior. -/
theorem OmegaRocAutomaton.widen_behavior {S : Type w} {V : Type*}
    [Semiring S] [AddCommMonoid V] [Module S V]
    [CompleteSemiring.{u} S] [CompleteAddCommMonoid.{u} V]
    [CompleteSemiringSemimodulePair.{u} S V]
    {S' S'' : Set S} {n : ℕ} (hsub : S' ⊆ S'') (𝒞 : OmegaRocAutomaton S S' n) :
    (𝒞.widen hsub).behavior (V := V) = 𝒞.behavior (V := V) := by
  refine Prod.ext ?_ ?_
  · rw [OmegaRocAutomaton.behavior_fst, OmegaRocAutomaton.behavior_fst]; rfl
  · rw [OmegaRocAutomaton.behavior_snd, OmegaRocAutomaton.behavior_snd]; rfl

/-- The solution of order `k` `(σ_{x_0}, σ, τ_{z_0}, τ)` of the mixed algebraic system
`\eqref{sys:6}` (`main.tex:846-850, 922-927`). -/
noncomputable def solOfOrderK {S : Type w} {α : Type u}
    [Semiring S] [CompleteSemiring.{u} S] [CompleteStarOmegaSemiring.{u} S]
    {S' : Set (FormalPowerSeries S α)} {n : ℕ}
    (𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n) :
    FormalPowerSeries S α × (Fin n → Fin n → FormalPowerSeries S α) ×
      OmegaPowerSeries S α × (Fin n → OmegaPowerSeries S α) :=
  ((𝒞.behavior (V := OmegaPowerSeries S α)).1,
   fun i j ↦ infMatStar.{u} 𝒞.trans.toBlock 1 0 i j,
   (𝒞.behavior (V := OmegaPowerSeries S α)).2,
   fun i ↦ (rocOmegaK.{u} (V := OmegaPowerSeries S α) 𝒞.trans 𝒞.repeatedCount 1) i)

/-- `solOfOrderK 𝒞` solves `\eqref{sys:6}` whenever `S' ⊆ ShortSeries S α`. -/
theorem solOfOrderK_isSolSys6 {S : Type w} {α : Type u}
    [Semiring S] [CompleteSemiring.{u} S] [CompleteStarOmegaSemiring.{u} S]
    {S' : Set (FormalPowerSeries S α)} {n : ℕ}
    (𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n) (hShort : S' ⊆ ShortSeries S α) :
    IsSolSys6 (𝒞.widen hShort)
      (solOfOrderK 𝒞).1 (solOfOrderK 𝒞).2.1 (solOfOrderK 𝒞).2.2.1 (solOfOrderK 𝒞).2.2.2 := by
  have h := (thm_3_5 (𝒞.widen hShort)).1
  have hb := OmegaRocAutomaton.widen_behavior (V := OmegaPowerSeries S α) hShort 𝒞
  have ht : (𝒞.widen hShort).trans = 𝒞.trans := rfl
  have hr : (𝒞.widen hShort).repeatedCount = 𝒞.repeatedCount := rfl
  simpa only [solOfOrderK, hb, ht, hr] using h

/-- The distinguished components `(σ_{x_0}, τ_{z_0})` of `solOfOrderK 𝒞` equal `‖𝒞‖`. -/
theorem solOfOrderK_behavior {S : Type w} {α : Type u}
    [Semiring S] [CompleteSemiring.{u} S] [CompleteStarOmegaSemiring.{u} S]
    {S' : Set (FormalPowerSeries S α)} {n : ℕ}
    (𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n) :
    ((solOfOrderK 𝒞).1, (solOfOrderK 𝒞).2.2.1) =
      𝒞.behavior (V := OmegaPowerSeries S α) := by
  exact Prod.ext rfl rfl

/-! ### Master series expansions for finite and infinite behaviors -/

section MasterExpansions

variable {S : Type w} {α : Type u}
  [Semiring S] [CompleteSemiring.{u} S] [CompleteStarOmegaSemiring.{u} S]
  {S' : Set (FormalPowerSeries S α)} {n : ℕ}

/-- Raw (unfiltered) finite computation data contributing to `(‖𝒞‖₁, w)`. -/
private structure FinRaw (n : ℕ) (α : Type u) (w : List α) : Type u where
  m₁ : Fin n
  m₂ : Fin n
  a : List α
  u : List α
  b : List α
  hcat : a ++ u ++ b = w
  len : ℕ
  heights : Fin len → ℕ
  states : Fin len → Fin n
  words : Fin (len + 1) → List α
  hwcat : (List.ofFn words).flatten = u

private def finRawWeight (𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n) {w : List α}
    (x : FinRaw n α w) : S :=
  𝒞.initVec x.m₁ x.a *
    listProdRange (fun t ↦
      if ht : t < x.len + 1 then
        𝒞.trans.toBlock (pathVertex 1 0 x.heights t) (pathVertex 1 0 x.heights (t + 1))
          (pathVertex x.m₁ x.m₂ x.states t) (pathVertex x.m₁ x.m₂ x.states (t + 1))
          (x.words ⟨t, ht⟩)
      else 1) 0 (x.len + 1) *
    𝒞.finalVec x.m₂ x.b

private def finPathEquiv (m₁ m₂ : Fin n) (len : ℕ) :
    (Fin len → Fin n) ≃
      {p : Fin (len + 1 + 1) → Fin n // p 0 = m₁ ∧ p ⟨len + 1, by omega⟩ = m₂} where
  toFun s := ⟨fun k ↦ pathVertex m₁ m₂ s k.1, pathVertex_zero m₁ m₂ s, pathVertex_end m₁ m₂ s⟩
  invFun p := fun t ↦ p.1 ⟨t.1 + 1, by omega⟩
  left_inv s := by
    funext t
    exact pathVertex_mid m₁ m₂ s t.2
  right_inv p := by
    apply Subtype.ext
    funext ⟨kv, hkv⟩
    cases kv with
    | zero => exact (pathVertex_zero m₁ m₂ _).trans p.2.1.symm
    | succ k' =>
      by_cases hlt : k' < len
      · exact pathVertex_mid m₁ m₂ _ hlt
      · have heq : k' = len := by omega
        subst heq
        exact (pathVertex_end m₁ m₂ _).trans p.2.2.symm

private theorem behavior_fst_eq_csum_finRaw
    (𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n) (w : List α) :
    (𝒞.behavior (V := OmegaPowerSeries S α)).1 w = csum.{u} (finRawWeight 𝒞 (w := w)) := by
  rw [OmegaRocAutomaton.behavior_fst, rowMulMatCol_eq_sum]
  rw [← csum_fintype.{u}, FormalPowerSeries.csum_apply]
  simp_rw [← csum_fintype.{u}, FormalPowerSeries.csum_apply]
  have hterm : ∀ m₁ m₂ : Fin n,
      (𝒞.initVec m₁ * infMatStar.{u} 𝒞.trans.toBlock 1 0 m₁ m₂ * 𝒞.finalVec m₂) w =
        csum.{u} (fun p₁ : {p : List α × List α // p.1 ++ p.2 = w} ↦
          csum.{u} (fun p₂ : {p : List α × List α // p.1 ++ p.2 = p₁.1.1} ↦
            csum.{u} (fun len : ℕ ↦
              csum.{u} (fun heights : Fin len → ℕ ↦
                csum.{u} (fun states : Fin len → Fin n ↦
                  csum.{u} (fun words : {s : Fin (len + 1) → List α //
                      (List.ofFn s).flatten = p₂.1.2} ↦
                    𝒞.initVec m₁ p₂.1.1 *
                      listProdRange (fun t ↦
                        if ht : t < len + 1 then
                          𝒞.trans.toBlock (pathVertex 1 0 heights t)
                            (pathVertex 1 0 heights (t + 1))
                            (pathVertex m₁ m₂ states t)
                            (pathVertex m₁ m₂ states (t + 1))
                            (words.1 ⟨t, ht⟩)
                        else 1) 0 (len + 1) *
                      𝒞.finalVec m₂ p₁.1.2)))))) := by
    intro m₁ m₂
    rw [FormalPowerSeries.mul_apply_eq_csum]
    refine csum_congr (fun p₁ ↦ ?_)
    rw [FormalPowerSeries.mul_apply_eq_csum, csum_mul]
    refine csum_congr (fun p₂ ↦ ?_)
    rw [infMatStar_eq_one_add_plus, infMatOne_of_ne (by omega : (1 : ℕ) ≠ 0), zero_add,
      infMatPlus_eq_csum, matrix_csum_apply, FormalPowerSeries.csum_apply, mul_csum, csum_mul]
    refine csum_congr (fun len ↦ ?_)
    rw [infMatPow_succ_eq_csum_pathWeight, matrix_csum_apply, FormalPowerSeries.csum_apply,
      mul_csum, csum_mul]
    refine csum_congr (fun heights ↦ ?_)
    rw [pathWeight_eq_listProdRange,
      matrix_listProdRange_apply _ 0 (len + 1) (Nat.zero_le _) m₁ m₂,
      ← csum_equiv.{u} (finPathEquiv m₁ m₂ len),
      FormalPowerSeries.csum_apply, mul_csum, csum_mul]
    refine csum_congr (fun states ↦ ?_)
    simp only [Nat.sub_zero]
    rw [fps_listProdRange_apply _ 0 (len + 1) (Nat.zero_le _) p₂.1.2, mul_csum, csum_mul]
    refine csum_congr (fun words ↦ ?_)
    congr 2
    simp only [Nat.sub_zero]
    refine listProdRange_congr (fun k _ hkl ↦ ?_)
    simp only [hkl, ↓reduceDIte, Nat.zero_add, finPathEquiv, Equiv.coe_fn_mk]
  simp_rw [hterm]
  let e : (Σ m₁ : Fin n, Σ m₂ : Fin n,
        Σ p₁ : {p : List α × List α // p.1 ++ p.2 = w},
        Σ p₂ : {p : List α × List α // p.1 ++ p.2 = p₁.1.1},
        Σ len : ℕ, Σ _heights : Fin len → ℕ, Σ _states : Fin len → Fin n,
        {s : Fin (len + 1) → List α // (List.ofFn s).flatten = p₂.1.2}) ≃ FinRaw n α w :=
    { toFun := fun ⟨m₁, m₂, p₁, p₂, len, heights, states, words⟩ ↦
        ⟨m₁, m₂, p₂.1.1, p₂.1.2, p₁.1.2, by rw [p₂.2, p₁.2],
          len, heights, states, words.1, words.2⟩
      invFun := fun x ↦
        ⟨x.m₁, x.m₂, ⟨(x.a ++ x.u, x.b), x.hcat⟩, ⟨(x.a, x.u), rfl⟩,
          x.len, x.heights, x.states, ⟨x.words, x.hwcat⟩⟩
      left_inv := fun ⟨m₁, m₂, ⟨⟨au, b⟩, h1⟩, ⟨⟨a, u⟩, h2⟩, len, heights, states, ⟨words, hw⟩⟩ ↦ by
        dsimp only at h1 h2 hw ⊢
        subst h2
        rfl
      right_inv := fun ⟨_, _, _, _, _, _, _, _, _, _, _⟩ ↦ rfl }
  rw [← csum_equiv.{u} e (finRawWeight 𝒞 (w := w))]
  rw [← csum_sigma.{u}]
  refine csum_congr (fun m₁ ↦ ?_)
  rw [← csum_sigma.{u}]
  refine csum_congr (fun m₂ ↦ ?_)
  rw [← csum_sigma.{u}]
  refine csum_congr (fun p₁ ↦ ?_)
  rw [← csum_sigma.{u}]
  refine csum_congr (fun p₂ ↦ ?_)
  rw [← csum_sigma.{u}]
  refine csum_congr (fun len ↦ ?_)
  rw [← csum_sigma.{u}]
  refine csum_congr (fun heights ↦ ?_)
  rw [← csum_sigma.{u}]
  rfl

/-- Raw (unfiltered) infinite computation data contributing to `(‖𝒞‖₂, w)`. -/
private structure InfRaw (n k : ℕ) (α : Type u) (w : Cslib.ωSequence α) : Type u where
  initState : Fin n
  initWord : List α
  c : ℕ → ℕ
  q : ℕ → Fin n
  hq : InfOftenLt k q
  u : ℕ → List α
  hfac : IsOmegaFactorization (seqCons initWord u) w

private noncomputable def infRawWeight (𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n)
    {w : Cslib.ωSequence α} (x : InfRaw n 𝒞.repeatedCount α w) : S :=
  𝒞.initVec x.initState x.initWord *
    CompleteSemiringSemimodulePair.infProd (S := S) (V := S) (fun t ↦
      𝒞.trans.toBlock (seqCons 1 x.c t) (x.c t)
        (seqCons x.initState x.q t) (x.q t) (x.u t))

private theorem tp_isOmegaFactorization_seqCons_iff (a₀ : List α) (u : ℕ → List α)
    (w : Cslib.ωSequence α) :
    IsOmegaFactorization (seqCons a₀ u) w ↔
      w.take a₀.length = a₀ ∧ IsOmegaFactorization u (w.drop a₀.length) := by
  have hcum : ∀ m, cumLen (seqCons a₀ u) (m + 1) = a₀.length + cumLen u m := by
    intro m
    induction m with
    | zero => simp [seqCons_zero]
    | succ m ih => rw [cumLen_succ, ih, cumLen_succ, seqCons_succ, Nat.add_assoc]
  rw [isOmegaFactorization_iff, isOmegaFactorization_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ⟨fun N ↦ ?_, fun m ↦ ?_⟩⟩
    · simpa [seqCons_zero, Cslib.ωSequence.extract_eq_take] using h2 0
    · rcases h1 (a₀.length + N) with ⟨m, hm⟩
      cases m with
      | zero =>
        have hN : N = 0 := by simp at hm; omega
        subst hN; exact ⟨0, Nat.zero_le _⟩
      | succ m' => rw [hcum m'] at hm; exact ⟨m', by omega⟩
    · rw [Cslib.ωSequence.extract_drop, ← hcum m, ← hcum (m + 1)]
      simpa [seqCons_succ] using h2 (m + 1)
  · rintro ⟨htake, h1, h2⟩
    refine ⟨fun N ↦ ?_, fun m ↦ ?_⟩
    · rcases h1 N with ⟨m, hm⟩; exact ⟨m + 1, by rw [hcum m]; omega⟩
    · cases m with
      | zero => simpa [seqCons_zero, Cslib.ωSequence.extract_eq_take] using htake
      | succ m' =>
        rw [hcum m', hcum (m' + 1), ← Cslib.ωSequence.extract_drop, seqCons_succ]
        exact h2 m'

private theorem behavior_snd_eq_csum_infRaw
    (𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n) (w : Cslib.ωSequence α) :
    (𝒞.behavior (V := OmegaPowerSeries S α)).2 w = csum.{u} (infRawWeight 𝒞 (w := w)) := by
  rw [OmegaRocAutomaton.behavior_snd, rowMulColVec_eq_sum]
  rw [← csum_fintype.{u}, OmegaPowerSeries.csum_apply]
  have hterm : ∀ i₀ : Fin n,
      (𝒞.initVec i₀ • rocOmegaK.{u} (V := OmegaPowerSeries S α) 𝒞.trans 𝒞.repeatedCount 1 i₀) w =
        csum.{u} (fun len₀ : ℕ ↦
          csum.{u} (fun c : ℕ → ℕ ↦
            csum.{u} (fun q : {q : ℕ → Fin n // InfOftenLt 𝒞.repeatedCount q} ↦
              csum.{u} (fun u : {u : ℕ → List α // IsOmegaFactorization u (w.drop len₀)} ↦
                𝒞.initVec i₀ (w.take len₀) *
                  CompleteSemiringSemimodulePair.infProd (S := S) (V := S) (fun t ↦
                    𝒞.trans.toBlock (seqCons 1 c t) (c t)
                      (seqCons i₀ q.1 t) (q.1 t) (u.1 t)))))) := by
    intro i₀
    rw [OmegaPowerSeries.smul_apply]
    refine csum_congr (fun len₀ ↦ ?_)
    rw [rocOmegaK_apply, OmegaPowerSeries.csum_apply, mul_csum]
    refine csum_congr (fun c ↦ ?_)
    rw [OmegaPowerSeries.csum_apply, mul_csum]
    refine csum_congr (fun q ↦ ?_)
    rw [OmegaPowerSeries.infProd_apply, mul_csum]
  simp_rw [hterm]
  let e : (Σ i₀ : Fin n, Σ len₀ : ℕ, Σ _c : ℕ → ℕ,
        Σ _q : {q : ℕ → Fin n // InfOftenLt 𝒞.repeatedCount q},
        {u : ℕ → List α // IsOmegaFactorization u (w.drop len₀)}) ≃
      InfRaw n 𝒞.repeatedCount α w :=
    { toFun := fun ⟨i₀, len₀, c, q, u⟩ ↦
        ⟨i₀, w.take len₀, c, q.1, q.2, u.1,
          (tp_isOmegaFactorization_seqCons_iff (w.take len₀) u.1 w).mpr
            ⟨by rw [Cslib.ωSequence.length_take], by rw [Cslib.ωSequence.length_take]; exact u.2⟩⟩
      invFun := fun x ↦
        ⟨x.initState, x.initWord.length, x.c, ⟨x.q, x.hq⟩,
          ⟨x.u, ((tp_isOmegaFactorization_seqCons_iff x.initWord x.u w).mp x.hfac).2⟩⟩
      left_inv := fun ⟨i₀, len₀, c, ⟨q, hq⟩, ⟨u, hu⟩⟩ ↦ by
        dsimp only
        have hlen : (w.take len₀).length = len₀ := Cslib.ωSequence.length_take len₀ w
        have haux : ∀ (l₁ l₂ : ℕ) (hl : l₁ = l₂)
            (h1 : IsOmegaFactorization u (w.drop l₁))
            (h2 : IsOmegaFactorization u (w.drop l₂)),
            (⟨i₀, l₁, c, ⟨q, hq⟩, ⟨u, h1⟩⟩ :
              Σ _i₀ : Fin n, Σ l : ℕ, Σ _c : ℕ → ℕ,
                Σ _q : {q : ℕ → Fin n // InfOftenLt 𝒞.repeatedCount q},
                {u : ℕ → List α // IsOmegaFactorization u (w.drop l)}) =
            ⟨i₀, l₂, c, ⟨q, hq⟩, ⟨u, h2⟩⟩ := by
          rintro l₁ _ rfl _ _; rfl
        exact haux _ _ hlen _ _
      right_inv := fun ⟨i₀, a₀, c, q, hq, u, hfac⟩ ↦ by
        dsimp only
        have htake : w.take a₀.length = a₀ :=
          ((tp_isOmegaFactorization_seqCons_iff a₀ u w).mp hfac).1
        have haux : ∀ (a' : List α) (ha : a' = a₀)
            (hf1 : IsOmegaFactorization (seqCons a' u) w)
            (hf2 : IsOmegaFactorization (seqCons a₀ u) w),
            InfRaw.mk i₀ a' c q hq u hf1 = InfRaw.mk i₀ a₀ c q hq u hf2 := by
          rintro a' rfl _ _; rfl
        exact haux _ htake _ _ }
  rw [← csum_equiv.{u} e (infRawWeight 𝒞 (w := w))]
  rw [← csum_sigma.{u}]
  refine csum_congr (fun i₀ ↦ ?_)
  rw [← csum_sigma.{u}]
  refine csum_congr (fun len₀ ↦ ?_)
  rw [← csum_sigma.{u}]
  refine csum_congr (fun c ↦ ?_)
  rw [← csum_sigma.{u}]
  rfl

private def finCompEquivFinRaw (𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n) (w : List α) :
    FiniteComputation 𝒞 w ≃
      {x : FinRaw n α w //
        𝒞.initVec x.m₁ x.a * 𝒞.finalVec x.m₂ x.b ≠ 0 ∧
        ∀ t : Fin (x.len + 1),
          𝒞.trans.toBlock (pathVertex 1 0 x.heights t.1) (pathVertex 1 0 x.heights (t.1 + 1))
            (pathVertex x.m₁ x.m₂ x.states t.1) (pathVertex x.m₁ x.m₂ x.states (t.1 + 1))
            (x.words t) ≠ 0} where
  toFun c :=
    ⟨⟨c.m₁, c.m₂, c.a, c.u, c.b, c.hcat, c.run.len, c.run.heights, c.run.states,
        c.run.words, c.run.hcat⟩,
      c.hinit, c.run.hstep⟩
  invFun x :=
    ⟨x.1.m₁, x.1.m₂, x.1.a, x.1.u, x.1.b, x.1.hcat, x.2.1,
      ⟨x.1.len, x.1.heights, x.1.states, x.1.words, x.2.2, x.1.hwcat⟩⟩
  left_inv c := by rcases c with ⟨_, _, _, _, _, _, _, ⟨_, _, _, _, _, _⟩⟩; rfl
  right_inv x := by rcases x with ⟨⟨_, _, _, _, _, _, _, _, _, _, _⟩, _, _⟩; rfl

private def infCompEquivInfRaw (𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n)
    (w : Cslib.ωSequence α) :
    InfComputation 𝒞 w ≃
      {x : InfRaw n 𝒞.repeatedCount α w //
        𝒞.initVec x.initState x.initWord ≠ 0 ∧
        ∀ t, 𝒞.trans.toBlock (seqCons 1 x.c t) (x.c t)
          (seqCons x.initState x.q t) (x.q t) (x.u t) ≠ 0} where
  toFun c := ⟨⟨c.initState, c.initWord, c.c, c.q, c.hq, c.u, c.hfac⟩, c.hinit, c.hstep⟩
  invFun x := ⟨x.1.initState, x.1.initWord, x.2.1, x.1.c, x.1.q, x.1.u, x.2.2, x.1.hq, x.1.hfac⟩
  left_inv c := by rcases c with ⟨_, _, _, _, _, _, _, _, _⟩; rfl
  right_inv x := by rcases x with ⟨⟨_, _, _, _, _, _, _⟩, _, _⟩; rfl

end MasterExpansions

/-! ### Boolean semiring: Theorem 4.1 and Corollary 4.2 -/

section BooleanTriplePair

variable {α : Type u} {n : ℕ}

private theorem listProdRange_boolSemiring_val (f : ℕ → BoolSemiring) (a b : ℕ) :
    (listProdRange f a b).val = true ↔ ∀ k, a ≤ k → k < b → (f k).val = true := by
  induction b with
  | zero =>
    rw [listProdRange_of_le f (Nat.zero_le a), BoolSemiring.one_val]
    simp
  | succ b ih =>
    by_cases hab : a ≤ b
    · rw [listProdRange_succ_right f hab, BoolSemiring.mul_val, Bool.and_eq_true, ih]
      constructor
      · rintro ⟨h1, h2⟩ k hak hkb
        by_cases hk : k = b
        · subst hk; exact h2
        · exact h1 k hak (by omega)
      · intro h
        exact ⟨fun k hak hkb ↦ h k hak (by omega), h b hab (Nat.lt_succ_self b)⟩
    · rw [listProdRange_of_le f (by omega), BoolSemiring.one_val]
      simp only [true_iff]
      intro k hak hkb; omega

/-- Over `BoolSemiring`, `(‖𝒞‖₁, w) = 1` iff `𝒞` has a finite accepting computation on `w`. -/
theorem bool_behavior_fst_iff
    {S' : Set (FormalPowerSeries BoolSemiring α)}
    (𝒞 : OmegaRocAutomaton (FormalPowerSeries BoolSemiring α) S' n) (w : List α) :
    ((𝒞.behavior (V := OmegaPowerSeries BoolSemiring α)).1 w).val = true ↔
      Nonempty (FiniteComputation 𝒞 w) := by
  rw [behavior_fst_eq_csum_finRaw, csum_boolSemiring_val]
  constructor
  · rintro ⟨x, hx⟩
    dsimp only [finRawWeight] at hx
    rw [BoolSemiring.mul_val, BoolSemiring.mul_val, Bool.and_eq_true, Bool.and_eq_true,
      listProdRange_boolSemiring_val] at hx
    rcases hx with ⟨⟨hinit, hsteps⟩, hfin⟩
    have hif : 𝒞.initVec x.m₁ x.a * 𝒞.finalVec x.m₂ x.b ≠ 0 := by
      rw [BoolSemiring.ne_zero_iff, BoolSemiring.mul_val, Bool.and_eq_true]
      exact ⟨hinit, hfin⟩
    refine ⟨(finCompEquivFinRaw 𝒞 w).symm ⟨x, hif, fun t ↦ ?_⟩⟩
    have ht := hsteps t.1 (Nat.zero_le _) t.2
    simp only [t.2, ↓reduceDIte] at ht
    exact (BoolSemiring.ne_zero_iff _).mpr ht
  · rintro ⟨c⟩
    let y := finCompEquivFinRaw 𝒞 w c
    refine ⟨y.1, ?_⟩
    dsimp only [finRawWeight]
    rw [BoolSemiring.mul_val, BoolSemiring.mul_val, Bool.and_eq_true, Bool.and_eq_true,
      listProdRange_boolSemiring_val]
    have hif := (BoolSemiring.ne_zero_iff _).mp y.2.1
    rw [BoolSemiring.mul_val, Bool.and_eq_true] at hif
    refine ⟨⟨hif.1, fun k _ hkl ↦ ?_⟩, hif.2⟩
    simp only [hkl, ↓reduceDIte]
    exact (BoolSemiring.ne_zero_iff _).mp (y.2.2 ⟨k, hkl⟩)

/-- Over `BoolSemiring`, `(‖𝒞‖₂, w) = 1` iff `𝒞` has an accepting infinite computation on `w`. -/
theorem bool_behavior_snd_iff
    {S' : Set (FormalPowerSeries BoolSemiring α)}
    (𝒞 : OmegaRocAutomaton (FormalPowerSeries BoolSemiring α) S' n) (w : Cslib.ωSequence α) :
    ((𝒞.behavior (V := OmegaPowerSeries BoolSemiring α)).2 w).val = true ↔
      Nonempty (InfComputation 𝒞 w) := by
  rw [behavior_snd_eq_csum_infRaw, csum_boolSemiring_val]
  constructor
  · rintro ⟨x, hx⟩
    dsimp only [infRawWeight] at hx
    rw [BoolSemiring.mul_val, Bool.and_eq_true, infProd_boolSemiring_val] at hx
    exact ⟨(infCompEquivInfRaw 𝒞 w).symm ⟨x, (BoolSemiring.ne_zero_iff _).mpr hx.1,
      fun t ↦ (BoolSemiring.ne_zero_iff _).mpr (hx.2 t)⟩⟩
  · rintro ⟨c⟩
    let y := infCompEquivInfRaw 𝒞 w c
    refine ⟨y.1, ?_⟩
    dsimp only [infRawWeight]
    rw [BoolSemiring.mul_val, Bool.and_eq_true, infProd_boolSemiring_val]
    exact ⟨(BoolSemiring.ne_zero_iff _).mp y.2.1,
      fun t ↦ (BoolSemiring.ne_zero_iff _).mp (y.2.2 t)⟩

/-- **Theorem 4.1** (`\label{thm:4.1}`, `main.tex:1050-1058`): over `(𝔹 ≪ α^* ≫, 𝔹 ≪ α^ω ≫)`,
the language pair `L(G_k)` of the mixed context-free grammar `G_k` associated to `\eqref{sys:6}`
equals `(σ_{x_0}, τ_{z_0})` for the solution of order `k`, under the canonical isomorphism
`𝔹 ≪ α^* ≫ × 𝔹 ≪ α^ω ≫ ≃ 2^{α^*} × 2^{α^ω}`. -/
theorem thm_4_1
    (𝒞 : OmegaRocAutomaton (FormalPowerSeries BoolSemiring α)
      (ShortSeries BoolSemiring α) n) :
    mixedCFGLanguage 𝒞 (Set.Subset.refl _) =
      (boolSeriesEquivLanguage α (solOfOrderK 𝒞).1,
       boolOmegaSeriesEquivOmegaLanguage α (solOfOrderK 𝒞).2.2.1) := by
  rw [mixedCFGLanguage_eq]
  refine Prod.ext ?_ ?_
  · ext w
    dsimp only
    rw [mem_boolSeriesEquivLanguage_iff,
      ← nonempty_startFinDeriv_iff_mem_language 𝒞 (Set.Subset.refl _) w,
      ← (finiteComputationEquivStartFinDeriv 𝒞 w).nonempty_congr,
      ← bool_behavior_fst_iff 𝒞 w]
    rfl
  · apply Cslib.ωLanguage.mem_ext
    intro w
    dsimp only
    rw [mem_boolOmegaSeriesEquivOmegaLanguage_iff, Cslib.ωLanguage.mem_def]
    change Nonempty (SetInfLeftmostDeriv 𝒞 w) ↔ ((solOfOrderK 𝒞).2.2.1 w).val = true
    rw [nonempty_setInfLeftmostDeriv_iff_tagged 𝒞 w,
      ← (infComputationEquivTaggedInfDeriv 𝒞 w).nonempty_congr,
      ← bool_behavior_snd_iff 𝒞 w]
    rfl

/-- **Corollary 4.2** (`\label{cor:4.2}`, `main.tex:1084-1093`): for any
`𝔹 ⟨α ∪ {ε}⟩`-`ω`-roc automaton `𝒞`, the language pair `L(G_k)` of the associated mixed
context-free grammar equals the behavior `‖𝒞‖`. -/
theorem cor_4_2
    (𝒞 : OmegaRocAutomaton (FormalPowerSeries BoolSemiring α)
      (ShortSeries BoolSemiring α) n) :
    mixedCFGLanguage 𝒞 (Set.Subset.refl _) =
      (boolSeriesEquivLanguage α (𝒞.behavior (V := OmegaPowerSeries BoolSemiring α)).1,
       boolOmegaSeriesEquivOmegaLanguage α
         (𝒞.behavior (V := OmegaPowerSeries BoolSemiring α)).2) :=
  thm_4_1 𝒞

end BooleanTriplePair

/-! ### Extended natural numbers `ℕ∞`: Theorem 4.3, Corollary 4.4, and Corollary 4.5 -/

section ENatMultiplicity

variable {α : Type u} {n : ℕ}

private theorem toBlock_zero_or_one
    (𝒞 : OmegaRocAutomaton (FormalPowerSeries ℕ∞ α) (ZeroOneShortSeries α) n)
    (k j : ℕ) (i₁ i₂ : Fin n) (a : List α) :
    𝒞.trans.toBlock k j i₁ i₂ a = 0 ∨ 𝒞.trans.toBlock k j i₁ i₂ a = 1 := by
  by_cases hk : k = 0
  · subst hk; simp
  · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    by_cases h1 : j = k' + 2
    · subst h1
      rw [RocMatrix.toBlock_push _ k']
      exact ZeroOneShortSeries.eq_zero_or_one (𝒞.push_mem i₁ i₂) a
    · by_cases h2 : j = k' + 1
      · subst h2
        rw [RocMatrix.toBlock_keep _ k']
        exact ZeroOneShortSeries.eq_zero_or_one (𝒞.keep_mem i₁ i₂) a
      · by_cases h3 : j = k'
        · subst h3
          rw [RocMatrix.toBlock_pop]
          exact ZeroOneShortSeries.eq_zero_or_one (𝒞.pop_mem i₁ i₂) a
        · by_cases hlt : j + 1 < k' + 1
          · rw [𝒞.trans.toBlock_eq_zero_of_lt hlt]; exact Or.inl rfl
          · have hgt : k' + 1 + 1 < j := by omega
            rw [𝒞.trans.toBlock_eq_zero_of_gt hgt]; exact Or.inl rfl

private theorem listProdRange_enat_eq_ite_of_zero_or_one (f : ℕ → ℕ∞) (a b : ℕ)
    (h01 : ∀ k, a ≤ k → k < b → f k = 0 ∨ f k = 1)
    [Decidable (∀ k, a ≤ k → k < b → f k ≠ 0)] :
    listProdRange f a b = if ∀ k, a ≤ k → k < b → f k ≠ 0 then 1 else 0 := by
  classical
  split_ifs with hall
  · have hones : ∀ k, a ≤ k → k < b → f k = 1 :=
      fun k hak hkb ↦ (h01 k hak hkb).resolve_left (hall k hak hkb)
    rw [listProdRange_congr hones, listProdRange_const, one_pow]
  · push Not at hall
    exact listProdRange_eq_zero_of_exists hall

private theorem encard_univ_eq_of_equiv {β γ : Type*} (e : β ≃ γ) :
    (Set.univ : Set β).encard = (Set.univ : Set γ).encard := by
  have himg : e '' (Set.univ : Set β) = (Set.univ : Set γ) := by
    ext y; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨e.symm y, trivial, e.apply_symm_apply y⟩⟩
  rw [← himg, e.injective.encard_image]

/-- Over `ℕ∞` with `{0, 1} ⟨α ∪ {ε}⟩` weights, `(‖𝒞‖₁, w)` equals the number (possibly `⊤`) of
distinct finite accepting computations on `w`. -/
theorem enat_behavior_fst_eq_encard
    (𝒞 : OmegaRocAutomaton (FormalPowerSeries ℕ∞ α) (ZeroOneShortSeries α) n) (w : List α) :
    (𝒞.behavior (V := OmegaPowerSeries ℕ∞ α)).1 w =
      (Set.univ : Set (FiniteComputation 𝒞 w)).encard := by
  classical
  rw [behavior_fst_eq_csum_finRaw]
  let P : FinRaw n α w → Prop := fun x ↦
    𝒞.initVec x.m₁ x.a * 𝒞.finalVec x.m₂ x.b ≠ 0 ∧
    ∀ t : Fin (x.len + 1),
      𝒞.trans.toBlock (pathVertex 1 0 x.heights t.1) (pathVertex 1 0 x.heights (t.1 + 1))
        (pathVertex x.m₁ x.m₂ x.states t.1) (pathVertex x.m₁ x.m₂ x.states (t.1 + 1))
        (x.words t) ≠ 0
  have hwt : ∀ x : FinRaw n α w, finRawWeight 𝒞 x = if P x then 1 else 0 := by
    intro x
    dsimp only [finRawWeight]
    have ha01 := ZeroOneShortSeries.eq_zero_or_one (𝒞.init_mem x.m₁) x.a
    have hb01 := ZeroOneShortSeries.eq_zero_or_one (𝒞.final_mem x.m₂) x.b
    have hprod := listProdRange_enat_eq_ite_of_zero_or_one
      (fun t ↦ if ht : t < x.len + 1 then
          𝒞.trans.toBlock (pathVertex 1 0 x.heights t) (pathVertex 1 0 x.heights (t + 1))
            (pathVertex x.m₁ x.m₂ x.states t) (pathVertex x.m₁ x.m₂ x.states (t + 1))
            (x.words ⟨t, ht⟩)
        else 1) 0 (x.len + 1) (fun k _ hkl ↦ by
        simp only [hkl, ↓reduceDIte]
        exact toBlock_zero_or_one 𝒞 _ _ _ _ _)
    rw [hprod]
    split_ifs with hall hP hP
    · have ha1 : 𝒞.initVec x.m₁ x.a = 1 :=
        ha01.resolve_left (fun h0 ↦ hP.1 (by rw [h0, zero_mul]))
      have hb1 : 𝒞.finalVec x.m₂ x.b = 1 :=
        hb01.resolve_left (fun h0 ↦ hP.1 (by rw [h0, mul_zero]))
      rw [ha1, hb1, one_mul, mul_one]
    · have hif0 : 𝒞.initVec x.m₁ x.a * 𝒞.finalVec x.m₂ x.b = 0 := by
        by_contra hne
        apply hP
        refine ⟨hne, fun t ↦ ?_⟩
        have ht := hall t.1 (Nat.zero_le _) t.2
        simp only [t.2, ↓reduceDIte] at ht
        exact ht
      rw [mul_one, hif0]
    · exfalso
      apply hall
      intro k _ hkl
      simp only [hkl, ↓reduceDIte]
      exact hP.2 ⟨k, hkl⟩
    · rw [mul_zero, zero_mul]
  rw [show finRawWeight 𝒞 = fun x ↦ if P x then 1 else 0 from funext hwt]
  rw [csum_indicator_one_enat, encard_univ_eq_of_equiv (finCompEquivFinRaw 𝒞 w)]
  have heq : (Subtype.val '' (Set.univ : Set {x : FinRaw n α w // P x})) = {x | P x} := by
    ext x; simp
  rw [← heq, Subtype.val_injective.encard_image]

/-- Over `ℕ∞` with `{0, 1} ⟨α ∪ {ε}⟩` weights, `(‖𝒞‖₂, w)` equals the number (possibly `⊤`) of
distinct accepting infinite computations on `w`. -/
theorem enat_behavior_snd_eq_encard
    (𝒞 : OmegaRocAutomaton (FormalPowerSeries ℕ∞ α) (ZeroOneShortSeries α) n)
    (w : Cslib.ωSequence α) :
    (𝒞.behavior (V := OmegaPowerSeries ℕ∞ α)).2 w =
      (Set.univ : Set (InfComputation 𝒞 w)).encard := by
  classical
  rw [behavior_snd_eq_csum_infRaw]
  let P : InfRaw n 𝒞.repeatedCount α w → Prop := fun x ↦
    𝒞.initVec x.initState x.initWord ≠ 0 ∧
    ∀ t, 𝒞.trans.toBlock (seqCons 1 x.c t) (x.c t)
      (seqCons x.initState x.q t) (x.q t) (x.u t) ≠ 0
  have hwt : ∀ x : InfRaw n 𝒞.repeatedCount α w, infRawWeight 𝒞 x = if P x then 1 else 0 := by
    intro x
    dsimp only [infRawWeight]
    have ha01 := ZeroOneShortSeries.eq_zero_or_one (𝒞.init_mem x.initState) x.initWord
    rw [infProd_enat_eq_ite_of_zero_or_one _ (fun t ↦ toBlock_zero_or_one 𝒞 _ _ _ _ _)]
    split_ifs with hall hP hP
    · have ha1 : 𝒞.initVec x.initState x.initWord = 1 := ha01.resolve_left hP.1
      rw [ha1, mul_one]
    · have ha0 : 𝒞.initVec x.initState x.initWord = 0 := by
        by_contra hne; exact hP ⟨hne, hall⟩
      rw [ha0, zero_mul]
    · exact absurd hP.2 hall
    · rw [mul_zero]
  rw [show infRawWeight 𝒞 = fun x ↦ if P x then 1 else 0 from funext hwt]
  rw [csum_indicator_one_enat, encard_univ_eq_of_equiv (infCompEquivInfRaw 𝒞 w)]
  have heq : (Subtype.val '' (Set.univ : Set {x : InfRaw n 𝒞.repeatedCount α w // P x})) =
      {x | P x} := by
    ext x; simp
  rw [← heq, Subtype.val_injective.encard_image]

/-- Number `d(w) ∈ ℕ∞` of distinct finite leftmost derivations of `w` from `x_0` in
`associatedFiniteCFG 𝒞 hShort` (`main.tex:1109-1111`). -/
noncomputable def finDerivCount {S : Type w} [Semiring S]
    {S' : Set (FormalPowerSeries S α)}
    (𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n) (hShort : S' ⊆ ShortSeries S α)
    (w : List α) : ℕ∞ :=
  (Set.univ : Set (LeftmostChain (associatedFiniteCFG 𝒞 hShort)
    [Symbol.nonterminal FiniteVar.x0] (w.map Symbol.terminal))).encard

/-- Number `c_tag(w) ∈ ℕ∞` of distinct infinite leftmost derivations of `w` from `z_0` in
**tagged** `P_Z` (`main.tex:1112-1116`). -/
noncomputable def taggedInfDerivCount {S : Type w} [Semiring S]
    {S' : Set (FormalPowerSeries S α)}
    (𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n) (w : Cslib.ωSequence α) : ℕ∞ :=
  (Set.univ : Set (TaggedInfLeftmostDeriv 𝒞 w)).encard

/-- Number `c_set(w) ∈ ℕ∞` of distinct infinite leftmost derivations of `w` from `z_0` in
**literal set** `P_Z` (`main.tex:990-998, 1112-1116`). -/
noncomputable def setInfDerivCount {S : Type w} [Semiring S]
    {S' : Set (FormalPowerSeries S α)}
    (𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n) (w : Cslib.ωSequence α) : ℕ∞ :=
  (Set.univ : Set (SetInfLeftmostDeriv 𝒞 w)).encard

/-- Number in `ℕ∞` of distinct accepting finite computations of `𝒞` on `w`
(`main.tex:1129-1136`). -/
noncomputable def finCompCount {S : Type w} [Semiring S]
    {S' : Set (FormalPowerSeries S α)}
    (𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n) (w : List α) : ℕ∞ :=
  (Set.univ : Set (FiniteComputation 𝒞 w)).encard

/-- Number in `ℕ∞` of distinct accepting infinite computations of `𝒞` on `w`
(`main.tex:1138-1139`). -/
noncomputable def infCompCount {S : Type w} [Semiring S]
    {S' : Set (FormalPowerSeries S α)}
    (𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n) (w : Cslib.ωSequence α) : ℕ∞ :=
  (Set.univ : Set (InfComputation 𝒞 w)).encard

/-- Unambiguity of `G_k` under **tagged** `P_Z` (`main.tex:1155-1159`): every finite word in
`L(G)` has a unique finite leftmost derivation and every infinite word in `L(G)` has a unique
tagged infinite leftmost derivation. -/
def IsUnambiguousTagged {S : Type w} [Semiring S]
    {S' : Set (FormalPowerSeries S α)}
    (𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n) (hShort : S' ⊆ ShortSeries S α) :
    Prop :=
  (∀ w : List α, w ∈ (associatedFiniteCFG 𝒞 hShort).language → finDerivCount 𝒞 hShort w = 1) ∧
  (∀ w : Cslib.ωSequence α, Nonempty (TaggedInfLeftmostDeriv 𝒞 w) → taggedInfDerivCount 𝒞 w = 1)

/-- Unambiguity of `G_k` under **literal set** `P_Z` (`main.tex:1155-1159`): every finite word
in `L(G)` has a unique finite leftmost derivation and every infinite word in `L(G)` has a unique
literal set-`P_Z` infinite leftmost derivation. -/
def IsUnambiguousSet {S : Type w} [Semiring S]
    {S' : Set (FormalPowerSeries S α)}
    (𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n) (hShort : S' ⊆ ShortSeries S α) :
    Prop :=
  (∀ w : List α, w ∈ (associatedFiniteCFG 𝒞 hShort).language → finDerivCount 𝒞 hShort w = 1) ∧
  (∀ w : Cslib.ωSequence α, Nonempty (SetInfLeftmostDeriv 𝒞 w) → setInfDerivCount 𝒞 w = 1)

/-- Unambiguity of a `{0, 1} ⟨α ∪ {ε}⟩`-`ω`-roc automaton `𝒞` (`main.tex:1161-1162`):
`(‖𝒞‖, w) ∈ {0, 1}` for every `w ∈ α^* ∪ α^ω`. -/
def IsUnambiguousBehavior
    (𝒞 : OmegaRocAutomaton (FormalPowerSeries ℕ∞ α) (ZeroOneShortSeries α) n) : Prop :=
  (∀ w : List α,
    (𝒞.behavior (V := OmegaPowerSeries ℕ∞ α)).1 w = 0 ∨
    (𝒞.behavior (V := OmegaPowerSeries ℕ∞ α)).1 w = 1) ∧
  (∀ w : Cslib.ωSequence α,
    (𝒞.behavior (V := OmegaPowerSeries ℕ∞ α)).2 w = 0 ∨
    (𝒞.behavior (V := OmegaPowerSeries ℕ∞ α)).2 w = 1)

/-- **Corollary 4.4 (finite part)** (`\label{cor:4.4}`, `main.tex:1141-1146`): unconditionally
for every `{0, 1} ⟨α ∪ {ε}⟩`-`ω`-roc automaton `𝒞` and `w ∈ α^*`, the number of distinct finite
leftmost derivations of `w` from `x_0` in `G_k` equals the number of distinct finite accepting
computations of `𝒞` on `w`. -/
theorem cor_4_4_finite
    (𝒞 : OmegaRocAutomaton (FormalPowerSeries ℕ∞ α) (ZeroOneShortSeries α) n) (w : List α) :
    finDerivCount 𝒞 zeroOneShortSeries_subset_shortSeries w = finCompCount 𝒞 w := by
  unfold finDerivCount finCompCount
  exact (encard_univ_eq_of_equiv
    ((finiteComputationEquivStartFinDeriv 𝒞 w).trans
      (startFinDerivEquivLeftmostChain 𝒞 zeroOneShortSeries_subset_shortSeries w))).symm

/-- **Corollary 4.4 (tagged `P_Z`)** (`\label{cor:4.4}`, `main.tex:1141-1149`): unconditionally
with tagged (disjoint-sum) `P_Z`, both finite and infinite leftmost derivation counts equal the
corresponding finite and infinite accepting computation counts. -/
theorem cor_4_4_tagged
    (𝒞 : OmegaRocAutomaton (FormalPowerSeries ℕ∞ α) (ZeroOneShortSeries α) n) :
    (∀ w : List α, finDerivCount 𝒞 zeroOneShortSeries_subset_shortSeries w = finCompCount 𝒞 w) ∧
    (∀ w : Cslib.ωSequence α, taggedInfDerivCount 𝒞 w = infCompCount 𝒞 w) := by
  refine ⟨cor_4_4_finite 𝒞, fun w ↦ ?_⟩
  unfold taggedInfDerivCount infCompCount
  exact (encard_univ_eq_of_equiv (infComputationEquivTaggedInfDeriv 𝒞 w)).symm

/-- **Corollary 4.4 (literal set `P_Z`, sharp repair)** (`\label{cor:4.4}`, `main.tex:1141-1149`):
under `DisjointPushKeep 𝒞`, both finite and literal set-`P_Z` infinite leftmost derivation counts
equal the corresponding accepting computation counts. -/
theorem cor_4_4_set_of_disjoint
    (𝒞 : OmegaRocAutomaton (FormalPowerSeries ℕ∞ α) (ZeroOneShortSeries α) n)
    (hdisj : DisjointPushKeep 𝒞) :
    (∀ w : List α, finDerivCount 𝒞 zeroOneShortSeries_subset_shortSeries w = finCompCount 𝒞 w) ∧
    (∀ w : Cslib.ωSequence α, setInfDerivCount 𝒞 w = infCompCount 𝒞 w) := by
  refine ⟨cor_4_4_finite 𝒞, fun w ↦ ?_⟩
  unfold setInfDerivCount infCompCount
  exact (encard_univ_eq_of_equiv
    ((infComputationEquivTaggedInfDeriv 𝒞 w).trans
      (taggedInfLeftmostDerivEquivSet 𝒞 hdisj w))).symm

/-- **Theorem 4.3 (finite part)** (`main.tex:1101-1121`): unconditionally for every
`{0, 1} ⟨α ∪ {ε}⟩`-`ω`-roc automaton `𝒞`, `σ_{x_0} = ∑_{w ∈ α^*} d(w) w`. -/
theorem thm_4_3_finite
    (𝒞 : OmegaRocAutomaton (FormalPowerSeries ℕ∞ α) (ZeroOneShortSeries α) n) :
    (solOfOrderK 𝒞).1 = ⟨finDerivCount 𝒞 zeroOneShortSeries_subset_shortSeries⟩ := by
  ext w
  change (𝒞.behavior (V := OmegaPowerSeries ℕ∞ α)).1 w =
    finDerivCount 𝒞 zeroOneShortSeries_subset_shortSeries w
  rw [enat_behavior_fst_eq_encard 𝒞 w, cor_4_4_finite 𝒞 w]
  rfl

/-- **Theorem 4.3 (tagged `P_Z`)** (`main.tex:1101-1121`): unconditionally with tagged
(disjoint-sum) `P_Z`, `σ_{x_0} = ∑_{w ∈ α^*} d(w) w` and `τ_{z_0} = ∑_{w ∈ α^ω} c_tag(w) w`. -/
theorem thm_4_3_tagged
    (𝒞 : OmegaRocAutomaton (FormalPowerSeries ℕ∞ α) (ZeroOneShortSeries α) n) :
    (solOfOrderK 𝒞).1 = ⟨finDerivCount 𝒞 zeroOneShortSeries_subset_shortSeries⟩ ∧
    (solOfOrderK 𝒞).2.2.1 = ⟨taggedInfDerivCount 𝒞⟩ := by
  refine ⟨thm_4_3_finite 𝒞, ?_⟩
  ext w
  change (𝒞.behavior (V := OmegaPowerSeries ℕ∞ α)).2 w = taggedInfDerivCount 𝒞 w
  rw [enat_behavior_snd_eq_encard 𝒞 w, (cor_4_4_tagged 𝒞).2 w]
  rfl

/-- **Theorem 4.3 (literal set `P_Z`, sharp repair)** (`main.tex:1101-1121`): under
`DisjointPushKeep 𝒞`, `σ_{x_0} = ∑_{w ∈ α^*} d(w) w` and `τ_{z_0} = ∑_{w ∈ α^ω} c_set(w) w`. -/
theorem thm_4_3_set_of_disjoint
    (𝒞 : OmegaRocAutomaton (FormalPowerSeries ℕ∞ α) (ZeroOneShortSeries α) n)
    (hdisj : DisjointPushKeep 𝒞) :
    (solOfOrderK 𝒞).1 = ⟨finDerivCount 𝒞 zeroOneShortSeries_subset_shortSeries⟩ ∧
    (solOfOrderK 𝒞).2.2.1 = ⟨setInfDerivCount 𝒞⟩ := by
  refine ⟨thm_4_3_finite 𝒞, ?_⟩
  ext w
  change (𝒞.behavior (V := OmegaPowerSeries ℕ∞ α)).2 w = setInfDerivCount 𝒞 w
  rw [enat_behavior_snd_eq_encard 𝒞 w, (cor_4_4_set_of_disjoint 𝒞 hdisj).2 w]
  rfl

private theorem nonempty_imp_encard_eq_one_iff (β : Type*) :
    (Nonempty β → (Set.univ : Set β).encard = 1) ↔
      ((Set.univ : Set β).encard = 0 ∨ (Set.univ : Set β).encard = 1) := by
  constructor
  · intro h
    by_cases hne : Nonempty β
    · exact Or.inr (h hne)
    · left
      have hempty : (Set.univ : Set β) = ∅ := Set.eq_empty_of_forall_notMem (fun x _ ↦ hne ⟨x⟩)
      rw [hempty, Set.encard_empty]
  · rintro (h0 | h1) ⟨x⟩
    · exfalso
      have hempty : (Set.univ : Set β) = ∅ := Set.encard_eq_zero.mp h0
      have hx : x ∈ (∅ : Set β) := hempty ▸ Set.mem_univ x
      exact hx
    · exact h1

/-- **Corollary 4.5 (tagged `P_Z`)** (`main.tex:1164-1169`): unconditionally with tagged
(disjoint-sum) `P_Z`, `G_k` is unambiguous iff `‖𝒞‖` is unambiguous. -/
theorem cor_4_5_tagged
    (𝒞 : OmegaRocAutomaton (FormalPowerSeries ℕ∞ α) (ZeroOneShortSeries α) n) :
    IsUnambiguousTagged 𝒞 zeroOneShortSeries_subset_shortSeries ↔ IsUnambiguousBehavior 𝒞 := by
  unfold IsUnambiguousTagged IsUnambiguousBehavior
  have h1 : ∀ w : List α,
      (w ∈ (associatedFiniteCFG 𝒞 zeroOneShortSeries_subset_shortSeries).language →
        finDerivCount 𝒞 zeroOneShortSeries_subset_shortSeries w = 1) ↔
      ((𝒞.behavior (V := OmegaPowerSeries ℕ∞ α)).1 w = 0 ∨
        (𝒞.behavior (V := OmegaPowerSeries ℕ∞ α)).1 w = 1) := by
    intro w
    rw [← nonempty_leftmostChain_iff_mem_language, enat_behavior_fst_eq_encard 𝒞 w]
    change (_ → finDerivCount 𝒞 zeroOneShortSeries_subset_shortSeries w = 1) ↔
      (finCompCount 𝒞 w = 0 ∨ finCompCount 𝒞 w = 1)
    rw [← cor_4_4_finite 𝒞 w]
    exact nonempty_imp_encard_eq_one_iff _
  have h2 : ∀ w : Cslib.ωSequence α,
      (Nonempty (TaggedInfLeftmostDeriv 𝒞 w) → taggedInfDerivCount 𝒞 w = 1) ↔
      ((𝒞.behavior (V := OmegaPowerSeries ℕ∞ α)).2 w = 0 ∨
        (𝒞.behavior (V := OmegaPowerSeries ℕ∞ α)).2 w = 1) := by
    intro w
    rw [enat_behavior_snd_eq_encard 𝒞 w]
    change (_ → taggedInfDerivCount 𝒞 w = 1) ↔ (infCompCount 𝒞 w = 0 ∨ infCompCount 𝒞 w = 1)
    rw [← (cor_4_4_tagged 𝒞).2 w]
    exact nonempty_imp_encard_eq_one_iff _
  exact and_congr (forall_congr' h1) (forall_congr' h2)

/-- **Corollary 4.5 (literal set `P_Z`, sharp repair)** (`main.tex:1164-1169`): under
`DisjointPushKeep 𝒞`, literal set-`P_Z` `G_k` is unambiguous iff `‖𝒞‖` is unambiguous. -/
theorem cor_4_5_set_of_disjoint
    (𝒞 : OmegaRocAutomaton (FormalPowerSeries ℕ∞ α) (ZeroOneShortSeries α) n)
    (hdisj : DisjointPushKeep 𝒞) :
    IsUnambiguousSet 𝒞 zeroOneShortSeries_subset_shortSeries ↔ IsUnambiguousBehavior 𝒞 := by
  unfold IsUnambiguousSet IsUnambiguousBehavior
  have h1 : ∀ w : List α,
      (w ∈ (associatedFiniteCFG 𝒞 zeroOneShortSeries_subset_shortSeries).language →
        finDerivCount 𝒞 zeroOneShortSeries_subset_shortSeries w = 1) ↔
      ((𝒞.behavior (V := OmegaPowerSeries ℕ∞ α)).1 w = 0 ∨
        (𝒞.behavior (V := OmegaPowerSeries ℕ∞ α)).1 w = 1) := by
    intro w
    rw [← nonempty_leftmostChain_iff_mem_language, enat_behavior_fst_eq_encard 𝒞 w]
    change (_ → finDerivCount 𝒞 zeroOneShortSeries_subset_shortSeries w = 1) ↔
      (finCompCount 𝒞 w = 0 ∨ finCompCount 𝒞 w = 1)
    rw [← cor_4_4_finite 𝒞 w]
    exact nonempty_imp_encard_eq_one_iff _
  have h2 : ∀ w : Cslib.ωSequence α,
      (Nonempty (SetInfLeftmostDeriv 𝒞 w) → setInfDerivCount 𝒞 w = 1) ↔
      ((𝒞.behavior (V := OmegaPowerSeries ℕ∞ α)).2 w = 0 ∨
        (𝒞.behavior (V := OmegaPowerSeries ℕ∞ α)).2 w = 1) := by
    intro w
    rw [enat_behavior_snd_eq_encard 𝒞 w]
    change (_ → setInfDerivCount 𝒞 w = 1) ↔ (infCompCount 𝒞 w = 0 ∨ infCompCount 𝒞 w = 1)
    rw [← (cor_4_4_set_of_disjoint 𝒞 hdisj).2 w]
    exact nonempty_imp_encard_eq_one_iff _
  exact and_congr (forall_congr' h1) (forall_congr' h2)

end ENatMultiplicity

/-! ### Explicit 1-state counterexample to literal set-`P_Z` multiplicity (Theorem 4.3,
Corollaries 4.4–4.5) -/

section LiteralSetCounterexample

/-- Point-mass formal power series `1 · u` in `ℕ∞ ≪ α^* ≫`. -/
noncomputable def deltaSeries {α : Type u} (u : List α) : FormalPowerSeries ℕ∞ α :=
  ⟨fun w ↦ @ite _ (w = u) (Classical.propDecidable _) 1 0⟩

@[simp]
theorem deltaSeries_apply {α : Type u} (u w : List α) [Decidable (w = u)] :
    deltaSeries u w = if w = u then 1 else 0 := by
  unfold deltaSeries
  rw [FormalPowerSeries.mk_apply]
  split_ifs <;> rfl

/-- `deltaSeries u ∈ ZeroOneShortSeries α` whenever `u.length ≤ 1`. -/
theorem deltaSeries_mem_zeroOneShortSeries {α : Type u} {u : List α} (hu : u.length ≤ 1) :
    deltaSeries u ∈ ZeroOneShortSeries α := by
  classical
  rw [mem_zeroOneShortSeries_iff, mem_shortSeries_iff]
  refine ⟨⟨(Set.finite_singleton u).subset (fun w hw ↦ ?_), fun w hw ↦ ?_⟩, fun w ↦ ?_⟩
  · simp only [Function.mem_support, deltaSeries_apply] at hw
    by_contra hne
    rw [Set.mem_singleton_iff] at hne
    exact hw (by simp [hne])
  · simp only [deltaSeries_apply] at hw
    by_cases hwu : w = u
    · subst hwu; exact hu
    · simp [hwu] at hw
  · simp only [deltaSeries_apply]
    split_ifs <;> simp

/-- Explicit 1-state `{0, 1} ⟨Unit ∪ {ε}⟩`-`ω`-roc automaton (`n = 1`, `k = 1`) with
`I_0 = 1`, `P_0 = 0`, `pushA 0 0 = keepC 0 0 = 1 · [()]`, `popB 0 0 = 0`, demonstrating that
literal set-`P_Z` (`main.tex:990-998`) collapses push-stay (Z2) and keep (Z4) productions. -/
noncomputable def counterexampleAutomaton :
    OmegaRocAutomaton (FormalPowerSeries ℕ∞ Unit) (ZeroOneShortSeries Unit) 1 where
  hn := le_refl 1
  initVec _ := 1
  trans :=
    { pushA := fun _ _ ↦ deltaSeries [()]
      keepC := fun _ _ ↦ deltaSeries [()]
      popB := fun _ _ ↦ 0 }
  finalVec _ := 0
  repeatedCount := 1
  repeatedCount_le := le_refl 1
  init_mem _ := one_mem_zeroOneShortSeries
  push_mem _ _ := deltaSeries_mem_zeroOneShortSeries (le_refl 1)
  keep_mem _ _ := deltaSeries_mem_zeroOneShortSeries (le_refl 1)
  pop_mem _ _ := zero_mem_zeroOneShortSeries
  final_mem _ := zero_mem_zeroOneShortSeries

private theorem counterexample_tripleDeriv_isEmpty (i j : Fin 1) (u : List Unit) :
    IsEmpty (TripleDeriv counterexampleAutomaton i j u) :=
  ⟨fun d ↦ by
    induction d with
    | pop a hpop =>
      exact hpop rfl
    | keep _ _ _ _ ih => exact ih
    | push _ _ _ _ _ _ ih₁ _ => exact ih₁⟩

private theorem counterexample_isOmegaFactorization_const :
    IsOmegaFactorization (seqCons ([] : List Unit) (fun _ ↦ [()]))
      (Cslib.ωSequence.const ()) := by
  have hcum : ∀ m : ℕ, cumLen (seqCons ([] : List Unit) (fun _ ↦ [()])) (m + 1) = m := by
    intro m
    induction m with
    | zero => simp [seqCons_zero]
    | succ m ih => rw [cumLen_succ, ih, seqCons_succ]; rfl
  rw [isOmegaFactorization_iff]
  refine ⟨fun N ↦ ⟨N + 1, by rw [hcum N]⟩, fun m ↦ ?_⟩
  cases m with
  | zero =>
    simp [seqCons_zero]
  | succ m' =>
    rw [hcum m', hcum (m' + 1), seqCons_succ, Cslib.ωSequence.extract_succ_right (le_refl m'),
      Cslib.ωSequence.extract_eq_nil, List.nil_append]

private noncomputable def counterexampleInfComp (m : ℕ) :
    InfComputation counterexampleAutomaton (Cslib.ωSequence.const ()) where
  initState := 0
  initWord := []
  hinit := by simp [counterexampleAutomaton]
  c := fun t ↦ min (t + 2) (m + 1)
  q := fun _ ↦ 0
  u := fun _ ↦ [()]
  hstep := fun t ↦ by
    have hseq : seqCons 1 (fun t ↦ min (t + 2) (m + 1)) t = min (t + 1) (m + 1) := by
      cases t with
      | zero => rw [seqCons_zero]; omega
      | succ t' => rw [seqCons_succ]
    rw [hseq]
    by_cases htm : t < m
    · have h1 : min (t + 1) (m + 1) = t + 1 := by omega
      have h2 : min (t + 2) (m + 1) = t + 2 := by omega
      rw [h1, h2, RocMatrix.toBlock_push _ t]
      simp [counterexampleAutomaton]
    · have h1 : min (t + 1) (m + 1) = m + 1 := by omega
      have h2 : min (t + 2) (m + 1) = m + 1 := by omega
      rw [h1, h2, RocMatrix.toBlock_keep _ m]
      simp [counterexampleAutomaton]
  hq := infOftenLt_self _
  hfac := counterexample_isOmegaFactorization_const

private theorem counterexampleInfComp_injective : Function.Injective counterexampleInfComp := by
  intro m₁ m₂ h
  have hc : (counterexampleInfComp m₁).c = (counterexampleInfComp m₂).c :=
    congrArg InfComputation.c h
  have hval := congrFun hc (max m₁ m₂)
  dsimp only [counterexampleInfComp] at hval
  omega

private theorem counterexample_infCompCount_eq_top :
    infCompCount counterexampleAutomaton (Cslib.ωSequence.const ()) = ⊤ := by
  unfold infCompCount
  have : Infinite (InfComputation counterexampleAutomaton (Cslib.ωSequence.const ())) :=
    Infinite.of_injective counterexampleInfComp counterexampleInfComp_injective
  exact Set.infinite_univ.encard_eq

private theorem counterexample_setInfLeftmostDeriv_subsingleton (w : Cslib.ωSequence Unit) :
    Subsingleton (SetInfLeftmostDeriv counterexampleAutomaton w) := by
  refine ⟨fun d₁ d₂ ↦ ?_⟩
  rcases d₁ with ⟨i₁, a₁, hinit₁, st₁, hst0₁, steps₁, hnext₁, hfac₁, hb₁⟩
  rcases d₂ with ⟨i₂, a₂, hinit₂, st₂, hst0₂, steps₂, hnext₂, hfac₂, hb₂⟩
  have hi : i₁ = i₂ := Subsingleton.elim i₁ i₂
  have ha₁ : a₁ = [] := by
    by_contra hne
    exact hinit₁ (by simp [counterexampleAutomaton, hne])
  have ha₂ : a₂ = [] := by
    by_contra hne
    exact hinit₂ (by simp [counterexampleAutomaton, hne])
  have ha : a₁ = a₂ := ha₁.trans ha₂.symm
  have hst : st₁ = st₂ := funext (fun m ↦ Subsingleton.elim _ _)
  subst hi; subst ha; subst hst
  have hsteps : steps₁ = steps₂ := by
    funext m
    cases hs₁ : steps₁ m with
    | pairPush _ _ _ _ _ td =>
      exact (counterexample_tripleDeriv_isEmpty _ _ _).elim td
    | pairStay u₁ nx₁ hstay₁ =>
      cases hs₂ : steps₂ m with
      | pairPush _ _ _ _ _ td =>
        exact (counterexample_tripleDeriv_isEmpty _ _ _).elim td
      | pairStay u₂ nx₂ hstay₂ =>
        have hu₁ : u₁ = [()] := by
          rcases hstay₁ with hp | hk
          · by_contra hne; exact hp (by simp [counterexampleAutomaton, hne])
          · by_contra hne; exact hk (by simp [counterexampleAutomaton, hne])
        have hu₂ : u₂ = [()] := by
          rcases hstay₂ with hp | hk
          · by_contra hne; exact hp (by simp [counterexampleAutomaton, hne])
          · by_contra hne; exact hk (by simp [counterexampleAutomaton, hne])
        have hnx : nx₁ = nx₂ := Subsingleton.elim nx₁ nx₂
        subst hu₁; subst hu₂; subst hnx
        rfl
  subst hsteps
  rfl

private noncomputable def counterexampleSetDeriv :
    SetInfLeftmostDeriv counterexampleAutomaton (Cslib.ωSequence.const ()) where
  initState := 0
  initWord := []
  hinit := by simp [counterexampleAutomaton]
  states := fun _ ↦ 0
  states_zero := rfl
  steps := fun _ ↦ SetZStep.pairStay [()] 0 (Or.inl (by simp [counterexampleAutomaton]))
  steps_next := fun _ ↦ SetZStep.nextState_pairStay _ _ _
  hfac := by
    simpa only [SetZStep.word_pairStay] using counterexample_isOmegaFactorization_const
  hbuchi := infOftenLt_self _

private theorem counterexample_setInfDerivCount_eq_one :
    setInfDerivCount counterexampleAutomaton (Cslib.ωSequence.const ()) = 1 := by
  unfold setInfDerivCount
  have hsub := counterexample_setInfLeftmostDeriv_subsingleton (Cslib.ωSequence.const ())
  have huniv : (Set.univ : Set (SetInfLeftmostDeriv counterexampleAutomaton
      (Cslib.ωSequence.const ()))) = {counterexampleSetDeriv} := by
    ext d
    exact ⟨fun _ ↦ hsub.elim d counterexampleSetDeriv, fun _ ↦ trivial⟩
  rw [huniv, Set.encard_singleton]

/-- Public disproof of the literal set-`P_Z` reading of **Theorem 4.3** (`main.tex:1101-1121`)
without `DisjointPushKeep 𝒞` or tagged `P_Z`. -/
theorem counterexample_disproves_literal_set_thm_4_3 :
    (solOfOrderK counterexampleAutomaton).2.2.1 (Cslib.ωSequence.const ()) = ⊤ ∧
    setInfDerivCount counterexampleAutomaton (Cslib.ωSequence.const ()) = 1 ∧
    (solOfOrderK counterexampleAutomaton).2.2.1 ≠ ⟨setInfDerivCount counterexampleAutomaton⟩ := by
  have hτ : (solOfOrderK counterexampleAutomaton).2.2.1 (Cslib.ωSequence.const ()) = ⊤ := by
    change (counterexampleAutomaton.behavior (V := OmegaPowerSeries ℕ∞ Unit)).2
      (Cslib.ωSequence.const ()) = ⊤
    rw [enat_behavior_snd_eq_encard]
    exact counterexample_infCompCount_eq_top
  have hset : setInfDerivCount counterexampleAutomaton (Cslib.ωSequence.const ()) = 1 :=
    counterexample_setInfDerivCount_eq_one
  refine ⟨hτ, hset, fun heq ↦ ?_⟩
  have hval := congrArg (fun v : OmegaPowerSeries ℕ∞ Unit ↦ v (Cslib.ωSequence.const ())) heq
  simp only [OmegaPowerSeries.mk_apply] at hval
  rw [hτ, hset] at hval
  exact ENat.top_ne_one hval

/-- Public disproof of the literal set-`P_Z` reading of **Corollary 4.4** (`\label{cor:4.4}`,
`main.tex:1141-1149`) without `DisjointPushKeep 𝒞` or tagged `P_Z`. -/
theorem counterexample_disproves_literal_set_cor_4_4 :
    infCompCount counterexampleAutomaton (Cslib.ωSequence.const ()) = ⊤ ∧
    setInfDerivCount counterexampleAutomaton (Cslib.ωSequence.const ()) = 1 ∧
    setInfDerivCount counterexampleAutomaton (Cslib.ωSequence.const ()) ≠
      infCompCount counterexampleAutomaton (Cslib.ωSequence.const ()) := by
  refine ⟨counterexample_infCompCount_eq_top, counterexample_setInfDerivCount_eq_one, ?_⟩
  rw [counterexample_setInfDerivCount_eq_one, counterexample_infCompCount_eq_top]
  exact ENat.one_ne_top

/-- Public disproof of the literal set-`P_Z` reading of **Corollary 4.5** (`main.tex:1164-1169`)
without `DisjointPushKeep 𝒞` or tagged `P_Z`. -/
theorem counterexample_disproves_literal_set_cor_4_5 :
    IsUnambiguousSet counterexampleAutomaton zeroOneShortSeries_subset_shortSeries ∧
    ¬ IsUnambiguousBehavior counterexampleAutomaton := by
  constructor
  · refine ⟨fun w hw ↦ ?_, fun w ⟨d⟩ ↦ ?_⟩
    · exfalso
      rcases (nonempty_startFinDeriv_iff_mem_language counterexampleAutomaton
        zeroOneShortSeries_subset_shortSeries w).mpr hw with ⟨sfd⟩
      exact (counterexample_tripleDeriv_isEmpty _ _ _).false sfd.deriv
    · unfold setInfDerivCount
      have hsub := counterexample_setInfLeftmostDeriv_subsingleton w
      have huniv : (Set.univ : Set (SetInfLeftmostDeriv counterexampleAutomaton w)) = {d} := by
        ext d'; exact ⟨fun _ ↦ hsub.elim d' d, fun _ ↦ trivial⟩
      rw [huniv, Set.encard_singleton]
  · intro hbeh
    have htop : (counterexampleAutomaton.behavior (V := OmegaPowerSeries ℕ∞ Unit)).2
        (Cslib.ωSequence.const ()) = ⊤ := by
      rw [enat_behavior_snd_eq_encard]
      exact counterexample_infCompCount_eq_top
    rcases hbeh.2 (Cslib.ωSequence.const ()) with h0 | h1
    · rw [htop] at h0; exact ENat.top_ne_zero h0
    · rw [htop] at h1; exact ENat.top_ne_one h1

end LiteralSetCounterexample

/-! ### Non-degenerate 2-state, 2-letter joint non-vacuity witness -/

section NonDegenerateWitness

/-- Concrete non-degenerate 2-state, 2-letter `{0, 1} ⟨Bool ∪ {ε}⟩`-`ω`-roc automaton (`n = 2`,
`k = 1`) with all three transition kinds active (`pushA 0 1 = 1·[true]`, `keepC 1 0 = 1·[false]`,
`popB 1 1 = 1·[true]`), satisfying `DisjointPushKeep`. -/
noncomputable def witnessAutomaton :
    OmegaRocAutomaton (FormalPowerSeries ℕ∞ Bool) (ZeroOneShortSeries Bool) 2 where
  hn := by omega
  initVec i := if i = 0 then 1 else 0
  trans :=
    { pushA := fun i j ↦ if i = 0 ∧ j = 1 then deltaSeries [true] else 0
      keepC := fun i j ↦ if i = 1 ∧ j = 0 then deltaSeries [false] else 0
      popB := fun i j ↦ if i = 1 ∧ j = 1 then deltaSeries [true] else 0 }
  finalVec i := if i = 1 then 1 else 0
  repeatedCount := 1
  repeatedCount_le := by omega
  init_mem i := by
    split_ifs
    · exact one_mem_zeroOneShortSeries
    · exact zero_mem_zeroOneShortSeries
  push_mem i j := by
    dsimp only; split_ifs
    · exact deltaSeries_mem_zeroOneShortSeries (le_refl 1)
    · exact zero_mem_zeroOneShortSeries
  keep_mem i j := by
    dsimp only; split_ifs
    · exact deltaSeries_mem_zeroOneShortSeries (le_refl 1)
    · exact zero_mem_zeroOneShortSeries
  pop_mem i j := by
    dsimp only; split_ifs
    · exact deltaSeries_mem_zeroOneShortSeries (le_refl 1)
    · exact zero_mem_zeroOneShortSeries
  final_mem i := by
    split_ifs
    · exact one_mem_zeroOneShortSeries
    · exact zero_mem_zeroOneShortSeries

/-- Alternating infinite Boolean word `true, false, true, false, ...`. -/
def witnessInfWord : Cslib.ωSequence Bool :=
  ⟨fun t ↦ decide (t % 2 = 0)⟩

private theorem witness_disjointPushKeep : DisjointPushKeep witnessAutomaton := by
  rw [disjointPushKeep_iff]
  intro i m a ⟨hp, hk⟩
  dsimp only [witnessAutomaton] at hp hk
  split_ifs at hp with h1
  · split_ifs at hk with h2
    · exact absurd (h1.1.symm.trans h2.1) (by decide)
    · exact hk rfl
  · exact hp rfl

private theorem witness_finDeriv_exists_unique :
    ∃ d₀ : StartFinDeriv witnessAutomaton [true, true, true], ∀ d, d = d₀ := by
  let td1 : TripleDeriv witnessAutomaton 1 1 [true] :=
    TripleDeriv.pop [true] (by simp [witnessAutomaton])
  let td0 : TripleDeriv witnessAutomaton 0 1 [true, true, true] :=
    TripleDeriv.push [true] 1 1 (by simp [witnessAutomaton]) td1 td1
  let d0 : StartFinDeriv witnessAutomaton [true, true, true] :=
    ⟨0, 1, [], [true, true, true], [], rfl, by simp [witnessAutomaton], td0⟩
  have hpop_iff : ∀ {i j : Fin 2} {a : List Bool},
      witnessAutomaton.trans.popB i j a ≠ 0 → i = 1 ∧ j = 1 ∧ a = [true] := by
    intro i j a h
    dsimp only [witnessAutomaton] at h
    split_ifs at h with hij
    · by_contra hne
      have ha : a ≠ [true] := fun ha' ↦ hne ⟨hij.1, hij.2, ha'⟩
      exact h (by simp [ha])
    · exact absurd rfl h
  have hkeep_iff : ∀ {i j : Fin 2} {a : List Bool},
      witnessAutomaton.trans.keepC i j a ≠ 0 → i = 1 ∧ j = 0 ∧ a = [false] := by
    intro i j a h
    dsimp only [witnessAutomaton] at h
    split_ifs at h with hij
    · by_contra hne
      have ha : a ≠ [false] := fun ha' ↦ hne ⟨hij.1, hij.2, ha'⟩
      exact h (by simp [ha])
    · exact absurd rfl h
  have hpush_iff : ∀ {i j : Fin 2} {a : List Bool},
      witnessAutomaton.trans.pushA i j a ≠ 0 → i = 0 ∧ j = 1 ∧ a = [true] := by
    intro i j a h
    dsimp only [witnessAutomaton] at h
    split_ifs at h with hij
    · by_contra hne
      have ha : a ≠ [true] := fun ha' ↦ hne ⟨hij.1, hij.2, ha'⟩
      exact h (by simp [ha])
    · exact absurd rfl h
  have hstate1 : ∀ {j : Fin 2} {u : List Bool},
      (∀ x ∈ u, x = true) → ∀ (d : TripleDeriv witnessAutomaton 1 j u),
      ∃ (hj : j = 1) (hu : u = [true]), HEq d td1 := by
    intro j u hall d
    match u, d with
    | _, .pop a hpop =>
      rcases hpop_iff hpop with ⟨_, rfl, rfl⟩
      exact ⟨rfl, rfl, HEq.rfl⟩
    | _, .keep a m hkeep (u := u') _ =>
      rcases hkeep_iff hkeep with ⟨_, _, rfl⟩
      have hmem : false ∈ ([false] ++ u' : List Bool) := by
        rw [List.singleton_append]; exact List.mem_cons_self
      exact absurd (hall false hmem) (by decide)
    | _, .push a m₁ m₂ hpush _ _ =>
      rcases hpush_iff hpush with ⟨h01, _, _⟩
      exact absurd h01 (by decide)
  have hstate0 : ∀ {w0 : List Bool} (td : TripleDeriv witnessAutomaton 0 1 w0),
      w0 = [true, true, true] → HEq td td0 := by
    intro w0 td hw
    match w0, td with
    | _, .pop a' hpop =>
      rcases hpop_iff hpop with ⟨h01, _, _⟩
      exact absurd h01 (by decide)
    | _, .keep a' m' hkeep _ =>
      rcases hkeep_iff hkeep with ⟨h01, _, _⟩
      exact absurd h01 (by decide)
    | _, .push a' m₁' m₂' hpush (u₁ := u₁) (u₂ := u₂) d₁ d₂ =>
      rcases hpush_iff hpush with ⟨_, rfl, rfl⟩
      have hall : ∀ x ∈ u₁ ++ u₂, x = true := by
        intro x hx
        have hx' : x ∈ ([true] ++ u₁ ++ u₂ : List Bool) := by
          rw [List.append_assoc]; exact List.mem_cons_of_mem true hx
        rw [hw] at hx'
        simpa using hx'
      have hall1 : ∀ x ∈ u₁, x = true := fun x hx ↦ hall x (List.mem_append_left u₂ hx)
      have hall2 : ∀ x ∈ u₂, x = true := fun x hx ↦ hall x (List.mem_append_right u₁ hx)
      rcases hstate1 hall1 d₁ with ⟨rfl, hu1, hd1⟩
      subst hu1
      rcases hstate1 hall2 d₂ with ⟨_, hu2, hd2⟩
      subst hu2
      have hd1' : d₁ = td1 := eq_of_heq hd1
      have hd2' : d₂ = td1 := eq_of_heq hd2
      subst hd1'; subst hd2'
      exact HEq.rfl
  refine ⟨d0, fun d ↦ ?_⟩
  rcases d with ⟨m₁, m₂, a, u, b, hcat, hinit, td⟩
  have hm1 : m₁ = 0 := by
    by_contra hne
    have h0 : witnessAutomaton.initVec m₁ = 0 := by simp [witnessAutomaton, hne]
    exact hinit (by rw [h0]; simp)
  have hm2 : m₂ = 1 := by
    by_contra hne
    have h0 : witnessAutomaton.finalVec m₂ = 0 := by simp [witnessAutomaton, hne]
    exact hinit (by rw [h0]; simp)
  subst hm1; subst hm2
  have ha : a = [] := by
    by_contra hne
    have h0 : witnessAutomaton.initVec 0 a = 0 := by simp [witnessAutomaton, hne]
    exact hinit (by rw [h0, zero_mul])
  have hb : b = [] := by
    by_contra hne
    have h0 : witnessAutomaton.finalVec 1 b = 0 := by simp [witnessAutomaton, hne]
    exact hinit (by rw [h0, mul_zero])
  subst ha; subst hb
  have hu : u = [true, true, true] := by simpa using hcat
  subst hu
  have htd : td = td0 := eq_of_heq (hstate0 td rfl)
  subst htd
  rfl

private noncomputable def witnessInfComp : InfComputation witnessAutomaton witnessInfWord where
  initState := 0
  initWord := []
  hinit := by simp [witnessAutomaton]
  c := fun t ↦ t / 2 + 2
  q := fun t ↦ if t % 2 = 0 then 1 else 0
  u := fun t ↦ [decide (t % 2 = 0)]
  hstep := fun t ↦ by
    have hsc : seqCons 1 (fun t ↦ t / 2 + 2) t = (t + 1) / 2 + 1 := by
      cases t with
      | zero => rw [seqCons_zero]
      | succ t' => rw [seqCons_succ]; omega
    have hsq : seqCons (0 : Fin 2) (fun t ↦ if t % 2 = 0 then 1 else 0) t =
        if t % 2 = 0 then 0 else 1 := by
      cases t with
      | zero => rw [seqCons_zero]; rfl
      | succ t' =>
        rw [seqCons_succ]
        by_cases h : t' % 2 = 0
        · have h' : ¬ (t' + 1) % 2 = 0 := by omega
          simp [h, h']
        · have h' : (t' + 1) % 2 = 0 := by omega
          simp [h, h']
    rw [hsc, hsq]
    by_cases heven : t % 2 = 0
    · have h1 : (t + 1) / 2 + 1 = t / 2 + 1 := by omega
      have h2 : t / 2 + 2 = t / 2 + 2 := rfl
      rw [h1, RocMatrix.toBlock_push _ (t / 2)]
      simp [heven, witnessAutomaton]
    · have h1 : (t + 1) / 2 + 1 = (t / 2 + 1) + 1 := by omega
      have h2 : t / 2 + 2 = (t / 2 + 1) + 1 := by omega
      rw [h1, h2, RocMatrix.toBlock_keep _ (t / 2 + 1)]
      simp [heven, witnessAutomaton]
  hq := (infOftenLt_iff_frequently _ _).mpr (Filter.frequently_atTop.mpr (fun N ↦
    ⟨2 * N + 1, by omega, by simp [witnessAutomaton]⟩))
  hfac := by
    have hcum : ∀ m : ℕ,
        cumLen (seqCons ([] : List Bool) (fun t ↦ [decide (t % 2 = 0)])) (m + 1) = m := by
      intro m
      induction m with
      | zero => simp [seqCons_zero]
      | succ m ih => rw [cumLen_succ, ih, seqCons_succ]; rfl
    rw [isOmegaFactorization_iff]
    refine ⟨fun N ↦ ⟨N + 1, by rw [hcum N]⟩, fun m ↦ ?_⟩
    cases m with
    | zero => simp [seqCons_zero]
    | succ m' =>
      rw [hcum m', hcum (m' + 1), seqCons_succ, Cslib.ωSequence.extract_succ_right (le_refl m'),
        Cslib.ωSequence.extract_eq_nil, List.nil_append]
      rfl

/-- Joint non-vacuity witness on the non-degenerate 2-state, 2-letter automaton `witnessAutomaton`:
satisfies `DisjointPushKeep`, solves `\eqref{sys:6}`, has exact finite behavior/derivation count
`1` on `[true, true, true]`, and has nonzero infinite behavior/derivation count on the alternating
word `witnessInfWord`. -/
theorem witness_joint_nonvacuity :
    DisjointPushKeep witnessAutomaton ∧
    IsSolSys6 (witnessAutomaton.widen zeroOneShortSeries_subset_shortSeries)
      (solOfOrderK witnessAutomaton).1 (solOfOrderK witnessAutomaton).2.1
      (solOfOrderK witnessAutomaton).2.2.1 (solOfOrderK witnessAutomaton).2.2.2 ∧
    (solOfOrderK witnessAutomaton).1 [true, true, true] = 1 ∧
    finDerivCount witnessAutomaton zeroOneShortSeries_subset_shortSeries [true, true, true] = 1 ∧
    Nonempty (InfComputation witnessAutomaton witnessInfWord) ∧
    1 ≤ setInfDerivCount witnessAutomaton witnessInfWord := by
  have hfin_one :
      finDerivCount witnessAutomaton zeroOneShortSeries_subset_shortSeries [true, true, true] =
        1 := by
    rw [cor_4_4_finite witnessAutomaton [true, true, true]]
    unfold finCompCount
    rw [encard_univ_eq_of_equiv (finiteComputationEquivStartFinDeriv witnessAutomaton _)]
    rcases witness_finDeriv_exists_unique with ⟨d₀, hd₀⟩
    have huniv : (Set.univ : Set (StartFinDeriv witnessAutomaton [true, true, true])) = {d₀} := by
      ext x; exact ⟨fun _ ↦ hd₀ x, fun _ ↦ trivial⟩
    rw [huniv, Set.encard_singleton]
  have hsol_fin : (solOfOrderK witnessAutomaton).1 [true, true, true] = 1 := by
    rw [thm_4_3_finite witnessAutomaton]
    exact hfin_one
  have hinf_ge : 1 ≤ setInfDerivCount witnessAutomaton witnessInfWord := by
    rw [(cor_4_4_set_of_disjoint witnessAutomaton witness_disjointPushKeep).2 witnessInfWord]
    unfold infCompCount
    rw [Order.one_le_iff_ne_zero]
    intro h0
    have hempty := Set.encard_eq_zero.mp h0
    have hmem : witnessInfComp ∈ (∅ : Set (InfComputation witnessAutomaton witnessInfWord)) :=
      hempty ▸ Set.mem_univ witnessInfComp
    exact hmem
  exact ⟨witness_disjointPushKeep,
    solOfOrderK_isSolSys6 witnessAutomaton zeroOneShortSeries_subset_shortSeries,
    hsol_fin, hfin_one, ⟨witnessInfComp⟩, hinf_ge⟩

end NonDegenerateWitness

end Papers.arxiv_1701_08703
