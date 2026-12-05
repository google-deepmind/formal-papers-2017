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

public import Papers.arxiv_1704_08705.AlgEvalNC1Build
import Mathlib.Tactic.Linarith

/-!
# DLOGTIME-Uniform `ℱ(𝒜)-NC¹` Expression Evaluation (Theorem 6.1)

Formalizes **Theorem 6.1 (`thm-kll`)** of `arXiv:1704.08705` (reproving the theorem of Krebs,
Limaye, and Ludwig via universal tree balancing): for every finite ranked alphabet `Σ` with
non-empty term language `T(Σ)`, there exists a single DLOGTIME-uniform `ℱ(𝒜)-NC¹` circuit family
over `(ℬ, ℱ(𝒜))` (independent of the algebra `𝒜`) that evaluates any expression `t ∈ T(Σ)`
(given in fixed-width binary encoding `encodeWordBits _ t.toTokens`) to `t.eval 𝒜`.
-/

public section

namespace Papers.arxiv_1704_08705

open FirstOrder Language Structure
open Cslib.Logic.WordMSO (wordLanguage)
open Cslib.Logic.FO.Ordered (lexEquiv lexRank lexRank_apply lexRank_lt)

section AlgEvalNC1

private theorem castSort_cancel {σ : RankedAlphabet} (𝒜 : Algebra σ)
    {s₁ s₂ s₃ : Option TslpSort} (h₁ : s₁ = s₂) (h₂ : s₃ = s₁)
    (v : (boolExtAlgebra (linearFuncAlgebra 𝒜)).Carrier s₃) :
    SortedCircuit.castSort (boolExtAlgebra (linearFuncAlgebra 𝒜)) h₁
      (SortedCircuit.castSort (boolExtAlgebra (linearFuncAlgebra 𝒜)) h₂ v) =
    SortedCircuit.castSort (boolExtAlgebra (linearFuncAlgebra 𝒜)) (h₂.trans h₁) v := by
  subst h₁; subst h₂; rfl

private theorem castSort_evalGate_congr {σ : RankedAlphabet} (P : AlgEvalParams σ)
    (𝒜 : Algebra σ) {n : ℕ} (hn : 0 < n) (x : Fin n → Bool)
    {g₁ g₂ : Fin (Fintype.card (MainTag P.bFam.tags P.M_op)) × (Fin P.dim → Fin n)}
    {so : Option TslpSort} (hg : g₁ = g₂)
    (h1 : (P.mkCirc n hn).gateSort g₁ = so) (h2 : (P.mkCirc n hn).gateSort g₂ = so) :
    SortedCircuit.castSort (boolExtAlgebra (linearFuncAlgebra 𝒜)) h1
      ((P.mkCirc n hn).evalGate (linearFuncAlgebra 𝒜) x g₁) =
    SortedCircuit.castSort (boolExtAlgebra (linearFuncAlgebra 𝒜)) h2
      ((P.mkCirc n hn).evalGate (linearFuncAlgebra 𝒜) x g₂) := by
  subst hg; rfl

private theorem evalBool_eq {σ : RankedAlphabet} (P : AlgEvalParams σ) (𝒜 : Algebra σ)
    {n : ℕ} (hn : 0 < n) (x : Fin n → Bool) (tg : Fin P.bFam.tags) (u : Fin P.dim → Fin n) :
    SortedCircuit.castSort (boolExtAlgebra (linearFuncAlgebra 𝒜))
      (P.mkCirc_gateSort_bool hn tg u)
      ((P.mkCirc n hn).evalGate (linearFuncAlgebra 𝒜) x (P.eTag (.boolGate tg), u)) =
    (P.bFam.circuit n hn).evalGate x (tg, u) := by
  let C := P.mkCirc n hn
  let bC := P.bFam.circuit n hn
  have haux : ∀ (l : ℕ) (tg : Fin P.bFam.tags) (u : Fin P.dim → Fin n),
      (bC.level (tg, u)).val ≤ l →
      SortedCircuit.castSort (boolExtAlgebra (linearFuncAlgebra 𝒜))
        (P.mkCirc_gateSort_bool hn tg u)
        (C.evalGate (linearFuncAlgebra 𝒜) x (P.eTag (.boolGate tg), u)) =
      bC.evalGate x (tg, u) := by
    intro l; induction l with
    | zero =>
        intro tg u hl
        cases hk : bC.kind (tg, u) with
        | input =>
            have h1 := C.evalGate_input (linearFuncAlgebra 𝒜) x
              (g := (P.eTag (.boolGate tg), u)) (i := bC.inputPos (tg, u))
              (by rw [P.mkCirc_gateLabel_bool]; exact bC.toAlgCircuit_gateLabel_input _ hk)
              (P.mkCirc_gateSort_bool hn tg u)
            rw [bC.evalGate_input x hk, h1]; exact castSort_cancel 𝒜 _ _ _
        | const b =>
            have h1 := C.evalGate_op (linearFuncAlgebra 𝒜) x
              (g := (P.eTag (.boolGate tg), u)) (op := .bConst b)
              (by rw [P.mkCirc_gateLabel_bool]; exact bC.toAlgCircuit_gateLabel_const _ hk)
              (by rw [P.mkCirc_gateSort_bool]; rfl)
            rw [bC.evalGate_const x hk, h1]; exact castSort_cancel 𝒜 _ _ _
        | not => have := bC.level_lt_left (tg, u) (Or.inl hk); omega
        | and => have := bC.level_lt_left (tg, u) (Or.inr (Or.inl hk)); omega
        | or => have := bC.level_lt_left (tg, u) (Or.inr (Or.inr hk)); omega
    | succ l ih =>
        intro tg u hl
        cases hk : bC.kind (tg, u) with
        | input =>
            have h1 := C.evalGate_input (linearFuncAlgebra 𝒜) x
              (g := (P.eTag (.boolGate tg), u)) (i := bC.inputPos (tg, u))
              (by rw [P.mkCirc_gateLabel_bool]; exact bC.toAlgCircuit_gateLabel_input _ hk)
              (P.mkCirc_gateSort_bool hn tg u)
            rw [bC.evalGate_input x hk, h1]; exact castSort_cancel 𝒜 _ _ _
        | const b =>
            have h1 := C.evalGate_op (linearFuncAlgebra 𝒜) x
              (g := (P.eTag (.boolGate tg), u)) (op := .bConst b)
              (by rw [P.mkCirc_gateLabel_bool]; exact bC.toAlgCircuit_gateLabel_const _ hk)
              (by rw [P.mkCirc_gateSort_bool]; rfl)
            rw [bC.evalGate_const x hk, h1]; exact castSort_cancel 𝒜 _ _ _
        | not =>
            have hlt := bC.level_lt_left (tg, u) (Or.inl hk)
            have h1 := C.evalGate_op (linearFuncAlgebra 𝒜) x (g := (P.eTag (.boolGate tg), u))
              (op := .bNot)
              (by rw [P.mkCirc_gateLabel_bool]; exact bC.toAlgCircuit_gateLabel_not _ hk)
              (by rw [P.mkCirc_gateSort_bool]; rfl)
            rw [bC.evalGate_not x hk, h1]
            refine (castSort_cancel 𝒜 _ _ _).trans ?_
            exact congrArg (! ·)
              ((castSort_evalGate_congr P 𝒜 hn x (P.mkCirc_child_bool hn tg u 0) _ _).trans
                (ih _ _ (by dsimp only [bC] at hlt hl ⊢; rw [Prod.mk.eta]; omega)))
        | and =>
            have hlt0 := bC.level_lt_left (tg, u) (Or.inr (Or.inl hk))
            have hlt1 := bC.level_lt_right (tg, u) (Or.inl hk)
            have h1 := C.evalGate_op (linearFuncAlgebra 𝒜) x (g := (P.eTag (.boolGate tg), u))
              (op := .bAnd)
              (by rw [P.mkCirc_gateLabel_bool]; exact bC.toAlgCircuit_gateLabel_and _ hk)
              (by rw [P.mkCirc_gateSort_bool]; rfl)
            rw [bC.evalGate_and x hk, h1]
            refine (castSort_cancel 𝒜 _ _ _).trans ?_
            exact congrArg₂ (· && ·)
              ((castSort_evalGate_congr P 𝒜 hn x (P.mkCirc_child_bool hn tg u 0) _ _).trans
                (ih _ _ (by dsimp only [bC] at hlt0 hl ⊢; rw [Prod.mk.eta]; omega)))
              ((castSort_evalGate_congr P 𝒜 hn x (P.mkCirc_child_bool hn tg u 1) _ _).trans
                (ih _ _ (by dsimp only [bC] at hlt1 hl ⊢; rw [Prod.mk.eta]; omega)))
        | or =>
            have hlt0 := bC.level_lt_left (tg, u) (Or.inr (Or.inr hk))
            have hlt1 := bC.level_lt_right (tg, u) (Or.inr hk)
            have h1 := C.evalGate_op (linearFuncAlgebra 𝒜) x (g := (P.eTag (.boolGate tg), u))
              (op := .bOr)
              (by rw [P.mkCirc_gateLabel_bool]; exact bC.toAlgCircuit_gateLabel_or _ hk)
              (by rw [P.mkCirc_gateSort_bool]; rfl)
            rw [bC.evalGate_or x hk, h1]
            refine (castSort_cancel 𝒜 _ _ _).trans ?_
            exact congrArg₂ (· || ·)
              ((castSort_evalGate_congr P 𝒜 hn x (P.mkCirc_child_bool hn tg u 0) _ _).trans
                (ih _ _ (by dsimp only [bC] at hlt0 hl ⊢; rw [Prod.mk.eta]; omega)))
              ((castSort_evalGate_congr P 𝒜 hn x (P.mkCirc_child_bool hn tg u 1) _ _).trans
                (ih _ _ (by dsimp only [bC] at hlt1 hl ⊢; rw [Prod.mk.eta]; omega)))
  exact haux (bC.level (tg, u)).val tg u le_rfl

private theorem muxTerm_eq {σ : RankedAlphabet} (P : AlgEvalParams σ) (𝒜 : Algebra σ)
    {n : ℕ} (hn : 0 < n) (hne1 : n ≠ 1) (x : Fin n → Bool) (u : Fin P.dim → Fin n)
    (op : TslpOp σ) (hs : (tslpSignature σ).outSort op = .term)
    (hsel : ∀ j : Fin P.M_op,
      (P.bFam.circuit n hn).evalGate x (P.bFam.outTag, P.selPad hn u j) = true ↔ j = P.eOp op)
    (k : Fin (P.M_op + 1)) (hk : (P.eOp op).val < k.val) :
    SortedCircuit.castSort (boolExtAlgebra (linearFuncAlgebra 𝒜))
      (P.mkCirc_gateSort_muxTerm hn k u)
      ((P.mkCirc n hn).evalGate (linearFuncAlgebra 𝒜) x (P.eTag (.muxTerm k), u)) =
    SortedCircuit.castSort (boolExtAlgebra (linearFuncAlgebra 𝒜))
      (by rw [P.mkCirc_gateSort_opGate, Equiv.symm_apply_apply, hs])
      ((P.mkCirc n hn).evalGate (linearFuncAlgebra 𝒜) x (P.eTag (.opGate (P.eOp op)), u)) := by
  let C := P.mkCirc n hn
  rcases k with ⟨kv, hkv⟩
  induction kv with
  | zero => exact absurd hk (Nat.not_lt_zero _)
  | succ kv ih =>
      let j : Fin P.M_op := ⟨kv, by omega⟩
      have h1 := C.evalGate_op (linearFuncAlgebra 𝒜) x
        (g := (P.eTag (.muxTerm ⟨kv + 1, hkv⟩), u))
        (op := .mux .term) (P.mkCirc_gateLabel_muxTerm hn _ u)
        (by rw [P.mkCirc_gateSort_muxTerm]; rfl)
      rw [h1]; refine (castSort_cancel 𝒜 _ _ _).trans ?_
      by_cases hst : (tslpSignature σ).outSort (P.eOp.symm j) = .term
      · obtain ⟨hc0, hc1, hc2⟩ := P.mkCirc_child_muxTerm_true hn hne1 hkv u hst
        dsimp only [C]
        refine (show cond _ _ _ = cond
            (SortedCircuit.castSort (boolExtAlgebra (linearFuncAlgebra 𝒜))
              (P.mkCirc_gateSort_bool hn P.bFam.outTag (P.selPad hn u j))
              ((P.mkCirc n hn).evalGate (linearFuncAlgebra 𝒜) x
                (P.eTag (.boolGate P.bFam.outTag), P.selPad hn u j)))
            (SortedCircuit.castSort (boolExtAlgebra (linearFuncAlgebra 𝒜))
              (by rw [P.mkCirc_gateSort_opGate, hst])
              ((P.mkCirc n hn).evalGate (linearFuncAlgebra 𝒜) x (P.eTag (.opGate j), u)))
            (SortedCircuit.castSort (boolExtAlgebra (linearFuncAlgebra 𝒜))
              (P.mkCirc_gateSort_muxTerm hn ⟨kv, by omega⟩ u)
              ((P.mkCirc n hn).evalGate (linearFuncAlgebra 𝒜) x
                (P.eTag (.muxTerm ⟨kv, by omega⟩), u))) from by
          congr 1
          · exact castSort_evalGate_congr P 𝒜 hn x hc0
              (by rw [hc0, P.mkCirc_gateSort_bool]) (P.mkCirc_gateSort_bool hn _ _)
          · exact castSort_evalGate_congr P 𝒜 hn x hc2
              (by rw [hc2, P.mkCirc_gateSort_opGate, hst]; rfl)
              (by rw [P.mkCirc_gateSort_opGate, hst]; rfl)
          · exact castSort_evalGate_congr P 𝒜 hn x hc1
              (by rw [hc1, P.mkCirc_gateSort_muxTerm])
              (P.mkCirc_gateSort_muxTerm hn _ _)).trans ?_
        rw [evalBool_eq P 𝒜 hn x P.bFam.outTag (P.selPad hn u j)]
        by_cases hj : j = P.eOp op
        · rw [(hsel j).mpr hj, Bool.cond_true]
          exact castSort_evalGate_congr P 𝒜 hn x (by rw [hj]) _ _
        · rw [Bool.eq_false_iff.mpr fun ht => hj ((hsel j).mp ht), Bool.cond_false]
          refine ih (by omega) ?_
          have hne : kv ≠ (P.eOp op).val := fun h => hj (Fin.ext h)
          change (P.eOp op).val < kv
          change (P.eOp op).val < kv + 1 at hk
          omega
      · obtain ⟨hc1, hc2⟩ := P.mkCirc_child_muxTerm_false hn hkv u hst
        dsimp only [C]
        refine (show cond _ _ _ = cond _
            (SortedCircuit.castSort (boolExtAlgebra (linearFuncAlgebra 𝒜))
              (P.mkCirc_gateSort_muxTerm hn ⟨kv, by omega⟩ u)
              ((P.mkCirc n hn).evalGate (linearFuncAlgebra 𝒜) x
                (P.eTag (.muxTerm ⟨kv, by omega⟩), u)))
            (SortedCircuit.castSort (boolExtAlgebra (linearFuncAlgebra 𝒜))
              (P.mkCirc_gateSort_muxTerm hn ⟨kv, by omega⟩ u)
              ((P.mkCirc n hn).evalGate (linearFuncAlgebra 𝒜) x
                (P.eTag (.muxTerm ⟨kv, by omega⟩), u))) from by
          congr 1
          · exact castSort_evalGate_congr P 𝒜 hn x hc2
              (by rw [hc2, P.mkCirc_gateSort_muxTerm]) (P.mkCirc_gateSort_muxTerm hn _ _)
          · exact castSort_evalGate_congr P 𝒜 hn x hc1
              (by rw [hc1, P.mkCirc_gateSort_muxTerm])
              (P.mkCirc_gateSort_muxTerm hn _ _)).trans ?_
        refine (Bool.cond_self _ _).trans (ih (by omega) ?_)
        have hne : j ≠ P.eOp op := fun h => hst (by rw [h, P.eOp.symm_apply_apply]; exact hs)
        have hne' : kv ≠ (P.eOp op).val := fun h => hne (Fin.ext h)
        change (P.eOp op).val < kv
        change (P.eOp op).val < kv + 1 at hk
        omega

private theorem muxCtx_eq {σ : RankedAlphabet} (P : AlgEvalParams σ) (𝒜 : Algebra σ)
    {n : ℕ} (hn : 0 < n) (hne1 : n ≠ 1) (x : Fin n → Bool) (u : Fin P.dim → Fin n)
    (op : TslpOp σ) (hs : (tslpSignature σ).outSort op = .ctx)
    (hsel : ∀ j : Fin P.M_op,
      (P.bFam.circuit n hn).evalGate x (P.bFam.outTag, P.selPad hn u j) = true ↔ j = P.eOp op)
    (k : Fin (P.M_op + 1)) (hk : (P.eOp op).val < k.val) :
    SortedCircuit.castSort (boolExtAlgebra (linearFuncAlgebra 𝒜))
      (P.mkCirc_gateSort_muxCtx hn k u)
      ((P.mkCirc n hn).evalGate (linearFuncAlgebra 𝒜) x (P.eTag (.muxCtx k), u)) =
    SortedCircuit.castSort (boolExtAlgebra (linearFuncAlgebra 𝒜))
      (by rw [P.mkCirc_gateSort_opGate, Equiv.symm_apply_apply, hs])
      ((P.mkCirc n hn).evalGate (linearFuncAlgebra 𝒜) x (P.eTag (.opGate (P.eOp op)), u)) := by
  let C := P.mkCirc n hn
  rcases k with ⟨kv, hkv⟩
  induction kv with
  | zero => exact absurd hk (Nat.not_lt_zero _)
  | succ kv ih =>
      let j : Fin P.M_op := ⟨kv, by omega⟩
      have h1 := C.evalGate_op (linearFuncAlgebra 𝒜) x
        (g := (P.eTag (.muxCtx ⟨kv + 1, hkv⟩), u))
        (op := .mux .ctx) (P.mkCirc_gateLabel_muxCtx hn _ u)
        (by rw [P.mkCirc_gateSort_muxCtx]; rfl)
      rw [h1]; refine (castSort_cancel 𝒜 _ _ _).trans ?_
      by_cases hsc : (tslpSignature σ).outSort (P.eOp.symm j) = .ctx
      · obtain ⟨hc0, hc1, hc2⟩ := P.mkCirc_child_muxCtx_true hn hne1 hkv u hsc
        dsimp only [C]
        refine (show cond _ _ _ = cond
            (SortedCircuit.castSort (boolExtAlgebra (linearFuncAlgebra 𝒜))
              (P.mkCirc_gateSort_bool hn P.bFam.outTag (P.selPad hn u j))
              ((P.mkCirc n hn).evalGate (linearFuncAlgebra 𝒜) x
                (P.eTag (.boolGate P.bFam.outTag), P.selPad hn u j)))
            (SortedCircuit.castSort (boolExtAlgebra (linearFuncAlgebra 𝒜))
              (by rw [P.mkCirc_gateSort_opGate, hsc])
              ((P.mkCirc n hn).evalGate (linearFuncAlgebra 𝒜) x (P.eTag (.opGate j), u)))
            (SortedCircuit.castSort (boolExtAlgebra (linearFuncAlgebra 𝒜))
              (P.mkCirc_gateSort_muxCtx hn ⟨kv, by omega⟩ u)
              ((P.mkCirc n hn).evalGate (linearFuncAlgebra 𝒜) x
                (P.eTag (.muxCtx ⟨kv, by omega⟩), u))) from by
          congr 1
          · exact castSort_evalGate_congr P 𝒜 hn x hc0
              (by rw [hc0, P.mkCirc_gateSort_bool]) (P.mkCirc_gateSort_bool hn _ _)
          · exact castSort_evalGate_congr P 𝒜 hn x hc2
              (by rw [hc2, P.mkCirc_gateSort_opGate, hsc]; rfl)
              (by rw [P.mkCirc_gateSort_opGate, hsc]; rfl)
          · exact castSort_evalGate_congr P 𝒜 hn x hc1
              (by rw [hc1, P.mkCirc_gateSort_muxCtx])
              (P.mkCirc_gateSort_muxCtx hn _ _)).trans ?_
        rw [evalBool_eq P 𝒜 hn x P.bFam.outTag (P.selPad hn u j)]
        by_cases hj : j = P.eOp op
        · rw [(hsel j).mpr hj, Bool.cond_true]
          exact castSort_evalGate_congr P 𝒜 hn x (by rw [hj]) _ _
        · rw [Bool.eq_false_iff.mpr fun ht => hj ((hsel j).mp ht), Bool.cond_false]
          refine ih (by omega) ?_
          have hne : kv ≠ (P.eOp op).val := fun h => hj (Fin.ext h)
          change (P.eOp op).val < kv
          change (P.eOp op).val < kv + 1 at hk
          omega
      · obtain ⟨hc1, hc2⟩ := P.mkCirc_child_muxCtx_false hn hkv u hsc
        dsimp only [C]
        refine (show cond _ _ _ = cond _
            (SortedCircuit.castSort (boolExtAlgebra (linearFuncAlgebra 𝒜))
              (P.mkCirc_gateSort_muxCtx hn ⟨kv, by omega⟩ u)
              ((P.mkCirc n hn).evalGate (linearFuncAlgebra 𝒜) x
                (P.eTag (.muxCtx ⟨kv, by omega⟩), u)))
            (SortedCircuit.castSort (boolExtAlgebra (linearFuncAlgebra 𝒜))
              (P.mkCirc_gateSort_muxCtx hn ⟨kv, by omega⟩ u)
              ((P.mkCirc n hn).evalGate (linearFuncAlgebra 𝒜) x
                (P.eTag (.muxCtx ⟨kv, by omega⟩), u))) from by
          congr 1
          · exact castSort_evalGate_congr P 𝒜 hn x hc2
              (by rw [hc2, P.mkCirc_gateSort_muxCtx]) (P.mkCirc_gateSort_muxCtx hn _ _)
          · exact castSort_evalGate_congr P 𝒜 hn x hc1
              (by rw [hc1, P.mkCirc_gateSort_muxCtx])
              (P.mkCirc_gateSort_muxCtx hn _ _)).trans ?_
        refine (Bool.cond_self _ _).trans (ih (by omega) ?_)
        have hne : j ≠ P.eOp op := fun h => hsc (by rw [h, P.eOp.symm_apply_apply]; exact hs)
        have hne' : kv ≠ (P.eOp op).val := fun h => hne (Fin.ext h)
        change (P.eOp op).val < kv
        change (P.eOp op).val < kv + 1 at hk
        omega

/-- **Theorem 6.1 (`thm-kll`, Krebs–Limaye–Ludwig)**: For every finite ranked alphabet `Σ` with
non-empty term language `T(Σ)`, there exists a single DLOGTIME-uniform `ℱ(𝒜)-NC¹` circuit family
over `(ℬ, ℱ(𝒜))` (independent of the algebra `𝒜`) that evaluates any expression `t : Term σ`
(encoded as a binary string via `encodeWordBits _ t.toTokens`) to `t.eval 𝒜` for every algebra
`𝒜 : Algebra σ`. -/
theorem alg_eval_in_uniform_nc1 (σ : RankedAlphabet) [Nonempty (Term σ)] :
    ∃ F : UniformAlgNC1Family (tslpSignature σ) (some .term),
      ∀ (𝒜 : Algebra σ) (t : Term σ),
        let w := t.toTokens
        let hn : 0 < w.length * wordBitWidth (SortedTermToken σ.toSortedSignature) :=
          Nat.mul_pos t.toSortedTerm.toTokens_length_pos (wordBitWidth_pos _)
        (F.eval (linearFuncAlgebra 𝒜) hn
          (encodeWordBits (SortedTermToken σ.toSortedSignature) w) : 𝒜.Carrier) = t.eval 𝒜 := by
  obtain ⟨f₀, hf0⟩ := exists_rank_zero_of_term (Classical.arbitrary (Term σ))
  by_cases hpos_rank : ∃ f₁ : σ.Sym, 0 < σ.rank f₁
  · obtain ⟨f₁, hf1⟩ := hpos_rank
    let A := SortedTermToken σ.toSortedSignature
    obtain ⟨D_w, I_w, hI_w, hmap_w⟩ := Term.balancedTSLPTree_fomComputable σ
    let I_tree_raw := I_w.comp (decodeWordBitsInterp A)
    let I_tree := I_tree_raw.makeAdmissible
    have hI_tree : I_tree.Admissible := I_tree_raw.makeAdmissible_admissible
    have hmap_tree : ∀ (t : Term σ),
        let hn : 0 < t.toTokens.length * wordBitWidth A :=
          Nat.mul_pos t.toSortedTerm.toTokens_length_pos (wordBitWidth_pos A)
        I_tree.map hI_tree (boolWordOrderedStruct hn (encodeWordBits A t.toTokens)) =
          t.balancedTSLPTree.toAncOrderedStruct := by
      intro t hn
      let M := boolWordOrderedStruct hn (encodeWordBits A t.toTokens)
      obtain ⟨hdpos, hdmap⟩ := decodeWordBitsInterp_map A t.toTokens
        t.toSortedTerm.toTokens_length_pos
      have hpos_comp : 0 < I_tree_raw.card M :=
        (I_w.exists_unrank_comp (decodeWordBitsInterp A) M hdpos).1.symm ▸ hI_w _
      rw [I_tree_raw.map_makeAdmissible_eq M hpos_comp]
      have hmc := I_w.map_comp (decodeWordBitsInterp A) M hdpos (hI_w _)
      dsimp only at hmc
      refine hmc.trans ?_
      have hw_eq : (decodeWordBitsInterp A).mapOfPos M hdpos = t.toWordOrderedStruct := hdmap
      have hP : ∃ t' : Term σ, (decodeWordBitsInterp A).mapOfPos M hdpos = t'.toWordOrderedStruct :=
        ⟨t, hw_eq⟩
      have hm := hmap_w _ hP
      refine hm.trans ?_
      have ht_eq : (Classical.choose hP).toWordOrderedStruct = t.toWordOrderedStruct :=
        (Classical.choose_spec hP).symm.trans hw_eq
      have hteq : Classical.choose hP = t := term_eq_of_toWordOrderedStruct_eq ht_eq
      dsimp only; rw [hteq]
    obtain ⟨_, C_d, _, hNF_B⟩ := normalFormHierDef_fomComputable σ.maxRank σ.Sym
    have htree_depth : ∀ t : Term σ,
        t.balancedTSLPTree.dagDepth t.balancedTSLPTree.acyclic ≤ C_d * (Nat.log 2 t.size + 1) := by
      intro t
      have h1 := (hNF_B t.toTree).2.1
      conv_rhs at h1 => rw [t.toSortedTerm_size]
      rw [t.balancedTSLPTree_dagDepth]; exact h1
    let P : AlgEvalParams σ :=
      { f₀ := f₀, hf0 := hf0, f₁ := f₁, hf1 := hf1, C_d := C_d, D_tree := D_w * 1,
        I_tree := I_tree }
    refine ⟨P.toFamily, fun 𝒜 t => ?_⟩
    let w := t.toTokens
    have hw_len : 0 < w.length := t.toSortedTerm.toTokens_length_pos
    let n := w.length * wordBitWidth A
    have hn : 0 < n := Nat.mul_pos hw_len (wordBitWidth_pos A)
    have hn2 : 2 ≤ n := by have := two_le_wordBitWidth A; dsimp only [n]; nlinarith
    have hne1 : n ≠ 1 := by omega
    let x := encodeWordBits A w
    let C := P.mkCirc n hn
    let T' := t.balancedTSLPTree
    let mT := t.toTree.arbNormalFormHierDef.patCodes.card
    have hex_path : ∀ v : Fin mT, ∃ ρ : List (Fin P.K),
        T'.follow T'.root ρ = some v ∧ ρ.length < P.D_max n := by
      have hroot_path : ∀ v : Fin mT, ∃ ρ : List (Fin P.K), T'.follow T'.root ρ = some v := by
        intro v
        have hanc := T'.root_anc v
        induction hanc with
        | refl => exact ⟨[], rfl⟩
        | tail _ e ih =>
            obtain ⟨ρ, hρ⟩ := ih; obtain ⟨d, hd⟩ := e
            exact ⟨ρ ++ [d], by
              rw [KOrderedGraph.follow_append, hρ]; simp [KOrderedGraph.follow_cons, hd]⟩
      intro v
      obtain ⟨ρ, hρ⟩ := hroot_path v
      have hlen1 := T'.length_le_dagDepth_of_follow T'.acyclic hρ
      have hlen2 := htree_depth t
      have hsz_le : t.size ≤ n :=
        le_trans (term_size_le_tokens_len t) (Nat.le_mul_of_pos_right _ (wordBitWidth_pos A))
      have hlog_le : Nat.log 2 t.size ≤ bitWidth n :=
        (Nat.log_mono_right hsz_le).trans (log2_le_bitWidth hn2)
      refine ⟨ρ, hρ, ?_⟩
      have h12 : ρ.length ≤ C_d * (bitWidth n + 1) :=
        hlen1.trans (hlen2.trans (Nat.mul_le_mul_left C_d (Nat.add_le_add_right hlog_le 1)))
      rw [Nat.mul_add, mul_one] at h12
      rw [AlgEvalParams.D_max_eq]; dsimp only [P]; omega
    let nodePath : Fin mT → List (Fin P.K) := fun v => Classical.choose (hex_path v)
    have hnodePath : ∀ v, T'.follow T'.root (nodePath v) = some v ∧
        (nodePath v).length < P.D_max n := fun v => Classical.choose_spec (hex_path v)
    have hnodePath_uniq : ∀ v ρ, T'.follow T'.root ρ = some v → ρ = nodePath v := by
      intro v ρ hρ
      have h1 := (follow_root_iff_ancCount T' ρ v).mp hρ
      have h2 := (follow_root_iff_ancCount T' (nodePath v) v).mp (hnodePath v).1
      refine List.ext_getElem (by omega) fun j hj1 hj2 => ?_
      obtain ⟨a₁, c₁, ha1v, hc1v, ha1c, hs1⟩ := h1.2 j hj1
      obtain ⟨a₂, c₂, ha2v, hc2v, ha2c, hs2⟩ := h2.2 j hj2
      have ha_eq : a₁ = a₂ := anc_eq_of_ancCount_eq T' ha1v ha2v (by omega)
      subst ha_eq
      have hc1_cnt := ancCount_succ T' hs1
      have hc2_cnt := ancCount_succ T' hs2
      have hc_eq : c₁ = c₂ := anc_eq_of_ancCount_eq T' hc1v hc2v (by omega)
      subst hc_eq
      exact T'.edge_disjoint a₁ _ _ c₁ hs1 hs2
    have hnodeCode_lt : ∀ v, addrCode P.K (nodePath v) < n ^ P.H := by
      intro v
      by_cases hnil : nodePath v = []
      · rw [hnil]; simp [Nat.pow_pos hn]
      · exact lt_trans (lt_of_lt_of_le (addrCode_bounds hnil).2
          (Nat.pow_le_pow_right (by decide)
            (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_of_lt (hnodePath v).2)) 1)))
          (P.haddr_lt hn2)
    let nodeTup : Fin mT → Fin P.dim → Fin n := fun v =>
      padTuple (d := P.dim) hn (lexEquiv.symm ⟨addrCode P.K (nodePath v), hnodeCode_lt v⟩)
    have hfirstH_nodeTup : ∀ v, lexRank (P.firstH (nodeTup v)) = addrCode P.K (nodePath v) := by
      intro v
      have h1 : P.firstH (nodeTup v) =
          lexEquiv.symm ⟨addrCode P.K (nodePath v), hnodeCode_lt v⟩ := by
        funext i; simp [AlgEvalParams.firstH_apply, nodeTup, padTuple_apply, i.isLt]
      rw [h1]; exact congrArg Fin.val (lexEquiv.apply_symm_apply _)
    have hnodeTup_root : nodeTup T'.root = P.zTup hn := by
      have hnil : nodePath T'.root = [] := (hnodePath_uniq T'.root [] rfl).symm
      funext i
      by_cases hi : i.val < P.H
      · simp only [nodeTup, padTuple_apply, hi, ↓reduceDIte, AlgEvalParams.zTup_apply]
        have hzero : (lexEquiv.symm ⟨addrCode P.K (nodePath T'.root), hnodeCode_lt T'.root⟩ :
            Fin P.H → Fin n) = fun _ => ⟨0, hn⟩ := lexEquiv.injective (Fin.ext (by
          change (lexEquiv (lexEquiv.symm _)).val = lexRank (fun _ : Fin P.H => (⟨0, hn⟩ : Fin n))
          rw [lexEquiv.apply_symm_apply]
          change addrCode P.K (nodePath T'.root) = lexRank (fun _ : Fin P.H => (⟨0, hn⟩ : Fin n))
          rw [hnil]; simp [lexRank_apply]))
        exact congrFun hzero ⟨i.val, hi⟩
      · simp [nodeTup, padTuple_apply, hi, AlgEvalParams.zTup_apply]
    have hsel_node : ∀ (v : Fin mT) (j : Fin P.M_op),
        (P.bFam.circuit n hn).evalGate x (P.bFam.outTag, P.selPad hn (nodeTup v) j) = true ↔
        T'.label v (.op (P.eOp.symm j)) := by
      intro v j
      have hcomp := P.bFam.computes n hn x
        (Fin.append (P.firstH (nodeTup v)) (colorTuple n hn P.M_op j))
      refine hcomp.trans ?_
      let _ := wordStructOfFun n x
      simp only [AlgEvalParams.wordPathOpFOM_eq, FOMFormula.realize_iOr, FOMFormula.realize_and,
        realize_isColorTupleFOM_of_ge_two hn2, FOMFormula.realize_relabel]
      have hcomp_l : (Fin.append (P.firstH (nodeTup v)) (colorTuple n hn P.M_op j) ∘
          Fin.castAdd P.C_op) = P.firstH (nodeTup v) := funext fun i => Fin.append_left _ _ i
      have hcomp_r : (fun a : Fin P.C_op => Fin.append (P.firstH (nodeTup v))
          (colorTuple n hn P.M_op j) (Fin.natAdd P.H a)) = colorTuple n hn P.M_op j :=
        funext fun a => Fin.append_right _ _ a
      simp_rw [hcomp_l, hcomp_r]
      constructor
      · rintro ⟨op, hcol, hpath⟩
        have hop : op = P.eOp.symm j := by
          have := colorTuple_injective hn2 hcol.symm
          exact P.eOp.injective (this.trans (P.eOp.apply_symm_apply j).symm)
        subst hop
        obtain ⟨ρ, v', hc, hfol, hlab⟩ :=
          (realize_wordPathHasSpecificOpFOM I_tree hI_tree P.H _ hn x T' (hmap_tree t)
            (P.firstH (nodeTup v))).mp hpath
        have hρ_eq : ρ = nodePath v := addrCode_injective P.K (hc.trans (hfirstH_nodeTup v))
        subst hρ_eq
        have hv_eq : v' = v := Option.some.inj (hfol.symm.trans (hnodePath v).1)
        rwa [hv_eq] at hlab
      · intro hlab
        refine ⟨P.eOp.symm j, by rw [P.eOp.apply_symm_apply], ?_⟩
        exact (realize_wordPathHasSpecificOpFOM I_tree hI_tree P.H _ hn x T' (hmap_tree t)
          (P.firstH (nodeTup v))).mpr
          ⟨nodePath v, v, (hfirstH_nodeTup v).symm, (hnodePath v).1, hlab⟩
    let val : ∀ s : TslpSort, Fin mT → (linearFuncAlgebra 𝒜).Carrier s :=
      fun s v => match s with
        | .term => SortedCircuit.castSort (boolExtAlgebra (linearFuncAlgebra 𝒜))
            (P.mkCirc_gateSort_muxTerm hn (Fin.last P.M_op) (nodeTup v))
            (C.evalGate (linearFuncAlgebra 𝒜) x (P.eTag (.muxTerm (Fin.last P.M_op)), nodeTup v))
        | .ctx => SortedCircuit.castSort (boolExtAlgebra (linearFuncAlgebra 𝒜))
            (P.mkCirc_gateSort_muxCtx hn (Fin.last P.M_op) (nodeTup v))
            (C.evalGate (linearFuncAlgebra 𝒜) x (P.eTag (.muxCtx (Fin.last P.M_op)), nodeTup v))
    have hval_step : ∀ (v : Fin mT) (op : TslpOp σ),
        T'.label v (.op op) → ∀ (ch : Fin ((tslpSignature σ).arity op) → Fin mT),
        (∀ i : Fin ((tslpSignature σ).arity op),
          T'.succ v ⟨i.val, lt_of_lt_of_le i.isLt
            (((tslpSignature σ).arity_le_maxRank op).trans (Nat.le_max_right 1 _))⟩ = some (ch i)) →
        val ((tslpSignature σ).outSort op) v =
          (linearFuncAlgebra 𝒜).evalOp op fun i => val ((tslpSignature σ).argSort op i) (ch i) := by
      intro v op hlab ch hch
      have hhex : 2 ≤ n ∧ ∃ ρ : List (Fin P.K),
          addrCode P.K ρ = lexRank (P.firstH (nodeTup v)) ∧ ρ.length < P.D_max n :=
        ⟨hn2, nodePath v, (hfirstH_nodeTup v).symm, (hnodePath v).2⟩
      have hsel_v : ∀ j : Fin P.M_op,
          (P.bFam.circuit n hn).evalGate x (P.bFam.outTag, P.selPad hn (nodeTup v) j) = true ↔
            j = P.eOp op := fun j =>
        (hsel_node v j).trans
          ⟨fun h => P.eOp.symm.injective
            ((t.balancedTSLPTree_label_unique v h hlab).trans (P.eOp.symm_apply_apply op).symm),
           fun h => by rw [h, P.eOp.symm_apply_apply]; exact hlab⟩
      have hchild_eq : ∀ i : Fin ((tslpSignature σ).arity op),
          P.childPad hn (nodeTup v) ⟨i.val, lt_of_lt_of_le i.isLt
            (((tslpSignature σ).arity_le_maxRank op).trans (Nat.le_max_right 1 _))⟩ hhex =
          nodeTup (ch i) := by
        intro i
        let dK : Fin P.K := ⟨i.val, lt_of_lt_of_le i.isLt
          (((tslpSignature σ).arity_le_maxRank op).trans (Nat.le_max_right 1 _))⟩
        have hρ_eq : Classical.choose hhex.2 = nodePath v :=
          addrCode_injective P.K ((Classical.choose_spec hhex.2).1.trans (hfirstH_nodeTup v))
        have hch_path : nodePath (ch i) = nodePath v ++ [dK] :=
          (hnodePath_uniq (ch i) (nodePath v ++ [dK]) (by
            rw [KOrderedGraph.follow_append, (hnodePath v).1, Option.bind_some]
            rw [KOrderedGraph.follow_singleton]; dsimp only [dK]
            rw [hch i])).symm
        funext r
        by_cases hr : r.val < P.H
        · rw [P.childPad_apply]
          simp only [nodeTup, padTuple_apply, hr, ↓reduceDIte]
          have h1 : addrCode P.K (Classical.choose hhex.2 ++ [dK]) =
              addrCode P.K (nodePath (ch i)) := by rw [hρ_eq, hch_path]
          have hfin : (⟨addrCode P.K (Classical.choose hhex.2 ++ [dK]),
              P.childAddr_lt dK hhex⟩ : Fin (n ^ P.H)) =
              ⟨addrCode P.K (nodePath (ch i)), hnodeCode_lt (ch i)⟩ := Fin.ext h1
          exact congrFun (congrArg lexEquiv.symm hfin) ⟨r.val, hr⟩
        · rw [P.childPad_apply]; simp [nodeTup, padTuple_apply, hr]
      have hop_eval := C.evalGate_op (linearFuncAlgebra 𝒜) x
        (g := (P.eTag (.opGate (P.eOp op)), nodeTup v)) (op := .algOp op)
        (P.mkCirc_gateLabel_opGate hn op (nodeTup v))
        (by rw [P.mkCirc_gateSort_opGate, Equiv.symm_apply_apply]; rfl)
      have hcast_op : ∀ (s : TslpSort) (hs : (tslpSignature σ).outSort op = s),
          SortedCircuit.castSort (boolExtAlgebra (linearFuncAlgebra 𝒜)) (s₂ := some s)
            (by rw [P.mkCirc_gateSort_opGate, Equiv.symm_apply_apply, hs])
            (C.evalGate (linearFuncAlgebra 𝒜) x (P.eTag (.opGate (P.eOp op)), nodeTup v)) =
          SortedCircuit.castSort (linearFuncAlgebra 𝒜) hs
            ((linearFuncAlgebra 𝒜).evalOp op fun i =>
              val ((tslpSignature σ).argSort op i) (ch i)) := by
        intro s hs; subst hs
        rw [hop_eval]; refine (castSort_cancel 𝒜 _ _ _).trans ?_
        change (linearFuncAlgebra 𝒜).evalOp op (fun i =>
            SortedCircuit.castSort (boolExtAlgebra (linearFuncAlgebra 𝒜))
              (s₂ := some ((tslpSignature σ).argSort op i)) _
              (C.evalGate (linearFuncAlgebra 𝒜) x
                (C.child (P.eTag (.opGate (P.eOp op)), nodeTup v) ⟨i.val, _⟩))) = _
        congr 1; funext i
        have hchild_g :
            (P.mkCirc n hn).child (P.eTag (.opGate (P.eOp op)), nodeTup v)
              ⟨i.val, lt_of_lt_of_le i.isLt
                (((tslpSignature σ).arity_le_maxRank op).trans (Nat.le_max_right 3 _))⟩ =
            (match (tslpSignature σ).argSort op i with
              | .term => P.eTag (.muxTerm (Fin.last P.M_op))
              | .ctx => P.eTag (.muxCtx (Fin.last P.M_op)), nodeTup (ch i)) :=
          (P.mkCirc_child_opGate hn op (nodeTup v) i hhex).trans (Prod.ext rfl (hchild_eq i))
        suffices harg : ∀ (sa : TslpSort) (hsa : (tslpSignature σ).argSort op i = sa),
            SortedCircuit.castSort (boolExtAlgebra (linearFuncAlgebra 𝒜)) (s₂ := some sa)
              (by rw [← hsa]; exact (C.child_ok _ _ (P.mkCirc_gateLabel_opGate hn op (nodeTup v))
                i).2)
              (C.evalGate (linearFuncAlgebra 𝒜) x
                (C.child (P.eTag (.opGate (P.eOp op)), nodeTup v) ⟨i.val,
                  lt_of_lt_of_le i.isLt (((tslpSignature σ).arity_le_maxRank op).trans
                    (Nat.le_max_right 3 _))⟩)) = val sa (ch i) from
          harg _ rfl
        intro sa hsa; rw [hsa] at hchild_g
        cases sa with
        | term =>
            exact castSort_evalGate_congr P 𝒜 hn x hchild_g _ (P.mkCirc_gateSort_muxTerm hn _ _)
        | ctx =>
            exact castSort_evalGate_congr P 𝒜 hn x hchild_g _ (P.mkCirc_gateSort_muxCtx hn _ _)
      suffices haux : ∀ (s : TslpSort) (hs : (tslpSignature σ).outSort op = s),
          val s v = SortedCircuit.castSort (linearFuncAlgebra 𝒜) hs
            ((linearFuncAlgebra 𝒜).evalOp op fun i =>
              val ((tslpSignature σ).argSort op i) (ch i)) from haux _ rfl
      intro s hs
      cases s with
      | term =>
          exact (muxTerm_eq P 𝒜 hn hne1 x (nodeTup v) op hs hsel_v
            (Fin.last P.M_op) (P.eOp op).isLt).trans (hcast_op .term hs)
      | ctx =>
          exact (muxCtx_eq P 𝒜 hn hne1 x (nodeTup v) op hs hsel_v
            (Fin.last P.M_op) (P.eOp op).isLt).trans (hcast_op .ctx hs)
    obtain ⟨e⟩ := t.balancedTSLPTree_iso_balancedTerm
    have hroot_eq : e.toEquiv.symm ⟨0, t.balancedTerm.size_pos⟩ = T'.root := by
      by_contra hne
      obtain ⟨u, ⟨d, hd⟩, _⟩ := T'.unique_parent (e.toEquiv.symm ⟨0, t.balancedTerm.size_pos⟩) hne
      have hdlt : d.val < (tslpSignature σ).maxRank := by
        by_contra hge
        exact Option.some_ne_none _ (hd.symm.trans (tslp_no_extra T' u d hge))
      have hsucc_proj : (SortedCircuit.projCircuitTree T' (tslp_no_extra T')).succ u ⟨d.val, hdlt⟩ =
          some (e.toEquiv.symm ⟨0, t.balancedTerm.size_pos⟩) := by
        rw [SortedCircuit.projCircuitTree_succ]; exact hd
      have hsucc_term := (e.map_succ u ⟨d.val, hdlt⟩ _).mp hsucc_proj
      simp only [Equiv.apply_symm_apply] at hsucc_term
      exact t.balancedTerm.toTree.root_no_parent (e.toEquiv u) ⟨d.val, hdlt⟩ hsucc_term
    have heval := eval_of_term_embed (linearFuncAlgebra 𝒜) T' val hval_step t.balancedTerm
      e.toEquiv.symm
      (fun z op hop => by
        have h1 := (e.map_label (e.toEquiv.symm z) op).mpr
          (by rw [Equiv.apply_symm_apply, SortedTerm.toTree_label]; exact hop)
        rwa [SortedCircuit.projCircuitTree_label] at h1)
      (fun z j z' hj => by
        have h1 := (e.map_succ (e.toEquiv.symm z) j (e.toEquiv.symm z')).mpr
          (by rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, SortedTerm.toTree_succ]; exact hj)
        rwa [SortedCircuit.projCircuitTree_succ] at h1)
    rw [hroot_eq, t.balancedTerm_eval 𝒜] at heval
    refine (P.toFamily_eval 𝒜 hn x).trans ?_
    change val .term T'.root = t.eval 𝒜 at heval
    dsimp only [val] at heval
    rwa [hnodeTup_root] at heval
  · push Not at hpos_rank
    exact alg_eval_in_uniform_nc1_rank_zero σ f₀ (fun f => Nat.eq_zero_of_le_zero (hpos_rank f))

/-! ### Unconditional non-degenerate witness for Theorem 6.1 -/

/-- Two-symbol ranked alphabet `{0, 1}` with constant `0` and binary operator `1`. -/
@[expose] def addConstSig : RankedAlphabet where
  Sym := Fin 2
  rank i := if i.val = 0 then 0 else 2

/-- Witness algebra `(ℕ, 1, +)` over `addConstSig`. -/
@[expose] def addConstAlg : Algebra addConstSig where
  Carrier := ℕ
  evalSym i args := if h : i.val = 0 then 1 else args ⟨0, by simp [addConstSig, h]⟩ +
    args ⟨1, by simp [addConstSig, h]⟩

/-- Size-5 witness term `(1 + 1) + 1` over `addConstSig`. -/
@[expose] def addConstTerm : Term addConstSig :=
  .node (1 : Fin 2) (fun i =>
    if i.val = 0 then .node (1 : Fin 2) (fun _ => .node (0 : Fin 2) Fin.elim0)
    else .node (0 : Fin 2) Fin.elim0)

/-- Unconditional non-degenerate witness for Theorem 6.1 (`alg_eval_in_uniform_nc1`): on the
binary-addition + unit-constant algebra `(ℕ, 1, +)`, the DLOGTIME-uniform `ℱ(𝒜)-NC¹` circuit family
evaluates the size-5 term `(1 + 1) + 1` to `3`. -/
theorem alg_eval_in_uniform_nc1_witness :
    ∃ F : UniformAlgNC1Family (tslpSignature addConstSig) (some .term),
      let w := addConstTerm.toTokens
      let hn : 0 < w.length * wordBitWidth (SortedTermToken addConstSig.toSortedSignature) :=
        Nat.mul_pos addConstTerm.toSortedTerm.toTokens_length_pos (wordBitWidth_pos _)
      (F.eval (linearFuncAlgebra addConstAlg) hn
        (encodeWordBits (SortedTermToken addConstSig.toSortedSignature) w) :
          addConstAlg.Carrier) = (3 : ℕ) := by
  let _ : Nonempty (Term addConstSig) := ⟨addConstTerm⟩
  obtain ⟨F, hF⟩ := alg_eval_in_uniform_nc1 addConstSig
  have hev : addConstTerm.eval addConstAlg = (3 : ℕ) := by
    simp [addConstTerm, addConstAlg, addConstSig, Term.eval_node]
  exact ⟨F, (hF addConstAlg addConstTerm).trans hev⟩

end AlgEvalNC1

end Papers.arxiv_1704_08705
