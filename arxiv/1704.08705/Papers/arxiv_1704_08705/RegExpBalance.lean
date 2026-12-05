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

public import Papers.arxiv_1704_08705.RegExpSpec

/-!
# Regular Expression Balancing in FOM and DLOGTIME-Uniform TC⁰ (Theorem 6.2)

Formalizes **Theorem 6.2 (`theorem-reg-exp`)** of Ganardi and Lohrey, *A universal tree balancing
theorem* (`arXiv:1704.08705`, Section 6.2):

* Given any regular expression `t : Term (regExpSig α)` of size `n` over a finite alphabet `α`,
  one can compute in FOM (hence DLOGTIME-uniform `TC⁰`) an equivalent copy-free circuit
  `t.balancedRegExpCircuit` over `regExpAlgebra α` (Mathlib's `Language α`) in EC-representation of
  size `O(n / log n)` and depth `O(log n)` (`regExp_balance_fom`, `regExp_balance_tc0`).
* Includes a concrete unconditional non-degenerate witness on a size-6 regular expression over
  `Fin 2` (`regExp_balance_witness`).
-/

public section

namespace Papers.arxiv_1704_08705

open scoped Computability
open FirstOrder Language Structure
open Cslib.Logic.WordMSO (wordLanguage)

section RegExpBalance

/-! ### Semantic correctness of `regExpNodeSpec` via Kleene algebra closure identities -/

private theorem regExp_eval_invariant {α : Type*} [Fintype α] [DecidableEq α] {c d : ℕ}
    (C : SortedCircuit (tslpSignature (regExpSig α))) (hcf : C.CopyFree)
    (hout : C.gateSort C.out = .term) (hdep : C.depth ≤ c * Nat.log 2 C.size + d) :
    let S := regExpNodeSpec α c d
    let ev : (v : Fin C.size) → (col : RegColor) → S.active (S.kindOf C v) col = true →
        Language α := S.evalAt (regExpAlgebra α) C hcf hout hdep
    ∀ u : Fin C.size,
      (∀ (hs : C.gateSort u = .term) (hact : S.active (S.kindOf C u) .v0 = true),
        ev u .v0 hact =
          SortedCircuit.castSort (linearFuncAlgebra (regExpAlgebra α)) hs
            (C.evalGate (linearFuncAlgebra (regExpAlgebra α)) u)) ∧
      (∀ (hs : C.gateSort u = .ctx) (_h1 : ¬ CompReach C (regStarOp α) u)
          (ha : S.active (S.kindOf C u) .ca = true)
          (hb : S.active (S.kindOf C u) .cb = true)
          (hc : S.active (S.kindOf C u) .cc = true) (x : Language α),
        (SortedCircuit.castSort (linearFuncAlgebra (regExpAlgebra α)) hs
          (C.evalGate (linearFuncAlgebra (regExpAlgebra α)) u)).toFun x =
          evalRegV1 (ev u .ca ha) (ev u .cb hb) (ev u .cc hc) x) ∧
      (∀ (hs : C.gateSort u = .ctx) (_h2 : CompReach C (regStarOp α) u)
          (ha : S.active (S.kindOf C u) .ca = true)
          (hb : S.active (S.kindOf C u) .cb = true)
          (hc : S.active (S.kindOf C u) .cc = true)
          (hp : S.active (S.kindOf C u) .cp = true)
          (hq : S.active (S.kindOf C u) .cq = true)
          (hd : S.active (S.kindOf C u) .cd = true) (x : Language α),
        (SortedCircuit.castSort (linearFuncAlgebra (regExpAlgebra α)) hs
          (C.evalGate (linearFuncAlgebra (regExpAlgebra α)) u)).toFun x =
          evalRegV2 (ev u .ca ha) (ev u .cb hb) (ev u .cc hc)
            (ev u .cp hp) (ev u .cq hq) (ev u .cd hd) x) := by
  intro S ev u
  have hcast_rfl : ∀ {s₁ s₂ : TslpSort} (h₁ : s₁ = s₂) (h₂ : s₂ = s₁)
      (v : (linearFuncAlgebra (regExpAlgebra α)).Carrier s₂),
      SortedCircuit.castSort (linearFuncAlgebra (regExpAlgebra α)) h₁
        (SortedCircuit.castSort (linearFuncAlgebra (regExpAlgebra α)) h₂ v) = v := by
    rintro _ _ rfl _ _; rfl
  have hev_copy : ∀ {v : Fin C.size} {col : RegColor}
      (hact : S.active (S.kindOf C v) col = true)
      (hgl : S.gateLab (S.kindOf C v) col = .copy)
      {v' : Fin C.size} {col' : RegColor} {hact' : S.active (S.kindOf C v') col' = true}
      (hs0 : (S.outCircuit C hcf hout hdep).graph.succ (S.nodeOf C hcf hout hdep v col hact)
        ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)⟩ =
        some (S.nodeOf C hcf hout hdep v' col' hact')),
      ev v col hact = ev v' col' hact' := by
    intro v col hact hgl v' col' hact' hs0
    exact (S.evalAt_copy (regExpAlgebra α) C hcf hout hdep hact hgl _ hs0).trans
      (S.evalAt_eq_evalGate (regExpAlgebra α) C hcf hout hdep v' col' hact').symm
  have hev_const0 : ∀ {v : Fin C.size} {col : RegColor} (f : (regExpSig α).Sym)
      (hr0 : (regExpSig α).rank f = 0)
      (hact : S.active (S.kindOf C v) col = true)
      (hgl : S.gateLab (S.kindOf C v) col = .op f),
      ev v col hact = (regExpAlgebra α).evalSym f (fun i => absurd i.isLt (by omega)) := by
    intro v col f hr0 hact hgl
    dsimp only [ev]
    rw [S.evalAt_op (regExpAlgebra α) C hcf hout hdep hact f hgl
      (fun i => absurd i.isLt (by omega)) (fun i => absurd i.isLt (by omega))]
    congr 1; funext i; exact absurd i.isLt (by omega)
  have hev_op1 : ∀ {v : Fin C.size} {col : RegColor} (f : (regExpSig α).Sym)
      (hr1 : (regExpSig α).rank f = 1)
      (hact : S.active (S.kindOf C v) col = true)
      (hgl : S.gateLab (S.kindOf C v) col = .op f)
      {v0 : Fin C.size} {col0 : RegColor} {hact0 : S.active (S.kindOf C v0) col0 = true}
      (hs0 : (S.outCircuit C hcf hout hdep).graph.succ (S.nodeOf C hcf hout hdep v col hact)
        (regO0 α) = some (S.nodeOf C hcf hout hdep v0 col0 hact0)),
      ev v col hact = (regExpAlgebra α).evalSym f (fun _ => ev v0 col0 hact0) := by
    intro v col f hr1 hact hgl v0 col0 hact0 hs0
    dsimp only [ev]
    rw [S.evalAt_op (regExpAlgebra α) C hcf hout hdep hact f hgl (fun _ => _) fun i => by
      have hi : i.val = 0 := by have := i.isLt; omega
      have heq : (⟨i.val, lt_of_lt_of_le i.isLt
          (((regExpSig α).toSortedSignature.arity_le_maxRank f).trans (Nat.le_max_right _ _))⟩ :
          Fin (max 1 (regExpSig α).toSortedSignature.maxRank)) = regO0 α := Fin.ext hi
      rw [heq]; exact hs0]
    congr 1; funext _
    exact (S.evalAt_eq_evalGate (regExpAlgebra α) C hcf hout hdep v0 col0 hact0).symm
  have hev_op2 : ∀ {v : Fin C.size} {col : RegColor} (f : (regExpSig α).Sym)
      (hr2 : (regExpSig α).rank f = 2)
      (hact : S.active (S.kindOf C v) col = true)
      (hgl : S.gateLab (S.kindOf C v) col = .op f)
      {v0 v1 : Fin C.size} {col0 col1 : RegColor}
      {hact0 : S.active (S.kindOf C v0) col0 = true}
      {hact1 : S.active (S.kindOf C v1) col1 = true}
      (hs0 : (S.outCircuit C hcf hout hdep).graph.succ (S.nodeOf C hcf hout hdep v col hact)
        (regO0 α) = some (S.nodeOf C hcf hout hdep v0 col0 hact0))
      (hs1 : (S.outCircuit C hcf hout hdep).graph.succ (S.nodeOf C hcf hout hdep v col hact)
        (regO1 α) = some (S.nodeOf C hcf hout hdep v1 col1 hact1)),
      ev v col hact = (regExpAlgebra α).evalSym f (fun i =>
        if i.val = 0 then ev v0 col0 hact0 else ev v1 col1 hact1) := by
    intro v col f hr2 hact hgl v0 v1 col0 col1 hact0 hact1 hs0 hs1
    dsimp only [ev]
    rw [S.evalAt_op (regExpAlgebra α) C hcf hout hdep hact f hgl
      (fun i => if i.val = 0 then S.nodeOf C hcf hout hdep v0 col0 hact0
        else S.nodeOf C hcf hout hdep v1 col1 hact1) fun i => by
      by_cases hi : i.val = 0
      · simp only [hi, ↓reduceIte]; exact hs0
      · simp only [hi, ↓reduceIte]
        have hi1 : i.val = 1 := by have := i.isLt; omega
        have heq : (⟨i.val, lt_of_lt_of_le i.isLt
            (((regExpSig α).toSortedSignature.arity_le_maxRank f).trans (Nat.le_max_right _ _))⟩ :
            Fin (max 1 (regExpSig α).toSortedSignature.maxRank)) = regO1 α := Fin.ext hi1
        rw [heq]; exact hs1]
    congr 1; funext i; by_cases hi : i.val = 0
    · simp only [eq_true hi, ↓reduceIte]
      have h0 : ∀ w, w = S.nodeOf C hcf hout hdep v0 col0 hact0 →
          (S.outCircuit C hcf hout hdep).evalGate (regExpAlgebra α).toSortedAlgebra w =
            S.evalAt (regExpAlgebra α) C hcf hout hdep v0 col0 hact0 := by
        rintro _ rfl
        exact (S.evalAt_eq_evalGate (regExpAlgebra α) C hcf hout hdep v0 col0 hact0).symm
      exact h0 _ (ite_eq_left_of_eq_true _ _ (eq_true hi))
    · simp only [eq_false hi, ↓reduceIte]
      have h1 : ∀ w, w = S.nodeOf C hcf hout hdep v1 col1 hact1 →
          (S.outCircuit C hcf hout hdep).evalGate (regExpAlgebra α).toSortedAlgebra w =
            S.evalAt (regExpAlgebra α) C hcf hout hdep v1 col1 hact1 := by
        rintro _ rfl
        exact (S.evalAt_eq_evalGate (regExpAlgebra α) C hcf hout hdep v1 col1 hact1).symm
      exact h1 _ (ite_eq_right_of_eq_false _ _ (eq_false hi))
  have hstar_eval : ∀ w : Language α,
      (regExpAlgebra α).evalSym RegExpSym.star (fun _ => w) = (w∗ : Language α) := fun _ => rfl
  have hunion_eval : ∀ w0 w1 : Language α,
      (regExpAlgebra α).evalSym RegExpSym.union (fun i => if i.val = 0 then w0 else w1) =
        (w0 + w1 : Language α) := fun _ _ => rfl
  have hconcat_eval : ∀ w0 w1 : Language α,
      (regExpAlgebra α).evalSym RegExpSym.concat (fun i => if i.val = 0 then w0 else w1) =
        (w0 * w1 : Language α) := fun _ _ => rfl
  have heps_eval : ∀ f : Fin ((regExpSig α).rank RegExpSym.eps) → (regExpAlgebra α).Carrier,
      (regExpAlgebra α).evalSym RegExpSym.eps f = (1 : Language α) := fun _ => rfl
  have hempty_eval : ∀ f : Fin ((regExpSig α).rank RegExpSym.empty) → (regExpAlgebra α).Carrier,
      (regExpAlgebra α).evalSym RegExpSym.empty f = (0 : Language α) := fun _ => rfl
  induction u using (C.graph.isAcyclic_iff_wf.mp C.acyclic).induction with
  | h u ih =>
      cases hl : C.gateLabel u with
      | copy => exact absurd hl (hcf u)
      | op op =>
          have hwt := C.wellTyped u; rw [hl] at hwt
          cases op with
          | termOp f =>
              refine ⟨fun hs hact => ?_,
                fun hs => (by simp only [hs, tslpSignature_outSort_termOp] at hwt; cases hwt.1),
                fun hs => (by simp only [hs, tslpSignature_outSort_termOp] at hwt; cases hwt.1)⟩
              have hku : S.kindOf C u = .termOp f := regExpNodeSpec_kindOf_termOp C hl
              have hch : ∀ i : Fin ((regExpSig α).rank f),
                  ∃ v, C.graph.succ u ⟨i.val, lt_of_lt_of_le i.isLt
                    (((tslpSignature (regExpSig α)).arity_le_maxRank (.termOp f)).trans
                      (Nat.le_max_right _ _))⟩ = some v ∧ C.gateSort v = .term := fun i => by
                have hi := hwt.2 ⟨i.val, lt_of_lt_of_le i.isLt
                  (((tslpSignature (regExpSig α)).arity_le_maxRank (.termOp f)).trans
                    (Nat.le_max_right _ _))⟩
                simpa [tslpSignature_arity_termOp, tslpSignature_argSort_termOp, i.isLt] using hi
              let ch : Fin ((regExpSig α).rank f) → Fin C.size := fun i => Classical.choose (hch i)
              have hch_s : ∀ i, C.graph.succ u ⟨i.val, _⟩ = some (ch i) :=
                fun i => (Classical.choose_spec (hch i)).1
              have hch_t : ∀ i, C.gateSort (ch i) = .term :=
                fun i => (Classical.choose_spec (hch i)).2
              have hch_act : ∀ i, S.active (S.kindOf C (ch i)) .v0 = true :=
                fun i => S.term_mainCol_active C hcf hout hdep (ch i) (hch_t i)
              have hC := C.evalGate_op (linearFuncAlgebra (regExpAlgebra α)) u (.termOp f) hl hwt.1
                ch hch_s hch_t
              rw [(congrArg (SortedCircuit.castSort (linearFuncAlgebra (regExpAlgebra α)) hs)
                hC).trans (hcast_rfl hs _ _)]
              change ev u .v0 hact = (regExpAlgebra α).evalSym f fun i =>
                SortedCircuit.castSort (linearFuncAlgebra (regExpAlgebra α)) (hch_t i)
                  (C.evalGate (linearFuncAlgebra (regExpAlgebra α)) (ch i))
              dsimp only [ev]
              rw [S.evalAt_op (regExpAlgebra α) C hcf hout hdep hact f (by rw [hku]; rfl)
                (fun i => S.nodeOf C hcf hout hdep (ch i) .v0 (hch_act i)) (fun i => by
                  refine S.outCircuit_succ_child C hcf hout hdep hact ?_ (hch_s i) (hch_act i)
                  rw [hku]; exact regExpNodeSpec_wire_termOp f i)]
              congr 1; funext i
              rw [← S.evalAt_eq_evalGate]
              exact (ih (ch i) ⟨_, hch_s i⟩).1 (hch_t i) (hch_act i)
          | sub =>
              refine ⟨fun hs hact => ?_,
                fun hs => (by simp only [hs, tslpSignature_outSort_sub] at hwt; cases hwt.1),
                fun hs => (by simp only [hs, tslpSignature_outSort_sub] at hwt; cases hwt.1)⟩
              obtain ⟨p, x, hp, hps, hx, hxs⟩ := regCircuit_sub_children C hl
              have hC := C.evalGate_op (linearFuncAlgebra (regExpAlgebra α)) u .sub hl hwt.1
                (fun i => if i.val = 0 then p else x)
                (fun i => by
                  fin_cases i
                  · exact (congrArg (C.graph.succ u) (Fin.ext (regD0_val α).symm)).trans hp
                  · exact (congrArg (C.graph.succ u) (Fin.ext (regD1_val α).symm)).trans hx)
                (fun i => by fin_cases i <;> simp [tslpSignature_argSort_sub, hps, hxs])
              rw [(congrArg (SortedCircuit.castSort (linearFuncAlgebra (regExpAlgebra α)) hs)
                hC).trans (hcast_rfl hs _ _)]
              change ev u .v0 hact =
                (SortedCircuit.castSort (linearFuncAlgebra (regExpAlgebra α)) hps
                  (C.evalGate (linearFuncAlgebra (regExpAlgebra α)) p)).toFun
                (SortedCircuit.castSort (linearFuncAlgebra (regExpAlgebra α)) hxs
                  (C.evalGate (linearFuncAlgebra (regExpAlgebra α)) x))
              have hx_act : S.active (S.kindOf C x) .v0 = true :=
                S.term_mainCol_active C hcf hout hdep x hxs
              have hx_ev : ev x .v0 hx_act =
                  SortedCircuit.castSort (linearFuncAlgebra (regExpAlgebra α)) hxs
                    (C.evalGate (linearFuncAlgebra (regExpAlgebra α)) x) :=
                (ih x ⟨regD1 α, hx⟩).1 hxs hx_act
              by_cases hp2 : CompReach C (regStarOp α) p
              · have hku : S.kindOf C u = .nonTerm .subV2 :=
                  regExpNodeSpec_kindOf_subV2 C hl hp hp2
                have ha_p : S.active (S.kindOf C p) .ca = true :=
                  (S.child_valid C hcf hout hdep u .sub_ax (regO0 α) (regD0 α) .ca
                    (by rw [hku]; rfl) (by rw [hku]; rfl)).elim fun p' hp' =>
                    Option.some.inj (hp.symm.trans hp'.1) ▸ hp'.2
                have hb_p : S.active (S.kindOf C p) .cb = true :=
                  (S.child_valid C hcf hout hdep u .sub_axb (regO1 α) (regD0 α) .cb
                    (by rw [hku]; rfl) (by rw [hku]; rfl)).elim fun p' hp' =>
                    Option.some.inj (hp.symm.trans hp'.1) ▸ hp'.2
                have hc_p : S.active (S.kindOf C p) .cc = true :=
                  (S.child_valid C hcf hout hdep u .sub_axbc (regO1 α) (regD0 α) .cc
                    (by rw [hku]; rfl) (by rw [hku]; rfl)).elim fun p' hp' =>
                    Option.some.inj (hp.symm.trans hp'.1) ▸ hp'.2
                have hp_p : S.active (S.kindOf C p) .cp = true :=
                  (S.child_valid C hcf hout hdep u .sub_pstar (regO0 α) (regD0 α) .cp
                    (by rw [hku]; rfl) (by rw [hku]; rfl)).elim fun p' hp' =>
                    Option.some.inj (hp.symm.trans hp'.1) ▸ hp'.2
                have hq_p : S.active (S.kindOf C p) .cq = true :=
                  (S.child_valid C hcf hout hdep u .sub_pstarq (regO1 α) (regD0 α) .cq
                    (by rw [hku]; rfl) (by rw [hku]; rfl)).elim fun p' hp' =>
                    Option.some.inj (hp.symm.trans hp'.1) ▸ hp'.2
                have hd_p : S.active (S.kindOf C p) .cd = true :=
                  (S.child_valid C hcf hout hdep u .v0 (regO1 α) (regD0 α) .cd
                    hact (by rw [hku]; rfl)).elim fun p' hp' =>
                    Option.some.inj (hp.symm.trans hp'.1) ▸ hp'.2
                have h_ax : ev u .sub_ax (by rw [hku]; rfl) = ev p .ca ha_p * ev x .v0 hx_act := by
                  rw [hev_op2 RegExpSym.concat rfl _ (by rw [hku]; rfl)
                    (S.outCircuit_succ_child C hcf hout hdep _ (by rw [hku]; rfl) hp ha_p)
                    (S.outCircuit_succ_child C hcf hout hdep _ (by rw [hku]; rfl) hx hx_act),
                    hconcat_eval]
                have h_axb : ev u .sub_axb (by rw [hku]; rfl) =
                    ev u .sub_ax (by rw [hku]; rfl) * ev p .cb hb_p := by
                  rw [hev_op2 RegExpSym.concat rfl _ (by rw [hku]; rfl)
                    (S.outCircuit_succ_stay C hcf hout hdep _ (by rw [hku]; rfl))
                    (S.outCircuit_succ_child C hcf hout hdep _ (by rw [hku]; rfl) hp hb_p),
                    hconcat_eval]
                have h_axbc : ev u .sub_axbc (by rw [hku]; rfl) =
                    ev u .sub_axb (by rw [hku]; rfl) + ev p .cc hc_p := by
                  rw [hev_op2 RegExpSym.union rfl _ (by rw [hku]; rfl)
                    (S.outCircuit_succ_stay C hcf hout hdep _ (by rw [hku]; rfl))
                    (S.outCircuit_succ_child C hcf hout hdep _ (by rw [hku]; rfl) hp hc_p),
                    hunion_eval]
                have h_star : ev u .sub_star (by rw [hku]; rfl) =
                    (ev u .sub_axbc (by rw [hku]; rfl))∗ := by
                  rw [hev_op1 RegExpSym.star rfl _ (by rw [hku]; rfl)
                    (S.outCircuit_succ_stay C hcf hout hdep _ (by rw [hku]; rfl)),
                    hstar_eval]
                have h_pstar : ev u .sub_pstar (by rw [hku]; rfl) =
                    ev p .cp hp_p * ev u .sub_star (by rw [hku]; rfl) := by
                  rw [hev_op2 RegExpSym.concat rfl _ (by rw [hku]; rfl)
                    (S.outCircuit_succ_child C hcf hout hdep _ (by rw [hku]; rfl) hp hp_p)
                    (S.outCircuit_succ_stay C hcf hout hdep _ (by rw [hku]; rfl)),
                    hconcat_eval]
                have h_pstarq : ev u .sub_pstarq (by rw [hku]; rfl) =
                    ev u .sub_pstar (by rw [hku]; rfl) * ev p .cq hq_p := by
                  rw [hev_op2 RegExpSym.concat rfl _ (by rw [hku]; rfl)
                    (S.outCircuit_succ_stay C hcf hout hdep _ (by rw [hku]; rfl))
                    (S.outCircuit_succ_child C hcf hout hdep _ (by rw [hku]; rfl) hp hq_p),
                    hconcat_eval]
                have h_v0 : ev u .v0 hact =
                    ev u .sub_pstarq (by rw [hku]; rfl) + ev p .cd hd_p := by
                  rw [hev_op2 RegExpSym.union rfl _ (by rw [hku]; rfl)
                    (S.outCircuit_succ_stay C hcf hout hdep _ (by rw [hku]; rfl))
                    (S.outCircuit_succ_child C hcf hout hdep _ (by rw [hku]; rfl) hp hd_p),
                    hunion_eval]
                rw [h_v0, h_pstarq, h_pstar, h_star, h_axbc, h_axb, h_ax, ← hx_ev,
                  (ih p ⟨regD0 α, hp⟩).2.2 hps hp2 ha_p hb_p hc_p hp_p hq_p hd_p]; rfl
              · have hku : S.kindOf C u = .nonTerm .subV1 :=
                  regExpNodeSpec_kindOf_subV1 C hl hp hp2
                have ha_p : S.active (S.kindOf C p) .ca = true :=
                  (S.child_valid C hcf hout hdep u .sub_ax (regO0 α) (regD0 α) .ca
                    (by rw [hku]; rfl) (by rw [hku]; rfl)).elim fun p' hp' =>
                    Option.some.inj (hp.symm.trans hp'.1) ▸ hp'.2
                have hb_p : S.active (S.kindOf C p) .cb = true :=
                  (S.child_valid C hcf hout hdep u .sub_axb (regO1 α) (regD0 α) .cb
                    (by rw [hku]; rfl) (by rw [hku]; rfl)).elim fun p' hp' =>
                    Option.some.inj (hp.symm.trans hp'.1) ▸ hp'.2
                have hc_p : S.active (S.kindOf C p) .cc = true :=
                  (S.child_valid C hcf hout hdep u .v0 (regO1 α) (regD0 α) .cc
                    hact (by rw [hku]; rfl)).elim fun p' hp' =>
                    Option.some.inj (hp.symm.trans hp'.1) ▸ hp'.2
                have h_ax : ev u .sub_ax (by rw [hku]; rfl) = ev p .ca ha_p * ev x .v0 hx_act := by
                  rw [hev_op2 RegExpSym.concat rfl _ (by rw [hku]; rfl)
                    (S.outCircuit_succ_child C hcf hout hdep _ (by rw [hku]; rfl) hp ha_p)
                    (S.outCircuit_succ_child C hcf hout hdep _ (by rw [hku]; rfl) hx hx_act),
                    hconcat_eval]
                have h_axb : ev u .sub_axb (by rw [hku]; rfl) =
                    ev u .sub_ax (by rw [hku]; rfl) * ev p .cb hb_p := by
                  rw [hev_op2 RegExpSym.concat rfl _ (by rw [hku]; rfl)
                    (S.outCircuit_succ_stay C hcf hout hdep _ (by rw [hku]; rfl))
                    (S.outCircuit_succ_child C hcf hout hdep _ (by rw [hku]; rfl) hp hb_p),
                    hconcat_eval]
                have h_v0 : ev u .v0 hact =
                    ev u .sub_axb (by rw [hku]; rfl) + ev p .cc hc_p := by
                  rw [hev_op2 RegExpSym.union rfl _ (by rw [hku]; rfl)
                    (S.outCircuit_succ_stay C hcf hout hdep _ (by rw [hku]; rfl))
                    (S.outCircuit_succ_child C hcf hout hdep _ (by rw [hku]; rfl) hp hc_p),
                    hunion_eval]
                rw [h_v0, h_axb, h_ax, ← hx_ev,
                  (ih p ⟨regD0 α, hp⟩).2.1 hps hp2 ha_p hb_p hc_p]; rfl
          | ctxOp g gidx =>
              refine ⟨fun hs => (by
                simp only [hs, tslpSignature_outSort_ctxOp] at hwt; cases hwt.1), ?_, ?_⟩
              · intro hs hnv2 ha hb hc x
                rcases regExp_ctxOp_cases g gidx with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ |
                  ⟨rfl, rfl | rfl⟩
                · exact absurd ((compReach_of_ne_comp C (regStarOp α)
                    (by rw [hl]; rintro ⟨⟩)).mpr hl) hnv2
                · obtain ⟨y, hy, hys⟩ := regCircuit_ctxOp1_child C (by rfl) hl
                  have hC := C.evalGate_op (linearFuncAlgebra (regExpAlgebra α)) u
                    (.ctxOp RegExpSym.union ⟨0, Nat.zero_lt_two⟩) hl hwt.1 (fun _ => y)
                    (fun i => by
                      have hi : i.val = 0 := Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq i.isLt
                        (by rw [tslpSignature_arity_ctxOp, regExpSig_rank_union]))
                      have heq : (⟨i.val, lt_of_lt_of_le i.isLt
                          (((tslpSignature (regExpSig α)).arity_le_maxRank
                            (.ctxOp RegExpSym.union ⟨0, Nat.zero_lt_two⟩)).trans
                            (Nat.le_max_right _ _))⟩ :
                          Fin (max 1 (tslpSignature (regExpSig α)).maxRank)) =
                          regD0 α := Fin.ext hi
                      rw [heq]; exact hy)
                    (fun _ => hys)
                  rw [(congrArg (SortedCircuit.castSort (linearFuncAlgebra (regExpAlgebra α)) hs)
                    hC).trans (hcast_rfl hs _ _)]
                  have hku : S.kindOf C u = .nonTerm .ctxUnion :=
                    regExpNodeSpec_kindOf_ctxUnion0 C hl
                  have hy_act : S.active (S.kindOf C y) .v0 = true :=
                    S.term_mainCol_active C hcf hout hdep y hys
                  have ha_e : ev u .ca ha = 1 := by
                    rw [hev_const0 RegExpSym.eps rfl ha (by rw [hku]; rfl), heps_eval]
                  have hb_e : ev u .cb hb = 1 := by
                    rw [hev_const0 RegExpSym.eps rfl hb (by rw [hku]; rfl), heps_eval]
                  have hc_e : ev u .cc hc = ev y .v0 hy_act := by
                    rw [hev_copy hc (by rw [hku]; rfl)
                      (S.outCircuit_succ_child C hcf hout hdep hc (by rw [hku]; rfl) hy hy_act)]
                  let yv : Language α :=
                    SortedCircuit.castSort (linearFuncAlgebra (regExpAlgebra α)) hys
                      (C.evalGate (linearFuncAlgebra (regExpAlgebra α)) y)
                  change x + yv = _
                  have hy_ev : ev y .v0 hy_act = yv := (ih y ⟨regD0 α, hy⟩).1 hys hy_act
                  rw [ha_e, hb_e, hc_e, hy_ev, evalRegV1_union_left]
                · obtain ⟨y, hy, hys⟩ := regCircuit_ctxOp1_child C (by rfl) hl
                  have hC := C.evalGate_op (linearFuncAlgebra (regExpAlgebra α)) u
                    (.ctxOp RegExpSym.union ⟨1, Nat.one_lt_two⟩) hl hwt.1 (fun _ => y)
                    (fun i => by
                      have hi : i.val = 0 := Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq i.isLt
                        (by rw [tslpSignature_arity_ctxOp, regExpSig_rank_union]))
                      have heq : (⟨i.val, lt_of_lt_of_le i.isLt
                          (((tslpSignature (regExpSig α)).arity_le_maxRank
                            (.ctxOp RegExpSym.union ⟨1, Nat.one_lt_two⟩)).trans
                            (Nat.le_max_right _ _))⟩ :
                          Fin (max 1 (tslpSignature (regExpSig α)).maxRank)) =
                          regD0 α := Fin.ext hi
                      rw [heq]; exact hy)
                    (fun _ => hys)
                  rw [(congrArg (SortedCircuit.castSort (linearFuncAlgebra (regExpAlgebra α)) hs)
                    hC).trans (hcast_rfl hs _ _)]
                  have hku : S.kindOf C u = .nonTerm .ctxUnion :=
                    regExpNodeSpec_kindOf_ctxUnion1 C hl
                  have hy_act : S.active (S.kindOf C y) .v0 = true :=
                    S.term_mainCol_active C hcf hout hdep y hys
                  have ha_e : ev u .ca ha = 1 := by
                    rw [hev_const0 RegExpSym.eps rfl ha (by rw [hku]; rfl), heps_eval]
                  have hb_e : ev u .cb hb = 1 := by
                    rw [hev_const0 RegExpSym.eps rfl hb (by rw [hku]; rfl), heps_eval]
                  have hc_e : ev u .cc hc = ev y .v0 hy_act := by
                    rw [hev_copy hc (by rw [hku]; rfl)
                      (S.outCircuit_succ_child C hcf hout hdep hc (by rw [hku]; rfl) hy hy_act)]
                  let yv : Language α :=
                    SortedCircuit.castSort (linearFuncAlgebra (regExpAlgebra α)) hys
                      (C.evalGate (linearFuncAlgebra (regExpAlgebra α)) y)
                  change yv + x = _
                  have hy_ev : ev y .v0 hy_act = yv := (ih y ⟨regD0 α, hy⟩).1 hys hy_act
                  rw [ha_e, hb_e, hc_e, hy_ev, evalRegV1_union_right]
                · obtain ⟨y, hy, hys⟩ := regCircuit_ctxOp1_child C (by rfl) hl
                  have hC := C.evalGate_op (linearFuncAlgebra (regExpAlgebra α)) u
                    (.ctxOp RegExpSym.concat ⟨0, Nat.zero_lt_two⟩) hl hwt.1 (fun _ => y)
                    (fun i => by
                      have hi : i.val = 0 := Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq i.isLt
                        (by rw [tslpSignature_arity_ctxOp, regExpSig_rank_concat]))
                      have heq : (⟨i.val, lt_of_lt_of_le i.isLt
                          (((tslpSignature (regExpSig α)).arity_le_maxRank
                            (.ctxOp RegExpSym.concat ⟨0, Nat.zero_lt_two⟩)).trans
                            (Nat.le_max_right _ _))⟩ :
                          Fin (max 1 (tslpSignature (regExpSig α)).maxRank)) =
                          regD0 α := Fin.ext hi
                      rw [heq]; exact hy)
                    (fun _ => hys)
                  rw [(congrArg (SortedCircuit.castSort (linearFuncAlgebra (regExpAlgebra α)) hs)
                    hC).trans (hcast_rfl hs _ _)]
                  have hku : S.kindOf C u = .nonTerm .ctxConcat0 :=
                    regExpNodeSpec_kindOf_ctxConcat0 C hl
                  have hy_act : S.active (S.kindOf C y) .v0 = true :=
                    S.term_mainCol_active C hcf hout hdep y hys
                  have ha_e : ev u .ca ha = 1 := by
                    rw [hev_const0 RegExpSym.eps rfl ha (by rw [hku]; rfl), heps_eval]
                  have hb_e : ev u .cb hb = ev y .v0 hy_act := by
                    rw [hev_copy hb (by rw [hku]; rfl)
                      (S.outCircuit_succ_child C hcf hout hdep hb (by rw [hku]; rfl) hy hy_act)]
                  have hc_e : ev u .cc hc = 0 := by
                    rw [hev_const0 RegExpSym.empty rfl hc (by rw [hku]; rfl), hempty_eval]
                  let yv : Language α :=
                    SortedCircuit.castSort (linearFuncAlgebra (regExpAlgebra α)) hys
                      (C.evalGate (linearFuncAlgebra (regExpAlgebra α)) y)
                  change x * yv = _
                  have hy_ev : ev y .v0 hy_act = yv := (ih y ⟨regD0 α, hy⟩).1 hys hy_act
                  rw [ha_e, hb_e, hc_e, hy_ev, evalRegV1_concat_left]
                · obtain ⟨y, hy, hys⟩ := regCircuit_ctxOp1_child C (by rfl) hl
                  have hC := C.evalGate_op (linearFuncAlgebra (regExpAlgebra α)) u
                    (.ctxOp RegExpSym.concat ⟨1, Nat.one_lt_two⟩) hl hwt.1 (fun _ => y)
                    (fun i => by
                      have hi : i.val = 0 := Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq i.isLt
                        (by rw [tslpSignature_arity_ctxOp, regExpSig_rank_concat]))
                      have heq : (⟨i.val, lt_of_lt_of_le i.isLt
                          (((tslpSignature (regExpSig α)).arity_le_maxRank
                            (.ctxOp RegExpSym.concat ⟨1, Nat.one_lt_two⟩)).trans
                            (Nat.le_max_right _ _))⟩ :
                          Fin (max 1 (tslpSignature (regExpSig α)).maxRank)) =
                          regD0 α := Fin.ext hi
                      rw [heq]; exact hy)
                    (fun _ => hys)
                  rw [(congrArg (SortedCircuit.castSort (linearFuncAlgebra (regExpAlgebra α)) hs)
                    hC).trans (hcast_rfl hs _ _)]
                  have hku : S.kindOf C u = .nonTerm .ctxConcat1 :=
                    regExpNodeSpec_kindOf_ctxConcat1 C hl
                  have hy_act : S.active (S.kindOf C y) .v0 = true :=
                    S.term_mainCol_active C hcf hout hdep y hys
                  have ha_e : ev u .ca ha = ev y .v0 hy_act := by
                    rw [hev_copy ha (by rw [hku]; rfl)
                      (S.outCircuit_succ_child C hcf hout hdep ha (by rw [hku]; rfl) hy hy_act)]
                  have hb_e : ev u .cb hb = 1 := by
                    rw [hev_const0 RegExpSym.eps rfl hb (by rw [hku]; rfl), heps_eval]
                  have hc_e : ev u .cc hc = 0 := by
                    rw [hev_const0 RegExpSym.empty rfl hc (by rw [hku]; rfl), hempty_eval]
                  let yv : Language α :=
                    SortedCircuit.castSort (linearFuncAlgebra (regExpAlgebra α)) hys
                      (C.evalGate (linearFuncAlgebra (regExpAlgebra α)) y)
                  change yv * x = _
                  have hy_ev : ev y .v0 hy_act = yv := (ih y ⟨regD0 α, hy⟩).1 hys hy_act
                  rw [ha_e, hb_e, hc_e, hy_ev, evalRegV1_concat_right]
              · intro hs hv2 ha hb hc hp hq hd x
                have hst := (compReach_of_ne_comp C (regStarOp α) (by rw [hl]; rintro ⟨⟩)).mp hv2
                have hop : TslpOp.ctxOp g gidx = regStarOp α := by rw [hl] at hst; cases hst; rfl
                rw [regStarOp_eq] at hop; cases hop
                have hC := C.evalGate_op (linearFuncAlgebra (regExpAlgebra α)) u (regStarOp α) hl
                  hwt.1 (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
                rw [(congrArg (SortedCircuit.castSort (linearFuncAlgebra (regExpAlgebra α)) hs)
                  hC).trans (hcast_rfl hs _ _)]
                have hku : S.kindOf C u = .nonTerm .ctxStar :=
                  regExpNodeSpec_kindOf_ctxStar C hl
                have ha_e : ev u .ca ha = 1 := by
                  rw [hev_const0 RegExpSym.eps rfl ha (by rw [hku]; rfl), heps_eval]
                have hb_e : ev u .cb hb = 1 := by
                  rw [hev_const0 RegExpSym.eps rfl hb (by rw [hku]; rfl), heps_eval]
                have hc_e : ev u .cc hc = 0 := by
                  rw [hev_const0 RegExpSym.empty rfl hc (by rw [hku]; rfl), hempty_eval]
                have hp_e : ev u .cp hp = 1 := by
                  rw [hev_const0 RegExpSym.eps rfl hp (by rw [hku]; rfl), heps_eval]
                have hq_e : ev u .cq hq = 1 := by
                  rw [hev_const0 RegExpSym.eps rfl hq (by rw [hku]; rfl), heps_eval]
                have hd_e : ev u .cd hd = 0 := by
                  rw [hev_const0 RegExpSym.empty rfl hd (by rw [hku]; rfl), hempty_eval]
                change x∗ = _
                rw [ha_e, hb_e, hc_e, hp_e, hq_e, hd_e, evalRegV2_star_ctx]
          | comp =>
              obtain ⟨p, q, hp, hps, hq, hqs⟩ := regCircuit_comp_children C hl
              have hC := C.evalGate_op (linearFuncAlgebra (regExpAlgebra α)) u .comp hl hwt.1
                (fun i => if i.val = 0 then p else q)
                (fun i => by
                  fin_cases i
                  · exact (congrArg (C.graph.succ u) (Fin.ext (regD0_val α).symm)).trans hp
                  · exact (congrArg (C.graph.succ u) (Fin.ext (regD1_val α).symm)).trans hq)
                (fun i => by fin_cases i <;> simp [tslpSignature_argSort_comp, hps, hqs])
              have hcr := compReach_comp C (targetOp := regStarOp α) (by rintro ⟨⟩) hl hp hq
              refine ⟨fun hs => (by
                simp only [hs, tslpSignature_outSort_comp] at hwt; cases hwt.1), ?_, ?_⟩
              · intro hs hnv2 ha hb hc x
                have hnp : ¬ CompReach C (regStarOp α) p := fun h => hnv2 (hcr.mpr (Or.inl h))
                have hnq : ¬ CompReach C (regStarOp α) q := fun h => hnv2 (hcr.mpr (Or.inr h))
                have hku : S.kindOf C u = .nonTerm .comp11 :=
                  regExpNodeSpec_kindOf_comp11 C hl hp hq hnp hnq
                have ha_p : S.active (S.kindOf C p) .ca = true :=
                  (S.child_valid C hcf hout hdep u .ca (regO0 α) (regD0 α) .ca ha
                    (by rw [hku]; rfl)).elim fun p' hp' =>
                    Option.some.inj (hp.symm.trans hp'.1) ▸ hp'.2
                have hb_p : S.active (S.kindOf C p) .cb = true :=
                  (S.child_valid C hcf hout hdep u .cb (regO1 α) (regD0 α) .cb hb
                    (by rw [hku]; rfl)).elim fun p' hp' =>
                    Option.some.inj (hp.symm.trans hp'.1) ▸ hp'.2
                have hc_p : S.active (S.kindOf C p) .cc = true :=
                  (S.child_valid C hcf hout hdep u .cc (regO1 α) (regD0 α) .cc hc
                    (by rw [hku]; rfl)).elim fun p' hp' =>
                    Option.some.inj (hp.symm.trans hp'.1) ▸ hp'.2
                have ha_q : S.active (S.kindOf C q) .ca = true :=
                  (S.child_valid C hcf hout hdep u .ca (regO1 α) (regD1 α) .ca ha
                    (by rw [hku]; rfl)).elim fun q' hq' =>
                    Option.some.inj (hq.symm.trans hq'.1) ▸ hq'.2
                have hb_q : S.active (S.kindOf C q) .cb = true :=
                  (S.child_valid C hcf hout hdep u .cb (regO0 α) (regD1 α) .cb hb
                    (by rw [hku]; rfl)).elim fun q' hq' =>
                    Option.some.inj (hq.symm.trans hq'.1) ▸ hq'.2
                have hc_q : S.active (S.kindOf C q) .cc = true :=
                  (S.child_valid C hcf hout hdep u .cd1 (regO1 α) (regD1 α) .cc
                    (by rw [hku]; rfl) (by rw [hku]; rfl)).elim fun q' hq' =>
                    Option.some.inj (hq.symm.trans hq'.1) ▸ hq'.2
                have h_a : ev u .ca ha = ev p .ca ha_p * ev q .ca ha_q := by
                  rw [hev_op2 RegExpSym.concat rfl ha (by rw [hku]; rfl)
                    (S.outCircuit_succ_child C hcf hout hdep ha (by rw [hku]; rfl) hp ha_p)
                    (S.outCircuit_succ_child C hcf hout hdep ha (by rw [hku]; rfl) hq ha_q),
                    hconcat_eval]
                have h_b : ev u .cb hb = ev q .cb hb_q * ev p .cb hb_p := by
                  rw [hev_op2 RegExpSym.concat rfl hb (by rw [hku]; rfl)
                    (S.outCircuit_succ_child C hcf hout hdep hb (by rw [hku]; rfl) hq hb_q)
                    (S.outCircuit_succ_child C hcf hout hdep hb (by rw [hku]; rfl) hp hb_p),
                    hconcat_eval]
                have h_d1 : ev u .cd1 (by rw [hku]; rfl) = ev p .ca ha_p * ev q .cc hc_q := by
                  rw [hev_op2 RegExpSym.concat rfl _ (by rw [hku]; rfl)
                    (S.outCircuit_succ_child C hcf hout hdep _ (by rw [hku]; rfl) hp ha_p)
                    (S.outCircuit_succ_child C hcf hout hdep _ (by rw [hku]; rfl) hq hc_q),
                    hconcat_eval]
                have h_d2 : ev u .cd2 (by rw [hku]; rfl) =
                    ev u .cd1 (by rw [hku]; rfl) * ev p .cb hb_p := by
                  rw [hev_op2 RegExpSym.concat rfl _ (by rw [hku]; rfl)
                    (S.outCircuit_succ_stay C hcf hout hdep _ (by rw [hku]; rfl))
                    (S.outCircuit_succ_child C hcf hout hdep _ (by rw [hku]; rfl) hp hb_p),
                    hconcat_eval]
                have h_c : ev u .cc hc = ev u .cd2 (by rw [hku]; rfl) + ev p .cc hc_p := by
                  rw [hev_op2 RegExpSym.union rfl hc (by rw [hku]; rfl)
                    (S.outCircuit_succ_stay C hcf hout hdep hc (by rw [hku]; rfl))
                    (S.outCircuit_succ_child C hcf hout hdep hc (by rw [hku]; rfl) hp hc_p),
                    hunion_eval]
                rw [(congrArg (SortedCircuit.castSort (linearFuncAlgebra (regExpAlgebra α)) hs)
                  hC).trans (hcast_rfl hs _ _)]
                change (SortedCircuit.castSort (linearFuncAlgebra (regExpAlgebra α)) hps
                    (C.evalGate (linearFuncAlgebra (regExpAlgebra α)) p)).toFun
                  ((SortedCircuit.castSort (linearFuncAlgebra (regExpAlgebra α)) hqs
                    (C.evalGate (linearFuncAlgebra (regExpAlgebra α)) q)).toFun x) = _
                rw [(ih q ⟨regD1 α, hq⟩).2.1 hqs hnq ha_q hb_q hc_q,
                  (ih p ⟨regD0 α, hp⟩).2.1 hps hnp ha_p hb_p hc_p,
                  h_a, h_b, h_c, h_d2, h_d1, evalRegV1_comp_v1]
              · intro hs hv2 ha hb hc hp_u hq_u hd_u x
                rw [(congrArg (SortedCircuit.castSort (linearFuncAlgebra (regExpAlgebra α)) hs)
                  hC).trans (hcast_rfl hs _ _)]
                change (SortedCircuit.castSort (linearFuncAlgebra (regExpAlgebra α)) hps
                    (C.evalGate (linearFuncAlgebra (regExpAlgebra α)) p)).toFun
                  ((SortedCircuit.castSort (linearFuncAlgebra (regExpAlgebra α)) hqs
                    (C.evalGate (linearFuncAlgebra (regExpAlgebra α)) q)).toFun x) = _
                by_cases hp2 : CompReach C (regStarOp α) p <;>
                  by_cases hq2 : CompReach C (regStarOp α) q
                · -- `(V₂, V₂)`
                  have hku : S.kindOf C u = .nonTerm .comp22 :=
                    regExpNodeSpec_kindOf_comp22 C hl hp hq hp2 hq2
                  have ha_p : S.active (S.kindOf C p) .ca = true :=
                    (S.child_valid C hcf hout hdep u .cp' (regO0 α) (regD0 α) .ca
                      (by rw [hku]; rfl) (by rw [hku]; rfl)).elim fun p' hp' =>
                      Option.some.inj (hp.symm.trans hp'.1) ▸ hp'.2
                  have hb_p : S.active (S.kindOf C p) .cb = true :=
                    (S.child_valid C hcf hout hdep u .cq' (regO1 α) (regD0 α) .cb
                      (by rw [hku]; rfl) (by rw [hku]; rfl)).elim fun p' hp' =>
                      Option.some.inj (hp.symm.trans hp'.1) ▸ hp'.2
                  have hc_p : S.active (S.kindOf C p) .cc = true :=
                    (S.child_valid C hcf hout hdep u .cd' (regO1 α) (regD0 α) .cc
                      (by rw [hku]; rfl) (by rw [hku]; rfl)).elim fun p' hp' =>
                      Option.some.inj (hp.symm.trans hp'.1) ▸ hp'.2
                  have hp_p : S.active (S.kindOf C p) .cp = true :=
                    (S.child_valid C hcf hout hdep u .cp (regO0 α) (regD0 α) .cp
                      hp_u (by rw [hku]; rfl)).elim fun p' hp' =>
                      Option.some.inj (hp.symm.trans hp'.1) ▸ hp'.2
                  have hq_p : S.active (S.kindOf C p) .cq = true :=
                    (S.child_valid C hcf hout hdep u .cq (regO1 α) (regD0 α) .cq
                      hq_u (by rw [hku]; rfl)).elim fun p' hp' =>
                      Option.some.inj (hp.symm.trans hp'.1) ▸ hp'.2
                  have hd_p : S.active (S.kindOf C p) .cd = true :=
                    (S.child_valid C hcf hout hdep u .cd (regO1 α) (regD0 α) .cd
                      hd_u (by rw [hku]; rfl)).elim fun p' hp' =>
                      Option.some.inj (hp.symm.trans hp'.1) ▸ hp'.2
                  have ha_q : S.active (S.kindOf C q) .ca = true :=
                    (S.child_valid C hcf hout hdep u .ca (regO0 α) (regD1 α) .ca
                      ha (by rw [hku]; rfl)).elim fun q' hq' =>
                      Option.some.inj (hq.symm.trans hq'.1) ▸ hq'.2
                  have hb_q : S.active (S.kindOf C q) .cb = true :=
                    (S.child_valid C hcf hout hdep u .cb (regO0 α) (regD1 α) .cb
                      hb (by rw [hku]; rfl)).elim fun q' hq' =>
                      Option.some.inj (hq.symm.trans hq'.1) ▸ hq'.2
                  have hc_q : S.active (S.kindOf C q) .cc = true :=
                    (S.child_valid C hcf hout hdep u .cc (regO0 α) (regD1 α) .cc
                      hc (by rw [hku]; rfl)).elim fun q' hq' =>
                      Option.some.inj (hq.symm.trans hq'.1) ▸ hq'.2
                  have hp_q : S.active (S.kindOf C q) .cp = true :=
                    (S.child_valid C hcf hout hdep u .cp' (regO1 α) (regD1 α) .cp
                      (by rw [hku]; rfl) (by rw [hku]; rfl)).elim fun q' hq' =>
                      Option.some.inj (hq.symm.trans hq'.1) ▸ hq'.2
                  have hq_q : S.active (S.kindOf C q) .cq = true :=
                    (S.child_valid C hcf hout hdep u .cq' (regO0 α) (regD1 α) .cq
                      (by rw [hku]; rfl) (by rw [hku]; rfl)).elim fun q' hq' =>
                      Option.some.inj (hq.symm.trans hq'.1) ▸ hq'.2
                  have hd_q : S.active (S.kindOf C q) .cd = true :=
                    (S.child_valid C hcf hout hdep u .cd1 (regO1 α) (regD1 α) .cd
                      (by rw [hku]; rfl) (by rw [hku]; rfl)).elim fun q' hq' =>
                      Option.some.inj (hq.symm.trans hq'.1) ▸ hq'.2
                  have h_p' : ev u .cp' (by rw [hku]; rfl) = ev p .ca ha_p * ev q .cp hp_q := by
                    rw [hev_op2 RegExpSym.concat rfl _ (by rw [hku]; rfl)
                      (S.outCircuit_succ_child C hcf hout hdep _ (by rw [hku]; rfl) hp ha_p)
                      (S.outCircuit_succ_child C hcf hout hdep _ (by rw [hku]; rfl) hq hp_q),
                      hconcat_eval]
                  have h_q' : ev u .cq' (by rw [hku]; rfl) = ev q .cq hq_q * ev p .cb hb_p := by
                    rw [hev_op2 RegExpSym.concat rfl _ (by rw [hku]; rfl)
                      (S.outCircuit_succ_child C hcf hout hdep _ (by rw [hku]; rfl) hq hq_q)
                      (S.outCircuit_succ_child C hcf hout hdep _ (by rw [hku]; rfl) hp hb_p),
                      hconcat_eval]
                  have h_d1 : ev u .cd1 (by rw [hku]; rfl) = ev p .ca ha_p * ev q .cd hd_q := by
                    rw [hev_op2 RegExpSym.concat rfl _ (by rw [hku]; rfl)
                      (S.outCircuit_succ_child C hcf hout hdep _ (by rw [hku]; rfl) hp ha_p)
                      (S.outCircuit_succ_child C hcf hout hdep _ (by rw [hku]; rfl) hq hd_q),
                      hconcat_eval]
                  have h_d2 : ev u .cd2 (by rw [hku]; rfl) =
                      ev u .cd1 (by rw [hku]; rfl) * ev p .cb hb_p := by
                    rw [hev_op2 RegExpSym.concat rfl _ (by rw [hku]; rfl)
                      (S.outCircuit_succ_stay C hcf hout hdep _ (by rw [hku]; rfl))
                      (S.outCircuit_succ_child C hcf hout hdep _ (by rw [hku]; rfl) hp hb_p),
                      hconcat_eval]
                  have h_d' : ev u .cd' (by rw [hku]; rfl) =
                      ev u .cd2 (by rw [hku]; rfl) + ev p .cc hc_p := by
                    rw [hev_op2 RegExpSym.union rfl _ (by rw [hku]; rfl)
                      (S.outCircuit_succ_stay C hcf hout hdep _ (by rw [hku]; rfl))
                      (S.outCircuit_succ_child C hcf hout hdep _ (by rw [hku]; rfl) hp hc_p),
                      hunion_eval]
                  have h_s : ev u .cs (by rw [hku]; rfl) =
                      (ev u .cd' (by rw [hku]; rfl))∗ := by
                    rw [hev_op1 RegExpSym.star rfl _ (by rw [hku]; rfl)
                      (S.outCircuit_succ_stay C hcf hout hdep _ (by rw [hku]; rfl)),
                      hstar_eval]
                  have h_t : ev u .ct (by rw [hku]; rfl) =
                      ev u .cs (by rw [hku]; rfl) * ev u .cp' (by rw [hku]; rfl) := by
                    rw [hev_op2 RegExpSym.concat rfl _ (by rw [hku]; rfl)
                      (S.outCircuit_succ_stay C hcf hout hdep _ (by rw [hku]; rfl))
                      (S.outCircuit_succ_stay C hcf hout hdep _ (by rw [hku]; rfl)),
                      hconcat_eval]
                  have h_qt : ev u .cqt (by rw [hku]; rfl) =
                      ev u .cq' (by rw [hku]; rfl) * ev u .ct (by rw [hku]; rfl) := by
                    rw [hev_op2 RegExpSym.concat rfl _ (by rw [hku]; rfl)
                      (S.outCircuit_succ_stay C hcf hout hdep _ (by rw [hku]; rfl))
                      (S.outCircuit_succ_stay C hcf hout hdep _ (by rw [hku]; rfl)),
                      hconcat_eval]
                  have h_qs : ev u .cqs (by rw [hku]; rfl) =
                      ev u .cq' (by rw [hku]; rfl) * ev u .cs (by rw [hku]; rfl) := by
                    rw [hev_op2 RegExpSym.concat rfl _ (by rw [hku]; rfl)
                      (S.outCircuit_succ_stay C hcf hout hdep _ (by rw [hku]; rfl))
                      (S.outCircuit_succ_stay C hcf hout hdep _ (by rw [hku]; rfl)),
                      hconcat_eval]
                  have h_ps : ev u .cps (by rw [hku]; rfl) =
                      ev p .cp hp_p * ev u .cs (by rw [hku]; rfl) := by
                    rw [hev_op2 RegExpSym.concat rfl _ (by rw [hku]; rfl)
                      (S.outCircuit_succ_child C hcf hout hdep _ (by rw [hku]; rfl) hp hp_p)
                      (S.outCircuit_succ_stay C hcf hout hdep _ (by rw [hku]; rfl)),
                      hconcat_eval]
                  have h_psq : ev u .cpsq (by rw [hku]; rfl) =
                      ev u .cps (by rw [hku]; rfl) * ev p .cq hq_p := by
                    rw [hev_op2 RegExpSym.concat rfl _ (by rw [hku]; rfl)
                      (S.outCircuit_succ_stay C hcf hout hdep _ (by rw [hku]; rfl))
                      (S.outCircuit_succ_child C hcf hout hdep _ (by rw [hku]; rfl) hp hq_p),
                      hconcat_eval]
                  have h_a : ev u .ca ha = ev q .ca ha_q := by
                    rw [hev_copy ha (by rw [hku]; rfl)
                      (S.outCircuit_succ_child C hcf hout hdep ha (by rw [hku]; rfl) hq ha_q)]
                  have h_b : ev u .cb hb = ev q .cb hb_q := by
                    rw [hev_copy hb (by rw [hku]; rfl)
                      (S.outCircuit_succ_child C hcf hout hdep hb (by rw [hku]; rfl) hq hb_q)]
                  have h_c : ev u .cc hc = ev q .cc hc_q + ev u .cqt (by rw [hku]; rfl) := by
                    rw [hev_op2 RegExpSym.union rfl hc (by rw [hku]; rfl)
                      (S.outCircuit_succ_child C hcf hout hdep hc (by rw [hku]; rfl) hq hc_q)
                      (S.outCircuit_succ_stay C hcf hout hdep hc (by rw [hku]; rfl)),
                      hunion_eval]
                  have h_p : ev u .cp hp_u = ev p .cp hp_p * ev u .ct (by rw [hku]; rfl) := by
                    rw [hev_op2 RegExpSym.concat rfl hp_u (by rw [hku]; rfl)
                      (S.outCircuit_succ_child C hcf hout hdep hp_u (by rw [hku]; rfl) hp hp_p)
                      (S.outCircuit_succ_stay C hcf hout hdep hp_u (by rw [hku]; rfl)),
                      hconcat_eval]
                  have h_q : ev u .cq hq_u = ev u .cqs (by rw [hku]; rfl) * ev p .cq hq_p := by
                    rw [hev_op2 RegExpSym.concat rfl hq_u (by rw [hku]; rfl)
                      (S.outCircuit_succ_stay C hcf hout hdep hq_u (by rw [hku]; rfl))
                      (S.outCircuit_succ_child C hcf hout hdep hq_u (by rw [hku]; rfl) hp hq_p),
                      hconcat_eval]
                  have h_d : ev u .cd hd_u = ev u .cpsq (by rw [hku]; rfl) + ev p .cd hd_p := by
                    rw [hev_op2 RegExpSym.union rfl hd_u (by rw [hku]; rfl)
                      (S.outCircuit_succ_stay C hcf hout hdep hd_u (by rw [hku]; rfl))
                      (S.outCircuit_succ_child C hcf hout hdep hd_u (by rw [hku]; rfl) hp hd_p),
                      hunion_eval]
                  rw [(ih q ⟨regD1 α, hq⟩).2.2 hqs hq2 ha_q hb_q hc_q hp_q hq_q hd_q,
                    (ih p ⟨regD0 α, hp⟩).2.2 hps hp2 ha_p hb_p hc_p hp_p hq_p hd_p,
                    h_a, h_b, h_c, h_p, h_q, h_d, h_qt, h_qs, h_psq, h_ps, h_t, h_s, h_d', h_d2,
                    h_d1, h_p', h_q', evalRegV2_comp_v2]
                · -- `(V₂, V₁)`
                  have hku : S.kindOf C u = .nonTerm .comp21 :=
                    regExpNodeSpec_kindOf_comp21 C hl hp hq hp2 hq2
                  have ha_p : S.active (S.kindOf C p) .ca = true :=
                    (S.child_valid C hcf hout hdep u .ca (regO0 α) (regD0 α) .ca ha
                      (by rw [hku]; rfl)).elim fun p' hp' =>
                      Option.some.inj (hp.symm.trans hp'.1) ▸ hp'.2
                  have hb_p : S.active (S.kindOf C p) .cb = true :=
                    (S.child_valid C hcf hout hdep u .cb (regO1 α) (regD0 α) .cb hb
                      (by rw [hku]; rfl)).elim fun p' hp' =>
                      Option.some.inj (hp.symm.trans hp'.1) ▸ hp'.2
                  have hc_p : S.active (S.kindOf C p) .cc = true :=
                    (S.child_valid C hcf hout hdep u .cc (regO1 α) (regD0 α) .cc hc
                      (by rw [hku]; rfl)).elim fun p' hp' =>
                      Option.some.inj (hp.symm.trans hp'.1) ▸ hp'.2
                  have hp_p : S.active (S.kindOf C p) .cp = true :=
                    (S.child_valid C hcf hout hdep u .cp (regO0 α) (regD0 α) .cp hp_u
                      (by rw [hku]; rfl)).elim fun p' hp' =>
                      Option.some.inj (hp.symm.trans hp'.1) ▸ hp'.2
                  have hq_p : S.active (S.kindOf C p) .cq = true :=
                    (S.child_valid C hcf hout hdep u .cq (regO0 α) (regD0 α) .cq hq_u
                      (by rw [hku]; rfl)).elim fun p' hp' =>
                      Option.some.inj (hp.symm.trans hp'.1) ▸ hp'.2
                  have hd_p : S.active (S.kindOf C p) .cd = true :=
                    (S.child_valid C hcf hout hdep u .cd (regO0 α) (regD0 α) .cd hd_u
                      (by rw [hku]; rfl)).elim fun p' hp' =>
                      Option.some.inj (hp.symm.trans hp'.1) ▸ hp'.2
                  have ha_q : S.active (S.kindOf C q) .ca = true :=
                    (S.child_valid C hcf hout hdep u .ca (regO1 α) (regD1 α) .ca ha
                      (by rw [hku]; rfl)).elim fun q' hq' =>
                      Option.some.inj (hq.symm.trans hq'.1) ▸ hq'.2
                  have hb_q : S.active (S.kindOf C q) .cb = true :=
                    (S.child_valid C hcf hout hdep u .cb (regO0 α) (regD1 α) .cb hb
                      (by rw [hku]; rfl)).elim fun q' hq' =>
                      Option.some.inj (hq.symm.trans hq'.1) ▸ hq'.2
                  have hc_q : S.active (S.kindOf C q) .cc = true :=
                    (S.child_valid C hcf hout hdep u .cd1 (regO1 α) (regD1 α) .cc
                      (by rw [hku]; rfl) (by rw [hku]; rfl)).elim fun q' hq' =>
                      Option.some.inj (hq.symm.trans hq'.1) ▸ hq'.2
                  have h_a : ev u .ca ha = ev p .ca ha_p * ev q .ca ha_q := by
                    rw [hev_op2 RegExpSym.concat rfl ha (by rw [hku]; rfl)
                      (S.outCircuit_succ_child C hcf hout hdep ha (by rw [hku]; rfl) hp ha_p)
                      (S.outCircuit_succ_child C hcf hout hdep ha (by rw [hku]; rfl) hq ha_q),
                      hconcat_eval]
                  have h_b : ev u .cb hb = ev q .cb hb_q * ev p .cb hb_p := by
                    rw [hev_op2 RegExpSym.concat rfl hb (by rw [hku]; rfl)
                      (S.outCircuit_succ_child C hcf hout hdep hb (by rw [hku]; rfl) hq hb_q)
                      (S.outCircuit_succ_child C hcf hout hdep hb (by rw [hku]; rfl) hp hb_p),
                      hconcat_eval]
                  have h_d1 : ev u .cd1 (by rw [hku]; rfl) = ev p .ca ha_p * ev q .cc hc_q := by
                    rw [hev_op2 RegExpSym.concat rfl _ (by rw [hku]; rfl)
                      (S.outCircuit_succ_child C hcf hout hdep _ (by rw [hku]; rfl) hp ha_p)
                      (S.outCircuit_succ_child C hcf hout hdep _ (by rw [hku]; rfl) hq hc_q),
                      hconcat_eval]
                  have h_d2 : ev u .cd2 (by rw [hku]; rfl) =
                      ev u .cd1 (by rw [hku]; rfl) * ev p .cb hb_p := by
                    rw [hev_op2 RegExpSym.concat rfl _ (by rw [hku]; rfl)
                      (S.outCircuit_succ_stay C hcf hout hdep _ (by rw [hku]; rfl))
                      (S.outCircuit_succ_child C hcf hout hdep _ (by rw [hku]; rfl) hp hb_p),
                      hconcat_eval]
                  have h_c : ev u .cc hc = ev u .cd2 (by rw [hku]; rfl) + ev p .cc hc_p := by
                    rw [hev_op2 RegExpSym.union rfl hc (by rw [hku]; rfl)
                      (S.outCircuit_succ_stay C hcf hout hdep hc (by rw [hku]; rfl))
                      (S.outCircuit_succ_child C hcf hout hdep hc (by rw [hku]; rfl) hp hc_p),
                      hunion_eval]
                  have h_p : ev u .cp hp_u = ev p .cp hp_p := by
                    rw [hev_copy hp_u (by rw [hku]; rfl)
                      (S.outCircuit_succ_child C hcf hout hdep hp_u (by rw [hku]; rfl) hp hp_p)]
                  have h_q : ev u .cq hq_u = ev p .cq hq_p := by
                    rw [hev_copy hq_u (by rw [hku]; rfl)
                      (S.outCircuit_succ_child C hcf hout hdep hq_u (by rw [hku]; rfl) hp hq_p)]
                  have h_d : ev u .cd hd_u = ev p .cd hd_p := by
                    rw [hev_copy hd_u (by rw [hku]; rfl)
                      (S.outCircuit_succ_child C hcf hout hdep hd_u (by rw [hku]; rfl) hp hd_p)]
                  rw [(ih q ⟨regD1 α, hq⟩).2.1 hqs hq2 ha_q hb_q hc_q,
                    (ih p ⟨regD0 α, hp⟩).2.2 hps hp2 ha_p hb_p hc_p hp_p hq_p hd_p,
                    h_a, h_b, h_c, h_p, h_q, h_d, h_d2, h_d1, evalRegV2_comp_v1]
                · -- `(V₁, V₂)`
                  have hku : S.kindOf C u = .nonTerm .comp12 :=
                    regExpNodeSpec_kindOf_comp12 C hl hp hq hp2 hq2
                  have ha_p : S.active (S.kindOf C p) .ca = true :=
                    (S.child_valid C hcf hout hdep u .cp (regO0 α) (regD0 α) .ca hp_u
                      (by rw [hku]; rfl)).elim fun p' hp' =>
                      Option.some.inj (hp.symm.trans hp'.1) ▸ hp'.2
                  have hb_p : S.active (S.kindOf C p) .cb = true :=
                    (S.child_valid C hcf hout hdep u .cq (regO1 α) (regD0 α) .cb hq_u
                      (by rw [hku]; rfl)).elim fun p' hp' =>
                      Option.some.inj (hp.symm.trans hp'.1) ▸ hp'.2
                  have hc_p : S.active (S.kindOf C p) .cc = true :=
                    (S.child_valid C hcf hout hdep u .cd (regO1 α) (regD0 α) .cc hd_u
                      (by rw [hku]; rfl)).elim fun p' hp' =>
                      Option.some.inj (hp.symm.trans hp'.1) ▸ hp'.2
                  have ha_q : S.active (S.kindOf C q) .ca = true :=
                    (S.child_valid C hcf hout hdep u .ca (regO0 α) (regD1 α) .ca ha
                      (by rw [hku]; rfl)).elim fun q' hq' =>
                      Option.some.inj (hq.symm.trans hq'.1) ▸ hq'.2
                  have hb_q : S.active (S.kindOf C q) .cb = true :=
                    (S.child_valid C hcf hout hdep u .cb (regO0 α) (regD1 α) .cb hb
                      (by rw [hku]; rfl)).elim fun q' hq' =>
                      Option.some.inj (hq.symm.trans hq'.1) ▸ hq'.2
                  have hc_q : S.active (S.kindOf C q) .cc = true :=
                    (S.child_valid C hcf hout hdep u .cc (regO0 α) (regD1 α) .cc hc
                      (by rw [hku]; rfl)).elim fun q' hq' =>
                      Option.some.inj (hq.symm.trans hq'.1) ▸ hq'.2
                  have hp_q : S.active (S.kindOf C q) .cp = true :=
                    (S.child_valid C hcf hout hdep u .cp (regO1 α) (regD1 α) .cp hp_u
                      (by rw [hku]; rfl)).elim fun q' hq' =>
                      Option.some.inj (hq.symm.trans hq'.1) ▸ hq'.2
                  have hq_q : S.active (S.kindOf C q) .cq = true :=
                    (S.child_valid C hcf hout hdep u .cq (regO0 α) (regD1 α) .cq hq_u
                      (by rw [hku]; rfl)).elim fun q' hq' =>
                      Option.some.inj (hq.symm.trans hq'.1) ▸ hq'.2
                  have hd_q : S.active (S.kindOf C q) .cd = true :=
                    (S.child_valid C hcf hout hdep u .cd1 (regO1 α) (regD1 α) .cd
                      (by rw [hku]; rfl) (by rw [hku]; rfl)).elim fun q' hq' =>
                      Option.some.inj (hq.symm.trans hq'.1) ▸ hq'.2
                  have h_a : ev u .ca ha = ev q .ca ha_q := by
                    rw [hev_copy ha (by rw [hku]; rfl)
                      (S.outCircuit_succ_child C hcf hout hdep ha (by rw [hku]; rfl) hq ha_q)]
                  have h_b : ev u .cb hb = ev q .cb hb_q := by
                    rw [hev_copy hb (by rw [hku]; rfl)
                      (S.outCircuit_succ_child C hcf hout hdep hb (by rw [hku]; rfl) hq hb_q)]
                  have h_c : ev u .cc hc = ev q .cc hc_q := by
                    rw [hev_copy hc (by rw [hku]; rfl)
                      (S.outCircuit_succ_child C hcf hout hdep hc (by rw [hku]; rfl) hq hc_q)]
                  have h_p : ev u .cp hp_u = ev p .ca ha_p * ev q .cp hp_q := by
                    rw [hev_op2 RegExpSym.concat rfl hp_u (by rw [hku]; rfl)
                      (S.outCircuit_succ_child C hcf hout hdep hp_u (by rw [hku]; rfl) hp ha_p)
                      (S.outCircuit_succ_child C hcf hout hdep hp_u (by rw [hku]; rfl) hq hp_q),
                      hconcat_eval]
                  have h_q : ev u .cq hq_u = ev q .cq hq_q * ev p .cb hb_p := by
                    rw [hev_op2 RegExpSym.concat rfl hq_u (by rw [hku]; rfl)
                      (S.outCircuit_succ_child C hcf hout hdep hq_u (by rw [hku]; rfl) hq hq_q)
                      (S.outCircuit_succ_child C hcf hout hdep hq_u (by rw [hku]; rfl) hp hb_p),
                      hconcat_eval]
                  have h_d1 : ev u .cd1 (by rw [hku]; rfl) = ev p .ca ha_p * ev q .cd hd_q := by
                    rw [hev_op2 RegExpSym.concat rfl _ (by rw [hku]; rfl)
                      (S.outCircuit_succ_child C hcf hout hdep _ (by rw [hku]; rfl) hp ha_p)
                      (S.outCircuit_succ_child C hcf hout hdep _ (by rw [hku]; rfl) hq hd_q),
                      hconcat_eval]
                  have h_d2 : ev u .cd2 (by rw [hku]; rfl) =
                      ev u .cd1 (by rw [hku]; rfl) * ev p .cb hb_p := by
                    rw [hev_op2 RegExpSym.concat rfl _ (by rw [hku]; rfl)
                      (S.outCircuit_succ_stay C hcf hout hdep _ (by rw [hku]; rfl))
                      (S.outCircuit_succ_child C hcf hout hdep _ (by rw [hku]; rfl) hp hb_p),
                      hconcat_eval]
                  have h_d : ev u .cd hd_u = ev u .cd2 (by rw [hku]; rfl) + ev p .cc hc_p := by
                    rw [hev_op2 RegExpSym.union rfl hd_u (by rw [hku]; rfl)
                      (S.outCircuit_succ_stay C hcf hout hdep hd_u (by rw [hku]; rfl))
                      (S.outCircuit_succ_child C hcf hout hdep hd_u (by rw [hku]; rfl) hp hc_p),
                      hunion_eval]
                  rw [(ih q ⟨regD1 α, hq⟩).2.2 hqs hq2 ha_q hb_q hc_q hp_q hq_q hd_q,
                    (ih p ⟨regD0 α, hp⟩).2.1 hps hp2 ha_p hb_p hc_p,
                    h_a, h_b, h_c, h_p, h_q, h_d, h_d2, h_d1, evalRegV1_comp_v2]
                · exact absurd (hcr.mp hv2) (by tauto)

/-! ### Theorem 6.2 (`theorem-reg-exp`) -/

private noncomputable def regSelfC (α : Type*) [Fintype α] [DecidableEq α] : ℕ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec
    (Term.paddedBalancedTSLP_bounds (regExpSig α) RegExpSym.empty rfl)))

private noncomputable def regSelfD (α : Type*) [Fintype α] [DecidableEq α] : ℕ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Term.paddedBalancedTSLP_bounds (regExpSig α) RegExpSym.empty rfl))))

private theorem regSelfDepth (α : Type*) [Fintype α] [DecidableEq α] (t : Term (regExpSig α)) :
    (t.paddedBalancedTSLP RegExpSym.empty rfl).depth ≤
      regSelfC α * Nat.log 2 (t.paddedBalancedTSLP RegExpSym.empty rfl).size + regSelfD α :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Term.paddedBalancedTSLP_bounds (regExpSig α) RegExpSym.empty rfl)))) t).2.2

/-- The balanced copy-free circuit over `Reg(α)` constructed from a regular expression
`t : Term (regExpSig α)` in Theorem 6.2. -/
noncomputable def Term.balancedRegExpCircuit {α : Type*} [Fintype α] [DecidableEq α]
    (t : Term (regExpSig α)) : SortedCircuit (regExpSig α).toSortedSignature :=
  (regExpNodeSpec α (regSelfC α) (regSelfD α)).balancedCircuit
    RegExpSym.empty rfl (regSelfDepth α) t

/-- Semantic equivalence of `t.balancedRegExpCircuit` in `regExpAlgebra α`. -/
theorem Term.balancedRegExpCircuit_eval {α : Type*} [Fintype α] [DecidableEq α]
    (t : Term (regExpSig α)) :
    t.balancedRegExpCircuit.eval (regExpAlgebra α).toSortedAlgebra = t.eval (regExpAlgebra α) := by
  let S := regExpNodeSpec α (regSelfC α) (regSelfD α)
  let C := t.paddedBalancedTSLP RegExpSym.empty rfl
  have hcf := t.paddedBalancedTSLP_copyFree RegExpSym.empty rfl
  have hout := t.paddedBalancedTSLP_out_sort RegExpSym.empty rfl
  have hdep := regSelfDepth α t
  have h2 := (regExp_eval_invariant C hcf hout hdep C.out).1 hout
    (S.term_mainCol_active C hcf hout hdep C.out hout)
  have h3 := Term.paddedBalancedTSLP_eval (regExpAlgebra α) t RegExpSym.empty rfl
  rw [C.eval_eq_evalGate] at h3
  unfold Term.balancedRegExpCircuit
  rw [S.balancedCircuit_eval RegExpSym.empty rfl (regSelfDepth α) (regExpAlgebra α) t]
  exact h2.trans h3

/-- **Theorem 6.2 (`theorem-reg-exp`)**: For every finite alphabet `α`, given a regular expression
`t : Term (regExpSig α)` of size `n`, one can compute in FOM (and hence in DLOGTIME-uniform `TC⁰`)
an equivalent copy-free circuit `t.balancedRegExpCircuit` over `Reg(α)` in EC-representation of
size `O(n / log n)` and depth `O(log n)`. -/
theorem regExp_balance_fom (α : Type*) [Fintype α] [DecidableEq α] :
    FOMComputableOn
      (fun M : OrderedStruct (wordLanguage (SortedTermToken (regExpSig α).toSortedSignature)) =>
        ∃ t : Term (regExpSig α), M = t.toWordOrderedStruct)
      (fun _M hM => (Classical.choose hM).balancedRegExpCircuit.toECOrderedStruct) ∧
    (∀ t : Term (regExpSig α),
      t.balancedRegExpCircuit.eval (regExpAlgebra α).toSortedAlgebra = t.eval (regExpAlgebra α)) ∧
    ∃ C_s C_d : ℕ, ∀ t : Term (regExpSig α),
      t.balancedRegExpCircuit.CopyFree ∧
      t.balancedRegExpCircuit.size ≤ C_s * (t.size / max 1 (Nat.log 2 t.size)) ∧
      t.balancedRegExpCircuit.depth ≤ C_d * (Nat.log 2 t.size + 1) := by
  obtain ⟨hfom, _, hbounds⟩ := (regExpNodeSpec α (regSelfC α) (regSelfD α)).balancing_fom_tc0
    RegExpSym.empty rfl (regSelfDepth α)
  exact ⟨hfom, fun t => t.balancedRegExpCircuit_eval, hbounds⟩

/-- DLOGTIME-uniform `TC⁰` circuit formulation of **Theorem 6.2 (`theorem-reg-exp`)**. -/
theorem regExp_balance_tc0 (α : Type*) [Fintype α] [DecidableEq α] :
    Nonempty (UniformTC0StructTransform (SortedTermToken (regExpSig α).toSortedSignature)
      (ecLanguage (max 1 (regExpSig α).toSortedSignature.maxRank)
        (Option (CircuitLabel (regExpSig α).toSortedSignature)))
      (fun w => ∃ t : Term (regExpSig α), w = t.toTokens)
      (fun _w _hw hP => (Classical.choose hP).balancedRegExpCircuit.toECOrderedStruct)) ∧
    (∀ t : Term (regExpSig α),
      t.balancedRegExpCircuit.eval (regExpAlgebra α).toSortedAlgebra = t.eval (regExpAlgebra α)) ∧
    ∃ C_s C_d : ℕ, ∀ t : Term (regExpSig α),
      t.balancedRegExpCircuit.CopyFree ∧
      t.balancedRegExpCircuit.size ≤ C_s * (t.size / max 1 (Nat.log 2 t.size)) ∧
      t.balancedRegExpCircuit.depth ≤ C_d * (Nat.log 2 t.size + 1) := by
  obtain ⟨_, htc0, hbounds⟩ := (regExpNodeSpec α (regSelfC α) (regSelfD α)).balancing_fom_tc0
    RegExpSym.empty rfl (regSelfDepth α)
  exact ⟨htc0, fun t => t.balancedRegExpCircuit_eval, hbounds⟩

/-- Unconditional non-degenerate witness for Theorem 6.2 on the size-6 regular expression
`(0 + 1)∗ · 0` over `Fin 2`. -/
theorem regExp_balance_witness :
    ∃ (t : Term (regExpSig (Fin 2))),
      5 ≤ t.size ∧
      t.balancedRegExpCircuit.CopyFree ∧
      t.balancedRegExpCircuit.eval (regExpAlgebra (Fin 2)).toSortedAlgebra =
        ((({[(0 : Fin 2)]} + {[(1 : Fin 2)]})∗ * {[(0 : Fin 2)]}) : Language (Fin 2)) := by
  let t0 : Term (regExpSig (Fin 2)) := .node (RegExpSym.letter (0 : Fin 2)) fun i =>
    absurd (Nat.lt_of_lt_of_eq i.isLt (regExpSig_rank_letter _)) (Nat.not_lt_zero _)
  let t1 : Term (regExpSig (Fin 2)) := .node (RegExpSym.letter (1 : Fin 2)) fun i =>
    absurd (Nat.lt_of_lt_of_eq i.isLt (regExpSig_rank_letter _)) (Nat.not_lt_zero _)
  let tU : Term (regExpSig (Fin 2)) :=
    .node RegExpSym.union (fun i => if i.val = 0 then t0 else t1)
  let tS : Term (regExpSig (Fin 2)) := .node RegExpSym.star (fun _ => tU)
  let t : Term (regExpSig (Fin 2)) :=
    .node RegExpSym.concat (fun i => if i.val = 0 then tS else t0)
  refine ⟨t, ?_, ?_, ?_⟩
  · have hsz : t.size = 6 := by
      have h0 : t0.size = 1 := by dsimp only [t0]; rw [Term.size_node]; simp [regExpSig_rank_letter]
      have h1 : t1.size = 1 := by dsimp only [t1]; rw [Term.size_node]; simp [regExpSig_rank_letter]
      have hU : tU.size = 3 := by
        change 1 + ∑ i : Fin 2, (if i.val = 0 then t0 else t1).size = 3
        rw [Fin.sum_univ_two]; simp [h0, h1]
      have hS : tS.size = 4 := by
        change 1 + ∑ _ : Fin 1, tU.size = 4
        simp [hU]
      change 1 + ∑ i : Fin 2, (if i.val = 0 then tS else t0).size = 6
      rw [Fin.sum_univ_two]; simp [hS, h0]
    omega
  · exact (regExp_balance_fom (Fin 2)).2.2.choose_spec.choose_spec t |>.1
  · refine (t.balancedRegExpCircuit_eval).trans ?_
    have h0 : t0.eval (regExpAlgebra (Fin 2)) = ({[(0 : Fin 2)]} : Language (Fin 2)) :=
      (Term.eval_node _ _ _).trans (regExpAlgebra_evalSym_letter (0 : Fin 2) _)
    have h1 : t1.eval (regExpAlgebra (Fin 2)) = ({[(1 : Fin 2)]} : Language (Fin 2)) :=
      (Term.eval_node _ _ _).trans (regExpAlgebra_evalSym_letter (1 : Fin 2) _)
    have hU : tU.eval (regExpAlgebra (Fin 2)) =
        (({[(0 : Fin 2)]} + {[(1 : Fin 2)]}) : Language (Fin 2)) :=
      (Term.eval_node _ _ _).trans ((regExpAlgebra_evalSym_union _).trans (by
        simp only [↓reduceIte, Nat.one_ne_zero]; exact congrArg₂ (· + ·) h0 h1))
    have hS : tS.eval (regExpAlgebra (Fin 2)) =
        ((({[(0 : Fin 2)]} + {[(1 : Fin 2)]})∗) : Language (Fin 2)) :=
      (Term.eval_node _ _ _).trans ((regExpAlgebra_evalSym_star _).trans (congrArg _ hU))
    exact (Term.eval_node _ _ _).trans ((regExpAlgebra_evalSym_concat _).trans (by
      simp only [↓reduceIte, Nat.one_ne_zero]; exact congrArg₂ (· * ·) hS h0))

end RegExpBalance

end Papers.arxiv_1704_08705
