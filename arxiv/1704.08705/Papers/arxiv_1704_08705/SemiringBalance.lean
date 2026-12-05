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

public import Papers.arxiv_1704_08705.SemiringSpec
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul

/-!
# Semiring Expression Balancing in FOM and DLOGTIME-Uniform TC⁰ (Theorem 6.3)

Formalizes **Theorem 6.3 (`theorem-semiring`)** of Ganardi and Lohrey, *A universal tree balancing
theorem* (`arXiv:1704.08705`, Section 6.2):

* For every semiring `(R, +, ·)` (associative `+` and `·` with left and right distributivity,
  requiring neither `0`, `1`, nor commutativity of `+` or `·`) and finite constant set `C` with
  interpretation `val : C → R`, given an expression `t : Term (semiringSig C)` of size `n`, one can
  compute in FOM (and hence DLOGTIME-uniform `TC⁰`) an equivalent copy-free circuit
  `t.balancedSemiringCircuit` over `semiringAlgebra val` in EC-representation of size
  `O(n / log n)` and depth `O(log n)` (`semiring_balance_fom`, `semiring_balance_tc0`).
* Includes an unconditional non-degenerate witness on a size-5 expression over the non-commutative
  matrix semiring `Matrix (Fin 2) (Fin 2) ℕ` (`semiring_balance_witness`).
-/

public section

namespace Papers.arxiv_1704_08705

open FirstOrder Language Structure
open Cslib.Logic.WordMSO (wordLanguage)

section SemiringBalance

/-! ### Semantic correctness of `semiringNodeSpec` via 16-form linear function closure -/

private theorem semiring_eval_invariant {R C : Type*} [AddSemigroup R] [Semigroup R]
    [LeftDistribClass R] [RightDistribClass R]
    [Fintype C] [DecidableEq C] [Nonempty C] (val : C → R) {c d : ℕ}
    (Circ : SortedCircuit (tslpSignature (semiringSig C))) (hcf : Circ.CopyFree)
    (hout : Circ.gateSort Circ.out = .term) (hdep : Circ.depth ≤ c * Nat.log 2 Circ.size + d) :
    let S := semiringNodeSpec C c d
    let 𝒜 := semiringAlgebra val
    let optEv (u : Fin Circ.size) (col : SemColor) : Option R :=
      if h : S.active (S.kindOf Circ u) col = true then
        some (S.evalAt 𝒜 Circ hcf hout hdep u col h)
      else none
    ∀ u : Fin Circ.size,
      (∀ (hs : Circ.gateSort u = .term) (hact : S.active (S.kindOf Circ u) .v0 = true),
        S.evalAt 𝒜 Circ hcf hout hdep u .v0 hact =
          SortedCircuit.castSort (linearFuncAlgebra 𝒜) hs
            (Circ.evalGate (linearFuncAlgebra 𝒜) u)) ∧
      (∀ (hs : Circ.gateSort u = .ctx) (x : R),
        (SortedCircuit.castSort (linearFuncAlgebra 𝒜) hs
          (Circ.evalGate (linearFuncAlgebra 𝒜) u)).toFun x =
          evalSemiringLin (optEv u .ca) (optEv u .cb) (optEv u .cc1) (optEv u .cc2) x) := by
  intro S 𝒜 optEv u
  let ev : (v : Fin Circ.size) → (col : SemColor) → S.active (S.kindOf Circ v) col = true → R :=
    S.evalAt 𝒜 Circ hcf hout hdep
  have hcast_rfl : ∀ {s₁ s₂ : TslpSort} (h₁ : s₁ = s₂) (h₂ : s₂ = s₁)
      (v : (linearFuncAlgebra 𝒜).Carrier s₂),
      SortedCircuit.castSort (linearFuncAlgebra 𝒜) h₁
        (SortedCircuit.castSort (linearFuncAlgebra 𝒜) h₂ v) = v := by
    rintro _ _ rfl _ _; rfl
  have hev_copy : ∀ {v : Fin Circ.size} {col : SemColor}
      (hact : S.active (S.kindOf Circ v) col = true)
      (hgl : S.gateLab (S.kindOf Circ v) col = .copy)
      {v' : Fin Circ.size} {col' : SemColor} {hact' : S.active (S.kindOf Circ v') col' = true}
      (hs0 : (S.outCircuit Circ hcf hout hdep).graph.succ (S.nodeOf Circ hcf hout hdep v col hact)
        ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)⟩ =
        some (S.nodeOf Circ hcf hout hdep v' col' hact')),
      ev v col hact = ev v' col' hact' := by
    intro v col hact hgl v' col' hact' hs0
    exact (S.evalAt_copy 𝒜 Circ hcf hout hdep hact hgl _ hs0).trans
      (S.evalAt_eq_evalGate 𝒜 Circ hcf hout hdep v' col' hact').symm
  have hev_op2 : ∀ {v : Fin Circ.size} {col : SemColor} (f : (semiringSig C).Sym)
      (hr2 : (semiringSig C).rank f = 2)
      (hact : S.active (S.kindOf Circ v) col = true)
      (hgl : S.gateLab (S.kindOf Circ v) col = .op f)
      {v0 v1 : Fin Circ.size} {col0 col1 : SemColor}
      {hact0 : S.active (S.kindOf Circ v0) col0 = true}
      {hact1 : S.active (S.kindOf Circ v1) col1 = true}
      (hs0 : (S.outCircuit Circ hcf hout hdep).graph.succ (S.nodeOf Circ hcf hout hdep v col hact)
        (semO0 C) = some (S.nodeOf Circ hcf hout hdep v0 col0 hact0))
      (hs1 : (S.outCircuit Circ hcf hout hdep).graph.succ (S.nodeOf Circ hcf hout hdep v col hact)
        (semO1 C) = some (S.nodeOf Circ hcf hout hdep v1 col1 hact1)),
      ev v col hact = 𝒜.evalSym f (fun i =>
        if i.val = 0 then ev v0 col0 hact0 else ev v1 col1 hact1) := by
    intro v col f hr2 hact hgl v0 v1 col0 col1 hact0 hact1 hs0 hs1
    dsimp only [ev]
    rw [S.evalAt_op 𝒜 Circ hcf hout hdep hact f hgl
      (fun i => if i.val = 0 then S.nodeOf Circ hcf hout hdep v0 col0 hact0
        else S.nodeOf Circ hcf hout hdep v1 col1 hact1) fun i => by
      by_cases hi : i.val = 0
      · simp only [hi, ↓reduceIte]; exact hs0
      · simp only [hi, ↓reduceIte]
        have hi1 : i.val = 1 := by have := i.isLt; omega
        have heq : (⟨i.val, lt_of_lt_of_le i.isLt
            (((semiringSig C).toSortedSignature.arity_le_maxRank f).trans
              (Nat.le_max_right _ _))⟩ :
            Fin (max 1 (semiringSig C).toSortedSignature.maxRank)) = semO1 C := Fin.ext hi1
        rw [heq]; exact hs1]
    congr 1; funext i; by_cases hi : i.val = 0
    · simp only [eq_true hi, ↓reduceIte]
      have h0 : ∀ w, w = S.nodeOf Circ hcf hout hdep v0 col0 hact0 →
          (S.outCircuit Circ hcf hout hdep).evalGate 𝒜.toSortedAlgebra w =
            S.evalAt 𝒜 Circ hcf hout hdep v0 col0 hact0 := by
        rintro _ rfl; exact (S.evalAt_eq_evalGate 𝒜 Circ hcf hout hdep v0 col0 hact0).symm
      exact h0 _ (ite_eq_left_of_eq_true _ _ (eq_true hi))
    · simp only [eq_false hi, ↓reduceIte]
      have h1 : ∀ w, w = S.nodeOf Circ hcf hout hdep v1 col1 hact1 →
          (S.outCircuit Circ hcf hout hdep).evalGate 𝒜.toSortedAlgebra w =
            S.evalAt 𝒜 Circ hcf hout hdep v1 col1 hact1 := by
        rintro _ rfl; exact (S.evalAt_eq_evalGate 𝒜 Circ hcf hout hdep v1 col1 hact1).symm
      exact h1 _ (ite_eq_right_of_eq_false _ _ (eq_false hi))
  have hadd_eval : ∀ w0 w1 : R,
      𝒜.evalSym SemiringSym.add (fun i => if i.val = 0 then w0 else w1) = w0 + w1 := fun _ _ => rfl
  have hmul_eval : ∀ w0 w1 : R,
      𝒜.evalSym SemiringSym.mul (fun i => if i.val = 0 then w0 else w1) = w0 * w1 := fun _ _ => rfl
  have hopt_some : ∀ {v : Fin Circ.size} {col : SemColor}
      (h : S.active (S.kindOf Circ v) col = true), optEv v col = some (ev v col h) := by
    intro v col h; simp only [optEv, h, ↓reduceDIte]; rfl
  have hopt_none : ∀ {v : Fin Circ.size} {col : SemColor}
      (h : S.active (S.kindOf Circ v) col = false), optEv v col = none := by
    intro v col h; simp only [optEv, h, Bool.false_eq_true, ↓reduceDIte]
  induction u using (Circ.graph.isAcyclic_iff_wf.mp Circ.acyclic).induction with
  | h u ih =>
      cases hl : Circ.gateLabel u with
      | copy => exact absurd hl (hcf u)
      | op op =>
          have hwt := Circ.wellTyped u; rw [hl] at hwt
          cases op with
          | termOp f =>
              refine ⟨fun hs hact => ?_, fun hs => (by
                simp only [hs, tslpSignature_outSort_termOp] at hwt; cases hwt.1)⟩
              have hku : S.kindOf Circ u = .termOp f := semiringNodeSpec_kindOf_termOp Circ hl
              have hch : ∀ i : Fin ((semiringSig C).rank f),
                  ∃ v, Circ.graph.succ u ⟨i.val, lt_of_lt_of_le i.isLt
                    (((tslpSignature (semiringSig C)).arity_le_maxRank (.termOp f)).trans
                      (Nat.le_max_right _ _))⟩ = some v ∧ Circ.gateSort v = .term := fun i => by
                have hi := hwt.2 ⟨i.val, lt_of_lt_of_le i.isLt
                  (((tslpSignature (semiringSig C)).arity_le_maxRank (.termOp f)).trans
                    (Nat.le_max_right _ _))⟩
                simpa [tslpSignature_arity_termOp, tslpSignature_argSort_termOp, i.isLt] using hi
              let ch : Fin ((semiringSig C).rank f) → Fin Circ.size :=
                fun i => Classical.choose (hch i)
              have hch_s : ∀ i, Circ.graph.succ u ⟨i.val, _⟩ = some (ch i) :=
                fun i => (Classical.choose_spec (hch i)).1
              have hch_t : ∀ i, Circ.gateSort (ch i) = .term :=
                fun i => (Classical.choose_spec (hch i)).2
              have hch_act : ∀ i, S.active (S.kindOf Circ (ch i)) .v0 = true :=
                fun i => S.term_mainCol_active Circ hcf hout hdep (ch i) (hch_t i)
              have hC := Circ.evalGate_op (linearFuncAlgebra 𝒜) u (.termOp f) hl hwt.1
                ch hch_s hch_t
              rw [(congrArg (SortedCircuit.castSort (linearFuncAlgebra 𝒜) hs) hC).trans
                (hcast_rfl hs _ _)]
              change ev u .v0 hact = 𝒜.evalSym f fun i =>
                SortedCircuit.castSort (linearFuncAlgebra 𝒜) (hch_t i)
                  (Circ.evalGate (linearFuncAlgebra 𝒜) (ch i))
              dsimp only [ev]
              rw [S.evalAt_op 𝒜 Circ hcf hout hdep hact f (by rw [hku]; rfl)
                (fun i => S.nodeOf Circ hcf hout hdep (ch i) .v0 (hch_act i)) (fun i => by
                  refine S.outCircuit_succ_child Circ hcf hout hdep hact ?_ (hch_s i) (hch_act i)
                  rw [hku]; exact semiringNodeSpec_wire_termOp f i)]
              congr 1; funext i
              rw [← S.evalAt_eq_evalGate]
              exact (ih (ch i) ⟨_, hch_s i⟩).1 (hch_t i) (hch_act i)
          | sub =>
              refine ⟨fun hs hact => ?_, fun hs => (by
                simp only [hs, tslpSignature_outSort_sub] at hwt; cases hwt.1)⟩
              obtain ⟨p, x, hp, hps, hx, hxs⟩ := semCircuit_sub_children Circ hl
              have hC := Circ.evalGate_op (linearFuncAlgebra 𝒜) u .sub hl hwt.1
                (fun i => if i.val = 0 then p else x)
                (fun i => by
                  fin_cases i
                  · exact (congrArg (Circ.graph.succ u) (Fin.ext (semD0_val C).symm)).trans hp
                  · exact (congrArg (Circ.graph.succ u) (Fin.ext (semD1_val C).symm)).trans hx)
                (fun i => by
                  fin_cases i <;> simp [tslpSignature_argSort_sub, hps, hxs])
              rw [(congrArg (SortedCircuit.castSort (linearFuncAlgebra 𝒜) hs) hC).trans
                (hcast_rfl hs _ _)]
              change ev u .v0 hact =
                (SortedCircuit.castSort (linearFuncAlgebra 𝒜) hps
                  (Circ.evalGate (linearFuncAlgebra 𝒜) p)).toFun
                (SortedCircuit.castSort (linearFuncAlgebra 𝒜) hxs
                  (Circ.evalGate (linearFuncAlgebra 𝒜) x))
              have hx_act : S.active (S.kindOf Circ x) .v0 = true :=
                S.term_mainCol_active Circ hcf hout hdep x hxs
              have hx_ev : ev x .v0 hx_act =
                  SortedCircuit.castSort (linearFuncAlgebra 𝒜) hxs
                    (Circ.evalGate (linearFuncAlgebra 𝒜) x) := (ih x ⟨semD1 C, hx⟩).1 hxs hx_act
              have hku : S.kindOf Circ u = .nonTerm (.sub (semFlagsOf Circ p)) :=
                semiringNodeSpec_kindOf_sub Circ hl hp
              have hcp := semCtxActive_iff Circ hcf hps
              have hacts := semiringNodeSpec_sub_active (C := C) (c := c) (d := d)
                (semFlagsOf Circ p)
              have hact1 : S.active (S.kindOf Circ u) .sub1 = true := hku ▸ hacts.1
              have hact2 : S.active (S.kindOf Circ u) .sub2 = true := hku ▸ hacts.2.1
              have hact3 : S.active (S.kindOf Circ u) .sub3 = true := hku ▸ hacts.2.2
              have h_s1 : ev u .sub1 hact1 = optMulL (optEv p .ca) (ev x .v0 hx_act) := by
                cases hpa : (semFlagsOf Circ p).hasA
                · have hs := semiringNodeSpec_sub_sub1_false (C := C) (c := c) (d := d) hpa
                  rw [hopt_none (hcp.1.trans hpa), optMulL_none]
                  exact hev_copy hact1 (hku ▸ hs.1)
                    (S.outCircuit_succ_child Circ hcf hout hdep hact1 (hku ▸ hs.2) hx hx_act)
                · have hs := semiringNodeSpec_sub_sub1_true (C := C) (c := c) (d := d) hpa
                  have ha_p : S.active (S.kindOf Circ p) .ca = true := hcp.1.trans hpa
                  rw [hopt_some ha_p, optMulL_some]
                  rw [hev_op2 SemiringSym.mul rfl hact1 (hku ▸ hs.1)
                    (S.outCircuit_succ_child Circ hcf hout hdep hact1 (hku ▸ hs.2.1) hp ha_p)
                    (S.outCircuit_succ_child Circ hcf hout hdep hact1 (hku ▸ hs.2.2) hx hx_act),
                    hmul_eval]
              have h_s2 : ev u .sub2 hact2 = optMulR (ev u .sub1 hact1) (optEv p .cb) := by
                cases hpb : (semFlagsOf Circ p).hasB
                · have hs := semiringNodeSpec_sub_sub2_false (C := C) (c := c) (d := d) hpb
                  rw [hopt_none (hcp.2.1.trans hpb), optMulR_none]
                  exact hev_copy hact2 (hku ▸ hs.1)
                    (S.outCircuit_succ_stay Circ hcf hout hdep hact2 (hku ▸ hs.2))
                · have hs := semiringNodeSpec_sub_sub2_true (C := C) (c := c) (d := d) hpb
                  have hb_p : S.active (S.kindOf Circ p) .cb = true := hcp.2.1.trans hpb
                  rw [hopt_some hb_p, optMulR_some]
                  rw [hev_op2 SemiringSym.mul rfl hact2 (hku ▸ hs.1)
                    (S.outCircuit_succ_stay Circ hcf hout hdep hact2 (hku ▸ hs.2.1))
                    (S.outCircuit_succ_child Circ hcf hout hdep hact2 (hku ▸ hs.2.2) hp hb_p),
                    hmul_eval]
              have h_s3 : ev u .sub3 hact3 = optAddL (optEv p .cc1) (ev u .sub2 hact2) := by
                cases hpc1 : (semFlagsOf Circ p).hasC1
                · have hs := semiringNodeSpec_sub_sub3_false (C := C) (c := c) (d := d) hpc1
                  rw [hopt_none (hcp.2.2.1.trans hpc1), optAddL_none]
                  exact hev_copy hact3 (hku ▸ hs.1)
                    (S.outCircuit_succ_stay Circ hcf hout hdep hact3 (hku ▸ hs.2))
                · have hs := semiringNodeSpec_sub_sub3_true (C := C) (c := c) (d := d) hpc1
                  have hc1_p : S.active (S.kindOf Circ p) .cc1 = true := hcp.2.2.1.trans hpc1
                  rw [hopt_some hc1_p, optAddL_some]
                  rw [hev_op2 SemiringSym.add rfl hact3 (hku ▸ hs.1)
                    (S.outCircuit_succ_child Circ hcf hout hdep hact3 (hku ▸ hs.2.1) hp hc1_p)
                    (S.outCircuit_succ_stay Circ hcf hout hdep hact3 (hku ▸ hs.2.2)), hadd_eval]
              have h_v0 : ev u .v0 hact = optAddR (ev u .sub3 hact3) (optEv p .cc2) := by
                cases hpc2 : (semFlagsOf Circ p).hasC2
                · have hs := semiringNodeSpec_sub_v0_false (C := C) (c := c) (d := d) hpc2
                  rw [hopt_none (hcp.2.2.2.trans hpc2), optAddR_none]
                  exact hev_copy hact (hku ▸ hs.1)
                    (S.outCircuit_succ_stay Circ hcf hout hdep hact (hku ▸ hs.2))
                · have hs := semiringNodeSpec_sub_v0_true (C := C) (c := c) (d := d) hpc2
                  have hc2_p : S.active (S.kindOf Circ p) .cc2 = true := hcp.2.2.2.trans hpc2
                  rw [hopt_some hc2_p, optAddR_some]
                  rw [hev_op2 SemiringSym.add rfl hact (hku ▸ hs.1)
                    (S.outCircuit_succ_stay Circ hcf hout hdep hact (hku ▸ hs.2.1))
                    (S.outCircuit_succ_child Circ hcf hout hdep hact (hku ▸ hs.2.2) hp hc2_p),
                    hadd_eval]
              rw [h_v0, h_s3, h_s2, h_s1, ← hx_ev, (ih p ⟨semD0 C, hp⟩).2 hps]
              rfl
          | ctxOp g gidx =>
              refine ⟨fun hs => (by
                simp only [hs, tslpSignature_outSort_ctxOp] at hwt; cases hwt.1),
                fun hs x => ?_⟩
              rcases semiring_ctxOp_cases g gidx with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
              · obtain ⟨y, hy, hys⟩ := semCircuit_ctxOp_child Circ (by rfl) hl
                have hC := Circ.evalGate_op (linearFuncAlgebra 𝒜) u (semAdd0Op C) hl hwt.1
                  (fun _ => y)
                  (fun i => by
                    have hi : i.val = 0 :=
                      Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq i.isLt (semAdd0Op_arity C))
                    have heq : (⟨i.val, lt_of_lt_of_le i.isLt
                        (((tslpSignature (semiringSig C)).arity_le_maxRank (semAdd0Op C)).trans
                          (Nat.le_max_right _ _))⟩ :
                        Fin (max 1 (tslpSignature (semiringSig C)).maxRank)) =
                        semD0 C := Fin.ext hi
                    rw [heq]; exact hy)
                  (fun _ => hys)
                rw [(congrArg (SortedCircuit.castSort (linearFuncAlgebra 𝒜) hs) hC).trans
                  (hcast_rfl hs _ _)]
                have hku : S.kindOf Circ u = .nonTerm .ctxAdd0 :=
                  semiringNodeSpec_kindOf_ctxAdd0 Circ hl
                have hy_act : S.active (S.kindOf Circ y) .v0 = true :=
                  S.term_mainCol_active Circ hcf hout hdep y hys
                have hcc2 : S.active (S.kindOf Circ u) .cc2 = true := by rw [hku]; rfl
                have h_e : ev u .cc2 hcc2 = ev y .v0 hy_act := by
                  rw [hev_copy hcc2 (by rw [hku]; rfl)
                    (S.outCircuit_succ_child Circ hcf hout hdep hcc2 (by rw [hku]; rfl) hy hy_act)]
                have hy_ev : ev y .v0 hy_act =
                    SortedCircuit.castSort (linearFuncAlgebra 𝒜) hys
                      (Circ.evalGate (linearFuncAlgebra 𝒜) y) := (ih y ⟨semD0 C, hy⟩).1 hys hy_act
                rw [hopt_none (by rw [hku]; rfl), hopt_none (by rw [hku]; rfl),
                  hopt_none (by rw [hku]; rfl), hopt_some hcc2, h_e, evalSemiringLin_add_left,
                  hy_ev]; rfl
              · obtain ⟨y, hy, hys⟩ := semCircuit_ctxOp_child Circ (by rfl) hl
                have hC := Circ.evalGate_op (linearFuncAlgebra 𝒜) u (semAdd1Op C) hl hwt.1
                  (fun _ => y)
                  (fun i => by
                    have hi : i.val = 0 :=
                      Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq i.isLt (semAdd1Op_arity C))
                    have heq : (⟨i.val, lt_of_lt_of_le i.isLt
                        (((tslpSignature (semiringSig C)).arity_le_maxRank (semAdd1Op C)).trans
                          (Nat.le_max_right _ _))⟩ :
                        Fin (max 1 (tslpSignature (semiringSig C)).maxRank)) =
                        semD0 C := Fin.ext hi
                    rw [heq]; exact hy)
                  (fun _ => hys)
                rw [(congrArg (SortedCircuit.castSort (linearFuncAlgebra 𝒜) hs) hC).trans
                  (hcast_rfl hs _ _)]
                have hku : S.kindOf Circ u = .nonTerm .ctxAdd1 :=
                  semiringNodeSpec_kindOf_ctxAdd1 Circ hl
                have hy_act : S.active (S.kindOf Circ y) .v0 = true :=
                  S.term_mainCol_active Circ hcf hout hdep y hys
                have hcc1 : S.active (S.kindOf Circ u) .cc1 = true := by rw [hku]; rfl
                have h_e : ev u .cc1 hcc1 = ev y .v0 hy_act := by
                  rw [hev_copy hcc1 (by rw [hku]; rfl)
                    (S.outCircuit_succ_child Circ hcf hout hdep hcc1 (by rw [hku]; rfl) hy hy_act)]
                have hy_ev : ev y .v0 hy_act =
                    SortedCircuit.castSort (linearFuncAlgebra 𝒜) hys
                      (Circ.evalGate (linearFuncAlgebra 𝒜) y) := (ih y ⟨semD0 C, hy⟩).1 hys hy_act
                rw [hopt_none (by rw [hku]; rfl), hopt_none (by rw [hku]; rfl),
                  hopt_some hcc1, hopt_none (by rw [hku]; rfl), h_e, evalSemiringLin_add_right,
                  hy_ev]; rfl
              · obtain ⟨y, hy, hys⟩ := semCircuit_ctxOp_child Circ (by rfl) hl
                have hC := Circ.evalGate_op (linearFuncAlgebra 𝒜) u (semMul0Op C) hl hwt.1
                  (fun _ => y)
                  (fun i => by
                    have hi : i.val = 0 :=
                      Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq i.isLt (semMul0Op_arity C))
                    have heq : (⟨i.val, lt_of_lt_of_le i.isLt
                        (((tslpSignature (semiringSig C)).arity_le_maxRank (semMul0Op C)).trans
                          (Nat.le_max_right _ _))⟩ :
                        Fin (max 1 (tslpSignature (semiringSig C)).maxRank)) =
                        semD0 C := Fin.ext hi
                    rw [heq]; exact hy)
                  (fun _ => hys)
                rw [(congrArg (SortedCircuit.castSort (linearFuncAlgebra 𝒜) hs) hC).trans
                  (hcast_rfl hs _ _)]
                have hku : S.kindOf Circ u = .nonTerm .ctxMul0 :=
                  semiringNodeSpec_kindOf_ctxMul0 Circ hl
                have hy_act : S.active (S.kindOf Circ y) .v0 = true :=
                  S.term_mainCol_active Circ hcf hout hdep y hys
                have hcb : S.active (S.kindOf Circ u) .cb = true := by rw [hku]; rfl
                have h_e : ev u .cb hcb = ev y .v0 hy_act := by
                  rw [hev_copy hcb (by rw [hku]; rfl)
                    (S.outCircuit_succ_child Circ hcf hout hdep hcb (by rw [hku]; rfl) hy hy_act)]
                have hy_ev : ev y .v0 hy_act =
                    SortedCircuit.castSort (linearFuncAlgebra 𝒜) hys
                      (Circ.evalGate (linearFuncAlgebra 𝒜) y) := (ih y ⟨semD0 C, hy⟩).1 hys hy_act
                rw [hopt_none (by rw [hku]; rfl), hopt_some hcb,
                  hopt_none (by rw [hku]; rfl), hopt_none (by rw [hku]; rfl), h_e,
                  evalSemiringLin_mul_left, hy_ev]; rfl
              · obtain ⟨y, hy, hys⟩ := semCircuit_ctxOp_child Circ (by rfl) hl
                have hC := Circ.evalGate_op (linearFuncAlgebra 𝒜) u (semMul1Op C) hl hwt.1
                  (fun _ => y)
                  (fun i => by
                    have hi : i.val = 0 :=
                      Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq i.isLt (semMul1Op_arity C))
                    have heq : (⟨i.val, lt_of_lt_of_le i.isLt
                        (((tslpSignature (semiringSig C)).arity_le_maxRank (semMul1Op C)).trans
                          (Nat.le_max_right _ _))⟩ :
                        Fin (max 1 (tslpSignature (semiringSig C)).maxRank)) =
                        semD0 C := Fin.ext hi
                    rw [heq]; exact hy)
                  (fun _ => hys)
                rw [(congrArg (SortedCircuit.castSort (linearFuncAlgebra 𝒜) hs) hC).trans
                  (hcast_rfl hs _ _)]
                have hku : S.kindOf Circ u = .nonTerm .ctxMul1 :=
                  semiringNodeSpec_kindOf_ctxMul1 Circ hl
                have hy_act : S.active (S.kindOf Circ y) .v0 = true :=
                  S.term_mainCol_active Circ hcf hout hdep y hys
                have hca : S.active (S.kindOf Circ u) .ca = true := by rw [hku]; rfl
                have h_e : ev u .ca hca = ev y .v0 hy_act := by
                  rw [hev_copy hca (by rw [hku]; rfl)
                    (S.outCircuit_succ_child Circ hcf hout hdep hca (by rw [hku]; rfl) hy hy_act)]
                have hy_ev : ev y .v0 hy_act =
                    SortedCircuit.castSort (linearFuncAlgebra 𝒜) hys
                      (Circ.evalGate (linearFuncAlgebra 𝒜) y) := (ih y ⟨semD0 C, hy⟩).1 hys hy_act
                rw [hopt_some hca, hopt_none (by rw [hku]; rfl),
                  hopt_none (by rw [hku]; rfl), hopt_none (by rw [hku]; rfl), h_e,
                  evalSemiringLin_mul_right, hy_ev]; rfl
          | comp =>
              refine ⟨fun hs => (by
                simp only [hs, tslpSignature_outSort_comp] at hwt; cases hwt.1),
                fun hs x => ?_⟩
              obtain ⟨p, q, hp, hps, hq, hqs⟩ := semCircuit_comp_children Circ hl
              have hpne := semFlagsOf_nonEmpty_of_ctx Circ hcf p hps
              have hqne := semFlagsOf_nonEmpty_of_ctx Circ hcf q hqs
              have hcp := semCtxActive_iff Circ hcf hps
              have hcq := semCtxActive_iff Circ hcf hqs
              let fp : NonEmptySemFlags := ⟨semFlagsOf Circ p, hpne⟩
              let fq : NonEmptySemFlags := ⟨semFlagsOf Circ q, hqne⟩
              have hku : S.kindOf Circ u = .nonTerm (.comp fp fq) :=
                semiringNodeSpec_kindOf_comp Circ hl hp hq hpne hqne
              have hC := Circ.evalGate_op (linearFuncAlgebra 𝒜) u .comp hl hwt.1
                (fun i => if i.val = 0 then p else q)
                (fun i => by
                  fin_cases i
                  · exact (congrArg (Circ.graph.succ u) (Fin.ext (semD0_val C).symm)).trans hp
                  · exact (congrArg (Circ.graph.succ u) (Fin.ext (semD1_val C).symm)).trans hq)
                (fun i => by fin_cases i <;> simp [tslpSignature_argSort_comp, hps, hqs])
              have h_optA : optEv u .ca = optMul (optEv p .ca) (optEv q .ca) := by
                cases hpa : fp.1.hasA <;> cases hqa : fq.1.hasA
                · have hs := semiringNodeSpec_comp_ca_ff (C := C) (c := c) (d := d) hpa hqa
                  rw [hopt_none (hku ▸ hs), hopt_none (hcp.1.trans hpa),
                    hopt_none (hcq.1.trans hqa), optMul_none_left]
                · have hs := semiringNodeSpec_comp_ca_ft (C := C) (c := c) (d := d) hpa hqa
                  have hu : S.active (S.kindOf Circ u) .ca = true := hku ▸ hs.1
                  have hq' : S.active (S.kindOf Circ q) .ca = true := hcq.1.trans hqa
                  rw [hopt_some hu, hopt_none (hcp.1.trans hpa), hopt_some hq', optMul_none_left]
                  congr 1
                  exact hev_copy hu (hku ▸ hs.2.1)
                    (S.outCircuit_succ_child Circ hcf hout hdep hu (hku ▸ hs.2.2) hq hq')
                · have hs := semiringNodeSpec_comp_ca_tf (C := C) (c := c) (d := d) hpa hqa
                  have hu : S.active (S.kindOf Circ u) .ca = true := hku ▸ hs.1
                  have hp' : S.active (S.kindOf Circ p) .ca = true := hcp.1.trans hpa
                  rw [hopt_some hu, hopt_some hp', hopt_none (hcq.1.trans hqa), optMul_none_right]
                  congr 1
                  exact hev_copy hu (hku ▸ hs.2.1)
                    (S.outCircuit_succ_child Circ hcf hout hdep hu (hku ▸ hs.2.2) hp hp')
                · have hs := semiringNodeSpec_comp_ca_tt (C := C) (c := c) (d := d) hpa hqa
                  have hu : S.active (S.kindOf Circ u) .ca = true := hku ▸ hs.1
                  have hp' : S.active (S.kindOf Circ p) .ca = true := hcp.1.trans hpa
                  have hq' : S.active (S.kindOf Circ q) .ca = true := hcq.1.trans hqa
                  rw [hopt_some hu, hopt_some hp', hopt_some hq', optMul_some]
                  congr 1
                  rw [hev_op2 SemiringSym.mul rfl hu (hku ▸ hs.2.1)
                    (S.outCircuit_succ_child Circ hcf hout hdep hu (hku ▸ hs.2.2.1) hp hp')
                    (S.outCircuit_succ_child Circ hcf hout hdep hu (hku ▸ hs.2.2.2) hq hq'),
                    hmul_eval]
              have h_optB : optEv u .cb = optMul (optEv q .cb) (optEv p .cb) := by
                cases hpb : fp.1.hasB <;> cases hqb : fq.1.hasB
                · have hs := semiringNodeSpec_comp_cb_ff (C := C) (c := c) (d := d) hpb hqb
                  rw [hopt_none (hku ▸ hs), hopt_none (hcq.2.1.trans hqb),
                    hopt_none (hcp.2.1.trans hpb), optMul_none_left]
                · have hs := semiringNodeSpec_comp_cb_ft (C := C) (c := c) (d := d) hpb hqb
                  have hu : S.active (S.kindOf Circ u) .cb = true := hku ▸ hs.1
                  have hq' : S.active (S.kindOf Circ q) .cb = true := hcq.2.1.trans hqb
                  rw [hopt_some hu, hopt_some hq', hopt_none (hcp.2.1.trans hpb), optMul_none_right]
                  congr 1
                  exact hev_copy hu (hku ▸ hs.2.1)
                    (S.outCircuit_succ_child Circ hcf hout hdep hu (hku ▸ hs.2.2) hq hq')
                · have hs := semiringNodeSpec_comp_cb_tf (C := C) (c := c) (d := d) hpb hqb
                  have hu : S.active (S.kindOf Circ u) .cb = true := hku ▸ hs.1
                  have hp' : S.active (S.kindOf Circ p) .cb = true := hcp.2.1.trans hpb
                  rw [hopt_some hu, hopt_none (hcq.2.1.trans hqb), hopt_some hp', optMul_none_left]
                  congr 1
                  exact hev_copy hu (hku ▸ hs.2.1)
                    (S.outCircuit_succ_child Circ hcf hout hdep hu (hku ▸ hs.2.2) hp hp')
                · have hs := semiringNodeSpec_comp_cb_tt (C := C) (c := c) (d := d) hpb hqb
                  have hu : S.active (S.kindOf Circ u) .cb = true := hku ▸ hs.1
                  have hp' : S.active (S.kindOf Circ p) .cb = true := hcp.2.1.trans hpb
                  have hq' : S.active (S.kindOf Circ q) .cb = true := hcq.2.1.trans hqb
                  rw [hopt_some hu, hopt_some hq', hopt_some hp', optMul_some]
                  congr 1
                  rw [hev_op2 SemiringSym.mul rfl hu (hku ▸ hs.2.1)
                    (S.outCircuit_succ_child Circ hcf hout hdep hu (hku ▸ hs.2.2.1) hq hq')
                    (S.outCircuit_succ_child Circ hcf hout hdep hu (hku ▸ hs.2.2.2) hp hp'),
                    hmul_eval]
              have h_sc1R : ∀ (hqc : fq.1.hasC1 = true),
                  ∃ hR : S.active (S.kindOf Circ u) .sc1R = true,
                    some (ev u .sc1R hR) =
                      optScaleR (optScaleL (optEv p .ca) (optEv q .cc1)) (optEv p .cb) := by
                intro hqc
                have hsc := semiringNodeSpec_comp_sc1_active (C := C) (c := c) (d := d)
                  (fp := fp) hqc
                have hL : S.active (S.kindOf Circ u) .sc1L = true := hku ▸ hsc.1
                have hR : S.active (S.kindOf Circ u) .sc1R = true := hku ▸ hsc.2
                have hq' : S.active (S.kindOf Circ q) .cc1 = true := hcq.2.2.1.trans hqc
                have hevL : ev u .sc1L hL = optMulL (optEv p .ca) (ev q .cc1 hq') := by
                  cases hpa : fp.1.hasA
                  · have hs := semiringNodeSpec_comp_sc1L_false (C := C) (c := c) (d := d) hqc hpa
                    rw [hopt_none (hcp.1.trans hpa), optMulL_none]
                    exact hev_copy hL (hku ▸ hs.1)
                      (S.outCircuit_succ_child Circ hcf hout hdep hL (hku ▸ hs.2) hq hq')
                  · have hs := semiringNodeSpec_comp_sc1L_true (C := C) (c := c) (d := d) hqc hpa
                    have hp' : S.active (S.kindOf Circ p) .ca = true := hcp.1.trans hpa
                    rw [hopt_some hp', optMulL_some]
                    rw [hev_op2 SemiringSym.mul rfl hL (hku ▸ hs.1)
                      (S.outCircuit_succ_child Circ hcf hout hdep hL (hku ▸ hs.2.1) hp hp')
                      (S.outCircuit_succ_child Circ hcf hout hdep hL (hku ▸ hs.2.2) hq hq'),
                      hmul_eval]
                refine ⟨hR, ?_⟩
                rw [hopt_some hq', optScaleL_some, optScaleR_some]
                congr 1; rw [← hevL]
                cases hpb : fp.1.hasB
                · have hs := semiringNodeSpec_comp_sc1R_false (C := C) (c := c) (d := d) hqc hpb
                  rw [hopt_none (hcp.2.1.trans hpb), optMulR_none]
                  exact hev_copy hR (hku ▸ hs.1)
                    (S.outCircuit_succ_stay Circ hcf hout hdep hR (hku ▸ hs.2))
                · have hs := semiringNodeSpec_comp_sc1R_true (C := C) (c := c) (d := d) hqc hpb
                  have hp' : S.active (S.kindOf Circ p) .cb = true := hcp.2.1.trans hpb
                  rw [hopt_some hp', optMulR_some]
                  rw [hev_op2 SemiringSym.mul rfl hR (hku ▸ hs.1)
                    (S.outCircuit_succ_stay Circ hcf hout hdep hR (hku ▸ hs.2.1))
                    (S.outCircuit_succ_child Circ hcf hout hdep hR (hku ▸ hs.2.2) hp hp'),
                    hmul_eval]
              have h_optC1 : optEv u .cc1 =
                  optAdd (optEv p .cc1)
                    (optScaleR (optScaleL (optEv p .ca) (optEv q .cc1)) (optEv p .cb)) := by
                cases hpc : fp.1.hasC1 <;> cases hqc : fq.1.hasC1
                · have hs := semiringNodeSpec_comp_cc1_ff (C := C) (c := c) (d := d) hpc hqc
                  rw [hopt_none (hku ▸ hs), hopt_none (hcp.2.2.1.trans hpc),
                    hopt_none (hcq.2.2.1.trans hqc), optScaleL_none, optScaleR_none,
                    optAdd_none_left]
                · obtain ⟨hR, hRv⟩ := h_sc1R hqc
                  have hs := semiringNodeSpec_comp_cc1_ft (C := C) (c := c) (d := d) hpc hqc
                  have hu : S.active (S.kindOf Circ u) .cc1 = true := hku ▸ hs.1
                  rw [hopt_some hu, hopt_none (hcp.2.2.1.trans hpc), ← hRv, optAdd_none_left]
                  congr 1
                  exact hev_copy hu (hku ▸ hs.2.1)
                    (S.outCircuit_succ_stay Circ hcf hout hdep hu (hku ▸ hs.2.2))
                · have hs := semiringNodeSpec_comp_cc1_tf (C := C) (c := c) (d := d) hpc hqc
                  have hu : S.active (S.kindOf Circ u) .cc1 = true := hku ▸ hs.1
                  have hp' : S.active (S.kindOf Circ p) .cc1 = true := hcp.2.2.1.trans hpc
                  rw [hopt_some hu, hopt_some hp', hopt_none (hcq.2.2.1.trans hqc),
                    optScaleL_none, optScaleR_none, optAdd_none_right]
                  congr 1
                  exact hev_copy hu (hku ▸ hs.2.1)
                    (S.outCircuit_succ_child Circ hcf hout hdep hu (hku ▸ hs.2.2) hp hp')
                · obtain ⟨hR, hRv⟩ := h_sc1R hqc
                  have hs := semiringNodeSpec_comp_cc1_tt (C := C) (c := c) (d := d) hpc hqc
                  have hu : S.active (S.kindOf Circ u) .cc1 = true := hku ▸ hs.1
                  have hp' : S.active (S.kindOf Circ p) .cc1 = true := hcp.2.2.1.trans hpc
                  rw [hopt_some hu, hopt_some hp', ← hRv, optAdd_some]
                  congr 1
                  rw [hev_op2 SemiringSym.add rfl hu (hku ▸ hs.2.1)
                    (S.outCircuit_succ_child Circ hcf hout hdep hu (hku ▸ hs.2.2.1) hp hp')
                    (S.outCircuit_succ_stay Circ hcf hout hdep hu (hku ▸ hs.2.2.2)), hadd_eval]
              have h_sc2R : ∀ (hqc : fq.1.hasC2 = true),
                  ∃ hR : S.active (S.kindOf Circ u) .sc2R = true,
                    some (ev u .sc2R hR) =
                      optScaleR (optScaleL (optEv p .ca) (optEv q .cc2)) (optEv p .cb) := by
                intro hqc
                have hsc := semiringNodeSpec_comp_sc2_active (C := C) (c := c) (d := d)
                  (fp := fp) hqc
                have hL : S.active (S.kindOf Circ u) .sc2L = true := hku ▸ hsc.1
                have hR : S.active (S.kindOf Circ u) .sc2R = true := hku ▸ hsc.2
                have hq' : S.active (S.kindOf Circ q) .cc2 = true := hcq.2.2.2.trans hqc
                have hevL : ev u .sc2L hL = optMulL (optEv p .ca) (ev q .cc2 hq') := by
                  cases hpa : fp.1.hasA
                  · have hs := semiringNodeSpec_comp_sc2L_false (C := C) (c := c) (d := d) hqc hpa
                    rw [hopt_none (hcp.1.trans hpa), optMulL_none]
                    exact hev_copy hL (hku ▸ hs.1)
                      (S.outCircuit_succ_child Circ hcf hout hdep hL (hku ▸ hs.2) hq hq')
                  · have hs := semiringNodeSpec_comp_sc2L_true (C := C) (c := c) (d := d) hqc hpa
                    have hp' : S.active (S.kindOf Circ p) .ca = true := hcp.1.trans hpa
                    rw [hopt_some hp', optMulL_some]
                    rw [hev_op2 SemiringSym.mul rfl hL (hku ▸ hs.1)
                      (S.outCircuit_succ_child Circ hcf hout hdep hL (hku ▸ hs.2.1) hp hp')
                      (S.outCircuit_succ_child Circ hcf hout hdep hL (hku ▸ hs.2.2) hq hq'),
                      hmul_eval]
                refine ⟨hR, ?_⟩
                rw [hopt_some hq', optScaleL_some, optScaleR_some]
                congr 1; rw [← hevL]
                cases hpb : fp.1.hasB
                · have hs := semiringNodeSpec_comp_sc2R_false (C := C) (c := c) (d := d) hqc hpb
                  rw [hopt_none (hcp.2.1.trans hpb), optMulR_none]
                  exact hev_copy hR (hku ▸ hs.1)
                    (S.outCircuit_succ_stay Circ hcf hout hdep hR (hku ▸ hs.2))
                · have hs := semiringNodeSpec_comp_sc2R_true (C := C) (c := c) (d := d) hqc hpb
                  have hp' : S.active (S.kindOf Circ p) .cb = true := hcp.2.1.trans hpb
                  rw [hopt_some hp', optMulR_some]
                  rw [hev_op2 SemiringSym.mul rfl hR (hku ▸ hs.1)
                    (S.outCircuit_succ_stay Circ hcf hout hdep hR (hku ▸ hs.2.1))
                    (S.outCircuit_succ_child Circ hcf hout hdep hR (hku ▸ hs.2.2) hp hp'),
                    hmul_eval]
              have h_optC2 : optEv u .cc2 =
                  optAdd (optScaleR (optScaleL (optEv p .ca) (optEv q .cc2)) (optEv p .cb))
                    (optEv p .cc2) := by
                cases hpc : fp.1.hasC2 <;> cases hqc : fq.1.hasC2
                · have hs := semiringNodeSpec_comp_cc2_ff (C := C) (c := c) (d := d) hpc hqc
                  rw [hopt_none (hku ▸ hs), hopt_none (hcq.2.2.2.trans hqc),
                    hopt_none (hcp.2.2.2.trans hpc), optScaleL_none, optScaleR_none,
                    optAdd_none_left]
                · obtain ⟨hR, hRv⟩ := h_sc2R hqc
                  have hs := semiringNodeSpec_comp_cc2_ft (C := C) (c := c) (d := d) hpc hqc
                  have hu : S.active (S.kindOf Circ u) .cc2 = true := hku ▸ hs.1
                  rw [hopt_some hu, ← hRv, hopt_none (hcp.2.2.2.trans hpc), optAdd_none_right]
                  congr 1
                  exact hev_copy hu (hku ▸ hs.2.1)
                    (S.outCircuit_succ_stay Circ hcf hout hdep hu (hku ▸ hs.2.2))
                · have hs := semiringNodeSpec_comp_cc2_tf (C := C) (c := c) (d := d) hpc hqc
                  have hu : S.active (S.kindOf Circ u) .cc2 = true := hku ▸ hs.1
                  have hp' : S.active (S.kindOf Circ p) .cc2 = true := hcp.2.2.2.trans hpc
                  rw [hopt_some hu, hopt_none (hcq.2.2.2.trans hqc), hopt_some hp',
                    optScaleL_none, optScaleR_none, optAdd_none_left]
                  congr 1
                  exact hev_copy hu (hku ▸ hs.2.1)
                    (S.outCircuit_succ_child Circ hcf hout hdep hu (hku ▸ hs.2.2) hp hp')
                · obtain ⟨hR, hRv⟩ := h_sc2R hqc
                  have hs := semiringNodeSpec_comp_cc2_tt (C := C) (c := c) (d := d) hpc hqc
                  have hu : S.active (S.kindOf Circ u) .cc2 = true := hku ▸ hs.1
                  have hp' : S.active (S.kindOf Circ p) .cc2 = true := hcp.2.2.2.trans hpc
                  rw [hopt_some hu, ← hRv, hopt_some hp', optAdd_some]
                  congr 1
                  rw [hev_op2 SemiringSym.add rfl hu (hku ▸ hs.2.1)
                    (S.outCircuit_succ_stay Circ hcf hout hdep hu (hku ▸ hs.2.2.1))
                    (S.outCircuit_succ_child Circ hcf hout hdep hu (hku ▸ hs.2.2.2) hp hp'),
                    hadd_eval]
              rw [(congrArg (SortedCircuit.castSort (linearFuncAlgebra 𝒜) hs) hC).trans
                (hcast_rfl hs _ _)]
              change (SortedCircuit.castSort (linearFuncAlgebra 𝒜) hps
                  (Circ.evalGate (linearFuncAlgebra 𝒜) p)).toFun
                ((SortedCircuit.castSort (linearFuncAlgebra 𝒜) hqs
                  (Circ.evalGate (linearFuncAlgebra 𝒜) q)).toFun x) = _
              rw [(ih q ⟨semD1 C, hq⟩).2 hqs, (ih p ⟨semD0 C, hp⟩).2 hps,
                h_optA, h_optB, h_optC1, h_optC2, evalSemiringLin_comp]

/-! ### Theorem 6.3 (`theorem-semiring`) -/

private noncomputable def semSelfC (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C] : ℕ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec
    (Term.paddedBalancedTSLP_bounds (semiringSig C) (SemiringSym.const (Classical.arbitrary C))
      rfl)))

private noncomputable def semSelfD (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C] : ℕ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Term.paddedBalancedTSLP_bounds (semiringSig C) (SemiringSym.const (Classical.arbitrary C))
      rfl))))

private theorem semSelfDepth (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C]
    (t : Term (semiringSig C)) :
    (t.paddedBalancedTSLP (SemiringSym.const (Classical.arbitrary C)) rfl).depth ≤
      semSelfC C *
        Nat.log 2 (t.paddedBalancedTSLP (SemiringSym.const (Classical.arbitrary C)) rfl).size +
        semSelfD C :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Term.paddedBalancedTSLP_bounds (semiringSig C) (SemiringSym.const (Classical.arbitrary C))
      rfl)))) t).2.2

/-- The balanced copy-free circuit over `(semiringSig C).toSortedSignature` constructed from a
semiring expression `t : Term (semiringSig C)` in Theorem 6.3 (uniformly independent of the
semiring `R` and constant assignment `val : C → R`). -/
noncomputable def Term.balancedSemiringCircuit {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
    (t : Term (semiringSig C)) : SortedCircuit (semiringSig C).toSortedSignature :=
  (semiringNodeSpec C (semSelfC C) (semSelfD C)).balancedCircuit
    (SemiringSym.const (Classical.arbitrary C)) rfl (semSelfDepth C) t

/-- Semantic equivalence of `t.balancedSemiringCircuit` in every semiring `(R, +, ·)` without `0`,
`1`, or commutativity of `+` or `·`. -/
theorem Term.balancedSemiringCircuit_eval {R C : Type*} [AddSemigroup R] [Semigroup R]
    [LeftDistribClass R] [RightDistribClass R]
    [Fintype C] [DecidableEq C] [Nonempty C] (val : C → R) (t : Term (semiringSig C)) :
    t.balancedSemiringCircuit.eval (semiringAlgebra val).toSortedAlgebra =
      t.eval (semiringAlgebra val) := by
  let c₀ := SemiringSym.const (Classical.arbitrary C)
  let S := semiringNodeSpec C (semSelfC C) (semSelfD C)
  let Circ := t.paddedBalancedTSLP c₀ rfl
  have hcf := t.paddedBalancedTSLP_copyFree c₀ rfl
  have hout := t.paddedBalancedTSLP_out_sort c₀ rfl
  have hdep := semSelfDepth C t
  have h2 := (semiring_eval_invariant val Circ hcf hout hdep Circ.out).1 hout
    (S.term_mainCol_active Circ hcf hout hdep Circ.out hout)
  have h3 := Term.paddedBalancedTSLP_eval (semiringAlgebra val) t c₀ rfl
  rw [Circ.eval_eq_evalGate] at h3
  unfold Term.balancedSemiringCircuit
  rw [S.balancedCircuit_eval c₀ rfl (semSelfDepth C) (semiringAlgebra val) t]
  exact h2.trans h3

/-- **Theorem 6.3 (`theorem-semiring`)**: For every semiring `(R, +, ·)` (with associative `+` and
`·`, left and right distributivity, and no assumption of `0`, `1`, or commutativity of `+` or `·`)
and finite constant set `C` with `val : C → R`, given an expression `t : Term (semiringSig C)` of
size `n`, one can compute in FOM (hence DLOGTIME-uniform `TC⁰`) an equivalent copy-free circuit
`t.balancedSemiringCircuit` over `semiringAlgebra val` in EC-representation of size
`O(n / log n)` and depth `O(log n)`. -/
theorem semiring_balance_fom (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C] :
    FOMComputableOn
      (fun M : OrderedStruct (wordLanguage (SortedTermToken (semiringSig C).toSortedSignature)) =>
        ∃ t : Term (semiringSig C), M = t.toWordOrderedStruct)
      (fun _M hM => (Classical.choose hM).balancedSemiringCircuit.toECOrderedStruct) ∧
    (∀ {R : Type*} [AddSemigroup R] [Semigroup R] [LeftDistribClass R] [RightDistribClass R]
        (val : C → R) (t : Term (semiringSig C)),
      t.balancedSemiringCircuit.eval (semiringAlgebra val).toSortedAlgebra =
        t.eval (semiringAlgebra val)) ∧
    ∃ C_s C_d : ℕ, ∀ t : Term (semiringSig C),
      t.balancedSemiringCircuit.CopyFree ∧
      t.balancedSemiringCircuit.size ≤ C_s * (t.size / max 1 (Nat.log 2 t.size)) ∧
      t.balancedSemiringCircuit.depth ≤ C_d * (Nat.log 2 t.size + 1) := by
  obtain ⟨hfom, _, hbounds⟩ := (semiringNodeSpec C (semSelfC C) (semSelfD C)).balancing_fom_tc0
    (SemiringSym.const (Classical.arbitrary C)) rfl (semSelfDepth C)
  exact ⟨hfom, fun val t => t.balancedSemiringCircuit_eval val, hbounds⟩

/-- DLOGTIME-uniform `TC⁰` circuit formulation of **Theorem 6.3 (`theorem-semiring`)**. -/
theorem semiring_balance_tc0 (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C] :
    Nonempty (UniformTC0StructTransform (SortedTermToken (semiringSig C).toSortedSignature)
      (ecLanguage (max 1 (semiringSig C).toSortedSignature.maxRank)
        (Option (CircuitLabel (semiringSig C).toSortedSignature)))
      (fun w => ∃ t : Term (semiringSig C), w = t.toTokens)
      (fun _w _hw hP => (Classical.choose hP).balancedSemiringCircuit.toECOrderedStruct)) ∧
    (∀ {R : Type*} [AddSemigroup R] [Semigroup R] [LeftDistribClass R] [RightDistribClass R]
        (val : C → R) (t : Term (semiringSig C)),
      t.balancedSemiringCircuit.eval (semiringAlgebra val).toSortedAlgebra =
        t.eval (semiringAlgebra val)) ∧
    ∃ C_s C_d : ℕ, ∀ t : Term (semiringSig C),
      t.balancedSemiringCircuit.CopyFree ∧
      t.balancedSemiringCircuit.size ≤ C_s * (t.size / max 1 (Nat.log 2 t.size)) ∧
      t.balancedSemiringCircuit.depth ≤ C_d * (Nat.log 2 t.size + 1) := by
  obtain ⟨_, htc0, hbounds⟩ := (semiringNodeSpec C (semSelfC C) (semSelfD C)).balancing_fom_tc0
    (SemiringSym.const (Classical.arbitrary C)) rfl (semSelfDepth C)
  exact ⟨htc0, fun val t => t.balancedSemiringCircuit_eval val, hbounds⟩

/-- Unconditional non-degenerate witness for Theorem 6.3 on a size-5 expression over the
non-commutative matrix semiring `Matrix (Fin 2) (Fin 2) ℕ`. -/
theorem semiring_balance_witness :
    ∃ (val : Fin 2 → Matrix (Fin 2) (Fin 2) ℕ) (t : Term (semiringSig (Fin 2))),
      5 ≤ t.size ∧
      t.balancedSemiringCircuit.CopyFree ∧
      t.balancedSemiringCircuit.eval (semiringAlgebra val).toSortedAlgebra =
        val 0 * (val 0 + val 1) ∧
      val 0 * val 1 ≠ val 1 * val 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℕ := !![1, 1; 0, 1]
  let B : Matrix (Fin 2) (Fin 2) ℕ := !![1, 0; 1, 1]
  let val : Fin 2 → Matrix (Fin 2) (Fin 2) ℕ := ![A, B]
  let t0 : Term (semiringSig (Fin 2)) := .node (SemiringSym.const (0 : Fin 2)) fun i =>
    absurd (Nat.lt_of_lt_of_eq i.isLt (semiringSig_rank_const _)) (Nat.not_lt_zero _)
  let t1 : Term (semiringSig (Fin 2)) := .node (SemiringSym.const (1 : Fin 2)) fun i =>
    absurd (Nat.lt_of_lt_of_eq i.isLt (semiringSig_rank_const _)) (Nat.not_lt_zero _)
  let tAdd : Term (semiringSig (Fin 2)) :=
    .node SemiringSym.add (fun i => if i.val = 0 then t0 else t1)
  let t : Term (semiringSig (Fin 2)) :=
    .node SemiringSym.mul (fun i => if i.val = 0 then t0 else tAdd)
  refine ⟨val, t, ?_, ?_, ?_, ?_⟩
  · have hsz : t.size = 5 := by
      have h0 : t0.size = 1 := by
        dsimp only [t0]; rw [Term.size_node]; simp [semiringSig_rank_const]
      have h1 : t1.size = 1 := by
        dsimp only [t1]; rw [Term.size_node]; simp [semiringSig_rank_const]
      have hA : tAdd.size = 3 := by
        change 1 + ∑ i : Fin 2, (if i.val = 0 then t0 else t1).size = 3
        rw [Fin.sum_univ_two]; simp [h0, h1]
      change 1 + ∑ i : Fin 2, (if i.val = 0 then t0 else tAdd).size = 5
      rw [Fin.sum_univ_two]; simp [h0, hA]
    omega
  · exact (semiring_balance_fom.{0, 0} (Fin 2)).2.2.choose_spec.choose_spec t |>.1
  · refine (t.balancedSemiringCircuit_eval val).trans ?_
    have h0 : t0.eval (semiringAlgebra val) = val 0 :=
      (Term.eval_node _ _ _).trans (semiringAlgebra_evalSym_const val 0 _)
    have h1 : t1.eval (semiringAlgebra val) = val 1 :=
      (Term.eval_node _ _ _).trans (semiringAlgebra_evalSym_const val 1 _)
    have hA : tAdd.eval (semiringAlgebra val) = val 0 + val 1 :=
      (Term.eval_node _ _ _).trans ((semiringAlgebra_evalSym_add val _).trans (by
        simp only [↓reduceIte, Nat.one_ne_zero]; exact congrArg₂ (· + ·) h0 h1))
    exact (Term.eval_node _ _ _).trans ((semiringAlgebra_evalSym_mul val _).trans (by
      simp only [↓reduceIte, Nat.one_ne_zero]; exact congrArg₂ (· * ·) h0 hA))
  · intro heq
    have h00 := congrFun (congrFun heq 0) 0
    simp [val, A, B, Matrix.mul_apply, Fin.sum_univ_two] at h00

end SemiringBalance

end Papers.arxiv_1704_08705
