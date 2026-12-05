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

public import Papers.arxiv_1704_08705.CompReachFO
import Mathlib.Tactic.Linarith

/-!
# Data-Driven Node-Specification Guarded Transductions

Packages the common 1-dimensional guarded-transduction construction used by both Theorem 6.2
(regular expressions) and Theorem 6.3 (semirings): given a finite node-kind classification with
first-order recognizers (`kindFOM`), a ranked finite color set (`Col`, `colRank ≤ maxRank`), and
a finite wiring table (`active`, `gateLab`, `wire`), automatically constructs:

* the 1-dimensional `GuardedGraphTransduction` `CircuitNodeSpec.toTransduction`,
* the output single-sorted circuit `CircuitNodeSpec.outCircuit` (with copy gates),
* exact gate-evaluation unfolding lemmas (`evalAt_op`, `evalAt_copy_stay`, `evalAt_copy_child`),
* and the complete FOM / DLOGTIME-uniform `TC⁰` balancing pipeline `CircuitNodeSpec.balancing`.
-/

public section

namespace Papers.arxiv_1704_08705

open FirstOrder Language Structure
open Cslib.Logic.WordMSO (wordLanguage)

section SpecTransduction

/-- Local wiring target for a 1-dimensional node-specification transduction: either another color
on the same source vertex (`stay`), or a color on the `dir`-th child of the source vertex
(`child`). -/
inductive WireTarget (k : ℕ) (Col : Type*) : Type _ where
  /-- Wire to color `col` on the same source vertex. -/
  | stay (col : Col) : WireTarget k Col
  /-- Wire to color `col` on child `dir` of the source vertex. -/
  | child (dir : Fin k) (col : Col) : WireTarget k Col
  deriving DecidableEq

/-- A finite data-driven specification for translating copy-free depth-bounded TSLP circuits over
`tslpSignature σ` into circuits (with copy gates) over `σ.toSortedSignature`. -/
structure CircuitNodeSpec (σ : RankedAlphabet) (c_self d_self : ℕ)
    (Kind Col : Type*) [Fintype Kind] [DecidableEq Kind] [Fintype Col] [DecidableEq Col] where
  /-- Equivalence numbering colors `0, …, c - 1`. -/
  colEquiv : Col ≃ Fin (Fintype.card Col)
  /-- Distinguished main output color (mapped to `0` by `colEquiv`). -/
  mainCol : Col
  /-- `mainCol` has index `0`. -/
  mainCol_zero : (colEquiv mainCol).val = 0
  /-- Acyclic rank ordering stay-wires on a single source vertex. -/
  colRank : Col → ℕ
  /-- Upper bound on `colRank`. -/
  maxRank : ℕ
  /-- Every color rank is at most `maxRank`. -/
  colRank_le : ∀ col, colRank col ≤ maxRank
  /-- Classification of source gates into finite node kinds. -/
  kindOf : (C : SortedCircuit (tslpSignature σ)) → Fin C.size → Kind
  /-- First-order formula deciding `kindOf C (u 0) = k` on `ec(C.graph.withMarked C.out)`. -/
  kindFOM : Kind →
    FOMFormula (ecLanguage (max 1 (tslpSignature σ).maxRank)
      (Option (CircuitLabel (tslpSignature σ)))) (Fin 1)
  /-- Realization of `kindFOM` on valid copy-free depth-bounded TSLP circuits. -/
  realize_kindFOM : ∀ (C : SortedCircuit (tslpSignature σ)),
    C.CopyFree → C.gateSort C.out = .term → C.depth ≤ c_self * Nat.log 2 C.size + d_self →
    ∀ (k : Kind) (u : Fin 1 → Fin C.size),
      ((kindFOM k).Realize (inst := (C.graph.withMarked C.out).toECStructure) u) ↔
        kindOf C (u 0) = k
  /-- Which colors are active at a source vertex of kind `k`. -/
  active : Kind → Col → Bool
  /-- Output circuit gate label for each active `(k, col)`. -/
  gateLab : Kind → Col → CircuitLabel σ.toSortedSignature
  /-- Outgoing wire target at index `d` for each active `(k, col)`. -/
  wire : Kind → Col → Fin (max 1 σ.toSortedSignature.maxRank) →
    Option (WireTarget (max 1 (tslpSignature σ).maxRank) Col)
  /-- Every kind activates at least one color. -/
  active_nonempty : ∀ k, ∃ col, active k col = true
  /-- Every term-sorted gate activates `mainCol`. -/
  term_mainCol_active : ∀ (C : SortedCircuit (tslpSignature σ)),
    C.CopyFree → C.gateSort C.out = .term → C.depth ≤ c_self * Nat.log 2 C.size + d_self →
    ∀ u, C.gateSort u = .term → active (kindOf C u) mainCol = true
  /-- On 1-node valid circuits, only `mainCol` is active (guaranteeing `color_encodable`). -/
  singleton_only_main : ∀ (C : SortedCircuit (tslpSignature σ)),
    C.CopyFree → C.gateSort C.out = .term → C.depth ≤ c_self * Nat.log 2 C.size + d_self →
    C.size = 1 → ∀ u col, active (kindOf C u) col = true → col = mainCol
  /-- Stay-wires land on an active color of strictly smaller `colRank`. -/
  stay_valid : ∀ k col d col', active k col = true → wire k col d = some (.stay col') →
    active k col' = true ∧ colRank col' < colRank col
  /-- Child-wires follow an existing edge to a child that activates the target color. -/
  child_valid : ∀ (C : SortedCircuit (tslpSignature σ)),
    C.CopyFree → C.gateSort C.out = .term → C.depth ≤ c_self * Nat.log 2 C.size + d_self →
    ∀ u col d dir col', active (kindOf C u) col = true →
      wire (kindOf C u) col d = some (.child dir col') →
      ∃ v, C.graph.succ u dir = some v ∧ active (kindOf C v) col' = true
  /-- Outgoing wire presence matches the arity of `gateLab`. -/
  wire_arity : ∀ k col, active k col = true →
    match gateLab k col with
    | .op f => ∀ d : Fin (max 1 σ.toSortedSignature.maxRank),
        (wire k col d).isSome ↔ d.val < σ.rank f
    | .copy =>
        (wire k col ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)⟩).isSome ∧
        (∀ d : Fin (max 1 σ.toSortedSignature.maxRank), d.val ≠ 0 → wire k col d = none)

namespace CircuitNodeSpec

variable {σ : RankedAlphabet} {c_self d_self : ℕ}
variable {Kind Col : Type*} [Fintype Kind] [DecidableEq Kind] [Fintype Col] [DecidableEq Col]

private noncomputable def domForm (S : CircuitNodeSpec σ c_self d_self Kind Col)
    (a : Fin (Fintype.card Col)) :
    FOMFormula (ecLanguage (max 1 (tslpSignature σ).maxRank)
      (Option (CircuitLabel (tslpSignature σ)))) (Fin 1) :=
  FOMFormula.iOr fun k : Kind =>
    if S.active k (S.colEquiv.symm a) then S.kindFOM k else FOMFormula.bot

private noncomputable def edgeForm (S : CircuitNodeSpec σ c_self d_self Kind Col)
    (d : Fin (max 1 σ.toSortedSignature.maxRank))
    (a b : Fin (Fintype.card Col)) :
    FOMFormula (ecLanguage (max 1 (tslpSignature σ).maxRank)
      (Option (CircuitLabel (tslpSignature σ)))) (Fin 1 ⊕ Fin 1) :=
  FOMFormula.iOr fun k : Kind =>
    if S.active k (S.colEquiv.symm a) then
      match S.wire k (S.colEquiv.symm a) d with
      | none => FOMFormula.bot
      | some (.stay col') =>
          if col' = S.colEquiv.symm b then
            FOMFormula.and ((S.kindFOM k).relabel Sum.inl) (FOMFormula.eq (.inr 0) (.inl 0))
          else FOMFormula.bot
      | some (.child dir col') =>
          if col' = S.colEquiv.symm b then
            FOMFormula.and ((S.kindFOM k).relabel Sum.inl)
              (ecOptEdgeFOM (k := max 1 (tslpSignature σ).maxRank)
                (A := CircuitLabel (tslpSignature σ)) dir (.inl 0) (.inr 0))
          else FOMFormula.bot
    else FOMFormula.bot

private noncomputable def labelForm (S : CircuitNodeSpec σ c_self d_self Kind Col)
    (optL : Option (CircuitLabel σ.toSortedSignature)) (a : Fin (Fintype.card Col)) :
    FOMFormula (ecLanguage (max 1 (tslpSignature σ).maxRank)
      (Option (CircuitLabel (tslpSignature σ)))) (Fin 1) :=
  match optL with
  | none =>
      if S.colEquiv.symm a = S.mainCol then
        FOMFormula.and (ecMarkedFOM 0) (S.domForm a)
      else FOMFormula.bot
  | some l =>
      FOMFormula.iOr fun k : Kind =>
        if S.active k (S.colEquiv.symm a) ∧ S.gateLab k (S.colEquiv.symm a) = l then
          S.kindFOM k
        else FOMFormula.bot

private theorem realize_domForm (S : CircuitNodeSpec σ c_self d_self Kind Col)
    (C : SortedCircuit (tslpSignature σ)) (hcf : C.CopyFree) (hout : C.gateSort C.out = .term)
    (hdep : C.depth ≤ c_self * Nat.log 2 C.size + d_self)
    (a : Fin (Fintype.card Col)) (u : Fin 1 → Fin C.size) :
    ((S.domForm a).Realize (inst := (C.graph.withMarked C.out).toECStructure) u) ↔
      S.active (S.kindOf C (u 0)) (S.colEquiv.symm a) = true := by
  let _ := (C.graph.withMarked C.out).toECStructure
  simp only [domForm, FOMFormula.realize_iOr]
  constructor
  · rintro ⟨k, hk⟩
    split_ifs at hk with ha
    · rw [S.realize_kindFOM C hcf hout hdep k u] at hk
      rwa [hk]
    · exact False.elim hk
  · intro ha
    refine ⟨S.kindOf C (u 0), ?_⟩
    simp only [ha, ↓reduceIte]
    exact (S.realize_kindFOM C hcf hout hdep _ u).mpr rfl

private theorem realize_edgeForm (S : CircuitNodeSpec σ c_self d_self Kind Col)
    (C : SortedCircuit (tslpSignature σ)) (hcf : C.CopyFree) (hout : C.gateSort C.out = .term)
    (hdep : C.depth ≤ c_self * Nat.log 2 C.size + d_self)
    (d : Fin (max 1 σ.toSortedSignature.maxRank)) (a b : Fin (Fintype.card Col))
    (u v : Fin 1 → Fin C.size) :
    ((S.edgeForm d a b).Realize (inst := (C.graph.withMarked C.out).toECStructure) (Sum.elim u v)) ↔
      S.active (S.kindOf C (u 0)) (S.colEquiv.symm a) = true ∧
      match S.wire (S.kindOf C (u 0)) (S.colEquiv.symm a) d with
      | none => False
      | some (.stay col') => col' = S.colEquiv.symm b ∧ v 0 = u 0
      | some (.child dir col') =>
          col' = S.colEquiv.symm b ∧ C.graph.succ (u 0) dir = some (v 0) := by
  let _ := (C.graph.withMarked C.out).toECStructure
  simp only [edgeForm, FOMFormula.realize_iOr]
  constructor
  · rintro ⟨k, hk⟩
    split_ifs at hk with ha
    · cases hw : S.wire k (S.colEquiv.symm a) d with
      | none => rw [hw] at hk; exact False.elim hk
      | some tgt =>
          rw [hw] at hk
          cases tgt with
          | stay col' =>
              dsimp only at hk
              split_ifs at hk with hc
              · rw [FOMFormula.realize_and, FOMFormula.realize_relabel, FOMFormula.realize_eq] at hk
                have hku : S.kindOf C (u 0) = k :=
                  (S.realize_kindFOM C hcf hout hdep k u).mp hk.1
                refine ⟨hku.symm ▸ ha, ?_⟩
                rw [hku, hw]
                exact ⟨hc, hk.2⟩
              · exact False.elim hk
          | child dir col' =>
              dsimp only at hk
              split_ifs at hk with hc
              · rw [FOMFormula.realize_and, FOMFormula.realize_relabel,
                  realize_ecOptEdgeFOM] at hk
                have hku : S.kindOf C (u 0) = k :=
                  (S.realize_kindFOM C hcf hout hdep k u).mp hk.1
                refine ⟨hku.symm ▸ ha, ?_⟩
                rw [hku, hw]
                exact ⟨hc, hk.2⟩
              · exact False.elim hk
    · exact False.elim hk
  · rintro ⟨ha, hmatch⟩
    refine ⟨S.kindOf C (u 0), ?_⟩
    simp only [ha, ↓reduceIte]
    cases hw : S.wire (S.kindOf C (u 0)) (S.colEquiv.symm a) d with
    | none => rw [hw] at hmatch; exact False.elim hmatch
    | some tgt =>
        rw [hw] at hmatch
        cases tgt with
        | stay col' =>
            obtain ⟨hc, huv⟩ := hmatch
            simp only [hc, ↓reduceIte, FOMFormula.realize_and, FOMFormula.realize_relabel,
              FOMFormula.realize_eq, Sum.elim_inl, Sum.elim_inr]
            exact ⟨(S.realize_kindFOM C hcf hout hdep _ u).mpr rfl, huv⟩
        | child dir col' =>
            obtain ⟨hc, hsucc⟩ := hmatch
            simp only [hc, ↓reduceIte, FOMFormula.realize_and, FOMFormula.realize_relabel,
              realize_ecOptEdgeFOM, Sum.elim_inl, Sum.elim_inr]
            exact ⟨(S.realize_kindFOM C hcf hout hdep _ u).mpr rfl, hsucc⟩

/-- The 1-dimensional guarded graph transduction induced by a `CircuitNodeSpec`. -/
noncomputable def toTransduction (S : CircuitNodeSpec σ c_self d_self Kind Col) :
    GuardedGraphTransduction (max 1 (tslpSignature σ).maxRank)
      (Option (CircuitLabel (tslpSignature σ)))
      (max 1 σ.toSortedSignature.maxRank)
      (Option (CircuitLabel σ.toSortedSignature)) 1 (Fintype.card Col) where
  Valid {n} G :=
    ∃ (C : SortedCircuit (tslpSignature σ)) (hn : C.size = n),
      C.CopyFree ∧ C.gateSort C.out = .term ∧ C.depth ≤ c_self * Nat.log 2 C.size + d_self ∧
      G = hn ▸ (C.graph.withMarked C.out)
  dom := S.domForm
  edge := S.edgeForm
  label := S.labelForm
  nonempty := by
    rintro n G ⟨C, rfl, hcf, hout, hdep, rfl⟩
    refine ⟨fun _ => C.out, S.colEquiv S.mainCol, ?_⟩
    rw [S.realize_domForm C hcf hout hdep, Equiv.symm_apply_apply]
    exact S.term_mainCol_active C hcf hout hdep C.out hout
  color_encodable := by
    rintro n G ⟨C, rfl, hcf, hout, hdep, rfl⟩
    by_cases hn2 : 2 ≤ C.size
    · exact Or.inl hn2
    · right
      have hn1 : C.size = 1 := by have := C.graph.size_pos; omega
      intro u a ha
      rw [S.realize_domForm C hcf hout hdep] at ha
      have hcol := S.singleton_only_main C hcf hout hdep hn1 (u 0) _ ha
      have ha_eq : a = S.colEquiv S.mainCol := S.colEquiv.symm.injective (by simpa using hcol)
      rw [ha_eq, S.mainCol_zero]
  edge_dom := by
    rintro n G ⟨C, rfl, hcf, hout, hdep, rfl⟩ d a b u v hedge
    rw [S.realize_edgeForm C hcf hout hdep] at hedge
    obtain ⟨ha, hmatch⟩ := hedge
    rw [S.realize_domForm C hcf hout hdep, S.realize_domForm C hcf hout hdep]
    refine ⟨ha, ?_⟩
    cases hw : S.wire (S.kindOf C (u 0)) (S.colEquiv.symm a) d with
    | none => rw [hw] at hmatch; exact False.elim hmatch
    | some tgt =>
        rw [hw] at hmatch
        cases tgt with
        | stay col' =>
            obtain ⟨hc, huv⟩ := hmatch
            rw [huv, ← hc]
            exact (S.stay_valid _ _ _ _ ha hw).1
        | child dir col' =>
            obtain ⟨hc, hsucc⟩ := hmatch
            obtain ⟨w, hsw, hact⟩ := S.child_valid C hcf hout hdep (u 0) _ d dir col' ha hw
            have hvw : v 0 = w := Option.some.inj (hsucc.symm.trans hsw)
            rw [hvw, ← hc]; exact hact
  edge_func := by
    rintro n G ⟨C, rfl, hcf, hout, hdep, rfl⟩ d a b₁ b₂ u v₁ v₂ h1 h2
    rw [S.realize_edgeForm C hcf hout hdep] at h1 h2
    obtain ⟨_, hm1⟩ := h1; obtain ⟨_, hm2⟩ := h2
    cases hw : S.wire (S.kindOf C (u 0)) (S.colEquiv.symm a) d with
    | none => rw [hw] at hm1; exact False.elim hm1
    | some tgt =>
        rw [hw] at hm1 hm2
        cases tgt with
        | stay col' =>
            obtain ⟨hc1, hv1⟩ := hm1; obtain ⟨hc2, hv2⟩ := hm2
            refine ⟨funext fun i => by fin_cases i; exact hv1.trans hv2.symm,
              S.colEquiv.symm.injective (hc1.symm.trans hc2)⟩
        | child dir col' =>
            obtain ⟨hc1, hs1⟩ := hm1; obtain ⟨hc2, hs2⟩ := hm2
            refine ⟨funext fun i => by
                fin_cases i; exact Option.some.inj (hs1.symm.trans hs2),
              S.colEquiv.symm.injective (hc1.symm.trans hc2)⟩
  guarded := by
    rintro n G ⟨C, rfl, hcf, hout, hdep, rfl⟩ d a b u v hedge
    rw [S.realize_edgeForm C hcf hout hdep] at hedge
    obtain ⟨_, hm⟩ := hedge
    refine guarded_oneDim_of_stay_or_child (C.graph.withMarked C.out) u v ?_
    cases hw : S.wire (S.kindOf C (u 0)) (S.colEquiv.symm a) d with
    | none => rw [hw] at hm; exact False.elim hm
    | some tgt =>
        rw [hw] at hm
        cases tgt with
        | stay col' => exact Or.inl hm.2
        | child dir col' => exact Or.inr ⟨dir, hm.2⟩

theorem valid_of_circuit (S : CircuitNodeSpec σ c_self d_self Kind Col)
    (C : SortedCircuit (tslpSignature σ)) (hcf : C.CopyFree) (hout : C.gateSort C.out = .term)
    (hdep : C.depth ≤ c_self * Nat.log 2 C.size + d_self) :
    S.toTransduction.Valid (C.graph.withMarked C.out) :=
  ⟨C, rfl, hcf, hout, hdep, rfl⟩

theorem realize_trans_dom (S : CircuitNodeSpec σ c_self d_self Kind Col)
    (C : SortedCircuit (tslpSignature σ)) (hcf : C.CopyFree) (hout : C.gateSort C.out = .term)
    (hdep : C.depth ≤ c_self * Nat.log 2 C.size + d_self)
    (a : Fin (Fintype.card Col)) (u : Fin 1 → Fin C.size) :
    ((S.toTransduction.dom a).Realize (inst := (C.graph.withMarked C.out).toECStructure) u) ↔
      S.active (S.kindOf C (u 0)) (S.colEquiv.symm a) = true :=
  S.realize_domForm C hcf hout hdep a u

theorem realize_trans_edge (S : CircuitNodeSpec σ c_self d_self Kind Col)
    (C : SortedCircuit (tslpSignature σ)) (hcf : C.CopyFree) (hout : C.gateSort C.out = .term)
    (hdep : C.depth ≤ c_self * Nat.log 2 C.size + d_self)
    (d : Fin (max 1 σ.toSortedSignature.maxRank)) (a b : Fin (Fintype.card Col))
    (u v : Fin 1 → Fin C.size) :
    ((S.toTransduction.edge d a b).Realize
      (inst := (C.graph.withMarked C.out).toECStructure) (Sum.elim u v)) ↔
      S.active (S.kindOf C (u 0)) (S.colEquiv.symm a) = true ∧
      match S.wire (S.kindOf C (u 0)) (S.colEquiv.symm a) d with
      | none => False
      | some (.stay col') => col' = S.colEquiv.symm b ∧ v 0 = u 0
      | some (.child dir col') =>
          col' = S.colEquiv.symm b ∧ C.graph.succ (u 0) dir = some (v 0) :=
  S.realize_edgeForm C hcf hout hdep d a b u v

theorem acyclic_and_depth (S : CircuitNodeSpec σ c_self d_self Kind Col)
    (C : SortedCircuit (tslpSignature σ)) (hcf : C.CopyFree) (hout : C.gateSort C.out = .term)
    (hdep : C.depth ≤ c_self * Nat.log 2 C.size + d_self) :
    ∃ hA : (S.toTransduction.apply (C.graph.withMarked C.out)
        (S.valid_of_circuit C hcf hout hdep)).IsAcyclic,
      (S.toTransduction.apply (C.graph.withMarked C.out)
        (S.valid_of_circuit C hcf hout hdep)).dagDepth hA ≤
        (S.maxRank + 1) * C.depth + S.maxRank := by
  let G := C.graph.withMarked C.out
  have hGa : G.IsAcyclic := C.acyclic
  have hGd : G.dagDepth hGa = C.depth := by
    rw [SortedCircuit.depth_eq_dagDepth]
    have hnd : ∀ u : Fin C.size, G.nodeDepth hGa u = C.graph.nodeDepth C.acyclic u := by
      intro u
      induction u using (C.graph.isAcyclic_iff_wf.mp C.acyclic).induction with
      | h u ih =>
          rw [KOrderedGraph.nodeDepth_eq, KOrderedGraph.nodeDepth_eq]
          congr 1; funext d
          have hsucc_eq : G.succ u d = C.graph.succ u d := rfl
          rw [hsucc_eq]
          cases hsd : C.graph.succ u d with
          | none => rfl
          | some v => dsimp only; rw [ih v ⟨d, hsd⟩]
    rw [KOrderedGraph.dagDepth_eq_sup, KOrderedGraph.dagDepth_eq_sup]
    exact congrArg Finset.univ.sup (funext hnd)
  obtain ⟨hA, hle⟩ := rankedTransduction_acyclic_and_depth S.toTransduction G hGa
    (S.valid_of_circuit C hcf hout hdep) (fun a => S.colRank (S.colEquiv.symm a))
    (fun a => S.colRank_le _) (fun i j hij => by
      obtain ⟨d, hd⟩ := hij
      rw [GuardedGraphTransduction.apply_succ_iff] at hd
      rw [S.realize_trans_edge C hcf hout hdep] at hd
      obtain ⟨ha, hm⟩ := hd
      cases hw : S.wire (S.kindOf C ((S.toTransduction.unrankNode G i).1 0))
          (S.colEquiv.symm (S.toTransduction.unrankNode G i).2) d with
      | none => rw [hw] at hm; exact False.elim hm
      | some tgt =>
          rw [hw] at hm
          cases tgt with
          | stay col' =>
              obtain ⟨hc, huv⟩ := hm
              left; exact ⟨huv, hc ▸ (S.stay_valid _ _ _ _ ha hw).2⟩
          | child dir col' =>
              right; exact ⟨dir, hm.2⟩)
  rw [hGd] at hle
  exact ⟨hA, hle⟩

/-- Canonical gate index in `S.outCircuit` corresponding to an active pair `(u, col)`. -/
noncomputable def nodeOf (S : CircuitNodeSpec σ c_self d_self Kind Col)
    (C : SortedCircuit (tslpSignature σ)) (hcf : C.CopyFree) (hout : C.gateSort C.out = .term)
    (hdep : C.depth ≤ c_self * Nat.log 2 C.size + d_self)
    (u : Fin C.size) (col : Col) (hact : S.active (S.kindOf C u) col = true) :
    Fin (S.toTransduction.outSize (C.graph.withMarked C.out)) :=
  Classical.choose <| S.toTransduction.exists_unrankNode_eq (C.graph.withMarked C.out)
    (u := fun _ => u) (a := S.colEquiv col) <| by
      rw [S.realize_trans_dom C hcf hout hdep, Equiv.symm_apply_apply]; exact hact

theorem unrankNode_nodeOf (S : CircuitNodeSpec σ c_self d_self Kind Col)
    (C : SortedCircuit (tslpSignature σ)) (hcf : C.CopyFree) (hout : C.gateSort C.out = .term)
    (hdep : C.depth ≤ c_self * Nat.log 2 C.size + d_self)
    (u : Fin C.size) (col : Col) (hact : S.active (S.kindOf C u) col = true) :
    S.toTransduction.unrankNode (C.graph.withMarked C.out)
      (S.nodeOf C hcf hout hdep u col hact) = (fun _ => u, S.colEquiv col) :=
  Classical.choose_spec (S.toTransduction.exists_unrankNode_eq (C.graph.withMarked C.out)
    (u := fun _ => u) (a := S.colEquiv col) (by
      rw [S.realize_trans_dom C hcf hout hdep, Equiv.symm_apply_apply]; exact hact))

theorem outCircuit_wt (S : CircuitNodeSpec σ c_self d_self Kind Col)
    (C : SortedCircuit (tslpSignature σ)) (hcf : C.CopyFree) (hout : C.gateSort C.out = .term)
    (hdep : C.depth ≤ c_self * Nat.log 2 C.size + d_self) :
    let G := C.graph.withMarked C.out
    let hV := S.valid_of_circuit C hcf hout hdep
    let gateLab : Fin (S.toTransduction.outSize G) → CircuitLabel σ.toSortedSignature := fun i =>
      let p := S.toTransduction.unrankNode G i
      S.gateLab (S.kindOf C (p.1 0)) (S.colEquiv.symm p.2)
    ∀ i,
      match gateLab i with
      | .op f =>
          ∀ d : Fin (max 1 σ.toSortedSignature.maxRank),
            if d.val < σ.rank f then
              ∃ j, (S.toTransduction.apply G hV).succ i d = some j
            else
              (S.toTransduction.apply G hV).succ i d = none
      | .copy =>
          (∃ j, (S.toTransduction.apply G hV).succ i
            ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)⟩ = some j) ∧
          (∀ d : Fin (max 1 σ.toSortedSignature.maxRank), d.val ≠ 0 →
            (S.toTransduction.apply G hV).succ i d = none) := by
  intro G hV gateLab i
  set u := (S.toTransduction.unrankNode G i).1 0
  set col := S.colEquiv.symm (S.toTransduction.unrankNode G i).2
  have hact : S.active (S.kindOf C u) col = true := by
    have hd := S.toTransduction.realize_dom_unrankNode G i
    exact (S.realize_trans_dom C hcf hout hdep _ _).mp hd
  have hsucc_some : ∀ (d : Fin (max 1 σ.toSortedSignature.maxRank)),
      (S.wire (S.kindOf C u) col d).isSome →
      ∃ j, (S.toTransduction.apply G hV).succ i d = some j := by
    intro d hsome
    cases hw : S.wire (S.kindOf C u) col d with
    | none => rw [hw] at hsome; simp at hsome
    | some tgt =>
        cases tgt with
        | stay col' =>
            have hact' := (S.stay_valid _ _ _ _ hact hw).1
            refine ⟨S.nodeOf C hcf hout hdep u col' hact', ?_⟩
            rw [GuardedGraphTransduction.apply_succ_iff, S.realize_trans_edge C hcf hout hdep]
            refine ⟨hact, ?_⟩
            change match S.wire (S.kindOf C u) col d with | _ => _
            rw [hw, S.unrankNode_nodeOf]
            exact ⟨(S.colEquiv.symm_apply_apply col').symm, rfl⟩
        | child dir col' =>
            obtain ⟨v, hsv, hact'⟩ := S.child_valid C hcf hout hdep u col d dir col' hact hw
            refine ⟨S.nodeOf C hcf hout hdep v col' hact', ?_⟩
            rw [GuardedGraphTransduction.apply_succ_iff, S.realize_trans_edge C hcf hout hdep]
            refine ⟨hact, ?_⟩
            change match S.wire (S.kindOf C u) col d with | _ => _
            rw [hw, S.unrankNode_nodeOf]
            exact ⟨(S.colEquiv.symm_apply_apply col').symm, hsv⟩
  have hsucc_none : ∀ (d : Fin (max 1 σ.toSortedSignature.maxRank)),
      S.wire (S.kindOf C u) col d = none →
      (S.toTransduction.apply G hV).succ i d = none := by
    intro d hnone
    cases hs : (S.toTransduction.apply G hV).succ i d with
    | none => rfl
    | some j =>
        rw [GuardedGraphTransduction.apply_succ_iff, S.realize_trans_edge C hcf hout hdep] at hs
        have hfalse := hs.2
        change match S.wire (S.kindOf C u) col d with | _ => _ at hfalse
        rw [hnone] at hfalse; exact False.elim hfalse
  have har := S.wire_arity (S.kindOf C u) col hact
  dsimp only [gateLab]
  cases hgl : S.gateLab (S.kindOf C u) col with
  | op f =>
      rw [hgl] at har
      intro d
      split_ifs with hd
      · exact hsucc_some d ((har d).mpr hd)
      · refine hsucc_none d ?_
        cases hw : S.wire (S.kindOf C u) col d with
        | none => rfl
        | some _ => exact absurd ((har d).mp (by simp [hw])) hd
  | copy =>
      rw [hgl] at har
      exact ⟨hsucc_some _ har.1, fun d hd => hsucc_none d (har.2 d hd)⟩

/-- Output single-sorted circuit (with copy gates) produced by `S` on `C`. -/
@[expose] noncomputable def outCircuit (S : CircuitNodeSpec σ c_self d_self Kind Col)
    (C : SortedCircuit (tslpSignature σ)) (hcf : C.CopyFree) (hout : C.gateSort C.out = .term)
    (hdep : C.depth ≤ c_self * Nat.log 2 C.size + d_self) :
    SortedCircuit σ.toSortedSignature :=
  let G := C.graph.withMarked C.out
  let hV := S.valid_of_circuit C hcf hout hdep
  let hA := Classical.choose (S.acyclic_and_depth C hcf hout hdep)
  let outNode := S.nodeOf C hcf hout hdep C.out S.mainCol
    (S.term_mainCol_active C hcf hout hdep C.out hout)
  let gateLab : Fin (S.toTransduction.outSize G) → CircuitLabel σ.toSortedSignature := fun i =>
    let p := S.toTransduction.unrankNode G i
    S.gateLab (S.kindOf C (p.1 0)) (S.colEquiv.symm p.2)
  circuitOfTransduction S.toTransduction C hV hA outNode gateLab (S.outCircuit_wt C hcf hout hdep)

theorem outCircuit_toECOrderedStruct (S : CircuitNodeSpec σ c_self d_self Kind Col)
    (C : SortedCircuit (tslpSignature σ)) (hcf : C.CopyFree) (hout : C.gateSort C.out = .term)
    (hdep : C.depth ≤ c_self * Nat.log 2 C.size + d_self) :
    (S.outCircuit C hcf hout hdep).toECOrderedStruct =
      (S.toTransduction.apply (C.graph.withMarked C.out)
        (S.valid_of_circuit C hcf hout hdep)).toECOrderedStruct := by
  let G := C.graph.withMarked C.out
  let hV := S.valid_of_circuit C hcf hout hdep
  let outNode := S.nodeOf C hcf hout hdep C.out S.mainCol
    (S.term_mainCol_active C hcf hout hdep C.out hout)
  refine circuitOfTransduction_toECOrderedStruct S.toTransduction C hV _ outNode _
    (fun i l => ?_) (fun i => ?_) (S.outCircuit_wt C hcf hout hdep)
  · let _ := G.toECStructure
    rw [GuardedGraphTransduction.apply_label_iff]
    have hact : S.active (S.kindOf C ((S.toTransduction.unrankNode G i).1 0))
        (S.colEquiv.symm (S.toTransduction.unrankNode G i).2) = true :=
      (S.realize_trans_dom C hcf hout hdep _ _).mp (S.toTransduction.realize_dom_unrankNode G i)
    change (S.labelForm (some l) (S.toTransduction.unrankNode G i).2).Realize
      (S.toTransduction.unrankNode G i).1 ↔ _
    simp only [labelForm, FOMFormula.realize_iOr]
    constructor
    · rintro ⟨k, hk⟩
      split_ifs at hk with hcond
      · rw [S.realize_kindFOM C hcf hout hdep] at hk
        rw [hk]; exact hcond.2
      · exact False.elim hk
    · intro hl
      refine ⟨S.kindOf C ((S.toTransduction.unrankNode G i).1 0), ?_⟩
      rw [ite_eq_left_iff.mpr fun h => absurd ⟨hact, hl⟩ h]
      exact (S.realize_kindFOM C hcf hout hdep _ _).mpr rfl
  · let _ := G.toECStructure
    rw [GuardedGraphTransduction.apply_label_iff]
    change (S.labelForm none (S.toTransduction.unrankNode G i).2).Realize
      (S.toTransduction.unrankNode G i).1 ↔ _
    simp only [labelForm]
    constructor
    · intro h
      split_ifs at h with hmc
      · rw [FOMFormula.realize_and, realize_ecMarkedFOM] at h
        apply S.toTransduction.unrankNode_injective G
        rw [S.unrankNode_nodeOf]
        refine Prod.ext (funext fun j => by fin_cases j; exact h.1) ?_
        exact S.colEquiv.symm.injective (by simpa using hmc)
      · exact False.elim h
    · rintro rfl
      have hunr : S.toTransduction.unrankNode G outNode = (fun _ => C.out, S.colEquiv S.mainCol) :=
        S.unrankNode_nodeOf C hcf hout hdep C.out S.mainCol _
      rw [hunr, Equiv.symm_apply_apply]
      simp only [↓reduceIte, FOMFormula.realize_and, realize_ecMarkedFOM,
        S.realize_domForm C hcf hout hdep, Equiv.symm_apply_apply]
      exact ⟨trivial, S.term_mainCol_active C hcf hout hdep C.out hout⟩

theorem outCircuit_size_ge (S : CircuitNodeSpec σ c_self d_self Kind Col)
    (C : SortedCircuit (tslpSignature σ)) (hcf : C.CopyFree) (hout : C.gateSort C.out = .term)
    (hdep : C.depth ≤ c_self * Nat.log 2 C.size + d_self) :
    C.size ≤ (S.outCircuit C hcf hout hdep).size := by
  refine outSize_ge_of_forall_active S.toTransduction (C.graph.withMarked C.out) fun u => ?_
  obtain ⟨col, hcol⟩ := S.active_nonempty (S.kindOf C u)
  refine ⟨S.colEquiv col, ?_⟩
  rw [S.realize_trans_dom C hcf hout hdep, Equiv.symm_apply_apply]
  exact hcol

theorem outCircuit_size_le (S : CircuitNodeSpec σ c_self d_self Kind Col)
    (C : SortedCircuit (tslpSignature σ)) (hcf : C.CopyFree) (hout : C.gateSort C.out = .term)
    (hdep : C.depth ≤ c_self * Nat.log 2 C.size + d_self) :
    (S.outCircuit C hcf hout hdep).size ≤ Fintype.card Col * C.size := by
  change S.toTransduction.outSize (C.graph.withMarked C.out) ≤ Fintype.card Col * C.size
  simpa using S.toTransduction.outSize_le (C.graph.withMarked C.out)

theorem outCircuit_depth_le (S : CircuitNodeSpec σ c_self d_self Kind Col)
    (C : SortedCircuit (tslpSignature σ)) (hcf : C.CopyFree) (hout : C.gateSort C.out = .term)
    (hdep : C.depth ≤ c_self * Nat.log 2 C.size + d_self) :
    (S.outCircuit C hcf hout hdep).depth ≤ (S.maxRank + 1) * C.depth + S.maxRank := by
  let G_out := S.toTransduction.apply (C.graph.withMarked C.out)
    (S.valid_of_circuit C hcf hout hdep)
  have hspec : G_out.dagDepth (Classical.choose (S.acyclic_and_depth C hcf hout hdep)) ≤
      (S.maxRank + 1) * C.depth + S.maxRank :=
    Classical.choose_spec (S.acyclic_and_depth C hcf hout hdep)
  have hnd : ∀ i : Fin (S.toTransduction.outSize (C.graph.withMarked C.out)),
      (S.outCircuit C hcf hout hdep).graph.nodeDepth
        (S.outCircuit C hcf hout hdep).acyclic i =
      G_out.nodeDepth (Classical.choose (S.acyclic_and_depth C hcf hout hdep)) i := by
    intro i
    induction i using (G_out.isAcyclic_iff_wf.mp
        (Classical.choose (S.acyclic_and_depth C hcf hout hdep))).induction with
    | h i ih =>
        have hL := (S.outCircuit C hcf hout hdep).graph.nodeDepth_eq
          (S.outCircuit C hcf hout hdep).acyclic i
        have hR := G_out.nodeDepth_eq (Classical.choose (S.acyclic_and_depth C hcf hout hdep)) i
        rw [hL, hR]
        congr 1; funext d
        have hsucc_eq : (S.outCircuit C hcf hout hdep).graph.succ i d = G_out.succ i d := rfl
        rw [hsucc_eq]
        cases hsd : G_out.succ i d with
        | none => rfl
        | some j => dsimp only; rw [ih j ⟨d, hsd⟩]
  rw [SortedCircuit.depth_eq_dagDepth, KOrderedGraph.dagDepth_eq_sup]
  have heq : Finset.univ.sup ((S.outCircuit C hcf hout hdep).graph.nodeDepth
      (S.outCircuit C hcf hout hdep).acyclic) =
      G_out.dagDepth (Classical.choose (S.acyclic_and_depth C hcf hout hdep)) := by
    rw [KOrderedGraph.dagDepth_eq_sup]; exact congrArg Finset.univ.sup (funext hnd)
  rw [heq]; exact hspec

/-- Value computed at active pair `(u, col)` in `S.outCircuit C` under algebra `𝒜`. -/
noncomputable def evalAt (S : CircuitNodeSpec σ c_self d_self Kind Col)
    (𝒜 : Algebra σ) (C : SortedCircuit (tslpSignature σ))
    (hcf : C.CopyFree) (hout : C.gateSort C.out = .term)
    (hdep : C.depth ≤ c_self * Nat.log 2 C.size + d_self)
    (u : Fin C.size) (col : Col) (hact : S.active (S.kindOf C u) col = true) : 𝒜.Carrier :=
  (S.outCircuit C hcf hout hdep).evalGate 𝒜.toSortedAlgebra
    (S.nodeOf C hcf hout hdep u col hact)

theorem evalAt_eq_evalGate (S : CircuitNodeSpec σ c_self d_self Kind Col)
    (𝒜 : Algebra σ) (C : SortedCircuit (tslpSignature σ))
    (hcf : C.CopyFree) (hout : C.gateSort C.out = .term)
    (hdep : C.depth ≤ c_self * Nat.log 2 C.size + d_self)
    (u : Fin C.size) (col : Col) (hact : S.active (S.kindOf C u) col = true) :
    S.evalAt 𝒜 C hcf hout hdep u col hact =
      (S.outCircuit C hcf hout hdep).evalGate 𝒜.toSortedAlgebra
        (S.nodeOf C hcf hout hdep u col hact) := by rfl

theorem outCircuit_eval (S : CircuitNodeSpec σ c_self d_self Kind Col)
    (𝒜 : Algebra σ) (C : SortedCircuit (tslpSignature σ))
    (hcf : C.CopyFree) (hout : C.gateSort C.out = .term)
    (hdep : C.depth ≤ c_self * Nat.log 2 C.size + d_self) :
    (S.outCircuit C hcf hout hdep).eval 𝒜.toSortedAlgebra =
      S.evalAt 𝒜 C hcf hout hdep C.out S.mainCol
        (S.term_mainCol_active C hcf hout hdep C.out hout) :=
  (S.outCircuit C hcf hout hdep).eval_eq_evalGate 𝒜.toSortedAlgebra

theorem outCircuit_succ_stay (S : CircuitNodeSpec σ c_self d_self Kind Col)
    (C : SortedCircuit (tslpSignature σ)) (hcf : C.CopyFree) (hout : C.gateSort C.out = .term)
    (hdep : C.depth ≤ c_self * Nat.log 2 C.size + d_self)
    {u : Fin C.size} {col col' : Col} {d : Fin (max 1 σ.toSortedSignature.maxRank)}
    (hact : S.active (S.kindOf C u) col = true)
    (hw : S.wire (S.kindOf C u) col d = some (.stay col')) :
    (S.outCircuit C hcf hout hdep).graph.succ (S.nodeOf C hcf hout hdep u col hact) d =
      some (S.nodeOf C hcf hout hdep u col' (S.stay_valid _ _ _ _ hact hw).1) := by
  change (S.toTransduction.apply (C.graph.withMarked C.out)
    (S.valid_of_circuit C hcf hout hdep)).succ _ d = some _
  rw [GuardedGraphTransduction.apply_succ_iff, S.realize_trans_edge C hcf hout hdep,
    S.unrankNode_nodeOf, S.unrankNode_nodeOf, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact ⟨hact, by rw [hw]; exact ⟨rfl, rfl⟩⟩

theorem outCircuit_succ_child (S : CircuitNodeSpec σ c_self d_self Kind Col)
    (C : SortedCircuit (tslpSignature σ)) (hcf : C.CopyFree) (hout : C.gateSort C.out = .term)
    (hdep : C.depth ≤ c_self * Nat.log 2 C.size + d_self)
    {u v : Fin C.size} {col col' : Col} {d : Fin (max 1 σ.toSortedSignature.maxRank)}
    {dir : Fin (max 1 (tslpSignature σ).maxRank)}
    (hact : S.active (S.kindOf C u) col = true)
    (hw : S.wire (S.kindOf C u) col d = some (.child dir col'))
    (hsv : C.graph.succ u dir = some v)
    (hact' : S.active (S.kindOf C v) col' = true) :
    (S.outCircuit C hcf hout hdep).graph.succ (S.nodeOf C hcf hout hdep u col hact) d =
      some (S.nodeOf C hcf hout hdep v col' hact') := by
  change (S.toTransduction.apply (C.graph.withMarked C.out)
    (S.valid_of_circuit C hcf hout hdep)).succ _ d = some _
  rw [GuardedGraphTransduction.apply_succ_iff, S.realize_trans_edge C hcf hout hdep,
    S.unrankNode_nodeOf, S.unrankNode_nodeOf, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact ⟨hact, by rw [hw]; exact ⟨rfl, hsv⟩⟩

theorem evalAt_op (S : CircuitNodeSpec σ c_self d_self Kind Col)
    (𝒜 : Algebra σ) (C : SortedCircuit (tslpSignature σ))
    (hcf : C.CopyFree) (hout : C.gateSort C.out = .term)
    (hdep : C.depth ≤ c_self * Nat.log 2 C.size + d_self)
    {u : Fin C.size} {col : Col} (hact : S.active (S.kindOf C u) col = true)
    (f : σ.Sym) (hgl : S.gateLab (S.kindOf C u) col = .op f)
    (w : Fin (σ.rank f) → Fin (S.outCircuit C hcf hout hdep).size)
    (hsucc : ∀ i : Fin (σ.rank f),
      (S.outCircuit C hcf hout hdep).graph.succ (S.nodeOf C hcf hout hdep u col hact)
        ⟨i.val, lt_of_lt_of_le i.isLt
          ((σ.toSortedSignature.arity_le_maxRank f).trans (Nat.le_max_right _ _))⟩ =
        some (w i)) :
    S.evalAt 𝒜 C hcf hout hdep u col hact =
      𝒜.evalSym f fun i => (S.outCircuit C hcf hout hdep).evalGate 𝒜.toSortedAlgebra (w i) := by
  unfold evalAt
  have hl : (S.outCircuit C hcf hout hdep).gateLabel (S.nodeOf C hcf hout hdep u col hact) =
      .op f := by
    change S.gateLab _ _ = .op f
    rw [S.unrankNode_nodeOf, Equiv.symm_apply_apply]; exact hgl
  have h1 := (S.outCircuit C hcf hout hdep).evalGate_op 𝒜.toSortedAlgebra
    (S.nodeOf C hcf hout hdep u col hact) f hl rfl w hsucc (fun _ => rfl)
  simp only [SortedCircuit.castSort_rfl] at h1
  exact h1

theorem evalAt_copy (S : CircuitNodeSpec σ c_self d_self Kind Col)
    (𝒜 : Algebra σ) (C : SortedCircuit (tslpSignature σ))
    (hcf : C.CopyFree) (hout : C.gateSort C.out = .term)
    (hdep : C.depth ≤ c_self * Nat.log 2 C.size + d_self)
    {u : Fin C.size} {col : Col} (hact : S.active (S.kindOf C u) col = true)
    (hgl : S.gateLab (S.kindOf C u) col = .copy)
    (w : Fin (S.outCircuit C hcf hout hdep).size)
    (hsucc : (S.outCircuit C hcf hout hdep).graph.succ (S.nodeOf C hcf hout hdep u col hact)
      ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)⟩ = some w) :
    S.evalAt 𝒜 C hcf hout hdep u col hact =
      (S.outCircuit C hcf hout hdep).evalGate 𝒜.toSortedAlgebra w := by
  unfold evalAt
  have hl : (S.outCircuit C hcf hout hdep).gateLabel (S.nodeOf C hcf hout hdep u col hact) =
      .copy := by
    change S.gateLab _ _ = .copy
    rw [S.unrankNode_nodeOf, Equiv.symm_apply_apply]; exact hgl
  have h1 := (S.outCircuit C hcf hout hdep).evalGate_copy 𝒜.toSortedAlgebra
    (S.nodeOf C hcf hout hdep u col hact) w hl hsucc rfl
  simp only [SortedCircuit.castSort_rfl] at h1
  exact h1

/-- Complete copy-free balanced circuit over `σ.toSortedSignature` produced from `t : Term σ` via
`t.paddedBalancedTSLP` → `S.outCircuit` → `elimCopyGates`. -/
noncomputable def balancedCircuit (S : CircuitNodeSpec σ c_self d_self Kind Col)
    (c₀ : σ.Sym) (hc0 : σ.rank c₀ = 0)
    (hself : ∀ t : Term σ, (t.paddedBalancedTSLP c₀ hc0).depth ≤
      c_self * Nat.log 2 (t.paddedBalancedTSLP c₀ hc0).size + d_self)
    (t : Term σ) : SortedCircuit σ.toSortedSignature :=
  (S.outCircuit (t.paddedBalancedTSLP c₀ hc0) (t.paddedBalancedTSLP_copyFree c₀ hc0)
    (t.paddedBalancedTSLP_out_sort c₀ hc0) (hself t)).elimCopyGates

theorem balancedCircuit_eval (S : CircuitNodeSpec σ c_self d_self Kind Col)
    (c₀ : σ.Sym) (hc0 : σ.rank c₀ = 0)
    (hself : ∀ t : Term σ, (t.paddedBalancedTSLP c₀ hc0).depth ≤
      c_self * Nat.log 2 (t.paddedBalancedTSLP c₀ hc0).size + d_self)
    (𝒜 : Algebra σ) (t : Term σ) :
    (S.balancedCircuit c₀ hc0 hself t).eval 𝒜.toSortedAlgebra =
      S.evalAt 𝒜 (t.paddedBalancedTSLP c₀ hc0) (t.paddedBalancedTSLP_copyFree c₀ hc0)
        (t.paddedBalancedTSLP_out_sort c₀ hc0) (hself t)
        (t.paddedBalancedTSLP c₀ hc0).out S.mainCol
        (S.term_mainCol_active (t.paddedBalancedTSLP c₀ hc0)
          (t.paddedBalancedTSLP_copyFree c₀ hc0) (t.paddedBalancedTSLP_out_sort c₀ hc0) (hself t)
          (t.paddedBalancedTSLP c₀ hc0).out (t.paddedBalancedTSLP_out_sort c₀ hc0)) := by
  unfold balancedCircuit
  have h1 := (S.outCircuit (t.paddedBalancedTSLP c₀ hc0) (t.paddedBalancedTSLP_copyFree c₀ hc0)
    (t.paddedBalancedTSLP_out_sort c₀ hc0) (hself t)).elimCopyGates_eval 𝒜.toSortedAlgebra
  simp only [SortedCircuit.castSort_rfl] at h1
  exact h1.trans (S.outCircuit_eval 𝒜 _ _ _ _)

/-- End-to-end FOM and DLOGTIME-uniform `TC⁰` balancing theorem from a `CircuitNodeSpec`. -/
theorem balancing_fom_tc0 (S : CircuitNodeSpec σ c_self d_self Kind Col)
    (c₀ : σ.Sym) (hc0 : σ.rank c₀ = 0)
    (hself : ∀ t : Term σ, (t.paddedBalancedTSLP c₀ hc0).depth ≤
      c_self * Nat.log 2 (t.paddedBalancedTSLP c₀ hc0).size + d_self) :
    FOMComputableOn
      (fun M : OrderedStruct (wordLanguage (SortedTermToken σ.toSortedSignature)) =>
        ∃ t : Term σ, M = t.toWordOrderedStruct)
      (fun _M hM => (S.balancedCircuit c₀ hc0 hself (Classical.choose hM)).toECOrderedStruct) ∧
    Nonempty (UniformTC0StructTransform (SortedTermToken σ.toSortedSignature)
      (ecLanguage (max 1 σ.toSortedSignature.maxRank) (Option (CircuitLabel σ.toSortedSignature)))
      (fun w => ∃ t : Term σ, w = t.toTokens)
      (fun _w _hw hP => (S.balancedCircuit c₀ hc0 hself (Classical.choose hP)).toECOrderedStruct)) ∧
    (∃ C_s C_d : ℕ, ∀ t : Term σ,
      (S.balancedCircuit c₀ hc0 hself t).CopyFree ∧
      (S.balancedCircuit c₀ hc0 hself t).size ≤ C_s * (t.size / max 1 (Nat.log 2 t.size)) ∧
      (S.balancedCircuit c₀ hc0 hself t).depth ≤ C_d * (Nat.log 2 t.size + 1)) := by
  exact padded_transduction_copyElim_fom_tc0 c₀ hc0 hself S.toTransduction
    (fun t => S.outCircuit (t.paddedBalancedTSLP c₀ hc0) (t.paddedBalancedTSLP_copyFree c₀ hc0)
      (t.paddedBalancedTSLP_out_sort c₀ hc0) (hself t))
    (fun t => S.valid_of_circuit _ (t.paddedBalancedTSLP_copyFree c₀ hc0)
      (t.paddedBalancedTSLP_out_sort c₀ hc0) (hself t))
    (fun t => S.outCircuit_toECOrderedStruct _ _ _ _)
    (fun t => S.outCircuit_size_ge _ _ _ _)
    (fun t => S.outCircuit_size_le _ _ _ _)
    (fun t => S.outCircuit_depth_le _ _ _ _)

end CircuitNodeSpec

end SpecTransduction

end Papers.arxiv_1704_08705
