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

public import Papers.arxiv_1704_08705.PaddedTSLP
public import Papers.arxiv_1704_08705.GuardedTransduction
public import Papers.arxiv_1704_08705.CopyGates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Composition-Chain Reachability and Ranked Guarded Transductions for TSLP Circuits

Provides shared first-order and guarded-transduction machinery used by Section 6.2 (Theorems 6.2
and 6.3 of `arXiv:1704.08705`):

* `Algebra.toSortedAlgebra`: view a single-sorted algebra `𝒜` over `Σ` as a `Unit`-sorted algebra
  over `Σ.toSortedSignature`.
* `CompReach` and pure-`IsFO` `compReachFOM`: decide in FO (on EC-representations of
  self-logarithmic-depth circuits over `tslpSignature Σ`) whether a node can reach a specified
  context-generator operation along a path of `∘`-gates.
* Color-ranked 1-dimensional guarded transduction helpers (`colorRanked_guarded`,
  `colorRanked_acyclic`, `colorRanked_dagDepth_le`, `outCircuitOfTransduction`) and the unified
  FOM / DLOGTIME-uniform `TC⁰` balancing composition pipeline
  (`padded_transduction_copyElim_fom`, `padded_transduction_copyElim_tc0`).
-/

public section

namespace Papers.arxiv_1704_08705

open FirstOrder Language Structure
open Cslib.Logic.FO.Ordered (lexEquiv lexRank lexRank_apply lexRank_lt)
open Cslib.Logic.WordMSO (wordLanguage)

section SingleSortedCircuit

/-- View a single-sorted algebra `𝒜` over `Σ` as a `Unit`-sorted algebra over
`Σ.toSortedSignature`. -/
@[expose] def Algebra.toSortedAlgebra {σ : RankedAlphabet} (𝒜 : Algebra σ) :
    SortedAlgebra σ.toSortedSignature where
  Carrier _ := 𝒜.Carrier
  nonemptyCarrier _ := 𝒜.nonemptyCarrier
  evalOp f args := 𝒜.evalSym f args

/-- Constant-depth FO helper testing whether `u` has label `some a` in `ec(G.withMarked m)`. -/
noncomputable def ecSomeLabelFOM {k : ℕ} {A : Type*} {α : Type} (a : A) (u : α) :
    FOMFormula (ecLanguage k (Option A)) α :=
  FOMFormula.inputRel (ECRel.label (some a)) ![u]

/-- Constant-depth FO helper testing whether `u` carries the output mark `none`. -/
noncomputable def ecMarkedFOM {k : ℕ} {A : Type*} {α : Type} (u : α) :
    FOMFormula (ecLanguage k (Option A)) α :=
  FOMFormula.inputRel (ECRel.label none) ![u]

/-- Constant-depth FO helper testing edge `(u, v) ∈ E_d` in `ec(G.withMarked m)`. -/
noncomputable def ecOptEdgeFOM {k : ℕ} {A : Type*} {α : Type} (d : Fin k) (u v : α) :
    FOMFormula (ecLanguage k (Option A)) α :=
  FOMFormula.inputRel (ECRel.edge d) (fun j : Fin 2 => if j.val = 0 then u else v)

theorem realize_ecSomeLabelFOM {S : Type*} [Fintype S] [DecidableEq S] {σ : SortedSignature S}
    (C : SortedCircuit σ) {α : Type} (l : CircuitLabel σ) (u : α) (env : α → Fin C.size) :
    ((ecSomeLabelFOM (k := max 1 σ.maxRank) l u).Realize
      (inst := (C.graph.withMarked C.out).toECStructure) env) ↔
      C.gateLabel (env u) = l := by
  let _ := (C.graph.withMarked C.out).toECStructure
  change (C.graph.withMarked C.out).label (env u) (some l) ↔ _
  simp only [KOrderedGraph.withMarked_label_some, C.label_iff]

theorem realize_ecMarkedFOM {S : Type*} [Fintype S] [DecidableEq S] {σ : SortedSignature S}
    (C : SortedCircuit σ) {α : Type} (u : α) (env : α → Fin C.size) :
    ((ecMarkedFOM (k := max 1 σ.maxRank) (A := CircuitLabel σ) u).Realize
      (inst := (C.graph.withMarked C.out).toECStructure) env) ↔
      env u = C.out := by
  let _ := (C.graph.withMarked C.out).toECStructure
  change (C.graph.withMarked C.out).label (env u) none ↔ _
  rfl

theorem realize_ecOptEdgeFOM {S : Type*} [Fintype S] [DecidableEq S] {σ : SortedSignature S}
    (C : SortedCircuit σ) {α : Type} (d : Fin (max 1 σ.maxRank)) (u v : α)
    (env : α → Fin C.size) :
    ((ecOptEdgeFOM (k := max 1 σ.maxRank) (A := CircuitLabel σ) d u v).Realize
      (inst := (C.graph.withMarked C.out).toECStructure) env) ↔
      C.graph.succ (env u) d = some (env v) := by
  let _ := (C.graph.withMarked C.out).toECStructure
  change (C.graph.withMarked C.out).succ (env u) d = some (env v) ↔ _
  rfl

end SingleSortedCircuit

/-! ### Pure-`IsFO` `.comp`-chain reachability in EC-represented TSLP circuits -/

section CompReach

/-- `CompReach C targetOp u` holds iff there is a directed path `ρ` from `u` to a gate `v` labelled
`.op targetOp` such that every strict prefix of `ρ` lands on a `.op .comp` gate. -/
@[expose] def CompReach {σ : RankedAlphabet} (C : SortedCircuit (tslpSignature σ))
    (targetOp : TslpOp σ) (u : Fin C.size) : Prop :=
  ∃ (v : Fin C.size) (ρ : List (Fin (max 1 (tslpSignature σ).maxRank))),
    C.graph.follow u ρ = some v ∧
    C.gateLabel v = .op targetOp ∧
    ∀ π : List (Fin (max 1 (tslpSignature σ).maxRank)),
      π <+: ρ → π ≠ ρ → ∃ w, C.graph.follow u π = some w ∧ C.gateLabel w = .op .comp

theorem compReach_of_ne_comp {σ : RankedAlphabet} (C : SortedCircuit (tslpSignature σ))
    (targetOp : TslpOp σ) {u : Fin C.size} (hne : C.gateLabel u ≠ .op .comp) :
    CompReach C targetOp u ↔ C.gateLabel u = .op targetOp := by
  constructor
  · rintro ⟨v, ρ, hfol, hv, hpref⟩
    cases ρ with
    | nil =>
        simp only [KOrderedGraph.follow_nil, Option.some.injEq] at hfol
        exact hfol ▸ hv
    | cons d rest =>
        obtain ⟨w, hw, hw_comp⟩ := hpref [] (List.nil_prefix) (by simp)
        simp only [KOrderedGraph.follow_nil, Option.some.injEq] at hw
        exact absurd (hw ▸ hw_comp) hne
  · intro hl
    exact ⟨u, [], rfl, hl, fun π hpre hne' => by
      obtain ⟨r, hr⟩ := hpre
      cases π with
      | nil => cases r <;> simp at hr hne'
      | cons _ _ => simp at hr⟩

theorem compReach_comp {σ : RankedAlphabet} (C : SortedCircuit (tslpSignature σ))
    {targetOp : TslpOp σ} (htne : targetOp ≠ .comp) {u p q : Fin C.size}
    (hl : C.gateLabel u = .op .comp)
    (h0 : C.graph.succ u ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)⟩ = some p)
    (h1 : C.graph.succ u
      ⟨1, lt_of_lt_of_le Nat.one_lt_two
        (((tslpSignature σ).arity_le_maxRank .comp).trans (Nat.le_max_right _ _))⟩ = some q) :
    CompReach C targetOp u ↔ CompReach C targetOp p ∨ CompReach C targetOp q := by
  have hwt := C.wellTyped u
  rw [hl] at hwt
  constructor
  · rintro ⟨v, ρ, hfol, hv, hpref⟩
    cases ρ with
    | nil =>
        simp only [KOrderedGraph.follow_nil, Option.some.injEq] at hfol
        subst hfol
        rw [hl] at hv
        injection hv with hEq
        exact absurd hEq.symm htne
    | cons d rest =>
        simp only [KOrderedGraph.follow_cons] at hfol
        cases hsd : C.graph.succ u d with
        | none => rw [hsd] at hfol; simp at hfol
        | some child =>
            rw [hsd] at hfol
            have hd_lt : d.val < 2 := by
              by_contra hge
              have hnone := hwt.2 d
              simp only [tslpSignature_arity_comp, hge, ↓reduceDIte] at hnone
              rw [hnone] at hsd; cases hsd
            have hstep : ∀ π, π <+: rest → π ≠ rest →
                ∃ w, C.graph.follow child π = some w ∧ C.gateLabel w = .op .comp := by
              intro π hpre hne'
              have hpre' : d :: π <+: d :: rest := List.cons_prefix_cons.mpr ⟨rfl, hpre⟩
              have hne'' : d :: π ≠ d :: rest := fun h => hne' (List.cons.inj h).2
              obtain ⟨w, hw, hwc⟩ := hpref (d :: π) hpre' hne''
              simp only [KOrderedGraph.follow_cons, hsd] at hw
              exact ⟨w, hw, hwc⟩
            by_cases hd0 : d.val = 0
            · have hd_eq : d = ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)⟩ :=
                Fin.ext hd0
              rw [hd_eq, h0] at hsd
              injection hsd with hcp; subst hcp
              exact Or.inl ⟨v, rest, hfol, hv, hstep⟩
            · have hd1 : d.val = 1 := by omega
              have hd_eq : d = ⟨1, lt_of_lt_of_le Nat.one_lt_two
                  (((tslpSignature σ).arity_le_maxRank .comp).trans (Nat.le_max_right _ _))⟩ :=
                Fin.ext hd1
              rw [hd_eq, h1] at hsd
              injection hsd with hcq; subst hcq
              exact Or.inr ⟨v, rest, hfol, hv, hstep⟩
  · rintro (⟨v, ρ, hfol, hv, hpref⟩ | ⟨v, ρ, hfol, hv, hpref⟩)
    · let d0 : Fin (max 1 (tslpSignature σ).maxRank) :=
        ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)⟩
      refine ⟨v, d0 :: ρ, by simp [KOrderedGraph.follow_cons, d0, h0, hfol], hv,
        fun π hpre hne' => ?_⟩
      cases π with
      | nil => exact ⟨u, rfl, hl⟩
      | cons d' rest =>
          obtain ⟨hd', hpre'⟩ := List.cons_prefix_cons.mp hpre
          subst hd'
          have hne'' : rest ≠ ρ := fun h => hne' (by rw [h])
          obtain ⟨w, hw, hwc⟩ := hpref rest hpre' hne''
          exact ⟨w, by simp [KOrderedGraph.follow_cons, d0, h0, hw], hwc⟩
    · let d1 : Fin (max 1 (tslpSignature σ).maxRank) :=
        ⟨1, lt_of_lt_of_le Nat.one_lt_two
          (((tslpSignature σ).arity_le_maxRank .comp).trans (Nat.le_max_right _ _))⟩
      refine ⟨v, d1 :: ρ, by simp [KOrderedGraph.follow_cons, d1, h1, hfol], hv,
        fun π hpre hne' => ?_⟩
      cases π with
      | nil => exact ⟨u, rfl, hl⟩
      | cons d' rest =>
          obtain ⟨hd', hpre'⟩ := List.cons_prefix_cons.mp hpre
          subst hd'
          have hne'' : rest ≠ ρ := fun h => hne' (by rw [h])
          obtain ⟨w, hw, hwc⟩ := hpref rest hpre' hne''
          exact ⟨w, by simp [KOrderedGraph.follow_cons, d1, h1, hw], hwc⟩

/-- Pure `IsFO` formula deciding `CompReach C targetOp u` on EC-represented TSLP circuits of
depth `≤ c * Nat.log 2 n + d`. -/
noncomputable def compReachFOM (σ : RankedAlphabet) (c d : ℕ) (targetOp : TslpOp σ) {α : Type}
    (u : α) :
    FOMFormula (ecLanguage (max 1 (tslpSignature σ).maxRank)
      (Option (CircuitLabel (tslpSignature σ)))) α :=
  let k := max 1 (tslpSignature σ).maxRank
  let D := addrTupleDim k c d
  let M := ecStepBudget k c d
  FOMFormula.ex <|
    FOMFormula.and (ecSomeLabelFOM (k := k) (.op targetOp) none) <|
      FOMFormula.exs D <| FOMFormula.exs D <|
        FOMFormula.and
          (isValidTupleAddrWithHighL k D (fun i => .inl (.inr i)) Sum.inr) <|
          FOMFormula.and
            (ecFollowTupleFOM k D M (.inl (.inl (some u))) (.inl (.inl none))
              (fun i => .inl (.inr i))) <|
            FOMFormula.alls D <| FOMFormula.alls D <|
              FOMFormula.imp
                (FOMFormula.and
                  (isValidTupleAddrWithHighL k D (fun i => .inl (.inr i)) Sum.inr)
                  (FOMFormula.and
                    (tupleAddrIsPrefixL D (fun i => .inl (.inr i)) Sum.inr
                      (fun i => .inl (.inl (.inl (.inr i)))) (fun i => .inl (.inl (.inr i))))
                    (FOMFormula.not
                      (tupleEqL D (fun i => .inl (.inr i))
                        (fun i => .inl (.inl (.inl (.inr i))))))))
                (FOMFormula.ex <|
                  FOMFormula.and
                    (ecSomeLabelFOM (k := k) (.op .comp) none)
                    (ecFollowTupleFOM k D M
                      (some (.inl (.inl (.inl (.inl (some u))))))
                      none
                      (fun i => some (.inl (.inr i)))))

private theorem withMarked_follow_eq {k n : ℕ} {A : Type*} (G : KOrderedGraph k A n)
    (m u : Fin n) (ρ : List (Fin k)) :
    (G.withMarked m).follow u ρ = G.follow u ρ := by
  induction ρ generalizing u with
  | nil => rfl
  | cons d rest ih =>
      simp only [KOrderedGraph.follow_cons]
      change (match G.succ u d with | none => none | some v => (G.withMarked m).follow v rest) = _
      cases G.succ u d with
      | none => rfl
      | some v => exact ih v

private theorem withMarked_isAcyclic {k n : ℕ} {A : Type*} {G : KOrderedGraph k A n}
    (hG : G.IsAcyclic) (m : Fin n) : (G.withMarked m).IsAcyclic :=
  hG

private theorem withMarked_dagDepth {k n : ℕ} {A : Type*} {G : KOrderedGraph k A n}
    (hG : G.IsAcyclic) (m : Fin n) :
    (G.withMarked m).dagDepth (withMarked_isAcyclic hG m) = G.dagDepth hG := by
  have hnd : ∀ u : Fin n,
      (G.withMarked m).nodeDepth (withMarked_isAcyclic hG m) u = G.nodeDepth hG u := by
    intro u
    induction u using (G.isAcyclic_iff_wf.mp hG).induction with
    | h u ih =>
        rw [KOrderedGraph.nodeDepth_eq, KOrderedGraph.nodeDepth_eq]
        congr 1; funext d
        change (match G.succ u d with
            | none => 0
            | some v => 1 + (G.withMarked m).nodeDepth (withMarked_isAcyclic hG m) v) = _
        cases hsd : G.succ u d with
        | none => rfl
        | some v => dsimp only; rw [ih v ⟨d, hsd⟩]
  rw [KOrderedGraph.dagDepth_eq_sup, KOrderedGraph.dagDepth_eq_sup]
  exact congrArg Finset.univ.sup (funext hnd)

private theorem addrCode_and_high_lt_pow {k n c d : ℕ} (hn : 0 < n)
    {ρ : List (Fin k)} (hρ_len : ρ.length ≤ c * Nat.log 2 n + d)
    (h1_nil : n = 1 → ρ = []) :
    addrCode k ρ < n ^ addrTupleDim k c d ∧
      ρ.length * bitWidth k < n ^ addrTupleDim k c d := by
  by_cases hn2 : 2 ≤ n
  · have hcode := addrCode_lt_pow_dim (k := k) hn2 hρ_len
    have hhi : ρ.length * bitWidth k < n ^ addrTupleDim k c d := by
      by_cases hρ : ρ = []
      · subst hρ; simpa using Nat.pow_pos hn
      · exact lt_trans Nat.lt_two_pow_self (lt_of_le_of_lt (addrCode_bounds hρ).1 hcode)
    exact ⟨hcode, hhi⟩
  · have hn1 : n = 1 := by omega
    have hnil := h1_nil hn1
    subst hnil; subst hn1
    simp [addrCode_nil]

theorem realize_compReachFOM {σ : RankedAlphabet} {c d : ℕ}
    (C : SortedCircuit (tslpSignature σ)) (hdepth : C.depth ≤ c * Nat.log 2 C.size + d)
    (targetOp : TslpOp σ) {α : Type} (u : α) (env : α → Fin C.size) :
    ((compReachFOM σ c d targetOp u).Realize
      (inst := (C.graph.withMarked C.out).toECStructure) env) ↔
      CompReach C targetOp (env u) := by
  let k := max 1 (tslpSignature σ).maxRank
  let D := addrTupleDim k c d
  let M := ecStepBudget k c d
  let G := C.graph.withMarked C.out
  let _ := G.toECStructure
  have hn : 0 < C.size := C.graph.size_pos
  have hGa : G.IsAcyclic := withMarked_isAcyclic C.acyclic C.out
  have hdepth' : C.graph.dagDepth C.acyclic ≤ c * Nat.log 2 C.size + d := by
    rwa [SortedCircuit.depth_eq_dagDepth] at hdepth
  have hGd : G.dagDepth hGa ≤ c * Nat.log 2 C.size + d := by
    rw [withMarked_dagDepth]; exact hdepth'
  have h1_nil : ∀ {x y : Fin C.size} {ρ : List (Fin k)},
      C.graph.follow x ρ = some y → C.size = 1 → ρ = [] := by
    intro x y ρ hfol h1
    cases ρ with
    | nil => rfl
    | cons e rest =>
        simp only [KOrderedGraph.follow_cons] at hfol
        cases hse : C.graph.succ x e with
        | none => rw [hse] at hfol; simp at hfol
        | some z =>
            have hxz : x = z := Fin.ext (by omega)
            exact absurd (Relation.TransGen.single ⟨e, hxz ▸ hse⟩) (C.acyclic x)
  simp only [compReachFOM, FOMFormula.realize_ex, FOMFormula.realize_exs, FOMFormula.realize_and,
    FOMFormula.realize_alls, FOMFormula.realize_imp, FOMFormula.realize_not,
    realize_ecSomeLabelFOM, realize_isValidTupleAddrWithHighL hn,
    realize_ecFollowTupleFOM_of_depth G hGa hGd, realize_tupleEqL,
    Option.elim_some, Option.elim_none, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨v, hv, ρCode, hρ, ⟨ρ, hρ_code, hhρ⟩, ⟨ρ', hρ'_code, hfol'⟩, hall⟩
    have hρ_eq : ρ = ρ' := addrCode_injective k (hρ_code.trans hρ'_code.symm)
    subst hρ_eq
    rw [withMarked_follow_eq] at hfol'
    refine ⟨v, ρ, hfol', hv, fun π hpre hne => ?_⟩
    have hlen_ρ : ρ.length ≤ c * Nat.log 2 C.size + d :=
      (C.graph.length_le_dagDepth_of_follow C.acyclic hfol').trans hdepth'
    have hlen_π : π.length ≤ c * Nat.log 2 C.size + d :=
      (List.IsPrefix.length_le hpre).trans hlen_ρ
    have h1_π : C.size = 1 → π = [] := fun h1 => by
      have hnil := h1_nil hfol' h1; subst hnil
      obtain ⟨r, hr⟩ := hpre
      cases π with | nil => rfl | cons _ _ => simp at hr
    obtain ⟨hπ_lt, hhπ_lt⟩ := addrCode_and_high_lt_pow hn hlen_π h1_π
    let πCode : Fin D → Fin C.size := lexEquiv.symm ⟨addrCode k π, hπ_lt⟩
    let hπ : Fin D → Fin C.size := lexEquiv.symm ⟨π.length * bitWidth k, hhπ_lt⟩
    have hπCode_rk : lexRank πCode = addrCode k π :=
      congrArg Fin.val (lexEquiv.apply_symm_apply _)
    have hhπ_rk : lexRank hπ = π.length * bitWidth k :=
      congrArg Fin.val (lexEquiv.apply_symm_apply _)
    have hpref_ok :
        (tupleAddrIsPrefixL (L := ecLanguage k (Option (CircuitLabel (tslpSignature σ))))
          D (fun i => .inl (.inr i)) Sum.inr
          (fun i => .inl (.inl (.inl (.inr i)))) (fun i => .inl (.inl (.inr i)))).Realize
          (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Option.elim · v env) ρCode) hρ) πCode) hπ) :=
      (realize_tupleAddrIsPrefixL hn k D _ _ _ _ _
        (by simpa only [Sum.elim_inl, Sum.elim_inr] using hπCode_rk.symm)
        (by simpa only [Sum.elim_inl, Sum.elim_inr] using hhπ_rk)
        (by simpa only [Sum.elim_inl, Sum.elim_inr] using hρ_code)
        (by simpa only [Sum.elim_inl, Sum.elim_inr] using hhρ)).mpr hpre
    have hneq : lexRank πCode ≠ lexRank ρCode := by
      rw [hπCode_rk, ← hρ_code]
      exact fun heq => hne (addrCode_injective k heq)
    obtain ⟨w, hwc, π', hπ'_code, hwfol⟩ :=
      hall πCode hπ ⟨⟨π, hπCode_rk.symm, hhπ_rk⟩, hpref_ok, hneq⟩
    have hπ'_eq : π' = π := addrCode_injective k (hπ'_code.trans hπCode_rk)
    subst hπ'_eq
    rw [withMarked_follow_eq] at hwfol
    exact ⟨w, hwfol, hwc⟩
  · rintro ⟨v, ρ, hfol, hv, hpref⟩
    have hlen_ρ : ρ.length ≤ c * Nat.log 2 C.size + d :=
      (C.graph.length_le_dagDepth_of_follow C.acyclic hfol).trans hdepth'
    obtain ⟨hρ_lt, hhρ_lt⟩ := addrCode_and_high_lt_pow hn hlen_ρ (h1_nil hfol)
    let ρCode : Fin D → Fin C.size := lexEquiv.symm ⟨addrCode k ρ, hρ_lt⟩
    let hρ : Fin D → Fin C.size := lexEquiv.symm ⟨ρ.length * bitWidth k, hhρ_lt⟩
    have hρCode_rk : lexRank ρCode = addrCode k ρ :=
      congrArg Fin.val (lexEquiv.apply_symm_apply _)
    have hhρ_rk : lexRank hρ = ρ.length * bitWidth k :=
      congrArg Fin.val (lexEquiv.apply_symm_apply _)
    refine ⟨v, hv, ρCode, hρ, ⟨ρ, hρCode_rk.symm, hhρ_rk⟩,
      ⟨ρ, hρCode_rk.symm, by rw [withMarked_follow_eq]; exact hfol⟩, ?_⟩
    rintro πCode hπ ⟨⟨π, hπ_code, hhπ⟩, hpre_r, hneq⟩
    have hpre : π <+: ρ :=
      (realize_tupleAddrIsPrefixL hn k D _ _ _ _ _
        (by simpa only [Sum.elim_inl, Sum.elim_inr] using hπ_code)
        (by simpa only [Sum.elim_inl, Sum.elim_inr] using hhπ)
        (by simpa only [Sum.elim_inl, Sum.elim_inr] using hρCode_rk.symm)
        (by simpa only [Sum.elim_inl, Sum.elim_inr] using hhρ_rk)).mp hpre_r
    have hπne : π ≠ ρ := fun heq => hneq (by rw [← hπ_code, heq, hρCode_rk])
    obtain ⟨w, hwfol, hwc⟩ := hpref π hpre hπne
    exact ⟨w, hwc, π, hπ_code, by rw [withMarked_follow_eq]; exact hwfol⟩

end CompReach

/-! ### Ranked 1-dimensional guarded transductions and unified balancing pipeline -/

section RankedTransduction

/-- A 1-dimensional edge `(u, v)` is guarded whenever either `v 0 = u 0` (stay) or `v 0` is a
direct child of `u 0` in `G`. -/
theorem guarded_oneDim_of_stay_or_child {k n : ℕ} {A : Type*} (G : KOrderedGraph k A n)
    (u v : Fin 1 → Fin n) (h : v 0 = u 0 ∨ ∃ d : Fin k, G.succ (u 0) d = some (v 0)) :
    ∃ γ : Connector k 1, γ.Connects G u v := by
  rcases h with heq | ⟨d, hd⟩
  · refine ⟨fun _ => (none, 0), fun j => ?_⟩
    fin_cases j; exact heq.symm
  · refine ⟨fun _ => (some d, 0), fun j => ?_⟩
    fin_cases j; exact hd

/-- Acyclicity and depth bound `(R + 1) * G.dagDepth + R` for a 1-dimensional guarded transduction
whose stay-edges strictly decrease `colorRank ≤ R` and whose cross-node edges follow `G.Edge`. -/
theorem rankedTransduction_acyclic_and_depth {k k' c n R : ℕ} {A B : Type*}
    (T : GuardedGraphTransduction k A k' B 1 c)
    (G : KOrderedGraph k A n) (hG : G.IsAcyclic) (hV : T.Valid G)
    (colorRank : Fin c → ℕ) (hR : ∀ col, colorRank col ≤ R)
    (hstep : ∀ i j : Fin (T.outSize G), (T.apply G hV).Edge i j →
      ((T.unrankNode G j).1 0 = (T.unrankNode G i).1 0 ∧
          colorRank (T.unrankNode G j).2 < colorRank (T.unrankNode G i).2) ∨
        G.Edge ((T.unrankNode G i).1 0) ((T.unrankNode G j).1 0)) :
    ∃ hA : (T.apply G hV).IsAcyclic,
      (T.apply G hV).dagDepth hA ≤ (R + 1) * G.dagDepth hG + R := by
  let Φ : Fin (T.outSize G) → ℕ := fun i =>
    (R + 1) * G.nodeDepth hG ((T.unrankNode G i).1 0) + colorRank (T.unrankNode G i).2
  have hΦ_lt : ∀ i j : Fin (T.outSize G), (T.apply G hV).Edge i j → Φ j < Φ i := by
    intro i j hij
    rcases hstep i j hij with ⟨hu, hr⟩ | hedge
    · dsimp only [Φ]; rw [hu]; omega
    · obtain ⟨d, hd⟩ := hedge
      have hnd := G.nodeDepth_lt_of_succ hG hd
      have hrj := hR (T.unrankNode G j).2
      dsimp only [Φ]
      nlinarith
  have hwf : WellFounded (fun j i : Fin (T.outSize G) => (T.apply G hV).Edge i j) :=
    Subrelation.wf (fun {j i} h => hΦ_lt i j h) (InvImage.wf Φ Nat.lt_wfRel.wf)
  have hA : (T.apply G hV).IsAcyclic := (T.apply G hV).isAcyclic_iff_wf.mpr hwf
  refine ⟨hA, ?_⟩
  have hnd_le : ∀ i : Fin (T.outSize G), (T.apply G hV).nodeDepth hA i ≤ Φ i := by
    intro i
    induction i using hwf.induction with
    | h i ih =>
        rw [KOrderedGraph.nodeDepth_eq]
        refine Finset.sup_le fun d _ => ?_
        cases hsd : (T.apply G hV).succ i d with
        | none => exact Nat.zero_le _
        | some j =>
            change 1 + (T.apply G hV).nodeDepth hA j ≤ Φ i
            have hij : (T.apply G hV).Edge i j := ⟨d, hsd⟩
            have h1 := ih j hij
            have h2 := hΦ_lt i j hij
            omega
  rw [KOrderedGraph.dagDepth_eq_sup]
  refine Finset.sup_le fun i _ => (hnd_le i).trans ?_
  dsimp only [Φ]
  have h1 : G.nodeDepth hG ((T.unrankNode G i).1 0) ≤ G.dagDepth hG := by
    rw [KOrderedGraph.dagDepth_eq_sup]
    exact Finset.le_sup (f := G.nodeDepth hG) (Finset.mem_univ _)
  have h2 := hR (T.unrankNode G i).2
  nlinarith

/-- Lower bound `n ≤ T.outSize G` when every input vertex `u` has at least one active color. -/
theorem outSize_ge_of_forall_active {k k' c n : ℕ} {A B : Type*}
    (T : GuardedGraphTransduction k A k' B 1 c) (G : KOrderedGraph k A n)
    (hact : ∀ u : Fin n, ∃ col : Fin c,
      (T.dom col).Realize (inst := G.toECStructure) (fun _ => u)) :
    n ≤ T.outSize G := by
  classical
  let f : Fin n → Fin (T.outSize G) := fun u =>
    Classical.choose (T.exists_unrankNode_eq G (Classical.choose_spec (hact u)))
  have hf_inj : Function.Injective f := by
    intro u₁ u₂ heq
    have h1 := Classical.choose_spec (T.exists_unrankNode_eq G (Classical.choose_spec (hact u₁)))
    have h2 := Classical.choose_spec (T.exists_unrankNode_eq G (Classical.choose_spec (hact u₂)))
    have hp : ((fun _ : Fin 1 => u₁), Classical.choose (hact u₁)) =
        ((fun _ : Fin 1 => u₂), Classical.choose (hact u₂)) :=
      h1.symm.trans ((congrArg (T.unrankNode G) heq).trans h2)
    exact congrFun (congrArg Prod.fst hp) 0
  simpa using Fintype.card_le_of_injective f hf_inj

/-- Extract a single-sorted `SortedCircuit σ.toSortedSignature` from the output graph of a
guarded transduction `T` applied to `C.graph.withMarked C.out`, preserving EC-representation
identically. -/
@[expose] noncomputable def circuitOfTransduction {σ : RankedAlphabet} {c : ℕ}
    (T : GuardedGraphTransduction (max 1 (tslpSignature σ).maxRank)
      (Option (CircuitLabel (tslpSignature σ)))
      (max 1 σ.toSortedSignature.maxRank)
      (Option (CircuitLabel σ.toSortedSignature)) 1 c)
    (C : SortedCircuit (tslpSignature σ)) (hV : T.Valid (C.graph.withMarked C.out))
    (hA : (T.apply (C.graph.withMarked C.out) hV).IsAcyclic)
    (outNode : Fin (T.outSize (C.graph.withMarked C.out)))
    (gateLab : Fin (T.outSize (C.graph.withMarked C.out)) → CircuitLabel σ.toSortedSignature)
    (hwt : ∀ i,
      match gateLab i with
      | .op f =>
          ∀ d : Fin (max 1 σ.toSortedSignature.maxRank),
            if d.val < σ.rank f then
              ∃ j, (T.apply (C.graph.withMarked C.out) hV).succ i d = some j
            else
              (T.apply (C.graph.withMarked C.out) hV).succ i d = none
      | .copy =>
          (∃ j, (T.apply (C.graph.withMarked C.out) hV).succ i
            ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)⟩ = some j) ∧
          (∀ d : Fin (max 1 σ.toSortedSignature.maxRank), d.val ≠ 0 →
            (T.apply (C.graph.withMarked C.out) hV).succ i d = none)) :
    SortedCircuit σ.toSortedSignature where
  size := T.outSize (C.graph.withMarked C.out)
  graph :=
    { size_pos := (T.apply (C.graph.withMarked C.out) hV).size_pos
      succ := (T.apply (C.graph.withMarked C.out) hV).succ
      label i l := gateLab i = l }
  acyclic := hA
  gateSort _ := ()
  gateLabel := gateLab
  label_iff _ _ := Iff.rfl
  wellTyped i := by
    have hi := hwt i
    cases hli : gateLab i with
    | op f =>
        rw [hli] at hi
        refine ⟨rfl, fun d => ?_⟩
        have hd := hi d
        change if h : d.val < σ.rank f then
            ∃ w, (T.apply (C.graph.withMarked C.out) hV).succ i d = some w ∧ () = ()
          else (T.apply (C.graph.withMarked C.out) hV).succ i d = none
        split_ifs at hd ⊢ with h
        · obtain ⟨j, hj⟩ := hd; exact ⟨j, hj, rfl⟩
        · exact hd
    | copy =>
        rw [hli] at hi
        obtain ⟨⟨j, hj⟩, hnone⟩ := hi
        exact ⟨⟨j, hj, rfl⟩, hnone⟩
  out := outNode

theorem circuitOfTransduction_toECOrderedStruct {σ : RankedAlphabet} {c : ℕ}
    (T : GuardedGraphTransduction (max 1 (tslpSignature σ).maxRank)
      (Option (CircuitLabel (tslpSignature σ)))
      (max 1 σ.toSortedSignature.maxRank)
      (Option (CircuitLabel σ.toSortedSignature)) 1 c)
    (C : SortedCircuit (tslpSignature σ)) (hV : T.Valid (C.graph.withMarked C.out))
    (hA : (T.apply (C.graph.withMarked C.out) hV).IsAcyclic)
    (outNode : Fin (T.outSize (C.graph.withMarked C.out)))
    (gateLab : Fin (T.outSize (C.graph.withMarked C.out)) → CircuitLabel σ.toSortedSignature)
    (hlab_some : ∀ i l, (T.apply (C.graph.withMarked C.out) hV).label i (some l) ↔ gateLab i = l)
    (hlab_none : ∀ i, (T.apply (C.graph.withMarked C.out) hV).label i none ↔ i = outNode)
    (hwt : ∀ i,
      match gateLab i with
      | .op f =>
          ∀ d : Fin (max 1 σ.toSortedSignature.maxRank),
            if d.val < σ.rank f then
              ∃ j, (T.apply (C.graph.withMarked C.out) hV).succ i d = some j
            else
              (T.apply (C.graph.withMarked C.out) hV).succ i d = none
      | .copy =>
          (∃ j, (T.apply (C.graph.withMarked C.out) hV).succ i
            ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)⟩ = some j) ∧
          (∀ d : Fin (max 1 σ.toSortedSignature.maxRank), d.val ≠ 0 →
            (T.apply (C.graph.withMarked C.out) hV).succ i d = none)) :
    (circuitOfTransduction T C hV hA outNode gateLab hwt).toECOrderedStruct =
      (T.apply (C.graph.withMarked C.out) hV).toECOrderedStruct := by
  have hgr : (circuitOfTransduction T C hV hA outNode gateLab hwt).graph.withMarked
      (circuitOfTransduction T C hV hA outNode gateLab hwt).out =
      T.apply (C.graph.withMarked C.out) hV := by
    apply KOrderedGraph.ext
    · funext i d; rfl
    · funext i l
      cases l with
      | none => exact propext (hlab_none i).symm
      | some l => exact propext (hlab_some i l).symm
  rw [SortedCircuit.toECOrderedStruct_eq]
  exact congrArg KOrderedGraph.toECOrderedStruct hgr

/-- Unified FOM and DLOGTIME-uniform `TC⁰` composition pipeline: given a 1-dimensional guarded
transduction `T` transforming every padded balanced TSLP `C_pad` of `t : Term σ` into a circuit
`outCirc t` (with copy gates) over `σ.toSortedSignature` satisfying `C_pad.size ≤ (outCirc t).size`,
`(outCirc t).depth ≤ (R + 1) * C_pad.depth + R`, and matching EC-representation, the copy-free
output circuit `(outCirc t).elimCopyGates` is FOM- and `TC⁰`-computable with size `O(n / log n)`
and depth `O(log n)`. -/
theorem padded_transduction_copyElim_fom_tc0 {σ : RankedAlphabet} (c₀ : σ.Sym) (hc0 : σ.rank c₀ = 0)
    {c R c_self d_self : ℕ}
    (hself : ∀ t : Term σ, (t.paddedBalancedTSLP c₀ hc0).depth ≤
      c_self * Nat.log 2 (t.paddedBalancedTSLP c₀ hc0).size + d_self)
    (T : GuardedGraphTransduction (max 1 (tslpSignature σ).maxRank)
      (Option (CircuitLabel (tslpSignature σ)))
      (max 1 σ.toSortedSignature.maxRank)
      (Option (CircuitLabel σ.toSortedSignature)) 1 c)
    (outCirc : Term σ → SortedCircuit σ.toSortedSignature)
    (hvalid : ∀ t : Term σ, T.Valid ((t.paddedBalancedTSLP c₀ hc0).graph.withMarked
      (t.paddedBalancedTSLP c₀ hc0).out))
    (hec : ∀ t : Term σ, (outCirc t).toECOrderedStruct =
      (T.apply ((t.paddedBalancedTSLP c₀ hc0).graph.withMarked
        (t.paddedBalancedTSLP c₀ hc0).out) (hvalid t)).toECOrderedStruct)
    (hsz_ge : ∀ t : Term σ, (t.paddedBalancedTSLP c₀ hc0).size ≤ (outCirc t).size)
    (hsz_le : ∀ t : Term σ, (outCirc t).size ≤ c * (t.paddedBalancedTSLP c₀ hc0).size)
    (hdep_le : ∀ t : Term σ, (outCirc t).depth ≤
      (R + 1) * (t.paddedBalancedTSLP c₀ hc0).depth + R) :
    FOMComputableOn
      (fun M : OrderedStruct (wordLanguage (SortedTermToken σ.toSortedSignature)) =>
        ∃ t : Term σ, M = t.toWordOrderedStruct)
      (fun _M hM => (outCirc (Classical.choose hM)).elimCopyGates.toECOrderedStruct) ∧
    Nonempty (UniformTC0StructTransform (SortedTermToken σ.toSortedSignature)
      (ecLanguage (max 1 σ.toSortedSignature.maxRank) (Option (CircuitLabel σ.toSortedSignature)))
      (fun w => ∃ t : Term σ, w = t.toTokens)
      (fun _w _hw hP => (outCirc (Classical.choose hP)).elimCopyGates.toECOrderedStruct)) ∧
    (∃ C_s C_d : ℕ, ∀ t : Term σ,
      (outCirc t).elimCopyGates.CopyFree ∧
      (outCirc t).elimCopyGates.size ≤ C_s * (t.size / max 1 (Nat.log 2 t.size)) ∧
      (outCirc t).elimCopyGates.depth ≤ C_d * (Nat.log 2 t.size + 1)) := by
  have hstep1 := Term.paddedBalancedTSLP_fomComputable σ c₀ hc0
  have hstep2 := GuardedGraphTransduction.guardedTransduction_ec_fomComputable T
  let c' := (R + 1) * c_self
  let d' := (R + 1) * d_self + R
  have hself_out : ∀ t : Term σ, (outCirc t).depth ≤ c' * Nat.log 2 (outCirc t).size + d' := by
    intro t
    have hlog_mono : Nat.log 2 (t.paddedBalancedTSLP c₀ hc0).size ≤ Nat.log 2 (outCirc t).size :=
      Nat.log_mono_right (hsz_ge t)
    have h1 := hdep_le t
    have h2 := hself t
    have h3 : (R + 1) * (c_self * Nat.log 2 (t.paddedBalancedTSLP c₀ hc0).size) ≤
        c' * Nat.log 2 (outCirc t).size := by
      dsimp only [c']
      rw [mul_assoc]
      exact Nat.mul_le_mul_left (R + 1) (Nat.mul_le_mul_left c_self hlog_mono)
    dsimp only [d']
    nlinarith
  have hstep3 := copyGates_elim_fomComputable σ.toSortedSignature c' d'
  -- Compose step 1 and step 2
  have h12 : FOMComputableOn
      (fun M : OrderedStruct (wordLanguage (SortedTermToken σ.toSortedSignature)) =>
        ∃ t : Term σ, M = t.toWordOrderedStruct)
      (fun _M hM => (outCirc (Classical.choose hM)).toECOrderedStruct) := by
    have hcomp := hstep1.comp
      (Q := fun M => ∃ (n : ℕ) (G : KOrderedGraph (max 1 (tslpSignature σ).maxRank)
        (Option (CircuitLabel (tslpSignature σ))) n) (_hV : T.Valid G), M = G.toECOrderedStruct)
      (fun _M hM =>
        let t := Classical.choose hM
        ⟨(t.paddedBalancedTSLP c₀ hc0).size,
          (t.paddedBalancedTSLP c₀ hc0).graph.withMarked (t.paddedBalancedTSLP c₀ hc0).out,
          hvalid t, rfl⟩)
      hstep2
    obtain ⟨dim, I, hI, hmap⟩ := hcomp
    refine ⟨dim, I, hI, fun M hM => (hmap M hM).trans ?_⟩
    set t := Classical.choose hM
    set G₀ := (t.paddedBalancedTSLP c₀ hc0).graph.withMarked (t.paddedBalancedTSLP c₀ hc0).out
    have hQ : ∃ (n : ℕ) (G : KOrderedGraph (max 1 (tslpSignature σ).maxRank)
        (Option (CircuitLabel (tslpSignature σ))) n) (_hV : T.Valid G),
        G₀.toECOrderedStruct = G.toECOrderedStruct := ⟨_, G₀, hvalid t, rfl⟩
    let G₁ := Classical.choose (Classical.choose_spec hQ)
    let hV₁ := Classical.choose (Classical.choose_spec (Classical.choose_spec hQ))
    have hEq : G₀.toECOrderedStruct = G₁.toECOrderedStruct :=
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hQ))
    obtain ⟨hpos1, hm1⟩ := T.ecInterp_map G₁ hV₁
    obtain ⟨hpos0, hm0⟩ := T.ecInterp_map G₀ (hvalid t)
    have hcast : ∀ {M₁ M₂ : OrderedStruct (ecLanguage (max 1 (tslpSignature σ).maxRank)
        (Option (CircuitLabel (tslpSignature σ))))} (h : M₁ = M₂)
        (h1 : 0 < T.ecInterp.card M₁) (h2 : 0 < T.ecInterp.card M₂),
        T.ecInterp.mapOfPos M₁ h1 = T.ecInterp.mapOfPos M₂ h2 := by
      rintro _ _ rfl _ _; rfl
    exact hm1.symm.trans ((hcast hEq.symm hpos1 hpos0).trans (hm0.trans (hec t).symm))
  -- Compose with step 3 (copy-gate elimination)
  have hfom : FOMComputableOn
      (fun M : OrderedStruct (wordLanguage (SortedTermToken σ.toSortedSignature)) =>
        ∃ t : Term σ, M = t.toWordOrderedStruct)
      (fun _M hM => (outCirc (Classical.choose hM)).elimCopyGates.toECOrderedStruct) := by
    have hcomp := h12.comp
      (Q := fun M => ∃ (C : SortedCircuit σ.toSortedSignature),
        C.depth ≤ c' * Nat.log 2 C.size + d' ∧ M = C.toECOrderedStruct)
      (fun _M hM => ⟨outCirc (Classical.choose hM), hself_out (Classical.choose hM), rfl⟩)
      hstep3
    obtain ⟨dim, I, hI, hmap⟩ := hcomp
    refine ⟨dim, I, hI, fun M hM => (hmap M hM).trans ?_⟩
    set t := Classical.choose hM
    have hQ : ∃ (C : SortedCircuit σ.toSortedSignature),
        C.depth ≤ c' * Nat.log 2 C.size + d' ∧
        (outCirc t).toECOrderedStruct = C.toECOrderedStruct :=
      ⟨outCirc t, hself_out t, rfl⟩
    obtain ⟨hdep₁, hEq⟩ := Classical.choose_spec hQ
    obtain ⟨hpos1, hm1⟩ := copyElimInterp_map (Classical.choose hQ) hdep₁
    obtain ⟨hpos0, hm0⟩ := copyElimInterp_map (outCirc t) (hself_out t)
    have hcast : ∀ {M₁ M₂ : OrderedStruct (ecLanguage (max 1 σ.toSortedSignature.maxRank)
        (Option (CircuitLabel σ.toSortedSignature)))} (h : M₁ = M₂)
        (h1 : 0 < (copyElimInterp σ.toSortedSignature c' d').card M₁)
        (h2 : 0 < (copyElimInterp σ.toSortedSignature c' d').card M₂),
        (copyElimInterp σ.toSortedSignature c' d').mapOfPos M₁ h1 =
          (copyElimInterp σ.toSortedSignature c' d').mapOfPos M₂ h2 := by
      rintro _ _ rfl _ _; rfl
    exact hm1.symm.trans ((hcast hEq.symm hpos1 hpos0).trans hm0)
  -- Derive DLOGTIME-uniform TC⁰ transform
  have htc0 : Nonempty (UniformTC0StructTransform (SortedTermToken σ.toSortedSignature)
      (ecLanguage (max 1 σ.toSortedSignature.maxRank) (Option (CircuitLabel σ.toSortedSignature)))
      (fun w => ∃ t : Term σ, w = t.toTokens)
      (fun _w _hw hP => (outCirc (Classical.choose hP)).elimCopyGates.toECOrderedStruct)) := by
    refine hfom.toUniformTC0StructTransform
      (fun w hw hP => ⟨Classical.choose hP, by
        have hweq := Classical.choose_spec hP
        have hcast : ∀ {w₁ w₂ : List (SortedTermToken σ.toSortedSignature)} (h : w₁ = w₂)
            (h1 : 0 < w₁.length) (h2 : 0 < w₂.length),
            listWordOrderedStruct w₁ h1 = listWordOrderedStruct w₂ h2 := by
          rintro _ _ rfl _ _; rfl
        exact hcast hweq hw (Classical.choose hP).toSortedTerm.toTokens_length_pos⟩)
      (fun w hw hP => by
        set t := Classical.choose hP
        have ht : listWordOrderedStruct w hw = t.toWordOrderedStruct := by
          have hweq := Classical.choose_spec hP
          have hcast : ∀ {w₁ w₂ : List (SortedTermToken σ.toSortedSignature)} (h : w₁ = w₂)
              (h1 : 0 < w₁.length) (h2 : 0 < w₂.length),
              listWordOrderedStruct w₁ h1 = listWordOrderedStruct w₂ h2 := by
            rintro _ _ rfl _ _; rfl
          exact hcast hweq hw t.toSortedTerm.toTokens_length_pos
        have hEx : ∃ t' : Term σ, listWordOrderedStruct w hw = t'.toWordOrderedStruct := ⟨t, ht⟩
        have heq : (Classical.choose hEx).toWordOrderedStruct = t.toWordOrderedStruct :=
          (Classical.choose_spec hEx).symm.trans ht
        rw [term_eq_of_toWordOrderedStruct_eq heq])
  -- Derive size and depth bounds
  obtain ⟨Cs_pad, Cd_pad, _, _, hpad⟩ := Term.paddedBalancedTSLP_bounds σ c₀ hc0
  refine ⟨hfom, htc0, c * Cs_pad, (R + 1) * Cd_pad + R, fun t => ?_⟩
  obtain ⟨hpsz, hpdep, _⟩ := hpad t
  refine ⟨(outCirc t).elimCopyGates_copyFree, ?_, ?_⟩
  · calc (outCirc t).elimCopyGates.size
        ≤ (outCirc t).size := (outCirc t).elimCopyGates_size_le
      _ ≤ c * (t.paddedBalancedTSLP c₀ hc0).size := hsz_le t
      _ ≤ c * (Cs_pad * (t.size / max 1 (Nat.log 2 t.size))) := Nat.mul_le_mul_left c hpsz
      _ = (c * Cs_pad) * (t.size / max 1 (Nat.log 2 t.size)) := (mul_assoc _ _ _).symm
  · calc (outCirc t).elimCopyGates.depth
        ≤ (outCirc t).depth := (outCirc t).elimCopyGates_depth_le
      _ ≤ (R + 1) * (t.paddedBalancedTSLP c₀ hc0).depth + R := hdep_le t
      _ ≤ (R + 1) * (Cd_pad * (Nat.log 2 t.size + 1)) + R :=
          Nat.add_le_add_right (Nat.mul_le_mul_left (R + 1) hpdep) R
      _ ≤ ((R + 1) * Cd_pad + R) * (Nat.log 2 t.size + 1) := by nlinarith

end RankedTransduction

end Papers.arxiv_1704_08705
