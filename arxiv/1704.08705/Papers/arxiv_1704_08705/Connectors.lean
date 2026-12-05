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

public import Papers.arxiv_1704_08705.ECFollow
public import Papers.arxiv_1704_08705.MaskedProj
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Connector Composition in Pure First-Order Logic (Lemma 3.6)

Formalizes `m`-dimensional connectors on `k`-ordered graphs (`Connector`, `Connector.Connects`,
`Connector.step`, `Connector.followList`, `Connector.traceBack`) and **Lemma 3.6
(`lem:connectors`)**: pure-`IsFO` definability of connector-sequence existence
(`connectorsExistFOM`) and intermediate tuple relation `R = {(t, v^{(t)})}` (`connectorsAtFOM`).
-/

public section

namespace Papers.arxiv_1704_08705

open FirstOrder Language Structure
open Cslib.Logic.FO.Ordered (lexEquiv lexRank lexRank_apply lexRank_lt)

/-! ### Connectors and Lemma 3.6 (`lem:connectors`) -/

section Connectors

/-- An `m`-dimensional connector on a `k`-ordered graph (Section 3.2): maps each target coordinate
`j : Fin m` to either `(none, i)` (equality `u_i =
  v_j`) or `(some d, i)` (edge `(u_i, v_j) ∈ E_d`). -/
abbrev Connector (k m : ℕ) : Type :=
  Fin m → Option (Fin k) × Fin m

/-- Connector `γ` connects `u` to `v` in a `k`-ordered graph `G`. -/
@[expose] def Connector.Connects {k m n : ℕ} {A : Type*} (G : KOrderedGraph k A n)
    (γ : Connector k m) (u v : Fin m → Fin n) : Prop :=
  ∀ j : Fin m,
    match γ j with
    | (none, i) => u i = v j
    | (some d, i) => G.succ (u i) d = some (v j)

/-- Deterministic single-step application of a connector `γ` to a tuple `u`. -/
@[expose] def Connector.step {k m n : ℕ} {A : Type*} (G : KOrderedGraph k A n)
    (γ : Connector k m) (u : Fin m → Fin n) : Option (Fin m → Fin n) :=
  let opt : Fin m → Option (Fin n) := fun j =>
    match γ j with
    | (none, i) => some (u i)
    | (some d, i) => G.succ (u i) d
  by
    classical
    exact if h : ∀ j, (opt j).isSome then some (fun j => (opt j).get (h j)) else none

theorem Connector.step_eq_some_iff {k m n : ℕ} {A : Type*} (G : KOrderedGraph k A n)
    (γ : Connector k m) (u v : Fin m → Fin n) :
    γ.step G u = some v ↔ γ.Connects G u v := by
  classical
  unfold Connector.step Connector.Connects
  constructor
  · intro h
    dsimp only at h
    split_ifs at h with hall
    injection h with hv; subst hv
    intro j
    have hj := hall j
    cases hγ : γ j with
    | mk o i =>
        cases o with
        | none => simp [hγ]
        | some d =>
            simp only [hγ] at hj ⊢
            exact (Option.some_get hj).symm
  · intro hcon
    dsimp only
    have hall : ∀ j : Fin m, (match γ j with
        | (none, i) => some (u i)
        | (some d, i) => G.succ (u i) d).isSome := by
      intro j; have hj := hcon j
      cases hγ : γ j with
      | mk o i => cases o with | none => simp | some d => rw [hγ] at hj; simp [hj]
    rw [dite_eq_left hall]
    congr 1
    funext j
    have hj := hcon j
    apply Option.some.inj
    rw [Option.some_get (hall j)]
    cases hγ : γ j with
    | mk o i =>
        rw [hγ] at hj
        cases o with
        | none => exact congrArg some hj
        | some d => exact hj

/-- Iterated deterministic application of a connector sequence `γs` to `u`. -/
@[expose] def Connector.followList {k m n : ℕ} {A : Type*} (G : KOrderedGraph k A n)
    (u : Fin m → Fin n) : List (Connector k m) → Option (Fin m → Fin n)
  | [] => some u
  | γ :: rest => (γ.step G u).bind fun w => Connector.followList G w rest

theorem Connector.followList_nil {k m n : ℕ} {A : Type*} (G : KOrderedGraph k A n)
    (u : Fin m → Fin n) : Connector.followList G u [] = some u := by rfl

theorem Connector.followList_cons {k m n : ℕ} {A : Type*} (G : KOrderedGraph k A n)
    (u : Fin m → Fin n) (γ : Connector k m) (rest : List (Connector k m)) :
    Connector.followList G u (γ :: rest) =
      (γ.step G u).bind fun w => Connector.followList G w rest := by rfl

theorem Connector.followList_append {k m n : ℕ} {A : Type*} (G : KOrderedGraph k A n)
    (u : Fin m → Fin n) (γs₁ γs₂ : List (Connector k m)) :
    Connector.followList G u (γs₁ ++ γs₂) =
      (Connector.followList G u γs₁).bind fun w => Connector.followList G w γs₂ := by
  induction γs₁ generalizing u with
  | nil => rfl
  | cons γ rest ih =>
      simp only [List.cons_append, Connector.followList]
      cases γ.step G u with
      | none => rfl
      | some w => exact ih w

/-- Trace backward from coordinate `j` through a connector sequence `γs` of length `t`: returns
`(startCoord, addressPath)` such that `(followList G u γs = some w) →
  G.follow (u startCoord) addressPath = some (w j)`. -/
def Connector.traceBack {k m : ℕ} :
    List (Connector k m) → Fin m → Fin m × List (Fin k)
  | [], j => (j, [])
  | γ :: rest, j =>
      let (iMid, pathRest) := Connector.traceBack rest j
      match γ iMid with
      | (none, i0) => (i0, pathRest)
      | (some d, i0) => (i0, d :: pathRest)

theorem Connector.followList_eq_some_iff_traces {k m n : ℕ} {A : Type*} (G : KOrderedGraph k A n)
    (γs : List (Connector k m)) (u w : Fin m → Fin n) :
    Connector.followList G u γs = some w ↔
      (∀ t : ℕ, t ≤ γs.length → (Connector.followList G u (γs.take t)).isSome) ∧
      ∀ j : Fin m,
        let tr := Connector.traceBack γs j
        G.follow (u tr.1) tr.2 = some (w j) := by
  have hfwd : ∀ (gs : List (Connector k m)) (a b : Fin m → Fin n),
      Connector.followList G a gs = some b →
      ∀ j : Fin m, G.follow (a (Connector.traceBack gs j).1) (Connector.traceBack gs j).2 =
        some (b j) := by
    intro gs
    induction gs with
    | nil =>
        intro a b h j; simp only [Connector.followList, Option.some.injEq] at h; subst h; rfl
    | cons γ rest ih =>
        intro a b h j
        simp only [Connector.followList] at h
        cases hs : γ.step G a with
        | none => simp [hs] at h
        | some mid =>
            rw [hs, Option.bind_some] at h
            have hcon := (γ.step_eq_some_iff G a mid).mp hs
            have hrest := ih mid b h j
            simp only [Connector.traceBack]
            set im := (Connector.traceBack rest j).1
            have hj := hcon im
            cases hγ : γ im with
            | mk o i0 =>
                rw [hγ] at hj
                cases o with
                | none => simpa [hj] using hrest
                | some d => simpa [KOrderedGraph.follow_cons, hj] using hrest
  constructor
  · intro h
    refine ⟨fun t _ => ?_, hfwd γs u w h⟩
    have hsp := List.take_append_drop t γs
    rw [← hsp, Connector.followList_append] at h
    cases ht : Connector.followList G u (γs.take t) with
    | none => simp [ht] at h
    | some _ => simp
  · rintro ⟨_, htr⟩
    -- Notice: even WITHOUT the prefix hypothesis, `htr` on ALL prefixes `t ≤ γs.length` determines
    -- `w`!
    -- Use `∀ t ≤ γs.length, isSome` only? Actually prove by induction on `γs` from the right!
    rename_i hpref
    have h0 := hpref γs.length le_rfl
    rw [List.take_length] at h0
    obtain ⟨w', hw'⟩ := Option.isSome_iff_exists.mp h0
    have heq : w' = w := funext fun j =>
      Option.some.inj ((hfwd γs u w' hw' j).symm.trans (htr j))
    rwa [← heq]

/-- Stronger self-contained backward characterization: `Connector.followList G u γs = some w` iff
for EVERY prefix `t ≤ γs.length` there exists `w_t` matching `traceBack (γs.take t)` for all `j`,
and `w_{γs.length} = w`! (Directly matching `main.tex:464-478`!) -/
theorem Connector.followList_iff_prefix_traces {k m n : ℕ} {A : Type*} (G : KOrderedGraph k A n)
    (γs : List (Connector k m)) (u w : Fin m → Fin n) :
    Connector.followList G u γs = some w ↔
      (∀ t : ℕ, t ≤ γs.length → ∃ wt : Fin m → Fin n,
        (t = γs.length → wt = w) ∧
        ∀ j : Fin m,
          G.follow (u (Connector.traceBack (γs.take t) j).1)
            (Connector.traceBack (γs.take t) j).2 = some (wt j)) := by
  constructor
  · intro h t ht
    have hsp := List.take_append_drop t γs
    rw [← hsp, Connector.followList_append] at h
    cases h1 : Connector.followList G u (γs.take t) with
    | none => simp [h1] at h
    | some wt =>
        rw [h1, Option.bind_some] at h
        refine ⟨wt, fun heq => ?_, ((Connector.followList_eq_some_iff_traces G _ u wt).mp h1).2⟩
        subst heq; rw [List.drop_length] at h
        simp only [Connector.followList, Option.some.injEq] at h; exact h
  · intro hall
    have hstep : ∀ t : ℕ, t ≤ γs.length →
        ∃ wt : Fin m → Fin n, Connector.followList G u (γs.take t) = some wt := by
      intro t
      induction t with
      | zero => intro _; exact ⟨u, rfl⟩
      | succ t ih =>
          intro hle
          obtain ⟨wt, hwt⟩ := ih (by omega)
          obtain ⟨wt1, _, htr1⟩ := hall (t + 1) hle
          have hwt_tr := ((Connector.followList_eq_some_iff_traces G _ u wt).mp hwt).2
          have htake : γs.take (t + 1) = γs.take t ++ [γs[t]'(by omega)] :=
            List.take_succ_eq_append_getElem (by omega)
          have hcon : (γs[t]'(by omega)).Connects G wt wt1 := by
            intro j
            have htr_append : ∀ (gs : List (Connector k m)) (γ : Connector k m) (j : Fin m),
                Connector.traceBack (gs ++ [γ]) j =
                  match γ j with
                  | (none, i) => Connector.traceBack gs i
                  | (some d, i) =>
                      let p := Connector.traceBack gs i
                      (p.1, p.2 ++ [d]) := by
              intro gs γ j
              induction gs with
              | nil =>
                  simp only [List.nil_append, Connector.traceBack]
              | cons g rest ihg =>
                  simp only [List.cons_append, Connector.traceBack, ihg]
                  cases γ j with
                  | mk o i =>
                      cases o with
                      | none => rfl
                      | some d =>
                          dsimp only
                          cases g (Connector.traceBack rest i).1 with
                          | mk o2 i2 => cases o2 <;> rfl
            have h1 := htr1 j
            rw [htake, htr_append] at h1
            cases hγ : (γs[t]'(by omega)) j with
            | mk o i =>
                rw [hγ] at h1
                cases o with
                | none =>
                    have h2 := hwt_tr i
                    exact Option.some.inj (h2.symm.trans h1)
                | some d =>
                    dsimp only at h1
                    rw [KOrderedGraph.follow_append, hwt_tr i, Option.bind_some] at h1
                    simp only [KOrderedGraph.follow_cons, KOrderedGraph.follow_nil] at h1
                    cases hs : G.succ (wt i) d with
                    | none => simp [hs] at h1
                    | some x =>
                        simp only [hs, Option.some.injEq] at h1
                        subst h1; exact hs
          refine ⟨wt1, ?_⟩
          rw [htake, Connector.followList_append, hwt, Option.bind_some]
          simp only [Connector.followList, (Connector.step_eq_some_iff G _ wt wt1).mpr hcon,
            Option.bind_some]
    obtain ⟨w', hw'⟩ := hstep γs.length le_rfl
    rw [List.take_length] at hw'
    obtain ⟨w2, hw2, htr2⟩ := hall γs.length le_rfl
    have heq : w' = w := by
      rw [← hw2 rfl]; funext j
      have h1 := ((Connector.followList_eq_some_iff_traces G γs u w').mp hw').2 j
      have h2 := htr2 j; rw [List.take_length] at h2
      exact Option.some.inj (h1.symm.trans h2)
    rwa [← heq]

/-- Fixed finite index equivalence for `Connector k m`. -/
noncomputable def connectorEquiv (k m : ℕ) : Connector k m ≃ Fin (Fintype.card (Connector k m)) :=
  Fintype.equivFin (Connector k m)

/-- Fixed finite index equivalence for trace steps `Fin m × Option (Fin k)`. -/
noncomputable def traceStepEquiv (k m : ℕ) :
    Fin m × Option (Fin k) ≃ Fin (Fintype.card (Fin m × Option (Fin k))) :=
  Fintype.equivFin (Fin m × Option (Fin k))

/-- Dimension parameter large enough to pack any connector sequence, trace sequence, bitmask, or
projected `k`-address string of length `≤ c * Nat.log 2 n + d`. -/
@[expose] def connTupleDim (k m c d : ℕ) : ℕ :=
  max (addrTupleDim k c d)
    (max (addrTupleDim (Fintype.card (Connector k m)) c d)
      (addrTupleDim (Fintype.card (Fin m × Option (Fin k))) c d))

theorem connTupleDim_pos (k m c d : ℕ) : 0 < connTupleDim k m c d :=
  lt_of_lt_of_le (addrTupleDim_pos k c d) (le_max_left _ _)

/-- Polymorphic existence of a `D`-tuple with prescribed `lexRank < n ^ D` (opaque to `whnf`). -/
theorem exists_lexRank_eq {D n : ℕ} (v : ℕ) (hv : v < n ^ D) :
    ∃ x : Fin D → Fin n, lexRank x = v :=
  ⟨lexEquiv.symm ⟨v, hv⟩, congrArg Fin.val (lexEquiv.apply_symm_apply _)⟩

/-- Step-consistency subformula for `connectorsAtFOM`: checks that for every `0 ≤ r < t`,
the `r`-th trace step matches the `r`-th connector applied to the next coordinate (or `j` at
`r = t - 1`). -/
private noncomputable def connStepFOM {A : Type*} {α : Type} (k m D : ℕ) (j : Fin m)
    (gCode trC tLen : Fin D → α) : FOMFormula (ecLanguage k A) α :=
  let qC := Fintype.card (Connector k m)
  let qT := Fintype.card (Fin m × Option (Fin k))
  FOMFormula.alls D (FOMFormula.imp
    (FOMFormula.tupleLt Sum.inr (fun i => .inl (tLen i)))
    (FOMFormula.exs D (FOMFormula.exs D (FOMFormula.and
      (tupleMulConstL D (bitWidth qC) (fun i => .inl (.inl (.inr i))) (fun i => .inl (.inr i)))
      (FOMFormula.and
        (tupleMulConstL D (bitWidth qT) (fun i => .inl (.inl (.inr i))) Sum.inr)
        (FOMFormula.iOr fun gIdx : Fin qC =>
          FOMFormula.iOr fun tIdx : Fin qT =>
            FOMFormula.and
              (tupleHasDigitAtL qC D gIdx
                (fun i => .inl (.inl (.inl (gCode i)))) (fun i => .inl (.inr i)))
              (FOMFormula.and
                (tupleHasDigitAtL qT D tIdx
                  (fun i => .inl (.inl (.inl (trC i)))) Sum.inr)
                (FOMFormula.exs D (FOMFormula.and
                  (tupleSuccL D (fun i => .inl (.inl (.inl (.inr i)))) Sum.inr)
                  (FOMFormula.or
                    (FOMFormula.and
                      (tupleEqL D Sum.inr (fun i => .inl (.inl (.inl (.inl (tLen i))))))
                      (if (connectorEquiv k m).symm gIdx j =
                          (((traceStepEquiv k m).symm tIdx).2,
                           ((traceStepEquiv k m).symm tIdx).1)
                       then FOMFormula.top else FOMFormula.bot))
                    (FOMFormula.and
                      (FOMFormula.tupleLt Sum.inr (fun i => .inl (.inl (.inl (.inl (tLen i))))))
                      (FOMFormula.exs D (FOMFormula.and
                        (tupleMulConstL D (bitWidth qT) (fun i => .inl (.inr i)) Sum.inr)
                        (FOMFormula.iOr fun tNext : Fin qT =>
                          FOMFormula.and
                            (tupleHasDigitAtL qT D tNext
                              (fun i => .inl (.inl (.inl (.inl (.inl (trC i)))))) Sum.inr)
                            (if (connectorEquiv k m).symm gIdx
                                  ((traceStepEquiv k m).symm tNext).1 =
                                (((traceStepEquiv k m).symm tIdx).2,
                                 ((traceStepEquiv k m).symm tIdx).1)
                             then FOMFormula.top else FOMFormula.bot)))))))))))))))

private theorem isFO_connStepFOM {A : Type*} {α : Type} (k m D : ℕ) (j : Fin m)
    (gCode trC tLen : Fin D → α) :
    FOMFormula.IsFO (connStepFOM (A := A) k m D j gCode trC tLen) := by
  unfold connStepFOM
  refine FOMFormula.isFO_alls _ _ ⟨FOMFormula.isFO_tupleLt _ _,
    FOMFormula.isFO_exs _ _ (FOMFormula.isFO_exs _ _
      ⟨isFO_tupleMulConstL _ _ _ _, ⟨isFO_tupleMulConstL _ _ _ _,
        FOMFormula.isFO_iOr _ fun _ => FOMFormula.isFO_iOr _ fun _ =>
          ⟨isFO_tupleHasDigitAtL _ _ _ _ _, ⟨isFO_tupleHasDigitAtL _ _ _ _ _,
            FOMFormula.isFO_exs _ _ ⟨isFO_tupleSuccL _ _ _,
              ⟨⟨isFO_tupleEqL _ _ _, by split_ifs <;> simp⟩,
                ⟨FOMFormula.isFO_tupleLt _ _,
                  FOMFormula.isFO_exs _ _ ⟨isFO_tupleMulConstL _ _ _ _,
                    FOMFormula.isFO_iOr _ fun _ =>
                      ⟨isFO_tupleHasDigitAtL _ _ _ _ _, by split_ifs <;> simp⟩⟩⟩⟩⟩⟩⟩⟩⟩)⟩

/-- Start-node follow subformula for `connectorsAtFOM`: extracts `tr[0]` and verifies
`ecFollowTupleFOM` from `u (tr[0].1)` to `w j` along `piC`. -/
private noncomputable def connStartFollowFOM {A : Type*} {α : Type} (k m D M : ℕ) (j : Fin m)
    (u w : Fin m → α) (trC piC : Fin D → α) : FOMFormula (ecLanguage k A) α :=
  let qT := Fintype.card (Fin m × Option (Fin k))
  FOMFormula.exs D (FOMFormula.and (tupleIsZeroL D Sum.inr)
    (FOMFormula.iOr fun t0 : Fin qT =>
      FOMFormula.and
        (tupleHasDigitAtL qT D t0 (fun i => .inl (trC i)) Sum.inr)
        (ecFollowTupleFOM k D M
          (.inl (u ((traceStepEquiv k m).symm t0).1))
          (.inl (w j))
          (fun i => .inl (piC i)))))

private theorem isFO_connStartFollowFOM {A : Type*} {α : Type} (k m D M : ℕ) (j : Fin m)
    (u w : Fin m → α) (trC piC : Fin D → α) :
    FOMFormula.IsFO (connStartFollowFOM (A := A) k m D M j u w trC piC) :=
  FOMFormula.isFO_exs _ _ ⟨isFO_tupleIsZeroL _ _, FOMFormula.isFO_iOr _ fun _ =>
    ⟨isFO_tupleHasDigitAtL _ _ _ _ _, isFO_ecFollowTupleFOM _ _ _ _ _ _⟩⟩

/-- Pure `IsFO` formula checking that `w : Fin m → α` is the `t`-th tuple `v^{(t)}` (`0 ≤ t ≤ s`)
of the connector sequence `γs` (encoded in `gCode`, length `s` in `sLen`) starting from `u`,
using `ecFollowTupleFOM` and `tupleMaskedProjFOM` (Lemma 3.6). -/
noncomputable def connectorsAtFOM {A : Type*} {α : Type} (k m c d : ℕ)
    (u w : Fin m → α) (gCode tLen : Fin (connTupleDim k m c d) → α) :
    FOMFormula (ecLanguage k A) α :=
  let D := connTupleDim k m c d
  let qT := Fintype.card (Fin m × Option (Fin k))
  let M := ecStepBudget k c d
  let K := maskChunkBudget c d
  let projStep : Fin qT → Option (Fin k) := fun a => ((traceStepEquiv k m).symm a).2
  FOMFormula.or
    (FOMFormula.and (tupleIsZeroL D tLen)
      (FOMFormula.iAnd fun j : Fin m => FOMFormula.eq (w j) (u j)))
    (FOMFormula.and (FOMFormula.not (tupleIsZeroL D tLen))
      (FOMFormula.iAnd fun j : Fin m =>
        -- Variables: `tr` (4), `htr` (3), `z` (2), `pi` (1), `hpi` (0)
        FOMFormula.exs D (FOMFormula.exs D (FOMFormula.exs D (FOMFormula.exs D (FOMFormula.exs D
          (FOMFormula.and
            (isValidTupleAddrWithHighL qT D (fun i => .inl (.inl (.inl (.inl (.inr i)))))
              (fun i => .inl (.inl (.inl (.inr i)))))
            (FOMFormula.and
              (tupleMulConstL D (bitWidth qT)
                (fun i => .inl (.inl (.inl (.inl (.inl (tLen i))))))
                (fun i => .inl (.inl (.inl (.inr i)))))
              (FOMFormula.and
                (isValidTupleAddrWithHighL k D (fun i => .inl (.inr i)) Sum.inr)
                (FOMFormula.and
                  (tupleMaskedProjFOM projStep D K
                    (fun i => .inl (.inl (.inl (.inl (.inr i)))))
                    (fun i => .inl (.inl (.inl (.inl (.inl (tLen i))))))
                    (fun i => .inl (.inl (.inr i)))
                    (fun i => .inl (.inr i))
                    Sum.inr)
                  (FOMFormula.and
                    (connStepFOM k m D j
                      (fun i => .inl (.inl (.inl (.inl (.inl (gCode i))))))
                      (fun i => .inl (.inl (.inl (.inl (.inr i)))))
                      (fun i => .inl (.inl (.inl (.inl (.inl (tLen i)))))))
                    (connStartFollowFOM k m D M j
                      (fun i => .inl (.inl (.inl (.inl (.inl (u i))))))
                      (fun i => .inl (.inl (.inl (.inl (.inl (w i))))))
                      (fun i => .inl (.inl (.inl (.inl (.inr i)))))
                      (fun i => .inl (.inr i))))))))))))))

theorem isFO_connectorsAtFOM {A : Type*} {α : Type} (k m c d : ℕ)
    (u w : Fin m → α) (gCode tLen : Fin (connTupleDim k m c d) → α) :
    FOMFormula.IsFO (connectorsAtFOM (A := A) k m c d u w gCode tLen) := by
  unfold connectorsAtFOM
  refine ⟨⟨isFO_tupleIsZeroL _ _, FOMFormula.isFO_iAnd _ fun _ => FOMFormula.isFO_eq _ _⟩,
    ⟨isFO_tupleIsZeroL _ _, FOMFormula.isFO_iAnd _ fun _ =>
      FOMFormula.isFO_exs _ _ (FOMFormula.isFO_exs _ _ (FOMFormula.isFO_exs _ _
        (FOMFormula.isFO_exs _ _ (FOMFormula.isFO_exs _ _
          ⟨isFO_isValidTupleAddrWithHighL _ _ _ _,
            ⟨isFO_tupleMulConstL _ _ _ _,
              ⟨isFO_isValidTupleAddrWithHighL _ _ _ _,
                ⟨isFO_tupleMaskedProjFOM _ _ _ _ _ _ _ _,
                  ⟨isFO_connStepFOM _ _ _ _ _ _ _,
                    isFO_connStartFollowFOM _ _ _ _ _ _ _ _ _⟩⟩⟩⟩⟩))))⟩⟩

private theorem traceBack_exists_list {k m : ℕ} (gs : List (Connector k m)) (hgs : gs ≠ [])
    (j : Fin m) :
    ∃ (tr : List (Fin m × Option (Fin k))) (hlen : tr.length = gs.length),
      (∀ r : Fin gs.length,
        if hr : r.val + 1 = gs.length then
          gs[r.val] j = ((tr[r.val]'(by omega)).2, (tr[r.val]'(by omega)).1)
        else
          gs[r.val] ((tr[r.val + 1]'(by omega)).1) =
            ((tr[r.val]'(by omega)).2, (tr[r.val]'(by omega)).1)) ∧
      (tr[0]'(by have := List.length_pos_iff.mpr hgs; omega)).1 = (Connector.traceBack gs j).1 ∧
      tr.filterMap (fun p => p.2) = (Connector.traceBack gs j).2 := by
  have htb_nil : ∀ i : Fin m, Connector.traceBack ([] : List (Connector k m)) i = (i, []) :=
    fun _ => rfl
  have htb_cons : ∀ (γ : Connector k m) (rest : List (Connector k m)) (i : Fin m),
      Connector.traceBack (γ :: rest) i =
        match γ (Connector.traceBack rest i).1 with
        | (none, i0) => (i0, (Connector.traceBack rest i).2)
        | (some d, i0) => (i0, d :: (Connector.traceBack rest i).2) := fun _ _ _ => rfl
  induction gs with
  | nil => exact absurd rfl hgs
  | cons γ rest ih =>
      cases rest with
      | nil =>
          refine ⟨[((γ j).2, (γ j).1)], rfl, fun r => ?_, ?_, ?_⟩
          · rcases r with ⟨rv, hrv⟩
            have hr0 : rv = 0 := by simp only [List.length_singleton] at hrv; omega
            subst hr0
            simp only [List.length_singleton, Nat.zero_add, ↓reduceDIte, List.getElem_cons_zero]
          · simp only [List.getElem_cons_zero]
            rw [htb_cons, htb_nil]
            cases γ j with | mk o i0 => cases o <;> rfl
          · rw [htb_cons, htb_nil]
            cases hγ : γ j with | mk o i0 => cases o <;> simp
      | cons γ' rest' =>
          obtain ⟨tr', hlen', hcons', hstart', hfm'⟩ := ih (List.cons_ne_nil _ _)
          set iMid := (Connector.traceBack (γ' :: rest') j).1
          refine ⟨((γ iMid).2, (γ iMid).1) :: tr', by simp [hlen'], fun r => ?_, ?_, ?_⟩
          · cases r with | mk rv hrv =>
            cases rv with
            | zero =>
                have hne : ¬ (0 + 1 = (γ :: γ' :: rest').length) := by simp
                simp only [hne, ↓reduceDIte, List.getElem_cons_zero,
                  List.getElem_cons_succ, hstart']
            | succ rv' =>
                have hr' := hcons' ⟨rv', Nat.lt_of_succ_lt_succ hrv⟩
                simpa only [List.length_cons, List.getElem_cons_succ,
                  Nat.add_right_cancel_iff] using hr'
          · simp only [List.getElem_cons_zero]
            rw [htb_cons]
            cases γ (Connector.traceBack (γ' :: rest') j).1 with | mk o i0 => cases o <;> rfl
          · rw [htb_cons]
            cases hγ : γ (Connector.traceBack (γ' :: rest') j).1 with
            | mk o i0 =>
                cases o with
                | none => simp [List.filterMap_cons_none, hfm']
                | some d => simp [List.filterMap_cons_some, hfm']

private theorem traceBack_unique_of_list {k m : ℕ} (gs : List (Connector k m)) (hgs : gs ≠ [])
    (j : Fin m) (tr : List (Fin m × Option (Fin k))) (hlen : tr.length = gs.length)
    (hcons : ∀ r : Fin gs.length,
      if hr : r.val + 1 = gs.length then
        gs[r.val] j = ((tr[r.val]'(by omega)).2, (tr[r.val]'(by omega)).1)
      else
        gs[r.val] ((tr[r.val + 1]'(by omega)).1) =
          ((tr[r.val]'(by omega)).2, (tr[r.val]'(by omega)).1)) :
    (tr[0]'(by have := List.length_pos_iff.mpr hgs; omega)).1 = (Connector.traceBack gs j).1 ∧
    tr.filterMap (fun p => p.2) = (Connector.traceBack gs j).2 := by
  have htb_nil : ∀ i : Fin m, Connector.traceBack ([] : List (Connector k m)) i = (i, []) :=
    fun _ => rfl
  have htb_cons : ∀ (γ : Connector k m) (rest : List (Connector k m)) (i : Fin m),
      Connector.traceBack (γ :: rest) i =
        match γ (Connector.traceBack rest i).1 with
        | (none, i0) => (i0, (Connector.traceBack rest i).2)
        | (some d, i0) => (i0, d :: (Connector.traceBack rest i).2) := fun _ _ _ => rfl
  induction gs generalizing tr with
  | nil => exact absurd rfl hgs
  | cons γ rest ih =>
      cases tr with
      | nil => simp at hlen
      | cons t0 tr' =>
          cases rest with
          | nil =>
              cases tr' with
              | cons _ _ => simp at hlen
              | nil =>
                  have h0 := hcons ⟨0, by simp⟩
                  simp only [List.length_singleton, Nat.zero_add, ↓reduceDIte,
                    List.getElem_cons_zero] at h0
                  rw [htb_cons, htb_nil, h0]
                  cases ht0 : t0.2 <;> simp [ht0]
          | cons γ' rest' =>
              have hlen' : tr'.length = (γ' :: rest').length := by simp at hlen; omega
              have hcons' : ∀ r : Fin (γ' :: rest').length,
                  if hr : r.val + 1 = (γ' :: rest').length then
                    (γ' :: rest')[r.val] j =
                      ((tr'[r.val]'(by omega)).2, (tr'[r.val]'(by omega)).1)
                  else
                    (γ' :: rest')[r.val] ((tr'[r.val + 1]'(by omega)).1) =
                      ((tr'[r.val]'(by omega)).2, (tr'[r.val]'(by omega)).1) := by
                intro r
                have h1 := hcons ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩
                simpa only [List.length_cons, Nat.add_right_cancel_iff,
                  List.getElem_cons_succ] using h1
              obtain ⟨hstart', hfm'⟩ := ih (List.cons_ne_nil _ _) tr' hlen' hcons'
              have h0 := hcons ⟨0, by simp⟩
              have hne : ¬ (0 + 1 = (γ :: γ' :: rest').length) := by simp
              simp only [hne, ↓reduceDIte, List.getElem_cons_zero, List.getElem_cons_succ] at h0
              rw [hstart'] at h0
              rw [htb_cons, h0]
              cases ht0 : t0.2 <;> simp [ht0, hfm']

private theorem realize_connStepFOM {A : Type*} {k m n D : ℕ} (G : KOrderedGraph k A n)
    {α : Type} (j : Fin m) (gCode trC tLen : Fin D → α) (env : α → Fin n)
    {γs : List (Connector k m)}
    {tr : List (Fin (Fintype.card (Fin m × Option (Fin k))))} {t : ℕ}
    (hg : addrCode (Fintype.card (Connector k m)) (γs.map (connectorEquiv k m)) =
      lexRank (fun i => env (gCode i)))
    (htr : addrCode (Fintype.card (Fin m × Option (Fin k))) tr =
      lexRank (fun i => env (trC i)))
    (ht_eq : lexRank (fun i => env (tLen i)) = t)
    (htr_len : tr.length = t)
    (ht_le : t ≤ γs.length)
    (hγs_bd : γs.length * bitWidth (Fintype.card (Connector k m)) < n ^ D)
    (htr_bd : tr.length * bitWidth (Fintype.card (Fin m × Option (Fin k))) < n ^ D) :
    (connStepFOM (A := A) k m D j gCode trC tLen).Realize (inst := G.toECStructure) env ↔
      let trL : List (Fin m × Option (Fin k)) := tr.map (traceStepEquiv k m).symm
      ∀ r : Fin (γs.take t).length,
        have hr_tr : r.val < trL.length := by
          simp only [trL, List.length_map]
          have hlt := r.isLt; have htk := List.length_take (i := t) (l := γs); omega
        if hr : r.val + 1 = (γs.take t).length then
          (γs.take t)[r.val] j = ((trL[r.val]'hr_tr).2, (trL[r.val]'hr_tr).1)
        else
          have hr1_tr : r.val + 1 < trL.length := by
            simp only [trL, List.length_map]
            have := r.isLt; have htk := List.length_take (i := t) (l := γs); omega
          (γs.take t)[r.val] ((trL[r.val + 1]'hr1_tr).1) =
            ((trL[r.val]'hr_tr).2, (trL[r.val]'hr_tr).1) := by
  let _ := G.toECStructure
  have hn := G.size_pos
  let qC := Fintype.card (Connector k m)
  let qT := Fintype.card (Fin m × Option (Fin k))
  have hbqC := bitWidth_pos qC
  have hbqT := bitWidth_pos qT
  change γs.length * bitWidth qC < n ^ D at hγs_bd
  change tr.length * bitWidth qT < n ^ D at htr_bd
  have htake_len : (γs.take t).length = t := by rw [List.length_take]; omega
  unfold connStepFOM
  simp only [FOMFormula.realize_alls, FOMFormula.realize_imp, FOMFormula.realize_tupleLt,
    FOMFormula.realize_exs, FOMFormula.realize_and, realize_tupleMulConstL hn,
    FOMFormula.realize_iOr, realize_tupleSuccL, FOMFormula.realize_or, realize_tupleEqL,
    Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro hsteps r
    have hr_lt : r.val < t := by have := r.isLt; omega
    have hr_lt_nD : r.val < n ^ D := lt_trans (by rw [ht_eq]; exact hr_lt) (lexRank_lt _)
    obtain ⟨rt, hrt⟩ := exists_lexRank_eq (D := D) (n := n) r.val hr_lt_nD
    obtain ⟨jbC, jbT, hjbC, hjbT, gIdx, tIdx, hgDig, htDig, r1, hr1, hbranch⟩ :=
      hsteps rt (by change lexRank rt < _; omega)
    let env3 := Sum.elim (Sum.elim (Sum.elim env rt) jbC) jbT
    have hjbC_eq : lexRank jbC = r.val * bitWidth qC := by rw [hjbC, hrt, mul_comm]
    have hjbT_eq : lexRank jbT = r.val * bitWidth qT := by rw [hjbT, hrt, mul_comm]
    have hjbC_bd : lexRank jbC + bitWidth qC ≤ n ^ D := by
      have : (r.val + 1) * bitWidth qC ≤ γs.length * bitWidth qC :=
        Nat.mul_le_mul_right _ (lt_of_lt_of_le hr_lt ht_le)
      rw [Nat.add_mul, one_mul] at this; omega
    have hjbT_bd : lexRank jbT + bitWidth qT ≤ n ^ D := by
      have : (r.val + 1) * bitWidth qT ≤ tr.length * bitWidth qT :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at this; omega
    have hg_eq : gIdx = connectorEquiv k m (γs[r.val]'(lt_of_lt_of_le hr_lt ht_le)) := by
      have hbits := (realize_tupleHasDigitAtL hn qC D gIdx
        (fun i => Sum.inl (Sum.inl (Sum.inl (gCode i)))) (fun i => Sum.inl (Sum.inr i)) env3
        (by simpa only [env3, Sum.elim_inl, Sum.elim_inr] using hjbC_bd)).mp hgDig
      apply Fin.ext; refine Nat.eq_of_testBit_eq fun b => ?_
      by_cases hb : b < bitWidth qC
      · have h1 := hbits b hb
        simp only [env3, Sum.elim_inl, Sum.elim_inr, hjbC_eq, ← hg] at h1
        have h2 := addrCode_testBit_lt (k := qC) (ρ := γs.map (connectorEquiv k m))
          ⟨r.val, by simp; omega⟩ hb
        simp only [List.getElem_map] at h2; rw [← h1, h2]
      · have h1 : gIdx.val < 2 ^ b :=
          lt_of_lt_of_le (fin_lt_two_pow_bitWidth (k := qC) gIdx)
            (Nat.pow_le_pow_right (by decide) (by omega))
        have h2 : (connectorEquiv k m (γs[r.val]'(lt_of_lt_of_le hr_lt ht_le))).val < 2 ^ b :=
          lt_of_lt_of_le (fin_lt_two_pow_bitWidth (k := qC) _)
            (Nat.pow_le_pow_right (by decide) (by omega))
        rw [testBit_eq_false_of_lt h1, testBit_eq_false_of_lt h2]
    have ht_idx : tIdx = tr[r.val]'(by omega) := by
      have hbits := (realize_tupleHasDigitAtL hn qT D tIdx
        (fun i => Sum.inl (Sum.inl (Sum.inl (trC i)))) Sum.inr env3
        (by simpa only [env3, Sum.elim_inl, Sum.elim_inr] using hjbT_bd)).mp htDig
      apply Fin.ext; refine Nat.eq_of_testBit_eq fun b => ?_
      by_cases hb : b < bitWidth qT
      · have h1 := hbits b hb
        simp only [env3, Sum.elim_inl, Sum.elim_inr, hjbT_eq, ← htr] at h1
        exact h1.symm.trans (addrCode_testBit_lt (k := qT) (ρ := tr) ⟨r.val, by omega⟩ hb)
      · have h1 : tIdx.val < 2 ^ b :=
          lt_of_lt_of_le (fin_lt_two_pow_bitWidth (k := qT) tIdx)
            (Nat.pow_le_pow_right (by decide) (by omega))
        have h2 : (tr[r.val]'(by omega)).val < 2 ^ b :=
          lt_of_lt_of_le (fin_lt_two_pow_bitWidth (k := qT) _)
            (Nat.pow_le_pow_right (by decide) (by omega))
        rw [testBit_eq_false_of_lt h1, testBit_eq_false_of_lt h2]
    have hr1_eq : lexRank r1 = r.val + 1 := by
      change lexRank r1 = lexRank rt + 1 at hr1
      omega
    simp only [List.getElem_take, List.getElem_map]
    rcases hbranch with ⟨hr1_t, hcond⟩ | ⟨hr1_lt, jbT', hjbT', tNext, htNextDig, hcond⟩
    · have heq : r.val + 1 = (γs.take t).length := by
        change lexRank r1 = lexRank (fun i => env (tLen i)) at hr1_t
        omega
      simp only [heq, ↓reduceDIte]
      split_ifs at hcond with hc
      · rw [hg_eq, ht_idx, Equiv.symm_apply_apply] at hc; exact hc
      · cases hcond
    · have hne : ¬ r.val + 1 = (γs.take t).length := by
        change lexRank r1 < lexRank (fun i => env (tLen i)) at hr1_lt
        omega
      simp only [hne, ↓reduceDIte]
      have hjbT'_eq : lexRank jbT' = (r.val + 1) * bitWidth qT := by rw [hjbT', hr1_eq, mul_comm]
      have hjbT'_bd : lexRank jbT' + bitWidth qT ≤ n ^ D := by
        have : (r.val + 1 + 1) * bitWidth qT ≤ tr.length * bitWidth qT :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at this; omega
      have htN_eq : tNext = tr[r.val + 1]'(by omega) := by
        have hbits := (realize_tupleHasDigitAtL hn qT D tNext
          (fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (trC i)))))) Sum.inr
          (Sum.elim (Sum.elim env3 r1) jbT')
          (by simpa only [env3, Sum.elim_inl, Sum.elim_inr] using hjbT'_bd)).mp htNextDig
        apply Fin.ext; refine Nat.eq_of_testBit_eq fun b => ?_
        by_cases hb : b < bitWidth qT
        · have h1 := hbits b hb
          simp only [env3, Sum.elim_inl, Sum.elim_inr, hjbT'_eq, ← htr] at h1
          exact h1.symm.trans (addrCode_testBit_lt (k := qT) (ρ := tr) ⟨r.val + 1, by omega⟩ hb)
        · have h1 : tNext.val < 2 ^ b :=
            lt_of_lt_of_le (fin_lt_two_pow_bitWidth (k := qT) tNext)
              (Nat.pow_le_pow_right (by decide) (by omega))
          have h2 : (tr[r.val + 1]'(by omega)).val < 2 ^ b :=
            lt_of_lt_of_le (fin_lt_two_pow_bitWidth (k := qT) _)
              (Nat.pow_le_pow_right (by decide) (by omega))
          rw [testBit_eq_false_of_lt h1, testBit_eq_false_of_lt h2]
      split_ifs at hcond with hc
      · rw [hg_eq, ht_idx, htN_eq, Equiv.symm_apply_apply] at hc; exact hc
      · cases hcond
  · intro hcons rt hrt
    change lexRank rt < lexRank (fun i => env (tLen i)) at hrt
    have hr_lt : lexRank rt < t := by omega
    have hjbC_lt : lexRank rt * bitWidth qC < n ^ D := by
      have : lexRank rt * bitWidth qC < γs.length * bitWidth qC :=
        Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le hr_lt ht_le) hbqC
      omega
    have hjbT_lt : lexRank rt * bitWidth qT < n ^ D := by
      have : lexRank rt * bitWidth qT < tr.length * bitWidth qT :=
        Nat.mul_lt_mul_of_pos_right (by omega) hbqT
      omega
    obtain ⟨jbC, hjbC_rk⟩ := exists_lexRank_eq (D := D) (n := n) (lexRank rt * bitWidth qC) hjbC_lt
    obtain ⟨jbT, hjbT_rk⟩ := exists_lexRank_eq (D := D) (n := n) (lexRank rt * bitWidth qT) hjbT_lt
    have hjbC_bd : lexRank jbC + bitWidth qC ≤ n ^ D := by
      have : (lexRank rt + 1) * bitWidth qC ≤ γs.length * bitWidth qC :=
        Nat.mul_le_mul_right _ (lt_of_lt_of_le hr_lt ht_le)
      rw [Nat.add_mul, one_mul] at this; omega
    have hjbT_bd : lexRank jbT + bitWidth qT ≤ n ^ D := by
      have : (lexRank rt + 1) * bitWidth qT ≤ tr.length * bitWidth qT :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at this; omega
    have hr1_lt : lexRank rt + 1 < n ^ D := by have := lexRank_lt (fun i => env (tLen i)); omega
    obtain ⟨r1, hr1_rk⟩ := exists_lexRank_eq (D := D) (n := n) (lexRank rt + 1) hr1_lt
    let env3 := Sum.elim (Sum.elim (Sum.elim env rt) jbC) jbT
    refine ⟨jbC, jbT, by rw [hjbC_rk, mul_comm], by rw [hjbT_rk, mul_comm],
      connectorEquiv k m (γs[lexRank rt]'(lt_of_lt_of_le hr_lt ht_le)),
      tr[lexRank rt]'(by omega), ?_, ?_, r1, hr1_rk, ?_⟩
    · rw [realize_tupleHasDigitAtL hn qC D _
        (fun i => Sum.inl (Sum.inl (Sum.inl (gCode i)))) (fun i => Sum.inl (Sum.inr i)) env3
        (by simpa only [env3, Sum.elim_inl, Sum.elim_inr] using hjbC_bd)]
      intro b hb; simp only [env3, Sum.elim_inl, Sum.elim_inr, hjbC_rk, ← hg]
      have h1 := addrCode_testBit_lt (k := qC) (ρ := γs.map (connectorEquiv k m))
        ⟨lexRank rt, by simp; omega⟩ hb
      simpa only [List.getElem_map] using h1
    · rw [realize_tupleHasDigitAtL hn qT D _
        (fun i => Sum.inl (Sum.inl (Sum.inl (trC i)))) Sum.inr env3
        (by simpa only [env3, Sum.elim_inl, Sum.elim_inr] using hjbT_bd)]
      intro b hb; simp only [env3, Sum.elim_inl, Sum.elim_inr, hjbT_rk, ← htr]
      exact addrCode_testBit_lt (k := qT) (ρ := tr) ⟨lexRank rt, by omega⟩ hb
    · have hstep_r := hcons ⟨lexRank rt, by omega⟩
      simp only [List.getElem_take] at hstep_r
      by_cases hlast : lexRank rt + 1 = t
      · left
        refine ⟨by change lexRank r1 = _; omega, ?_⟩
        have hlast' : lexRank rt + 1 = (γs.take t).length := by omega
        simp only [hlast', ↓reduceDIte, List.getElem_map] at hstep_r
        simp only [Equiv.symm_apply_apply, hstep_r, ↓reduceIte, FOMFormula.realize_top]
      · right
        have hne' : ¬ lexRank rt + 1 = (γs.take t).length := by omega
        simp only [hne', ↓reduceDIte, List.getElem_map] at hstep_r
        have hjbT'_lt : (lexRank rt + 1) * bitWidth qT < n ^ D := by
          have : (lexRank rt + 1) * bitWidth qT < tr.length * bitWidth qT :=
            Nat.mul_lt_mul_of_pos_right (by omega) hbqT
          omega
        obtain ⟨jbT', hjbT'_rk⟩ :=
          exists_lexRank_eq (D := D) (n := n) ((lexRank rt + 1) * bitWidth qT) hjbT'_lt
        have hjbT'_bd : lexRank jbT' + bitWidth qT ≤ n ^ D := by
          have : (lexRank rt + 1 + 1) * bitWidth qT ≤ tr.length * bitWidth qT :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at this; omega
        refine ⟨by change lexRank r1 < _; omega, jbT', by rw [hjbT'_rk, hr1_rk, mul_comm],
          tr[lexRank rt + 1]'(by omega), ?_, ?_⟩
        · rw [realize_tupleHasDigitAtL hn qT D _
            (fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (trC i)))))) Sum.inr
            (Sum.elim (Sum.elim env3 r1) jbT')
            (by simpa only [env3, Sum.elim_inl, Sum.elim_inr] using hjbT'_bd)]
          intro b hb; simp only [env3, Sum.elim_inl, Sum.elim_inr, hjbT'_rk, ← htr]
          exact addrCode_testBit_lt (k := qT) (ρ := tr) ⟨lexRank rt + 1, by omega⟩ hb
        · simp only [Equiv.symm_apply_apply, hstep_r, ↓reduceIte, FOMFormula.realize_top]

private theorem realize_connStartFollowFOM {A : Type*} {k m n D M : ℕ} (G : KOrderedGraph k A n)
    (hD : 0 < D) {α : Type} (j : Fin m) (u w : Fin m → α) (trC piC : Fin D → α) (env : α → Fin n)
    {tr : List (Fin (Fintype.card (Fin m × Option (Fin k))))} (htr_pos : 0 < tr.length)
    {π : List (Fin k)}
    (htr : addrCode (Fintype.card (Fin m × Option (Fin k))) tr = lexRank (fun i => env (trC i)))
    (htr_bd : tr.length * bitWidth (Fintype.card (Fin m × Option (Fin k))) < n ^ D)
    (hpi : addrCode k π = lexRank (fun i => env (piC i)))
    (hpi_steps : π.length ≤ M * max 1 (ecMaxLen k n)) :
    (connStartFollowFOM (A := A) k m D M j u w trC piC).Realize (inst := G.toECStructure) env ↔
      G.follow (env (u ((traceStepEquiv k m).symm (tr[0]'htr_pos)).1)) π = some (env (w j)) := by
  let _ := G.toECStructure
  have hn := G.size_pos
  let qT := Fintype.card (Fin m × Option (Fin k))
  change addrCode qT tr = lexRank (fun i => env (trC i)) at htr
  change tr.length * bitWidth qT < n ^ D at htr_bd
  unfold connStartFollowFOM
  simp only [FOMFormula.realize_exs, FOMFormula.realize_and, realize_tupleIsZeroL hn,
    FOMFormula.realize_iOr, Sum.elim_inr]
  constructor
  · rintro ⟨z0, hz0, t0, ht0_dig, hfol⟩
    have hbd0 : lexRank z0 + bitWidth qT ≤ n ^ D := by
      have h1 : 1 * bitWidth qT ≤ tr.length * bitWidth qT := Nat.mul_le_mul_right _ htr_pos
      rw [one_mul] at h1
      change lexRank z0 = 0 at hz0
      omega
    have ht0_eq : t0 = tr[0]'htr_pos := by
      have hbits := (realize_tupleHasDigitAtL hn qT D t0
        (fun i => Sum.inl (trC i)) Sum.inr (Sum.elim env z0)
        (by simpa only [Sum.elim_inl, Sum.elim_inr] using hbd0)).mp ht0_dig
      apply Fin.ext; refine Nat.eq_of_testBit_eq fun b => ?_
      by_cases hb : b < bitWidth qT
      · have h1 := hbits b hb
        simp only [Sum.elim_inl, Sum.elim_inr, hz0, zero_add, ← htr] at h1
        have h2 := addrCode_testBit_lt (k := qT) (ρ := tr) ⟨0, htr_pos⟩ hb
        simp only [zero_mul, zero_add] at h2
        exact h1.symm.trans h2
      · have h1 : t0.val < 2 ^ b :=
          lt_of_lt_of_le (fin_lt_two_pow_bitWidth (k := qT) t0)
            (Nat.pow_le_pow_right (by decide) (by omega))
        have h2 : (tr[0]'htr_pos).val < 2 ^ b :=
          lt_of_lt_of_le (fin_lt_two_pow_bitWidth (k := qT) (tr[0]'htr_pos))
            (Nat.pow_le_pow_right (by decide) (by omega))
        rw [testBit_eq_false_of_lt h1, testBit_eq_false_of_lt h2]
    obtain ⟨π', hπ'_code, hπ'_fol⟩ := realize_ecFollowTupleFOM_sound G hD M
      (Sum.inl (u ((traceStepEquiv k m).symm t0).1)) (Sum.inl (w j))
      (fun i => Sum.inl (piC i)) (Sum.elim env z0) hfol
    simp only [Sum.elim_inl] at hπ'_code hπ'_fol
    have hπ'_eq : π' = π := addrCode_injective k (hπ'_code.trans hpi.symm)
    subst hπ'_eq; subst ht0_eq; exact hπ'_fol
  · intro hfol_goal
    let z0 : Fin D → Fin n := fun _ => ⟨0, hn⟩
    have hz0 : lexRank z0 = 0 := by simp [z0, lexRank_apply]
    have hbd0 : lexRank z0 + bitWidth qT ≤ n ^ D := by
      have h1 : 1 * bitWidth qT ≤ tr.length * bitWidth qT := Nat.mul_le_mul_right _ htr_pos
      rw [one_mul] at h1
      omega
    refine ⟨z0, hz0, tr[0]'htr_pos, ?_, ?_⟩
    · rw [realize_tupleHasDigitAtL hn qT D _ (fun i => Sum.inl (trC i)) Sum.inr (Sum.elim env z0)
        (by simpa only [Sum.elim_inl, Sum.elim_inr] using hbd0)]
      intro b hb; simp only [Sum.elim_inl, Sum.elim_inr, hz0, zero_add, ← htr]
      have h2 := addrCode_testBit_lt (k := qT) (ρ := tr) ⟨0, htr_pos⟩ hb
      simpa only [zero_mul, zero_add] using h2
    · refine realize_ecFollowTupleFOM_complete G hD M
        (Sum.inl (u ((traceStepEquiv k m).symm (tr[0]'htr_pos)).1)) (Sum.inl (w j))
        (fun i => Sum.inl (piC i)) (Sum.elim env z0)
        (by simpa only [Sum.elim_inl, Sum.elim_inr] using hpi) hpi_steps ?_
      simpa only [Sum.elim_inl, Sum.elim_inr] using hfol_goal

/-- **Lemma 3.6 (Relation `R`, `lem:connectors`)**: On any `k`-ordered graph `G` in EC-rep,
for any connector sequence `γs` of length `s ≤ c * log₂ n + d` and `t ≤ s`, `connectorsAtFOM`
holds of `(u, w, code(γs), t)` iff `w` matches the `t`-th connector trace from `u` (when `t = 0`,
`w = u`; when `t > 0`, `G.follow (u tr.1) tr.2 = some (w j)` for every `j`). -/
theorem realize_connectorsAtFOM {A : Type*} {k m n c d : ℕ} (G : KOrderedGraph k A n)
    {α : Type} (u w : Fin m → α) (gCode tLen : Fin (connTupleDim k m c d) → α) (env : α → Fin n)
    {γs : List (Connector k m)} (hs_le : γs.length ≤ c * Nat.log 2 n + d)
    (hg : addrCode (Fintype.card (Connector k m)) (γs.map (connectorEquiv k m)) =
      lexRank (fun i => env (gCode i)))
    (ht_le : lexRank (fun i => env (tLen i)) ≤ γs.length) :
    (connectorsAtFOM (A := A) k m c d u w gCode tLen).Realize (inst := G.toECStructure) env ↔
      ∀ j : Fin m,
        G.follow (env (u (Connector.traceBack (γs.take (lexRank (fun i => env (tLen i)))) j).1))
          (Connector.traceBack (γs.take (lexRank (fun i => env (tLen i)))) j).2 =
          some (env (w j)) := by
  let _ := G.toECStructure
  have hn := G.size_pos
  let D := connTupleDim k m c d
  have hD : 0 < D := connTupleDim_pos k m c d
  set qC := Fintype.card (Connector k m)
  set qT := Fintype.card (Fin m × Option (Fin k))
  set M := ecStepBudget k c d
  set K := maskChunkBudget c d
  let t := lexRank (fun i => env (tLen i))
  set projStep : Fin qT → Option (Fin k) := fun a => ((traceStepEquiv k m).symm a).2
  have hbqT := bitWidth_pos qT
  have hD_k : addrTupleDim k c d ≤ D := le_max_left _ _
  have hD_qC : addrTupleDim qC c d ≤ D := le_trans (le_max_left _ _) (le_max_right _ _)
  have hD_qT : addrTupleDim qT c d ≤ D := le_trans (le_max_right _ _) (le_max_right _ _)
  unfold connectorsAtFOM
  simp only [FOMFormula.realize_or, FOMFormula.realize_and, realize_tupleIsZeroL hn,
    FOMFormula.realize_iAnd, FOMFormula.realize_eq, FOMFormula.realize_not]
  have hL : lexRank (fun i : Fin (connTupleDim k m c d) => env (tLen i)) = t := rfl
  by_cases ht0 : t = 0
  · rw [hL, ht0]
    simp only [true_and, not_true_eq_false, false_and, or_false, List.take_zero,
      Connector.traceBack, KOrderedGraph.follow_nil, Option.some.injEq]
    exact forall_congr' fun j => eq_comm
  · rw [hL]
    simp only [ht0, false_and, not_false_eq_true, true_and, false_or]
    have ht_pos : 0 < t := Nat.pos_of_ne_zero ht0
    have htake_ne : γs.take t ≠ [] := List.length_pos_iff.mp (by rw [List.length_take]; omega)
    have htake_len : (γs.take t).length = t := by rw [List.length_take]; omega
    have hn2 : 2 ≤ n := by
      by_contra h; have h1 : n = 1 := by omega
      subst h1; have : t < 1 ^ D := lexRank_lt _; simp at this; omega
    have hγs_bd : γs.length * bitWidth qC < n ^ D := by
      have h1 := addrCode_lt_pow_dim (k := qC) (n := n) (c := c) (d := d) hn2
        (ρ := γs.map (connectorEquiv k m)) (by simpa using hs_le)
      have hne : γs.map (connectorEquiv k m) ≠ [] := List.length_pos_iff.mp (by simp; omega)
      have h2 := (addrCode_bounds hne).1
      have h3 : γs.length * bitWidth qC < 2 ^ (γs.length * bitWidth qC) := Nat.lt_two_pow_self
      have h4 : n ^ addrTupleDim qC c d ≤ n ^ D := Nat.pow_le_pow_right hn hD_qC
      simp only [List.length_map] at h2
      change 2 ^ (γs.length * bitWidth qC) ≤ addrCode qC (γs.map (connectorEquiv k m)) at h2
      omega
    refine forall_congr' fun j => ?_
    simp only [FOMFormula.realize_exs, FOMFormula.realize_and,
      realize_isValidTupleAddrWithHighL hn, realize_tupleMulConstL hn, Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro ⟨trC, htrC, zC, piC, hpiC, ⟨tr, htr_code, hhtr⟩, hlen_tr, ⟨π, hpi_code, hhpi⟩,
        hproj, hsteps, hstartF⟩
      let env5 := Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim env trC) htrC) zC) piC) hpiC
      have htr_len : tr.length = t :=
        Nat.eq_of_mul_eq_mul_right hbqT (by rw [← hhtr, hlen_tr, mul_comm])
      have htr_bd : tr.length * bitWidth qT < n ^ D := by rw [← hhtr]; exact lexRank_lt _
      have hproj' := (realize_tupleMaskedProjFOM hn hD K projStep
        (fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))))
        (fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (tLen i))))))
        (fun i => Sum.inl (Sum.inl (Sum.inr i))) (fun i => Sum.inl (Sum.inr i)) Sum.inr env5
        (by simpa only [env5, Sum.elim_inl, Sum.elim_inr] using htr_code)
        (by simpa only [env5, Sum.elim_inl, Sum.elim_inr] using htr_len.symm)
        (by rw [htr_len]; exact mask_chunk_bound hn (ht_le.trans hs_le)) htr_bd
        (by simpa only [env5, Sum.elim_inl, Sum.elim_inr] using hpi_code)
        (by simpa only [env5, Sum.elim_inl, Sum.elim_inr] using hhpi)).mp hproj
      have hπ_len : π.length ≤ t := by
        rw [hproj'.2]; exact (List.length_filterMap_le _ _).trans (le_of_eq htr_len)
      have hcons := (realize_connStepFOM G j
        (fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (gCode i))))))
        (fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))))
        (fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (tLen i)))))) env5
        (by simpa only [env5, Sum.elim_inl, Sum.elim_inr] using hg)
        (by simpa only [env5, Sum.elim_inl, Sum.elim_inr] using htr_code)
        (by simpa only [env5, Sum.elim_inl, Sum.elim_inr] using hL)
        htr_len ht_le hγs_bd htr_bd).mp hsteps
      let trL : List (Fin m × Option (Fin k)) := tr.map (traceStepEquiv k m).symm
      obtain ⟨hstart, hfm⟩ := traceBack_unique_of_list (γs.take t) htake_ne j trL
        (by simp [trL, htr_len, htake_len]) hcons
      have hfol := (realize_connStartFollowFOM G hD j
        (fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (u i))))))
        (fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (w i))))))
        (fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))))
        (fun i => Sum.inl (Sum.inr i)) env5 (by omega)
        (by simpa only [env5, Sum.elim_inl, Sum.elim_inr] using htr_code) htr_bd
        (by simpa only [env5, Sum.elim_inl, Sum.elim_inr] using hpi_code)
        (ec_step_bound hn (by omega : π.length ≤ c * Nat.log 2 n + d))).mp hstartF
      simp only [env5, Sum.elim_inl] at hfol
      have hpi_tr : π = (Connector.traceBack (γs.take t) j).2 := by
        rw [hproj'.2, ← hfm, List.filterMap_map]; rfl
      have ht0_start : ((traceStepEquiv k m).symm (tr[0]'(by omega))).1 =
          (Connector.traceBack (γs.take t) j).1 := by simpa [trL] using hstart
      rwa [ht0_start, hpi_tr] at hfol
    · intro hfol_goal
      obtain ⟨trL, htrL_len, htrL_cons, hstart, hfm⟩ := traceBack_exists_list (γs.take t) htake_ne j
      let tr : List (Fin qT) := trL.map (traceStepEquiv k m)
      have htr_len : tr.length = t := by simp [tr, htrL_len, htake_len]
      let π : List (Fin k) := (Connector.traceBack (γs.take t) j).2
      have hπ_eq : π = tr.filterMap projStep := by
        simp only [π, ← hfm, tr, List.filterMap_map]
        congr 1; funext p; simp [projStep]
      have hπ_len : π.length ≤ t := by
        rw [hπ_eq]; exact (List.length_filterMap_le _ _).trans (le_of_eq htr_len)
      have htr_code_lt : addrCode qT tr < n ^ D :=
        lt_of_lt_of_le (addrCode_lt_pow_dim (k := qT) hn2
          (by omega : tr.length ≤ c * Nat.log 2 n + d)) (Nat.pow_le_pow_right hn hD_qT)
      have hπ_code_lt : addrCode k π < n ^ D :=
        lt_of_lt_of_le (addrCode_lt_pow_dim (k := k) hn2
          (by omega : π.length ≤ c * Nat.log 2 n + d)) (Nat.pow_le_pow_right hn hD_k)
      have hhtr_lt : tr.length * bitWidth qT < n ^ D :=
        lt_trans Nat.lt_two_pow_self
          (lt_of_le_of_lt (addrCode_bounds (List.length_pos_iff.mp (by omega))).1 htr_code_lt)
      have hhpi_lt : π.length * bitWidth k < n ^ D := by
        by_cases hπ0 : π = []
        · rw [hπ0, List.length_nil, zero_mul]; exact Nat.pow_pos hn
        · exact lt_trans Nat.lt_two_pow_self
            (lt_of_le_of_lt (addrCode_bounds hπ0).1 hπ_code_lt)
      let zNat : ℕ := ∑ i : Fin t, if (trL[i.val]'(by omega)).2.isSome then 2 ^ i.val else 0
      have hz_lt_pow : zNat < 2 ^ t := by
        have hsum : ∀ (r : ℕ) (f : Fin r → Bool),
            (∑ i : Fin r, if f i then 2 ^ i.val else 0) < 2 ^ r := by
          intro r f; induction r with
          | zero => simp
          | succ r ih =>
              rw [Fin.sum_univ_castSucc, Fin.val_last, pow_succ, mul_two]
              have := ih (fun i => f i.castSucc)
              simp only [Fin.val_castSucc]; split_ifs <;> omega
        exact hsum t (fun i => (trL[i.val]'(by omega)).2.isSome)
      have hz_lt_nD : zNat < n ^ D := by
        have h1 : 2 ^ t ≤ 2 ^ (tr.length * bitWidth qT) :=
          Nat.pow_le_pow_right (by decide) (by rw [htr_len]; exact Nat.le_mul_of_pos_right _ hbqT)
        exact lt_trans (lt_of_lt_of_le hz_lt_pow h1)
          (lt_of_le_of_lt (addrCode_bounds (List.length_pos_iff.mp (by omega))).1 htr_code_lt)
      have hz_testBit : ∀ i : Fin t, zNat.testBit i.val = (trL[i.val]'(by omega)).2.isSome := by
        intro i
        have h1 := testBit_sum_digits (b := 1) (s := t)
          (fun r : Fin t => if (trL[r.val]'(by omega)).2.isSome then 1 else 0)
          (fun r => by split_ifs <;> omega) i 0 (by decide)
        have hsum_eq : (∑ r : Fin t,
          (if (trL[r.val]'(by omega)).2.isSome then 1 else 0) * 2 ^ (r.val * 1)) =
            zNat := Finset.sum_congr rfl fun r _ => by split_ifs <;> simp
        rw [hsum_eq, mul_one, add_zero] at h1
        rw [h1]; cases (trL[i.val]'(by omega)).2.isSome <;> rfl
      obtain ⟨trC, htrC_rk⟩ := exists_lexRank_eq (D := D) (n := n) (addrCode qT tr) htr_code_lt
      obtain ⟨htrC, hhtrC_rk⟩ :=
        exists_lexRank_eq (D := D) (n := n) (tr.length * bitWidth qT) hhtr_lt
      obtain ⟨zC, hzC_rk⟩ := exists_lexRank_eq (D := D) (n := n) zNat hz_lt_nD
      obtain ⟨piC, hpiC_rk⟩ := exists_lexRank_eq (D := D) (n := n) (addrCode k π) hπ_code_lt
      obtain ⟨hpiC, hhpiC_rk⟩ :=
        exists_lexRank_eq (D := D) (n := n) (π.length * bitWidth k) hhpi_lt
      let env5 := Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim env trC) htrC) zC) piC) hpiC
      refine ⟨trC, htrC, zC, piC, hpiC, ⟨tr, htrC_rk.symm, hhtrC_rk⟩,
        by rw [hhtrC_rk, htr_len, mul_comm], ⟨π, hpiC_rk.symm, hhpiC_rk⟩, ?_, ?_, ?_⟩
      · exact (realize_tupleMaskedProjFOM hn hD K projStep
          (fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))))
          (fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (tLen i))))))
          (fun i => Sum.inl (Sum.inl (Sum.inr i))) (fun i => Sum.inl (Sum.inr i)) Sum.inr env5
          (by simpa only [env5, Sum.elim_inl, Sum.elim_inr] using htrC_rk.symm)
          (by simpa only [env5, Sum.elim_inl, Sum.elim_inr] using htr_len.symm)
          (by rw [htr_len]; exact mask_chunk_bound hn (ht_le.trans hs_le)) hhtr_lt
          (by simpa only [env5, Sum.elim_inl, Sum.elim_inr] using hpiC_rk.symm)
          (by simpa only [env5, Sum.elim_inl, Sum.elim_inr] using hhpiC_rk)).mpr ⟨fun i => by
            simp only [env5, Sum.elim_inl, Sum.elim_inr, hzC_rk, tr, List.getElem_map, projStep,
              Equiv.symm_apply_apply]
            exact hz_testBit ⟨i.val, by omega⟩, hπ_eq⟩
      · refine (realize_connStepFOM G j
          (fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (gCode i))))))
          (fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))))
          (fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (tLen i)))))) env5
          (by simpa only [env5, Sum.elim_inl, Sum.elim_inr] using hg)
          (by simpa only [env5, Sum.elim_inl, Sum.elim_inr] using htrC_rk.symm)
          (by simpa only [env5, Sum.elim_inl, Sum.elim_inr] using hL)
          htr_len ht_le hγs_bd hhtr_lt).mpr ?_
        have htr_map : tr.map (traceStepEquiv k m).symm = trL := by
          simp [tr, List.map_map, Function.comp_def]
        simpa only [htr_map] using htrL_cons
      · refine (realize_connStartFollowFOM G hD j
          (fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (u i))))))
          (fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (w i))))))
          (fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))))
          (fun i => Sum.inl (Sum.inr i)) env5 (by omega)
          (by simpa only [env5, Sum.elim_inl, Sum.elim_inr] using htrC_rk.symm) hhtr_lt
          (by simpa only [env5, Sum.elim_inl, Sum.elim_inr] using hpiC_rk.symm)
          (ec_step_bound hn (by omega : π.length ≤ c * Nat.log 2 n + d))).mpr ?_
        simp only [env5, Sum.elim_inl, tr, List.getElem_map, Equiv.symm_apply_apply,
          hstart]
        exact hfol_goal

/-- Pure `IsFO` formula deciding whether a connector sequence `γs` of length `s ≤ c * log₂ n + d`
connects `u` to `v` in `ec(G)` (Lemma 3.6, `lem:connectors`). -/
noncomputable def connectorsExistFOM {A : Type*} {α : Type} (k m c d : ℕ)
    (u v : Fin m → α) (gCode sLen : Fin (connTupleDim k m c d) → α) :
    FOMFormula (ecLanguage k A) α :=
  let D := connTupleDim k m c d
  FOMFormula.alls D (FOMFormula.imp
    (FOMFormula.tupleLe Sum.inr (fun i => .inl (sLen i)))
    (FOMFormula.exs m (FOMFormula.and
      (FOMFormula.imp
        (tupleEqL D (fun i => .inl (.inr i)) (fun i => .inl (.inl (sLen i))))
        (FOMFormula.iAnd fun j : Fin m => FOMFormula.eq (.inr j) (.inl (.inl (v j)))))
      (connectorsAtFOM k m c d (fun j => .inl (.inl (u j))) Sum.inr
        (fun i => .inl (.inl (gCode i))) (fun i => .inl (.inr i))))))

theorem isFO_connectorsExistFOM {A : Type*} {α : Type} (k m c d : ℕ)
    (u v : Fin m → α) (gCode sLen : Fin (connTupleDim k m c d) → α) :
    FOMFormula.IsFO (connectorsExistFOM (A := A) k m c d u v gCode sLen) :=
  FOMFormula.isFO_alls _ _ ⟨FOMFormula.isFO_tupleLe _ _,
    FOMFormula.isFO_exs m _ ⟨⟨isFO_tupleEqL _ _ _,
      FOMFormula.isFO_iAnd _ fun _ => FOMFormula.isFO_eq _ _⟩,
      isFO_connectorsAtFOM k m c d _ _ _ _⟩⟩

/-- **Lemma 3.6 (`lem:connectors`)**: Existence of the (necessarily unique) connector path
`v^{(0)}, …, v^{(s)}` from `u` to `v` along `γ^{(0)} … γ^{(s-1)}` (`s ≤ c * log₂ n + d`) is
pure `IsFO`-definable in `ec(G)`. -/
theorem realize_connectorsExistFOM {A : Type*} {k m n c d : ℕ} (G : KOrderedGraph k A n)
    {α : Type} (u v : Fin m → α) (gCode sLen : Fin (connTupleDim k m c d) → α) (env : α → Fin n)
    {γs : List (Connector k m)} (hs_le : γs.length ≤ c * Nat.log 2 n + d)
    (hg : addrCode (Fintype.card (Connector k m)) (γs.map (connectorEquiv k m)) =
      lexRank (fun i => env (gCode i)))
    (hs : lexRank (fun i => env (sLen i)) = γs.length) :
    (connectorsExistFOM (A := A) k m c d u v gCode sLen).Realize (inst := G.toECStructure) env ↔
      Connector.followList G (fun j => env (u j)) γs = some (fun j => env (v j)) := by
  let _ := G.toECStructure
  rw [Connector.followList_iff_prefix_traces]
  simp only [connectorsExistFOM, FOMFormula.realize_alls, FOMFormula.realize_imp,
    FOMFormula.realize_tupleLe, FOMFormula.realize_exs, FOMFormula.realize_and,
    realize_tupleEqL, FOMFormula.realize_iAnd, FOMFormula.realize_eq,
    Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro hall t ht
    have ht_lt : t < n ^ connTupleDim k m c d := lt_of_le_of_lt (hs ▸ ht) (lexRank_lt _)
    let tt : Fin (connTupleDim k m c d) → Fin n := lexEquiv.symm ⟨t, ht_lt⟩
    have htt : lexRank tt = t := congrArg Fin.val (lexEquiv.apply_symm_apply _)
    obtain ⟨wt, hweq, hwat⟩ := hall tt (by change lexRank tt ≤ _; omega)
    rw [realize_connectorsAtFOM G
      (fun j => Sum.inl (Sum.inl (u j))) Sum.inr
      (fun i => Sum.inl (Sum.inl (gCode i))) (fun i => Sum.inl (Sum.inr i))
      (Sum.elim (Sum.elim env tt) wt) hs_le
      (by simpa only [Sum.elim_inl] using hg)
      (by simp only [Sum.elim_inl, Sum.elim_inr]; change lexRank tt ≤ _; omega)] at hwat
    simp only [Sum.elim_inl, Sum.elim_inr] at hwat
    have htt' : lexRank (fun i => tt i) = t := htt
    rw [htt'] at hwat
    exact ⟨wt, fun heq => funext (hweq (by change lexRank tt = _; omega)), hwat⟩
  · intro hall tt htt
    change lexRank tt ≤ lexRank (fun i => env (sLen i)) at htt
    have ht_le : lexRank tt ≤ γs.length := by omega
    obtain ⟨wt, hweq, htr⟩ := hall (lexRank tt) ht_le
    refine ⟨wt, fun heq j => congrFun (hweq (by
      change lexRank tt = lexRank (fun i => env (sLen i)) at heq; omega)) j, ?_⟩
    rw [realize_connectorsAtFOM G
      (fun j => Sum.inl (Sum.inl (u j))) Sum.inr
      (fun i => Sum.inl (Sum.inl (gCode i))) (fun i => Sum.inl (Sum.inr i))
      (Sum.elim (Sum.elim env tt) wt) hs_le
      (by simpa only [Sum.elim_inl] using hg)
      (by simp only [Sum.elim_inl, Sum.elim_inr]; change lexRank tt ≤ _; exact ht_le)]
    simp only [Sum.elim_inl, Sum.elim_inr]
    exact htr

end Connectors

end Papers.arxiv_1704_08705
