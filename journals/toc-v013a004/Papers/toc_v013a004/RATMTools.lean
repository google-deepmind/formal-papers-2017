module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cody D. Murray and R. Ryan Williams, "On the
   (Non) NP-Hardness of Computing Circuit Complexity", toc-v013a004, DOI:
   https://doi.org/10.4086/toc.2017.v013a004. Original paper copyright (c) the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.toc_v013a004.Defs
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Composable Random-Access Turing Machine Subroutines

This module provides a compositional library of subroutines (`RATMSub`), tape-word conventions
(`tapeOfList`), sequential composition (`bind`), option/Boolean branching, loops (`loop`), basic
binary tape and address operations, doubling search, and oracle interception (`intercept`) for
the `RATM` model defined in `Papers.«toc-v013a004».Defs`.

## Main definitions

* `Papers.«toc-v013a004».RATMSub`: a `k`-tape `RATM` subroutine returning a value in `Ret`.
* `Papers.«toc-v013a004».RATMSub.Computes`: operational specification with an explicit step budget.
* `Papers.«toc-v013a004».RATMSub.bind`, `Papers.«toc-v013a004».RATMSub.branchOpt`,
  `Papers.«toc-v013a004».RATMSub.branchBool`, `Papers.«toc-v013a004».RATMSub.loop`,
  `Papers.«toc-v013a004».RATM.intercept`: compositional combinators preserving finite state
  spaces and exact time bounds.
* `Papers.«toc-v013a004».tapeOfList`: standard representation of a bitstring starting at cell `0`.
* `Papers.«toc-v013a004».doublingSearchSub`: `O(log n)`-time doubling search for
  `Nat.log 2 (n - 1)`.
-/

public section

namespace Papers.toc_v013a004

private theorem tape_write_self {k : ℕ} (tapes : Fin k → ℤ → Option Bool) (heads : Fin k → ℤ) :
    (fun i z => if z = heads i then tapes i (heads i) else tapes i z) = tapes := by
  funext i z
  split_ifs with hz
  · rw [hz]
  · rfl

private theorem cfg_mk_eq {k : ℕ} {S : Type} {s₁ s₂ : S}
    {t₁ t₂ : Fin k → ℤ → Option Bool} {h₁ h₂ : Fin k → ℤ} {a₁ a₂ : List Bool}
    (hs : s₁ = s₂) (ht : t₁ = t₂) (hh : h₁ = h₂) (ha : a₁ = a₂) :
    (⟨s₁, t₁, h₁, a₁⟩ : RATM.Cfg k S) = ⟨s₂, t₂, h₂, a₂⟩ := by
  subst hs; subst ht; subst hh; subst ha; rfl

/-! ### Composable `RATM` subroutines -/

/-- A `k`-tape `RATM` subroutine with control states `State` and return type `Ret`. -/
structure RATMSub (k : ℕ) (State : Type) (Ret : Type) where
  /-- Initial state of the subroutine. -/
  start : State
  /-- Termination predicate (`some r` means halted with return value `r`). -/
  done : State → Option Ret
  /-- Whether state `q` queries the random-access input oracle at `addrVal addr`. -/
  wantsQuery : State → Bool
  /-- Deterministic one-step transition function. -/
  trans : State → (Fin k → Option Bool) → Option Bool → Option Bool →
    State × (Fin k → Option Bool) × (Fin k → TapeDir) × AddrOp

/-- Convert a subroutine returning `LocalOut` directly into an `RATM`. -/
@[expose] def RATMSub.toRATM {k : ℕ} {State : Type} (M : RATMSub k State LocalOut) :
    RATM k State where
  start := M.start
  halt := M.done
  wantsQuery := M.wantsQuery
  trans := M.trans

/-- One deterministic step of a subroutine `M`. Halted configurations remain fixed. -/
@[expose] def RATMSub.step {k : ℕ} {State Ret : Type} (M : RATMSub k State Ret)
    (inp : ℕ → Option Bool) (cfg : RATM.Cfg k State) : RATM.Cfg k State :=
  match M.done cfg.state with
  | some _ => cfg
  | none =>
    let syms : Fin k → Option Bool := fun j => cfg.tapes j (cfg.heads j)
    let qbit : Option Bool := if M.wantsQuery cfg.state then inp (addrVal cfg.addr) else none
    let (q', writes, moves, aop) := M.trans cfg.state syms cfg.addr.head? qbit
    { state := q'
      tapes := fun j z => if z = cfg.heads j then writes j else cfg.tapes j z
      heads := fun j => moveHead (cfg.heads j) (moves j)
      addr := applyAddrOp aop cfg.addr }

/-- Execute `t` steps of subroutine `M` starting from `cfg`. -/
@[expose] def RATMSub.runFrom {k : ℕ} {State Ret : Type} (M : RATMSub k State Ret)
    (inp : ℕ → Option Bool) : ℕ → RATM.Cfg k State → RATM.Cfg k State
  | 0, cfg => cfg
  | t + 1, cfg => M.runFrom inp t (M.step inp cfg)

theorem RATMSub.step_of_done {k : ℕ} {State Ret : Type} (M : RATMSub k State Ret)
    (inp : ℕ → Option Bool) {cfg : RATM.Cfg k State} {r : Ret}
    (h : M.done cfg.state = some r) : M.step inp cfg = cfg := by simp [RATMSub.step, h]

theorem RATMSub.step_of_not_done {k : ℕ} {State Ret : Type} (M : RATMSub k State Ret)
    (inp : ℕ → Option Bool) {cfg : RATM.Cfg k State} (h : M.done cfg.state = none) :
    M.step inp cfg =
      let (q', writes, moves, aop) := M.trans cfg.state (fun j => cfg.tapes j (cfg.heads j))
        cfg.addr.head? (if M.wantsQuery cfg.state then inp (addrVal cfg.addr) else none)
      { state := q', tapes := fun j z => if z = cfg.heads j then writes j else cfg.tapes j z
        heads := fun j => moveHead (cfg.heads j) (moves j), addr := applyAddrOp aop cfg.addr } := by
  simp [RATMSub.step, h]

theorem RATMSub.toRATM_step {k : ℕ} {State : Type} (M : RATMSub k State LocalOut)
    (inp : ℕ → Option Bool) (cfg : RATM.Cfg k State) :
    M.toRATM.step inp cfg = M.step inp cfg := by
  cases hd : M.done cfg.state with
  | some o => rw [M.toRATM.step_of_halt _ hd, M.step_of_done _ hd]
  | none => rw [M.toRATM.step_of_not_halt _ hd, M.step_of_not_done _ hd]; rfl

theorem RATMSub.toRATM_runFrom {k : ℕ} {State : Type} (M : RATMSub k State LocalOut)
    (inp : ℕ → Option Bool) (t : ℕ) (cfg : RATM.Cfg k State) :
    M.toRATM.runFrom inp t cfg = M.runFrom inp t cfg := by
  induction t generalizing cfg with
  | zero => rfl
  | succ m ih =>
    rw [RATM.runFrom_succ, RATMSub.runFrom, M.toRATM_step]
    exact ih (M.step inp cfg)

theorem RATMSub.runFrom_of_done {k : ℕ} {State Ret : Type} (M : RATMSub k State Ret)
    (inp : ℕ → Option Bool) {cfg : RATM.Cfg k State} {r : Ret}
    (h : M.done cfg.state = some r) (t : ℕ) : M.runFrom inp t cfg = cfg := by
  induction t with
  | zero => rfl
  | succ m ih => rw [RATMSub.runFrom, M.step_of_done inp h, ih]

theorem RATMSub.runFrom_add {k : ℕ} {State Ret : Type} (M : RATMSub k State Ret)
    (inp : ℕ → Option Bool) (t₁ t₂ : ℕ) (cfg : RATM.Cfg k State) :
    M.runFrom inp (t₁ + t₂) cfg = M.runFrom inp t₂ (M.runFrom inp t₁ cfg) := by
  induction t₁ generalizing cfg with
  | zero => simp [RATMSub.runFrom]
  | succ m ih => simp [Nat.succ_add, RATMSub.runFrom, ih]

/-- Specification that `M`, started from `(tapes₀, heads₀, addr₀)` on oracle `inp`, terminates
within `t` steps returning `ret` and leaving `(tapes₁, heads₁, addr₁)`. -/
@[expose] def RATMSub.Computes {k : ℕ} {State Ret : Type} (M : RATMSub k State Ret)
    (inp : ℕ → Option Bool)
    (tapes₀ : Fin k → ℤ → Option Bool) (heads₀ : Fin k → ℤ) (addr₀ : List Bool)
    (t : ℕ) (ret : Ret)
    (tapes₁ : Fin k → ℤ → Option Bool) (heads₁ : Fin k → ℤ) (addr₁ : List Bool) : Prop :=
  let cfg₁ := M.runFrom inp t ⟨M.start, tapes₀, heads₀, addr₀⟩
  M.done cfg₁.state = some ret ∧
    cfg₁.tapes = tapes₁ ∧ cfg₁.heads = heads₁ ∧ cfg₁.addr = addr₁

theorem RATMSub.Computes.mono {k : ℕ} {State Ret : Type} {M : RATMSub k State Ret}
    {inp : ℕ → Option Bool} {tapes₀ tapes₁ : Fin k → ℤ → Option Bool}
    {heads₀ heads₁ : Fin k → ℤ} {addr₀ addr₁ : List Bool} {t t' : ℕ} {ret : Ret}
    (h : M.Computes inp tapes₀ heads₀ addr₀ t ret tapes₁ heads₁ addr₁) (hle : t ≤ t') :
    M.Computes inp tapes₀ heads₀ addr₀ t' ret tapes₁ heads₁ addr₁ := by
  rcases h with ⟨hd, ht, hh, ha⟩
  have heq : M.runFrom inp t' ⟨M.start, tapes₀, heads₀, addr₀⟩ =
      M.runFrom inp t ⟨M.start, tapes₀, heads₀, addr₀⟩ := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [M.runFrom_add, M.runFrom_of_done inp hd d]
  exact ⟨heq ▸ hd, heq ▸ ht, heq ▸ hh, heq ▸ ha⟩

/-- Return `r` immediately in `0` steps without changing tapes, heads, or address. -/
@[expose] def RATMSub.pure {k : ℕ} {Ret : Type} (r : Ret) : RATMSub k Unit Ret where
  start := ()
  done _ := some r
  wantsQuery _ := false
  trans _ syms _ _ := ((), syms, fun _ => .stay, .hold)

theorem RATMSub.computes_pure {k : ℕ} {Ret : Type} (r : Ret) (inp : ℕ → Option Bool)
    (tapes : Fin k → ℤ → Option Bool) (heads : Fin k → ℤ) (addr : List Bool) :
    (RATMSub.pure (k := k) r).Computes inp tapes heads addr 0 r tapes heads addr := by
  simp [RATMSub.Computes, RATMSub.runFrom, RATMSub.pure]

/-- Transform the return value of a subroutine in `0` extra steps. -/
@[expose] def RATMSub.mapRet {k : ℕ} {State Ret₁ Ret₂ : Type}
    (f : Ret₁ → Ret₂) (M : RATMSub k State Ret₁) : RATMSub k State Ret₂ where
  start := M.start
  done q := (M.done q).map f
  wantsQuery := M.wantsQuery
  trans := M.trans

theorem RATMSub.mapRet_runFrom {k : ℕ} {State Ret₁ Ret₂ : Type}
    (f : Ret₁ → Ret₂) (M : RATMSub k State Ret₁) (inp : ℕ → Option Bool)
    (t : ℕ) (cfg : RATM.Cfg k State) :
    (M.mapRet f).runFrom inp t cfg = M.runFrom inp t cfg := by
  induction t generalizing cfg with
  | zero => rfl
  | succ m ih =>
    have hstep : (M.mapRet f).step inp cfg = M.step inp cfg := by
      unfold RATMSub.step RATMSub.mapRet
      cases hd : M.done cfg.state <;> simp [hd]
    rw [RATMSub.runFrom, hstep, RATMSub.runFrom]
    exact ih (M.step inp cfg)

theorem RATMSub.Computes.mapRet {k : ℕ} {State Ret₁ Ret₂ : Type}
    {M : RATMSub k State Ret₁} {inp : ℕ → Option Bool}
    {tapes₀ tapes₁ : Fin k → ℤ → Option Bool} {heads₀ heads₁ : Fin k → ℤ}
    {addr₀ addr₁ : List Bool} {t : ℕ} {ret : Ret₁}
    (f : Ret₁ → Ret₂)
    (h : M.Computes inp tapes₀ heads₀ addr₀ t ret tapes₁ heads₁ addr₁) :
    (M.mapRet f).Computes inp tapes₀ heads₀ addr₀ t (f ret) tapes₁ heads₁ addr₁ := by
  rcases h with ⟨hd, ht, hh, ha⟩
  unfold RATMSub.Computes
  dsimp only
  have hrun : (M.mapRet f).runFrom inp t ⟨(M.mapRet f).start, tapes₀, heads₀, addr₀⟩ =
      M.runFrom inp t ⟨M.start, tapes₀, heads₀, addr₀⟩ :=
    RATMSub.mapRet_runFrom f M inp t ⟨M.start, tapes₀, heads₀, addr₀⟩
  rw [hrun]
  exact ⟨by simp [RATMSub.mapRet, hd], ht, hh, ha⟩

/-- Execute one atomic `RATM` step and return the resulting value in `Ret`. -/
@[expose] def RATMSub.oneStep {k : ℕ} {Ret : Type} (q : Bool)
    (act : (Fin k → Option Bool) → Option Bool → Option Bool →
      Ret × (Fin k → Option Bool) × (Fin k → TapeDir) × AddrOp) :
    RATMSub k (Option Ret) Ret where
  start := none
  done := id
  wantsQuery s := s.isNone && q
  trans s syms ah qb :=
    match s with
    | some r => (some r, syms, fun _ => .stay, .hold)
    | none =>
      let (r, w, m, a) := act syms ah qb
      (some r, w, m, a)

theorem RATMSub.computes_oneStep {k : ℕ} {Ret : Type} (q : Bool)
    (act : (Fin k → Option Bool) → Option Bool → Option Bool →
      Ret × (Fin k → Option Bool) × (Fin k → TapeDir) × AddrOp)
    (inp : ℕ → Option Bool) (tapes : Fin k → ℤ → Option Bool) (heads : Fin k → ℤ)
    (addr : List Bool) :
    let syms : Fin k → Option Bool := fun j => tapes j (heads j)
    let qbit : Option Bool := if q then inp (addrVal addr) else none
    let res := act syms addr.head? qbit
    (RATMSub.oneStep q act).Computes inp tapes heads addr 1 res.1
      (fun j z => if z = heads j then res.2.1 j else tapes j z)
      (fun j => moveHead (heads j) (res.2.2.1 j))
      (applyAddrOp res.2.2.2 addr) := by
  simp [RATMSub.Computes, RATMSub.runFrom, RATMSub.step, RATMSub.oneStep]

/-- Sequential composition of `RATMSub` subroutines with a uniform continuation state type
(`1` transition step between `M₁` halting and `M₂` starting). -/
@[expose] def RATMSub.bind {k : ℕ} {S₁ S₂ R₁ R₂ : Type}
    (M₁ : RATMSub k S₁ R₁) (M₂ : R₁ → RATMSub k S₂ R₂) :
    RATMSub k (S₁ ⊕ (R₁ × S₂)) R₂ where
  start := .inl M₁.start
  done
    | .inl _ => none
    | .inr (r, s₂) => (M₂ r).done s₂
  wantsQuery
    | .inl s₁ => if (M₁.done s₁).isSome then false else M₁.wantsQuery s₁
    | .inr (r, s₂) => (M₂ r).wantsQuery s₂
  trans
    | .inl s₁, syms, ah, qb =>
      match M₁.done s₁ with
      | some r => (.inr (r, (M₂ r).start), syms, fun _ => .stay, .hold)
      | none =>
        let (s₁', w, m, a) := M₁.trans s₁ syms ah qb
        (.inl s₁', w, m, a)
    | .inr (r, s₂), syms, ah, qb =>
      let (s₂', w, m, a) := (M₂ r).trans s₂ syms ah qb
      (.inr (r, s₂'), w, m, a)

private theorem RATMSub.bind_runFrom_inr {k : ℕ} {S₁ S₂ R₁ R₂ : Type}
    (M₁ : RATMSub k S₁ R₁) (M₂ : R₁ → RATMSub k S₂ R₂)
    (inp : ℕ → Option Bool) (r : R₁) (t : ℕ) (cfg : RATM.Cfg k S₂) :
    (M₁.bind M₂).runFrom inp t ⟨.inr (r, cfg.state), cfg.tapes, cfg.heads, cfg.addr⟩ =
      let cfg' := (M₂ r).runFrom inp t cfg
      ⟨.inr (r, cfg'.state), cfg'.tapes, cfg'.heads, cfg'.addr⟩ := by
  induction t generalizing cfg with
  | zero => rfl
  | succ m ih =>
    have hstep : (M₁.bind M₂).step inp ⟨.inr (r, cfg.state), cfg.tapes, cfg.heads, cfg.addr⟩ =
        let cfg' := (M₂ r).step inp cfg
        ⟨.inr (r, cfg'.state), cfg'.tapes, cfg'.heads, cfg'.addr⟩ := by
      cases hd : (M₂ r).done cfg.state <;> simp [RATMSub.step, RATMSub.bind, hd]
    rw [RATMSub.runFrom, hstep, RATMSub.runFrom]
    exact ih ((M₂ r).step inp cfg)

private theorem RATMSub.bind_runFrom_inl_of_not_done {k : ℕ} {S₁ S₂ R₁ R₂ : Type}
    (M₁ : RATMSub k S₁ R₁) (M₂ : R₁ → RATMSub k S₂ R₂)
    (inp : ℕ → Option Bool) (t : ℕ) (cfg : RATM.Cfg k S₁)
    (hnd : ∀ j < t, M₁.done (M₁.runFrom inp j cfg).state = none) :
    (M₁.bind M₂).runFrom inp t ⟨.inl cfg.state, cfg.tapes, cfg.heads, cfg.addr⟩ =
      let cfg' := M₁.runFrom inp t cfg
      ⟨.inl cfg'.state, cfg'.tapes, cfg'.heads, cfg'.addr⟩ := by
  induction t generalizing cfg with
  | zero => rfl
  | succ m ih =>
    have h0 : M₁.done cfg.state = none := hnd 0 (Nat.zero_lt_succ m)
    have hstep : (M₁.bind M₂).step inp ⟨.inl cfg.state, cfg.tapes, cfg.heads, cfg.addr⟩ =
        let cfg' := M₁.step inp cfg
        ⟨.inl cfg'.state, cfg'.tapes, cfg'.heads, cfg'.addr⟩ := by
      simp [RATMSub.step, RATMSub.bind, h0]
    rw [RATMSub.runFrom, hstep, RATMSub.runFrom]
    exact ih (M₁.step inp cfg) fun j hj => by
      have := hnd (j + 1) (Nat.succ_lt_succ hj)
      simpa [RATMSub.runFrom] using this

theorem RATMSub.Computes.bind {k : ℕ} {S₁ S₂ R₁ R₂ : Type}
    {M₁ : RATMSub k S₁ R₁} {M₂ : R₁ → RATMSub k S₂ R₂}
    {inp : ℕ → Option Bool}
    {tapes₀ tapes₁ tapes₂ : Fin k → ℤ → Option Bool}
    {heads₀ heads₁ heads₂ : Fin k → ℤ} {addr₀ addr₁ addr₂ : List Bool}
    {t₁ t₂ : ℕ} {r₁ : R₁} {r₂ : R₂}
    (h₁ : M₁.Computes inp tapes₀ heads₀ addr₀ t₁ r₁ tapes₁ heads₁ addr₁)
    (h₂ : (M₂ r₁).Computes inp tapes₁ heads₁ addr₁ t₂ r₂ tapes₂ heads₂ addr₂) :
    (M₁.bind M₂).Computes inp tapes₀ heads₀ addr₀ (t₁ + 1 + t₂) r₂ tapes₂ heads₂ addr₂ := by
  classical
  let cfg₀ : RATM.Cfg k S₁ := ⟨M₁.start, tapes₀, heads₀, addr₀⟩
  have hex : ∃ t, (M₁.done (M₁.runFrom inp t cfg₀).state).isSome = true :=
    ⟨t₁, by simp [cfg₀, h₁.1]⟩
  let tstar := Nat.find hex
  have htstar_le : tstar ≤ t₁ := Nat.find_min' hex (by simp [cfg₀, h₁.1])
  have hnd : ∀ j < tstar, M₁.done (M₁.runFrom inp j cfg₀).state = none := by
    intro j hj
    have hnot := Nat.find_min hex hj
    cases hd : M₁.done (M₁.runFrom inp j cfg₀).state with
    | none => rfl
    | some _ => simp [hd] at hnot
  obtain ⟨r₁', hr₁'⟩ := Option.isSome_iff_exists.1 (Nat.find_spec hex)
  have hcfg_eq : M₁.runFrom inp t₁ cfg₀ = M₁.runFrom inp tstar cfg₀ := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le htstar_le
    rw [hd, M₁.runFrom_add, M₁.runFrom_of_done inp hr₁' d]
  have hr_eq : r₁' = r₁ := by
    have h1 := h₁.1
    rw [show M₁.runFrom inp t₁ cfg₀ = M₁.runFrom inp tstar cfg₀ from hcfg_eq, hr₁'] at h1
    exact Option.some.inj h1
  subst hr_eq
  have hphase1 := RATMSub.bind_runFrom_inl_of_not_done M₁ M₂ inp tstar cfg₀ hnd
  have ht1 : (M₁.runFrom inp tstar cfg₀).tapes = tapes₁ := by rw [← hcfg_eq]; exact h₁.2.1
  have hh1 : (M₁.runFrom inp tstar cfg₀).heads = heads₁ := by rw [← hcfg_eq]; exact h₁.2.2.1
  have ha1 : (M₁.runFrom inp tstar cfg₀).addr = addr₁ := by rw [← hcfg_eq]; exact h₁.2.2.2
  have hr₁'' : M₁.done (M₁.runFrom inp tstar cfg₀).state = some r₁' := hr₁'
  have hbridge : (M₁.bind M₂).step inp
      ⟨.inl (M₁.runFrom inp tstar cfg₀).state, (M₁.runFrom inp tstar cfg₀).tapes,
       (M₁.runFrom inp tstar cfg₀).heads, (M₁.runFrom inp tstar cfg₀).addr⟩ =
      ⟨.inr (r₁', (M₂ r₁').start), tapes₁, heads₁, addr₁⟩ := by
    rw [ht1, hh1, ha1]
    unfold RATMSub.step RATMSub.bind
    simp only [hr₁'', moveHead_stay, applyAddrOp_hold, tape_write_self]
  have hcomp_tstar : (M₁.bind M₂).Computes inp tapes₀ heads₀ addr₀ (tstar + 1 + t₂) r₂
      tapes₂ heads₂ addr₂ := by
    unfold RATMSub.Computes
    dsimp only
    rw [RATMSub.runFrom_add, RATMSub.runFrom_add]
    have hst : (M₁.bind M₂).runFrom inp tstar
        ⟨(M₁.bind M₂).start, tapes₀, heads₀, addr₀⟩ =
        ⟨.inl (M₁.runFrom inp tstar cfg₀).state, (M₁.runFrom inp tstar cfg₀).tapes,
         (M₁.runFrom inp tstar cfg₀).heads, (M₁.runFrom inp tstar cfg₀).addr⟩ := hphase1
    rw [hst]
    simp only [RATMSub.runFrom, hbridge]
    have hrun2 := RATMSub.bind_runFrom_inr M₁ M₂ inp r₁' t₂ ⟨(M₂ r₁').start, tapes₁, heads₁, addr₁⟩
    rw [hrun2]
    exact ⟨h₂.1, h₂.2.1, h₂.2.2.1, h₂.2.2.2⟩
  exact hcomp_tstar.mono (by omega)

/-- Lift a subroutine's state space along a tag injection (`0` extra steps). -/
@[expose] def RATMSub.liftLeft {k : ℕ} {S₁ S₂ R : Type} (M : RATMSub k S₁ R) :
    RATMSub k (S₁ ⊕ S₂) R where
  start := .inl M.start
  done
    | .inl s => M.done s
    | .inr _ => none
  wantsQuery
    | .inl s => M.wantsQuery s
    | .inr _ => false
  trans
    | .inl s, syms, ah, qb =>
      let (s', w, m, a) := M.trans s syms ah qb
      (.inl s', w, m, a)
    | .inr s, syms, _, _ => (.inr s, syms, fun _ => .stay, .hold)

/-- Lift a subroutine's state space into the right summand (`0` extra steps). -/
@[expose] def RATMSub.liftRight {k : ℕ} {S₁ S₂ R : Type} (M : RATMSub k S₂ R) :
    RATMSub k (S₁ ⊕ S₂) R where
  start := .inr M.start
  done
    | .inl _ => none
    | .inr s => M.done s
  wantsQuery
    | .inl _ => false
    | .inr s => M.wantsQuery s
  trans
    | .inl s, syms, _, _ => (.inl s, syms, fun _ => .stay, .hold)
    | .inr s, syms, ah, qb =>
      let (s', w, m, a) := M.trans s syms ah qb
      (.inr s', w, m, a)

private theorem RATMSub.liftLeft_runFrom {k : ℕ} {S₁ S₂ R : Type} (M : RATMSub k S₁ R)
    (inp : ℕ → Option Bool) (t : ℕ) (cfg : RATM.Cfg k S₁) :
    (M.liftLeft (S₂ := S₂)).runFrom inp t ⟨.inl cfg.state, cfg.tapes, cfg.heads, cfg.addr⟩ =
      let cfg' := M.runFrom inp t cfg
      ⟨.inl cfg'.state, cfg'.tapes, cfg'.heads, cfg'.addr⟩ := by
  induction t generalizing cfg with
  | zero => rfl
  | succ m ih =>
    have hstep : (M.liftLeft (S₂ := S₂)).step inp
        ⟨.inl cfg.state, cfg.tapes, cfg.heads, cfg.addr⟩ =
        let cfg' := M.step inp cfg
        ⟨.inl cfg'.state, cfg'.tapes, cfg'.heads, cfg'.addr⟩ := by
      cases hd : M.done cfg.state <;> simp [RATMSub.step, RATMSub.liftLeft, hd]
    rw [RATMSub.runFrom, hstep, RATMSub.runFrom]
    exact ih (M.step inp cfg)

private theorem RATMSub.liftRight_runFrom {k : ℕ} {S₁ S₂ R : Type} (M : RATMSub k S₂ R)
    (inp : ℕ → Option Bool) (t : ℕ) (cfg : RATM.Cfg k S₂) :
    (M.liftRight (S₁ := S₁)).runFrom inp t ⟨.inr cfg.state, cfg.tapes, cfg.heads, cfg.addr⟩ =
      let cfg' := M.runFrom inp t cfg
      ⟨.inr cfg'.state, cfg'.tapes, cfg'.heads, cfg'.addr⟩ := by
  induction t generalizing cfg with
  | zero => rfl
  | succ m ih =>
    have hstep : (M.liftRight (S₁ := S₁)).step inp
        ⟨.inr cfg.state, cfg.tapes, cfg.heads, cfg.addr⟩ =
        let cfg' := M.step inp cfg
        ⟨.inr cfg'.state, cfg'.tapes, cfg'.heads, cfg'.addr⟩ := by
      cases hd : M.done cfg.state <;> simp [RATMSub.step, RATMSub.liftRight, hd]
    rw [RATMSub.runFrom, hstep, RATMSub.runFrom]
    exact ih (M.step inp cfg)

theorem RATMSub.Computes.liftLeft {k : ℕ} {S₁ S₂ R : Type} {M : RATMSub k S₁ R}
    {inp : ℕ → Option Bool} {tapes₀ tapes₁ : Fin k → ℤ → Option Bool}
    {heads₀ heads₁ : Fin k → ℤ} {addr₀ addr₁ : List Bool} {t : ℕ} {ret : R}
    (h : M.Computes inp tapes₀ heads₀ addr₀ t ret tapes₁ heads₁ addr₁) :
    (M.liftLeft (S₂ := S₂)).Computes inp tapes₀ heads₀ addr₀ t ret tapes₁ heads₁ addr₁ := by
  unfold RATMSub.Computes
  dsimp only
  have hrun : (M.liftLeft (S₂ := S₂)).runFrom inp t
      ⟨(M.liftLeft (S₂ := S₂)).start, tapes₀, heads₀, addr₀⟩ =
      let cfg' := M.runFrom inp t ⟨M.start, tapes₀, heads₀, addr₀⟩
      ⟨.inl cfg'.state, cfg'.tapes, cfg'.heads, cfg'.addr⟩ :=
    RATMSub.liftLeft_runFrom (S₂ := S₂) M inp t ⟨M.start, tapes₀, heads₀, addr₀⟩
  rw [hrun]
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

theorem RATMSub.Computes.liftRight {k : ℕ} {S₁ S₂ R : Type} {M : RATMSub k S₂ R}
    {inp : ℕ → Option Bool} {tapes₀ tapes₁ : Fin k → ℤ → Option Bool}
    {heads₀ heads₁ : Fin k → ℤ} {addr₀ addr₁ : List Bool} {t : ℕ} {ret : R}
    (h : M.Computes inp tapes₀ heads₀ addr₀ t ret tapes₁ heads₁ addr₁) :
    (M.liftRight (S₁ := S₁)).Computes inp tapes₀ heads₀ addr₀ t ret tapes₁ heads₁ addr₁ := by
  unfold RATMSub.Computes
  dsimp only
  have hrun : (M.liftRight (S₁ := S₁)).runFrom inp t
      ⟨(M.liftRight (S₁ := S₁)).start, tapes₀, heads₀, addr₀⟩ =
      let cfg' := M.runFrom inp t ⟨M.start, tapes₀, heads₀, addr₀⟩
      ⟨.inr cfg'.state, cfg'.tapes, cfg'.heads, cfg'.addr⟩ :=
    RATMSub.liftRight_runFrom (S₁ := S₁) M inp t ⟨M.start, tapes₀, heads₀, addr₀⟩
  rw [hrun]
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

/-- Branch on an `Option A`-valued subroutine with heterogeneous branch state types `S_n`, `S_s`. -/
@[expose] def RATMSub.branchOpt {k : ℕ} {S₁ S_n S_s A R : Type}
    (M₁ : RATMSub k S₁ (Option A)) (M_none : RATMSub k S_n R) (M_some : A → RATMSub k S_s R) :
    RATMSub k (S₁ ⊕ (Option A × (S_n ⊕ S_s))) R :=
  M₁.bind fun o =>
    match o with
    | none => M_none.liftLeft
    | some a => (M_some a).liftRight

/-- Branch on a `Bool`-valued subroutine with heterogeneous branch state types `S_t`, `S_f`. -/
@[expose] def RATMSub.branchBool {k : ℕ} {S₁ S_t S_f R : Type}
    (M₁ : RATMSub k S₁ Bool) (M_t : RATMSub k S_t R) (M_f : RATMSub k S_f R) :
    RATMSub k (S₁ ⊕ (Bool × (S_t ⊕ S_f))) R :=
  M₁.bind fun b =>
    if b then M_t.liftLeft else M_f.liftRight

theorem RATMSub.Computes.branchOpt_none {k : ℕ} {S₁ S_n S_s A R : Type}
    {M₁ : RATMSub k S₁ (Option A)} {M_none : RATMSub k S_n R} {M_some : A → RATMSub k S_s R}
    {inp : ℕ → Option Bool} {tapes₀ tapes₁ tapes₂ : Fin k → ℤ → Option Bool}
    {heads₀ heads₁ heads₂ : Fin k → ℤ} {addr₀ addr₁ addr₂ : List Bool}
    {t₁ t₂ : ℕ} {r : R}
    (h₁ : M₁.Computes inp tapes₀ heads₀ addr₀ t₁ none tapes₁ heads₁ addr₁)
    (h₂ : M_none.Computes inp tapes₁ heads₁ addr₁ t₂ r tapes₂ heads₂ addr₂) :
    (M₁.branchOpt M_none M_some).Computes inp tapes₀ heads₀ addr₀ (t₁ + 1 + t₂) r
      tapes₂ heads₂ addr₂ :=
  h₁.bind h₂.liftLeft

theorem RATMSub.Computes.branchOpt_some {k : ℕ} {S₁ S_n S_s A R : Type}
    {M₁ : RATMSub k S₁ (Option A)} {M_none : RATMSub k S_n R} {M_some : A → RATMSub k S_s R}
    {inp : ℕ → Option Bool} {tapes₀ tapes₁ tapes₂ : Fin k → ℤ → Option Bool}
    {heads₀ heads₁ heads₂ : Fin k → ℤ} {addr₀ addr₁ addr₂ : List Bool}
    {t₁ t₂ : ℕ} {a : A} {r : R}
    (h₁ : M₁.Computes inp tapes₀ heads₀ addr₀ t₁ (some a) tapes₁ heads₁ addr₁)
    (h₂ : (M_some a).Computes inp tapes₁ heads₁ addr₁ t₂ r tapes₂ heads₂ addr₂) :
    (M₁.branchOpt M_none M_some).Computes inp tapes₀ heads₀ addr₀ (t₁ + 1 + t₂) r
      tapes₂ heads₂ addr₂ :=
  h₁.bind h₂.liftRight

theorem RATMSub.Computes.branchBool_true {k : ℕ} {S₁ S_t S_f R : Type}
    {M₁ : RATMSub k S₁ Bool} {M_t : RATMSub k S_t R} {M_f : RATMSub k S_f R}
    {inp : ℕ → Option Bool} {tapes₀ tapes₁ tapes₂ : Fin k → ℤ → Option Bool}
    {heads₀ heads₁ heads₂ : Fin k → ℤ} {addr₀ addr₁ addr₂ : List Bool}
    {t₁ t₂ : ℕ} {r : R}
    (h₁ : M₁.Computes inp tapes₀ heads₀ addr₀ t₁ true tapes₁ heads₁ addr₁)
    (h₂ : M_t.Computes inp tapes₁ heads₁ addr₁ t₂ r tapes₂ heads₂ addr₂) :
    (M₁.branchBool M_t M_f).Computes inp tapes₀ heads₀ addr₀ (t₁ + 1 + t₂) r
      tapes₂ heads₂ addr₂ :=
  h₁.bind h₂.liftLeft

theorem RATMSub.Computes.branchBool_false {k : ℕ} {S₁ S_t S_f R : Type}
    {M₁ : RATMSub k S₁ Bool} {M_t : RATMSub k S_t R} {M_f : RATMSub k S_f R}
    {inp : ℕ → Option Bool} {tapes₀ tapes₁ tapes₂ : Fin k → ℤ → Option Bool}
    {heads₀ heads₁ heads₂ : Fin k → ℤ} {addr₀ addr₁ addr₂ : List Bool}
    {t₁ t₂ : ℕ} {r : R}
    (h₁ : M₁.Computes inp tapes₀ heads₀ addr₀ t₁ false tapes₁ heads₁ addr₁)
    (h₂ : M_f.Computes inp tapes₁ heads₁ addr₁ t₂ r tapes₂ heads₂ addr₂) :
    (M₁.branchBool M_t M_f).Computes inp tapes₀ heads₀ addr₀ (t₁ + 1 + t₂) r
      tapes₂ heads₂ addr₂ :=
  h₁.bind h₂.liftRight

/-- While-loop combinator: repeats `body` while it returns `none`, and halts with `r` once
`body` returns `some r` (`1` transition step per iteration). -/
@[expose] def RATMSub.loop {k : ℕ} {S R : Type} (body : RATMSub k S (Option R)) :
    RATMSub k (S ⊕ R) R where
  start := .inl body.start
  done
    | .inl _ => none
    | .inr r => some r
  wantsQuery
    | .inl s => if (body.done s).isSome then false else body.wantsQuery s
    | .inr _ => false
  trans
    | .inl s, syms, ah, qb =>
      match body.done s with
      | some none => (.inl body.start, syms, fun _ => .stay, .hold)
      | some (some r) => (.inr r, syms, fun _ => .stay, .hold)
      | none =>
        let (s', w, m, a) := body.trans s syms ah qb
        (.inl s', w, m, a)
    | .inr r, syms, _, _ => (.inr r, syms, fun _ => .stay, .hold)

private theorem RATMSub.loop_runFrom_inl_of_not_done {k : ℕ} {S R : Type}
    (body : RATMSub k S (Option R)) (inp : ℕ → Option Bool) (t : ℕ) (cfg : RATM.Cfg k S)
    (hnd : ∀ j < t, body.done (body.runFrom inp j cfg).state = none) :
    body.loop.runFrom inp t ⟨.inl cfg.state, cfg.tapes, cfg.heads, cfg.addr⟩ =
      let cfg' := body.runFrom inp t cfg
      ⟨.inl cfg'.state, cfg'.tapes, cfg'.heads, cfg'.addr⟩ := by
  induction t generalizing cfg with
  | zero => rfl
  | succ m ih =>
    have h0 : body.done cfg.state = none := hnd 0 (Nat.zero_lt_succ m)
    have hstep : body.loop.step inp ⟨.inl cfg.state, cfg.tapes, cfg.heads, cfg.addr⟩ =
        let cfg' := body.step inp cfg
        ⟨.inl cfg'.state, cfg'.tapes, cfg'.heads, cfg'.addr⟩ := by
      simp [RATMSub.step, RATMSub.loop, h0]
    rw [RATMSub.runFrom, hstep, RATMSub.runFrom]
    exact ih (body.step inp cfg) fun j hj => by
      have := hnd (j + 1) (Nat.succ_lt_succ hj)
      simpa [RATMSub.runFrom] using this

theorem RATMSub.Computes.loop_break {k : ℕ} {S R : Type} {body : RATMSub k S (Option R)}
    {inp : ℕ → Option Bool} {tapes₀ tapes₁ : Fin k → ℤ → Option Bool}
    {heads₀ heads₁ : Fin k → ℤ} {addr₀ addr₁ : List Bool} {t₁ : ℕ} {r : R}
    (h₁ : body.Computes inp tapes₀ heads₀ addr₀ t₁ (some r) tapes₁ heads₁ addr₁) :
    body.loop.Computes inp tapes₀ heads₀ addr₀ (t₁ + 1) r tapes₁ heads₁ addr₁ := by
  classical
  let cfg₀ : RATM.Cfg k S := ⟨body.start, tapes₀, heads₀, addr₀⟩
  have hex : ∃ t, (body.done (body.runFrom inp t cfg₀).state).isSome = true :=
    ⟨t₁, by simp [cfg₀, h₁.1]⟩
  let tstar := Nat.find hex
  have htstar_le : tstar ≤ t₁ := Nat.find_min' hex (by simp [cfg₀, h₁.1])
  have hnd : ∀ j < tstar, body.done (body.runFrom inp j cfg₀).state = none := by
    intro j hj
    have hnot := Nat.find_min hex hj
    cases hd : body.done (body.runFrom inp j cfg₀).state with
    | none => rfl
    | some _ => simp [hd] at hnot
  obtain ⟨res, hres⟩ := Option.isSome_iff_exists.1 (Nat.find_spec hex)
  have hcfg_eq : body.runFrom inp t₁ cfg₀ = body.runFrom inp tstar cfg₀ := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le htstar_le
    rw [hd, body.runFrom_add, body.runFrom_of_done inp hres d]
  have hres_eq : res = some r := by
    have h1 := h₁.1
    rw [show body.runFrom inp t₁ cfg₀ = body.runFrom inp tstar cfg₀ from hcfg_eq, hres] at h1
    exact Option.some.inj h1
  subst hres_eq
  have hphase1 := RATMSub.loop_runFrom_inl_of_not_done body inp tstar cfg₀ hnd
  have ht1 : (body.runFrom inp tstar cfg₀).tapes = tapes₁ := by rw [← hcfg_eq]; exact h₁.2.1
  have hh1 : (body.runFrom inp tstar cfg₀).heads = heads₁ := by rw [← hcfg_eq]; exact h₁.2.2.1
  have ha1 : (body.runFrom inp tstar cfg₀).addr = addr₁ := by rw [← hcfg_eq]; exact h₁.2.2.2
  have hres' : body.done (body.runFrom inp tstar cfg₀).state = some (some r) := hres
  have hstep : body.loop.step inp
      ⟨.inl (body.runFrom inp tstar cfg₀).state, (body.runFrom inp tstar cfg₀).tapes,
       (body.runFrom inp tstar cfg₀).heads, (body.runFrom inp tstar cfg₀).addr⟩ =
      ⟨.inr r, tapes₁, heads₁, addr₁⟩ := by
    rw [ht1, hh1, ha1]
    unfold RATMSub.step RATMSub.loop
    simp only [hres', moveHead_stay, applyAddrOp_hold, tape_write_self]
  have hcomp : body.loop.Computes inp tapes₀ heads₀ addr₀ (tstar + 1) r tapes₁ heads₁ addr₁ := by
    unfold RATMSub.Computes
    dsimp only
    rw [RATMSub.runFrom_add]
    have hst : body.loop.runFrom inp tstar ⟨body.loop.start, tapes₀, heads₀, addr₀⟩ =
        ⟨.inl (body.runFrom inp tstar cfg₀).state, (body.runFrom inp tstar cfg₀).tapes,
         (body.runFrom inp tstar cfg₀).heads, (body.runFrom inp tstar cfg₀).addr⟩ := hphase1
    rw [hst, RATMSub.runFrom, hstep, RATMSub.runFrom]
    exact ⟨rfl, rfl, rfl, rfl⟩
  exact hcomp.mono (by omega)

theorem RATMSub.Computes.loop_continue {k : ℕ} {S R : Type} {body : RATMSub k S (Option R)}
    {inp : ℕ → Option Bool} {tapes₀ tapes₁ tapes₂ : Fin k → ℤ → Option Bool}
    {heads₀ heads₁ heads₂ : Fin k → ℤ} {addr₀ addr₁ addr₂ : List Bool}
    {t₁ t₂ : ℕ} {r : R}
    (h₁ : body.Computes inp tapes₀ heads₀ addr₀ t₁ none tapes₁ heads₁ addr₁)
    (h₂ : body.loop.Computes inp tapes₁ heads₁ addr₁ t₂ r tapes₂ heads₂ addr₂) :
    body.loop.Computes inp tapes₀ heads₀ addr₀ (t₁ + 1 + t₂) r tapes₂ heads₂ addr₂ := by
  classical
  let cfg₀ : RATM.Cfg k S := ⟨body.start, tapes₀, heads₀, addr₀⟩
  have hex : ∃ t, (body.done (body.runFrom inp t cfg₀).state).isSome = true :=
    ⟨t₁, by simp [cfg₀, h₁.1]⟩
  let tstar := Nat.find hex
  have htstar_le : tstar ≤ t₁ := Nat.find_min' hex (by simp [cfg₀, h₁.1])
  have hnd : ∀ j < tstar, body.done (body.runFrom inp j cfg₀).state = none := by
    intro j hj
    have hnot := Nat.find_min hex hj
    cases hd : body.done (body.runFrom inp j cfg₀).state with
    | none => rfl
    | some _ => simp [hd] at hnot
  obtain ⟨res, hres⟩ := Option.isSome_iff_exists.1 (Nat.find_spec hex)
  have hcfg_eq : body.runFrom inp t₁ cfg₀ = body.runFrom inp tstar cfg₀ := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le htstar_le
    rw [hd, body.runFrom_add, body.runFrom_of_done inp hres d]
  have hres_eq : res = none := by
    have h1 := h₁.1
    rw [show body.runFrom inp t₁ cfg₀ = body.runFrom inp tstar cfg₀ from hcfg_eq, hres] at h1
    exact Option.some.inj h1
  subst hres_eq
  have hphase1 := RATMSub.loop_runFrom_inl_of_not_done body inp tstar cfg₀ hnd
  have ht1 : (body.runFrom inp tstar cfg₀).tapes = tapes₁ := by rw [← hcfg_eq]; exact h₁.2.1
  have hh1 : (body.runFrom inp tstar cfg₀).heads = heads₁ := by rw [← hcfg_eq]; exact h₁.2.2.1
  have ha1 : (body.runFrom inp tstar cfg₀).addr = addr₁ := by rw [← hcfg_eq]; exact h₁.2.2.2
  have hres' : body.done (body.runFrom inp tstar cfg₀).state = some none := hres
  have hstep : body.loop.step inp
      ⟨.inl (body.runFrom inp tstar cfg₀).state, (body.runFrom inp tstar cfg₀).tapes,
       (body.runFrom inp tstar cfg₀).heads, (body.runFrom inp tstar cfg₀).addr⟩ =
      ⟨.inl body.start, tapes₁, heads₁, addr₁⟩ := by
    rw [ht1, hh1, ha1]
    unfold RATMSub.step RATMSub.loop
    simp only [hres', moveHead_stay, applyAddrOp_hold, tape_write_self]
  have hcomp : body.loop.Computes inp tapes₀ heads₀ addr₀ (tstar + 1 + t₂) r
      tapes₂ heads₂ addr₂ := by
    unfold RATMSub.Computes
    dsimp only
    rw [RATMSub.runFrom_add, RATMSub.runFrom_add]
    have hst : body.loop.runFrom inp tstar ⟨body.loop.start, tapes₀, heads₀, addr₀⟩ =
        ⟨.inl (body.runFrom inp tstar cfg₀).state, (body.runFrom inp tstar cfg₀).tapes,
         (body.runFrom inp tstar cfg₀).heads, (body.runFrom inp tstar cfg₀).addr⟩ := hphase1
    rw [hst]
    simp only [RATMSub.runFrom, hstep]
    exact h₂
  exact hcomp.mono (by omega)

/-! ### Oracle interception for `RATM` -/

/-- Intercept every oracle query of `M : RATM k₁ S₁` with a subroutine
`O : RATMSub (k₁ + k₂) S₂ (Option Bool)` that computes the simulated oracle answer at
`addrVal addr` using the extra scratch tapes `k₁, ..., k₁ + k₂ - 1`. -/
@[expose] def RATM.intercept {k₁ k₂ : ℕ} {S₁ S₂ : Type}
    (M : RATM k₁ S₁) (O : RATMSub (k₁ + k₂) S₂ (Option Bool)) :
    RATM (k₁ + k₂) (S₁ ⊕ (S₁ × S₂)) where
  start := .inl M.start
  halt
    | .inl q => M.halt q
    | .inr _ => none
  wantsQuery
    | .inl _ => false
    | .inr (_, s₂) => if (O.done s₂).isSome then false else O.wantsQuery s₂
  trans
    | .inl q, syms, ah, _ =>
      if M.wantsQuery q then
        (.inr (q, O.start), syms, fun _ => .stay, .hold)
      else
        let (q', w, m, a) := M.trans q (fun j => syms (Fin.castAdd k₂ j)) ah none
        (.inl q', Fin.addCases w (fun j => syms (Fin.natAdd k₁ j)),
          Fin.addCases m (fun _ => .stay), a)
    | .inr (q, s₂), syms, ah, qb =>
      match O.done s₂ with
      | some qbit =>
        let (q', w, m, a) := M.trans q (fun j => syms (Fin.castAdd k₂ j)) ah qbit
        (.inl q', Fin.addCases w (fun j => syms (Fin.natAdd k₁ j)),
          Fin.addCases m (fun _ => .stay), a)
      | none =>
        let (s₂', w, m, a) := O.trans s₂ syms ah qb
        (.inr (q, s₂'), w, m, a)

private theorem RATM.intercept_runFrom_inr_of_not_done {k₁ k₂ : ℕ} {S₁ S₂ : Type}
    (M : RATM k₁ S₁) (O : RATMSub (k₁ + k₂) S₂ (Option Bool))
    (inp : ℕ → Option Bool) (q : S₁) (t : ℕ) (cfg : RATM.Cfg (k₁ + k₂) S₂)
    (hnd : ∀ j < t, O.done (O.runFrom inp j cfg).state = none) :
    (M.intercept O).runFrom inp t ⟨.inr (q, cfg.state), cfg.tapes, cfg.heads, cfg.addr⟩ =
      let cfg' := O.runFrom inp t cfg
      ⟨.inr (q, cfg'.state), cfg'.tapes, cfg'.heads, cfg'.addr⟩ := by
  induction t generalizing cfg with
  | zero => rfl
  | succ m ih =>
    have h0 : O.done cfg.state = none := hnd 0 (Nat.zero_lt_succ m)
    have hstep : (M.intercept O).step inp
        ⟨.inr (q, cfg.state), cfg.tapes, cfg.heads, cfg.addr⟩ =
        let cfg' := O.step inp cfg
        ⟨.inr (q, cfg'.state), cfg'.tapes, cfg'.heads, cfg'.addr⟩ := by
      simp [RATM.step_of_not_halt, RATMSub.step, RATM.intercept, h0]
    rw [RATM.runFrom_succ, hstep, RATMSub.runFrom]
    exact ih (O.step inp cfg) fun j hj => by
      have := hnd (j + 1) (Nat.succ_lt_succ hj)
      simpa [RATMSub.runFrom] using this

/-- If `O` simulates `simOracle` within `T_O` steps while preserving the left `k₁` tapes/heads,
`addr`, and an invariant `Inv` on the extra `k₂` tapes/heads, then `M.intercept O` simulates
`t` steps of `M` on `simOracle` within `t * (T_O + 2)` steps. -/
theorem RATM.intercept_simulates {k₁ k₂ : ℕ} {S₁ S₂ : Type}
    (M : RATM k₁ S₁) (O : RATMSub (k₁ + k₂) S₂ (Option Bool))
    (inp simOracle : ℕ → Option Bool) (T_O : ℕ)
    (Inv : (Fin k₂ → ℤ → Option Bool) → (Fin k₂ → ℤ) → Prop)
    (hO : ∀ (tL : Fin k₁ → ℤ → Option Bool) (hL : Fin k₁ → ℤ)
        (tR : Fin k₂ → ℤ → Option Bool) (hR : Fin k₂ → ℤ) (addr : List Bool), Inv tR hR →
      ∃ tR' hR', Inv tR' hR' ∧
        O.Computes inp (Fin.addCases tL tR) (Fin.addCases hL hR) addr T_O
          (simOracle (addrVal addr)) (Fin.addCases tL tR') (Fin.addCases hL hR') addr)
    (t : ℕ) (cfgM : RATM.Cfg k₁ S₁)
    (tR : Fin k₂ → ℤ → Option Bool) (hR : Fin k₂ → ℤ) (hInv : Inv tR hR) :
    ∃ (t' : ℕ) (tR' : Fin k₂ → ℤ → Option Bool) (hR' : Fin k₂ → ℤ),
      t' ≤ t * (T_O + 2) ∧ Inv tR' hR' ∧
      (M.intercept O).runFrom inp t'
        ⟨.inl cfgM.state, Fin.addCases cfgM.tapes tR, Fin.addCases cfgM.heads hR, cfgM.addr⟩ =
      let cfgM' := M.runFrom simOracle t cfgM
      ⟨.inl cfgM'.state, Fin.addCases cfgM'.tapes tR', Fin.addCases cfgM'.heads hR',
        cfgM'.addr⟩ := by
  classical
  induction t generalizing cfgM tR hR with
  | zero =>
    exact ⟨0, tR, hR, Nat.zero_le _, hInv, rfl⟩
  | succ m ih =>
    cases hh : M.halt cfgM.state with
    | some out =>
      refine ⟨0, tR, hR, Nat.zero_le _, hInv, ?_⟩
      simp [M.step_of_halt simOracle hh, M.runFrom_of_halt simOracle hh]
    | none =>
      have hstep_sim :
          ∃ (s : ℕ) (tR₁ : Fin k₂ → ℤ → Option Bool) (hR₁ : Fin k₂ → ℤ), s ≤ T_O + 2 ∧ Inv tR₁ hR₁ ∧
            (M.intercept O).runFrom inp s
              ⟨.inl cfgM.state, Fin.addCases cfgM.tapes tR, Fin.addCases cfgM.heads hR, cfgM.addr⟩ =
            let cfg₁ := M.step simOracle cfgM
            ⟨.inl cfg₁.state, Fin.addCases cfg₁.tapes tR₁,
             Fin.addCases cfg₁.heads hR₁, cfg₁.addr⟩ := by
        by_cases hq : M.wantsQuery cfgM.state = true
        · obtain ⟨tR₁, hR₁, hInv₁, hcomp⟩ := hO cfgM.tapes cfgM.heads tR hR cfgM.addr hInv
          let cfgO₀ : RATM.Cfg (k₁ + k₂) S₂ :=
            ⟨O.start, Fin.addCases cfgM.tapes tR, Fin.addCases cfgM.heads hR, cfgM.addr⟩
          have hex : ∃ u, (O.done (O.runFrom inp u cfgO₀).state).isSome = true :=
            ⟨T_O, by simp [cfgO₀, hcomp.1]⟩
          let ustar := Nat.find hex
          have hustar_le : ustar ≤ T_O := Nat.find_min' hex (by simp [cfgO₀, hcomp.1])
          have hnd : ∀ j < ustar, O.done (O.runFrom inp j cfgO₀).state = none := by
            intro j hj
            have hnot := Nat.find_min hex hj
            cases hd : O.done (O.runFrom inp j cfgO₀).state with
            | none => rfl
            | some _ => simp [hd] at hnot
          obtain ⟨qbit', hqbit'⟩ := Option.isSome_iff_exists.1 (Nat.find_spec hex)
          have hOeq : O.runFrom inp T_O cfgO₀ = O.runFrom inp ustar cfgO₀ := by
            obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hustar_le
            rw [hd, O.runFrom_add, O.runFrom_of_done inp hqbit' d]
          have hqbit_eq : qbit' = simOracle (addrVal cfgM.addr) := by
            have h1 := hcomp.1
            rw [show O.runFrom inp T_O cfgO₀ = O.runFrom inp ustar cfgO₀ from hOeq, hqbit'] at h1
            exact Option.some.inj h1
          subst hqbit_eq
          refine ⟨1 + ustar + 1, tR₁, hR₁, by omega, hInv₁, ?_⟩
          rw [RATM.runFrom_add, RATM.runFrom_add]
          have hst1 : (M.intercept O).runFrom inp 1
              ⟨.inl cfgM.state, Fin.addCases cfgM.tapes tR, Fin.addCases cfgM.heads hR, cfgM.addr⟩ =
              ⟨.inr (cfgM.state, O.start), Fin.addCases cfgM.tapes tR,
               Fin.addCases cfgM.heads hR, cfgM.addr⟩ := by
            simp only [RATM.runFrom_zero, RATM.runFrom_succ, RATM.step_of_not_halt, RATM.intercept,
              hh, hq, ↓reduceIte, moveHead_stay, applyAddrOp_hold, tape_write_self]
          rw [hst1, RATM.intercept_runFrom_inr_of_not_done M O inp cfgM.state ustar cfgO₀ hnd]
          have ht1 : (O.runFrom inp ustar cfgO₀).tapes = Fin.addCases cfgM.tapes tR₁ := by
            rw [← hOeq]; exact hcomp.2.1
          have hh1 : (O.runFrom inp ustar cfgO₀).heads = Fin.addCases cfgM.heads hR₁ := by
            rw [← hOeq]; exact hcomp.2.2.1
          have ha1 : (O.runFrom inp ustar cfgO₀).addr = cfgM.addr := by
            rw [← hOeq]; exact hcomp.2.2.2
          have hqbit'' : O.done (O.runFrom inp ustar cfgO₀).state =
              some (simOracle (addrVal cfgM.addr)) := hqbit'
          dsimp only
          rw [ht1, hh1, ha1, RATM.runFrom_succ,
            RATM.step_of_not_halt _ _ (by simp [RATM.intercept]),
            RATM.runFrom_zero, M.step_of_not_halt simOracle hh]
          simp only [RATM.intercept, hq, hqbit'', ↓reduceIte]
          have hsymsL : (fun j : Fin k₁ =>
              Fin.addCases cfgM.tapes tR₁ (Fin.castAdd k₂ j)
                (Fin.addCases cfgM.heads hR₁ (Fin.castAdd k₂ j))) =
              fun j : Fin k₁ => cfgM.tapes j (cfgM.heads j) := by
            funext j; simp [Fin.addCases_left]
          rw [hsymsL]
          refine cfg_mk_eq rfl ?_ ?_ rfl
          · funext idx z
            refine Fin.addCases (fun j => ?_) (fun j => ?_) idx
            · simp [Fin.addCases_left]
            · simp only [Fin.addCases_right]
              split_ifs with hz
              · rw [hz]
              · rfl
          · funext idx
            refine Fin.addCases (fun j => ?_) (fun j => ?_) idx
            · simp [Fin.addCases_left]
            · simp [Fin.addCases_right]
        · refine ⟨1, tR, hR, by omega, hInv, ?_⟩
          simp only [RATM.runFrom_zero, RATM.runFrom_succ, RATM.step_of_not_halt, RATM.intercept,
            hh, hq, Bool.false_eq_true, ↓reduceIte]
          have hsymsL : (fun j : Fin k₁ =>
              Fin.addCases cfgM.tapes tR (Fin.castAdd k₂ j)
                (Fin.addCases cfgM.heads hR (Fin.castAdd k₂ j))) =
              fun j : Fin k₁ => cfgM.tapes j (cfgM.heads j) := by
            funext j; simp [Fin.addCases_left]
          rw [hsymsL]
          refine cfg_mk_eq rfl ?_ ?_ rfl
          · funext idx z
            refine Fin.addCases (fun j => ?_) (fun j => ?_) idx
            · simp [Fin.addCases_left]
            · simp only [Fin.addCases_right]
              split_ifs with hz
              · rw [hz]
              · rfl
          · funext idx
            refine Fin.addCases (fun j => ?_) (fun j => ?_) idx
            · simp [Fin.addCases_left]
            · simp [Fin.addCases_right]
      obtain ⟨s, tR₁, hR₁, hs, hInv₁, hrun₁⟩ := hstep_sim
      obtain ⟨t'', tR₂, hR₂, ht'', hInv₂, hrun₂⟩ := ih (M.step simOracle cfgM) tR₁ hR₁ hInv₁
      refine ⟨s + t'', tR₂, hR₂, ?_, hInv₂, ?_⟩
      · have hmul : (m + 1) * (T_O + 2) = (T_O + 2) + m * (T_O + 2) := by ring
        omega
      · rw [RATM.runFrom_add, hrun₁, hrun₂]; rfl

/-! ### Tape-word conventions and basic atomic subroutines -/

/-- Standard tape encoding of a bitstring `bs`, placed at indices `0, 1, ..., bs.length - 1`
with blanks (`none`) everywhere else. -/
@[expose] def tapeOfList (bs : List Bool) : ℤ → Option Bool :=
  fun z => if 0 ≤ z then bs[z.toNat]? else none

theorem tapeOfList_nil : tapeOfList [] = fun _ => none := by funext z; simp [tapeOfList]

theorem tapeOfList_apply_eq (bs : List Bool) (z : ℤ) :
    tapeOfList bs z = if 0 ≤ z then bs[z.toNat]? else none := rfl

theorem tapeOfList_of_neg {bs : List Bool} {z : ℤ} (hz : z < 0) :
    tapeOfList bs z = none := by simp [tapeOfList, not_le.mpr hz]

theorem tapeOfList_ofNat (bs : List Bool) (i : ℕ) :
    tapeOfList bs (i : ℤ) = bs[i]? := by simp [tapeOfList]

theorem tapeOfList_of_ge {bs : List Bool} {i : ℕ} (hi : bs.length ≤ i) :
    tapeOfList bs (i : ℤ) = none := by
  rw [tapeOfList_ofNat, List.getElem?_eq_none hi]

theorem tapeOfList_update_end (bs : List Bool) (b : Bool) :
    (fun z => if z = (bs.length : ℤ) then some b else tapeOfList bs z) =
      tapeOfList (bs ++ [b]) := by
  funext z
  by_cases hz : z = (bs.length : ℤ)
  · subst hz
    simp [tapeOfList]
  · simp only [hz, ↓reduceIte, tapeOfList]
    by_cases h0 : 0 ≤ z
    · simp only [h0, ↓reduceIte]
      by_cases hlt : z.toNat < bs.length
      · rw [List.getElem?_append_left hlt]
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
    · simp [h0]

theorem tapeOfList_update_set (bs : List Bool) {i : ℕ} (hi : i < bs.length) (b : Bool) :
    (fun z => if z = (i : ℤ) then some b else tapeOfList bs z) =
      tapeOfList (bs.set i b) := by
  funext z
  by_cases hz : z = (i : ℤ)
  · subst hz
    simp [tapeOfList, hi]
  · simp only [hz, ↓reduceIte, tapeOfList]
    by_cases h0 : 0 ≤ z
    · simp only [h0, ↓reduceIte]
      have hne : i ≠ z.toNat := by omega
      rw [List.getElem?_set_ne hne]
    · simp [h0]

theorem tapeOfList_erase_last (bs : List Bool) (b : Bool) :
    (fun z => if z = (bs.length : ℤ) then none else tapeOfList (bs ++ [b]) z) =
      tapeOfList bs := by
  funext z
  by_cases hz : z = (bs.length : ℤ)
  · subst hz
    simp [tapeOfList]
  · simp only [hz, ↓reduceIte, tapeOfList]
    by_cases h0 : 0 ≤ z
    · simp only [h0, ↓reduceIte]
      by_cases hlt : z.toNat < bs.length
      · rw [List.getElem?_append_left hlt]
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
    · simp [h0]

theorem tapeOfList_initCfg {k : ℕ} {S : Type} (M : RATM k S) (aux : List Bool) (j : Fin k) :
    (M.initCfg aux).tapes j = if j.val = 0 then tapeOfList aux else tapeOfList [] := by
  funext z
  by_cases hj : j.val = 0 <;> simp [tapeOfList, hj]

/-- Query the input oracle at `addrVal addr` in `1` step without modifying tapes, heads,
or `addr`. -/
@[expose] def queryAddrSub (k : ℕ) : RATMSub k (Option (Option Bool)) (Option Bool) :=
  RATMSub.oneStep true fun syms _ qb => (qb, syms, fun _ => .stay, .hold)

theorem computes_queryAddrSub {k : ℕ} (inp : ℕ → Option Bool)
    (tapes : Fin k → ℤ → Option Bool) (heads : Fin k → ℤ) (addr : List Bool) :
    (queryAddrSub k).Computes inp tapes heads addr 1 (inp (addrVal addr)) tapes heads addr := by
  have h := RATMSub.computes_oneStep true
    (fun (syms : Fin k → Option Bool) (_ : Option Bool) (qb : Option Bool) =>
      (qb, syms, fun _ => TapeDir.stay, AddrOp.hold)) inp tapes heads addr
  simpa [queryAddrSub, tape_write_self] using h

/-- Apply `aop` to `addr` in `1` step, returning the previous `addr.head?`. -/
@[expose] def addrOpSub (k : ℕ) (aop : AddrOp) :
    RATMSub k (Option (Option Bool)) (Option Bool) :=
  RATMSub.oneStep false fun syms ah _ => (ah, syms, fun _ => .stay, aop)

theorem computes_addrOpSub {k : ℕ} (aop : AddrOp) (inp : ℕ → Option Bool)
    (tapes : Fin k → ℤ → Option Bool) (heads : Fin k → ℤ) (addr : List Bool) :
    (addrOpSub k aop).Computes inp tapes heads addr 1 addr.head?
      tapes heads (applyAddrOp aop addr) := by
  have h := RATMSub.computes_oneStep false
    (fun (syms : Fin k → Option Bool) (ah : Option Bool) (_ : Option Bool) =>
      (ah, syms, fun _ => TapeDir.stay, aop)) inp tapes heads addr
  simpa [addrOpSub, tape_write_self] using h

/-- Read tape `j` at its current head position in `1` step. -/
@[expose] def readTapeSub {k : ℕ} (j : Fin k) :
    RATMSub k (Option (Option Bool)) (Option Bool) :=
  RATMSub.oneStep false fun syms _ _ => (syms j, syms, fun _ => .stay, .hold)

theorem computes_readTapeSub {k : ℕ} (j : Fin k) (inp : ℕ → Option Bool)
    (tapes : Fin k → ℤ → Option Bool) (heads : Fin k → ℤ) (addr : List Bool) :
    (readTapeSub j).Computes inp tapes heads addr 1 (tapes j (heads j)) tapes heads addr := by
  have h := RATMSub.computes_oneStep false
    (fun (syms : Fin k → Option Bool) (_ _ : Option Bool) =>
      (syms j, syms, fun _ => TapeDir.stay, AddrOp.hold)) inp tapes heads addr
  simpa [readTapeSub, tape_write_self] using h

/-- Move tape `j`'s head in direction `d` in `1` step without modifying tape contents. -/
@[expose] def moveTapeSub {k : ℕ} (j : Fin k) (d : TapeDir) : RATMSub k (Option Unit) Unit :=
  RATMSub.oneStep false fun syms _ _ => ((), syms, fun i => if i = j then d else .stay, .hold)

theorem computes_moveTapeSub {k : ℕ} (j : Fin k) (d : TapeDir) (inp : ℕ → Option Bool)
    (tapes : Fin k → ℤ → Option Bool) (heads : Fin k → ℤ) (addr : List Bool) :
    (moveTapeSub j d).Computes inp tapes heads addr 1 ()
      tapes (Function.update heads j (moveHead (heads j) d)) addr := by
  have h := RATMSub.computes_oneStep false
    (fun (syms : Fin k → Option Bool) (_ _ : Option Bool) =>
      ((), syms, fun i => if i = j then d else TapeDir.stay, AddrOp.hold)) inp tapes heads addr
  have hh : (fun i => moveHead (heads i) (if i = j then d else .stay)) =
      Function.update heads j (moveHead (heads j) d) := by
    funext i; by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  simpa [moveTapeSub, tape_write_self, hh] using h

/-- Write `val` at tape `j`'s head position and move head `j` in direction `d` (`1` step). -/
@[expose] def writeMoveSub {k : ℕ} (j : Fin k) (val : Option Bool) (d : TapeDir) :
    RATMSub k (Option Unit) Unit :=
  RATMSub.oneStep false fun syms _ _ =>
    ((), Function.update syms j val, fun i => if i = j then d else .stay, .hold)

theorem computes_writeMoveSub {k : ℕ} (j : Fin k) (val : Option Bool) (d : TapeDir)
    (inp : ℕ → Option Bool) (tapes : Fin k → ℤ → Option Bool) (heads : Fin k → ℤ)
    (addr : List Bool) :
    (writeMoveSub j val d).Computes inp tapes heads addr 1 ()
      (Function.update tapes j (fun z => if z = heads j then val else tapes j z))
      (Function.update heads j (moveHead (heads j) d)) addr := by
  have h := RATMSub.computes_oneStep false
    (fun (syms : Fin k → Option Bool) (_ _ : Option Bool) =>
      ((), Function.update syms j val, fun i => if i = j then d else TapeDir.stay, AddrOp.hold))
    inp tapes heads addr
  have ht' : (fun i z => if z = heads i then
        Function.update (fun i => tapes i (heads i)) j val i else tapes i z) =
      Function.update tapes j (fun z => if z = heads j then val else tapes j z) := by
    funext i z
    by_cases hij : i = j
    · subst hij; simp
    · simp only [Function.update_of_ne hij]
      split_ifs with hz
      · rw [hz]
      · rfl
  have hh : (fun i => moveHead (heads i) (if i = j then d else .stay)) =
      Function.update heads j (moveHead (heads j) d) := by
    funext i; by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  simpa [writeMoveSub, ht', hh] using h

/-- Pop every bit from `addr`, leaving `addr = []` in `2 * addr.length + 2` steps. -/
@[expose] def clearAddrSub (k : ℕ) : RATMSub k (Option (Option Unit) ⊕ Unit) Unit :=
  (RATMSub.oneStep false fun syms ah _ =>
    match ah with
    | none => (some (), syms, fun _ => .stay, .hold)
    | some _ => (none, syms, fun _ => .stay, .pop)).loop

theorem computes_clearAddrSub {k : ℕ} (inp : ℕ → Option Bool)
    (tapes : Fin k → ℤ → Option Bool) (heads : Fin k → ℤ) (addr : List Bool) :
    (clearAddrSub k).Computes inp tapes heads addr (2 * addr.length + 2) () tapes heads [] := by
  induction addr with
  | nil =>
    have h1 := RATMSub.computes_oneStep false
      (fun (syms : Fin k → Option Bool) (ah _ : Option Bool) =>
        match ah with
        | none => (some (), syms, fun _ => TapeDir.stay, AddrOp.hold)
        | some _ => (none, syms, fun _ => TapeDir.stay, AddrOp.pop))
      inp tapes heads []
    simp only [List.head?_nil, moveHead_stay, applyAddrOp_hold, tape_write_self] at h1
    exact h1.loop_break
  | cons b rest ih =>
    have h1 := RATMSub.computes_oneStep false
      (fun (syms : Fin k → Option Bool) (ah _ : Option Bool) =>
        match ah with
        | none => (some (), syms, fun _ => TapeDir.stay, AddrOp.hold)
        | some _ => (none, syms, fun _ => TapeDir.stay, AddrOp.pop))
      inp tapes heads (b :: rest)
    simp only [List.head?_cons, moveHead_stay, applyAddrOp_pop_cons, tape_write_self] at h1
    simpa [clearAddrSub, Nat.mul_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      h1.loop_continue ih

/-- Starting at position `0 ≤ pos ≤ bs.length` on `tapeOfList bs`, rewind head `j` back to `0`
in `2 * pos + 6` steps (step left once, scan left while non-blank, step right once). -/
@[expose] def rewindTapeSub {k : ℕ} (j : Fin k) :=
  ((moveTapeSub j .left).bind fun _ =>
    (RATMSub.oneStep false fun syms _ _ =>
      match syms j with
      | none => (some (), syms, fun _ => .stay, .hold)
      | some _ => (none, syms, fun i => if i = j then .left else .stay, .hold)).loop).bind
    fun _ => moveTapeSub j .right

private theorem computes_rewindLoop {k : ℕ} (j : Fin k) (inp : ℕ → Option Bool)
    (tapes : Fin k → ℤ → Option Bool) (heads : Fin k → ℤ) (addr : List Bool)
    (bs : List Bool) (htj : tapes j = tapeOfList bs) (pos : ℕ) (hpos : pos ≤ bs.length)
    (hhj : heads j = (pos : ℤ) - 1) :
    (RATMSub.oneStep false fun (syms : Fin k → Option Bool) (_ _ : Option Bool) =>
      match syms j with
      | none => (some (), syms, fun _ => TapeDir.stay, AddrOp.hold)
      | some _ => (none, syms, fun i => if i = j then TapeDir.left else TapeDir.stay,
          AddrOp.hold)).loop.Computes inp tapes heads addr (2 * pos + 2) ()
      tapes (Function.update heads j (-1)) addr := by
  induction pos generalizing heads with
  | zero =>
    have h1 := RATMSub.computes_oneStep false
      (fun (syms : Fin k → Option Bool) (_ _ : Option Bool) =>
        match syms j with
        | none => (some (), syms, fun _ => TapeDir.stay, AddrOp.hold)
        | some _ => (none, syms, fun i => if i = j then TapeDir.left else TapeDir.stay,
            AddrOp.hold))
      inp tapes heads addr
    have hread : tapes j (heads j) = none := by
      rw [htj, hhj]; exact tapeOfList_of_neg (by omega)
    have hh : Function.update heads j (-1) = heads :=
      Function.update_eq_self_iff.2 (by omega)
    simp only [hread, moveHead_stay, applyAddrOp_hold, tape_write_self] at h1
    rw [hh]
    exact h1.loop_break
  | succ m ih =>
    have hlt : m < bs.length := by omega
    have h1 := RATMSub.computes_oneStep false
      (fun (syms : Fin k → Option Bool) (_ _ : Option Bool) =>
        match syms j with
        | none => (some (), syms, fun _ => TapeDir.stay, AddrOp.hold)
        | some _ => (none, syms, fun i => if i = j then TapeDir.left else TapeDir.stay,
            AddrOp.hold))
      inp tapes heads addr
    have hread : tapes j (heads j) = some bs[m] := by
      rw [htj, hhj, show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega, tapeOfList_ofNat,
        List.getElem?_eq_getElem hlt]
    have hmove : (fun i => moveHead (heads i) (if i = j then TapeDir.left else .stay)) =
        Function.update heads j ((m : ℤ) - 1) := by
      funext i; by_cases hij : i = j
      · subst hij; simp [hhj]
      · simp [hij]
    simp only [hread, applyAddrOp_hold, tape_write_self, hmove] at h1
    have hrec := ih (Function.update heads j ((m : ℤ) - 1)) (by omega) (by simp)
    rw [Function.update_idem] at hrec
    simpa [Nat.mul_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      h1.loop_continue hrec

theorem computes_rewindTapeSub {k : ℕ} (j : Fin k) (inp : ℕ → Option Bool)
    (tapes : Fin k → ℤ → Option Bool) (heads : Fin k → ℤ) (addr : List Bool)
    (bs : List Bool) (htj : tapes j = tapeOfList bs) (pos : ℕ) (hpos : pos ≤ bs.length)
    (hhj : heads j = (pos : ℤ)) :
    (rewindTapeSub j).Computes inp tapes heads addr (2 * pos + 6) ()
      tapes (Function.update heads j 0) addr := by
  have h1 := computes_moveTapeSub j .left inp tapes heads addr
  have h2 := computes_rewindLoop j inp tapes (Function.update heads j (moveHead (heads j) .left))
    addr bs htj pos hpos (by simp [hhj])
  rw [Function.update_idem] at h2
  have h3 := computes_moveTapeSub j .right inp tapes (Function.update heads j (-1)) addr
  rw [Function.update_idem] at h3
  have hzero : moveHead (Function.update heads j (-1) j) .right = 0 := by simp
  rw [hzero] at h3
  have h12 := h1.bind (M₂ := fun _ => _) h2
  have h123 := h12.bind (M₂ := fun _ => _) h3
  exact h123.mono (by omega)

/-- Clear `addr` and push the bits of `tapeOfList bs` on tape `j` (starting from head `0`)
onto `addr`, then rewind tape `j` to `0`. Leaves `addr = bs.reverse` (so `addrVal addr =
msbNat bs`) in `2 * addr.length + 4 * bs.length + 12` steps. -/
@[expose] def loadAddrFromTapeSub {k : ℕ} (j : Fin k) :=
  (clearAddrSub k).bind fun _ =>
    ((RATMSub.oneStep false fun syms _ _ =>
      match syms j with
      | none => (some (), syms, fun _ => .stay, .hold)
      | some b => (none, syms, fun i => if i = j then .right else .stay, .push b)).loop).bind
      fun _ => rewindTapeSub j

private theorem computes_pushTapeLoop {k : ℕ} (j : Fin k) (inp : ℕ → Option Bool)
    (tapes : Fin k → ℤ → Option Bool) (heads : Fin k → ℤ) (addr : List Bool)
    (bs : List Bool) (htj : tapes j = tapeOfList bs) (pos : ℕ) (hpos : pos ≤ bs.length)
    (hhj : heads j = (pos : ℤ)) :
    (RATMSub.oneStep false fun (syms : Fin k → Option Bool) (_ _ : Option Bool) =>
      match syms j with
      | none => (some (), syms, fun _ => TapeDir.stay, AddrOp.hold)
      | some b => (none, syms, fun i => if i = j then TapeDir.right else TapeDir.stay,
          AddrOp.push b)).loop.Computes inp tapes heads addr (2 * (bs.length - pos) + 2) ()
      tapes (Function.update heads j (bs.length : ℤ)) ((bs.drop pos).reverse ++ addr) := by
  generalize hd : bs.length - pos = rem
  induction rem generalizing pos heads addr with
  | zero =>
    have hpeq : pos = bs.length := by omega
    subst hpeq
    have h1 := RATMSub.computes_oneStep false
      (fun (syms : Fin k → Option Bool) (_ _ : Option Bool) =>
        match syms j with
        | none => (some (), syms, fun _ => TapeDir.stay, AddrOp.hold)
        | some b => (none, syms, fun i => if i = j then TapeDir.right else TapeDir.stay,
            AddrOp.push b))
      inp tapes heads addr
    have hread : tapes j (heads j) = none := by
      rw [htj, hhj]; exact tapeOfList_of_ge le_rfl
    have hh : Function.update heads j (bs.length : ℤ) = heads :=
      Function.update_eq_self_iff.2 hhj.symm
    simp only [hread, moveHead_stay, applyAddrOp_hold, tape_write_self] at h1
    rw [hh]
    simpa [List.drop_length] using h1.loop_break
  | succ r ih =>
    have hlt : pos < bs.length := by omega
    have h1 := RATMSub.computes_oneStep false
      (fun (syms : Fin k → Option Bool) (_ _ : Option Bool) =>
        match syms j with
        | none => (some (), syms, fun _ => TapeDir.stay, AddrOp.hold)
        | some b => (none, syms, fun i => if i = j then TapeDir.right else TapeDir.stay,
            AddrOp.push b))
      inp tapes heads addr
    have hread : tapes j (heads j) = some bs[pos] := by
      rw [htj, hhj, tapeOfList_ofNat, List.getElem?_eq_getElem hlt]
    have hmove : (fun i => moveHead (heads i) (if i = j then TapeDir.right else .stay)) =
        Function.update heads j ((pos + 1 : ℕ) : ℤ) := by
      funext i; by_cases hij : i = j
      · subst hij; simp [hhj]
      · simp [hij]
    simp only [hread, applyAddrOp_push, tape_write_self, hmove] at h1
    have hrec := ih (heads := Function.update heads j ((pos + 1 : ℕ) : ℤ))
      (addr := bs[pos] :: addr) (pos := pos + 1) (by omega) (by simp) (by omega)
    rw [Function.update_idem] at hrec
    have hdrop :
        (bs.drop pos).reverse ++ addr = (bs.drop (pos + 1)).reverse ++ (bs[pos] :: addr) := by
      rw [List.drop_eq_getElem_cons hlt, List.reverse_cons, List.append_assoc]
      rfl
    rw [hdrop]
    simpa [Nat.mul_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      h1.loop_continue hrec

theorem addrVal_reverse (bs : List Bool) : addrVal bs.reverse = msbNat bs := by
  induction bs using List.reverseRecOn with
  | nil => rfl
  | append_singleton l b ih =>
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, addrVal_cons, ih,
      msbNat_append_singleton]

theorem computes_loadAddrFromTapeSub {k : ℕ} (j : Fin k) (inp : ℕ → Option Bool)
    (tapes : Fin k → ℤ → Option Bool) (heads : Fin k → ℤ) (addr : List Bool)
    (bs : List Bool) (htj : tapes j = tapeOfList bs) (hhj : heads j = 0) :
    (loadAddrFromTapeSub j).Computes inp tapes heads addr
      (2 * addr.length + 4 * bs.length + 12) () tapes heads bs.reverse := by
  have h1 := computes_clearAddrSub inp tapes heads addr
  have h2 := computes_pushTapeLoop j inp tapes heads [] bs htj 0 (Nat.zero_le _)
    (by simpa using hhj)
  simp only [Nat.sub_zero, List.drop_zero, List.append_nil] at h2
  have h3 := computes_rewindTapeSub j inp tapes (Function.update heads j (bs.length : ℤ))
    bs.reverse bs htj bs.length le_rfl (by simp)
  have hhs : Function.update heads j 0 = heads := Function.update_eq_self_iff.2 hhj.symm
  rw [Function.update_idem, hhs] at h3
  have h123 := h1.bind (M₂ := fun _ => _) (h2.bind (M₂ := fun _ => _) h3)
  exact h123.mono (by omega)

/-- Erase a `tapeOfList bs` on tape `j` starting at head `0`, restoring tape `j` to
`tapeOfList []` and head `j` to `0` in `O(bs.length)` steps. -/
@[expose] def eraseTapeSub {k : ℕ} (j : Fin k) :=
  ((RATMSub.oneStep false fun syms _ _ =>
    match syms j with
    | none => (some (), syms, fun _ => .stay, .hold)
    | some _ => (none, syms, fun i => if i = j then .right else .stay, .hold)).loop).bind
    fun _ =>
      ((moveTapeSub j .left).bind fun _ =>
        (RATMSub.oneStep false fun syms _ _ =>
          match syms j with
          | none => (some (), syms, fun _ => .stay, .hold)
          | some _ =>
            (none, Function.update syms j none,
              fun i => if i = j then .left else .stay, .hold)).loop).bind
        fun _ => moveTapeSub j .right

private theorem computes_seekRightBlank {k : ℕ} (j : Fin k) (inp : ℕ → Option Bool)
    (tapes : Fin k → ℤ → Option Bool) (heads : Fin k → ℤ) (addr : List Bool)
    (bs : List Bool) (htj : tapes j = tapeOfList bs) (pos : ℕ) (hpos : pos ≤ bs.length)
    (hhj : heads j = (pos : ℤ)) :
    (RATMSub.oneStep false fun (syms : Fin k → Option Bool) (_ _ : Option Bool) =>
      match syms j with
      | none => (some (), syms, fun _ => TapeDir.stay, AddrOp.hold)
      | some _ => (none, syms, fun i => if i = j then TapeDir.right else TapeDir.stay,
          AddrOp.hold)).loop.Computes inp tapes heads addr (2 * (bs.length - pos) + 2) ()
      tapes (Function.update heads j (bs.length : ℤ)) addr := by
  generalize hd : bs.length - pos = rem
  induction rem generalizing pos heads with
  | zero =>
    have hpeq : pos = bs.length := by omega
    subst hpeq
    have h1 := RATMSub.computes_oneStep false
      (fun (syms : Fin k → Option Bool) (_ _ : Option Bool) =>
        match syms j with
        | none => (some (), syms, fun _ => TapeDir.stay, AddrOp.hold)
        | some _ => (none, syms, fun i => if i = j then TapeDir.right else TapeDir.stay,
            AddrOp.hold))
      inp tapes heads addr
    have hread : tapes j (heads j) = none := by rw [htj, hhj]; exact tapeOfList_of_ge le_rfl
    have hh : Function.update heads j (bs.length : ℤ) = heads :=
      Function.update_eq_self_iff.2 hhj.symm
    simp only [hread, moveHead_stay, applyAddrOp_hold, tape_write_self] at h1
    rw [hh]
    exact h1.loop_break
  | succ r ih =>
    have hlt : pos < bs.length := by omega
    have h1 := RATMSub.computes_oneStep false
      (fun (syms : Fin k → Option Bool) (_ _ : Option Bool) =>
        match syms j with
        | none => (some (), syms, fun _ => TapeDir.stay, AddrOp.hold)
        | some _ => (none, syms, fun i => if i = j then TapeDir.right else TapeDir.stay,
            AddrOp.hold))
      inp tapes heads addr
    have hread : tapes j (heads j) = some bs[pos] := by
      rw [htj, hhj, tapeOfList_ofNat, List.getElem?_eq_getElem hlt]
    have hmove : (fun i => moveHead (heads i) (if i = j then TapeDir.right else .stay)) =
        Function.update heads j ((pos + 1 : ℕ) : ℤ) := by
      funext i; by_cases hij : i = j
      · subst hij; simp [hhj]
      · simp [hij]
    simp only [hread, applyAddrOp_hold, tape_write_self, hmove] at h1
    have hrec := ih (heads := Function.update heads j ((pos + 1 : ℕ) : ℤ)) (pos := pos + 1)
      (by omega) (by simp) (by omega)
    rw [Function.update_idem] at hrec
    simpa [Nat.mul_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      h1.loop_continue hrec

private theorem computes_eraseLeftLoop {k : ℕ} (j : Fin k) (inp : ℕ → Option Bool)
    (tapes : Fin k → ℤ → Option Bool) (heads : Fin k → ℤ) (addr : List Bool)
    (bs : List Bool) (htj : tapes j = tapeOfList bs) (hhj : heads j = (bs.length : ℤ) - 1) :
    (RATMSub.oneStep false fun (syms : Fin k → Option Bool) (_ _ : Option Bool) =>
      match syms j with
      | none => (some (), syms, fun _ => TapeDir.stay, AddrOp.hold)
      | some _ =>
        (none, Function.update syms j none,
          fun i => if i = j then TapeDir.left else TapeDir.stay, AddrOp.hold)).loop.Computes
      inp tapes heads addr (2 * bs.length + 2) ()
      (Function.update tapes j (tapeOfList [])) (Function.update heads j (-1)) addr := by
  induction bs using List.reverseRecOn generalizing tapes heads with
  | nil =>
    have h1 := RATMSub.computes_oneStep false
      (fun (syms : Fin k → Option Bool) (_ _ : Option Bool) =>
        match syms j with
        | none => (some (), syms, fun _ => TapeDir.stay, AddrOp.hold)
        | some _ =>
          (none, Function.update syms j none,
            fun i => if i = j then TapeDir.left else TapeDir.stay, AddrOp.hold))
      inp tapes heads addr
    have hhj0 : heads j = -1 := by simpa using hhj
    have hread : tapes j (heads j) = none := by
      rw [htj, hhj0]; exact tapeOfList_of_neg (by omega)
    have ht' : Function.update tapes j (tapeOfList []) = tapes :=
      Function.update_eq_self_iff.2 htj.symm
    have hh : Function.update heads j (-1) = heads :=
      Function.update_eq_self_iff.2 hhj0.symm
    simp only [hread, moveHead_stay, applyAddrOp_hold, tape_write_self] at h1
    rw [ht', hh]
    exact h1.loop_break
  | append_singleton l b ih =>
    have h1 := RATMSub.computes_oneStep false
      (fun (syms : Fin k → Option Bool) (_ _ : Option Bool) =>
        match syms j with
        | none => (some (), syms, fun _ => TapeDir.stay, AddrOp.hold)
        | some _ =>
          (none, Function.update syms j none,
            fun i => if i = j then TapeDir.left else TapeDir.stay, AddrOp.hold))
      inp tapes heads addr
    have hhj' : heads j = (l.length : ℤ) := by simp at hhj; omega
    have hread : tapes j (heads j) = some b := by
      rw [htj, hhj', tapeOfList_ofNat]; simp
    have ht' : (fun i z => if z = heads i then
          Function.update (fun i => tapes i (heads i)) j none i else tapes i z) =
        Function.update tapes j (tapeOfList l) := by
      funext i z
      by_cases hij : i = j
      · subst hij
        simp only [Function.update_self, htj, hhj']
        exact congrFun (tapeOfList_erase_last l b) z
      · simp only [Function.update_of_ne hij]
        split_ifs with hz
        · rw [hz]
        · rfl
    have hmove : (fun i => moveHead (heads i) (if i = j then TapeDir.left else .stay)) =
        Function.update heads j ((l.length : ℤ) - 1) := by
      funext i; by_cases hij : i = j
      · subst hij; simp [hhj']
      · simp [hij]
    simp only [hread, applyAddrOp_hold, ht', hmove] at h1
    have hrec := ih (Function.update tapes j (tapeOfList l))
      (Function.update heads j ((l.length : ℤ) - 1)) (by simp) (by simp)
    rw [Function.update_idem, Function.update_idem] at hrec
    simpa [List.length_append, Nat.mul_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      h1.loop_continue hrec

theorem computes_eraseTapeSub {k : ℕ} (j : Fin k) (inp : ℕ → Option Bool)
    (tapes : Fin k → ℤ → Option Bool) (heads : Fin k → ℤ) (addr : List Bool)
    (bs : List Bool) (htj : tapes j = tapeOfList bs) (hhj : heads j = 0) :
    (eraseTapeSub j).Computes inp tapes heads addr (4 * bs.length + 12) ()
      (Function.update tapes j (tapeOfList [])) heads addr := by
  have h1 := computes_seekRightBlank j inp tapes heads addr bs htj 0 (Nat.zero_le _)
    (by simpa using hhj)
  simp only [Nat.sub_zero] at h1
  have h2 := computes_moveTapeSub j .left inp tapes (Function.update heads j (bs.length : ℤ)) addr
  rw [Function.update_idem] at h2
  have h3 := computes_eraseLeftLoop j inp tapes
    (Function.update heads j (moveHead (Function.update heads j (bs.length : ℤ) j) .left))
    addr bs htj (by simp)
  rw [Function.update_idem] at h3
  have h4 := computes_moveTapeSub j .right inp (Function.update tapes j (tapeOfList []))
    (Function.update heads j (-1)) addr
  rw [Function.update_idem] at h4
  have hzero : moveHead (Function.update heads j (-1) j) .right = 0 := by simp
  have hhs : Function.update heads j 0 = heads := Function.update_eq_self_iff.2 hhj.symm
  rw [hzero, hhs] at h4
  have h1234 := h1.bind (M₂ := fun _ => _)
    ((h2.bind (M₂ := fun _ => _) h3).bind (M₂ := fun _ => _) h4)
  exact h1234.mono (by omega)

/-! ### Doubling search (`O(log n)` time) -/

/-- Starting from a blank `lenTape` at head `0`, finds `ℓ = Nat.log 2 (y.length - 1)` for any
`y` with `2 ≤ y.length` by probing `2, 4, 8, ..., 2 ^ (ℓ + 1)` and writing `List.replicate ℓ
true` on `lenTape` (rewound to `0`), clearing `addr` afterward. -/
@[expose] def doublingSearchSub {k : ℕ} (lenTape : Fin k) :=
  (clearAddrSub k).bind fun _ =>
    (addrOpSub k (.push true)).bind fun _ =>
      (addrOpSub k (.push false)).bind fun _ =>
        ((queryAddrSub k).branchOpt
          (RATMSub.pure (some ()))
          (fun _ => (writeMoveSub lenTape (some true) .right).bind fun _ =>
            (addrOpSub k (.push false)).mapRet fun _ => (none : Option Unit))).loop.bind
          fun _ => (rewindTapeSub lenTape).bind fun _ => clearAddrSub k

private theorem addrVal_replicate_false_append_true (r : ℕ) :
    addrVal (List.replicate r false ++ [true]) = 2 ^ r := by
  induction r with
  | zero => simp
  | succ m ih =>
    simp [List.replicate_succ, addrVal_cons, ih, pow_succ']

private theorem computes_doublingLoop {k : ℕ} (lenTape : Fin k) (y : List Bool)
    (tapes : Fin k → ℤ → Option Bool) (heads : Fin k → ℤ)
    (r ℓ : ℕ) (hr : r ≤ ℓ) (hlog : 2 ^ ℓ < y.length ∧ y.length ≤ 2 ^ (ℓ + 1))
    (ht : tapes lenTape = tapeOfList (List.replicate r true))
    (hh : heads lenTape = (r : ℤ)) :
    ((queryAddrSub k).branchOpt
      (RATMSub.pure (some ()))
      (fun _ => (writeMoveSub lenTape (some true) .right).bind fun _ =>
        (addrOpSub k (.push false)).mapRet fun _ => (none : Option Unit))).loop.Computes
      (listOracle y) tapes heads (List.replicate (r + 1) false ++ [true])
      (6 * (ℓ - r) + 3) ()
      (Function.update tapes lenTape (tapeOfList (List.replicate ℓ true)))
      (Function.update heads lenTape (ℓ : ℤ))
      (List.replicate (ℓ + 1) false ++ [true]) := by
  generalize hd : ℓ - r = rem
  induction rem generalizing r tapes heads with
  | zero =>
    have hreq : r = ℓ := by omega
    subst r
    have hq := computes_queryAddrSub (listOracle y) tapes heads
      (List.replicate (ℓ + 1) false ++ [true])
    have hnone : listOracle y (addrVal (List.replicate (ℓ + 1) false ++ [true])) = none := by
      rw [addrVal_replicate_false_append_true, listOracle_eq_getElem?, List.getElem?_eq_none hlog.2]
    rw [hnone] at hq
    have hstep := (hq.branchOpt_none
      (M_some := fun _ => (writeMoveSub lenTape (some true) .right).bind fun _ =>
        (addrOpSub k (.push false)).mapRet fun _ => (none : Option Unit))
      (RATMSub.computes_pure (some ()) _ _ _ _)).loop_break
    have ht' : Function.update tapes lenTape (tapeOfList (List.replicate ℓ true)) = tapes :=
      Function.update_eq_self_iff.2 ht.symm
    have hh' : Function.update heads lenTape (ℓ : ℤ) = heads :=
      Function.update_eq_self_iff.2 hh.symm
    simpa [ht', hh'] using hstep
  | succ m ih =>
    have hrlt : r + 1 ≤ ℓ := by omega
    have hlt_y : 2 ^ (r + 1) < y.length :=
      lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) hrlt) hlog.1
    have hq := computes_queryAddrSub (listOracle y) tapes heads
      (List.replicate (r + 1) false ++ [true])
    have hsome : listOracle y (addrVal (List.replicate (r + 1) false ++ [true])) =
        some y[2 ^ (r + 1)] := by
      rw [addrVal_replicate_false_append_true, listOracle_eq_getElem?,
        List.getElem?_eq_getElem hlt_y]
    rw [hsome] at hq
    have hw := computes_writeMoveSub lenTape (some true) .right (listOracle y) tapes heads
      (List.replicate (r + 1) false ++ [true])
    have ht_next : (fun z => if z = heads lenTape then some true else tapes lenTape z) =
        tapeOfList (List.replicate (r + 1) true) := by
      rw [ht, hh]
      have hlen : (r : ℤ) = ((List.replicate r true).length : ℤ) := by simp
      rw [hlen, tapeOfList_update_end, List.replicate_succ']
    have hh_next : moveHead (heads lenTape) .right = ((r + 1 : ℕ) : ℤ) := by
      simp [hh]
    rw [ht_next, hh_next] at hw
    have hp := (computes_addrOpSub (.push false) (listOracle y)
      (Function.update tapes lenTape (tapeOfList (List.replicate (r + 1) true)))
      (Function.update heads lenTape ((r + 1 : ℕ) : ℤ))
      (List.replicate (r + 1) false ++ [true])).mapRet (fun _ => (none : Option Unit))
    have haddr_next : applyAddrOp (.push false) (List.replicate (r + 1) false ++ [true]) =
        List.replicate (r + 2) false ++ [true] := by
      simp [List.replicate_succ]
    rw [haddr_next] at hp
    have hbody := hq.branchOpt_some (M_none := RATMSub.pure (some ()))
      (M_some := fun _ => (writeMoveSub lenTape (some true) .right).bind fun _ =>
        (addrOpSub k (.push false)).mapRet fun _ => (none : Option Unit))
      (hw.bind (M₂ := fun _ => _) hp)
    have hrec := ih
      (tapes := Function.update tapes lenTape (tapeOfList (List.replicate (r + 1) true)))
      (heads := Function.update heads lenTape ((r + 1 : ℕ) : ℤ)) (r := r + 1)
      (by omega) (by simp) (by simp) (by omega)
    rw [Function.update_idem, Function.update_idem] at hrec
    exact (hbody.loop_continue hrec).mono (by omega)

theorem computes_doublingSearchSub {k : ℕ} (lenTape : Fin k) (y : List Bool) (hy : 2 ≤ y.length)
    (tapes : Fin k → ℤ → Option Bool) (heads : Fin k → ℤ) (addr : List Bool)
    (ht : tapes lenTape = tapeOfList []) (hh : heads lenTape = 0) :
    let ℓ := Nat.log 2 (y.length - 1)
    (doublingSearchSub lenTape).Computes (listOracle y) tapes heads addr
      (2 * addr.length + 10 * ℓ + 25) ()
      (Function.update tapes lenTape (tapeOfList (List.replicate ℓ true))) heads [] := by
  intro ℓ
  have hlog : 2 ^ ℓ < y.length ∧ y.length ≤ 2 ^ (ℓ + 1) := by
    have h1 : 2 ^ ℓ ≤ y.length - 1 := Nat.pow_log_le_self 2 (by omega)
    have h2 : y.length - 1 < 2 ^ (ℓ + 1) := Nat.lt_pow_succ_log_self (by norm_num) (y.length - 1)
    omega
  have h1 := computes_clearAddrSub (listOracle y) tapes heads addr
  have h2 := computes_addrOpSub (.push true) (listOracle y) tapes heads []
  have h3 := computes_addrOpSub (.push false) (listOracle y) tapes heads [true]
  have h4 := computes_doublingLoop lenTape y tapes heads 0 ℓ (Nat.zero_le _) hlog
    (by simpa using ht) (by simpa using hh)
  simp only [Nat.sub_zero] at h4
  have h5 := computes_rewindTapeSub lenTape (listOracle y)
    (Function.update tapes lenTape (tapeOfList (List.replicate ℓ true)))
    (Function.update heads lenTape (ℓ : ℤ))
    (List.replicate (ℓ + 1) false ++ [true]) (List.replicate ℓ true)
    (by simp) ℓ (by simp) (by simp)
  have hhs : Function.update heads lenTape 0 = heads := Function.update_eq_self_iff.2 hh.symm
  rw [Function.update_idem, hhs] at h5
  have h6 := computes_clearAddrSub (listOracle y)
    (Function.update tapes lenTape (tapeOfList (List.replicate ℓ true)))
    heads (List.replicate (ℓ + 1) false ++ [true])
  have hlen_addr : (List.replicate (ℓ + 1) false ++ [true]).length = ℓ + 2 := by simp
  rw [hlen_addr] at h6
  have hall := h1.bind (M₂ := fun _ => _)
    (h2.bind (M₂ := fun _ => _)
      (h3.bind (M₂ := fun _ => _)
        (h4.bind (M₂ := fun _ => _)
          (h5.bind (M₂ := fun _ => _) h6))))
  exact hall.mono (by omega)

end Papers.toc_v013a004
