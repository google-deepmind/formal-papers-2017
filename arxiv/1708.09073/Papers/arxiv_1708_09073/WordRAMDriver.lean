module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arlen Cox, Jason Leasure, "Model Checking
   Regular Language Constraints", arXiv:1708.09073, https://arxiv.org/abs/1708.09073. Original
   paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1708_09073.WordRAMCompile
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Compositional Word-RAM Token-Loop Driver (`exec_regex`, `exec_smt`)

This module proves the compositional multi-iteration specifications of the outer RPN token loop
(`stepLoopBody d`) by structural induction on `RegularExpression (Fin d)` (`exec_regex`) and
`SingleSmtFormula (Fin d)` (`exec_smt`) via `IterExec`, for **Theorem 1
(`polynomial_time_encoding`)** of Cox and Leasure, *Model Checking Regular Language Constraints*
(`arXiv:1708.09073`).

## Main definitions

* `Papers.arxiv_1708_09073.IterExec`: compositional multi-iteration relation for `Code.loop`.
* `Papers.arxiv_1708_09073.smtStepBudget`: uniform per-token polynomial instruction budget.

## Main results

* `Papers.arxiv_1708_09073.IterExec.to_loop`: converts `IterExec` plus exit condition into
  `ExecWithin` for `Code.loop`.
* `Papers.arxiv_1708_09073.exec_regex`, `Papers.arxiv_1708_09073.exec_smt`.
-/

public section

namespace Papers.arxiv_1708_09073

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.WordRAM

/-! ### Compositional Loop-Iteration Relation -/

/-- Compositional multi-iteration relation for a Word-RAM `while` loop `Code.loop cond body`. -/
inductive IterExec (w : ℕ) (cond : Cond 26) (body : Code .standard 26) :
    Data 26 → Data 26 → ℕ → Prop
  /-- Zero iterations take `0` instructions. -/
  | refl (x : Data 26) : IterExec w cond body x x 0
  /-- One satisfied loop guard and body execution followed by further iterations. -/
  | step {x y z : Data 26} {T₁ T₂ : ℕ}
      (hc : cond.Holds x) (h₁ : ExecWithin w body x y T₁)
      (h₂ : IterExec w cond body y z T₂) :
      IterExec w cond body x z (T₁ + T₂ + 2)
  /-- Weakening the instruction budget. -/
  | mono {x y : Data 26} {T₁ T₂ : ℕ}
      (h : IterExec w cond body x y T₁) (hle : T₁ ≤ T₂) :
      IterExec w cond body x y T₂

/-- A single satisfied loop-body execution forms an `IterExec` with budget `T + 2`. -/
theorem IterExec.single {w : ℕ} {cond : Cond 26} {body : Code .standard 26}
    {x y : Data 26} {T : ℕ} (hc : cond.Holds x) (h : ExecWithin w body x y T) :
    IterExec w cond body x y (T + 2) :=
  (IterExec.step hc h (IterExec.refl y)).mono (by omega)

/-- Sequential composition of `IterExec` runs adds instruction budgets. -/
theorem IterExec.trans {w : ℕ} {cond : Cond 26} {body : Code .standard 26}
    {x y z : Data 26} {T₁ T₂ : ℕ}
    (h₁ : IterExec w cond body x y T₁) (h₂ : IterExec w cond body y z T₂) :
    IterExec w cond body x z (T₁ + T₂) := by
  induction h₁ with
  | refl => exact h₂.mono (by omega)
  | step hc hstep _ ih => exact (IterExec.step hc hstep (ih h₂)).mono (by omega)
  | mono _ hle ih => exact (ih h₂).mono (by omega)

/-- An `IterExec` ending in a state where `cond` fails compiles to `ExecWithin` on `Code.loop`. -/
theorem IterExec.to_loop {w : ℕ} {cond : Cond 26} {body : Code .standard 26}
    {x y : Data 26} {T : ℕ} (h : IterExec w cond body x y T) (hstop : ¬ cond.Holds y) :
    ExecWithin w (.loop cond body) x y (T + 2) := by
  induction h with
  | refl => exact ExecWithin.loop_exit hstop
  | step hc hstep _ ih => exact (ExecWithin.loop_iter hc hstep (ih hstop)).mono (by omega)
  | mono _ hle ih => exact (ih hstop).mono (by omega)

/-! ### Preservation Helper for Adjacent ε-NFA Intervals -/

private theorem holdsEpsInterval_preserve_below {d L lo : ℕ} {E₁ E₂ : FinEpsNFA (Fin d)}
    {m₁ m₂ : ℕ → ℕ} (hE₁ : HoldsEpsInterval d L lo m₁ E₁)
    (hE₂ : HoldsEpsInterval d L (lo + E₁.stateCount) m₂ E₂)
    (hZ₂ : EpsZeroFrom d L (lo + E₁.stateCount + E₂.stateCount) m₂)
    (hstart : ∀ u < lo + E₁.stateCount, m₂ (baseStart L + u) = m₁ (baseStart L + u))
    (hacc : ∀ u < lo + E₁.stateCount, m₂ (baseAcc L + u) = m₁ (baseAcc L + u))
    (heps : ∀ u < lo + E₁.stateCount, ∀ v < lo + E₁.stateCount,
      m₂ (baseEps L + u * stride L + v) = m₁ (baseEps L + u * stride L + v))
    (hstep : ∀ u < lo + E₁.stateCount, ∀ a < d, ∀ v < lo + E₁.stateCount,
      m₂ (baseStep L + (u * d + a) * stride L + v) =
        m₁ (baseStep L + (u * d + a) * stride L + v)) :
    HoldsEpsInterval d L lo m₂ E₁ := by
  refine ⟨hE₁.hhi,
    fun i => (hstart _ (by omega)).trans (hE₁.hstart i),
    fun i => (hacc _ (by omega)).trans (hE₁.hacc i),
    fun i j => (heps _ (by omega) _ (by omega)).trans (hE₁.heps i j),
    fun i a j => (hstep _ (by omega) a.val a.isLt _ (by omega)).trans (hE₁.hstep i a j),
    ?_, ?_⟩
  · intro u v hu hv h1 h2
    by_cases hv1 : v < lo + E₁.stateCount
    · exact ⟨(heps u h1.2 v hv1).trans (hE₁.heps_out u v hu hv h1 h2).1,
        (heps v hv1 u h1.2).trans (hE₁.heps_out u v hu hv h1 h2).2⟩
    · by_cases hv2 : v < lo + E₁.stateCount + E₂.stateCount
      · have h := hE₂.heps_out v u hv hu ⟨by omega, hv2⟩ (by omega)
        exact ⟨h.2, h.1⟩
      · exact ⟨hZ₂.heps u v hu hv (.inr (by omega)), hZ₂.heps v u hv hu (.inl (by omega))⟩
  · intro u a v hu ha hv h1 h2
    by_cases hv1 : v < lo + E₁.stateCount
    · exact ⟨(hstep u h1.2 a ha v hv1).trans (hE₁.hstep_out u a v hu ha hv h1 h2).1,
        (hstep v hv1 a ha u h1.2).trans (hE₁.hstep_out u a v hu ha hv h1 h2).2⟩
    · by_cases hv2 : v < lo + E₁.stateCount + E₂.stateCount
      · have h := hE₂.hstep_out v a u hv ha hu ⟨by omega, hv2⟩ (by omega)
        exact ⟨h.2, h.1⟩
      · exact ⟨hZ₂.hstep u a v hu ha hv (.inr (by omega)),
          hZ₂.hstep v a u hv ha hu (.inl (by omega))⟩

/-! ### Compositional Regular-Expression Compilation (`exec_regex`) -/

/-- Per-token quadratic instruction budget for compiling `RegularExpression (Fin d)`. -/
@[expose] def reStepBudget (L : ℕ) : ℕ := 40 * stride L * stride L + 100

private theorem reStepBudget_concat_le {L n₁ n₂ : ℕ} (hL : 2 ≤ L)
    (h1 : n₁ ≤ stride L) (h2 : n₂ ≤ stride L) :
    n₁ * (11 * n₂ + 12) + 7 * n₂ + 26 + 30 + 2 ≤ reStepBudget L := by
  have hS : 4 ≤ stride L := by rw [stride_eq_two_mul]; omega
  have hmul : n₁ * (11 * n₂ + 12) ≤ stride L * (11 * stride L + 12) :=
    Nat.mul_le_mul h1 (by omega)
  have hlin : 19 * stride L ≤ 5 * (stride L * stride L) := by nlinarith
  have hring : stride L * (11 * stride L + 12) + 7 * stride L =
      11 * (stride L * stride L) + 19 * stride L := by ring
  unfold reStepBudget
  have hring2 : 40 * stride L * stride L = 40 * (stride L * stride L) := by ring
  omega

private theorem reStepBudget_union_le {L n : ℕ} (hL : 2 ≤ L) (hn : n ≤ stride L) :
    24 * n + 32 + 25 + 2 ≤ reStepBudget L := by
  have hS : 4 ≤ stride L := by rw [stride_eq_two_mul]; omega
  unfold reStepBudget
  have : 24 * stride L ≤ 40 * stride L * stride L := by nlinarith
  omega

private theorem reStepBudget_star_le {L n : ℕ} (hL : 2 ≤ L) (hn : n ≤ stride L) :
    24 * n + 28 + 35 + 2 ≤ reStepBudget L := by
  have hS : 4 ≤ stride L := by rw [stride_eq_two_mul]; omega
  unfold reStepBudget
  have : 24 * stride L ≤ 40 * stride L * stride L := by nlinarith
  omega

/-- Compositional Word-RAM compilation of `regexToRPN r` into `HoldsEpsInterval (reToFinEpsNFA r)`
on `[lo, lo + reStateCount r)`. -/
theorem exec_regex {d L w : ℕ} (r : RegularExpression (Fin d)) :
    ∀ {idx lo sp : ℕ} {x : Data 26},
      2 ≤ L → Fits w (maxVal d L) → RegsOk d L x →
      x.regs rIdx = idx → idx + regexSize r ≤ L →
      x.regs rNextSt = lo → lo + reStateCount r ≤ stride L →
      x.regs rSp = sp → sp + regexSize r ≤ L →
      Block.HoldsList (1 + idx) (regexToRPN r) x.mem →
      EpsZeroFrom d L lo x.mem →
      ∃ y, IterExec w (.lt rIdx rL) (stepLoopBody d) x y (regexSize r * reStepBudget L) ∧
        RegsOk d L y ∧ y.regs rOutPos = x.regs rOutPos ∧
        y.regs rIdx = idx + regexSize r ∧
        y.regs rNextSt = lo + reStateCount r ∧
        y.regs rSp = sp + 1 ∧
        y.mem (baseStkLo L + sp) = lo ∧
        y.mem (baseStkLen L + sp) = reStateCount r ∧
        HoldsEpsInterval d L lo y.mem (reToFinEpsNFA r) ∧
        EpsZeroFrom d L (lo + reStateCount r) y.mem ∧
        (∀ a, a < baseStkLo L ∨ baseReach d L ≤ a → y.mem a = x.mem a) ∧
        (∀ i < sp, y.mem (baseStkLo L + i) = x.mem (baseStkLo L + i) ∧
          y.mem (baseStkLen L + i) = x.mem (baseStkLen L + i)) ∧
        (∀ u < lo, y.mem (baseStart L + u) = x.mem (baseStart L + u) ∧
          y.mem (baseAcc L + u) = x.mem (baseAcc L + u)) ∧
        (∀ u < lo, ∀ v < lo,
          y.mem (baseEps L + u * stride L + v) = x.mem (baseEps L + u * stride L + v)) ∧
        (∀ u < lo, ∀ a < d, ∀ v < lo,
          y.mem (baseStep L + (u * d + a) * stride L + v) =
            x.mem (baseStep L + (u * d + a) * stride L + v)) := by
  induction r with
  | zero =>
    intro idx lo sp x hL hfit hregs hidx hidxL hnext hbound hsp hspL hin hzero
    simp only [reStateCount_zero] at hbound
    have htok : x.mem (1 + idx) = 0 := by
      rw [regexToRPN_zero] at hin; simpa using hin.get 0 (by simp)
    have hlt1 := baseStkLo_lt_baseStkLen (L := L) (sp := sp) (by rw [regexSize_zero] at hspL; omega)
    have hlt2 := baseStkLen_lt_baseStart (L := L) (sp := sp) (by rw [regexSize_zero] at hspL; omega)
    have hba : baseAcc L = baseStart L + stride L := rfl
    have hbe : baseEps L = baseAcc L + stride L := rfl
    have hbs : baseStep L = baseEps L + stride L * stride L := rfl
    have hbr : baseReach d L = baseStep L + stride L * d * stride L := rfl
    have hcond : Cond.Holds (.lt rIdx rL) x := by
      simp only [Cond.Holds, hidx, hregs.hL]; rw [regexSize_zero] at hidxL; omega
    obtain ⟨z, hzExec, hzIdx, y, hPy, hzRegs, hzMem⟩ := exec_stepLoopBody_zero (d := d) hL hfit
      hidx (by rw [regexSize_zero] at hidxL; omega) htok (fun x' hx'r hx'm => by
        obtain ⟨y, hyE, hyR, hyO, hyN, hyS, hyI, hlo, hln, hI, hZ, hfr⟩ :=
          exec_stepZero (d := d) (L := L) (lo := lo) (sp := sp) hL hfit
            (hregs.of_preserves fun r hr => hx'r r (by omega))
            ((hx'r rNextSt (by decide)).trans hnext) ((hx'r rSp (by decide)).trans hsp)
            hbound (by rw [regexSize_zero] at hspL; omega)
            (by rw [hx'm]; exact hzero)
        exact ⟨y, hyE, hyI.trans ((hx'r rIdx (by decide)).trans hidx),
          And.intro hyR (And.intro (hyO.trans (hx'r rOutPos (by decide)))
            (And.intro hyN (And.intro hyS (And.intro hlo (And.intro hln
              (And.intro hI (And.intro hZ
                (fun a h1 h2 h3 => (hfr a h1 h2 h3).trans (by rw [hx'm])))))))))⟩)
    rcases hPy with ⟨hyR, hyO, hyN, hyS, hlo, hln, hI, hZ, hfr⟩
    refine ⟨z, (IterExec.single hcond hzExec).mono (by rw [regexSize_zero]; simp [reStepBudget]),
      hyR.of_preserves (fun r hr => hzRegs r (by omega)),
      (hzRegs rOutPos (by decide)).trans hyO, hzIdx,
      (hzRegs rNextSt (by decide)).trans hyN, (hzRegs rSp (by decide)).trans hyS,
      by rw [hzMem]; exact hlo, by rw [hzMem]; exact hln,
      by rw [hzMem]; exact hI, by rw [hzMem]; exact hZ,
      fun a ha => by
        rw [hzMem]
        have h1 : a ≠ baseStart L + lo := by rcases ha with h | h <;> omega
        have h2 : a ≠ baseStkLo L + sp := by rcases ha with h | h <;> omega
        have h3 : a ≠ baseStkLen L + sp := by rcases ha with h | h <;> omega
        exact hfr a h1 h2 h3,
      fun i hi => by
        rw [hzMem]
        exact ⟨hfr _ (by omega) (by omega) (by omega), hfr _ (by omega) (by omega) (by omega)⟩,
      fun u hu => by
        rw [hzMem]
        exact ⟨hfr _ (by omega) (by omega) (by omega), hfr _ (by omega) (by omega) (by omega)⟩,
      fun u _ v _ => by rw [hzMem]; exact hfr _ (by omega) (by omega) (by omega),
      fun u _ a _ v _ => by rw [hzMem]; exact hfr _ (by omega) (by omega) (by omega)⟩
  | epsilon =>
    intro idx lo sp x hL hfit hregs hidx hidxL hnext hbound hsp hspL hin hzero
    simp only [reStateCount_epsilon] at hbound
    have htok : x.mem (1 + idx) = 1 := by
      rw [regexToRPN_epsilon] at hin; simpa using hin.get 0 (by simp)
    have hlt1 := baseStkLo_lt_baseStkLen (L := L) (sp := sp)
      (by rw [regexSize_epsilon] at hspL; omega)
    have hlt2 := baseStkLen_lt_baseStart (L := L) (sp := sp)
      (by rw [regexSize_epsilon] at hspL; omega)
    have hba : baseAcc L = baseStart L + stride L := rfl
    have hbe : baseEps L = baseAcc L + stride L := rfl
    have hbs : baseStep L = baseEps L + stride L * stride L := rfl
    have hbr : baseReach d L = baseStep L + stride L * d * stride L := rfl
    have hcond : Cond.Holds (.lt rIdx rL) x := by
      simp only [Cond.Holds, hidx, hregs.hL]; rw [regexSize_epsilon] at hidxL; omega
    obtain ⟨z, hzExec, hzIdx, y, hPy, hzRegs, hzMem⟩ := exec_stepLoopBody_eps (d := d) hL hfit
      hidx (by rw [regexSize_epsilon] at hidxL; omega) htok (fun x' hx'r hx'm => by
        obtain ⟨y, hyE, hyR, hyO, hyN, hyS, hyI, hlo, hln, hI, hZ, hfr⟩ :=
          exec_stepEps (d := d) (L := L) (lo := lo) (sp := sp) hL hfit
            (hregs.of_preserves fun r hr => hx'r r (by omega))
            ((hx'r rNextSt (by decide)).trans hnext) ((hx'r rSp (by decide)).trans hsp)
            hbound (by rw [regexSize_epsilon] at hspL; omega)
            (by rw [hx'm]; exact hzero)
        exact ⟨y, hyE, hyI.trans ((hx'r rIdx (by decide)).trans hidx),
          And.intro hyR (And.intro (hyO.trans (hx'r rOutPos (by decide)))
            (And.intro hyN (And.intro hyS (And.intro hlo (And.intro hln
              (And.intro hI (And.intro hZ
                (fun a h1 h2 h3 h4 => (hfr a h1 h2 h3 h4).trans (by rw [hx'm])))))))))⟩)
    rcases hPy with ⟨hyR, hyO, hyN, hyS, hlo, hln, hI, hZ, hfr⟩
    refine ⟨z, (IterExec.single hcond hzExec).mono (by rw [regexSize_epsilon]; simp [reStepBudget]),
      hyR.of_preserves (fun r hr => hzRegs r (by omega)),
      (hzRegs rOutPos (by decide)).trans hyO, hzIdx,
      (hzRegs rNextSt (by decide)).trans hyN, (hzRegs rSp (by decide)).trans hyS,
      by rw [hzMem]; exact hlo, by rw [hzMem]; exact hln,
      by rw [hzMem]; exact hI, by rw [hzMem]; exact hZ,
      fun a ha => by
        rw [hzMem]
        have h1 : a ≠ baseStart L + lo := by rcases ha with h | h <;> omega
        have h2 : a ≠ baseAcc L + lo := by rcases ha with h | h <;> omega
        have h3 : a ≠ baseStkLo L + sp := by rcases ha with h | h <;> omega
        have h4 : a ≠ baseStkLen L + sp := by rcases ha with h | h <;> omega
        exact hfr a h1 h2 h3 h4,
      fun i hi => by
        rw [hzMem]
        exact ⟨hfr _ (by omega) (by omega) (by omega) (by omega),
          hfr _ (by omega) (by omega) (by omega) (by omega)⟩,
      fun u hu => by
        rw [hzMem]
        exact ⟨hfr _ (by omega) (by omega) (by omega) (by omega),
          hfr _ (by omega) (by omega) (by omega) (by omega)⟩,
      fun u _ v _ => by rw [hzMem]; exact hfr _ (by omega) (by omega) (by omega) (by omega),
      fun u _ a _ v _ => by rw [hzMem]; exact hfr _ (by omega) (by omega) (by omega) (by omega)⟩
  | char a =>
    intro idx lo sp x hL hfit hregs hidx hidxL hnext hbound hsp hspL hin hzero
    simp only [reStateCount_char] at hbound
    have htok : x.mem (1 + idx) = 9 + a.val := by
      simpa [regexToRPN_char] using hin.get 0 (by simp [regexToRPN_char])
    have hlt1 := baseStkLo_lt_baseStkLen (L := L) (sp := sp) (by rw [regexSize_char] at hspL; omega)
    have hlt2 := baseStkLen_lt_baseStart (L := L) (sp := sp) (by rw [regexSize_char] at hspL; omega)
    have hba : baseAcc L = baseStart L + stride L := rfl
    have hbe : baseEps L = baseAcc L + stride L := rfl
    have hbs : baseStep L = baseEps L + stride L * stride L := rfl
    have hbr : baseReach d L = baseStep L + stride L * d * stride L := rfl
    have hstp_lt_r : baseStep L + (lo * d + a.val) * stride L + (lo + 1) < baseReach d L := by
      have h1 : (lo + 1) * d ≤ stride L * d := Nat.mul_le_mul_right d (by omega)
      have h2 : (lo + 1) * d = lo * d + d := by ring
      have h3 : (lo * d + a.val + 1) * stride L ≤ stride L * d * stride L :=
        Nat.mul_le_mul_right _ (by have := a.isLt; omega)
      have h4 : (lo * d + a.val + 1) * stride L = (lo * d + a.val) * stride L + stride L := by ring
      omega
    have hcond : Cond.Holds (.lt rIdx rL) x := by
      simp only [Cond.Holds, hidx, hregs.hL]; rw [regexSize_char] at hidxL; omega
    obtain ⟨z, hzExec, hzIdx, y, hPy, hzRegs, hzMem⟩ := exec_stepLoopBody_char (a := a) hL hfit
      hidx (by rw [regexSize_char] at hidxL; omega) htok (fun x' hx'r hx't hx'm => by
        obtain ⟨y, hyE, hyR, hyO, hyN, hyS, hyI, hlo, hln, hI, hZ, hfr⟩ :=
          exec_stepChar (a := a) (L := L) (lo := lo) (sp := sp) hL hfit
            (hregs.of_preserves fun r hr => hx'r r (by omega)) hx't
            ((hx'r rNextSt (by decide)).trans hnext) ((hx'r rSp (by decide)).trans hsp)
            hbound (by rw [regexSize_char] at hspL; omega)
            (by rw [hx'm]; exact hzero)
        exact ⟨y, hyE, hyI.trans ((hx'r rIdx (by decide)).trans hidx),
          And.intro hyR (And.intro (hyO.trans (hx'r rOutPos (by decide)))
            (And.intro hyN (And.intro hyS (And.intro hlo (And.intro hln
              (And.intro hI (And.intro hZ
                (fun addr h1 h2 h3 h4 h5 =>
                  (hfr addr h1 h2 h3 h4 h5).trans (by rw [hx'm])))))))))⟩)
    rcases hPy with ⟨hyR, hyO, hyN, hyS, hlo, hln, hI, hZ, hfr⟩
    refine ⟨z, (IterExec.single hcond hzExec).mono (by simp [regexSize_char, reStepBudget]),
      hyR.of_preserves (fun r hr => hzRegs r (by omega)),
      (hzRegs rOutPos (by decide)).trans hyO, hzIdx,
      (hzRegs rNextSt (by decide)).trans hyN, (hzRegs rSp (by decide)).trans hyS,
      by rw [hzMem]; exact hlo, by rw [hzMem]; exact hln,
      by rw [hzMem]; exact hI, by rw [hzMem]; exact hZ,
      fun addr ha => by
        rw [hzMem]
        have h1 : addr ≠ baseStart L + lo := by rcases ha with h | h <;> omega
        have h2 : addr ≠ baseAcc L + (lo + 1) := by rcases ha with h | h <;> omega
        have h3 : addr ≠ baseStep L + (lo * d + a.val) * stride L + (lo + 1) := by
          rcases ha with h | h <;> omega
        have h4 : addr ≠ baseStkLo L + sp := by rcases ha with h | h <;> omega
        have h5 : addr ≠ baseStkLen L + sp := by rcases ha with h | h <;> omega
        exact hfr addr h1 h2 h3 h4 h5,
      fun i hi => by
        rw [hzMem]
        exact ⟨hfr _ (by omega) (by omega) (by omega) (by omega) (by omega),
          hfr _ (by omega) (by omega) (by omega) (by omega) (by omega)⟩,
      fun u hu => by
        rw [hzMem]
        exact ⟨hfr _ (by omega) (by omega) (by omega) (by omega) (by omega),
          hfr _ (by omega) (by omega) (by omega) (by omega) (by omega)⟩,
      fun u hu v hv => by
        rw [hzMem]
        have hlt_s : baseEps L + u * stride L + v < baseStep L := by
          have : (u + 1) * stride L ≤ stride L * stride L :=
            Nat.mul_le_mul_right _ (by omega)
          have : (u + 1) * stride L = u * stride L + stride L := by ring
          omega
        exact hfr _ (by omega) (by omega) (by omega) (by omega) (by omega),
      fun u hu b hb v hv => by
        rw [hzMem]
        have hne_st : baseStep L + (u * d + b) * stride L + v ≠
            baseStep L + (lo * d + a.val) * stride L + (lo + 1) := by
          have := idx3_ne (S := stride L) (u₁ := u) (u₂ := lo) (v₁ := v) (v₂ := lo + 1)
            hb a.isLt (by omega) (by omega) (.inl (by omega))
          omega
        exact hfr _ (by omega) (by omega) hne_st (by omega) (by omega)⟩
  | plus P Q ihP ihQ =>
    intro idx lo sp x hL hfit hregs hidx hidxL hnext hbound hsp hspL hin hzero
    rw [regexToRPN_plus] at hin
    rw [Block.holdsList_append_iff, Block.holdsList_append_iff] at hin
    rcases hin with ⟨⟨hinP, hinQ⟩, hin2⟩
    rw [length_regexToRPN] at hinQ
    rw [List.length_append, length_regexToRPN, length_regexToRPN] at hin2
    have hPpos := regexSize_pos P
    have hQpos := regexSize_pos Q
    have hscP : (reToFinEpsNFA P).stateCount = reStateCount P := reToFinEpsNFA_stateCount P
    have hscQ : (reToFinEpsNFA Q).stateCount = reStateCount Q := reToFinEpsNFA_stateCount Q
    rw [regexSize_plus] at hidxL hspL
    rw [reStateCount_plus] at hbound
    obtain ⟨y₁, hIt₁, hry₁, hy₁O, hy₁I, hy₁N, hy₁S, hy₁Lo, hy₁Ln, hEP₁, hZ₁,
      hfr₁A, hfr₁Stk, hfr₁St, hfr₁Eps, hfr₁Stp⟩ :=
      ihP hL hfit hregs hidx (by omega) hnext (by omega) hsp (by omega) hinP hzero
    have hinQ₁ : Block.HoldsList (1 + (idx + regexSize P)) (regexToRPN Q) y₁.mem := by
      have hinQ' : Block.HoldsList (1 + (idx + regexSize P)) (regexToRPN Q) x.mem := by
        simpa only [Nat.add_assoc] using hinQ
      exact hinQ'.frame (fun a _ ha2 => hfr₁A a (.inl (by
        rw [length_regexToRPN] at ha2; rw [baseStkLo_eq_succ]; omega)))
    obtain ⟨y₂, hIt₂, hry₂, hy₂O, hy₂I, hy₂N, hy₂S, hy₂Lo, hy₂Ln, hEQ₂, hZ₂,
      hfr₂A, hfr₂Stk, hfr₂St, hfr₂Eps, hfr₂Stp⟩ :=
      ihQ hL hfit hry₁ hy₁I (by omega) hy₁N (by omega) hy₁S (by omega) hinQ₁ hZ₁
    have hEP₂ : HoldsEpsInterval d L lo y₂.mem (reToFinEpsNFA P) :=
      holdsEpsInterval_preserve_below hEP₁ (by simpa [hscP] using hEQ₂)
        (by simpa [hscP, hscQ, Nat.add_assoc] using hZ₂)
        (fun u hu => (hfr₂St u (by omega)).1) (fun u hu => (hfr₂St u (by omega)).2)
        (fun u hu v hv => hfr₂Eps u (by omega) v (by omega))
        (fun u hu a ha v hv => hfr₂Stp u (by omega) a ha v (by omega))
    have htok2 : y₂.mem (1 + (idx + regexSize P + regexSize Q)) = 2 := by
      have hx2 : x.mem (1 + (idx + regexSize P + regexSize Q)) = 2 := by
        have := hin2.get 0 (by simp)
        simpa [Nat.add_assoc] using this
      exact (hfr₂A _ (.inl (by rw [baseStkLo_eq_succ]; omega))).trans
        ((hfr₁A _ (.inl (by rw [baseStkLo_eq_succ]; omega))).trans hx2)
    have hcond : Cond.Holds (.lt rIdx rL) y₂ := by
      simp only [Cond.Holds, hy₂I, hry₂.hL]; omega
    have hy₂Stk0 : y₂.mem (baseStkLo L + sp) = lo :=
      (hfr₂Stk sp (by omega)).1.trans hy₁Lo
    obtain ⟨z, hzExec, hzIdx, y₃, hPy₃, hzRegs, hzMem⟩ := exec_stepLoopBody_plus (d := d) hL hfit
      hy₂I (by omega) htok2 (fun x' hx'r hx'm => by
        obtain ⟨y₃, hy₃E, hy₃R, hy₃O, hy₃N, hy₃S, hy₃I, hlo, hln, hI, hZ, hfrA, hfrLo, hfrEps⟩ :=
          exec_stepPlus (E₁ := reToFinEpsNFA P) (E₂ := reToFinEpsNFA Q) (lo := lo) (sp := sp)
            hL hfit (hry₂.of_preserves fun r hr => hx'r r (by omega))
            ((hx'r rNextSt (by decide)).trans (by rw [hy₂N, hscP, hscQ]))
            ((hx'r rSp (by decide)).trans (by rw [hy₂S]))
            (by rw [hscP, hscQ]; omega) (by omega) (by rw [hx'm]; exact hy₂Stk0)
            (by rw [hx'm]; exact hEP₂) (by rw [hx'm, hscP]; exact hEQ₂)
            (by rw [hx'm, hscP, hscQ]; exact hZ₂)
        exact ⟨y₃, hy₃E, hy₃I.trans ((hx'r rIdx (by decide)).trans hy₂I),
          And.intro hy₃R (And.intro (hy₃O.trans (hx'r rOutPos (by decide)))
            (And.intro hy₃N (And.intro hy₃S (And.intro hlo (And.intro hln
              (And.intro hI (And.intro hZ
                (And.intro (fun a ha => (hfrA a ha).trans (by rw [hx'm]))
                  (And.intro (hx'm ▸ hfrLo) (hx'm ▸ hfrEps))))))))))⟩)
    rcases hPy₃ with ⟨hy₃R, hy₃O, hy₃N, hy₃S, hlo, hln, hI, hZ, hfr₃A, hfr₃Lo, hfr₃Eps⟩
    have hstep_le_reach : baseStep L ≤ baseReach d L := by rw [baseReach_eq_add_trans]; omega
    have hstk_lt_st : baseStkLo L ≤ baseStart L := by
      rw [baseStkLo_eq_succ, baseStart_eq_three_mul_succ]; omega
    have htime :=
      reStepBudget_union_le (L := L) (n := reStateCount P + reStateCount Q) hL (by omega)
    have hadd_t : regexSize P * reStepBudget L + regexSize Q * reStepBudget L + reStepBudget L =
        (1 + regexSize P + regexSize Q) * reStepBudget L := by ring
    refine ⟨z, (hIt₁.trans (hIt₂.trans (IterExec.single hcond hzExec))).mono (by
        rw [regexSize_plus]; rw [hscP, hscQ] at *; omega),
      hy₃R.of_preserves (fun r hr => hzRegs r (by omega)),
      ((hzRegs rOutPos (by decide)).trans hy₃O).trans (hy₂O.trans hy₁O),
      by rw [hzIdx, regexSize_plus]; omega,
      by rw [(hzRegs rNextSt (by decide)).trans hy₃N, hscP, hscQ, reStateCount_plus]; omega,
      (hzRegs rSp (by decide)).trans hy₃S,
      by rw [hzMem]; exact hlo,
      by rw [hzMem, hln, hscP, hscQ]; rfl,
      by rw [hzMem]; exact hI,
      by rw [hzMem, reStateCount_plus]; simpa only [hscP, hscQ, Nat.add_assoc] using hZ,
      fun a ha => by
        rw [hzMem]
        have h3 : y₃.mem a = y₂.mem a := by
          rcases ha with h | h
          · have hlt := baseStkLo_lt_baseStkLen (L := L) (sp := sp) (by omega)
            exact hfr₃A a (.inl ⟨by omega, by omega⟩)
          · exact hfr₃A a (.inr (by omega))
        exact h3.trans ((hfr₂A a ha).trans (hfr₁A a ha)),
      fun i hi => by
        rw [hzMem]
        have hlt1 := baseStkLo_lt_baseStkLen (L := L) (sp := i) (by omega)
        have hlt2 := baseStkLen_lt_baseStart (L := L) (sp := i) (by omega)
        exact ⟨(hfr₃A _ (.inl ⟨by omega, by omega⟩)).trans
            ((hfr₂Stk i (by omega)).1.trans (hfr₁Stk i hi).1),
          (hfr₃A _ (.inl ⟨by omega, by omega⟩)).trans
            ((hfr₂Stk i (by omega)).2.trans (hfr₁Stk i hi).2)⟩,
      fun u hu => by
        rw [hzMem]
        exact ⟨(hfr₃Lo u hu).1.trans ((hfr₂St u (by omega)).1.trans (hfr₁St u hu).1),
          (hfr₃Lo u hu).2.trans ((hfr₂St u (by omega)).2.trans (hfr₁St u hu).2)⟩,
      fun u hu v hv => by
        rw [hzMem]
        exact (hfr₃Eps u v hu hv).trans
          ((hfr₂Eps u (by omega) v (by omega)).trans (hfr₁Eps u hu v hv)),
      fun u hu a ha v hv => by
        rw [hzMem]
        exact (hfr₃A _ (.inr (by omega))).trans
          ((hfr₂Stp u (by omega) a ha v (by omega)).trans (hfr₁Stp u hu a ha v hv))⟩
  | comp P Q ihP ihQ =>
    intro idx lo sp x hL hfit hregs hidx hidxL hnext hbound hsp hspL hin hzero
    rw [regexToRPN_comp] at hin
    rw [Block.holdsList_append_iff, Block.holdsList_append_iff] at hin
    rcases hin with ⟨⟨hinP, hinQ⟩, hin3⟩
    rw [length_regexToRPN] at hinQ
    rw [List.length_append, length_regexToRPN, length_regexToRPN] at hin3
    have hPpos := regexSize_pos P
    have hQpos := regexSize_pos Q
    have hscP : (reToFinEpsNFA P).stateCount = reStateCount P := reToFinEpsNFA_stateCount P
    have hscQ : (reToFinEpsNFA Q).stateCount = reStateCount Q := reToFinEpsNFA_stateCount Q
    rw [regexSize_comp] at hidxL hspL
    rw [reStateCount_comp] at hbound
    obtain ⟨y₁, hIt₁, hry₁, hy₁O, hy₁I, hy₁N, hy₁S, hy₁Lo, hy₁Ln, hEP₁, hZ₁,
      hfr₁A, hfr₁Stk, hfr₁St, hfr₁Eps, hfr₁Stp⟩ :=
      ihP hL hfit hregs hidx (by omega) hnext (by omega) hsp (by omega) hinP hzero
    have hinQ₁ : Block.HoldsList (1 + (idx + regexSize P)) (regexToRPN Q) y₁.mem := by
      have hinQ' : Block.HoldsList (1 + (idx + regexSize P)) (regexToRPN Q) x.mem := by
        simpa only [Nat.add_assoc] using hinQ
      exact hinQ'.frame (fun a _ ha2 => hfr₁A a (.inl (by
        rw [length_regexToRPN] at ha2; rw [baseStkLo_eq_succ]; omega)))
    obtain ⟨y₂, hIt₂, hry₂, hy₂O, hy₂I, hy₂N, hy₂S, hy₂Lo, hy₂Ln, hEQ₂, hZ₂,
      hfr₂A, hfr₂Stk, hfr₂St, hfr₂Eps, hfr₂Stp⟩ :=
      ihQ hL hfit hry₁ hy₁I (by omega) hy₁N (by omega) hy₁S (by omega) hinQ₁ hZ₁
    have hEP₂ : HoldsEpsInterval d L lo y₂.mem (reToFinEpsNFA P) :=
      holdsEpsInterval_preserve_below hEP₁ (by simpa [hscP] using hEQ₂)
        (by simpa [hscP, hscQ, Nat.add_assoc] using hZ₂)
        (fun u hu => (hfr₂St u (by omega)).1) (fun u hu => (hfr₂St u (by omega)).2)
        (fun u hu v hv => hfr₂Eps u (by omega) v (by omega))
        (fun u hu a ha v hv => hfr₂Stp u (by omega) a ha v (by omega))
    have htok3 : y₂.mem (1 + (idx + regexSize P + regexSize Q)) = 3 := by
      have hx3 : x.mem (1 + (idx + regexSize P + regexSize Q)) = 3 := by
        have := hin3.get 0 (by simp)
        simpa [Nat.add_assoc] using this
      exact (hfr₂A _ (.inl (by rw [baseStkLo_eq_succ]; omega))).trans
        ((hfr₁A _ (.inl (by rw [baseStkLo_eq_succ]; omega))).trans hx3)
    have hcond : Cond.Holds (.lt rIdx rL) y₂ := by
      simp only [Cond.Holds, hy₂I, hry₂.hL]; omega
    have hy₂Stk0 : y₂.mem (baseStkLo L + sp) = lo :=
      (hfr₂Stk sp (by omega)).1.trans hy₁Lo
    obtain ⟨z, hzExec, hzIdx, y₃, hPy₃, hzRegs, hzMem⟩ := exec_stepLoopBody_comp (d := d) hL hfit
      hy₂I (by omega) htok3 (fun x' hx'r hx'm => by
        obtain ⟨y₃, hy₃E, hy₃R, hy₃O, hy₃N, hy₃S, hy₃I, hlo, hln, hI, hZ, hfrA, hfrLo, hfrEps⟩ :=
          exec_stepComp (E₁ := reToFinEpsNFA P) (E₂ := reToFinEpsNFA Q) (lo := lo) (sp := sp)
            hL hfit (hry₂.of_preserves fun r hr => hx'r r (by omega))
            ((hx'r rNextSt (by decide)).trans (by rw [hy₂N, hscP, hscQ]))
            ((hx'r rSp (by decide)).trans (by rw [hy₂S]))
            (by rw [hscP, hscQ]; omega) (by omega) (by rw [hx'm]; exact hy₂Stk0)
            (by rw [hx'm, hscP]; exact hy₂Lo)
            (by rw [hx'm]; exact hEP₂) (by rw [hx'm, hscP]; exact hEQ₂)
            (by rw [hx'm, hscP, hscQ]; exact hZ₂)
        exact ⟨y₃, hy₃E, hy₃I.trans ((hx'r rIdx (by decide)).trans hy₂I),
          And.intro hy₃R (And.intro (hy₃O.trans (hx'r rOutPos (by decide)))
            (And.intro hy₃N (And.intro hy₃S (And.intro hlo (And.intro hln
              (And.intro hI (And.intro hZ
                (And.intro (fun a ha => (hfrA a ha).trans (by rw [hx'm]))
                  (And.intro (hx'm ▸ hfrLo) (hx'm ▸ hfrEps))))))))))⟩)
    rcases hPy₃ with ⟨hy₃R, hy₃O, hy₃N, hy₃S, hlo, hln, hI, hZ, hfr₃A, hfr₃Lo, hfr₃Eps⟩
    have hstep_le_reach : baseStep L ≤ baseReach d L := by rw [baseReach_eq_add_trans]; omega
    have hstk_lt_st : baseStkLo L ≤ baseStart L := by
      rw [baseStkLo_eq_succ, baseStart_eq_three_mul_succ]; omega
    have htime := reStepBudget_concat_le (L := L) (n₁ := reStateCount P) (n₂ := reStateCount Q) hL
      (by omega) (by omega)
    have hadd_t : regexSize P * reStepBudget L + regexSize Q * reStepBudget L + reStepBudget L =
        (1 + regexSize P + regexSize Q) * reStepBudget L := by ring
    refine ⟨z, (hIt₁.trans (hIt₂.trans (IterExec.single hcond hzExec))).mono (by
        rw [regexSize_comp]; rw [hscP, hscQ] at *; omega),
      hy₃R.of_preserves (fun r hr => hzRegs r (by omega)),
      ((hzRegs rOutPos (by decide)).trans hy₃O).trans (hy₂O.trans hy₁O),
      by rw [hzIdx, regexSize_comp]; omega,
      by rw [(hzRegs rNextSt (by decide)).trans hy₃N, hscP, hscQ, reStateCount_comp]; omega,
      (hzRegs rSp (by decide)).trans hy₃S,
      by rw [hzMem]; exact hlo,
      by rw [hzMem, hln, hscP, hscQ]; rfl,
      by rw [hzMem]; exact hI,
      by rw [hzMem, reStateCount_comp]; simpa only [hscP, hscQ, Nat.add_assoc] using hZ,
      fun a ha => by
        rw [hzMem]
        have h3 : y₃.mem a = y₂.mem a := by
          rcases ha with h | h
          · have hlt := baseStkLo_lt_baseStkLen (L := L) (sp := sp) (by omega)
            exact hfr₃A a (.inl ⟨by omega, by omega⟩)
          · exact hfr₃A a (.inr (by omega))
        exact h3.trans ((hfr₂A a ha).trans (hfr₁A a ha)),
      fun i hi => by
        rw [hzMem]
        have hlt1 := baseStkLo_lt_baseStkLen (L := L) (sp := i) (by omega)
        have hlt2 := baseStkLen_lt_baseStart (L := L) (sp := i) (by omega)
        exact ⟨(hfr₃A _ (.inl ⟨by omega, by omega⟩)).trans
            ((hfr₂Stk i (by omega)).1.trans (hfr₁Stk i hi).1),
          (hfr₃A _ (.inl ⟨by omega, by omega⟩)).trans
            ((hfr₂Stk i (by omega)).2.trans (hfr₁Stk i hi).2)⟩,
      fun u hu => by
        rw [hzMem]
        exact ⟨(hfr₃Lo u hu).1.trans ((hfr₂St u (by omega)).1.trans (hfr₁St u hu).1),
          (hfr₃Lo u hu).2.trans ((hfr₂St u (by omega)).2.trans (hfr₁St u hu).2)⟩,
      fun u hu v hv => by
        rw [hzMem]
        exact (hfr₃Eps u v hu hv).trans
          ((hfr₂Eps u (by omega) v (by omega)).trans (hfr₁Eps u hu v hv)),
      fun u hu a ha v hv => by
        rw [hzMem]
        exact (hfr₃A _ (.inr (by omega))).trans
          ((hfr₂Stp u (by omega) a ha v (by omega)).trans (hfr₁Stp u hu a ha v hv))⟩
  | star P ihP =>
    intro idx lo sp x hL hfit hregs hidx hidxL hnext hbound hsp hspL hin hzero
    rw [regexToRPN_star] at hin
    rw [Block.holdsList_append_iff] at hin
    rcases hin with ⟨hinP, hin4⟩
    rw [length_regexToRPN] at hin4
    have hPpos := regexSize_pos P
    have hscP : (reToFinEpsNFA P).stateCount = reStateCount P := reToFinEpsNFA_stateCount P
    rw [regexSize_star] at hidxL hspL
    rw [reStateCount_star] at hbound
    obtain ⟨y₁, hIt₁, hry₁, hy₁O, hy₁I, hy₁N, hy₁S, hy₁Lo, hy₁Ln, hEP₁, hZ₁,
      hfr₁A, hfr₁Stk, hfr₁St, hfr₁Eps, hfr₁Stp⟩ :=
      ihP hL hfit hregs hidx (by omega) hnext (by omega) hsp (by omega) hinP hzero
    have htok4 : y₁.mem (1 + (idx + regexSize P)) = 4 := by
      have hx4 : x.mem (1 + (idx + regexSize P)) = 4 := by
        have := hin4.get 0 (by simp)
        simpa [Nat.add_assoc] using this
      exact (hfr₁A _ (.inl (by rw [baseStkLo_eq_succ]; omega))).trans hx4
    have hcond : Cond.Holds (.lt rIdx rL) y₁ := by
      simp only [Cond.Holds, hy₁I, hry₁.hL]; omega
    obtain ⟨z, hzExec, hzIdx, y₂, hPy₂, hzRegs, hzMem⟩ := exec_stepLoopBody_star (d := d) hL hfit
      hy₁I (by omega) htok4 (fun x' hx'r hx'm => by
        obtain ⟨y₂, hy₂E, hy₂R, hy₂O, hy₂N, hy₂S, hy₂I, hlo, hln, hI, hZ, hfrA, hfrLo, hfrEps⟩ :=
          exec_stepStar (E := reToFinEpsNFA P) (lo := lo) (sp := sp)
            hL hfit (hry₁.of_preserves fun r hr => hx'r r (by omega))
            ((hx'r rNextSt (by decide)).trans (by rw [hy₁N, hscP]))
            ((hx'r rSp (by decide)).trans (by rw [hy₁S]))
            (by rw [hscP]; omega) (by omega) (by rw [hx'm]; exact hy₁Lo)
            (by rw [hx'm]; exact hEP₁) (by rw [hx'm, hscP]; exact hZ₁)
        exact ⟨y₂, hy₂E, hy₂I.trans ((hx'r rIdx (by decide)).trans hy₁I),
          And.intro hy₂R (And.intro (hy₂O.trans (hx'r rOutPos (by decide)))
            (And.intro hy₂N (And.intro hy₂S (And.intro hlo (And.intro hln
              (And.intro hI (And.intro hZ
                (And.intro (fun a ha => (hfrA a ha).trans (by rw [hx'm]))
                  (And.intro (hx'm ▸ hfrLo) (hx'm ▸ hfrEps))))))))))⟩)
    rcases hPy₂ with ⟨hy₂R, hy₂O, hy₂N, hy₂S, hlo, hln, hI, hZ, hfr₂A, hfr₂Lo, hfr₂Eps⟩
    have hstep_le_reach : baseStep L ≤ baseReach d L := by rw [baseReach_eq_add_trans]; omega
    have hstk_lt_st : baseStkLo L ≤ baseStart L := by
      rw [baseStkLo_eq_succ, baseStart_eq_three_mul_succ]; omega
    have htime := reStepBudget_star_le (L := L) (n := reStateCount P) hL (by omega)
    have hadd_t : regexSize P * reStepBudget L + reStepBudget L =
        (1 + regexSize P) * reStepBudget L := by ring
    refine ⟨z, (hIt₁.trans (IterExec.single hcond hzExec)).mono (by
        rw [regexSize_star]; rw [hscP] at *; omega),
      hy₂R.of_preserves (fun r hr => hzRegs r (by omega)),
      ((hzRegs rOutPos (by decide)).trans hy₂O).trans hy₁O,
      by rw [hzIdx, regexSize_star]; omega,
      by rw [(hzRegs rNextSt (by decide)).trans hy₂N, hscP, reStateCount_star]; omega,
      (hzRegs rSp (by decide)).trans hy₂S,
      by rw [hzMem]; exact hlo,
      by rw [hzMem, hln, hscP]; rfl,
      by rw [hzMem]; exact hI,
      by rw [hzMem]; simpa [reStateCount_star, hscP, Nat.add_assoc] using hZ,
      fun a ha => by
        rw [hzMem]
        have h2 : y₂.mem a = y₁.mem a := by
          rcases ha with h | h
          · have hlt := baseStkLo_lt_baseStkLen (L := L) (sp := sp) (by omega)
            exact hfr₂A a (.inl ⟨by omega, by omega⟩)
          · exact hfr₂A a (.inr (by omega))
        exact h2.trans (hfr₁A a ha),
      fun i hi => by
        rw [hzMem]
        have hlt1 := baseStkLo_lt_baseStkLen (L := L) (sp := i) (by omega)
        have hlt2 := baseStkLen_lt_baseStart (L := L) (sp := i) (by omega)
        exact ⟨(hfr₂A _ (.inl ⟨by omega, by omega⟩)).trans (hfr₁Stk i hi).1,
          (hfr₂A _ (.inl ⟨by omega, by omega⟩)).trans (hfr₁Stk i hi).2⟩,
      fun u hu => by
        rw [hzMem]
        exact ⟨(hfr₂Lo u hu).1.trans (hfr₁St u hu).1, (hfr₂Lo u hu).2.trans (hfr₁St u hu).2⟩,
      fun u hu v hv => by
        rw [hzMem]
        exact (hfr₂Eps u v hu hv).trans (hfr₁Eps u hu v hv),
      fun u hu a ha v hv => by
        rw [hzMem]
        exact (hfr₂A _ (.inr (by omega))).trans (hfr₁Stp u hu a ha v hv)⟩

/-! ### Compositional `SMT_RL` Compilation (`exec_smt`) -/

/-- Uniform polynomial per-token instruction budget for `stepLoopBody d`. -/
@[expose] def smtStepBudget (d L : ℕ) : ℕ := 200 * (d + 1) * (stride L + 1) ^ 4 + 200

/-- Expansion of `smtStepBudget d L`. -/
theorem smtStepBudget_eq (d L : ℕ) :
    smtStepBudget d L = 200 * (d + 1) * (stride L + 1) ^ 4 + 200 := rfl

private lemma driver_layout_bounds (d L : ℕ) (hL : 2 ≤ L) :
    baseStkLo L < baseOut d L ∧ baseReach d L ≤ baseOut d L ∧
    baseReach d L ≤ baseNTrans d L ∧ baseStkLo L ≤ baseReach d L ∧
    (∀ u < stride L, baseStart L + u < baseReach d L) ∧
    (∀ u < stride L, baseAcc L + u < baseReach d L) ∧
    (∀ u a v, u < stride L → a < d → v < stride L →
      baseStep L + (u * d + a) * stride L + v < baseReach d L) ∧
    (∀ u a v, u < stride L → a < d → v < stride L →
      baseNTrans d L + (u * d + a) * stride L + v < baseOut d L) := by
  obtain ⟨hS, hlo, hlen, hst, hba, hbe, hbs, hbr, hbn, hbt, hbo⟩ := memLayout_eqs d L
  have h3 : ∀ u a v, u < stride L → a < d → v < stride L →
      (u * d + a) * stride L + v < stride L * d * stride L := fun u a v hu ha hv => by
    have h1 : (u + 1) * d ≤ stride L * d := Nat.mul_le_mul_right d hu
    have h2 : (u + 1) * d = u * d + d := by ring
    have h3 : (u * d + a + 1) * stride L ≤ stride L * d * stride L :=
      Nat.mul_le_mul_right _ (by omega)
    have h4 : (u * d + a + 1) * stride L = (u * d + a) * stride L + stride L := by ring
    omega
  exact ⟨by omega, by omega, by omega, by omega,
    fun u hu => by omega, fun u hu => by omega,
    fun u a v hu ha hv => by have := h3 u a v hu ha hv; omega,
    fun u a v hu ha hv => by have := h3 u a v hu ha hv; omega⟩

private theorem reStepBudget_le_smtStepBudget (d L : ℕ) :
    reStepBudget L ≤ smtStepBudget d L := by
  unfold reStepBudget smtStepBudget
  have h1 : stride L * stride L ≤ (stride L + 1) ^ 4 := by
    have h4 : (stride L + 1) ^ 4 =
        (stride L + 1) * (stride L + 1) * ((stride L + 1) * (stride L + 1)) := by ring
    nlinarith
  have h2 : 40 * stride L * stride L = 40 * (stride L * stride L) := by ring
  have h3 : 40 ≤ 200 * (d + 1) := by omega
  have h4 : 40 * (stride L * stride L) ≤ 200 * (d + 1) * (stride L + 1) ^ 4 :=
    Nat.mul_le_mul h3 h1
  omega

private theorem memStep_le_smtStepBudget {d L n : ℕ} (hn : n ≤ stride L) :
    n * (n * (15 * n + 21) + 20) + 6 + (n * (12 * n + 22) + 12) +
      (n * (d * (n * (n * (30 * n + 7) + 7) + 8) + 8) + 4) + 10 + 40 + 2 ≤
      smtStepBudget d L := by
  set S := stride L + 1
  have hnS : n ≤ S := by omega
  have hS1 : 1 ≤ S := by omega
  have hn1 : n ≤ S ^ 4 := le_trans hnS (by
    have : S ^ 1 ≤ S ^ 4 := Nat.pow_le_pow_right hS1 (by omega)
    simpa using this)
  have hn2 : n * n ≤ S ^ 4 := by
    have : n * n ≤ S * S := Nat.mul_le_mul hnS hnS
    have : S * S ≤ S ^ 4 := by
      have h : S ^ 2 ≤ S ^ 4 := Nat.pow_le_pow_right hS1 (by omega)
      simpa [sq] using h
    omega
  have hn3 : n * n * n ≤ S ^ 4 := by
    have : n * n * n ≤ S * S * S := Nat.mul_le_mul (Nat.mul_le_mul hnS hnS) hnS
    have : S * S * S ≤ S ^ 4 := by
      have h : S ^ 3 ≤ S ^ 4 := Nat.pow_le_pow_right hS1 (by omega)
      have h3 : S ^ 3 = S * S * S := by ring
      omega
    omega
  have hn4 : n * n * n * n ≤ S ^ 4 := by
    have : n * n * n * n ≤ S * S * S * S :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hnS hnS) hnS) hnS
    have h4 : S ^ 4 = S * S * S * S := by ring
    omega
  have hwarsh : n * (n * (15 * n + 21) + 20) = 15 * (n * n * n) + 21 * (n * n) + 20 * n := by ring
  have helimI : n * (12 * n + 22) = 12 * (n * n) + 22 * n := by ring
  have helimT : n * (d * (n * (n * (30 * n + 7) + 7) + 8) + 8) =
      d * (30 * (n * n * n * n) + 7 * (n * n * n) + 7 * (n * n) + 8 * n) + 8 * n := by ring
  have hT_le : d * (30 * (n * n * n * n) + 7 * (n * n * n) + 7 * (n * n) + 8 * n) ≤
      d * (52 * S ^ 4) := Nat.mul_le_mul_left d (by omega)
  have hd_le : d * (52 * S ^ 4) + 98 * S ^ 4 ≤ 200 * (d + 1) * S ^ 4 := by nlinarith
  unfold smtStepBudget
  change _ ≤ 200 * (d + 1) * S ^ 4 + 200
  omega

/-- Compositional Word-RAM compilation of `smtToRPN φ`: streams
`rpnShift off (formulaToRPN (smtToBfa φ).init)` at `rOutPos` and populates `acc` and `nfaTrans`
for the block `[off, off + (smtToBfa φ).stateCount)`. -/
theorem exec_smt {d L w outBase0 : ℕ} (φ : SingleSmtFormula (Fin d)) :
    ∀ {idx off : ℕ} {pref : List ℕ} {x : Data 26},
      2 ≤ L → Fits w (maxVal d L) → RegsOk d L x →
      x.regs rIdx = idx → idx + φ.size ≤ L →
      x.regs rNextSt = off → off + (smtToBfa φ).stateCount ≤ stride L →
      x.regs rSp = 0 →
      baseOut d L ≤ outBase0 →
      x.regs rOutPos = outBase0 + pref.length →
      outBase0 + pref.length + 6 * φ.size + 2 * stride L + 4 ≤ maxVal d L →
      Block.HoldsList (1 + idx) (smtToRPN φ) x.mem →
      Block.HoldsList outBase0 pref x.mem →
      EpsZeroFrom d L off x.mem →
      NTransZeroFrom d L off x.mem →
      let initRPN := rpnShift off (formulaToRPN (smtToBfa φ).init)
      let M := (smtToBfa φ).stateCount
      ∃ y, IterExec w (.lt rIdx rL) (stepLoopBody d) x y (φ.size * smtStepBudget d L) ∧
        RegsOk d L y ∧ y.regs rIdx = idx + φ.size ∧
        y.regs rNextSt = off + M ∧ y.regs rSp = 0 ∧
        y.regs rOutPos = outBase0 + (pref ++ initRPN).length ∧
        Block.HoldsList outBase0 (pref ++ initRPN) y.mem ∧
        (∀ q : Fin M, y.mem (baseAcc L + (off + q.val)) = ((smtToBfa φ).final q).toNat) ∧
        (∀ q₁ < M, ∀ a < d, ∀ q₂ < M,
          y.mem (baseNTrans d L + ((off + q₁) * d + a) * stride L + (off + q₂)) =
            (smtNfaTrans d φ q₁ a q₂).toNat) ∧
        EpsZeroFrom d L (off + M) y.mem ∧
        NTransZeroFrom d L (off + M) y.mem ∧
        (∀ a, a < baseStkLo L → y.mem a = x.mem a) ∧
        (∀ u < off, y.mem (baseAcc L + u) = x.mem (baseAcc L + u)) ∧
        (∀ u a v, u < stride L → a < d → v < stride L →
          (u < off ∨ off + M ≤ u ∨ v < off ∨ off + M ≤ v) →
          y.mem (baseNTrans d L + (u * d + a) * stride L + v) =
            x.mem (baseNTrans d L + (u * d + a) * stride L + v)) := by
  induction φ with
  | mem r =>
    intro idx off pref x hL hfit hregs hidx hidxL hnext hoffS hsp houtBase houtPos houtFit
      hin hpref heps0 hnt0
    rw [smtToRPN_mem] at hin
    rw [Block.holdsList_append_iff] at hin
    rcases hin with ⟨hinR, hin5⟩
    rw [length_regexToRPN] at hin5
    have hsc : (smtToBfa (.mem r)).stateCount = reStateCount r := by
      change (reToFinNFA r).stateCount = reStateCount r
      rw [reToFinNFA_eq_elimEps, elimEps_stateCount, reToFinEpsNFA_stateCount]
    have hscE : (reToFinEpsNFA r).stateCount = reStateCount r := reToFinEpsNFA_stateCount r
    rw [SingleSmtFormula.size_mem] at hidxL houtFit
    obtain ⟨_, hreach_le_out, hreach_le_nt, hlt_r_stk, hlt_r_st, hlt_r_ac, hlt_r_stp, _⟩ :=
      driver_layout_bounds d L hL
    obtain ⟨y₁, hIt₁, hry₁, hy₁O, hy₁I, hy₁N, hy₁S, hy₁Lo, _, hER, hZ₁,
      hfr₁A, _, hfr₁St, _, _⟩ :=
      exec_regex r hL hfit hregs hidx (by omega) hnext (by omega) hsp (by omega) hinR heps0
    have htok5 : y₁.mem (1 + (idx + regexSize r)) = 5 := by
      have hx5 : x.mem (1 + (idx + regexSize r)) = 5 := by
        have := hin5.get 0 (by simp)
        simpa [Nat.add_assoc] using this
      exact (hfr₁A _ (.inl (by rw [baseStkLo_eq_succ]; omega))).trans hx5
    have hcond : Cond.Holds (.lt rIdx rL) y₁ := by
      simp only [Cond.Holds, hy₁I, hry₁.hL]; omega
    have hpref₁ : Block.HoldsList outBase0 pref y₁.mem :=
      hpref.frame (fun a ha1 _ => hfr₁A a (.inr (by omega)))
    have hnt0₁ : NTransZeroFrom d L off y₁.mem := fun u a v hu ha hv hge =>
      (hfr₁A _ (.inr (by omega))).trans (hnt0 u a v hu ha hv hge)
    obtain ⟨z, hzExec, hzIdx, y₂, hPy₂, hzRegs, hzMem⟩ := exec_stepLoopBody_mem (d := d) hL hfit
      hy₁I (by omega) htok5 (fun x' hx'r hx'm => by
        obtain ⟨y₂, hy₂E, hy₂R, hy₂N, hy₂S, hy₂I, hy₂O, hhold₂, hnt₂, hntZ₂, hfrR, hfrNT⟩ :=
          exec_stepMem (E := reToFinEpsNFA r) (lo := off) (outBase0 := outBase0) (pref := pref)
            hL hfit (hry₁.of_preserves fun r hr => hx'r r (by omega))
            ((hx'r rNextSt (by decide)).trans (by rw [hy₁N, hscE]))
            ((hx'r rSp (by decide)).trans hy₁S) houtBase
            ((hx'r rOutPos (by decide)).trans (hy₁O.trans houtPos))
            (by rw [hscE]; omega) (by rw [hx'm]; exact hpref₁)
            (by rw [hx'm]; simpa using hy₁Lo) (by rw [hx'm]; exact hER)
            (by rw [hx'm]; exact hnt0₁)
        exact ⟨y₂, hy₂E, hy₂I.trans ((hx'r rIdx (by decide)).trans hy₁I),
          And.intro hy₂R (And.intro hy₂N (And.intro hy₂S (And.intro hy₂O
            (And.intro hhold₂ (And.intro hnt₂ (And.intro hntZ₂
              (And.intro (fun a ha => (hfrR a ha).trans (by rw [hx'm]))
                (fun u a v hu ha hv ho => (hfrNT u a v hu ha hv ho).trans (by rw [hx'm])))))))))⟩)
    rcases hPy₂ with ⟨hy₂R, hy₂N, hy₂S, hy₂O, hhold₂, hnt₂, hntZ₂, hfr₂R, hfr₂NT⟩
    have htime1 : regexSize r * reStepBudget L ≤ regexSize r * smtStepBudget d L :=
      Nat.mul_le_mul_left _ (reStepBudget_le_smtStepBudget d L)
    have htime2 := memStep_le_smtStepBudget (d := d) (L := L) (n := (reToFinEpsNFA r).stateCount)
      (by rw [hscE]; omega)
    have hadd_t : regexSize r * smtStepBudget d L + smtStepBudget d L =
        (1 + regexSize r) * smtStepBudget d L := by ring
    refine ⟨z, (hIt₁.trans (IterExec.single hcond hzExec)).mono (by
        rw [SingleSmtFormula.size_mem]; omega),
      hy₂R.of_preserves (fun r hr => hzRegs r (by omega)),
      by rw [hzIdx, SingleSmtFormula.size_mem]; omega,
      ((hzRegs rNextSt (by decide)).trans hy₂N).trans (by rw [hsc, hscE]),
      (hzRegs rSp (by decide)).trans hy₂S,
      (hzRegs rOutPos (by decide)).trans hy₂O,
      by rw [hzMem]; exact hhold₂,
      fun q => by
        rw [hzMem]
        have h1 : y₂.mem (baseAcc L + (off + q.val)) = y₁.mem (baseAcc L + (off + q.val)) :=
          hfr₂R _ (hlt_r_ac _ (by omega))
        rw [h1]
        exact hER.hacc ⟨q.val, by rw [hscE, ← hsc]; exact q.isLt⟩,
      fun q₁ hq₁ a ha q₂ hq₂ => by
        rw [hzMem]
        have hq₁' : q₁ < (reToFinNFA r).stateCount := hq₁
        have hq₂' : q₂ < (reToFinNFA r).stateCount := hq₂
        have h1 := hnt₂ ⟨q₁, hq₁'⟩ ⟨a, ha⟩ ⟨q₂, hq₂'⟩
        simp only [smtNfaTrans_mem, hq₁', ha, hq₂', ↓reduceDIte]
        exact h1,
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [hzMem, hsc]
      refine ⟨fun u hu1 hu2 => (hfr₂R _ (hlt_r_st u hu2)).trans (hZ₁.hstart u hu1 hu2),
        fun u hu1 hu2 => (hfr₂R _ (hlt_r_ac u hu2)).trans (hZ₁.hacc u hu1 hu2),
        fun u v hu hv h => (hfr₂R _ (eps_lt_reach hu hv)).trans (hZ₁.heps u v hu hv h),
        fun u a v hu ha hv h =>
          (hfr₂R _ (hlt_r_stp u a v hu ha hv)).trans (hZ₁.hstep u a v hu ha hv h)⟩
    · rw [hzMem, hsc, ← hscE]; exact hntZ₂
    · intro a ha; rw [hzMem]
      exact (hfr₂R a (by omega)).trans (hfr₁A a (.inl ha))
    · intro u hu; rw [hzMem]
      exact (hfr₂R _ (hlt_r_ac u (by omega))).trans (hfr₁St u hu).2
    · intro u a v hu ha hv hout; rw [hzMem]
      exact (hfr₂NT u a v hu ha hv (by rw [hscE, ← hsc]; exact hout)).trans
        (hfr₁A _ (.inr (by omega)))
  | and φ ψ ih₁ ih₂ =>
    intro idx off pref x hL hfit hregs hidx hidxL hnext hoffS hsp houtBase houtPos houtFit
      hin hpref heps0 hnt0
    let m₁ := (smtToBfa φ).stateCount
    let m₂ := (smtToBfa ψ).stateCount
    let init₁ := rpnShift off (formulaToRPN (smtToBfa φ).init)
    let init₂ := rpnShift (off + m₁) (formulaToRPN (smtToBfa ψ).init)
    have hinit_eq : rpnShift off (formulaToRPN (smtToBfa (.and φ ψ)).init) =
        init₁ ++ init₂ ++ [3] := by
      change rpnShift off (formulaToRPN ((smtToBfa φ).init.rename (Fin.castAdd m₂)) ++
        formulaToRPN ((smtToBfa ψ).init.rename (Fin.natAdd m₁)) ++ [3]) = _
      rw [formulaToRPN_rename_castAdd, formulaToRPN_rename_natAdd, rpnShift_append,
        rpnShift_append, rpnShift_add]
      have hcomm : m₁ + off = off + m₁ := Nat.add_comm m₁ off
      rw [hcomm]; rfl
    have hlen₁ : (rpnShift off (formulaToRPN (smtToBfa φ).init)).length ≤ 6 * φ.size := by
      simpa only [rpnShift_length] using formulaToRPN_smtToBfa_init_length_le φ
    have hlen₂ : (rpnShift (off + m₁) (formulaToRPN (smtToBfa ψ).init)).length ≤ 6 * ψ.size := by
      simpa only [rpnShift_length] using formulaToRPN_smtToBfa_init_length_le ψ
    rw [smtToRPN_and] at hin
    rw [Block.holdsList_append_iff, Block.holdsList_append_iff] at hin
    rcases hin with ⟨⟨hin₁, hin₂⟩, hin6⟩
    rw [length_smtToRPN] at hin₂
    rw [List.length_append, length_smtToRPN, length_smtToRPN] at hin6
    rw [SingleSmtFormula.size_and] at hidxL houtFit
    have hm_sum : (smtToBfa (.and φ ψ)).stateCount = m₁ + m₂ := rfl
    obtain ⟨hstk_lt_out, hreach_le_out, _, _, hlt_r_st, hlt_r_ac, hlt_r_stp, hnt_lt_out⟩ :=
      driver_layout_bounds d L hL
    obtain ⟨y₁, hIt₁, hry₁, hy₁I, hy₁N, hy₁S, hy₁O, hhold₁, hacc₁, hnt₁, hZ₁, hntZ₁,
      hfr₁In, hfr₁Acc, hfr₁NT⟩ :=
      ih₁ hL hfit hregs hidx (by omega) hnext (by omega) hsp houtBase houtPos (by omega)
        hin₁ hpref heps0 hnt0
    have hin₂' : Block.HoldsList (1 + (idx + φ.size)) (smtToRPN ψ) y₁.mem := by
      have hx : Block.HoldsList (1 + (idx + φ.size)) (smtToRPN ψ) x.mem := by
        simpa only [Nat.add_assoc] using hin₂
      exact hx.frame (fun a _ ha2 =>
        hfr₁In a (by rw [length_smtToRPN] at ha2; rw [baseStkLo_eq_succ]; omega))
    obtain ⟨y₂, hIt₂, hry₂, hy₂I, hy₂N, hy₂S, hy₂O, hhold₂, hacc₂, hnt₂, hZ₂, hntZ₂,
      hfr₂In, hfr₂Acc, hfr₂NT⟩ :=
      ih₂ hL hfit hry₁ hy₁I (by omega) hy₁N (by omega) hy₁S houtBase hy₁O
        (by simp only [List.length_append]; omega) hin₂' hhold₁ hZ₁ hntZ₁
    have htok6 : y₂.mem (1 + (idx + φ.size + ψ.size)) = 6 := by
      have hx6 : x.mem (1 + (idx + φ.size + ψ.size)) = 6 := by
        have := hin6.get 0 (by simp)
        simpa [Nat.add_assoc] using this
      exact (hfr₂In _ (by rw [baseStkLo_eq_succ]; omega)).trans
        ((hfr₁In _ (by rw [baseStkLo_eq_succ]; omega)).trans hx6)
    have hcond : Cond.Holds (.lt rIdx rL) y₂ := by
      simp only [Cond.Holds, hy₂I, hry₂.hL]; omega
    obtain ⟨z, hzExec, hzIdx, y₃, hPy₃, hzRegs, hzMem⟩ := exec_stepLoopBody_and (d := d) hL hfit
      hy₂I (by omega) htok6 (fun x' hx'r hx'm => by
        obtain ⟨y₃, hy₃E, hy₃R, hy₃P, hy₃O, hhold₃, hfr₃⟩ :=
          exec_stepAnd (d := d) (L := L) (outBase0 := outBase0) (pref := pref ++ init₁ ++ init₂)
            hfit (hry₂.of_preserves fun r hr => hx'r r (by omega))
            ((hx'r rOutPos (by decide)).trans (by simpa only [List.append_assoc] using hy₂O))
            (by simp only [List.length_append, init₁, init₂]; omega)
            (by rw [hx'm]; simpa [List.append_assoc] using hhold₂)
        exact ⟨y₃, hy₃E, (hy₃P rIdx (by decide) (by decide)).trans
            ((hx'r rIdx (by decide)).trans hy₂I),
          And.intro hy₃R (And.intro (fun r hr hne => (hy₃P r hr hne).trans (hx'r r hr))
            (And.intro hy₃O (And.intro hhold₃
              (fun a ha => (hfr₃ a ha).trans (by rw [hx'm])))))⟩)
    rcases hPy₃ with ⟨hy₃R, hy₃P, hy₃O, hhold₃, hfr₃⟩
    have heps_lt_out : ∀ a, a < baseReach d L → a < baseOut d L := fun a ha => by omega
    have hne_out : ∀ a, a < baseOut d L → a ≠ outBase0 + (pref ++ init₁ ++ init₂).length :=
      fun a ha => by omega
    refine ⟨z, (hIt₁.trans (hIt₂.trans (IterExec.single hcond hzExec))).mono (by
        have hadd_t : φ.size * smtStepBudget d L + ψ.size * smtStepBudget d L +
            smtStepBudget d L = (1 + φ.size + ψ.size) * smtStepBudget d L := by ring
        have h100 : 5 + 50 + 2 ≤ smtStepBudget d L := by simp [smtStepBudget]
        rw [SingleSmtFormula.size_and]; omega),
      hy₃R.of_preserves (fun r hr => hzRegs r (by omega)),
      by rw [hzIdx, SingleSmtFormula.size_and]; omega,
      ((hzRegs rNextSt (by decide)).trans ((hy₃P rNextSt (by decide) (by decide)).trans hy₂N)).trans
        (by rw [hm_sum, Nat.add_assoc]),
      (hzRegs rSp (by decide)).trans ((hy₃P rSp (by decide) (by decide)).trans hy₂S),
      by rw [(hzRegs rOutPos (by decide)).trans hy₃O, hinit_eq]; simp only [List.append_assoc],
      by rw [hzMem, hinit_eq]; simpa [List.append_assoc] using hhold₃,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro q
      change z.mem (baseAcc L + (off + q.val)) =
        (Fin.addCases (motive := fun _ => Bool) (smtToBfa φ).final (smtToBfa ψ).final q).toNat
      by_cases hq : q.val < m₁
      · have hqeq : q = Fin.castAdd m₂ ⟨q.val, hq⟩ := Fin.ext rfl
        rw [hqeq, Fin.addCases_left, Fin.val_castAdd, hzMem,
          hfr₃ _ (hne_out _ (heps_lt_out _ (hlt_r_ac _ (by omega)))),
          hfr₂Acc (off + q.val) (by omega), hacc₁ ⟨q.val, hq⟩]
      · have hq2 : q.val - m₁ < m₂ := by omega
        have hqeq : q = Fin.natAdd m₁ ⟨q.val - m₁, hq2⟩ := Fin.ext (by simp; omega)
        rw [hqeq, Fin.addCases_right, Fin.val_natAdd, hzMem,
          hfr₃ _ (hne_out _ (heps_lt_out _ (hlt_r_ac _ (by omega))))]
        have hidx_eq : off + (m₁ + (q.val - m₁)) = off + m₁ + (q.val - m₁) := by omega
        rw [hidx_eq, hacc₂ ⟨q.val - m₁, hq2⟩]
    · intro q₁ hq₁ a ha q₂ hq₂
      rw [hzMem, hfr₃ _ (hne_out _ (hnt_lt_out _ _ _ (by omega) ha (by omega)))]
      by_cases h1 : q₁ < m₁
      · by_cases h2 : q₂ < m₁
        · rw [hfr₂NT _ a _ (by omega) ha (by omega) (.inl (by omega)), hnt₁ q₁ h1 a ha q₂ h2]
          simp [smtNfaTrans_and, m₁, h1, h2]
        · rw [hfr₂NT _ a _ (by omega) ha (by omega) (.inl (by omega)),
            hntZ₁ _ a _ (by omega) ha (by omega) (.inr (by omega))]
          simp [smtNfaTrans_and, m₁, h1, h2]
      · by_cases h2 : m₁ ≤ q₂
        · have he1 : off + q₁ = off + m₁ + (q₁ - m₁) := by omega
          have he2 : off + q₂ = off + m₁ + (q₂ - m₁) := by omega
          rw [he1, he2, hnt₂ (q₁ - m₁) (by omega) a ha (q₂ - m₁) (by omega)]
          simp [smtNfaTrans_and, m₁, h1, h2]
        · rw [hfr₂NT _ a _ (by omega) ha (by omega) (.inr (.inr (.inl (by omega)))),
            hntZ₁ _ a _ (by omega) ha (by omega) (.inl (by omega))]
          simp [smtNfaTrans_and, m₁, h1, h2]
    · rw [hzMem, hm_sum, ← Nat.add_assoc]
      refine ⟨fun u hu1 hu2 =>
          (hfr₃ _ (hne_out _ (heps_lt_out _ (hlt_r_st u hu2)))).trans (hZ₂.hstart u hu1 hu2),
        fun u hu1 hu2 =>
          (hfr₃ _ (hne_out _ (heps_lt_out _ (hlt_r_ac u hu2)))).trans (hZ₂.hacc u hu1 hu2),
        fun u v hu hv h =>
          (hfr₃ _ (hne_out _ (heps_lt_out _ (eps_lt_reach hu hv)))).trans (hZ₂.heps u v hu hv h),
        fun u a v hu ha hv h =>
          (hfr₃ _ (hne_out _ (heps_lt_out _ (hlt_r_stp u a v hu ha hv)))).trans
            (hZ₂.hstep u a v hu ha hv h)⟩
    · intro u a v hu ha hv hge
      rw [hzMem, hfr₃ _ (hne_out _ (hnt_lt_out u a v hu ha hv))]
      exact hntZ₂ u a v hu ha hv (by rw [hm_sum] at hge; omega)
    · intro a ha
      rw [hzMem, hfr₃ a (hne_out a (by omega)), hfr₂In a ha, hfr₁In a ha]
    · intro u hu
      rw [hzMem, hfr₃ _ (hne_out _ (heps_lt_out _ (hlt_r_ac u (by omega)))),
        hfr₂Acc u (by omega), hfr₁Acc u hu]
    · intro u a v hu ha hv hout
      rw [hzMem, hfr₃ _ (hne_out _ (hnt_lt_out u a v hu ha hv))]
      by_cases h1 : u < off ∨ off + m₁ ≤ u ∨ v < off ∨ off + m₁ ≤ v
      · have h2 : u < off + m₁ ∨ off + m₁ + m₂ ≤ u ∨ v < off + m₁ ∨ off + m₁ + m₂ ≤ v := by
          rw [hm_sum] at hout; omega
        exact (hfr₂NT u a v hu ha hv h2).trans (hfr₁NT u a v hu ha hv h1)
      · rw [hm_sum] at hout; omega
  | or φ ψ ih₁ ih₂ =>
    intro idx off pref x hL hfit hregs hidx hidxL hnext hoffS hsp houtBase houtPos houtFit
      hin hpref heps0 hnt0
    let m₁ := (smtToBfa φ).stateCount
    let m₂ := (smtToBfa ψ).stateCount
    let init₁ := rpnShift off (formulaToRPN (smtToBfa φ).init)
    let init₂ := rpnShift (off + m₁) (formulaToRPN (smtToBfa ψ).init)
    have hinit_eq : rpnShift off (formulaToRPN (smtToBfa (.or φ ψ)).init) =
        init₁ ++ init₂ ++ [4] := by
      change rpnShift off (formulaToRPN ((smtToBfa φ).init.rename (Fin.castAdd m₂)) ++
        formulaToRPN ((smtToBfa ψ).init.rename (Fin.natAdd m₁)) ++ [4]) = _
      rw [formulaToRPN_rename_castAdd, formulaToRPN_rename_natAdd, rpnShift_append,
        rpnShift_append, rpnShift_add]
      have hcomm : m₁ + off = off + m₁ := Nat.add_comm m₁ off
      rw [hcomm]; rfl
    have hlen₁ : (rpnShift off (formulaToRPN (smtToBfa φ).init)).length ≤ 6 * φ.size := by
      simpa only [rpnShift_length] using formulaToRPN_smtToBfa_init_length_le φ
    have hlen₂ : (rpnShift (off + m₁) (formulaToRPN (smtToBfa ψ).init)).length ≤ 6 * ψ.size := by
      simpa only [rpnShift_length] using formulaToRPN_smtToBfa_init_length_le ψ
    rw [smtToRPN_or] at hin
    rw [Block.holdsList_append_iff, Block.holdsList_append_iff] at hin
    rcases hin with ⟨⟨hin₁, hin₂⟩, hin7⟩
    rw [length_smtToRPN] at hin₂
    rw [List.length_append, length_smtToRPN, length_smtToRPN] at hin7
    rw [SingleSmtFormula.size_or] at hidxL houtFit
    have hm_sum : (smtToBfa (.or φ ψ)).stateCount = m₁ + m₂ := rfl
    obtain ⟨hstk_lt_out, hreach_le_out, _, _, hlt_r_st, hlt_r_ac, hlt_r_stp, hnt_lt_out⟩ :=
      driver_layout_bounds d L hL
    obtain ⟨y₁, hIt₁, hry₁, hy₁I, hy₁N, hy₁S, hy₁O, hhold₁, hacc₁, hnt₁, hZ₁, hntZ₁,
      hfr₁In, hfr₁Acc, hfr₁NT⟩ :=
      ih₁ hL hfit hregs hidx (by omega) hnext (by omega) hsp houtBase houtPos (by omega)
        hin₁ hpref heps0 hnt0
    have hin₂' : Block.HoldsList (1 + (idx + φ.size)) (smtToRPN ψ) y₁.mem := by
      have hx : Block.HoldsList (1 + (idx + φ.size)) (smtToRPN ψ) x.mem := by
        simpa only [Nat.add_assoc] using hin₂
      exact hx.frame (fun a _ ha2 =>
        hfr₁In a (by rw [length_smtToRPN] at ha2; rw [baseStkLo_eq_succ]; omega))
    obtain ⟨y₂, hIt₂, hry₂, hy₂I, hy₂N, hy₂S, hy₂O, hhold₂, hacc₂, hnt₂, hZ₂, hntZ₂,
      hfr₂In, hfr₂Acc, hfr₂NT⟩ :=
      ih₂ hL hfit hry₁ hy₁I (by omega) hy₁N (by omega) hy₁S houtBase hy₁O
        (by simp only [List.length_append]; omega) hin₂' hhold₁ hZ₁ hntZ₁
    have htok7 : y₂.mem (1 + (idx + φ.size + ψ.size)) = 7 := by
      have hx7 : x.mem (1 + (idx + φ.size + ψ.size)) = 7 := by
        have := hin7.get 0 (by simp)
        simpa [Nat.add_assoc] using this
      exact (hfr₂In _ (by rw [baseStkLo_eq_succ]; omega)).trans
        ((hfr₁In _ (by rw [baseStkLo_eq_succ]; omega)).trans hx7)
    have hcond : Cond.Holds (.lt rIdx rL) y₂ := by
      simp only [Cond.Holds, hy₂I, hry₂.hL]; omega
    obtain ⟨z, hzExec, hzIdx, y₃, hPy₃, hzRegs, hzMem⟩ := exec_stepLoopBody_or (d := d) hL hfit
      hy₂I (by omega) htok7 (fun x' hx'r hx'm => by
        obtain ⟨y₃, hy₃E, hy₃R, hy₃P, hy₃O, hhold₃, hfr₃⟩ :=
          exec_stepOr (d := d) (L := L) (outBase0 := outBase0) (pref := pref ++ init₁ ++ init₂)
            hfit (hry₂.of_preserves fun r hr => hx'r r (by omega))
            ((hx'r rOutPos (by decide)).trans (by simpa only [List.append_assoc] using hy₂O))
            (by simp only [List.length_append, init₁, init₂]; omega)
            (by rw [hx'm]; simpa [List.append_assoc] using hhold₂)
        exact ⟨y₃, hy₃E, (hy₃P rIdx (by decide) (by decide)).trans
            ((hx'r rIdx (by decide)).trans hy₂I),
          And.intro hy₃R (And.intro (fun r hr hne => (hy₃P r hr hne).trans (hx'r r hr))
            (And.intro hy₃O (And.intro hhold₃
              (fun a ha => (hfr₃ a ha).trans (by rw [hx'm])))))⟩)
    rcases hPy₃ with ⟨hy₃R, hy₃P, hy₃O, hhold₃, hfr₃⟩
    have heps_lt_out : ∀ a, a < baseReach d L → a < baseOut d L := fun a ha => by omega
    have hne_out : ∀ a, a < baseOut d L → a ≠ outBase0 + (pref ++ init₁ ++ init₂).length :=
      fun a ha => by omega
    refine ⟨z, (hIt₁.trans (hIt₂.trans (IterExec.single hcond hzExec))).mono (by
        have hadd_t : φ.size * smtStepBudget d L + ψ.size * smtStepBudget d L +
            smtStepBudget d L = (1 + φ.size + ψ.size) * smtStepBudget d L := by ring
        have h100 : 5 + 50 + 2 ≤ smtStepBudget d L := by simp [smtStepBudget]
        rw [SingleSmtFormula.size_or]; omega),
      hy₃R.of_preserves (fun r hr => hzRegs r (by omega)),
      by rw [hzIdx, SingleSmtFormula.size_or]; omega,
      ((hzRegs rNextSt (by decide)).trans ((hy₃P rNextSt (by decide) (by decide)).trans hy₂N)).trans
        (by rw [hm_sum, Nat.add_assoc]),
      (hzRegs rSp (by decide)).trans ((hy₃P rSp (by decide) (by decide)).trans hy₂S),
      by rw [(hzRegs rOutPos (by decide)).trans hy₃O, hinit_eq]; simp only [List.append_assoc],
      by rw [hzMem, hinit_eq]; simpa [List.append_assoc] using hhold₃,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro q
      change z.mem (baseAcc L + (off + q.val)) =
        (Fin.addCases (motive := fun _ => Bool) (smtToBfa φ).final (smtToBfa ψ).final q).toNat
      by_cases hq : q.val < m₁
      · have hqeq : q = Fin.castAdd m₂ ⟨q.val, hq⟩ := Fin.ext rfl
        rw [hqeq, Fin.addCases_left, Fin.val_castAdd, hzMem,
          hfr₃ _ (hne_out _ (heps_lt_out _ (hlt_r_ac _ (by omega)))),
          hfr₂Acc (off + q.val) (by omega), hacc₁ ⟨q.val, hq⟩]
      · have hq2 : q.val - m₁ < m₂ := by omega
        have hqeq : q = Fin.natAdd m₁ ⟨q.val - m₁, hq2⟩ := Fin.ext (by simp; omega)
        rw [hqeq, Fin.addCases_right, Fin.val_natAdd, hzMem,
          hfr₃ _ (hne_out _ (heps_lt_out _ (hlt_r_ac _ (by omega))))]
        have hidx_eq : off + (m₁ + (q.val - m₁)) = off + m₁ + (q.val - m₁) := by omega
        rw [hidx_eq, hacc₂ ⟨q.val - m₁, hq2⟩]
    · intro q₁ hq₁ a ha q₂ hq₂
      rw [hzMem, hfr₃ _ (hne_out _ (hnt_lt_out _ _ _ (by omega) ha (by omega)))]
      by_cases h1 : q₁ < m₁
      · by_cases h2 : q₂ < m₁
        · rw [hfr₂NT _ a _ (by omega) ha (by omega) (.inl (by omega)), hnt₁ q₁ h1 a ha q₂ h2]
          simp [smtNfaTrans_or, m₁, h1, h2]
        · rw [hfr₂NT _ a _ (by omega) ha (by omega) (.inl (by omega)),
            hntZ₁ _ a _ (by omega) ha (by omega) (.inr (by omega))]
          simp [smtNfaTrans_or, m₁, h1, h2]
      · by_cases h2 : m₁ ≤ q₂
        · have he1 : off + q₁ = off + m₁ + (q₁ - m₁) := by omega
          have he2 : off + q₂ = off + m₁ + (q₂ - m₁) := by omega
          rw [he1, he2, hnt₂ (q₁ - m₁) (by omega) a ha (q₂ - m₁) (by omega)]
          simp [smtNfaTrans_or, m₁, h1, h2]
        · rw [hfr₂NT _ a _ (by omega) ha (by omega) (.inr (.inr (.inl (by omega)))),
            hntZ₁ _ a _ (by omega) ha (by omega) (.inl (by omega))]
          simp [smtNfaTrans_or, m₁, h1, h2]
    · rw [hzMem, hm_sum, ← Nat.add_assoc]
      refine ⟨fun u hu1 hu2 =>
          (hfr₃ _ (hne_out _ (heps_lt_out _ (hlt_r_st u hu2)))).trans (hZ₂.hstart u hu1 hu2),
        fun u hu1 hu2 =>
          (hfr₃ _ (hne_out _ (heps_lt_out _ (hlt_r_ac u hu2)))).trans (hZ₂.hacc u hu1 hu2),
        fun u v hu hv h =>
          (hfr₃ _ (hne_out _ (heps_lt_out _ (eps_lt_reach hu hv)))).trans (hZ₂.heps u v hu hv h),
        fun u a v hu ha hv h =>
          (hfr₃ _ (hne_out _ (heps_lt_out _ (hlt_r_stp u a v hu ha hv)))).trans
            (hZ₂.hstep u a v hu ha hv h)⟩
    · intro u a v hu ha hv hge
      rw [hzMem, hfr₃ _ (hne_out _ (hnt_lt_out u a v hu ha hv))]
      exact hntZ₂ u a v hu ha hv (by rw [hm_sum] at hge; omega)
    · intro a ha
      rw [hzMem, hfr₃ a (hne_out a (by omega)), hfr₂In a ha, hfr₁In a ha]
    · intro u hu
      rw [hzMem, hfr₃ _ (hne_out _ (heps_lt_out _ (hlt_r_ac u (by omega)))),
        hfr₂Acc u (by omega), hfr₁Acc u hu]
    · intro u a v hu ha hv hout
      rw [hzMem, hfr₃ _ (hne_out _ (hnt_lt_out u a v hu ha hv))]
      by_cases h1 : u < off ∨ off + m₁ ≤ u ∨ v < off ∨ off + m₁ ≤ v
      · have h2 : u < off + m₁ ∨ off + m₁ + m₂ ≤ u ∨ v < off + m₁ ∨ off + m₁ + m₂ ≤ v := by
          rw [hm_sum] at hout; omega
        exact (hfr₂NT u a v hu ha hv h2).trans (hfr₁NT u a v hu ha hv h1)
      · rw [hm_sum] at hout; omega
  | not φ ih =>
    intro idx off pref x hL hfit hregs hidx hidxL hnext hoffS hsp houtBase houtPos houtFit
      hin hpref heps0 hnt0
    let init₁ := rpnShift off (formulaToRPN (smtToBfa φ).init)
    have hsc_not : (smtToBfa (.not φ)).stateCount = (smtToBfa φ).stateCount := rfl
    have hinit_eq : rpnShift off (formulaToRPN (smtToBfa (.not φ)).init) = init₁ ++ [2] := by
      change rpnShift off (formulaToRPN (smtToBfa φ).init ++ [2]) = _
      rw [rpnShift_append]; rfl
    have hlen₁ : (rpnShift off (formulaToRPN (smtToBfa φ).init)).length ≤ 6 * φ.size := by
      simpa only [rpnShift_length] using formulaToRPN_smtToBfa_init_length_le φ
    rw [smtToRPN_not] at hin
    rw [Block.holdsList_append_iff] at hin
    rcases hin with ⟨hin₁, hin8⟩
    rw [length_smtToRPN] at hin8
    rw [SingleSmtFormula.size_not] at hidxL houtFit
    obtain ⟨hstk_lt_out, hreach_le_out, _, _, hlt_r_st, hlt_r_ac, hlt_r_stp, hnt_lt_out⟩ :=
      driver_layout_bounds d L hL
    obtain ⟨y₁, hIt₁, hry₁, hy₁I, hy₁N, hy₁S, hy₁O, hhold₁, hacc₁, hnt₁, hZ₁, hntZ₁,
      hfr₁In, hfr₁Acc, hfr₁NT⟩ :=
      ih hL hfit hregs hidx (by omega) hnext (by omega) hsp houtBase houtPos (by omega)
        hin₁ hpref heps0 hnt0
    have htok8 : y₁.mem (1 + (idx + φ.size)) = 8 := by
      have hx8 : x.mem (1 + (idx + φ.size)) = 8 := by
        have := hin8.get 0 (by simp)
        simpa [Nat.add_assoc] using this
      exact (hfr₁In _ (by rw [baseStkLo_eq_succ]; omega)).trans hx8
    have hcond : Cond.Holds (.lt rIdx rL) y₁ := by
      simp only [Cond.Holds, hy₁I, hry₁.hL]; omega
    obtain ⟨z, hzExec, hzIdx, y₂, hPy₂, hzRegs, hzMem⟩ := exec_stepLoopBody_not (d := d) hL hfit
      hy₁I (by omega) htok8 (fun x' hx'r hx'm => by
        obtain ⟨y₂, hy₂E, hy₂R, hy₂P, hy₂O, hhold₂, hfr₂⟩ :=
          exec_stepNot (d := d) (L := L) (outBase0 := outBase0) (pref := pref ++ init₁)
            hfit (hry₁.of_preserves fun r hr => hx'r r (by omega))
            ((hx'r rOutPos (by decide)).trans hy₁O)
            (by simp only [List.length_append, init₁]; omega)
            (by rw [hx'm]; exact hhold₁)
        exact ⟨y₂, hy₂E, (hy₂P rIdx (by decide) (by decide)).trans
            ((hx'r rIdx (by decide)).trans hy₁I),
          And.intro hy₂R (And.intro (fun r hr hne => (hy₂P r hr hne).trans (hx'r r hr))
            (And.intro hy₂O (And.intro hhold₂
              (fun a ha => (hfr₂ a ha).trans (by rw [hx'm])))))⟩)
    rcases hPy₂ with ⟨hy₂R, hy₂P, hy₂O, hhold₂, hfr₂⟩
    have heps_lt_out : ∀ a, a < baseReach d L → a < baseOut d L := fun a ha => by omega
    have hne_out : ∀ a, a < baseOut d L → a ≠ outBase0 + (pref ++ init₁).length :=
      fun a ha => by omega
    refine ⟨z, (hIt₁.trans (IterExec.single hcond hzExec)).mono (by
        have hadd_t : φ.size * smtStepBudget d L + smtStepBudget d L =
            (1 + φ.size) * smtStepBudget d L := by ring
        have h100 : 5 + 55 + 2 ≤ smtStepBudget d L := by simp [smtStepBudget]
        rw [SingleSmtFormula.size_not]; omega),
      hy₂R.of_preserves (fun r hr => hzRegs r (by omega)),
      by rw [hzIdx, SingleSmtFormula.size_not]; omega,
      (hzRegs rNextSt (by decide)).trans ((hy₂P rNextSt (by decide) (by decide)).trans hy₁N),
      (hzRegs rSp (by decide)).trans ((hy₂P rSp (by decide) (by decide)).trans hy₁S),
      by rw [(hzRegs rOutPos (by decide)).trans hy₂O, hinit_eq, List.append_assoc],
      by rw [hzMem, hinit_eq]; simpa [List.append_assoc] using hhold₂,
      fun q => by
        rw [hzMem, hfr₂ _ (hne_out _ (heps_lt_out _ (hlt_r_ac _ (by omega))))]
        exact hacc₁ q,
      fun q₁ hq₁ a ha q₂ hq₂ => by
        rw [hzMem, hfr₂ _ (hne_out _ (hnt_lt_out _ _ _ (by omega) ha (by omega)))]
        exact hnt₁ q₁ hq₁ a ha q₂ hq₂,
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [hzMem]
      refine ⟨fun u hu1 hu2 =>
          (hfr₂ _ (hne_out _ (heps_lt_out _ (hlt_r_st u hu2)))).trans (hZ₁.hstart u hu1 hu2),
        fun u hu1 hu2 =>
          (hfr₂ _ (hne_out _ (heps_lt_out _ (hlt_r_ac u hu2)))).trans (hZ₁.hacc u hu1 hu2),
        fun u v hu hv h =>
          (hfr₂ _ (hne_out _ (heps_lt_out _ (eps_lt_reach hu hv)))).trans (hZ₁.heps u v hu hv h),
        fun u a v hu ha hv h =>
          (hfr₂ _ (hne_out _ (heps_lt_out _ (hlt_r_stp u a v hu ha hv)))).trans
            (hZ₁.hstep u a v hu ha hv h)⟩
    · intro u a v hu ha hv hge
      rw [hzMem, hfr₂ _ (hne_out _ (hnt_lt_out u a v hu ha hv))]
      exact hntZ₁ u a v hu ha hv hge
    · intro a ha; rw [hzMem, hfr₂ a (hne_out a (by omega)), hfr₁In a ha]
    · intro u hu
      rw [hzMem, hfr₂ _ (hne_out _ (heps_lt_out _ (hlt_r_ac u (by omega)))), hfr₁Acc u hu]
    · intro u a v hu ha hv hout
      rw [hzMem, hfr₂ _ (hne_out _ (hnt_lt_out u a v hu ha hv)), hfr₁NT u a v hu ha hv hout]

end Papers.arxiv_1708_09073
