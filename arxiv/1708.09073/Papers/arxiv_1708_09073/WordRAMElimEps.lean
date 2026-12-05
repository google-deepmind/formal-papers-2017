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


public import Papers.arxiv_1708_09073.RPN
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Verified Word-RAM Subroutines for Warshall Closure and Epsilon Elimination

This module implements and verifies the branch-free fixed-stride Word-RAM subroutines for
$O(n^3)$ Warshall reflexive-transitive closure (`warshallCode`), ε-eliminated initial-formula
streaming (`elimEpsInitCode`), and ε-eliminated transition-table computation
(`elimEpsTransCode`) used to prove **Theorem 1 (Polynomial time encoding)**
(`main.tex:270–274`) in `PolyTime.lean`.

## Main definitions

* `Papers.arxiv_1708_09073.warshallCode`: $O(n^3)$ Warshall transitive closure on `[rLo, rHi)`.
* `Papers.arxiv_1708_09073.elimEpsInitCode`: streams `rpnShift lo (formulaToRPN init)` into the
  output buffer.
* `Papers.arxiv_1708_09073.elimEpsTransCode`: computes `nfaTrans` on
  `[rLo, rHi) × [0, d) × [rLo, rHi)`.

## Main results

* `Papers.arxiv_1708_09073.exec_warshall`,
  `Papers.arxiv_1708_09073.exec_elimEpsInit`,
  `Papers.arxiv_1708_09073.exec_elimEpsTrans`.
-/

public section

namespace Papers.arxiv_1708_09073

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.WordRAM

private def warshallInitCode : Code .standard 26 :=
  ram[
    rU ← rLo;
    while rU < rHi do [
      rV ← rLo;
      while rV < rHi do [
        rT1 ← rU * rS;
        rT1 ← rT1 + rV;
        rT2 ← rEps + rT1;
        rT2 ← *rT2;
        rT3 ← rReach + rT1;
        *rT3 ← rT2;
        rT1 ← #1;
        rV ← rV + rT1
      ];
      rT1 ← rU * rS;
      rT1 ← rT1 + rU;
      rT3 ← rReach + rT1;
      rT2 ← #1;
      *rT3 ← rT2;
      rU ← rU + rT2
    ]
  ]

private def warshallLoopCode : Code .standard 26 :=
  ram[
    rK ← rLo;
    while rK < rHi do [
      rU ← rLo;
      while rU < rHi do [
        rT1 ← rU * rS;
        rT1 ← rT1 + rK;
        rT1 ← rReach + rT1;
        rQ2 ← *rT1;
        rV ← rLo;
        while rV < rHi do [
          rT1 ← rK * rS;
          rT1 ← rT1 + rV;
          rT1 ← rReach + rT1;
          rT1 ← *rT1;
          rT1 ← rQ2 &&& rT1;
          rT2 ← rU * rS;
          rT2 ← rT2 + rV;
          rT2 ← rReach + rT2;
          rT3 ← *rT2;
          rT3 ← rT3 ||| rT1;
          *rT2 ← rT3;
          rT1 ← #1;
          rV ← rV + rT1
        ];
        rT1 ← #1;
        rU ← rU + rT1
      ];
      rT1 ← #1;
      rK ← rK + rT1
    ]
  ]

/-- Branch-free $O(n^3)$ Word-RAM Warshall reflexive-transitive closure on `[rLo, rHi)`
writing into `reachMat`. -/
def warshallCode : Code .standard 26 :=
  ram[
    ⟪warshallInitCode⟫;
    ⟪warshallLoopCode⟫
  ]

private theorem exec_warshallInit {d L w lo : ℕ} {E : FinEpsNFA (Fin d)} {x : Data 26}
    (hL : 2 ≤ L) (hfit : Fits w (maxVal d L)) (hregs : RegsOk d L x)
    (hlo : x.regs rLo = lo) (hhi : x.regs rHi = lo + E.stateCount)
    (hE : HoldsEpsInterval d L lo x.mem E) :
    ∃ y, ExecWithin w warshallInitCode x y
        (E.stateCount * (10 * E.stateCount + 12) + 3) ∧
      PreservesPersistent x y ∧ y.regs rLo = lo ∧ y.regs rHi = lo + E.stateCount ∧
      (∀ i j : Fin E.stateCount,
        y.mem (baseReach d L + (lo + i.val) * stride L + (lo + j.val)) =
          ((i == j) || E.eps i j).toNat) ∧
      (∀ a, a < baseReach d L ∨ baseNStart d L ≤ a → y.mem a = x.mem a) := by
  let n := E.stateCount
  let hi := lo + n
  have hhiS : hi ≤ stride L := hE.hhi
  have h1fit : Fits w 1 := fits_of_le_200 hfit (by decide)
  unfold warshallInitCode
  wram_exec [hlo]
  -- Phase 1: initialize reach[u, v] = (u == v || eps[u, v])
  let Pinit (ju : ℕ) (y : Data 26) : Prop :=
    lo ≤ ju ∧ ju ≤ hi ∧ PreservesPersistent x y ∧ y.regs rLo = lo ∧ y.regs rHi = hi ∧
    (∀ i j : Fin n, lo + i.val < ju →
      y.mem (baseReach d L + (lo + i.val) * stride L + (lo + j.val)) =
        ((i == j) || E.eps i j).toNat) ∧
    (∀ a, a < baseReach d L ∨ baseNStart d L ≤ a → y.mem a = x.mem a)
  refine WP.of_spec (ExecWithin.loop_count (T := 10 * n + 10) (index := rU) (limit := rHi) Pinit
    (fun y hP => hP.2.2.2.2.1) ?_ (by wram_simp; omega) ?_) ?_
  · intro y hP hlt
    rcases hP with ⟨hloj, hjhi, hpres, hyLo, hyHi, hdone, hframe⟩
    set u := y.regs rU with hu_def
    have hu_lt : u < hi := by simpa only [hyHi] using hlt
    have hu_S : u < stride L := by omega
    have huf : u - lo < n := by omega
    let uf : Fin n := ⟨u - lo, huf⟩
    have hu_eq : lo + uf.val = u := by simp [uf]; omega
    have hry := hregs.of_preserves (fun r hr => hpres r (by omega))
    wram_exec [hyLo]
    let PinitV (jv : ℕ) (z : Data 26) : Prop :=
      lo ≤ jv ∧ jv ≤ hi ∧ PreservesPersistent x z ∧
      z.regs rLo = lo ∧ z.regs rHi = hi ∧ z.regs rU = u ∧
      (∀ i j : Fin n, lo + i.val < u →
        z.mem (baseReach d L + (lo + i.val) * stride L + (lo + j.val)) =
          ((i == j) || E.eps i j).toNat) ∧
      (∀ j : Fin n, lo + j.val < jv →
        z.mem (baseReach d L + u * stride L + (lo + j.val)) = (E.eps uf j).toNat) ∧
      (∀ a, a < baseReach d L ∨ baseNStart d L ≤ a → z.mem a = x.mem a)
    refine WP.of_spec (ExecWithin.loop_count (T := 8) (index := rV) (limit := rHi) PinitV
      (fun z hPz => hPz.2.2.2.2.1) ?_ (by wram_simp; omega) ?_) ?_
    · intro z hPz hltv
      rcases hPz with ⟨hlov, jvhi, hpresz, hzLo, hzHi, hzU, hprev, hcur, hfrz⟩
      set v := z.regs rV with hv_def
      have hv_lt : v < hi := by simpa only [hzHi] using hltv
      have hv_S : v < stride L := by omega
      have hvf : v - lo < n := by omega
      let vf : Fin n := ⟨v - lo, hvf⟩
      have hv_eq : lo + vf.val = v := by simp [vf]; omega
      have hrz := hregs.of_preserves (fun r hr => hpresz r (by omega))
      have heps_eq : z.mem (baseEps L + (u * stride L + v)) = (E.eps uf vf).toNat := by
        have hlt_br : baseEps L + (u * stride L + v) < baseReach d L := by
          have := eps_lt_reach (d := d) hu_S hv_S; omega
        rw [hfrz _ (.inl hlt_br)]
        simpa [hu_eq, hv_eq, Nat.add_assoc] using hE.heps uf vf
      have hf_uS : Fits w (u * stride L) := fits_of_le_maxVal hfit (by
        have := mul_stride_le_maxVal (d := d) hL hu_S hv_S; omega)
      have hf_uSv : Fits w (u * stride L + v) :=
        fits_of_le_maxVal hfit (mul_stride_le_maxVal hL hu_S hv_S)
      have hf_eps : Fits w (baseEps L + (u * stride L + v)) := fits_of_le_maxVal hfit (by
        have := addr_eps_le (d := d) hL hu_S hv_S; omega)
      have hf_ev : Fits w (z.mem (baseEps L + (u * stride L + v))) := fits_of_le_maxVal hfit (by
        rw [heps_eq]; exact (Bool.toNat_le (E.eps uf vf)).trans (le_maxVal_of_le_200 (by decide)))
      have hf_rch : Fits w (baseReach d L + (u * stride L + v)) := fits_of_le_maxVal hfit (by
        have := addr_reach_le (d := d) hL hu_S hv_S; omega)
      have hf_v1 : Fits w (v + 1) := fits_of_le_maxVal hfit (u_add_one_le_maxVal hL hv_S)
      wram_exec [hrz.hS, hrz.hEps, hrz.hReach, hzU, h1fit, hf_uS, hf_uSv, hf_eps, hf_ev, hf_rch,
        hf_v1]
      dsimp only [PinitV]
      wram_simp [hzLo, hzHi, hzU, ← hv_def]
      refine ⟨by omega, by omega, fun r hr => ?_, ?_, ?_, ?_⟩
      · have h1 : r ≠ rV := reg_ne_of_lt hr (by decide)
        have h2 : r ≠ rT1 := reg_ne_of_lt hr (by decide)
        have h3 : r ≠ rT2 := reg_ne_of_lt hr (by decide)
        have h4 : r ≠ rT3 := reg_ne_of_lt hr (by decide)
        rw [← hpresz r hr]; simp [h1, h2, h3, h4]
      · intro i j hij
        have hne : baseReach d L + (lo + i.val) * stride L + (lo + j.val) ≠
            baseReach d L + (u * stride L + v) := by
          have := baseReach_idx_ne (d := d) (L := L) (u₁ := lo + i.val) (v₁ := lo + j.val)
            (u₂ := u) (v₂ := v) (by omega) hv_S (.inl (by omega))
          omega
        simp only [Data.set_mem, Data.write_mem]
        rw [Function.update_of_ne hne, hprev i j hij]
      · intro j hj
        by_cases hvv : lo + j.val = v
        · have hjf : j = vf := Fin.ext (by simp [vf]; omega)
          subst hjf
          have hassoc : baseReach d L + u * stride L + (lo + vf.val) =
              baseReach d L + (u * stride L + v) := by omega
          simp only [Data.set_mem, Data.write_mem]
          rw [hassoc, Function.update_self, heps_eq]
        · have hne : baseReach d L + u * stride L + (lo + j.val) ≠
              baseReach d L + (u * stride L + v) := by omega
          simp only [Data.set_mem, Data.write_mem]
          rw [Function.update_of_ne hne, hcur j (by omega)]
      · intro a ha
        have hne : a ≠ baseReach d L + (u * stride L + v) := by
          have := reach_lt_nStart (d := d) hu_S hv_S
          rcases ha with hlt | hge <;> omega
        simp only [Data.set_mem, Data.write_mem]
        rw [Function.update_of_ne hne, hfrz a ha]
    · dsimp only [PinitV]
      wram_simp [hyLo, hyHi, ← hu_def]
      refine ⟨le_rfl, by omega, fun r hr => ?_, hdone, fun j hj => by omega, hframe⟩
      have h1 : r ≠ rV := reg_ne_of_lt hr (by decide)
      rw [← hpres r hr]; simp [h1]
    · rintro z ⟨⟨_, _, hpresz, hzLo, hzHi, hzU, hprev, hcur, hfrz⟩, _⟩
      have hrz := hregs.of_preserves (fun r hr => hpresz r (by omega))
      have hf_uS : Fits w (u * stride L) := fits_of_le_maxVal hfit (by
        have := mul_stride_le_maxVal (d := d) hL hu_S hu_S; omega)
      have hf_uSu : Fits w (u * stride L + u) :=
        fits_of_le_maxVal hfit (mul_stride_le_maxVal hL hu_S hu_S)
      have hf_rch : Fits w (baseReach d L + (u * stride L + u)) := fits_of_le_maxVal hfit (by
        have := addr_reach_le (d := d) hL hu_S hu_S; omega)
      have hf_u1 : Fits w (u + 1) := fits_of_le_maxVal hfit (u_add_one_le_maxVal hL hu_S)
      wram_exec [hrz.hS, hrz.hReach, hzU, h1fit, hf_uS, hf_uSu, hf_rch, hf_u1]
      dsimp only [Pinit]
      wram_simp [hzLo, hzHi, hzU]
      refine ⟨by omega, by omega, fun r hr => ?_, ?_, ?_⟩
      · have h1 : r ≠ rU := reg_ne_of_lt hr (by decide)
        have h2 : r ≠ rT1 := reg_ne_of_lt hr (by decide)
        have h3 : r ≠ rT2 := reg_ne_of_lt hr (by decide)
        have h4 : r ≠ rT3 := reg_ne_of_lt hr (by decide)
        rw [← hpresz r hr]; simp [h1, h2, h3, h4]
      · intro i j hij
        by_cases huu : lo + i.val = u
        · have hif : i = uf := Fin.ext (by simp [uf]; omega)
          subst hif
          by_cases huv : uf = j
          · subst huv
            have hassoc : baseReach d L + (lo + uf.val) * stride L + (lo + uf.val) =
                baseReach d L + (u * stride L + u) := by rw [hu_eq]; omega
            simp only [Data.set_mem, Data.write_mem]
            rw [hassoc, Function.update_self]; simp
          · have hne : baseReach d L + (lo + uf.val) * stride L + (lo + j.val) ≠
                baseReach d L + (u * stride L + u) := by
              have : uf.val ≠ j.val := fun h => huv (Fin.ext h)
              have := baseReach_idx_ne (d := d) (L := L) (u₁ := lo + uf.val) (v₁ := lo + j.val)
                (u₂ := u) (v₂ := u) (by omega) hu_S (.inr (by omega))
              omega
            have hbeq : (uf == j) = false := beq_false_of_ne huv
            simp only [Data.set_mem, Data.write_mem]
            rw [Function.update_of_ne hne, hu_eq, hbeq, Bool.false_or]
            have hj_hi : lo + j.val < hi := by omega
            exact hcur j hj_hi
        · have hne : baseReach d L + (lo + i.val) * stride L + (lo + j.val) ≠
              baseReach d L + (u * stride L + u) := by
            have := baseReach_idx_ne (d := d) (L := L) (u₁ := lo + i.val) (v₁ := lo + j.val)
              (u₂ := u) (v₂ := u) (by omega) hu_S (.inl huu)
            omega
          simp only [Data.set_mem, Data.write_mem]
          rw [Function.update_of_ne hne, hprev i j (by omega)]
      · intro a ha
        have hne : a ≠ baseReach d L + (u * stride L + u) := by
          have := reach_lt_nStart (d := d) hu_S hu_S
          rcases ha with hlt | hge <;> omega
        simp only [Data.set_mem, Data.write_mem]
        rw [Function.update_of_ne hne, hfrz a ha]
  · dsimp only [Pinit]
    wram_simp [hlo, hhi, hi, n]
    refine ⟨le_rfl, by omega, fun r hr => ?_, fun i _ hi' => by omega, fun _ _ => trivial⟩
    have h1 : r ≠ rU := reg_ne_of_lt hr (by decide)
    simp [h1]
  · rintro y ⟨⟨_, _, hpres, hyLo, hyHi, hdone, hframe⟩, _⟩
    refine ⟨?_, hpres, hyLo, hyHi, fun i j => hdone i j (by omega), hframe⟩
    wram_simp
    have hsub : hi - lo = E.stateCount := by omega
    rw [hsub]

private theorem exec_warshallLoop {d L w lo : ℕ} {E : FinEpsNFA (Fin d)} {x : Data 26}
    (hL : 2 ≤ L) (hfit : Fits w (maxVal d L)) (hregs : RegsOk d L x)
    (hlo : x.regs rLo = lo) (hhi : x.regs rHi = lo + E.stateCount)
    (hhiS : lo + E.stateCount ≤ stride L)
    (hinit : ∀ i j : Fin E.stateCount,
      x.mem (baseReach d L + (lo + i.val) * stride L + (lo + j.val)) =
        ((i == j) || E.eps i j).toNat) :
    ∃ y, ExecWithin w warshallLoopCode x y
        (E.stateCount * (E.stateCount * (15 * E.stateCount + 11) + 8) + 3) ∧
      PreservesPersistent x y ∧ y.regs rLo = lo ∧ y.regs rHi = lo + E.stateCount ∧
      (∀ i j : Fin E.stateCount,
        y.mem (baseReach d L + (lo + i.val) * stride L + (lo + j.val)) =
          (warshallClosure E.stateCount E.eps i j).toNat) ∧
      (∀ a, a < baseReach d L ∨ baseNStart d L ≤ a → y.mem a = x.mem a) := by
  let n := E.stateCount
  let hi := lo + n
  have h1fit : Fits w 1 := fits_of_le_200 hfit (by decide)
  let stepFn (m : ℕ) : Fin n → Fin n → Bool :=
    ((List.finRange n).take m).foldl warshallPivot (fun i j => (i == j) || E.eps i j)
  unfold warshallLoopCode
  wram_exec [hlo]
  let Pk (jk : ℕ) (y : Data 26) : Prop :=
    lo ≤ jk ∧ jk ≤ hi ∧ PreservesPersistent x y ∧ y.regs rLo = lo ∧ y.regs rHi = hi ∧
    (∀ i j : Fin n, y.mem (baseReach d L + (lo + i.val) * stride L + (lo + j.val)) =
      (stepFn (jk - lo) i j).toNat) ∧
    (∀ a, a < baseReach d L ∨ baseNStart d L ≤ a → y.mem a = x.mem a)
  refine WP.of_spec (ExecWithin.loop_count (T := n * (15 * n + 11) + 6) (index := rK)
    (limit := rHi) Pk (fun y hP => hP.2.2.2.2.1) ?_ (by wram_simp; omega) ?_) ?_
  · intro y hP hlt
    rcases hP with ⟨hlok, jkhi, hpres, hyLo, hyHi, hmat, hframe⟩
    set k := y.regs rK with hk_def
    have hk_lt : k < hi := by simpa only [hyHi] using hlt
    have hk_S : k < stride L := by omega
    have hkf : k - lo < n := by omega
    let kf : Fin n := ⟨k - lo, hkf⟩
    have hk_eq : lo + kf.val = k := by simp [kf]; omega
    have hstep_succ : ∀ i j : Fin n,
        stepFn (k + 1 - lo) i j =
          (stepFn (k - lo) i j || (stepFn (k - lo) i kf && stepFn (k - lo) kf j)) := by
      intro i j
      have htake : (List.finRange n).take (k + 1 - lo) =
          (List.finRange n).take (k - lo) ++ [kf] := by
        have hsub : k + 1 - lo = (k - lo) + 1 := by omega
        rw [hsub, List.take_succ_eq_append_getElem (by simp [hkf])]
        simp [kf]
      simp only [stepFn, htake, List.foldl_append, List.foldl_cons, List.foldl_nil,
        warshallPivot_apply]
    wram_exec [hyLo]
    let Pu (ju : ℕ) (y' : Data 26) : Prop :=
      lo ≤ ju ∧ ju ≤ hi ∧ PreservesPersistent x y' ∧
      y'.regs rLo = lo ∧ y'.regs rHi = hi ∧ y'.regs rK = k ∧
      (∀ i j : Fin n,
        y'.mem (baseReach d L + (lo + i.val) * stride L + (lo + j.val)) =
          if lo + i.val < ju then (stepFn (k + 1 - lo) i j).toNat
          else (stepFn (k - lo) i j).toNat) ∧
      (∀ a, a < baseReach d L ∨ baseNStart d L ≤ a → y'.mem a = x.mem a)
    refine WP.of_spec (ExecWithin.loop_count (T := 15 * n + 9) (index := rU) (limit := rHi) Pu
      (fun y' hPu => hPu.2.2.2.2.1) ?_ (by wram_simp; omega) ?_) ?_
    · intro y' hPu hltu
      rcases hPu with ⟨hlou, juhi, hpres', hy'Lo, hy'Hi, hy'K, hmat', hfr'⟩
      set u := y'.regs rU with hu_def
      have hu_lt : u < hi := by simpa only [hy'Hi] using hltu
      have hu_S : u < stride L := by omega
      have huf : u - lo < n := by omega
      let uf : Fin n := ⟨u - lo, huf⟩
      have hu_eq : lo + uf.val = u := by simp [uf]; omega
      have hry' := hregs.of_preserves (fun r hr => hpres' r (by omega))
      have huk_eq : y'.mem (baseReach d L + (u * stride L + k)) =
          (stepFn (k - lo) uf kf).toNat := by
        have h := hmat' uf kf
        rw [hu_eq, hk_eq] at h
        have hnot : ¬ (u < u) := Nat.lt_irrefl u
        simp only [hnot, ↓reduceIte] at h
        simpa [Nat.add_assoc] using h
      have hf_uS : Fits w (u * stride L) := fits_of_le_maxVal hfit (by
        have := addr_reach_le (d := d) hL hu_S hk_S; omega)
      have hf_uSk : Fits w (u * stride L + k) := fits_of_le_maxVal hfit (by
        have := addr_reach_le (d := d) hL hu_S hk_S; omega)
      have hf_ruk : Fits w (baseReach d L + (u * stride L + k)) := fits_of_le_maxVal hfit (by
        have := addr_reach_le (d := d) hL hu_S hk_S; omega)
      have hf_ukv : Fits w (y'.mem (baseReach d L + (u * stride L + k))) :=
        fits_of_le_200 hfit (by rw [huk_eq]; exact (Bool.toNat_le _).trans (by decide))
      have hf_u1 : Fits w (u + 1) := fits_of_le_maxVal hfit (u_add_one_le_maxVal hL hu_S)
      wram_exec [hry'.hS, hry'.hReach, hy'K, hy'Lo, hf_uS, hf_uSk, hf_ruk, hf_ukv]
      let Pv (jv : ℕ) (z : Data 26) : Prop :=
        lo ≤ jv ∧ jv ≤ hi ∧ PreservesPersistent x z ∧
        z.regs rLo = lo ∧ z.regs rHi = hi ∧ z.regs rK = k ∧ z.regs rU = u ∧
        z.regs rQ2 = (stepFn (k - lo) uf kf).toNat ∧
        (∀ i j : Fin n,
          z.mem (baseReach d L + (lo + i.val) * stride L + (lo + j.val)) =
            if lo + i.val < u then (stepFn (k + 1 - lo) i j).toNat
            else if lo + i.val = u ∧ lo + j.val < jv then (stepFn (k + 1 - lo) i j).toNat
            else (stepFn (k - lo) i j).toNat) ∧
        (∀ a, a < baseReach d L ∨ baseNStart d L ≤ a → z.mem a = x.mem a)
      refine WP.of_spec (ExecWithin.loop_count (T := 13) (index := rV) (limit := rHi) Pv
        (fun z hPv => hPv.2.2.2.2.1) ?_ (by wram_simp; omega) ?_) ?_
      · intro z hPv hltv
        rcases hPv with ⟨hlov, jvhi, hpresz, hzLo, hzHi, hzK, hzU, hzQ2, hmatz, hfrz⟩
        set v := z.regs rV with hv_def
        have hv_lt : v < hi := by simpa only [hzHi] using hltv
        have hv_S : v < stride L := by omega
        have hvf : v - lo < n := by omega
        let vf : Fin n := ⟨v - lo, hvf⟩
        have hv_eq : lo + vf.val = v := by simp [vf]; omega
        have hrz := hregs.of_preserves (fun r hr => hpresz r (by omega))
        have hkv_eq : z.mem (baseReach d L + (k * stride L + v)) =
            (stepFn (k - lo) kf vf).toNat := by
          have h := hmatz kf vf
          rw [hk_eq, hv_eq] at h
          have hkp : stepFn (k + 1 - lo) kf vf = stepFn (k - lo) kf vf := by
            rw [hstep_succ]; cases stepFn (k - lo) kf vf <;> simp
          by_cases hku : k < u
          · simp only [hku, ↓reduceIte, hkp] at h; simpa [Nat.add_assoc] using h
          · by_cases hkeq : k = u ∧ v < v
            · omega
            · simp only [hku, hkeq, ↓reduceIte] at h; simpa [Nat.add_assoc] using h
        have huv_eq : z.mem (baseReach d L + (u * stride L + v)) =
            (stepFn (k - lo) uf vf).toNat := by
          have h := hmatz uf vf
          rw [hu_eq, hv_eq] at h
          have h1 : ¬ (u < u) := Nat.lt_irrefl u
          have h2 : ¬ (v < v) := Nat.lt_irrefl v
          simp only [h1, h2, and_false, ↓reduceIte] at h; simpa [Nat.add_assoc] using h
        have hf_kS : Fits w (k * stride L) := fits_of_le_maxVal hfit (by
          have := addr_reach_le (d := d) hL hk_S hv_S; omega)
        have hf_kSv : Fits w (k * stride L + v) := fits_of_le_maxVal hfit (by
          have := addr_reach_le (d := d) hL hk_S hv_S; omega)
        have hf_rkv : Fits w (baseReach d L + (k * stride L + v)) := fits_of_le_maxVal hfit (by
          have := addr_reach_le (d := d) hL hk_S hv_S; omega)
        have hf_kvv : Fits w (z.mem (baseReach d L + (k * stride L + v))) :=
          fits_of_le_200 hfit (by rw [hkv_eq]; exact (Bool.toNat_le _).trans (by decide))
        have hf_and : Fits w ((stepFn (k - lo) uf kf).toNat &&&
            z.mem (baseReach d L + (k * stride L + v))) := fits_of_le_200 hfit (by
          rw [hkv_eq, land_bool_toNat]; exact (Bool.toNat_le _).trans (by decide))
        have hf_uSv : Fits w (u * stride L + v) := fits_of_le_maxVal hfit (by
          have := addr_reach_le (d := d) hL hu_S hv_S; omega)
        have hf_ruv : Fits w (baseReach d L + (u * stride L + v)) := fits_of_le_maxVal hfit (by
          have := addr_reach_le (d := d) hL hu_S hv_S; omega)
        have hf_uvv : Fits w (z.mem (baseReach d L + (u * stride L + v))) :=
          fits_of_le_200 hfit (by rw [huv_eq]; exact (Bool.toNat_le _).trans (by decide))
        have hf_or : Fits w (z.mem (baseReach d L + (u * stride L + v)) |||
            ((stepFn (k - lo) uf kf).toNat &&& z.mem (baseReach d L + (k * stride L + v)))) :=
          fits_of_le_maxVal hfit (by
            rw [huv_eq, hkv_eq, land_bool_toNat, lor_bool_toNat]
            exact (Bool.toNat_le _).trans (le_maxVal_of_le_200 (by decide)))
        have hf_v1 : Fits w (v + 1) := fits_of_le_maxVal hfit (u_add_one_le_maxVal hL hv_S)
        wram_exec [hrz.hS, hrz.hReach, hzK, hzU, hzQ2, h1fit, hf_kS, hf_kSv, hf_rkv, hf_kvv,
          hf_and, hf_uS, hf_uSv, hf_ruv, hf_uvv, hf_or, hf_v1]
        dsimp only [Pv]
        wram_simp [hzLo, hzHi, hzK, hzU, hzQ2, ← hv_def]
        refine ⟨by omega, by omega, fun r hr => ?_, ?_, ?_⟩
        · rw [← hpresz r hr]; simp [reg_ne_of_lt hr (by decide : rV.val ≥ 16),
            reg_ne_of_lt hr (by decide : rT1.val ≥ 16), reg_ne_of_lt hr (by decide : rT2.val ≥ 16),
            reg_ne_of_lt hr (by decide : rT3.val ≥ 16)]
        · intro i j
          by_cases hpair : lo + i.val = u ∧ lo + j.val = v
          · rcases hpair with ⟨hiu, hjv⟩
            have hiuf : i = uf := Fin.ext (by simp [uf]; omega)
            have hjvf : j = vf := Fin.ext (by simp [vf]; omega)
            subst hiuf; subst hjvf
            have hassoc : baseReach d L + (u * stride L + v) =
                baseReach d L + u * stride L + v := by omega
            have hlt1 : ¬ (u < u) := Nat.lt_irrefl u
            simp only [Data.set_mem, Data.write_mem, hu_eq, hv_eq, hlt1, true_and,
              Nat.lt_succ_self, ↓reduceIte]
            rw [hassoc, Function.update_self, ← hassoc, huv_eq, hkv_eq, land_bool_toNat,
              lor_bool_toNat, hstep_succ]
          · have hne : baseReach d L + (lo + i.val) * stride L + (lo + j.val) ≠
                baseReach d L + (u * stride L + v) := by
              have hdiff : lo + i.val ≠ u ∨ lo + j.val ≠ v := by omega
              have := baseReach_idx_ne (d := d) (L := L) (u₁ := lo + i.val) (v₁ := lo + j.val)
                (u₂ := u) (v₂ := v) (by omega) hv_S hdiff
              omega
            simp only [Data.set_mem, Data.write_mem]
            rw [Function.update_of_ne hne, hmatz i j]
            by_cases h1 : lo + i.val < u
            · simp [h1]
            · by_cases h2 : lo + i.val = u
              · have hne_j : lo + j.val ≠ v := by omega
                have hiff : lo + j.val < v + 1 ↔ lo + j.val < v := by omega
                simp [h2, hiff]
              · simp [h1, h2]
        · intro a ha
          have hne : a ≠ baseReach d L + (u * stride L + v) := by
            have := reach_lt_nStart (d := d) hu_S hv_S
            rcases ha with hlt | hge <;> omega
          simp only [Data.set_mem, Data.write_mem]
          rw [Function.update_of_ne hne, hfrz a ha]
      · dsimp only [Pv]
        wram_simp [hy'Lo, hy'Hi, hy'K, ← hu_def, huk_eq]
        refine ⟨le_rfl, by omega, fun r hr => ?_, ?_, hfr'⟩
        · have h1 : r ≠ rT1 := reg_ne_of_lt hr (by decide)
          have h2 : r ≠ rQ2 := reg_ne_of_lt hr (by decide)
          have h3 : r ≠ rV := reg_ne_of_lt hr (by decide)
          rw [← hpres' r hr]; simp [h1, h2, h3]
        · intro i j
          have h := hmat' i j
          have hnot : ¬ (lo + i.val = u ∧ lo + j.val < lo) := by omega
          simp only [hnot, ↓reduceIte, h]
      · rintro z ⟨⟨_, _, hpresz, hzLo, hzHi, hzK, hzU, _, hmatz, hfrz⟩, _⟩
        wram_exec [hzU, h1fit, hf_u1]
        dsimp only [Pu]
        wram_simp [hzLo, hzHi, hzK, hzU]
        refine ⟨by omega, by omega, fun r hr => ?_, ?_, hfrz⟩
        · have h1 : r ≠ rT1 := reg_ne_of_lt hr (by decide)
          have h2 : r ≠ rU := reg_ne_of_lt hr (by decide)
          rw [← hpresz r hr]; simp [h1, h2]
        · intro i j
          have h := hmatz i j
          have hj_lt : lo + j.val < hi := by omega
          by_cases h1 : lo + i.val < u
          · have h2 : lo + i.val < u + 1 := by omega
            simp only [h1, h2, ↓reduceIte] at h ⊢; exact h
          · by_cases h2 : lo + i.val = u
            · rw [h2] at h ⊢; simp only [Nat.lt_irrefl, hj_lt, and_self, Nat.lt_succ_self,
                ↓reduceIte] at h ⊢; exact h
            · have h3 : ¬ (lo + i.val < u + 1) := by omega
              simp only [h1, h2, false_and, h3, ↓reduceIte] at h ⊢; exact h
    · dsimp only [Pu]
      wram_simp [hyLo, hyHi, ← hk_def]
      refine ⟨le_rfl, by omega, fun r hr => ?_, fun i j => ?_, hframe⟩
      · have h1 : r ≠ rU := reg_ne_of_lt hr (by decide)
        rw [← hpres r hr]; simp [h1]
      · have hnot : ¬ (lo + i.val < lo) := by omega
        simp [hnot, hmat i j]
    · rintro y' ⟨⟨_, _, hpres', hy'Lo, hy'Hi, hy'K, hmat', hfr'⟩, _⟩
      have hf_k1 : Fits w (k + 1) := fits_of_le_maxVal hfit (u_add_one_le_maxVal hL hk_S)
      wram_exec [hy'K, h1fit, hf_k1]
      dsimp only [Pk]
      wram_simp [hy'Lo, hy'Hi, hy'K]
      refine ⟨?_, by omega, by omega, fun r hr => ?_, fun i j => ?_, hfr'⟩
      · have hsub : hi - lo = n := by omega
        rw [hsub]; ring_nf; omega
      · have h1 : r ≠ rT1 := reg_ne_of_lt hr (by decide)
        have h2 : r ≠ rK := reg_ne_of_lt hr (by decide)
        rw [← hpres' r hr]; simp [h1, h2]
      · have hi_lt : lo + i.val < hi := by omega
        simpa [hi_lt] using hmat' i j
  · dsimp only [Pk]
    wram_simp [hlo, hhi, hi, n]
    refine ⟨le_rfl, by omega, fun r hr => ?_, fun i j => ?_, fun _ _ => trivial⟩
    · have h1 : r ≠ rK := reg_ne_of_lt hr (by decide)
      simp [h1]
    · simpa [stepFn] using hinit i j
  · rintro y ⟨⟨_, _, hpres, hyLo, hyHi, hmat, hframe⟩, _⟩
    refine ⟨?_, hpres, hyLo, hyHi, fun i j => ?_, hframe⟩
    · wram_simp
      have hsub : hi - lo = E.stateCount := by omega
      rw [hsub]
    · have h := hmat i j
      have hsub : hi - lo = n := by omega
      rw [hsub] at h
      have htake : (List.finRange n).take n = List.finRange n := by simp
      simpa [stepFn, htake, warshallClosure_eq_foldl] using h

/-- Specification of `warshallCode`: computes `warshallClosure E.stateCount E.eps` inside
`reachMat` on `[lo, lo + E.stateCount)` within
`E.stateCount * (E.stateCount * (15 * E.stateCount + 21) + 20) + 6` instructions, touching ONLY
`reachMat`. -/
theorem exec_warshall {d L w lo : ℕ} {E : FinEpsNFA (Fin d)} {x : Data 26}
    (hL : 2 ≤ L) (hfit : Fits w (maxVal d L)) (hregs : RegsOk d L x)
    (hlo : x.regs rLo = lo) (hhi : x.regs rHi = lo + E.stateCount)
    (hE : HoldsEpsInterval d L lo x.mem E) :
    ∃ y, ExecWithin w warshallCode x y
        (E.stateCount * (E.stateCount * (15 * E.stateCount + 21) + 20) + 6) ∧
      PreservesPersistent x y ∧ y.regs rLo = lo ∧ y.regs rHi = lo + E.stateCount ∧
      (∀ i j : Fin E.stateCount,
        y.mem (baseReach d L + (lo + i.val) * stride L + (lo + j.val)) =
          (warshallClosure E.stateCount E.eps i j).toNat) ∧
      (∀ a, a < baseReach d L ∨ baseNStart d L ≤ a → y.mem a = x.mem a) := by
  unfold warshallCode
  apply WP.exists_execWithin
  apply WP.seq
  refine WP.of_spec (exec_warshallInit hL hfit hregs hlo hhi hE) ?_
  rintro y₁ ⟨hpres₁, hy₁Lo, hy₁Hi, hinit, hfr₁⟩
  have hry₁ := hregs.of_preserves (fun r hr => hpres₁ r (by omega))
  refine WP.of_spec (exec_warshallLoop hL hfit hry₁ hy₁Lo hy₁Hi hE.hhi hinit) ?_
  rintro y₂ ⟨hpres₂, hy₂Lo, hy₂Hi, hclo, hfr₂⟩
  refine ⟨?_, fun r hr => (hpres₂ r hr).trans (hpres₁ r hr), hy₂Lo, hy₂Hi, hclo,
    fun a ha => (hfr₂ a ha).trans (hfr₁ a ha)⟩
  have htime : E.stateCount * (E.stateCount * (15 * E.stateCount + 11) + 8) + 3 +
      (E.stateCount * (10 * E.stateCount + 12) + 3) =
      E.stateCount * (E.stateCount * (15 * E.stateCount + 21) + 20) + 6 := by ring
  omega

/-! ### Subroutine 5: `elimEpsInitCode` (Compute `nfaStart` and Stream `initRPN`) -/

/-- Word-RAM subroutine computing `nfaStart[v]` on `[rLo, rHi)` from `start` and `reach` and
streaming `rpnShift rLo (formulaToRPN (nfaToBfa (elimEps E)).init)` directly into the output
buffer at `rOutPos`. -/
def elimEpsInitCode : Code .standard 26 :=
  ram[
    rMid ← #1;
    rV ← rLo;
    while rV < rHi do [
      rQ2 ← #0;
      rU ← rLo;
      while rU < rHi do [
        rT1 ← rStart + rU;
        rT1 ← *rT1;
        rT2 ← rU * rS;
        rT2 ← rT2 + rV;
        rT2 ← rReach + rT2;
        rT2 ← *rT2;
        rT1 ← rT1 &&& rT2;
        rQ2 ← rQ2 ||| rT1;
        rT1 ← #1;
        rU ← rU + rT1
      ];
      rT1 ← rNStart + rV;
      *rT1 ← rQ2;
      rT1 ← #1;
      if rQ2 = rT1 then [
        rT2 ← #5;
        rT2 ← rT2 + rV;
        *rOutPos ← rT2;
        rOutPos ← rOutPos + rT1;
        if rMid = rT1 then [
          rMid ← #0
        ] else [
          rT2 ← #4;
          *rOutPos ← rT2;
          rOutPos ← rOutPos + rT1
        ]
      ] else [ rT2 ← #0 ];
      rT1 ← #1;
      rV ← rV + rT1
    ];
    rT1 ← #1;
    if rMid = rT1 then [
      rT2 ← #0;
      *rOutPos ← rT2;
      rOutPos ← rOutPos + rT1
    ] else [ rT2 ← #0 ]
  ]

/-- Specification of `elimEpsInitCode`: streams
`rpnShift lo (formulaToRPN (nfaToBfa (elimEps E)).init)`
at `rOutPos` within `E.stateCount * (12 * E.stateCount + 18) + 8` instructions. -/
theorem exec_elimEpsInit {d L w lo outBase0 : ℕ} {E : FinEpsNFA (Fin d)}
    {pref : List ℕ} {x : Data 26}
    (hL : 2 ≤ L) (hfit : Fits w (maxVal d L)) (hregs : RegsOk d L x)
    (hlo : x.regs rLo = lo) (hhi : x.regs rHi = lo + E.stateCount)
    (houtBase : baseOut d L ≤ outBase0)
    (houtPos : x.regs rOutPos = outBase0 + pref.length)
    (houtFit : outBase0 + pref.length + 2 * E.stateCount + 4 ≤ maxVal d L)
    (hpref : Block.HoldsList outBase0 pref x.mem)
    (hE : HoldsEpsInterval d L lo x.mem E)
    (hreach : ∀ i j : Fin E.stateCount,
      x.mem (baseReach d L + (lo + i.val) * stride L + (lo + j.val)) =
        (warshallClosure E.stateCount E.eps i j).toNat) :
    let initRPN := rpnShift lo (formulaToRPN (nfaToBfa (elimEps E)).init)
    ∃ y, ExecWithin w elimEpsInitCode x y (E.stateCount * (12 * E.stateCount + 22) + 12) ∧
      PreservesExceptOutPos x y ∧
      y.regs rLo = lo ∧ y.regs rHi = lo + E.stateCount ∧
      y.regs rOutPos = outBase0 + (pref ++ initRPN).length ∧
      Block.HoldsList outBase0 (pref ++ initRPN) y.mem ∧
      (∀ a, a < baseNStart d L ∨ (baseNTrans d L ≤ a ∧ a < outBase0 + pref.length) →
        y.mem a = x.mem a) := by
  let n := E.stateCount
  let hi := lo + n
  have hhiS : hi ≤ stride L := hE.hhi
  have h1fit : Fits w 1 := fits_of_le_200 hfit (by decide)
  have h4fit : Fits w 4 := fits_of_le_200 hfit (by decide)
  have h5fit : Fits w 5 := fits_of_le_200 hfit (by decide)
  have hnt : baseNTrans d L = baseNStart d L + stride L := rfl
  have hbo : baseNTrans d L ≤ baseOut d L := by have := baseOut_eq_add_trans d L; omega
  let startPred (i : Fin n) : Bool := (elimEps E).start i
  let tokItems (m : ℕ) : List (List ℕ) :=
    (((List.finRange n).take m).filter startPred).map fun i => [5 + (lo + i.val)]
  have hlen_stream : ∀ m, m ≤ n → (rpnOrStream (tokItems m)).length ≤ 2 * m := by
    intro m hm
    have hfl : (((List.finRange n).take m).filter startPred).length ≤ m :=
      (List.length_filter_le _ _).trans (by simp [hm])
    have hgen : ∀ ls : List (Fin n),
        (rpnOrStream (ls.map fun i => [5 + (lo + i.val)])).length ≤ 2 * ls.length := by
      intro ls
      cases ls with
      | nil => simp only [List.map_nil, rpnOrStream_nil, List.length_nil, Nat.mul_zero, le_rfl]
      | cons a t =>
        simp only [List.map_cons, rpnOrStream_cons, List.length_append, List.length_cons,
          List.length_nil]
        have hfm : ((t.map fun i : Fin n => [5 + (lo + i.val)]).flatMap fun s => s ++ [4]).length =
            2 * t.length := by
          induction t with
          | nil => simp
          | cons _ _ ih => simp [ih]; omega
        rw [hfm]; omega
    exact (hgen _).trans (by omega)
  have hinit_eq : rpnOrChain (tokItems n) =
      rpnShift lo (formulaToRPN (nfaToBfa (elimEps E)).init) := by
    have htake : (List.finRange n).take n = List.finRange n := by simp
    simp only [tokItems, htake, nfaToBfa_init, nfaToBfa_stateCount, formulaToRPN_orChain,
      List.map_map]
    have hshift : ∀ ls : List (List ℕ),
        rpnShift lo (rpnOrChain ls) = rpnOrChain (ls.map (rpnShift lo)) := by
      intro ls
      cases ls with
      | nil => simp [rpnOrChain_nil, rpnShift_cons, rpnShift_nil]
      | cons a t =>
        simp only [rpnOrChain_cons, List.map_cons, rpnShift_append]
        congr 1
        induction t with
        | nil => rfl
        | cons b rest ih =>
          simp only [List.flatMap_cons, List.map_cons, rpnShift_append, ih]
          rfl
    rw [hshift, List.map_map]
    congr 1
    apply List.map_congr_left
    intro i _
    change [5 + (lo + i.val)] = rpnShift lo (formulaToRPN (Formula.input i))
    have hlt : ¬ (5 + i.val < 5) := by omega
    simp only [formulaToRPN_input, rpnShift_cons, rpnShift_nil, hlt, ↓reduceIte]
    congr 1; omega
  unfold elimEpsInitCode
  wram_exec [hlo, h1fit]
  let P (jv : ℕ) (y : Data 26) : Prop :=
    lo ≤ jv ∧ jv ≤ hi ∧ PreservesExceptOutPos x y ∧
    y.regs rLo = lo ∧ y.regs rHi = hi ∧
    y.regs rMid = (tokItems (jv - lo)).isEmpty.toNat ∧
    y.regs rOutPos = outBase0 + (pref ++ rpnOrStream (tokItems (jv - lo))).length ∧
    Block.HoldsList outBase0 (pref ++ rpnOrStream (tokItems (jv - lo))) y.mem ∧
    (∀ a, a < baseNStart d L ∨ (baseNTrans d L ≤ a ∧ a < outBase0 + pref.length) →
      y.mem a = x.mem a)
  refine WP.of_spec (ExecWithin.loop_count (T := 12 * n + 20) (index := rV) (limit := rHi) P
    (fun y hP => hP.2.2.2.2.1) ?_ (by wram_simp; omega) ?_) ?_
  · intro y hP hlt
    rcases hP with ⟨hlov, jvhi, hpres, hyLo, hyHi, hyMid, hyOut, hhold, hframe⟩
    set v := y.regs rV with hv_def
    have hv_lt : v < hi := by simpa only [hyHi] using hlt
    have hv_S : v < stride L := by omega
    have hvf : v - lo < n := by omega
    let vf : Fin n := ⟨v - lo, hvf⟩
    have hv_eq : lo + vf.val = v := by simp [vf]; omega
    have hry := hregs.of_preserves fun r hr => hpres r (by omega) (reg_ne_of_val_lt hr (by decide))
    wram_exec [hyLo]
    -- Inner loop u ∈ [lo, hi) computing startPred vf = any_u (E.start u && reach u vf)
    let anyPrefix (m : ℕ) : Bool :=
      ((List.finRange n).take m).any fun u => E.start u && warshallClosure n E.eps u vf
    let Pu (ju : ℕ) (z : Data 26) : Prop :=
      lo ≤ ju ∧ ju ≤ hi ∧ PreservesExceptOutPos x z ∧
      z.regs rLo = lo ∧ z.regs rHi = hi ∧ z.regs rV = v ∧
      z.regs rMid = (tokItems (v - lo)).isEmpty.toNat ∧
      z.regs rOutPos = outBase0 + (pref ++ rpnOrStream (tokItems (v - lo))).length ∧
      z.regs rQ2 = (anyPrefix (ju - lo)).toNat ∧
      z.mem = y.mem
    refine WP.of_spec (ExecWithin.loop_count (T := 10) (index := rU) (limit := rHi) Pu
      (fun z hPu => hPu.2.2.2.2.1) ?_ (by wram_simp; omega) ?_) ?_
    · intro z hPu hltu
      rcases hPu with ⟨hlou, juhi, hpresz, hzLo, hzHi, hzV, hzMid, hzOut, hzQ2, hzm⟩
      set u := z.regs rU with hu_def
      have hu_lt : u < hi := by simpa only [hzHi] using hltu
      have hu_S : u < stride L := by omega
      have huf : u - lo < n := by omega
      let uf : Fin n := ⟨u - lo, huf⟩
      have hu_eq : lo + uf.val = u := by simp [uf]; omega
      have hrz :=
        hregs.of_preserves fun r hr => hpresz r (by omega) (reg_ne_of_val_lt hr (by decide))
      have hst_eq : z.mem (baseStart L + u) = (E.start uf).toNat := by
        rw [hzm, hframe _ (.inl (start_lt_nStart hu_S))]
        simpa [hu_eq] using hE.hstart uf
      have hrch_eq : z.mem (baseReach d L + (u * stride L + v)) =
          (warshallClosure n E.eps uf vf).toNat := by
        rw [hzm, hframe _ (.inl (reach_lt_nStart hu_S hv_S))]
        simpa [hu_eq, hv_eq, Nat.add_assoc] using hreach uf vf
      have hf_st : Fits w (baseStart L + u) := fits_of_le_maxVal hfit (addr_start_le hL hu_S)
      have hf_stv : Fits w (z.mem (baseStart L + u)) := fits_of_le_maxVal hfit (by
        rw [hst_eq]; exact (Bool.toNat_le (E.start uf)).trans (le_maxVal_of_le_200 (by decide)))
      have hf_uS : Fits w (u * stride L) := fits_of_le_maxVal hfit (by
        have := addr_reach_le (d := d) hL hu_S hv_S; omega)
      have hf_uSv : Fits w (u * stride L + v) := fits_of_le_maxVal hfit (by
        have := addr_reach_le (d := d) hL hu_S hv_S; omega)
      have hf_rch : Fits w (baseReach d L + (u * stride L + v)) := fits_of_le_maxVal hfit (by
        have := addr_reach_le (d := d) hL hu_S hv_S; omega)
      have hf_rchv : Fits w (z.mem (baseReach d L + (u * stride L + v))) :=
        fits_of_le_200 hfit (by rw [hrch_eq]; exact (Bool.toNat_le _).trans (by decide))
      have hf_and : Fits w (z.mem (baseStart L + u) &&&
          z.mem (baseReach d L + (u * stride L + v))) :=
        fits_of_le_200 hfit (by
          rw [hst_eq, hrch_eq, land_bool_toNat]; exact (Bool.toNat_le _).trans (by decide))
      have hf_or : Fits w ((anyPrefix (u - lo)).toNat |||
          (z.mem (baseStart L + u) &&& z.mem (baseReach d L + (u * stride L + v)))) :=
        fits_of_le_maxVal hfit (by
          rw [hst_eq, hrch_eq, land_bool_toNat, lor_bool_toNat]
          exact (Bool.toNat_le _).trans (le_maxVal_of_le_200 (by decide)))
      have hf_u1 : Fits w (u + 1) := fits_of_le_maxVal hfit (u_add_one_le_maxVal hL hu_S)
      wram_exec [hrz.hS, hrz.hStart, hrz.hReach, hzV, hzQ2, h1fit, hf_st, hf_stv, hf_uS, hf_uSv,
        hf_rch, hf_rchv, hf_and, hf_or, hf_u1]
      dsimp only [Pu]
      wram_simp [hzLo, hzHi, hzV, hzMid, hzOut, ← hu_def]
      have hstep_any : anyPrefix (u + 1 - lo) =
          (anyPrefix (u - lo) || (E.start uf && warshallClosure n E.eps uf vf)) := by
        have hsub : u + 1 - lo = (u - lo) + 1 := by omega
        have htake : (List.finRange n).take ((u - lo) + 1) =
            (List.finRange n).take (u - lo) ++ [uf] := by
          rw [List.take_succ_eq_append_getElem (by simp [huf])]; simp [uf]
        simp only [anyPrefix, hsub, htake, List.any_append, List.any_cons, List.any_nil,
          Bool.or_false]
      refine ⟨by omega, by omega, fun r hr hne => ?_, ?_, hzm⟩
      · rw [← hpresz r hr hne]; simp [reg_ne_of_lt hr (by decide : rU.val ≥ 16),
          reg_ne_of_lt hr (by decide : rQ2.val ≥ 16), reg_ne_of_lt hr (by decide : rT1.val ≥ 16),
          reg_ne_of_lt hr (by decide : rT2.val ≥ 16)]
      · rw [hst_eq, hrch_eq, land_bool_toNat, lor_bool_toNat, hstep_any]
    · dsimp only [Pu]
      wram_simp [hyLo, hyHi, hyMid, hyOut, ← hv_def]
      refine ⟨le_rfl, by omega, fun r hr hne => ?_, by simp [anyPrefix]⟩
      rw [← hpres r hr hne]
      simp [reg_ne_of_lt hr (by decide : rQ2.val ≥ 16), reg_ne_of_lt hr (by decide : rU.val ≥ 16)]
    · rintro z ⟨⟨_, _, hpresz, hzLo, hzHi, hzV, hzMid, hzOut, hzQ2, hzm⟩, _⟩
      have hrz :=
        hregs.of_preserves fun r hr => hpresz r (by omega) (reg_ne_of_val_lt hr (by decide))
      have hsp_eq : anyPrefix (hi - lo) = startPred vf := by
        have hsub : hi - lo = n := by omega
        have htake : (List.finRange n).take n = List.finRange n := by simp
        simp only [anyPrefix, hsub, htake, startPred, elimEps_start, n]
      rw [hsp_eq] at hzQ2
      have htok_succ : tokItems (v + 1 - lo) =
          if startPred vf then tokItems (v - lo) ++ [[5 + v]] else tokItems (v - lo) := by
        have hsub : v + 1 - lo = (v - lo) + 1 := by omega
        have htake : (List.finRange n).take ((v - lo) + 1) =
            (List.finRange n).take (v - lo) ++ [vf] := by
          rw [List.take_succ_eq_append_getElem (by simp [hvf])]; simp [vf]
        simp only [tokItems, hsub, htake, List.filter_append, List.filter_cons, List.filter_nil]
        cases startPred vf <;> simp [hv_eq]
      have hf_nst : Fits w (baseNStart d L + v) := fits_of_le_maxVal hfit (addr_nStart_le hL hv_S)
      have hf_5v : Fits w (5 + v) := fits_of_le_maxVal hfit (by
        have := baseOut_le_maxVal d L hL; have : stride L = 2 * L := rfl; omega)
      have hstream_le : (rpnOrStream (tokItems (v - lo))).length ≤ 2 * (v - lo) :=
        hlen_stream (v - lo) (by omega)
      have hf_out1 : Fits w (outBase0 + (pref ++ rpnOrStream (tokItems (v - lo))).length + 1) :=
        fits_of_le_maxVal hfit (by simp only [List.length_append]; omega)
      have hf_out2 : Fits w (outBase0 + (pref ++ rpnOrStream (tokItems (v - lo))).length + 1 + 1) :=
        fits_of_le_maxVal hfit (by simp only [List.length_append]; omega)
      have hf_v1 : Fits w (v + 1) := fits_of_le_maxVal hfit (u_add_one_le_maxVal hL hv_S)
      have hne_nst_out : ∀ k, baseNStart d L + v < outBase0 + k := by intro k; omega
      cases hsp : startPred vf
      · -- startPred vf = false
        rw [hsp] at hzQ2
        wram_exec [hrz.hNStart, hzV, hzQ2, hzMid, hzOut, h1fit, h4fit, h5fit, hf_nst, hf_5v,
          hf_out1, hf_out2, hf_v1]
        dsimp only [P]
        wram_simp [hzLo, hzHi, hzV, hzMid, hzOut, hzm]
        refine ⟨by omega, by omega, fun r hr hne => ?_, ?_, ?_, ?_, ?_⟩
        · have h1 : r ≠ rV := reg_ne_of_lt hr (by decide)
          have h2 : r ≠ rT1 := reg_ne_of_lt hr (by decide)
          have h3 : r ≠ rT2 := reg_ne_of_lt hr (by decide)
          rw [← hpresz r hr hne]; simp [h1, h2, h3]
        · rw [htok_succ, hsp]; rfl
        · rw [htok_succ, hsp]; rfl
        · simp only [htok_succ, hsp, Bool.false_eq_true, ↓reduceIte]
          apply Block.HoldsList.frame hhold
          intro a ha1 ha2; rw [Function.update_of_ne (by omega)]
        · intro a ha
          simp only [Data.set_mem, Data.write_mem]
          rw [Function.update_of_ne (by rcases ha with hlt | ⟨hge, _⟩ <;> omega), hzm, hframe a ha]
      · -- startPred vf = true
        rw [hsp] at hzQ2
        cases hemp : (tokItems (v - lo)).isEmpty
        · -- first = false
          rw [hemp] at hzMid
          wram_exec [hrz.hNStart, hzV, hzQ2, hzMid, hzOut, h1fit, h4fit, h5fit, hf_nst, hf_5v,
            hf_out1, hf_out2, hf_v1]
          dsimp only [P]
          wram_simp [hzLo, hzHi, hzV, hzMid, hzm]
          refine ⟨by omega, by omega, fun r hr hne => ?_, ?_, ?_, ?_, ?_⟩
          · have h1 : r ≠ rV := reg_ne_of_lt hr (by decide)
            have h2 : r ≠ rT1 := reg_ne_of_lt hr (by decide)
            have h3 : r ≠ rT2 := reg_ne_of_lt hr (by decide)
            rw [← hpresz r hr hne]; simp [h1, h2, h3, hne]
          · simp only [htok_succ, hsp, ↓reduceIte]; simp
          · simp only [htok_succ, hsp, ↓reduceIte, rpnOrStream_append_singleton, hemp,
              Bool.false_eq_true, List.length_append, List.length_singleton]
            omega
          · simp only [htok_succ, hsp, ↓reduceIte, rpnOrStream_append_singleton, hemp,
              Bool.false_eq_true]
            have hhold1 : Block.HoldsList outBase0 (pref ++ rpnOrStream (tokItems (v - lo)))
                (Function.update y.mem (baseNStart d L + v) 1) := by
              apply Block.HoldsList.frame hhold
              intro a ha1 ha2; rw [Function.update_of_ne (by omega)]
            have hhold2 := hhold1.append_one (5 + v)
            have hhold3 := hhold2.append_one 4
            simpa [List.append_assoc, Nat.add_assoc] using hhold3
          · intro a ha
            simp only [Data.set_mem, Data.write_mem]
            have h1 : a ≠ outBase0 + (pref ++ rpnOrStream (tokItems (v - lo))).length := by
              simp only [List.length_append]
              rcases ha with hlt | ⟨_, hlt⟩ <;> omega
            have h2 : a ≠ outBase0 + (pref ++ rpnOrStream (tokItems (v - lo))).length + 1 := by
              simp only [List.length_append]
              rcases ha with hlt | ⟨_, hlt⟩ <;> omega
            have h3 : a ≠ baseNStart d L + v := by
              rcases ha with hlt | ⟨hge, _⟩ <;> omega
            rw [Function.update_of_ne h2, Function.update_of_ne h1, Function.update_of_ne h3,
              hzm, hframe a ha]
        · -- first = true
          rw [hemp] at hzMid
          have hnil : rpnOrStream (tokItems (v - lo)) = [] := by
            cases h : tokItems (v - lo) <;> simp_all [rpnOrStream_nil]
          wram_exec [hrz.hNStart, hzV, hzQ2, hzMid, hzOut, h1fit, h4fit, h5fit, hf_nst, hf_5v,
            hf_out1, hf_out2, hf_v1]
          dsimp only [P]
          wram_simp [hzLo, hzHi, hzV, hzm]
          refine ⟨by omega, by omega, fun r hr hne => ?_, ?_, ?_, ?_, ?_⟩
          · have h1 : r ≠ rV := reg_ne_of_lt hr (by decide)
            have h2 : r ≠ rMid := reg_ne_of_lt hr (by decide)
            have h3 : r ≠ rT1 := reg_ne_of_lt hr (by decide)
            have h4 : r ≠ rT2 := reg_ne_of_lt hr (by decide)
            rw [← hpresz r hr hne]; simp [h1, h2, h3, h4, hne]
          · simp only [htok_succ, hsp, ↓reduceIte]; simp
          · simp only [htok_succ, hsp, ↓reduceIte, rpnOrStream_append_singleton, hemp, hnil,
              List.append_nil, List.length_append, List.length_singleton]; omega
          · simp only [htok_succ, hsp, ↓reduceIte, rpnOrStream_append_singleton, hemp]
            have hhold' : Block.HoldsList outBase0 pref
                (Function.update y.mem (baseNStart d L + v) 1) := by
              apply Block.HoldsList.frame (by simpa [hnil] using hhold)
              intro a ha1 ha2; rw [Function.update_of_ne (by omega)]
            simpa [hnil] using hhold'.append_one (5 + v)
          · intro a ha
            simp only [Data.set_mem, Data.write_mem]
            have h1 : a ≠ outBase0 + (pref ++ rpnOrStream (tokItems (v - lo))).length := by
              simp only [List.length_append]
              rcases ha with hlt | ⟨_, hlt⟩ <;> omega
            have h2 : a ≠ baseNStart d L + v := by
              rcases ha with hlt | ⟨hge, _⟩ <;> omega
            rw [Function.update_of_ne h1, Function.update_of_ne h2, hzm, hframe a ha]
  · dsimp only [P]
    wram_simp [hlo, hhi, houtPos, hi, n]
    refine ⟨le_rfl, by omega, fun r hr hne => ?_, by simp [tokItems],
      by simp [tokItems, rpnOrStream_nil], by simpa [tokItems, rpnOrStream_nil] using hpref,
      fun _ _ => trivial⟩
    have h1 : r ≠ rMid := reg_ne_of_lt hr (by decide)
    have h2 : r ≠ rV := reg_ne_of_lt hr (by decide)
    simp [h1, h2]
  · -- Finalize empty stream: if rMid = 1 then emit 0
    rintro y ⟨⟨_, _, hpres, hyLo, hyHi, hyMid, hyOut, hhold, hframe⟩, _⟩
    have hsub : hi - lo = n := by omega
    rw [hsub] at hyMid hyOut hhold
    have hstream_le := hlen_stream n le_rfl
    have hf_out1 : Fits w (outBase0 + (pref ++ rpnOrStream (tokItems n)).length + 1) :=
      fits_of_le_maxVal hfit (by simp only [List.length_append]; omega)
    cases hemp : (tokItems n).isEmpty
    · rw [hemp] at hyMid
      have hfinal : rpnShift lo (formulaToRPN (nfaToBfa (elimEps E)).init) =
          rpnOrStream (tokItems n) := by
        rw [← hinit_eq, rpnOrChain_eq_stream, hemp]; rfl
      wram_exec [hyMid, hyOut, h1fit, hf_out1]
      wram_simp [hyLo, hyHi, hi, n, hfinal]
      refine ⟨by ring_nf; omega, fun r hr hne => ?_, hyOut, hhold, hframe⟩
      have h1 : r ≠ rT1 := reg_ne_of_lt hr (by decide)
      have h2 : r ≠ rT2 := reg_ne_of_lt hr (by decide)
      rw [← hpres r hr hne]; simp [h1, h2]
    · rw [hemp] at hyMid
      have hnil : rpnOrStream (tokItems n) = [] := by rw [List.isEmpty_iff.mp hemp]; rfl
      have hfinal : rpnShift lo (formulaToRPN (nfaToBfa (elimEps E)).init) = [0] := by
        rw [← hinit_eq, rpnOrChain_eq_stream, hemp]; rfl
      wram_exec [hyMid, hyOut, h1fit, hf_out1]
      wram_simp [hyLo, hyHi, hi, n, hyOut, hfinal, hnil]
      refine ⟨by ring_nf; omega, fun r hr hne => ?_,
        by simp only [List.append_nil, List.length_append, List.length_singleton]; omega, ?_, ?_⟩
      · have h1 : r ≠ rT1 := reg_ne_of_lt hr (by decide)
        have h2 : r ≠ rT2 := reg_ne_of_lt hr (by decide)
        rw [← hpres r hr hne]; simp [h1, h2, hne]
      · simpa [List.append_nil] using
          (by simpa [hnil] using hhold : Block.HoldsList outBase0 pref y.mem).append_one 0
      · intro a ha
        simp only [Data.set_mem, Data.write_mem, List.append_nil]
        have h1 : a ≠ outBase0 + pref.length := by rcases ha with hlt | ⟨_, hlt⟩ <;> omega
        rw [Function.update_of_ne h1, hframe a ha]

/-! ### Subroutine 6: `elimEpsTransCode` (Compute `nfaTrans` on `[rLo, rHi)`) -/

private def elimEpsTransCellCode (d : ℕ) : Code .standard 26 :=
  ram[
    rMid ← rLo;
    while rMid < rHi do [
      rQ2 ← rLo;
      while rQ2 < rHi do [
        rT1 ← rU * rS;
        rT1 ← rT1 + rMid;
        rT1 ← rReach + rT1;
        rT1 ← *rT1;
        rT2 ← #d;
        rT2 ← rMid * rT2;
        rT2 ← rT2 + rK;
        rT2 ← rT2 * rS;
        rT2 ← rT2 + rQ2;
        rT2 ← rStep + rT2;
        rT2 ← *rT2;
        rT1 ← rT1 &&& rT2;
        rT2 ← rQ2 * rS;
        rT2 ← rT2 + rV;
        rT2 ← rReach + rT2;
        rT2 ← *rT2;
        rT1 ← rT1 &&& rT2;
        rT2 ← #d;
        rT2 ← rU * rT2;
        rT2 ← rT2 + rK;
        rT2 ← rT2 * rS;
        rT2 ← rT2 + rV;
        rT2 ← rNTrans + rT2;
        rT3 ← *rT2;
        rT3 ← rT3 ||| rT1;
        *rT2 ← rT3;
        rT1 ← #1;
        rQ2 ← rQ2 + rT1
      ];
      rT1 ← #1;
      rMid ← rMid + rT1
    ]
  ]

/-- Branch-free Word-RAM subroutine computing `nfaTrans[u, a, v]` on `u, v ∈ [rLo, rHi)`, `a < d`
from `reach` and `step` (`main.tex:274`). -/
def elimEpsTransCode (d : ℕ) : Code .standard 26 :=
  ram[
    rU ← rLo;
    while rU < rHi do [
      rK ← #0;
      rT3 ← #d;
      while rK < rT3 do [
        rV ← rLo;
        while rV < rHi do [
          ⟪elimEpsTransCellCode d⟫;
          rT1 ← #1;
          rV ← rV + rT1
        ];
        rT1 ← #1;
        rK ← rK + rT1;
        rT3 ← #d
      ];
      rT1 ← #1;
      rU ← rU + rT1
    ]
  ]

private theorem exec_elimEpsTransCell {d L w lo : ℕ} {E : FinEpsNFA (Fin d)}
    {uf vf : Fin E.stateCount} {af : Fin d} {y₂ : Data 26}
    (hL : 2 ≤ L) (hfit : Fits w (maxVal d L)) (hregs : RegsOk d L y₂)
    (hy₂Lo : y₂.regs rLo = lo) (hy₂Hi : y₂.regs rHi = lo + E.stateCount)
    (hy₂U : y₂.regs rU = lo + uf.val) (hy₂K : y₂.regs rK = af.val)
    (hy₂V : y₂.regs rV = lo + vf.val)
    (hhiS : lo + E.stateCount ≤ stride L)
    (hstep : ∀ (i : Fin E.stateCount) (s : Fin d) (j : Fin E.stateCount),
      y₂.mem (baseStep L + ((lo + i.val) * d + s.val) * stride L + (lo + j.val)) =
        (E.step i s j).toNat)
    (hreach : ∀ i j : Fin E.stateCount,
      y₂.mem (baseReach d L + (lo + i.val) * stride L + (lo + j.val)) =
        (warshallClosure E.stateCount E.eps i j).toNat)
    (hcell0 : y₂.mem (baseNTrans d L + ((lo + uf.val) * d + af.val) * stride L +
      (lo + vf.val)) = 0) :
    ∃ y₃, ExecWithin w (elimEpsTransCellCode d) y₂ y₃
        (E.stateCount * (30 * E.stateCount + 7) + 3) ∧
      PreservesPersistent y₂ y₃ ∧
      y₃.regs rLo = lo ∧ y₃.regs rHi = lo + E.stateCount ∧
      y₃.regs rU = lo + uf.val ∧ y₃.regs rK = af.val ∧ y₃.regs rV = lo + vf.val ∧
      y₃.mem (baseNTrans d L + ((lo + uf.val) * d + af.val) * stride L + (lo + vf.val)) =
        ((elimEps E).step uf af vf).toNat ∧
      (∀ addr, addr ≠ baseNTrans d L + ((lo + uf.val) * d + af.val) * stride L + (lo + vf.val) →
        y₃.mem addr = y₂.mem addr) := by
  let n := E.stateCount
  let hi := lo + n
  let u := lo + uf.val
  let a := af.val
  let v := lo + vf.val
  have hu_S : u < stride L := by omega
  have ha_lt : a < d := af.isLt
  have hv_S : v < stride L := by omega
  have h1fit : Fits w 1 := fits_of_le_200 hfit (by decide)
  have hdfit : Fits w d := fits_of_le_maxVal hfit (by have := d_add_le_maxVal d L; omega)
  let stepPred (m₁ : ℕ) : Bool :=
    ((List.finRange n).take m₁).any fun q₁ =>
      warshallClosure n E.eps uf q₁ &&
        (List.finRange n).any fun q₂ => E.step q₁ af q₂ && warshallClosure n E.eps q₂ vf
  let stepPredInner (q₁ : Fin n) (m₂ : ℕ) : Bool :=
    ((List.finRange n).take m₂).any fun q₂ =>
      warshallClosure n E.eps uf q₁ && E.step q₁ af q₂ && warshallClosure n E.eps q₂ vf
  unfold elimEpsTransCellCode
  wram_exec [hy₂Lo]
  let Pq1 (jq1 : ℕ) (y₃ : Data 26) : Prop :=
    lo ≤ jq1 ∧ jq1 ≤ hi ∧ PreservesPersistent y₂ y₃ ∧
    y₃.regs rLo = lo ∧ y₃.regs rHi = hi ∧ y₃.regs rU = u ∧ y₃.regs rK = a ∧ y₃.regs rV = v ∧
    y₃.mem (baseNTrans d L + (u * d + a) * stride L + v) = (stepPred (jq1 - lo)).toNat ∧
    (∀ addr, addr ≠ baseNTrans d L + (u * d + a) * stride L + v → y₃.mem addr = y₂.mem addr)
  refine WP.of_spec (ExecWithin.loop_count
    (T := 30 * n + 5) (index := rMid) (limit := rHi) Pq1
    (fun y₃ hPq1 => hPq1.2.2.2.2.1) ?_ (by wram_simp; omega) ?_) ?_
  · intro y₃ hPq1 hltq1
    rcases hPq1 with ⟨hloq1, jq1hi, hpresq1, hy₃Lo, hy₃Hi, hy₃U, hy₃K, hy₃V, hcell, hfrq1⟩
    set q₁ := y₃.regs rMid with hq1_def
    have hq1_lt : q₁ < hi := by simpa only [hy₃Hi] using hltq1
    have hq1_S : q₁ < stride L := by omega
    have hq1f : q₁ - lo < n := by omega
    let q₁f : Fin n := ⟨q₁ - lo, hq1f⟩
    have hq1_eq : lo + q₁f.val = q₁ := by simp [q₁f]; omega
    wram_exec [hy₃Lo]
    let Pq2 (jq2 : ℕ) (z : Data 26) : Prop :=
      lo ≤ jq2 ∧ jq2 ≤ hi ∧ PreservesPersistent y₂ z ∧
      z.regs rLo = lo ∧ z.regs rHi = hi ∧ z.regs rU = u ∧ z.regs rK = a ∧ z.regs rV = v ∧
      z.regs rMid = q₁ ∧
      z.mem (baseNTrans d L + (u * d + a) * stride L + v) =
        ((stepPred (q₁ - lo) || stepPredInner q₁f (jq2 - lo)).toNat) ∧
      (∀ addr, addr ≠ baseNTrans d L + (u * d + a) * stride L + v → z.mem addr = y₂.mem addr)
    refine WP.of_spec (ExecWithin.loop_count (T := 28) (index := rQ2) (limit := rHi) Pq2
      (fun z hPq2 => hPq2.2.2.2.2.1) ?_ (by wram_simp; omega) ?_) ?_
    · intro z hPq2 hltq2
      rcases hPq2 with ⟨hloq2, jq2hi, hpresz, hzLo, hzHi, hzU, hzK, hzV, hzMid, hcellz, hfrz⟩
      set q₂ := z.regs rQ2 with hq2_def
      have hq2_lt : q₂ < hi := by simpa only [hzHi] using hltq2
      have hq2_S : q₂ < stride L := by omega
      have hq2f : q₂ - lo < n := by omega
      let q₂f : Fin n := ⟨q₂ - lo, hq2f⟩
      have hq2_eq : lo + q₂f.val = q₂ := by simp [q₂f]; omega
      have hrz := hregs.of_preserves (fun r hr => hpresz r (by omega))
      have hlt_nt : ∀ addr, addr < baseNTrans d L → z.mem addr = y₂.mem addr := fun addr hlt =>
        hfrz addr (by omega)
      have hr1_eq : z.mem (baseReach d L + (u * stride L + q₁)) =
          (warshallClosure n E.eps uf q₁f).toNat := by
        rw [hlt_nt _ (reach_lt_nTrans hu_S hq1_S)]
        simpa [u, hq1_eq, Nat.add_assoc] using hreach uf q₁f
      have hst_eq : z.mem (baseStep L + ((q₁ * d + a) * stride L + q₂)) =
          (E.step q₁f af q₂f).toNat := by
        rw [hlt_nt _ (step_lt_nTrans hq1_S ha_lt hq2_S)]
        simpa [a, hq1_eq, hq2_eq, Nat.add_assoc] using hstep q₁f af q₂f
      have hr2_eq : z.mem (baseReach d L + (q₂ * stride L + v)) =
          (warshallClosure n E.eps q₂f vf).toNat := by
        rw [hlt_nt _ (reach_lt_nTrans hq2_S hv_S)]
        simpa [v, hq2_eq, Nat.add_assoc] using hreach q₂f vf
      let curB := stepPred (q₁ - lo) || stepPredInner q₁f (q₂ - lo)
      let b1 := warshallClosure n E.eps uf q₁f
      let b2 := E.step q₁f af q₂f
      let b3 := warshallClosure n E.eps q₂f vf
      have hnt_eq : z.mem (baseNTrans d L + ((u * d + a) * stride L + v)) = curB.toNat := by
        simpa [Nat.add_assoc, curB] using hcellz
      have hf_uS : Fits w (u * stride L) := fits_of_le_maxVal hfit (by
        have := addr_reach_le (d := d) hL hu_S hq1_S; omega)
      have hf_uSq1 : Fits w (u * stride L + q₁) := fits_of_le_maxVal hfit (by
        have := addr_reach_le (d := d) hL hu_S hq1_S; omega)
      have hf_r1 : Fits w (baseReach d L + (u * stride L + q₁)) := fits_of_le_maxVal hfit (by
        have := addr_reach_le (d := d) hL hu_S hq1_S; omega)
      have hf_r1v : Fits w (z.mem (baseReach d L + (u * stride L + q₁))) :=
        fits_of_le_200 hfit (by
          rw [hr1_eq]; have := Bool.toNat_le (warshallClosure n E.eps uf q₁f); omega)
      have hf_q1d : Fits w (q₁ * d) := fits_of_le_maxVal hfit (by
        have := ud_add_a_le_maxVal hL hq1_S ha_lt; omega)
      have hf_q1da : Fits w (q₁ * d + a) :=
        fits_of_le_maxVal hfit (ud_add_a_le_maxVal hL hq1_S ha_lt)
      have hf_q1daS : Fits w ((q₁ * d + a) * stride L) := fits_of_le_maxVal hfit (by
        have := triple_le_maxVal hL hq1_S ha_lt hq2_S; omega)
      have hf_q1daSq2 : Fits w ((q₁ * d + a) * stride L + q₂) :=
        fits_of_le_maxVal hfit (triple_le_maxVal hL hq1_S ha_lt hq2_S)
      have hf_step : Fits w (baseStep L + ((q₁ * d + a) * stride L + q₂)) :=
        fits_of_le_maxVal hfit (by have := addr_step_le (d := d) hL hq1_S ha_lt hq2_S; omega)
      have hf_stepv : Fits w (z.mem (baseStep L + ((q₁ * d + a) * stride L + q₂))) :=
        fits_of_le_200 hfit (by
          rw [hst_eq]; have := Bool.toNat_le (E.step q₁f af q₂f); omega)
      have hf_and1 : Fits w (z.mem (baseReach d L + (u * stride L + q₁)) &&&
          z.mem (baseStep L + ((q₁ * d + a) * stride L + q₂))) := fits_of_le_200 hfit (by
        rw [hr1_eq, hst_eq, land_bool_toNat]
        have := Bool.toNat_le (warshallClosure n E.eps uf q₁f && E.step q₁f af q₂f)
        omega)
      have hf_q2S : Fits w (q₂ * stride L) := fits_of_le_maxVal hfit (by
        have := addr_reach_le (d := d) hL hq2_S hv_S; omega)
      have hf_q2Sv : Fits w (q₂ * stride L + v) := fits_of_le_maxVal hfit (by
        have := addr_reach_le (d := d) hL hq2_S hv_S; omega)
      have hf_r2 : Fits w (baseReach d L + (q₂ * stride L + v)) := fits_of_le_maxVal hfit (by
        have := addr_reach_le (d := d) hL hq2_S hv_S; omega)
      have hf_r2v : Fits w (z.mem (baseReach d L + (q₂ * stride L + v))) :=
        fits_of_le_200 hfit (by
          rw [hr2_eq]; have := Bool.toNat_le (warshallClosure n E.eps q₂f vf); omega)
      have hf_and2 : Fits w ((z.mem (baseReach d L + (u * stride L + q₁)) &&&
          z.mem (baseStep L + ((q₁ * d + a) * stride L + q₂))) &&&
          z.mem (baseReach d L + (q₂ * stride L + v))) := fits_of_le_200 hfit (by
        rw [hr1_eq, hst_eq, hr2_eq, land_bool_toNat, land_bool_toNat]
        have := Bool.toNat_le
          (warshallClosure n E.eps uf q₁f && E.step q₁f af q₂f && warshallClosure n E.eps q₂f vf)
        omega)
      have hf_ud : Fits w (u * d) := fits_of_le_maxVal hfit (by
        have := ud_add_a_le_maxVal hL hu_S ha_lt; omega)
      have hf_uda : Fits w (u * d + a) :=
        fits_of_le_maxVal hfit (ud_add_a_le_maxVal hL hu_S ha_lt)
      have hf_udaS : Fits w ((u * d + a) * stride L) := fits_of_le_maxVal hfit (by
        have := triple_le_maxVal hL hu_S ha_lt hv_S; omega)
      have hf_udaSv : Fits w ((u * d + a) * stride L + v) :=
        fits_of_le_maxVal hfit (triple_le_maxVal hL hu_S ha_lt hv_S)
      have hf_nt : Fits w (baseNTrans d L + ((u * d + a) * stride L + v)) :=
        fits_of_le_maxVal hfit (by have := addr_nTrans_le (d := d) hL hu_S ha_lt hv_S; omega)
      have hf_ntv : Fits w (z.mem (baseNTrans d L + ((u * d + a) * stride L + v))) :=
        fits_of_le_200 hfit (by rw [hnt_eq]; have := Bool.toNat_le curB; omega)
      have hf_or : Fits w (z.mem (baseNTrans d L + ((u * d + a) * stride L + v)) |||
          ((z.mem (baseReach d L + (u * stride L + q₁)) &&&
            z.mem (baseStep L + ((q₁ * d + a) * stride L + q₂))) &&&
            z.mem (baseReach d L + (q₂ * stride L + v)))) := fits_of_le_200 hfit (by
        rw [hnt_eq, hr1_eq, hst_eq, hr2_eq, land_bool_toNat, land_bool_toNat, lor_bool_toNat]
        have := Bool.toNat_le (curB ||
          (warshallClosure n E.eps uf q₁f && E.step q₁f af q₂f && warshallClosure n E.eps q₂f vf))
        omega)
      have hf_q21 : Fits w (q₂ + 1) := fits_of_le_maxVal hfit (u_add_one_le_maxVal hL hq2_S)
      wram_exec [hrz.hS, hrz.hReach, hrz.hStep, hrz.hNTrans, hzU, hzK, hzV, hzMid, h1fit,
        hdfit, hf_uS, hf_uSq1, hf_r1, hf_r1v, hf_q1d, hf_q1da, hf_q1daS, hf_q1daSq2, hf_step,
        hf_stepv, hf_and1, hf_q2S, hf_q2Sv, hf_r2, hf_r2v, hf_and2, hf_ud, hf_uda, hf_udaS,
        hf_udaSv, hf_nt, hf_ntv, hf_or, hf_q21]
      dsimp only [Pq2]
      wram_simp [hzLo, hzHi, hzU, hzK, hzV, hzMid, ← hq2_def]
      refine ⟨by omega, by omega, fun r hr => ?_, ?_, ?_⟩
      · have h1 : r ≠ rQ2 := reg_ne_of_lt hr (by decide)
        have h2 : r ≠ rT1 := reg_ne_of_lt hr (by decide)
        have h3 : r ≠ rT2 := reg_ne_of_lt hr (by decide)
        have h4 : r ≠ rT3 := reg_ne_of_lt hr (by decide)
        rw [← hpresz r hr]; simp [h1, h2, h3, h4]
      · have hassoc : baseNTrans d L + ((u * d + a) * stride L + v) =
            baseNTrans d L + (u * d + a) * stride L + v := by omega
        have hstep_q2 : stepPredInner q₁f (q₂ + 1 - lo) =
            (stepPredInner q₁f (q₂ - lo) || (b1 && b2 && b3)) := by
          have hsub : q₂ + 1 - lo = (q₂ - lo) + 1 := by omega
          have htake : (List.finRange n).take ((q₂ - lo) + 1) =
              (List.finRange n).take (q₂ - lo) ++ [q₂f] := by
            rw [List.take_succ_eq_append_getElem (by simp [hq2f])]; simp [q₂f]
          simp only [stepPredInner, hsub, htake, List.any_append, List.any_cons, List.any_nil,
            Bool.or_false, b1, b2, b3]
        rw [hnt_eq, hr1_eq, hst_eq, hr2_eq,
          land_bool_toNat, land_bool_toNat, lor_bool_toNat, hstep_q2]
        simp only [curB, b1, b2, b3, Bool.or_assoc]
      · intro addr hne
        have hne' : addr ≠ baseNTrans d L + ((u * d + a) * stride L + v) := by omega
        simp only [Data.set_mem, Data.write_mem]
        rw [Function.update_of_ne hne', hfrz addr hne]
    · dsimp only [Pq2]
      wram_simp [hy₃Lo, hy₃Hi, hy₃U, hy₃K, hy₃V, ← hq1_def]
      refine ⟨le_rfl, by omega, fun r hr => ?_, ?_, hfrq1⟩
      · have h1 : r ≠ rQ2 := reg_ne_of_lt hr (by decide)
        rw [← hpresq1 r hr]; simp [h1]
      · simp [stepPredInner, hcell]
    · rintro z ⟨⟨_, _, hpresz, hzLo, hzHi, hzU, hzK, hzV, hzMid, hcellz, hfrz⟩, _⟩
      have hf_q11 : Fits w (q₁ + 1) := fits_of_le_maxVal hfit (u_add_one_le_maxVal hL hq1_S)
      wram_exec [hzMid, h1fit, hf_q11]
      dsimp only [Pq1]
      wram_simp [hzLo, hzHi, hzU, hzK, hzV, hzMid]
      refine ⟨by omega, by omega, fun r hr => ?_, ?_, hfrz⟩
      · have h1 : r ≠ rT1 := reg_ne_of_lt hr (by decide)
        have h2 : r ≠ rMid := reg_ne_of_lt hr (by decide)
        rw [← hpresz r hr]; simp [h1, h2]
      · have hsub1 : q₁ + 1 - lo = (q₁ - lo) + 1 := by omega
        have hsub2 : hi - lo = n := by omega
        have htake1 : (List.finRange n).take ((q₁ - lo) + 1) =
            (List.finRange n).take (q₁ - lo) ++ [q₁f] := by
          rw [List.take_succ_eq_append_getElem (by simp [hq1f])]; simp [q₁f]
        have htake2 : (List.finRange n).take n = List.finRange n := by simp
        have hinner_eq : stepPredInner q₁f n =
            (warshallClosure n E.eps uf q₁f &&
              (List.finRange n).any fun q₂ =>
                E.step q₁f af q₂ && warshallClosure n E.eps q₂ vf) := by
          simp only [stepPredInner, htake2]
          cases warshallClosure n E.eps uf q₁f <;> simp
        rw [hcellz, hsub2, hinner_eq]
        simp only [stepPred, hsub1, htake1, List.any_append, List.any_cons, List.any_nil,
          Bool.or_false]
  · dsimp only [Pq1]
    wram_simp [hy₂Lo, hy₂Hi, hy₂U, hy₂K, hy₂V, hi, n, u, a, v]
    refine ⟨le_rfl, by omega, fun r hr => ?_, by simp [stepPred, hcell0], fun _ _ => trivial⟩
    have h1 : r ≠ rMid := reg_ne_of_lt hr (by decide)
    simp [h1]
  · rintro y₃ ⟨⟨_, _, hpresq1, hy₃Lo, hy₃Hi, hy₃U, hy₃K, hy₃V, hcell, hfrq1⟩, _⟩
    have hsub : hi - lo = n := by omega
    have htake : (List.finRange n).take n = List.finRange n := by simp
    refine ⟨?_, hpresq1, hy₃Lo, hy₃Hi, hy₃U, hy₃K, hy₃V, ?_, hfrq1⟩
    · wram_simp
      have : hi - lo = E.stateCount := hsub
      rw [this]
    · rw [hcell, hsub]
      simp [stepPred, htake, elimEps_step, n]

/-- Specification of `elimEpsTransCode d`: fills `nfaTrans[lo + i, a, lo + j]` with
`((elimEps E).step i a j).toNat`, touching only `nfaTrans` on `[lo, lo+n) × [0, d) × [lo, lo+n)`,
within polynomial instruction count in `E.stateCount` and `d`. -/
theorem exec_elimEpsTrans {d L w lo : ℕ} {E : FinEpsNFA (Fin d)} {x : Data 26}
    (hL : 2 ≤ L) (hfit : Fits w (maxVal d L)) (hregs : RegsOk d L x)
    (hlo : x.regs rLo = lo) (hhi : x.regs rHi = lo + E.stateCount)
    (hE : HoldsEpsInterval d L lo x.mem E)
    (hreach : ∀ i j : Fin E.stateCount,
      x.mem (baseReach d L + (lo + i.val) * stride L + (lo + j.val)) =
        (warshallClosure E.stateCount E.eps i j).toNat)
    (hinit0 : ∀ (i : Fin E.stateCount) (a : Fin d) (j : Fin E.stateCount),
      x.mem (baseNTrans d L + ((lo + i.val) * d + a.val) * stride L + (lo + j.val)) = 0) :
    ∃ y, ExecWithin w (elimEpsTransCode d) x y
        (E.stateCount * (d * (E.stateCount * (E.stateCount * (30 * E.stateCount + 7) + 7) + 8) +
          8) + 4) ∧
      PreservesPersistent x y ∧
      (∀ (i : Fin E.stateCount) (a : Fin d) (j : Fin E.stateCount),
        y.mem (baseNTrans d L + ((lo + i.val) * d + a.val) * stride L + (lo + j.val)) =
          ((elimEps E).step i a j).toNat) ∧
      (∀ a, (∀ u sym v, lo ≤ u → u < lo + E.stateCount → sym < d →
          lo ≤ v → v < lo + E.stateCount →
          a ≠ baseNTrans d L + (u * d + sym) * stride L + v) → y.mem a = x.mem a) := by
  let n := E.stateCount
  let hi := lo + n
  have hhiS : hi ≤ stride L := hE.hhi
  have h1fit : Fits w 1 := fits_of_le_200 hfit (by decide)
  have hdfit : Fits w d := fits_of_le_maxVal hfit (by have := d_add_le_maxVal d L; omega)
  unfold elimEpsTransCode
  wram_exec [hlo]
  -- Loop 1: u ∈ [lo, hi)
  let Pu (ju : ℕ) (y : Data 26) : Prop :=
    lo ≤ ju ∧ ju ≤ hi ∧ PreservesPersistent x y ∧ y.regs rLo = lo ∧ y.regs rHi = hi ∧
    (∀ (i : Fin n) (a : Fin d) (j : Fin n), lo + i.val < ju →
      y.mem (baseNTrans d L + ((lo + i.val) * d + a.val) * stride L + (lo + j.val)) =
        ((elimEps E).step i a j).toNat) ∧
    (∀ addr, (∀ u sym v, lo ≤ u → u < ju → sym < d → lo ≤ v → v < hi →
      addr ≠ baseNTrans d L + (u * d + sym) * stride L + v) → y.mem addr = x.mem addr)
  refine WP.of_spec (ExecWithin.loop_count
    (T := d * (n * (n * (30 * n + 7) + 7) + 8) + 6) (index := rU) (limit := rHi) Pu
    (fun y hP => hP.2.2.2.2.1) ?_ (by wram_simp; omega) ?_) ?_
  · intro y hPu hltu
    rcases hPu with ⟨hlou, juhi, hpresu, hyLo, hyHi, hdoneU, hfrU⟩
    set u := y.regs rU with hu_def
    have hu_lt : u < hi := by simpa only [hyHi] using hltu
    have hu_S : u < stride L := by omega
    have huf : u - lo < n := by omega
    let uf : Fin n := ⟨u - lo, huf⟩
    have hu_eq : lo + uf.val = u := by simp [uf]; omega
    wram_exec [hdfit]
    -- Loop 2: a ∈ [0, d)
    let Pa (ja : ℕ) (y₁ : Data 26) : Prop :=
      ja ≤ d ∧ PreservesPersistent x y₁ ∧
      y₁.regs rLo = lo ∧ y₁.regs rHi = hi ∧ y₁.regs rU = u ∧ y₁.regs rT3 = d ∧
      (∀ (a : Fin d) (j : Fin n), a.val < ja →
        y₁.mem (baseNTrans d L + (u * d + a.val) * stride L + (lo + j.val)) =
          ((elimEps E).step uf a j).toNat) ∧
      (∀ addr, (∀ sym v, sym < ja → lo ≤ v → v < hi →
        addr ≠ baseNTrans d L + (u * d + sym) * stride L + v) → y₁.mem addr = y.mem addr)
    refine WP.of_spec (ExecWithin.loop_count
      (T := n * (n * (30 * n + 7) + 7) + 6) (index := rK) (limit := rT3) Pa
      (fun y₁ hPa => hPa.2.2.2.2.2.1) ?_ (by wram_simp; exact Nat.zero_le d) ?_) ?_
    · intro y₁ hPa hlta
      rcases hPa with ⟨jad, hpresa, hy₁Lo, hy₁Hi, hy₁U, hy₁T3, hdoneA, hfrA⟩
      set a := y₁.regs rK with ha_def
      have ha_lt : a < d := by simpa only [hy₁T3] using hlta
      let af : Fin d := ⟨a, ha_lt⟩
      wram_exec [hy₁Lo]
      -- Loop 3: v ∈ [lo, hi)
      let Pv (jv : ℕ) (y₂ : Data 26) : Prop :=
        lo ≤ jv ∧ jv ≤ hi ∧ PreservesPersistent x y₂ ∧
        y₂.regs rLo = lo ∧ y₂.regs rHi = hi ∧ y₂.regs rU = u ∧ y₂.regs rK = a ∧
        (∀ j : Fin n, lo + j.val < jv →
          y₂.mem (baseNTrans d L + (u * d + a) * stride L + (lo + j.val)) =
            ((elimEps E).step uf af j).toNat) ∧
        (∀ addr, (∀ v, lo ≤ v → v < jv →
          addr ≠ baseNTrans d L + (u * d + a) * stride L + v) → y₂.mem addr = y₁.mem addr)
      refine WP.of_spec (ExecWithin.loop_count
        (T := n * (30 * n + 7) + 5) (index := rV) (limit := rHi) Pv
        (fun y₂ hPv => hPv.2.2.2.2.1) ?_ (by wram_simp; omega) ?_) ?_
      · intro y₂ hPv hltv
        rcases hPv with ⟨hlov, jvhi, hpresv, hy₂Lo, hy₂Hi, hy₂U, hy₂K, hdoneV, hfrV⟩
        set v := y₂.regs rV with hv_def
        have hv_lt : v < hi := by simpa only [hy₂Hi] using hltv
        have hv_S : v < stride L := by omega
        have hvf : v - lo < n := by omega
        let vf : Fin n := ⟨v - lo, hvf⟩
        have hv_eq : lo + vf.val = v := by simp [vf]; omega
        have hry₂ := hregs.of_preserves (fun r hr => hpresv r (by omega))
        have hlt_nt : ∀ addr, addr < baseNTrans d L → y₂.mem addr = x.mem addr := fun addr hlt => by
          rw [hfrV addr (fun _ _ _ => by omega), hfrA addr (fun _ _ _ _ _ => by omega),
            hfrU addr (fun _ _ _ _ _ _ _ _ => by omega)]
        have hstep_y₂ : ∀ (i : Fin n) (s : Fin d) (j : Fin n),
            y₂.mem (baseStep L + ((lo + i.val) * d + s.val) * stride L + (lo + j.val)) =
              (E.step i s j).toNat := fun i s j => by
          have hlt := step_lt_nTrans (d := d) (L := L) (u := lo + i.val) (a := s.val)
            (v := lo + j.val) (by omega) s.isLt (by omega)
          rw [hlt_nt _ (by omega)]
          exact hE.hstep i s j
        have hreach_y₂ : ∀ i j : Fin n,
            y₂.mem (baseReach d L + (lo + i.val) * stride L + (lo + j.val)) =
              (warshallClosure n E.eps i j).toNat := fun i j => by
          have hlt := reach_lt_nTrans (d := d) (L := L) (u := lo + i.val) (v := lo + j.val)
            (by omega) (by omega)
          rw [hlt_nt _ (by omega)]
          exact hreach i j
        have hcell0 : y₂.mem (baseNTrans d L + ((lo + uf.val) * d + af.val) * stride L +
            (lo + vf.val)) = 0 := by
          rw [hu_eq, hv_eq]
          change y₂.mem (baseNTrans d L + (u * d + a) * stride L + v) = 0
          rw [hfrV _ (fun v' _ hv'2 => by omega),
            hfrA _ (fun sym v' hsym _ _ =>
              baseNTrans_idx_ne ha_lt (by omega) hv_S (by omega) (.inr (.inl (by omega)))),
            hfrU _ (fun u' sym v' _ hu'2 hsym _ _ =>
              baseNTrans_idx_ne ha_lt hsym hv_S (by omega) (.inl (by omega)))]
          simpa [hu_eq, hv_eq] using hinit0 uf af vf
        apply WP.exists_execWithin
        apply WP.seq
        refine WP.of_spec (exec_elimEpsTransCell (d := d) (L := L) (w := w) (lo := lo)
          (E := E) (uf := uf) (vf := vf) (af := af) hL hfit hry₂ hy₂Lo hy₂Hi
          (by rw [hu_eq]; exact hy₂U) hy₂K (by rw [hv_eq])
          hE.hhi hstep_y₂ hreach_y₂ hcell0) ?_
        rintro y₃ ⟨hpresq1, hy₃Lo, hy₃Hi, hy₃U, hy₃K, hy₃V, hcell, hfrq1⟩
        rw [hu_eq] at hy₃U hcell hfrq1
        rw [hv_eq] at hy₃V hcell hfrq1
        have hf_v1 : Fits w (v + 1) := fits_of_le_maxVal hfit (u_add_one_le_maxVal hL hv_S)
        wram_exec [hy₃V, h1fit, hf_v1]
        dsimp only [Pv]
        wram_simp [hy₃Lo, hy₃Hi, hy₃U, hy₃K, hy₃V, hi, n, af]
        refine ⟨by change 2 + (n * (30 * n + 7) + 3) ≤ n * (30 * n + 7) + 5; omega,
          by omega, by omega, fun r hr => ?_, ?_, ?_⟩
        · have h1 : r ≠ rT1 := reg_ne_of_lt hr (by decide)
          have h2 : r ≠ rV := reg_ne_of_lt hr (by decide)
          rw [← hpresv r hr, ← hpresq1 r hr]; simp [h1, h2]
        · intro j hj
          by_cases hjv : lo + j.val = v
          · have hjf : j = vf := Fin.ext (by simp [vf]; omega)
            subst hjf
            rw [hv_eq]
            exact hcell
          · have hne : baseNTrans d L + (u * d + a) * stride L + (lo + j.val) ≠
                baseNTrans d L + (u * d + a) * stride L + v := by omega
            rw [hfrq1 _ hne]
            exact hdoneV j (by omega)
        · intro addr haddr
          rw [hfrq1 addr (haddr v hlov (by omega))]
          exact hfrV addr fun v' hv'1 hv'2 => haddr v' hv'1 (by omega)
      · dsimp only [Pv]
        wram_simp [hy₁Lo, hy₁Hi, hy₁U, ← ha_def]
        refine ⟨le_rfl, by omega, fun r hr => ?_, fun j hj => by omega, fun _ _ => trivial⟩
        have h1 : r ≠ rV := reg_ne_of_lt hr (by decide)
        rw [← hpresa r hr]; simp [h1]
      · rintro y₂ ⟨⟨_, _, hpresv, hy₂Lo, hy₂Hi, hy₂U, hy₂K, hdoneV, hfrV⟩, _⟩
        have hf_a1 : Fits w (a + 1) := fits_of_le_maxVal hfit (by
          have := d_add_le_maxVal d L; omega)
        wram_exec [hy₂K, h1fit, hdfit, hf_a1]
        dsimp only [Pa]
        wram_simp [hy₂Lo, hy₂Hi, hy₂U, hy₂K]
        refine ⟨?_, by omega, fun r hr => ?_, ?_, ?_⟩
        · have hsub : hi - lo = n := by omega
          rw [hsub]; ring_nf; omega
        · have h1 : r ≠ rT1 := reg_ne_of_lt hr (by decide)
          have h2 : r ≠ rK := reg_ne_of_lt hr (by decide)
          have h3 : r ≠ rT3 := reg_ne_of_lt hr (by decide)
          rw [← hpresv r hr]; simp [h1, h2, h3]
        · intro a' j ha'
          by_cases haa : a'.val = a
          · have haf : a' = af := Fin.ext haa
            subst haf
            exact hdoneV j (by omega)
          · have hne : ∀ v, lo ≤ v → v < hi →
                baseNTrans d L + (u * d + a'.val) * stride L + (lo + j.val) ≠
                  baseNTrans d L + (u * d + a) * stride L + v := fun v _ hv2 =>
              baseNTrans_idx_ne a'.isLt ha_lt (by omega) (by omega) (.inr (.inl haa))
            rw [hfrV _ hne]
            exact hdoneA a' j (by omega)
        · intro addr haddr
          rw [hfrV addr fun v hv1 hv2 => haddr a v (by omega) hv1 hv2]
          exact hfrA addr fun sym v hsym hv1 hv2 => haddr sym v (by omega) hv1 hv2
    · dsimp only [Pa]
      wram_simp [hyLo, hyHi, ← hu_def]
      refine ⟨Nat.zero_le d, fun r hr => ?_, fun _ _ ha => False.elim ha,
        fun _ _ => trivial⟩
      have h1 : r ≠ rK := reg_ne_of_lt hr (by decide)
      have h2 : r ≠ rT3 := reg_ne_of_lt hr (by decide)
      rw [← hpresu r hr]; simp [h1, h2]
    · rintro y₁ ⟨⟨_, hpresa, hy₁Lo, hy₁Hi, hy₁U, _, hdoneA, hfrA⟩, _⟩
      have hf_u1 : Fits w (u + 1) := fits_of_le_maxVal hfit (u_add_one_le_maxVal hL hu_S)
      wram_exec [hy₁U, h1fit, hf_u1]
      dsimp only [Pu]
      wram_simp [hy₁Lo, hy₁Hi, hy₁U]
      refine ⟨by ring_nf; omega, by omega, by omega, fun r hr => ?_, ?_, ?_⟩
      · have h1 : r ≠ rT1 := reg_ne_of_lt hr (by decide)
        have h2 : r ≠ rU := reg_ne_of_lt hr (by decide)
        rw [← hpresa r hr]; simp [h1, h2]
      · intro i a j hi_lt
        by_cases hiu : lo + i.val = u
        · have hif : i = uf := Fin.ext (by simp [uf]; omega)
          subst hif
          rw [hu_eq]
          exact hdoneA a j a.isLt
        · have hne : ∀ sym v, sym < d → lo ≤ v → v < hi →
              baseNTrans d L + ((lo + i.val) * d + a.val) * stride L + (lo + j.val) ≠
                baseNTrans d L + (u * d + sym) * stride L + v := fun sym v hsym _ hv2 =>
            baseNTrans_idx_ne a.isLt hsym (by omega) (by omega) (.inl hiu)
          rw [hfrA _ hne]
          exact hdoneU i a j (by omega)
      · intro addr haddr
        rw [hfrA addr fun sym v hsym hv1 hv2 => haddr u sym v hlou (by omega) hsym hv1 hv2]
        exact hfrU addr fun u' sym v hu'1 hu'2 hsym hv1 hv2 =>
          haddr u' sym v hu'1 (by omega) hsym hv1 hv2
  · dsimp only [Pu]
    wram_simp [hlo, hhi, hi, n]
    refine ⟨le_rfl, by omega, fun r hr => ?_, fun i _ _ hi => by omega, fun _ _ => trivial⟩
    have h1 : r ≠ rU := reg_ne_of_lt hr (by decide)
    simp [h1]
  · rintro y ⟨⟨_, _, hpres, _, _, hdoneU, hfrU⟩, _⟩
    refine ⟨?_, hpres, fun i a j => hdoneU i a j (by omega), hfrU⟩
    wram_simp
    have hsub : hi - lo = E.stateCount := by omega
    rw [hsub]; change E.stateCount * (d * (E.stateCount * (E.stateCount * (30 * E.stateCount + 7) +
      7) + 8) + 6 + 2) ≤ _; ring_nf; omega

end Papers.arxiv_1708_09073
