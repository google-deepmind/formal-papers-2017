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

public import Papers.arxiv_1701_08703.ComputationBijection

import Cslib.Foundations.Data.OmegaSequence.Init
import Mathlib.Tactic.Linarith

/-!
# Infinite Computations of `ω`-roc Automata and Exact Bijection with Infinite Leftmost Derivations

This module formalizes infinite accepting runs and computations of weighted `ω`-restricted
one-counter automata (`main.tex:1060-1154`) and establishes exact bijections with tagged infinite
leftmost derivations in the associated mixed context-free grammar `G_k`.

## Main definitions

- `InfRun`: a Büchi-accepting infinite run of `𝒞` from `(i, p)` consuming `w ∈ α^ω`.
- `InfComputation`: an accepting infinite computation of `𝒞` starting from an initial weight
  and consuming `w ∈ α^ω`.

## Main results

- `isOmegaFactorization_blockGroup_iff`: grouping finite word factors into blocks preserves
  `IsOmegaFactorization`.
- `infRunEquivTaggedInfDerivFrom`: exact bijection
  `InfRun 𝒞 i w ≃ TaggedInfDerivFrom 𝒞 i w`.
- `infComputationEquivTaggedInfDeriv`: exact bijection
  `InfComputation 𝒞 w ≃ TaggedInfLeftmostDeriv 𝒞 w`.
-/

public section

namespace Papers.arxiv_1701_08703

universe u w

section InfiniteComputations

variable {S : Type w} [Semiring S] {α : Type u}
  {S' : Set (FormalPowerSeries S α)} {n : ℕ}

/-! ### Infinite roc-automaton runs and accepting computations -/

/-- An accepting infinite run of `𝒞` starting from `(i, p)` on `w : Cslib.ωSequence α`. -/
structure InfRun (𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n)
    (i : Fin n) (w : Cslib.ωSequence α) where
  /-- Counter heights `c 0, c 1, ...` after steps `0, 1, ...` (starting at `1`). -/
  c : ℕ → ℕ
  /-- Control states `q 0, q 1, ...` after steps `0, 1, ...` (starting at `i`). -/
  q : ℕ → Fin n
  /-- Finite words consumed at each step `t`. -/
  u : ℕ → List α
  /-- Every transition step has nonzero weight in `𝒞.trans`. -/
  hstep : ∀ t, 𝒞.trans.toBlock (seqCons 1 c t) (c t) (seqCons i q t) (q t) (u t) ≠ 0
  /-- Büchi acceptance condition `q ∈ P_k` (`main.tex:553, 1022-1023`). -/
  hq : InfOftenLt 𝒞.repeatedCount q
  /-- Factorization `u 0 ++ u 1 ++ ... = w`. -/
  hfac : IsOmegaFactorization u w

/-- An accepting infinite computation of `𝒞` starting from an initial configuration `(i_0, w, p)`
with `(I_{i_0}, a_0) ≠ 0` (`main.tex:1138-1139`). -/
structure InfComputation (𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n)
    (w : Cslib.ωSequence α) where
  /-- Initial state `i_0`. -/
  initState : Fin n
  /-- Initial short word `a_0` read with `(I_{i_0}, a_0) ≠ 0`. -/
  initWord : List α
  /-- Nonzero initial weight `(I_{i_0}, a_0) ≠ 0`. -/
  hinit : 𝒞.initVec initState initWord ≠ 0
  /-- Counter heights `c 0, c 1, ...` after steps `0, 1, ...`. -/
  c : ℕ → ℕ
  /-- Control states `q 0, q 1, ...` after steps `0, 1, ...`. -/
  q : ℕ → Fin n
  /-- Finite words consumed at each transition step. -/
  u : ℕ → List α
  /-- Every transition step has nonzero weight in `𝒞.trans`. -/
  hstep : ∀ t, 𝒞.trans.toBlock (seqCons 1 c t) (c t) (seqCons initState q t) (q t) (u t) ≠ 0
  /-- Büchi acceptance condition `q ∈ P_k`. -/
  hq : InfOftenLt 𝒞.repeatedCount q
  /-- Factorization `initWord ++ u 0 ++ u 1 ++ ... = w`. -/
  hfac : IsOmegaFactorization (seqCons initWord u) w

/-! ### Grouping lemma for `IsOmegaFactorization` -/

private theorem cb_extract_eq_of_flatten_ofFn (w : Cslib.ωSequence α) (a : ℕ) {d : ℕ}
    (s : Fin d → List α) :
    (∀ k : Fin d,
      w.extract (a + (List.ofFn (fun j : Fin k.1 ↦ s ⟨j.1, by omega⟩)).flatten.length)
        (a + (List.ofFn (fun j : Fin k.1 ↦ s ⟨j.1, by omega⟩)).flatten.length + (s k).length) =
        s k) →
    w.extract a (a + (List.ofFn s).flatten.length) = (List.ofFn s).flatten := by
  induction d with
  | zero => intro _; simp
  | succ d ih =>
    intro hs
    rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_singleton,
      List.length_append]
    have hpre := ih (fun k : Fin d ↦ s k.castSucc) (fun k ↦ hs k.castSucc)
    have hlast := hs (Fin.last d)
    have h1 : a ≤ a + (List.ofFn (fun k : Fin d ↦ s k.castSucc)).flatten.length :=
      Nat.le_add_right _ _
    have h2 : a + (List.ofFn (fun k : Fin d ↦ s k.castSucc)).flatten.length ≤
        a + ((List.ofFn (fun k : Fin d ↦ s k.castSucc)).flatten.length + (s (Fin.last d)).length) :=
      by omega
    rw [← Cslib.ωSequence.append_extract_extract h1 h2, hpre]
    rw [show a + ((List.ofFn (fun k : Fin d ↦ s k.castSucc)).flatten.length +
        (s (Fin.last d)).length) =
      a + (List.ofFn (fun k : Fin d ↦ s k.castSucc)).flatten.length + (s (Fin.last d)).length by
      omega]
    exact congrArg _ hlast

private theorem cb_extract_sub_of_extract_flatten (w : Cslib.ωSequence α) (a : ℕ) {d : ℕ}
    (s : Fin d → List α)
    (heq : w.extract a (a + (List.ofFn s).flatten.length) = (List.ofFn s).flatten)
    (k : Fin d) :
    w.extract (a + (List.ofFn (fun j : Fin k.1 ↦ s ⟨j.1, by omega⟩)).flatten.length)
      (a + (List.ofFn (fun j : Fin k.1 ↦ s ⟨j.1, by omega⟩)).flatten.length + (s k).length) =
      s k := by
  induction d with
  | zero => exact k.elim0
  | succ d ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_singleton,
      List.length_append] at heq
    set hpre_len := (List.ofFn (fun j : Fin d ↦ s j.castSucc)).flatten.length
    have hsplit := Cslib.ωSequence.append_extract_extract (xs := w)
      (Nat.le_add_right a hpre_len)
      (show a + hpre_len ≤ a + (hpre_len + (s (Fin.last d)).length) by omega)
    rw [← hsplit] at heq
    have hlen_eq : (w.extract a (a + hpre_len)).length = hpre_len := by simp
    have hparts := List.append_inj heq hlen_eq
    cases k using Fin.lastCases with
    | last =>
      have hfun : (fun j : Fin d ↦ s j.castSucc) = (fun j : Fin d ↦ s ⟨j.1, by omega⟩) := rfl
      simpa [hpre_len, hfun, Nat.add_assoc] using hparts.2
    | cast j => exact ih (fun t : Fin d ↦ s t.castSucc) hparts.1 j

private theorem cb_cumLen_add_eq (u : ℕ → List α) (a d : ℕ) :
    cumLen u (a + d) = cumLen u a + (List.ofFn (fun k : Fin d ↦ u (a + k.1))).flatten.length := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show a + (d + 1) = (a + d) + 1 by omega, cumLen_succ, ih, List.ofFn_succ',
      List.concat_eq_append, List.flatten_append, List.flatten_singleton, List.length_append,
      Nat.add_assoc]
    rfl

/-- Grouping a sequence of finite words `u : ℕ → List α` into blocks of sizes `1 + len m`
preserves `IsOmegaFactorization`. -/
theorem isOmegaFactorization_blockGroup_iff (len : ℕ → ℕ) (u v : ℕ → List α)
    (w : Cslib.ωSequence α)
    (hblock : ∀ m,
      v m = (List.ofFn (fun r : Fin (1 + len m) ↦ u (blockStartLen len m + r.1))).flatten) :
    IsOmegaFactorization u w ↔ IsOmegaFactorization v w := by
  have hcum : ∀ m, cumLen v m = cumLen u (blockStartLen len m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [cumLen_succ, ih, hblock m, blockStartLen_succ, cb_cumLen_add_eq]
  rw [isOmegaFactorization_iff, isOmegaFactorization_iff]
  constructor
  · rintro ⟨hu1, hu2⟩
    refine ⟨fun N ↦ ?_, fun m ↦ ?_⟩
    · rcases hu1 N with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      rw [hcum t]
      exact le_trans ht (cumLen_mono u (le_blockStartLen len t))
    · rw [cumLen_succ, hcum m, hblock m]
      exact cb_extract_eq_of_flatten_ofFn w (cumLen u (blockStartLen len m)) _ (fun k ↦ by
        rw [← cb_cumLen_add_eq]
        simpa [cumLen_succ] using hu2 (blockStartLen len m + k.1))
  · rintro ⟨hv1, hv2⟩
    refine ⟨fun N ↦ ?_, fun t ↦ ?_⟩
    · rcases hv1 N with ⟨m, hm⟩
      exact ⟨blockStartLen len m, by rwa [← hcum m]⟩
    · set p := locOfBlock len t
      have hspec := locOfBlock_spec len t
      have hv_ext := hv2 p.1
      rw [cumLen_succ, hcum p.1, hblock p.1] at hv_ext
      have hsub := cb_extract_sub_of_extract_flatten w (cumLen u (blockStartLen len p.1))
        (fun r : Fin (1 + len p.1) ↦ u (blockStartLen len p.1 + r.1)) hv_ext ⟨p.2, hspec.1⟩
      rw [← cb_cumLen_add_eq, ← hspec.2] at hsub
      simpa [cumLen_succ] using hsub

/-! ### Exact bijection `InfRun 𝒞 i w ≃ TaggedInfDerivFrom 𝒞 i w` -/

private theorem infOftenLt_seqCons_iff (k : ℕ) (i : Fin n) (q : ℕ → Fin n) :
    InfOftenLt k (seqCons i q) ↔ InfOftenLt k q := by
  have h := infOftenLt_drop_iff k 1 (seqCons i q)
  have hfn : (fun t ↦ seqCons i q (1 + t)) = q := by
    funext t; rw [Nat.add_comm]; exact seqCons_succ i q t
  rw [hfn] at h
  exact h.symm

private theorem InfRun.height_pos {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n}
    {i : Fin n} {w : Cslib.ωSequence α} (r : InfRun 𝒞 i w) (t : ℕ) :
    1 ≤ seqCons 1 r.c t := by
  by_contra hlt
  have hz : seqCons 1 r.c t = 0 := by omega
  have hst := r.hstep t
  rw [hz] at hst
  exact hst (by simp)

private theorem InfRun.step_height_bounds {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n}
    {i : Fin n} {w : Cslib.ωSequence α} (r : InfRun 𝒞 i w) (t : ℕ) :
    r.c t ≤ seqCons 1 r.c t + 1 ∧ seqCons 1 r.c t ≤ r.c t + 1 := by
  have hst := r.hstep t
  constructor
  · by_contra hgt
    have hz := 𝒞.trans.toBlock_eq_zero_of_gt (k := seqCons 1 r.c t) (j := r.c t) (by omega)
    rw [hz] at hst
    exact hst (by simp)
  · by_contra hlt
    have hz := 𝒞.trans.toBlock_eq_zero_of_lt (k := seqCons 1 r.c t) (j := r.c t) (by omega)
    rw [hz] at hst
    exact hst (by simp)

private noncomputable def infRunCursor {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n}
    {i : Fin n} {w : Cslib.ωSequence α} (r : InfRun 𝒞 i w) : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | m + 1 => by
    classical
    let p := infRunCursor r m
    exact
      if r.c p.1 = p.2 then (p.1 + 1, p.2)
      else if hret : ∃ d : ℕ, r.c (p.1 + 1 + d) = p.2 then
        (p.1 + 2 + Nat.find hret, p.2)
      else (p.1 + 1, p.2 + 1)

private theorem infRunCursor_spec {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n}
    {i : Fin n} {w : Cslib.ωSequence α} (r : InfRun 𝒞 i w) (m : ℕ) :
    1 ≤ (infRunCursor r m).2 ∧
      seqCons 1 r.c (infRunCursor r m).1 = (infRunCursor r m).2 ∧
      ∀ s, (infRunCursor r m).1 ≤ s → (infRunCursor r m).2 ≤ seqCons 1 r.c s := by
  classical
  induction m with
  | zero =>
    dsimp only [infRunCursor]
    exact ⟨le_refl 1, seqCons_zero 1 r.c, fun s _ ↦ r.height_pos s⟩
  | succ m ih =>
    rcases ih with ⟨hb1, hcur, hfloor⟩
    have hge : (infRunCursor r m).2 ≤ r.c (infRunCursor r m).1 := by
      have := hfloor ((infRunCursor r m).1 + 1) (by omega)
      rwa [seqCons_succ] at this
    have hle : r.c (infRunCursor r m).1 ≤ (infRunCursor r m).2 + 1 := by
      have := (r.step_height_bounds (infRunCursor r m).1).1
      rwa [hcur] at this
    dsimp only [infRunCursor]
    split_ifs with hkeep hret
    · refine ⟨hb1, ?_, fun s hs ↦ hfloor s (by omega)⟩
      rw [seqCons_succ]; exact hkeep
    · refine ⟨hb1, ?_, fun s hs ↦ hfloor s (by omega)⟩
      have hspec := Nat.find_spec hret
      rw [show (infRunCursor r m).1 + 2 + Nat.find hret =
        ((infRunCursor r m).1 + 1 + Nat.find hret) + 1 by omega, seqCons_succ]
      exact hspec
    · refine ⟨by omega, ?_, fun s hs ↦ ?_⟩
      · rw [seqCons_succ]; omega
      · cases s with
        | zero => omega
        | succ s' =>
          rw [seqCons_succ]
          by_cases hst : s' = (infRunCursor r m).1
          · rw [hst]; omega
          · have hs_ge : (infRunCursor r m).2 ≤ r.c s' := by
              have := hfloor (s' + 1) (by omega)
              rwa [seqCons_succ] at this
            have hne : r.c s' ≠ (infRunCursor r m).2 := fun heq ↦
              hret ⟨s' - ((infRunCursor r m).1 + 1), by
                rw [show (infRunCursor r m).1 + 1 + (s' - ((infRunCursor r m).1 + 1)) = s' by
                  omega]; exact heq⟩
            omega

private def infRunSubRun {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n}
    {i : Fin n} {w : Cslib.ωSequence α} (r : InfRun 𝒞 i w) (t b d : ℕ)
    (hpush_h : r.c t = b + 1) (hret_d : r.c (t + 1 + d) = b)
    (hmin : ∀ j < d, b + 1 ≤ r.c (t + 1 + j)) :
    TripleRun 𝒞 (r.q t) (r.q (t + 1 + d))
      (List.ofFn (fun j : Fin (d + 1) ↦ r.u (t + 1 + j.1))).flatten where
  len := d
  heights := fun j ↦ r.c (t + 1 + j.1) - b
  states := fun j ↦ r.q (t + 1 + j.1)
  words := fun j ↦ r.u (t + 1 + j.1)
  hstep := fun j ↦ by
    have hv1 : pathVertex 1 0 (fun j : Fin d ↦ r.c (t + 1 + j.1) - b) j.1 + b =
        seqCons 1 r.c (t + 1 + j.1) := by
      cases hj : j.1 with
      | zero => rw [pathVertex_zero, Nat.add_zero, seqCons_succ, hpush_h, Nat.add_comm]
      | succ k =>
        rw [pathVertex_mid _ _ _ (by omega : k < d),
          show t + 1 + (k + 1) = (t + 1 + k) + 1 by omega, seqCons_succ]
        have hge := hmin k (by omega)
        dsimp only; omega
    have hv2 : pathVertex 1 0 (fun j : Fin d ↦ r.c (t + 1 + j.1) - b) (j.1 + 1) + b =
        r.c (t + 1 + j.1) := by
      by_cases hlt : j.1 < d
      · rw [pathVertex_mid _ _ _ hlt]
        have hge := hmin j.1 hlt
        dsimp only; omega
      · have heq : j.1 = d := by omega
        rw [heq, pathVertex_end, Nat.zero_add, hret_d]
    have hpos1 : 1 ≤ pathVertex 1 0 (fun j : Fin d ↦ r.c (t + 1 + j.1) - b) j.1 := by
      cases hj : j.1 with
      | zero => simp
      | succ k =>
        rw [pathVertex_mid _ _ _ (by omega : k < d)]
        have hge := hmin k (by omega)
        dsimp only; omega
    have hs1 : pathVertex (r.q t) (r.q (t + 1 + d)) (fun j : Fin d ↦ r.q (t + 1 + j.1)) j.1 =
        seqCons i r.q (t + 1 + j.1) := by
      cases hj : j.1 with
      | zero => rw [pathVertex_zero, Nat.add_zero, seqCons_succ]
      | succ k =>
        rw [pathVertex_mid _ _ _ (by omega : k < d),
          show t + 1 + (k + 1) = (t + 1 + k) + 1 by omega, seqCons_succ]
    have hs2 : pathVertex (r.q t) (r.q (t + 1 + d)) (fun j : Fin d ↦ r.q (t + 1 + j.1)) (j.1 + 1) =
        r.q (t + 1 + j.1) := by
      by_cases hlt : j.1 < d
      · rw [pathVertex_mid _ _ _ hlt]
      · have heq : j.1 = d := by omega
        rw [heq, pathVertex_end]
    rw [← RocMatrix.toBlock_shift _ hpos1 b, hv1, hv2, hs1, hs2]
    exact r.hstep (t + 1 + j.1)
  hcat := rfl

private theorem infRunStep_keep_nz {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n}
    {i : Fin n} {w : Cslib.ωSequence α} (r : InfRun 𝒞 i w) (m : ℕ)
    (hkeep : r.c (infRunCursor r m).1 = (infRunCursor r m).2) :
    𝒞.trans.keepC (seqCons i r.q (infRunCursor r m).1) (r.q (infRunCursor r m).1)
      (r.u (infRunCursor r m).1) ≠ 0 := by
  have hsp := infRunCursor_spec r m
  have hst := r.hstep (infRunCursor r m).1
  obtain ⟨b', hb'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (infRunCursor r m).2 ≠ 0)
  rw [hsp.2.1, hkeep, hb', RocMatrix.toBlock_keep] at hst
  exact hst

private theorem infRunStep_push_height {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n}
    {i : Fin n} {w : Cslib.ωSequence α} (r : InfRun 𝒞 i w) (m : ℕ)
    (hkeep : r.c (infRunCursor r m).1 ≠ (infRunCursor r m).2) :
    r.c (infRunCursor r m).1 = (infRunCursor r m).2 + 1 := by
  have hsp := infRunCursor_spec r m
  have h1 := hsp.2.2 ((infRunCursor r m).1 + 1) (by omega)
  rw [seqCons_succ] at h1
  have h2 := (r.step_height_bounds (infRunCursor r m).1).1
  rw [hsp.2.1] at h2
  omega

private theorem infRunStep_push_nz {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n}
    {i : Fin n} {w : Cslib.ωSequence α} (r : InfRun 𝒞 i w) (m : ℕ)
    (hkeep : r.c (infRunCursor r m).1 ≠ (infRunCursor r m).2) :
    𝒞.trans.pushA (seqCons i r.q (infRunCursor r m).1) (r.q (infRunCursor r m).1)
      (r.u (infRunCursor r m).1) ≠ 0 := by
  have hsp := infRunCursor_spec r m
  have hph := infRunStep_push_height r m hkeep
  have hst := r.hstep (infRunCursor r m).1
  obtain ⟨b', hb'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (infRunCursor r m).2 ≠ 0)
  rw [hsp.2.1, hph, hb', RocMatrix.toBlock_push] at hst
  exact hst

private noncomputable def infRunStep {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n}
    {i : Fin n} {w : Cslib.ωSequence α} (r : InfRun 𝒞 i w) (m : ℕ) :
    TaggedZStep 𝒞 (seqCons i r.q (infRunCursor r m).1) := by
  classical
  exact
    if hkeep : r.c (infRunCursor r m).1 = (infRunCursor r m).2 then
      TaggedZStep.keep (r.u (infRunCursor r m).1) (r.q (infRunCursor r m).1)
        (infRunStep_keep_nz r m hkeep)
    else if hret : ∃ d : ℕ, r.c ((infRunCursor r m).1 + 1 + d) = (infRunCursor r m).2 then
      let d := Nat.find hret
      let sub := infRunSubRun r (infRunCursor r m).1 (infRunCursor r m).2 d
        (infRunStep_push_height r m hkeep) (Nat.find_spec hret)
        (fun j hj ↦ by
          have hne : r.c ((infRunCursor r m).1 + 1 + j) ≠ (infRunCursor r m).2 :=
            Nat.find_min hret hj
          have hge := (infRunCursor_spec r m).2.2 ((infRunCursor r m).1 + 1 + j + 1) (by omega)
          rw [seqCons_succ] at hge
          omega)
      TaggedZStep.pushReturn (r.u (infRunCursor r m).1) (r.q (infRunCursor r m).1)
        (r.q ((infRunCursor r m).1 + 1 + d)) (infRunStep_push_nz r m hkeep) _
        (tripleRunEquivTripleDeriv 𝒞 _ _ _ sub)
    else
      TaggedZStep.pushStay (r.u (infRunCursor r m).1) (r.q (infRunCursor r m).1)
        (infRunStep_push_nz r m hkeep)

private theorem infRunStep_nextState {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n}
    {i : Fin n} {w : Cslib.ωSequence α} (r : InfRun 𝒞 i w) (m : ℕ) :
    (infRunStep r m).nextState = seqCons i r.q (infRunCursor r (m + 1)).1 := by
  classical
  dsimp only [infRunStep, infRunCursor]
  split_ifs with hkeep hret
  · rw [TaggedZStep.nextState_keep, seqCons_succ]
  · rw [TaggedZStep.nextState_pushReturn,
      show (infRunCursor r m).1 + 2 + Nat.find hret =
        ((infRunCursor r m).1 + 1 + Nat.find hret) + 1 by omega, seqCons_succ]
  · rw [TaggedZStep.nextState_pushStay, seqCons_succ]

private theorem infRunStep_tripleStates_length {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n}
    {i : Fin n} {w : Cslib.ωSequence α} (r : InfRun 𝒞 i w) (m : ℕ) :
    (infRunCursor r (m + 1)).1 =
      (infRunCursor r m).1 + (1 + (infRunStep r m).tripleStates.length) := by
  classical
  dsimp only [infRunStep, infRunCursor]
  split_ifs with hkeep hret
  · simp
  · rw [TaggedZStep.tripleStates_pushReturn, tripleRunEquivTripleDeriv_visitedStates,
      TripleRun.length_visitedStates]
    dsimp only [infRunSubRun]; omega
  · simp

private theorem flatten_ofFn_one_add {α : Type u} (k : ℕ) (f : Fin (1 + k) → List α) :
    (List.ofFn f).flatten =
      f ⟨0, by omega⟩ ++ (List.ofFn (fun j : Fin k ↦ f ⟨j.1 + 1, by omega⟩)).flatten := by
  have h : List.ofFn f =
      f ⟨0, by omega⟩ :: List.ofFn (fun j : Fin k ↦ f ⟨j.1 + 1, by omega⟩) := by
    apply List.ext_getElem
    · simp; omega
    · intro idx h1 h2
      cases idx with
      | zero => simp
      | succ idx' => simp
  rw [h, List.flatten_cons]

private theorem infRunCursor_fst_eq_blockStartLen
    {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n}
    {i : Fin n} {w : Cslib.ωSequence α} (r : InfRun 𝒞 i w) (m : ℕ) :
    (infRunCursor r m).1 = blockStartLen (fun j ↦ (infRunStep r j).tripleStates.length) m := by
  induction m with
  | zero => simp [infRunCursor]
  | succ m ih =>
    rw [infRunStep_tripleStates_length r m, blockStartLen_succ]
    exact congrArg (· + (1 + (infRunStep r m).tripleStates.length)) ih

private theorem infRunStep_word_eq {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n}
    {i : Fin n} {w : Cslib.ωSequence α} (r : InfRun 𝒞 i w) (m : ℕ) :
    (infRunStep r m).word =
      (List.ofFn (fun k : Fin (1 + (infRunStep r m).tripleStates.length) ↦
        r.u (blockStartLen (fun j ↦ (infRunStep r j).tripleStates.length) m + k.1))).flatten := by
  classical
  rw [← infRunCursor_fst_eq_blockStartLen r m, flatten_ofFn_one_add]
  dsimp only [infRunStep]
  split_ifs with hkeep hret
  · simp
  · simp only [TaggedZStep.word_pushReturn, TaggedZStep.tripleStates_pushReturn, Nat.add_zero]
    congr 1
    congr 1
    apply List.ext_getElem
    · simp only [List.length_ofFn]
      rw [tripleRunEquivTripleDeriv_visitedStates, TripleRun.length_visitedStates]
      rfl
    · intro k h1 h2
      simp only [List.getElem_ofFn, Fin.val_cast]
      congr 1; omega
  · simp

private theorem infRun_flattenStateSeq_eq {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n}
    {i : Fin n} {w : Cslib.ωSequence α} (r : InfRun 𝒞 i w) :
    flattenStateSeq (fun m ↦ seqCons i r.q (infRunCursor r m).1)
      (fun m ↦ (infRunStep r m).tripleStates) = seqCons i r.q := by
  classical
  funext t
  set blen := fun m ↦ (infRunStep r m).tripleStates.length
  set p := locOfBlock blen t
  have hspec := locOfBlock_spec blen t
  have hteq : t = blockStartLen blen p.1 + p.2 := hspec.2
  cases hp2 : p.2 with
  | zero =>
    rw [hteq, hp2, Nat.add_zero, flattenStateSeq_head, infRunCursor_fst_eq_blockStartLen r p.1]
  | succ k =>
    have hk : k < (infRunStep r p.1).tripleStates.length := by
      have h1 : p.2 < 1 + blen p.1 := hspec.1
      rw [hp2] at h1
      dsimp only [blen] at h1; omega
    rw [hteq, hp2, flattenStateSeq_block _ _ p.1 k hk]
    rw [← infRunCursor_fst_eq_blockStartLen r p.1]
    have hstep_at : ∀ (k' : ℕ) (hk' : k' < (infRunStep r p.1).tripleStates.length),
        (infRunStep r p.1).tripleStates[k']'hk' =
          seqCons i r.q ((infRunCursor r p.1).1 + (k' + 1)) := by
      intro k' hk'
      dsimp only [infRunStep] at hk' ⊢
      split_ifs at hk' ⊢ with hkeep hret
      · simp at hk'
      · have hmin : ∀ j < Nat.find hret,
            (infRunCursor r p.1).2 < r.c ((infRunCursor r p.1).1 + 1 + j) := fun j hj ↦ by
          have hne : r.c ((infRunCursor r p.1).1 + 1 + j) ≠ (infRunCursor r p.1).2 :=
            Nat.find_min hret hj
          have hge := (infRunCursor_spec r p.1).2.2 ((infRunCursor r p.1).1 + 1 + j + 1) (by omega)
          rw [seqCons_succ] at hge; omega
        have hvis := tripleRunEquivTripleDeriv_visitedStates 𝒞 _ _ _
          (infRunSubRun r (infRunCursor r p.1).1 (infRunCursor r p.1).2 (Nat.find hret)
            (infRunStep_push_height r p.1 hkeep) (Nat.find_spec hret) hmin)
        have hts : (TaggedZStep.pushReturn (r.u (infRunCursor r p.1).1) (r.q (infRunCursor r p.1).1)
            (r.q ((infRunCursor r p.1).1 + 1 + Nat.find hret)) (infRunStep_push_nz r p.1 hkeep) _
            (tripleRunEquivTripleDeriv 𝒞 _ _ _
              (infRunSubRun r (infRunCursor r p.1).1 (infRunCursor r p.1).2 (Nat.find hret)
                (infRunStep_push_height r p.1 hkeep) (Nat.find_spec hret) hmin))).tripleStates =
            (infRunSubRun r (infRunCursor r p.1).1 (infRunCursor r p.1).2 (Nat.find hret)
              (infRunStep_push_height r p.1 hkeep) (Nat.find_spec hret) hmin).visitedStates := by
          rw [TaggedZStep.tripleStates_pushReturn, hvis]
        have hget : ∀ (l₁ l₂ : List (Fin n)) (hl : l₁ = l₂) (h1 : k' < l₁.length),
            l₁[k']'h1 = l₂[k']'(hl ▸ h1) := by
          rintro l₁ _ rfl _; rfl
        rw [hget _ _ hts hk', TripleRun.getElem_visitedStates]
        cases k' with
        | zero =>
          rw [pathVertex_zero, show (infRunCursor r p.1).1 + 1 = (infRunCursor r p.1).1 + 0 + 1 by
            omega, seqCons_succ]
        | succ k'' =>
          have hk'' : k'' < Nat.find hret := by
            rw [hts, TripleRun.length_visitedStates] at hk'
            dsimp only [infRunSubRun] at hk'; omega
          dsimp only [infRunSubRun]
          rw [pathVertex_mid _ _ _ hk'',
            show (infRunCursor r p.1).1 + (k'' + 1 + 1) =
              ((infRunCursor r p.1).1 + 1 + k'') + 1 by omega, seqCons_succ]
      · simp at hk'
    exact hstep_at k hk

private noncomputable def infRunToTaggedInfDerivFrom
    {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n} {i : Fin n} {w : Cslib.ωSequence α}
    (r : InfRun 𝒞 i w) : TaggedInfDerivFrom 𝒞 i w where
  states m := seqCons i r.q (infRunCursor r m).1
  states_zero := seqCons_zero i r.q
  steps m := infRunStep r m
  steps_next m := infRunStep_nextState r m
  hfac := (isOmegaFactorization_blockGroup_iff
    (fun m ↦ (infRunStep r m).tripleStates.length) r.u (fun m ↦ (infRunStep r m).word) w
    (infRunStep_word_eq r)).mp r.hfac
  hbuchi := by
    rw [infRun_flattenStateSeq_eq r, infOftenLt_seqCons_iff]
    exact r.hq

private def taggedBaseHeight {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n}
    {i : Fin n} {w : Cslib.ωSequence α} (d : TaggedInfDerivFrom 𝒞 i w) : ℕ → ℕ
  | 0 => 1
  | m + 1 =>
    match d.steps m with
    | .pushStay _ _ _ => taggedBaseHeight d m + 1
    | .pushReturn _ _ _ _ _ _ => taggedBaseHeight d m
    | .keep _ _ _ => taggedBaseHeight d m

private theorem taggedBaseHeight_mono {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n}
    {i : Fin n} {w : Cslib.ωSequence α} (d : TaggedInfDerivFrom 𝒞 i w) :
    Monotone (taggedBaseHeight d) := by
  refine monotone_nat_of_le_succ (fun m ↦ ?_)
  dsimp only [taggedBaseHeight]
  cases d.steps m <;> dsimp only <;> omega

private theorem one_le_taggedBaseHeight {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n}
    {i : Fin n} {w : Cslib.ωSequence α} (d : TaggedInfDerivFrom 𝒞 i w) (m : ℕ) :
    1 ≤ taggedBaseHeight d m :=
  taggedBaseHeight_mono d (Nat.zero_le m)

private noncomputable def taggedHeightSeq {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n}
    {i : Fin n} {w : Cslib.ωSequence α} (d : TaggedInfDerivFrom 𝒞 i w) (t : ℕ) : ℕ :=
  let len := fun m ↦ (d.steps m).tripleStates.length
  let p := locOfBlock len t
  if _ : p.2 = 0 then taggedBaseHeight d p.1
  else
    match d.steps p.1 with
    | .pushReturn _ m₁ next _ u td =>
      taggedBaseHeight d p.1 +
        pathVertex 1 0 ((tripleRunEquivTripleDeriv 𝒞 m₁ next u).symm td).heights (p.2 - 1)
    | .pushStay _ _ _ => taggedBaseHeight d p.1
    | .keep _ _ _ => taggedBaseHeight d p.1

private noncomputable def taggedWordSeq {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n}
    {i : Fin n} {w : Cslib.ωSequence α} (d : TaggedInfDerivFrom 𝒞 i w) (t : ℕ) : List α :=
  let len := fun m ↦ (d.steps m).tripleStates.length
  let p := locOfBlock len t
  if _ : p.2 = 0 then
    match d.steps p.1 with
    | .pushStay a _ _ => a
    | .pushReturn a _ _ _ _ _ => a
    | .keep a _ _ => a
  else
    match d.steps p.1 with
    | .pushReturn _ m₁ next _ u td =>
      let sub := (tripleRunEquivTripleDeriv 𝒞 m₁ next u).symm td
      if hk : p.2 - 1 < sub.len + 1 then sub.words ⟨p.2 - 1, hk⟩ else []
    | .pushStay _ _ _ => []
    | .keep _ _ _ => []

private theorem taggedHeightSeq_head {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n}
    {i : Fin n} {w : Cslib.ωSequence α} (d : TaggedInfDerivFrom 𝒞 i w) (m : ℕ) :
    taggedHeightSeq d (blockStartLen (fun j ↦ (d.steps j).tripleStates.length) m) =
      taggedBaseHeight d m := by
  unfold taggedHeightSeq
  have hloc : locOfBlock (fun j ↦ (d.steps j).tripleStates.length)
      (blockStartLen (fun j ↦ (d.steps j).tripleStates.length) m) = (m, 0) := by
    simpa using locOfBlock_add (fun j ↦ (d.steps j).tripleStates.length) m 0 (by omega)
  simp [hloc]

private theorem taggedHeightSeq_block {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n}
    {i : Fin n} {w : Cslib.ωSequence α} (d : TaggedInfDerivFrom 𝒞 i w)
    (m k : ℕ) {a : List α} {m₁ next : Fin n}
    {hpush : 𝒞.trans.pushA (d.states m) m₁ a ≠ 0} {u : List α} {td : TripleDeriv 𝒞 m₁ next u}
    (hst : d.steps m = .pushReturn a m₁ next hpush u td)
    (hk : k < ((tripleRunEquivTripleDeriv 𝒞 m₁ next u).symm td).len + 1) :
    taggedHeightSeq d (blockStartLen (fun j ↦ (d.steps j).tripleStates.length) m + (k + 1)) =
      taggedBaseHeight d m +
        pathVertex 1 0 ((tripleRunEquivTripleDeriv 𝒞 m₁ next u).symm td).heights k := by
  have hlen : (d.steps m).tripleStates.length =
      ((tripleRunEquivTripleDeriv 𝒞 m₁ next u).symm td).len + 1 := by
    rw [hst, TaggedZStep.tripleStates_pushReturn,
      ← tripleRunEquivTripleDeriv_symm_visitedStates 𝒞 m₁ next u td,
      TripleRun.length_visitedStates]
  have hloc : locOfBlock (fun j ↦ (d.steps j).tripleStates.length)
      (blockStartLen (fun j ↦ (d.steps j).tripleStates.length) m + (k + 1)) = (m, k + 1) :=
    locOfBlock_add _ m (k + 1) (by omega)
  unfold taggedHeightSeq
  dsimp only
  rw [hloc]
  simp [hst]

private theorem taggedWordSeq_head {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n}
    {i : Fin n} {w : Cslib.ωSequence α} (d : TaggedInfDerivFrom 𝒞 i w) (m : ℕ) :
    taggedWordSeq d (blockStartLen (fun j ↦ (d.steps j).tripleStates.length) m) =
      match d.steps m with
      | .pushStay a _ _ => a
      | .pushReturn a _ _ _ _ _ => a
      | .keep a _ _ => a := by
  unfold taggedWordSeq
  dsimp only
  have hloc : locOfBlock (fun j ↦ (d.steps j).tripleStates.length)
      (blockStartLen (fun j ↦ (d.steps j).tripleStates.length) m) = (m, 0) := by
    simpa using locOfBlock_add (fun j ↦ (d.steps j).tripleStates.length) m 0 (by omega)
  rw [hloc]
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true rfl)]
  cases d.steps m <;> rfl

private theorem taggedWordSeq_block {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n}
    {i : Fin n} {w : Cslib.ωSequence α} (d : TaggedInfDerivFrom 𝒞 i w)
    (m k : ℕ) {a : List α} {m₁ next : Fin n}
    {hpush : 𝒞.trans.pushA (d.states m) m₁ a ≠ 0} {u : List α} {td : TripleDeriv 𝒞 m₁ next u}
    (hst : d.steps m = .pushReturn a m₁ next hpush u td)
    (hk : k < ((tripleRunEquivTripleDeriv 𝒞 m₁ next u).symm td).len + 1) :
    taggedWordSeq d (blockStartLen (fun j ↦ (d.steps j).tripleStates.length) m + (k + 1)) =
      ((tripleRunEquivTripleDeriv 𝒞 m₁ next u).symm td).words ⟨k, hk⟩ := by
  have hlen : (d.steps m).tripleStates.length =
      ((tripleRunEquivTripleDeriv 𝒞 m₁ next u).symm td).len + 1 := by
    rw [hst, TaggedZStep.tripleStates_pushReturn,
      ← tripleRunEquivTripleDeriv_symm_visitedStates 𝒞 m₁ next u td,
      TripleRun.length_visitedStates]
  have hloc : locOfBlock (fun j ↦ (d.steps j).tripleStates.length)
      (blockStartLen (fun j ↦ (d.steps j).tripleStates.length) m + (k + 1)) = (m, k + 1) :=
    locOfBlock_add _ m (k + 1) (by omega)
  unfold taggedWordSeq
  dsimp only
  rw [hloc]
  simp [hst, hk]

private theorem taggedWordSeq_group {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n}
    {i : Fin n} {w : Cslib.ωSequence α} (d : TaggedInfDerivFrom 𝒞 i w) (m : ℕ) :
    (d.steps m).word =
      (List.ofFn (fun r : Fin (1 + (d.steps m).tripleStates.length) ↦
        taggedWordSeq d (blockStartLen (fun j ↦ (d.steps j).tripleStates.length) m + r.1))).flatten
      := by
  rw [flatten_ofFn_one_add, Nat.add_zero, taggedWordSeq_head]
  cases hst : d.steps m with
  | pushStay a next hpush => simp
  | keep a next hkeep => simp
  | pushReturn a m₁ next hpush u td =>
    rw [TaggedZStep.word_pushReturn]
    congr 1
    refine Eq.trans ((tripleRunEquivTripleDeriv 𝒞 m₁ next u).symm td).hcat.symm ?_
    congr 1
    apply List.ext_getElem
    · simp [← tripleRunEquivTripleDeriv_symm_visitedStates 𝒞 m₁ next u td]
    · intro k h1 h2
      simp only [List.getElem_ofFn]
      have hk1 : k < ((tripleRunEquivTripleDeriv 𝒞 m₁ next u).symm td).len + 1 := by
        simp only [List.length_ofFn] at h1; exact h1
      rw [taggedWordSeq_block d m k hst hk1]

private theorem tagged_seqCons_height {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n}
    {i : Fin n} {w : Cslib.ωSequence α} (d : TaggedInfDerivFrom 𝒞 i w) :
    seqCons 1 (fun t ↦ taggedHeightSeq d (t + 1)) = taggedHeightSeq d := by
  funext t
  cases t with
  | zero =>
    rw [seqCons_zero]
    have h0 := taggedHeightSeq_head d 0
    simpa [taggedBaseHeight] using h0.symm
  | succ t' => exact seqCons_succ _ _ t'

private theorem tagged_seqCons_state {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n}
    {i : Fin n} {w : Cslib.ωSequence α} (d : TaggedInfDerivFrom 𝒞 i w) :
    seqCons i (fun t ↦ flattenStateSeq d.states (fun m ↦ (d.steps m).tripleStates) (t + 1)) =
      flattenStateSeq d.states (fun m ↦ (d.steps m).tripleStates) := by
  funext t
  cases t with
  | zero =>
    rw [seqCons_zero]
    have h0 := flattenStateSeq_head d.states (fun m ↦ (d.steps m).tripleStates) 0
    simpa [d.states_zero] using h0.symm
  | succ t' => exact seqCons_succ _ _ t'

private noncomputable def taggedInfDerivFromToInfRun
    {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n} {i : Fin n} {w : Cslib.ωSequence α}
    (d : TaggedInfDerivFrom 𝒞 i w) : InfRun 𝒞 i w where
  c t := taggedHeightSeq d (t + 1)
  q t := flattenStateSeq d.states (fun m ↦ (d.steps m).tripleStates) (t + 1)
  u := taggedWordSeq d
  hstep t := by
    rw [tagged_seqCons_height d, tagged_seqCons_state d]
    set blen := fun m ↦ (d.steps m).tripleStates.length
    set p := locOfBlock blen t
    have hspec := locOfBlock_spec blen t
    have hteq : t = blockStartLen blen p.1 + p.2 := hspec.2
    cases hp2 : p.2 with
    | zero =>
      rw [hteq, hp2, Nat.add_zero, taggedHeightSeq_head, flattenStateSeq_head, taggedWordSeq_head]
      have hnxt := d.steps_next p.1
      have hb1 := one_le_taggedBaseHeight d p.1
      obtain ⟨b', hb'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : taggedBaseHeight d p.1 ≠ 0)
      cases hst : d.steps p.1 with
      | pushStay a next hpush =>
        have hlen0 : blen p.1 = 0 := by simp [blen, hst]
        have ht1 : blockStartLen blen p.1 + 1 = blockStartLen blen (p.1 + 1) := by
          rw [blockStartLen_succ]; omega
        rw [ht1, taggedHeightSeq_head, flattenStateSeq_head]
        have hbh : taggedBaseHeight d (p.1 + 1) = taggedBaseHeight d p.1 + 1 := by
          simp [taggedBaseHeight, hst]
        rw [hst, TaggedZStep.nextState_pushStay] at hnxt
        rw [hbh, hb', RocMatrix.toBlock_push, ← hnxt]
        exact hpush
      | keep a next hkeep =>
        have hlen0 : blen p.1 = 0 := by simp [blen, hst]
        have ht1 : blockStartLen blen p.1 + 1 = blockStartLen blen (p.1 + 1) := by
          rw [blockStartLen_succ]; omega
        rw [ht1, taggedHeightSeq_head, flattenStateSeq_head]
        have hbh : taggedBaseHeight d (p.1 + 1) = taggedBaseHeight d p.1 := by
          simp [taggedBaseHeight, hst]
        rw [hst, TaggedZStep.nextState_keep] at hnxt
        rw [hbh, hb', RocMatrix.toBlock_keep, ← hnxt]
        exact hkeep
      | pushReturn a m₁ next hpush u td =>
        set sub := (tripleRunEquivTripleDeriv 𝒞 m₁ next u).symm td
        have hpos : 0 < sub.len + 1 := Nat.zero_lt_succ _
        rw [taggedHeightSeq_block d p.1 0 hst hpos, pathVertex_zero]
        have hlen_gt : 0 < (d.steps p.1).tripleStates.length := by
          rw [hst, TaggedZStep.tripleStates_pushReturn,
            ← tripleRunEquivTripleDeriv_symm_visitedStates 𝒞 m₁ next u td,
            TripleRun.length_visitedStates]
          exact hpos
        rw [flattenStateSeq_block d.states (fun m ↦ (d.steps m).tripleStates) p.1 0 hlen_gt]
        have hst0 : (d.steps p.1).tripleStates[0]'hlen_gt = m₁ := by
          have hvis : (d.steps p.1).tripleStates = sub.visitedStates := by
            rw [hst, TaggedZStep.tripleStates_pushReturn]
            exact (tripleRunEquivTripleDeriv_symm_visitedStates 𝒞 m₁ next u td).symm
          have hget : ∀ (l₁ l₂ : List (Fin n)) (hl : l₁ = l₂) (h1 : 0 < l₁.length),
              l₁[0]'h1 = l₂[0]'(hl ▸ h1) := by rintro l₁ _ rfl _; rfl
          rw [hget _ _ hvis hlen_gt, TripleRun.getElem_visitedStates, pathVertex_zero]
        rw [hst0, hb', RocMatrix.toBlock_push]
        exact hpush
    | succ k =>
      have hk_len : k < (d.steps p.1).tripleStates.length := by
        have h1 : p.2 < 1 + blen p.1 := hspec.1
        rw [hp2] at h1; dsimp only [blen] at h1; omega
      cases hst : d.steps p.1 with
      | pushStay _ _ _ => simp [hst] at hk_len
      | keep _ _ _ => simp [hst] at hk_len
      | pushReturn a m₁ next hpush u td =>
        set sub := (tripleRunEquivTripleDeriv 𝒞 m₁ next u).symm td
        have hvis : (d.steps p.1).tripleStates = sub.visitedStates := by
          rw [hst, TaggedZStep.tripleStates_pushReturn]
          exact (tripleRunEquivTripleDeriv_symm_visitedStates 𝒞 m₁ next u td).symm
        have hk : k < sub.len + 1 := by
          rw [hvis, TripleRun.length_visitedStates] at hk_len; exact hk_len
        have hget : ∀ (k' : ℕ) (h1 : k' < (d.steps p.1).tripleStates.length),
            (d.steps p.1).tripleStates[k']'h1 = pathVertex m₁ next sub.states k' := by
          intro k' h1
          have haux : ∀ (l₁ l₂ : List (Fin n)) (hl : l₁ = l₂) (h : k' < l₁.length),
              l₁[k']'h = l₂[k']'(hl ▸ h) := by rintro l₁ _ rfl _; rfl
          rw [haux _ _ hvis h1, TripleRun.getElem_visitedStates]
        rw [hteq, hp2, taggedHeightSeq_block d p.1 k hst hk,
          flattenStateSeq_block _ _ p.1 k hk_len, hget k hk_len,
          taggedWordSeq_block d p.1 k hst hk]
        have hpos1 : 1 ≤ pathVertex 1 0 sub.heights k := by
          cases k with
          | zero => simp
          | succ k' =>
            rw [pathVertex_mid 1 0 sub.heights (by omega)]
            exact sub.height_pos ⟨k', by omega⟩
        by_cases hlt : k + 1 < sub.len + 1
        · have hk1_len : k + 1 < (d.steps p.1).tripleStates.length := by
            rw [hvis, TripleRun.length_visitedStates]; exact hlt
          rw [show blockStartLen blen p.1 + (k + 1) + 1 =
              blockStartLen blen p.1 + ((k + 1) + 1) by omega,
            taggedHeightSeq_block d p.1 (k + 1) hst hlt,
            flattenStateSeq_block _ _ p.1 (k + 1) hk1_len, hget (k + 1) hk1_len]
          rw [Nat.add_comm (taggedBaseHeight d p.1), Nat.add_comm (taggedBaseHeight d p.1),
            RocMatrix.toBlock_shift _ hpos1 (taggedBaseHeight d p.1)]
          exact sub.hstep ⟨k, hk⟩
        · have heq : k = sub.len := by omega
          have hlen_eq : blen p.1 = sub.len + 1 := by
            dsimp only [blen]; rw [hvis, TripleRun.length_visitedStates]
          have hnext_bl : blockStartLen blen p.1 + (k + 1) + 1 = blockStartLen blen (p.1 + 1) := by
            rw [blockStartLen_succ]; omega
          have hbh : taggedBaseHeight d (p.1 + 1) = taggedBaseHeight d p.1 := by
            simp [taggedBaseHeight, hst]
          have hst_next : d.states (p.1 + 1) = next := by
            have := d.steps_next p.1
            rw [hst, TaggedZStep.nextState_pushReturn] at this
            exact this.symm
          rw [hnext_bl, taggedHeightSeq_head, hbh, flattenStateSeq_head, hst_next]
          have h0 : pathVertex 1 0 sub.heights (k + 1) = 0 := by rw [heq, pathVertex_end]
          have hq : pathVertex m₁ next sub.states (k + 1) = next := by rw [heq, pathVertex_end]
          have hsub_step := sub.hstep ⟨k, hk⟩
          rw [h0, hq] at hsub_step
          have hshift := RocMatrix.toBlock_shift 𝒞.trans hpos1 (taggedBaseHeight d p.1) (j := 0)
          rw [Nat.zero_add, Nat.add_comm _ (taggedBaseHeight d p.1)] at hshift
          change (𝒞.trans.toBlock
              (taggedBaseHeight d p.1 + pathVertex 1 0 sub.heights k)
              (taggedBaseHeight d p.1) (pathVertex m₁ next sub.states k) next)
              (sub.words ⟨k, hk⟩) ≠ 0
          rw [hshift]
          exact hsub_step
  hq := by
    rw [← infOftenLt_seqCons_iff 𝒞.repeatedCount i, tagged_seqCons_state d]
    exact d.hbuchi
  hfac := (isOmegaFactorization_blockGroup_iff
    (fun m ↦ (d.steps m).tripleStates.length) (taggedWordSeq d) (fun m ↦ (d.steps m).word) w
    (taggedWordSeq_group d)).mpr d.hfac

private theorem taggedHeightSeq_ge_base {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n}
    {i : Fin n} {w : Cslib.ωSequence α} (d : TaggedInfDerivFrom 𝒞 i w)
    (m t : ℕ) (ht : blockStartLen (fun j ↦ (d.steps j).tripleStates.length) m ≤ t) :
    taggedBaseHeight d m ≤ taggedHeightSeq d t := by
  set blen := fun j ↦ (d.steps j).tripleStates.length
  set p := locOfBlock blen t
  have hspec := locOfBlock_spec blen t
  have hm_le : m ≤ p.1 := by
    by_contra hlt
    have h1 : blockStartLen blen (p.1 + 1) ≤ blockStartLen blen m :=
      (blockStartLen_strictMono blen).monotone (by omega)
    rw [blockStartLen_succ] at h1
    have h2 : p.2 < 1 + blen p.1 := hspec.1
    have h3 : t = blockStartLen blen p.1 + p.2 := hspec.2
    omega
  have hbase_le : taggedBaseHeight d m ≤ taggedBaseHeight d p.1 := taggedBaseHeight_mono d hm_le
  unfold taggedHeightSeq
  dsimp only [blen, p] at hspec hbase_le ⊢
  split_ifs
  · exact hbase_le
  · cases d.steps (locOfBlock (fun j ↦ (d.steps j).tripleStates.length) t).1 <;> dsimp only <;>
      omega

private theorem infRunCursor_toInfRun {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n}
    {i : Fin n} {w : Cslib.ωSequence α} (d : TaggedInfDerivFrom 𝒞 i w) (m : ℕ) :
    infRunCursor (taggedInfDerivFromToInfRun d) m =
      (blockStartLen (fun j ↦ (d.steps j).tripleStates.length) m, taggedBaseHeight d m) := by
  classical
  set blen := fun j ↦ (d.steps j).tripleStates.length
  induction m with
  | zero => simp [infRunCursor, taggedBaseHeight]
  | succ m ih =>
    dsimp only [infRunCursor]
    rw [ih]
    cases hst : d.steps m with
    | keep a next hkeep =>
      have hlen0 : blen m = 0 := by simp [blen, hst]
      have ht1 : blockStartLen blen m + 1 = blockStartLen blen (m + 1) := by
        rw [blockStartLen_succ]; omega
      have hbh : taggedBaseHeight d (m + 1) = taggedBaseHeight d m := by
        simp [taggedBaseHeight, hst]
      have hcond : (taggedInfDerivFromToInfRun d).c (blockStartLen blen m) =
          taggedBaseHeight d m := by
        dsimp only [taggedInfDerivFromToInfRun]; rw [ht1, taggedHeightSeq_head, hbh]
      dsimp only
      split_ifs
      exact Prod.ext ht1 hbh.symm
    | pushStay a next hpush =>
      have hlen0 : blen m = 0 := by simp [blen, hst]
      have ht1 : blockStartLen blen m + 1 = blockStartLen blen (m + 1) := by
        rw [blockStartLen_succ]; omega
      have hbh : taggedBaseHeight d (m + 1) = taggedBaseHeight d m + 1 := by
        simp [taggedBaseHeight, hst]
      have hnot1 : ¬ (taggedInfDerivFromToInfRun d).c (blockStartLen blen m) =
          taggedBaseHeight d m := by
        dsimp only [taggedInfDerivFromToInfRun]; rw [ht1, taggedHeightSeq_head, hbh]; omega
      have hnot2 : ¬ ∃ d' : ℕ,
          (taggedInfDerivFromToInfRun d).c (blockStartLen blen m + 1 + d') =
            taggedBaseHeight d m := by
        rintro ⟨d', hd'⟩
        dsimp only [taggedInfDerivFromToInfRun] at hd'
        have hge := taggedHeightSeq_ge_base d (m + 1) (blockStartLen blen m + 1 + d' + 1)
          (by rw [← ht1]; omega)
        rw [hbh, hd'] at hge; omega
      dsimp only
      split_ifs
      exact Prod.ext ht1 hbh.symm
    | pushReturn a m₁ next hpush u td =>
      set sub := (tripleRunEquivTripleDeriv 𝒞 m₁ next u).symm td
      have hlen : blen m = sub.len + 1 := by
        simp [blen, hst, ← tripleRunEquivTripleDeriv_symm_visitedStates 𝒞 m₁ next u td, sub]
      have hbh : taggedBaseHeight d (m + 1) = taggedBaseHeight d m := by
        simp [taggedBaseHeight, hst]
      have hnot1 : ¬ (taggedInfDerivFromToInfRun d).c (blockStartLen blen m) =
          taggedBaseHeight d m := by
        dsimp only [taggedInfDerivFromToInfRun]
        rw [taggedHeightSeq_block d m 0 hst (Nat.zero_lt_succ _), pathVertex_zero]; omega
      dsimp only
      split_ifs with hret'
      · have hfind : Nat.find hret' = sub.len := by
          apply le_antisymm
          · refine Nat.find_min' hret' ?_
            dsimp only [taggedInfDerivFromToInfRun]
            have hbl : blockStartLen blen m + 1 + sub.len + 1 = blockStartLen blen (m + 1) := by
              rw [blockStartLen_succ]; omega
            rw [hbl, taggedHeightSeq_head, hbh]
          · by_contra hlt
            set d₀ := Nat.find hret'
            have hsp : (taggedInfDerivFromToInfRun d).c (blockStartLen blen m + 1 + d₀) =
                taggedBaseHeight d m := Nat.find_spec hret'
            dsimp only [taggedInfDerivFromToInfRun] at hsp
            have hlt' : d₀ + 1 <
                ((tripleRunEquivTripleDeriv 𝒞 m₁ next u).symm td).len + 1 := by
              dsimp only [sub] at hlt; omega
            have hlt'' : d₀ < sub.len := by omega
            rw [show blockStartLen blen m + 1 + d₀ + 1 =
                blockStartLen blen m + ((d₀ + 1) + 1) by omega,
              taggedHeightSeq_block d m (d₀ + 1) hst hlt',
              pathVertex_mid 1 0 sub.heights hlt''] at hsp
            have hpos := sub.height_pos ⟨d₀, hlt''⟩
            omega
        apply Prod.ext
        · dsimp only; rw [hfind, blockStartLen_succ]; omega
        · exact hbh.symm
      · exfalso
        apply hret'
        refine ⟨sub.len, ?_⟩
        dsimp only [taggedInfDerivFromToInfRun]
        have hbl : blockStartLen blen m + 1 + sub.len + 1 = blockStartLen blen (m + 1) := by
          rw [blockStartLen_succ]; omega
        rw [hbl, taggedHeightSeq_head, hbh]

private theorem taggedInfDerivFrom_ext {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n}
    {i : Fin n} {w : Cslib.ωSequence α} {d₁ d₂ : TaggedInfDerivFrom 𝒞 i w}
    (hst : d₁.states = d₂.states)
    (hsteps : ∀ m, HEq (d₁.steps m) (d₂.steps m)) : d₁ = d₂ := by
  rcases d₁ with ⟨st₁, st0₁, steps₁, next₁, fac₁, b₁⟩
  rcases d₂ with ⟨st₂, st0₂, steps₂, next₂, fac₂, b₂⟩
  dsimp only at hst hsteps
  subst hst
  have hs : steps₁ = steps₂ := funext (fun m ↦ eq_of_heq (hsteps m))
  subst hs; rfl

private theorem infRun_ext {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n}
    {i : Fin n} {w : Cslib.ωSequence α} {r₁ r₂ : InfRun 𝒞 i w}
    (hc : r₁.c = r₂.c) (hq : r₁.q = r₂.q) (hu : r₁.u = r₂.u) : r₁ = r₂ := by
  rcases r₁ with ⟨c₁, q₁, u₁, _, _, _⟩
  rcases r₂ with ⟨c₂, q₂, u₂, _, _, _⟩
  dsimp only at hc hq hu
  subst hc; subst hq; subst hu; rfl

private theorem toTagged_toInfRun {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n}
    {i : Fin n} {w : Cslib.ωSequence α} (d : TaggedInfDerivFrom 𝒞 i w) :
    infRunToTaggedInfDerivFrom (taggedInfDerivFromToInfRun d) = d := by
  classical
  have hst : (infRunToTaggedInfDerivFrom (taggedInfDerivFromToInfRun d)).states = d.states := by
    funext m
    dsimp only [infRunToTaggedInfDerivFrom]
    rw [infRunCursor_toInfRun d m]
    dsimp only [taggedInfDerivFromToInfRun]
    rw [tagged_seqCons_state d, flattenStateSeq_head]
  refine taggedInfDerivFrom_ext hst (fun m ↦ ?_)
  set r := taggedInfDerivFromToInfRun d
  have hcur := infRunCursor_toInfRun d m
  have hst_m : seqCons i r.q (infRunCursor r m).1 = d.states m := by
    rw [hcur]
    dsimp only [r, taggedInfDerivFromToInfRun]
    rw [tagged_seqCons_state d, flattenStateSeq_head]
  have hstep_eq : ∀ (j : Fin n) (hj : j = d.states m)
      (s₁ : TaggedZStep 𝒞 j) (s₂ : TaggedZStep 𝒞 (d.states m)),
      (hj ▸ s₁ = s₂) → HEq s₁ s₂ := by
    rintro j rfl s₁ s₂ h; exact heq_of_eq h
  refine hstep_eq _ hst_m _ _ ?_
  dsimp only [infRunToTaggedInfDerivFrom, infRunStep]
  have hcur1 : (infRunCursor r m).1 =
      blockStartLen (fun j ↦ (d.steps j).tripleStates.length) m := by rw [hcur]
  have hcur2 : (infRunCursor r m).2 = taggedBaseHeight d m := by rw [hcur]
  cases hdm : d.steps m with
  | keep a next hkeep =>
    have hlen0 : (d.steps m).tripleStates.length = 0 := by simp [hdm]
    have ht1 : blockStartLen (fun j ↦ (d.steps j).tripleStates.length) m + 1 =
        blockStartLen (fun j ↦ (d.steps j).tripleStates.length) (m + 1) := by
      rw [blockStartLen_succ]; omega
    have hbh : taggedBaseHeight d (m + 1) = taggedBaseHeight d m := by
      simp [taggedBaseHeight, hdm]
    have hcond : r.c (infRunCursor r m).1 = (infRunCursor r m).2 := by
      rw [hcur1, hcur2]; dsimp only [r, taggedInfDerivFromToInfRun]
      rw [ht1, taggedHeightSeq_head, hbh]
    rw [dite_eq_left_of_eq_true (eq_true hcond)]
    have hwa : r.u (infRunCursor r m).1 = a := by
      rw [hcur1]; dsimp only [r, taggedInfDerivFromToInfRun]
      rw [taggedWordSeq_head, hdm]
    have hqn : r.q (infRunCursor r m).1 = next := by
      rw [hcur1]; dsimp only [r, taggedInfDerivFromToInfRun]
      rw [ht1, flattenStateSeq_head]
      have := d.steps_next m; rw [hdm, TaggedZStep.nextState_keep] at this; exact this.symm
    have haux : ∀ (j : Fin n) (hj : j = d.states m) (a' : List α) (nx' : Fin n)
        (hk' : 𝒞.trans.keepC j nx' a' ≠ 0), a' = a → nx' = next →
        (hj ▸ TaggedZStep.keep a' nx' hk' : TaggedZStep 𝒞 (d.states m)) =
          TaggedZStep.keep a next hkeep := by
      rintro j rfl a' nx' hk' rfl rfl; rfl
    exact haux _ hst_m _ _ _ hwa hqn
  | pushStay a next hpush =>
    have hlen0 : (d.steps m).tripleStates.length = 0 := by simp [hdm]
    have ht1 : blockStartLen (fun j ↦ (d.steps j).tripleStates.length) m + 1 =
        blockStartLen (fun j ↦ (d.steps j).tripleStates.length) (m + 1) := by
      rw [blockStartLen_succ]; omega
    have hbh : taggedBaseHeight d (m + 1) = taggedBaseHeight d m + 1 := by
      simp [taggedBaseHeight, hdm]
    have hnot1 : ¬ r.c (infRunCursor r m).1 = (infRunCursor r m).2 := by
      rw [hcur1, hcur2]; dsimp only [r, taggedInfDerivFromToInfRun]
      rw [ht1, taggedHeightSeq_head, hbh]; omega
    have hnot2 : ¬ ∃ d' : ℕ, r.c ((infRunCursor r m).1 + 1 + d') = (infRunCursor r m).2 := by
      rw [hcur1, hcur2]; dsimp only [r, taggedInfDerivFromToInfRun]
      rintro ⟨d', hd'⟩
      have hge := taggedHeightSeq_ge_base d (m + 1)
        (blockStartLen (fun j ↦ (d.steps j).tripleStates.length) m + 1 + d' + 1)
        (by rw [← ht1]; omega)
      rw [hbh, hd'] at hge; omega
    rw [dite_eq_right_of_eq_false (eq_false hnot1), dite_eq_right_of_eq_false (eq_false hnot2)]
    have hwa : r.u (infRunCursor r m).1 = a := by
      rw [hcur1]; dsimp only [r, taggedInfDerivFromToInfRun]
      rw [taggedWordSeq_head, hdm]
    have hqn : r.q (infRunCursor r m).1 = next := by
      rw [hcur1]; dsimp only [r, taggedInfDerivFromToInfRun]
      rw [ht1, flattenStateSeq_head]
      have := d.steps_next m; rw [hdm, TaggedZStep.nextState_pushStay] at this; exact this.symm
    have haux : ∀ (j : Fin n) (hj : j = d.states m) (a' : List α) (nx' : Fin n)
        (hp' : 𝒞.trans.pushA j nx' a' ≠ 0), a' = a → nx' = next →
        (hj ▸ TaggedZStep.pushStay a' nx' hp' : TaggedZStep 𝒞 (d.states m)) =
          TaggedZStep.pushStay a next hpush := by
      rintro j rfl a' nx' hp' rfl rfl; rfl
    exact haux _ hst_m _ _ _ hwa hqn
  | pushReturn a m₁ next hpush u td =>
    set sub := (tripleRunEquivTripleDeriv 𝒞 m₁ next u).symm td
    have hlen : (d.steps m).tripleStates.length = sub.len + 1 := by
      simp [hdm, ← tripleRunEquivTripleDeriv_symm_visitedStates 𝒞 m₁ next u td, sub]
    have hbh : taggedBaseHeight d (m + 1) = taggedBaseHeight d m := by
      simp [taggedBaseHeight, hdm]
    have hnot1 : ¬ r.c (infRunCursor r m).1 = (infRunCursor r m).2 := by
      rw [hcur1, hcur2]; dsimp only [r, taggedInfDerivFromToInfRun]
      rw [taggedHeightSeq_block d m 0 hdm (Nat.zero_lt_succ _), pathVertex_zero]; omega
    have hret : ∃ d' : ℕ, r.c ((infRunCursor r m).1 + 1 + d') = (infRunCursor r m).2 := by
      rw [hcur1, hcur2]; dsimp only [r, taggedInfDerivFromToInfRun]
      refine ⟨sub.len, ?_⟩
      have hbl : blockStartLen (fun j ↦ (d.steps j).tripleStates.length) m + 1 + sub.len + 1 =
          blockStartLen (fun j ↦ (d.steps j).tripleStates.length) (m + 1) := by
        rw [blockStartLen_succ]; omega
      rw [hbl, taggedHeightSeq_head, hbh]
    rw [dite_eq_right_of_eq_false (eq_false hnot1), dite_eq_left_of_eq_true (eq_true hret)]
    have hfind : Nat.find hret = sub.len := by
      apply le_antisymm
      · refine Nat.find_min' hret ?_
        rw [hcur1, hcur2]; dsimp only [r, taggedInfDerivFromToInfRun]
        have hbl : blockStartLen (fun j ↦ (d.steps j).tripleStates.length) m + 1 + sub.len + 1 =
            blockStartLen (fun j ↦ (d.steps j).tripleStates.length) (m + 1) := by
          rw [blockStartLen_succ]; omega
        rw [hbl, taggedHeightSeq_head, hbh]
      · by_contra hlt
        set d₀ := Nat.find hret
        have hsp : r.c ((infRunCursor r m).1 + 1 + d₀) = (infRunCursor r m).2 := Nat.find_spec hret
        rw [hcur1, hcur2] at hsp
        dsimp only [r, taggedInfDerivFromToInfRun] at hsp
        have hlt' : d₀ + 1 < ((tripleRunEquivTripleDeriv 𝒞 m₁ next u).symm td).len + 1 := by
          dsimp only [sub] at hlt; omega
        have hlt'' : d₀ < sub.len := by omega
        rw [show blockStartLen (fun j ↦ (d.steps j).tripleStates.length) m + 1 + d₀ + 1 =
            blockStartLen (fun j ↦ (d.steps j).tripleStates.length) m + ((d₀ + 1) + 1) by omega,
          taggedHeightSeq_block d m (d₀ + 1) hdm hlt',
          pathVertex_mid 1 0 sub.heights hlt''] at hsp
        have hpos := sub.height_pos ⟨d₀, hlt''⟩
        omega
    have hwa : r.u (infRunCursor r m).1 = a := by
      rw [hcur1]; dsimp only [r, taggedInfDerivFromToInfRun]
      rw [taggedWordSeq_head, hdm]
    have hqm1 : r.q (infRunCursor r m).1 = m₁ := by
      rw [hcur1]; dsimp only [r, taggedInfDerivFromToInfRun]
      have h0 : 0 < (d.steps m).tripleStates.length := by omega
      rw [flattenStateSeq_block _ _ m 0 h0]
      have hvis : (d.steps m).tripleStates = sub.visitedStates := by
        rw [hdm, TaggedZStep.tripleStates_pushReturn]
        exact (tripleRunEquivTripleDeriv_symm_visitedStates 𝒞 m₁ next u td).symm
      have haux : ∀ (l₁ l₂ : List (Fin n)) (hl : l₁ = l₂) (h : 0 < l₁.length),
          l₁[0]'h = l₂[0]'(hl ▸ h) := by rintro l₁ _ rfl _; rfl
      rw [haux _ _ hvis h0, TripleRun.getElem_visitedStates, pathVertex_zero]
    have hqnx : r.q ((infRunCursor r m).1 + 1 + Nat.find hret) = next := by
      set d₀ := Nat.find hret
      rw [hcur1, hfind]; dsimp only [r, taggedInfDerivFromToInfRun]
      have hbl : blockStartLen (fun j ↦ (d.steps j).tripleStates.length) m + 1 + sub.len + 1 =
          blockStartLen (fun j ↦ (d.steps j).tripleStates.length) (m + 1) := by
        rw [blockStartLen_succ]; omega
      rw [hbl, flattenStateSeq_head]
      have := d.steps_next m; rw [hdm, TaggedZStep.nextState_pushReturn] at this; exact this.symm
    have hu_eq : (List.ofFn (fun j : Fin (Nat.find hret + 1) ↦
        r.u ((infRunCursor r m).1 + 1 + j.1))).flatten = u := by
      rw [← sub.hcat]
      congr 1
      apply List.ext_getElem
      · simp [hfind]
      · intro k h1 h2
        simp only [List.getElem_ofFn, Fin.val_cast, hcur1]
        dsimp only [r, taggedInfDerivFromToInfRun]
        have hk2 : k < ((tripleRunEquivTripleDeriv 𝒞 m₁ next u).symm td).len + 1 := by
          simp only [List.length_ofFn] at h2; exact h2
        rw [show blockStartLen (fun j ↦ (d.steps j).tripleStates.length) m + 1 + k =
            blockStartLen (fun j ↦ (d.steps j).tripleStates.length) m + (k + 1) by omega,
          taggedWordSeq_block d m k hdm hk2]
    have haux : ∀ (j : Fin n) (hj : j = d.states m) (a' : List α) (m₁' nx' : Fin n)
        (hp' : 𝒞.trans.pushA j m₁' a' ≠ 0) (u' : List α) (sub' : TripleRun 𝒞 m₁' nx' u'),
        a = a' → m₁ = m₁' → next = nx' → u = u' →
        (hl : sub'.len = sub.len) →
        (∀ t : Fin sub'.len, sub'.heights t = sub.heights ⟨t.1, hl ▸ t.2⟩) →
        (∀ t : Fin sub'.len, sub'.states t = sub.states ⟨t.1, hl ▸ t.2⟩) →
        (∀ t : Fin (sub'.len + 1), sub'.words t = sub.words ⟨t.1, by omega⟩) →
        (hj ▸ TaggedZStep.pushReturn a' m₁' nx' hp' u'
            (tripleRunEquivTripleDeriv 𝒞 m₁' nx' u' sub') : TaggedZStep 𝒞 (d.states m)) =
          TaggedZStep.pushReturn a m₁ next hpush u td := by
      rintro j rfl a' m₁' nx' hp' u' sub' rfl rfl rfl rfl hl hh hs hwd
      have hsub : sub' = sub := TripleRun.eq_of_data hl hh hs hwd
      subst hsub
      exact congrArg (TaggedZStep.pushReturn a m₁ next hpush u)
        ((tripleRunEquivTripleDeriv 𝒞 m₁ next u).apply_symm_apply td)
    refine haux _ hst_m _ _ _ _ _ _ hwa.symm hqm1.symm hqnx.symm hu_eq.symm hfind ?_ ?_ ?_
    · rintro ⟨tv, htv⟩
      have htv_sub : tv < sub.len := hfind ▸ htv
      have htv_sub' : tv + 1 < ((tripleRunEquivTripleDeriv 𝒞 m₁ next u).symm td).len + 1 := by
        dsimp only [sub] at htv_sub; omega
      dsimp only [infRunSubRun]
      conv_lhs => rw [hcur1, hcur2]
      dsimp only [r, taggedInfDerivFromToInfRun]
      rw [show blockStartLen (fun j ↦ (d.steps j).tripleStates.length) m + 1 + tv + 1 =
          blockStartLen (fun j ↦ (d.steps j).tripleStates.length) m + ((tv + 1) + 1) by omega,
        taggedHeightSeq_block d m (tv + 1) hdm htv_sub',
        pathVertex_mid 1 0 sub.heights htv_sub]
      omega
    · rintro ⟨tv, htv⟩
      have htv_sub : tv < sub.len := hfind ▸ htv
      dsimp only [infRunSubRun]
      have ht_len : tv + 1 < (d.steps m).tripleStates.length := by omega
      conv_lhs => rw [hcur1]
      dsimp only [r, taggedInfDerivFromToInfRun]
      rw [show blockStartLen (fun j ↦ (d.steps j).tripleStates.length) m + 1 + tv + 1 =
          blockStartLen (fun j ↦ (d.steps j).tripleStates.length) m + ((tv + 1) + 1) by omega,
        flattenStateSeq_block _ _ m (tv + 1) ht_len]
      have hvis : (d.steps m).tripleStates = sub.visitedStates := by
        rw [hdm, TaggedZStep.tripleStates_pushReturn]
        exact (tripleRunEquivTripleDeriv_symm_visitedStates 𝒞 m₁ next u td).symm
      have hget : ∀ (l₁ l₂ : List (Fin n)) (hl : l₁ = l₂) (h : tv + 1 < l₁.length),
          l₁[tv + 1]'h = l₂[tv + 1]'(hl ▸ h) := by rintro l₁ _ rfl _; rfl
      rw [hget _ _ hvis ht_len, TripleRun.getElem_visitedStates,
        pathVertex_mid m₁ next sub.states htv_sub]
    · rintro ⟨tv, htv⟩
      have htv_sub : tv < ((tripleRunEquivTripleDeriv 𝒞 m₁ next u).symm td).len + 1 := by
        have : tv < sub.len + 1 := by
          dsimp only [infRunSubRun] at htv; rw [hfind] at htv; exact htv
        exact this
      dsimp only [infRunSubRun]
      conv_lhs => rw [hcur1]
      dsimp only [r, taggedInfDerivFromToInfRun]
      rw [show blockStartLen (fun j ↦ (d.steps j).tripleStates.length) m + 1 + tv =
          blockStartLen (fun j ↦ (d.steps j).tripleStates.length) m + (tv + 1) by omega,
        taggedWordSeq_block d m tv hdm htv_sub]

private theorem taggedBaseHeight_toTagged {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n}
    {i : Fin n} {w : Cslib.ωSequence α} (r : InfRun 𝒞 i w) (m : ℕ) :
    taggedBaseHeight (infRunToTaggedInfDerivFrom r) m = (infRunCursor r m).2 := by
  classical
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [taggedBaseHeight, ih]
    dsimp only [infRunToTaggedInfDerivFrom, infRunStep, infRunCursor]
    split_ifs with hkeep hret <;> rfl

private theorem toInfRun_toTagged {𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n}
    {i : Fin n} {w : Cslib.ωSequence α} (r : InfRun 𝒞 i w) :
    taggedInfDerivFromToInfRun (infRunToTaggedInfDerivFrom r) = r := by
  classical
  set d := infRunToTaggedInfDerivFrom r
  set blen := fun m ↦ (d.steps m).tripleStates.length
  have hcur_fst : ∀ m, blockStartLen blen m = (infRunCursor r m).1 :=
    fun m ↦ (infRunCursor_fst_eq_blockStartLen r m).symm
  have hcur_snd : ∀ m, taggedBaseHeight d m = (infRunCursor r m).2 :=
    taggedBaseHeight_toTagged r
  have hh_eq : taggedHeightSeq d = seqCons 1 r.c := by
    funext t
    set p := locOfBlock blen t
    have hspec := locOfBlock_spec blen t
    cases hp2 : p.2 with
    | zero =>
      rw [hspec.2, hp2, Nat.add_zero, taggedHeightSeq_head, hcur_snd p.1, hcur_fst p.1]
      exact (infRunCursor_spec r p.1).2.1.symm
    | succ k =>
      have hk_len : k < blen p.1 := by
        have h1 : p.2 < 1 + blen p.1 := hspec.1
        rw [hp2] at h1; omega
      have hsp := infRunCursor_spec r p.1
      rw [hspec.2, hp2]
      dsimp only [blen, d, infRunToTaggedInfDerivFrom, infRunStep] at hk_len
      split_ifs at hk_len with hkeep hret
      · simp at hk_len
      · set dd := Nat.find hret
        let sub := infRunSubRun r (infRunCursor r p.1).1 (infRunCursor r p.1).2 dd
          (infRunStep_push_height r p.1 hkeep) (Nat.find_spec hret) (fun j hj ↦ by
            have hne : r.c ((infRunCursor r p.1).1 + 1 + j) ≠ (infRunCursor r p.1).2 :=
              Nat.find_min hret hj
            have hge := hsp.2.2 ((infRunCursor r p.1).1 + 1 + j + 1) (by omega)
            rw [seqCons_succ] at hge; omega)
        have hst_eq : d.steps p.1 = TaggedZStep.pushReturn (r.u (infRunCursor r p.1).1)
            (r.q (infRunCursor r p.1).1) (r.q ((infRunCursor r p.1).1 + 1 + dd))
            (infRunStep_push_nz r p.1 hkeep) _ (tripleRunEquivTripleDeriv 𝒞 _ _ _ sub) := by
          dsimp only [d, infRunToTaggedInfDerivFrom, infRunStep]
          rw [dite_eq_right_of_eq_false (eq_false hkeep), dite_eq_left_of_eq_true (eq_true hret)]
        have hk : k < dd + 1 := by
          rw [TaggedZStep.tripleStates_pushReturn, tripleRunEquivTripleDeriv_visitedStates,
            TripleRun.length_visitedStates] at hk_len
          exact hk_len
        have hinv : (tripleRunEquivTripleDeriv 𝒞 _ _ _).symm
            (tripleRunEquivTripleDeriv 𝒞 _ _ _ sub) = sub :=
          (tripleRunEquivTripleDeriv 𝒞 _ _ _).symm_apply_apply sub
        have hk' : k < ((tripleRunEquivTripleDeriv 𝒞 _ _ _).symm
            (tripleRunEquivTripleDeriv 𝒞 _ _ _ sub)).len + 1 := by
          rw [hinv]; exact hk
        rw [taggedHeightSeq_block d p.1 k hst_eq hk', hinv, hcur_snd p.1, hcur_fst p.1]
        dsimp only [sub, infRunSubRun]
        cases k with
        | zero =>
          rw [pathVertex_zero, seqCons_succ]
          have hph := infRunStep_push_height r p.1 hkeep
          omega
        | succ k' =>
          have hk'lt : k' < dd := by omega
          rw [pathVertex_mid 1 0 _ hk'lt,
            show (infRunCursor r p.1).1 + (k' + 1 + 1) =
              ((infRunCursor r p.1).1 + 1 + k') + 1 by omega, seqCons_succ]
          have hne : r.c ((infRunCursor r p.1).1 + 1 + k') ≠ (infRunCursor r p.1).2 :=
            Nat.find_min hret hk'lt
          have hge := hsp.2.2 ((infRunCursor r p.1).1 + 1 + k' + 1) (by omega)
          rw [seqCons_succ] at hge
          dsimp only; omega
      · simp at hk_len
  have hu_eq : taggedWordSeq d = r.u := by
    funext t
    set p := locOfBlock blen t
    have hspec := locOfBlock_spec blen t
    cases hp2 : p.2 with
    | zero =>
      rw [hspec.2, hp2, Nat.add_zero, taggedWordSeq_head, hcur_fst p.1]
      dsimp only [d, infRunToTaggedInfDerivFrom, infRunStep]
      split_ifs <;> rfl
    | succ k =>
      have hk_len : k < blen p.1 := by
        have h1 : p.2 < 1 + blen p.1 := hspec.1
        rw [hp2] at h1; omega
      have hsp := infRunCursor_spec r p.1
      rw [hspec.2, hp2]
      dsimp only [blen, d, infRunToTaggedInfDerivFrom, infRunStep] at hk_len
      split_ifs at hk_len with hkeep hret
      · simp at hk_len
      · set dd := Nat.find hret
        let sub := infRunSubRun r (infRunCursor r p.1).1 (infRunCursor r p.1).2 dd
          (infRunStep_push_height r p.1 hkeep) (Nat.find_spec hret) (fun j hj ↦ by
            have hne : r.c ((infRunCursor r p.1).1 + 1 + j) ≠ (infRunCursor r p.1).2 :=
              Nat.find_min hret hj
            have hge := hsp.2.2 ((infRunCursor r p.1).1 + 1 + j + 1) (by omega)
            rw [seqCons_succ] at hge; omega)
        have hst_eq : d.steps p.1 = TaggedZStep.pushReturn (r.u (infRunCursor r p.1).1)
            (r.q (infRunCursor r p.1).1) (r.q ((infRunCursor r p.1).1 + 1 + dd))
            (infRunStep_push_nz r p.1 hkeep) _ (tripleRunEquivTripleDeriv 𝒞 _ _ _ sub) := by
          dsimp only [d, infRunToTaggedInfDerivFrom, infRunStep]
          rw [dite_eq_right_of_eq_false (eq_false hkeep), dite_eq_left_of_eq_true (eq_true hret)]
        have hk : k < dd + 1 := by
          rw [TaggedZStep.tripleStates_pushReturn, tripleRunEquivTripleDeriv_visitedStates,
            TripleRun.length_visitedStates] at hk_len
          exact hk_len
        have hinv : (tripleRunEquivTripleDeriv 𝒞 _ _ _).symm
            (tripleRunEquivTripleDeriv 𝒞 _ _ _ sub) = sub :=
          (tripleRunEquivTripleDeriv 𝒞 _ _ _).symm_apply_apply sub
        have hk' : k < ((tripleRunEquivTripleDeriv 𝒞 _ _ _).symm
            (tripleRunEquivTripleDeriv 𝒞 _ _ _ sub)).len + 1 := by
          rw [hinv]; exact hk
        rw [taggedWordSeq_block d p.1 k hst_eq hk', hcur_fst p.1]
        have hwd : ∀ (r' : TripleRun 𝒞 _ _ _) (hr' : r' = sub) (h : k < r'.len + 1),
            r'.words ⟨k, h⟩ = r.u ((infRunCursor r p.1).1 + (k + 1)) := by
          intro r' hr' h
          subst hr'; dsimp only [sub, infRunSubRun]; congr 1; omega
        exact hwd _ hinv hk'
      · simp at hk_len
  refine infRun_ext ?_ ?_ hu_eq
  · funext t; dsimp only [taggedInfDerivFromToInfRun]
    rw [hh_eq, seqCons_succ]
  · funext t; dsimp only [taggedInfDerivFromToInfRun, d, infRunToTaggedInfDerivFrom]
    rw [infRun_flattenStateSeq_eq r, seqCons_succ]

/-- Exact bijection between infinite accepting runs `InfRun 𝒞 i w` and tagged infinite leftmost
derivations `TaggedInfDerivFrom 𝒞 i w` starting from `[i, p]`. -/
noncomputable def infRunEquivTaggedInfDerivFrom
    (𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n) (i : Fin n) (w : Cslib.ωSequence α) :
    InfRun 𝒞 i w ≃ TaggedInfDerivFrom 𝒞 i w where
  toFun := infRunToTaggedInfDerivFrom
  invFun := taggedInfDerivFromToInfRun
  left_inv := toInfRun_toTagged
  right_inv := toTagged_toInfRun

/-! ### Exact bijection `InfComputation 𝒞 w ≃ TaggedInfLeftmostDeriv 𝒞 w` -/

private theorem isOmegaFactorization_seqCons_iff (a₀ : List α) (u : ℕ → List α)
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
    · have h0 := h2 0
      simpa [seqCons_zero, Cslib.ωSequence.extract_eq_take] using h0
    · rcases h1 (a₀.length + N) with ⟨m, hm⟩
      cases m with
      | zero =>
        have hN : N = 0 := by simp at hm; omega
        subst hN; exact ⟨0, Nat.zero_le _⟩
      | succ m' =>
        rw [hcum m'] at hm
        exact ⟨m', by omega⟩
    · rw [Cslib.ωSequence.extract_drop, ← hcum m, ← hcum (m + 1)]
      simpa [seqCons_succ] using h2 (m + 1)
  · rintro ⟨htake, h1, h2⟩
    refine ⟨fun N ↦ ?_, fun m ↦ ?_⟩
    · rcases h1 N with ⟨m, hm⟩
      exact ⟨m + 1, by rw [hcum m]; omega⟩
    · cases m with
      | zero => simpa [seqCons_zero, Cslib.ωSequence.extract_eq_take] using htake
      | succ m' =>
        rw [hcum m', hcum (m' + 1), ← Cslib.ωSequence.extract_drop, seqCons_succ]
        exact h2 m'

/-- Exact bijection between accepting infinite computations `InfComputation 𝒞 w` and tagged
infinite leftmost derivations `TaggedInfLeftmostDeriv 𝒞 w` (`main.tex:1005-1024, 1138-1149`). -/
noncomputable def infComputationEquivTaggedInfDeriv
    (𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) S' n) (w : Cslib.ωSequence α) :
    InfComputation 𝒞 w ≃ TaggedInfLeftmostDeriv 𝒞 w where
  toFun comp :=
    have hfac' := (isOmegaFactorization_seqCons_iff comp.initWord comp.u w).mp comp.hfac
    let run : InfRun 𝒞 comp.initState (w.drop comp.initWord.length) :=
      ⟨comp.c, comp.q, comp.u, comp.hstep, comp.hq, hfac'.2⟩
    let td := infRunEquivTaggedInfDerivFrom 𝒞 comp.initState (w.drop comp.initWord.length) run
    ⟨comp.initState, comp.initWord, comp.hinit, td.states, td.states_zero, td.steps,
      td.steps_next,
      (isOmegaFactorization_seqCons_iff comp.initWord _ w).mpr ⟨hfac'.1, td.hfac⟩, td.hbuchi⟩
  invFun d :=
    have hfac' := (isOmegaFactorization_seqCons_iff d.initWord _ w).mp d.hfac
    let td : TaggedInfDerivFrom 𝒞 d.initState (w.drop d.initWord.length) :=
      ⟨d.states, d.states_zero, d.steps, d.steps_next, hfac'.2, d.hbuchi⟩
    let run := (infRunEquivTaggedInfDerivFrom 𝒞 d.initState (w.drop d.initWord.length)).symm td
    ⟨d.initState, d.initWord, d.hinit, run.c, run.q, run.u, run.hstep, run.hq,
      (isOmegaFactorization_seqCons_iff d.initWord run.u w).mpr ⟨hfac'.1, run.hfac⟩⟩
  left_inv comp := by
    cases comp with
    | mk i₀ a₀ hinit c q u hstep hq hfac =>
      dsimp only
      have hfac' := (isOmegaFactorization_seqCons_iff a₀ u w).mp hfac
      have hinv := (infRunEquivTaggedInfDerivFrom 𝒞 i₀ (w.drop a₀.length)).symm_apply_apply
        ⟨c, q, u, hstep, hq, hfac'.2⟩
      have hc : ((infRunEquivTaggedInfDerivFrom 𝒞 i₀ (w.drop a₀.length)).symm
          (infRunEquivTaggedInfDerivFrom 𝒞 i₀ (w.drop a₀.length)
            ⟨c, q, u, hstep, hq, hfac'.2⟩)).c = c := congrArg InfRun.c hinv
      have hq' : ((infRunEquivTaggedInfDerivFrom 𝒞 i₀ (w.drop a₀.length)).symm
          (infRunEquivTaggedInfDerivFrom 𝒞 i₀ (w.drop a₀.length)
            ⟨c, q, u, hstep, hq, hfac'.2⟩)).q = q := congrArg InfRun.q hinv
      have hu : ((infRunEquivTaggedInfDerivFrom 𝒞 i₀ (w.drop a₀.length)).symm
          (infRunEquivTaggedInfDerivFrom 𝒞 i₀ (w.drop a₀.length)
            ⟨c, q, u, hstep, hq, hfac'.2⟩)).u = u := congrArg InfRun.u hinv
      congr 1
  right_inv d := by
    cases d with
    | mk i₀ a₀ hinit st hst0 steps hnext hfac hbuchi =>
      dsimp only
      have hfac' := (isOmegaFactorization_seqCons_iff a₀ _ w).mp hfac
      have hinv := (infRunEquivTaggedInfDerivFrom 𝒞 i₀ (w.drop a₀.length)).apply_symm_apply
        ⟨st, hst0, steps, hnext, hfac'.2, hbuchi⟩
      have haux : ∀ (td₁ td₂ : TaggedInfDerivFrom 𝒞 i₀ (w.drop a₀.length)),
          td₁ = td₂ →
          ∀ (hf1 : IsOmegaFactorization (seqCons a₀ (fun m ↦ (td₁.steps m).word)) w)
            (hf2 : IsOmegaFactorization (seqCons a₀ (fun m ↦ (td₂.steps m).word)) w),
            TaggedInfLeftmostDeriv.mk i₀ a₀ hinit td₁.states td₁.states_zero td₁.steps
              td₁.steps_next hf1 td₁.hbuchi =
            TaggedInfLeftmostDeriv.mk i₀ a₀ hinit td₂.states td₂.states_zero td₂.steps
              td₂.steps_next hf2 td₂.hbuchi := by
        rintro td₁ _ rfl _ _; rfl
      exact haux _ _ hinv _ _

end InfiniteComputations

end Papers.arxiv_1701_08703
