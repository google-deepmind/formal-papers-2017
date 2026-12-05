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

public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.Defs
public import Papers.arxiv_1701_08703.RocMatrices

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith

/-!
# Büchi Infinite Products of Restricted One-Counter Matrices

This module formalizes the second part of Section 2 (`main.tex:472-643`) of Manfred Droste and
Werner Kuich, *Weighted omega-Restricted One Counter Automata* (`arXiv:1701.08703`, LMCS
14(1:21), 2018).

## Main definitions

- `InfOftenLt`: the Büchi acceptance condition `P_k` (`main.tex:553`).
- `rocOmega`: infinite product `(M^ω)_{p^r} ∈ V^n` of a roc-matrix (`main.tex:472-477`).
- `rocOmegaK`: Büchi infinite product `(M^{ω, k})_{p^r} ∈ V^n` (`main.tex:545-560`).
- `finiteMatrixOmegaK`: finite matrix Büchi omega `A^{ω, k} ∈ V^n` (`main.tex:567-573`).
- `IsSolRocLinear`: solution predicate for
  `z = (M_{p, p^2} + M_{p, p^2} (M^*)_{p, ε} + M_{p, p}) z`.

## Main results

- `buchi_infProd_split`: finite prefix splitting identity (`main.tex:575-582`).
- `lem_2_6`: `(M^{ω, k})_{p^2} = (M^{ω, k})_p + (M^*)_{p, ε} (M^{ω, k})_p`.
- `thm_2_7`:
  `(M^{ω, k})_p = (M_{p, p^2} + M_{p, p^2} (M^*)_{p, ε} + M_{p, p}) (M^{ω, k})_p`.
- `cor_2_8`: `(M^{ω, k})_p` solves the roc linear equation.
- `lem_2_3`, `thm_2_4`, `cor_2_5`: the `k = n` (`M^ω`) specializations.
-/

public section

namespace Papers.arxiv_1701_08703

universe u v w

section Section2Omega

variable {S : Type w} {V : Type v}
  [Semiring S] [AddCommMonoid V] [Module S V]
  [CompleteSemiring.{u} S] [CompleteAddCommMonoid.{u} V]
  [CompleteSemiringSemimodulePair.{u} S V]
  {n : ℕ}

/-- Büchi acceptance condition `P_k`: sequences of states visiting `{0, ..., k - 1}`
(corresponding to `{1, ..., k}` in 1-based notation) infinitely often (`main.tex:553`). -/
def InfOftenLt (k : ℕ) (q : ℕ → Fin n) : Prop :=
  ∀ N : ℕ, ∃ t ≥ N, (q t).1 < k

/-- Equivalence of `InfOftenLt k q` with Mathlib's `∃ᶠ t in Filter.atTop, (q t).1 < k`. -/
theorem infOftenLt_iff_frequently (k : ℕ) (q : ℕ → Fin n) :
    InfOftenLt k q ↔ ∃ᶠ t in Filter.atTop, (q t).1 < k := by
  simp [InfOftenLt, Filter.frequently_atTop]

/-- `InfOftenLt 0` is uninhabited. -/
theorem not_infOftenLt_zero (q : ℕ → Fin n) : ¬ InfOftenLt 0 q := by
  intro h
  rcases h 0 with ⟨t, _, ht⟩
  exact Nat.not_lt_zero _ ht

/-- `InfOftenLt n` holds for every sequence in `Fin n`. -/
theorem infOftenLt_self (q : ℕ → Fin n) : InfOftenLt n q :=
  fun N ↦ ⟨N, le_refl N, (q N).2⟩

/-- `InfOftenLt k` is invariant under dropping any finite prefix of length `m`. -/
theorem infOftenLt_drop_iff (k m : ℕ) (q : ℕ → Fin n) :
    InfOftenLt k (fun t ↦ q (m + t)) ↔ InfOftenLt k q := by
  constructor
  · intro h N
    rcases h N with ⟨t, ht, hlt⟩
    exact ⟨m + t, by omega, hlt⟩
  · intro h N
    rcases h (m + N) with ⟨t, ht, hlt⟩
    exact ⟨t - m, by omega, by simpa [show m + (t - m) = t by omega] using hlt⟩

/-- Infinite product `M^ω` of a roc-matrix `M` at counter level `r : ℕ`, as a vector in `V^n`
(`main.tex:472-477`). -/
noncomputable def rocOmega (M : RocMatrix S n) (r : ℕ) : ColVec n V :=
  csum.{u} (fun c : ℕ → ℕ ↦
    CompleteSemiringSemimodulePair.infProd
      (S := Matrix (Fin n) (Fin n) S) (V := ColVec n V)
      (fun t ↦ M.toBlock (seqCons r c t) (c t)))

/-- Büchi infinite product `(M^{ω, k})_{p^r} ∈ V^n` for a roc-matrix `M` and repeated states
`{0, ..., k - 1}` (`main.tex:545-560`). -/
noncomputable def rocOmegaK (M : RocMatrix S n) (k : ℕ) (r : ℕ) : ColVec n V :=
  ⟨fun j ↦
    csum.{u} (fun c : ℕ → ℕ ↦
      csum.{u} (fun q : {q : ℕ → Fin n // InfOftenLt k q} ↦
        CompleteSemiringSemimodulePair.infProd (S := S) (V := V)
          (fun t ↦ M.toBlock (seqCons r c t) (c t) (seqCons j q.1 t) (q.1 t))))⟩

/-- Coordinate formula for `rocOmegaK`. -/
theorem rocOmegaK_apply (M : RocMatrix S n) (k r : ℕ) (j : Fin n) :
    (rocOmegaK.{u} (V := V) M k r) j =
      csum.{u} (fun c : ℕ → ℕ ↦
        csum.{u} (fun q : {q : ℕ → Fin n // InfOftenLt k q} ↦
          CompleteSemiringSemimodulePair.infProd (S := S) (V := V)
            (fun t ↦ M.toBlock (seqCons r c t) (c t) (seqCons j q.1 t) (q.1 t)))) := by rfl

/-- Finite matrix Büchi omega `A^{ω, k} ∈ V^n` for `A : Matrix (Fin n) (Fin n) S`
(Ésik–Kuich [MAT, Thm. 5.4.1], `main.tex:567-573`). -/
noncomputable def finiteMatrixOmegaK (A : Matrix (Fin n) (Fin n) S) (k : ℕ) : ColVec n V :=
  ⟨fun j ↦
    csum.{u} (fun q : {q : ℕ → Fin n // InfOftenLt k q} ↦
      CompleteSemiringSemimodulePair.infProd (S := S) (V := V)
        (fun t ↦ A (seqCons j q.1 t) (q.1 t)))⟩

/-- `M^{ω, 0} = 0` (`main.tex:551`). -/
@[simp]
theorem rocOmegaK_zero_k (M : RocMatrix S n) (r : ℕ) :
    rocOmegaK.{u} (V := V) M 0 r = 0 := by
  apply ColVec.ext; funext j
  change (rocOmegaK.{u} (V := V) M 0 r) j = (0 : ColVec n V) j
  rw [rocOmegaK_apply, ColVec.zero_apply]
  have : IsEmpty {q : ℕ → Fin n // InfOftenLt 0 q} := ⟨fun ⟨q, hq⟩ ↦ not_infOftenLt_zero q hq⟩
  calc
    csum.{u} (fun c : ℕ → ℕ ↦ _) = csum.{u} (fun _ : ℕ → ℕ ↦ (0 : V)) :=
      csum_congr (fun _ ↦ csum_of_isEmpty _)
    _ = 0 := csum_zero

/-- `M^{ω, n} = M^ω` (`main.tex:551`). -/
theorem rocOmegaK_eq_rocOmega (M : RocMatrix S n) (r : ℕ) :
    rocOmegaK.{u} (V := V) M n r = rocOmega.{u} (V := V) M r := by
  apply ColVec.ext; funext j
  change (rocOmegaK.{u} (V := V) M n r) j = (rocOmega.{u} (V := V) M r) j
  rw [rocOmegaK_apply, rocOmega, ColVec.csum_apply]
  refine csum_congr (fun c ↦ ?_)
  let e : {q : ℕ → Fin n // InfOftenLt n q} ≃ (ℕ → Fin n) :=
    { toFun := Subtype.val
      invFun := fun q ↦ ⟨q, infOftenLt_self q⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact csum_equiv e (fun q ↦
    CompleteSemiringSemimodulePair.infProd (S := S) (V := V)
      (fun t ↦ M.toBlock (seqCons r c t) (c t) (seqCons j q t) (q t)))

/-- `(M^{ω, k})_ε = 0` (`r = 0`). -/
@[simp]
theorem rocOmegaK_zero_level (M : RocMatrix S n) (k : ℕ) :
    rocOmegaK.{u} (V := V) M k 0 = 0 := by
  apply ColVec.ext; funext j
  change (rocOmegaK.{u} (V := V) M k 0) j = (0 : ColVec n V) j
  rw [rocOmegaK_apply, ColVec.zero_apply]
  calc
    csum.{u} (fun c : ℕ → ℕ ↦ _) = csum.{u} (fun _ : ℕ → ℕ ↦ (0 : V)) := by
      refine csum_congr (fun c ↦ ?_)
      calc
        csum.{u} (fun q : {q : ℕ → Fin n // InfOftenLt k q} ↦ _) =
            csum.{u} (fun _ : {q : ℕ → Fin n // InfOftenLt k q} ↦ (0 : V)) :=
          csum_congr (fun q ↦ infProd_eq_zero_of_exists_zero ⟨0, by simp⟩)
        _ = 0 := csum_zero
    _ = 0 := csum_zero

/-- Summation identity (`main.tex:575-582`): splitting the first `m` matrix factors off a Büchi
`P_k`-sum over an arbitrary sequence of finite matrices `A : ℕ → Matrix (Fin n) (Fin n) S`. -/
theorem buchi_infProd_split (A : ℕ → Matrix (Fin n) (Fin n) S) (k m : ℕ) (j : Fin n) :
    csum.{u} (fun q : {q : ℕ → Fin n // InfOftenLt k q} ↦
        CompleteSemiringSemimodulePair.infProd (S := S) (V := V)
          (fun t ↦ A t (seqCons j q.1 t) (q.1 t))) =
      ∑ j' : Fin n, listProdRange A 0 m j j' •
        csum.{u} (fun q' : {q : ℕ → Fin n // InfOftenLt k q} ↦
          CompleteSemiringSemimodulePair.infProd (S := S) (V := V)
            (fun t ↦ A (m + t) (seqCons j' q'.1 t) (q'.1 t))) := by
  rw [← csum_fintype.{u}]
  have hRHS : (fun j' : Fin n ↦ listProdRange A 0 m j j' •
      csum.{u} (fun q' : {q : ℕ → Fin n // InfOftenLt k q} ↦
        CompleteSemiringSemimodulePair.infProd (S := S) (V := V)
          (fun t ↦ A (m + t) (seqCons j' q'.1 t) (q'.1 t)))) =
      (fun j' : Fin n ↦
        csum.{u} (fun p : {p : Fin (m + 1) → Fin n // p 0 = j ∧ p ⟨m, by omega⟩ = j'} ↦
          csum.{u} (fun q' : {q : ℕ → Fin n // InfOftenLt k q} ↦
            listProdRange (fun t ↦
              if ht : t < m then
                A t (p.1 ⟨t, by omega⟩) (p.1 ⟨t + 1, by omega⟩)
              else 1) 0 m •
            CompleteSemiringSemimodulePair.infProd (S := S) (V := V)
              (fun t ↦ A (m + t) (seqCons j' q'.1 t) (q'.1 t))))) := by
    funext j'
    have hmat := matrix_listProdRange_apply.{u} A 0 m (Nat.zero_le m) j j'
    simp only [Nat.sub_zero, Nat.zero_add] at hmat
    rw [hmat, csum_smul]
    refine csum_congr (fun p ↦ smul_csum _ _)
  rw [hRHS]
  have hinner : (fun j' : Fin n ↦
      csum.{u} (fun p : {p : Fin (m + 1) → Fin n // p 0 = j ∧ p ⟨m, by omega⟩ = j'} ↦
        csum.{u} (fun q' : {q : ℕ → Fin n // InfOftenLt k q} ↦
          listProdRange (fun t ↦
            if ht : t < m then
              A t (p.1 ⟨t, by omega⟩) (p.1 ⟨t + 1, by omega⟩)
            else 1) 0 m •
          CompleteSemiringSemimodulePair.infProd (S := S) (V := V)
            (fun t ↦ A (m + t) (seqCons j' q'.1 t) (q'.1 t))))) =
      (fun j' : Fin n ↦
        csum.{u} (fun x : Σ (p : {p : Fin (m + 1) → Fin n // p 0 = j ∧ p ⟨m, by omega⟩ = j'}),
            {q : ℕ → Fin n // InfOftenLt k q} ↦
          listProdRange (fun t ↦
            if ht : t < m then
              A t (x.1.1 ⟨t, by omega⟩) (x.1.1 ⟨t + 1, by omega⟩)
            else 1) 0 m •
          CompleteSemiringSemimodulePair.infProd (S := S) (V := V)
            (fun t ↦ A (m + t) (seqCons j' x.2.1 t) (x.2.1 t)))) := by
    funext j'
    exact csum_sigma (M := V)
      (fun x : Σ (p : {p : Fin (m + 1) → Fin n // p 0 = j ∧ p ⟨m, by omega⟩ = j'}),
          {q : ℕ → Fin n // InfOftenLt k q} ↦
        listProdRange (fun t ↦
          if ht : t < m then
            A t (x.1.1 ⟨t, by omega⟩) (x.1.1 ⟨t + 1, by omega⟩)
          else 1) 0 m •
        CompleteSemiringSemimodulePair.infProd (S := S) (V := V)
          (fun t ↦ A (m + t) (seqCons j' x.2.1 t) (x.2.1 t)))
  rw [hinner]
  have houter := csum_sigma (M := V) (fun x : Σ (j' : Fin n),
      Σ (p : {p : Fin (m + 1) → Fin n // p 0 = j ∧ p ⟨m, by omega⟩ = j'}),
      {q : ℕ → Fin n // InfOftenLt k q} ↦
    listProdRange (fun t ↦
      if ht : t < m then
        A t (x.2.1.1 ⟨t, by omega⟩) (x.2.1.1 ⟨t + 1, by omega⟩)
      else 1) 0 m •
    CompleteSemiringSemimodulePair.infProd (S := S) (V := V)
      (fun t ↦ A (m + t) (seqCons x.1 x.2.2.1 t) (x.2.2.1 t)))
  rw [houter]
  let e0 : (Σ (j' : Fin n),
      Σ (p : {p : Fin (m + 1) → Fin n // p 0 = j ∧ p ⟨m, by omega⟩ = j'}),
      {q : ℕ → Fin n // InfOftenLt k q}) ≃
      (Σ (p : {p : Fin (m + 1) → Fin n // p 0 = j}), {q : ℕ → Fin n // InfOftenLt k q}) :=
    { toFun := fun ⟨_, ⟨p, hp0, _⟩, q'⟩ ↦ ⟨⟨p, hp0⟩, q'⟩
      invFun := fun ⟨⟨p, hp0⟩, q'⟩ ↦ ⟨p ⟨m, by omega⟩, ⟨p, hp0, rfl⟩, q'⟩
      left_inv := fun ⟨j', ⟨p, hp0, hpm⟩, q'⟩ ↦ by
        subst hpm; rfl
      right_inv := fun ⟨⟨p, hp0⟩, q'⟩ ↦ rfl }
  let e1 : (Σ (p : {p : Fin (m + 1) → Fin n // p 0 = j}), {q : ℕ → Fin n // InfOftenLt k q}) ≃
      {q : ℕ → Fin n // InfOftenLt k q} :=
    { toFun := fun ⟨⟨p, _⟩, ⟨q', hq'⟩⟩ ↦
        ⟨fun t ↦ if ht : t < m then p ⟨t + 1, by omega⟩ else q' (t - m),
         by
           rw [← infOftenLt_drop_iff k m]
           have htail : (fun t ↦ if ht : m + t < m then p ⟨m + t + 1, by omega⟩
               else q' (m + t - m)) = q' := by
             funext t
             have hnot : ¬ (m + t < m) := by omega
             simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
           rwa [htail]⟩
      invFun := fun ⟨q, hq⟩ ↦
        ⟨⟨fun t ↦ seqCons j q t.1, seqCons_zero j q⟩,
         ⟨fun t ↦ q (m + t), (infOftenLt_drop_iff k m q).mpr hq⟩⟩
      left_inv := by
        rintro ⟨⟨p, hp0⟩, ⟨q', hq'⟩⟩
        have hp_eq : (fun t : Fin (m + 1) ↦
            seqCons j (fun t ↦ if ht : t < m then p ⟨t + 1, by omega⟩ else q' (t - m)) t.1) =
            p := by
          funext t
          rcases t with ⟨tv, htv⟩
          cases tv with
          | zero => rw [seqCons_zero]; exact hp0.symm
          | succ k' =>
            rw [seqCons_succ]
            have hlt : k' < m := by omega
            simp [hlt]
        have htail : (fun t ↦ if ht : m + t < m then p ⟨m + t + 1, by omega⟩
            else q' (m + t - m)) = q' := by
          funext t
          have hnot : ¬ (m + t < m) := by omega
          simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
        refine Sigma.ext (Subtype.ext hp_eq) (heq_of_eq (Subtype.ext htail))
      right_inv := by
        rintro ⟨q, hq⟩
        apply Subtype.ext
        funext t
        dsimp only
        by_cases ht : t < m
        · simp [ht, seqCons_succ]
        · have hsub : m + (t - m) = t := by omega
          simp [ht, hsub] }
  let e := e0.trans e1
  rw [← csum_equiv e]
  refine csum_congr (fun ⟨j', ⟨p, hp0, hpm⟩, ⟨q', hq'⟩⟩ ↦ ?_)
  dsimp only [e, e0, e1, Equiv.trans_apply, Equiv.coe_fn_mk]
  symm
  rw [← listProdRange_smul_infProd (V := V)
    (fun t ↦ A t (seqCons j (fun s ↦ if hs : s < m then p ⟨s + 1, by omega⟩ else q' (s - m)) t)
      (if ht : t < m then p ⟨t + 1, by omega⟩ else q' (t - m))) m]
  congr 1
  · refine listProdRange_congr (fun t _ htm ↦ ?_)
    simp only [htm, ↓reduceDIte]
    cases t with
    | zero =>
      have h0eq : (⟨0, by omega⟩ : Fin (m + 1)) = 0 := rfl
      rw [seqCons_zero, h0eq, hp0]
    | succ t' =>
      have ht' : t' < m := by omega
      simp [ht']
  · congr 1
    funext t
    have hnot : ¬ (m + t < m) := by omega
    simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
    cases t with
    | zero =>
      simp only [Nat.add_zero, seqCons_zero]
      cases m with
      | zero =>
        have h0eq : (⟨0, by omega⟩ : Fin (0 + 1)) = 0 := rfl
        rw [seqCons_zero, ← hp0, ← h0eq, hpm]
      | succ m' =>
        rw [seqCons_succ]
        simp only [Nat.lt_succ_self, ↓reduceDIte, hpm]
    | succ t' =>
      have hnot' : ¬ (m + t' < m) := by omega
      simp only [show m + (t' + 1) = (m + t') + 1 by omega, seqCons_succ, hnot', ↓reduceDIte,
        Nat.add_sub_cancel_left]

/-- Valid infinite counter trajectory starting at `r`: all vertices `c t ≥ 1` and each step
drops by at most `1`. -/
def ValidInfPath (r : ℕ) (c : ℕ → ℕ) : Prop :=
  (∀ t, 1 ≤ c t) ∧ (∀ t, seqCons r c t ≤ c t + 1)

/-- Invalid infinite trajectories contribute `0` to `rocOmegaK`. -/
theorem infProd_roc_eq_zero_of_not_valid (M : RocMatrix S n) {r : ℕ} {c : ℕ → ℕ}
    (hv : ¬ ValidInfPath r c) (j : Fin n) (q : ℕ → Fin n) :
    CompleteSemiringSemimodulePair.infProd (S := S) (V := V)
      (fun t ↦ M.toBlock (seqCons r c t) (c t) (seqCons j q t) (q t)) = 0 := by
  apply infProd_eq_zero_of_exists_zero
  unfold ValidInfPath at hv
  push Not at hv
  by_cases h1 : ∀ t, 1 ≤ c t
  · obtain ⟨t, ht⟩ := hv h1
    refine ⟨t, ?_⟩
    rw [M.toBlock_eq_zero_of_lt ht]
    rfl
  · push Not at h1
    obtain ⟨t, ht⟩ := h1
    have ht0 : c t = 0 := by omega
    refine ⟨t + 1, ?_⟩
    simp [ht0]

/-- Gluing a shifted finite path from `1` to `0` with an infinite trajectory starting at `1`. -/
private def glueInf (m : ℕ) (p : Fin m → ℕ) (c' : ℕ → ℕ) (t : ℕ) : ℕ :=
  if h1 : t < m then p ⟨t, h1⟩ + 1
  else if t = m then 1
  else c' (t - (m + 1))

/-- First time an infinite trajectory visits `1`. -/
private noncomputable def firstHitOne (c : ℕ → ℕ) (hex : ∃ t, c t = 1) : ℕ := by
  classical
  exact Nat.find hex

private theorem firstHitOne_spec (c : ℕ → ℕ) (hex : ∃ t, c t = 1) :
    c (firstHitOne c hex) = 1 := by
  classical
  unfold firstHitOne
  exact Nat.find_spec hex

private theorem firstHitOne_min (c : ℕ → ℕ) (hex : ∃ t, c t = 1) {t : ℕ}
    (ht : t < firstHitOne c hex) : c t ≠ 1 := by
  classical
  unfold firstHitOne at ht
  exact Nat.find_min hex ht

private theorem firstHitOne_glueInf {m : ℕ} {p : Fin m → ℕ} {c' : ℕ → ℕ}
    (hvp : ValidFinPath 1 0 p) (hex : ∃ t, glueInf m p c' t = 1) :
    firstHitOne (glueInf m p c') hex = m := by
  classical
  unfold firstHitOne
  rw [Nat.find_eq_iff]
  refine ⟨by simp [glueInf], fun t ht ↦ ?_⟩
  simp only [glueInf, ht, ↓reduceDIte]
  have := hvp.pos ⟨t, ht⟩; omega

private theorem seqCons_glueInf_le (m : ℕ) (p : Fin m → ℕ) (c' : ℕ → ℕ) (t : ℕ)
    (ht : t ≤ m) :
    seqCons 2 (glueInf m p c') t = pathVertex 1 0 p t + 1 := by
  cases t with
  | zero => simp [seqCons_zero, pathVertex_zero]
  | succ t' =>
    have hlt : t' < m := by omega
    rw [seqCons_succ, pathVertex_mid _ _ _ hlt]
    simp [glueInf, hlt]

private theorem glueInf_eq_pathVertex (m : ℕ) (p : Fin m → ℕ) (c' : ℕ → ℕ) (t : ℕ)
    (ht : t ≤ m) :
    glueInf m p c' t = pathVertex 1 0 p (t + 1) + 1 := by
  by_cases hlt : t < m
  · rw [pathVertex_mid _ _ _ hlt]
    simp [glueInf, hlt]
  · have heq : t = m := by omega
    subst heq
    rw [pathVertex_end]
    simp [glueInf]

private theorem glueInf_valid {m : ℕ} {p : Fin m → ℕ} {c' : ℕ → ℕ}
    (hvp : ValidFinPath 1 0 p) (hvc' : ValidInfPath 1 c') :
    ValidInfPath 2 (glueInf m p c') := by
  constructor
  · intro t
    dsimp only [glueInf]
    by_cases h1 : t < m
    · simp only [h1, ↓reduceDIte]; have := hvp.pos ⟨t, h1⟩; omega
    · by_cases h2 : t = m
      · simp only [h2, lt_self_iff_false, ↓reduceDIte, ↓reduceIte]; exact le_refl 1
      · simp only [h1, h2, ↓reduceDIte, ↓reduceIte]; exact hvc'.1 _
  · intro t
    by_cases hle : t ≤ m
    · rw [seqCons_glueInf_le m p c' t hle, glueInf_eq_pathVertex m p c' t hle]
      have hs := hvp.step ⟨t, Nat.lt_succ_of_le hle⟩
      dsimp only at hs
      omega
    · obtain ⟨t', rfl⟩ : ∃ t', t = m + 1 + t' := ⟨t - (m + 1), by omega⟩
      have hn1 : ¬ (m + 1 + t' < m) := by omega
      have hn2 : m + 1 + t' ≠ m := by omega
      have hdst : glueInf m p c' (m + 1 + t') = c' t' := by
        simp only [glueInf, hn1, hn2, ↓reduceDIte, ↓reduceIte, Nat.add_sub_cancel_left]
      have hsrc : seqCons 2 (glueInf m p c') (m + 1 + t') = seqCons 1 c' t' := by
        cases t' with
        | zero =>
          simp only [Nat.add_zero, seqCons_succ, seqCons_zero, glueInf,
            lt_self_iff_false, ↓reduceDIte, ↓reduceIte]
        | succ t'' =>
          have hn1' : ¬ (m + 1 + t'' < m) := by omega
          have hn2' : m + 1 + t'' ≠ m := by omega
          rw [show m + 1 + (t'' + 1) = (m + 1 + t'') + 1 by omega, seqCons_succ, seqCons_succ]
          simp only [glueInf, hn1', hn2', ↓reduceDIte, ↓reduceIte, Nat.add_sub_cancel_left]
      rw [hsrc, hdst]
      exact hvc'.2 t'

private theorem exists_hitOne_of_not_ge_two {c : ℕ → ℕ}
    (hv : ValidInfPath 2 c) (hnot : ¬ ∀ t, 2 ≤ c t) : ∃ t, c t = 1 := by
  push Not at hnot
  rcases hnot with ⟨t, ht⟩
  have hge := hv.1 t
  exact ⟨t, by omega⟩

private noncomputable def rocInfSplitEquiv :
    ({x : Σ m : ℕ, Fin m → ℕ // ValidFinPath 1 0 x.2} ×
      {c' : ℕ → ℕ // ValidInfPath 1 c'}) ≃
    {c : {c : ℕ → ℕ // ValidInfPath 2 c} // ¬ ∀ t, 2 ≤ c.1 t} where
  toFun := fun ⟨⟨⟨m, p⟩, hvp⟩, ⟨c', hvc'⟩⟩ ↦
    ⟨⟨glueInf m p c', glueInf_valid hvp hvc'⟩,
     fun h2 ↦ by have := h2 m; simp [glueInf] at this⟩
  invFun := fun ⟨⟨c, hv⟩, hnot⟩ ↦
    let hex := exists_hitOne_of_not_ge_two hv hnot
    let m := firstHitOne c hex
    have hm_eq : c m = 1 := firstHitOne_spec c hex
    have hm_min : ∀ t < m, 2 ≤ c t := fun t ht ↦ by
      have hge := hv.1 t
      have hne := firstHitOne_min c hex ht
      omega
    ⟨⟨⟨m, fun t ↦ c t.1 - 1⟩,
      ValidFinPath.intro (p := fun t : Fin m ↦ c t.1 - 1)
        (fun t ↦ by have := hm_min t.1 t.2; omega)
        (fun k ↦ by
           have hs := hv.2 k.1
           have hsrc : pathVertex 1 0 (fun t : Fin m ↦ c t.1 - 1) k.1 + 1 =
               seqCons 2 c k.1 := by
             cases hk0 : k.1 with
             | zero => simp [pathVertex_zero, seqCons_zero]
             | succ k' =>
               have hk' : k' < m := by omega
               rw [pathVertex_mid _ _ _ hk', seqCons_succ]
               dsimp only
               have := hm_min k' hk'; omega
           have hdst : pathVertex 1 0 (fun t : Fin m ↦ c t.1 - 1) (k.1 + 1) + 1 =
               c k.1 := by
             by_cases hlt : k.1 < m
             · rw [pathVertex_mid _ _ _ hlt]
               dsimp only
               have := hm_min k.1 hlt; omega
             · have hkeq : k.1 = m := by omega
               rw [hkeq, pathVertex_end, hm_eq]
           omega)⟩,
     ⟨fun t ↦ c (m + 1 + t),
      ⟨fun t ↦ hv.1 (m + 1 + t),
       fun t ↦ by
         cases t with
         | zero =>
           have hs := hv.2 (m + 1)
           simp only [seqCons_succ, hm_eq] at hs
           simp [seqCons_zero, hs]
         | succ t' =>
           have hs := hv.2 (m + 1 + (t' + 1))
           have heq : m + 1 + (t' + 1) = (m + 1 + t') + 1 := by omega
           rw [heq, seqCons_succ] at hs
           simpa [seqCons_succ, heq] using hs⟩⟩⟩
  left_inv := by
    rintro ⟨⟨⟨m, p⟩, hvp⟩, ⟨c', hvc'⟩⟩
    dsimp only
    set hex' := exists_hitOne_of_not_ge_two (glueInf_valid hvp hvc')
      (fun h2 ↦ by have := h2 m; simp [glueInf] at this)
    have hfind : firstHitOne (glueInf m p c') hex' = m :=
      firstHitOne_glueInf (c' := c') hvp hex'
    apply Prod.ext
    · apply Subtype.ext
      refine sigma_fin_ext hfind (fun k hk₁ hk₂ ↦ ?_)
      simp only [glueInf, hk₂, ↓reduceDIte, Nat.add_sub_cancel]
    · apply Subtype.ext
      funext t
      have hn1 : ¬ (firstHitOne (glueInf m p c') hex' + 1 + t < m) := by rw [hfind]; omega
      have hn2 : firstHitOne (glueInf m p c') hex' + 1 + t ≠ m := by rw [hfind]; omega
      simp only [glueInf, hn1, hn2, ↓reduceDIte, ↓reduceIte]
      exact congrArg c' (by rw [hfind]; omega)
  right_inv := by
    rintro ⟨⟨c, hv⟩, hnot⟩
    apply Subtype.ext; apply Subtype.ext; funext t
    dsimp only
    set hex := exists_hitOne_of_not_ge_two hv hnot
    have hm_eq : c (firstHitOne c hex) = 1 := firstHitOne_spec c hex
    dsimp only [glueInf]
    by_cases h1 : t < firstHitOne c hex
    · simp only [h1, ↓reduceDIte]
      have hge := hv.1 t
      have hne := firstHitOne_min c hex h1
      omega
    · by_cases h2 : t = firstHitOne c hex
      · simp only [h2, lt_self_iff_false, ↓reduceDIte, ↓reduceIte, hm_eq]
      · simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
        exact congrArg c (by omega)

/-- **Lemma 2.6** (`\label{lem:2.6}`, `main.tex:584-591`): for a complete semiring-semimodule
pair `(S, V)`, a roc-matrix `M`, and `k : ℕ`,
`(M^{ω, k})_{p^2} = (M^{ω, k})_p + (M^*)_{p, ε} (M^{ω, k})_p`. -/
theorem lem_2_6 (M : RocMatrix S n) (k : ℕ) :
    rocOmegaK.{u} (V := V) M k 2 =
      rocOmegaK.{u} (V := V) M k 1 +
        infMatStar.{u} M.toBlock 1 0 • rocOmegaK.{u} (V := V) M k 1 := by
  classical
  apply ColVec.ext; funext j
  change (rocOmegaK.{u} (V := V) M k 2) j =
    (rocOmegaK.{u} (V := V) M k 1 +
      infMatStar.{u} M.toBlock 1 0 • rocOmegaK.{u} (V := V) M k 1) j
  rw [ColVec.add_apply, ColVec.smul_apply, rocOmegaK_apply, rocOmegaK_apply]
  have hL_val : ∀ r, csum.{u} (fun c : ℕ → ℕ ↦
        csum.{u} (fun q : {q : ℕ → Fin n // InfOftenLt k q} ↦
          CompleteSemiringSemimodulePair.infProd (S := S) (V := V)
            (fun t ↦ M.toBlock (seqCons r c t) (c t) (seqCons j q.1 t) (q.1 t)))) =
      csum.{u} (fun c : {c : ℕ → ℕ // ValidInfPath r c} ↦
        csum.{u} (fun q : {q : ℕ → Fin n // InfOftenLt k q} ↦
          CompleteSemiringSemimodulePair.infProd (S := S) (V := V)
            (fun t ↦ M.toBlock (seqCons r c.1 t) (c.1 t) (seqCons j q.1 t) (q.1 t)))) := by
    intro r
    symm
    refine csum_subtype_eq_of_support (M := V) (ValidInfPath r)
      (fun c ↦ csum.{u} (fun q : {q : ℕ → Fin n // InfOftenLt k q} ↦
        CompleteSemiringSemimodulePair.infProd (S := S) (V := V)
          (fun t ↦ M.toBlock (seqCons r c t) (c t) (seqCons j q.1 t) (q.1 t))))
      (fun c hc ↦ ?_)
    calc
      csum.{u} (fun q : {q : ℕ → Fin n // InfOftenLt k q} ↦
          CompleteSemiringSemimodulePair.infProd (S := S) (V := V)
            (fun t ↦ M.toBlock (seqCons r c t) (c t) (seqCons j q.1 t) (q.1 t))) =
          csum.{u} (fun _ : {q : ℕ → Fin n // InfOftenLt k q} ↦ (0 : V)) :=
        csum_congr (fun q ↦ infProd_roc_eq_zero_of_not_valid M hc j q.1)
      _ = 0 := csum_zero
  rw [hL_val 2, csum_split (fun c : {c : ℕ → ℕ // ValidInfPath 2 c} ↦ ∀ t, 2 ≤ c.1 t)]
  congr 1
  · rw [hL_val 1]
    let e₁ : {c : {c : ℕ → ℕ // ValidInfPath 2 c} // ∀ t, 2 ≤ c.1 t} ≃
        {c' : ℕ → ℕ // ValidInfPath 1 c'} :=
      { toFun := fun ⟨⟨c, hv⟩, h2⟩ ↦
          ⟨fun t ↦ c t - 1,
           ⟨fun t ↦ by dsimp only; have h2t := h2 t; dsimp only at h2t; omega,
            fun t ↦ by
              have hs := hv.2 t
              cases t with
              | zero =>
                simp only [seqCons_zero] at hs ⊢
                have h20 := h2 0; dsimp only at h20; omega
              | succ t' =>
                simp only [seqCons_succ] at hs ⊢
                have h2a := h2 t'; have h2b := h2 (t' + 1); dsimp only at h2a h2b; omega⟩⟩
        invFun := fun ⟨c', hv'⟩ ↦
          ⟨⟨fun t ↦ c' t + 1,
            ⟨fun t ↦ by dsimp only; have := hv'.1 t; omega,
             fun t ↦ by
               have hs := hv'.2 t
               cases t with
               | zero => simp only [seqCons_zero] at hs ⊢; omega
               | succ t' => simp only [seqCons_succ] at hs ⊢; omega⟩⟩,
           fun t ↦ by dsimp only; have := hv'.1 t; omega⟩
        left_inv := fun ⟨⟨c, _⟩, h2⟩ ↦ by
          apply Subtype.ext; apply Subtype.ext; funext t
          dsimp only
          have h2t := h2 t; dsimp only at h2t; omega
        right_inv := fun ⟨c', _⟩ ↦ by
          apply Subtype.ext; funext t; dsimp only; omega }
    rw [← csum_equiv e₁]
    refine csum_congr (fun ⟨⟨c, hv⟩, h2⟩ ↦ csum_congr (fun q ↦ ?_))
    dsimp only [e₁, Equiv.coe_fn_mk]
    congr 1
    funext t
    have hshift : M.toBlock (seqCons 2 c t) (c t) =
        M.toBlock (seqCons 1 (fun s ↦ c s - 1) t) (c t - 1) := by
      cases t with
      | zero =>
        simp only [seqCons_zero]
        have h0 := h2 0; dsimp only at h0
        have h := M.toBlock_shift (k := 1) (j := c 0 - 1) (le_refl 1) 1
        simpa [show c 0 - 1 + 1 = c 0 by omega] using h
      | succ t' =>
        simp only [seqCons_succ]
        have hprev := h2 t'; have hcur := h2 (t' + 1); dsimp only at hprev hcur
        have h := M.toBlock_shift (k := c t' - 1) (j := c (t' + 1) - 1) (by omega) 1
        simpa [show c t' - 1 + 1 = c t' by omega, show c (t' + 1) - 1 + 1 = c (t' + 1) by omega]
          using h
    rw [hshift]
  · rw [← csum_equiv rocInfSplitEquiv]
    have hsplit_term : ∀ (x : {x : Σ m : ℕ, Fin m → ℕ // ValidFinPath 1 0 x.2} ×
        {c' : ℕ → ℕ // ValidInfPath 1 c'}),
        csum.{u} (fun q : {q : ℕ → Fin n // InfOftenLt k q} ↦
          CompleteSemiringSemimodulePair.infProd (S := S) (V := V)
            (fun t ↦ M.toBlock (seqCons 2 (rocInfSplitEquiv x).1.1 t)
              ((rocInfSplitEquiv x).1.1 t) (seqCons j q.1 t) (q.1 t))) =
        ∑ j' : Fin n, pathWeight M.toBlock 1 0 x.1.1.2 j j' •
          csum.{u} (fun q' : {q : ℕ → Fin n // InfOftenLt k q} ↦
            CompleteSemiringSemimodulePair.infProd (S := S) (V := V)
              (fun t ↦ M.toBlock (seqCons 1 x.2.1 t) (x.2.1 t)
                (seqCons j' q'.1 t) (q'.1 t))) := by
      rintro ⟨⟨⟨m, p⟩, hvp⟩, ⟨c', hvc'⟩⟩
      dsimp only [rocInfSplitEquiv, Equiv.coe_fn_mk]
      let A : ℕ → Matrix (Fin n) (Fin n) S :=
        fun t ↦ M.toBlock (seqCons 2 (glueInf m p c') t) (glueInf m p c' t)
      change csum.{u} (fun q : {q : ℕ → Fin n // InfOftenLt k q} ↦
          CompleteSemiringSemimodulePair.infProd (S := S) (V := V)
            (fun t ↦ A t (seqCons j q.1 t) (q.1 t))) = _
      rw [buchi_infProd_split (V := V) A k (m + 1) j]
      refine Finset.sum_congr rfl (fun j' _ ↦ ?_)
      congr 1
      · have hpref : listProdRange A 0 (m + 1) = pathWeight M.toBlock 1 0 p := by
          rw [pathWeight_eq_listProdRange]
          refine listProdRange_congr (fun t _ htm ↦ ?_)
          have htle : t ≤ m := by omega
          dsimp only [A]
          rw [seqCons_glueInf_le m p c' t htle, glueInf_eq_pathVertex m p c' t htle]
          have hge1 : 1 ≤ pathVertex 1 0 p t := by
            cases t with
            | zero => simp
            | succ t' =>
              have ht' : t' < m := by omega
              rw [pathVertex_mid _ _ _ ht']
              exact hvp.pos ⟨t', ht'⟩
          exact M.toBlock_shift hge1 1
        rw [hpref]
      · refine csum_congr (fun q' ↦ ?_)
        congr 1
        funext t
        have htail_block : A (m + 1 + t) = M.toBlock (seqCons 1 c' t) (c' t) := by
          dsimp only [A]
          have hdst : glueInf m p c' (m + 1 + t) = c' t := by
            have hn1 : ¬ (m + 1 + t < m) := by omega
            have hn2 : m + 1 + t ≠ m := by omega
            simp only [glueInf, hn1, hn2, ↓reduceDIte, ↓reduceIte, Nat.add_sub_cancel_left]
          have hsrc : seqCons 2 (glueInf m p c') (m + 1 + t) = seqCons 1 c' t := by
            cases t with
            | zero =>
              simp only [Nat.add_zero, seqCons_succ, seqCons_zero, glueInf,
                lt_self_iff_false, ↓reduceDIte, ↓reduceIte]
            | succ t' =>
              have hn1' : ¬ (m + 1 + t' < m) := by omega
              have hn2' : m + 1 + t' ≠ m := by omega
              rw [show m + 1 + (t' + 1) = (m + 1 + t') + 1 by omega, seqCons_succ, seqCons_succ]
              simp only [glueInf, hn1', hn2', ↓reduceDIte, ↓reduceIte, Nat.add_sub_cancel_left]
          rw [hsrc, hdst]
        rw [htail_block]
    simp_rw [hsplit_term, ← csum_fintype.{u}]
    rw [csum_comm]
    refine csum_congr (fun j' ↦ ?_)
    rw [csum_prod]
    simp_rw [← smul_csum, ← csum_smul]
    congr 1
    · rw [rocMatrix_star_succ_eq_plus M 0, infMatPlus_eq_csum]
      simp_rw [infMatPow_succ_eq_csum_pathWeight]
      rw [matrix_csum_apply]
      simp_rw [matrix_csum_apply]
      rw [csum_sigma (fun x : Σ m : ℕ, Fin m → ℕ ↦ pathWeight M.toBlock 1 0 x.2 j j')]
      exact csum_subtype_eq_of_support (M := S)
        (fun x : Σ m : ℕ, Fin m → ℕ ↦ ValidFinPath 1 0 x.2)
        (fun x : Σ m : ℕ, Fin m → ℕ ↦ pathWeight M.toBlock 1 0 x.2 j j')
        (fun x hx ↦ by rw [pathWeight_eq_zero_of_not_valid M hx]; rfl)
    · rw [rocOmegaK_apply]
      refine csum_subtype_eq_of_support (M := V) (ValidInfPath 1)
        (fun c ↦ csum.{u} (fun q : {q : ℕ → Fin n // InfOftenLt k q} ↦
          CompleteSemiringSemimodulePair.infProd (S := S) (V := V)
            (fun t ↦ M.toBlock (seqCons 1 c t) (c t) (seqCons j' q.1 t) (q.1 t))))
        (fun c hc ↦ ?_)
      calc
        csum.{u} (fun q : {q : ℕ → Fin n // InfOftenLt k q} ↦
            CompleteSemiringSemimodulePair.infProd (S := S) (V := V)
              (fun t ↦ M.toBlock (seqCons 1 c t) (c t) (seqCons j' q.1 t) (q.1 t))) =
            csum.{u} (fun _ : {q : ℕ → Fin n // InfOftenLt k q} ↦ (0 : V)) :=
          csum_congr (fun q ↦ infProd_roc_eq_zero_of_not_valid M hc j' q.1)
        _ = 0 := csum_zero

/-- One-step unfolding `(M^{ω, k})_p = M_{p, p^2} (M^{ω, k})_{p^2} + M_{p, p} (M^{ω, k})_p`
(`main.tex:630`). -/
theorem rocOmegaK_one_step (M : RocMatrix S n) (k : ℕ) :
    M.pushA • rocOmegaK.{u} (V := V) M k 2 + M.keepC • rocOmegaK.{u} (V := V) M k 1 =
      rocOmegaK.{u} (V := V) M k 1 := by
  apply ColVec.ext; funext j
  change (M.pushA • rocOmegaK.{u} (V := V) M k 2 + M.keepC • rocOmegaK.{u} (V := V) M k 1) j =
    (rocOmegaK.{u} (V := V) M k 1) j
  rw [ColVec.add_apply, ColVec.smul_apply, ColVec.smul_apply, rocOmegaK_apply]
  let e : (Σ r : ℕ, ℕ → ℕ) ≃ (ℕ → ℕ) :=
    { toFun := fun ⟨r, c'⟩ ↦ seqCons r c'
      invFun := fun c ↦ ⟨c 0, fun t ↦ c (t + 1)⟩
      left_inv := fun ⟨r, c'⟩ ↦ by
        refine Sigma.ext (seqCons_zero r c') ?_
        refine heq_of_eq ?_
        funext t; exact seqCons_succ r c' t
      right_inv := fun c ↦ by
        funext t; cases t with
        | zero => exact seqCons_zero _ _
        | succ t' => exact seqCons_succ _ _ t' }
  symm
  rw [← csum_sigma_equiv e]
  have hterm : ∀ r : ℕ,
      csum.{u} (fun c' : ℕ → ℕ ↦
        csum.{u} (fun q : {q : ℕ → Fin n // InfOftenLt k q} ↦
          CompleteSemiringSemimodulePair.infProd (S := S) (V := V)
            (fun t ↦ M.toBlock (seqCons 1 (seqCons r c') t) (seqCons r c' t)
              (seqCons j q.1 t) (q.1 t)))) =
      ∑ j' : Fin n, M.toBlock 1 r j j' • (rocOmegaK.{u} (V := V) M k r) j' := by
    intro r
    have hsplit : ∀ c' : ℕ → ℕ,
        csum.{u} (fun q : {q : ℕ → Fin n // InfOftenLt k q} ↦
          CompleteSemiringSemimodulePair.infProd (S := S) (V := V)
            (fun t ↦ M.toBlock (seqCons 1 (seqCons r c') t) (seqCons r c' t)
              (seqCons j q.1 t) (q.1 t))) =
        ∑ j' : Fin n, M.toBlock 1 r j j' •
          csum.{u} (fun q' : {q : ℕ → Fin n // InfOftenLt k q} ↦
            CompleteSemiringSemimodulePair.infProd (S := S) (V := V)
              (fun t ↦ M.toBlock (seqCons r c' t) (c' t) (seqCons j' q'.1 t) (q'.1 t))) := by
      intro c'
      have h := buchi_infProd_split (V := V)
        (fun t ↦ M.toBlock (seqCons 1 (seqCons r c') t) (seqCons r c' t)) k 1 j
      rw [h]
      refine Finset.sum_congr rfl (fun j' _ ↦ ?_)
      have h1 : listProdRange
          (fun t ↦ M.toBlock (seqCons 1 (seqCons r c') t) (seqCons r c' t)) 0 1 =
            M.toBlock 1 r := by
        rw [listProdRange_succ_right _ (Nat.zero_le 0), listProdRange_self, one_mul,
          seqCons_zero, seqCons_zero]
      rw [h1]
      congr 1
      refine csum_congr (fun q' ↦ ?_)
      congr 1
      funext t
      have ht : 1 + t = t + 1 := Nat.add_comm 1 t
      simp only [ht, seqCons_succ]
    simp_rw [hsplit, ← csum_fintype.{u}]
    rw [csum_comm]
    refine csum_congr (fun j' ↦ ?_)
    rw [← smul_csum, rocOmegaK_apply]
  simp_rw [e, Equiv.coe_fn_mk, hterm]
  rw [csum_nat_split _ 3]
  have htail : csum.{u} (fun r : ℕ ↦
      ∑ j' : Fin n, M.toBlock 1 (3 + r) j j' • (rocOmegaK.{u} (V := V) M k (3 + r)) j') = 0 := by
    calc
      csum.{u} (fun r : ℕ ↦ _) = csum.{u} (fun _ : ℕ ↦ (0 : V)) := by
        refine csum_congr (fun r ↦ ?_)
        rw [M.toBlock_eq_zero_of_gt (by omega)]
        simp
      _ = 0 := csum_zero
  rw [htail, add_zero, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  rw [rocOmegaK_zero_level, M.toBlock_one_one, M.toBlock_one_two]
  simp only [ColVec.zero_apply, smul_zero, Finset.sum_const_zero, zero_add]
  exact add_comm _ _

/-- **Theorem 2.7** (`\label{thm:2.7}`, `main.tex:612-619`): for a complete semiring-semimodule
pair `(S, V)`, a roc-matrix `M`, and any `k : ℕ` (in particular `0 ≤ k ≤ n`),
`(M^{ω, k})_p = (M_{p, p^2} + M_{p, p^2} (M^*)_{p, ε} + M_{p, p}) (M^{ω, k})_p`. -/
theorem thm_2_7 (M : RocMatrix S n) (k : ℕ) :
    rocOmegaK.{u} (V := V) M k 1 =
      (M.pushA + M.pushA * infMatStar.{u} M.toBlock 1 0 + M.keepC) •
        rocOmegaK.{u} (V := V) M k 1 := by
  calc
    rocOmegaK.{u} (V := V) M k 1
      = M.pushA • rocOmegaK.{u} (V := V) M k 2 + M.keepC • rocOmegaK.{u} (V := V) M k 1 :=
        (rocOmegaK_one_step M k).symm
    _ = M.pushA • (rocOmegaK.{u} (V := V) M k 1 +
          infMatStar.{u} M.toBlock 1 0 • rocOmegaK.{u} (V := V) M k 1) +
        M.keepC • rocOmegaK.{u} (V := V) M k 1 := by
        rw [lem_2_6]
    _ = (M.pushA + M.pushA * infMatStar.{u} M.toBlock 1 0 + M.keepC) •
          rocOmegaK.{u} (V := V) M k 1 := by
        rw [smul_add, ← mul_smul, add_smul, add_smul]

/-- Predicate that `z : ColVec n V` solves the linear fixed-point equation
`z = (M_{p, p^2} + M_{p, p^2} (M^*)_{p, ε} + M_{p, p}) z` (`main.tex:534, 640`). -/
def IsSolRocLinear (M : RocMatrix S n) (z : ColVec n V) : Prop :=
  z = (M.pushA + M.pushA * infMatStar.{u} M.toBlock 1 0 + M.keepC) • z

/-- **Corollary 2.8** (`\label{cor:2.8}`, `main.tex:636-642`): for all `k` (in particular
`0 ≤ k ≤ n`), `(M^{ω, k})_p` is a solution of
`z = (M_{p, p^2} + M_{p, p^2} (M^*)_{p, ε} + M_{p, p}) z`. -/
theorem cor_2_8 (M : RocMatrix S n) (k : ℕ) :
    IsSolRocLinear.{u} M (rocOmegaK.{u} (V := V) M k 1) :=
  thm_2_7 M k

/-- **Lemma 2.3** (`\label{lem:2.3}`, `main.tex:472-477`): for a complete semiring-semimodule
pair `(S, V)` and a roc-matrix `M`, `(M^ω)_{p^2} = (M^ω)_p + (M^*)_{p, ε} (M^ω)_p`. -/
theorem lem_2_3 (M : RocMatrix S n) :
    rocOmega.{u} (V := V) M 2 =
      rocOmega.{u} (V := V) M 1 + infMatStar.{u} M.toBlock 1 0 • rocOmega.{u} (V := V) M 1 := by
  simpa [rocOmegaK_eq_rocOmega] using lem_2_6 (V := V) M n

/-- **Theorem 2.4** (unlabeled, `main.tex:509-515`): for a complete semiring-semimodule pair
`(S, V)` and a roc-matrix `M`,
`(M^ω)_p = (M_{p, p^2} + M_{p, p^2} (M^*)_{p, ε} + M_{p, p}) (M^ω)_p`. -/
theorem thm_2_4 (M : RocMatrix S n) :
    rocOmega.{u} (V := V) M 1 =
      (M.pushA + M.pushA * infMatStar.{u} M.toBlock 1 0 + M.keepC) •
        rocOmega.{u} (V := V) M 1 := by
  simpa [rocOmegaK_eq_rocOmega] using thm_2_7 (V := V) M n

/-- **Corollary 2.5** (unlabeled, `main.tex:530-536`): `(M^ω)_p` is a solution of
`z = (M_{p, p^2} + M_{p, p^2} (M^*)_{p, ε} + M_{p, p}) z`. -/
theorem cor_2_5 (M : RocMatrix S n) :
    IsSolRocLinear.{u} M (rocOmega.{u} (V := V) M 1) :=
  thm_2_4 M

end Section2Omega

end Papers.arxiv_1701_08703
