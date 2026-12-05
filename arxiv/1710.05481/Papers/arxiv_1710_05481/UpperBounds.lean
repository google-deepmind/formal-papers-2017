module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suryajith Chillara, Nutan Limaye, Srikanth
   Srinivasan, "Small-depth Multilinear Formula Lower Bounds for Iterated Matrix Multiplication,
   with Applications", arXiv:1710.05481, https://arxiv.org/abs/1710.05481. Original paper
   copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1710_05481.DepthReduction
public import Papers.arxiv_1710_05481.MultilinearUpperBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt

/-!
# Characteristic-Zero Non-Multilinear Upper Bounds for `IMM_d`

This module formalizes Claim 8 (`clm:IMMt-GKKS`) and Lemma 7 (`lem:IMMgenubd`) of Chillara, Limaye,
and Srinivasan (`arXiv:1710.05481`), constructing depth-3 (`IsSigmaPiSigma 1`) formulas of size
`2 ^ (54 * √t)` and `(ΣΠ)^Δ Σ` formulas of size `2 ^ (81 * Δ * d ^ (1 / (2 * Δ)))` computing
`imm2Fin K d` over any characteristic-zero field `K`.

## Main results

* `Papers.arxiv_1710_05481.exists_depth3_imm2_entry` and
  `Papers.arxiv_1710_05481.exists_depth3_imm2`: **Claim 8 (`clm:IMMt-GKKS`)**.
* `Papers.arxiv_1710_05481.exists_general_formula_imm2`: **Lemma 7 (`lem:IMMgenubd`)**.
-/

public section

namespace Papers.arxiv_1710_05481

open Function MvPolynomial Cslib.Circuits Cslib.Circuits.Arithmetic

section Claim8AndLemma7

variable {K : Type*}

/-- Relabel variable inputs of a `SigmaPi` formula along `σ : Fin N₁ → Fin N₂`. -/
private def relabelFormula {N₁ N₂ : ℕ} (σ : Fin N₁ → Fin N₂) :
    SPFormula K N₁ → SPFormula K N₂
  | .input i => .input (σ i)
  | .gate op args => .gate op (fun j => relabelFormula σ (args j))

private theorem relabelFormula_nodeCount {N₁ N₂ : ℕ} (σ : Fin N₁ → Fin N₂)
    (F : SPFormula K N₁) : (relabelFormula σ F).nodeCount = F.nodeCount := by
  induction F with
  | input _ => rfl
  | gate op args ih =>
    simp only [relabelFormula, Formula.nodeCount_gate]
    congr 1
    exact Finset.sum_congr rfl fun j _ => ih j

private theorem relabelFormula_polynomial [CommSemiring K] {N₁ N₂ : ℕ} (σ : Fin N₁ → Fin N₂)
    (F : SPFormula K N₁) :
    (relabelFormula σ F).polynomial = MvPolynomial.rename σ F.polynomial := by
  induction F with
  | input i =>
    change MvPolynomial.X (σ i) = MvPolynomial.rename σ (MvPolynomial.X i)
    simp
  | gate op args ih =>
    cases op with
    | const a =>
      change MvPolynomial.C a = MvPolynomial.rename σ (MvPolynomial.C a)
      simp
    | mul m =>
      change (SPFormula.mul fun j => relabelFormula σ (args j)).polynomial =
        MvPolynomial.rename σ (SPFormula.mul args).polynomial
      simp only [SPFormula.polynomial_mul, map_prod]
      exact Finset.prod_congr rfl fun j _ => ih j
    | add m c =>
      change (SPFormula.add c fun j => relabelFormula σ (args j)).polynomial =
        MvPolynomial.rename σ (SPFormula.add c args).polynomial
      simp only [SPFormula.polynomial_add, map_sum, map_mul, MvPolynomial.rename_C]
      exact Finset.sum_congr rfl fun j _ => by rw [ih j]

private theorem relabelFormula_isLeaf {N₁ N₂ : ℕ} (σ : Fin N₁ → Fin N₂) {F : SPFormula K N₁}
    (h : IsLeaf F) : IsLeaf (relabelFormula σ F) := by
  cases F with
  | input _ => trivial
  | gate op _ => cases op <;> exact h

private theorem relabelFormula_isSigmaPiSigma {N₁ N₂ : ℕ} (σ : Fin N₁ → Fin N₂) :
    ∀ {k : ℕ} {F : SPFormula K N₁}, IsSigmaPiSigma k F → IsSigmaPiSigma k (relabelFormula σ F)
  | 0, .input _, h => by cases h
  | 0, .gate (.const _) _, h => by cases h
  | 0, .gate (.mul _) _, h => by cases h
  | 0, .gate (.add _ _) _, h => fun j => relabelFormula_isLeaf σ (h j)
  | k + 1, .input _, h => by cases h
  | k + 1, .gate (.const _) _, h => by cases h
  | k + 1, .gate (.mul _) _, h => by cases h
  | k + 1, .gate (.add _ _) args, h => fun j => by
    have hj := h j
    cases harg : args j with
    | input _ => rw [harg] at hj; cases hj
    | gate op' ch =>
      rw [harg] at hj
      cases op' with
      | const _ => cases hj
      | add _ _ => cases hj
      | mul m' =>
        change IsPiSigma k (relabelFormula σ (args j))
        rw [harg]
        exact ⟨hj.1, fun l => relabelFormula_isSigmaPiSigma σ (hj.2 l)⟩

/-- Merge a linear combination of (not necessarily multilinear) `(ΣΠ)^k Σ` formulas into a single
`(ΣΠ)^k Σ` formula by flattening their top sum gates. -/
private theorem exists_merge_sigmaPiSigma_general [CommSemiring K] {N k m : ℕ}
    (c : Fin m → K) (F : Fin m → SPFormula K N)
    (hF : ∀ j, IsSigmaPiSigma k (F j)) :
    ∃ G : SPFormula K N,
      IsSigmaPiSigma k G ∧
      G.polynomial = ∑ j, C (c j) * (F j).polynomial ∧
      G.nodeCount ≤ 1 + ∑ j, ((F j).nodeCount - 1) := by
  classical
  have htop : ∀ j : Fin m, ∃ (r : ℕ) (w : Fin r → K) (ch : Fin r → SPFormula K N),
      F j = SPFormula.add w ch := by
    intro j
    have hj := hF j
    cases hFj : F j with
    | input _ => rw [hFj] at hj; cases k <;> cases hj
    | gate op args =>
      rw [hFj] at hj
      cases op with
      | const _ => cases k <;> cases hj
      | mul _ => cases k <;> cases hj
      | add r w => exact ⟨r, w, args, rfl⟩
  choose r w ch hFeq using htop
  let idxType := Σ j : Fin m, Fin (r j)
  let e : Fin (Fintype.card idxType) ≃ idxType := (Fintype.equivFin idxType).symm
  let w' : Fin (Fintype.card idxType) → K := fun a => c (e a).1 * w (e a).1 (e a).2
  let ch' : Fin (Fintype.card idxType) → SPFormula K N := fun a => ch (e a).1 (e a).2
  let G : SPFormula K N := SPFormula.add w' ch'
  refine ⟨G, ?_, ?_, ?_⟩
  · cases k with
    | zero =>
      intro a
      have hja := hF (e a).1
      rw [hFeq (e a).1] at hja
      exact hja (e a).2
    | succ k' =>
      intro a
      have hja := hF (e a).1
      rw [hFeq (e a).1] at hja
      exact hja (e a).2
  · rw [SPFormula.polynomial_add]
    have hcomp := e.sum_comp (fun p : idxType =>
      MvPolynomial.C (c p.1 * w p.1 p.2) * (ch p.1 p.2).polynomial)
    rw [hcomp, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hFeq j, SPFormula.polynomial_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, mul_assoc]
  · simp only [G, SPFormula.add, Formula.nodeCount_gate, SigmaPiOp.arity]
    have hcomp := e.sum_comp (fun p : idxType => (ch p.1 p.2).nodeCount)
    rw [hcomp, Fintype.sum_sigma, add_comm]
    refine Nat.add_le_add_left ?_ 1
    refine Finset.sum_le_sum fun j _ => ?_
    rw [hFeq j, SPFormula.add, Formula.nodeCount_gate]
    simp

/-- Helper: `imm2BlockProdFin K d a len` equals the product of its `len` single-step matrices. -/
private theorem imm2BlockProdFin_eq_listProd_step [CommSemiring K] {d a len : ℕ}
    (hlen : 1 ≤ len) (hbd : a + len ≤ d) :
    imm2BlockProdFin K d a len =
      (List.ofFn fun s : Fin len => imm2BlockProdFin K d (a + s.val) 1).prod := by
  have h1 := imm2BlockProdFin_eq_listProd_blocks (K := K) (d := d) (a := a) (len := len)
    (B := 1) hlen le_rfl hbd
  have hnb : numBlocks len 1 = len := numBlocks_one len
  rw [h1]
  congr 1
  refine List.ext_getElem (by simp [hnb]) fun n hn1 hn2 => ?_
  simp only [List.length_ofFn] at hn2
  simp only [List.getElem_ofFn, blockStart_one, blockLen_one hn2]

/-- Helper: `a ≤ 2 ^ a` and `113 * a ^ 9 * 2 ^ (8 * a) + 1 ≤ 2 ^ (25 * a)` for `1 ≤ a`. -/
private theorem claim8_nat_bound {a : ℕ} (ha : 1 ≤ a) :
    1 + 2 ^ a * (1 + 2 ^ a * (2 * a) * (a * (a * 2 ^ a) * 2 ^ a + 1) ^ 3 * (4 * a ^ 2 + 3)) ≤
      2 ^ (25 * a) := by
  have ha_pow : a ≤ 2 ^ a := Nat.le_of_lt Nat.lt_two_pow_self
  have h1 : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by omega)
  have h2 : a * (a * 2 ^ a) * 2 ^ a + 1 ≤ 2 * a ^ 2 * 2 ^ (2 * a) := by
    have h4 : 2 ^ a * 2 ^ a = 2 ^ (2 * a) := by rw [← pow_add, two_mul]
    have ha2 : 1 ≤ a ^ 2 * 2 ^ (2 * a) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    nlinarith
  have h3 : (a * (a * 2 ^ a) * 2 ^ a + 1) ^ 3 ≤ 8 * a ^ 6 * 2 ^ (6 * a) := by
    calc (a * (a * 2 ^ a) * 2 ^ a + 1) ^ 3
        ≤ (2 * a ^ 2 * 2 ^ (2 * a)) ^ 3 := Nat.pow_le_pow_left h2 3
      _ = 8 * a ^ 6 * (2 ^ (2 * a)) ^ 3 := by ring
      _ = 8 * a ^ 6 * 2 ^ (6 * a) := by rw [← pow_mul]; congr 2; ring
  have h4 : 4 * a ^ 2 + 3 ≤ 7 * a ^ 2 := by nlinarith
  have h5 : 2 ^ a * (2 * a) * (a * (a * 2 ^ a) * 2 ^ a + 1) ^ 3 * (4 * a ^ 2 + 3) ≤
      112 * a ^ 9 * 2 ^ (7 * a) := by
    have hmul1 : (a * (a * 2 ^ a) * 2 ^ a + 1) ^ 3 * (4 * a ^ 2 + 3) ≤
        (8 * a ^ 6 * 2 ^ (6 * a)) * (7 * a ^ 2) := Nat.mul_le_mul h3 h4
    have hmul2 : 2 ^ a * (2 * a) * ((a * (a * 2 ^ a) * 2 ^ a + 1) ^ 3 * (4 * a ^ 2 + 3)) ≤
        2 ^ a * (2 * a) * ((8 * a ^ 6 * 2 ^ (6 * a)) * (7 * a ^ 2)) :=
      Nat.mul_le_mul_left _ hmul1
    have hpow7 : 2 ^ a * 2 ^ (6 * a) = 2 ^ (7 * a) := by
      rw [← pow_add]; congr 1; ring
    have heq : 2 ^ a * (2 * a) * ((8 * a ^ 6 * 2 ^ (6 * a)) * (7 * a ^ 2)) =
        112 * a ^ 9 * 2 ^ (7 * a) := by
      calc 2 ^ a * (2 * a) * ((8 * a ^ 6 * 2 ^ (6 * a)) * (7 * a ^ 2))
          = 112 * a ^ 9 * (2 ^ a * 2 ^ (6 * a)) := by ring
        _ = 112 * a ^ 9 * 2 ^ (7 * a) := by rw [hpow7]
    linarith
  have h6 : 1 + 2 ^ a * (1 + 2 ^ a * (2 * a) * (a * (a * 2 ^ a) * 2 ^ a + 1) ^ 3 *
      (4 * a ^ 2 + 3)) ≤ 114 * a ^ 9 * 2 ^ (8 * a) := by
    have hpow8 : 2 ^ a * 2 ^ (7 * a) = 2 ^ (8 * a) := by rw [← pow_add]; congr 1; ring
    have hge1 : 1 ≤ a ^ 9 * 2 ^ (8 * a) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hmul : 2 ^ a * (1 + 112 * a ^ 9 * 2 ^ (7 * a)) =
        2 ^ a + 112 * a ^ 9 * 2 ^ (8 * a) := by
      calc 2 ^ a * (1 + 112 * a ^ 9 * 2 ^ (7 * a))
          = 2 ^ a + 112 * a ^ 9 * (2 ^ a * 2 ^ (7 * a)) := by ring
        _ = 2 ^ a + 112 * a ^ 9 * 2 ^ (8 * a) := by rw [hpow8]
    have hle2a : 2 ^ a ≤ a ^ 9 * 2 ^ (8 * a) := by
      have h1' : 2 ^ a ≤ 2 ^ (8 * a) := Nat.pow_le_pow_right (by omega) (by omega)
      have ha9 : 1 ≤ a ^ 9 := Nat.one_le_pow 9 a ha
      nlinarith
    have hstep1 : 2 ^ a * (1 + 2 ^ a * (2 * a) * (a * (a * 2 ^ a) * 2 ^ a + 1) ^ 3 *
        (4 * a ^ 2 + 3)) ≤ 2 ^ a * (1 + 112 * a ^ 9 * 2 ^ (7 * a)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left h5 1)
    calc 1 + 2 ^ a * (1 + 2 ^ a * (2 * a) * (a * (a * 2 ^ a) * 2 ^ a + 1) ^ 3 *
            (4 * a ^ 2 + 3))
        ≤ 1 + 2 ^ a * (1 + 112 * a ^ 9 * 2 ^ (7 * a)) := Nat.add_le_add_left hstep1 1
      _ = 1 + (2 ^ a + 112 * a ^ 9 * 2 ^ (8 * a)) := by rw [hmul]
      _ ≤ a ^ 9 * 2 ^ (8 * a) + (a ^ 9 * 2 ^ (8 * a) + 112 * a ^ 9 * 2 ^ (8 * a)) :=
          Nat.add_le_add hge1 (Nat.add_le_add_right hle2a _)
      _ = 114 * a ^ 9 * 2 ^ (8 * a) := by ring
  refine h6.trans ?_
  have h114 : 114 ≤ 2 ^ (7 * a) := by
    calc 114 ≤ 2 ^ 7 := by decide
      _ ≤ 2 ^ (7 * a) := Nat.pow_le_pow_right (by omega) (by omega)
  have ha9 : a ^ 9 ≤ 2 ^ (9 * a) := by
    calc a ^ 9 ≤ (2 ^ a) ^ 9 := Nat.pow_le_pow_left ha_pow 9
      _ = 2 ^ (9 * a) := by rw [← pow_mul]; congr 1; ring
  calc 114 * a ^ 9 * 2 ^ (8 * a)
      ≤ 2 ^ (7 * a) * 2 ^ (9 * a) * 2 ^ (8 * a) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul h114 ha9)
    _ = 2 ^ (24 * a) := by rw [← pow_add, ← pow_add]; congr 1; ring
    _ ≤ 2 ^ (25 * a) := Nat.pow_le_pow_right (by omega) (by omega)

/-- **Claim 8 (`clm:IMMt-GKKS`, matrix entry form)**: over any field `K` of characteristic zero,
for any `t ≥ 1` and `(u, v) : Fin 2 × Fin 2`, the `(u, v)` entry of `imm2MatProd K t` has a
depth-3 (`IsSigmaPiSigma 1`) formula of size at most `2 ^ (25 * ⌈√t⌉)`. -/
theorem exists_depth3_imm2_entry [Field K] [CharZero K] {t : ℕ} (ht : 1 ≤ t) (u v : Fin 2) :
    ∃ F : SPFormula K (4 * t),
      IsSigmaPiSigma 1 F ∧
      F.polynomial = imm2MatProdFin K t u v ∧
      F.nodeCount ≤ 2 ^ (25 * Nat.ceil (Real.sqrt (t : ℝ))) := by
  classical
  let a : ℕ := Nat.ceil (Real.sqrt (t : ℝ))
  have ha1 : 1 ≤ a := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (t : ℝ) := by
      rw [Real.one_le_sqrt]; exact_mod_cast ht
    have h2 : (1 : ℝ) ≤ a := h1.trans (Nat.le_ceil _)
    exact_mod_cast h2
  have ht_le_a2 : t ≤ a ^ 2 := by
    have h1 : (t : ℝ) = (Real.sqrt (t : ℝ)) ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg t)).symm
    have h2 : (Real.sqrt (t : ℝ)) ^ 2 ≤ (a : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) (Nat.le_ceil _) 2
    rw [← h1] at h2
    exact_mod_cast h2
  let r := numBlocks t a
  have hr1 : 1 ≤ r := numBlocks_pos ht ha1
  have hra : r ≤ a := numBlocks_le ha1 (by simpa [sq] using ht_le_a2)
  -- Express each summand `p : Fin (r - 1) → Fin 2` as a product of `a` depth-2 `ΣΠ` polynomials
  -- of degree `a`, then apply GKKS depth-4-to-3 (`exists_depth3_of_product_of_sigmaPi`).
  have hp_ex : ∀ p : Fin (r - 1) → Fin 2,
      ∃ F : SPFormula K (4 * t),
        IsSigmaPiSigma 1 F ∧
        F.polynomial = ∏ j : Fin r,
          imm2BlockProdFin K t (blockStart 0 a j.val) (blockLen t a j.val)
            (pathLeft u p j) (pathRight v p j) ∧
        F.nodeCount ≤ 1 + 2 ^ a * (2 * a) * (a * (a * 2 ^ a) * 2 ^ a + 1) ^ 3 * (4 * t + 3) := by
    intro p
    let mFn : Fin a → ℕ := fun i =>
      if hi : i.val < r then 2 ^ (blockLen t a i.val - 1) else 1
    let ℓFn : ∀ i : Fin a, Fin (mFn i) → Fin a → MvPolynomial (Fin (4 * t)) K := fun i idx s =>
      if hi : i.val < r then
        let len_i := blockLen t a i.val
        let st_i := blockStart 0 a i.val
        if hs : s.val < len_i then
          let ePath := (Fintype.equivFinOfCardEq
            (by simp : Fintype.card (Fin (len_i - 1) → Fin 2) = 2 ^ (len_i - 1))).symm
          let q := ePath (Fin.cast (by simp [mFn, hi, len_i]) idx)
          let u_i := pathLeft u p ⟨i.val, hi⟩
          let v_i := pathRight v p ⟨i.val, hi⟩
          have hbd : st_i + s.val < t := by
            have h1 : st_i + len_i ≤ t := by
              rw [blockStart_add_blockLen ha1 hi]
              exact (Nat.zero_add _).le.trans (min_le_right _ _)
            omega
          MvPolynomial.X ((imm2VarEquiv t).symm (⟨st_i + s.val, hbd⟩,
            pathLeft u_i q ⟨s.val, hs⟩, pathRight v_i q ⟨s.val, hs⟩))
        else 1
      else 1
    have hdeg : ∀ i idx s, (ℓFn i idx s).totalDegree ≤ 1 := by
      intro i idx s
      dsimp only [ℓFn]
      split_ifs
      · rw [MvPolynomial.totalDegree_X]
      · simp
      · simp
    obtain ⟨F, hF_sig, hF_poly, hF_nc⟩ :=
      exists_depth3_of_product_of_sigmaPi ha1 mFn ℓFn hdeg
    refine ⟨F, hF_sig, ?_, ?_⟩
    · rw [hF_poly]
      have hfactor : ∀ i : Fin a,
          (∑ idx : Fin (mFn i), ∏ s : Fin a, ℓFn i idx s) =
            if hi : i.val < r then
              imm2BlockProdFin K t (blockStart 0 a i.val) (blockLen t a i.val)
                (pathLeft u p ⟨i.val, hi⟩) (pathRight v p ⟨i.val, hi⟩)
            else 1 := by
        intro i
        by_cases hi : i.val < r
        · simp only [hi, ↓reduceDIte]
          let len_i := blockLen t a i.val
          let st_i := blockStart 0 a i.val
          have hlen1 : 1 ≤ len_i := blockLen_pos ha1 hi
          have hlen_le : len_i ≤ a := blockLen_le
          have hbd_i : st_i + len_i ≤ t := by
            rw [blockStart_add_blockLen ha1 hi]
            exact (Nat.zero_add _).le.trans (min_le_right _ _)
          have hblock_eq : imm2BlockProdFin K t st_i len_i
                (pathLeft u p ⟨i.val, hi⟩) (pathRight v p ⟨i.val, hi⟩) =
              ∑ q : Fin (len_i - 1) → Fin 2,
                ∏ s : Fin len_i,
                  MvPolynomial.X ((imm2VarEquiv t).symm (⟨st_i + s.val, by omega⟩,
                    pathLeft (pathLeft u p ⟨i.val, hi⟩) q s,
                    pathRight (pathRight v p ⟨i.val, hi⟩) q s)) := by
            rw [imm2BlockProdFin_eq_listProd_step hlen1 hbd_i, listProd_matrix_apply hlen1]
            refine Finset.sum_congr rfl fun q _ => Finset.prod_congr rfl fun s _ => ?_
            exact imm2BlockProdFin_one_apply (by omega) _ _
          rw [hblock_eq]
          have hm_eq : mFn i = 2 ^ (len_i - 1) := by simp [mFn, hi, len_i]
          let ePath := (Fintype.equivFinOfCardEq
            (by simp : Fintype.card (Fin (len_i - 1) → Fin 2) = 2 ^ (len_i - 1))).symm
          let eCast : Fin (mFn i) ≃ Fin (2 ^ (len_i - 1)) := finCongr hm_eq
          rw [← (eCast.trans ePath).sum_comp fun q : Fin (len_i - 1) → Fin 2 =>
            ∏ s : Fin len_i,
              MvPolynomial.X ((imm2VarEquiv t).symm (⟨st_i + s.val, by omega⟩,
                pathLeft (pathLeft u p ⟨i.val, hi⟩) q s,
                pathRight (pathRight v p ⟨i.val, hi⟩) q s))]
          refine Finset.sum_congr rfl fun idx _ => ?_
          have hprod_split :
              (∏ s : Fin a, ℓFn i idx s) =
                ∏ s ∈ Finset.univ.filter (fun s : Fin a => s.val < len_i), ℓFn i idx s := by
            rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
              (fun s : Fin a => s.val < len_i)]
            have h1 : ∏ s ∈ Finset.univ.filter (fun s : Fin a => ¬s.val < len_i),
                ℓFn i idx s = 1 :=
              Finset.prod_eq_one fun s hs => by
                have hns := (Finset.mem_filter.mp hs).2
                simp [ℓFn, hi, hns, len_i]
            rw [h1, mul_one]
          rw [hprod_split]
          refine Finset.prod_bij (fun (s : Fin a) hs =>
              (⟨s.val, (Finset.mem_filter.mp hs).2⟩ : Fin len_i)) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro s₁ _ s₂ _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
          · intro s _
            exact ⟨⟨s.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.isLt⟩, rfl⟩
          · intro s hs
            have hlt : s.val < len_i := (Finset.mem_filter.mp hs).2
            simp only [ℓFn, hi, len_i, hlt, ↓reduceDIte, eCast, Equiv.trans_apply, finCongr_apply]
            rfl
        · simp only [hi, ↓reduceDIte]
          have hm_eq : mFn i = 1 := by simp [mFn, hi]
          have h1 : ∀ idx : Fin (mFn i), ∏ s : Fin a, ℓFn i idx s = 1 := fun idx =>
            Finset.prod_eq_one fun s _ => by simp [ℓFn, hi]
          simp [h1, hm_eq]
      simp_rw [hfactor]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin a => i.val < r)]
      have htail : ∏ i ∈ Finset.univ.filter (fun i : Fin a => ¬i.val < r),
          (if hi : i.val < r then
            imm2BlockProdFin K t (blockStart 0 a i.val) (blockLen t a i.val)
              (pathLeft u p ⟨i.val, hi⟩) (pathRight v p ⟨i.val, hi⟩)
          else 1) = 1 :=
        Finset.prod_eq_one fun i hi => by simp [(Finset.mem_filter.mp hi).2]
      rw [htail, mul_one]
      refine Finset.prod_bij (fun (i : Fin a) hi =>
          (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin r)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ _ i₂ _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
      · intro j _
        exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩
      · intro i hi
        have hlt : i.val < r := (Finset.mem_filter.mp hi).2
        simp [hlt]
    · refine hF_nc.trans ?_
      have hM_le : ∑ i : Fin a, mFn i ≤ a * 2 ^ a := by
        refine (Finset.sum_le_card_nsmul Finset.univ _ (2 ^ a) fun i _ => ?_).trans (by simp)
        dsimp only [mFn]
        split_ifs with hi
        · exact Nat.pow_le_pow_right (by omega)
            (by have := blockLen_le (len := t) (B := a) (j := i.val); omega)
        · exact Nat.one_le_pow a 2 (by omega)
      gcongr
  choose Fp hFp_sig hFp_poly hFp_nc using hp_ex
  let eP := (Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin (r - 1) → Fin 2) =
    2 ^ (r - 1))).symm
  obtain ⟨F, hF_sig, hF_poly, hF_nc⟩ :=
    exists_merge_sigmaPiSigma_general (K := K) (k := 1) (m := 2 ^ (r - 1))
      (fun _ => (1 : K)) (fun idx => Fp (eP idx)) (fun idx => hFp_sig _)
  refine ⟨F, hF_sig, ?_, ?_⟩
  · rw [← imm2BlockProdFin_full, imm2BlockProdFin_eq_listProd_blocks ht ha1 (by omega),
      listProd_matrix_apply hr1, hF_poly]
    simp only [map_one, one_mul]
    rw [eP.sum_comp fun p => (Fp p).polynomial]
    exact Finset.sum_congr rfl fun p _ => hFp_poly p
  · refine hF_nc.trans ?_
    have hsum_le : ∑ idx : Fin (2 ^ (r - 1)), ((Fp (eP idx)).nodeCount - 1) ≤
        2 ^ (r - 1) * (1 + 2 ^ a * (2 * a) * (a * (a * 2 ^ a) * 2 ^ a + 1) ^ 3 * (4 * t + 3)) :=
      (Finset.sum_le_card_nsmul Finset.univ _ _ fun idx _ =>
        (Nat.sub_le _ 1).trans (hFp_nc _)).trans (by simp)
    have hpow_le : 2 ^ (r - 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) (by omega)
    have h4t : 4 * t + 3 ≤ 4 * a ^ 2 + 3 := by omega
    have h1 : 1 + 2 ^ (r - 1) * (1 + 2 ^ a * (2 * a) * (a * (a * 2 ^ a) * 2 ^ a + 1) ^ 3 *
        (4 * t + 3)) ≤
        1 + 2 ^ a * (1 + 2 ^ a * (2 * a) * (a * (a * 2 ^ a) * 2 ^ a + 1) ^ 3 *
          (4 * a ^ 2 + 3)) := by
      gcongr
    exact (Nat.add_le_add_left hsum_le 1).trans (h1.trans (claim8_nat_bound ha1))

/-- **Claim 8 (`clm:IMMt-GKKS`)**: over any field `K` of characteristic zero, for any `t ≥ 1`,
`imm2Fin K t` has a depth-3 (`IsSigmaPiSigma 1`) formula of size at most `2 ^ (54 * √t)`. -/
theorem exists_depth3_imm2 [Field K] [CharZero K] {t : ℕ} (ht : 1 ≤ t) :
    ∃ F : SPFormula K (4 * t),
      IsSigmaPiSigma 1 F ∧
      F.polynomial = imm2Fin K t ∧
      (F.nodeCount : ℝ) ≤ (2 : ℝ) ^ (54 * Real.sqrt (t : ℝ)) := by
  obtain ⟨F0, hF0_sig, hF0_poly, hF0_nc⟩ := exists_depth3_imm2_entry (K := K) ht 0 0
  obtain ⟨F1, hF1_sig, hF1_poly, hF1_nc⟩ := exists_depth3_imm2_entry (K := K) ht 0 1
  obtain ⟨F, hF_sig, hF_poly, hF_nc⟩ :=
    exists_merge_sigmaPiSigma_general (K := K) (k := 1) (m := 2) (fun _ => (1 : K))
      (fun j => if j = 0 then F0 else F1)
      (fun j => by fin_cases j <;> simp [hF0_sig, hF1_sig])
  refine ⟨F, hF_sig, ?_, ?_⟩
  · rw [hF_poly, Fin.sum_univ_two, imm2Fin_eq_matProdFin]
    simp [hF0_poly, hF1_poly]
  · let a := Nat.ceil (Real.sqrt (t : ℝ))
    have ha1 : 1 ≤ a := by
      have h1 : (1 : ℝ) ≤ Real.sqrt (t : ℝ) := by rw [Real.one_le_sqrt]; exact_mod_cast ht
      exact_mod_cast h1.trans (Nat.le_ceil _)
    have hnc_nat : F.nodeCount ≤ 2 ^ (27 * a) := by
      rw [Fin.sum_univ_two] at hF_nc
      simp only [↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff] at hF_nc
      have h2 : 1 + (2 ^ (25 * a) + 2 ^ (25 * a)) ≤ 4 * 2 ^ (25 * a) := by
        have hpos : 1 ≤ 2 ^ (25 * a) := Nat.one_le_pow _ 2 (by omega)
        omega
      have h3 : 4 * 2 ^ (25 * a) ≤ 2 ^ (27 * a) := by
        calc 4 * 2 ^ (25 * a) = 2 ^ 2 * 2 ^ (25 * a) := by norm_num
          _ = 2 ^ (2 + 25 * a) := by rw [← pow_add]
          _ ≤ 2 ^ (27 * a) := Nat.pow_le_pow_right (by omega) (by omega)
      change F0.nodeCount ≤ 2 ^ (25 * a) at hF0_nc
      change F1.nodeCount ≤ 2 ^ (25 * a) at hF1_nc
      omega
    have ha_le : (a : ℝ) ≤ 2 * Real.sqrt (t : ℝ) := by
      have h1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg (t : ℝ))
      have h2 : (1 : ℝ) ≤ Real.sqrt (t : ℝ) := by rw [Real.one_le_sqrt]; exact_mod_cast ht
      linarith
    have hcast : (F.nodeCount : ℝ) ≤ (2 : ℝ) ^ ((27 * a : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hnc_nat
    refine hcast.trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
    push_cast
    linarith

/-- Substitute `IsSigmaPiSigma k` formulas `H : Fin N' → SPFormula K N` into a depth-3
(`IsSigmaPiSigma 1`) formula `G : SPFormula K N'`, merging adjacent `Σ` layers to produce an
`IsSigmaPiSigma (k + 1)` formula of size at most `G.nodeCount * S`. -/
private theorem substDepth3 [CommSemiring K] {N' N k S : ℕ}
    (G : SPFormula K N') (hG : IsSigmaPiSigma 1 G)
    (H : Fin N' → SPFormula K N)
    (hH_sig : ∀ v, IsSigmaPiSigma k (H v))
    (hH_nc : ∀ v, (H v).nodeCount ≤ S)
    (hS : 2 * k + 2 ≤ S) :
    ∃ F : SPFormula K N,
      IsSigmaPiSigma (k + 1) F ∧
      F.polynomial = MvPolynomial.aeval (fun v => (H v).polynomial) G.polynomial ∧
      F.nodeCount ≤ G.nodeCount * S := by
  have hS1 : 1 ≤ S := by omega
  cases G with
  | input _ => cases hG
  | gate op args =>
    cases op with
    | const _ => cases hG
    | mul _ => cases hG
    | add m c =>
      have hpi_ex : ∀ j : Fin m,
          ∃ P : SPFormula K N,
            IsPiSigma k P ∧
            P.polynomial =
              MvPolynomial.aeval (fun v => (H v).polynomial) (SPFormula.polynomial (args j)) ∧
            P.nodeCount ≤ (args j).nodeCount * S := by
        intro j
        have hj := hG j
        cases harg : args j with
        | input _ => rw [harg] at hj; cases hj
        | gate op' ch =>
          rw [harg] at hj
          cases op' with
          | const _ => cases hj
          | add _ _ => cases hj
          | mul r =>
            have hbot_ex : ∀ l : Fin r,
                ∃ Q : SPFormula K N,
                  IsSigmaPiSigma k Q ∧
                  Q.polynomial =
                    MvPolynomial.aeval (fun v => (H v).polynomial) (SPFormula.polynomial (ch l)) ∧
                  Q.nodeCount ≤ (ch l).nodeCount * S := by
              intro l
              have hl := hj.2 l
              cases hchl : ch l with
              | input _ => rw [hchl] at hl; cases hl
              | gate op'' leaves =>
                rw [hchl] at hl
                cases op'' with
                | const _ => cases hl
                | mul _ => cases hl
                | add m' c' =>
                  let subLeaf : Fin m' → SPFormula K N := fun q =>
                    match leaves q with
                    | .input v => H v
                    | .gate (.const a) _ => padLeafFormula k (SPFormula.const a)
                    | _ => padLeafFormula k (SPFormula.const 0)
                  have hsub_spec : ∀ q : Fin m',
                      IsSigmaPiSigma k (subLeaf q) ∧
                      (subLeaf q).polynomial =
                        MvPolynomial.aeval (fun v => (H v).polynomial)
                          (SPFormula.polynomial (leaves q)) ∧
                      (subLeaf q).nodeCount ≤ S := by
                    intro q
                    have hq := hl q
                    cases hlv : leaves q with
                    | input v =>
                      simp only [subLeaf, hlv]
                      exact ⟨hH_sig v, by simp, hH_nc v⟩
                    | gate op3 _ =>
                      rw [hlv] at hq
                      cases op3 with
                      | mul _ => cases hq
                      | add _ _ => cases hq
                      | const a =>
                        simp only [subLeaf, hlv]
                        obtain ⟨hsig', hpoly', -, -, hnc'⟩ :=
                          padLeafFormula_spec (K := K) k (L := SPFormula.const a) trivial
                        refine ⟨hsig', ?_, hnc'.le.trans hS⟩
                        rw [hpoly']
                        change MvPolynomial.C a =
                          MvPolynomial.aeval _ (SPFormula.const a).polynomial
                        simp
                  obtain ⟨Q, hQ_sig, hQ_poly, hQ_nc⟩ :=
                    exists_merge_sigmaPiSigma_general (K := K) (k := k) (m := m') c'
                      subLeaf (fun q => (hsub_spec q).1)
                  refine ⟨Q, hQ_sig, ?_, ?_⟩
                  · rw [hQ_poly]
                    change _ = MvPolynomial.aeval _ (SPFormula.add c' leaves).polynomial
                    rw [SPFormula.polynomial_add, map_sum]
                    refine Finset.sum_congr rfl fun q _ => ?_
                    rw [map_mul, MvPolynomial.aeval_C, (hsub_spec q).2.1]
                    rfl
                  · refine hQ_nc.trans ?_
                    have hsum : ∑ q : Fin m', ((subLeaf q).nodeCount - 1) ≤ m' * S :=
                      (Finset.sum_le_card_nsmul Finset.univ _ S
                        fun q _ => (Nat.sub_le _ 1).trans (hsub_spec q).2.2).trans (by simp)
                    have hnc_ch : (SPFormula.add c' leaves).nodeCount ≥ m' + 1 := by
                      simp only [SPFormula.add, Formula.nodeCount_gate, SigmaPiOp.arity]
                      have h1 : m' ≤ ∑ q : Fin m', (leaves q).nodeCount := by
                        calc m' = ∑ _ : Fin m', 1 := by simp
                          _ ≤ ∑ q : Fin m', (leaves q).nodeCount :=
                            Finset.sum_le_sum fun q _ => Formula.nodeCount_pos (leaves q)
                      omega
                    change (SPFormula.add c' leaves).nodeCount * S ≥ _
                    nlinarith
            choose Qsub hQ_sig hQ_poly hQ_nc using hbot_ex
            refine ⟨SPFormula.mul Qsub, ⟨hj.1, hQ_sig⟩, ?_, ?_⟩
            · change (SPFormula.mul Qsub).polynomial =
                MvPolynomial.aeval _ (SPFormula.mul ch).polynomial
              rw [SPFormula.polynomial_mul, SPFormula.polynomial_mul, map_prod]
              exact Finset.prod_congr rfl fun l _ => hQ_poly l
            · simp only [SPFormula.mul, Formula.nodeCount_gate, SigmaPiOp.arity]
              have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin r)))
                fun l _ => hQ_nc l
              rw [← Finset.sum_mul] at hsum
              nlinarith
      choose Psub hP_pi hP_poly hP_nc using hpi_ex
      refine ⟨SPFormula.add c Psub, hP_pi, ?_, ?_⟩
      · change (SPFormula.add c Psub).polynomial =
          MvPolynomial.aeval _ (SPFormula.add c args).polynomial
        rw [SPFormula.polynomial_add, SPFormula.polynomial_add, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, MvPolynomial.aeval_C, hP_poly j]
        rfl
      · simp only [SPFormula.add, Formula.nodeCount_gate, SigmaPiOp.arity]
        have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m)))
          fun j _ => hP_nc j
        rw [← Finset.sum_mul] at hsum
        nlinarith

/-- Recursive `(ΣΠ)^k Σ` formula construction over characteristic zero for any contiguous block
`imm2BlockProdFin K d a len` (`1 ≤ k`, `1 ≤ len ≤ t ^ k`). -/
private theorem exists_general_formula_block [Field K] [CharZero K] {d t : ℕ} (ht : 1 ≤ t) :
    ∀ (k : ℕ) (_ : 1 ≤ k) (a len : ℕ) (_ : 1 ≤ len) (_ : len ≤ t ^ k) (_ : a + len ≤ d)
      (u v : Fin 2),
      ∃ F : SPFormula K (4 * d),
        IsSigmaPiSigma k F ∧
        F.polynomial = imm2BlockProdFin K d a len u v ∧
        F.nodeCount ≤ (2 ^ (25 * Nat.ceil (Real.sqrt (t : ℝ)))) ^ k
  | 0, hk, _, _, _, _, _, _, _ => by omega
  | 1, _, a, len, hlen, hle, hbound, u, v => by
    have hlen_le_t : len ≤ t := by simpa using hle
    obtain ⟨G, hG_sig, hG_poly, hG_nc⟩ := exists_depth3_imm2_entry (K := K) hlen u v
    let σ : Fin (4 * len) → Fin (4 * d) := fun idx =>
      let p := imm2VarEquiv len idx
      (imm2VarEquiv d).symm (⟨a + p.1.val, by omega⟩, p.2.1, p.2.2)
    refine ⟨relabelFormula σ G, relabelFormula_isSigmaPiSigma σ hG_sig, ?_, ?_⟩
    · rw [relabelFormula_polynomial, hG_poly, ← imm2BlockProdFin_full,
        imm2BlockProdFin_eq_listProd_step hlen (by omega),
        imm2BlockProdFin_eq_listProd_step hlen hbound]
      have hrename_step : ∀ s : Fin len,
          (imm2BlockProdFin K len s.val 1).map (MvPolynomial.rename σ) =
            imm2BlockProdFin K d (a + s.val) 1 := by
        intro s; ext u' v'
        simp only [Matrix.map_apply, imm2BlockProdFin_one_apply s.isLt,
          imm2BlockProdFin_one_apply (by omega : a + s.val < d), MvPolynomial.rename_X, σ,
          Equiv.apply_symm_apply]
      have hmap := congrArg (fun M : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin (4 * d)) K) =>
          M u v) (matrix_map_list_prod (MvPolynomial.rename σ).toRingHom
            (List.ofFn fun s : Fin len => imm2BlockProdFin K len s.val 1))
      simpa [List.map_ofFn, Function.comp_def, hrename_step, Matrix.map_apply] using hmap
    · rw [relabelFormula_nodeCount, pow_one]
      refine hG_nc.trans (Nat.pow_le_pow_right (by omega) ?_)
      have hsqrt : Real.sqrt (len : ℝ) ≤ Real.sqrt (t : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast hlen_le_t)
      have hceil : Nat.ceil (Real.sqrt (len : ℝ)) ≤ Nat.ceil (Real.sqrt (t : ℝ)) :=
        Nat.ceil_mono hsqrt
      omega
  | k + 2, _, a, len, hlen, hle, hbound, u, v => by
    let B := t ^ (k + 1)
    have hB : 1 ≤ B := Nat.one_le_pow (k + 1) t ht
    let r := numBlocks len B
    have hr1 : 1 ≤ r := numBlocks_pos hlen hB
    have hrt : r ≤ t := numBlocks_le hB (by simpa [B, pow_succ', mul_comm] using hle)
    obtain ⟨G, hG_sig, hG_poly, hG_nc⟩ := exists_depth3_imm2_entry (K := K) hr1 u v
    have hsub_ex : ∀ idx : Fin (4 * r),
        ∃ F : SPFormula K (4 * d),
          IsSigmaPiSigma (k + 1) F ∧
          F.polynomial =
            imm2BlockProdFin K d (blockStart a B (imm2VarEquiv r idx).1.val)
              (blockLen len B (imm2VarEquiv r idx).1.val)
              (imm2VarEquiv r idx).2.1 (imm2VarEquiv r idx).2.2 ∧
          F.nodeCount ≤ (2 ^ (25 * Nat.ceil (Real.sqrt (t : ℝ)))) ^ (k + 1) := by
      intro idx
      let p := imm2VarEquiv r idx
      have hlen_j : 1 ≤ blockLen len B p.1.val := blockLen_pos hB p.1.isLt
      have hbd_j : blockStart a B p.1.val + blockLen len B p.1.val ≤ d := by
        rw [blockStart_add_blockLen hB p.1.isLt]
        exact (Nat.add_le_add_left (min_le_right _ _) a).trans hbound
      exact exists_general_formula_block ht (k + 1) (by omega)
        (blockStart a B p.1.val) (blockLen len B p.1.val) hlen_j blockLen_le hbd_j p.2.1 p.2.2
    choose H hH_sig hH_poly hH_nc using hsub_ex
    let base := 2 ^ (25 * Nat.ceil (Real.sqrt (t : ℝ)))
    have hbase : 4 ≤ base := by
      have ha1 : 1 ≤ Nat.ceil (Real.sqrt (t : ℝ)) := by
        have h1 : (1 : ℝ) ≤ Real.sqrt (t : ℝ) := by rw [Real.one_le_sqrt]; exact_mod_cast ht
        exact_mod_cast h1.trans (Nat.le_ceil _)
      have : 2 ^ 2 ≤ 2 ^ (25 * Nat.ceil (Real.sqrt (t : ℝ))) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hS_ge : 2 * (k + 1) + 2 ≤ base ^ (k + 1) := by
      have hpow4 : ∀ n : ℕ, 1 ≤ n → 2 * n + 2 ≤ 4 ^ n := fun n hn => by
        induction n with
        | zero => omega
        | succ n ihn =>
          cases n with
          | zero => decide
          | succ m =>
            have h1 := ihn (by omega)
            have : 4 ^ (m + 2) = 4 * 4 ^ (m + 1) := by ring
            omega
      exact (hpow4 (k + 1) (by omega)).trans (Nat.pow_le_pow_left hbase _)
    obtain ⟨F, hF_sig, hF_poly, hF_nc⟩ :=
      substDepth3 G hG_sig H hH_sig hH_nc hS_ge
    refine ⟨F, hF_sig, ?_, ?_⟩
    · rw [hF_poly, hG_poly, ← imm2BlockProdFin_full,
        imm2BlockProdFin_eq_listProd_step hr1 (by omega),
        imm2BlockProdFin_eq_listProd_blocks hlen hB hbound]
      have haeval_step : ∀ j : Fin r,
          (imm2BlockProdFin K r j.val 1).map (MvPolynomial.aeval fun v => (H v).polynomial) =
            imm2BlockProdFin K d (blockStart a B j.val) (blockLen len B j.val) := by
        intro j; ext u' v'
        simp only [Matrix.map_apply, imm2BlockProdFin_one_apply j.isLt, MvPolynomial.aeval_X,
          hH_poly, Equiv.apply_symm_apply]
      have hmap := congrArg (fun M : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin (4 * d)) K) =>
          M u v) (matrix_map_list_prod (MvPolynomial.aeval fun v => (H v).polynomial).toRingHom
            (List.ofFn fun j : Fin r => imm2BlockProdFin K r j.val 1))
      simpa [List.map_ofFn, Function.comp_def, haeval_step, Matrix.map_apply] using hmap
    · refine hF_nc.trans ?_
      have hG_le : G.nodeCount ≤ base := by
        refine hG_nc.trans (Nat.pow_le_pow_right (by omega) ?_)
        have hsqrt : Real.sqrt (r : ℝ) ≤ Real.sqrt (t : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast hrt)
        have hceil : Nat.ceil (Real.sqrt (r : ℝ)) ≤ Nat.ceil (Real.sqrt (t : ℝ)) :=
          Nat.ceil_mono hsqrt
        omega
      change G.nodeCount * base ^ (k + 1) ≤ base ^ (k + 2)
      conv_rhs => rw [pow_succ']
      exact Nat.mul_le_mul_right _ hG_le

/-- **Lemma 7 (`lem:IMMgenubd`)**: over any field `K` of characteristic zero, for any `2 ≤ d` and
`1 ≤ Δ ≤ log₂ d`, `imm2Fin K d` has a `(ΣΠ)^Δ Σ` formula of size at most
`2 ^ (81 * Δ * d ^ (1 / (2 * Δ)))`. -/
theorem exists_general_formula_imm2 [Field K] [CharZero K] {d Δ : ℕ}
    (hd : 2 ≤ d) (hΔ : 1 ≤ Δ) (hΔlog : (Δ : ℝ) ≤ Real.logb 2 d) :
    ∃ F : SPFormula K (4 * d),
      IsSigmaPiSigma Δ F ∧
      F.polynomial = imm2Fin K d ∧
      (F.nodeCount : ℝ) ≤ (2 : ℝ) ^ (81 * (Δ : ℝ) * (d : ℝ) ^ ((1 : ℝ) / (2 * Δ))) := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hΔ_pos : (0 : ℝ) < Δ := by positivity
  have h2le : (2 : ℝ) ≤ (d : ℝ) ^ ((1 : ℝ) / Δ) := by
    have hlog : (Δ : ℝ) * Real.log 2 ≤ Real.log d := by
      have h1 := (le_div_iff₀ (Real.log_pos one_lt_two)).mp hΔlog
      linarith
    have hdiv : Real.log 2 ≤ Real.log d / Δ := (le_div_iff₀ hΔ_pos).mpr (by linarith)
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log two_pos).symm
      _ ≤ Real.exp (Real.log d / Δ) := Real.exp_le_exp.mpr hdiv
      _ = Real.exp (Real.log d * (1 / Δ)) := by ring_nf
      _ = (d : ℝ) ^ ((1 : ℝ) / Δ) := by rw [Real.rpow_def_of_pos hd_pos]
  let t : ℕ := Nat.ceil ((d : ℝ) ^ ((1 : ℝ) / Δ))
  have ht1 : 1 ≤ t := by
    have : (1 : ℝ) ≤ t := (by linarith : (1 : ℝ) ≤ (d : ℝ) ^ ((1 : ℝ) / Δ)).trans (Nat.le_ceil _)
    exact_mod_cast this
  have hd_le_tpow : d ≤ t ^ Δ := by
    have h1 : (d : ℝ) = ((d : ℝ) ^ ((1 : ℝ) / Δ)) ^ Δ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le, one_div_mul_cancel hΔ_pos.ne',
        Real.rpow_one]
    have h2 : ((d : ℝ) ^ ((1 : ℝ) / Δ)) ^ Δ ≤ (t : ℝ) ^ Δ :=
      pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) Δ
    rw [← h1] at h2
    exact_mod_cast h2
  obtain ⟨F0, hF0_sig, hF0_poly, hF0_nc⟩ :=
    exists_general_formula_block (K := K) (d := d) ht1 Δ hΔ 0 d (by omega) hd_le_tpow (by omega) 0 0
  obtain ⟨F1, hF1_sig, hF1_poly, hF1_nc⟩ :=
    exists_general_formula_block (K := K) (d := d) ht1 Δ hΔ 0 d (by omega) hd_le_tpow (by omega) 0 1
  obtain ⟨F, hF_sig, hF_poly, hF_nc⟩ :=
    exists_merge_sigmaPiSigma_general (K := K) (k := Δ) (m := 2) (fun _ => (1 : K))
      (fun j => if j = 0 then F0 else F1)
      (fun j => by fin_cases j <;> simp [hF0_sig, hF1_sig])
  refine ⟨F, hF_sig, ?_, ?_⟩
  · rw [hF_poly, Fin.sum_univ_two, imm2Fin_eq_matProdFin, ← imm2BlockProdFin_full]
    simp [hF0_poly, hF1_poly]
  · let a := Nat.ceil (Real.sqrt (t : ℝ))
    have ha1 : 1 ≤ a := by
      have h1 : (1 : ℝ) ≤ Real.sqrt (t : ℝ) := by rw [Real.one_le_sqrt]; exact_mod_cast ht1
      exact_mod_cast h1.trans (Nat.le_ceil _)
    have hnc_nat : F.nodeCount ≤ 2 ^ (27 * a * Δ) := by
      rw [Fin.sum_univ_two] at hF_nc
      simp only [↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff] at hF_nc
      have hpow_eq : (2 ^ (25 * a)) ^ Δ = 2 ^ (25 * a * Δ) := by rw [← pow_mul]
      rw [hpow_eq] at hF0_nc hF1_nc
      have hpos : 1 ≤ 2 ^ (25 * a * Δ) := Nat.one_le_pow _ 2 (by omega)
      have h1 : F.nodeCount ≤ 4 * 2 ^ (25 * a * Δ) := by omega
      refine h1.trans ?_
      calc 4 * 2 ^ (25 * a * Δ) = 2 ^ 2 * 2 ^ (25 * a * Δ) := by norm_num
        _ = 2 ^ (2 + 25 * a * Δ) := by rw [← pow_add]
        _ ≤ 2 ^ (27 * a * Δ) := Nat.pow_le_pow_right (by omega) (by nlinarith)
    have ht_le : (t : ℝ) ≤ 2 * (d : ℝ) ^ ((1 : ℝ) / Δ) := by
      have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (d : ℝ) ^ ((1 : ℝ) / Δ) by positivity)
      linarith
    have hsqrt_le : Real.sqrt (t : ℝ) ≤ 2 * (d : ℝ) ^ ((1 : ℝ) / (2 * Δ)) := by
      have hsq : Real.sqrt ((d : ℝ) ^ ((1 : ℝ) / Δ)) = (d : ℝ) ^ ((1 : ℝ) / (2 * Δ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hd_pos.le]
        congr 1; field_simp
      calc Real.sqrt (t : ℝ) ≤ Real.sqrt (2 * (d : ℝ) ^ ((1 : ℝ) / Δ)) :=
            Real.sqrt_le_sqrt ht_le
        _ = Real.sqrt 2 * Real.sqrt ((d : ℝ) ^ ((1 : ℝ) / Δ)) := Real.sqrt_mul two_pos.le _
        _ ≤ 2 * (d : ℝ) ^ ((1 : ℝ) / (2 * Δ)) := by
            rw [hsq]
            have hrt2 : Real.sqrt 2 ≤ 2 := by
              rw [Real.sqrt_le_iff]; norm_num
            exact mul_le_mul_of_nonneg_right hrt2 (by positivity)
    have ha_le : (a : ℝ) ≤ 3 * (d : ℝ) ^ ((1 : ℝ) / (2 * Δ)) := by
      have h1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg (t : ℝ))
      have hge1 : (1 : ℝ) ≤ (d : ℝ) ^ ((1 : ℝ) / (2 * Δ)) :=
        Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ d)) (by positivity)
      linarith
    have hcast : (F.nodeCount : ℝ) ≤ (2 : ℝ) ^ ((27 * a * Δ : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hnc_nat
    refine hcast.trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
    push_cast
    nlinarith

end Claim8AndLemma7

end Papers.arxiv_1710_05481
